import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 14362894422) (lf 123705863938193) (lf 123705863938193)) (lf 106115691405495) (lf 130307497681093)) (node (node (lf 24740957921293) (lf 3228023) (lf 24740957921293) (lf 24740957921293)) (lf 30239321546787) (lf 12101532530700077023300) (lf 7315742765)) (node (node (lf 46731190542357) (lf 13087473688) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 14430150867) (lf 206716307161192)) (node (node (lf 32437673631771) (lf 100067638165556) (lf 32437673631771) (lf 32437673631771)) (lf 99517816152213) (lf 51133398294557) (lf 3522841))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 126457259802696) (lf 11208532131) (lf 11208532131)) (lf 4362592289) (lf 108203214782563847118569510)) (node (node (lf 1302673) (lf 3473789) (lf 1302673) (lf 1302673)) (lf 100617059360931) (lf 1794253) (lf 130307497500845)) (node (node (lf 117108525703317) (lf 105563585773596) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 121510330785941) (lf 8389599297)) (node (node (lf 51129505521677) (lf 102266795671606) (lf 51129505521677) (lf 51129505521677)) (lf 104465887019174) (lf 139103053766813) (lf 3211559))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 29139809902597) (lf 123159530176596) (lf 29139809902597) (lf 29139809902597)) (lf 55531042054213) (lf 7047274569)) (node (node (lf 11879456909) (lf 12885426183) (lf 11879456909) (lf 11879456909)) (lf 92919941079177) (lf 15906480325) (lf 7449976881)) (node (node (lf 47830836387863) (lf 100066832859176) (lf 47830836387863) (lf 47830836387863)) (lf 864788446912544936) (lf 15101255833) (lf 3350935)) (node (node (lf 4228112411) (lf 12482797626) (lf 4228112411) (lf 4228112411)) (lf 12953542837) (lf 12913153249393756454942) (lf 3391797))) (node (node (node (lf 79790579942186610048679940) (lf 3441003) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905692598437) (lf 17047486560) (lf 125905692598437) (lf 125905692598437)) (lf 125908377182341) (lf 128108608659625)) (node (node (lf 12013707411) (lf 15301927012) (lf 12013707411) (lf 12013707411)) (lf 32438613270563) (lf 6510223433) (lf 811091)) (node (node (lf 1253401) (lf 100067101294636) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 1117010369560772760) (lf 3162383)) (node (node (lf 18143888220177) (lf 12885549120) (lf 18143888220177) (lf 18143888220177)) (lf 12148121757) (lf 6913024035) (lf 3244351)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 15302418532) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117047) (lf 130307766132901)) (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (lf 56628540153895) (lf 13490512069) (lf 8389501029)) (node (node (lf 29139004465157) (lf 117657945423896) (lf 29139004465157) (lf 29139004465157)) (lf 3154468903) (lf 14430134419) (lf 8255135803)) (node (node (lf 10404368998033204142098) (lf 13087703092) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307581975) (lf 53332555767837) (lf 3375389))) (node (node (node (lf 78582687194285503361908741) (lf 3359063) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 12013854883) (lf 14227767375) (lf 12013854883) (lf 12013854883)) (lf 106115624206496) (lf 131407143526599)) (node (node (lf 1433759) (lf 10201653272) (lf 1433759) (lf 1433759)) (lf 8486285992611741450374) (lf 5436448837) (lf 138554371571884)) (node (node (lf 99516339626117) (lf 10469629980) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605737) (lf 1761367) (lf 991329)) (node (node (lf 10478164980977407000588) (lf 109963377180726) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 855784546461073558) (lf 139103322218701) (lf 3375401))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 138552693194836) (lf 55528894341157) (lf 55528894341157)) (lf 55531042021381) (lf 8121032805)) (node (node (lf 14026940553) (lf 13422362631) (lf 14026940553) (lf 14026940553)) (lf 97318121808009) (lf 15906480269) (lf 893009)) (node (node (lf 84022336846697872777953286) (lf 13087604776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691421747) (lf 15101239497) (lf 3482023)) (node (node (lf 6375858207) (lf 13893058618) (lf 6375858207) (lf 6375858207)) (lf 12550840493) (lf 6510338141) (lf 3522869))) (node (node (node (lf 92918464454789) (lf 3342703) (lf 92918464454789) (lf 92918464454789)) (node (lf 99517413499013) (lf 17047519332) (lf 99517413499013) (lf 99517413499013)) (lf 1630279) (lf 136904835899593)) (node (node (lf 14161207443) (lf 16912449543) (lf 14161207443) (lf 14161207443)) (lf 95669055742114) (lf 123709085556937) (lf 1859795)) (node (node (lf 1261025489527685140) (lf 13087637548) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550824099) (lf 6241869907) (lf 3293455)) (node (node (lf 35736342700049) (lf 123158187999296) (lf 35736342700049) (lf 35736342700049)) (lf 864793395117523100) (lf 15504007331) (lf 3408193)))) (node (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624741008) (lf 16913031292) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866551) (lf 1062977070778040484)) (node (node (lf 918828892453707908) (lf 3506553) (lf 918828892453707908) (lf 918828892453707908)) (lf 88858040197222780681601030) (lf 15638077641) (lf 8389500973)) (node (node (lf 86321931657363) (lf 136349643374616) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 46734814781461) (lf 16980476124)) (node (node (lf 120407060603027) (lf 116560312827956) (lf 120407060603027) (lf 120407060603027)) (lf 11437512784544503578646) (lf 68725718556701) (lf 3178785))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (node (lf 29139809902627) (lf 15301640271) (lf 29139809902627) (lf 29139809902627)) (lf 811075) (lf 1044962122311188646)) (node (node (lf 2214731789) (lf 11275395112) (lf 2214731789) (lf 2214731789)) (lf 57727649128487) (lf 5167947789) (lf 7449927727)) (node (node (lf 6641530511650192507012) (lf 123155772080156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362477609) (lf 12618104422856248573974) (lf 3162371)) (node (node (lf 10537361549) (lf 117659958689846) (lf 10537361549) (lf 10537361549)) (lf 11585104751532957909034) (lf 121510330736797) (lf 3506473))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 126458199326806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 117111747322053) (lf 66527500738601)) (node (node (lf 7674638256168252833928) (lf 1695879) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1044931881915957412) (lf 778319) (lf 13577299093589848621104)) (node (node (lf 100615985504407) (lf 117659019165736) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 14295834777) (lf 3178761)) (node (node (lf 12819095707) (lf 125356808634426) (lf 12819095707) (lf 12819095707)) (lf 16980074669) (lf 12986944728738600452128) (lf 3473719))) (node (node (node (lf 110511187435657) (lf 3457393) (lf 110511187435657) (lf 110511187435657)) (node (lf 6641602578041397330052) (lf 138555109113976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 98531217821735768159698950) (lf 1117020816129425608)) (node (node (lf 15944596496403) (lf 85772107743256) (lf 15944596496403) (lf 15944596496403)) (lf 11068532859376786292772) (lf 941365585509941392) (lf 8121147495)) (node (node (lf 10268893333) (lf 116559775957036) (lf 10268893333) (lf 10268893333)) (lf 1387137825643986964) (lf 104576584825608357357961242) (lf 3522835)) (node (node (lf 88521357631641) (lf 138551351017536) (lf 88521357631641) (lf 88521357631641)) (lf 1564735) (lf 59930162274341) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 116561655005256) (lf 2885984291) (lf 2885984291)) (lf 140200551833759) (lf 1892455)) (node (node (lf 647199) (lf 3375485) (lf 647199) (lf 647199)) (lf 127004935774371) (lf 876623) (lf 59930162339885)) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (lf 11745452199) (lf 12544200348022960848916) (lf 17114710206)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 105015642841239) (lf 139103322218715) (lf 3457315))) (node (node (node (lf 13221666949) (lf 3211615) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 16913129596) (lf 55528894275619) (lf 55528894275619)) (lf 1859779) (lf 66527500755045)) (node (node (lf 5435957257) (lf 12214255623) (lf 5435957257) (lf 5435957257)) (lf 10920940888539839889416) (lf 14832771277) (lf 131407076245678)) (node (node (lf 17044108140563) (lf 138548935098396) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783081) (lf 16711868629) (lf 3252619)) (node (node (lf 1302559) (lf 136351656640566) (lf 1302559) (lf 1302559)) (lf 12819325107) (lf 9298154428528259072156) (lf 3440941))) (node (node (node (lf 22541666230281) (lf 3424615) (lf 22541666230281) (lf 22541666230281)) (node (lf 125905692565667) (lf 125359358771296) (lf 125905692565667) (lf 125905692565667)) (lf 125907571875973) (lf 7047028777)) (node (node (lf 5570256915) (lf 14362402902) (lf 5570256915) (lf 5570256915)) (lf 1044931881915941000) (lf 1958095) (lf 974899)) (node (node (lf 118209782210711) (lf 136350717116456) (lf 118209782210711) (lf 118209782210711)) (lf 3959840787) (lf 16711950489) (lf 3326217)) (node (node (lf 18144022470681) (lf 17047175226) (lf 18144022470681) (lf 18144022470681)) (lf 16980123829) (lf 6913040483) (lf 3391803))) (node (node (node (lf 7379454313395251101828) (lf 3391859) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8412526040113556504708) (lf 8486466157489704943750) (lf 109412288176133265261609002)) (node (node (lf 46731190509587) (lf 100065759117336) (lf 46731190509587) (lf 46731190509587)) (lf 15906250925) (lf 5704933395) (lf 7986798647)) (node (node (lf 10268876937) (lf 126455380754476) (lf 10268876937) (lf 10268876937)) (lf 1387137825643986964) (lf 1810525) (lf 3408153)) (node (node (lf 123708011454623) (lf 647235) (lf 123708011454623) (lf 123708011454623)) (lf 34638576148527) (lf 13134568224772871192612) (lf 3342661))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375433) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454621) (lf 15033172035) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117051) (lf 130307497681061)) (node (node (lf 24740957888517) (lf 3252619) (lf 24740957888517) (lf 24740957888517)) (lf 56627600613411) (lf 12101532526851584983048) (lf 68726792478821)) (node (node (lf 29138736029701) (lf 109961363914776) (lf 29138736029701) (lf 29138736029701)) (lf 3288719399) (lf 14698586323) (lf 2040040)) (node (node (lf 32437539397651) (lf 102266661453876) (lf 32437539397651) (lf 32437539397651)) (lf 12148056213) (lf 68725718605853) (lf 3195163))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 136352864600136) (lf 12013838499) (lf 12013838499)) (lf 1441187619047604256) (lf 128108608643239)) (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (lf 127005875298467) (lf 1794243) (lf 139104127393965)) (node (node (lf 99516071190661) (lf 10469531676) (lf 99516071190661) (lf 99516071190661)) (lf 26941189365801) (lf 14832803989) (lf 1024097)) (node (node (lf 51129237020685) (lf 105565330604086) (lf 51129237020685) (lf 51129237020685)) (lf 104465887019158) (lf 123709890928845) (lf 3227943))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 55528894308389) (lf 125358553464916) (lf 55528894308389) (lf 55528894308389)) (lf 46734143692805) (lf 7047274537)) (node (node (lf 14026940557) (lf 12886007872) (lf 14026940557) (lf 14026940557)) (lf 128104447402149) (lf 13758931085) (lf 909393)) (node (node (lf 47832447000599) (lf 102265856147496) (lf 47832447000599) (lf 47832447000599)) (lf 797232803100295312) (lf 16711868617) (lf 3391749)) (node (node (lf 6375596059) (lf 13087752250) (lf 6375596059) (lf 6375596059)) (lf 12953542829) (lf 12913148743045081579550) (lf 3424565))) (node (node (node (lf 79791760533807327459983364) (lf 3211631) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517145063557) (lf 126459138850916) (lf 99517145063557) (lf 99517145063557)) (lf 8412670172896167502018) (lf 136904835915977)) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (lf 58827831877675) (lf 53331750363153) (lf 811059)) (node (node (lf 18143619768341) (lf 102266124582956) (lf 18143619768341) (lf 18143619768341)) (lf 12550856883) (lf 1117015867253129368) (lf 3211535)) (node (node (lf 35736342732825) (lf 13893107776) (lf 35736342732825) (lf 35736342732825)) (lf 16980025517) (lf 106993846205060452603936802) (lf 3277119)))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 16643981379) (lf 123708011454609) (lf 123708011454609)) (lf 140200686117039) (lf 128108474179749)) (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (lf 30239724199971) (lf 14027399365) (lf 7315693645)) (node (node (lf 46731190509573) (lf 123155503644696) (lf 46731190509573) (lf 46731190509573)) (lf 4228243499) (lf 14698569875) (lf 2072701)) (node (node (lf 10404369013426501148690) (lf 109963242962996) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 65424633159703) (lf 68725987057693) (lf 3440925))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 14228774996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 565315) (lf 131407143297191)) (node (node (lf 927837191354318982) (lf 10469212167) (lf 927837191354318982) (lf 927837191354318982)) (lf 8486322024707295297670) (lf 6241787981) (lf 1957999)) (node (node (lf 117108525670533) (lf 13892812828) (lf 117108525670533) (lf 117108525670533)) (lf 26941055115281) (lf 12618104422856248672326) (lf 991297)) (node (node (lf 10478164982626875768844) (lf 12214460470) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1531963) (lf 123709890863261) (lf 3408169))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (node (lf 55528357404677) (lf 17047388244) (lf 55528357404677) (lf 55528357404677)) (lf 97926090784102505085681668) (lf 7047258185)) (node (node (lf 11879587985) (lf 13422878792) (lf 11879587985) (lf 11879587985)) (lf 128104984289445) (lf 8707854109071898083468) (lf 892977)) (node (node (lf 84023517546408279781031942) (lf 109962437656616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959857203) (lf 16711950549) (lf 3514795)) (node (node (lf 10805829783) (lf 116560715481146) (lf 10805829783) (lf 10805829783)) (lf 12550840477) (lf 53332690051105) (lf 3359031))) (node (node (node (lf 92919001325701) (lf 3375473) (lf 92919001325701) (lf 92919001325701)) (node (lf 125906229502117) (lf 136354877866086) (lf 125906229502117) (lf 125906229502117)) (lf 56630687899719) (lf 136904835899561)) (node (node (lf 12013756563) (lf 16912539772) (lf 12013756563) (lf 12013756563)) (lf 102266259734699) (lf 123709085556881) (lf 1859763)) (node (node (lf 1261021641035644936) (lf 109962706092076) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824083) (lf 6241869851) (lf 3326223)) (node (node (lf 53328528744465) (lf 125357211287616) (lf 53328528744465) (lf 53328528744465)) (lf 1135012671697354924) (lf 1035953273856082082) (lf 3440961)))) (node (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 8265006124671490523280) (lf 2080835) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551866543) (lf 8707908163813707907236)) (node (node (lf 139271) (lf 3539321) (lf 139271) (lf 139271)) (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 7315497005)) (node (node (lf 99516071190675) (lf 138548666662936) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 1531274456545771588) (lf 2089198)) (node (node (lf 837756402579759250) (lf 117659824472116) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437512780695877238806) (lf 68725718491165) (lf 3244321))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 55528088969251) (lf 16643981391) (lf 55528088969251) (lf 55528088969251)) (lf 1614019) (lf 1071983720075411622)) (node (node (lf 5435957261) (lf 11543830572) (lf 5435957261) (lf 5435957261)) (lf 26940786647049) (lf 7315628109) (lf 61030076833839)) (node (node (lf 7822122132367603810436) (lf 125354795368476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288670225) (lf 118211594469526) (lf 3187075)) (node (node (lf 10805813389) (lf 123157516910646) (lf 10805813389) (lf 10805813389)) (lf 11585104751532957909018) (lf 139103053717661) (lf 3522857))) (node (node (node (lf 22541666164741) (lf 3539301) (lf 22541666164741) (lf 22541666164741)) (node (lf 95119098552483) (lf 136353804124246) (lf 95119098552483) (lf 95119098552483)) (lf 125907840344261) (lf 57731139051561)) (node (node (lf 1204243) (lf 14227767303) (lf 1204243) (lf 1204243)) (lf 8560081976655523119240) (lf 909391) (lf 1007735)) (node (node (lf 118209782161559) (lf 123156577386536) (lf 118209782161559) (lf 118209782161559)) (lf 3691405347) (lf 16711852185) (lf 3211529)) (node (node (lf 12819095703) (lf 126456320278586) (lf 12819095703) (lf 12819095703)) (lf 16980074653) (lf 15101305041) (lf 3506487))) (node (node (node (lf 110512261177481) (lf 3482023) (lf 110512261177481) (lf 110512261177481)) (node (lf 8412526040113757855906) (lf 17047683192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 127008023060679) (lf 1049465172316979368)) (node (node (lf 29138736029715) (lf 92369177608216) (lf 29138736029715) (lf 29138736029715)) (lf 11068532859376786292748) (lf 1728595) (lf 8121147479)) (node (node (lf 88520954929289) (lf 117659287601196) (lf 88520954929289) (lf 88520954929289)) (lf 169328347856932) (lf 14832853203) (lf 3211543)) (node (node (lf 123705863954589) (lf 17047224384) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244535) (lf 13134568226422340206660) (lf 3178821)))) (node (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 117661166649416) (lf 2886000675) (lf 2886000675)) (lf 7084410014100092207262) (lf 108203214782563847118798918)) (node (node (lf 647215) (lf 3391869) (lf 647215) (lf 647215)) (lf 100617059377319) (lf 876635) (lf 68726792233005)) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 1531274456545656852) (lf 17114710206)) (node (node (lf 51129237069845) (lf 136351522422836) (lf 51129237069845) (lf 51129237069845)) (lf 100617327796375) (lf 123709890977949) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3244383) (lf 13221798021) (lf 13221798021)) (node (lf 29140078370853) (lf 2080847) (lf 29140078370853) (lf 29140078370853)) (lf 1613893) (lf 57731273498697)) (node (node (lf 3288604689) (lf 12214919222) (lf 3288604689) (lf 3288604689)) (lf 10920940892388331929608) (lf 15906513101) (lf 139654017433774)) (node (node (lf 30238247673875) (lf 17046929436) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 14430150809) (lf 3285391)) (node (node (lf 2214846487) (lf 138550679928886) (lf 2214846487) (lf 2214846487)) (lf 12819325099) (lf 53332690034775) (lf 3457325))) (node (node (node (lf 40133852274697) (lf 3457383) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229436579) (lf 126458870415456) (lf 125906229436579) (lf 125906229436579)) (lf 125908377247941) (lf 66527500509225)) (node (node (lf 82814444134824463330082835) (lf 15033171975) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 25841543503907) (lf 1712209) (lf 1007715)) (node (node (lf 6715326495144419672198) (lf 138549740404776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282405043) (lf 16711753881) (lf 3178765)) (node (node (lf 53328528793629) (lf 12885450816) (lf 53328528793629) (lf 53328528793629)) (lf 12953428125) (lf 7181475939) (lf 3440955))) (node (node (node (lf 7379454317793297612932) (lf 3424627) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8412526040113757855876) (lf 1646665) (lf 1941613)) (node (node (lf 46732801122323) (lf 102264782405656) (lf 46732801122323) (lf 46732801122323)) (lf 11611185293) (lf 6107619411) (lf 7986667575)) (node (node (lf 10805780617) (lf 136350985551916) (lf 10805780617) (lf 10805780617)) (lf 169328347742228) (lf 53332555817045) (lf 3424537)) (node (node (lf 88521223381137) (lf 14227767363) (lf 88521223381137) (lf 88521223381137)) (lf 34638576148511) (lf 13134568226422339960868) (lf 3211591))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 15033983072) (lf 106113677861009) (lf 106113677861009)) (lf 106115691372719) (lf 125909316706469)) (node (node (lf 42334217805837) (lf 3277175) (lf 42334217805837) (lf 42334217805837)) (lf 30239724216359) (lf 12101532530700077023240) (lf 59930565189677)) (node (node (lf 46730922074117) (lf 10201194520) (lf 46730922074117) (lf 46730922074117)) (lf 4228259887) (lf 14295916691) (lf 8389615675)) (node (node (lf 50031738724379) (lf 105565196386356) (lf 50031738724379) (lf 50031738724379)) (lf 99517749035156) (lf 53332555767885) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 138551887888456) (lf 15235063971) (lf 15235063971)) (lf 12953575601) (lf 131407277777095)) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (lf 127005875364007) (lf 119860593524930) (lf 138554371768492)) (node (node (lf 117108257235077) (lf 13087506460) (lf 117108257235077) (lf 117108257235077)) (lf 3288719401) (lf 14295802005) (lf 1024065)) (node (node (lf 10477894764999764770828) (lf 12214362166) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 100617260679318) (lf 139103322218709) (lf 3309863))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 55528088969221) (lf 126458065109076) (lf 55528088969221) (lf 55528088969221)) (lf 55530236715013) (lf 66527500755017)) (node (node (lf 10805715081) (lf 1105987) (lf 10805715081) (lf 10805715081)) (lf 97318121824393) (lf 15906611405) (lf 909361)) (node (node (lf 47832446984211) (lf 105564391079976) (lf 47832446984211) (lf 47832446984211)) (lf 864788446778294416) (lf 14430052505) (lf 3416479)) (node (node (lf 4228112407) (lf 109963645616186) (lf 4228112407) (lf 4228112407)) (lf 12953542813) (lf 1843297) (lf 3473717))) (node (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 7822338331541218279556) (lf 136904835915945)) (node (node (lf 10403111059) (lf 16643981319) (lf 10403111059) (lf 10403111059)) (lf 58827831894059) (lf 5436416017) (lf 679987)) (node (node (lf 13745439023113) (lf 105564659515436) (lf 13745439023113) (lf 13745439023113)) (lf 12282388643) (lf 1794139) (lf 3244303)) (node (node (lf 53328528777241) (lf 116561118134336) (lf 53328528777241) (lf 53328528777241)) (lf 16980025501) (lf 15504023779) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 1204359) (lf 1204359)) (node (lf 8264866511433774596240) (lf 16644595832) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117023) (lf 130307497435301)) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (lf 56628540137507) (lf 15638012101) (lf 7315693613)) (node (node (lf 46732801187861) (lf 125354526933016) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 1744981) (lf 1711436586065690716)) (node (node (lf 87421711769747) (lf 12080242740) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579116744491030) (lf 68725718556749) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 14362001487) (lf 1351717) (lf 1351717)) (lf 581699) (lf 1071984270166999238)) (node (node (lf 1187857) (lf 10470088732) (lf 1187857) (lf 1187857)) (lf 1384489) (lf 6241755205) (lf 7449960551)) (node (node (lf 117110136348821) (lf 116558702215196) (lf 117110136348821) (lf 117110136348821)) (lf 3288703017) (lf 12618104422856248672278) (lf 8120967233)) (node (node (lf 10805813403) (lf 13893025846) (lf 10805813403) (lf 10805813403)) (lf 34638576050203) (lf 139103322218653) (lf 3424553))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (node (lf 55528894275589) (lf 123159664394326) (lf 55528894275589) (lf 55528894275589)) (lf 97926681079912863791333380) (lf 7047258153)) (node (node (lf 14027071633) (lf 647175) (lf 14027071633) (lf 14027071633)) (lf 128104447385737) (lf 663631) (lf 860209)) (node (node (lf 100615582834835) (lf 11274936360) (lf 100615582834835) (lf 100615582834835)) (lf 3557187619) (lf 15101239449) (lf 3522821)) (node (node (lf 12819112095) (lf 117660227125306) (lf 12819112095) (lf 12819112095)) (lf 16980074677) (lf 6510338129) (lf 3408183))) (node (node (node (lf 110512261111941) (lf 3408241) (lf 110512261111941) (lf 110512261111941)) (node (lf 125905692565637) (lf 138553901154406) (lf 125905692565637) (lf 125905692565637)) (lf 98530627489893313900199942) (lf 128108474212521)) (node (node (lf 7748434236364146507923) (lf 2080775) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1417261) (lf 123709085524113) (lf 1728691)) (node (node (lf 1261025489527685128) (lf 11543371820) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 6863008549520194945170) (lf 8255168603) (lf 3358995)) (node (node (lf 53330676293657) (lf 126456722931776) (lf 53330676293657) (lf 53330676293657)) (lf 1135012671697289372) (lf 1876069) (lf 3506497)))) (node (node (node (node (lf 1597603) (lf 3260747) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 2080963) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 1044961022799544484)) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (lf 88859811120685952352403462) (lf 647245) (lf 68726792429645)) (node (node (lf 117108257235091) (lf 17046896664) (lf 117108257235091) (lf 117108257235091)) (lf 12819243183) (lf 1531274456545771540) (lf 17114710206)) (node (node (lf 981871590655615122) (lf 123157382692916) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512784544503480342) (lf 105181121531399715726917660) (lf 3359011))) (node (node (node (lf 13221601413) (lf 3244381) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338083) (lf 16644694136) (lf 29140078338083) (lf 29140078338083)) (lf 1630403) (lf 1908841)) (node (node (lf 2214731785) (lf 12080021511) (lf 2214731785) (lf 2214731785)) (lf 10920940892388331929636) (lf 6241755149) (lf 13503516619794991923246)) (node (node (lf 7822230220957683957892) (lf 126454307012636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362477585) (lf 15101255893) (lf 3195139)) (node (node (lf 14832378013) (lf 125356540198966) (lf 14832378013) (lf 14832378013)) (lf 11585104751532957843482) (lf 139103053652125) (lf 3309867))) (node (node (node (lf 40133852209157) (lf 3359079) (lf 40133852209157) (lf 40133852209157)) (node (lf 99517145063587) (lf 138552827412566) (lf 99517145063587) (lf 99517145063587)) (lf 125908377215173) (lf 8121032777)) (node (node (lf 1543675923) (lf 14228185172) (lf 1543675923) (lf 1543675923)) (lf 1044928033423917192) (lf 1712335) (lf 974947)) (node (node (lf 100615985488019) (lf 125355600674856) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 16711950537) (lf 3227913)) (node (node (lf 855771900802187414) (lf 136351925076026) (lf 855771900802187414) (lf 855771900802187414)) (lf 12953493677) (lf 123709823778976) (lf 3522871))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412490009117514285188) (lf 17047715964) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7896134315035445444742) (lf 1117020815994978472)) (node (node (lf 46730922074131) (lf 94568200896536) (lf 46730922074131) (lf 46730922074131)) (lf 11068532857727317475340) (lf 5839167571) (lf 8121147447)) (node (node (lf 10805780631) (lf 123156845821996) (lf 10805780631) (lf 10805780631)) (lf 169328347856916) (lf 14698569883) (lf 3277079)) (node (node (lf 106113677910169) (lf 13422362691) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244527) (lf 13134568226422340206628) (lf 3195205)))) (node (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 6644129827) (lf 123158724870216) (lf 6644129827) (lf 6644129827)) (lf 1581121) (lf 108203214782563847118798886)) (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005338443943) (lf 12175328519692063703106) (lf 139104127590605)) (node (node (lf 86321931657349) (lf 100066027552796) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 14295916741) (lf 1024121)) (node (node (lf 51129237069837) (lf 138550545711156) (lf 51129237069837) (lf 51129237069837)) (lf 105015642742935) (lf 139103053766869) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741763391493) (lf 2080975) (lf 24741763391493) (lf 24741763391493)) (lf 46734412161093) (lf 57731273498665)) (node (node (lf 5436088337) (lf 12482723847) (lf 5436088337) (lf 5436088337)) (lf 10920940892388331913224) (lf 14027432077) (lf 909421)) (node (node (lf 47830433718291) (lf 94569274638376) (lf 47830433718291) (lf 47830433718291)) (lf 97318390276241) (lf 15101255881) (lf 3293443)) (node (node (lf 4228128799) (lf 17047142454) (lf 4228128799) (lf 4228128799)) (lf 12819325083) (lf 53332690001951) (lf 3522861))) (node (node (node (lf 40134926016521) (lf 3506535) (lf 40134926016521) (lf 40134926016521)) (node (lf 99517413531813) (lf 136354475212896) (lf 99517413531813) (lf 99517413531813)) (lf 117111747289221) (lf 136904835916005)) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (lf 32438747504683) (lf 53331750395977) (lf 1007699)) (node (node (lf 7895918115861830975622) (lf 17047027752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550840499) (lf 1117015867253227720) (lf 3195149)) (node (node (lf 35736342749209) (lf 13087801408) (lf 35736342749209) (lf 35736342749209)) (lf 16980123821) (lf 6778806307) (lf 3473723))) (node (node (node (lf 7379454317793767399558) (lf 3506547) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1368103) (lf 44535120453701) (lf 7315742821)) (node (node (lf 15944596496389) (lf 105563317338136) (lf 15944596496389) (lf 15944596496389)) (lf 15906218149) (lf 5839151123) (lf 13798705064517816729654)) (node (node (lf 720660063086346376) (lf 138550008840236) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148170917) (lf 53332555816989) (lf 3473689)) (node (node (lf 106113677893785) (lf 14228676692) (lf 106113677893785) (lf 106113677893785)) (lf 11732417495893935505438) (lf 130307766132963) (lf 3227975))))) (node (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 15301640259) (lf 123705863905425) (lf 123705863905425)) (lf 106115691372703) (lf 130307766132933)) (node (node (lf 9887797112474236461060) (lf 3375481) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628003282983) (lf 12101532530700077006856) (lf 68726792478765)) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 14698602707) (lf 8255266875)) (node (node (lf 50031738740763) (lf 12080144436) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 68725987057749) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 17047289928) (lf 11476983971) (lf 11476983971)) (lf 12953575585) (lf 131407277777063)) (node (node (lf 1433735) (lf 10200743943) (lf 1433735) (lf 1433735)) (lf 6715398561535624495238) (lf 1679437) (lf 130307430383788)) (node (node (lf 117110136316053) (lf 109961632350236) (lf 117110136316053) (lf 117110136316053)) (lf 4362477615) (lf 990909030104334484) (lf 8389402689)) (node (node (lf 10478164982626875818004) (lf 13087719478) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 104465886920854) (lf 123709890928797) (lf 3326247))) (node (node (node (lf 581639) (lf 3342691) (lf 581639) (lf 581639)) (node (lf 29140078338053) (lf 136353669906516) (lf 29140078338053) (lf 29140078338053)) (lf 55531042086981) (lf 57731273269289)) (node (node (lf 11879456905) (lf 1597575) (lf 11879456905) (lf 11879456905)) (lf 128104984289447) (lf 14832738445) (lf 893033)) (node (node (lf 47832447049751) (lf 11274838056) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 16711868569) (lf 3449251)) (node (node (lf 6375596055) (lf 12482895930) (lf 6375596055) (lf 6375596055)) (lf 16980123835) (lf 53332690051153) (lf 3506485))) (node (node (node (lf 84122371432581) (lf 3285391) (lf 84122371432581) (lf 84122371432581)) (node (lf 125905424130181) (lf 138553766936676) (lf 125905424130181) (lf 125905424130181)) (lf 8412634141899923931268) (lf 128108608430249)) (node (node (lf 12013723795) (lf 16644104312) (lf 12013723795) (lf 12013723795)) (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 13651140118577370775602)) (node (node (lf 10330320810210796666888) (lf 11543273516) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388627) (lf 6376104027) (lf 3260687)) (node (node (lf 53330676293661) (lf 117660629778496) (lf 53330676293661) (lf 53330676293661)) (lf 16979959965) (lf 15369789603) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624773784) (lf 16912449603) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 105015911309487) (lf 1062977070778040516)) (node (node (lf 112710479093893) (lf 3473785) (lf 112710479093893) (lf 112710479093893)) (lf 56628540203047) (lf 13490495625) (lf 8389501005)) (node (node (lf 46732801122309) (lf 126454038577176) (lf 46732801122309) (lf 46732801122309)) (lf 7449468967) (lf 51132995624981) (lf 16980484317)) (node (node (lf 120407194837147) (lf 13893009460) (lf 120407194837147) (lf 120407194837147)) (lf 11437512784544503578662) (lf 51132995575837) (lf 3522845))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (node (lf 24741763391523) (lf 15033172047) (lf 24741763391523) (lf 24741763391523)) (lf 680003) (lf 1071984270166999206)) (node (node (lf 1140957193) (lf 11274616839) (lf 1140957193) (lf 1140957193)) (lf 22542605918217) (lf 7315497029) (lf 7449960495)) (node (node (lf 117110136283269) (lf 117658213859356) (lf 117110136283269) (lf 117110136283269)) (lf 4362477613) (lf 12618104419007622332438) (lf 794689)) (node (node (lf 10537361557) (lf 116560447045686) (lf 10537361557) (lf 10537361557)) (lf 11584834533905444192282) (lf 139103053717709) (lf 3457321))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (node (lf 88253503491431971867082756) (lf 125358687682646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97926681115943859833552900) (lf 66527500738633)) (node (node (lf 14027202705) (lf 1105999) (lf 14027202705) (lf 14027202705)) (lf 792726454291169416) (lf 647239) (lf 663601)) (node (node (lf 118207768879251) (lf 116559507521576) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 16711852233) (lf 3547567)) (node (node (lf 10671579287) (lf 123157785346106) (lf 10671579287) (lf 10671579287)) (lf 12550774941) (lf 6510321697) (lf 3424567))) (node (node (node (lf 92919001391241) (lf 3441009) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229436549) (lf 17047535718) (lf 125906229436549) (lf 125906229436549)) (lf 98531217785703672605851654) (lf 136904835670185)) (node (node (lf 1220629) (lf 2080903) (lf 1220629) (lf 1220629)) (lf 11068262641749675245580) (lf 1008921229322191048) (lf 15168323762)) (node (node (lf 1261025489527668744) (lf 13892943916) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1482805) (lf 6376087579) (lf 3490067)) (node (node (lf 87046201075363972919820304) (lf 136352327729216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1135009372759752860) (lf 59930162520101) (lf 3522881)))) (node (node (node (node (lf 873787397950718084) (lf 3293515) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2617548835) (lf 13422420040) (lf 2617548835) (lf 2617548835)) (lf 140200551833775) (lf 1062975421309026468)) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (lf 100616656707747) (lf 745551) (lf 68726792429613)) (node (node (lf 99516339626131) (lf 92369446043676) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 1531270608053633044) (lf 2089150)) (node (node (lf 981886983952621714) (lf 125356405981236) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642841255) (lf 123709890978005) (lf 3391779))) (node (node (node (lf 11074183301) (lf 3277149) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404707) (lf 16912449615) (lf 55528357404707) (lf 55528357404707)) (lf 1728707) (lf 7047274597)) (node (node (lf 3288473609) (lf 12080701492) (lf 3288473609) (lf 3288473609)) (lf 89464347790445215167578120) (lf 14027432133) (lf 140203773452463)) (node (node (lf 1237015) (lf 136349911810076) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 14430150857) (lf 3227907)) (node (node (lf 8117288054694580748428) (lf 126456051843126) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11585104749883086422042) (lf 8265136760400524181660) (lf 3391789))) (node (node (node (lf 40134925950981) (lf 3408231) (lf 40134925950981) (lf 40134925950981)) (node (lf 125905424130211) (lf 17047404630) (lf 125905424130211) (lf 125905424130211)) (lf 117111478853765) (lf 8121032745)) (node (node (lf 1812127763) (lf 14362001415) (lf 1812127763) (lf 1812127763)) (lf 1044931881915957384) (lf 1695943) (lf 974931)) (node (node (lf 118209782145171) (lf 126455112319016) (lf 118209782145171) (lf 118209782145171)) (lf 3959840803) (lf 15101141145) (lf 3293449)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 12953493661) (lf 1859683) (lf 3359035))) (node (node (node (lf 7379382255801213173892) (lf 3359091) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8412526037914533249156) (lf 8486430125394151096454) (lf 7181459499)) (node (node (lf 29139004465171) (lf 98966247473176) (lf 29139004465171) (lf 29139004465171)) (lf 11068532859376786243596) (lf 6107603027) (lf 7986798679)) (node (node (lf 10268893321) (lf 125355869110316) (lf 10268893321) (lf 10268893321)) (lf 1387137825643986964) (lf 120960977617050) (lf 3375385)) (node (node (lf 123705863954585) (lf 13423370312) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244511) (lf 13134550210374361710628) (lf 3227973)))) (node (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 87650737709102135901454371) (lf 125357748158536) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362592305) (lf 108203214755541699262988326)) (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (lf 127005875314855) (lf 1679555) (lf 139104127590573)) (node (node (lf 99516339658901) (lf 102265050841116) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 14295916693) (lf 8389599329)) (node (node (lf 51129505521685) (lf 17047126068) (lf 51129505521685) (lf 51129505521685)) (lf 855784546461073558) (lf 121510733455517) (lf 3162407))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 117661971955796) (lf 55528357437477) (lf 55528357437477)) (lf 55530505183301) (lf 8121032807)) (node (node (lf 9731940489) (lf 12483354682) (lf 9731940489) (lf 9731940489)) (lf 97318121824421) (lf 14832738501) (lf 7449976913)) (node (node (lf 30238650343447) (lf 98967321215016) (lf 30238650343447) (lf 30238650343447)) (lf 106114751733905) (lf 16711950551) (lf 3326211)) (node (node (lf 2080595991) (lf 105565599039546) (lf 2080595991) (lf 2080595991)) (lf 855786745484361882) (lf 52232909938719) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3539303) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119098552453) (lf 138553498501216) (lf 95119098552453) (lf 95119098552453)) (lf 125907840311429) (lf 128108608659657)) (node (node (lf 10403094675) (lf 15301640199) (lf 10403094675) (lf 10403094675)) (lf 58827026571307) (lf 5436448841) (lf 1007667)) (node (node (lf 7896026205551422750854) (lf 98967589650476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170915) (lf 1008923978503880856) (lf 3244301)) (node (node (lf 53328528793625) (lf 109964048269376) (lf 53328528793625) (lf 53328528793625)) (lf 16980123805) (lf 7181492323) (lf 3211583))) (node (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (lf 25841275035683) (lf 57729259970569) (lf 8389501035)) (node (node (lf 29139004497941) (lf 10201096216) (lf 29139004497941) (lf 29139004497941)) (lf 8707655931444491223180) (lf 6107586579) (lf 2039929)) (node (node (lf 1269787) (lf 17047060524) (lf 1269787) (lf 1269787)) (lf 12148170901) (lf 68725718605909) (lf 3490073)) (node (node (lf 123705863938201) (lf 14362001475) (lf 123705863938201) (lf 123705863938201)) (lf 11732412989545260630046) (lf 128108474425509) (lf 3260743))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29de14786b10c39 0x144a53cc1430a5d 0x27144e889cb0882 0x954131801694f7) (w 0x8040f980aa94fb 0x2a0644e87c094ff 0x1f2c1c84a839112 0x2a1e44e8888950b)) (q (w 0x1c42544c7470f85 0x220c4094a8b8b4a 0x2a36001849d0e6e 0x2a3e05080a30835) (w 0x2a462cc85a90949 0xfa2549c89d103d 0x1fba54ac4090822 0x1fbe41384230e9e))) (q (q (w 0x14ca54bc34906e9 0x21cc4274a998a0e 0x17d454ec7c51537 0x1ce639c8736953f) (w 0x225c3b14aa18006 0x2a8e001809d0e6a 0x69c04181830302 0x22343f54aa58356)) (q (w 0x2aa611285ea954f 0x2aae003801104e9 0x1f9c556c8a50f95 0x21564528854955f) (w 0x142c3774ab19092 0x2ad655688869567 0x1fa244dc89d1135 0xd2c1ba4ab7913a)))) (q (q (q (w 0x2aee3a588249573 0x1c341ba8a89113d 0x151c50d4abd8696 0x2b061218372957f) (w 0x1f24380874f1125 0x2b1628085329587 0x2b1e0fc820b0155 0xdca113c2270555)) (q (w 0x8ec1b94ac98492 0x2743a0876a9597 0x1d423b5c8010e83 0x2740328761112a) (w 0x21de43b86e68ea3 0x1f1a566c2070155 0x102438b4acf9576 0x2b4e44e877895a3))) (q (q (w 0x2b560b587c18f82 0x1b4256bc74f0f91 0x7442bb4ad989b6 0x1f3e44687ce95b7) (w 0x2b762f286610c5d 0x222a56fc5050ddd 0xd6c1d1488b911a 0x2b8e0bf83b295c3)) (q (w 0x21623eac74f0fa9 0x21144214859911a 0x2b9632e87029087 0x1c5a573c5ff0ddd) (w 0x179c3774ae987e2 0x1ba428e861495d7 0xe940e9815c95db 0x13143544aef8742))))) (q (q (q (q (w 0x1d8c44b881095e3 0x1dda579c09d093a 0x5a43e5c7cb114a 0x2bde11286ee95eb) (w 0xe4c57ccaad0f51 0x156c2a28a5295f7 0x270c45f801695fb 0x2136446884c9387)) (q (w 0x2bfe17b85f90f72 0x29f64fb88cb14f9 0x2aa580c50501d9 0x291a515c8d51456) (w 0x5a581c55b0aa2 0x2a4c44449fd93fa 0x1fa2583c517160b 0x108c1b88b099502))) (q (q (w 0x2ade55b884a86e3 0x2c2e19d825d059d 0x2c363e1888d0f71 0x1e0a3dbc89d0f6d) (w 0x11cc3184783912e 0x2c462c8870c961f 0x1c5a589c4f50a2d 0x88413c4b158806)) (q (w 0x212a58bc2d905ae 0xce40554b19913a 0x2a1e543884a9637 0x1e3a3ddc8730f75) (w 0x1d243e2478f8e9e 0xce414d82d6963b 0xa5c1b283a4963f 0x2c8e0e680aa9643)))) (q (q (q (w 0xd941cf4315862a 0x10141d3439f852e 0x21cc4114b258536 0xd241c74b27909e) (w 0xddc54e85f69653 0x2cb620487149657 0x18e62ec86390bed 0xdda597c34906ed)) (q (w 0x115430a4b3195ae 0x228643988a09667 0x223a59acab10c3d 0x219c3ff4b378e92) (w 0x2ce638b8a608fff 0xb5259dc69f0e21 0x12fc3884b3d853e 0x10641d14b3f8982))) (q (q (w 0x2d0e2bc87109683 0x2c241bd4b458cf6 0x2d2634f8610968f 0x17943074b4b84d6) (w 0x1d243e2837a969b 0x2b3c1bc4b4f909e 0x2d4e567851696a3 0xe8a5aac29b0155)) (q (w 0x88416c4b578802 0x10340554b5985ae 0x1c944ad4b5b8816 0x2d7e20883a296bb) (w 0x27ca5b0c253059d 0x10540554b638e2e 0x2b5c59744138826 0xc5c38d4415904e)))))) (q (q (q (q (q (w 0x7dc0e68b3896cb 0x2d9e13283849673 0x20943a587c706f5 0x2da63378702904b) (w 0x12723a5c74b0f19 0x179c308478d9022 0x2dae23985329023 0x20825b6c4550c1d)) (q (w 0x2dbe44f8821911a 0x2dc618e831705ad 0x2dce0fe81ff13d1 0x2dd64cd824314c9) (w 0x17dc5bbca9d06e5 0xdd4372851696f3 0x2e42404b7b820e 0x13d42964b7d8906))) (q (q (w 0x83c050821296ff 0x84e0e88192841f 0x2e0623c866708e9 0xdca5c1c8970e69) (w 0x203c24e4b858696 0x2b4449047338e66 0x24ec37a891d0e56 0x2e1e3958920901f)) (q (w 0x1c025c4c71d1271 0x95c308480f901e 0x2e360a880aa9717 0x109c05584ed0ba9) (w 0x1c4c38b86b7081a 0x18fc39589351242 0x1ca4498892b115a 0x2494548893b101e)))) (q (q (q (w 0x2e2439489311256 0x99c2308614971f 0x2e3c32a89269723 0x1404377480f901e) (w 0x115432f8614971f 0x140c2934b938bca 0x2e5e13382d4972b 0x219c3f14b998cd6)) (q (w 0x2741ff87e38ece 0x81419f84289737 0x9cc004827a973b 0x9ee452882884e7) (w 0x2e52414c10706f5 0x2a0c1b94b958b3a 0xa2432382b8973f 0x18f414482b49743))) (q (q (w 0x2e9633082d09747 0x90c4bc86651279 0x17cc2fd85d90492 0xa241c74ba78c6a) (w 0x197c3184ba98df2 0xe925d5c5e508e6 0x13842424bad82a6 0x7dc5664baf8cb2)) (q (w 0x1304017846483ef 0x99c16a86110c2a 0x19845c5402f9722 0xd2c5654acd8bca) (w 0x1c3436d85f49717 0x1d2444f884f1763 0x1d1e3e187c50e8e 0x108c3e1caa70ef5))))) (q (q (q (q (w 0xe8409b83f102d2 0x116430a4aa7874a 0x2a4654887109767 0x65a3bfc8450efd) (w 0xfe41c74bb5839e 0x1cec40a4bb7850a 0x8f415e473b893a 0x2ee614b83a0902b)) (q (w 0x1c025ddc173059d 0x25fa5dec6f10c8a 0x41c28b4bbf87ba 0x2f0e33086109783) (w 0x5ba5e2c6f114dd 0x2f260f28bc780be 0x2c4a5e5c4410a35 0x1b8428b4bcd8882))) (q (q (w 0x1a342fa4bcf8bee 0x2f4e2c48bca97a3 0x3945da4bd5821a 0x110432585fa976b) (w 0x172e2e5816897af 0x1eaa5ecc5d90be5 0x2b4c40f4bdb9632 0x1ebc439877c95a7)) (q (w 0xaf45efc16f17bb 0x2f3a5f0c33100be 0x127240fc81f1096 0x1bd44de48139026) (w 0x2f8e0ab83a49097 0x1b5c2fb8b270a2d 0x1d1444487010daa 0x2be415d4745903e)))) (q (q (q (w 0xd441f982891752 0x2f960808bc8903f 0x1eb25f3c4c30c2d 0x2c1428a47ad911a) (w 0x2c1637984f50e02 0xbaa5f4c29f0741 0x1d243d743118622 0x2cde59b87ae8e93)) (q (w 0x1c025f5cac306e9 0x2a741bc4b9f973e 0x2fbe3e0816e97db 0x1e023b1c7630139) (w 0x22343bd474f8e9e 0x1e06450884e8ef7 0x1852427c46b0c3d 0x1a2453448a18cd6))) (q (q (w 0x50c37d839097e3 0x2fd614b8aee97e7 0xaea5f8c66b17e1 0x2dbc28a4bf784fa) (w 0x2c743d74b6f8e1a 0x14ca58ec8290f5f 0x1b9428a4bf9826e 0x2f625fec37717f7)) (q (w 0x90c5974bd98882 0x4fc09d8aa297ff 0xc07881ee9803 0x220c44a87370f22) (w 0x1cde04e87650ec2 0x1452601c34906e5 0x2abc5f94c058dba 0x2abe1f983510846))))))) (q (q (q (q (q (q (w 0x2a32603c5870a29 0x17ca604c5df0bc2 0x110428b8c0b964e 0x1e042fa4c0d89ea) (w 0x303e36f86e30e1a 0x2c8a608c2e9077d 0x2c8e1d283a30636 0x15da271c4e30909)) (q (w 0x3fc1ba4c138b3a 0x305e1a48392982b 0x5bc60cc7c106e9 0x2e8c5ed85f49837) (w 0xaf25d1c5d90c7a 0x306a60ec2430c9a 0x206424e4c1f820e 0x308607f8c1a9033))) (q (q (w 0x308e1ba8acf0a29 0x14ac612c27b1005 0x17a43774c278902 0x1d5644187549853) (w 0x5aa615c1370a5d 0xfc41c74c2d8286 0x220c3fb4c2f8e2e 0x225439880028fef)) (q (w 0x30c639189e88e63 0xb5a619c34b06f1 0x104438b4c3580e6 0x22fe45f80aa986f) (w 0x30e636c86d71845 0xe9a5cbc06d172d 0x1adc3174c3b853e 0x13d42974c3d853a)))) (q (q (q (w 0x310603780d0987f 0x2aa621cb5b0e2d 0x2c6a622c4170832 0x4344784b1b867e) (w 0x31261a48aca988f 0x312e124823b12a9 0x3136607874706e5 0x313e38c83f11751)) (q (w 0x314620384050155 0x4d2629c137074d 0x5445aa4c55806e 0x14525aac3a30742) (w 0x17943094c5789ea 0x14442fb461384c2 0x1ebc15a45118dc2 0x2e7a62dc37718b3))) (q (q (w 0xd2437a86510486 0x16e60cc85b898bb 0x1fc41a487c906e9 0x1bcc37a89b08f93) (w 0x3186121897698bf 0x2723b3c8670ecd 0xccc1fec3fd0fc6 0x234425247e3864a)) (q (w 0x22945424867918e 0x22543c848c787e2 0x1c6a3c8c09d0ec2 0x144428948d18d56) (w 0x2a1620187188a23 0x1c02631c2290ddd 0x10241d34c658c9e 0x2432634c8ef18cf))))) (q (q (q (q (w 0x22fa635c8f30486 0x28f462848bf9392 0x5f2636c40911de 0x12c0028049026a) (w 0x2fec1ba4c6f801a 0x5660ac83a297f7 0x1e12638cad112fd 0x1ce60c480030e72)) (q (w 0x178c39f87e5108d 0x229443b45e38006 0x211e32d87008f0b 0x8aa43bc6e30be9) (w 0xb140be4c738bce 0xc56065831498eb 0x1efc3ebc8a50fad 0x2a6c2fd4c778766))) (q (q (w 0x1a41674c79911e 0x1cd639a800298f7 0xd3c1a682411541 0xc5c1877298fb) (w 0x1d9e3b3809c8ee7 0x2e0e27a81430a59 0x10a263fc4730c59 0x12403d4c818812)) (q (w 0x11de21a847680f7 0x11e223ac43508e9 0x10e42f54479886a 0x2aa621c8aa88bd7) (w 0x119a35dc4d90d75 0x10cc23144678866 0xaae02682aa88c7 0x1ae2153c04d054d)))) (q (q (q (w 0x13415446b989b2 0x89e18c82268553 0x57a0adc04b02b5 0x12c0ae415f8096) (w 0xc6626a84ee82bb 0x1f226ac4d509e1 0x12403b407d8092 0x1e6024807880ef)) (q (w 0x1c6a232c43308c9 0x10c0a544ef8822 0x139e26684e68297 0x11ba236c04708d9) (w 0x11c238446f808e 0x186020806088e3 0x192031c04100c5 0x10ac22540658082))) (q (q (w 0x113e215844e8897 0x170a278c4d10b81 0x134c35a45c189a2 0x1136215844c8b87) (w 0x522149c0450525 0x11414841498086 0xa5602282948523 0x304a35ac4351701)) (q (w 0x1984309471b8a06 0x29de37c8a768c27 0x1c5a548c4391521 0x1043a84b818832) (w 0x30262188c088ea3 0x2f82017c00b005d 0x10c6004be18cb2 0x1f8e19887e29803)))))) (q (q (q (q (q (w 0xa39fc73f0005 0x1d0c01440038e7a 0xa63a680288e7b 0x2723a1c7650139) (w 0x1da404e474d8ec2 0x1d863b780da813b 0x36a3b2c76d01b5 0x1e5c10f40db8ee2)) (q (w 0x1db63cc821e8ed3 0x127210fc795043d 0x20cc2b8449d902e 0x19e643086788ae3) (w 0x1b9a3b7c8790dcd 0x21fc373477190f6 0x1b9e43e86e68f2b 0x1bf23cbc8850df9))) (q (q (w 0x22943b246fd9102 0x87e452821e8ecb 0x20222b8c8a50ae1 0x21cc42d479990e6) (w 0x205e43988709013 0x202a3b6c8730ed9 0x2114417480b908a 0x1d864228760905f)) (q (w 0x1cf23ecc89d0fb1 0x22743b4473d913a 0x1dbe44e876e8ed3 0x1dc2403c88d100d) (w 0x1fc43de4771911a 0x1ece3f887b28f7b 0x36a014c7f10051 0x22543cf40db8fe2)))) (q (q (q (w 0x1d3644a874c8f3f 0x1fd23aec8970eb9 0x225c39a47f1912e 0x1e3644b878c8e6b) (w 0x1e6a3fac8830ff9 0x220c3d1479b9106 0x1bf644186fc8f47 0xa3abc83d0ead)) (q (w 0x20f404e4003907a 0x127641e849c813b 0x1e9a3acc7e50eb1 0x1f9439f47a78fca) (w 0x10e621c80168e7f 0x5a219c433002d 0x10dc00b449f893e 0x10d621a8016886f))) (q (q (w 0x5a251c4a3002d 0x25a400b47e593ee 0x20ce4a480168ffb 0x5a41eca15002d) (w 0x249400b48459412 0x2186500801690b7 0x5a438c989002d 0x269c00b487393ba)) (q (w 0x21ee506801690f3 0x5a43ec901002d 0x281400b487f9422 0x4e00984a4802f) (w 0x1292005c00b0949 0x10b42364015802a 0x11be216846e88db 0x11b2216c42d08e1))))) (q (q (q (q (w 0x133c237446d899e 0x10b6267842c88df 0x11d2238c4d708ed 0x135c23c447589ae) (w 0x89e026822688ef 0x1ad221ac04f0869 0x232c3f2447989ae 0x135e45987fc894b)) (q (w 0x20f235ac8b11065 0x238442247e591de 0x20ce456885a8ffb 0x27f241ec8d910c1) (w 0x22dc438484591aa 0x2186461887290b7 0x21ea438c8bb10f1 0x22a443e487391ce))) (q (q (w 0x21ee475887e90f3 0x2e0a00bc8dd002d 0x10cc293487d8df6 0x2206376836910ff) (w 0x24ca441c3490721 0x149a442c9170486 0x14ec0af488d8dda 0x1a244aa489582fa)) (q (w 0x227603480d0912f 0x229626284c10a4d 0x22b61a6834f1541 0xda61b583690945) (w 0xdd446aca810f99 0x15da480c3491106 0x1d0441f49258a06 0x28bc46d8aa29293)))) (q (q (q (w 0x1b4c1d849699406 0xd4414282dd071e 0x269e11f82bc9313 0x11924eec0a10685) (w 0x185430889f78982 0x280632e85e513fb 0x1dae267876b0859 0x2816140822f0571)) (q (w 0x300414283230575 0x1f4c417852e8647 0x2836221851a9413 0x21ca508c2811801) (w 0x2aba50ac0150026 0xfe44c44b8383da 0x304e5748bf29313 0x1cf2508c2851421))) (q (q (w 0x20c2218057047a 0x17c5d7473d8216 0x5400988329907 0x5400989c2990b) (w 0x29542a18a24990f 0x4c00a84d69913 0x32361af887a9917 0xdd2647c68d17ad)) (q (w 0x1ecc4064c91820e 0x4c00588609927 0x2c42d4c95802a 0x322a64bc0150026) (w 0x20417b4c8b8016 0x14c15c4c998656 0xb842f0821e9937 0x300427f8764993b)))))))) (q (q (q (q (q (q (q (w 0xb8417188191542 0xbc40428083075a 0x1d043a1835105ee 0xaf227fc3fb07f2) (w 0x288c64fc05f0cb2 0x1640f5816e9943 0x329646a83769947 0x18ba50ac00b1429)) (q (w 0x2c6434ca78cc6 0x194c2208bce990f 0x21f42e585149953 0x77c142876a8b97) (w 0x19645e382b9175e 0x202c3a48ca300be 0xddc3e387c50efe 0x1d2402f8ba1020e))) (q (q (w 0x32ae08383770f8a 0x172a656c5d90c3d 0x1f1c13d877f1576 0x172e0a184f50f7e) (w 0x32be3a187f508dd 0xfe4144805f00b2 0xe4c297816b07f6 0x2ab413d877f17e6)) (q (w 0x1bec1a887bf0f8e 0x68c17b4cb18286 0x136c2ea4cb391e2 0x1c4c18f8716996b) (w 0x11042fb4cb78552 0xc5e18b86b89973 0x3ec65dc10f1519 0x18c418e86ba997b)))) (q (q (q (w 0x240994cbf8c5a 0x179432e86109983 0x331618d82a89987 0x1452663c0e90ddd) (w 0xaa2664c1010b12 0x332e1d2831b0442 0x14b4666c27b0eed 0x2c0098870999f)) (q (w 0x24c24d6c9ad002a 0x1c4a668c1ed03c6 0x3740ae4cd38d56 0xe841d281d301bb) (w 0x3bc09b816a99ab 0x8b413e8385074a 0x335e1ad82bd0576 0x325a66cc23f0be9))) (q (q (w 0x325e34e898f931e 0x335a66dcb270be9 0x17d266ec7b30e9e 0x19ec3884cdf9536) (w 0x1de45498bca99c3 0x339642985f699c7 0x339e4118a9b0bed 0x17dc674cb191009)) (q (w 0x338c5f24ceb8906 0x17d2671c1010b12 0x3072676c5d90c7a 0x9f46294bdf97be) (w 0x33be11d8c9e98a7 0x5aa678c7af0579 0x2f02679c0430082 0x318267ac7c71576))))) (q (q (q (q (w 0x2c6424c618476 0x338667085f4990b 0x1d824f1c9e31929 0x1d0427c81830272) (w 0xb8c40988191542 0x41c1a582e105ba 0x198c2ec89d28273 0xb8c399875a8ec3)) (q (w 0x325617b82f1010e 0xbc404280830271 0x1eec3e38c9905ee 0x4e611d88290f8a) (w 0x2aec1bb86e51781 0x17dc429885115ae 0xfc438b8a4a99ef 0x33ee5408b8a99f3))) (q (q (w 0x1aea468c3f111a1 0x197c3074cfd863e 0x15ec28a4cff88a6 0x176c2fa4d0189ee) (w 0x2b445394d038cfa 0x24da683c9b91a0b 0x1e8c14a4d0987ce 0x34361a58c909a17)) (q (w 0x29d2687cad114e9 0x25f2688c3f10e2e 0xfc45704d1387aa 0xcb46894d15826e) (w 0x345e1218ca89a27 0x340c2fd84470f19 0x10bc21887849a33 0x1e463c881ee9a37)))) (q (q (q (w 0x13d427c87730295 0x13dc2b385148ee7 0x7740e381689a3b 0x10bc21585169a3f) (w 0x160468e85709a43 0x1e822b8c4f7030a 0x20dc2ca4d238e6a 0x12b428b473b8e76)) (q (w 0x349e3c68d258a2a 0x34a621b84390ddd 0x34ae1f183e51231 0xf64696c3e51241) (w 0x34c602f82b89a5f 0x34ce4ba826b14b1 0x2a843b186af1025 0x349439d46af8e6a))) (q (q (w 0x1640f4816e9a6b 0x34e611985f49a6f 0xf74414823b12c5 0xcb419889649a77) (w 0x34fe37a89809a7b 0x5ba6a0c27d0c39 0xaf26a1c05903c2 0x2b444d74d458656)) (q (w 0x2c009887a9a8f 0x145a51cca39002a 0x206439f84f901ea 0x17c6345867d0be2) (w 0xe826a4c4090745 0x35361ad8d4b8812 0x340c68c868b0f19 0x353e1fd83909a33)))))) (q (q (q (q (q (w 0x354615e82170575 0x1c1c3848d251031 0x91415e4d538dba 0x179c30b4d5580a6) (w 0x11b6236861e9aaf 0xd0a6acc1e90e85 0x28441c84b6596ca 0xa0415a4d5b871e)) (q (w 0x14c40a4d5d845e 0x357e28386ee902b 0x1bd46b0cad11281 0x281c46f8af29ac7) (w 0x34845794d659462 0x197c3084d2199e6 0x177469c4d678bca 0x35a62f187849a73))) (q (q (w 0x24626b5c36110e1 0x5b26b6c3d707aa 0x25d26b7c1df027e 0x144a6b8c93107c2) (w 0xd445d44d7389ee 0x22ac4918af29aeb 0x204c2ee8aa09aef 0x35ee370861e9af3)) (q (w 0x353e1a8813f1a9d 0x17ca5dbc351176d 0x6ec0b54d7d8bb6 0xc3c18382b48377) (w 0x36063fc844c9aff 0x145a6c1c5db19b1 0x1a244e84d8589f2 0x227c41085129b0f)))) (q (q (q (w 0x142c1b086ee9b13 0xfec1fc87429b17 0x262c331899887f7 0xd841af88729b1b) (w 0x36463cc88229b1f 0x257a6c9c35b0709 0x24c26cac91b07b6 0x36664ba8d9787b6)) (q (w 0x88466189f70c29 0x18b435b82a70012 0x1f4a4fbc5e50c62 0x19744fb4d9b905e) (w 0x4040f18bc693ef 0x17cc37085129b3b 0x145c569816a9b3f 0xa9e18e82a69b43))) (q (q (w 0x33626d1c6310c5a 0xcac6004da58d2e 0x28141c982bb047a 0x191c37c82891742) (w 0x10f4579423d80be 0x186a195c51b1a02 0xa0c3574da78d56 0x10f4272813d0282)) (q (w 0x30fc30f861b0886 0x20c442f8483090a 0x1abe235805f101a 0xd4e1a983550e69) (w 0x8fc196868d1745 0x50409e8aa286ab 0x204c2df87429747 0xd941b384328b7f))))) (q (q (q (q (w 0x13f455085be9b53 0x2a326d5c52f0a62 0xe926d6c4fb09fa 0x1a146c14daf86b6) (w 0xe8c1528b8c9b07 0x57a5c6cc510742 0x20243e84db181ce 0xa245d486211b67)) (q (w 0x315c5e58c889b6b 0x300410b861c9913 0x17cc53b85f70d7a 0x199453685d90df2) (w 0x110402d805512b6 0x29542a18a251792 0x18d451b8a0f0286 0x208c54d881d10aa))) (q (q (w 0x1d3c0f2816f02d2 0x102453a46bd904e 0x1cbc68789f094ef 0x332c5704d0f94be) (w 0x40435e8c889997 0x1b8466446bd8b12 0x1d2415d86c50c3a 0x1de43be88551526)) (q (w 0xa2402f8bc90eee 0x19a45368a250df2 0x18d435e8a670cba 0x1af45334c898202) (w 0x26ec644895b0cd6 0x33da35eca5f1a1e 0x8cc2f84c898486 0x14fc52a4cf78be6)))) (q (q (q (w 0x90c1a48c5a9a1f 0x18642aa86729b6f 0x36e62f682ad0d7a 0x1b846ddcb5306ed) (w 0x32261218c890dc6 0x40455d8b131a1d 0x1b841228cf69b7b 0x146c28b8ca90b02)) (q (w 0x26ea67bc4410202 0x5ac689814319ae 0x14fc52a8d1380be 0x209c3a78d9d13e2) (w 0x36f43d8885119ee 0x28942208c89133a 0x23a46dc8a6d0cc6 0x40431a8a37141e))) (q (q (w 0x29dc5704cf78d7a 0x315c2bc85d494ef 0x40431a8d129b73 0x33dc5338669144a) (w 0x26ea689ca550f62 0x30fc09b814314ee 0x11ac689877704f6 0x1af429f8a550dee)) (q (w 0x19a4512865d14da 0x29de4ce8cf714ce 0xa244dd835b154d 0x78c19882bb04fa) (w 0x18d44ce8a7713e2 0x17c32e8a6d0202 0x33dc5338669144a 0x34442114a778f62))))))) (q (q (q (q (q (q (w 0x1aba688c1e30662 0x1604221813d1812 0x315c5898d25187e 0x40437b84f508d6) (w 0x2a4c3bb827b0e9e 0x23a468786af8ef2 0x2d5a689ca37141e 0x26ec68689d706c6)) (q (w 0x4dc29f8a550286 0x34444f88d1302d6 0x18d43f687c714ee 0x197453686bd0202) (w 0x299c3348a2500be 0x15e465a47ed99ee 0x343c2358c57090a 0x17c0808bc703ae))) (q (q (w 0x1fb43bf880b1576 0x19743348a6d144a 0x1af431a8cf714ce 0x2a045498b7a8fdb) (w 0x186c35f848094ef 0x207441188550f32 0x1bdc2358c0d1626 0x1de235fc4410bb2)) (q (w 0x4040f1816914ee 0x299c35f8d0e96af 0x19943358a2514da 0x1af43f6895b0cde) (w 0x1c5a35ec6350202 0x366c43e47ed881a 0x7c6dd4b7b97e6 0x9341bb4cb5803a)))) (q (q (q (w 0xddc0138bc099ef 0x5bc3bc8a811526 0x17ea688c103196a 0x11043298bcb164e) (w 0xc7618e87149a27 0x2b3c1ba4dbb8636 0x36fe2f286309b7b 0x1c4a6e0c0eb0aed)) (q (w 0x200c6d3c8551b4e 0x327a6e1c48113b2 0x2f740b64dc58662 0x194c02f8bdd857a) (w 0x37263f584229b8f 0x21726e5c66b0e05 0x7940b4485d905e 0x373e07086ee9b9b))) (q (q (w 0x2fd26e8cccd0a5d 0x2ba41c84dd386be 0x14b466681689bab 0x2f760a18bdc9baf) (w 0x23ea67accf51051 0x27144a185591b3a 0x27126ecc6630cca 0x17642fb84410aaa)) (q (w 0x1d3c54d8dd913a6 0x376631a88271046 0x29ee27a850d14f5 0x13d46ec81010a2d) (w 0x33d26ecc53f139a 0xf9c4c189630492 0x1e143df4cf587ca 0x377656981689bb7))))) (q (q (q (q (w 0x321a644c1071911 0x272438885a90b32 0x214c3d98c9e9393 0x17d43b089c4990f) (w 0x36723b0c63517ae 0x156447d46af8d5e 0x14bc24181651bbf 0x2124428827b1016)) (q (w 0x17642208c0d0be6 0x378623586f709ea 0x20a46f1c7af193d 0x247c1f289830476) (w 0x22f44e089c70d5e 0x258c4a18ddf065e 0x37844e8869f0cd6 0x19ec4df8555138a))) (q (q (w 0x272c29f89cd0c6a 0x3762357c9c90a96 0xf8c48f8963047e 0x23ec644898319ea) (w 0x27444a185590882 0x198c32e8665138a 0x18d44df86af13a6 0x27342a589cb09ea)) (q (w 0x2c9c28946af8a7e 0x33d608389009393 0x1c5c389831f0d71 0x378631d8de09bb3) (w 0x327a357c6af0e05 0x20bc3e34de5865a 0x17c6788d3a9bcf 0x260c1ee89630476)))) (q (q (q (w 0x250c1968ddf07b2 0x258c38186350cd6 0x1abc2aa83dd138a 0x258a69dc54b1396) (w 0x1abc6efc3dd0d1a 0x260a6f4cd3b13a2 0x250c6448deb87b2 0x37a46f089d30cca)) (q (w 0x155447d89c50882 0x152c4e586350ab2 0x34ec4e8853f139a 0x2ffa357c7030d5e) (w 0x20aa69dc1070b96 0x13d428a852b1526 0xe4c3e5816a9057 0x37a61ef891e9bc3))) (q (q (w 0x121c15c84451421 0x202c3a4816b1946 0x17c3e387c50efe 0x27145ff824309c2) (w 0x271c32e866313a2 0x30026f6c6351382 0xaec1188241060a 0x1d245d48ca31742)) (q (w 0x1f1c3e28aad0efe 0x1be402f8de10f7e 0x271c1ba83490512 0x274c1a486351382) (w 0x1abc4e787031bda 0x187436085f4860b 0x1efc3e288551536 0x17645ff82431b6e)))))) (q (q (q (q (q (w 0xc144e2866913a2 0x37b44e986f90512 0x1c0c31a86af139e 0x41c29c89ca860b) (w 0x2762360cdeb060a 0x36de4d08ba195a2 0x41c6f546c18d82 0x9246738bca9bdb)) (q (w 0xf7448f89630b12 0x37b41ec898307be 0x176431a86af139e 0x2714220866513a6) (w 0x1c0c33589d10cde 0x1b044a185391396 0x1c4c20586b88d83 0x37b64ec8ce78e2e))) (q (q (w 0x1b06360854711f5 0x138437b846b1b85 0x27444e985d90882 0x1abc4e7866b0cca) (w 0x156c4e287030c6a 0x1b044e685531396 0x37be30c86729b87 0x273c53d85891bd1)) (q (w 0x17b436089cd0d5e 0x1b062a989cb0ab6 0x1d8253dc2431bd5 0x208c54d8a7b1bbe) (w 0x154c4e587030d82 0x37b2360cdc31286 0x1b0636089d115ca 0x1d240b48c530569)))) (q (q (q (w 0x1f1c3e284090efe 0xcb4182837b1342 0x258c38186350476 0xf644c180ff07ba) (w 0x273c1ef891f03ca 0xc1636088fb0d5e 0x1a342ec8b4f0be9 0x250c33589d10492)) (q (w 0x258c3818635060a 0xf644c180ff07ba 0x1b0447d83df123e 0x17c5ef430593b2) (w 0x27444a189c5065a 0x1d8632e86650cc6 0x1c0c3b0830513a5 0x260c07f83dd12c6))) (q (q (w 0xf7c48f81e507b2 0x1b0447d86af139e 0x1b0623d855e860b 0x1ae23b0c66f0abd) (w 0x1c4c38b8a7b882e 0x2b061a48ac097bf 0x273c182872f137d 0x1cfc3fc43058d5e)) (q (w 0x1c0a629c44d0d5f 0x172c6484dc38cca 0x5a26efc349020e 0xec2324c199832) (w 0x15ec2c28cbc9bd3 0x33b61218cec997b 0x186a6f5c0ff1791 0x1b8430d4ded90aa))))) (q (q (q (q (w 0x186c42a88029be3 0x13d42954df38902 0x1d6e3ad80869beb 0x37a4307474d8e9a) (w 0x37de11d82bc9bd3 0x119257acaf51105 0x179c30a86110d3a 0xd9415183a89bf3)) (q (w 0x2e865d089be9bf7 0x2744144865d13a5 0x12126fecc1d0576 0x37126ffc64108d6) (w 0x36442434b1d963a 0xac01b82d49b23 0xdec63e83748057 0x2d4e5a9837a98fb))) (q (q (w 0x275a6a0c6ab1a81 0x2e84700c3050e4a 0x32262208c889743 0x27342c3853f139d) (w 0xc144eb8b130a36 0x381639189ce9c07 0x21dc1b94e078a7e 0x1eac5408b1910ef)) (q (w 0x38263448243183a 0x1cd445680f306e9 0xdea705c7630e86 0x3fc0f18bef97de) (w 0x383e2a58e049c1b 0x208a701cb271c05 0x16ec5794e119012 0x1c8c4eb45bb8b7a)))) (q (q (q (w 0x38564e78e13860a 0x11046134e178ab2 0x386634485fa984f 0x144a70bce1711f5) (w 0x19ac6c34e1b9526 0x12026c3c30513ae 0x38762f98ce999d2 0x1cd270fc0f11541)) (q (w 0x5ac710c0f5020a 0xaec57c83949c47 0x50c2358c3e95f3 0x1b942974e258df2) (w 0xd7c1b089c29c4f 0xe4c371861e9c53 0x20c441687d51012 0x36cc30f4e2b8df2))) (q (q (w 0x14bc37286e10726 0x1be40a1846b1c56 0xc1470389d69b67 0x191c6d989cd939a) (w 0x2e844d08e170512 0x15547024e07938a 0x381618289d71c0e 0x157a703c3d7123d)) (q (w 0x4047034e2d8cc6 0x272c2208da11c0f 0x27144e8854b00be 0x50c70a855515ca) (w 0x1b9470289d31c2e 0x2e844d083491306 0x38564e68e01137e 0x2a8a717c2af02d5))))))))) (q (q (q (q (q (q (q (q (w 0x1e42718c2850502 0x2ffa39bc73701fa 0x6f45f94e3395aa 0x1d3c3ea8e3582da) (w 0x20e42784e378286 0x260c1ea89629c73 0x37f615e8dfd047e 0x38dc71dcbf30fc6)) (q (w 0x22f44e387d50f66 0x268470a8e01137e 0x19744e886351742 0x273433189c500be) (w 0x38144e987031c2e 0x1aac05e86d09c7b 0x1f8c142871907fa 0x1bec5f9839307e2))) (q (q (w 0x37f44d040bd8286 0x18d470089bf1742 0x271402f865d13a2 0x38144e987030cc6) (w 0xc9439b43fd9c2e 0x1f443a483fd0666 0x271c0b5816d017a 0x50c70a88bd1382)) (q (w 0x271402f8ba11342 0x384c70b89cd0cc6 0x34e443a89d91c02 0x275c3448e3d10a6) (w 0x19744e88635060a 0x2f670289d30e06 0x1df455687491c75 0x22f44e380bd0eee)))) (q (q (q (w 0x273470a8ba11342 0x17c32e89d10c6a 0x26fc70b8663138a 0x38144e987031c02) (w 0x2ab43bf8e34817b 0x1cde0a187a90f62 0x121c220854b1395 0x2f439b83fd0d9e)) (q (w 0x384c4e78e3d101a 0x19744e289d100be 0x273438186350cc6 0x268470289d31c2a) (w 0x5b205ece171742 0x77e0ef85bd199e 0xd240838ad51921 0x381c70b43fd8286))) (q (q (w 0x274c5ec89c48e6f 0x18d43328d870cde 0x27443f1c0bd1286 0x383c4eb48bd8cd6) (w 0x22f44a14305860a 0x1f1454d8703017a 0x26841a48e171922 0xc144e548bd9742)) (q (w 0x110470148bd917a 0xc144e587370fc6 0x19ac33789d1138a 0x26fc45e89830e06) (w 0x2f605e89431c02 0x1c02182c6db0e19 0x1c744ea4737950e 0xd2460947e3817a))))) (q (q (q (q (w 0x250e2058716917b 0x17945d582a718fd 0x2f432489d49383 0x273612185fa938b) (w 0x2a824e9c249173d 0x1b8c2fb4ad58472 0xc0c30e4ba186e6 0x15ac0c54307860e)) (q (w 0x1d0a0d2c1a50356 0x1cac4ea4c138f46 0x102c38a4c7f817a 0x2a1c2fa4ccf8d6e) (w 0x1cc43f9844a9b0f 0x37f639489ce8e63 0x36da700c4410e89 0x36de05e89d50dea))) (q (q (w 0x380e4498ad706f5 0x19ec5454e058e02 0x4342fa89cb1c0f 0x9241b9837b0dc6) (w 0x224c56b83dd12c6 0x31fc4df88891632 0x383e05e89d50c92 0x1f8e70787e313ad)) (q (w 0x1f8c6db89c50e01 0x31fc4df80bd13aa 0x27161248c4c8fc7 0x2ac6dbc151074d) (w 0x383e19f833918a2 0x274a6bcc5db1af1 0x37f24e9c6f50692 0x1f8e05e89d50fc6)))) (q (q (q (w 0x1b643718d870e01 0x145c37085f29b0f 0xd3c07983769bfb 0x38bc1c94e138486) (w 0x385e0868b049c2b 0x34a2717c4d90e25 0x4c005886706da 0xd2437a8b9e9c6b)) (q (w 0x38f61448db29c77 0x258471fc23b1281 0x38d600a8e349c83 0x20f421a804b1531) (w 0x13245f34a998946 0x28d434e8a1497cf 0x39163948a609c87 0x267a495c92b1909))) (q (q (w 0x29a45138a4b17aa 0x2a4c58c8bce990b 0x95c21a86309c8f 0x2f8a724c5e504ce) (w 0x3fc4834be386ce 0x31c16a4e4b821a 0x1cbc4f940c785a2 0x393e61889f09c9b)) (q (w 0x10d2644c6531911 0x164462b4e5186ca 0xd9415183a49ca7 0x204c17287429cab) (w 0x40c02a816e85cb 0x73e0e7815c9caf 0x23e08e808f036d 0x2bcc0c487070765)))))) (q (q (q (q (q (w 0x146272cc7670f0e 0x187272dc42f0856 0x144a72ec5d90c6e 0xd844304e5f8b0e) (w 0x311c1bc42298452 0x18dc2fa4e6187be 0x39963448e638bb2 0xb5a733cad11375)) (q (w 0x25da734c049009a 0x25e2735c9eb065e 0x25c2736c9ed065e 0x25ca737c9e5065e) (w 0xb62738c9e7065e 0x39d60368e7384ce 0xe8416b807318a1 0x3940e74e699cd2))) (q (q (w 0x73e14f83a481cb 0x1b603684590925 0x14ba73bcad113d1 0xd945dc4d7b9af6) (w 0x1a412f82d89773 0xd945fa4e79867a 0xb4401682d697eb 0x39f611683849cf7)) (q (w 0x39fe14d84170741 0x3a06025804d0749 0x10da741c45d0079 0xe12742c25504c6) (w 0x3a1e2828e850dda 0x387442a86c30c35 0x11042ec8bd91092 0x3a2e6d3881c9d13)))) (q (q (q (w 0xde2746c59b0aed 0x21346cf4e8f8492 0x3a46386889f1042 0xe9a749cad11351) (w 0x1c5274ac04b009a 0x40435f4e978d72 0x9245f68e629d33 0x1ae43894e9b8d1a)) (q (w 0x3a7e41788509d3b 0x2f2a53dca7b0e25 0x364622084e11b22 0x13d42c8810116dd) (w 0x1ab417186789d43 0x14bc41786e69d47 0x187c3b488568dcf 0x1be414682e1046e))) (q (q (w 0x27a23b4c3510bb2 0x3a42752c7230e4a 0x3a7c2fb4ea78882 0x176431d84411c4a) (w 0x10fc2228a8c9d53 0x18ec2ec884e9d57 0x14240ab8532909f 0x2fd60088bf49d5b)) (q (w 0x2f5a656c63b1959 0x4045e94eaf964e 0x3ace17c86a89d63 0x3ad619f806905b1) (w 0x3ade124868d1cc5 0xb5275cc3dd12bd 0x2aa03bc0c700ee 0x11d20accc5102b2))))) (q (q (q (q (w 0x3a045774475809e 0x566375815895df 0x2672628c6611b7d 0x1a2475cc68d1d72) (w 0xa7c3338e689d77 0x19b45cb4e698dd6 0x199c7348b0e972f 0xce40ac4b0f853e)) (q (w 0x11cc5878631067e 0x31ea0acc667053e 0xd8c1d04b0f84be 0x110428b4c7b8802) (w 0x3af6124897a9cd3 0x21ca095c12b10e5 0xa7c6284ebf9d5a 0x3b0e1b388729d83))) (q (q (w 0x9ec42a8df10a5d 0x3b16320846b1be3 0x3b1e2ec863b0be9 0x1f92764c72314e9) (w 0x3b2e51e80150026 0x36ca41fc83f09e1 0x9342fb4ecd8c8e 0xa247664ecf888a)) (q (w 0x1e063c0870c9d9b 0x3b4627086410901 0x2402769c1431b99 0x137c6d64ed587e6) (w 0x202c29786ad0902 0x2124428827b1d8a 0x386c4024ec588d6 0x3b5e13183849c37)))) (q (q (q (w 0x2e6416c83130555 0x384428b42ab80d6 0x13d423584410c3e 0x1ebc1b943138bb2) (w 0x2fcc3ea87949733 0x41c65283928f2b 0xcc415a4ca58692 0x2b4c6644e118c86)) (q (w 0x28f40058eca9db3 0x275605e89d49d97 0x11da238c04f08e1 0x13c23c4477809e) (w 0x38a61ae8e2888f3 0x322a50aca351429 0x35b46ca496f92de 0x1dae023876a946b))) (q (q (w 0x33fa492c5971249 0x19b473a4c8b8bca 0x1b6336806c99ff 0x2c3a5ecc63b17b1) (w 0xdac4404b0f867a 0x32761ab8c9c9103 0x270260ac34b1829 0x3c5fa49c18cbe)) (q (w 0x35b63308e4897eb 0x2c8a017cb97005d 0x24a46bb4b239d02 0x1dce0218772972f) (w 0x36b235fc6410d7d 0x446e94d77885e 0x36b60048df89b2b 0x3a62398c42b0e61))))))) (q (q (q (q (q (q (w 0x1bdc6f84dd38c6e 0x15c638485709be3 0x32d22dfc4d10b7d 0x1be46da4cb5821e) (w 0x2e8e0218ba29b6b 0x16ea6fcc0451c61 0x192c6c845bb89a2 0x38c62158eaa9b23)) (q (w 0x310a724c6411d11 0xd246554c439c5e 0xcae72d832a9957 0xd12717c6411d89) (w 0x1dca1a0c3410146 0x3c6ca4345885e 0x36563268e088ee7 0x5f2704c6f71c5d))) (q (q (w 0x16743884e2f80de 0x43427a8c229cb7 0x194c4d34e758b12 0x2f6e5ed8bd6934f) (w 0xe42744c7ad1b91 0x1cbc52f47cb8f96 0x176439b8cd89d33 0x9041188aa08e6f)) (q (w 0x1d9c3ba814a9d57 0x2ff65498bfc8297 0x35aa753c6971d4d 0xd2c7474d6b86be) (w 0x2cc659888929d8b 0x22b276dc4411bf9 0x11844464edd848e 0x3b8638e89ba9dbf)))) (q (q (q (w 0xa52771c7231375 0x1452772c7350f42 0x1f041bd4ee7820e 0x3bae07f8bc91dd3) (w 0x3bb6388869f07d1 0x3bbe2a3855b08e9 0x3bc63268659143d 0x2552779c34917e5)) (q (w 0x254a77acef10c96 0xcc449f4ef78662 0x3bee3958a709df3 0x1c7453a4efd93e2) (w 0x29c2780ca731dff 0x27c2781ca650d12 0x1c744ce4f058e56 0x3c2638e895a9e0f))) (q (q (w 0x139a785c72513dd 0x41c48844e79036 0x3c3639789949037 0x27ca53cc4f514f1) (w 0x1c8c5304f0f8e4a 0x3c4e3e081689e23 0x26a278ac4411351 0x1c745394f179912)) (q (w 0x3c6e38e89ee9e33 0x37f278ec7b30575 0xe3278fca931632 0x24321c6c3950db2) (w 0x5a21caca43020e 0x153c23a4f21838a 0x9245bb4f238a72 0x28f2793ceb71e4b))))) (q (q (q (q (w 0x1a9a26cc4d90e26 0x33b251ec25704a6 0x2e12794c24316ee 0x90c6768f2b953a) (w 0xca411d82f09e5b 0x3cc60f18aae9e5f 0x3052799c2171c61 0x2cd45ec4f359586)) (q (w 0xae259ac5d908d6 0x31e43804f378486 0x54c2994c798882 0xec24684669e73) (w 0xdea79dc5270c16 0x5341d24f3d8476 0x3d060f28c209e7f 0x14aa609cc130529))) (q (q (w 0x1e741274f4388d6 0x50c67a40038006 0x3cc081873e849f 0x3d1639f88008f3b) (w 0x2f027a3c46b1da1 0x1c9c5384f498882 0x16742d7892a9e97 0x167c51c4f4d8b66)) (q (w 0x3d3e52489390b62 0x291c49b85b314e1 0x293c34f89728b67 0x288c5d58a649ea3) (w 0xaf27a9ca6b14a6 0x297a5ccc6d91732 0x3082687ca711a1e 0x166450a4c2183c6)))) (q (q (q (w 0x193466c4f558b52 0x17d27acc68d1eaf 0x1b547ac4f5b8c9a 0x28fc6448a4e9eb3) (w 0x2aec6034f5d9436 0xddc5128a1d0f8e 0x1b5c36c81071912 0xdda603ca670486)) (q (w 0x90c3268689153e 0xdca7afc6d50db2 0x3d8612186d915ae 0x2e627b1c77f02d5) (w 0x3d9e11d8f65865a 0x3da633286631295 0x3dae332865d12a9 0x225c7a484411815))) (q (q (w 0x252c4ad89551dea 0x302e36b86d5129e 0x1da77ac6d71dcd 0x3db62f28d6d005e) (w 0x28527b7ca9b0be5 0x3d227b8c59d0b5e 0x19847b64f73959e 0x2e966b68ba49eeb)) (q (w 0x24aa7bbcf731921 0x1bec52a4f798b32 0x1bec4974f7b9376 0x41c7af4f7d923a) (w 0x25044da89af1ebf 0x3e0639780169eff 0x24d27c1c72f1261 0xdca7c2c91d0df2)))))) (q (q (q (q (q (w 0x136453f4a9f953e 0x2ae26c80aa94ff 0x7da563c4d9158d 0x136454841f789b2) (w 0x2c8e26c8b229523 0x2d6a5aac4d916a9 0x13642094b5b89b2 0x311626c8c448827)) (q (w 0x5218ac4d90629 0x1364009401589b2 0x2e26c800a8027 0x38d25c6c4d91719) (w 0x13647074e3589b2 0x2c6e26c8b1a9c1f 0x29d20acc4d902b1 0x318449e44d99e22))) (q (q (w 0x1bdc5364f119896 0x293437d89b29f0f 0x3e2e29c854b1f13 0x25e27c6c6f71361) (w 0x29524bcc9730dee 0x1bec5284f8f9f0e 0x1be47c64f91936e 0x293c37b8a629f1b)) (q (w 0x3e5637b8a4c9f27 0x1bdc4a84f9794b6 0x1bec5274f9992ae 0x1bec50d4f9b936a) (w 0x1bdc50d4f9d9352 0x24d27d0ca211f3f 0x25aa7d1c92f0dee 0x277c50f8f5907ba)))) (q (q (q (w 0xf744ba4fa5944a 0xdcc54e8fa49f4f 0x3e9636c8a1f0486 0x2e643e286cb19bd) (w 0x1b5436c824306e6 0x1bdc4f64cdf80be 0x3e347c84fa993ce 0x298c37c89b49f1b)) (q (w 0x2a6c2bc8ce09f23 0x324412187c51846 0x286450f8a25020e 0x3eae36b86d50db2) (w 0x306c0f183e71265 0x90c7888a67072a 0x2e621cac1610db2 0x3eac02f83950662))) (q (q (w 0x3eb65748422872b 0x1a7c5a1cb431845 0x1b645228a6d020e 0x3d445a14faf8dae) (w 0x1bdc51f8a55020e 0x1b5c36c89791f5e 0x1b646104b438bda 0x25c41f3892c9843)) (q (w 0x25d27d8ca491f5f 0x32247c94fb39676 0x1be45224fb59f42 0x1be44dd4fb7935e) (w 0xf744b84fb994da 0x90c5cc832d1f77 0xae27deca491486 0x5ac1c583dd1e22))))) (q (q (q (q (w 0x299c4da877f0e92 0x324464487c70f8a 0x3e9402f8fbd020e 0x1d7a1c5c41d0db2) (w 0x15547cb4d0b9a16 0x1bdc51f4fbd8a86 0x2e627e0ca451f7f 0x254a7e1c23b0652)) (q (w 0x19346704fc58e5e 0x3f1e3918a4899c3 0x3df27e4c6f91365 0x295a7becf7b07be) (w 0x3f365378fcb8dee 0x3eba7e7c3e712e1 0xdcc52180ff0492 0x3ebe36c8c9106ea))) (q (q (w 0x3f4652085ad1259 0x3da450e854b1f55 0x1c0c31a8ae50cc6 0x14fc50e4fd38e5e) (w 0x1cbc7e98fbd1f42 0x17c1218b989f7b 0x2e664a98ef714b2 0x25527e9c395129d)) (q (w 0x2aec7e98f49072a 0x2e642a58faf0f8e 0x18d436b866515ca 0x3ef423d872f0e06) (w 0x14fc7e54fd38e16 0x3e5a7eaca6114de 0x3eca7ebc5390a96 0x308c02f85791f86)))) (q (q (q (w 0x1b645208953020e 0x17c7e14fb38dae 0x3ecc29f8b431f32 0x1c2c7de87030c6a) (w 0x2d0e3978fd31fae 0x3ece5208f4914b1 0x14fc7e08fb51f31 0x3ebc3e38abb1f66)) (q (w 0x3ef423d86d71686 0x1cbc7e98fd70e16 0x3f047a48f929687 0x1f1c55d8fb30a7e) (w 0x3f5c5a18dcb1f5e 0x1b5c3858fbd1fa6 0x1c945124b438e5e 0x256a7dac6631f67))) (q (q (w 0x2e642a58725072a 0x199457286631f6a 0x1c0c31a872f1686 0x1c947c38d0e872b) (w 0x1bfc3978b43072a 0x29a46448a4a872b 0x3d844294b4392ba 0x1b5452182430bea)) (q (w 0x2e665218a490d12 0xe547b487231f49 0x3d86381866315ca 0x17c1218f6512fd) (w 0x27cc4ae8a6907ba 0x27ac5688f9a9ecb 0x251437d8d609f0f 0x3d947c38cdf12a2)))))))) (q (q (q (q (q (q (q (w 0x1c8c4ad4d618c6a 0x3b247c38cdf1ecb 0x3d8429c8d610c6a 0x1c0c1ca866515ca) (w 0x27ac64489e49ac3 0x1ffc3cb83870716 0x253a1c5cc83085a 0x2aec1c58f6b1e92)) (q (w 0x1b5c7d787c71016 0x18641ca86350dfe 0x14a43328ae51ec2 0x17140b08d610abe) (w 0xe2e38587030cc6 0x41c6118587180d 0x35841c58c0b1732 0x1b643328ae50cc6))) (q (q (w 0x171438186350dae 0x2f645938f488717 0x29bc5348a4b0abf 0x289c337895c8f2f) (w 0x25746e587968fff 0x1c8c4f847978dae 0x30e42e78c1e9733 0x1b644ae85cf80be)) (q (w 0x2efa603ca4b020e 0x372c3cb8a690d1a 0x150c5138c07055a 0x29bc37b8a570a72) (w 0x1e5e1c5839513e6 0x27944ef81070b9d 0x25147d485390a86 0x173e1c583950db2)))) (q (q (q (w 0x301e2a785391f41 0x16246b0c3df1f45 0x173c7e081071872 0x3a4a603c38b180e) (w 0x150c749ca210df2 0x173c3cb838b180e 0x3b2636c8f40980f 0x14e47cc805f1ac2)) (q (w 0x301e60385cf0716 0x3e1408385891871 0x301c1ef8ad11f6e 0x173e2e787970716) (w 0xe2c1ca8e9313bd 0x1e5c2e787030cde 0x27947b98fae980f 0x1b5c7d489eb0a72))) (q (q (w 0x173c6e5838b072a 0x92454f4d61980e 0x3e4c1ee89790d1a 0x3e42749c6d50db2) (w 0x2aec5688fb71e92 0x3a4c29c8faf0f8e 0x173c6e58c071ac2 0x1c0c31a86d70f2e)) (q (w 0x161c61c45cf8716 0x1c8c7c74797820e 0x292a603c38b0b9e 0x27926b0ca750f2e) (w 0x3eda749c9f10f2e 0x3a4c5688fb90f2e 0xe5460385391ac2 0x2d0a1c5c5cf0716))))) (q (q (q (q (w 0x173e5308a270a96 0x1e5e7c5854b1ced 0x1c2c31a8fab1ed1 0x2b9433185cf0f2e) (w 0x1c0c1ca838b0cca 0x27947ac8fba9687 0x2a6c5a18f49129e 0x3ebc3e387c51576)) (q (w 0xe5436b8f870f2e 0x199457286630b9e 0x28723cbc38b0e06 0x152c4a98a5919be) (w 0x199457286630c6a 0x27aa5a1c38b0e06 0x301e4f889e51ebe 0x292266fcf7f1ef5))) (q (q (w 0x337a6b0ca671912 0x3d7437d8c0715a2 0xe543cb8b431816 0x199457286630b9e) (w 0x29022e7c38b0e06 0x254c52c8a1d1912 0x198c2e7853f0a72 0xe2c381866515ca)) (q (w 0x1e5e5688f8c8b9f 0x173c7ea83951f52 0x2b444d94b438716 0x27a452d86f9180f) (w 0x173c7ea8b430a7e 0x26ba1c5c3950716 0x297a1caca3f0df6 0x1cac53945cf8e4a)))) (q (q (q (w 0x302e4f9838b1687 0x297266fc72f13dd 0xe2c4f78e778e5e 0x27a27a0c7291d27) (w 0x3a4c7a08f5f8e56 0x3b0e1b28ec29e83 0x3d2e4f78f4b14b9 0x27c27b0c3630ddd)) (q (w 0x27a27b5c72d0e3e 0x3dae7b58a5f0e42 0x252a7bfc13702d9 0x168450a4f878caa) (w 0x31dc4ea4f918b6a 0xfc40bf83bd1596 0x1a7c38b871b12f6 0x1b4c36c8a8b1c86))) (q (q (w 0x3e961e989d498ef 0x840d08937192a 0xfc411d82f70846 0xcc42b2871712f6) (w 0x349433d8e430d3e 0x15e43888d371782 0x282c51986d71872 0x1f1c55d877f020e)) (q (w 0x2a243f587c50f76 0xe2c63b8a471922 0xe2c4f789590db2 0x3d6a69bcf411816) (w 0xdcc33d87c51536 0x3eae36a86d91516 0x3b9c2bc86d519c1 0x2a6c36b87c71576)))))) (q (q (q (q (q (w 0x291c08383770f8a 0x2dd436c8a651f56 0x25647a0836f1a6e 0xa8c5774ce18716) (w 0x3b9e3928a709a6f 0x33861c589ef19c2 0x1c744f84faf8e56 0x1bcc29a89e69f6b)) (q (w 0x136c69e86d09f73 0x1c442ea867b0d3e 0x1f142bc81d7102e 0x27ac6488c391836) (w 0x14f44ef805f1912 0x1b6438986ab0cae 0x279408386f313ce 0xd8c5af4fb99f72))) (q (q (w 0x3ebc7dc8fb496bf 0x302e6708f411816 0x302c7d7c72b1289 0x2e547214c0b99c2) (w 0x11541388b6d006e 0x32842f28b930cbe 0x3d6409b8a651bf6 0x1dfc3a48a9b02d2)) (q (w 0x3fc0f287c70f8a 0x24dc11d832d1596 0x1b641ee83df12f6 0x102437b8a6b06de) (w 0x29cc60586fb1372 0x1c8c5384ca18716 0x37ee52e838b19c3 0x37ea7dcc72314b9)))) (q (q (q (w 0xe2c52e8a531942 0xe2c29b8a469943 0xf7c76489369bf7 0x288c02f8ce10716) (w 0x302c5238ca11bf6 0x24da650c38b14ba 0x30e42c48dfb87be 0xe2c7ddcce11d93)) (q (w 0x29746508c0b020e 0x1a743884ca18716 0x301a7e1c5af1f7b 0x328437a8c0b0e52) (w 0x3f5656889b69fa7 0x3f5e00980150865 0x3f66230845b10ce 0x5a650ce451941))) (q (q (w 0x3f6e009800b002a 0x4e2650cfd31941 0xf1c4bd89d5065a 0x1604388867b0d3e) (w 0x282c5198c390af2 0x3f4e083838b11ca 0x1c5c37c84091371 0x3f4c49b4fdd94d6)) (q (w 0x29c463b8a4707be 0x32fa7e9c38b14e6 0x1bcc52b865f08e6 0x25fa65fcbc50bca) (w 0x196c02f83dd1ece 0x3f4c53a8cbf144e 0x3d9e5688c5e997f 0x64a7dec5a91f79))))) (q (q (q (q (w 0x357c2bb8fdf81d6 0x17944d685990a0e 0x10242068403136e 0xf7c7de8f670e2e) (w 0x399c4d6c6f50de2 0x32fe7e98cbf0dea 0x1f1454d8f59177d 0x14d4525810706ee)) (q (w 0x29a4379824314ae 0xe2c36c8a7314ea 0x2efe6058ca1197e 0x399e37d8ad11371) (w 0x14f45114fd38716 0x14d45238c891fc3 0xe2c5328fd314a6 0x14f44d44fe3997e))) (q (q (w 0x10244da89af1912 0x1bd47b385350e2e 0x302c65f8bbf1fc6 0x29cc5dfc71d1942) (w 0x14d45294cbf8716 0xe2c5238fd31fc7 0x285428385769fa7 0x308a7f2c5d509d6)) (q (w 0xecc0bf8fe50af2 0x2ae452987bf0fae 0x26e44ea8ac70df6 0x1024201840b16b6) (w 0x1b4c36c871707e2 0x239c7e981070dae 0x302c6508cbf0716 0x358c6054bbf977e)))) (q (q (q (w 0xe2c5df895912ba 0x302e1b38e50977f 0x29ca650c5090ddd 0x2aa65fc38b1c8a) (w 0x3d347a74d638536 0x302c6284e518a1a 0x192450f4f4f853e 0xd8c1d44fd38caa)) (q (w 0x16bc7ed4fe78822 0x3fae54e85f89fd3 0x17945c88f4f0ddd 0x399c5294fed8cc2) (w 0x3d9c7f7c38b1ccf 0x3f7a7f8cf41197e 0xf1c38d871703a2 0x17947e186ef142a))) (q (q (w 0x2f427efc3df0a02 0x192c1ee897b0492 0xdd43e28a9b0daa 0x14dc5118fdf14ca) (w 0x1b641ef893701fe 0x29741c58ce10716 0x3fc47a08cbf0716 0x18c473d8c0a97a3)) (q (w 0x2f427f8c6eb053e 0x2f4437a8c070e52 0x29aa5e8cf41197e 0x29427f9ca530dee) (w 0x3fce7f986f10de6 0x3d045e8838b1fb9 0x1bd47ea4ff5997e 0x3fd43788cbf1e82))))))) (q (q (q (q (q (q (w 0x3eec7494bd197a2 0x2f44523810714ba 0x301c3948bd18716 0x3d045e886f5197e) (w 0x32fe4258a7297a3 0x24ea749cbc514e5 0x1dfc0b481e307a6 0x292c0838c910f8e)) (q (w 0xd8c1d481370a6a 0x2efc14f8bd10db2 0xe2c53986f314ae 0x15dc0c88eec9e83) (w 0x18547658d6d0a0e 0x29a433085e50d3a 0x1c4429e8a271e92 0x15e455d8bc10876))) (q (q (w 0x41c6488c390f8e 0x1b647a085351496 0xa7c5e8836f0dae 0x1bcc52b89f3177e) (w 0x2f42765c38b14e6 0x29cc3798a570a6a 0x33f43174f418716 0x3d2453486610bca)) (q (w 0x1f1c55d853d144e 0x3b2c7a08a4b1922 0xa7c5e886d70db2 0x29cc3798a57177e) (w 0x4640954cfd8716 0x1a9c25d85d48257 0xb3a765c3e714fe 0x308417c82fd00a2)))) (q (q (q (w 0x31447658937152a 0x1c5c20b854908ea 0xa7c1b785a51516 0xe2c4738bd1177e) (w 0x308638b8cfc85f3 0xc5454a82fd05a5 0x1cc27685d50402 0x239c622829f0cce)) (q (w 0x31445324ecb8e22 0x1b5c51184751e92 0x2aec6108ecb0716 0x324461c87c70af2) (w 0x1b6417c8a47020e 0x33f45df829f06de 0xbe61c589ef17a2 0x15ac17281810b29))) (q (q (w 0x2aec1d883b31a4a 0x1efc3e38c390fae 0x41c64889d5015a 0xfc42088c45106a) (w 0x14d438b86fd148e 0x239447382f90a52 0x1b4c36c8a331416 0x18642e2838b0dae)) (q (w 0x2f4467e870b070e 0xbe639589e685cb 0x1bf63798bd10a6a 0x279241ac6f305f1) (w 0x3d3c6504c218e56 0x179430a82671ada 0x3d244f5829f0cc2 0x2f0421d872b13be))))) (q (q (q (q (w 0x308464887c71576 0xb9437e88350a7a 0x2efc5e886d70db2 0x1bf677389ee85cb) (w 0x18ba61cc2e50716 0x30e223cc63308f2 0x30e41728fb50e56 0x1bec7f18bd085cb)) (q (w 0x30e61c582e51372 0x2f4461c853518bd 0x141c5fc4c3985ca 0x3ef45748a15071a) (w 0x294c389862b1dce 0x2ab45e8838b0df6 0x9f436c8c910f7e 0x1b5c7a48fe0871b))) (q (q (w 0xe2c4dc86fb14a6 0x15dc0758d5e8c57 0x3ef450a8f6d0a0e 0x3bd42bc872514e2) (w 0x19842f2838d0a7a 0x1f1c55d862b14ca 0x291c37d8c9114a6 0x2efc36c89ef1372)) (q (w 0xb9465f816117a2 0x268a1c6cc390716 0xb9437a862b8e56 0x2f7c74942e5871a) (w 0x29ac37c89b9071b 0xe325fcc38b05ca 0x1bc437a89b70716 0x3fba172c2e517f2)))) (q (q (q (w 0x2f441c58a730a6a 0x2b8c7f2438d85ca 0xfc42018b5b13aa 0x2aec77a85790e2e) (w 0x32443df87c70fae 0x19842f28c3d158e 0x399c47386d30db2 0x2f4453982e5177e)) (q (w 0x2b1e1c5838d148e 0x288c5638f7714c9 0xe345238e670a7a 0xe2c53986d70db2) (w 0x29cc7ee82e517a2 0x3dd21c5c2e50716 0xe3614f8be302b2 0x289c36b86d91eed))) (q (q (w 0x23bc0ac838d14d2 0x2f140b086f314ae 0x2efc172838b1096 0x5647a08a4a82b3) (w 0x26bc7bb89b482b3 0x1b5c36c8535135a 0x3d9c568853d1352 0xb941c586f502b2)) (q (w 0x5645688ee117a2 0x5661c586f505ca 0x90c220865316f1 0x1b645248a67144a) (w 0x56448a42e58daa 0x90c2208b788717 0x25745348a4b144e 0x154c31a86d50db2)))))) (q (q (q (q (q (w 0x151c7e68ae50ab6 0x32e21c6c7030716 0x29ca425c6d50ca6 0x370c7e6438d871a) (w 0x26b42a3838a935b 0x26b6330802e8717 0x3fc4015831502f9 0x1ac14f83a7074a)) (q (w 0xe341c58a728057 0xe363978a608717 0x244a563c72f1215 0x2f160ac8bbf8e4a) (w 0x2aa172c2e512b5 0x564563407180e2 0x1b5436c8b7897a3 0x90c5fcc44116f3))) (q (q (w 0x29645208a1d1873 0x2f442a9872f12a6 0x1c0c331865d0c6a 0x154c5fc89e4987b) (w 0x277c121815911fa 0x198c61e894513d6 0x30f638186350cba 0x23f25e8c54717a1)) (q (w 0x1bdc4874cbf8a8e 0x1cbc7cb4cfd9212 0x32fc5e88e939f52 0x2f460ac8c3d1d26) (w 0x212c2fa8e07120d 0x2a6c2aa89030ca6 0x1b5436c83730f8a 0x2b944868c6b02b2)))) (q (q (q (w 0x30f62ac815911e6 0x1c941724bc5978a 0x2f1457285550aa6 0x23f2172cbd1187a) (w 0x2f440ac82e50ab2 0xb942ac8cfc85cb 0x108a172cbd102b2 0x14fc1724b099612)) (q (w 0x31145aa42e597a2 0x2d142f94bc59d02 0x1f1455d8a9b0a26 0x2f4636b86d50f8e) (w 0x33f42ac8dc31d25 0x23c261ec1591b86 0x92472588f507ce 0x244c5e88b7906ea))) (q (q (w 0x14fc220890b0e4e 0x1c0c31a866f1206 0x1b6447e890d120e 0x30f429c8dcb02b2) (w 0xb961728c3d0a8e 0x3b9a393c2a30c61 0x25643978a5d18ee 0x30f632c8a2297a3)) (q (w 0x136c27686ab0da2 0x1c442ea87130cf6 0x1f1440b8a150b32 0x4346844c779f7a) (w 0x31dc5c58ab912f6 0x105c62289d503ee 0x239c19887170822 0x1cbc52e81591222))))) (q (q (q (q (w 0x31de61b89d483ef 0x2f4452381f71dcd 0x155c51141f792b2 0x291c3268b790882) (w 0x29740ac89111f56 0x7dc5ba8a650e5e 0xe2c773836f12b2 0x29720fbc2e513de)) (q (w 0x2f463978b798a82 0x2c3c19e8b6110e5 0x32fe35b847896c3 0xa7c5e280ab0dd6) (w 0x12c4010874c99fb 0xbdc2fc83f507ee 0x1f5c3dd8a9b0766 0x1b4c36c87bf0f8a))) (q (q (w 0x111c64a40218daa 0x1f7442687bb0bf2 0x2a8a3eec6d50fb6 0xedc1fa83f705c2) (w 0x43c07d87dd0766 0x2ed42b2802106f2 0x6dc0bf83d313aa 0x1b4c36c81991f22)) (q (w 0x864728a0b1466 0x25ec330824914c9 0x33f40378b61018e 0xa7c4738151029a) (w 0x3af453240c7845a 0x3b0c62289ad161e 0x31c1d283a70dd6 0x3032063c29f11ce)))) (q (q (q (w 0x299431a80ef0d1a 0x291c511817d12f6 0x81c5b089ad0056 0xd9c2a6855700de) (w 0xe9467e86eb1d86 0x294c47386d51702 0x24da369cff3053e 0x2bfc086807f0042)) (q (w 0x192c3468441181a 0x288c23a8c5114ca 0x15342ab8171148e 0x81c5b0897b065e) (w 0x53467e80ad00de 0x239c36a86d302a2 0x3fcc063829f14a6 0x1cbc52e81591222))) (q (q (w 0x138470e40219dce 0x4740888872818f 0x1f760fd817d0da7 0x27bc0fb8bd10041) (w 0xe2c0ac82e51222 0x31ac5fc890c8043 0x5643818ae50c6a 0x14e42a189071206)) (q (w 0x1be437d890f1212 0x25420fbc15911f2 0x1c4a172c9410df6 0x396c7f44aa38c4e) (w 0x36fa57fca8b0e22 0x3bc461c4b0f8cba 0x3e741ca89f71f36 0xb942ad8eef0aa6)))))))))) (q (q (q (q (q (w 0x7dc2a381f71f1a 0x1ff20fbc38b0042 0x27de0058013002a 0x24220fbcdc303ed) (w 0x2aa5c0c8f90df6 0x4c43c4bd183f6 0x23e437c890e97f3 0x7dc7c68547121f)) (q (w 0x18520fbc02102b2 0x9845a44c3988a6 0x99c12b88729693 0x2de40fb8cde99fb) (w 0x844dc86fb14a6 0x860fb81591222 0x32140fbc3df1275 0x90c2fb88511576))) (q (q (w 0x289c525895d0882 0x29841b786d514d2 0x370c31a86630ab2 0x24542a98ae50e06) (w 0x156426c4b7982b2 0x56448a8b7909b3 0x3216391891296f3 0x2e02684c0c1036d)) (q (w 0x2e060ac8b7915a2 0x36fe0ac86d91cc1 0x1b5c29f8e5f1215 0x36fc4898539120e) (w 0x214c4288ad71576 0x31ac481884b0882 0x1c0c332866311e6 0x24345c08539120e)))) (q (q (q (w 0x3df25c0cae502b2 0x214455d8517021a 0xe5422082431096 0x2b447cd8f9d05ca) (w 0x1c2c3818dc30cc6 0x2de42a98ae50dae 0x1c8c7c442e59702 0x2de42ac8ad11ef6)) (q (w 0x121a172c2e51702 0x151c172439589b6 0x151c7e642e59702 0x243c568884b922a) (w 0x212a487c15905ca 0x243c2a381590f2e 0x2aa172c02105ca 0x185a3cbc20503ea))) (q (q (w 0x212e230826d84da 0x3b0c43982a30741 0xa7c70782d6921f 0x2e060868dfa96f3) (w 0x31ae0108ad10715 0x1a4e349808505ed 0x841c58fdf148d 0xb944dc86fb14a6)) (q (w 0x845c08ec88717 0x1bec529854114ba 0xb940ac89111372 0x291a1c5cc6b0716) (w 0xde26dfca530a76 0x209c56b83dd1d7a 0x8436b86d90a2e 0x288c2208b8105ca))))) (w 0x26e437d8dbf15fa 0x841c58a6518d6 0xe2e0ac82e51222 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338767792904755849467804898082820),(5,14631403653),(9,14631403667),(10,14631403683),(11,1008895386771816544),(16,105561170305077),(20,130868728892618215167950853),(21,574474000446768715825461379205),(23,8560320698772056490117),(48,9740061028098951421956),(49,9740205143287027277828),(50,9740205152083120300036),(54,8449545644995675234437),(56,7416374830838089588870),(59,70125076996477583451422852),(60,900812294115631236),(61,900812294652502148),(62,900812294652559497),(71,66498483964537087903080581),(78,14942214005766452543494),(85,95668115996806),(94,16711630906),(99,267426484283635828720778395716),(109,130869245464505973024653331),(110,963857191877664917),(114,117658147291287),(149,9150544416351546679416),(156,9866139701226494640779349021149481066978768789510),(164,10256632915856673923090),(165,1744480360882367976155257424183302),(172,7986389017),(173,819742003801809042),(174,963857191877664914),(175,963870386419851410),(210,5760902543149836466032835997876236),(221,10330325317109160247304),(231,1040432131183288470),(239,292183168932578180672694435848),(251,139654956851228),(263,1008911880453062808),(265,860289793879400594),(271,124825206662251983023669283),(275,126456052408487),(276,7084364974254520827968),(286,3457018417210073632517848702781493931560738841),(295,35666521794940442994188313),(310,8707894651363544899717),(313,1026919682631073957),(317,3383639),(328,10846928735012546469922),(329,10847144907794660253730),(330,10847144912193109418018),(339,1076460377775333538),(340,1035923583082487970),(341,41376927457355189521493255825501921413),(370,136897251696693),(380,117660630065238),(386,1711436585126092892),(387,108203214755541699262816303),(392,102266461061291),(393,2393581855892634958362446972370964),(394,105015240040582),(395,16040902833),(396,123159329734856),(398,140200484659367),(401,27038940035551093305113510616247447296829231792132),(405,3791270979592536053018604915250385118984011782),(416,105564995944616),(418,25692736069540179337207812),(425,14499438109751106387972),(426,463926290647719977),(436,986391134744920196),(440,160950945412883540674370338836),(453,1139537707371782197),(454,17047486529),(458,12102005421855090442248),(463,855784545857069206),(509,119686534117683002794442758),(510,3210116305033915211784),(521,1148522920890466438),(522,1535757713060167700),(534,179227241136199),(537,887298196832829572),(538,109412279795844),(539,950348591616016516),(540,1022406185653944452),(549,11953868503918762827780),(550,11953940561512800755716),(551,11953940565911115702276),(561,1026937276964864197),(562,954875284611965060),(563,1026932878649892996),(566,7261909810680061145035885890830374),(567,179227241021511),(568,15436677319),(570,14362935495),(571,15436792007),(572,8781690634858845773990),(590,14942340130748496445506),(591,923326993851793540),(593,986377388634980484),(594,900808995714924616),(618,114912656949392),(619,774708206148550700),(620,139654890201241),(625,99135754568056224639754248),(627,14462679743887837822992),(631,140203705983159),(632,1576312652513886238),(639,20741383209188952404685426699574670144533995710796372646166534),(648,7221379649562506696173300260044821),(687,267426182052122370021991555097),(696,124834135071054884078067732),(729,9150580424255361155100),(732,9298154428528259072029),(733,2150175607069896720337866078683142),(735,8032096675049588280127517135863814),(736,1576312102422495262),(737,1648378493627318318),(741,93393098625440303915671572),(743,138553498271809),(753,2150187987981889525463080228667396),(757,126459139874978),(760,3791275063645512537353416850561782706618810372),(777,8707903660212067082409),(789,105565331071030),(796,13134626772667739963428),(828,126941712560545388294848554),(841,11068393247788337758237),(855,11990680904179520684036),(858,756693807639068712),(860,16040902830),(861,17047609518),(862,76171514163677233965932569),(863,3800484190580992712724),(864,1008923978503487561),(873,9150314730021503279224),(883,302093036513265115335368261654),(894,138555109671032),(909,139102919499930),(915,8560329705973257527459),(920,207996898847158477818741964804),(921,14352044320389790793794),(922,14499438098204019703812),(923,299617156803705809000378769449),(924,1825580282690812405835944039596036),(925,2515281263158786803703400460992540),(926,126033652970105136648265733),(927,15089733908562725355524),(928,15089787958356128956422),(929,14610172612439680614406),(930,36573843421020160293896212),(931,93394131737694472273362980),(932,3481897),(933,3514653),(934,1582216129874555527191914881269764),(935,3547417),(936,193140408490553001469529890820),(938,3252489),(939,3318025),(940,3350793),(941,14315015690164528848900),(942,3219725),(944,75264229462672993280139416),(945,14462598659850004201478),(946,124824616366432827151122451),(947,14794640053176776130566),(948,257522661737771761182796259363),(949,3763523139640452431888),(950,128451984121095870547787811),(951,15385134061506068627506),(952,15532708014095745040434),(953,7896030721796641939608),(957,3449113),(959,3514649),(960,1607853794636169308),(961,3219739),(962,15237560108916392214578),(966,14499618272979467206722),(967,3547421),(968,1947304459941199242945950717706246),(970,2474746155116667824822939088732185),(971,869290396399902854),(972,3481929),(973,3252517),(974,123615100264523036400721926),(975,3186983),(977,3252519),(979,3350823),(982,3449129),(983,2531625),(985,3547433),(987,3416365),(989,3481901),(990,3547437),(992,2531609),(993,2629913),(996,238047958835220),(997,10367601628269349584918),(999,3449143),(1002,3547447),(1003,3383611),(1004,3416379),(1006,614067226774209781192432091256),(1009,837725059920863261),(1010,139648849559684),(1014,17114341535),(1015,1535763211222384672),(1016,3219781),(1018,3252551),(1019,3252549),(1022,1026909785281298532),(1023,1144051210186719272),(1027,3449161),(1028,3481959),(1029,3514697),(1031,206718655995932),(1032,1062977070777532579),(1033,14610298737421724516418),(1034,89464347790447414392070149),(1035,3481969),(1036,15053020595190753755202),(1037,9150269673679700271125),(1039,257522660409556646080314417160),(1040,3449173),(1042,187470289600532),(1044,1387155418031357977),(1045,35666780080896418228256788),(1047,3514711),(1049,729668911339962396),(1050,117660630065271),(1054,963859390498111574),(1055,1837521430901375006),(1057,3514721),(1058,954852191243370580),(1059,1693419988264230953),(1061,8707894651364685750405),(1062,3449189),(1063,108203214751036999385817126),(1066,3383655),(1068,3449191),(1069,810737003167514676),(1070,2941271),(1072,864780198695960640),(1075,14631403655),(1080,819744202422255670),(1081,1116981777828708472),(1083,107605761626497342771732516),(1084,729666712316706840),(1085,1134996176338190460),(1086,12617996332616766644249),(1087,544758000333823975430472908932),(1088,66498779234051551420006532),(1089,11437512784544503603222),(1090,8412471988114417819676),(1093,3449209),(1094,990909029164671124),(1098,527417468764034219185229938824),(1099,1026913082406707240),(1101,3416445),(1102,62870636635070970534658181),(1104,9187509997279993208996),(1106,1067470223769706644),(1110,14647012061241271173124),(1118,11438129791437348708377),(1119,837765198806908986),(1123,15237870857287794835478),(1128,17113669695),(1130,2548021),(1152,4353710854812477866004),(1159,74961924067653606957940856),(1170,123709756711066),(1173,119860458913820),(1185,17114341551),(1188,12949965645805820968966),(1204,554626153516774707917492453380),(1207,119860459044908),(1212,1035945573583085612),(1220,94912114086816707875545129),(1223,119860459110452),(1235,89464237222574612355031048),(1238,8523427210624637386885),(1248,69823915659915026832359586),(1249,837758600931737658),(1250,37782916828106975730901037),(1252,1607835650211070020),(1254,107598382910851808959569961),(1257,4464580495727986647085),(1258,12483231802),(1262,797232803100295327),(1265,119860459208768),(1275,125358956970084),(1278,70126147164364328548991108),(1280,75264155698213596261810308),(1282,89464347821972611783745544),(1284,11474406286437630132246),(1286,12544200348022356475909),(1288,1582191373794258791633498526580740),(1290,136354073247864),(1301,954858789118541908),(1306,106106362101788),(1308,138553096503420),(1310,1067465273215590563),(1339,1878047778421514265),(1340,103367511400512091415044121),(1341,140203169145015),(1342,7379512873936181411912),(1343,1013405584475791494),(1344,3416373),(1345,3088693),(1346,140203706032315),(1347,3088741),(1348,3449141),(1349,139104060448981),(1350,2150158270771006118228631549427716),(1351,864796144299327633),(1352,139104060465377),(1353,3416405),(1354,9408699765738094035100),(1355,169328482099220),(1356,986377388634964054),(1357,3481957),(1358,2924853),(1359,32644834507279761295163428),(1360,14647012050793696116740),(1361,140203370799271),(1362,25942680003081725013854013281011702741382419578886),(1363,453139857702033824449130864660),(1364,126459139874981),(1365,1026915284316102803),(1366,3383607),(1367,26296534919090384597680153),(1368,2941285),(1369,124259512238227),(1370,3088695),(1371,2924865),(1372,169328750534676),(1373,3514709),(1374,37783433354950488090910740),(1375,1121506268646391880),(1376,1387164214258737193),(1377,169882667630696),(1378,118211795796118),(1379,123155503390744),(1380,1387164214124494893),(1381,1387137825644060713),(1382,1062976521021759651),(1383,2793781),(1384,17114341559),(1385,2793753),(1386,982954919004746136508650536964),(1387,3547445),(1388,13577744951052738560048),(1389,990912328639176863),(1390,1071983720276500646),(1391,124259109585043),(1392,104465887043734),(1393,11585253403306211369010),(1394,16711999717),(1395,1049464621353025701),(1396,2089023),(1397,125908175700131),(1398,1044961021927252132),(1399,7896030720147173081234),(1400,138554371711148),(1401,2150158270771006118235229424582662),(1402,292172589650934328110566522900),(1403,115460667646115),(1404,2393581843499448031193139580682248),(1405,10957897434779428896790),(1406,110511187230806),(1407,139104060350560),(1408,7859114700806403817619),(1409,110511187230804),(1410,4464580490782332067860),(1411,1697903794266341396),(1412,1391648023146528800),(1413,7121258459103539544200),(1414,2531629),(1415,1121523316177813670),(1416,14020088513050138288157),(1417,1531271707766587412),(1418,17114341563),(1419,574473093641755076055350182020),(1420,3416421),(1421,869292046204256390),(1422,25692367184208747146018841),(1423,8560158545546373832840),(1424,100616656674966),(1425,824256599149428880),(1426,869295345141883030),(1427,2924885),(1428,11437512784544503603238),(1429,257522057164172478927826354196),(1430,140203706032311),(1431,1387138925356941332),(1432,1697886199932551188),(1433,8560320698775009566884),(1434,2393591759715254546336093397655590),(1435,3088681),(1436,88521357598816),(1437,139103590645933),(1438,8560329682331811217544),(1439,16980222149),(1440,1148518522240098454),(1441,17047683137),(1442,16979435613),(1443,176475173322772),(1444,9335097462319832473769),(1445,9335097462319832539309),(1446,1062977070912282820),(1447,196266382622740),(1448,1535756613347213332),(1449,3136315825087020564500),(1450,57430728741759516167766150),(1451,25692182716768009245106198),(1452,1044931881915932808),(1453,1148524020670529670),(1454,138549739921448),(1455,140200283398294),(1456,614070551762994123787824332920),(1457,12886458432),(1458,9408695258839394877584),(1459,1031423832416919700),(1460,16711753897),(1461,1040449725517078678),(1462,8707908163813708046537),(1463,37783433354950489835978772),(1464,1076487866035806344),(1465,725165861937872960),(1466,9150611980239077974053),(1467,196266382737444),(1468,574474000815766656490729963654),(1469,28412966877252667945926681),(1470,12101532526851584983057),(1471,12618104422856248696854),(1473,29319661151889998012088345),(1474,169328750534692),(1475,105563586240540),(1476,138548935073820),(1477,1387141124380270633),(1478,69822587350213885338714246),(1479,124259244089522),(1480,8560320698775009304709),(1481,1040457422299799716),(1482,1139531116543770772),(1483,386269332112014665571836854288),(1484,138551350796352),(1485,193137688850243785514731831302),(1486,869299193029795985),(1487,4464643547771903033380),(1488,107605761608481292780216356),(1489,1764762774112797123438590556241924),(1490,8523427183136846692498),(1491,881488572200419183259267137589),(1492,11437445230550093021225),(1493,1040457422434017446),(1494,968374537145335961),(1495,12101501001654193168392),(1496,940942028867007175288410570788),(1497,8560320698774203957381),(1498,119859250946199),(1499,11437512782895236112425),(1500,104465886945443),(1501,53198971810228306418278551),(1502,206716307038281),(1503,138548666179608),(1504,12544168821175362166809),(1505,8707903660214080315556),(1506,9408663734191557648528),(1507,10330505466592283009044),(1508,84628386370159656615223316),(1509,12544240884268099248148),(1510,12544240881519320178708),(1511,881516070503235676835785506836),(1512,6420192104062886551686),(1513,102762421346442267177754644),(1514,102762421346442267177951261),(1515,13134568224771998818340),(1516,13134568225872584286281),(1517,10957852424074271727652),(1518,2109586016971110472057951929704456),(1519,17114644663),(1520,22065294469363942759276564),(1521,118209782268051),(1522,84628386424220445135052825),(1523,1031448573240443021),(1524,1040435979809603753),(1525,4464643547771903033364),(1526,1607814207385141268),(1527,1955517018993661739016),(1528,9372067513856114532461),(1529,11437373172956055093273),(1530,963870936913961112),(1531,10921224649951651635208),(1532,8043699239531991564312),(1533,12545173129390964776980),(1534,126041880303552395066245140),(1535,11363649243207575085076),(1536,1582191373794443236556237485244420),(1537,169328482099236),(1538,1531291499445788692),(1539,1148541063234584630),(1540,255045572327589054522597621764),(1541,109413689352324),(1542,267426484283635823224025587732),(1543,37782916828106975730884644),(1544,57430876315714855898464410),(1545,2068998914540794743476858210353158),(1546,1387141124380139545),(1547,11437512780696078565398),(1548,1955580069388444942356),(1549,1955580069388444925960),(1550,10920927384338698674184),(1551,3136185210800812793864),(1552,116561118437460),(1553,3394583760614417907732),(1554,2810185),(1555,19608222558518589801579323847632035910),(1556,127007687327907),(1557,12618253054838091432006),(1558,10330568524683177787400),(1559,11438129808479778914342),(1560,123158188236864),(1561,1387141124380196884),(1562,8560194570494699421841),(1563,17114292407),(1564,8560320698774472695972),(1565,1040435979809530006),(1566,1117002666804584489),(1567,12618104419007823659030),(1568,62870636635070971071570060),(1569,140200685731974),(1570,1148522920622030982),(1571,5756068744873541566485),(1572,1387138925357015081),(1573,1026913077574344741),(1574,37782916828106975730901028),(1575,93701159931524692765458473),(1576,1040457421292904614),(1577,2028429149014349121198275170451460),(1578,7822230225905956069522),(1579,1531274456680013844),(1580,11400556238304780271652),(1581,257507548283359593711190442004),(1582,544991083940454441),(1583,117659958976631),(1584,1026915276597567525),(1585,124258908168355),(1586,1693419988264460361),(1587,1148524020133838998),(1588,869295344537747591),(1590,106115691372688),(1591,7822230223157177032839),(1592,106115154411564),(1593,8449410519962276364451),(1594,53501203269633363779174548),(1595,140200014446650),(1596,299617156803705807899793629220),(1597,106115422937254),(1598,119997251088368065889599494),(1599,12482781242),(1600,1148524020133920928),(1601,12101501001654193168409),(1602,138548666441752),(1603,13171304057792448725017),(1604,3726625148993387438105),(1605,1062976521022054601),(1606,9297974263098257735804),(1607,13134536690777708666916),(1608,1387155418031472665),(1609,2695465),(1610,27404360062709763976092039114932252269254893764612),(1611,9335119980317432512564),(1612,90673421170501635002310673),(1613,89464347758918368374235141),(1614,124825391170226766032961571),(1615,10920801280799883427865),(1616,124259243802771),(1617,10330613552982870097937),(1618,292179540974397115527594188822),(1619,9187550532427432140966),(1620,881516070392483148200608563220),(1621,16118633946589890606718295215505088518),(1622,108203214751036998446268454),(1623,252563344724350988826827685894),(1624,51343196109873635959484802685452058630),(1625,49849214274198931265674694322282496021),(1626,3136315816840481808389),(1627,1148544360092328098),(1628,107598235323386772274618404),(1629,144294679113628446740587288344055836196870),(1630,17614238568164229386743450646725435398),(1631,77077544414125838975705254),(1632,7822153659764220010642),(1633,1121526065091354788),(1634,1035932928931324066),(1635,124256760553619),(1636,12544222866021097381913),(1637,69519986951421555606069398),(1638,2810137),(1639,140203236270255),(1640,1008892082800304153),(1641,2089071),(1642,7896030720147173081237),(1643,6004286544417928695567049767985160),(1644,107598382910851810972770345),(1645,12581165904211053658148),(1646,1072111389055576442782519336968),(1647,136352327729249),(1648,138555109081185),(1649,30528955996465789566951449),(1650,15938455309578213556260),(1651,17114644673),(1652,13171443686975231017028),(1653,257522057164195006273020002312),(1654,13134568225872584024105),(1655,89463204114834492072730649),(1656,11400556238304780255240),(1657,153933305774087),(1658,35666447904377508301316118),(1659,11363649242107861958661),(1660,14227767359),(1661,1878033483763654697),(1662,9150616477794412150904),(1663,1031434827398979717),(1664,1531277205727518740),(1665,1603340298196131876),(1666,136352395354232),(1667,136352394838070),(1668,66497450946868960168149137),(1669,9924807708507631837218),(1670,1387155418434150425),(1671,1134975283872137302),(1672,25692699171557228517990405),(1673,267425577257171164430682325012),(1674,100617461162007),(1675,881516070392483148201413910548),(1676,7971868418978875625020946746196004),(1677,1860053724232704050),(1678,1531276106215890964),(1679,10330604558978157584404),(1680,3791507817615253956627998588333557120564887568),(1681,10883876259756947587076),(1682,1531270608053706772),(1683,7971828805501675551770195547144212),(1684,801729803912790148),(1685,139100367978524),(1686,1139516270988230684),(1687,139100368142364),(1688,89464347903035205851840537),(1689,8264956587270854148140),(1690,3791295481418417005295087090829540971006623764),(1691,69823362113464981811036306),(1692,13134568226422339739683),(1693,250093207596888775321025060889),(1694,105564659392553),(1695,819754096349077556),(1696,108207679151342560238952546),(1697,10330361344806667583505),(1698,89464347776934416151093256),(1699,1148534466164719670),(1700,1148524020133937302),(1701,1148524020133937318),(1702,1148524020133961894),(1703,11437512782895235981337),(1704,10920940892388331905032),(1705,1010261835289819438783794733076),(1706,89464348029139843910148101),(1707,1062975419295498403),(1708,980472087565787576298069237766),(1709,421969742677092898114105378711087295365124),(1710,89464347821974261319671843),(1711,124259512541362),(1712,623990696393527666154492207129),(1713,6752269531134546804870),(1714,564532698138107373520033136656),(1715,1062976521022021796),(1716,37726371519691933470824745679074433960165406457860),(1717,819754649997312054),(1718,8523427179288354660498),(1719,10330613560679854186504),(1720,1008905828776116252),(1721,1531274456948449348),(1722,11437445230550361497641),(1723,262469585527588075253608267780),(1724,2048768509300306193827614299308036),(1725,7261949424761318277198634274832406),(1726,13134568228071808999492),(1727,10920972448372451778596),(1728,15052993565896005427204),(1729,13134563722822712401961),(1730,1531270607113715731),(1731,4464598511778850562084),(1732,1715922041267961924),(1733,124259512262803),(1734,9187527986383426224180),(1735,1116992225403764856),(1736,30528956027997586175721480),(1737,100617461989524),(1738,4612140911130032021512),(1739,1008912431013691420),(1740,1008912425845882908),(1741,2810167),(1742,84627943648315082530856985),(1743,881516070650823149022048067652),(1744,25692699239097478362071048),(1745,70126220951332925597876386),(1746,107599010100150317097525289),(1747,124830999246169991707115590),(1748,887309743919513732),(1749,255925562459823666745485889574633388269659750064504836),(1750,76473118411316372855619747),(1751,100617462005910),(1752,963870387829194903),(1753,31435871731112846156939289),(1754,272378244514438206082985115689),(1755,855784545655709849),(1756,102766996638913338410704916),(1757,17114194087),(1758,187470289715220),(1760,990912328639078547),(1761,16711999657),(1762,10920801290145732263961),(1763,250085952602926880966257614870),(1764,1891547581784653856),(1765,16711983273),(1766,10330613546385800347668),(1767,124258908020883),(1768,10367601642015057035286),(1769,31133566489239492302708761),(1770,11438129808479778914326),(1771,292182262238213470250569220116),(1772,2089190),(1773,11400637341584805478450),(1774,1535745066797285396),(1775,3579060210200169848857),(1776,292170473846215003929512673288),(1777,11400416626716331769881),(1778,10920801279150615986201),(1779,2810165),(1780,584377824689863854081204355237),(1781,84628386370166254490329113),(1782,124825944802264998271008838),(1783,1049464070926041191),(1784,124825649627337670324174870),(1785,2393596711475411674342545016012868),(1786,12618104422856248696902),(1787,89464347812967062064930824),(1788,1582191373794258791636246970105860),(1789,1139547058119573532),(1790,881516070650823149021578166292),(1791,12101528030949210136584),(1792,36573843421020160629440532),(1793,207261498900500),(1794,4464643547771902918676),(1796,485940335538308632846791684552036758634500),(1797,419240837358325359305714266051415610802180),(1798,2398315440155648008200),(1799,58337423101966889293914246),(1800,10920936398134553395236),(1801,11363649242107258019859),(1802,51513264203524986388969750141889331220),(1803,36573843380488864300179485),(1804,13134644787616005259300),(1805,1481734860644696132),(1806,267426484283635819374929559620),(1807,982944339723124794798035222532),(1808,118780098020886115820675078),(1809,7971680246349215079729945590693894),(1810,103366957998189880329822233),(1811,12618104419006816870422),(1812,99517815881786),(1813,103669226418631031535222806),(1814,75264229494203688364441752),(1815,6235720156976914792593),(1816,2150185509078721673959301611405318),(1817,250080512621206049824081870856),(1818,981896881436541108),(1819,130869429954477903000576008),(1820,1765463836863447070),(1821,544992733207896100),(1822,31435871731112846156963865),(1823,6715371477258046119973),(1824,6715389554328785559589),(1825,9335169524312118607992),(1826,17047486585),(1827,126034354072502719222153236),(1828,35667296639277774578196550),(1829,954846687443263509),(1830,17047224417),(1831,138553499058240),(1832,121510330073116),(1833,12544348967910376710164),(1834,127005875265686),(1835,10330505473189352775685),(1836,234970917046957106232311787439121556788302328103043078),(1837,139104060399829),(1838,13208400242012121243686),(1841,1603340847884836900),(1842,1603350193733672996),(1843,9408956487960156373111),(1844,12544240880419607224340),(1845,1026926279700283441),(1846,1035933478955040817),(1847,954868685662224433),(1848,963875884916981809),(1849,8560320671284265549957),(1850,3579060210200035606557),(1851,136354475212865),(1852,1044930232648343685),(1853,1044931881915957381),(1854,99517748903973),(1855,1148518522240229545),(1856,12282380423),(1857,64382863798220936614838405),(1858,7785341243557791547526),(1859,7859263334438789087366),(1860,1337604827618082848),(1861,103070334493106666562404422),(1862,1013430326775750810),(1863,11363649242107862163476),(1864,309521886043808464728631189572),(1866,12752183431),(1867,140203169136814),(1868,138553498501185),(1869,3800484171886946000916),(1870,17114644654),(1871,2924887),(1872,37783433354947741056475161),(1873,1039906509222196338817910661165),(1874,15033958525),(1875,309521885896220996391800479789),(1876,255046176679849920945535090713),(1877,119988322805682997972582406),(1878,118210789040275),(1879,12581165902560712269860),(1880,102762421346442267177754649),(1881,138554371571889),(1882,8560158537849054044293),(1883,1603338098971156525),(1884,7121253928561850228788),(1885,869293691444699188),(1887,74961333807872046344994936),(1888,1040457421293019305),(1889,1116993324915392632),(1890,11363649245406598373396),(1891,13134568225872584187940),(1894,3800421132487614603289),(1895,107598235323386771469148165),(1896,12101528036446298488900),(1897,84628386433217747979804692),(1898,35665710021103761037115412),(1899,815249400431542405),(1900,10367507065323370291225),(1901,881516070650823149021578207252),(1902,119988322805688496067747846),(1903,8449599694786998206597),(1905,138550679707702),(1906,2068969203979851894350259825983492),(1907,138555109081153),(1908,154484940767252),(1909,29319144589002841736323097),(1910,76473007690308537896304796),(1911,16711737497),(1912,125357748199465),(1913,11437373172956055117849),(1915,1008898681950707761),(1916,810740296265924657),(1917,138555109113921),(1918,138555109671036),(1919,17047715961),(1920,17047716088),(1921,1135043460841013357),(1922,138551351017593),(1923,138550545686580),(1924,138549740380200),(1925,136352327770232),(1926,123157382438964),(1927,17047224445),(1928,1026915284315185189),(1929,1391629878721429524),(1930,7379517340147044098102),(1931,495231025565569714135125794841),(1932,17047683197),(1933,136352327770176),(1934,15975348768584749072392),(1935,126034501659974905014812692),(1936,10330460425648139870228),(1937,16711852231),(1938,1607840595865649197),(1939,463926290513543213),(1940,3984960646211776692265),(1941,196266785415204),(1942,3984960646212179370025),(1943,90673421260580225223573545),(1944,26296534919090384597655577),(1945,17614319690372887953074601550686601222),(1946,36574359943350728385601561),(1947,89464348029142592689324040),(1948,968389381894627481),(1949,70428046519326764671738004),(1950,1387137825308483604),(1951,824256599484997779),(1953,103367511472574634396368969),(1954,12064467880474358890500),(1955,12101528036447238037572),(1956,102762421292397422382063641),(1957,1135043460573167736),(1958,139103053717532),(1959,8523427186985808502916),(1960,9335119972063175688236),(1961,74959525675627517491986504),(1962,1139547060267884664),(1963,13134568224772871004201),(1964,1603346895064113193),(1965,13134568224772870971428),(1966,564565343267803042475728511001),(1967,123158188204128),(1968,124258908332215),(1969,1932057985513848840),(1970,138549740183592),(1972,1121524415822626856),(1973,138553499058297),(1975,15680218908594258329668),(1976,1139547059999383672),(1977,93393246190384046278090777),(1978,69823915592343439161884818),(1980,9335065932722917834780),(1981,1135024766056366199),(1983,1261090910939324424),(1984,1008895386771816513),(1985,123155771826204),(1986,1035927980323299356),(1987,900812292571865128),(1989,1121513417418399840),(1990,126458199982199),(1991,1135033564296872055),(1993,1035953272983052388),(1994,1008923972261961824),(1996,1035945573314650152),(1999,963880279406862408),(2000,1035945575462133832),(2001,1035945572509343772),(2002,139098757988410),(2003,1139533863979843628),(2004,1035945574925262912),(2006,1441292072853569568),(2007,105564391546920),(2008,954831296360972316),(2009,138551887462465),(2010,138551350992960),(2011,1035944474742546516),(2012,136354475253880),(2014,139103590686925),(2015,963886876476629076),(2016,1035945576267440212),(2017,139103590588621),(2018,123156577132584),(2019,138552692973652),(2020,1008906380075917408),(2021,139652338999399),(2023,1139527264494059564),(2024,9335047913369357680668),(2025,125357748330601),(2027,981896882174345348),(2028,125908712857797),(2029,123159933714528),(2033,1117016416941178966),(2035,1148520721598955670),(2036,9335061429124230455392),(2037,11400574281844173340708),(2038,8523427203480563409065),(2040,8560329682332482404521),(2041,136354878636151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x383a36cc5411f71 0x5445a04b81853e 0x847338a7298d7 0x56448886d905ca) (w 0xe2e172838b14e2 0xe2c53586f91a0d 0x25fa010c02105ca 0xe92172c93b07ce)) (q (w 0x27ca1c5cc511816 0xac1c546d98e56 0xf7477f402b853e 0x82535c97f0717) (w 0x1bcc52b85411c8a 0x341e0108159122a 0x23f26dfc72b0041 0x136c2404e078e56))) (q (q (w 0x304e0228c129cbf 0x36fc4f487290041 0x398613e8fe69b7f 0x381a41ac8350041) (w 0x56441a8dbf0a82 0x545fc48358042 0x2b4441a4bf98016 0x1ca44d948359a0e)) (q (w 0x341e01086f5106a 0x36fe4be83db1271 0x20d462f854111f1 0x341c01086f502b2) (w 0xa7c4d68f4e8043 0x9244ba41598dd6 0x120c5be8060906b 0x2df6010899e935b)))) (q (q (q (w 0x317e08d812f1a51 0x1c9a683c0111a6d 0x98c43947278bd2 0x7ec5914d3784aa) (w 0xa9420783a89c0f 0x399e2a38a72881f 0x2d4a749ce4d14c1 0x21ca5a9c2430882)) (q (w 0x1e275ec1130246 0x2840e6817d005a 0x2a4c2888bca9d93 0x32f2288c4411632) (w 0x144465485db0bba 0x2c6454982430bee 0x30fc46b45118882 0x32ba5e5c043008e))) (q (q (w 0x5d47034caf899e 0x381e3f189d0997b 0x3b2e2c4810d18ad 0x2182764cec90709) (w 0x149a770c1130246 0x1240384ef58076 0x10c023853080e3 0x3d3e23589269e83)) (q (w 0x154c51f4f67926a 0x2a4c5fd4f6d94a6 0x27242fb4bfb9502 0x36ba7bbc5d90882) (w 0x358c1d34cc5998a 0x7c45e84d639d2a 0x1bc0fd817c97a3 0x21fe21b887e83f7))))) (q (q (q (q (w 0x7ec0be81f10155 0xe120f8c06b023a 0x98c4304e958246 0x1e841484f7d84aa) (w 0x98c00b4f898e6a 0xa6c1674f9184aa 0xcdc19e80aa9f2f 0x14ba7cdc253059e)) (q (w 0x2e1206ac4fd01aa 0x12bc3984f9d8486 0x1cc655c89be895f 0x3eae2ec863d1b49) (w 0x2a7e36f86db153d 0x28627dcc12510e5 0x2cf27ddc53108d6 0x2cf614f86611ada))) (q (q (w 0x223a7ddcb7f1f75 0x9241bd4fcd8f32 0x25dc220896a9fab 0x241108a009fbb) (w 0x28062f28da30c62 0x3dbe41186db1edd 0xa9a7efc35d0ddd 0xa9e318862d0442)) (q (w 0x11ba259c4b30bf5 0x19745004f459e8a 0xd601a84669403 0x2d2a7f0c10d152d) (w 0x3fa25a5c65f0bca 0x9bc4394fe58b3a 0x13e46114fe984b6 0x3fd623a8a009fdf)))) (q (q (q (w 0x3fde1f283e712bd 0x1202559c36b1565 0x386e32584411c36 0x36127fcc2990c61) (w 0x43c67b4d8581f6 0x3fbe07d8fee99ef 0x33dc7fdcacf0a35 0xa4a67bc10f0892)) (q (w 0x198430a4217842e 0xaae33582aa9ffb 0x3ffe1b081130709 0xe12155c0090555) (w 0x1fec23750018dd6 0x401602e8df8a007 0x3842801d003187d 0x17a47fc50078512))) (q (q (w 0x36f46c24ff98cca 0x48c3f24dbd81f6 0x95c3f250098226 0x12b625684b2a017) (w 0x10ac4fd8bc111fd 0x1fc4226442f885e 0x3fbe1a78fee8967 0x20a25feca8117f9)) (q (w 0x165276ecc911dba 0x6222cacd250ad6 0x108a0c4c4f709f2 0x2d1e194823b168e) (w 0x281a806c8090ef9 0x403e218842b0bf2 0x356a808c01b0e99 0x34d4602435386a6)))))) (q (q (q (q (q (w 0x30fc666816a9a6b 0x17c32d82bca027 0x4a6094887aa02b 0x24e20a5c0430295) (w 0xd444ea41298252 0x204612d8810a02f 0x256280cc1e90ec5 0x21743104d379a6e)) (q (w 0xc4a42ec46b187e 0x13d47a143138c76 0x163c2238512a037 0x407e2b88a8ca03b) (w 0x299a810c1a30a25 0x63407650238d7e 0xa467240ed82aa 0xa6041824b00aa))) (q (q (w 0x37120aac05f0575 0x10c42f9418d97b6 0x86c1494bdb8856 0x1dec3d68cd699cb) (w 0x24e408b812899af 0x371472387aa822f 0x3562094c64d0882 0x14fc7fa4d5983ba)) (q (w 0x409640584829c8f 0x1a9a4b7c69d12dd 0xf44788502785da 0x3c466868829017a) (w 0x3242814c7a30521 0x77480c502b8692 0x4046ee8bcca033 0x2b3c5e64ddd83c6)))) (q (q (q (w 0x2a445a4502d952e 0x366c7124a918d3e 0x1b7469a4d9b97e6 0x48c089887a9a6b) (w 0x78c0808168a05f 0x40ce1a78374a063 0x15e428c40fb81f6 0x40de03782cea06b)) (q (w 0x35aa5a4c5e51691 0x130c01a4d6b86b6 0x103e1b1840e806b 0x2ca27f2c5a51fc9) (w 0x844414b298042 0x38be1028e2e9107 0x32ba427c6f7109d 0x1bdc80d4caf808e))) (q (q (w 0x3ff62f28ffca037 0x33d2076c36701d9 0x846524cf58042 0xc4e37b8312994b) (w 0x93a76ac0211da9 0xd94683424f8df6 0x3e6e0078f9a9a0f 0x36f20f8c00503e1)) (q (w 0x845cf4dbd869e 0x24060108900973f 0x3a8a57ac02115e9 0x18ec59a4ea38e0e) (w 0xae330802a966b 0x3eea6bcc4311af1 0x2bc8084fbb8dee 0x217637b885ca023))))) (q (q (q (q (w 0x1cda0efc14103bd 0x74c76447378c7a 0xa6222802883a7 0x14423cac6fb0f29) (w 0x1a0475145118ca6 0x2cd637b8b349d47 0x4042155c2670555 0x1bc439b40418082)) (q (w 0x1cde3278c788de3 0xa263cc63b1eed 0xf4448c402981fa 0x19845a44ec987a6) (w 0x24dc1f2899a9693 0x2c00a8d289eef 0x37f427b85f0a023 0x9145498b190a2e))) (q (q (w 0x367409487790466 0x4a6080864d0882 0x40620c6c23f0319 0x1f2c81842339c42) (w 0x6fc06b814a8be3 0x52e14f83a881af 0x21a21d4c6950be5 0x11430f47a78f4e)) (q (w 0x9bc1c24047808e 0x46c43c47cb8246 0x15647495019825e 0x401602b90049d27) (w 0x40b2393c72710e5 0xec2195039821a 0x3ee608a8fb8a077 0x14aa81ec27d109d)))) (q (q (q (w 0x387281fc56709f6 0x12ae21f86950956 0x2402713ce2717e5 0x9ec713504181fe) (w 0xcc415d4e27955a 0x50c713504380be 0x41162ef861a9c4f 0x29344d98ecd14b5)) (q (w 0x46c00b5047943a 0x8045915049825e 0x1a6c3438818a097 0x4bc08d88728d0f) (w 0x413607f8bee8d37 0x3a261948e89134d 0x24bc48e8ecd1269 0x194c6788f9ca09f))) (q (q (w 0x8ec5f750518486 0x39f666a8e7ca0a7 0x3dce27a8f731a19 0x3a2282ac05b1745) (w 0x3745704e8980be 0xd6c66a80a90636 0x415e14b88728637 0x416619783e312f5)) (q (w 0x300282dc6e30bf1 0xe3c1c8828f051a 0x340028878a0bb 0x4186086837aa0bf) (w 0x2ae26b9c57f1ae5 0x18726edc34b1bb6 0x37a4308461d8522 0x27fc46b8af29bd3))))))) (q (q (q (q (q (q (w 0x10745748f0ea0c7 0x419e3cc8484a0cb 0x41a62678df51459 0x2542569cad318ad) (w 0x41ae4c98f5d9eba 0x40ac836c1431e25 0x28b4831506f820e 0x6f40e28dd6a0c7)) (q (w 0x41c62aa898a9baf 0x375a0dec1bd1e41 0x33346794dd78392 0x41a2666c5291796) (w 0x2c344144cf389a2 0x2e6a790c23b1e5e 0x16240d34f2f837a 0x24e42d58a5ea0d3))) (q (q (w 0x8bc1418c9ca0e7 0x193411f82b4845f 0x41d60099010993b 0xe1283bc4f70a29) (w 0x256c3b98265022e 0x219c83a411786b6 0x41e643786d0a0eb 0x26ca3b0c7610e05)) (q (w 0x22f283dc9cf07e6 0x41f681587bf155a 0x372c53690231449 0x2e7a811cdc30aaa) (w 0x4206124907f9b0e 0x2cfe59f869d1699 0x2964841cdcb12a5 0x421e124823b210b)))) (q (q (q (w 0x42262d486a30e21 0x1e0c3e3874b0349 0x1f843ef80811dba 0x69608383ff1736) (w 0x2de05b83290ea1 0xbdc170824918a5 0x66402080b705e6 0xdbc20e82ed07d2)) (q (w 0xffe5748b42816f 0x2ba452b838d0a7e 0x1c045438eda8fbf 0x1dfc79747e18c9e) (w 0x383418587c700b2 0x8ec09c8f211052 0x2ba45098a3b11da 0xd2c6114a87820e))) (q (q (w 0x2764629c1071737 0xf941e98579133e 0x41945748a750e22 0x4152706c7df09ea) (w 0x4f417980b705c2 0x306c68881690082 0x2f046928421083e 0x1f143bf8abb0f76)) (q (w 0xfd4686834b0f8e 0xf4c1f389d912fe 0x267c5be81071bae 0x284c51d88ed07ca) (w 0x1f7c27a906514ea 0x2ba449d8e0d0cf6 0x4dc5699030816f 0x27641f989bd15c2))))) (q (q (q (q (w 0x419453a83f1079a 0x2dc08087df15d2 0x40c409b83a28843 0x308c4de8779068e) (w 0x10844cf906f17f6 0x29d41f887110af2 0x1f7c27a906515d2 0x2b4e05b810103c6)) (q (w 0x29a46e5904312b9 0x289c3be8ddd0e92 0x155431a827d2062 0x2b8438183a1026e) (w 0x29841f989bd06b6 0x10841e6858913b2 0x41945748a7507e2 0x108605b83ff0fbe))) (q (q (w 0x29a451381371bb9 0xfc46e585550746 0x692688c7df15d2 0x2a1c18585811fde) (w 0x284c51d88ed1e42 0x1f7c0f1906f15d2 0x1cbc6888a60834b 0x25fc20f81a512ba)) (q (w 0x29d44ec83d106c6 0x2b4c33d83ff20ca 0x40427a8b7d1bae 0x10844cf906f137a) (w 0x2ba43ef80b703c6 0x107e2aa8a26834b 0x1a7c5308a691ee6 0xeac1a583e91cea)))) (q (q (q (w 0x2b4c210899f034a 0x41945748a75083a 0x2dc0cc83ff0fbe 0x6963958ee6816f) (w 0x349a1d5c5071d19 0x87427888391c42 0x70e2b781c30cee 0x8aa10ec35b1d01)) (q (w 0xd446cd43ff85d6 0xecc5e581c28843 0x1f64549882f0762 0x1f343e984d10862) (w 0xd441c88b7b0f2a 0x1c1427a85290286 0x15be20883a08387 0xaa20e1c6fb0385))) (q (q (w 0x136c6dc431b8636 0x11ac297848502c6 0x58e0eb84f50dee 0x2954512842114d9) (w 0x14fc2aa8dc313ae 0xa1411944218796 0x196457c8d5102d6 0x8ce19880b700be)) (q (w 0x8cc3cac5551449 0x1f443e987490efe 0x3dec0a18aaf17e6 0x275c1a8853f14aa) (w 0x10844ad83310796 0x283c51b88e9016e 0x69449c8e991376 0x1a3472442338e4a)))))) (q (q (q (q (q (w 0x2894533846b0843 0x343c08b8f8f14da 0x171429f8dc30aaa 0x25f44ad86ff02c2) (w 0x24e411981a507c2 0x45e3928e990e4a 0x6323efc16314d9 0x1974533818d8d1a)) (q (w 0x209c41884230fbe 0x335c66e87eb101a 0x155431a8a2500be 0x2dc2e28d0f0e06) (w 0x45c74c83290dfe 0x24e411983e112fa 0x417208bc1a50e4a 0x306c556805b00aa))) (q (q (w 0x26da119c3490f7e 0x26e23efc999049e 0x26e24dbc99b049e 0x264a543c99b2056) (w 0x40ac4c589991c4a 0x1fa454087e704f6 0x13c4183894895a7 0x4f402d847f1812)) (q (w 0x5bc5898d251a3a 0x2aec80d8c3f1cae 0x1f1c13d88550efe 0x11ac27a81070f7e) (w 0x347c41d84f088ff 0x2dee3828dda95f3 0x93c52a853f1df5 0x2df64ce80b71376)))) (q (q (q (w 0x2f2e29f902314a9 0xaec05e81371cc1 0x1dec3d68d0d02d6 0x41c3f487eb1502) (w 0xc042088e969a23 0xc066868e0b017a 0x9ec4058abb02c5 0x295418087bf0f8e)) (q (w 0x28dc4748a6d0a7e 0x2c741208231141e 0x344421181e903ba 0x256c198865900be) (w 0x41c3958a711796 0x14346b08ae5016e 0x1cac5388bcb12b6 0x1cac5388795020e))) (q (q (w 0x1c9474c899d16fa 0x2d1428d4117822e 0xc0632784411db6 0x2124001868d17b1) (w 0x389c14680f5020a 0x11ac7548db30d7e 0x3e1449a892f124e 0x14fc2aa89330c6a)) (q (w 0xab46e587031b86 0xe48e88ab1246 0x391c493853f209d 0x249a3cac9170aaa) (w 0x24cc0c68a6d8aaa 0x143400189170f2a 0xe1f28d2b016e 0x24d47d18f670841))))) (q (q (q (q (w 0x24bc6e58dc31266 0x24d2210c555124e 0x1fac572842302c6 0x24cc40688271062) (w 0x17c0c68cdd19ae 0x18d44938421122e 0x14fc381892f0aaa 0x24dc6958003065e)) (q (w 0x45c05b83e50e56 0x58e3978fda8007 0x45a210cdc31bb1 0x73420d479587ca) (w 0x2df637d8e26926b 0xe00187951f05 0x175454784bb09a9 0x2abc0eb87170f2b))) (q (q (w 0x107429f85551326 0x266a5e5c9831302 0xcbc5e58d118e56 0xf4c2d687111fee) (w 0x2f2e00181171236 0x1bdc693c46b1c91 0x370c6e58999132e 0x358657286b89a57)) (q (w 0x6344cb8d9b8e26 0x15544c58d2b127e 0x14fc4c98717082e 0x3fdc2d687110cf6) (w 0x246c08b8bcb1a22 0xe0018f0d0006 0x63638b853d0f29 0x26823cac9b714a5)))) (q (q (q (w 0x106a4d0c3490696 0x2f2e38989b7863e 0x63638b818d039a 0x24dc8158a83101d) (w 0x9245eb4d2b923a 0x375e7de8e349b73 0x25cc50d8db9149d 0x2c4c78a89b49bb7)) (q (w 0x376e0838ddb049e 0x135420d81cd0ba9 0x1c5c3898a8f063e 0x1e542aa8ddb1f7a) (w 0x1f1455d8a9b0e56 0x19ec0c68c910f8e 0xf4c1f387111342 0xdbc05b841d0b5a))) (q (q (w 0x382e3958e769bb7 0x25d450e8db914b1 0x1c5c0c789b69c1b 0x3f6c38985070aee) (w 0xf4c2a18e0d0d3a 0x63e388867b07ce 0x26cc0c7824f1499 0x32443e28a9b0e5e)) (q (w 0x2dc20e83d31342 0x58a0c7cddb1c16 0x63c2d085b51bb6 0x1cbc29f893082c7) (w 0x2474695824f125e 0xc08b80b702c6 0x1c1c3848d3482c7 0x19dc2b5873a831f)))))))) (q (q (q (q (q (q (q (w 0x63c3c283b10766 0x2b8c1d545a199e6 0x17542758a15031e 0x17143858717188a) (w 0x282c51988e70b5a 0xb742b58d208757 0x63c1d883b305c6 0x294c27a8c571a4a)) (q (w 0x75c0ee81e90756 0x28cc505832f0846 0x171438580b712f6 0x6242ca8c228757) (w 0xb743b38787106e 0xd2c0c783b10766 0x62621181dd03d2 0x28b44ff89731ce2))) (q (q (w 0x1c2c05b841d11ae 0x1f5c2e28107022e 0x1fac3e38abb0f7e 0x63e0018d0d1512) (w 0x315c692842f0b41 0xeac29f818f09ea 0x1dfc55d87eb0e56 0x1f1c54487d704f6)) (q (w 0x31fc686834b0f7e 0x14340b083d307ce 0x8408b870b016e 0x17140b18003020e) (w 0x2aec5e68a6c831f 0x343434f87c71266 0x24bc61b891f07d2 0xdbc20e87110a7e)))) (q (q (q (w 0x16a47bc43ab820e 0x63c39589370756 0x63e0b18003022e 0x296450e8c8912a5) (w 0x41c19781888757 0x1f1c55d87bf0fae 0x1cbc46d8a2f1406 0x2dc6868a890fd6)) (q (w 0x10be1f389748313 0x382c05e872f0312 0xc08b870b186e 0x63c7c1818f02c6) (w 0x108c3e18d9c8007 0x58e1de8576822f 0x2c220c4c18d0e21 0xf344bd8a87065e))) (q (q (w 0x6220c7c0b707a2 0x78c20e818f1eaa 0x63e3958003034a 0xd442b5c3cd13a9) (w 0x294c0a186fb0be2 0x1cac05b89b90f2a 0x63e00181a5031e 0xd9c75686291abd)) (q (w 0x165628385770326 0x52c7f3835b07d1 0xd6c0e7414b853e 0xb5a0a5c14b152a) (w 0x63a0e7c315018a 0x110478f45a197be 0x108c51187e90c96 0x29944bd832f0a7a))))) (q (q (q (q (w 0x1c4433d8fbd2112 0x16d42ca8a148b6b 0x1c4c38b84110832 0x3d5c4ac45959eaa) (w 0x4dc09e8d790296 0x2c4c81885810892 0x2a4c58c877b18ae 0xcbc21187e90fd6)) (q (w 0x1074253908912f6 0x16545298a3311ca 0x6640f181010b42 0x694388867b016e) (w 0x3ef45328003031e 0x199c51145b5834a 0x14453282d31ee6 0x306c17e8b49053e))) (q (q (w 0x266c1f489590696 0x107419090590662 0x275408081e30332 0x1164244872685a7) (w 0x142c32f8fe90c2a 0x17946ce86ef1446 0xf8c0a586a712b2 0x40c44cd813706b6)) (q (w 0x1fac540877b1a1a 0x285416984230fd2 0x1c5c20889d50b6a 0x1654529841d0e22) (w 0x4040c781a50b42 0x2dc001819903c6 0x39dc39581a51eaa 0x1c9435e414b8e56)))) (q (q (q (w 0x63e0a580030e06 0x2dc1a881430be1 0x29441198fe085a7 0x28b44ff89931436) (w 0x8ce7c681011362 0x93c4c58ddd132d 0x45a244c0b70286 0x4a452741178662)) (q (w 0x28b44ff8a1b12a2 0xf3405e459591ae 0x26d2169c6fb05a6 0x26ac4d489410252) (w 0xb4c094c9a51172 0x1554723853f0b2a 0xc2868dd91b86 0x257a169c18f0296))) (q (q (w 0x108c3358a91065e 0x2dc569824f0912 0x347457c45a183c6 0x2a4c3bd901b1dba) (w 0x1fa43f5827b1502 0x258419784230fce 0x1afc4da866b1522 0x16844d289811352)) (q (w 0x8cc66687df0b8a 0x3e3408080b703c6 0x93c77c84228b43 0x26822dac0b715a6) (w 0x2f8460d8e4107a2 0x26044d4894100be 0x14fc11985a10b6a 0xc08081e3016e)))))) (q (q (q (q (q (w 0x52c1698555031e 0x12042208a4e831f 0x1b3c3668c510ed6 0x108c4a8827d0606) (w 0x1fac02d805f1652 0x306c09f8aad1016 0x33d43df87c71512 0x264c50d8fe10692)) (q (w 0x4040f180b71362 0x4a2119c4750c32 0x8cc6e18e470912 0xb4c2aa818f0a7e) (w 0x4a60a580030a1a 0x2411081331b25 0xe9420b82a90022 0x2f62099c35b15c2))) (q (q (w 0x39c43468423156e 0x372c1f18a4f12e6 0xcc4553418f883a 0x63c0998951073a) (w 0x294439286bd0e2e 0x2dc28681611436 0xc08081e30332 0x155429f835b0e06)) (q (w 0x407a0c7c14b0252 0x177c09e80551a4a 0x187c61f816f0bc2 0x9ec42a8a930ef6) (w 0x1f9c3f487eb04fa 0x28c42118aa708d6 0x281c7358f9314c6 0x78c05b841d11be)))) (q (q (q (w 0x1fba119c4f50202 0x8cc35f8bcd1cda 0x4040f180b7083a 0x1ac40a08d208467) (w 0x34942b890310d5a 0x2154549877b1cba 0x1f9c3f487eb04fa 0x287c1978423154e)) (q (w 0x288450b896b1f42 0x2dc6e583e30466 0x13d41ad810103c6 0x364c0748ae68467) (w 0x19cc09980dd02ba 0x31144ea80ad0466 0x1af438b8c370832 0x14340b0818f0e4a))) (q (q (w 0x14fc37f80030332 0x3a0438186350aaa 0x376094814b06b6 0x3a60f180b7022d) (w 0x377409b8aa30749 0x16541ad80e912aa 0x370c381865d0a7e 0x52c094855501ba)) (q (w 0x2a8c55341178006 0x370c08b894b0662 0x1c0c1ad855501ba 0x52c001810103c6) (w 0x2a7468640dd8252 0x2d7c36589d517b2 0x2d5c3f481370846 0x286c528844114ee))))) (q (q (q (q (w 0x155429f8a4f1326 0xc0f180b71b96 0x374094814b0dfe 0x286c0748950822f) (w 0x15540a580030a7e 0x394a08bc14b022e 0x3dcc4aa418f8202 0x2f344cb4233927e)) (q (w 0x1de45408a931a1a 0x8ce08082331b3a 0xb4e4cc86bf132d 0x406c2118d1f08fd) (w 0x28c413d877f0fd6 0x1efc3e38a8914c6 0x846868f73199a 0x4040f180b705a6))) (q (q (w 0xcd4193876285a7 0x40c4211878d0282 0x1e143bf87eb0e0e 0x163c3df87c71512) (w 0x34341a583278b02 0x262c7d085d91736 0x23245108a17143e 0x30dc4ea82d313ea)) (q (w 0x78c05b8dcb0aaa 0x171437f80030202 0x14a406e81290296 0x3eca169c11709ea) (w 0x3bb219acb5d01d2 0x11fe49f8b9b0af2 0x262c1988b091a19 0x30dc4ea847f01d2)))) (q (q (q (w 0x2dc20e8555066a 0xc08081e30332 0x374094814b0dfe 0x11fe169811709ea) (w 0x52c00185550669 0x1764193433585a6 0x255c7888b9b0696 0x251c49f89551f32)) (q (w 0x78c05b88af129a 0xc9e27a85290202 0x1fa45408d0d20e1 0x8cc19383310846) (w 0x11fc19a8c3713aa 0x78c05b811705a6 0x4a40a586ff0006 0x1c94687411781ba))) (q (q (w 0xb4e0a585c50dfe 0x264c4a88b471ea1 0x19747de853f1bd2 0x2dc28685ed0bca) (w 0x14fc83543278aaa 0x78c28682d3064e 0x370c06e80030202 0xb4e0a581170aaa)) (q (w 0xcc4121834b06e1 0x8cc4a58a1f1316 0xb4c61b89d515ca 0x37408b8dc30aaa) (w 0x4040f180b70252 0x2de0a586ff0006 0x370c50e80e912a5 0x2dc0a580030a86))))))) (q (q (q (q (q (q (w 0x1c0a001c72f1bb2 0x14340b08dd91c5a 0xe05b80030296 0x29ca05bc6190d71) (w 0xb9206ec0030a7e 0x289c58e80e90476 0x29ba08bc00312ba 0x24ec5348a271ba6)) (q (w 0xf946e585551b86 0x295c539872514ea 0x107a094c00301ba 0x29d41f2893b01d2) (w 0x29cc094895d0e4a 0x372c53440e98006 0x29bc51386bf0253 0x41c5398dc30aaa))) (q (q (w 0x37452b80e9133e 0x155408b40dd8006 0x267c06e872514ea 0xe340018a7301d2) (w 0x2c6418040038006 0x193c38088891526 0xe395800281bb 0x1a6034825f0079)) (q (w 0x2bd2074c6bd0e05 0x2ad45f941178286 0x93456a414b8e02 0x291c0a18fe28467) (w 0xb968368a9685a7 0x38c2180c7251491 0x3642b482e305c2 0xec41d985f30e1a)))) (q (q (q (w 0x1f6458c889b0ede 0x18ec2ec83910f9a 0x1a5c38283510df2 0x1a5c1248ec681b3) (w 0x1c942a58a48864f 0x3b9c19ac5cf0006 0xb746ac43718e5e 0xcbc0bf8423075e)) (q (w 0x299472185030aee 0x3cc11a82491542 0x239476a8c030206 0x2a2c1698a0b1466) (w 0xd441f98003148e 0x2ab454087d90fce 0x294c1f98ef30f9a 0xf940c489d51336))) (q (q (w 0x16cc4dc841d07a6 0x39dc00181990e16 0x107e1248c02871b 0xe361b8838d12f5) (w 0x1c5c2ea8a8f09a9 0x2a0420f8a431f7a 0x3bcc55787cd03ae 0x275451f83f31cde)) (q (w 0x1c441e98555031a 0x66420e8fd11482 0xf9439780031322 0x264a0c6c371071a) (w 0x152c29c89951706 0xb741d7447f865e 0x3cc11a89690e72 0xfcc76a8c030206))))) (q (q (q (q (w 0x1f6446d8a0306a2 0x1f340ee81e91502 0xcbc0a18ef3155e 0xfcc2a58539149a) (w 0x38d423f872f0aca 0xf9423f44899f86 0x15a62a58a4c88ff 0x2a0420f854b14b1)) (q (w 0x14e42b48ef30f9a 0x122423f83f30e5e 0x6640c683d313aa 0x6361b8838d07ca) (w 0x152c23fc72f1365 0xe340c689af0913 0x1cbc4ba418d8006 0x16864b8854b0b2b))) (q (q (w 0x636001838d031a 0x11d438b8ec114f5 0x291c73b85350a92 0x11143a6438d8006) (w 0x192c2fd86d10952 0x16cc2a48a228b67 0x7a43a088690b86 0xb8c16e8fad03ba)) (q (w 0xcbc73182f705e2 0x1eec54d88170fd6 0x27545c287c51512 0x6645458c370cf6) (w 0xc5238a3311ca 0xe345328e770492 0x25ec77383e51336 0xcd41c6c18d12b2)))) (q (q (q (w 0x3cac75b43358e5e 0x264452285b38492 0x16cc52d45b59486 0x152c3978a59132a) (w 0x16846e180030b6a 0x30dc4ea80031b96 0x253c2a58fc48b43 0x16d22e7c0030b6b)) (q (w 0xe3419a83e50b42 0x29320c6c003031a 0x24c219aca410a72 0x294a1c6c92d0a96) (w 0x10744ea81891e62 0xc52385a51372 0x16861de87168313 0x17c65458e43124a))) (q (q (w 0x17c45328f13083d 0x6241e6899b01fe 0xc52389b905a6 0x24dc73b832f03c6) (w 0x6261b8818d12f6 0x3fc08bcae9022d 0x17c655789d485a7 0x634001872f0719)) (q (w 0x14fc52046778312 0xc29c86cd8e5e 0xf3416989908d9f 0x26bc7378a3f0be2) (w 0x1b3c0f18003083a 0x17c439783348e4f 0x11fc2ca8003065e 0x15a223fc54b079a)))))) (q (q (q (q (q (w 0xb4c4ca45698e5e 0x15a439781e30a96 0x1c9c23f84890d9e 0xdc40c4867703c6) (w 0x291c29a8e768313 0x152423342d38006 0x2a2c29388a506e3 0x9941318e770b4a)) (q (w 0x1dcc62f8e87070a 0x291c473816106b6 0x2a5438b447f8006 0x25641698ee708fe) (w 0x1b34169c189031a 0x369c3f3447f8006 0x11ac38b83f10846 0x155431a832f1432))) (q (q (w 0x290c2ec87610e06 0x78c4b881611b96 0x3f0451f8a45125a 0xb4c4a78dc308fe) (w 0x14e423fc003031a 0x2aa4377448985a6 0x87462f8d931d0e 0x3ada2b4cdcb06b6)) (q (w 0x265407f9087169e 0x3e0c3978a5b14b2 0x152c5fa85690b2a 0x6340b08dc31b96) (w 0x1224169847f0312 0x185a0c4c2d30b9e 0x3fc54b418d9fb2 0x11fe0a1890085a7)))) (q (q (q (w 0x1c06f83711729 0x285438b871b0426 0xf9c8448a8b0d3e 0x3dc438840df87a2) (w 0x3b9c06f8e768427 0x37e0018a470312 0x24e21b8cf13152d 0x1bac31844898e4a)) (q (w 0xe9a2b4c29f17d2 0x1efc09b8855207a 0x16d421080de8b2b 0x14b206fc00301be) (w 0x90c15e45a58ace 0x173e1ad83a08b6b 0x1bcc23586450c3d 0x19de0e388828be3))) (q (q (w 0xe82366cae5196d 0x65a367c2210446 0x342393c5050a06 0x88413a82bf0582) (w 0xe8c1d28e81188a 0xd6c0db8bb507c2 0xe94110849e8ec3 0x2b1a3b5ce811602)) (q (w 0xab437f8e4f0312 0xb5c1ce87168edf 0x158c06580c5091a 0x3b43b781570422) (w 0x954293887f1602 0x2f4453f8e8704c6 0xf941f081ad036a 0xd6c73f821d070a))))) (q (q (q (q (w 0x9d20abc12d07ae 0xe141f081b51dea 0x15dc009421d825a 0x16c62d890748edf) (w 0x8761ad81570439 0x33435284cb20e9 0x8440e58b22819b 0x6cc21b803b019a)) (q (w 0x3a041f283e1036a 0x4b41eb835b1b26 0x33610e85030a0a 0x16c20d9c1cb02b9) (w 0x3b5a0dac59f06b6 0x2ed40db421186b6 0x132e12d8436843b 0x29fc2cfcf6b1e95))) (q (q (w 0x55c13a86cf082e 0x119c25084b70ec2 0x3a040da83d7006a 0xec1f083e50796) (w 0x16c6096835b070a 0x4b41c2851d15ed 0x394684451d86b6 0x1dba352c3a505ae)) (q (w 0x1a9415f80d10362 0x14dc2a8848f0916 0x3a1c0768f3b0156 0x9d481d8e7f02ae) (w 0x6d42d884510a3a 0xe1401d83e11d02 0x153c076c12d06b6 0x57420b8bd08363)))) (q (q (q (w 0x1dac00886cf0396 0x1d840ab81ad04ea 0xd423384a1096e 0x6d407685390362) (w 0xec1f083cb1d02 0xd6096835b070a 0x96c3028adf2075 0x3a040968385006a)) (q (w 0x9bc265403586b6 0x3945a081968077 0x152c2a980cd036e 0xcc28185010796) (w 0xec74383e104ea 0x6d401a85270a0a 0x4b41ad83851d02 0x2d0407281b6819b))) (q (q (w 0x412c0db40ed83e6 0x158c076872702ba 0x5f2076c5050a02 0x3b20abccbd043a) (w 0xb40198157019a 0xec74383e104ea 0x140c1c28e810a0a 0x6d41e580350a4e)) (q (w 0x167a016c12d06b6 0xf5c016854f0a92 0x22c83a402d87ca 0xe94577817702ae) (w 0xb43678221188a 0x149c28085050a06 0xe1474083cb006a 0xb6096835b036a))))))))) (q (q (q (q (q (q (q (q (w 0x251201ac29d197d 0x22e4f58965047e 0x1c018815f1c5d 0x33614b8f9a8063) (w 0x3272076c64f173d 0x2c9c5e64157865a 0x13fc04183528363 0x353c64c82f70ec6)) (q (w 0x1eac55687b7176e 0x152c75241b58f52 0x27c438e89ef0397 0x327c12c8d3c843b) (w 0x48408c88fd10c2 0x1c0208cc037045a 0x15244f441218c92 0x195438043538e52))) (q (q (w 0x841a989df091f 0x8b41bd8a811112 0xd4e0778383130a 0x38c38886030ddd) (w 0x218413c852301c2 0x1c42265c383006e 0x132e26582fd0a46 0x27bc26581cb13e1)) (q (w 0x3adc4f641cb86a6 0x95c4f58f231ff2 0xdec3e28a9b12ca 0x72c12980ef045a) (w 0x4821a9c383130a 0x3bc1bd8a811112 0x8b44c289eb0042 0x27bc1c181cb04ae)))) (q (q (q (w 0x1ca44f7412186a6 0x1c421a9c5530397 0x27a2265c6ef0a42 0x132c10e44ff8a96) (w 0x88c112827305fa 0xe0c01b85ed04ee 0x2f2427f421d8242 0x1dfc3a481191242)) (q (w 0xdec4ef87c70f8a 0x27ac2a988fd0a9e 0x2614077822d043a 0x46609089450706) (w 0x87672d8fc313c5 0x84112c6570e01 0x27bc1bd8a811112 0x8b409089450232))) (q (q (w 0x4660778383130a 0x48652580031229 0x323a13bc1011da5 0x22c265c4411392) (w 0x25946e18ae513d6 0xd6c18d8cd489ff 0x14765728dd88637 0x14864b28d3d19dd)) (q (w 0x2b22291c35b16cd 0x1ab482245638696 0xa2462c83728b3f 0x28fa2d8c23b0692) (w 0x18646ec46059d9a 0x1b3e2ac8c308d4b 0x37623b0c5891a59 0x13d41f1876109fe))))) (q (q (q (q (w 0x277c4f4854713ce 0x1b3c4f844ff93e6 0x13fe2ad855909fe 0x1b3e199832515e5) (w 0x117e22f8eb305b1 0x13fe27f855313c9 0x38923b0c35f10c1 0x23446f8476b9bce)) (q (w 0x213a3b7c14316fa 0x191c0aa4779a01a 0x13d476c827682ab 0x1dee0828a0c84ef) (w 0x1fea3c3c6510e01 0x32bc23780591c46 0xa0414482850392 0x1d3c556839317e6))) (q (q (w 0x9ec297887d1126 0xa160a184f5110e 0x3b4a3cac35b1995 0x7ac0b647c381fe) (w 0xf444b241eb80b6 0x1fbe38287848fbf 0x32ea41bc6ab0da1 0x176c2ee83791b0a)) (q (w 0x2b5c55d858d0afe 0x214c4288e910f0a 0x842208bd71092 0xad2434c4f50d12) (w 0xa1c31048838476 0x30ac1d248af8d62 0x2482464c6ed09e6 0xd2c07f89bf07a6)))) (q (q (q (w 0x85a468c37306f6 0x17c8284217855e 0x235e54d8eb6855f 0x292c52b853914e5) (w 0x17ea492c00301be 0x12c634c82f70962 0x27bc4f686f113d5 0x19248404947928a)) (q (w 0x9cc110847892af 0x26660a1904084e7 0x114622b84511fad 0x3b1a22bc9a106e5) (w 0xea24d2c84f1562 0x13f427d8d771c62 0x3eac34b87808753 0x9bc80086168f03))) (q (q (w 0x5341d149b788c2 0x2c3417b49c98812 0x27d611d832d06f2 0x85a4ffc2671d69) (w 0x1d4404e846b0f4a 0xc3470a801d016a 0xddc0b58169037a 0x1d3c7798393187e)) (q (w 0x209c556827b15ae 0x41c1a48021103a 0x4f480141bd8286 0x28862f28bc2941b) (w 0xb5603a866705a9 0x2ec2522c0f32065 0x1dba528cb191136 0x4132322c64508d6)))))) (q (q (q (q (q (w 0x4f47a24a5b83ca 0x2b2a296c52d0a56 0x8ec4684a638f7e 0x17342964a6d91fa) (w 0x1aac23986d113ce 0x9f43318ca70c62 0x327c0ab881513be 0x29b43e28749102e)) (q (w 0x8ec01088c113b6 0x1a34326832d11fa 0x27b42ee86e10bae 0x2e64531827b0bb2) (w 0x1736371872913de 0x23f456b88d11731 0x173466c88530476 0x17ca2e6c68d0c9a))) (q (q (w 0xc8a4f6c6890c96 0x7ec5e24323940a 0x2f120fdc14d06ce 0x28161b28297206e) (w 0xe8a531cdd914dd 0xd6c008814d198a 0x29be0088cb694db 0x19ca53dc6690e05)) (q (w 0x3ac2339c7030ab6 0x6c46474a7f9d5e 0x4fc0ec81688363 0x28c054820c950f) (w 0x20561968814841b 0x39ca545c34b076d 0x9240764a9180d6 0x5d45924a958696)))) (q (q (q (w 0x9c1bc41758f2e 0x2e12551c44f004a 0x2a347558d510f5e 0x16445fd4aa79026) (w 0x1e9e3d385c29553 0x2b12557c2490361 0x23aa558c04f0096 0x12c6344ab58e4a)) (q (w 0x2b443f24ab7809a 0x2ade55b88ba958b 0x2adc563c72b10c1 0x2b4e0078005001a) (w 0x218256ac729002d 0x2ade55b8ae38e5e 0x2b9e0078005001a 0x239c573854b11b9))) (q (q (w 0x319c4614ad395a6 0x12c2ac905f0006 0x230a573c04d001e 0x2b9c473872b15a2) (w 0x1f9456988451176 0x22ee0078005001a 0x3445d8ab7002d 0x135245dc00f000a)) (q (w 0x2c5445f44bd897a 0x2ade0cf816c917f 0x23aa569c57f20ed 0xf7c5634ae78e3a) (w 0x2b9c0078005001a 0x2bde11d8b9e95eb 0xe1c6eb895711c1 0xf6445b872911ba))))) (q (q (q (q (w 0x1c4433d83c71176 0x1cac46183dd1166 0x266463788a895f3 0x20cc45d8a990e36) (w 0x14006800f15ea 0xfc42138af9116e 0x341e381930e2e 0x230c1ec8af5014a)) (q (w 0x22da54cc8ef0e56 0x16a44334af587b2 0x3454c8ad50b32 0x308a54cc00f000a) (w 0x2b9a56ac349021a 0xf6c26b4a999532 0x5545f2832d1066 0x1f443e987490efe))) (q (q (w 0xa240078005001a 0x270c1a88c4f1176 0x280453186b9150a 0x14fc29c8017108a) (w 0x13c0078005001a 0x23bc1568387014e 0x11ec45d8a9911ce 0x197422d8b4c8fa3)) (q (w 0x236476688e31fea 0x239c45d83870fa2 0x1f4623d82ad1532 0x2b9e54c870311cd) (w 0x75c3d488c70851 0x8fc1968dc7057a 0x29c04f88b30686 0x1bec02f8659055a)))) (q (q (q (w 0x20ca463c8bb0286 0x340b681e507b6 0x375257cc00f000a 0x2be43bb8b01955a) (w 0x50c37d805f118e 0xd4445f4af99176 0x342a5801715f2 0x29404f800f000a)) (q (w 0x2a6447388bb014e 0x23643e888e111de 0x2be61eb8832917f 0x2c266d088b70202) (w 0x21142208c8909ea 0x3446c8143117e 0x17c45d800f000a 0x23aa45fc7d111c2))) (q (q (w 0x21143918c8915ea 0x22fc29f8539002e 0x1400687d111c2 0x1f4654c88e7001e) (w 0x29c38186631d39 0x1f444658a9911ce 0x29c6cd47d191de 0x31ba45fca9911ce)) (q (w 0x23ac1ec83df084e 0x5c2a987170e46 0x15640078005001a 0x1f444548a9911ce) (w 0x15647c047d191de 0x144308a9911ce 0x1f9257ac00f001a 0x3c002800d0e26))))))) (q (q (q (q (q (q (w 0x2bd445446b98d72 0x1c4455a4af58fa2 0x28ac39788dd0b46 0x1f444308af50006) (w 0x294007800d000a 0x2f623e8c09f014e 0x1a3412582371c12 0x23844598ea90882)) (q (w 0x370c6e58b0b14c6 0x12446288cf007e 0x232c54c88e7009a 0xc46188bb0286) (w 0x2f346e588e0918b 0x231445b8107037a 0x2a646e188e691bb 0x2ad605388ef1d3a))) (q (q (w 0x2b8a3e8c7d11162 0x2b8e007800d000a 0x239a57ace9d0fc9 0x239a585ca990aa6) (w 0x144a586ca990ab6 0x2f544194b1d9ede 0xf641ef8abb116e 0x22cc11f8c8f10a2)) (q (w 0x3439188eb0d46 0x232c3e8800f000a 0x22fc4774b0d961a 0x21145718b0d11c2) (w 0x22a455a88b11616 0x3c002800d002e 0x3b3450088e29153 0x22ec1c3804f055a)))) (q (q (q (w 0x22fe23d8a9911ce 0x1a74471c72311d5 0x1400680170fa2 0x2a746dc48ef801e) (w 0x270c1ec88b70ac6 0x23ac35183c71166 0x19ec47788e10e46 0x1400680170fa2)) (q (w 0x22a400188c3001e 0x13c0268b0e9167 0x2b9a026ca9911ce 0x298c76688b10cd6) (w 0x2a6447388bb009a 0x344718016809b 0x238245bc00f000a 0x231e571804d118e))) (q (q (w 0x231c4588dc30d71 0x1a8c1e389c306a2 0x14e446c8ae3116e 0x29404f88b31456) (w 0x2a6447388bb014e 0x1400680170fa2 0x2bd235cc8a9001e 0x1ae446584930cc6)) (q (w 0x1240078005001a 0x2a6447380a7009e 0x13e3e884bb0982 0x13c54c855511cd) (w 0x11046448b088927 0x1ae602f88bf11c2 0x22ec0a184931196 0x230c29f88d909ea))))) (q (q (q (q (w 0x142a588450006 0x239c2ac905f001a 0x1f46007804f1532 0x23643e888dd1161) (w 0x152c29f905f108a 0x3c002800d0ab2 0x239c45d88cf007e 0x124c465804f1532)) (q (w 0x124e5728a62809f 0x19c2238c61908e1 0x186423b46718c32 0x17962f28a6288ef) (w 0x298a2f5c6190bd5 0x18b453146238c46 0x18c63188a628c5b 0x298a317c62f14c5))) (q (q (w 0x186415446338c66 0x89e30c82268553 0x298a32fc65f14c5 0x199c53146638cc6) (w 0x19963328a628ccf 0x298a330c66114c5 0x1894531465d8cba 0xa7e14f8a628c4b)) (q (w 0x298a2f4c5e914c5 0x1adc53146298c52 0x189e3138a628d6f 0x298a239c47314c5) (w 0xa6453142a38546 0xa7614e8a628533 0x298a152c2a514c5 0x2e4c53147d19756)))) (q (q (q (w 0x22c65668a629153 0x298a459cc2914c5 0x330c53146138c26 0x22fe6b38a62916f) (w 0x298a461cc8b14c5 0x368c53148c7971a 0x23666e18a629197 0x298a46ec9c114c5)) (q (w 0x186467348e1969a 0x23ae6678a6291c7 0x298a477cd6d14c5 0x2dac53149c198a2) (w 0x2b8e7ba8a62959b 0x3e12572cba514c5 0x3da45314ae78c32 0x11e623c8a6295eb))) (q (q (w 0x298a015c02b14c5 0x3fb45314b0996f2 0x243e4878a629617 0x298a586cc3b14c5) (w 0x18644bc4b0f9fe2 0x2c8e30c8fb692f3 0x298a0acc15914c5 0x18647f94add95ba)) (q (w 0x2d0630c8fa8964f 0x298a5a3cd0714c5 0x39545314b4d9702 0x103e2078a6296af) (w 0x298a500ca0114c5 0x3fd45314b4b9696 0xa9e1538a6296bb 0xaaa59ecb3d14c5)))))) (q (q (q (q (q (w 0x3ff453142ab8c32 0x2d265a48a6296cf 0x298a5b5cec114c5 0x18648274b7997d2) (w 0x2e0630c904696fb 0x298a59fcb3f14c5 0x186409945698ad2 0xb5616a8a628267)) (q (w 0x251a18dc6190635 0x288453149478c32 0x9ce1398a629443 0x298a3cac6190f29) (w 0x18645364035806a 0x29b630c8a6e94c7 0xc5a339c6190ce5 0x2a6447343178c32))) (q (q (w 0x239e6698db48c33 0x6f47a48dcb0ff9 0x233c01f88c510b6 0x14fc41e84f51176) (w 0x152c5158555094a 0x21e404f80a7014a 0x3c00680050ab2 0x1ae435a48c58c32)) (q (w 0xc27a8861118a 0x28ac25288790286 0x152c2aa8559107a 0x3c002800d0a7e) (w 0x22ec05380a5013e 0x58436086b98c32 0x9dc51a46c18a52 0xc430866306aa)))) (q (q (q (w 0x1ae400b88bb1a76 0x18640068005001e 0x1ad430c87fd0e06 0x27c05380a51456) (w 0x1400686c1094a 0x129430c8a7b001e 0x3c002800d0d82 0x1b062a1861884ef)) (q (w 0x218464483d710b5 0x5c67188330006 0x14006800f0d72 0x28ac3fe86c1094a) (w 0x1404f80a7014a 0x2be2360c00f001a 0xaec3d8877f17ca 0x5c1ea84d7065a))) (q (q (w 0x294515800310c2 0xa2435c809f014e 0x17c24986471176 0x18643608543094a) (w 0x3435a8277107a 0x20ca360c005001e 0x135c1ed8c1f03ca 0x216c1a48cab0476)) (q (w 0x150c252805f0d82 0xc4308277107a 0x5c30c88bb007e 0x3c00686b50d72) (w 0x29c0528a2b000a 0xf7c43d403f813e 0xdbc6118c6f0b0e 0x5f407786b9002e))))) (q (q (q (q (w 0x12c2a3883d09ea 0x3400286190092 0x29c0528a2b001e 0x1c8c43d4049813e) (w 0x216c13bc3d90097 0x3435c80170092 0x5a024c00f000a 0x3c002800d04ee)) (q (w 0x151c41e42778d72 0x20cc13b885b1cea 0x5c30c804903fa 0x3c002800d0d72) (w 0x27c05380a51456 0x27e1e089d48093 0x341a4835110b6 0x2a6445d800f000a))) (q (q (w 0xfc0248878814b 0x294007800d000a 0x12666986d0807f 0x34052c6b91f01) (w 0x2182053c00f000a 0x3c002800d014a 0xf64098403f807e 0x1342338867172a)) (q (w 0x13c2a983df10f2 0xfc558883d0c32 0x14053886108f6 0x5c025800f001a) (w 0x14007800d0d72 0x12c2a784a48097 0x18640078005001a 0x2dba002cab5007e)))) (q (q (q (w 0x1c32006c6df0dca 0x2aec44f800f980a 0x341bc87c71512 0x1ff2006c591021a) (w 0x1ad413886510c2a 0x1431a84390866 0x3fc728887e807f 0x38d2025c00501de)) (q (w 0x1a9c31f803f16d6 0x305454088890e02 0x1c441ef83dd1066 0x127c2518435158e) (w 0x1442d80211386 0x7b482984d6807f 0x129400b83e700be 0x21fc2a7854b0262))) (q (q (w 0xc06f88450096 0x1bbc1b68ad110c2 0x10e442d803f10e6 0x140b0870b086e) (w 0x21fc1bf9010807f 0xf644308003108a 0x1424f84a3007e 0x20f41988f30807f)) (q (w 0x35ac01f85391e9a 0xc4228fdf1c52 0x10dc392887b0dde 0x1bfc3f280df0872) (w 0x334408b404d800a 0x14e41e9854b107a 0x127c25183871c6a 0x13442d804b0fca)))))))) (q (q (q (q (q (q (q (w 0x1c94001884510f6 0x1cbc7f2404b800a 0x12c4388f61007e 0x21ec21b84390fca) (w 0x1400188450e4a 0xfc3958a14807f 0xfe002849f0946 0x2e7a025c0ff1b99)) (q (w 0xd2c026c23b0cb6 0x17c191816a809f 0x2963d9874f1a86 0x2aa053c23f0e6d) (w 0x145aa40ab800a 0x7b60028b5a822f 0x3112138c0050825 0x1418a4277800a))) (q (q (w 0xc8e002849e862b 0x128a1b6c005086d 0x1421c4413800a 0x10de00288808867) (w 0x34a21b4c00506d1 0x144634439800a 0x128e0028da8893f 0x3a1226bc0051885)) (q (w 0x147074587800a 0x1ad60028b1a8c33 0xaa35cc00518bd 0x14584402b800a) (w 0x1e5e00287968d83 0x73a3fec0051699 0x1481d41cf800a 0x114600284509067)))) (q (q (q (w 0x5d201dc0050075 0xcfc6204005800a 0x9ec42a8d7a82eb 0x9f40b68777107b) (w 0xd6c57083a1026e 0x138e02d84e290b7 0x2f62433cad70ac5 0x11ac37b8c3f1d3e)) (q (w 0x4c601b813090e3 0x21fe6c2810f1af1 0x26ca440c8291215 0x150c5268ad1117a) (w 0x2ab400189e914c2 0x17b470688810f7e 0x242c12482ed0d12 0x22ee34f8afe9103))) (q (q (w 0x371445ec54f1439 0x8ec79e87c50e92 0x1bfc4f4818901fe 0xf4c49885531216) (w 0x2c5453083d112ea 0x11fc19a48c594c2 0x14341f884091366 0xf7c498871701fe)) (q (w 0x358452c447f9216 0xc7c2a78a1d055e 0x62419487130e2e 0x2f44ba847f13d2) (w 0x154c37f890b118a 0xaba0c4ca6114be 0xabe50e82ad1dee 0x37c15788bb14b1))))) (q (q (q (q (w 0x6242a783dd13d2 0x154c48588c5017a 0x62652f86ff14c2 0x9242ad84cb1439) (w 0xabe2a38a4d09ea 0xd2c1ee88351655 0x176422083c7017a 0x11ec1d588d90c76)) (q (w 0xeae0838a5913d2 0x2904526907d180d 0x624530890b13d2 0x132e60389e888ff) (w 0x1d242a18de51439 0x254c11d8b2f0f8a 0xeac50e4835820e 0x3e9a1d5cdcb0a86))) (q (q (w 0x11fc26583ab106a 0x29844f48a411216 0x254a1d5ca5f0312 0x4345f6447f91b2) (w 0x19ec1a58931174e 0xf1c38880bd07be 0x110412482af0af2 0x25d42ad8a1d0e06)) (q (w 0x132e4718492855f 0xeac1ee82af14b2 0x290452f89e914c2 0x1ebc80342af8312) (w 0x25221d5c23b1892 0xaf40e384f100ba 0x1d24295852f115e 0x1efc3e2827b10aa)))) (q (q (q (w 0x11ac32188db145e 0x22ee5c28c76906b 0x293450e84f5106a 0x26cc38185470cd2) (w 0x298437f823b0756 0x1594001890b0042 0x2316197869d1fb6 0x43c141805d12d1)) (q (w 0x41dc70882bd038e 0x1d24295852f115e 0x20d413d88551576 0x22ec3df87c70f8a) (w 0x13d41d5846b1366 0x19a45268a1d1fde 0x1bfc38185470c6a 0x1c442bc83290476))) (q (q (w 0x242c6e58953118a 0x124c0108a610006 0x323c50e42839482 0x242c3e28a9b0ab6) (w 0x26ca41ac2490006 0x1bfc41a841f1176 0xa0c52c824914c2 0x62452082af14be)) (q (w 0x11ac7458bcc8507 0x296431a8a4d0bb2 0x1c0c2a388d9143a 0x1c4241ac55b1b96) (w 0x17dc33d86e1206a 0x287422086530bf6 0x1f1455d8a9b0ab6 0x242c12190610f8e)))))) (q (q (q (q (q (w 0x293245dc10d0006 0x23165cd854709ea 0xf4438880bd0af2 0x254c45d8a590d3e) (w 0x10bc498810d106a 0x2984485828312ea 0x297c01082af0006 0x2aa0c4c1891482)) (q (w 0x7c60f8828382a2 0x3832157c29f05a9 0xb5652c89750d1a 0x24c2217c32d1105) (w 0x26cc597810d07a6 0x2e144e7483595a2 0x1c0241acad7106a 0x297c53088351126))) (q (q (w 0x297432b8a410042 0x8ec7d348358312 0x10a241aca5f106a 0x2b44722488398da) (w 0x8b45cf48bb94ba 0xb5c1678635118f 0xe3c13e81ed00de 0x1c52467c02107e2)) (q (w 0x287403a866d16e2 0x23ac75b8bbd14b2 0xf7421489750f2e 0x2a6c4448a61119e) (w 0x1efc3e28a81155a 0xd2c45d89b31fc2 0xf7c1e38931139e 0x2982467ca5d1482)))) (q (q (q (w 0x254c46786b50fda 0x62452f890b106a 0x20d61e389ce8fdb 0x62445d48cf8696) (w 0x28743e88a589177 0x9f432a863f0c92 0x2ab4444838f0e02 0x93c3df8a81149a)) (q (w 0x298438b83f12056 0x8445d89b30692 0x62452e87ed1482 0x6247af8a5c8fdb) (w 0x1cac52e47ed8fda 0x38ec4d948bb8312 0x25a61ef89309293 0x297c45d83dd13d1))) (q (q (w 0x9245ab89489387 0x18d452e8a590ce2 0x1a7412b8d569293 0x26cc203839e9457) (w 0x92458b8e3b0d6a 0x28ac7e98a591292 0x4540bc81250646 0xdbc293855102e2)) (q (w 0x255a0bcc97514ba 0x324620439f8d1a 0x31b45ac8797017e 0xa5c5dc8619080a) (w 0x28ac1cf8a58817f 0x25265688a60880b 0x92401e8be714b1 0x25244d98e3b045a))))) (q (q (q (q (w 0x1ac2a88a1d0caa 0x14142028323024a 0x27a44ba81790dd2 0x45a0bccfdb14ba) (w 0x3f940bc411798da 0x1a3479285fa82f3 0x10161a482490c92 0x1ff424f82051881)) (q (w 0x186c36184809293 0x293442a880b08d6 0x18e429d884910a2 0x10ec25189490bb2) (w 0x26ca31cca1d0c9e 0x29641248639080a 0x114422e84c3096e 0x5e421d8fdb1fb2))) (q (q (w 0x25d44f48a5d0042 0x2a04444822482f3 0x10160108a5d12a6 0x1014228cb8b1069) (w 0x27a40bc895312ea 0x22ec52f87ed0312 0x2b0c22841799386 0x10164f480210cae)) (q (w 0x233c1ba445194ba 0x242c07f89e9096f 0x302c314802e8987 0xa7c2b48a5916f2) (w 0x18fc3248409165a 0x222438086351c8a 0xf7c49884c31502 0x27a4010845112a6)))) (q (q (q (w 0x3f6a017ca5d12ea 0x18fc3248a59167e 0x2a0444487010c6a 0xf7c49880ff152e) (w 0x29744f4890b0042 0x297c0bc802f1366 0xbe4e188bb0312 0x25d20bcc34b173d)) (q (w 0x373c00b4405880a 0x2ccc22a8257172a 0x19542f28a1d1722 0x114628186350c7e) (w 0x3bc4498ad7096d 0x8422a8b950e02 0x130e46789e8896f 0x118430084a30ddd))) (q (q (w 0x2b5c1ba80ef172a 0x140c01087011126 0x297425086a708a2 0x2a5c07f89688c53) (w 0x242c380889315ae 0x128435384510042 0x5d426b463992a6 0xf7c47580910f2e)) (q (w 0x20d625089e914c2 0x120406a84df1519 0x293441a846b0b3e 0x2e5429d843b08c2) (w 0x2b5c4058a9701de 0x91c11a827b10aa 0x2e7c44388931122 0x236c5018a2f0e02))))))) (q (w 0xc6450e85650042 0x114425b84c30c72 0x254c4ba84a10d4e 0x18a44d989e9080a) (w 0x297420289530986 0x270c017859d0e22 0x297c0c487ed1176 0x5f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5704785945),(2,869295344739164313),(5,14631403653),(6,4612172453919945162781),(7,114860497212369227316109332),(9,14631403667),(10,14631403683),(11,1008895386771816544),(16,974901),(20,257522057164194992526507319301),(21,8449433037409784873062),(22,1148535015250239645),(23,123153624596533),(24,4340913555048982131126227610738821),(26,9408857408767146664038),(29,1031440325292630162),(31,729663412841750553),(32,23576857594766550171230217),(35,13208400238713586335751),(36,13577952115535817343024),(37,10330613559580208341014),(38,4464440857750923485225),(39,4464440861049659695145),(48,9740061028098951421956),(49,9740205143287027277828),(50,9740205152083120300036),(52,59243748495756043683463301),(54,8449545644995675234437),(56,905319193217540233),(59,70125076996477583451422852),(60,900812294115631236),(61,900812294652502148),(62,900812294652559497),(69,8412580083309285474341),(71,66498483964537087903080581),(78,14942214005766452543494),(79,106115019767866),(82,4828252905907972758771989678699656469712896004),(83,299617156803692288304012959785),(85,11678236816),(91,16040444007),(94,16711630906),(95,8560158545545971130521),(99,267426484283635828720778395716),(102,6752287546632903573640),(106,12618104419006816624659),(107,25994783057009696403808272),(108,170158299319631473203682042348081885921286),(109,130869245464505973024653331),(110,76469022734171420083429396),(111,1148483880039546905),(114,117658147291287),(116,9298280477632254681113),(118,4464566969535807504420),(125,169330495365139),(139,7121267469051573248144),(140,959372284820365376),(144,139652205051969),(148,139654688219236),(149,9150544416351546679416),(152,6641571046246063448210),(153,5172539390822867684757583414083687),(156,9866139701226494640779349021149481066978768789510),(164,10256632915856673923090),(165,299617156656055272673961721881),(170,89464311009550906924777497),(171,1333121018059104294),(172,1031424931995656294),(173,819742003801809042),(174,963857191877664914),(175,963870386419851410),(177,990912328639176891),(186,62871263824369477196325004),(188,544992733476331556),(198,8707894651365021622436),(199,12544348967910376710169),(210,16913465409),(216,30528587061584315644411924),(217,963858841145106578),(218,1820693010497602818451108893502865366376618865450006249478),(221,10330325317109160247304),(222,844301404065503769207437991942),(225,309514027251132128707582812185),(229,136352327540800),(231,8560149530649933652113),(233,495233748600561796288919838868),(239,35666890738840109945397256),(245,10330613570575056158737),(246,140200686117008),(248,55314776475501594624000133),(251,139654956851228),(253,77075773269958246540673171),(262,1008902534604226712),(263,1008911880453062808),(264,824258248953725061),(265,1139547061006016632),(267,10847144907794593128457),(270,9335115476717469696064),(271,124825206662251983023669283),(274,206716307161129),(275,100067035111527),(276,7084364974254520827968),(279,15237474508084322050083),(281,119989614136321549866778630),(286,3457018417210073632517848702781493931560738841),(295,3210116308882340356121),(310,8707894651363544899717),(312,140200551866512),(313,4827778054639216519737397866684518),(315,140200551833744),(317,3383639),(321,824254399589310608),(322,513165417194493137499368051697914164224006),(328,10846928735012546469922),(329,10847144907794660253730),(330,10847144912193109418018),(332,92919941062758),(334,96218610196582),(335,100616656707686),(337,100616522457190),(338,100617059360870),(339,70126036357782601903415398),(340,783718705347706983),(341,75264081699544476282822759),(343,7416415369282788204646),(361,1387138925356883993),(362,881482225007950949102931058741),(370,3209981195944173182996),(380,117660630065238),(384,138552692867137),(386,1711436585126092892),(387,108203214755541699262816303),(392,102266461061291),(393,31133566489239492302782484),(394,12819243169),(395,16040468583),(396,123159329734856),(397,529893651848868175432467521639),(398,140200484659367),(401,112710814679172),(403,107599010095646715792498733),(405,3791270979592536053018604915250385118984011782),(410,1121519458960719956),(416,105564995944616),(418,25692736069540179337207812),(425,959372284014633024),(426,463926290647719977),(436,120409074065540),(438,116009349562500),(440,2029380556482165260308),(453,139650930155641),(454,1121482075565359132),(458,12102005421855090442248),(463,66527231909933),(468,32519805371484503681167478438865655560670323720196),(469,3800322043400073617449),(509,119686534117683002794442758),(510,3210116305033915211784),(511,559605119375428575655932231843),(519,842273747377504358),(521,120407396073604),(522,1535757713060167700),(527,1387164214258737197),(528,17114800297),(534,179227241136199),(535,10920940895137379459110),(537,124805442584708),(538,109412279795844),(539,8117526761969183522948),(540,97867407704196),(549,11953868503918762827780),(550,11953940561512800755716),(551,11953940565911115702276),(555,1387210952025743396),(559,5111754073824989250821306948059269),(561,1026937276964864197),(562,954875284611965060),(563,1026932878649892996),(566,7261909810680061145035885890830374),(567,179227241021511),(568,13423403111),(569,118210990497894),(570,14362935495),(571,14362927207),(572,8781668110260619231334),(575,1121519459363455016),(580,138548934615068),(583,206716307161161),(585,16711983206),(590,14942340130748496445506),(591,7121267469050499432550),(593,108314177724548),(594,900808995714924616),(597,309516445619338755868593823814),(598,13134550210374026240036),(599,269896318663066720822047588356),(600,881503981245039526144649830436),(601,14499591243684718878724),(606,114912388055181),(613,140204444524737),(618,114912656949392),(619,17114341520),(620,139654890201241),(625,99135754568056224639819793),(627,14462679743887837822992),(631,140203705983159),(632,1576312652513886238),(639,1121501872479477824),(648,69288058043844768866875220448814374918),(654,17114800357),(656,732918538042295384257480433689),(657,1031424932129874068),(662,3813588059175486948344135645567639285800157188),(687,267426182052122370021991555097),(689,1387164214527172653),(692,8560181067393338253414),(693,139100368601146),(695,1148520721599053990),(696,124834135071054884078067732),(707,950359038520238226),(714,765104375006768962043948638231),(719,13208400240362920927302),(720,17114292379),(722,103367511427536988855222294),(728,31435871586986662495100969),(729,463926290916220973),(730,89464348029142593159110664),(732,9298154428528259072029),(733,2150175607069896720337866078683142),(735,8032096675049588280127517135863814),(736,1576312102422495262),(737,1648378493627318318),(741,93393098625440303915671572),(742,475414917993410568711016128553),(743,104465887043750),(753,2150187987981889525463080228667396),(754,15369789542),(756,15235047526),(757,125359560605799),(760,108203325431499792375685158),(770,529902413682989954691817087001),(777,8707894634869326946406),(780,7121267468501817540761),(782,487333200953225686813293327080006934134818),(785,128108339716198),(786,131407277514854),(787,131407277252710),(789,105565331071030),(790,1071984269831225446),(791,1071984269830963302),(792,1044959371652808806),(793,1071980969417031782),(802,1022615545935300524109549985817),(814,136904835899494),(815,128108474212454),(816,128108473950310),(817,136904835670118),(818,136904835407974),(819,128106594902118),(824,1117020815994978407),(825,1121521662816362599),(827,11437409201753074081823),(828,126941712560545388294848554),(835,123315045777652445849600045),(841,11068393247788337758237),(845,9150544426797242687608),(850,2089063),(855,11990680904179520684036),(858,106114751733918),(859,140203772993638),(860,959366238378934421),(861,17047609518),(862,76171514163677233965932569),(863,3800484190580992712724),(864,70124818805112594830000230),(870,9408960999804443615394),(871,2150158270771006118236879430336518),(873,9150314730021503279224),(876,17047224441),(883,302093036513265115335368261654),(888,4464598511229094699049),(894,138555109671032),(909,139102919499930),(915,959382731590189211),(920,11364059142792415715348),(921,14352044320389790793794),(922,14499438098204019703812),(923,36574359961388218787110948),(924,1825580282690812405835944039596036),(925,2515281263158786803703400460992540),(926,126033652970105136648265733),(927,15089733908562725355524),(928,15089787958356128956422),(929,14610172612439680614406),(930,36573843421020160293896212),(931,93394131737694472273362980),(932,3481897),(933,3514653),(934,1582216129874555527191914881269764),(935,3547417),(936,193140408490553001469529890820),(938,3252489),(939,3318025),(940,3350793),(941,14315015690164528848900),(942,3219725),(944,7084364974253111541824),(945,14462598659850004201478),(946,124824616366432827151122451),(947,14794640053176776130566),(948,257522661737771761182796259363),(949,93393319986369189638496281),(950,128451984121095870547787811),(951,1022615545308111225603223904281),(952,15532708014095745040434),(953,7896030721796641939608),(956,10367534095717563441190),(957,12544200348022356516869),(959,3514649),(960,37783433332437439970910249),(961,3219739),(962,15237560108916392214578),(963,1693419988264460329),(966,14499618272979467206722),(967,3547421),(968,1947304459941199242945950717706246),(970,6752323574880300875879),(971,106114550341785),(972,3481929),(973,3252517),(974,123615100264523036400721926),(975,3186983),(977,3252519),(979,1328622920084013102),(982,3449129),(983,2531625),(985,3547433),(987,3416365),(989,3481901),(990,3547437),(992,2531609),(993,84628386433217749590450201),(996,238047958835220),(997,1031423832416788613),(999,3449143),(1000,1031442525658071142),(1002,3547447),(1003,3383611),(1004,3416379),(1006,614067226774209781192432091256),(1007,1139516271390883884),(1008,841835801074019975150191583252),(1009,837725059920863261),(1010,139648849559684),(1015,124826203092707527279206450),(1016,3219781),(1018,3252551),(1019,3252549),(1022,7121267468501817434214),(1023,1144051210186719272),(1027,3449161),(1028,3481959),(1029,3514697),(1031,206718655995932),(1032,1062977070777671843),(1033,14610298737421724516418),(1034,10920940890739064381445),(1035,3481969),(1036,15053020595190753755202),(1037,9150269673679700271125),(1039,257522660409556646080314417160),(1040,3449173),(1042,187470289600532),(1044,1387155418031357977),(1045,35666780080896418228256788),(1047,3514711),(1049,108312969625746),(1051,13577880057941779415088),(1054,1022574139598789424553990078486),(1055,1837521430901375006),(1057,3514721),(1058,954852191243370580),(1059,1693419988264230953),(1061,8707894651364685750405),(1062,3449189),(1063,13208332683068834390054),(1066,3383655),(1068,3449191),(1069,258645008621725135728852803825171775561736),(1070,272378244514514779922241994774),(1072,864780198695960640),(1075,1950114167948484653),(1076,11419342028679037323815215699190685813755487748102),(1080,32644797613785568709779478),(1081,1116981777828708472),(1083,107605761626497342771732516),(1084,729666712316706840),(1085,1134996176338190460),(1086,12617996332616766644249),(1087,462800802524104500534223318288927811608582),(1088,59155696687063147003291630883507183661),(1089,869295345208918160),(1090,8412471988114417819676),(1093,3449209),(1094,990909029164671124),(1098,527417468764034219185229938824),(1099,1026913082406707240),(1101,3416445),(1102,62870636635070970534658181),(1104,9187509997279993208996),(1106,1067470223769706644),(1108,1031441426146426982),(1110,14647012061241271173124),(1111,108203214755541697383751721),(1112,1062975417483550822),(1113,115460667629670),(1115,1121526064956604518),(1118,1121519466812538952),(1119,1062975419631042662),(1121,1062975419899781222),(1122,5050874634691820575425637466415124),(1123,743160465949368370),(1124,103370942927299899061624902),(1125,70126036357782601903390822),(1128,93096623027554059869782041),(1130,2548021),(1131,1914086473259720749),(1132,16711491686),(1134,69218936178212807294337126),(1136,1062977070777794662),(1137,17114341479),(1139,631380855907198485803731140649),(1141,140200685985894),(1143,8449369985366539518054),(1152,279253417023684628),(1159,74960411403094023478378598),(1170,540479238646857753),(1173,119860458913820),(1178,7084410014100092207265),(1185,17114341551),(1187,614087175341573038635330568237),(1207,9335119980317432447020),(1212,963864886244073516),(1220,94912114086816707875545129),(1223,119860459110452),(1228,3210012722242485723161),(1232,102266795630643),(1234,32644797613785567904186404),(1235,89464237222574612355031048),(1238,6653284013773255429744325292130308),(1243,8707894644215712481413),(1248,1031433177661751398),(1250,37782916828106975730901037),(1252,9408708772937214402707),(1254,107598382910851808959569961),(1257,4464580495727986647085),(1258,12483231802),(1262,797232803100295327),(1265,119860459208768),(1270,13134644785966536532036),(1274,32642952709671524061315084),(1275,125358956970084),(1278,70126147164364328548991108),(1279,8560320680630114459781),(1280,616563358389612630462206115942),(1282,77075773301490041740353689),(1284,11474406286437630132246),(1286,7951551351285401212577852564906003),(1288,1582191373794258791633498526580740),(1290,136354073247864),(1296,1062975417483559014),(1306,106106362101788),(1308,138553096503420),(1310,1067465273215590563),(1314,169328347652115),(1320,126035128867289459990429732),(1325,3578907060873059311624),(1329,6752323574879495544935),(1333,139650929729580),(1334,1148510275164594279),(1339,1878047778421514265),(1340,103367511400512091415044121),(1341,16711983305),(1342,7379512873936181411912),(1343,267425577441638605167442239513),(1344,3416373),(1345,3088693),(1346,140203706032315),(1347,10330424396301230874644),(1348,3449141),(1349,11585104749883287748634),(1350,2150158270771006118228631549427716),(1351,864796144299327633),(1352,8560320671284265689221),(1353,3416405),(1354,4464566969536210182189),(1355,169328482099220),(1357,3481957),(1358,2924853),(1359,4538385488073688784932),(1360,14647012050793696116740),(1361,802278236434763903477767118898),(1362,25942680003081725013854013281011702741382419578886),(1363,79328117625505128707080826445785139720091936875397124),(1364,15385147554159988547604),(1365,1026915284316102803),(1366,3383607),(1367,30528587061584316181356564),(1369,124259512311955),(1371,84628238598039886771691528),(1372,169328750534676),(1373,3514709),(1374,37783433354950488090910740),(1375,1121506268646391880),(1376,1387164214258737193),(1377,169882667630696),(1378,869295344269279364),(1380,1387164214124494893),(1381,1387137825644060713),(1382,968389382095683686),(1383,2793781),(1384,17114341559),(1385,1531292598890307604),(1386,3394583760614552150045),(1387,3547445),(1388,13577744951052738560048),(1389,990912328639176863),(1390,1071982616738316390),(1391,124259109585043),(1392,104465887043734),(1393,69218382631766610765037670),(1394,8449401512213265662054),(1395,819740902075195420),(1396,2089023),(1397,125908175700131),(1398,1044961021927252132),(1399,7896030720147173081234),(1400,138554371711148),(1401,2150158270771006118235229424582662),(1402,1121524407165583400),(1403,4464580469339371970601),(1405,10957897434779428896790),(1406,110511187230806),(1407,139104060350560),(1408,15238159087663946547222),(1409,110511187230804),(1410,4464580490782332067860),(1411,1697903794266341396),(1413,8449568167940607778918),(1414,855784545856962662),(1415,8560113507351143981158),(1416,14020088513050138288157),(1417,1531271707766587412),(1418,17114341563),(1419,574473093641755076055350182020),(1420,3416421),(1422,304565894498710824090092585028),(1423,8560158545546373832840),(1424,100616656674966),(1425,954863184547471444),(1426,869295345141883030),(1427,136353804116071),(1428,1396149973036736550),(1429,257522057164172478927826354196),(1430,140203706032311),(1431,1387138925356941332),(1432,1697886199932551188),(1433,8560320698775009566884),(1434,32644797613785568709779494),(1435,3088681),(1436,88521357598816),(1437,139103590645933),(1438,8449433037409314996326),(1439,1139538264443166822),(1440,963875881360351296),(1441,17047683137),(1442,16979435613),(1443,963870936511217766),(1444,1139536611417333862),(1445,9335083936124767674470),(1447,196266382622740),(1448,1535756613347213332),(1449,30528513261097222461005844),(1451,100616253915238),(1452,1044931881915932808),(1454,616563358463453651052084396134),(1455,140200283398294),(1456,614070551762994123787824332920),(1457,12886458432),(1458,9408695258839394877584),(1459,1031432078150107238),(1460,16711753897),(1461,1031433178601300070),(1462,8707908163813708046537),(1465,725165861937872960),(1466,9150611980239077974053),(1467,196266382737444),(1468,855784546461098086),(1469,37783285735956404582653972),(1470,529893348694783285178199670809),(1471,12618104422856248696854),(1472,554661822510717087062948126745),(1474,169328750534692),(1475,105563586240540),(1476,138548935073820),(1477,1387141124380270633),(1479,124259244089522),(1480,8560320698775009304709),(1482,1139531116543770772),(1483,386269332112014665571836854288),(1484,138551350796352),(1485,3394583760614820585492),(1486,869299193029795985),(1487,544992733073653796),(1488,107605761608481292780216356),(1489,1764762774112797123438590556241924),(1491,881488572200419183259267137589),(1492,11437445230550093021225),(1494,968374537145335961),(1495,12101501001654193168392),(1497,8560320698774203957381),(1499,11437512782895236112425),(1500,104465886945443),(1501,53198971810228306418278551),(1502,206716307038281),(1503,138548666179608),(1504,12544168821175362166809),(1506,9408663734191557648528),(1507,10330505466592283009044),(1508,84628386370159656615223316),(1509,9408704273736170651806),(1510,12544240881519320178708),(1511,881516070503235676835785506836),(1513,102762421346442267177754644),(1514,102762421346442267177951261),(1515,13134568224771998818340),(1516,13134568225872584286281),(1517,1603340847951945795),(1518,2109586016971110472057951929704456),(1520,22065294469363942759276564),(1521,118209782268051),(1523,1031448573240443021),(1525,4464643547771903033364),(1527,1955517018993661739016),(1528,9372067513856114532461),(1529,11437373172956055093273),(1530,963870936913961112),(1531,10921224649951651635208),(1532,119860458881048),(1533,1878051627853062164),(1534,15384998935372285378580),(1535,11363649243207575085076),(1536,1582191373794443236556237485244420),(1537,169328482099236),(1538,1531291499445788692),(1540,255045572327589054522597621764),(1541,109413689352324),(1542,267426484283635823224025587732),(1543,37782916828106975730884644),(1544,57430876315714855898464410),(1545,252563344060155608334577418256),(1546,1387141124380139545),(1547,11437512780696078565398),(1548,1955580069388444942356),(1549,1955580069388444925960),(1550,10920927384338698674184),(1551,3136185210800812793864),(1552,116561118437460),(1553,3394583760614417907732),(1554,2810185),(1555,19608222558518589801579323847632035910),(1558,10330568524683177787400),(1559,11438129808479778914342),(1561,1387141124380196884),(1562,8560194570494699421841),(1563,17114292407),(1564,8560320698774472695972),(1566,1117002666804584489),(1567,12618104419007823659030),(1568,62870636635070971071570060),(1571,5756068744873541566485),(1572,1387138925357015081),(1573,1026913077574344741),(1574,37782916828106975730901028),(1575,93701159931524692765458473),(1577,3394583760614820585497),(1578,7822230225905956069522),(1579,1531274456680013844),(1581,257507548283359593711190442004),(1582,544991083940454441),(1584,1026915276597567525),(1585,124258908168355),(1586,1693419988264460361),(1589,1148518522240098457),(1590,106115691372688),(1592,106115154411564),(1593,8449410519962276364451),(1594,53501203269633363779174548),(1596,31133566511757491043901476),(1597,106115422937254),(1598,119997251088368065889599494),(1600,1148524020133920928),(1601,12101501001654193168409),(1602,138548666441752),(1603,13171304057792448725017),(1604,3726625148993387438105),(1606,9297974263098257735804),(1607,13134536690777708666916),(1608,1387155418031472665),(1609,2695465),(1610,27404360062709763976092039114932252269254893764612),(1611,9335119980317432512564),(1612,90673421170501635002310673),(1613,89464347758918368374235141),(1615,10920801280799883427865),(1616,124259243802771),(1617,10330613552982870097937),(1618,25691703047370651400871958),(1620,881516070392483148200608563220),(1622,108203214751036998446268454),(1624,51343196109873635959484802685452058630),(1625,49849214274198931265674694322282496021),(1626,3136315816840481808389),(1628,107598235323386772274618404),(1632,7822153659764220010642),(1635,124256760553619),(1636,12544222866021097381913),(1640,1008892082800304153),(1641,2089071),(1642,7896030720147173081237),(1643,1042400828112727316184940355592),(1644,107598382910851810972770345),(1645,12581165904211053658148),(1646,1072111389055576442782519336968),(1647,136352327729249),(1648,138555109081185),(1650,10847144907794861588519),(1652,13171443686975231017028),(1653,257522057164195006273020002312),(1654,13134568225872584024105),(1656,11400556238304780255240),(1657,1540348728224424015),(1658,3136225745947647483926),(1659,3726656680787848871941),(1660,14227767359),(1661,1878033483763654697),(1662,9150616477794412150904),(1663,1031434827398979717),(1664,1531277205727518740),(1665,1603340298196131876),(1666,136352395354232),(1669,9924807708507631837218),(1670,1387155418434150425),(1672,136351521972276),(1673,267425577257171164430682325012),(1674,100617461162007),(1675,881516070392483148201413910548),(1676,7971868418978875625020946746196004),(1677,1860053724232704050),(1678,1531276106215890964),(1680,3791507817615253956627998588333557120564887568),(1681,10883876259756947587076),(1682,1531270608053706772),(1683,35667296639277774712512585),(1687,139100368142364),(1688,89464347903035205851840537),(1689,8264956587270854148140),(1691,9150400302811999830056),(1692,13134568226422339739683),(1694,105564659392553),(1695,819754096349077556),(1696,108207679151342560238952546),(1697,10330361344806667583505),(1698,89464347776934416151093256),(1699,1148534466164719670),(1700,1148524020133937302),(1701,1148524020133937318),(1702,1148524020133961894),(1703,11437512782895235981337),(1704,10920940892388331905032),(1705,1010261835289819438783794733076),(1706,89464348029139843910148101),(1709,421969742677092898114105378711087295365124),(1710,89464347821974261319671843),(1713,7010586999660775391376),(1714,564532698138107373520033136656),(1716,37726371519691933470824745679074433960165406457860),(1719,10330613560679854186504),(1720,1008905828776116252),(1721,1531292598890307652),(1722,11437445230550361497641),(1723,262469585527588075253608267780),(1724,250093812170447533423001124868),(1726,13134568228071808999492),(1727,10920972448372451778596),(1728,15052993565896005427204),(1729,13134563722822712401961),(1731,4464598511778850562084),(1732,1715922041267961924),(1733,124259512262803),(1734,9187527986383426224180),(1735,1116992225403764856),(1736,30528956027997586175721480),(1737,100617461989524),(1738,4612140911130032021512),(1739,1008912431013691420),(1740,1008912425845882908),(1743,881516070650823149022048067652),(1746,107599010100150317097525289),(1747,124830999246169991707115590),(1749,255925562459823666745485889574633388269659750064504836),(1750,76473118411316372855619747),(1751,100617462005910),(1752,963870387829194903),(1753,31435871731112846156939289),(1755,855784545655709849),(1756,107598382897332214319980589),(1757,17114194087),(1758,46733808017427),(1759,1135013217291304988),(1760,990912328639078547),(1762,10920801290145732263961),(1763,250085952602926880966257614870),(1764,1891547581784653856),(1765,16711983273),(1768,10367601642015057035286),(1775,3579060210200169848857),(1776,292170473846215003929512673288),(1777,11400416626716331769881),(1778,10920801279150615986201),(1780,71335183677961896250147016),(1781,84628386370166254490329113),(1782,124825944802264998271008838),(1783,1049464070926041191),(1784,124825649627337670324174870),(1785,2393596711475411674342545016012868),(1786,12618104422856248696902),(1787,89464347812967062064930824),(1788,1582191373794258791636246970105860),(1789,1139547058119573532),(1790,881516070650823149021578166292),(1791,12101528030949210136584),(1792,36573843421020160629440532),(1793,207261498900500),(1794,4464643547771902918676),(1795,1026922973514604573),(1801,11363649242107258019859),(1803,36573843380488864300179485),(1804,13134644787616005259300),(1805,30528771529030002891366470),(1806,267426484283635819374929559620),(1807,982944339723124794798035222532),(1810,103366957998189880329822233),(1813,103669226418631031535222806),(1815,7121204404911619604625),(1816,2150185509078721673959301611405318),(1817,250080512621206049824081870856),(1818,981896881436541108),(1819,130869429954477903000576008),(1820,1765463836863447070),(1821,544992733207896100),(1822,31435871731112846156963865),(1823,6715371477258046119973),(1825,9335169524312118607992),(1829,954846687443263509),(1830,17047224417),(1836,234970917046957106232311787439121556788302328103043078),(1837,139104060399829),(1839,12102005421855090458692),(1841,1603340847884836900),(1842,1603350193733672996),(1843,139652406386808),(1844,12544240880419607224340),(1847,954868685662224433),(1850,3579060210200035606557),(1852,1044930232648343685),(1853,1044931881915957381),(1854,64684283672963038772920357),(1855,1148518522240229545),(1857,64382863798220936614838405),(1860,250085953230210760012963512345),(1863,11363649242107862163476),(1864,309521886043808464728631189572),(1865,139654688407705),(1866,815249400096039045),(1869,3800484171886946000916),(1871,2924887),(1872,37783433354947741056475161),(1873,15495746963707577983021),(1874,15033958525),(1875,309521885896220996391800479789),(1877,119988322805682997972582406),(1880,102762421346442267177754649),(1883,1603338098971156525),(1884,7121253928561850228788),(1885,869293691444699188),(1886,9150400301163202388088),(1887,74961333807872046344994936),(1889,1116993324915392632),(1890,11363649245406598373396),(1891,13134568225872584187940),(1892,139100770631708),(1893,12544222867120810532893),(1894,3800421132487614603289),(1895,107598235323386771469148165),(1896,12101528036446298488900),(1901,881516070650823149021578207252),(1903,8449599694786998206597),(1904,7084364964907732607040),(1905,138550679707702),(1906,2068969203979851894350259825983492),(1907,138555109081153),(1908,154484940767252),(1909,29319144589002841736323097),(1911,16711737497),(1912,125357748199465),(1913,11437373172956055117849),(1915,1008898681950707761),(1918,138555109671036),(1919,17047715961),(1920,17047716088),(1921,1135043460841013357),(1922,138551351017593),(1923,138550545686580),(1924,138549740380200),(1925,136352327770232),(1927,17047224445),(1931,495231025565569714135125794841),(1932,17047683197),(1933,136352327770176),(1934,15975348768584749072392),(1939,463926290513543213),(1940,3984960646211776692265),(1942,3984960646212179370025),(1944,26296534919090384597655577),(1945,17614319690372887953074601550686601222),(1946,36574359943350728385601561),(1947,89464348029142592689324040),(1948,968389381894627481),(1950,1387137825308483604),(1951,824256599484997779),(1952,1540295950055694343),(1953,103367511472574634396368969),(1955,12101528036447238037572),(1956,102762421292397422382063641),(1959,7379400247656378327068),(1961,74959525675627517491986504),(1964,1603346895064113193),(1965,13134568224772870971428),(1966,564565343267803087557919940633),(1967,123158188204128),(1969,1932057985513848840),(1970,138549740183592),(1974,963854440950579284),(1976,1139547059999383672),(1979,1139547053220069404),(1982,7084364968756828586048),(1983,1261090910939324424),(1987,900812292571865128),(1988,1338772745269375909803418336673796),(1989,1121513417418399840),(1992,8264956589474239889504),(1994,1008923972261961824),(1995,6752301060730723270792),(1998,1387164214527172649),(1999,963880279406862408),(2002,139098757988410),(2005,13134644787066249257001),(2006,1441292072853569568),(2007,105564391546920),(2008,954831296360972316),(2010,138551350992960),(2012,9150544416351278243960),(2013,103370979897314603919138838),(2014,139103590686925),(2015,963886876476629076),(2017,139103590588621),(2019,138552692973652),(2020,1008906380075917408),(2021,139652338999399),(2022,3088713),(2023,1139527264494059564),(2025,125357748330601),(2026,1387164214124453908),(2028,125908712857797),(2030,8412616112100734443564),(2032,1387155418165714973),(2034,139103053717600),(2036,9150616484391481917560),(2037,11400574281844173340708),(2039,50583239565331),(2043,139098757431340),(2045,1391662868097171476),(2047,99516809420947),(2050,1582208708279871308746537518120969),(2051,10920936398135492943908),(2052,1144013822027309205),(2053,9371977406678926770308),(2055,1603406818917769252),(2057,292180146544188121310654791688),(2058,89464975092337560468619289),(2059,102262634897459),(2060,7859128216003466666008),(2061,12618036868861838139465),(2062,12544240880419607257117),(2064,102761830983068565259853837),(2066,15827774829740914409480),(2067,130307430383661),(2068,14646958014196714102818),(2069,1387155418165714969),(2070,30528587061584316315639828),(2071,9297974253752878801020),(2076,30528587061584316315639837),(2079,12618104422306761334854),(2080,2287643992258494275606),(2084,8265100711259184210016),(2091,74960153085638142573183096),(2093,13134568224770857787428),(2096,1387155418031357981),(2097,529870376669163829950157144080),(2099,15680200880999730036744),(2100,85837312243812533516058644),(2103,3210116305033915269145),(2105,9298154421375527026716),(2106,14631403698),(2107,1531274456948449300),(2108,15495760477255641989168),(2109,8264979114614571147327),(2111,4464598511778850578468),(2112,4464598511778850578477),(2113,1121522216329805864),(2114,1121519459229237288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297c01783d91329 0x1c02202cf5f0313 0xd6c3e54451960e 0x130e2f286ee896f) (w 0x323a314cc8717ad 0xf8c4ca4639847e 0x24c23e5ca5f005e 0x144c1f282f70346)) (q (w 0x214c42887bd1576 0x1a3411f86390362 0x13d43e58975065e 0x110452f8547149a) (w 0xbc4ca855b143a 0x6244f480031216 0x254a3f6c40514ba 0x298452087ed0842))) (q (q (w 0x108652c840514ba 0x22f23f6c2ad01bd 0x1fb44a9907b1d12 0x297c1f28cd114c2) (w 0xbc4ca85531216 0x101452e818913d2 0x3a2468a8dc6906b 0xf3441a854f143a)) (q (w 0x254c11f83e519a2 0x10842a9890b0fda 0x26543e58975065e 0x27a45308a5f005e) (w 0x29642028a5d0312 0x297428e8a60805f 0xbe01784050313 0x277421444058e4a)))) (q (q (q (w 0xa8400881b302ba 0x102457085cf0d9a 0x37220d9c3d514c2 0xfc477b82a199ae) (w 0x29840168cd110b6 0x17c32381b313d2 0x3e540b089531702 0x153c50e846b0a72)) (q (w 0x29820d9c50d066a 0x6ca210c6ff0fda 0xd7c37741b39b96 0x1b3615388cb15da) (w 0x124a292c5250709 0x236446541b38366 0xcb41ea89748f97 0x6d40cf8a50906b))) (q (q (w 0x8fc4d38dc70f56 0xf541eb89751262 0x236c5018a2f106a 0xbc0a1868900be) (w 0x18d433289531d4a 0x26cc7c580bd0f96 0x1bac1ad835d06be 0xcd401781b314b2)) (q (w 0x153c23a8a1d0a1a 0x17c4d3419f8a72 0xb745d18166836b 0xbdc69c81a30342) (w 0x29443bf8c9905e2 0x1eac3d887b71632 0xf5c05e8931036a 0xcb439289e90782))))) (q (q (q (q (w 0x28bc00c826912ea 0x17c01786891406 0x3a920b3c385045a 0x6d613a81a187aa) (w 0xbc824838502ce 0x59e4a981b314b2 0x2f44f48ef71e61 0xbb41e48d7107aa)) (q (w 0x17ec23e86d084eb 0x9f431986ab047e 0x1b8c37083930a5e 0x9ec58c886f19b2) (w 0x1ea43d587ad155a 0x9d44ba832d134e 0x2d1c4d98f8b0286 0x1a2402f81670bd2))) (q (q (w 0x58431a866512a6 0xcd401781b314b2 0x153c23a8a1d0a1a 0x59e381819f0a72) (w 0x9ec4648cd50a4d 0x21242bc827d0876 0x3eac3c089a519d6 0x25d43828697047e)) (q (w 0xbc1e083d5017a 0x11ac31d8f950bb2 0x136c833419f86b6 0x1ec0b680d10efa) (w 0x1e5417d8269026e 0x9f43bc407b82c2 0xe140778cd502de 0xa841f6832100f6)))) (q (q (q (w 0x216c1f882770822 0x2984016820f19a2 0x17c1ad819f13d2 0xbc38582ad1702) (w 0x18ec29c8f9502c2 0x287423581b314b2 0x143419a81670a9e 0xfec02d816a805b)) (q (w 0x29843b780d90eee 0x18ec01788db145e 0x13f4550814308d6 0x26cc0a183510dce) (w 0x3bc82482150ee6 0x3e540b088db1406 0x143419a846b0a72 0xa41e080bd0e0a))) (q (q (w 0x176431d83d512ea 0x27a41eb893102ce 0x287401689530842 0xbc0d98a590a9e) (w 0x1dbc3bb816c80f7 0xfec530805b03c2 0x1b9c27e8aa101b2 0x28bc0a183510ed2)) (q (w 0x1c1423588db1406 0xbc2ec863b0052 0x298413e8d4a81b3 0xd6c6c9822d134a) (w 0x1a5c03d80d91366 0xf5405e893112ea 0x10844f483c107ae 0x3e5450e802d12a6)))))) (q (q (q (q (q (w 0x59c29c854f066a 0xbc28681b314b2 0x10a41eb820c805b 0x1ee38c8317016e) (w 0x1c1406cc5911d4d 0xf5c05e893102cf 0xc4f4802f0782 0xf544ba802d1482)) (q (w 0x1c0c31a866f143a 0xb4520800313d2 0x372c52c419f92a6 0x3a420cfc953033e) (w 0x287422086350b22 0x290401787030cc6 0xf5c49841b3805a 0x27a401786890366))) (q (q (w 0x6ce0168a410006 0x6cc106c705013d 0xc4f486ff005e 0x8320d9c02d1482) (w 0x16443c0420d8dfe 0xf5c1ea893112ea 0xc4f4802f041a 0x6cc0cf802d1482)) (q (w 0xd444c4823c8367 0x2984204807a841f 0x150c50e820f1366 0x1ecc410818f149a) (w 0x228c44f8aad0fae 0x28bc348870d1132 0x25d40cf81611406 0xf0405e870507aa)))) (q (q (q (w 0x27a41eb89310b22 0xb4520802f0006 0xb60d98a590926 0x30fa03dc14d0f29) (w 0x2874323846b1c56 0x154c52082890ab6 0x29340cfc02d1216 0x26cc4a98137029e)) (q (w 0x994249807b1f92 0x24c20a7c02d1216 0x1c34392859116e6 0x109c38c41b3805e) (w 0x188480386ab13d2 0x226445188550f66 0x83e23586470512 0x27a442f87b3200d))) (q (q (w 0xbc36d820d0c3e 0x83c0d942158512 0x18843618dfe841f 0x1ea43d888551016) (w 0x83c0be8051056e 0x2984348832d042a 0xa242f68d33045a 0x191c01785531482)) (q (w 0x156c50e846b12a6 0xe0c1328547149a 0x26cc0a7802d1216 0xb4485807b1f92) (w 0x9bc00b82650926 0x156c6938a1c80f7 0x151c52685531482 0x1a24016890b0df2))))) (q (q (q (q (w 0xfb20a7c02f14b2 0x5344e481fb16be 0xbc385825d1f22 0xdf41c1802d1216) (w 0x29840a789b30ce6 0x53e03d802d1216 0x83452080d91261 0xba0fdc55307ae)) (q (w 0xba0dac07b036a 0x3a94016890b03f6 0xbc0da826912ea 0x242c2ad8a1d0c96) (w 0x236403d8a59005a 0xf5c752407b829e 0x110474885911262 0x2f438285531482))) (q (q (w 0x3ffc00b8e9506ba 0x1a24016890b00f6 0x242a0a7c64b005e 0x28820dac02d0ab6) (w 0x19ac03588a108be 0x3bbc50041fb8556 0x8563898a60841f 0x68601781a112e9)) (q (w 0x215c0be889b0365 0x11ac0cf8621026e 0x151c10a8a4d0d56 0xa247e486590e0a) (w 0x254c10781a10d22 0x290438586eb03f6 0x28740a78a590aa6 0x3a541ae80bd036a)))) (q (q (q (w 0x5c0918d931366 0x1ec016890b1ffe 0x2d94214419f805e 0x5ec40f89e903da) (w 0x29840cf805100ce 0x83c0d082ed065a 0x154c0fd89530cb2 0x6d450e814f14b2)) (q (w 0x26cc375802f0e16 0xd7405e81231b26 0x1ec7ff80171d2a 0x1c0a00bc02d1216) (w 0x156c156807b9bde 0x29320a7c02d1216 0x227c410854718ae 0x25d438286910e1a))) (q (q (w 0x3bc1e083d5017a 0xe1408f89310b22 0x5c1af814f04b6 0x3a94017802d1216) (w 0x154c520411f805e 0x47e016890b023e 0x287460685471499 0x156c34485d90c6e)) (q (w 0xb4485802f14b2 0x156c4fe414f9482 0x240a785e70cd6 0x3e441c2812701de) (w 0xd7c008811f12a6 0x5e016890b002e 0x2f4498816712e9 0xbc1e083d707aa))))))) (q (q (q (q (q (q (w 0x1c0c31a855b143a 0x124c52c85531482 0x3a94016890b002e 0x1d1c1bc4017805e) (w 0x47e6e58a5c805b 0x372c0a7c71d14b9 0x2bb42934167805e 0x59c52c417b88aa)) (q (w 0x2a0456589531592 0x59e1a489750f9a 0x29745648acb2109 0x254c5d48492833f) (w 0x47e1a48a5d023e 0xcb42a98c9f1215 0x2e9c50e84411482 0x1d2452e87030cc6))) (q (q (w 0x254c7d582490d2e 0x67c3e28a9b005e 0x59c08f8a590692 0x236452e41a192ea) (w 0x1a5c12481a11cc6 0x2a6c017811f14b2 0xd240b3819f0f8a 0x1c74017411f92ea)) (q (w 0x273a08fc11f02cf 0x192c1e288690e0a 0x345268a1d1262 0x280c46d85470ab6) (w 0x154c520802f145e 0xbc34889e90692 0x25d46e58a590492 0xb520cfc02f0e4a)))) (q (q (q (w 0x154c52087030cc6 0xbc4ba8a591f56 0x124c31a85b08343 0x1f1454d81a10e06) (w 0x67c4a98c49065a 0x53e017814f12ea 0x1e420cfc23b2105 0x21f483781c90162)) (q (w 0x153c5268a41001a 0xbc51788db0a86 0x287418587251216 0xcb464f82f105ee) (w 0x1d243dd8dcb12a6 0xdcc3df87c504f6 0xbc3488349033e 0x327c45e400d9216))) (q (q (w 0x398c520847f065a 0x1f143a48a9b1102 0x3452c82491592 0x53c485816714ba) (w 0xd2401789750d22 0x1644611400d823e 0x7f421440b1821a 0x53e5688ea4823f)) (q (w 0x26ca0cfc3630add 0x2984017800d029e 0x53e0b38a5c801b 0x68633380750d81) (w 0xe8a0d9c7af06f5 0x6d61ad8e2f18da 0x2eca0f6c3510fdd 0xa8c11541fb8cda))))) (q (q (q (q (w 0x53e00b814e83fb 0xe82006c00d132a 0x1644007420f8552 0x8f644d8a93042b) (w 0x293412ec4f50161 0x9d61b38f3e84d3 0x2d7a150c06f1789 0xf6c00642ab829a)) (q (w 0x3216ac40513d2 0x10144f482fb8786 0x29042a182688617 0xb54498802f0a9e) (w 0x297400b89950696 0x9a618589cf02ce 0x167c7328f3313d9 0x13f442a8a9b109e))) (q (q (w 0x2dec3df87c509f6 0x18dc2ec846b1572 0x154c48588d901fe 0x28bc46d825d1482) (w 0x372c52c82d51262 0x26541a58021005e 0x273c0b38a5d002e 0x9761348a1d0616)) (q (w 0x110428d8acf1571 0x14e45208591021a 0x24c4017825d149a 0x265418589cf05aa) (w 0x29746e58a59002e 0x59e1348a1d02ce 0x110428c86e113d9 0x204c187902884bb)))) (q (q (q (w 0x19042cf8cad0c36 0x2eec59242698bb2 0x220a16ac7970536 0x11a4812430b80de) (w 0xb6607802c862f 0x27a219ac4f516a5 0xdf600682ed1b32 0xdf42c8810d1189)) (q (w 0x1c940a789951482 0xdf6017871d14ba 0x1dec83b8fef154d 0x1b1c2a18a1d00be) (w 0x2934347867f0d96 0x236c2c8818f1622 0x59c4a98a2f1406 0x41c38e8a5d0e0a))) (q (q (w 0x2a2444f87c71576 0xbc1be890b1a1a 0x365c520814f132a 0x53e0178ea5001a) (w 0x3a940a782fb139d 0x11a4318414f805e 0xbc38e818885f7 0x38cc07f8d988313)) (q (w 0x296400682ed0286 0x17c00b89950312 0x29340b38953143a 0x29742a9890b0a9e) (w 0xbc752814f0e3a 0xc840eb8c8086fb 0x24c407f8d9517de 0x341be89b307b6)))))) (q (q (q (q (q (w 0x26540c48a590486 0x153c50e805f002e 0x154c485816712a6 0x29840a7871d14ba) (w 0x297429c802f1d4a 0x36017814f0e3a 0x5e26784d30c35 0x28ea017c0031451)) (q (w 0x1b8400b414f8d4a 0x200c13d88550a56 0x133402f8647090a 0x37ca00bc4d1099e) (w 0x13342ec863b0882 0x320b3c4d3099e 0x23620c4c5590e46 0x13d46134321829e))) (q (q (w 0x1f1440b86d086fb 0x108631383a0880b 0x151c514837d1459 0x197450b8a310aa6) (w 0x8438186350cc6 0x53c26884cf099a 0x14ac3728372884f 0x200c406827b15ae)) (q (w 0x14e40068a2d1906 0x285c6448a290a96 0x134426780210cc6 0x28c41218427120a) (w 0xc844a6814f0926 0x109e2aa800c8643 0x113a190c3210e05 0x3f34380445f8d5e)))) (q (q (q (w 0x11fe32d805f090a 0x28cc4058891108d 0x28b228cc0210642 0x1ca451945558a82) (w 0x2e7c51945b18642 0x8c422f46478642 0x1b9427e86470486 0x16c400685550a56)) (q (w 0x233426884cf0a1a 0x221c13d89f9092a 0xc8451980210e02 0x185c33d86d088bf) (w 0xacc2f284d3099a 0x2782159c14f045a 0x2e144e38b150e56 0xc845198a3b0566))) (q (q (w 0x117c51484411462 0x223c21d8ad7102e 0x1c0424080571126 0x11fc4828519090a) (w 0x133c26680210cb6 0x28ca159c3211466 0x28da22fc3210e56 0x3cd4482447f8e3a)) (q (w 0x24a41e389c70a9a 0x8438e8a3707be 0x28cc32a85b1001a 0x134e22f89e10642) (w 0x25345b3822d06f5 0x224c56b81070566 0x12042208a310876 0x8438088911016))))) (q (q (q (q (w 0x28cc26684cf0caa 0x53c2698a290642 0xc8438e8a328a33 0x17947de8de88a57) (w 0x19ec3468a310cc2 0x20c43e489aa8aab 0x150423a8cf316d6 0x841ef8929021a)) (q (w 0x253428c890508f6 0x28dc2698a290566 0x53c2d8800d0a56 0x33a228cc45f13c2) (w 0x14645188db90882 0x28dc1ee896d0aaa 0x27842698a290a56 0x16c4006865508be))) (q (q (w 0x133423d82b3129a 0xc84519814f099e 0x117e23986308567 0x2b5c1e38d0d138d) (w 0xc6fa89e11062 0x15244828a2d1452 0x133c01085570a7a 0x341598a1709a2)) (q (w 0xc861908a330e52 0x32269c69d1185 0x14ae39485198a92 0x32101c2030019) (w 0x14fc00645498a96 0x152e2ac800c8a7f 0x322a6c54d0019 0x80400645558b5a)))) (q (q (q (w 0x7fe0ff800c8403 0x322acc5a70019 0x16a400644e989d2 0x16a62d5800c8b4f) (w 0x322d1c5a30019 0x13ac00644ed89da 0x16ae2e9800c89d7 0x322abc5570019)) (q (w 0x1504006453d8a7a 0x14d629a800c8a83 0x32104c2090019 0x166400645978b2e) (w 0x166e2cd800c8b33 0x320fcc1f90019 0x82c00641f383e6 0x81e103800c8417))) (q (q (w 0xc62006c5d50019 0x17142db43198b8a 0x15762e2855c8b5b 0x36e20bac20502e9) (w 0x190c45745b18d1a 0x171637b8f428b6f 0x14422e9c0451f11 0xf644c645118566)) (q (w 0x198c38143218642 0x24142a7802e8bab 0xc844f08a330ab6 0xbe19089e10e56) (w 0x28cc190c72f0a91 0xf644f080031452 0xbc50b82b3131a 0x26341ec89e10e56)))))))) (q (q (q (q (q (q (q (w 0x191e0178a170566 0x28b42c484f51c35 0x151c514854b1462 0x1cac51985530926) (w 0xf644f084cf099a 0x125424b83e5172e 0x126404b809b0132 0xbc50b82b3131a)) (q (w 0xdf2017c647120a 0xace26884cf099a 0x3592017c14f005d 0x2da0a7c94d1b96) (w 0x17945b6437d863e 0xbc23f44d18cbe 0x191c2a48a328c8f 0x191e0178a370e46))) (q (q (w 0x28dc00b81891209 0xacc5184017805e 0x28a438184930c6a 0x5c0a7466f8c8e) (w 0x26404b866f02ce 0x126424b84950136 0x14fa00bc6471452 0xbc51b814f8e46)) (q (w 0x28b437b801682cf 0x19a432e8167142e 0x1a2470e40178e06 0x133415984410daa) (w 0x28dc3238a29099e 0x1c8c2134167805e 0x13360178a370567 0x285c0b3814f20c5)))) (q (q (q (w 0x18d400b8a31099a 0x26c04c80970e06 0x28dc24c8497092a 0x11fc5194017805e) (w 0x2aa00bc02f002e 0xc4b2402f83f2 0x15d4377409791ea 0x2ec5fb83a48133)) (q (w 0x1640b5816f026e 0x3cf204dc7b30e9e 0x2ee196823b1bc6 0x23c20a7c0a913b9) (w 0x243a0b3c92d1922 0x1eac64f416f829a 0x41c6f1837888ff 0xa7c5f18474892b))) (q (q (w 0x884154449796d6 0x133640d8a468933 0x133e0838b310e01 0x1d422bac0171549) (w 0x5c6004647802e 0x19ce00b8c088cdf 0x204a347c0170e85 0x5c50846af802e)) (q (w 0x1c6600b8cb08dab 0x1d8a04ec0170139 0x5c3b34743802e 0x1d0600b87408ea3) (w 0x1e323b1c0171031 0x5c3994767802e 0x127600b849c8e67 0x32523b7c0171a41))))) (q (q (q (q (w 0x5c68c4779802e 0x1e5600b8af28f1b 0x356a09cc0170271 0x5c3c847c9802e) (w 0xfee00b83fa8f23 0x2e8a3e5c0171aa5 0x5c19547ef802e 0x204e00b8daa8657)) (q (w 0x1d3240cc0171aed 0x5c6fc474d802e 0x207e00b8e589037 0x35e241ac0171c61) (w 0x5c0204857802e 0x216e00b90048083 0x2a3206bc01701ad 0x5c3434869802e))) (q (q (w 0x1cee00b873a8d0f 0x6f2367c0170d9d 0x5c60941bd802e 0xea600b83a890fb) (w 0x21fa052c0170149 0x5c134487f802e 0x9a60a68dae802f 0x10ec11688250a35)) (q (w 0x1cc2412c60f0c22 0x278a398cf3d0fbe 0x2d43c847df8b4e 0x2fcc83783fd07f2) (w 0x1efc5568d4f0b96 0x172e010834b06ea 0x13f42de8aa10d1d 0x37fc297853100aa)))) (q (q (q (w 0x11ac270880b105e 0x112c3fb86ae80ab 0x20be1ad86ee8b7b 0x2206377850b20e9) (w 0x327c450cc931905 0x22ee397854a915f 0x2ea11ec23d08fd 0xcb445740bb81fe)) (q (w 0x150452b447f8476 0x14fc23a48bd8de6 0x61c1d948c5884e 0x10405783f70ef2) (w 0x2734258801f05ba 0x2a6c2da82f105ee 0x1f143eb87490f76 0x2a7c7ce834b0f7e))) (q (q (w 0x1c1455e41878486 0x18163028a1887ef 0xaa2193ca9d064d 0x3cda466c3a706ca) (w 0x233e1a4802115f6 0x1816213853f0c09 0x7e60fc820b0155 0x1c4a46dc71d1491)) (q (w 0xf544f24905816e 0x105c05b490b8e4a 0xf8c524490f8e26 0x9dc38b490b9216) (w 0x60c0c288689253 0x30841ec88da9263 0x252645d8a4691b7 0x25224a6c3cd0601)))))) (q (q (q (q (q (w 0x37bc210495391b6 0x1c544d7835b0e06 0x1cbc21383f107e6 0x292c4a989070fda) (w 0x236c523894d1396 0x78c0ee874c8843 0x11142108e8903d2 0xbdc25885fb05ba)) (q (w 0x1eac3db8b1905e2 0x1cbc2138a191b8a 0x272c197868d11a6 0x242c4b8823f129a) (w 0x1fb44a78a430c9a 0x241c46d8a4b148e 0x1fbc409442192a6 0x1692059c0b308fa))) (q (q (w 0x218c5508767027a 0x2cc36885c310ca 0x34e416e84450dc2 0x3d642fd8da51b06) (w 0x21bc17882f70962 0x9ec3db8b1914a2 0x1a343d487ab0f5a 0x8fc6f78c9f047e)) (q (w 0x290c46989fb055a 0x1d0a059ca190c6a 0x5c3b3805b1a9e 0xb84255903f1bfe) (w 0xbc438686c30d62 0x202c44f8ea30c36 0x2ab413d88550f7a 0x21244298851109a)))) (q (q (q (w 0x11ac2ec868d1d8e 0x1a3c0dc86b4802f 0x11f6028805b059e 0x1f3c4298ea30751) (w 0xd442ec8d4f1c6e 0x3eec6128dfe8753 0xea434784f109ca 0x13f4550883b08fa)) (q (w 0xa3c13e86e709f6 0x27ec1a88db30286 0x286423585d911a6 0x8b412582371a8e) (w 0x23647df80170753 0x234c4fd80b3129e 0x834521890b12e2 0x241c50c87030c6a))) (q (q (w 0x291c29f8a3f0a96 0x5e21089e511b6 0x83448583a912e1 0x28fc48387030c6a) (w 0x14fc46c8fbf0a96 0x21243628dec8167 0x3efc23580b31d8e 0xcb44a788d90bb2)) (q (w 0x1a3429f8a3f002e 0x279438186351486 0x25c446d8a470842 0xacc3918a191216) (w 0x272a00bc8db148e 0x279400b80b38782 0x292200bca4b0842 0x10844f2801707b2))))) (q (q (q (q (w 0x8362d38710802f 0x2b821d4c35b18d5 0x96c6c98171121e 0x372c25b8a63108a) (w 0x108600b87030cba 0x37fc13e86c30c41 0x28fc7df8cd508d6 0xd6c6c9872f0a7e)) (q (w 0x17c66e885f101a 0x11f64a7832d120e 0x24b409981e31efd 0xf9418044ab920e) (w 0xaf43d8877f0956 0x241c02f847d045a 0x197431a8a4b0842 0x25c46e5894f065a))) (q (q (w 0x1c0c3348a191216 0xc72210ca47002e 0x29b4660431d8812 0xc7424c82a91b26) (w 0x197452584090b9e 0x5c1eb87031b96 0x364c0b88d4888fb 0x298c422825b1496)) (q (w 0x10844f2847d096e 0xd6c6e587030cba 0x291a210ca47002e 0x372c00b447d8312) (w 0x29ec00b4499948e 0x33e41c744ab948e 0x28640aa87a9155a 0xcb459183510956)))) (q (q (q (w 0x124c144890b12e2 0x12644a78017148e 0x2ce0598421135e 0x241c1ec847d1491) (w 0x1cbc30240b38166 0x253c24988bb120e 0x26bc00b8a471b96 0x5e05989e50842)) (q (w 0x2ce46284271401 0x2aa210c8db002d 0x53459e42018402 0x350463d402b8056) (w 0xd9c3f2447d89de 0x4443f2449986ca 0x941bd44ab823a 0x126408b4025804e))) (q (q (w 0x44c0a681b4822f 0x1cbc2a58b42836b 0x3c6224cc3d913e6 0x126453a44ef9b96) (w 0x154c539449989de 0x2d0a277c54d0e3e 0x29d41ec89f30aa6 0xf6477f44ef89de)) (q (w 0x1a3406344f18db2 0x152c31b85d908d6 0x11042a388d914ae 0x13bc525855b144e) (w 0x1362063c49914d2 0x31e063897f07c6 0x12665498b191b3d 0x1d8a11bc23710d1))))))) (q (q (q (q (q (q (w 0x144c39f85810b1e 0x1b842ee802301f2 0x17cc76d85fb1afa 0x8da011c64f0882) (w 0x29ca11bc6990d0a 0x29d2063c0c709e2 0xf644f944d987b2 0x16963ff870289df)) (q (w 0x1364361c7230a91 0x295c5f88ea08d8b 0x14fc38186c5002e 0x1c14391871d14e6) (w 0x24ec4f980c7122a 0x13bc53a83c113b2 0x5e4f983d713e6 0x46c293851908cd))) (q (q (w 0x1cac00b4467800e 0x13bc1908a7289df 0x245400b80031496 0x19b45994017818e) (w 0x13be0838b2e818f 0x18ba362c021182d 0x326a3a6c65d0bca 0x3c9c5344763848a)) (q (w 0xd2c38186690cc6 0xf744ec899f12fe 0x29d4409c3c707b2 0x1d1e3a38ac09077) (w 0x2cba2e1c5c30da1 0x3282081c2410206 0xa7c63d486586c2 0x13d42358e1a918b)))) (q (q (q (w 0x26041eb891c91b7 0x46c09783229217 0xf341ec89be8647 0x25362f28610921f) (w 0x104a0fdc26703f5 0xce43cb49538532 0x17a414c845e8673 0x16862d0871a92af)) (q (w 0x24d24b4c55709a9 0x1c5c13b8271063e 0xbb41f442718e26 0x25d6282836c92db) (w 0x26261038b390155 0xc2a0bdc66d02f5 0x2656167898d85aa 0x8244d5c72914e5))) (q (q (w 0x1b0433287fd0852 0x5440a980ab006a 0x127c63686eb161a 0x1aea4e1cb9d1367) (w 0xa7c23c89c30812 0x270e37589b30146 0x5f401b8c0b1e71 0x81437689c302a6)) (q (w 0x1aec23c46ed9366 0x149c2ae44338866 0x12e637484b909d6 0xc642d587111e01) (w 0x68423c84b90d4e 0x1b04332802b053e 0x24dc08681b08343 0x29945298a4712f6))))) (q (q (q (q (w 0x68225cc99b1446 0xcc12f889d0d76 0x1ff44198433006e 0x5344d982050146) (w 0x2eb45bc8409074a 0x9ca0d0c29f0dda 0x68412985e90d76 0x1bb45bc8bad0812)) (q (w 0x26cc051802b053e 0x2eb420484328343 0x2de40da825504c6 0x26cc05181a106b6) (w 0x2c3c24f41a1853e 0x1ff40d0806f059a 0x68614f87fd132a 0x94e4c682c50c31))) (q (q (w 0x25fa08bc33f022d 0x9564cf8a691d36 0x68408b80390c2a 0xcec1ad83470dd6) (w 0x5f40778619058e 0x1ad40fa825302a2 0x45e35a84070e2e 0x10a20facfb9148d)) (q (w 0x45c16782d5072e 0x1c8c4ce411784a6 0x2f142048b9c84c7 0xce416a4273822e) (w 0xb1e13989aa858b 0x236c53a858903ed 0x289c53484e10e46 0x154c6e5855b1496)))) (q (q (q (w 0x7de13981a1058e 0x5441ce8b9d0155 0xb3630c8994858f 0xb1e166829b058d) (w 0xecc3a08185107d 0x18840e386db0d62 0x215441e85c50be2 0x11ac37b87d704f6)) (q (w 0x177c3b88ea285ab 0x1d4c3ac87670f96 0x3426d848500c2 0x349401385790b02) (w 0x20741bc8c570a2e 0x25fc16a87bf1006 0xd2c49d8eff07ba 0x267c25589d908d6))) (q (q (w 0x5c4768a13144e 0xa5c13e8161055a 0x10041f886f701de 0xb6431a8c6d015a) (w 0xb340be83a3084a 0x94c0d0811704e6 0xb1416381f70aae 0x7dc2a58a7309ea)) (q (w 0x7dc2a68a4b04e6 0x1ca42a0401784e6 0x5c1398a57004f 0x2bf455f8a2280c3) (w 0x1841398e66822f 0x5e139801714ae 0x68452b83130251 0xb2c381406181de)))))) (q (q (q (q (q (w 0xd9c09a41299902 0x292a09ac3a51b5e 0x12ac09a827d00c2 0x2c943cb81291642) (w 0x1e5c0be8017006e 0x31b41d34061964a 0x4a600b82c100de 0x186094855300c1)) (q (w 0x3b0c09acd4914e5 0x4a40be803700c2 0x18600b8b250f2e 0x295a0fbc2570ce1) (w 0x1840a886b51902 0x18ec65c4253800a 0x30fc74f82738bb2 0x94c5348a4b08d6))) (q (q (w 0x154c09b8017045a 0x68435a8c811f96 0x94e0308151000a 0x320412982672015) (w 0x54435a814d002e 0x2692129c061000a 0x19c43468e7b04fa 0x8b40d0825f12f6)) (q (w 0x294c0a886b508f6 0x53400b8cfd14ca 0x2d62160c25300c2 0x33f416088730ce2) (w 0x54435a817704a6 0x5c0d08061029a 0xdc75f406188f6 0x2c843cb817d0a8e)))) (q (q (q (w 0x1840a98b250252 0x5c0d0847b08e2 0xd9c0a6813480c3 0x8842b78a72826b) (w 0x5f20a9c363002e 0x208a129cb250f2e 0x291c2ab8ecb11ae 0x288c2a28a530342)) (q (w 0xab469b899b00c2 0x25ec49b8cfd14ca 0x4d40a9887304be 0x1845118551002e) (w 0x1842a88a2282a7 0x2aec76585568583 0x291c0868c330f8e 0x24dc0a989d50582))) (q (q (w 0x288c2a28a53045a 0x4d469b899b00c2 0x29ca09ac2ad002e 0x1ad408f81538812) (w 0x288c03a825302a2 0x1b4a160c13500c2 0x54c09a82c11772 0x5c0da8a7c826b)) (q (w 0x54e09a855b00c2 0x102408f847d07dd 0x3adc4248a2710aa 0x25ac0d085d90c6e) (w 0x156c03081531316 0x3b2c2a5411f826a 0x21441ef8abb124e 0x54435a8eb7023e))))) (q (q (q (q (w 0xdc12f825312d6 0x286c0a9898b002e 0x4d42ad80611f3e 0x2724513411f8342) (w 0x4d42ad806106ce 0x2fc20487fe82a7 0x47c0a984a51772 0x4d42ad8061055a)) (q (w 0x2fc6e58a1e817f 0x151c09a855b00c2 0x5dc09440bf826a 0x2fc2a98a18823f) (w 0x18409a855b023e 0x68437f867080c3 0x45412940bf80c2 0x95c05f411f829a))) (q (q (w 0x13ec37340bf802e 0x1a6470e41358e12 0x99c3384153887e 0x18437f801702ef) (w 0x2fc56241b58342 0x292a05fc11f036a 0x6d61b3814d1a92 0x1bfc0d081f71089)) (q (w 0x6d40bb801700c2 0x18437f81a1017e 0x1ca42ab40bf802e 0x7de5688a4a82ef) (w 0x7da160c34b1d35 0x2e7205fc0bf0aa2 0x1ad405582d7073a 0x47e08f8ac4858b)))) (q (q (q (w 0x2d62163c4071b6d 0x88600b82210c32 0xdc12981510589 0x2c7c00b811f058b) (w 0xb1400b411f8442 0x10a2162c0bf163e 0x6d442242cd857e 0x2fc110811f058a)) (q (w 0xa6c3cb82cc817f 0xe2c030411f802e 0x169c2cc8012836b 0x1bbc4d586030e22) (w 0x1bfc62a80e307de 0x12ac00b838300c2 0x2fc28681b5162e 0xdc15f82c3052e))) (q (q (w 0x47c1cb84010812 0x2fe00b82530706 0x10a2071c0331139 0xafc3cb80bf073a) (w 0x19c205fc0170536 0x220c13380e30922 0x68437f8017158a 0xb1c35a82d700c2)) (q (w 0x19c2002c005017e 0x1840d086ff02ee 0x2fc16386b505ae 0x12071c01704ae) (w 0x1605f80e304ea 0xb2409481730615 0x277a002c017000a 0xcdc7cb40178e56))))))))) (q (q (q (q (q (q (q (q (w 0x38e0918210817f 0x1b208fc31118e5 0x155a036ccff019e 0x22ec4f341238e5a) (w 0xbe2094ca53000a 0x155a094c129000a 0x9c4f741738e5e 0x9e09480050a8e)) (q (w 0x9a094c5410251 0xed2013c1290e5e 0xeca094c3af0dbe 0x1e520d0c6e30db6) (w 0x38e20dac1850302 0x349468e82218ece 0x168c2cb800a84a7 0xafe276867084cf))) (q (q (w 0xb16397854b1a21 0x39e404482bf01a1 0x10ec72f42bf867a 0x21cc044806901a2) (w 0x33419e814d02e2 0x24c406d40898142 0x349422185810ce6 0x275449b851718ae)) (q (w 0x5f45af87dd01de 0x187c37185e10112 0x1ab4401881d1012 0x217441e8831105a) (w 0x282c05080cd187e 0x9c23584f511ca 0x984167827d0c82 0x2cec53842c7867a)))) (q (q (q (w 0x942164c5790b22 0x1dd43cd81490002 0x178435887510d1e 0x2b5c30f86211866) (w 0x71c40e882710aa 0x24dc164882b18ae 0x2d7c3ee80ef13aa 0x9f4163813702fa)) (q (w 0x17b413082cf0c82 0x840b08387055a 0x33419e80ad05da 0x153452388e50142) (w 0x288c013846b14e6 0xc4a000c5570a96 0x9d40be827d01de 0xafc5328873029a))) (q (q (w 0x28406680270002 0x155c511854d148e 0x9d45b040018a96 0x1cac2a58001053e) (w 0xd41414001858a 0x2f1413b86eb074e 0xd614f80270a52 0x2fc12f854b10e5)) (q (w 0x5340a880ab019a 0x9464948a728293 0x6000872b0a96 0x358c13b82750fc9) (w 0x97c14d80cd0292 0x2ce439580ab017e 0x94a000c001040e 0x11ac27a8df50bbe))))) (q (q (q (q (w 0x9ec42a8a930be2 0x221c4448a5701de 0x1e45de854102fa 0xaa40048557144e) (w 0x5440dc80a10152 0x9f445e81cd1426 0x40242ab81d280f3 0x5441ad807916ae)) (q (w 0x1cb40a88daf0752 0x1e60a8835b0746 0x49c1d1812303a5 0x5441ad80791496) (w 0x22ec53940798752 0x20ba03cc3a900f2 0x11d431940cd8bca 0x5262cc800c8247))) (q (q (w 0x2f120dcc69d0025 0x441b2829716c2 0x1b439782be839b 0x11dc035806113de) (w 0x9c294825f055e 0x41a40bf81d480db 0x4340f388270f1e 0xb140008b031d96)) (q (w 0x9dc055835b02a2 0x29cc013806d178a 0x97c05f806113de 0x4942ae406d80d6) (w 0xd6c0a8800102fa 0x9c2948bc50156 0x546035825f017e 0x4dc044883d1005)))) (q (q (q (w 0x18d40358fb902fa 0x11ac2948b271cf2 0x1ac000855d004e 0x1844f78a7302a2) (w 0x22651180270a52 0xa7c0448ebd0421 0x29cc0a88b6104fa 0x21cc035806113de)) (q (w 0x1a42468e788113 0x24dc369808d03e2 0x97c05f808900da 0x732034c87300d6) (w 0x1b653983650542 0x1fc16c84911881 0x1e3c61981ab045a 0x79c2c4882715ae))) (q (q (w 0xb14000855d1d96 0x3bc089811503ea 0xcf43ee817d126e 0xaac5e289d500de) (w 0x14a40348367029a 0x1844f78a73004e 0x1cbc103400180da 0xd9c5e2800100d3)) (q (w 0x256403089ef14e6 0x2360308cde8113 0x1ac12f80bf1312 0x1b4000808910e6) (w 0x2342ab400192b2 0x28c4828a7280db 0x28e04689588113 0x92425c85a9011d)))))) (q (q (q (q (q (w 0x143405180e3058a 0x299403582cf0196 0x11d4005897b16d6 0x9c294800100da) (w 0x22414f819f032e 0x256403089ef14e6 0x3a0a047c0070142 0x2c0478a4703ea)) (q (w 0xa7c16780c10012 0x264ac806b0112 0x23e523872f0a99 0x2aba051c06113de) (w 0x38c01e82c501de 0x1284051850d08c6 0xb3c53280c10012 0x27bc044829f16d6))) (q (q (w 0x288c035897b00c2 0x14a4000806d08ea 0x261288959004e 0x144a036c5e907fd) (w 0x1c243bc8447096a 0xb043c2810f021a 0x17640568a0b0696 0xbdc4288abb1092)) (q (w 0x92475b88530f7a 0x415c2b740898d1a 0x2fe7618a730556 0xe12060cfff10e5) (w 0x266c0608b2102e2 0x3b0c5e2832f0112 0x275405184f514e6 0x25ec03089ef017e)))) (q (q (q (w 0x28e0138529164e 0x29cc14b811f1409 0x28c53280bf1d86 0x5343ee83e88147) (w 0x1bc05188730182 0x2fc5398ec3178a 0x1b443940a380c2 0x2fc051829f04ea)) (q (w 0x29cc0048ec31cfe 0x28f2004c00112b2 0x1554006871109d6 0x29c4397820707d2) (w 0x29cc5e289ef0e4a 0x21c4047406d80c2 0x13d4044408f8d1a 0xcbc0478a231606))) (q (q (w 0x1a45e240898042 0x23e03089ef14e6 0x159c17184b50e75 0x2dfc17882f70a26) (w 0x9ec3de8abb0e16 0x2124429885107d6 0x13d45eb84410332 0x15345118a470972)) (q (w 0x5f409b808d0aae 0x1b44398037011e 0xb1453280210d1a 0x14a45058d3719fa) (w 0x24116832f004e 0x1bc000897b13aa 0x1844f78a73178a 0x1a40be406d92b2))))) (q (q (q (q (w 0x1c2f682791d7a 0xfa2034c011029a 0x1f740348a6504ca 0x1bc0368011029a) (w 0x27bc0048a73178a 0x1a6000895900c2 0x227442684db20f1 0x11e416585b10d56)) (q (w 0x192c0448569148e 0x4dc1cd83990a9a 0x155c0be8a2308ea 0xcbc0138529040e) (w 0x27bc1ad82c50dd6 0xdc019806b00c2 0x33f4532868d1d86 0x174a019c08d06ce))) (q (q (w 0x288c4d2846b01aa 0xb74170872f0aae 0x214c13d87bd05e2 0xd475b82c11092) (w 0x84532868d0066 0x3b0c1628cfd0032 0x2754034835b06ce 0x29cc01383871416)) (q (w 0x256403089ef065e 0x24116800112f6 0x26940b98a228033 0x9f414f8a650d1a) (w 0xd8c155856f19fa 0x9c004822d0032 0x256403089ef14e6 0x2d42000c00112f6)))) (q (q (q (w 0x29ca004cecb021a 0x2642bb401981be 0x2aec54d8dfc8067 0x30d201ac7c70f8a) (w 0xde2038c6d0d6a 0x2444682801913dd 0x17ac37740018002 0x18634b8ea08033)) (q (w 0x1a6214820307dd 0x2852035c20b0851 0x10a2036c5990b4e 0x25c2017c06b005e) (w 0x156c035c5531fba 0x3fc2a988f48113 0x25ec830837b12e2 0x3cb44b1408d98c2))) (q (q (w 0x214c56b808d1d92 0x23e4bb867b19da 0x25c42a78dc512d5 0x2664b288f5012e) (w 0x25ac329806b1399 0x1d2454d80990ab6 0x258c1ef8f9d0f8a 0x25ec33d8ec91232)) (q (w 0x1c0a035cc6112ee 0x25dc0448099974e 0x1f1454d80988113 0x25cc3f7816a8133) (w 0xae429c83030666 0x17c2228971193e 0x198c69c896b1fba 0x3fc04c87030c6a))))))) (q (q (q (q (q (q (w 0x1d2454d808911ea 0x2343e387c50efe 0x259c630808f00d6 0x1ae4bb897b0cf6) (w 0x3872044c8d912f5 0x25f470d808d968a 0x1c8c23584f509c2 0x3f742a389730a96)) (q (w 0x18ec2ec855312e2 0x372c4bb855b12d6 0x25ea047c97b11b2 0x25f204cc8f50aa6) (w 0x23d44bd854b0e46 0x23d42a5897a8147 0x24640358ff6817f 0x24f42bc85890e22))) (q (q (w 0x25c405f88f5011e 0x2592035c0a30132 0x2fc4bf872f15a2 0xf64560895e8183) (w 0x3f74289882715ae 0x24f4265897700d6 0x156c0608961011e 0x151c4b984f512fe)) (q (w 0x25c447a897b0146 0x1cbc05f406b8132 0x25c2035c06b12ca 0x1ac0b080970a92) (w 0x15245ae408f92f6 0xab4294847b1d9a 0x2660808a34812f 0x2084606889f0609)))) (q (q (q (w 0x28d40c785910202 0x25cc047806b1912 0x192c2a489710a7e 0x1a244bd842712d6) (w 0x157c04c40a392ee 0x1ac46c86bf0133 0x13d4213896b011e 0x14fc4b9854912e2)) (q (w 0x1a24051893d12f6 0x25ec6e580a392ee 0x3066388960817f 0x124c05f893d1d9a) (w 0x109c4b9896b0146 0x25ec047806b0a7e 0x167c2db876e8147 0x1f1c42a877f1576))) (q (q (w 0x163c0a081e10f7e 0x2e6c8098c1b1922 0xf7c083834b1232 0x15941ec805f12be) (w 0x25e46e5896f127a 0x13d4213896b08d6 0x18d44b9854912e2 0x25f41e389630e06)) (q (w 0x14fc035808f0146 0x26460640bf92f6 0x18d405f89770bb2 0x25ac047806b0e06) (w 0x15244b884f5084e 0x19ec4bd853f12e6 0x15e4629895e8133 0xf1c4b1871107b2))))) (q (q (q (q (w 0x25cc4b884f50132 0x23c035853f0a92 0x2664bd80a312fa 0x322405fc3d912bd) (w 0x1ac213896b12ee 0x23c04c8089127a 0x15244b880a312fa 0x25ec04c849312f6)) (q (w 0x124c471897e8113 0x794172408f92f6 0x26603580ff0112 0x28e4138ad72055) (w 0x14e44b589711d62 0x1ac04c89730a86 0x23c4bb897b0112 0x1ac1ef891880d7))) (q (q (w 0x222035c0bf0182 0x1ae03589650e5e 0x38ca047c2890d89 0x26640d80f30daa) (w 0x1ac4be87230111 0xccc079881a80d7 0x19644578b2f0572 0x2b5c08187b300be)) (q (w 0x25f2044cc83101a 0x179c06340bf8e3a 0x31e395806a8183 0x1ae2065c66712ad) (w 0x161c1c2812717ea 0x356280850506b6 0xd341a78025095d 0x38e1b98ba110ee)))) (q (q (q (w 0x57407280a91821 0x187c187829081cb 0x1cac4b241138c36 0x3bc5f5411580d6) (w 0x45208fc0210a4e 0x199c01b411595a2 0x4544bf4037853e 0x53638e806a822b)) (q (w 0x196c698415192fa 0x1b14186829282e7 0xd240a18bf30c8a 0x19540354197955a) (w 0x736394854c833f 0x2b0c54b41d380d6 0x1794354861683ab 0x7c63d1868e83cf))) (q (q (w 0x81e03583df017d 0x2a5c07f81d311e9 0x67c380889315ae 0x259437a83df1232) (w 0x4544b0806b018e 0x1ac295815112d6 0x31c1ec896482a3 0x257c05fc06b017e)) (q (w 0x1ca429e415182a2 0x25920e9c06b033f 0x123a128c0c707be 0x3f8454082539112) (w 0x25ac128891904bf 0x1bd40a6897d03a6 0x2fc4af815112e2 0x74e08a896100d6)))))) (q (q (q (q (q (w 0x2fc4af86f504bd 0x25c4035811512c2 0x94448c425f82a2 0x5360a6897d04be) (w 0x81e063820712c9 0x135c0fc84ed0019 0x1c0431f88eb04a3 0x308c54085791112)) (q (w 0x24640868fe11cea 0x13d40a6896b040e 0x1bd44bf81d312e6 0x5444b880c712ca) (w 0x1ac05f895f0692 0x21a2035c11512c2 0x9242fd40bf9a02 0x45600089b8818f))) (q (q (w 0x25120a6c27d0d89 0xd2c79385cd11b2 0x11fc6e5894482a3 0x14e424989e708d6) (w 0x23f44c2815113d6 0xf4c4df83530396 0x14ba0a8c3df07ca 0x120c26f81651032)) (q (w 0x129c4f141d38902 0x81e21d8aa3172a 0x2a2c1d881c10e71 0xd2c24d82e30e0e) (w 0x268c0cb89f28383 0x7040e9846b16d6 0x14d44f38475040e 0x1e7439a87f90f42)))) (q (q (q (w 0x202c1ba8a4501de 0x91c3eb827b15ae 0x221c4498891046a 0x27ac32a8701173e) (w 0x27bc0278a95128a 0x276c460847b0332 0x841e989bf0696 0x5441ef83e5130a)) (q (w 0x13e03581510a92 0x706325868d018d 0x544027854d11f9 0x26ba027c06b07be) (w 0xf7c4f2415183ee 0x277a027c04f03a7 0x27ba0fbc54f07be 0x13c0fb420787be))) (q (q (w 0x214a0fbc20703a6 0x14ac4ef420790ce 0x13c0e981f707be 0x140c01d818c83a7) (w 0x149a0fbc6e90a0a 0x1da08cc1190c1a 0x3b346d9894504fa 0x14d42a689e711fa)) (q (w 0x97e4ef86550e52 0x8a637782290c61 0x8a213ac4370ddd 0x21943b0422988ea) (w 0x9d41f48229171e 0x1184303860104be 0x143434f81d30a4e 0x8a634e89e30a06))))) (q (q (q (q (w 0x74c1f483690ddd 0x1bba12fc5030a1a 0xe4300825f06fe 0x140c08c82290d3e) (w 0xe6387869d13c6 0x4bc1bf8aeb10c1 0x140c08c82290236 0x466387869d13c6)) (q (w 0x4644c28349023d 0x1c3c4ef86550072 0x14ac34e89e30a06 0x844234039843a) (w 0x47e0f982008233 0x144a0f9c5990fbd 0x21a2100c4f70b02 0x144a10ec4f909ee))) (q (q (w 0x5043ca42298af6 0x11ac2e2853109f6 0x2a840a3868e84bf 0x1e142b685c484eb) (w 0x275a141c27b09f6 0x3f52148c3c307ba 0x3054703429781fe 0x110404688da8543)) (q (w 0x23623586370bb2 0x1a34154c3dd00d5 0x2364471893a8557 0xb161e8806a857f) (w 0xf0c03542c78d1a 0xb2e1ef891a8593 0x18e415442cd8202 0x236454d893f05ab)))) (q (q (q (w 0xb3473486bf1046 0x13d42a588f7133a 0x15244c8853f1326 0xc2a48990859b) (w 0xb344c2854b11ee 0x1ddc6698df0859b 0xc844c8416d82da 0x263a16bc9850006)) (q (w 0xbe67e1867b1cb6 0xc2e2f2865d0c59 0x1aac59689811d9a 0x138416b82f90da2) (w 0x14e423a89930cb2 0x313a131c26308f6 0xa240aa87a9155a 0x260c596898106a2))) (q (q (w 0xaea17cc2d7150a 0xc2c13e84691142 0x17c32c82f90e9a 0x197459f8de88577) (w 0x250c05b42f98bca 0x1c8c33d899d05f2 0x98c15d86ab0da2 0x196416b84e108f6)) (q (w 0xaee568898084c7 0x100c4c08d751305 0xb5c38b83f10812 0x124c131886b155a) (w 0xf744d3806a84c7 0x1ecc391899d00be 0x98c4cb82d710ea 0x2674155804885f3)))))))) (q (q (q (q (q (q (w 0xb5c27080498e46 0xbe413189970cb2 0x1c8c75c8bd884c7 0x97e2dd825e85f3) (w 0x167c30d830f087e 0x1bdc427805b1da2 0x14e44c98dff08d6 0x2c6440382f91322)) (q (w 0x21b4437827b10aa 0x13844c388b510d6 0x265c46c85d90c6e 0x18dc02482d71b96) (w 0x24fc6e588d9132e 0x12616b84e104c6 0x97a131c8e305ad 0x1bdc235859f060e))) (q (q (w 0xa34147805484bf 0x138c37b8db30286 0x260a02ac46b1016 0xfc4201839106a2) (w 0x1c8c1ee899c851b 0x236449f832d00d6 0x12602482d704c6 0x1c0a17cc8cd1a91)) (q (w 0xa3438b43079b1a 0x1241318306851b 0x50c37d828c8093 0xb5c024853f1326) (w 0x372c04b893e84c7 0x163442b4097870e 0x27b408280f581ea 0x2c645e685131ae6)))) (q (q (q (w 0xa3622084f51526 0xb3414687cd04c5 0x264445a8097132e 0x264c213898b0a92) (w 0xb5c15d80490a7e 0x25e2c482ca8093 0x144c4118a9b05a9 0x23446c893f012e)) (q (w 0x110427084f5133a 0x151c4c589930e46 0x26444cb854b0ab6 0x23602488f70aa6) (w 0x25e37b846b1b4d 0x2612046c4cb0119 0x12447b808d1176 0xa7c5714049933e))) (q (q (w 0x9b4035408d892e 0x5660ac8b7884c7 0x24aa136c5df1d45 0x41ca146ca390aaa) (w 0x23f2146c28d0b4e 0x37c47942bb89fe 0x986130806a8597 0x3ba2166c34b1ce9)) (q (w 0x28fa16ac7c301fe 0x243216bc9090006 0x41c80943078006 0x4c21a430b8286) (w 0x1c0a187c0150016 0x96403543138c6a 0xcde1378d8e84b3 0x13d40a18a0917e5))))) (q (q (q (q (w 0xcf62cd828c8673 0xb7e35982df0cf1 0x2ca219fc0491a21 0xb9a145c3f90516) (w 0x2a24545837b0432 0x69c3c4878b0fae 0x1ed42be81850e12 0x4a204ec09d0f2a)) (q (w 0x2ab43eb8b290612 0x23bc060412987f2 0x1404282897508ea 0x9bc32f8bb28183) (w 0x9ae135806a8433 0xd4e33d86910c2e 0xd962cc85a717f1 0x21221c5c2651871))) (q (q (w 0x6c204bcbd9012e 0xf7c12488f11c96 0x240c48383d911ee 0x152429f8909084e) (w 0x71c11043978552 0x11ac80d826d0a5e 0x9ec27a88ff0926 0xde404287bf1512)) (q (w 0x372c479823b13ea 0x19ec34e8bf90aca 0x14fc48484271206 0x23c472583dd00d6) (w 0x1524483802107be 0x23ec1ec88f70696 0x2161cb890d078e 0x2140e3c3650e21)))) (q (q (q (w 0x23e41d588f2810b 0x1c0c61b865d0cd6 0x21447e891507d2 0x2432110c36f05da) (w 0x6647258221155e 0x81c2d842218a1a 0x81c28e890c840f 0x88447883d311f6)) (q (w 0x14fc4844221922a 0x25a110c221072f 0xf9465940978bb2 0x21443de8abb0a26) (w 0x8fc31c81b110a6 0x13d404b88d911e6 0x1104346853f1212 0xcbc48a890d0c96))) (q (q (w 0x88447b808511fa 0x2204660831a812f 0x18242fe869d070a 0x1c0c29f81c706b6) (w 0x239a18dc49307ca 0xd441f9839708d6 0x1964249831b11f2 0x372c1e688f311f6)) (q (w 0x245411088f7012e 0x216286808511fa 0x21604284271205 0x2160428549120d) (w 0x214035869f038d 0x71e04282c4812f 0x15e42aa8c471735 0x392c01a8ab88443)))))) (q (q (q (w 0x1c4433d83e711e2 0x23ec042806b0442 0x240c3258441038e 0x14fc48484f5084e) (w 0x25c4868549120e 0x71e1f1806a812f 0x25c47b4085810a 0x1cac4884085810a)) (q (w 0x240a04bc8fd010a 0x18fc32a88eb04a2 0x244401087010443 0xd9404b8915010a) (w 0xf741cf806a84a3 0x11ac1498c2e8637 0x1d4c3d089ad0252 0x2424481843b02fe))) (q (q (w 0x5ec5ca871b0e6a 0x392c07b88f30a6a 0x8b4123823501de 0x2e141ba8b8b11f2) (w 0x2ab456b880b15a2 0x221c44988910442 0x243434e825117f2 0x1ac1a589150636)) (w 0xf1c1ee88f111f6 0x8445388ff07be 0xd9404b80851222 0x42c3650e22))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136351723749416),(1,5704785945),(2,106115154387097),(4,29319661241958691688972317),(5,14631403653),(6,120960239009888),(7,114860497212369227316109332),(9,14631403667),(10,14631403683),(11,109964048670792),(12,1026936175708094567),(16,974901),(17,59157542131308132142980326755477463046),(18,169329421623301),(19,100616656592982),(20,257522057164194992526507319301),(21,8449433037409784758374),(22,309517654655852345187541221396),(23,869299193499730016),(24,4340913555048982131126227610738821),(25,1017934476763349170),(26,93393504530379917297745940),(27,7416460417374965014630),(28,76473007658783336141684791),(29,1031440325292630162),(31,729663412841750553),(32,2804112281281264459785),(35,13208400238713586335751),(36,16711581748),(37,10330613559580208341014),(38,4464440857750923485225),(39,9334827206750241366080),(42,71281960899609861212167003394208374790),(48,309521885785477477703784570905),(49,9740205143287027277828),(50,9740205152083120300036),(52,623980117481228580915017777248),(53,1409068),(54,1139547059998621792),(56,905319193217540233),(59,70125076996477583451422852),(60,6752323574879898247233),(61,1121521664963969127),(62,900812294652559497),(66,1139494275051331608),(68,16118370238124726336257050053208948761),(69,8412580083309285474341),(70,8449509606301105324134),(71,11437445226701668032534),(75,1139516269042335768),(76,137485043482688127033089553646351974203396),(77,1072111388944895974490897547281),(78,79327478062417243668854350739719159961110295118741510),(79,106115019767866),(81,1535774205868941337),(82,589386340951789948401060592039356545531908),(83,299617156803692288304012959785),(85,11678236816),(88,4612068869479248314397),(89,75264081834659612935897184),(91,16040444007),(93,2693463350283608498201),(94,16711630906),(95,462801633251024664778421683349437343121412),(96,567040921078020953258503209062),(99,107598382910851808959569965),(101,968384432145981542),(102,1031439775671165030),(106,959382731389051049),(107,3173083200348500451344),(108,309521885896220992542704246813),(109,130869245464505973024653331),(110,76469022734171420083429396),(111,1148483880039546905),(113,7221300421399992395799761864916998),(114,4340906128920235797811534511661202),(116,9298280477632254681113),(118,4464566969535807504420),(122,20771236202649517957442891528949252100),(125,169330495365139),(129,11363442076524398977029),(137,59488916131983744046680402108340305954),(138,136347495350312),(139,84120693293128),(140,1693419985244168233),(143,95668317429856),(144,139652205051969),(145,8781668110262699606118),(149,9150544416351546679416),(152,6641571046246063448210),(153,5172539390822867684757583414083687),(154,292183471311629576360560050198),(156,1204362756497131427831292435307499367887478790),(164,1139531116207931488),(165,299617156656055272673961721881),(166,1396207697397194774),(167,97318323159199),(168,116561185243190),(169,257522057164226535319038115885),(170,89464311009550906924777497),(171,1333121018059104294),(172,1031428780554788966),(173,819742003801809042),(174,963857191877664914),(175,963870386419851410),(177,990912328639176891),(179,93095110232458807612948508),(182,5172271971592397221018822586318856),(183,614075690214177775978434986086),(185,89464975092333711976595481),(186,7674714822310257369228),(187,13490135161),(188,544992733476331556),(195,147019264522477417823751486172859942117404),(196,16711360637),(198,8707894651365021622436),(199,12544348967910376710169),(203,562195324454549494017337135499886446526489),(207,14430052473),(208,1414184712981143578),(210,16913465409),(216,30528587061584315644411924),(217,163281033789460),(218,2150123604822501389363800002658310),(220,1139541013222342803),(221,10330325317109160247304),(222,103064136238452171058913286),(224,13134536684180303421485),(225,309514027251132128707582812185),(227,16980025388),(229,136352327540800),(230,14295441529),(231,8560149530649933652113),(233,1139505274261504064),(234,4464643547772037275668),(239,35666890738840109945397256),(243,76170776163349484648300646),(245,10330613570575056158737),(246,124826203092707527279206455),(248,1328587180855132166),(249,1139532214645293120),(250,9150314727822211350612),(251,1062975420436734133),(252,106114550341728),(253,1031448572972048517),(254,68311061118291729234288742),(255,88521223381088),(256,1531273906789842973),(257,106113677893728),(259,3726625148993790189613),(260,106113677860960),(261,106113677795424),(262,139104060285024),(263,57430728741762265953615975),(264,824258248953725061),(265,1139547061006016632),(266,114860497212369226845888532),(267,10847144907794593128457),(268,8449626709787826757734),(270,262468981064669255242208034820),(271,124825206662251983023669283),(274,206716307161129),(275,100067035111527),(276,12544222869319834026052),(279,15237474508084322050083),(281,119989614136321549866778630),(283,2211032737889233837254991509766148),(286,20771378144848376240322483789303586836),(295,3210116308882340356121),(297,228706539716681),(298,76775202071569061988679700),(300,125905155678252),(302,881516071277998931781018525716),(303,267918644873482092288713606388980158289880079059255302),(304,125905424130092),(305,8707894651363544571948),(307,121510330146912),(308,824258248752439443),(309,125906229436460),(310,1891570674280390701),(312,140200618762384),(313,13134545706773861965860),(314,14456693229382109350876470473903882244),(315,140200551833744),(317,3383639),(321,1022574139561873420608598515762),(322,513165417194493137499368051697914164224006),(325,11437247068318063779875),(326,995415372738592796),(328,106114482929722),(330,10847144912193109418018),(331,11363649242107526488089),(332,92919941062758),(334,96218610196582),(335,100616656707686),(336,11364221272378262659097),(337,100616522457190),(338,100617059360870),(339,70126036357782601903415398),(340,16980123692),(341,139101173817445),(343,7416415369282788204646),(345,16711753853),(349,1121501872478748696),(351,1121502421430009884),(352,3800484175185682210836),(354,16980074540),(355,139100771164261),(356,12953542700),(357,9408596165900206874664),(358,3579060210200438284317),(361,1387138925356883993),(362,29319661106850701928275993),(363,963886878691082305),(367,1039906509222196338817910562861),(370,3209981195944173182996),(380,631407757716927348466458476647),(381,1044959369504800839),(384,138552692867137),(386,1711436585126092892),(387,1026904284635766849),(389,292180146544188137805409624072),(391,14631403719),(392,102266461061291),(393,2039913),(394,12819243169),(395,15828202688748146163720),(396,114912656949345),(398,1148524020133912743),(400,16711852097),(401,959379432719794325),(403,93394131715174822989701165),(405,462801633251041998659313081271926728556550),(410,30528587061584316181323796),(411,9150616484392421597304),(412,292180146544188141653834743833),(414,995381837633945628),(415,12080128052),(416,105564995944616),(418,25692736069540179337207812),(425,8449626707039047622765),(426,463926290647719977),(436,120409074065540),(438,116009349562500),(440,2029380556482165260308),(446,16040583271),(453,70126147164360480325542057),(454,1121482075565359132),(458,12102005421855090442248),(463,66527231909933),(507,4612172457768638652436),(509,14610105065593773359110),(510,3210116305033915211784),(514,11400583292892121530416),(519,842273747377504358),(521,120407396073604),(522,1535757713060167700),(527,1387164214258737197),(528,14228562004),(531,16711753824),(534,179227241136199),(535,10920940895137379459110),(540,97867407704196),(549,11953868503918762827780),(550,11953940561512800755716),(551,11953940565911115702276),(552,36574359943365023983239188),(555,1387210952025743396),(559,8560307181928007909478),(562,954875284611965060),(563,564567156693471053442960220256),(566,7261909810680061145035885890830374),(567,179227241021511),(569,118210990497894),(570,14362935495),(575,29319144665570633075466265),(580,138548934615068),(583,206716307161161),(585,16711983206),(586,210471871530302691900901326873),(588,126034501659974905484714052),(590,1824016129241743426),(593,108314177724548),(598,13134550210374026240036),(600,881503981245039526144649830436),(601,14499591243684718878724),(603,1031424932129742981),(606,114912388055181),(609,125908175700070),(614,9150539907251877355541),(615,299617156656046260526568996889),(616,1062975420436652134),(617,1139536613565079654),(618,114912656949392),(619,17114341520),(620,139650930221180),(627,14462679743887837822992),(628,114912724066400),(629,114912723607648),(630,114912455172192),(631,11363577185613537116185),(632,17047134329),(639,1121501872479477824),(648,8458014897930269614547881758629894),(652,14295834720),(656,732918538042295384257480433689),(657,1031424932129874068),(658,959375034673414308),(661,14295834745),(662,3813588059175486948344135645567639285800157188),(666,14430150752),(670,14430052448),(671,16711868512),(672,14429659232),(676,16711852128),(677,16711360608),(678,14295441504),(683,13490135136),(684,121510330343520),(687,267426182052122370021991555097),(689,1387164214527172653),(693,139100368601146),(696,124834135071054884078067732),(698,3166831053069703132748883200831401373210902534),(714,765104375006768962043948638231),(715,121510733455456),(716,139103053766752),(717,121510732996704),(719,13208400240362920927302),(720,1148557007898976443),(721,121510330736736),(722,139654687424552),(723,139103053652064),(724,121509793472608),(725,14832771168),(726,8154442781860312612961),(728,13134536690777708732461),(729,463926290916220973),(730,89464348029142593159110664),(731,13208400238161615511593),(732,9298154428528259072029),(734,262470492258837264976979705860),(735,8032096675049588280127517135863814),(736,1576312102422495262),(737,7464832938897479922142870482845742),(741,14457078617451429223563482547464863750),(742,475414917993410568711016128553),(743,104465887043750),(746,16711753830),(753,2150187987981889525463080228667396),(754,15369789542),(756,15235047526),(770,616558216433020623177598181401),(777,8707894634869326946406),(782,487333200953225686813293327080006934134818),(785,128108339716198),(786,131407277514854),(787,131407277252710),(788,267425576998862690459324809241),(789,105565331071030),(791,1071984269830963302),(792,1044959371652808806),(793,1071980969417031782),(796,13134536690777708666921),(803,21762362033678585266511876),(814,136904835899494),(815,128108474212454),(816,128108473950310),(817,136904835670118),(818,136904835407974),(819,128106594902118),(823,163424709612943488351884935172),(827,11437409201753074081823),(835,15053106174029839482925),(839,1783450743219552262),(841,11068393247788337758237),(845,9150544426797242687608),(850,2089063),(855,1783483732595408962),(858,106114751733918),(859,140203772993638),(860,959366238378934421),(862,76171514163677233965932569),(863,3800484190580992712724),(865,16711852157),(866,1396146124611698710),(870,4706086072897348255536408662704230),(871,262470491963644311155090112518),(876,17047224441),(888,4464598511229094699049),(894,138555109671032),(908,6267479993880358082788650075193350),(909,139102919499930),(915,959382731590189211),(920,93096623027554059869822996),(921,1751958535203815490),(922,14499438098204019703812),(923,36574359961388218787110948),(926,126033652970105136648265733),(927,15089733908562725355524),(928,1841997538375368710),(929,1765436344710070278),(930,36573843421020160293896212),(931,2535568626940742411777438338326564),(932,3481897),(933,3514653),(935,3547417),(938,3252489),(939,3318025),(941,14315015690164528848900),(942,3219725),(945,89464348029135995418124293),(946,124824616366432827151122451),(947,1769972933713297474),(948,257522661737771761182796259363),(949,93393319986369189638496281),(950,128451984121095870547787811),(953,7896030721796641939608),(956,3345258796717459895782673628447339088464445444),(957,12544200348022356516869),(959,3514649),(960,37783433332437439970910249),(961,3219739),(962,15237560108916392214578),(963,1693419988264460329),(966,973128469113632278444939690020),(967,3547421),(968,237703832053155936910962720774),(972,3481929),(975,3186983),(979,1328622920084013102),(982,3449129),(983,2531625),(985,3547433),(987,3416365),(989,3481901),(990,3547437),(992,2531609),(993,84628386433217749590450201),(996,51509978324425546537373823031492870148),(999,3449143),(1000,1031442525658071142),(1002,3547447),(1003,3383611),(1004,3416379),(1008,841835801074019975150191583252),(1009,837725059920863261),(1014,1148510821765619737),(1015,215421515808933400127878594564),(1016,3219781),(1018,3252551),(1019,3252549),(1029,3514697),(1031,206718655995932),(1032,1062977070777671843),(1033,1144053410284773569),(1034,10920940890739064381445),(1035,3481969),(1036,32039744327097051387052036),(1037,163424709428498568361369796612),(1039,28682973269609710580374689862505882422717125361670),(1040,3449173),(1042,584377824689863788102519529492),(1044,1387155418031357977),(1047,124258908299445),(1049,108312969625746),(1050,262473817026188621641226010630),(1051,13577880057941779415088),(1053,1144051208040226940),(1057,3514721),(1059,1693419988264230953),(1061,8707894651364685750405),(1062,3449189),(1066,3383655),(1067,30529029805961730265759748),(1068,3449191),(1069,180759195041015678651917811721),(1072,864780198695960640),(1076,262470491963644302907209203716),(1080,32644797613785568709779478),(1081,1116981777828708472),(1083,107605761626497342771732516),(1084,729666712316706840),(1085,1134996176338190460),(1086,30829600855720030204313616),(1087,56494238589368225162860045810008236038),(1090,8412471988114417819676),(1093,3449209),(1094,990909029164671124),(1098,527417468764034219185229938824),(1099,1026913082406707240),(1101,3416445),(1106,1067470223769706644),(1108,1031441426146426982),(1110,14647012061241271173124),(1111,29319144665567884027920409),(1112,1062975417483550822),(1113,115460667629670),(1115,1121526064956604518),(1117,16711360577),(1119,1062975419631042662),(1121,1062975419899781222),(1122,869297544702009446),(1123,743160465949368370),(1124,103370942927299899061624902),(1125,70126036357782601903390822),(1127,257522055577684927996519170056),(1128,93096623027554059869782041),(1130,2548021),(1132,16711491686),(1133,31133566511758590756913225),(1134,69218936178212807294337126),(1136,1062977070777794662),(1143,8449369985366539518054),(1152,279253417023684628),(1157,869294787264938012),(1159,139100368142394),(1170,540479238646857753),(1176,2150123604822501335320604474130436),(1178,7084410014100092207265),(1187,614087175341573038635330568237),(1188,954847241695821889),(1190,1062977070777532518),(1193,8080435104440829116518),(1204,941364482575302752),(1206,864793395117391917),(1210,117112149655684),(1220,95668317397088),(1228,3210012722242485723161),(1232,102266795630643),(1235,89464237222574612355031048),(1237,17047683169),(1243,8707894644215712481413),(1248,1031433177661751398),(1250,37782916828106975730901037),(1252,9408708772937214402707),(1254,107598382910851808959569961),(1257,4464580495727986647085),(1258,12483231802),(1265,119860459208768),(1274,32642952709671524061315084),(1275,125358956970084),(1279,8560320680630114459781),(1286,7951551351285401212577852564906003),(1290,136354073247864),(1296,1062975417483559014),(1308,138553096503420),(1314,169328347652115),(1320,126035128867289459990429732),(1325,3578907060873059311624),(1333,139650929729580),(1339,1878047778421514265),(1340,103367511400512091415044121),(1343,267425577441638605167442239513),(1344,3416373),(1345,3088693),(1347,10330424396301230874644),(1348,3449141),(1351,864796144299327633),(1352,8560320671284265689221),(1353,3416405),(1355,169328482099220),(1357,3481957),(1359,4538385488073688784932),(1360,14647012050793696116740),(1364,15385147554159988547604),(1365,1026915284316102803),(1366,3383607),(1369,124259512311955),(1371,84628238598039886771691528),(1372,169328750534676),(1373,3514709),(1376,1387164214258737193),(1377,169882667630696),(1380,1387164214124494893),(1381,1387137825644060713),(1382,968389382095683686),(1384,17114341559),(1385,1531292598890307604),(1386,3394583760614552150045),(1387,3547445),(1388,13577744951052738560048),(1389,990912328639176863),(1390,1071982616738316390),(1391,124259109585043),(1394,8449401512213265662054),(1395,819740902075195420),(1396,2089023),(1397,125908175700131),(1399,7896030720147173081234),(1400,138554371711148),(1402,1121524407165583400),(1403,4464580469339371970601),(1407,139104060350560),(1408,15238159087663946547222),(1409,110511187230804),(1410,4464580490782332067860),(1413,8449568167940607778918),(1416,14020088513050138288157),(1417,1531271707766587412),(1418,17114341563),(1419,574473093641755076055350182020),(1420,3416421),(1422,304565894498710824090092585028),(1428,1396149973036736550),(1429,257522057164172478927826354196),(1431,1387138925356941332),(1433,8560320698775009566884),(1434,32644797613785568709779494),(1435,3088681),(1439,1139538264443166822),(1440,963875881360351296),(1443,963870936511217766),(1444,1139536611417333862),(1445,9335083936124767674470),(1447,196266382622740),(1448,1535756613347213332),(1451,100616253915238),(1452,1044931881915932808),(1457,12886458432),(1459,1031432078150107238),(1460,16711753897),(1461,1031433178601300070),(1466,9150611980239077974053),(1467,196266382737444),(1470,529893348694783285178199670809),(1474,169328750534692),(1475,105563586240540),(1476,138548935073820),(1477,1387141124380270633),(1479,124259244089522),(1480,8560320698775009304709),(1482,1139531116543770772),(1484,138551350796352),(1485,3394583760614820585492),(1487,544992733073653796),(1495,12101501001654193168392),(1499,11437512782895236112425),(1500,104465886945443),(1503,138548666179608),(1504,12544168821175362166809),(1507,10330505466592283009044),(1508,84628386370159656615223316),(1509,9408704273736170651806),(1510,12544240881519320178708),(1511,881516070503235676835785506836),(1513,102762421346442267177754644),(1514,102762421346442267177951261),(1515,13134568224771998818340),(1516,13134568225872584286281),(1517,1603340847951945795),(1518,2109586016971110472057951929704456),(1520,22065294469363942759276564),(1521,118209782268051),(1523,1031448573240443021),(1529,11437373172956055093273),(1530,963870936913961112),(1533,1878051627853062164),(1534,15384998935372285378580),(1535,11363649243207575085076),(1537,169328482099236),(1538,1531291499445788692),(1541,109413689352324),(1546,1387141124380139545),(1548,1955580069388444942356),(1549,1955580069388444925960),(1550,10920927384338698674184),(1551,3136185210800812793864),(1552,116561118437460),(1553,3394583760614417907732),(1558,10330568524683177787400),(1561,1387141124380196884),(1563,17114292407),(1566,1117002666804584489),(1567,12618104419007823659030),(1572,1387138925357015081),(1573,1026913077574344741),(1574,37782916828106975730901028),(1579,1531274456680013844),(1581,257507548283359593711190442004),(1582,544991083940454441),(1585,124258908168355),(1586,1693419988264460361),(1593,8449410519962276364451),(1594,53501203269633363779174548),(1596,31133566511757491043901476),(1597,106115422937254),(1598,119997251088368065889599494),(1602,138548666441752),(1604,3726625148993387438105),(1606,9297974263098257735804),(1607,13134536690777708666916),(1608,1387155418031472665),(1611,9335119980317432512564),(1612,90673421170501635002310673),(1615,10920801280799883427865),(1617,10330613552982870097937),(1618,25691703047370651400871958),(1620,881516070392483148200608563220),(1626,3136315816840481808389),(1635,124256760553619),(1636,12544222866021097381913),(1642,7896030720147173081237),(1644,107598382910851810972770345),(1645,12581165904211053658148),(1647,136352327729249),(1648,138555109081185),(1650,10847144907794861588519),(1653,257522057164195006273020002312),(1654,13134568225872584024105),(1656,11400556238304780255240),(1658,3136225745947647483926),(1659,3726656680787848871941),(1661,1878033483763654697),(1662,9150616477794412150904),(1664,1531277205727518740),(1665,1603340298196131876),(1669,9924807708507631837218),(1670,1387155418434150425),(1673,267425577257171164430682325012),(1675,881516070392483148201413910548),(1677,1860053724232704050),(1681,10883876259756947587076),(1682,1531270608053706772),(1683,35667296639277774712512585),(1687,139100368142364),(1692,13134568226422339739683),(1694,105564659392553),(1695,819754096349077556),(1697,10330361344806667583505),(1698,89464347776934416151093256),(1702,1148524020133961894),(1703,11437512782895235981337),(1704,10920940892388331905032),(1706,89464348029139843910148101),(1710,89464347821974261319671843),(1716,37726371519691933470824745679074433960165406457860),(1719,10330613560679854186504),(1721,1531292598890307652),(1727,10920972448372451778596),(1728,15052993565896005427204),(1729,13134563722822712401961),(1731,4464598511778850562084),(1732,1715922041267961924),(1733,124259512262803),(1735,1116992225403764856),(1736,30528956027997586175721480),(1737,100617461989524),(1738,4612140911130032021512),(1750,76473118411316372855619747),(1752,963870387829194903),(1757,17114194087),(1758,46733808017427),(1759,1135013217291304988),(1760,990912328639078547),(1762,10920801290145732263961),(1763,250085952602926880966257614870),(1765,16711983273),(1768,10367601642015057035286),(1775,3579060210200169848857),(1776,292170473846215003929512673288),(1778,10920801279150615986201),(1781,84628386370166254490329113),(1783,1049464070926041191),(1787,89464347812967062064930824),(1789,1139547058119573532),(1791,12101528030949210136584),(1792,36573843421020160629440532),(1793,207261498900500),(1794,4464643547771902918676),(1801,11363649242107258019859),(1803,36573843380488864300179485),(1804,13134644787616005259300),(1806,267426484283635819374929559620),(1807,982944339723124794798035222532),(1810,103366957998189880329822233),(1815,7121204404911619604625),(1818,981896881436541108),(1821,544992733207896100),(1822,31435871731112846156963865),(1823,6715371477258046119973),(1825,9335169524312118607992),(1829,954846687443263509),(1830,17047224417),(1837,139104060399829),(1842,1603350193733672996),(1844,12544240880419607224340),(1847,954868685662224433),(1850,3579060210200035606557),(1854,64684283672963038772920357),(1860,250085953230210760012963512345),(1863,11363649242107862163476),(1865,139654688407705),(1872,37783433354947741056475161),(1875,309521885896220996391800479789),(1877,119988322805682997972582406),(1883,1603338098971156525),(1885,869293691444699188),(1886,9150400301163202388088),(1890,11363649245406598373396),(1893,12544222867120810532893),(1894,3800421132487614603289),(1895,107598235323386771469148165),(1903,8449599694786998206597),(1904,7084364964907732607040),(1905,138550679707702),(1906,2068969203979851894350259825983492),(1907,138555109081153),(1909,29319144589002841736323097),(1912,125357748199465),(1913,11437373172956055117849),(1918,138555109671036),(1919,17047715961),(1920,17047716088),(1921,1135043460841013357),(1922,138551351017593),(1923,138550545686580),(1924,138549740380200),(1925,136352327770232),(1927,17047224445),(1931,495231025565569714135125794841),(1933,136352327770176),(1934,15975348768584749072392),(1940,3984960646211776692265),(1944,26296534919090384597655577),(1946,36574359943350728385601561),(1947,89464348029142592689324040),(1950,1387137825308483604),(1952,1540295950055694343),(1955,12101528036447238037572),(1956,102762421292397422382063641),(1959,7379400247656378327068),(1961,74959525675627517491986504),(1965,13134568224772870971428),(1966,564565343267803087557919940633),(1969,1932057985513848840),(1970,138549740183592),(1974,963854440950579284),(1976,1139547059999383672),(1979,1139547053220069404),(1982,7084364968756828586048),(1987,900812292571865128),(1998,1387164214527172649),(2002,139098757988410),(2005,13134644787066249257001),(2006,1441292072853569568),(2007,105564391546920),(2008,954831296360972316),(2010,138551350992960),(2012,9150544416351278243960),(2017,139103590588621),(2019,138552692973652),(2023,1139527264494059564),(2025,125357748330601),(2028,125908712857797),(2032,1387155418165714973),(2034,139103053717600),(2036,9150616484391481917560),(2037,11400574281844173340708),(2039,50583239565331),(2045,1391662868097171476),(2047,99516809420947),(2055,1603406818917769252),(2057,292180146544188121310654791688),(2058,89464975092337560468619289),(2059,102262634897459),(2060,7859128216003466666008),(2061,12618036868861838139465),(2062,12544240880419607257117),(2064,102761830983068565259853837),(2067,130307430383661),(2069,1387155418165714969),(2070,30528587061584316315639828),(2071,9297974253752878801020),(2076,30528587061584316315639837),(2080,2287643992258494275606),(2093,13134568224770857787428),(2100,85837312243812533516058644),(2106,14631403698),(2107,1531274456948449300),(2111,4464598511778850578468),(2112,4464598511778850578477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x562094cad11229 0x21447b4037806e 0x2141ec8096810b 0x23f404bc72f010b) (w 0x13740a941298252 0x566346818682a7 0x26420bdc71d1225 0x53c01742218842)) (q (w 0x24ba017c0a9081a 0x2512054c8f10286 0x19da128c9a3004e 0x1a5410e41c98392) (w 0xd2c58887850d06 0x8e412680210e0a 0x876410889f103a 0x87610e85ef1621))) (q (q (w 0x13f406d88310a5d 0x3c61ac818301e2 0x2b5c44f821d1865 0x164428d88271042) (w 0x8479a41838e0a 0xa4e4b4800c843b 0x7641fc8cb50c8d 0xb944cc83fd03c2)) (q (w 0x76627a810106a2 0x1aa0f0c0591a89 0xf84035431b87aa 0xe5e1e7806a86cb) (w 0x1aa1ccc3db00d5 0xbf4035439b8792 0xe7634f806a85fb 0xfb21d2c2ed07dd)))) (q (q (q (w 0xbb413c43a985da 0xeae351806a84f3 0x1aa1d7c6a100d5 0xbb417542ff85fe) (w 0xba617682e885d7 0x1aa1a1c2ed0685 0xf9c035433b8676 0xf0e17686a8876b)) (q (w 0x2c5a048c2ed0121 0xbb418843c985da 0xf3e1768d3c8623 0x1aa1a0c2ed0681) (w 0xbb404543d19692 0xf5617685208117 0x2bc21edc2ed1555 0x2d2c03543dd85da))) (q (q (w 0xf8e309806a87c3 0x53a1f3c2ed1cdd 0x212c035414f85da 0x956176825487d3) (w 0x1aa0f3c2ed03cd 0xbb4027406b8522 0x1a61768068809f 0x3920e9c2ed03a5)) (q (w 0xbb401740e585da 0x15242a58120805f 0x279c75089208523 0xc1c4f542ed8006) (w 0x10840018bbe860f 0x25121f5c54b038e 0x372c3cc8dff00be 0x208c364826b116e))))) (q (q (q (q (w 0x19ec344818f13d6 0x109c17689e713be 0x71c4f887050a7e 0x248437f839b13aa) (w 0xfac15d842106ca 0x1cbc176c5490636 0xfae01f88788737 0xfb64938b7d11e1)) (q (w 0x2e009800b07d5 0xe6c0e3831b1731 0x4145e742ed85da 0xc1c52141058892) (w 0x13e407c8514860f 0xfbe0108c648737 0xa6412b83bb18e5 0x278c28584130e2e))) (q (q (w 0x25142f284c303f6 0x195c31f8b3f13be 0x27c44f986350caa 0x18721ddc72b0e3a) (w 0x2d9c3d082df0d5a 0x21a436f86e3128a 0x1cc411682350e6a 0xdec0128375152e)) (q (w 0x222c42a8ad701f6 0x1c0421d88871126 0x13d458284510b1e 0xe7433d89db1182) (w 0x1c4434e89e30aca 0x2484010871d13e2 0x58c38b40fb8e56 0xee438b41638a0e)))) (q (q (q (w 0xb7e39589f30776 0x16844f2810d01f5 0x24840b189e705be 0x1c4434e89e307a6) (w 0x1cac4f9871d13e2 0x58e3958b6281f7 0x2f2a0a5c6f50295 0x27cc1c3816303a2)) (q (w 0x122c30a42df8e56 0x52405b84d50cbe 0x1c4c138803b063e 0xb7c2bb86e90a16) (w 0x1c744f885990942 0x2a3c39589f30e52 0x27c20b1c163070e 0x74c1da427183e6))) (q (q (w 0x5400542df8a1a 0x2454002895c8017 0x1d3c6f543bb93e6 0x441b3820e87fb) (w 0xbe620482f8841f 0xd9e5278ddf1219 0x31e21ffc10d0305 0x406c2a584810b8e)) (q (w 0x9ec220846b09ea 0x9cc428880b1092 0x240c0018a1884e7 0xaf467d87aa8803) (w 0x2922203c23b0652 0x17e2212c9130006 0x1a54223858d060a 0x10ce11d8eea860b)))))) (q (q (q (q (q (w 0x207413d8e2511b1 0x256c4dd8101179a 0x157a21ac91314aa 0x92434b8b2b0dca) (w 0x10de08385d90882 0x3a3a231c1070b95 0x208c56b8a9b20b6 0x11c61248697104e)) (q (w 0x1b943708feb1d1d 0x41c12484711e92 0x1852238c6970882 0x1dac81544778a4a) (w 0x11f63a0868688f3 0x146a146c5990519 0x28e08385910146 0x1dfc3e18bc91435))) (q (q (w 0x120607f8bff0f8e 0x2762071cb1901c5 0x2ae411d84858592 0x10ec1ca448d86f6) (w 0x8fc34b8a50872b 0x125e1a887c88923 0x3d6c24dc64b1295 0x152c478449f8bea)) (q (w 0x248437f893b0fda 0x8cc34744a5857e 0x248439784a48467 0x2a040b342bf857e) (w 0x2df40aa87ab0a72 0xafc48b828911e2 0x24ba252c91d0692 0x153c2a1892d08c6)))) (q (q (q (w 0x1e42253c8f11156 0x1c8c6f08c1b027e 0x24b41928333020e 0xfb429c805f094a) (w 0x23c445584a7124e 0xafc48b828915ce 0x2f420e891d0692 0x11141998098894b)) (q (w 0x35bc2438f37183a 0x1f143bf880b0e92 0x138402f864d0f8e 0x206c40c81de8133) (w 0x340c199842d087e 0x2a6c60e8baf090e 0x17c32687490f32 0x1cfc40084e10042))) (q (q (w 0x2640818e130502 0x10b40a181ea83bf 0x1df46b780891036 0xa0439f880103be) (w 0x264709810300be 0x26624489208113 0x217a081c72f1241 0x77e2db82871e3a)) (q (w 0x120c2548025089d 0x1ec4540880b1bfe 0x37440b540258f56 0x3aac3f780f309fa) (w 0x946e28d510482 0x7a40ee868f0fee 0x8402f81df0006 0x36ec17c40258662))))) (q (q (q (q (w 0x404c2048137074e 0x24bc5be81071e9e 0x842a4853f125a 0xafc48b892700be) (w 0x24ec38186690e46 0x2482079c8f10926 0x3ce0c480f30e4a 0x24ec3858ad10131)) (q (w 0x2a6c5eb892683bb 0x247456087c50ab6 0x245c2a9892d03ba 0x24cc34482bf110a) (w 0x22446741dd81e6 0x152429c8b7d0152 0x22ac02f8c89125a 0x245c478864d1246))) (q (q (w 0x249a044c91d057e 0x22140ee80890baa 0x2a60798933057e 0x2a425283550591) (w 0x3cc4998099123a 0xafc48b81dd0e16 0x1c2c04c893b15a2 0x18e4391838c8133)) (q (w 0x12417687ab1632 0x269c15f89170132 0x249c0c488f100be 0xbb419687030cc6) (w 0xafc48b80990092 0x17b423d807a8153 0x249a054c2bf0152 0x83a054c0a90566)))) (q (q (q (w 0x3534204815d063a 0x152433483ed0266 0x1c0c29f802f0a96 0x1c9439189211276) (w 0x12417682bf122e 0x124c05489330132 0x34ba017c0a91266 0xbc49c80998e5e)) (q (w 0x2b4408140a98a92 0xafc44280890a92 0x24cc2a9854f124e 0x24ec05480490926) (w 0xcb464f88f08113 0x249c64788530f66 0x22449687030cc6 0x124c49982ed047e))) (q (q (w 0x152a054c2bf122e 0xbc49c80a90132 0xaa410380bc8133 0x1243318927078e) (w 0x124c49987030132 0xbc49c8089125a 0x3224478854b0206 0x24b449380990092)) (q (w 0x1c0c49980890cc6 0x1a9415f89170926 0x2261a58494805f 0x245a017c02f1275) (w 0x2b5c0b38b8b000a 0x24dc286880f1126 0x24da04cc34b005e 0x2a649c802f0e3a))))))) (q (q (q (q (q (q (w 0x3ce118834d173d 0x40e017872b126d 0x1c2c14641339242 0x203c580888683bb) (w 0x135a0f4c02f126e 0x3bc0f481371c5e 0x59c1ba893b122e 0x224c48e8ad71892)) (q (w 0x1434154880f0132 0xd2c010802f126e 0xbc49b8b87123e 0x24dc3958d2e8133) (w 0x26604c891b005e 0x40c04c83c71241 0x13041e140998152 0x4bc01f90188153))) (q (q (w 0x2baa01fc1270236 0x348c0cb410386be 0x24bc2a688f1148a 0x115c12382350a6a) (w 0x2b445c58927123a 0x2c5448d891f0a32 0x22ac394893b07b2 0x224c56b88871246)) (q (w 0x24b40178937101e 0x2e2409982a90132 0xa52017c02f126e 0x3e743f14099864a) (w 0x34e43d382948267 0x2c640ab8d7f1b06 0x8fc44988890f66 0xf5c01741678d1a)))) (q (q (q (w 0x295c3828ea1032f 0x152c29f80bd122a 0xbb434887230782 0x7a639184d8817b) (w 0x7a472641eb8a96 0x4862a4812083d3 0x292c1ec80bd14e9 0x7a409089f30a92)) (q (w 0x13fa05eca7302c2 0x2f448a81eb1176 0x80c01740bd94e6 0x7a61da802e8243) (w 0x1a4a05ec4f10179 0xb20f5c32d0476 0x289a016c591021a 0x2f44cf883b0176))) (q (q (w 0x29cc39782908407 0x894539420f8e56 0x2224010870b0406 0x267c07f8f3d1502) (w 0xacc7804225817a 0x2ec513822514ea 0x83c4f980bd133e 0x29d40c48f00848f)) (q (w 0x4345618f3c8313 0xa1e05e899f0042 0x195c143854d1495 0x2762143c54b14e6) (w 0x241a5828d878e 0x154c2a38a4b14ae 0x8ec0c482871356 0x91c48a80bd133e))))) (q (q (q (q (w 0x3c020c4c20f13e6 0xf7c01742478a96 0x83c4f98247050f 0x152478042478312) (w 0x109c51342bf85be 0x1f143a48c9f05f3 0x267c11d8f01091a 0x27cc1ef832d017a)) (q (w 0xbc15f8a4b020e 0x91c48a820f0312 0x29d2123c0bd133e 0xc7639182bf87be) (w 0x624017820f13e6 0xaa44f94189848e 0x1c8c53a820f8e5e 0xa444f942478312))) (q (q (w 0xc9612381890552 0x14fc52b84f51735 0x164424280bd133e 0xbc2a48a4b021a) (w 0xc9453a8f0f0732 0x91c0c480bd133e 0x27cc0c48a6a848f 0x6261238a730e56)) (q (w 0x29a45258471144d 0x372c1648549084e 0x267c00289151e02 0x6244ae89bd017a) (w 0x91e53a8f0f14ea 0xa4639582910001 0x26f412383c713e6 0xa444de42478312)))) (q (q (q (w 0x95446c42918312 0x91c4ec834b1b96 0xf7c01780ff0552 0x1448a80bd133e) (w 0x6244ae829113e6 0xdc5134255937a 0xe7c32a863f14d2 0x2f44cf80210e02)) (q (w 0x22244de818912ba 0x9545398c151502 0x1401782a9122a 0x267c14889f307be) (w 0x6244ae89bd017a 0xba12ac24713b2 0x10dc08383990306 0x1431b8441122a))) (q (q (w 0x29a45258a2711b2 0x372c2a484271e1e 0x95453a871d0002 0x284c476824713b2) (w 0x25744de80bd133e 0x156401741838312 0x95614689f2848f 0x17945858b910181)) (q (w 0x3065b58661053e 0x25746e589ab0305 0xa84143428d8312 0xeec380889315ae) (w 0x193c36c841d078e 0x289c0c489bd0042 0x2f44cf828d14d2 0x60c1ef8e4c8523)))))) (q (q (q (q (q (w 0x83e1078182864b 0x267c39782c104a9 0x44ae88d90306 0x26f40c480bd0522) (w 0x3fc107828d14d2 0x2f44cf8325005e 0x24540028e92841f 0x26f41488001041e)) (q (w 0x60a0c4c18912ba 0x204c4d5420f9c9a 0x6260c18189041e 0x62453a87230305) (w 0x6261e9802e8307 0x22242478557144d 0xf7c0178fe11502 0x84525872b13e6))) (q (q (w 0x1ca40c180bd133e 0x83e77f87290a9a 0x295a12ac6ab15b1 0x195451381d90a7a) (w 0xf7c0178225043a 0x1ca40c183c713b2 0x267c39589f30552 0x245437f8f01017a)) (q (w 0x94c5134225841e 0x3fc54b85191502 0x89452581d3005e 0x3c0439589f30552) (w 0x2f44cf86ff0042 0x1ca410789150306 0x267c54b818283a7 0x2f6446c420f817a)))) (q (q (q (w 0x74c53985a50556 0x852112c95d13e6 0x345c51342158d12 0x85453a8813044a) (w 0x267c08381d314e6 0x2aec00189f3017a 0x1f145448a9b113e 0x267c083820f0f8e)) (q (w 0x372c539420f817a 0x80c154421583a6 0x80e0e98a7314ea 0x289c0aa86cb001d) (w 0xa2462b8a570a86 0x2cc55d8749113e 0x40ac3e387c51512 0x257410185910e46))) (q (q (w 0xe1c1078a69042a 0x14340e98a730306 0x27cc05e899f020e 0x14fc52b400f8006) (w 0x267c059808f0286 0x29cc0c18387017a 0x23e4ae8aad03a6 0x29a41218ca905f1)) (q (w 0x41c286895d011e 0x2aec3df81d314e6 0x40ac3e28a9b0f8e 0x23e0c180bd133e) (w 0x289c34484410069 0x23c6e5842714d2 0x267c08381832056 0xafc0e98a73017a))))) (q (q (q (q (w 0x3c017800313e6 0x27cc007802f063a 0x39d4017400f8006 0xd242a38a5707be) (w 0x29cc05e899f0306 0x245453a8e4d03a6 0xba01ac723001e 0xd42a5408f8732)) (q (w 0x3c48a81d314e6 0x74c2a48a72801f 0xb7a01ac00f1496 0x3fc1b841558e5e) (w 0x267c0aa802f03ca 0x29d40c18143017a 0x14e448a8a570e46 0x3c52580350aa6))) (q (q (w 0x29cc18981d314e6 0x7fc017400f83a6 0x2f624e87b4806b 0x39a20aac0210f0d) (w 0x2cac3e386e11576 0x23ca0c1c44106f2 0xf644a280031176 0x7fe7b281d392b2)) (q (w 0xc101c54b11e5 0x63c101420f92b2 0x1c14386889f1042 0xbc4ea89510b22) (w 0x25141eb83c10a7e 0x256c34881ff041e 0x74e4ac82ed03a6 0xb740c2818108f9)))) (q (q (q (w 0x227c1d883b30e1a 0x74a0ffc7050fb6 0x83e4a283d91e12 0x74e107872b03a5) (w 0x1cac4a283d91e11 0x74c361894e841f 0x83c4ac83d912b6 0x2514165800e842b)) (q (w 0x253c2a9820f042a 0x74e107895903a6 0x83e00684bb204d 0x34fa096c12d005d) (w 0x1c5400742158042 0x94e38b800e844b 0xa264ce8df712b5 0x266a146c1990679))) (q (q (w 0xb5c4f342918092 0xafe6108a468557 0x387216bc40113bd 0xb7e2ec863b0882) (w 0xbe64a28003129d 0xec41d982dd0369 0xc4e0808570836b 0xc762ed86850be9)) (q (w 0x26044d08e3f173d 0x25044d0804c864b 0xa8219ec9811352 0x92c11b434d9586) (w 0xb841718868846f 0x3e40d182f506e3 0x2c4c80e85130216 0x214c42887bd1576)))))))) (q (q (q (q (q (q (q (w 0xbd627a84410bf6 0x26421c6cac31051 0x1c321ccc10101fe 0x300a1d3c58d0d2a) (w 0x2f2193c249064e 0xec41d982e7030a 0x2434326802c817b 0x2ce47980b3120e)) (q (w 0x28920c2c65715ed 0x27c2173c6550a32 0x116413143bb884a 0xf4e152862e84c7) (w 0x3a1ebcae9001d 0xa3401743df8d6e 0xfb6281882e851b 0x4c2200c65913bd))) (q (q (w 0x88c09580e10702 0x4ae14b829081c3 0x4c62f3825b1665 0x21ca1c0c04b1221) (w 0x1eec3bc442d98e6 0x4e44fa84b50f8a 0xcb41a58b9b1716 0x363c7f4842c8273)) (q (w 0xb8c1708d68885b 0x1bec1a884f50106 0x26e452982f705e2 0x34c4e48545045a) (w 0x282c75e8873070a 0x8646c7831b11ca 0x291c1e089d50bca 0xf0a21bca650aa2)))) (q (q (q (w 0x96c408861508a6 0x226445187bd086e 0x1a4438285910e1a 0xc6c4ea8a47065a) (w 0x3c31a83c10aa2 0x193453285e50e16 0x104400744379e16 0x113e18d8f0a8823)) (q (w 0x3bc2229c1c714e2 0x21a21bc63d086e 0xac417844578eba 0xb841ab8d39043e) (w 0x19ba10fc23f0bba 0xec404082e105ba 0xac636e86e50356 0x566198864d02b1))) (q (q (w 0x3f821abc72314cd 0x265c37a84599586 0xd240c283b488fb 0x290c23e802f132e) (w 0x2c5400743b58cae 0x121607f8f3c88fb 0x3fc083804f005d 0x1c141a58d1a809f)) (q (w 0xe641bd44898042 0x107415f448d86de 0x2a243f58fac857f 0x3f3c01781e3091a) (w 0xcc412187251492 0x1fb417680490596 0x3c0b0872b148e 0x1c4c00742cb9486))))) (q (q (q (q (w 0xb2c4a48906891b 0x1cac4a442cb8e56 0xbc0c38fa4893b 0x241c06f80bb030f) (w 0x109c50c864b093a 0x27ec18082210e5e 0x1a3420e83e7001e 0xb2c521872b148e)) (q (w 0xc062138a188597 0x2f821f3c605120d 0x3ec434780ff1d56 0x9dc3928407015a) (w 0x5b4129813d0282 0xf9c4d78c3713aa 0x84198805f03be 0x109c50c846b004a))) (q (q (w 0x190c16585ed11a6 0x3c397822101be 0x28fc37f88bb120e 0x124c397853f13f6) (w 0xba012c2bf0596 0xe5c017416d8796 0x9de61b800e83bf 0x10c02286c51171)) (q (w 0x13447218ce08087 0x30f428c8c3d0c86 0x14340fa80e0857f 0x2e5467040e18446) (w 0x140c28c86ef01c2 0x11542f288a9057e 0x6aa0facc3d0c86 0x3a15fc10103ca)))) (q (q (q (w 0xdbc4b682cb95a2 0x20c49843318332 0x21a20d3c1a70356 0x29c2084c10901ee) (w 0x1cb448841ab8a92 0xe5e0128003010a 0xeac1e5c5af0e21 0xc8453243ab8016)) (q (w 0x6847ad43e7873a 0x15dc38b817f07e2 0x1f143eb8a9b0a06 0xf9c7ce82430f7e) (w 0x3c06f83ab0b3a 0x275204bc67b012e 0xeac72d8097058a 0x940b080978e56))) (q (q (w 0xc8453841a18006 0xc863958003004a 0xc8208fc11f005d 0x152401243ab8e4a) (w 0x288a1f3c72f0006 0x68405d84078a32 0x1cbc1d58003004a 0x1cac00780df07ce)) (q (w 0x282c532864d030e 0x37c0d0832907ce 0x943978aff0cf6 0x1cac00783ab0006) (w 0x5241ca8526830f 0x1ec40d681af1016 0x17c05d8c9f005e 0x3f9411d81f51446)))))) (q (q (q (q (q (w 0x152438d85190a06 0x1cbc0c38fc30016 0x37c1d581a10652 0xc012872b001e) (w 0x61e5df80df82c2 0x9c5b5852908e9 0x265c07f81d4804f 0x57c6d88cc68343)) (q (w 0x6be8408984835b 0x756324868d0e56 0x48e2f285190245 0xe2a191c3231149) (w 0x944f2438b8cda 0x30e06184bc872b 0x36fa1d5c2ed08a5 0xc2467243e78552))) (q (q (w 0x846097821088a7 0x86224ec12f136d 0x43455442198bca 0x119e2828466894b) (w 0x16f2114c4f70451 0x162415f442b8856 0xc60028030857f 0x29a1eac0df07a9)) (q (w 0x9c04640a78dea 0xc2e010830a811b 0x3c219cc6fb0671 0x10c42f140f1827a) (w 0x10c606f88d0827b 0x118a141c6f70505 0x18ec13944638006 0xa1637d828484e7)))) (q (q (q (w 0x3a253cf410a59 0x100c00744098812 0x106620c800e8807 0x3a20bc417001d) (w 0x1034007440b8816 0x6460c8802e801f 0xba088c111005d 0xf1401743e587ca)) (q (w 0x47608e802e878b 0xba206c59b005d 0xd9401744a98b52 0xbe0db802e86cb) (w 0x6520c9c1990325 0x66404841958332 0x6de0cc83a48123 0xea21d2c1990b59))) (q (q (w 0x6644b643a98332 0x12ae355848c8333 0x277a257c68d10e1 0x59424144b98c52) (w 0x190423586bf095e 0x2f64428880b0882 0xdf412941658d1a 0x124c4f5437d891a)) (q (w 0x12be1be84928907 0xf3c25c837d0ba9 0x1a3446c89450116 0xdf415d82ed13d6) (w 0xf5c5f944af895e 0x12f627680d08973 0x8ca265c37d11b1 0x5140a3828f09ca))))) (q (q (q (q (w 0x11ac4388b3505be 0x283442b414784e6 0x2b4c6768f5b0f1a 0x1f1413d8abb1536) (w 0x193401087bf0f8e 0x8ce64481070486 0x251464482b313bd 0x9ce25789850996)) (q (w 0xa3e4298ad70861 0x2aec25385c918ad 0xddc3df87c704f6 0x1b8c370844913ce) (w 0x17ec69c84270a86 0x27c41478ced1eb6 0x193401089db04e6 0x32244ef81070486))) (q (q (w 0x12bc4c284cb128a 0x279c16681e884e7 0x12bc4c289df0a86 0xb1c4df868d1912) (w 0x2614139868913e2 0x109c2658945095e 0x12bc4c28c8913be 0x23f2139c4cb128a)) (q (w 0x1c8c147c2730a96 0x60c08681e88567 0x193431c85f70dc6 0x26fa163c4410486) (w 0x161434683cf0ef2 0x13d428981e90312 0x2f54114854713ce 0x214c42887bd1576)))) (q (q (q (w 0x121c02b805d058e 0x110428884e1100a 0xacc4f8855b13be 0x90c13988fd051e) (w 0x26144ed88c10c9a 0x120c2658945095e 0x8a627a851280af 0x2f1a02bc37d00ad)) (q (w 0x10c20ddc05f0376 0x9ce11d83d50f5e 0xa3e02b85490729 0xccc13d885504bd) (w 0x33ac4578803087e 0x138402f846b1bfe 0x153c29c89df13ce 0x276c46088fd051e))) (q (q (w 0xe5412185d90c6e 0x15c1ca855300ae 0x3adc0278b4e84bf 0x504358809c851f) (w 0x306430d859f087e 0x16c1a588551656 0x79452d89bf0f7e 0x7a4162843101fe)) (q (w 0x18dc4ed88c1051e 0x11ac2a48b410bb2 0x153c4ef853913ce 0x44a02dc057072a) (w 0x1cd43df87a110aa 0x26fc1a580f106ea 0x8e40f482c501fe 0x230402d8249049a))))))) (q (q (q (q (q (q (w 0xab42ec863713b6 0x11ac5a0855311fa 0x153c4ef853913ce 0x97c4a28057072a) (w 0xa441a8890e80b7 0xfc43e98ef317e6 0x23044d1825300aa 0x153c4ef86ff13b6)) (q (w 0x154c47e853913ce 0x18d402b83950a92 0xd6c00c40558cca 0x2fd402d829101aa) (w 0x19ac4f58055070e 0x154c29c86ff0cca 0x663818057072a 0x14e424085cd03d1))) (q (q (w 0x25142a781610a92 0x15602b83950032 0xe5402a855311f9 0x38f447e405580ae) (w 0x124c31a89df13ce 0x1c0c2a785390aa6 0x15c1ca805513d6 0x1b3202ac019128a)) (q (w 0x11d4766865d0bca 0x153c29c89df13ce 0x644a28057072a 0x15414882bb070e) (w 0x12ac368405b8dfe 0x15c1ca854909c2 0xaec64f87ad10de 0x2514326868d079e)))) (q (q (q (w 0xa4417680190116 0x16c4f586ff00aa 0x1542a789de80ab 0xe5202ac057072a) (w 0x152202dc0570a9e 0x90c13981e91dd6 0x154c47e894513d6 0xe5400c805b13be)) (q (w 0xff40f4408b80ae 0x11ac6ff847f101a 0x152424989e709c2 0x17c4c2808b0a72) (w 0x154c47e805b13be 0x644a28057072a 0x1bbc2ff8d928117 0x2761ad88c919aa))) (q (q (w 0x27413e84ab0c41 0x37fc401827b10aa 0x17c249846b1682 0x279c270870311fa) (w 0x27602b83950a72 0x2bbc089c6270919 0x2d1c35c8d9307b6 0x152429c809d1bde)) (q (w 0x22c176870306b6 0x154c02d89df0802 0x644a280551346 0x15245cc8057072a) (w 0x1d1a00cc057072a 0x2ddc4e640558486 0x6478d40578486 0x2a04444811880b7))))) (q (q (q (q (w 0xb144df834b06ea 0x27bc1ce88bf13be 0x27ac11d822d0032 0x644f78fb50486) (w 0x27bc32b80211c0a 0x8ec0f4408b8032 0x640e689ee813b 0x50600c81ca8233)) (q (w 0x3ec4f5839f03d1 0x2745cf834b137e 0x50438e89f103ba 0x22c08c8395021a) (w 0x22e00c89ef0cae 0x27bc328824320fd 0x34946c0409d8032 0x904372873f0a2e))) (q (q (w 0x291408388291922 0x3ec28c839481f7 0x23f44ed88c108f6 0x224c56b80f30282) (w 0x27438088891526 0x644f7808b0cf6 0xf5447e41198042 0x3ed20e5c9df0116)) (q (w 0x224c3d981cb073a 0x19ec04e89eb0e02 0x464010801913de 0x27600c89ef0cae) (w 0x46600c865713dd 0xb140f784a513e1 0x1e4c5e381bb0136 0x8ec1a389a3137e)))) (q (q (q (w 0x40ac6868c7d01f6 0x1d3c54988291922 0x1c04449888915ae 0xe54083811901e6) (w 0x27bc01089db1182 0x17b40a0801911fa 0x2acc7ec409b8116 0x268c5ab861710c2)) (q (w 0xdec54b8137045a 0x77a07dc5e502d6 0x17941f480fb01fe 0x4660f489f081f7) (w 0x3ec4df8c1500b6 0x2b5c3a787b30396 0x277c02f88471126 0x27bc010809b09a2))) (q (q (w 0x27400c808b11fa 0x3b3c1818ee48137 0x1ecc58c85b502e6 0x317407986e3069e) (w 0x3b402f88931112 0x23f44ed88c107de 0x644f786510116 0x27604d89eb0486)) (q (w 0x224c4448ad701c5 0x84460850d0e02 0xe52071c01913de 0x90c04e80e3071a) (w 0x23f404d89eb0ca2 0x644f780210116 0x26e1ec82908117 0x9240868b5117a5)))))) (q (q (q (q (q (w 0x27541668290813b 0x318a071ca4714a6 0x2c4f140ed8bd2 0x3c20580aa8017) (w 0x3ee22083fe81e7 0x256c53380a71449 0x2a4c3f040a794e2 0x289438081011112)) (q (w 0x5ae4898a7114ce 0x920b9c3510295 0x22c4a240258006 0x6ee42688768117) (w 0x72e451889f15ae 0x26ea0ddca890375 0xd2c1a489d7118a 0xb441e1833a83bf))) (q (q (w 0x9941c5894d0776 0x85a0f7c5e50a32 0xe4c3f9830d0f3e 0x2b5c3ea844d165e) (w 0x30fc1858831196a 0x41c27a81430672 0x349458982fb042f 0x179427a8107037a)) (q (w 0xb9c52442418de6 0x77c4dd824104bf 0x267406f89f1006e 0x256c474891303de) (w 0x117c52a87290cae 0x179431a8655144a 0x7be31f864914ce 0x90632a81771449)))) (q (q (q (w 0x25341dd83c30635 0x18d428c82650716 0x28943248a670bca 0x256c12087290caa) (w 0x12ca139c63f0cae 0x1d4c27a8bc11a4a 0x2d459980651492 0x2cbc0b4822d003a)) (q (w 0xd245128a671bc2 0x1dfc3e68a931502 0x2d60a186c50fa6 0x244c394810704bd) (w 0x97e139899d0482 0xdb205ac6f50169 0x2952147c50903f6 0x267412f80b50a7a))) (q (q (w 0x9f414f89bb04e6 0x1ca4120891303de 0x299c2f2895b144a 0x192431f86570caa) (w 0xf044eb40b58c6a 0xe4c3628351133a 0x1c041dd8887155a 0x29220f7c6f50a1a)) (q (w 0x244c0a181ef0a56 0xa7c4dd827d016a 0x28940cf8a5502ee 0x77c5cf419f92b6) (w 0x9944ce80df13e2 0x30fa0efc8a9045a 0x1c04443827b05f6 0xeec01b89bb0286))))) (q (q (q (q (w 0x2d448981df1492 0x19b422f8a550de6 0x5dc2f2895b144a 0xde5128a67033e) (w 0x5de1df80a10329 0xd0a0cac3df0449 0x67e112842907be 0x269a0efc5531491)) (q (w 0x7be02f8c65166e 0x405415383170f61 0x17c156822d0c16 0x9062f2843b0cb6) (w 0xcfa12fc3c31299 0x192c511427381be 0x692159cfd314ca 0x9cc0e3827305da))) (q (q (w 0x24941978f30834b 0xb1e81387108577 0x223422e8edf0642 0xd7c1b083eb007e) (w 0xc1ca816104e6 0x6960d28725083a 0xc1ca872f04cd 0xd7c1b083eb083a)) (q (w 0x69613981a502c2 0xfe41fd8e1f0ae9 0xb361b08c8c84cf 0xe82168c4090449) (w 0x152418342df882e 0x1cac532872f0a96 0xf644f542e7883a 0x63c48642fb85ce)))) (q (q (q (w 0x299c29f854b149e 0x227c410872305f6 0x1a4452185910e1a 0x2744382819705da) (w 0x299c17389eb0782 0xd5a181c54905f6 0x299217dc30305f6 0xbee17d83038e3a)) (q (w 0x2992183c2cb1369 0xf64533430b8e52 0xbee17389eb05f6 0x1ca4186c5990e21) (w 0x18942998a4e862f 0x24043818009026e 0x123446c83f11896 0x1c442b9837d04a6))) (q (q (w 0xc34154831714ca 0x43416589b50692 0xbec4cb8e5b1486 0x8d43b6430d850e) (w 0xac41c48267075a 0x41a404180810dc2 0x79402582bf1992 0x1dfc3a58abb121a)) (q (w 0x1f1c3e285470fae 0x39d47f08a4f0f7e 0xd2c0868a0711be 0xc2c025c2fb132e) (w 0x1c4415485790b4e 0x27dc14383c713a2 0x293a11ac307061a 0x155c48681d90a7a))))))))) (q (q (q (q (q (q (q (q (w 0xbec4cb8fd30caa 0xed454088890e02 0x265c28680211fc2 0xf2c52141d985f6) (w 0x8d618689f7046a 0x2752133c1bd18ad 0x3cc12942b188fa 0xb4635582d08617)) (q (w 0xf1c004834b13a1 0x152c5278a43050e 0x312c53285470aa6 0xc3617d89970552) (w 0x274432b8c4b02f1 0x255417d8997078e 0x1b420bcc2a9061a 0x153c50f42d185a2))) (q (q (w 0x287c04489d0861b 0x152421383c71486 0x243417d89971896 0xaa4532832d02f2) (w 0x150c50f408992aa 0x25544868367092a 0xc5e17d89970692 0xbec4cb84330619)) (q (w 0x312c18b8a43050e 0x5e448682fb132e 0x25541548a65065a 0x13d409c430d8112) (w 0x150c63d8a4f13a2 0x20542178a1f04fa 0x1d246518d01193e 0x1f1c3e2877f1576)))) (q (q (q (w 0x281c46f81071052 0x18d419682fb132e 0x13c0d941398e06 0x290c2a78a1f193e) (w 0x22418689b50272 0x19ec20e8a65065a 0x24341548c4b046a 0x255417d899702f2)) (q (w 0xaa46258e3a809f 0x13c32b82fb132e 0x841c6404f92aa 0x13e02783068113) (w 0xa1c025c5890095 0x290c4da89d10552 0x154c2a58005078e 0x99a09cc04f14ca))) (q (q (w 0x11e41834179820e 0x287c52785491486 0xbec4cb84270a7e 0x24340278a6511b2) (w 0x12c18341b38272 0x299414383c713a2 0x3062025c1b30552 0x290c29c8a4f0286)) (q (w 0x79407f8a650096 0x6cc09c890d050e 0x265c1e389d10696 0xa1a025c30705f6) (w 0x12c1e389d103b2 0x13c00289b50273 0x13c2a68a42809f 0x4e609c8306809f))))) (q (q (q (q (w 0x265c0108fd30341 0x290c183851905f6 0x12c027890d0272 0x12e0258729050e) (w 0x37c486854b14c9 0xbec4cb804b13d6 0x1cac02589eb0e5e 0x27aa025c04b13d6)) (q (w 0x1c74533404f85ce 0x12c1ab41398096 0x6ce1968cf08343 0x12c533854b0605) (w 0x14fc52741d98342 0x237c1e289d108c6 0x265c52180df13d6 0x299c181890d05f6))) (q (q (w 0x4e453242358096 0x68411a85490273 0x13a0ecc9b503b2 0x7660ec804f8596) (w 0x293c0bc854b1219 0x152452185910a7e 0x265c0258a6711be 0x26d409c81d905f6)) (q (w 0x62025c1a1009e 0x3bc424d404f8e4a 0x13c78541398096 0x27ba0d0c71d009f) (w 0x152c53841d98032 0x26ea11ac1a103d2 0xbc0c483bd0742 0xd1c07789d504fa)))) (q (q (q (w 0x2b2c1bd8b8502ae 0x8fc56b87b3083e 0x5640c489d484cf 0x214c2d88bdb144a) (w 0x1ee417b807f04ce 0xca411f868d0376 0x29c20acc035051a 0x99e148854b07ca)) (q (w 0x12c133855702b1 0xa36326804a82b3 0x564173c54d0729 0x7640d08235051a) (w 0x5642a5895882b3 0x564395811882b3 0x68478241198342 0x277a11ac1590343))) (q (q (w 0x8439b82fb8aae 0xf944c2804b0d1a 0x12c11f872b0607 0x4640ac823505ce) (w 0xeea08cc1591f5e 0x5660ec850d0e4a 0x7641b281870521 0xf9406f8290830f)) (q (w 0x7640c38235810a 0x27c438e81878232 0x214489430783d2 0x61c3958306861b) (w 0x13c0d58424830f 0x13e08c81d9046a 0x1a340d741ab8e3a 0x61c0d589f107ca)))))) (q (q (q (q (q (w 0x61e025804f0ca2 0x13e0c3872b009d 0x23cc06f81d3127d 0x13e08c804f128a) (w 0x4661218e0302a9 0x19440868e0105f5 0x2614173824303b2 0x21407f811882ab)) (q (w 0x261402d89f102aa 0x2e42e1411983b2 0x1d4c4318063012a 0x160407c9076812b) (w 0x7c04a878d0e6a 0xaf46c185fb1a72 0x1ecc5498b19102e 0x1bc44498889111e))) (q (q (w 0x194437987010e6e 0x279a00fc68d047e 0x23040b0801f0a82 0x71c1e781d913b6) (w 0x1e3427386d0803f 0x2c6440b81671a86 0x222444782850e9e 0x2c1438085811126)) (q (w 0x361c37886290de6 0x4043a284470d1a 0x279a07cc23f0ca2 0x18a44ef80f90a7a) (w 0x276c460801f010a 0x1a341e7823f03b2 0x3e6173801f838e 0x112c25387f70b7d)))) (q (q (q (w 0x12c469c82dd0dc2 0x205466c8d830bf6 0x1ecc58c8c9905e2 0x224c444827b0f7a) (w 0x1bcc0f78701110e 0x276c46089e7128e 0x8fc0ec86510032 0x21429a804b0d1a)) (q (w 0x7c1ca890f01f2 0x16c4f881c7079e 0x66025804f0232 0x1a5c2208b1d1d4d) (w 0x288c0868334803f 0x18a07cc29114a6 0x155c07c41198eae 0x1cac027804b0a96))) (q (q (w 0x3e62a08019072a 0x620aac4370095 0x40840d841678e4a 0x294a0c3c44109ea) (w 0xbdc0c381ab8a82 0x214c42887bd1576 0x61e346823f0c72 0x288a0f7c4e9204d)) (q (w 0xca40c382858aae 0xe5400c804f0756 0x1cac07c854b0096 0x1c840ac40f98032) (w 0x3e4001830d010a 0x1d9207cc019072a 0x153407c415981ee 0xb9e3958018830f))))) (q (q (q (q (w 0x9ce39282730619 0xc1e17681c714e1 0x326417882e10fdd 0xfd45f087b701fa) (w 0x37147448dc70f56 0x1a34194823f03c6 0x12c29a8a53080e 0xf344ea85491416)) (q (w 0xc1c186854914e2 0x61c0b380f904e6 0x66173804f0032 0x74c02480df0405) (w 0x2562024c019128a 0x6600c80491f5e 0x76437986f504a1 0x13e14d82de8093))) (q (q (w 0x3f8207cc3d70295 0x192422c40fd95ae 0x261401081d90096 0x7a402d89f1038e) (w 0xaba0b3c05b13e2 0x277c38882fd06fa 0x385c22885790882 0x59c4d1825109ea)) (q (w 0x192415681e9021a 0x840ec804b0032 0x16c4f881c7130a 0x7a416282a082cf) (w 0x23f4380889315ae 0x12c324839502ce 0x71c4c2802103b2 0x23f20b3c05b13e2)))) (q (q (q (w 0x7a4162854d069a 0x764025864902ce 0x27c40e389850042 0xf944c2416780b6) (w 0x76402583030492 0x2c64011418782ce 0x8e24788891526 0x27c4346818705f6)) (q (w 0x7644ed88c100b6 0xab402481670096 0x7a024c3950032 0x7e2c880d90dba) (w 0x1220c3c20f0e21 0x92c07a40498a9a 0x1cdc3f084990be6 0x110432786971ae6))) (q (q (w 0x31944448b191526 0x37408083e481eb 0x3740e0898481bb 0x222458c80f513e2) (w 0x764460844118ca 0x3d602d89f081bb 0x7bc00641c187ca 0x5a42bc81d70e22)) (q (w 0x14f44f38143160a 0x224c3a780dd13be 0x268c37a870102ce 0x23f408081d90c92) (w 0x13ba06ec04b0092 0x3740e041698492 0x224c56b8169130a 0xe5407a86490e02))))))) (q (q (q (q (q (q (w 0x12447e81670096 0x3760ec89a30dea 0x12c07a83e503a9 0x3e20b4c16703b2) (w 0x6bc4f3890f06a2 0x12447e81670a6a 0x37457f867b1346 0x76402580f50c92)) (q (w 0x6c414f8e7c81bb 0x3207cc35b02ca 0x199c14f84ed039e 0x123420c80b70156) (w 0x7cc07c89df04a6 0x6bc4f3835b009e 0x192434688fd0202 0x5a41ca805b13e2))) (q (q (w 0x640b3804901ba 0x9c2027c1d90096 0xc5416740f980b6 0x2f8c0068f7d018a) (w 0x2dc813829f0976 0x8744c280f90e22 0x104420c89bf0156 0x13c2468253063e)) (q (w 0x12c02d89f10c92 0x23f40b381d90032 0x13e0b480dd0092 0x1dcc191846710c1) (w 0x3f940d7821101aa 0x76402586490cf6 0x13c07a8aff0a6a 0x37402481670032)))) (q (q (q (w 0xab42a580008093 0xc392830c809f 0x1cac37e405b872a 0x12205bc0490a96) (w 0x1c3202dc0b700b6 0x40b414240b79b12 0x152c4dc810d14a6 0x13c0f483ab0522)) (q (w 0x2142a08003010a 0xe54025872b0006 0x13e00c805b0092 0x16c451185570109) (w 0xc20f87c51536 0x42c42b40d58096 0x80480e85f3028a 0x2a4c58c8391179a))) (q (q (w 0x13d43f387e9155a 0x61a06ec4410df6 0x152c02781d700da 0x1241ca8003010a) (w 0x37421140f580b6 0x1a3451182b301ea 0x99c472832f0096 0x27541f983510e16)) (q (w 0x294c06a8291079a 0xab400089b9009e 0xe5400180850a96 0x155c00c805b0092) (w 0x1241ca8003010a 0xc042854100b6 0x13e02d8049072a 0x13e027872b0091))))) (q (q (q (q (w 0x12402785491dcd 0x3562a4811480b7 0xc1c148854d012d 0x153402740978e16) (w 0xa4415d856a81bb 0x374042823501be 0x16c04b8019055a 0xab406a8049009e)) (q (w 0x124395804f0032 0x253c5408ac08033 0x126779824f0f9a 0x62027cf171281) (w 0x1d6c4fa405b811e 0x11244a5873303c2 0x1d2408384710afe 0x2714256831d018e))) (q (q (w 0x2b243e28a9b0d2e 0x379450c40978492 0x1d2409c8097129e 0x2b243e28a9b201e) (w 0x25e02586970492 0x275206ac4271449 0x1d540318207078a 0x2bc00d80870ebe)) (q (w 0x2a7c1d387b905ee 0x9240e58d950376 0x21fa00dc32d0d2e 0x15fc3bc87850126) (w 0xe9c386810f0a1e 0x1ef455d889f1d8a 0x2144426848915ae 0x110431c884910a6)))) (q (q (q (w 0xcb434b82490042 0xc32031c7050696 0x152c48340938a96 0x80c326801a81bb) (w 0x64025809301ba 0x127a00dc29100b6 0x1a5c12480970dc6 0x1f1454d84270096)) (q (w 0x35402582491052 0x6c02d804b1912 0x17c18040938522 0x24c524832d1b2a) (w 0x6c148805b0096 0x11c4213894a8127 0x6c049895b129e 0x6e148805b0096))) (q (q (w 0x275402580631445 0x25642ab8019078a 0x11241194063948e 0x227c52983051626) (w 0x2a2429e8abb1536 0x20a451187c70f8a 0x18c48884cd1912 0x23945388a470d2e)) (q (w 0x92400d89591416 0x65c02d804b0522 0x18e2a4801b8032 0x1fdc456844b00ad) (w 0xbdc25a80870ebe 0x1ee402c805f00a6 0xcb44e281bb1b2a 0x244434b82490c9a)))))) (q (q (q (q (q (w 0x282c4728a710a9a 0x12c148806312b2 0x65c00d850d00b6 0x5143b2401b8032) (w 0x111441a8a3f1262 0x275450c85470212 0x2cc2ad86e10b06 0x34e4256802d08fa)) (q (w 0x313402b8bdb1a06 0x19343448e651eb6 0x2a6c12183490032 0x1efc55680430f8a) (w 0xa441c3804b1582 0x1b3c02c8d9480b7 0x1d9c5db8d4f0e86 0x12b423e858313aa))) (q (q (w 0x1a246268bdb1a06 0x2a6c12180210c9a 0x1efc55680430f8a 0x12c02d83871582) (w 0xac2021c2910032 0x225c2c8810d07ee 0xa4400c8043129e 0x1934344802c8087)) (q (w 0xa440a8802d8486 0x18e165894080b7 0x64025804300b6 0x151c8168a548087) (w 0x244c2ad804b144a 0x1c6202dc01b021a 0x27542a18a5509ea 0x16c644847d144a)))) (q (q (q (w 0x256c00c804b17fe 0x16e00d810d11d2 0x16c049c2cb1375 0x6c00c80431492) (w 0x1b6c66d40438522 0x240c50d8061031e 0x1af4186401f803e 0x1a343268427003e)) (q (w 0x152c29f823f0e06 0x10c176842103a6 0xa4200fc01b0096 0x10e4ac804b005a) (w 0x21342fd84410509 0x2754382870d113e 0x8fc34b81550782 0x6402583ab1222))) (q (q (w 0x14f4511405b8b22 0x2134529825d012f 0x3a84386889f1042 0x1c1452381010b22) (w 0x12c23e89d51e06 0x291c021805b0032 0x6c00f895914e2 0x532021c549003f)) (q (w 0x11d441a8631028a 0x23940258a230cea 0x1534488405b94a6 0x16a059c043003e) (w 0x353c4ea405b8a6a 0x10ac6aa86cf0592 0x160c2c9805b08f6 0x340c02a8d390bae))))) (q (q (q (q (w 0x643268e191eb6 0x844728a0b0a1a 0x1d243df8aad0486 0x3ca416987c51536) (w 0x3c0c4ac804b0692 0x2cc538801f0036 0x2adc61640558086 0x14d4529405b8286)) (q (w 0x113c14840d58286 0x1560218a7100aa 0x17c64f80990571 0x1d8c04c8d5481bb) (w 0x1d9c3d080dd0856 0x2a6c4e68d391a06 0x160c2c987c50e92 0x2dd407f8c4d06f6))) (q (q (w 0x12c3268a0b0522 0x12c04ccced12b2 0x3fc1bd87c51536 0x6418d8b750522) (w 0x2cc02a8f0312b2 0x29c400f850d0036 0x3cc0cf40558086 0x12443bf805a81bb)) (q (w 0x16e02f87ab0f62 0x17c02d832d134d 0x294c0258a231de2 0x405c5f9405b8a6a) (w 0x16a07ac3f10806 0x26202dc9590a32 0xa4409587c51536 0x12c34b89590a1a)))) (q (q (q (w 0x29c402a80b300b6 0x266021801b003e 0xf6c29a814f02b9 0x1a6c0fc8d930852) (w 0xe8c2e782a3054a 0x3e61ad80190812 0x36c36b881908d9 0x17c3fa8aa106b2)) (q (w 0x1abc04181a3033a 0xcb413682f7056e 0x215411787b30f7a 0x214c42685830b26) (w 0x3eac31e87811092 0x4dc38280f90bb2 0x173c1d189d504fa 0x102404c835b0782))) (q (q (w 0x2cc0b0805b1372 0x29c402a823f0d2e 0x10c4ac8a0b11ca 0x64025801b003e) (w 0x267200fc71d0037 0x2922021c31b18ba 0x10c4ad40558a9a 0x6c00c804b003e)) (q (w 0x155c05380548087 0x12c00d86ff0d1a 0x16e17181b480ab 0x1f6c3dc83b103d6) (w 0x1a3411f81bb153e 0x10c02a830c8133 0x7c0494043803e 0x2922021c0190086)))))))) (q (q (q (q (q (w 0x1f2412281050a6a 0x29545568a931632 0x1c040a588871112 0x3cc4eb80ad06a2) (w 0x194450783f10806 0x644dd82530dea 0x6c00f895b0096 0x6e00c82cb0086)) (q (w 0xecc386819b011d 0x2a043ec889b1572 0x3ec511401f8e0a 0x152c5238a0b11ca) (w 0x23a021c5570a9a 0x286c14884410146 0x152421382ed147e 0x26ba02aca531362))) (q (q (w 0x7c75087cd17e6 0x1a24148808f1342 0x1c141f8854905da 0x26a200fc40313aa) (w 0x1840e1890b040e 0x235460140618e0a 0x26bc11080f50492 0xfc42a4842700c2)) (q (w 0x240a030c40313aa 0xa442a58907040e 0x24e213808f032e 0x241c481902d11f1) (w 0x29e0218e4b1212 0x164448186371d4d 0x884176854b11b2 0x152404980a70522)))) (q (q (q (w 0x2754382853f084e 0x11c450d40938806 0x65c0308291147e 0x14fc2138549011e) (w 0x7c02a40a78126 0x36200fc0930a7e 0x28fc50d88d90c76 0x24c053801f00c2)) (q (w 0x1c1429f84270a92 0xb2c129840313aa 0x65c1038290803f 0x6420189d5011e) (w 0xc6a02ac04b1446 0x164414880b70d2e 0x13d422080550086 0x1504529854d148e))) (q (q (w 0x7c48885571446 0x2754382801b0096 0x207a021c0190806 0xec456983a70612) (w 0x1f5c55d889f071e 0x1f1c544813f0f9a 0x33d453b8dbd0f7e 0x291c26684411a1a)) (q (w 0xd4438288e51416 0x288c29a802102c2 0x2f202ac0ad0a7a 0x18610d83090d06) (w 0x1560cb80550521 0xec458883a700c1 0x2ab43eb889f071e 0x3543df8a89148e))))) (q (q (q (q (w 0x6dc010904105a6 0xd443828a0b0522 0x111c28d406193aa 0x1f5c1d882e3036a) (w 0x7fc38688211132 0xd4438281010b22 0x14d452340938d2e 0x154030831b0126)) (q (w 0x7c08a88e51416 0x15605689d5055a 0xa4477988d50ac5 0x16a049c08f032e) (w 0x1f640ff83b10b26 0x16e38287cd0f9e 0xb74229818103e1 0x2fca053c3b10766))) (q (q (w 0x24c030831b00b6 0xd44021805514a6 0x100c07989d5015a 0x4544728a0b07e2) (w 0xab40258019003e 0x1a6a00fc2530036 0x1c7400f40438532 0x1563f18982803f)) (q (w 0x152c14884631225 0x23a41e289d5032e 0x14fc52a85491492 0x152c21a405b94e2) (w 0x292415689bb00b6 0x14fc2138a250a92 0x267202dc2cb14e2 0x26ec0cb83e713a6)))) (q (q (q (w 0x2922030c05b0c92 0x155c2a68a252072 0x26ec52a8999061a 0x15041a689128127) (w 0x26ec37a899d0126 0x16c324840307e2 0x6400d801f00c2 0x131c04840938096)) (q (w 0x82c0ba800d0062 0xb3c31382d88063 0x28e42b282f5045a 0x23a43468d27091a) (w 0xc42758a55141e 0x155c2a68a251492 0x29540a5830d00de 0x275c1a883f10dea))) (q (q (w 0x1ad432489bb0806 0xc6c030805b001e 0x8dc70040b381e6 0x23a40258a2502d6) (w 0x292408086ff141e 0x2924189853d1226 0x2a4c1c8813b0a6a 0x1c044438889155a)) (q (w 0xc6c05985411226 0xd4432480610126 0x1bd41f8840313ae 0x6c00f805b1376) (w 0xb2c129804b0032 0x1b8032 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136351723749416),(1,5704785945),(2,106115154387097),(4,29319661241958691688972317),(5,119860459208856),(6,120960239009888),(7,12953575583),(9,14631403667),(10,14631403683),(11,109964048670792),(12,15302393952),(13,16913301600),(16,974901),(17,2454463748535847225786475575746566),(18,14227611673),(19,8449509606301105332326),(20,257522057164194992526507319301),(21,8449433037409784758374),(22,4612140928722553610269),(23,8117288053044910587932),(24,35561068106339997257520781840701825053),(25,1017934476763349170),(26,88520954478620),(27,76166901973243554691612712),(28,76473007658783336141684791),(29,1031440325292630162),(31,959366237305086017),(32,2804112281281264459785),(33,614082641463925650192623140966),(35,13208400238713586335751),(36,524937355268059201128028872729),(37,1867876),(38,4464440857750923485225),(39,495231028037505494648741077017),(42,837768493515882525),(43,32644834507263268620746793),(49,106114146811944),(50,9740205152083120300036),(52,623980117481228580915017154605),(53,106111194054700),(54,1139547059998621792),(56,905319193217540233),(59,70125076996477583451422852),(60,6752323574879898247233),(61,1121521664963969127),(62,900812294652559497),(66,139098422247448),(68,4464580486931759267865),(69,864783494277496885),(70,1031434278112927846),(71,12952371228),(72,918811848412078109),(74,533623898010600328759268636039325555957764),(75,1117010913141719112),(76,1159776235367217083213023656203668380343992326),(77,139101173907508),(78,250093207523047754730945486877),(79,106115019767866),(81,37782068115724707121307673),(82,589386340951789948401060592039356545531908),(83,3501383070913279852936419547511231571638222854),(84,138554371514413),(85,11678236816),(88,4612068869479248314397),(90,138546787590249),(91,37783433354950489835978820),(93,2693463350283608498201),(95,462801633251024664778421683349437343121412),(96,1031441424938508390),(97,14027391117),(99,107598382910851808959569965),(101,968384432145981542),(102,1031439775671165030),(106,74961259669567144634556439),(107,3173083200348500451344),(110,7121199905159879901229),(111,4362510361),(112,9150544425697932386424),(113,614082944839155254758453551133),(114,4340906128920235752770040612667437),(116,9298280477632254681113),(118,115459929432166),(120,35666521727384797571129363),(121,12953575568),(122,93698872323599718291005465),(126,1950105371587026973),(129,125908175724707),(136,84122639949852),(137,15637733478),(138,136347495350312),(139,84120693293128),(140,14942186972073120833540),(142,84122639835164),(143,95668316930076),(144,106113677393948),(145,71939535839743624256208992),(148,139100503080984),(149,93093929478680465532755993),(150,117110136283164),(152,8560320691627378516131),(153,11364032074464669016093),(154,292183471311629576360560050198),(158,262474119626695481120495026180),(160,12885696576),(163,2776651047972285476836562124958256435476996102),(164,1139531116207931488),(169,257522057164303096512703414317),(171,1333121018059104294),(172,1022563257384606274704002695187),(173,819742003801809042),(175,963870386419851410),(177,69219083711635200219750455),(182,12550840348),(183,614075690214177775978434986086),(185,36573843357957120523165721),(186,7674714822310257369228),(187,539799288004741512511148400669),(188,27808503967441504933453830),(189,138548666638360),(193,257522056684579651009514864660),(194,544964695325777961),(196,16980074524),(198,8707894651365021622436),(200,120406926319644),(201,837756402512576541),(202,12752117862),(203,12953493532),(204,864793395116482589),(208,16913006713),(210,12013019161),(211,3166850113202586542088909032765238270226497542),(213,1116976828281258070),(214,1017931175745011863),(217,11400556236655512813576),(220,1139541013222342803),(221,15532644956004581548068),(222,103064136238452171058913286),(225,309514027251132128707582812185),(228,1396168114978594847),(230,14295441529),(233,12148080680),(238,139103052759068),(239,1135044005563695188),(240,89464347776934416151158801),(243,76170776163349484110921773),(244,16978903068),(245,11068393250537116868637),(246,124826203092707527279206455),(249,1139532214645293120),(250,9150616501980647727145),(251,1062975420436734133),(252,106114550341728),(253,1031448572972048517),(254,68311061118291729234288742),(259,3726625148993790189613),(260,106113677860960),(261,106113677795424),(262,139104060285024),(264,959367338091946117),(265,1139547061006016632),(266,100067638714487),(267,10779712049447937930554945267993136060447064473625),(268,1031434827734229094),(270,4464580472638108049433),(271,8377516670289532498559053301358627),(272,14227767348),(274,1949886),(275,100067035111527),(276,1531274456680013892),(286,20771378144848376240322483789303586836),(288,38053147464695183195453991360865312793),(291,121510329843740),(295,3210116308882340356121),(297,190),(298,13577880113467385249840),(300,125905155678252),(303,76170886956408315099004973),(304,125905424130092),(305,8707894651363880116268),(308,824258248752439443),(309,125906229436460),(310,1891570674280390701),(314,14456693229382109350876470473903882244),(315,1532087),(316,8412526036265064235053),(317,3383639),(321,124825391345892443556487218),(323,16980123676),(324,6004217218868554824317546430570504),(325,11437247068318063779875),(326,15301681193),(327,69219342069648768820912290),(328,12080578612),(329,8117486214727385350240),(330,10847144912193109418018),(331,11363649242107526488089),(332,92919941062758),(334,96218610196582),(335,100616656707686),(337,100616522457190),(339,70126036357782601903415398),(340,16980123692),(341,963886881375977558),(344,12952993850),(345,136354744303721),(351,10478187529762070798348),(352,3800484175185682210836),(355,1139536064815923245),(356,12953542700),(357,1581239),(358,1135006623913246844),(360,111228296671976448376569904),(361,1387138925356883993),(362,29319661106850701928275993),(363,954873085051469896),(370,3209981195944173182996),(372,95668988559405),(373,102266259726381),(374,16711589932),(380,954868685393428505),(383,8707655929794820931628),(389,1581200),(390,83571205996568),(391,14631403719),(392,102266461052973),(396,114912656949345),(397,12953493548),(402,460568707380538465690193412141),(403,37782732347140044107456557),(405,462801633251041998659313081271926728556550),(408,837770139561992221),(411,9150616484392421597304),(413,106114751733804),(414,495232237480189773346574352429),(415,12080128052),(416,105564995911725),(418,25692736069540179337207812),(425,8449626707039047622765),(426,463926290647719977),(436,120409074065540),(438,116009349562500),(440,1825605051164074658084740332044292),(446,103),(448,693321381008979744645200453654),(458,14228652116),(459,1139547059394904129),(460,954862078995406869),(461,1531274456545337363),(462,139104127590444),(463,66527231909933),(466,8154442781860312129565),(468,1135012671696248861),(469,12147687468),(471,130307497500716),(481,138554371571757),(484,574473093641755074403868114989),(488,1139536611148349484),(489,8781695138456392818790),(490,89467594529998776272494617),(491,63),(494,138554371711021),(495,16040452198),(496,9335083936124767092780),(497,8707894634869057962028),(498,16980025372),(502,1017933926604660917),(507,4612172457768638652436),(509,14610105065593773359110),(513,12953575611),(514,11400583292892121530416),(515,1117009813630091336),(516,12953575607),(518,121510732496924),(519,842273747377504358),(520,12819325111),(521,120407396073604),(522,1535757713060167700),(523,12819292335),(528,14228562004),(531,16711753824),(533,32039855012065095822385156),(534,614087477167208611758992294008),(537,29319144589005041095122969),(540,97867407704196),(550,11953940561512800755716),(552,36574359943365023983239188),(555,14499483130901624365060),(556,36574359943365022171176989),(562,954875284611965060),(567,179227241021511),(569,118210990497894),(570,14362935495),(571,70126147164364877029851300),(574,1581243),(578,11363433064927097757721),(582,238),(583,206716307161161),(585,16711983206),(587,51509978324425546684970293619306135556),(590,1062975420436488325),(593,108314177724548),(594,1878069769794920477),(596,121509792972828),(600,881503981245039526144649830436),(603,1031424932129742981),(604,1396163716932059161),(606,60755016410204726159802464),(609,125908175700070),(614,9150539907251877355541),(615,299617156656046260526568996889),(616,1062975420436652134),(617,1139536613565079654),(618,114912656949392),(629,114912723607648),(630,114912455172192),(652,14295834720),(657,1031424932129874068),(666,14430150752),(670,14430052448),(671,16711868512),(672,14429659232),(676,16711852128),(677,16711360608),(678,14295441504),(683,13490135136),(689,1387164214527172653),(696,124834135071054884078067732),(714,765104375006768962043948638231),(715,121510733455456),(716,139103053766752),(719,13208400240362920927302),(721,121510330736736),(725,14832771168),(729,463926290916220973),(730,89464348029142593159110664),(732,9298154428528259072029),(736,1576312102422495262),(743,104465887043750),(746,16711753830),(754,15369789542),(785,128108339716198),(786,131407277514854),(787,131407277252710),(789,105565331071030),(792,1044959371652808806),(793,1071980969417031782),(803,21762362033678585266511876),(815,128108474212454),(816,128108473950310),(818,136904835407974),(823,163424709612943488351884935172),(858,106114751733918),(862,76171514163677233965932569),(909,139102919499930),(915,959382731590189211),(922,14499438098204019703812),(926,126033652970105136648265733),(932,3481897),(933,3514653),(948,257522661737771761182796259363),(950,128451984121095870547787811),(957,12544200348022356516869),(959,3514649),(961,3219739),(967,3547421),(985,3547433),(989,3481901),(990,3547437),(992,2531609),(996,51509978324425546537373823031492870148),(1000,1031442525658071142),(1003,3383611),(1016,3219781),(1029,3514697),(1034,10920940890739064381445),(1035,3481969),(1040,3449173),(1042,584377824689863788102519529492),(1047,124258908299445),(1049,108312969625746),(1050,262473817026188621641226010630),(1051,13577880057941779415088),(1057,3514721),(1062,3449189),(1066,3383655),(1068,3449191),(1069,180759195041015678651917811721),(1072,864780198695960640),(1076,262470491963644302907209203716),(1081,1116981777828708472),(1085,1134996176338190460),(1086,30829600855720030204313616),(1094,990909029164671124),(1098,527417468764034219185229938824),(1108,1031441426146426982),(1112,1062975417483550822),(1113,115460667629670),(1119,1062975419631042662),(1121,1062975419899781222),(1123,743160465949368370),(1125,70126036357782601903390822),(1132,16711491686),(1133,31133566511758590756913225),(1134,69218936178212807294337126),(1136,1062977070777794662),(1143,8449369985366539518054),(1176,2150123604822501335320604474130436),(1178,7084410014100092207265),(1193,8080435104440829116518),(1210,117112149655684),(1220,95668317397088),(1232,102266795630643),(1248,1031433177661751398),(1250,37782916828106975730901037),(1258,12483231802),(1265,119860459208768),(1279,8560320680630114459781),(1290,136354073247864),(1296,1062975417483559014),(1308,138553096503420),(1325,3578907060873059311624),(1340,103367511400512091415044121),(1343,267425577441638605167442239513),(1345,3088693),(1347,10330424396301230874644),(1348,3449141),(1351,864796144299327633),(1352,8560320671284265689221),(1353,3416405),(1355,169328482099220),(1357,3481957),(1359,4538385488073688784932),(1360,14647012050793696116740),(1366,3383607),(1369,124259512311955),(1373,3514709),(1382,968389382095683686),(1386,3394583760614552150045),(1387,3547445),(1389,990912328639176863),(1390,1071982616738316390),(1391,124259109585043),(1394,8449401512213265662054),(1402,1121524407165583400),(1407,139104060350560),(1409,110511187230804),(1417,1531271707766587412),(1428,1396149973036736550),(1439,1139538264443166822),(1443,963870936511217766),(1451,100616253915238),(1452,1044931881915932808),(1459,1031432078150107238),(1460,16711753897),(1461,1031433178601300070),(1477,1387141124380270633),(1479,124259244089522),(1480,8560320698775009304709),(1482,1139531116543770772),(1487,544992733073653796),(1499,11437512782895236112425),(1500,104465886945443),(1504,12544168821175362166809),(1514,102762421346442267177951261),(1515,13134568224771998818340),(1516,13134568225872584286281),(1518,2109586016971110472057951929704456),(1523,1031448573240443021),(1533,1878051627853062164),(1534,15384998935372285378580),(1537,169328482099236),(1538,1531291499445788692),(1541,109413689352324),(1546,1387141124380139545),(1548,1955580069388444942356),(1550,10920927384338698674184),(1551,3136185210800812793864),(1553,3394583760614417907732),(1558,10330568524683177787400),(1561,1387141124380196884),(1572,1387138925357015081),(1579,1531274456680013844),(1581,257507548283359593711190442004),(1594,53501203269633363779174548),(1602,138548666441752),(1611,9335119980317432512564),(1612,90673421170501635002310673),(1615,10920801280799883427865),(1618,25691703047370651400871958),(1636,12544222866021097381913),(1642,7896030720147173081237),(1647,136352327729249),(1648,138555109081185),(1658,3136225745947647483926),(1659,3726656680787848871941),(1662,9150616477794412150904),(1664,1531277205727518740),(1669,9924807708507631837218),(1670,1387155418434150425),(1673,267425577257171164430682325012),(1677,1860053724232704050),(1682,1531270608053706772),(1692,13134568226422339739683),(1703,11437512782895235981337),(1710,89464347821974261319671843),(1729,13134563722822712401961),(1733,124259512262803),(1735,1116992225403764856),(1736,30528956027997586175721480),(1737,100617461989524),(1750,76473118411316372855619747),(1760,990912328639078547),(1776,292170473846215003929512673288),(1778,10920801279150615986201),(1783,1049464070926041191),(1789,1139547058119573532),(1815,7121204404911619604625),(1818,981896881436541108),(1825,9335169524312118607992),(1837,139104060399829),(1850,3579060210200035606557),(1883,1603338098971156525),(1885,869293691444699188),(1886,9150400301163202388088),(1893,12544222867120810532893),(1903,8449599694786998206597),(1904,7084364964907732607040),(1905,138550679707702),(1909,29319144589002841736323097),(1918,138555109671036),(1922,138551351017593),(1923,138550545686580),(1925,136352327770232),(1955,12101528036447238037572),(1961,74959525675627517491986504),(1965,13134568224772870971428),(1966,564565343267803087557919940633),(1969,1932057985513848840),(1970,138549740183592),(1974,963854440950579284),(1976,1139547059999383672),(1979,1139547053220069404),(1987,900812292571865128),(2012,9150544416351278243960),(2019,138552692973652),(2028,125908712857797),(2032,1387155418165714973),(2036,9150616484391481917560),(2039,50583239565331),(2045,1391662868097171476),(2047,99516809420947),(2071,9297974253752878801020),(2080,2287643992258494275606),(2100,85837312243812533516058644),(2106,14631403698),(2112,4464598511778850578477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x12a00fc243173d 0x7c110405b8c92 0xcc4148401f929e 0xa4405d8a2280c3) (w 0x5e4523409392b2 0x239452982911372 0x26040b989928167 0x260a05ec39f0177)) (q (w 0x1a3432490810176 0x26e41278a468177 0x2ee05d8a530522 0xa4414689a10131) (w 0x1544ac8a0b11ca 0x13c4d740d98096 0x2142138f5d0092 0x12c2a4853f0a96))) (q (q (w 0x6420483f10036 0xaa41ec829101b2 0xfc400d83c7050e 0x6407980ad0812) (w 0x3aec011898a8093 0x7c5cf8987116a 0x21410a823f0aae 0x154154832506a2)) (q (w 0x7e1e383d9050e 0xaa400f839f127d 0x7e042854d07b2 0x261c4c08815092d) (w 0x2b5c3d98c15127e 0x1c044438893155a 0x12402d8215003e 0xfc420480f3015a)))) (q (q (q (w 0xf6414380550552 0x12c00d8019078e 0x16ac018401f84a6 0xc427582c68093) (w 0x21414382a90092 0x6c00f80f3001e 0x6c04285410032 0x81c04b403184a6)) (q (w 0xb0446c80bb148e 0xf1c02a82a90522 0xfc41ec82870732 0x8c29e898a8093) (w 0xe7c4c388b50442 0x12437f82150176 0xf1c14383d907e2 0x12c12982a90d1a))) (q (q (w 0x6c00f82cb0062 0x354820401f8032 0x2f2011c2911372 0xaa41f8802300b6) (w 0x12c1e3828700aa 0xb2c29a83d90a92 0x6400d801f0062 0x1c4068401984a6)) (q (w 0x1c9c017401b8156 0x50400c401f8a4e 0x21ca011c0190e5e 0x2b32018c11d0222) (w 0x223483a40498a0e 0x2e42e8404f972a 0x1d4c41c80650b82 0x19609a886880b7))))) (q (q (q (q (w 0x1ca4143855b19c1 0xde40868b0280e3 0x3adc1a4885315ae 0x156c4dc80710492) (w 0x26c6704071800a 0x64011855b00e2 0xf6401140718096 0x643948070812f)) (q (w 0x26e2ad89b880e3 0x256205cc553135d 0xb2c04d40bb8ab6 0x12c39480bb06aa) (w 0x1c603880230032 0x26e143832714e1 0x8a05ec07b12b1 0x151c52a40d1850e))) (q (q (w 0x28945388a0f028e 0x2154023868d0e46 0x842ec8eb71092 0x26c51140d98c6e) (w 0x26c2a98fc68137 0x3d940028ee301b2 0x1c4011801901a2 0x1da441a409b8096)) (q (w 0x3662358f470506 0x176400c853b14a6 0x1c4511804b0c6e 0x176442a8047148e) (w 0x3db206dc04b0c6e 0x154c50c854701b2 0x11c038801901b6 0x12c31b85d910aa)))) (q (q (q (w 0x11c05c8114808f 0xb04136810d01ee 0x141e380551342 0x214440588490042) (w 0x26c0258eb7109a 0x1c405e80230522 0x29c45ea81de808f 0x26c3918047144a)) (q (w 0x12c75b88511576 0x11e14880710032 0x21344dc886f05a1 0x3adc196835509c2) (w 0x6403d8a230d1a 0xab414880710046 0x11e02580470c7a 0x6203dc7231449))) (q (q (w 0x11e023809b8e52 0x236a05cc02307b2 0x151c2108a550b12 0x1c8c2708a710aa6) (w 0x11c05c807b032e 0x12c00c802300e2 0x1ca467040478136 0x11f42d989d480e3)) (q (w 0x26c02580230522 0x4041cd80be80f7 0xf6403d40b98b12 0x1c8c35e40bd8046) (w 0x9b442c859e817f 0xa40a9806481b3 0x11ac3b480d901e2 0x23a45128a550286)))))) (q (q (q (q (q (w 0xd4437c86370bb2 0x2fc21085390e46 0x1c8c507402996d2 0xb0c08d8d9280cb) (w 0x8445dc85cf10f6 0x26ec35e8a490812 0x1c0c03280290e46 0x74c0cb8c8519c2)) (q (w 0x65c03d4029813e 0x153c21040658046 0x29c43818def0d7a 0xab403287231226) (w 0x11c03d80bd0052 0x1ca402580190046 0x2408b40298032 0x12c1248019013a))) (q (q (w 0x2ab40538b28808f 0x2a7c0dd87bf0fb6 0x1961a5824906e6 0x1e00381251129) (w 0x88c44a851f1165 0x1c01482790022 0x3ee40d68e2e8023 0x4416782990c46)) (q (w 0x81403780070792 0x8c00780f30d6a 0x291c129853b0052 0xd2c01488d9008e) (w 0x253a003c3870522 0x2ec2a9894b013a 0x1c4dc401192b2 0xd2c008800511b2)))) (q (q (q (w 0xa414880190096 0x2752003c02301a2 0x8c0038011878e 0x1cd4145818a800f) (w 0x20402d86470f06 0x3fbc67b8a871a02 0x27415f9069183e 0xd2407f81e50b12)) (q (w 0x1efc556824905aa 0x210c55d874b0efe 0xaca023c2970f8e 0x3cc05680650a6e) (w 0x1a34014802307e2 0xb5452982530096 0x282c4728047148e 0x92400389110032))) (q (q (w 0xa4408a80d10096 0x18a008c0230022 0x253c29c895105aa 0x23cc3818af514fe) (w 0x1c068801111b2 0xa401180190d1a 0x1e02582910492 0x29c4008c7230031)) (q (w 0xa446c8007008f 0x1e00380191eca 0x360c05784570129 0x1d2454d82f70b6a) (w 0x21bc3dc84470892 0x81c0dd80570f8a 0xcb434682490ac6 0x20543e440578c9a))))) (q (q (q (q (w 0x11e068804680b7 0xd2c0b080571491 0x154c23e89d50e46 0xa40118019008e) (w 0x344003804b0522 0x21c6a78d0a808f 0x20540f082dd0082 0xbc4258828902ae)) (q (w 0x1d2454d821f05ee 0x1efc3e287b9155a 0x8448985630376 0xcb434682ad0492) (w 0x34402387230c9a 0x640148291000e 0x10601182b10096 0x1ee464c83d70131))) (q (q (w 0x92432683490376 0xf1c01140478d1a 0x1e94270811880af 0x307435582950da2) (w 0xfc43a4822502ae 0xb7404c80470f8a 0x154099834b05c2 0xbdc178808300ae)) (q (w 0x6ec43787b91932 0xa4402082490032 0xcb434688e51416 0x1c02580290c9a) (w 0x15f40d3406382c2 0x15c66480550856 0x3d6c0638d830dc2 0x2a6c0f588151a72)))) (q (q (q (w 0x1e2c3dc8abb0e92 0x4ac0dd87c70f8a 0x24440f2843301fe 0x64346864d00c6) (w 0x104003804b0492 0x18e4728a0b0522 0x12c34b864d1389 0x18c53880190b16)) (q (w 0x18e02080070522 0x7143d081590e69 0x264498887d052a 0x3d6c02286e1008e) (w 0x346c3a48a9b02ae 0xb8c16e87bf0f8a 0x154099834b05c2 0xbdc178808300ae))) (q (q (w 0x2a7c3dc81eb1932 0x1a34196864d0376 0x12c12480210052 0x1161488041000e) (w 0x16240868d131449 0x156c3468fc7005a 0x12c12480190aa6 0x34e46c180b8805b)) (q (w 0x153c55d8a9b1492 0x20c51287c70f8a 0x7ac17b8433052e 0x1ee44748a0f1226) (w 0x1a3412481bb0e46 0x114016864d065a 0xa44003804100c6 0x1e04d80190096))))))) (q (q (q (q (q (q (w 0x2364538402d812e 0xa401681d30e46 0x10604d80070032 0x156c022c3d914e1) (w 0x8a2023c0070046 0x162422088511576 0x154c52a842117ae 0xf645388a250a8e)) (q (w 0x8c00c8047032e 0x12c3468041047e 0x65c0034047800e 0x175402240558046) (w 0x15e01180070052 0x18e53880e91225 0x11c0038421005a 0x189c112406580aa))) (q (q (w 0x2f744dd84090b9e 0x17c0f2853914aa 0x29c451289130e06 0x15402b8065005a) (w 0xa40118019008e 0x12c326823f000e 0x5f2003c041065a 0x1c8c003402982be)) (q (w 0x1e00c87290032 0xaa2016c023011e 0x6a2020c023000e 0x19f417f893100fe) (w 0x89c5ec867b0d16 0x2a6c16c82cf0cca 0x8b412682390f1e 0x60c413882300a2)))) (q (q (q (w 0x28943258bd51b22 0x23a419d80050ab6 0xd2c2c4810d141e 0x2f542ad8a24800b) (w 0x90c61987c71576 0xb244ea800512b6 0x2674394810d14e2 0x26c0318a48800b)) (q (w 0xb40208a49000a 0x1c01180190096 0x30642ca8374800b 0x26ec204806b0696) (w 0x153c52a8a2505ca 0x79407f88d90a72 0x154c489808f12b6 0x3bac512404794e2))) (q (q (w 0x11c121802d0a9e 0x6453885531226 0x1044ce80070046 0x1604d804b000a) (w 0x64176872914e1 0x440038005012e 0x1e07a8a52800b 0x23a008c4f5016d)) (q (w 0xfc430401985a6 0xb60a282748047 0x97a01fc5ed0009 0x1da020c61508b6) (w 0x363c45483850086 0x25643308b9104ca 0x5842f2871d0522 0xd745c74043800a))))) (q (q (q (q (w 0x149a023c0050bca 0xcdc56f404b8b46 0xf7c17540559fd2 0x9f4091822b00af) (w 0x3b7c1ee849c80c7 0xc6c1c280051b1e 0x15600285e500aa 0x9f409180570859)) (q (w 0x3bc097811b1bc2 0x17c52986fb00aa 0x35428c8a230a6a 0xf044ea83510e46) (w 0x1c7414889b90636 0x3c2a021c0050086 0x2672021c0430e3a 0xb3423b40558636))) (q (q (w 0x17943308b9104ca 0x17940204057800a 0x140c0194041800a 0x18c6f040338b2e) (w 0x21ec29a8a550286 0xe14077812f0236 0x1464512805f0dea 0x275c1a8805712b6)) (q (w 0x144dd85e508fa 0x185c1ee888c80c7 0x18c1668461025e 0x28e2031c0050bca) (w 0x25d4019811b0096 0x96c12082cd10f6 0x1464512806304de 0x15c4ad832d0e52)))) (q (q (q (w 0x144ce85e500aa 0x10e0218a711dfa 0x12e00285e50319 0x153202ac71d1221) (w 0x15602180550e46 0x15453881cd1225 0x15616580438086 0x15e02a833f1309)) (q (w 0x12031c4550009 0x185c002406584ca 0x1be308800480d7 0x1203bc60f0009) (w 0x116c002407b88c2 0x21e34e800480ff 0x113204ac3af0009 0x96c0024097807e))) (q (q (w 0x26e13780048133 0x1204ec2570009 0x1854002409f8c0e 0x2de5c88004815f) (w 0x1205ccc970009 0x23bc00240bb9b5a 0x2fe7218004817b 0x12063cbe70009)) (q (w 0xfc7a940d195ca 0x36e7ec800481b3 0x12074cfe90009 0x148c00240f193fe) (w 0xee01d800481eb 0x1207bc8c30009 0x1f4400240f996ce 0x41646e800481f7)))))) (q (q (q (q (q (w 0x12084c8a90009 0x2704002410b8cbe 0x44645f8004821f 0x1208acb3f0009) (w 0x238400241199162 0x48e2f28004823b 0x12092ca210009 0x2b74002412b96d6)) (q (w 0x4d633080048267 0x1209cc4930009 0x12dc002413b89a6 0x5065488004827f) (w 0x120a3c1fb0009 0x2094002402b8056 0xe601c80048297 0x120a6c1f70009))) (q (q (w 0x130c002414f89a2 0x54e0f3800482a3 0x120aaccfd0009 0x86400241578372) (w 0x236046800482b3 0x120aec3530009 0xf8c002415f84b2 0x5961e8800482c3)) (q (w 0x120b3c26b0009 0xf840024169873a 0x5ce130800482d7 0x4f2081c1030009) (w 0x304002413d807e 0x58e0b180048183 0x12098c1310009 0x7d40024027804e)))) (q (q (q (w 0x60e76f800482f3 0x120c3c2630009 0xfc10b418b84be 0x3360668004831b) (w 0x1201bc03f006d 0x25d40664005851e 0x42c0988159007f 0x8e08d80228263)) (q (w 0x36c005809500d5 0x48c0b387290066 0x28400f409586b6 0x1ec01e807d018a) (w 0x7c0638152803f 0x4b4123813101ea 0x25d401d807b0246 0x7e0b680cd0a0a))) (q (q (w 0xf4174817700f9 0x2c07284c9081e 0x14140a6897500f6 0xea40238411105e) (w 0xd6c019813101ea 0x8a00fc01f0246 0x26c01f4023825e 0x8c04a871f003e)) (q (w 0x14d45a3401f9e16 0x7e00f8f0b0e3e 0x4fc6c98099007d 0x15477e801f024e) (w 0xf0a00fc04300ae 0x4e400f402380fe 0xbe0c8802e803f 0x2ba01ec23b1bc9))))) (q (q (q (q (w 0x195c7c3403f81b6 0x49401180ae8087 0x27ba011c1350246 0x64a023c91101be) (w 0x15dc007805581d6 0xcc2cb836904a6 0x4d405b803f0a06 0x17c7b1403f8246)) (q (w 0xb4c07f89590f8e 0x11c06a808f007e 0xfe48881091446 0x312411d805f0365) (w 0x8c02089590c6a 0x1c744888a23007e 0xfe0848723003e 0xfc020c71d1371))) (q (q (w 0x294c3e08c2c807f 0x17c29a80ff05a6 0x288c0238959011e 0x1464020871d1222) (w 0xfc391801f02e6 0x43c28c84748083 0xcb464f840680af 0xe4c13e805712b2)) (q (w 0x1f1429a8aad0e92 0x300c1a480d50f7e 0x8438e89b91222 0x1c8c020801f045a) (w 0x268a01fc70b007e 0x2b5c00c40398072 0x1bd405a87011126 0x244c4dd80df13e2)))) (q (q (q (w 0x231c0114019807e 0x224c3d9803d12b6 0x289400c80b50e02 0x1bd41a487290a32) (w 0xfc48989bb003e 0x4e72d80128033 0x3ac4c28193050d 0x1c6c0d283b903a2)) (q (w 0x2bfc05c803304a6 0xf6439580388047 0x15201ec1230046 0x106129871b03a2) (w 0xf1c1438e350066 0xf41b780df0072 0x1ca40428aff010e 0x2bfa00cc1230032))) (q (q (w 0x544281872f017e 0xa4402289ef034a 0xfc00c8a711222 0x2e5407081508067) (w 0x53c08480bf0a06 0x2fc08c403980c6 0x4d405b850312ea 0x4c0aa403d8246)) (q (w 0x4e09a8115024a 0x54405f83690081 0x4d405b803d0026 0xaa401c82870126) (w 0x2444019836f008e 0xfc091801914e2 0x660a680cc8027 0x4a019c2cb0025)))))))) (q (q (q (q (q (q (q (w 0x37c019808b0182 0x3040454033803e 0xce019817a8073 0xcc00982cb008d) (w 0x21c83a401f803e 0x2bfc1ad83ed0067 0x62011c1230046 0x1ca414883ed017e)) (q (w 0x7c09481230046 0xb2c01c40198026 0x7c094801901be 0x232a009c1390026) (w 0x73400940198246 0x4a011cce1003f 0x22a011c0230a9a 0xa7409940398e56))) (q (q (w 0xfe1548022807b 0xfc2a6872919bd 0x5d4185403f8026 0xa1c08a80910632) (w 0x48c2a88135016e 0x106011803f0026 0x62022c5510025 0x66091863101da)) (q (w 0x54408181830825 0x48c281859d1b16 0x12a02ac013024e 0x13c282803b010e) (w 0x15406d81270a4e 0x10466f404b8026 0x205c41b4041803e 0xdec07687c50c66)))) (q (q (q (w 0x27c5ca80ef1f72 0x7c00981230cf6 0xcb472d85030046 0x256400c81790476) (w 0x140c29d84750082 0xa44270803f0026 0x7c0228a230046 0xfc05f8212807f)) (q (w 0x12a01fc01f0046 0x8e00f80231ee2 0x4c011803f0a99 0x8c1658cde8047) (w 0x154c009854d003e 0xa9c08840138026 0x7e091810b08e6 0x4d40a0895301a1))) (q (q (w 0xfe03281248047 0xf2020c36b02a1 0xab401b403d87be 0x11605480ae806f) (w 0x12e085812300de 0x41400f80990089 0x21ca022c10b0246 0x51c06580050082)) (q (w 0x141c0a840058246 0x10ec7fd83788083 0x4d4092811d045a 0x1560c48070809f) (w 0x1452984f515a9 0x1542c482911372 0x160098729148e 0x294c11684151d95))))) (q (q (q (q (w 0x154086801f0222 0x26e40028013148e 0x3b200fc7290522 0x294c06c81050a0e) (w 0x1400f80bf1cea 0x1c40098a4700aa 0x1ca44dc82910692 0xa1c66f400588f6)) (q (w 0x6200fc72900e2 0x6608584730a0e 0x10406580e710e5 0x38c09181470092) (w 0xd24038804f017e 0x291c08685891372 0xa44002801f0026 0x6400a40558e52))) (q (q (w 0x7c02a80e3020a 0x1c4009813b000a 0x3f441340058e52 0x55407c843b0a36) (w 0x13c05f81231566 0xd2400f8589021a 0x4c52382911372 0x29a00ac72900e2)) (q (w 0xfc40798b29015a 0x94c36e87cd0fae 0x3f846118bfb0f7e 0x4342c4834911ca) (w 0x27541488013148e 0x26e400f8165055a 0x337c00a80710e52 0x76c2e840158e52)))) (q (q (q (w 0x210415e885b0392 0x2ff47f787cd0f56 0xaa411d832d18b6 0x1624086872f13de) (w 0x544ac8659003e 0xd240028a2309c2 0x4c5238a0b0522 0x1603887291372)) (q (w 0x1ca400ac3d919bd 0xe92002c00500e2 0x1c7401b401f8ae6 0x2a0c686404f88f6) (w 0xc3401b89d7091e 0x854783871d1492 0x156002847d0026 0xfc409b8c7500d1))) (q (q (w 0x43c13e838f0726 0xdd4077854108ea 0x221c4498aad15ae 0x1c744dd8037091e) (w 0x1540478f071342 0x47c027821508fa 0xde0d08005007a 0x13e14082310569)) (q (w 0x133c02ac5571225 0x256c05a83490476 0x4c38e8a491376 0x256c1a4804c80af) (w 0x15c38e89bb144a 0xdc10a8005011e 0x292201bc1a11e0e 0x2d44dd801308b2)))))) (q (q (q (q (q (w 0x85401b8f070e3a 0x1360c5831a806f 0x48c03280af0982 0xda01fc03f026a) (w 0x15e38e8f050636 0x29e202fc03f1e09 0x1141538a5508d2 0x9ec091810b0096)) (q (w 0x1bd405a8701110e 0x28940098a491376 0x20540cb8101014a 0x283c38088930f66) (w 0x4c37a8a49016a 0x1164dd805f12b6 0x19c014404b80aa 0xe1416680dd0142))) (q (q (w 0xc4421440299ffe 0xe4413e83f10456 0xbca02ac1230726 0xb40a2808106e2) (w 0x10ec035867b00aa 0xdfc2b88b131a4a 0x13d401480ef205e 0x23a4091854114aa)) (q (w 0x2a4c3de8351141e 0x2edc0cb88890e7a 0xf044eb8887155a 0x357402289130412) (w 0x289424788930f66 0x26ec52486f50096 0x2d402f895b065a 0xfec1c840298026)))) (q (q (q (w 0x34c0be8aa1026e 0xaf443d805100ba 0x8b404c809b0706 0x1ecc39e8d5d0052) (w 0x221c4498889155a 0xd440258a25091e 0x8240cb83c113ae 0x283c47480451226)) (q (w 0xcb437a8a49016a 0x26ec02f895b0026 0xdc38e80571e0a 0x27405d4029800a) (w 0x11655684b8806f 0x51c04880730979 0x142c6e081508097 0x38d42cc80f10826))) (q (q (w 0x3cc35a804b006e 0x7e423e8253001e 0x48c09a803d022a 0xde14382a90026) (w 0x224c55687b300b5 0x12e32b8701110e 0x82c27681491c69 0x4ec23e825301e6)) (q (w 0x264a028c0050052 0xe44056802d0a82 0x261c12983f101e6 0x24fc5db8351116a) (w 0x832016c983006e 0x35740164055810e 0x2ab43d9873d061a 0x221c44988890096))))) (q (q (q (q (w 0x260c196848f06a2 0x26444c3893f1316 0xaa410a870b0026 0xfc401b8043050e) (w 0xb612980f3015a 0xdc0098185129d 0xb422c82a91342 0xdc0218287042a)) (q (w 0xdc028847d067a 0xb600280290552 0xaaa021c72b1309 0x1efc2ab8085008a) (w 0xe5402183491fc2 0x18ac29e81890026 0x5e2478016808b 0x224c56b8fe10c55))) (q (q (w 0x8540228043002e 0x5e0c48013072a 0x122c209809d01f1 0x3428584d5028e) (w 0x24d471a859915b6 0x5c129841b151e 0x5e02a8123007a 0x5c01cc0390085)) (q (w 0x5e0028029005a 0x58a016cd8b02ad 0x1544d189e3079a 0xa400b83d90e56) (w 0x12a450a4017800a 0x15dc2bc877a8053 0xc2410d817f0cde 0x2ca41d883b31446)))) (q (q (q (w 0x2ab43eb8abb0092 0x1efc3e381370a0e 0x70c6868cf514a6 0x3cc4ea80ad0e0a) (w 0x282c12983f10806 0xd240028013148e 0x25a01ec0171372 0x1fc46528de1003a)) (q (w 0x11bc31887fb04fa 0x16345e0818d08d2 0x2cc27a8143037a 0x291c472812314a6) (w 0x24444dc83490042 0x5c1488013099a 0x1429e810b08f6 0x3cc2758a14803b))) (q (q (w 0x34002801704a6 0x1a441fb85790087 0x48423e89d5011e 0xf400984cd000a) (w 0xf600b82911222 0x584434804f12b1 0x1b2c34886c70cfe 0x13dc44f870d0cf6)) (q (w 0x10ec21e84430dba 0x2c47f78a890f56 0x164416984a50146 0x244400e8a23007a) (w 0x4c5238a0b11ca 0x5c4dc82910692 0xf60028556803b 0xc40174045803a))))))) (q (q (q (q (q (q (w 0x5c09a8b590046 0x94c07980c9019e 0x14104840d001a 0xcb42028c488047) (w 0x256432c808f0d22 0x1aac26d80c30046 0x26e4206848d001a 0x1400e82090522)) (q (w 0x8e00b80451446 0x824017c0050085 0xa4011801d000a 0x8e00280170046) (w 0x1f1c55d8c570355 0x8c2c8810d152e 0x29c44dc8291003a 0x140098017148e))) (q (q (w 0x132011c197003b 0x294c28385330c4a 0x3c4ea815b0386 0x94c07483f10806) (w 0x48c2508d8b091a 0x24445388013148e 0x5c002801d1372 0x7e40798194801f)) (q (w 0x1401780298416 0x16e426280f68063 0x4c011800f0062 0x59c196823c8063) (w 0x12fc0ae806b045a 0xa401785b9098a 0x40400780311446 0x291c09189110046)))) (q (q (q (w 0xfc4ac8a710026 0x3e00b8005003a 0x1ac529843b0021 0x362c1e180e90a82) (w 0xeac34881230942 0x291c0cb8591000a 0xf044ea87050026 0x5c538801d001e)) (q (w 0xb8c09e81ec8023 0x13d437d808305c2 0xe6c52982f705e2 0x12fc0358541045a) (w 0x4401785b9098a 0x228c44f87bd1042 0x1644382870d1132 0x65c4ea8691065a))) (q (q (w 0x3c1e083ab0412 0x48c00e803f12b2 0x29c400289b911ca 0x3c2c0098017148e) (w 0xa4a007c01714e2 0x94c1cb8a8f006a 0x774143818913de 0x3c02a80170026)) (q (w 0x1c1294011800a 0x1efc50a8aad0032 0xaa401b8fe10126 0x4c5238911008e) (w 0x1400780551372 0x1e00b82910022 0xcb45c586590809 0xdc201895913aa))))) (q (q (q (q (w 0x5c01e8a230522 0x1c440b4867b04a6 0x262400684db0d56 0x1664003848d07be) (w 0x18c200cc005001e 0xe3c368827d0c6a 0x1efc3e28aad102e 0x644f7832f1fc2)) (q (w 0x11d44c4800d09b6 0x5a41f886ab07be 0x94c24685410cf6 0x291c09185990e22) (w 0x44002800f0026 0x26e414883490042 0x2854003803d002e 0x140078055002e))) (q (q (w 0x13544c4800c800f 0x94c2468a8f07be 0xf450a80550b32 0xf344f780031222) (w 0x3c02a800707b2 0x4c0028017148e 0xf4a003c2cb000b 0x302a007c12307be)) (q (w 0xbe44794011828e 0x9c03a802a802f 0x7600381a08033 0x23407a80fb19a9) (w 0x8aa011c35b053e 0x8aa013c2a305d6 0x544285836d017a 0x51c008830f05d6)))) (q (q (q (w 0x624045829f0256 0x42c09d81e9001e 0x4600e80050246 0x7a41ea808d1289) (w 0xb5c24788930f66 0x7409480130022 0x2a008c021000a 0x57c41981510a16)) (q (w 0x47408881870946 0x4ec085812302d2 0xa613b81988017 0x261400880050016) (w 0x4c00e8397000e 0x22411680f88017 0x13cc228843b0116 0x8744df836302a2))) (q (q (w 0x4400582d70caa 0xe544c281070042 0x141cb8129000e 0xe2005c013003a) (w 0x1c002800b0032 0x4600c80228017 0x6600583e50039 0xbac01d81fd0871)) (q (w 0x3c1e68711005a 0xd6c0098123003e 0x5ac0858005019a 0x2c00e81590276) (w 0xb401d400f8032 0xaaa00fc077015e 0x195c22886f30a7a 0xe5409480170202)))))) (q (q (q (q (q (w 0x7c21d85570026 0x48c0858019001e 0x7406684f307b2 0x3e002800b0022) (w 0x1c4401980410ac1 0x4c002800f06b6 0x940f9801d0016 0x1ca400983d90252)) (q (w 0x46002800b003a 0x364c770817116ad 0x44c134401787b2 0x5a00cc0cd0076) (w 0x119400f80190e56 0x1ca4008813f00aa 0x7400580cd001e 0x2e00280130246))) (q (q (w 0x1c785400f822e 0xaa4008c00b14e2 0x1c4200bc00b19be 0x2c0b4801700da) (w 0x37ec00840178022 0xb6c06b401d8016 0x3b2c17881bf068a 0x19ec1c090691992)) (q (w 0x1dfc3a58abb0f76 0x1f140a5805900a6 0x79452d810b0f8e 0x7404984850b12) (w 0xe1c0918911099a 0x8ec00982ad148e 0x2c000832d0522 0x1db2010c017000a)))) (q (q (q (w 0x604498832b04fe 0xbbc1db86810102 0x1b84221837105e2 0xe6c28a851b03d6) (w 0x2aec3dd8571180a 0x1efc3e387c50fae 0x16240048c33001e 0x27541a5801d021a)) (q (w 0x23941968021078e 0x440098a471416 0x1400080170476 0x2c66f800b0522) (w 0xa1c2ab80468013 0x24008800b0522 0x3c0038028801f 0x952003c017000a))) (q (q (w 0x1f14246800d102e 0x1c444ea867b1716 0x77402380350312 0x361968291050e) (w 0x1964006827700c1 0x5c00480071446 0x1400580010022 0xd6c0b783a2800f)) (q (w 0x27bc0018911027e 0x4c523801107b2 0x2600280070016 0x2c00380150021) (w 0x2ac276801a801b 0x9c75e400f9312 0x119400f80191b26 0xd0402a8091001e))))) (q (q (w 0xf340048417001a 0xeac09f8f7700f2 0x5444f780031222 0xdbc1ad801107b2) (w 0x291c00082ad000e 0x4c09180050016 0x37d0272 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h63 h64 h92 h94 h108 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,Z4088,Z799,Z799⟩,Z1580,Z2573⟩,⟨⟨Z261,Z3853,Z261,Z261⟩,Z919,(R Z1839 u44 44),(R u56 Z2757 56)⟩,⟨⟨Z453,Z3947,Z453,Z453⟩,Z1129,(R u121 Z2093 121),(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨Z602,Z4017,Z602,Z602⟩,Z1322,Z2336,Z3439⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z4109,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u64 Z1616 64),Z2619⟩,⟨⟨(R u71 Z320 71),Z3877,(R u71 Z320 71),(R u71 Z320 71)⟩,Z954,(R u101 Z1891 101),Z2798⟩,⟨⟨Z479,Z3965,Z479,Z479⟩,Z1182,Z2150,(R u64 Z3277 64)⟩,⟨⟨Z667,Z4034,Z667,Z667⟩,(R (R Z1389 u92 92) u123 123),Z2365,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,Z4133,Z878,Z878⟩,Z1726,(R u56 Z2653 56)⟩,⟨⟨(R u71 Z363 71),Z3909,(R u71 Z363 71),(R u71 Z363 71)⟩,Z999,(R u101 Z1937 101),(R u56 Z2863 56)⟩,⟨⟨Z500,Z3982,Z500,Z500⟩,(R Z1230 u120 120),(R u108 Z2256 108),Z3328⟩,⟨⟨(R u7 Z719 7),Z4051,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u94 Z1527 94),(R Z2406 u63 63),Z3564⟩⟩,⟨⟨⟨Z162,Z3805,Z162,Z162⟩,⟨Z903,(R Z4152 u63 63),Z903,Z903⟩,Z1758,Z2677⟩,⟨⟨(R u65 Z421 65),Z3928,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1028,(R u56 Z2028 56),(R u57 Z2926 57)⟩,⟨⟨Z546,Z4000,Z546,Z546⟩,(R u121 Z1271 121),(R u108 Z2273 108),Z3382⟩,⟨⟨Z769,Z4068,Z769,Z769⟩,(R u94 Z1543 94),(R u57 Z2503 57),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z803,Z4092,Z803,Z803⟩,Z1586,Z2580⟩,⟨⟨Z285,Z3859,Z285,Z285⟩,Z926,(R u108 Z1846 108),(R u56 Z2764 56)⟩,⟨⟨Z457,Z3952,Z457,Z457⟩,(R u7 Z1141 7),(R u121 Z2106 121),(R u57 Z3124 57)⟩,⟨⟨(R Z621 u5 5),Z4021,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1358,Z2342,Z3451⟩⟩,⟨⟨⟨Z61,Z3716,Z61,Z61⟩,⟨(R u65 Z851 65),Z4114,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1657 u92 92) u128 128),Z2632⟩,⟨⟨(R u71 Z330 71),Z3896,(R u71 Z330 71),(R u71 Z330 71)⟩,Z966,(R u37 Z1906 37),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z483,Z3969,Z483,Z483⟩,Z1193,Z2170,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R Z677 u30 30),Z4038,(R Z677 u30 30),(R Z677 u30 30)⟩,(R Z1393 u123 123),Z2369,Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z4138,Z882,Z882⟩,Z1732,(R u56 Z2658 56)⟩,⟨⟨(R u71 Z367 71),Z3915,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1008,(R u101 Z1941 101),(R u64 (R u56 Z2873 56) 64)⟩,⟨⟨Z514,Z3986,Z514,Z514⟩,(R u57 Z1239 57),(R u108 Z2260 108),Z3335⟩,⟨⟨(R u7 Z725 7),Z4055,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u94 Z1531 94),(R u64 Z2438 64),Z3570⟩⟩,⟨⟨⟨Z179,Z3825,Z179,Z179⟩,⟨Z907,(R Z4157 u63 63),Z907,Z907⟩,Z1765,Z2687⟩,⟨⟨(R u65 Z428 65),Z3935,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1072 u69 69) u117 117),Z2048,(R u121 Z2942 121)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4004,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u121 Z1279 121),(R u37 Z2281 37),Z3388⟩,⟨⟨Z775,Z4072,Z775,Z775⟩,(R u94 Z1547 94),(R u121 Z2529 121),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,Z4100,Z809,Z809⟩,Z1592,(R Z2589 u122 122)⟩,⟨⟨(R Z298 u69 69),Z3863,(R Z298 u69 69),(R Z298 u69 69)⟩,Z938,(R u108 Z1861 108),(R u56 Z2768 56)⟩,⟨⟨Z467,Z3957,Z467,Z467⟩,(R u71 Z1158 71),Z2126,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z632,Z4025,Z632,Z632⟩,(R Z1364 u28 28),Z2348,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z866,Z4120,Z866,Z866⟩,(R u37 (R u1 Z1678 1) 37),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z336 7),Z3900,(R u7 Z336 7),(R u7 Z336 7)⟩,Z977,(R u37 Z1912 37),(R u56 Z2813 56)⟩,⟨⟨Z487,Z3973,Z487,Z487⟩,(R u56 Z1200 56),(R Z2195 u44 44),Z3317⟩,⟨⟨(R u94 Z686 94),Z4042,(R u94 Z686 94),(R u94 Z686 94)⟩,(R Z1469 u30 30),Z2373,Z3514⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,⟨Z887,Z4142,Z887,Z887⟩,Z1749,Z2662⟩,⟨⟨Z386,Z3920,Z386,Z386⟩,(R Z1018 u92 92),(R u37 (R u7 Z1973 7) 37),(R u56 Z2882 56)⟩,⟨⟨Z525,Z3991,Z525,Z525⟩,(R u57 Z1248 57),(R u108 Z2264 108),Z3351⟩,⟨⟨(R u71 Z745 71),Z4059,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1535 94),(R Z2457 u44 44),Z3577⟩⟩,⟨⟨⟨Z185,Z3829,Z185,Z185⟩,⟨Z911,Z4165,Z911,Z911⟩,Z1791,(R Z2694 u120 120)⟩,⟨⟨Z441,Z3939,Z441,Z441⟩,(R Z1098 u30 30),(R Z2060 u120 120),(R u57 Z3001 57)⟩,⟨⟨(R u108 Z576 108),Z4008,(R u108 Z576 108),(R u108 Z576 108)⟩,(R (R Z1309 u28 28) u30 30),Z2299,Z3410⟩,⟨⟨Z785,Z4077,Z785,Z785⟩,Z1553,Z2560,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨(R u1 Z817 1),Z4105,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1598,Z2594⟩,⟨⟨(R u7 Z315 7),Z3873,(R u7 Z315 7),(R u7 Z315 7)⟩,Z947,(R u37 Z1880 37),Z2772⟩,⟨⟨Z473,Z3961,Z473,Z473⟩,(R u71 Z1167 71),(R Z2142 u58 58),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z652,Z4029,Z652,Z652⟩,Z1379,Z2358,Z3483⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z873,Z4129,Z873,Z873⟩,(R u101 (R u65 Z1704 65) 101),Z2649⟩,⟨⟨(R u7 Z341 7),Z3905,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z994 u28 28),(R u101 Z1933 101),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z494,Z3978,Z494,Z494⟩,Z1213,(R u108 Z2252 108),Z3322⟩,⟨⟨Z705,Z4047,Z705,Z705⟩,(R u94 Z1474 94),Z2380,Z3530⟩⟩,⟨⟨⟨Z158,Z3787,Z158,Z158⟩,⟨Z897,Z4147,Z897,Z897⟩,Z1754,(R u56 Z2666 56)⟩,⟨⟨(R u1 Z405 1),Z3924,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1022 u92 92),(R u101 (R u71 Z2000 71) 101),(R u57 Z2922 57)⟩,⟨⟨Z538,Z3996,Z538,Z538⟩,(R u57 Z1254 57),(R u108 Z2268 108),Z3359⟩,⟨⟨Z759,(R Z4064 u63 63),Z759,Z759⟩,(R u94 Z1539 94),(R u57 Z2490 57),Z3591⟩⟩,⟨⟨⟨Z190,Z3835,Z190,Z190⟩,Z915,Z1817,Z2722⟩,⟨⟨Z447,Z3943,Z447,Z447⟩,(R u94 Z1117 94),(R u57 Z2074 57),(R u57 Z3014 57)⟩,⟨⟨(R u108 Z587 108),Z4012,(R u108 Z587 108),(R u108 Z587 108)⟩,(R (R Z1313 u30 30) u58 58),Z2329,Z3433⟩,⟨⟨Z794,Z4081,Z794,Z794⟩,Z1564,(R Z2566 u58 58),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3652,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z800,Z4089,Z800,Z800⟩,Z1583,Z2574⟩,⟨⟨Z264,Z3854,Z264,Z264⟩,Z921,(R Z1842 u44 44),Z2758⟩,⟨⟨Z454,Z3948,Z454,Z454⟩,(R u7 Z1135 7),(R u121 Z2096 121),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z605,Z4018,Z605,Z605⟩,(R u94 Z1331 94),Z2339,Z3443⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z4111,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1627 u28 28) u30 30),Z2624⟩,⟨⟨(R u71 Z321 71),Z3879,(R u71 Z321 71),(R u71 Z321 71)⟩,Z958,(R u101 Z1898 101),Z2799⟩,⟨⟨Z480,Z3966,Z480,Z480⟩,Z1183,(R u108 Z2156 108),(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z670,Z4035,Z670,Z670⟩,(R (R Z1390 u92 92) u123 123),Z2366,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z879,Z4134,Z879,Z879⟩,Z1727,(R u56 Z2654 56)⟩,⟨⟨(R u71 Z364 71),Z3910,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1000,(R u101 Z1938 101),(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨Z503,Z3983,Z503,Z503⟩,(R Z1231 u120 120),(R u108 Z2257 108),Z3330⟩,⟨⟨(R u7 Z720 7),Z4052,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u94 Z1528 94),(R Z2408 u63 63),Z3566⟩⟩,⟨⟨⟨Z163,Z3820,Z163,Z163⟩,⟨Z904,Z4153,Z904,Z904⟩,Z1759,Z2681⟩,⟨⟨(R u65 Z422 65),Z3930,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1032,Z2029,(R u57 Z2927 57)⟩,⟨⟨Z547,Z4001,Z547,Z547⟩,(R u121 Z1274 121),(R u108 Z2274 108),Z3384⟩,⟨⟨Z770,Z4069,Z770,Z770⟩,(R u94 Z1544 94),Z2511,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,Z4097,Z804,Z804⟩,Z1588,Z2583⟩,⟨⟨Z288,Z3860,Z288,Z288⟩,Z928,(R u108 Z1855 108),(R u56 Z2765 56)⟩,⟨⟨Z458,Z3953,Z458,Z458⟩,(R u7 Z1143 7),(R u121 Z2109 121),Z3158⟩,⟨⟨(R Z625 u5 5),Z4022,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1361,Z2345,Z3454⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,Z4115,Z859,Z859⟩,(R u37 (R u1 Z1666 1) 37),Z2639⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3897,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z969,(R u37 Z1907 37),Z2806⟩,⟨⟨Z484,Z3970,Z484,Z484⟩,Z1194,(R Z2191 u44 44),(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R Z678 u30 30),Z4039,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1447,Z2370,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z883,(R Z4139 u63 63),Z883,Z883⟩,Z1734,(R u56 Z2659 56)⟩,⟨⟨(R u71 Z368 71),Z3916,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1009,Z1957,(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨Z519,Z3987,Z519,Z519⟩,(R u57 Z1242 57),(R u108 Z2261 108),Z3337⟩,⟨⟨(R u71 Z736 71),Z4056,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1532 94),Z2439,Z3572⟩⟩,⟨⟨⟨Z181,Z3826,Z181,Z181⟩,⟨Z908,Z4159,Z908,Z908⟩,Z1773,Z2688⟩,⟨⟨(R u65 Z430 65),Z3936,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1073 u69 69) u117 117),Z2052,(R u121 Z2943 121)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4005,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u121 Z1280 121),(R u37 Z2285 37),Z3390⟩,⟨⟨Z776,Z4073,Z776,Z776⟩,(R u94 Z1548 94),(R Z2537 u117 117),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,(R Z4101 u63 63),Z810,Z810⟩,Z1594,Z2590⟩,⟨⟨(R u7 Z303 7),Z3864,(R u7 Z303 7),(R u7 Z303 7)⟩,Z940,Z1867,(R u56 Z2769 56)⟩,⟨⟨Z469,Z3958,Z469,Z469⟩,(R u71 Z1161 71),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R Z646 u69 69),Z4026,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1365 u28 28),Z2349,Z3471⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z868,Z4126,Z868,Z868⟩,(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z338 7),Z3902,(R u7 Z338 7),(R u7 Z338 7)⟩,Z982,(R u37 Z1913 37),Z2819⟩,⟨⟨Z488,Z3974,Z488,Z488⟩,(R u56 Z1201 56),(R (R Z2222 u111 111) u123 123),Z3318⟩,⟨⟨(R u94 Z692 94),Z4043,(R u94 Z692 94),(R u94 Z692 94)⟩,(R Z1470 u30 30),Z2374,Z3515⟩⟩,⟨⟨⟨Z155,Z3783,Z155,Z155⟩,⟨Z891,Z4144,Z891,Z891⟩,Z1750,Z2663⟩,⟨⟨Z387,Z3921,Z387,Z387⟩,Z1019,(R u37 (R u7 Z1974 7) 37),(R u57 Z2919 57)⟩,⟨⟨Z529,Z3992,Z529,Z529⟩,(R u57 Z1250 57),(R u108 Z2265 108),Z3352⟩,⟨⟨(R u71 Z748 71),Z4060,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1536 94),(R u108 Z2472 108),Z3578⟩⟩,⟨⟨⟨Z186,Z3830,Z186,Z186⟩,⟨Z912,(R Z4166 u63 63),Z912,Z912⟩,Z1799,(R Z2696 u120 120)⟩,⟨⟨Z443,Z3940,Z443,Z443⟩,(R Z1100 u30 30),Z2064,(R u57 Z3002 57)⟩,⟨⟨Z577,Z4009,Z577,Z577⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2307 101),Z3424⟩,⟨⟨Z788,(R Z4078 u63 63),Z788,Z788⟩,Z1554,(R Z2562 u58 58),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4106,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1600,Z2615⟩,⟨⟨(R u7 Z316 7),Z3874,(R u7 Z316 7),(R u7 Z316 7)⟩,Z948,(R u37 Z1885 37),Z2773⟩,⟨⟨Z476,Z3962,Z476,Z476⟩,(R u71 Z1172 71),(R (R Z2143 u44 44) u58 58),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z659,Z4031,Z659,Z659⟩,Z1381,Z2359,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3753,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z875,(R Z4130 u63 63),Z875,Z875⟩,Z1712,Z2650⟩,⟨⟨(R u7 Z342 7),Z3906,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z995 u28 28),(R u101 Z1934 101),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z496,(R Z3979 u63 63),Z496,Z496⟩,Z1219,(R u108 Z2253 108),Z3324⟩,⟨⟨(R u7 Z710 7),Z4048,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 Z1475 94),Z2383,Z3531⟩⟩,⟨⟨⟨Z159,Z3789,Z159,Z159⟩,⟨Z899,Z4148,Z899,Z899⟩,Z1755,Z2667⟩,⟨⟨Z410,Z3925,Z410,Z410⟩,Z1024,Z2011,(R u57 Z2923 57)⟩,⟨⟨Z540,Z3997,Z540,Z540⟩,(R u121 Z1265 121),(R u108 Z2269 108),Z3372⟩,⟨⟨Z762,Z4065,Z762,Z762⟩,(R u94 Z1540 94),(R u57 Z2493 57),Z3593⟩⟩,⟨⟨⟨Z191,Z3837,Z191,Z191⟩,Z916,Z1818,Z2753⟩,⟨⟨Z450,Z3944,Z450,Z450⟩,(R u94 Z1119 94),(R u57 Z2076 57),(R u57 Z3015 57)⟩,⟨⟨(R u108 Z590 108),Z4014,(R u108 Z590 108),(R u108 Z590 108)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2330,Z3434⟩,⟨⟨Z795,Z4085,Z795,Z795⟩,Z1565,(R Z2567 u58 58),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z801,Z4090,Z801,Z801⟩,Z1584,Z2577⟩,⟨⟨Z267,Z3855,Z267,Z267⟩,Z922,(R Z1843 u44 44),Z2760⟩,⟨⟨Z455,Z3949,Z455,Z455⟩,(R u7 Z1137 7),(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨⟨Z609,Z4019,Z609,Z609⟩,(R (R Z1338 u92 92) u122 122),Z2340,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z4112,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u94 Z1634 94),Z2626⟩,⟨⟨(R u71 Z327 71),Z3881,(R u71 Z327 71),(R u71 Z327 71)⟩,Z961,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z481,Z3967,Z481,Z481⟩,(R u56 Z1189 56),(R u108 Z2158 108),(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R Z673 u30 30),Z4036,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R Z1391 u92 92) u123 123),Z2367,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,Z4135,Z880,Z880⟩,Z1728,Z2655⟩,⟨⟨(R u71 Z365 71),Z3913,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1002,(R u101 Z1939 101),(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨Z509,Z3984,Z509,Z509⟩,(R Z1234 u120 120),(R u108 Z2258 108),Z3331⟩,⟨⟨(R u7 Z722 7),Z4053,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 Z1529 94),Z2435,Z3568⟩⟩,⟨⟨⟨Z164,Z3821,Z164,Z164⟩,⟨Z905,Z4155,Z905,Z905⟩,Z1760,Z2682⟩,⟨⟨(R u65 Z424 65),Z3933,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1038,(R u56 Z2030 56),(R u57 Z2928 57)⟩,⟨⟨Z548,Z4002,Z548,Z548⟩,(R u121 Z1276 121),Z2276,Z3385⟩,⟨⟨Z771,Z4070,Z771,Z771⟩,(R u94 Z1545 94),(R u121 Z2516 121),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z806,Z4098,Z806,Z806⟩,Z1589,Z2586⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,Z932,(R u108 Z1858 108),(R u56 Z2766 56)⟩,⟨⟨Z459,Z3954,Z459,Z459⟩,(R u7 Z1146 7),Z2117,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z626,Z4023,Z626,Z626⟩,(R Z1362 u28 28),Z2346,Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,Z4116,Z864,Z864⟩,(R u37 (R u1 Z1672 1) 37),(R Z2641 u123 123)⟩,⟨⟨Z334,Z3898,Z334,Z334⟩,Z970,(R u37 Z1910 37),(R u56 Z2807 56)⟩,⟨⟨Z485,Z3971,Z485,Z485⟩,(R u56 Z1195 56),(R Z2193 u44 44),(R u64 Z3283 64)⟩,⟨⟨(R u94 Z681 94),Z4040,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1461,Z2371,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,Z4140,Z884,Z884⟩,Z1735,(R u56 Z2660 56)⟩,⟨⟨(R u71 Z369 71),Z3917,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1012,(R u37 (R u7 Z1962 7) 37),(R u64 (R u56 Z2877 56) 64)⟩,⟨⟨Z522,Z3988,Z522,Z522⟩,(R u57 Z1244 57),(R u108 Z2262 108),Z3338⟩,⟨⟨(R u71 Z739 71),Z4057,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1533 94),(R u64 Z2443 64),Z3574⟩⟩,⟨⟨⟨Z183,Z3827,Z183,Z183⟩,⟨Z909,Z4160,Z909,Z909⟩,Z1787,Z2689⟩,⟨⟨Z436,(R Z3937 u63 63),Z436,Z436⟩,Z1076,Z2055,(R u121 Z2944 121)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4006,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1282,(R u37 Z2290 37),Z3401⟩,⟨⟨Z777,Z4074,Z777,Z777⟩,(R u94 Z1550 94),Z2541,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R Z4102 u63 63),Z811,Z811⟩,Z1595,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,Z943,(R u37 Z1873 37),Z2770⟩,⟨⟨Z470,(R Z3959 u63 63),Z470,Z470⟩,(R u71 Z1163 71),(R (R Z2140 u44 44) u58 58),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z647 u69 69),Z4027,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1366 u28 28),Z2353,Z3477⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3745,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z869,Z4127,Z869,Z869⟩,(R u101 (R u65 Z1698 65) 101),Z2647⟩,⟨⟨(R u7 Z339 7),Z3903,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z992 u28 28),(R u37 Z1914 37),(R Z2832 u63 63)⟩,⟨⟨Z491,Z3975,Z491,Z491⟩,(R u56 Z1202 56),(R u108 Z2250 108),Z3319⟩,⟨⟨(R u94 Z694 94),Z4044,(R u94 Z694 94),(R u94 Z694 94)⟩,(R Z1471 u30 30),Z2375,Z3524⟩⟩,⟨⟨⟨Z156,Z3784,Z156,Z156⟩,⟨Z892,Z4145,Z892,Z892⟩,Z1752,(R u56 Z2664 56)⟩,⟨⟨(R u1 Z389 1),Z3922,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1020 u92 92),(R u101 (R u71 Z1988 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z531,Z3993,Z531,Z531⟩,(R u57 Z1251 57),(R u108 Z2266 108),Z3353⟩,⟨⟨(R Z754 u111 111),Z4062,(R Z754 u111 111),(R Z754 u111 111)⟩,(R u94 Z1537 94),(R (R Z2485 u111 111) u128 128),Z3579⟩⟩,⟨⟨⟨Z187,Z3832,Z187,Z187⟩,⟨Z913,(R Z4167 u63 63),Z913,Z913⟩,Z1813,(R Z2699 u120 120)⟩,⟨⟨Z444,Z3941,Z444,Z444⟩,(R Z1101 u30 30),(R u57 Z2067 57),(R u57 Z3003 57)⟩,⟨⟨(R u108 Z579 108),Z4010,(R u108 Z579 108),(R u108 Z579 108)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2320 101),Z3427⟩,⟨⟨Z790,Z4079,Z790,Z790⟩,Z1555,(R Z2563 u58 58),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z830 1),Z4107,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1606,Z2616⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3875,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z950,(R u37 (R Z1888 u5 5) 37),Z2796⟩,⟨⟨Z477,Z3963,Z477,Z477⟩,(R u71 Z1174 71),(R u108 Z2145 108),(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨Z661,Z4032,Z661,Z661⟩,Z1384,Z2361,Z3495⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨Z876,(R Z4131 u63 63),Z876,Z876⟩,Z1723,Z2651⟩,⟨⟨(R u7 Z343 7),Z3907,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z996 u28 28),(R u101 Z1935 101),(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨Z497,Z3980,Z497,Z497⟩,Z1220,(R u108 Z2254 108),Z3325⟩,⟨⟨(R u7 Z713 7),(R Z4049 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u94 Z1476 94),Z2389,Z3534⟩⟩,⟨⟨⟨Z160,Z3791,Z160,Z160⟩,⟨Z901,Z4150,Z901,Z901⟩,Z1756,Z2675⟩,⟨⟨(R u65 Z415 65),Z3926,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1025,Z2022,(R u57 Z2924 57)⟩,⟨⟨Z541,(R Z3998 u63 63),Z541,Z541⟩,(R u121 Z1268 121),(R u108 Z2270 108),Z3373⟩,⟨⟨Z764,Z4066,Z764,Z764⟩,(R u94 Z1541 94),(R u57 Z2497 57),Z3594⟩⟩,⟨⟨⟨Z192,Z3840,Z192,Z192⟩,Z917,Z1819,(R u56 Z2754 56)⟩,⟨⟨Z451,Z3945,Z451,Z451⟩,(R u94 Z1120 94),(R u57 Z2080 57),(R Z3024 u63 63)⟩,⟨⟨(R Z593 u92 92),Z4015,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u94 Z1319 94),Z2333,Z3436⟩,⟨⟨Z796,Z4086,Z796,Z796⟩,(R Z1577 u63 63),Z2568,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z802,Z4091,Z802,Z802⟩,Z1585,Z2579⟩,⟨⟨(R Z269 u5 5),Z3858,(R Z269 u5 5),(R Z269 u5 5)⟩,Z924,(R Z1844 u44 44),Z2762⟩,⟨⟨Z456,Z3951,Z456,Z456⟩,(R u7 Z1139 7),(R u121 Z2102 121),(R u57 Z3123 57)⟩,⟨⟨Z615,Z4020,Z615,Z615⟩,Z1341,Z2341,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R Z4113 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u94 Z1635 94),Z2627⟩,⟨⟨(R u71 Z328 71),Z3895,(R u71 Z328 71),(R u71 Z328 71)⟩,Z964,Z1905,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z482,Z3968,Z482,Z482⟩,(R u56 Z1191 56),(R Z2168 u122 122),(R u64 Z3280 64)⟩,⟨⟨(R Z675 u30 30),Z4037,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1392 u92 92) u123 123),Z2368,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3774,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z881,Z4137,Z881,Z881⟩,Z1729,Z2657⟩,⟨⟨(R u71 Z366 71),Z3914,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1003,(R u101 Z1940 101),(R u64 (R u56 Z2870 56) 64)⟩,⟨⟨Z512,Z3985,Z512,Z512⟩,Z1235,(R u108 Z2259 108),Z3333⟩,⟨⟨(R u7 Z723 7),Z4054,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u94 Z1530 94),Z2437,Z3569⟩⟩,⟨⟨⟨Z178,Z3823,Z178,Z178⟩,⟨Z906,Z4156,Z906,Z906⟩,Z1761,Z2683⟩,⟨⟨(R u65 Z427 65),Z3934,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1046 u5 5),Z2033,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z568 u44 44),Z4003,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u121 Z1277 121),(R u37 Z2278 37),Z3386⟩,⟨⟨Z774,Z4071,Z774,Z774⟩,(R u94 Z1546 94),(R u121 Z2523 121),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z807,Z4099,Z807,Z807⟩,Z1590,(R Z2588 u122 122)⟩,⟨⟨Z291,Z3862,Z291,Z291⟩,Z935,(R u108 Z1859 108),(R u56 Z2767 56)⟩,⟨⟨Z460,Z3955,Z460,Z460⟩,(R u7 Z1148 7),Z2124,(R u94 Z3204 94)⟩,⟨⟨Z629,Z4024,Z629,Z629⟩,(R Z1363 u28 28),Z2347,Z3458⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z865,Z4118,Z865,Z865⟩,(R u37 (R u1 Z1677 1) 37),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z335 7),Z3899,(R u7 Z335 7),(R u7 Z335 7)⟩,Z973,(R u37 Z1911 37),(R u56 Z2810 56)⟩,⟨⟨Z486,Z3972,Z486,Z486⟩,(R u56 Z1197 56),(R Z2194 u44 44),(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R u94 Z684 94),Z4041,(R u94 Z684 94),(R u94 Z684 94)⟩,(R Z1468 u30 30),Z2372,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z885,Z4141,Z885,Z885⟩,Z1737,Z2661⟩,⟨⟨(R u71 Z370 71),Z3919,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1017 u92 92),(R u37 (R u7 Z1971 7) 37),(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨Z523,Z3990,Z523,Z523⟩,(R u57 Z1245 57),(R u108 Z2263 108),Z3339⟩,⟨⟨(R u71 Z742 71),Z4058,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u94 Z1534 94),(R u64 Z2451 64),Z3575⟩⟩,⟨⟨⟨Z184,Z3828,Z184,Z184⟩,⟨Z910,(R Z4161 u63 63),Z910,Z910⟩,Z1788,Z2693⟩,⟨⟨Z440,(R Z3938 u63 63),Z440,Z440⟩,(R Z1097 u30 30),(R Z2058 u120 120),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4007,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1288,(R u37 Z2291 37),Z3408⟩,⟨⟨Z782,Z4076,Z782,Z782⟩,(R u94 Z1551 94),Z2548,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3668,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z814 1),Z4103,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1597,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,Z945,(R u37 Z1879 37),Z2771⟩,⟨⟨Z472,Z3960,Z472,Z472⟩,(R u71 Z1165 71),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R Z651 u69 69),Z4028,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1378,Z2356,Z3479⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3746,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z871,Z4128,Z871,Z871⟩,(R u101 (R u65 Z1703 65) 101),(R u56 Z2648 56)⟩,⟨⟨(R u7 Z340 7),Z3904,(R u7 Z340 7),(R u7 Z340 7)⟩,Z993,(R u101 Z1932 101),Z2850⟩,⟨⟨Z493,Z3977,Z493,Z493⟩,Z1209,(R u108 Z2251 108),Z3321⟩,⟨⟨Z700,Z4045,Z700,Z700⟩,(R Z1472 u30 30),Z2377,Z3528⟩⟩,⟨⟨⟨Z157,Z3786,Z157,Z157⟩,⟨Z894,(R Z4146 u63 63),Z894,Z894⟩,Z1753,(R u56 Z2665 56)⟩,⟨⟨(R u1 Z398 1),Z3923,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1021 u92 92),(R u101 (R u71 Z1997 71) 101),(R u57 Z2921 57)⟩,⟨⟨Z535,Z3994,Z535,Z535⟩,(R u57 Z1253 57),(R u108 Z2267 108),Z3357⟩,⟨⟨Z758,Z4063,Z758,Z758⟩,(R u94 Z1538 94),Z2488,Z3589⟩⟩,⟨⟨⟨Z189,Z3833,Z189,Z189⟩,Z914,Z1814,(R u37 Z2719 37)⟩,⟨⟨Z446,Z3942,Z446,Z446⟩,(R Z1102 u30 30),(R u57 Z2070 57),(R u57 Z3013 57)⟩,⟨⟨(R u108 Z581 108),Z4011,(R u108 Z581 108),(R u108 Z581 108)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2325 u111 111) u125 125),Z3432⟩,⟨⟨Z791,Z4080,Z791,Z791⟩,Z1556,(R Z2565 u58 58),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z833,Z4108,Z833,Z833⟩,(R u64 Z1615 64),Z2618⟩,⟨⟨(R u71 Z319 71),Z3876,(R u71 Z319 71),(R u71 Z319 71)⟩,Z952,(R u101 Z1890 101),Z2797⟩,⟨⟨Z478,Z3964,Z478,Z478⟩,(R u71 Z1175 71),(R u108 Z2147 108),(R u64 Z3276 64)⟩,⟨⟨Z665,(R Z4033 u63 63),Z665,Z665⟩,(R Z1388 u92 92),Z2362,Z3498⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,⟨Z877,Z4132,Z877,Z877⟩,Z1724,(R u56 Z2652 56)⟩,⟨⟨(R u71 Z361 71),Z3908,(R u71 Z361 71),(R u71 Z361 71)⟩,Z997,(R u101 Z1936 101),(R u56 Z2862 56)⟩,⟨⟨Z499,Z3981,Z499,Z499⟩,Z1225,(R u108 Z2255 108),Z3327⟩,⟨⟨(R u7 Z716 7),Z4050,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1499 u125 125),Z2395,Z3563⟩⟩,⟨⟨⟨Z161,Z3792,Z161,Z161⟩,⟨Z902,Z4151,Z902,Z902⟩,Z1757,Z2676⟩,⟨⟨(R u65 Z418 65),Z3927,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1027,(R u56 Z2023 56),(R u57 Z2925 57)⟩,⟨⟨Z545,Z3999,Z545,Z545⟩,(R u121 Z1270 121),(R u108 Z2271 108),Z3375⟩,⟨⟨Z765,Z4067,Z765,Z765⟩,(R u94 Z1542 94),(R u57 Z2499 57),Z3608⟩⟩,⟨⟨⟨Z247,Z3841,Z247,Z247⟩,Z918,Z1834,(R u56 Z2755 56)⟩,⟨⟨Z452,Z3946,Z452,Z452⟩,Z1125,(R u57 Z2083 57),Z3052⟩,⟨⟨Z599,(R Z4016 u63 63),Z599,Z599⟩,(R u94 Z1320 94),Z2335,Z3437⟩,⟨⟨Z797,Z4087,Z797,Z797⟩,(R Z1579 u63 63),Z2571,Z3647⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
