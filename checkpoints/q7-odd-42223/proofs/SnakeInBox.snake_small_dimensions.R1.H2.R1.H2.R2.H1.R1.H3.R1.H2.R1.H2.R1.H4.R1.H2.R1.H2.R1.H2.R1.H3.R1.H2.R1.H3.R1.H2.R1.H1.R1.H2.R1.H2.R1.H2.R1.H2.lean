import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2445022 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125356405981236) (lf 155653) (lf 155653)) (lf 99517413499013) (lf 6241755205) (lf 16040960177)) (node (node (lf 647215) (lf 15302516836) (lf 647215) (lf 647215)) (lf 1062946280693907596) (lf 4353854987594686316566) (lf 8255266875)) (node (lf 7822122132367603810436) (lf 1098979476296319124) (lf 140202833862871) (lf 3211591)) (node (lf 10671579287) (lf 1613893) (lf 57731273498697) (lf 117657945423896))) (node (node (node (lf 4630683653) (lf 12482797626) (lf 4630683653) (lf 4630683653)) (lf 88859811084653856798556166) (lf 1958095) (lf 811059)) (node (node (lf 9731940489) (lf 138552827412566) (lf 9731940489) (lf 9731940489)) (lf 1450033) (lf 5973401625) (lf 139105000128748)) (node (lf 118209782145171) (lf 12416639129) (lf 123709957996704) (lf 3252619)) (node (lf 10805813393) (lf 125907571875973) (lf 15638241449) (lf 14228357204))) (node (node (node (lf 1368199) (lf 1597519) (lf 1368199) (lf 1368199)) (lf 468400752277372936) (lf 6107619411) (lf 1859763)) (node (lf 10403094675) (lf 11879653521) (lf 123709622493385) (lf 3162371)) (node (lf 7969822186296669536392) (lf 33539064504365) (lf 55531981545509) (lf 12483354682)) (node (lf 15235113123) (lf 1646665) (lf 68726792429645) (lf 116559507521576))) (node (node (node (lf 110512261177481) (lf 13422420040) (lf 110512261177481) (lf 110512261177481)) (lf 58827831877675) (lf 414379549934518292) (lf 7986798647)) (node (lf 86321931657363) (lf 12282388643) (lf 68725718605909) (lf 3162395)) (node (lf 88521223348365) (lf 17114292399) (lf 4353927054535982596166) (lf 15436144742)) (node (lf 55528894341157) (lf 647245) (lf 130307497500845) (lf 117659287601196)))) (node (node (node (node (lf 1335429) (lf 102266795671606) (lf 1335429) (lf 1335429)) (lf 6641602578041397330052) (lf 15906513101) (lf 130857723298000)) (node (node (lf 1433745) (lf 16913129596) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 9076798002144061571270) (lf 16980598971)) (node (lf 1237015) (lf 1499191) (lf 122610245099679) (lf 3195211)) (node (lf 14966579351) (lf 46734143692805) (lf 57731273269289) (lf 138548666662936))) (node (node (node (lf 10000375941) (lf 13893058618) (lf 10000375941) (lf 10000375941)) (lf 127004935774371) (lf 14027432137) (lf 2056437)) (node (node (lf 11879456905) (lf 138553498501216) (lf 11879456905) (lf 11879456905)) (lf 97318524526761) (lf 5973385289) (lf 139105000128748)) (node (lf 18143619768341) (lf 12416524441) (lf 6913040483) (lf 10201653272)) (node (lf 15100813465) (lf 7822338331541218279556) (lf 7449976939) (lf 15436316774))) (node (node (node (lf 40133852209157) (lf 14362001475) (lf 40133852209157) (lf 40133852209157)) (lf 101716705222823) (lf 14295916691) (lf 16980549845)) (node (lf 12013756563) (lf 3959857203) (lf 977398781112287384) (lf 3260675)) (node (lf 1270064574955216914) (lf 1423171021246464044) (lf 468429893160960036) (lf 1695751)) (node (lf 29139809902627) (lf 3837319128084159971336) (lf 15906726117) (lf 126455112319016))) (node (node (node (lf 7379454313395251101828) (lf 123158724870216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102815948431523) (lf 134704738771093) (lf 17114783927)) (node (lf 117108525670547) (lf 6863008549520194945170) (lf 12839492374438441861196) (lf 3178785)) (node (lf 86321998758028) (lf 1144016572148727966) (lf 135805324288167) (lf 17046757502)) (node (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 69826438324327) (lf 138550008840236)))) (node (node (node (node (lf 1335443) (lf 13893025846) (lf 1335443) (lf 1335443)) (lf 8412526040113757855876) (lf 15906480269) (lf 130857454665904)) (node (node (lf 1695903) (lf 123159530176596) (lf 1695903) (lf 1695903)) (lf 1450159) (lf 9076798002144061472918) (lf 16846250171)) (node (lf 47832446984211) (lf 64874877435926) (lf 9371950412022486253726) (lf 3211601)) (node (lf 1297089471455674384) (lf 97926090784102505085681668) (lf 7047028777) (lf 12080873524))) (node (node (node (lf 13221666949) (lf 125356808634426) (lf 13221666949) (lf 13221666949)) (lf 127005875298467) (lf 123709085524113) (lf 2056439)) (node (node (lf 14027202705) (lf 139653278580836) (lf 14027202705) (lf 14027202705)) (lf 1450159) (lf 6510288921) (lf 17114816735)) (node (lf 396334361072549896) (lf 67624059232283) (lf 15504023779) (lf 11275395112)) (node (lf 2617548835) (lf 56630687899719) (lf 16040960235) (lf 98967321215016))) (node (node (node (lf 40134926016521) (lf 15301640259) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123428) (lf 8043744303020015894674) (lf 16443416757)) (node (lf 29138736029715) (lf 3691405347) (lf 6241869851) (lf 3162383)) (node (lf 120407194837147) (lf 1532063) (lf 130307497435301) (lf 14228185172)) (node (lf 55528894275619) (lf 114912455598217) (lf 139104127639725) (lf 100067101294636))) (node (node (node (lf 112710479126669) (lf 139651399532616) (lf 112710479126669) (lf 112710479126669)) (lf 1053937981860438178) (lf 9002984002601856041108) (lf 1144050110474928310)) (node (lf 117108525703317) (lf 32988906012692) (lf 53332690001951) (lf 3211559)) (node (lf 2214846487) (lf 565315) (lf 9076870068535266394310) (lf 98966247473176)) (node (lf 99517413499043) (lf 1794255) (lf 17114718443) (lf 12080144436)))) (node (node (node (node (lf 1089541) (lf 125356540198966) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 909391) (lf 974899)) (node (node (lf 3288473609) (lf 139652204838996) (lf 3288473609) (lf 3288473609)) (lf 16040452267) (lf 5973401685) (lf 68727732019293)) (node (lf 118207768879251) (lf 9076626847213796245654) (lf 123710025179297) (lf 3178861)) (node (lf 15100813471) (lf 125907840344261) (lf 15638257865) (lf 1597596))) (node (node (node (lf 319495) (lf 13422362691) (lf 319495) (lf 319495)) (lf 1384489) (lf 1728595) (lf 2056419)) (node (lf 1812127763) (lf 1450157) (lf 119311441764505) (lf 1040509)) (node (lf 119309428007049) (lf 12550824091) (lf 15504007331) (lf 12080701492)) (node (lf 11476967587) (lf 127008023060679) (lf 9224444023324234498218) (lf 13087604776))) (node (node (node (lf 110511187370117) (lf 16912449603) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034107016) (lf 51132995510293) (lf 974935)) (node (lf 46730922074117) (lf 12550840499) (lf 14698569883) (lf 3293455)) (node (lf 120409073868947) (lf 2089143) (lf 9003056068993060733092) (lf 15033491552)) (node (lf 29139809902597) (lf 8560226109437932765320) (lf 16980484301) (lf 109962706092076))) (node (node (node (lf 918828891648401540) (lf 14362992726) (lf 918828891648401540) (lf 918828891648401540)) (lf 59927477755949) (lf 4353854988144777773126) (lf 8389615675)) (node (lf 99516339626117) (lf 101716973625493) (lf 105785658228184424664121374) (lf 3244349)) (node (lf 10805829787) (lf 1614019) (lf 9076870068535266164902) (lf 109961363914776)) (node (lf 125905692598437) (lf 1925339) (lf 17114718383) (lf 13893009460))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229502117) (lf 7315497029) (lf 15906709713)) (node (node (lf 9961593105864873607174) (lf 15435874383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062944631225090188) (lf 119311441748167) (lf 17114833147)) (node (lf 7822230220957885309074) (lf 9002839869819446395028) (lf 123710025162911) (lf 3227975)) (node (lf 1302683) (lf 46734412161093) (lf 57731273498665) (lf 123155503644696))) (node (node (node (lf 10000343173) (lf 13087752250) (lf 10000343173) (lf 10000343173)) (lf 88859811120685952352403462) (lf 1712209) (lf 679987)) (node (node (lf 10805715085) (lf 139652339056726) (lf 10805715085) (lf 10805715085)) (lf 26941189365801) (lf 53332287332425) (lf 139105000128748)) (node (lf 6715326495144419672198) (lf 12416622761) (lf 1013431976446263456) (lf 3187075)) (node (lf 15100813469) (lf 125908377247941) (lf 128108474212521) (lf 14362574934))) (node (node (node (lf 1630343) (lf 1695939) (lf 1630343) (lf 1630343)) (lf 468400752277356552) (lf 5839151123) (lf 1728691)) (node (lf 12013707411) (lf 1450129) (lf 123709622493337) (lf 3195139)) (node (lf 7969822190145161576584) (lf 68723570860085) (lf 59930162274341) (lf 1597575)) (node (lf 8338730055520019054755) (lf 40136939708425) (lf 68726792429613) (lf 117659019165736))) (node (node (node (lf 110512261243017) (lf 13893173320) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 119311307530437) (lf 7986667575)) (node (lf 99516071190675) (lf 12282388627) (lf 53332555767885) (lf 3244315)) (node (lf 720662262378037388) (lf 17114292383) (lf 4353927054535982596134) (lf 16912449543)) (node (lf 55528357404677) (lf 745549) (lf 139104127393965) (lf 123156845821996)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (lf 8412526040113757855906) (lf 14027432077) (lf 130857723297968)) (node (node (lf 1302663) (lf 17046683727) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 8191327264458147414166) (lf 17114816747)) (node (lf 30238247673875) (lf 30239992635415) (lf 140202699612319) (lf 3244363)) (node (lf 1826975) (lf 55530236715013) (lf 7047258185) (lf 139648178307096))) (node (node (node (lf 11074117765) (lf 116560715481146) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 15101206733) (lf 2007267)) (node (node (lf 14026940553) (lf 139653010145376) (lf 14026940553) (lf 14026940553)) (lf 11879702701) (lf 48933972287513) (lf 16980541676)) (node (lf 13745439023113) (lf 833265998702641304) (lf 7181475939) (lf 1277959)) (node (lf 15100813457) (lf 8412634141899923931268) (lf 7315742819) (lf 16912711804))) (node (node (node (lf 40134925950981) (lf 14362894422) (lf 40134925950981) (lf 40134925950981)) (lf 97318121824393) (lf 14698602707) (lf 16980549813)) (node (lf 14161240211) (lf 3557187619) (lf 1008925627905540248) (lf 3326211)) (node (lf 1270064576834289691) (lf 1423205656064114732) (lf 486444291670442020) (lf 1105999)) (node (lf 55528088969251) (lf 3837319128084159954952) (lf 16980484331) (lf 138549740404776))) (node (node (node (lf 7379454317793297612932) (lf 125357748158536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 129204227498147) (lf 1098997070630109380) (lf 16577781975)) (node (lf 117110136283283) (lf 1482805) (lf 1826911) (lf 3277089)) (node (lf 87971467526284) (lf 1515697) (lf 131407143526599) (lf 10470227992)) (node (lf 95119098552483) (lf 1695949) (lf 13503516619794991923246) (lf 139649520484396)))) (node (node (node (node (lf 1597587) (lf 116560447045686) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 663631) (lf 129757943038128)) (node (node (lf 1695919) (lf 125358553464916) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 9076798001593970114710) (lf 16846119099)) (node (lf 47832447049751) (lf 531454995955236886) (lf 1843297) (lf 3244381)) (node (lf 10805829789) (lf 97926681079912863791333380) (lf 15638257893) (lf 12215091254))) (node (node (node (lf 13221798021) (lf 126456320278586) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 14027399313) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 138553901154406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686313) (lf 5973286937) (lf 17114783967)) (node (lf 396334361072533512) (lf 549472143847866410) (lf 15772459235) (lf 11543085063)) (node (lf 2886000675) (lf 98530627489893313900199942) (lf 15906726115) (lf 100066832859176))) (node (node (node (lf 40134926082057) (lf 15302418532) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 1744981) (lf 2023543)) (node (lf 46730922074131) (lf 3691405331) (lf 14967070931) (lf 3211535)) (node (lf 102814874558611) (lf 2089147) (lf 9003074085041039229124) (lf 14362001415)) (node (lf 29140078370853) (lf 128107668906181) (lf 16980484325) (lf 102266124582956))) (node (node (node (lf 95118293049477) (lf 14227767375) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064422562) (lf 1098995421161226388) (lf 8523849851)) (node (lf 99516071190661) (lf 29140413874196) (lf 69825498701855) (lf 3244331)) (node (lf 6375612447) (lf 581699) (lf 9076870068535266394278) (lf 102264782405656)) (node (lf 125905692565667) (lf 1925327) (lf 16040943791) (lf 13087703092)))) (node (node (node (node (lf 1409359877) (lf 126456051843126) (lf 1409359877) (lf 1409359877)) (lf 56628540137507) (lf 1712335) (lf 1007715)) (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 1433767) (lf 48934106603545) (lf 8389369917)) (node (lf 118208171548823) (lf 12416639157) (lf 123709958062288) (lf 3244399)) (node (lf 88521223381137) (lf 112713432342661) (lf 15638257833) (lf 13423050824))) (node (node (node (lf 581639) (lf 13423370312) (lf 581639) (lf 581639)) (lf 22542605918217) (lf 5839167571) (lf 2056403)) (node (lf 5570224147) (lf 11879686289) (lf 123709622509769) (lf 8523849825)) (node (lf 6789122479188201341064) (lf 12550758555) (lf 15772442787) (lf 12214255623)) (node (lf 12013838499) (lf 7896134315035445444742) (lf 1941613) (lf 109962437656616))) (node (node (node (lf 110512261111941) (lf 16913031292) (lf 110512261111941) (lf 110512261111941)) (lf 1400875) (lf 414379549934633028) (lf 974903)) (node (lf 46732801155093) (lf 12148170915) (lf 16846119067) (lf 3326223)) (node (lf 837756402579759250) (lf 2089135) (lf 9003074083391570215076) (lf 15301640199)) (node (lf 55528894308389) (lf 8560262138234951729288) (lf 16980484269) (lf 11543371820))) (node (node (node (lf 918828892453707908) (lf 15033172047) (lf 918828892453707908) (lf 918828892453707908)) (lf 59927477723173) (lf 4353854988144777773078) (lf 8523833451)) (node (lf 117108525670533) (lf 134702591025301) (lf 123710025195735) (lf 3350935)) (node (lf 10805829783) (lf 1630403) (lf 9076870067985174806694) (lf 10201194520)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 140203773485287) (lf 116560312827956))))) (node (node (node (node (node (lf 1106053) (lf 138550545711156) (lf 1106053) (lf 1106053)) (lf 125905692565637) (lf 7315628109) (lf 15906709681)) (node (node (lf 1187975) (lf 15436734566) (lf 1187975) (lf 1187975)) (lf 1062946280693858444) (lf 122610110881991) (lf 16980599019)) (node (lf 7822230218758660702340) (lf 1098977826827436180) (lf 140202833862815) (lf 3342663)) (node (lf 14966579355) (lf 55530505183301) (lf 7047274569) (lf 125354526933016))) (node (node (node (lf 11074084997) (lf 109963645616186) (lf 11074084997) (lf 11074084997)) (lf 96218610196643) (lf 53331750363153) (lf 549504032302579762)) (node (node (lf 14026940557) (lf 125359358771296) (lf 14026940557) (lf 14026940557)) (lf 26941055115281) (lf 6510288981) (lf 16980590836)) (node (lf 7896026205551422750854) (lf 12416622745) (lf 123709555343520) (lf 3219847)) (node (lf 10805780625) (lf 125908377182341) (lf 15638012073) (lf 15033663584))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (lf 101716168335525) (lf 14430150867) (lf 9224480056518695862450)) (node (lf 14161191059) (lf 1466419) (lf 119311307448473) (lf 3227907)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 486445941139456068) (lf 13422878792)) (node (lf 1351717) (lf 3837319128084159971396) (lf 59930162339885) (lf 123156577386536))) (node (node (node (lf 6198790635083801870468) (lf 116561655005256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 96218878664867) (lf 117112149942421) (lf 17114783975)) (node (lf 117108257235091) (lf 12550824099) (lf 68725987057749) (lf 3277083)) (node (lf 87971467575444) (lf 17114259631) (lf 4353900032388126785574) (lf 16912539772)) (node (lf 55528894275589) (lf 745551) (lf 9298226494919463764140) (lf 125355869110316)))) (node (node (node (node (lf 1204359) (lf 109963377180726) (lf 1204359) (lf 1204359)) (lf 8412490009117514285188) (lf 15906480325) (lf 1071986469257216176)) (node (node (lf 1433735) (lf 17047347326) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 9076798002144061571222) (lf 17114816731)) (node (lf 30238650343447) (lf 30239925518358) (lf 8265145767599913156766) (lf 3342667)) (node (lf 1318945) (lf 55531042086981) (lf 7047258153) (lf 11275567144))) (node (node (node (lf 13221601413) (lf 117660227125306) (lf 13221601413) (lf 13221601413)) (lf 127005875314855) (lf 14027432081) (lf 2007251)) (node (node (lf 11879587985) (lf 126459138850916) (lf 11879587985) (lf 11879587985)) (lf 11879702697) (lf 5973385241) (lf 2089087)) (node (lf 396334361072549908) (lf 1531963) (lf 6778806307) (lf 1278087)) (node (lf 8264866511433774596240) (lf 8412670172895966150788) (lf 7449960547) (lf 17046929534))) (node (node (node (lf 22541666230281) (lf 15033172035) (lf 22541666230281) (lf 22541666230281)) (lf 128105521160359) (lf 14430134419) (lf 16443547861)) (node (lf 7748434236364146507923) (lf 3557187603) (lf 1008925627771322520) (lf 3350935)) (node (lf 87421711769747) (lf 1532087) (lf 486445941139210276) (lf 1695879)) (node (lf 29140078338083) (lf 114912455614661) (lf 15906726061) (lf 139649252048936))) (node (node (node (lf 86321394720901) (lf 126457259802696) (lf 86321394720901) (lf 86321394720901)) (lf 129205167038635) (lf 972894631594852500) (lf 16577781943)) (node (lf 86321931657349) (lf 33538661720085) (lf 53332690034775) (lf 3178789)) (node (lf 1302559) (lf 1515681) (lf 135805726941383) (lf 92369177608216)) (node (lf 99517145063587) (lf 1794253) (lf 13503584176538449985582) (lf 100067638165556)))) (node (node (node (node (lf 1597603) (lf 117659958689846) (lf 1597603) (lf 1597603)) (lf 30239321546787) (lf 647239) (lf 974947)) (node (node (lf 927837191354318982) (lf 126458065109076) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 1777753) (lf 9372081034554964132026)) (node (lf 84023517438318590189256710) (lf 64874877337622) (lf 53332690051105) (lf 3244383)) (node (lf 10805829785) (lf 97926681115943859833552900) (lf 128108608659657) (lf 12483526714))) (node (node (node (lf 73735) (lf 138550948364346) (lf 73735) (lf 73735)) (lf 8486322024707362447494) (lf 15101206673) (lf 2023635)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 11879686313) (lf 123709622509781) (lf 17114718431)) (node (lf 88520954929301) (lf 549472143847866394) (lf 15369789603) (lf 11543830572)) (node (lf 3615787041520735256611) (lf 98531217785703672605851654) (lf 15906726059) (lf 102265856147496))) (node (node (node (lf 79790579942186610048679940) (lf 15435874371) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118005452542083208) (lf 51132995625029) (lf 1040503)) (node (lf 46732801122323) (lf 3959840803) (lf 16846151899) (lf 3244303)) (node (lf 120407060603027) (lf 1499311) (lf 9003074085041039229092) (lf 14362402902)) (node (lf 24741763391493) (lf 119310502109321) (lf 15906676941) (lf 11543273516))) (node (node (node (lf 112711552966797) (lf 14228774996) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 1098997070629994644) (lf 8389615723)) (node (lf 117108257235077) (lf 32988905898004) (lf 69825364451415) (lf 3244337)) (node (lf 2080595991) (lf 680003) (lf 8781695141208057757862) (lf 10201096216)) (node (lf 125906229436579) (lf 1794243) (lf 17114718439) (lf 109963242962996)))) (node (node (node (node (lf 2483101701) (lf 138550679928886) (lf 2483101701) (lf 2483101701)) (lf 56628540203047) (lf 1695943) (lf 1007699)) (node (node (lf 3288604689) (lf 125358687682646) (lf 3288604689) (lf 3288604689)) (lf 16040452263) (lf 5973401673) (lf 68726792364093)) (node (lf 118209782161559) (lf 101717107974313) (lf 1013431976446263456) (lf 3285391)) (node (lf 10805813401) (lf 125908377215173) (lf 128108608430249) (lf 1278031))) (node (node (node (lf 1122439) (lf 647235) (lf 1122439) (lf 1122439)) (lf 468400752277372964) (lf 6107603027) (lf 2056371)) (node (lf 3025491222364862709779) (lf 11879653521) (lf 123709622509721) (lf 1040481)) (node (lf 7969714099905612644488) (lf 16845856923) (lf 1876069) (lf 12214919222)) (node (lf 11476983971) (lf 8486430125394151096454) (lf 68726792478821) (lf 11274936360))) (node (node (node (lf 92919001391241) (lf 17046683715) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 414379549934632980) (lf 8523800631)) (node (lf 46732801122309) (lf 12148170899) (lf 1126021967331868826) (lf 3178773)) (node (lf 981886983952621714) (lf 2089119) (lf 9003074085041038983332) (lf 15301927012)) (node (lf 55528088969221) (lf 8560262142083443769480) (lf 15906480301) (lf 13892943916))) (node (node (node (lf 647185) (lf 15034081376) (lf 647185) (lf 647185)) (lf 792728653582860428) (lf 4353827965996922093590) (lf 8523833435)) (node (lf 117110136348821) (lf 828761849185206420) (lf 140202833862875) (lf 3178821)) (node (lf 1319071) (lf 1728707) (lf 1908841) (lf 13892780056)) (node (lf 125906229469349) (lf 1679437) (lf 9372022478413690945710) (lf 117659824472116))))) (node (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (lf 125906229436549) (lf 14027432133) (lf 15906513073)) (node (node (lf 1302673) (lf 16912449615) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 122609976533143) (lf 16980599003)) (node (lf 7822230220957885309060) (lf 1098979476296204436) (lf 140202699612375) (lf 3162443)) (node (lf 1302679) (lf 55531042054213) (lf 7047274537) (lf 126454038577176))) (node (node (node (lf 13221568645) (lf 12482895930) (lf 13221568645) (lf 13221568645)) (lf 100616656707747) (lf 12396644407632502292496) (lf 2023669)) (node (node (lf 10805715081) (lf 126458870415456) (lf 10805715081) (lf 10805715081)) (lf 1369121227842879504) (lf 53332287332377) (lf 16980590828)) (node (lf 1253401) (lf 101716973658265) (lf 1859683) (lf 10200743943)) (node (lf 123705863905425) (lf 8412670172896167502018) (lf 1049465172316979368) (lf 15302099044))) (node (node (node (lf 22541666164741) (lf 14228676692) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402149) (lf 14698586323) (lf 16980549861)) (node (lf 10403111059) (lf 3691421747) (lf 123709622395033) (lf 3252619)) (node (lf 1269787) (lf 68723570810925) (lf 486445941139456036) (lf 647175)) (node (lf 24741763391523) (lf 3837319124235667931144) (lf 13429720636300764741676) (lf 125355600674856))) (node (node (node (lf 7379382255801213173892) (lf 117661166649416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082665643) (lf 119311307415701) (lf 17114783959)) (node (lf 99516339626131) (lf 12550824083) (lf 68725718556749) (lf 3326235)) (node (lf 87971467575436) (lf 17114259615) (lf 4353927054535982366758) (lf 17046683655)) (node (lf 88253503491431971867082756) (lf 876623) (lf 1957999) (lf 126455380754476)))) (node (node (node (node (lf 1335431) (lf 12214460470) (lf 1335431) (lf 1335431)) (lf 8412526037914533249156) (lf 13758931085) (lf 130857723101360)) (node (node (lf 1433759) (lf 117661971955796) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 9076770979996205891734) (lf 17114816699)) (node (lf 47832447000599) (lf 64874877435942) (lf 9371954918371161129118) (lf 3178833)) (node (lf 53328528744465) (lf 55531042021381) (lf 57731139051561) (lf 11544002604))) (node (node (node (lf 11074183301) (lf 123157785346106) (lf 11074183301) (lf 11074183301)) (lf 127005338427555) (lf 15101206729) (lf 2007219)) (node (node (lf 14027071633) (lf 138553766936676) (lf 14027071633) (lf 14027071633)) (lf 11879702697) (lf 6510288969) (lf 572024230805094494)) (node (lf 396330512580509704) (lf 67624059232299) (lf 6913024035) (lf 11274616839)) (node (lf 1335331) (lf 1630279) (lf 4501501009324950700074) (lf 94569274638376))) (node (node (node (lf 40133852274697) (lf 15033983072) (lf 40133852274697) (lf 40133852274697)) (lf 6789194545579406164104) (lf 14698569875) (lf 16443547829)) (node (lf 1220629) (lf 3959873587) (lf 1794139) (lf 3211529)) (node (lf 102815008792731) (lf 1532079) (lf 128108474179749) (lf 14227767303)) (node (lf 55528357404707) (lf 119311039013063) (lf 130307900350637) (lf 98967589650476))) (node (node (node (lf 95118293082253) (lf 138551887888456) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022243) (lf 1098997070630109332) (lf 16577650871)) (node (lf 99516339658901) (lf 32988906012708) (lf 69825498701915) (lf 3227941)) (node (lf 2214846491) (lf 12349472928) (lf 135805726941351) (lf 94568200896536)) (node (lf 125905424130211) (lf 1925325) (lf 16040943847) (lf 102266661453876)))) (node (node (node (node (lf 873787397950718084) (lf 123157516910646) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239724216359) (lf 778319) (lf 974931)) (node (node (lf 1187857) (lf 138552693194836) (lf 1187857) (lf 1187857)) (lf 1433771) (lf 48934106603593) (lf 2072701)) (node (lf 84023517546408279781031942) (lf 12416639143) (lf 123710025179345) (lf 3318163)) (node (lf 123705863954585) (lf 117111747322053) (lf 128108608659625) (lf 1278019))) (node (node (node (lf 188423) (lf 139650460008506) (lf 188423) (lf 188423)) (lf 8486322024707295297670) (lf 8265082710607389065360) (lf 2023603)) (node (node (lf 1543675923) (lf 139654889193596) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 119311441764553) (lf 1148555360443678942)) (node (lf 119309428007061) (lf 549471593488007194) (lf 15772475619) (lf 12080021511)) (node (lf 11208532131) (lf 98531217821735768159698950) (lf 16040943787) (lf 11274838056))) (node (node (node (lf 92919001325701) (lf 15436636262) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123400) (lf 46734814781461) (lf 974951)) (node (lf 29138736029701) (lf 12282405043) (lf 14967070875) (lf 3260687)) (node (lf 120409073885339) (lf 1499295) (lf 8707908163813707907236) (lf 15033171975)) (node (lf 55528357437477) (lf 8560262142083443769540) (lf 15906676909) (lf 13087637548))) (node (node (node (lf 918820095555379332) (lf 14362001487) (lf 918820095555379332) (lf 918820095555379332)) (lf 33538393350181) (lf 1761367) (lf 8389615707)) (node (lf 117110136316053) (lf 101716973740181) (lf 69825364418591) (lf 3309873)) (node (lf 6375596055) (lf 811075) (lf 9076843046387410583718) (lf 13087473688)) (node (lf 99517413531813) (lf 1925315) (lf 16040911023) (lf 12080242740)))) (node (node (node (node (lf 2483200005) (lf 139650191573046) (lf 2483200005) (lf 2483200005)) (lf 88858040197222780681601030) (lf 1827023) (lf 811091)) (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 1958063) (lf 48934106505241) (lf 563017030879117372)) (node (lf 100615985488019) (lf 12416639145) (lf 123709958062240) (lf 3309935)) (node (lf 123705863938201) (lf 117111478853765) (lf 15638241481) (lf 1695900))) (node (node (node (lf 1237127) (lf 1695811) (lf 1237127) (lf 1237127)) (lf 468396903785332744) (lf 5704933395) (lf 1859795)) (node (lf 10134659219) (lf 1450153) (lf 119311441666201) (lf 1024097)) (node (lf 7969822190145161576596) (lf 1126002723126591642) (lf 59930162520133) (lf 12482723847)) (node (lf 12013854883) (lf 8486466157489704943750) (lf 59930565189677) (lf 13892911144))) (node (node (node (lf 110511187435657) (lf 17047249022) (lf 110511187435657) (lf 110511187435657)) (lf 32438613270563) (lf 396363501956268052) (lf 7986798679)) (node (lf 10182981044251920580612) (lf 12550856883) (lf 53332555817045) (lf 3277079)) (node (lf 86322065875085) (lf 17114292407) (lf 1892455) (lf 15435874311)) (node (lf 29140078338053) (lf 8560262142083443753096) (lf 139104127590573) (lf 116559775957036))) (node (node (node (lf 647199) (lf 15301640271) (lf 647199) (lf 647199)) (lf 1062946280693907620) (lf 4353854988144777674774) (lf 8523833403)) (node (lf 117110136283269) (lf 1098979476296319140) (lf 123710025195679) (lf 3342661)) (node (lf 14966595743) (lf 1859779) (lf 7047274597) (lf 116558433779736)) (node (lf 125905424130181) (lf 5436448837) (lf 16040960209) (lf 123157382692916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc4245cc39d08d5 0x5a45dc47b0c46 0x1afc43743f787ee 0x22fe194836e917b) (w 0x1b2e00186cd0d95 0x230621a82c10c21 0x95c12c81b7046d 0x1b14390870a9187)) (q (w 0x1a92462c00307d2 0x174c35048c78c4e 0x232e16382f09193 0xbba466c44b0925) (w 0x1b1c36248cf8592 0x1b4a363c0030d8b 0xc04186c30e4a 0x1c008820c91a3))) (q (q (w 0x23560eb854691a7 0x10d429048d78a52 0xa040dc827291b3 0xb2417848db850a) (w 0x237e0ed82ee91bb 0x1552470c5d70aa9 0x230a471c5d70406 0xd7415f809500ba)) (q (w 0x86418748c38652 0x239e2dd869e91cb 0x23a60cc81ab0129 0xbba475c1bd046d) (w 0x23be1a388ed83c2 0xbba478c06f0165 0x1b3436d48f383a6 0xdba366c7050106)))) (q (q (q (w 0x3f418246db814e 0x230e1ac88c291eb 0xbfa47bc58710d9 0x112423748f985b2) (w 0x111424448fb81ca 0x219e250886691fb 0x137247fc2190ac5 0x111424649018306)) (q (w 0x60406381229207 0x14c42cb8572920b 0x24263448644920f 0xc02485c1470669) (w 0x123a486c2dd01d6 0x1a0c351490f888a 0x18fc23185589223 0x1b4c392870888c7))) (q (q (w 0x1842489c08307d2 0x194444b4915857e 0xafc30549178c96 0x208c3a080169233) (w 0x246e07280169047 0x11aa48ec42f0a49 0x10bc1ee491f8c7e 0x211e42380169243)) (q (w 0x94a491c1f70fc9 0xc02492c1f90b46 0x24a616e892781c6 0x1232495c64b0601) (w 0x10bc309492d8cce 0x24c62eb82b9125f 0x1264499c43b08bd 0x14d448d8470926b))))) (q (q (q (q (w 0x4f248dc64d0c7e 0x111c23749378352 0x24ee16d82fe9273 0x25249ec1ed05fd) (w 0x5f404a42ad855a 0xd4404a493f8522 0x250e16382f29283 0x5c1bc837b07b5)) (q (w 0x14a42bf8548928b 0x25261128252928f 0x252e326839d0ab1 0x25361dc866b091d) (w 0x1a824a7c64b05fd 0x16ec3504951881a 0x25562e9855492a7 0x192c4abc1f105fd))) (q (q (w 0x256e0f8830492b3 0x2524aec5310aa5 0xabc12b495f852e 0x258e134827e92c3) (w 0x259612b81b704b1 0x259e1ad835d0129 0x25a621784c70a49 0x1924352496b833e)) (q (w 0x25be34383fa92db 0x257a4b8c63f08dd 0x25024afc33f02fa 0x1a3c45b4941869e) (w 0x111423749738d12 0xcfa4bac0f10c92 0x1394230497784d2 0xd841b1809492f3)))) (q (q (q (w 0x20241a087d086c3 0x25ee15f836e86c7 0x1552384c70907d1 0xe742a9497d8a6a) (w 0x260614d825692ff 0x1a9e35386290d55 0xcca4c1c65d0621 0x188c22f49858cfe)) (q (w 0x261e06d84ab05e2 0x26e1e3809b0789 0x15124c4c43b08f5 0x25ba2d6c5a90b5a) (w 0x1a944b7c5cb0bb2 0x14a42a3498b8d4e 0x2b41498094931b 0x263e21980948527))) (q (q (w 0x264616182b10129 0x264e2fa822d0ae5 0x154a4cac0f508e1 0x14924cbc5c90a66) (w 0x13f435b49998352 0x26762e586089337 0x2642464c6471191 0x17d4308899f86ba)) (q (w 0x7fc1d285589343 0x16542ac49a38c9a 0x11ca4d2c531073a 0xe8c23549a7888e) (w 0x1b0439186dc9353 0x95206fc00301be 0xc9447c46dd83fe 0xd1c17749ab8c9e)))))) (q (q (q (q (q (w 0x82c0048210935b 0x84606d82f48417 0x26be10c8589047d 0x26c62c182190479) (w 0xc4a232c4650751 0xc1a4d9c0370072 0x94217ec2fd0c5e 0x198447243078b2e)) (q (w 0xee42ca857691cb 0xea24dac5310cd6 0x15542ac840d004e 0x26de4d181ff04aa) (w 0x26e61a082c911e5 0x26ee34f861b0a8d 0x1a824dec3a10ab1 0x4ba4dfc6470c72))) (q (q (w 0x5724e0c0530966 0x12dc23549c38302 0x85c18749c5872e 0x27261d1855a938f) (w 0x184a4e5c5a50c25 0x10440b549cd857e 0x25ba4e7c19d0d4e 0x1aac341885f111a)) (q (w 0x36c17946ab8c52 0x274603a816a92df 0x5924e9c5970aa9 0x168c2aa49d582ba) (w 0x22d24ebc6390c52 0x14c09949d98cae 0x27761c3846093b7 0x27724efc3871265)))) (q (q (q (w 0x187c22f49e18946 0x31c4e149e38a92 0x2796109823c9387 0x151228ac5150259) (w 0x10ec22d49e78a52 0x1c2e38583e893d3 0xc624f5c65b103d 0x164c2aa41218242)) (q (w 0x27be101830493db 0x27c60fe832305fd 0x27ce1cc859f0aa5 0x5724fac43b08b9) (w 0x3f418049f7830a 0x27ee294856093f3 0x252369c6d30105 0x1592155c2b70556))) (q (q (w 0x198c18849fd8762 0x188c22e49ff821e 0xe1c4f34a0185e6 0x280e1a188dc93cf) (w 0x2342502c1db1285 0x26b2503c10d0216 0x193c4f849ad858e 0x187630e845c93e3)) (q (w 0x11d2504c4e508b9 0x11c2236c46d0c5a 0x11d632883030c86 0xc4a505c4250791) (w 0xb641824a0d858e 0x1c3638683e8941f 0x132a508c32305f9 0x284e239846d088a))))) (q (q (q (q (w 0x123c248844b0a1d 0x18ec31686a48a1f 0x19942fa8570942b 0x2866085812e942f) (w 0xa50dc10f025d 0x5aa50ec7230d82 0x95a50fc06f0336 0x15ca510c2c100c2)) (q (w 0x189c315822b0bee 0x28960a981649447 0x289e0f5826904f9 0x285a514c7410129) (w 0x16c36e4a2b8a62 0x28b615e836e8dbb 0x155a517c43b08f9 0x18422aec55d0c56))) (q (q (w 0x25ea518c4210836 0xd9c04a497b8652 0xaf4156436586ca 0xd9e16382ee855b) (w 0x23dc3dd4a3383a6 0x16442c287c891ef 0x74c3e348f791ee 0x23944424a3583c2)) (q (w 0x25251bc8110f7e 0x276251cc35706aa 0x61c04a49d98caa 0x28f62d0855c9477) (w 0x155e0fc85310aad 0x123251fc213061d 0x115c2a44a418232 0xe042ae4a438c3e)))) (q (q (q (w 0x291e0ed82f2948b 0x183a46fc2c711bd 0x1842524c5f10b9a 0xeb2525c5990bea) (w 0x177430743ad86f2 0x293e15c836e949b 0x23c2528c2c7061d 0x196c40a48f18866)) (q (w 0xb1c47248158cb2 0x2916522846094a7 0x1e0a52ac1db0fc9 0x27aa52bc4a5095a) (w 0x1c7436b49eb8caa 0x122c31a84908daf 0x22404383688917 0x175c0fc855c8923))) (q (q (w 0x1b4439186e894b3 0x17d43054a5b8106 0x297e2eb855c94bb 0x15ea530ca4308b5) (w 0xcac1b74a638c4e 0x299e06d88ca94cb 0x1faa534c3430f29 0x10d43074a6b8d72)) (q (w 0x20a45144a6d8586 0x29be08e848a9453 0x9f2538c6b90f59 0x1b143714a738676) (w 0x23c2362c1490006 0x12ec28d46e380be 0xbca478c501085e 0x29de2a38a758c42))))))) (q (q (q (q (q (q (w 0x1c1c39187190b8d 0x1c8c37643e987d2 0x7a600181e90d82 0xa022e3c6210a8d) (w 0x18e42b946c18bba 0x1c1e06d82f08ddb 0x1532056c0ad127d 0xe1c1e24719870e)) (q (w 0x29e64858164927f 0x8fa53dca03019e 0xe1c1e34a7d8432 0x1b0e361800294ff) (w 0x20a540c10f0625 0x43c23d46d78dae 0xee42b84a838876 0x140428f4a858cd6))) (q (q (w 0x20cc2c28824950f 0x2a2e29485629513 0x1aa482c03f1209 0xdec1de406b807a) (w 0x17f621085fc877b 0xefa1ddc37b0775 0x107c28643bf86f6 0x144620f85108a1b)) (q (w 0xe9a1d5c3790755 0xdf422843a786f2 0x8de020823688a3 0x8d2119c0410465) (w 0xa5447542358082 0x48e01f812291d7 0x10da092c03f0249 0xf403344378836)))) (q (q (q (w 0x19601e806480cf 0xea2034c03d00d1 0x194448643a986f2 0x256616d8958921b) (w 0x26924d3c649134d 0x108414949a58c9a 0x288e2cd8a228527 0x452471c64f11c5)) (q (w 0xdc08b4115806e 0x109e2098426822f 0xed21d9c03b0765 0xec1db43b58076) (w 0x15601a8054876f 0xe521c8c3710721 0x105c27c439586e2 0x17ae20c85ea89f3))) (q (q (w 0x17b21c9c3710725 0xe411045ed8832 0x87e01c821e8443 0x24c2111c0390445) (w 0xb3c4c149318b3e 0x256e16d895a9307 0x11924c6c57f1319 0x6a44b4446586f2)) (q (w 0x155e2cb855692d3 0x2a0a510c5a51441 0x160c46b4a838936 0x246e1bf891a91af) (w 0x27d24c5c3791315 0x2c4db4a8d8932 0x281e01b8a06936f 0x20a001c6c90005))))) (q (q (q (q (w 0x1b4404146c98daa 0x20e36c80828da3 0x1b4236ac7230dc1 0x1c9436146d18e46) (w 0x1b6639287088d87 0x1bba370c7210e05 0x1c7400146ef8e42 0x20e38b80828007)) (q (w 0x5a373c6fb0dcd 0xde400b437f86fe 0xdf61be801686f3 0x5a1bdc37b002d) (w 0x210400b43f587ea 0x1c0e42180168df7 0x5a384c83b002d 0x1ee400b47178fae))) (q (q (w 0x1c8642f80168e3b 0x5a391c853002d 0x215c00b47258f32 0x1ee642580168f33) (w 0x5a3ebc7f3002d 0x1ddc00b47f39016 0x202e42d80168eef 0xfea00bc84f002d)) (q (w 0x2c1fd40138026 0x5600a83fa8017 0xeca1fdc74307f5 0xdcc1da43b386e6) (w 0xede1b983b6876b 0xed21d9c4150765 0x10541db43b5882a 0x1c0e3a68702876f)))) (q (q (q (w 0xeea1dec41d0779 0x10741df43bb883a 0x1d0e02088ea877f 0x1bea1bdc04306f5) (w 0x1d341fd46fb8e96 0x1196018846487f7 0x1c5a384c7450e11 0x1cc438e47178e6a)) (q (w 0x1c863b487208e3b 0x1c92391c75d0e45 0x1d843cc47258e5a 0x1d2e3aa87b88e5b) (w 0x1f5a3a6c751108d 0x1cf43f947518e72 0x1dde39487768f33 0x5a3dcc7651015))) (q (q (w 0x198c54140178eb2 0x1f5e1ad88c28eb3 0x175c00a800b041d 0x83e140827d0b9a) (w 0x1d323f9c37908e5 0x5641fa480b8026 0x15d431985789077 0x210616383108aeb)) (q (w 0x210e3c681db0f4d 0x211e317864308e5 0x156a425c2e5067d 0xadc4a0484f8c9a) (w 0x27641188720856f 0x103423948538caa 0xb2c16686c690af 0x217e32688b890b7)))))) (q (q (q (q (q (w 0x22e602f84330165 0x230e17382e507e9 0x23ae32685330c89 0x122c246866b0779) (w 0x12c425787789507 0x1e0c2598868951f 0x12cc3c04a91951e 0x219c3bc4a93893a)) (q (w 0x12cc43848679526 0x1a4c26e4a938f16 0x218c257887c952b 0x25c63158970952f) (w 0x11ba54cc4350a49 0x9f254dc6290c76 0x31c0924a9d80de 0x16343e240c78302))) (q (q (w 0x17ec2b84a9f914a 0x19741874aa18cca 0x2a960eb82429547 0x15642aa840d0751) (w 0x105436683b6954f 0x8540e3823e8d9b 0xe261c484609553 0x2aae10b8215140d)) (q (w 0x1c92405c0151015 0x208a556c0150026 0x178c557c0150026 0x1a9435386850d0e) (w 0x5400987769563 0x260c555830e9567 0x1c5a32ec65d059e 0x57255ac013002a)))) (q (q (q (w 0x2ade0b5816701ce 0x1a1434385e30015 0x29fa55cc6a50d4e 0x39c1804a7f8b1e) (w 0x2ae45584abb85ba 0x2ae616d87b89563 0x2ac24abc2db12ad 0x1d644164ab19052)) (q (w 0x4c0058750957b 0x17643438abf802a 0x1fe435386a50b96 0x2b0e21f845c9583) (w 0x2ad2562c0130e45 0x1f742ec8ab58016 0x10fc08580bc958f 0x2b26023823e817b))) (q (q (w 0x13be27784f31225 0x1a9a279c5bb0d4d 0x62c26e4acb8bb6 0x2c5574acd8306) (w 0x163c1c389e2955f 0x160c2948564959f 0x1522568c6610432 0xe042a44ad3870e)) (q (w 0x26f610389bc95ab 0x5400580130f31 0x1fe455f4ad79022 0x2b662dd88d4957f) (w 0x2b6e01b8035025d 0x295256ec42b0c25 0x2c5564a5583a6 0xdbc1ab82aa955b))))) (q (q (q (q (w 0x202e005880a95bf 0x8f429382130ae5 0x16542a94ae18a8e 0x137c22e4ae38732) (w 0xd5c4c84ae5887a 0x54009871c95cf 0x80417e4ae98016 0x2bb634286a895d7)) (q (w 0x1b0a574c7bf15d1 0x1892577c45f071e 0xb540e5852d1486 0x296e52d819095e3) (w 0x117a579c6c30de1 0x118257ac45d0802 0xdfc32244038806 0x11c0994af786fa))) (q (q (w 0xb5c18d830095f3 0x2bf6297856495f7 0x1dda57fc053047d 0x2aca580c0e701f2) (w 0x2ace3be86850d0e 0x2c0e16b831b05fd 0x29da582c1cb0a8d 0x196c3f64b0783b6)) (q (w 0x178c2e88abe9613 0xb243834b0b8f9e 0x2c3e32586a4961b 0x1482588c5d30fc9) (w 0x19644c44b13885e 0x2c562e988009313 0x176400a800b1589 0x10ac2904ac59102)))) (q (q (q (w 0x2c661528242962f 0x1a1c562c5d31589 0x17643534b1b8d0a 0x1df40058ab2963b) (w 0x1764559c6870d0a 0x202e43a880a963f 0x5400580130f71 0xb3c19a4b219112)) (q (w 0x2c9632788ae9647 0x1482593c5350ab5 0x2aac1884b298a02 0x2b9c1b74b2b861e) (w 0xd045864ae78636 0x2cbe2258644965b 0x21fc428875b1225 0x2c162968b049663))) (q (q (w 0x1e6239dc9b30e75 0x14c1e449b385ba 0x39c07c80169667 0x12cc4324b358f4a) (w 0x2ce602983c6966f 0xa9a59dc43d08b5 0xb3c47246f78dee 0x2cfe1678336967b)) (q (w 0x2d061c781dd13c5 0x2d0e17e81c50a99 0x2d16385852d0d8d 0x2d1e2f8868b0d6d) (w 0x2d26167810d0621 0x271a5a5c8d912cd 0xa2411e49c7859e 0x10fc3124b4d851a)))))))) (q (q (q (q (q (q (q (w 0x3e4073874c969f 0x2d4e2f9860e96a3 0xd642808abd1011 0x14ac46a4abd89d6) (w 0x1d0455e8b4a96ab 0x10fc22f4abd9052 0x238e29888e29697 0x2d5e21784bb0a49)) (q (w 0x2d6645588711146 0x5aa5adc0cf1269 0xf343044b5d80f2 0x2d86207816a96bf) (w 0x2d8e2ea85c9155d 0x27d25b2c4a71411 0x126c49949f58936 0x1e6c07c87089267))) (q (q (w 0x2da6103871696cf 0xbf416e82db0406 0x187c22d4b6b8602 0x2db61c3858f0a8a) (w 0x23525b7c29d0465 0x18fc2384b718b86 0x140447e4b738c56 0xe745b9855896eb)) (q (w 0x10b45264b738c9a 0x43c18a4a4d8576 0xb4416986c296ef 0xb84171837896f3) (w 0x2df613781c296f7 0x2dfe22084431189 0x147a5aac5bf16a9 0x10ac2924b8189fa)))) (q (q (q (w 0x2e1601883aa9707 0x2e262358b8788de 0x48a5c5c42f07bd 0x76c2a44b8d82f6) (w 0x40253ac1db14ea 0x7dc47c4b8f805e 0x2e460de827091f3 0x2e425c9c1e505e5)) (q (w 0x19e440e4b91852a 0xe941bc4b959012 0x2e662628470972f 0x23225cdc1fd1421) (w 0x190c2374b9d8d56 0x2e862988576973f 0x11d416e82db172d 0x18e42a94b978606))) (q (q (w 0x2e8e2e986a31316 0x29d25d2c6870d49 0x8645404a7581b6 0x2ea60d08a2c974f) (w 0x40e0818007020d 0x172c2ec8ba5155d 0x1f4a083c8290d4e 0x1b2c37f4ab19562)) (q (w 0x2eae1d88560974b 0x26525d6c0330751 0x14dc3224995873e 0x2ec6222846a975f) (w 0x154a5d9c43b08f1 0xfb41d54bb58702 0x2eb65d68552976f 0x143a5dcc1f7129d))))) (q (q (q (q (w 0x48a287c48b0316 0x123c2448189017e 0x2ef610985669777 0xa1413e85b504e5) (w 0x8c0178254977f 0x2f0e1c38a749783 0x244a5e2c5c705dd 0x8da276c4f109da)) (q (w 0x2aba278c5310a6a 0x3643614bc78bba 0x3f42374bc981a6 0x16f40e588c49797) (w 0x2f3e311847c979b 0x14e45e8c29b0465 0x2f4e2fa8a170af2 0x1202369cb790da5))) (q (q (w 0x120608789ff0c46 0x2f5616d82dd1045 0x11345ebc1870245 0x122e28084890916) (w 0xec423e86230625 0x2f66330810f093e 0x184c10284070751 0xae42eb85530aaa)) (q (w 0x85c10a88d097b7 0x2f761ad88e891a3 0x182a5efc3b108fd 0x23a446c4be1856a) (w 0x20225f1c35b12ce 0xe1c4c34be586b2 0x1e540d18abc930f 0x1ae441b86bf105e)))) (q (q (q (w 0x164c4728832957b 0x1ed446f82c71062 0xc9419488090fde 0x6a41b74be78642) (w 0x20bc55e877317ce 0x29245e34abd8d7e 0x267c55e4bc79052 0x1ae441b88290e82)) (q (w 0x17e44748520957b 0x20bc41487410c22 0x2f9e35c88370d7e 0x2f9c5f4c43512cd) (w 0x1afc41788290e82 0x2f9e55e86b9106e 0x2fae414874117d1 0x20cc5f6c3b108f1))) (q (q (w 0x1d044128beb1342 0x126432c84eb1052 0x2fae280882d0876 0x15fc2948b710f69) (w 0x17541ec883100c2 0x2abc04a87d3081a 0xefc2f885f9178e 0x292c30886131066)) (q (w 0x13f42808beb085e 0x20a43a08be70a0a 0x1ae441b86bf105e 0x20a43a0899f157a) (w 0x146a55ec6b9106e 0x12d447e83bd085e 0x1f4a5f3c6670a02 0x2f1c3da883111ae)))))) (q (q (q (q (q (w 0x184430785a50b3e 0x13f447489910bf2 0x10bc28d85250a0a 0x20dc55e882b0982) (w 0x20a435f882f0d72 0x108c3084beb8e82 0x8ec3e983c90572 0x26342d38b710aca)) (q (w 0x209432b853d0a52 0x2fbe11c855f1512 0x2f7627e8bdd0a41 0x183a5b1c82916c5) (w 0x1d045ee8b63133e 0x20c45f48b639052 0x20941d8849d17de 0x20dc2af8be7105a))) (q (q (w 0x20a435f882f0d72 0x8645f24bef8e82 0x195c5f785e70ace 0x20b441283b11512) (w 0x1ae441b855f17ce 0x2f963a086bf105e 0x108c2ff8bb50789 0x13ac32685a10a42)) (q (w 0x187c29484791062 0x17e42b088e90a4e 0x127454486570bce 0x2f9c41688250762) (w 0x20bc35c88370abe 0x1ed43a088290d7e 0x2af44158beb17ca 0x20a43a08be2976b)))) (q (q (q (w 0x1ae441b86bf105e 0x120407b877297c7 0x1bc4328821f08e6 0x6c40f086c30fde) (w 0x26343e983810716 0x183c4188bc70a8a 0xafc39f882116c6 0xa3422184390f6a)) (q (w 0x11e430f85610aca 0x20b424e86570762 0x2fa43a0855f17ce 0x2ed45f184eb09fa) (w 0x2fac4128a8917ca 0x20dc55e882b0abe 0x20a435f882f0d72 0x2344187421f8e82))) (q (q (w 0x44408986210716 0x127445d85470a9a 0x209c2758501105a 0x236432d873f1042) (w 0x20943da87d303ae 0x15f42cd8831178e 0x2f745b1860f1496 0x23a404b84351342)) (q (w 0xd6c4b388091322 0x20cc2fa835906ba 0x20bc4148741043e 0x87e35c88370d7e) (w 0x183c146c6b511b1 0x259c4c888e9086a 0x20a43a0835d06b6 0x54426e44818b76))))) (q (q (q (q (w 0x208610c85668e83 0x1ae441b8481043d 0x1ada10fc6bf105e 0x12062fa86650316) (w 0x1ada4bfc64d12fd 0x164c51549a18a02 0x2a260ce88be9457 0x263e5258481131d)) (q (w 0xea255ec6471745 0xa14016864d081e 0x175c0fc85570aaa 0x2dbc54245578a62) (w 0x2525b1c531136a 0x19240834ba38326 0x17bc29b8572820f 0xafc1918250976b))) (q (q (w 0x17bc29b8a84978f 0x2e8e0d08ba297bb 0x154a471c59311c5 0x2f8e2c985310c8e) (w 0x15225f2c1d10d8d 0x1a825f3c2ef0c42 0x5ec0a046a18c92 0x1bf41c84be9828a)) (q (w 0xd6c4c74391943a 0x1bf634184811322 0x28761c384a913c5 0x2fae525843312cd) (w 0x47433784b9121d 0x2fc615e8a3897df 0x15125a2c52b1689 0xbca5f9c45f0c3e)))) (q (q (q (w 0x2fd60ed82cd01a2 0x247247ac65111e9 0xba457b491d8982 0xba6009800b07f6) (w 0x13725fbc1d30f65 0xba25fcc44f0182 0x199c46642e9802a 0xfd43a5837b007e)) (q (w 0xb741928926919b 0x193c0fa893a924f 0x1a343338b2e9277 0x2440498368965f) (w 0xa5c14d81c28123 0x16741dc85788127 0x1e7c55645798cd6 0x7bc1bd85768f3f))) (q (q (w 0x482556c53103fe 0x2a412a412185c6 0x163c5e14bfb84a2 0x2ff6170837a9787) (w 0x50a5ffc0270759 0x15ea600c13f0046 0x11ba601c5370bde 0x18e42ad4c05896a)) (q (w 0x191c2e9898b0d46 0x52434083349317 0x1b9636b86e51226 0x1ada603c5b10bf9) (w 0x95a604c421083e 0xde2605c03d0082 0x3036237846b01d6 0x2552607c3b907b5))))))) (q (q (q (q (q (q (w 0x39c3d3495583fa 0xb6c49e4c118e46 0x7b40fd8720927b 0x95c0308a389827) (w 0xd143e74c0b9816 0xd043f44c158686 0xc6260acc15100a 0x18fc2394c17845a)) (q (w 0x95a60cc9a301f6 0xc6260dc251004a 0x306260ec03f0082 0x7ec1be4c19874a) (w 0x190c1814c1f83da 0x1432610c449183e 0x2e8a611c6b70316 0x3042612c36f06b6))) (q (q (w 0x10da608c7a701f2 0x182c3088409015e 0xe141c588c4984f 0x30ae21283ca9853) (w 0x27f62c0852913f9 0x16ba616c15302d1 0x14c411b426184c2 0xc412c8559051e)) (q (w 0x16be00480231782 0x30be5fd806704a9 0xf121ddc0430775 0x165c5d04c318702) (w 0x30ce5d48a389743 0x302e116859d1815 0x302a36ec5a30db9 0xe1c22f4c0b97e2)))) (q (q (q (w 0x8b43368ba0986b 0x18cc3138554986f 0xcfc1a782708c67 0x441fc86891873) (w 0x30e261dc15905ce 0x564173801107f2 0xcfc0dc827082b3 0x17443534271869e)) (q (w 0x14a42c08546987b 0x540098720987f 0x7942a44c41911a 0x8645ec4c438716) (w 0x1960558064988b 0x492623c26d067d 0x7ec1814c4997d2 0x16045694c4b81e6))) (q (q (w 0x11c3694ad38a52 0x2c62046d3809a 0x54c3904c41911a 0x31360b5816500e6) (w 0xefa1dec0430779 0xb645ea43bf8086 0x2abe4148aae97ab 0x2a8255ac7dd1569)) (q (w 0x176c5884aa18a6e 0x2c060778b009623 0x2f8a5a8c0fd16a1 0x16645ee4be38ba6) (w 0x486337812097bb 0x2b1a429c85313d5 0xec3664c4f8bb6 0x1b3624c89888077))))) (q (q (q (q (w 0x2b8a4c4c5d513e5 0xb945be49f38a62 0x2dae3278b6a95c7 0x26824f6c53113d9) (w 0x192460249a18cce 0x279e2c089e696fb 0x2f20acc69302b1 0x16545b140bd85a6)) (q (w 0x30163268c1896c7 0x26da556c5971559 0x19345cb46dd8dba 0xdd61ba8b7e936f) (w 0xe425bfc66517a5 0x164c2ab439186e2 0x2e5e18f8c328aaf 0x302a5e9c6511819))) (q (q (w 0x105c2774c0b863e 0x2dde3318b7689df 0x22ea468c03911a1 0x105c27648bb8cc6) (w 0x30361b88c2889db 0x15d201ac0350da5 0x2b8a369c41d0842 0x11145be4ae38a76)) (q (w 0x2f606980bc96fb 0x4ea2abc2b50aad 0x16e260cc32900ba 0x30a613685cd0bde) (w 0x30ce2ee85cd1641 0x1ee2552c58f1549 0x147a628c1f10402 0x2c82629c501097a)))) (q (q (q (w 0x8ca62ac5d50b92 0x15c429c835906b6 0x4c262bc6650aea 0x160c5b84c5980a6) (w 0x1b5c36f811698b7 0x29062268a40822f 0xdbc14880a91475 0x172c56b4a3b807a)) (q (w 0x1a943178c3898bb 0x17642e58ad702ae 0x2456586a70d12 0x317e3438b0e9873) (w 0x172c1b18ad70fda 0x30e435385db0bb2 0x318e35f881698c3 0x1cc13e8297177d))) (q (q (w 0x1f443f682b90402 0x2440483450686 0x9f2630cc61103a 0x1afc40e4c6584ce) (w 0x31a61b188ce98cf 0x212a635c5c90aa9 0x1ae440f484b8d22 0x23ba637c81d18db)) (q (w 0x267c1b74c718592 0x1c7e041871e933f 0x63e0c7804d0261 0x26424d9c2db1365) (w 0x31ce612899f0326 0x59263ac5cb0d4d 0xb2419a4c778306 0x136c6378b0f0fda)))))) (q (q (q (q (q (w 0x20240ae8c610cfe 0x31dc4b38941103e 0x1cf44088079000e 0x31860b2814702d6) (w 0x264404a829f0c1d 0xc1263bc73d1022 0x14846314c7983ea 0x10440b28c77030a)) (q (w 0x20740b58c610816 0x31840b584110d4e 0x31de0ab816698c3 0x31ee39e88111281) (w 0x31b263ec0cf1405 0x204439e8c6d92ce 0xb240f082f298ff 0x2b5c3438b0f0fda))) (q (q (w 0x31d42e985d91032 0x202463f881d0d4e 0x1f4463080cf18f6 0x31ee2c68a7698c3) (w 0x30ec0828a890f66 0x33c35684911872 0x78463082c30b76 0x20643e88b0f0fda)) (q (w 0x1a1c35286490ba6 0x31d435385d915ae 0xe1c2548bf29873 0xbd263fc58b1877) (w 0x30e440f835306c6 0x1a1c58787ed03c2 0x174c2ec881915ae 0x33c3e886a718ea)))) (q (q (q (w 0x17242f8860e9873 0xd4c50188089903 0x320e61c881d019e 0x1fb46418c3918dd) (w 0x1c42d98ad698df 0x114455b860f0c8a 0x1acc35884fd0d6a 0x205c46c84350a02)) (q (w 0x1ae440f83530d7e 0x3f407389b305f6 0xb0c0438c6f01f2 0xdbc61c881d18c2) (w 0x124217dcc610586 0x207463a8ad702ae 0x1c40b286ad0d72 0x114663082fb02d6))) (q (q (w 0x20643f681e118d1 0x1f443558b9d161e 0xd4c63385b39012 0x59426b8521102e) (w 0x318417d816b014a 0xcd261cc451103e 0xc8c3d981d70b8e 0x16ec2be8c710fda)) (q (w 0x320430786111032 0xd1461c8ad70be2 0x20242d9881d172a 0x114440f8c7306a6) (w 0x59403880a5028e 0x318416182fb02d6 0x1c639e88110fa2 0x2adc26b88d918c5))))) (q (q (q (q (w 0x20440c18c6d00de 0x1c4565881d0e7a 0x11460378c6c85f7 0x1cf440882fb02ce) (w 0xbee0388acb103a 0x1fb2228c45102d5 0x2b2c40e82fb18fa 0x2044228880900e2)) (q (w 0x1c4565881d0e7a 0x114635c881c85f7 0xd4c40f80711596 0x1024305407185f6) (w 0xe9442342fb8c22 0x68c35e88168b67 0x68439e8967103e 0x1a92038c81100e2))) (q (q (w 0x71417e4ab78d56 0x88a5cac0cf15af 0x34c56142238de2 0x2b0e06c8b408de3) (w 0x156c2aa85a30751 0x156e31f862d088e 0x2d060b3806f12cd 0x55c34988c312ed)) (q (w 0x5a4051807892ef 0x1445054c3982ca 0x282e0f888f480a3 0x83e14085dd041d) (w 0x31862f185d10029 0x212c04981830129 0x2a7403a80150a76 0x25dc17281eb144e)))) (q (q (q (w 0x24e134800f0012 0x7ae007806f1281 0x27fa62cc10f18b1 0x17844e44c63858e) (w 0x24c10745e183e6 0x3c00489770556 0x9a419f818303d6 0x1a244b6409385ca)) (q (w 0x59c19e8092841f 0xcf60e285468127 0x2726140827d0b76 0x319e3108615061d) (w 0x31a63e0858d1125 0xc3618a86190619 0xc5645681db1005 0x52636c0ef05f9))) (q (q (w 0x3c00489770b9a 0x31bc155828098df 0x7ac00a884b029e 0x3c004897704d2) (w 0x7ac0f880929097 0xa0a049c00f015a 0x9a40f580930bba 0x7ac36040939096)) (q (w 0x24e049884b04d2 0x2b6191864b1279 0x2a8a0f5c1a30a41 0x1ae44464283859e) (w 0xb4c08583128d83 0x168415f8a309097 0x78458787f892ef 0x2a8e34485bb131a))))))))) (q (q (q (q (q (q (q (q (w 0x1b4a637c1e11319 0x26344424c718b36 0x32060f5879e98e7 0x151a641c1e10a8d) (w 0xbfa642c1e10afe 0x320a19ec323067a 0x30240484c878a52 0x1fe419e863705ae)) (q (w 0x1c0a19ec529190e 0x2440fd8319017e 0x2b419182ff0602 0x24464187f88123) (w 0xcf431e86310d06 0x321c3fc40918a52 0x24542be80910c96 0x22142dd841b0842))) (q (q (w 0x7144c6409198e2 0x1c0e3418c088c6f 0xfcc5628aa30121 0x246638888507e2) (w 0x31c62d081fd178d 0xfcc1f589770bc9 0x28c2048c7dd0122 0xcf2124c24d0492)) (q (w 0x93632582ff0c7a 0xcf6164834105dd 0x9343fc8a3183c2 0x91c4428aa31052) (w 0x22042f2857d0b36 0x92415f89770c22 0xfcc20d83eb0842 0x1efc04887dd0b76)))) (q (q (q (w 0x91e05b83128123 0x1ae4124c3591119 0x106c20f81ea849b 0xfac3cf86bf10fa) (w 0x176c61983f107e6 0x28da048c09107e2 0x20a41ac8811059e 0x1ae44468a2b06a6)) (q (w 0x174c4448239083a 0x279436941eb8122 0x75c63988810b1a 0x184415082b90fba) (w 0x22042dd841b0842 0x25de10c82828da7 0x7ae04881eb0da5 0xd4c51b82cf1051))) (q (q (w 0x8e436086d39022 0x21e462c877c8d83 0x12d42618495031a 0x106c20f851b0a42) (w 0x18e4109857a93cb 0x20a460482cf061e 0x1ae444683530cca 0x196c20e84210d82)) (q (w 0x244444824d1022 0x122e333848a8d83 0x28de38186650da5 0x21d2551c6bd10f9) (w 0x2796440871913ca 0x2794431859918e5 0x204451b888d1546 0x22040eb857d0472))))) (q (q (q (q (w 0x11e45f7887893cb 0x14c1e184ef0efa 0x8f411f82a3054a 0x187c1c2857b0426) (w 0x2d5446a854d0a4e 0x1074210887d152e 0x21d4336883f0e92 0x75c43186550e32)) (q (w 0x235c44285991902 0x313c4f28359111a 0x106c20f83eb0d82 0x2442dd83f107e6) (w 0xe1644081eb0afa 0x2232277c0531549 0x222435c824d0da6 0x7ac1c285d30b26))) (q (q (w 0x2bea048c0910472 0x1af412441eb8ca2 0x2e3c57d424990fa 0x3202126c64b1606) (w 0xfc41f9841f07d6 0x3f40f543858836 0x9261c2824883d7 0x26ac43180530ef9)) (q (w 0x74c44087f90b3e 0x8f412081c503ae 0xae43ee82a10afa 0x1b062e1898c870b) (w 0xe161c282831051 0x24438186271221 0x18e4318857a8da7 0x298a381c41d0842)))) (q (q (q (w 0x221438186a30c56 0x22341c282130432 0x1afc444860f0da6 0x24420e841b0842) (w 0xc3a124c2491022 0x320443e4385859e 0x106c20f83eb0492 0x2842124c3f107e6)) (q (w 0x71450843eb83ee 0xafc30743f1819e 0x106c21082490f7e 0x86418642498122) (w 0xcc1e983aa87e7 0xf4e239846f0a9e 0x10763278203141d 0x24420d84210c11))) (q (q (w 0x74c17a40918492 0x106e32889f88493 0x6d220fc1bd0465 0x3cc17e41b58a5a) (w 0x1b4e224837c8843 0x1aa2381c1f5040e 0x234418947498d12 0x1efe32789ee8efb)) (q (w 0x5a23eec3810a99 0x1c123fcc0f900e6 0xe7423648118d96 0x2c442eb87e89053) (w 0x166421783d6907f 0x21d625b885e90c7 0x21e629b86911851 0x95a43ec4d50c89)))))) (q (q (q (q (q (w 0x30ba440c0ab0162 0x1b762988aad0dba 0x11ac23789511709 0x11ac018846e910b) (w 0x1b762cb86dc9113 0x5aa183caad060d 0x223603a827d005e 0x24463f58347116d)) (q (w 0x16e02d839b181d 0x1f5a04ac0910129 0x2444a0439b8122 0x250604889668faf) (w 0x23a24afc09112bd 0x2444c848e98122 0xaae04882aa92cf 0xd921b0c09106c1))) (q (q (w 0x24451c43658122 0x5604880149323 0x4a15bc091056d 0x24400540138122) (w 0x26ae0488ade8017 0xab24f2c09115cd 0x24455e42ad8122 0x1bf604886fc93df)) (q (w 0x143a4fcc0911745 0x2444c7450f8122 0x28de0488b96931f 0xba251cc09117d5) (w 0x2444c542e98122 0x298e0488bf09317 0x2d024cfc091133d 0x2446124a978122)))) (q (q (q (w 0x2a960488c609547 0x28ea55ec0911815 0x2440494a3b8122 0x24e22288748123) (w 0x21d60fc853111c1 0x1eba470c2e7002d 0x1a9256fca3514aa 0xc5c2ba4ae78d06)) (q (w 0x17d42b943178bea 0x2e160db82329683 0x2e5e29881f90ab1 0x2e8e45289e7114d) (w 0x1f344588bc31131 0x10c2474bc390e2 0x18645234beb807e 0x2fc600a870897df))) (q (q (w 0x30262fa85990c11 0x2b9a605c64715cd 0x17d44d04c0f8c92 0x17d42cc8c56984b) (w 0x14d43224c298772 0x316635f88b698af 0x318632a88ab12da 0x3184355865518b1)) (q (w 0x318632a88ab1132 0x4c00a800b0e59 0x32061ac879298e7 0x25b4641c3591039) (w 0xde2643cc610cb6 0xfec644c013002a 0x32361d283a31917 0x205a643c6bf190d))))) (q (q (q (q (w 0x196c6438c8f86b2 0xd644094c8798c2 0x321e630865b190e 0x1ee42f089b90fd1) (w 0x2c8423980fb01d2 0x8222f0cc8d106a 0x1afc6474c918016 0x18a431c865b0bc2)) (q (w 0x1a3434786830c76 0x17866308c870d16 0x320a649c6bf114d 0x318464386830cb6) (w 0x32561a182ee9907 0x1afc452882f03b6 0x321c34786191906 0x1e922f0c5e118c2))) (q (q (w 0x178434187ab0d7e 0x225a2f0cc61190e 0x17844488c838d7e 0x17866308c870d06) (w 0x22c2630c6551739 0x195445b8c6117de 0x1c25f7c5e101b6 0x2fbe5f7865b06b2)) (q (w 0x195430b8b651155 0x185c5b24c6181b6 0x229c614889a8c2f 0x196c30b8c8e96cb) (w 0x17845f78c6101b6 0x178432a87ac8bc3 0x2c00a80168c2f 0x196c6404bef8026)))) (q (q (q (w 0x1d2a2f0c5e10c2e 0x185e0058013002a 0xee425d838110c5 0x2f0c06d84ad13c6) (w 0x12ec291474b9132 0x17bc2ea8c408a47 0x2364308861309f6 0x26442c982c3086a)) (q (w 0x17843d681a30ed2 0x196445189d913d6 0x236404a48638caa 0x205439e850111d2) (w 0x218c1ac835d06b6 0x11b2431c65b0bc2 0xbcc30a80cf15aa 0x12d42c681db0c32))) (q (q (w 0x2b5632a86591146 0x76c4ec874b0bc1 0x228c43188b10b1a 0x22c456a86550cb2) (w 0x1d2e43185e10caa 0x140447488d91281 0xd6c32d88150e7a 0x17862f0874b06b2)) (q (w 0x1f3432d83590f65 0x2ff22f0c6550bc2 0x113432242e385c6 0x218e22289c48e97) (w 0x95c60d86db00cd 0x8b4093859b057e 0x27ac2f08abd063e 0x178632a876913b2))))))) (q (q (q (q (q (q (w 0x2e8236dcc8d0ab1 0x268c322822d05c6 0x23aa4e2c5970a62 0x1c43c948eb8d16) (w 0x196c2f0835900e3 0x17ec29b857a8bc3 0x1bb637689a08bf7 0x2af62cd85f50ae9)) (q (w 0x2cda376c59b0dd9 0x17d43764ad5895a 0x12d40d18a868ddb 0x1da451b87ac966f) (w 0xe1c2c785489787 0xbc1274bfd8c2a 0x17c0cd8144849f 0x321e118857698c3))) (q (q (w 0x302264bc68d1919 0x174c5f183bb079a 0x2c43054c999456 0x1b8a64ec6091937) (w 0x1c8a0cdc2bb0336 0xaee0058013002a 0x51408d805d0129 0x4c3bb411b827e)) (q (w 0x25d625c89748dc7 0x10da64fc22b0129 0x182430589510162 0x14c42c98be3150a) (w 0x1a3428386b68163 0x2f862cd8be092a3 0x2ff2650c4230795 0x65404a4bfd83b6)))) (q (q (q (w 0x8144274ca3834a 0x27441d4484f874a 0x17c14e809493a3 0x14c42ca89b5150a) (w 0x32961618612950b 0x22c2653c4331495 0x2dec3a54bfd97fa 0x1aac4f680330e42)) (q (w 0x1da42e98be30c8e 0x120c2bb474b8a62 0x1d2c17082310c8a 0x120e29885930c8e) (w 0xc6442980e10f59 0x194c190850f05c6 0x196445189eb023a 0xb8e32a85e10f16))) (q (q (w 0x2a1403480ab1331 0xd5c11c81430ed2 0xc84600813f05c6 0x1e2c32c88a3023a) (w 0xb8e4f586550bc2 0x18641718a471161 0x228c08e813f019e 0x1e2c4f583210cb2)) (q (w 0x2642171c6550bc2 0x50c17187cd00ba 0x1964451811d0ed2 0x19542f0878b0642) (w 0x1aac24142e393d6 0x12f445586bf116e 0x228c4f5865305c6 0x19542f0878b0cb2))))) (q (q (q (q (w 0x21c425c889917fa 0x196445182e3097e 0xb8e32a85e10f16 0x17460c824f0e41) (w 0x48418c899105c2 0xb8c3e6822d14c6 0x4743b486530642 0x1e2c32c88a313d6)) (q (w 0x328a127c6550bc2 0x1e2c3b4824f06aa 0x93e32a89eb0bc2 0x1b8a058c5d30161) (w 0x1562170c00b002a 0x191c05842e38062 0xd6432d80708163 0xd644ec424f849e))) (q (q (w 0x93c32b865b1036 0x120e29c8c86849f 0x1eaa287c65108dd 0x9403445e18d72) (w 0x21c0be813b0c33 0xe1c53089e08dc7 0x214e2e58c4e8e97 0x2ada4ccc0730e99)) (q (w 0x3b43a849d98c92 0x2ff61558284950b 0x22ca600c5d9157d 0x175c5fe4c4f8d72) (w 0x32a635c87ca990f 0x32ae10381f5002d 0x1d92656c6891191 0x1ae44504caf8d72)))) (q (q (q (w 0x1fce1be87f29963 0x32ce0f681fb0e99 0x32d607680e1002d 0x32de0f681fb002d) (w 0x32e62d282ad12c9 0x32ee22180b708f9 0x191265ec6b91009 0xf5a65fc6890c92)) (q (w 0x316a660c39d0b3e 0x10cc1ee4c5b8a52 0x331621c84789987 0x11ba661c5a51985) (w 0x168c1ed4cc781e2 0x331a664c063073a 0xde42384cc78c92 0x312c01f81ed183e))) (q (q (w 0x3dc32881410606 0x7b4369846e983f 0xf407b86510606 0x7d438e405780ae) (w 0xe1c3ec46d3840e 0x4444684ccb8fca 0x1c22666c30f0622 0x17462e880130016)) (q (w 0x2dba484c2d91211 0x2dbe2bb8571036e 0x1532667c15702c9 0x20441da4cd1880a) (w 0x334e16c892a9023 0xc3266ac02d0755 0x27f266bc0370072 0x21c03c4cd98432)))))) (q (q (q (q (q (w 0x258e0f8896299b7 0x4a545c2191515 0xb9e1738153188e 0x2baa623c5cb1015) (w 0x103c03c4aeb81e6 0x337e2e58bee99bb 0x18ca154c2a918c9 0x3545a5463383f2)) (q (w 0x1d3465984209697 0x245c193893d1252 0x338606e8b9298cb 0x25524fdc57f13f5) (w 0x7dc63649558a62 0x2e1c5d84ce3864e 0x25562cd8954970f 0x15c60f84490a1d))) (q (q (w 0x1944610405781ee 0x16b62c585ac983f 0xbf2610c6491271 0x1c041da4ce5996e) (w 0x246a674ca2f19cf 0x3cc3904ceb81ea 0x1c0c2384ced81c6 0x1c82381c39d134a)) (q (w 0x24f44948c130842 0x81c17e4421864e 0x3342678c0f319df 0xe3423044018802) (w 0x1b1c38984e899a3 0x1c4e34486a489d3 0x1d2a679c6f90695 0x1a245584cf58b1e)))) (q (q (q (w 0xb7438b4ab18d4a 0x236e14c88da99ef 0x33e602985910485 0x1ee267dc6bf0f95) (w 0x184a67ec0e701f2 0x8146434cff8bae 0x2be606c8af8990f 0xea201bc037022d)) (q (w 0xb644a74117805a 0x253e0fa897c8753 0x1ebc10081f10e39 0x7b40fd871683e3) (w 0x1b4a0f8c1f103ee 0x7ec39246d383fa 0x1694490471d8f1a 0x25f62dd898c9243))) (q (q (w 0x248626380631241 0x154a542c0e11509 0x191c2d085d3137e 0x2f065e08c2e9a03) (w 0xb9e17386910025 0x882617c0530481 0x33f43d541b38366 0x30b403a82e68443)) (q (w 0x33f61008a0e985b 0x1a9a681c2a10c15 0x1a1c3cf4d058bc6 0x2a942e84d078d0a) (w 0x2c5f845d18fb2 0x125c4ef4aa58026 0x52436a86e8892f 0x1b562dd86088293))))) (q (q (q (q (w 0xc42374c5db0e91 0xb3417849df96f2 0xb5c4d942cd81aa 0xa5614a841e9367) (w 0x282a20fc40f19a9 0x174c62a4a0b85b6 0x30ce2ed8c3297e3 0x20fa62ac32518d9)) (q (w 0x19b4241483f8a7a 0x17ee33285fa8907 0x253a4a8c66712a1 0x3bc542494f8c9e) (w 0x29461278a50950b 0x3062420c24f1081 0x165c5cb4c19834a 0x21d62c98874972f))) (q (q (w 0x2422231c64d08c5 0xc9c62549098c96 0x27f632f89fc9897 0x2652636c0611985) (w 0x191c4aa4995898a 0x156e1f6855a92ab 0x16a661c24f1419 0x199c376405b8b3a)) (q (w 0x33563318cd88ddb 0x321a2c1c5831515 0x7fc2d74a8b800a 0x31360488c4c8b5f) (w 0x1b8a4e2c66d1389 0xddc5a246e3830e 0x15e193805686ef 0x2212381c64d0e05)))) (q (q (q (w 0x198c66648858c92 0x321e20486a6968b 0x27122c1c6610b05 0x162c38c49c58c9a) (w 0x1d2e251874a8e33 0x3336323864b1001 0xc14171c2e3154d 0x2c00a8af699b3)) (q (w 0xc743368c169a13 0x4140178a9c863b 0x151254ec1530676 0xa7411a4c178b82) (w 0x8d61378ae30b72 0x11aa137c5d918b9 0x1a44349829d991a 0xcc1bc4ae38c76))) (q (q (w 0x27b42a984830067 0x11b262ec5310b26 0x2dca685c3a501ea 0xe742d1894b19d6) (w 0x31ae2998c6a99d7 0xbf417f82db16a1 0x343e1c583c69a1b 0x11ac44480e906f1)) (q (w 0x344e4448bd29a23 0x1ee25e7cbcf13fd 0x11b268ac90d01fe 0x31443f44d17883e) (w 0x3a407d801698a3 0x346e07d816a9a33 0x1072688cd1108dd 0x2f3a20ec09116a2)))))))) (q (q (q (q (q (q (q (w 0x1a4c6464bcf821e 0x347e34986449a3b 0x348607f80eb002d 0x109a691c5d50aa5) (w 0x11ca368c6d10e1e 0xb6447a470f883e 0x124c48284dc9a4b 0x1e4c62287a89a4f)) (q (w 0xb3c4ff4d298f46 0x1a14343829c9a57 0x16d419f429d8c76 0x34b6016816a8b6b) (w 0x2e606880b90259 0x222423583971915 0x87410d8a069917 0x3002697c30f0622))) (q (q (w 0xe1c5f34c0198ea 0x34002877697cf 0x1c641768bf29a63 0x1a9a699c4a90b16) (w 0x2cea58fcb0f163e 0x1c741d44b3b89c2 0x77c17a4d358f2a 0x1a1c4644d3781ba)) (q (w 0x34ee048872c9a73 0x27ba69ec0910fa1 0x2eb42aa4d3f8b3e 0x45a56ecadd175b) (w 0x8045fe4117881e 0x11825fec00500e6 0x162c1c38c3b0d3a 0x15245e685449a83)))) (q (q (q (w 0x16d25e6cb3b06ee 0x18405945b58d22 0x351632587129a87 0x97e16a825f1309) (w 0x1d626a3c3770a91 0x1d4c4894d4989d6 0x81c18247539092 0x352e2ee8bfc9093)) (q (w 0x350a6a6c6591765 0x2ecc43b4d43855a 0x21dc3a94d4f882a 0x354620b8d4e8ea7) (w 0x3422668c4e319a1 0x192c55b4d098026 0x117621e845c9aa7 0x1a92684c3fb1a11))) (q (q (w 0x132428f4d558c5e 0x34ac41a4d579626 0x17542cf86089ab3 0x2bbe5e48aee9ab7) (w 0x148e21785010a45 0xf1c1e483830da1 0x357603083d88da3 0x254e2c589531875)) (q (w 0x2b125e7c663179d 0x141c6934d5f8b96 0xb244044d278896 0x10cc4e54d61858e) (w 0x1f642f185d09397 0x78456587e28ba3 0x333459288049ac7 0x22cc3258802964b))))) (q (q (q (q (w 0x35962698510999b 0x12326b3c4d50a21 0x5926b4c44b0a0e 0x351a6b5c1690146) (w 0x137e27184df08b2 0x1c82271c50b0e81 0x2f92285c0f901ce 0x12d45ba474183ca)) (q (w 0x2af61168abc96eb 0x2a1a5f2cc8d1a45 0xebc6934a87896a 0x35b62e6800a9a47) (w 0x1bb26b7c5d50c25 0x5ec1de8435193e 0x2dd454388f10a36 0x1114496866717d6))) (q (q (w 0x17b20bdc4b50a02 0x2f2a2f6c4190e3e 0x1bb622284b50ca2 0x159238fc1db0485) (w 0x24b632c83b10b0a 0x9620bbc1771081 0x2f2e0fe8a878b42 0x2fae224844702b9)) (q (w 0x11ba5d7c68b175d 0x81c1bd4c9f8996 0x5726b8c9a503ea 0x35ce346868b0026) (w 0xdf26bac17902b9 0x325c3224d7783ea 0x336a475c47311d6 0x5940b58beb0056)))) (q (q (q (w 0x336e1038d76992f 0x15ea6bbc66516dd 0x31240a04d798bea 0x31263328d788283) (w 0x1d2a6bcc59b142d 0x278c06a80dd09be 0x128e1c384a30b16 0x1d2e334859b1325)) (q (w 0x20424c9c5a119fd 0x10ec36684790222 0xed423e48118932 0x1c2c46286e10222) (w 0x126421d881109ea 0x33fe25a8bb089eb 0x27e25a0c6651681 0xadc1404d7b869e))) (q (q (w 0x1a344cd4d7d84da 0x35fe0e2898a9337 0x5aa6c0c06f0fad 0x74c4d64d8381fa) (w 0x361e2c58bc49b0b 0x223a6c4c6910c89 0x10cc3084d8b988a 0x34763488d1c9b1b)) (q (w 0xe22617c589185d 0x2a41ec438981b2 0x2b3c06984de9b1f 0x137e2c78ac319ea) (w 0x1df61678b490ef9 0x116a67ac4850775 0x2c1d54d9189ce 0x1a1c342847310ae)))))) (q (q (q (q (q (w 0x18d46844d938c76 0xde41be846a9b2b 0xfec00a800b0026 0x1e4453487aa9b2f) (w 0x268c0f7837a9b33 0x332667585a31992 0x32261cf83971911 0x4d609a80bf1719)) (q (w 0xa364a0828d14d9 0x11041ba8c0d182d 0x6943eb43758886 0x103c1d64b8d86de) (w 0x135c4fb43ad805a 0x274e29889d2881f 0x956031859d04a9 0x2eba2cec4991a99))) (q (q (w 0x319c49649f78cca 0xda675c219175f 0x25fa01bc03b0432 0x3644f1497f8b3e) (w 0x9e413d8cf89b37 0x2f3e1d88bce9b3b 0x367e2e485d50015 0x22d26d0c2c91929)) (q (w 0x35ec0b34da38d72 0x346e0398d1a9b4b 0x346c39680e91449 0x1bb43d4472d8122) (w 0x2896531836e8ddb 0x229c4f2835511d1 0x1d841ac88b50d7a 0x369e07f82fc94c7)))) (q (q (q (w 0x27c26d4c1a30f51 0x27e44cf4dab85b2 0x1ea46d1876106b6 0x36be0d1836e9b5b) (w 0x1a1c3428c8718e5 0x31ca643cb0f0a42 0x1a9c34386850bb2 0x22cc6d9cb0f1b63)) (q (w 0x1a146394dad9b5a 0x172c6394db58d0e 0xee143803a9b6f 0xbf417f864105c5) (w 0x122e25a848a85c7 0x43409681731175 0x227c3768894825b 0xc943c384a1095a))) (q (q (w 0xdc36846ed9b5a 0xc3c0858941012e 0x22545a489c70622 0x21b447b848b00a6) (w 0x1ae445a88f1077a 0x1e1c44187610ebe 0x196c19187c9064a 0x11dc3768dad0a26)) (q (w 0x298c40d8833059e 0xdc1a98da2806f 0x1bac0c88130806f 0x25c27b86d7006a) (w 0x20cc1a987d7116a 0xc3445d82cf042e 0x21543b0875f13fe 0x144c3e4810f1106))))) (q (q (q (q (w 0x10bc2608cc08917 0xdc245889e89ef 0xc8c19287870dda 0xde531881b1b5a) (w 0x5ac0b380e7081d 0x2c3c3538db50822 0x1ea40d18713190e 0xbac01b88b3199a)) (q (w 0xde6d988b31926 0x2322245c6bf1165 0x21b214ec4c3053a 0x16342c587c91242) (w 0x1b5e2e187188da3 0x1a9a375c2c711dd 0x12e423746ed8ba6 0x1bb42454a63888a))) (q (q (w 0x1af445a448b915a 0x184460389ca990f 0x301e21980890b4a 0x324e3d48761146d) (w 0x1cb63b08d7b0e59 0x33363d482bf1511 0x200c4ec8a671129 0x1af4649881b006e)) (q (w 0x33343c386bf1166 0x22cc56587e69927 0x20cc666c3430682 0x36b61948b8c9b47) (w 0x1cb445983470fcd 0x1cb601b8803041e 0x9ec3a084e519e5 0x128c4f08c3b1696)))) (q (q (q (w 0x1cb444a80db070e 0xcb46d687870f52 0xafc44188550ebe 0x324c245858b095e) (w 0x368c01b88030ec2 0x9ee64980371006 0x324c01b8ccd1005 0xd4c60387d68e5b)) (q (w 0x1cb4419827b10da 0x1f5a13dc761057e 0x21565c6872d8586 0x273c6678c7518e5) (w 0xc8440d8a05019e 0x22d435d88b310aa 0x200c3b0819d06a6 0x9ec3e4848b006e))) (q (q (w 0xd3419546bb8f52 0x6844f0c36f10ab 0x1aec3eb80370586 0x1aee3d4827b0ec2) (w 0x35ec396c72d06dd 0x301e6d8896c9697 0x1e1c0cd8941190d 0xd043f382f301b6)) (q (w 0x2254251886d05de 0x220c3b0875f180e 0x1aec41982c903b6 0x1f2424580371006) (w 0x3254459419b84f6 0x9ec3e481db0336 0x1aec41982c90916 0x66e3d480371006))))))) (q (q (q (q (q (q (w 0x9ee07080ed1a75 0x20cc2f183410fcd 0x1a9438986a71b6a 0x29ca245c0371006) (w 0x57c08282ab005e 0x40e08180c1029e 0x200c1a38cad1165 0xca412c46bb806e)) (q (w 0x36d4352425980c6 0x1d846c0475f939e 0xc542ef87e69107 0xc5601b880303a6) (w 0x40e0b581031b49 0x229c15f8daf0f51 0x32b44194a738336 0x24bc56e4c07961a))) (q (q (w 0x26fe32385d3137e 0x26e43f382b91b5d 0x200c3b08b4b1066 0x229c53987c9006e) (w 0x29da539c7a90336 0x321e2c68add89e6 0x1a9c3e485bb18f5 0x7844a1881b063e)) (q (w 0x29cc4568acb0fce 0x1e1c01b880301b6 0x191c2458c0698f7 0x1e1c01b880318f6) (w 0x36c6a08986980f 0x220c0814987895a 0x280c41984530ec2 0x301c45987a90346)))) (q (q (q (w 0x229c01b880301b6 0x1f22081c7870336 0x84440d81d3063e 0xdc401834714ce) (w 0x301c459878714e6 0x301c08187e6980f 0x5ec4ff889e8207 0xd646b0881b0656)) (q (w 0xdc401878706a6 0x229c081889514e6 0xa7c2fe417b8336 0x35844ff881a980f) (w 0x200c1a7835518f7 0x1f9a1a7c787006e 0x169c41989b90bae 0x206c18f834d0f92))) (q (q (w 0x10d4536861118c6 0x14441fc8c07012a 0xdc40187610316 0x1e1c0bd819b114e) (w 0x227c1a78a7306d6 0x26443eb8c7a869f 0x1d8444f834f11b2 0x225448e80371006)) (q (w 0x1e1c0cd88a70206 0x31cc63a8c4e869f 0x12d45c1851f09f6 0x22540bd88b5069e) (w 0x36a40cd88a70206 0x31ca081c19b114e 0x148c1df417b888e 0x229c2c586d110da))))) (q (q (q (q (w 0x5aa1a7c1030336 0x40c0d4827b1106 0x1f5a13dc19b114e 0x148e1948b8d057a) (w 0xd443f383411065 0x1d841b782ad0566 0x229c0d480371006 0x1b4608183290336)) (q (w 0x1f9c3d4827b1065 0xdc40183470686 0xc5438c88ac84f7 0x122c35386470b76) (w 0x1f2213dc27b1166 0x2374419431591e6 0x74c13d82f48f0f 0x9ee01b88030f92))) (q (q (w 0x148e08187610a45 0x148c41986d111b9 0x9ee13d80371006 0x66c45389210205) (w 0xbd435d88328a47 0x148c3e481d31372 0x11dc1df827b10da 0x250213dc0371006)) (q (w 0x31cc2e485f114da 0x1ae445a8b811706 0x229c26181a90ec2 0x229a291c1030336) (w 0x1934081819b053a 0xa7429188b2853b 0x22d213dc27b112a 0x40c0d486b918a6)))) (q (q (q (w 0x1e1a35dc19b114e 0xdc40185d30e92 0x1aec45986470916 0x206a13dc27b113e) (w 0x7843b089911286 0xdc401827b115a 0x229c25e81a91532 0x206a245c1030336)) (q (w 0x1ae445a8359135a 0xdc40181e11166 0x22142e5817a8da3 0x2e0c4b48db50d42) (w 0x229c08184c30352 0x5ee45686d10336 0x229c4b4849710d9 0x225445681030336))) (q (q (w 0x9ec245889f02f6 0x22d41a78bc484f7 0x148c0bd434f8d72 0x22cc14e817a8917) (w 0xd6c288417b8916 0x135c0c28095053b 0x1d84292851f014a 0x66c45381030352)) (q (w 0x131c38c886c8917 0x5940b585bb0916 0x229c08181a90d4e 0x22543d480cf0336) (w 0x200c0f0827b02f6 0xd3c401417b806e 0x229c08181a9006e 0x22cc1a385c30336)))))) (q (q (q (q (q (w 0x200c45681e102f6 0xd3e35d817b806e 0x1a9c28f84fb1b6d 0x12f41a788b3139e) (w 0x229c08181a902f6 0x9ec3d480cf0336 0x40c323875e82f7 0x5ec13d87a9019e)) (q (w 0xb241a3831484f7 0x1ae445a83531066 0xdc401827b1166 0xdc2d0839a806f) (w 0x40c3b086b9116a 0xde13d88b302f6 0x13f463985dd0519 0x1d8421a88d91492))) (q (q (w 0x66c45381030352 0x1f9c15c86b9116a 0x22d43b08941006e 0x2b2c45941038d72) (w 0xde01b87e70206 0x2c02081c0c1081d 0x1da20bdc1651a56 0x27fc3aa8b370d72)) (q (w 0x2341a68a288337 0x23639e808b010a 0x144d9831b1839 0xd64390427b8e7a) (w 0x1400687650d72 0x1cd2146c73d001e 0xc7c3988acb1372 0x1ce4146808d0e7a)))) (q (q (q (w 0x18f4352431584f6 0xfc18a8319069f 0xa34324873d0082 0x2324523875c862b) (w 0x1d3439c80db0592 0x122e007800d000a 0x18bc3ae89530e89 0x95c18c85a10b4a)) (q (w 0x122c398831f057e 0x10401e803f01b6 0x34002874d011a 0xc5413d8739001e) (w 0xc62046c73d051a 0x23439483211aaa 0xa3439e8041007e 0x1a1458e83fa811b))) (q (q (w 0x236146808d0d0e 0x32bc0468631118d 0x1cf404686690ed2 0x1d640878514811b) (w 0xa3637c834884f7 0x8fa18ac0d71725 0x14c67c89af0076 0xc660298a7c8077)) (q (w 0x59403a815707f5 0x26411f434982d6 0xc9409d4099847a 0x3c01f8739150a) (w 0xa3201ec19d007a 0x2e9c398403f8d8e 0x3c19283231a62 0x103c0b2428d811a))))) (q (q (q (q (w 0x1176270845c8917 0xd4c3538caf0ed1 0x140b580790822 0xfb44ea44e1810a) (w 0x266a28ac00d0116 0x2d72291c6650bea 0x1427080850a2a 0x1456565876489c3)) (q (w 0x1ce2334cacb09c1 0xdc14683350686 0x233415c852306de 0x1d9435c86790e42) (w 0x51c207815d0cd2 0xd2441182cf02ca 0x3c002800d09c2 0xd26046865b0116))) (q (q (w 0x340b2835302b9 0x3435c87210116 0xd241fc800f000a 0x1d9461e8b5c89c3) (w 0x141a483ef09c2 0xd4c3904349810a 0x1400686b909c3 0x25ac3a24523801e)) (q (w 0x1ce43ae81e10e32 0x16ec3a681050c8e 0x1a9c1078713161e 0x3429187650d12) (w 0x68c1a4800f000a 0x1c643a245238e6a 0x1ce43a68b1303c2 0x59c587896d081e)))) (q (q (q (w 0xfec03c875d0d0e 0x3463a85d90ba6 0x68c042800f000a 0x1a9c2dd85230e6a) (w 0x5ec47987388cd3 0x1ad430782bf0e62 0x59c59484110eaa 0xfec0ae842b162e)) (q (w 0x23416781a30116 0x1cd42918823068a 0x1400686b90e42 0x5ee3348765001e) (w 0x59c0a38b230119 0x68c04283ed00f2 0x148c41183450cf2 0x3c002800d0e6a))) (q (q (w 0x1e2334c6690eca 0x5740bd816707de 0x1400685230cd2 0x2160d1808b010a) (w 0xb3c1468a030e71 0xdbc4d088230eaa 0xae42f8803706a6 0x1ae4390868b0bf6)) (q (w 0x140068c3d0eca 0x196c0218041001e 0x68c1a480cf011a 0x13840ae417b810a) (w 0x1d43b281670d72 0x1400683fb1a0a 0x2140d1808b001e 0x1ae428a408b82f6)))))))))) (q (q (q (q (q (q (w 0x34c40cd8d5682bb 0xdbc4118137059e 0x2b2c15c876506a6 0x68c28f8349011a) (w 0x1c8427e88cd08ee 0x14007808502ba 0x2b9a042c00d0116 0x19942fa857b0c56)) (q (w 0x250a020c0430082 0x1ce4021c0db03c2 0x302c58787350eba 0x303c3a6808d1596) (w 0x1aac007800d000a 0x1af439086bf0eca 0x140068085002e 0x16ec637408b801e))) (q (q (w 0x302c35387350eba 0x22c394803d1596 0x1d943908041006e 0x21400b86bf0d7a) (w 0x1c940078005001a 0x16002800d001e 0xda006c55f0ce1 0x157c1de400f8b26)) (q (w 0x1062af85fc807b 0xda042c55f077d 0x14dc01b408b8a62 0x5762b68036811b) (w 0xda0bdc56f006d 0x15c401b419b8bea 0xd262bb8036851b 0xda1dec573006d)))) (q (q (q (w 0x15ec01b43bf8aea 0x8de2af823687f7 0xda270c55f0e85 0x165401b45158b32) (w 0x14c633680368a47 0xda29bc55f0b4d 0x166c01b456d8b2e 0xe6e2af839a8adf)) (q (w 0xda2b8c66b006d 0x15a401b45738cca 0x8b611680368ad3 0xda29cc539006d) (w 0x17bc01b456b8ad6 0x15de2fb80368aeb 0xda1dcc3b9006d 0x8a401b42318462))) (q (q (w 0x8ae11580368453 0xda117c22f006d 0x26d401b457b929a 0x16564d280368b27) (w 0xda2cbca17006d 0x157c47b45999496 0x169e51180368b37 0xda2f7caa1006d)) (q (w 0x297401b45f595c2 0x17ee4f980368bef 0xda2feca2b006d 0x120401b46658dfa) (w 0x19a65f180368903 0xda335c9ed006d 0x2f7401b466d976a 0x1aee5b180368ce3))))) (q (q (q (q (w 0xda368cb7f006d 0x155c01b46fd931e 0x1ca647180368aaf 0xda398ca39006d) (w 0x300c01b4735955a 0x1cf65d080368e73 0xda2bcc579006d 0x1b7401b474390f2)) (q (w 0xc1e18380368dbb 0xda02dc05b006d 0x2e5c01b44838906 0xc5e18b80368e8b) (w 0xda3aacc25006d 0x326401b47599852 0x1d7e4e280368ebb 0xda3b0cc09006d))) (q (q (w 0x21d401b476592ba 0x1e1e5f080368ed3 0x2e8a3d4cca7006d 0x2c401b47c98abe) (w 0x1f9e48380368163 0xda401cb6f006d 0x1c0c01b481b92aa 0x208e61b80368e07)) (q (w 0xda18ec31d006d 0x157c11a483398ba 0x21b62af8d28846b 0xda43acabd006d) (w 0x1d2c01b48799682 0x220e6b880368e97 0xda12ac255006d 0x27dc01b48959892)))) (q (q (q (w 0x229e4e98036913f 0xda456cd77006d 0x157c60340379af2 0x1d34324846a8abf) (w 0xde41be8495095a 0xdba3bbc0050eee 0x8b41a448b38646 0x357245ac56f0a62)) (q (w 0x1e4a463c5a50866 0x1a9a404c8091a7a 0x2bf2466c96d1636 0x192467f48d98766) (w 0x23de0eb871891c7 0xe6a04ac0050129 0x1448d439b800a 0x1f5e00287d6920f))) (q (q (w 0x257a48dc0051281 0x14474491d800a 0x2486002896691d3 0xaaa149c0050525) (w 0x141b042ab800a 0xd96002836486c3 0x2a0a4a0c0051321 0x1415b494d800a)) (q (w 0xdf6002837c856f 0x25121fbc00507ed 0x141fa4945800a 0xdfe002837e87eb) (w 0x230a1bcc00506f1 0x1441d48c3800a 0x254e00289aa9077 0x2bda4aac00513c9)))))) (q (q (q (q (q (w 0x144db495d800a 0xab600282ac92bf 0x19924b3c00516f5 0x144fc4665800a) (w 0x1bf600286fc92d7 0x2f4a4c7c005146d 0x143984991800a 0x266e002899e8e63)) (q (w 0x2a8a4cfc005152d 0x1408d49a1800a 0x26960028ca28237 0x307a3f9c0050fe5) (w 0x1438149ab800a 0x26ce0028d128e07 0x32e2419c0051065 0x146a149b5800a))) (q (q (w 0x27160028d10936f 0x33224e7c0051719 0x1401949d3800a 0x27560028c888067) (w 0x35ea4f2c0051b01 0x1466d49ed800a 0x27de0028d7c93e7 0x36b24fcc0051b49)) (q (w 0x143964a17800a 0x288e0028b4a8e5b 0x1912002c0051449 0x902512c4450ae2) (w 0x260a120c23f04ee 0x177c3534277821e 0x23822efc3410fc6 0x262c45242e585ca)))) (q (q (q (w 0xbba470c1c503b6 0x1d2441782c90bbe 0x177e47086470ba6 0x14ac06a84cf1189) (w 0x29dc5f78021071a 0x1764582854d0a8e 0x21ec35385bb0b96 0x22444708757109a)) (q (w 0x8e42ef8a9f114a 0xdbc16189408bbf 0x177c45447578642 0xafc54487a48bbf) (w 0x28ae1aa89a49453 0x28a43e247578eae 0x17da2efc7830bbe 0x2292514c57d0afe))) (q (q (w 0x250c0e2898b1ac6 0x28e65c8833e946f 0x1e9251bc0db146d 0x22a451b8817131e) (w 0x20ba51bc5df1122 0x238417982c9069a 0x22a43e2889101b6 0x250a523ca370bbe)) (q (w 0x1f14523881711c2 0x22a42ef80db146e 0x2c43ae45df9122 0x24468c40b18336) (w 0x238626289d28ebb 0x182a4e9c05d0285 0x28de15f85cb0aea 0x28da2f9c5f30129))))) (q (q (q (w 0x15d42dc4a378ade 0x322a523c685011a 0x2c745f74a498c92 0x22a42ef896d0d0a) (w 0x2976343896c9497 0x177e45485df1496 0x243400b8cb71b4d 0x29b625b857a9497)) (q (w 0x1ada539cabb19c9 0x1a0c0584a7d8336 0x212607988488163 0x2a0e3ff80fd0f49) (w 0x1a94353868719bd 0x177c3ff864b163a 0x3c4f745df9152 0x220c07587029153))) (w 0xb6c16e80169107 0x150b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(2,101167352062112),(5,128657491853445),(6,1144050109400924263),(7,15638241382),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(25,108312969625746),(26,1582191373794627758048966672064521),(27,1148542163082354790),(29,17281708413190526589696146536373886992),(30,13423403111),(31,1338790080057146108346921614622724),(32,1144045712696524903),(33,3726625139097782820889),(40,31435650374687562276347921),(42,9740061028098951421956),(43,7969952806080905289881),(45,65289927282490106413359206),(50,941344691298836612),(51,900803498022609028),(52,900812294115631236),(53,900812294652502148),(56,1490998),(65,14942214005766452543494),(66,14362927207),(69,15369789542),(70,15772442726),(72,102815948365981),(73,125908511531209),(74,11678236816),(76,468396903785332753),(77,3837319124235667931153),(86,139100369002659),(88,1148557008570155110),(92,3246865665347129909267),(94,382836206641291283),(99,117659959255191),(111,207993875130454222513822023684),(129,122608030015637),(131,139102516625466),(138,10256777031044749778962),(139,116561655931021),(141,534855083523274103454310801556),(144,968375087236694163),(145,819742003801809042),(146,963870386419851410),(150,3247018800379112661012),(154,100066363891861),(160,534854781291855219797137703048),(164,1301589772346810386),(172,120409074008211),(174,135805726679142),(187,52230493741087),(189,135805726416998),(199,3579064689608527888401),(205,17114718310),(217,10847144907794861588519),(218,3726467505962992566307),(244,2028404381750012634529708617285636),(245,117110270763165),(248,815242252061605928),(261,1026919682631073957),(263,16980287675),(264,382838957232390169),(271,102262970482746),(272,1135006622772535420),(273,14462706750640181534754),(276,92919941062758),(277,96218610196582),(278,100616656707686),(279,96218475946086),(280,100616522457190),(281,819750800968704162),(282,41543162098845212495303009005561208935),(283,819750800901554279),(288,3837197511650619736072),(291,4353679326865300561939),(292,270245117720600596),(294,76472380334370796231393426),(295,974901),(298,60755311598653848641806438),(300,8560194570494699405465),(303,571990141984677923),(304,36876296268389996135145517),(311,1139541012483850294),(312,75566497644411817886523546),(315,572004985391734809),(317,240188478393688630332139708436),(321,69822948237350),(326,9076870068534930620518),(329,131403519107230),(330,100067035119783),(334,1004422578033778846),(340,6899870508621260685452),(341,11879686302),(342,11879653534),(347,12550807725),(349,1053967671761666148),(358,46733271146515),(368,1053962173263577112),(369,604184865318366881486395056292),(370,1008909132881756256),(371,8043699253277296402579),(372,5071211541165355067697820354396340),(381,130857454641328),(382,101167217803412),(387,609135717120774578350027063398),(390,3691298838),(394,454892702778204165),(395,9408884421569489068134),(396,31435871668052554829561881),(398,6752323580378127450214),(414,32439150157860),(420,9076843043636752203878),(423,16980541619),(432,17114292368),(433,6863008545114228703285),(434,17114259600),(435,32989040255012),(442,1393940871913751135490910928358373325824638980),(443,250093812170447533423001124868),(444,108312768168068),(445,109412279795844),(446,116009349562500),(447,124805442584708),(450,64875145912358),(452,3394597273063909433349),(456,207996898847158477818741964804),(457,11953940561512800755716),(458,11953940565911115702276),(461,1148545459670949991),(467,1026937276964864197),(468,1139513522411446436),(469,1026932878649892996),(470,125358554259597),(473,179226167279687),(474,179227241021511),(475,179227241136199),(476,118210990497894),(477,14362935495),(478,9076870068534930358374),(479,1071984267951915110),(489,73753072138612911350522004),(500,269902968788186869195566759980),(501,99517413531796),(504,99517144014869),(505,56628540153878),(506,120407396073604),(507,129203489095812),(509,9076870065234516426854),(512,468429892825489444),(513,4021804587618616844308),(519,122608030015634),(525,959367887847833757),(526,8449451058406706356308),(527,125357748953229),(528,9372044967270675587198),(531,1513262256791060496),(539,1008921229187940496),(552,138550679953462),(558,562999987106652180),(561,8560320693827207323812),(562,950371684984594581),(566,118761551593620),(570,65289853454972069885542548),(576,140204511060070),(577,1044943977483362406),(581,8228085614376618459282),(584,139650460467345),(587,454911396825079828),(593,250093207523070283724399869958),(623,16783471058419256573356287085515055110),(624,100067035111527),(625,9408965497909331353757),(628,20604981276272197532594124130300772356),(630,2150175607069896720337866078683142),(631,3726571092053426774041),(632,1031449121452834983),(633,2072685),(634,95043462222458291947203576251559880482925205348466692),(635,1031448024021803206),(636,12913288357932669026334),(645,9371761230047985442942),(646,1008928926708973726),(647,972894631594729620),(648,1144036915530088606),(650,15638012006),(657,128108474212454),(664,16577388646),(667,1049464070926041191),(668,15235047526),(683,1031434277441839206),(685,71335072952453208495915140),(686,1062977070777794724),(687,139654017663079),(692,135805323763814),(693,131406874861670),(694,128108473950310),(695,15637749862),(696,16577650790),(697,17114783846),(698,16040943718),(699,16040452198),(700,8781618563517892575334),(701,7969961829224621981798),(705,495452590638030889),(713,1031442525658071142),(714,1031441426146426982),(715,1148545463496523878),(716,1148532267679088742),(717,109962437927015),(718,51682885673030),(723,134701919838310),(726,499958389288804420),(727,604184865318240770800217137285),(729,1031441424669900933),(730,1067482316853887130),(739,486445941139071012),(744,9335119974268909715500),(751,15033401440),(752,16912711807),(757,1648378493627318318),(758,38085258972452033805811718),(759,1148547113166618726),(761,131407411396752),(762,40878588658308655252281199112474664996),(763,1148547662922252390),(765,9003074083390160969830),(766,140203102093414),(779,1053962173935091798),(780,900812295524974729),(782,553993337607725076),(793,9113754549483296104617),(795,90716957892709),(814,2576059158259343650326785458044932),(818,140204712730726),(820,139103590449254),(821,1099008066819752038),(822,1108014716520022118),(824,129207046316134),(848,139105000063189),(851,2072812),(853,16980598910),(861,69218936178212807294337126),(864,563006585048506404),(865,14499438098204019703812),(866,222849155601905810708910620676),(867,14647012050793696116740),(868,14610172612439680614406),(869,15089733908562725355524),(870,51682885672982),(872,9408884421569287618662),(873,1031423831544315944),(874,130857454665837),(875,4612140928723895820324),(876,14499618272979467206722),(877,604185469892033728732838142116),(878,40878710345366445172223426327276044390),(880,3252551),(881,60453080139246041629401236),(882,1003639714661362121730887912947380786617778182),(883,3350811),(884,139104597008557),(885,563005482449936429),(886,2072805),(887,3252517),(888,414379549934166035),(891,1819481190579929104),(893,89070240825423),(894,9408965488011445125222),(897,69218973125754596474650726),(899,382838957232504857),(900,900808995714924616),(901,14610298737421724516418),(902,15053020595190753755202),(903,73752887671172173986431117),(905,16980541627),(907,774708206148550700),(908,486444290798067748),(910,6678464537692285845544),(911,3837377660034230853640),(912,1144003375592931454),(913,1026909785281298532),(914,89070912028804),(916,125906229502054),(918,12550865056),(920,140201222864998),(922,74357387276285060783947878),(924,1108014714238320742),(925,100063477383175),(926,9076829517442761146470),(928,119989614136321549866778630),(929,129205167038566),(930,9003042540048679772262),(932,139104597409979),(933,1148542162075721830),(934,954852191243370580),(936,810737003167514676),(937,529870376669163829950157144080),(938,1148555359034204262),(939,1499289),(940,1148536115969720422),(942,67707705053662882663932000),(943,75566313294082264026914918),(944,1148547661311844454),(946,9003074085041038983270),(948,1099004214770999398),(955,9334782168009349824601),(958,160626238498426985074362314996870866403332),(963,1071986465297473638),(972,819744202422255670),(975,128657491853468),(980,1148528417710415974),(988,1134996176338190460),(991,1031423832416952468),(996,68917036345824275885367369),(1003,1532048),(1006,887268507200036900),(1011,9076870066881837711462),(1017,9002970463761266262148),(1020,815246650847215749),(1025,609136625364764877852272533606),(1028,819744746271850540),(1029,1053962173800874068),(1032,160630226750391142434515309491985634607108),(1034,14362787959),(1037,1139536611954204774),(1040,35667370430758767548620841),(1041,1031433178601300070),(1044,1031443076219478164),(1049,73753182891128349166551142),(1053,986391133604241540),(1055,130307496837164),(1056,3691421718),(1057,1026913084486623269),(1059,117111143162004),(1060,9003042531802677977221),(1061,531454995149824019),(1063,8707894651364685750405),(1065,139104127500332),(1066,842274847224823960),(1067,9003078578194030895252),(1069,14647012061241271173124),(1071,1031443076219551945),(1073,1098996520874254537),(1075,117661167190105),(1078,64684246666843662741479449),(1082,1148526768912932966),(1084,1148545463496261734),(1086,74357940935343790536409266),(1088,8560230603689764896913),(1089,69218973125754597682880614),(1090,76473782489601626668155080),(1092,1098997070630109317),(1094,61963942288379895728021637),(1098,1148542163082330214),(1103,9408938485107660308582),(1107,9003074083387744747622),(1108,16980418662),(1110,631419546071901722800456769638),(1113,99517614858400),(1114,1017922379719188582),(1116,7416383839136856023180),(1117,423386749323370518),(1118,138551887667272),(1119,96768365953177),(1120,1071984269763879057),(1121,120409074065540),(1122,2150158270771006118228631549427716),(1123,905332389907341457),(1124,16980590821),(1125,32989040254996),(1126,16980287588),(1127,32989308690468),(1128,1582191373794258791636246970105860),(1129,1026915284316102803),(1130,3984965149814423920681),(1131,486445391383207977),(1132,807172572763133256171920867363),(1133,591806674035683027318484590732),(1134,32989308690452),(1135,454896551404675113),(1136,69219342060636069860417682),(1137,1139534415213011140),(1138,56628540227625),(1139,1067421839351578684),(1140,15100919969),(1141,5172623589183428988410565947179156),(1142,454896551270432813),(1143,563005482315694125),(1144,140202833797321),(1145,270245118056177705),(1146,959366238378950813),(1147,3984951630217771065385),(1148,9002853382267797348521),(1149,1098997070629642387),(1150,9076798002144061595846),(1151,35667370430758769427669033),(1152,1126021967331868831),(1153,9076798002144061595798),(1154,100065961246871),(1155,69219378967641615043338372),(1156,9335160511064274591925),(1157,698125016478736434),(1158,117110337872019),(1159,9076770979996407218326),(1160,9372080991117005791285),(1161,2150158270771006118235229424582662),(1162,130857454665897),(1163,134702322122836),(1164,130857723297961),(1165,2089104),(1166,9224214307852434751632),(1167,1099003118145413316),(1168,1450142),(1169,8412530542063915925548),(1170,69218419556783805007446152),(1171,134152566546579),(1172,1098979476296114323),(1173,1139511872942653588),(1174,463924643527991334),(1175,1062977070509400240),(1176,125909182521517),(1177,391859901389021204),(1178,47834460618772),(1179,8302007694811517321352),(1180,1098998720098902164),(1181,125906430894243),(1182,1098979476296245411),(1183,31435797948646749693878342),(1184,1499280),(1185,30240126828564),(1186,70125667436400930001584260),(1187,56631627382820),(1188,70124191579785292424700040),(1189,8560320698775009566884),(1190,8191327264458147430550),(1191,1062977070777671843),(1192,140203706245335),(1193,101167352094880),(1194,12282405024),(1195,1098979476296278179),(1196,1139511872942612643),(1197,1098977826491883668),(1198,75566940622974765004636292),(1199,69218973125745250625945748),(1200,8560118008751278309512),(1201,8707705475438841536675),(1202,8560118009301034098824),(1203,108314177724548),(1204,15101141145),(1205,11678261405),(1206,16980590805),(1207,382835108740366361),(1208,124809067012244),(1209,138001259675772),(1210,1139528917520195737),(1211,572013781484757033),(1212,4612122915975459274772),(1213,11342708889),(1214,130299040931876),(1215,1062975421309165769),(1216,8560118009301436801160),(1217,69822948237334),(1218,571990141984718890),(1219,4612140928723895885849),(1220,1099004218328064201),(1221,16980418724),(1222,59380540940324),(1223,12282306717),(1224,7969952822024025161860),(1225,1031438675689709737),(1226,9002970490153102155909),(1227,1099007517265797316),(1228,64079451742694310860136532),(1229,17114267808),(1230,1139541563380924624),(1231,1148513023473983642),(1232,140200082014365),(1233,8560320698775009304709),(1234,11678261401),(1235,1139531116543770772),(1236,9003042551046480740557),(1237,7859263336088862007444),(1238,562980193548214308),(1239,3800358072196287201288),(1240,3800484172986323378212),(1241,9002984002601855918242),(1242,7416419872882348507272),(1243,62871558972274656884695180),(1244,32439150157865),(1245,37782916828106975730958372),(1246,73753035317191153861173381),(1247,9335097462319765684400),(1248,328785314464317460),(1249,119859250946199),(1250,9002984002601855762589),(1251,531457195314110505),(1252,53199119402182096639008866),(1253,1062960024790573201),(1254,129757943038121),(1255,102816686669977),(1256,524947030216778343764529938564),(1257,65288783422205408773849233),(1258,1053962173867958469),(1259,9261328500421825994916),(1260,16980287614),(1261,3246955742287815188500),(1262,3726656682439263985684),(1263,118781315506006525321723908),(1264,6899893028268597837976),(1265,31435797948646748888268820),(1266,102815948316813),(1267,486445391383535689),(1268,414379550068875332),(1269,17047142519),(1270,12550676637),(1271,16980443365),(1272,125906229543081),(1273,1031440325292630162),(1274,414379000178352148),(1275,1062978717226475660),(1276,102814874550412),(1277,531485236082286662),(1278,463926292795432998),(1279,47832447205401),(1280,3394597273062567346196),(1281,68723436593172),(1282,454893802491289620),(1283,1582191373794443236556237485244420),(1284,4612122915975459389460),(1285,959366238043398301),(1286,531454996156563478),(1287,1098981125563646100),(1288,99517145055380),(1289,73752740097214086483476628),(1290,2072787),(1291,102816149741721),(1292,3246874668697624141832),(1293,3247018800378709966856),(1294,3837377677628094578708),(1295,779209057466744977),(1296,905324691513983121),(1297,12550865053),(1298,75566866754954021261688934),(1299,6899875012220888047756),(1300,1148547659163574373),(1301,12282241177),(1302,101166412464273),(1303,4353827965997123420182),(1304,55529297059885),(1305,270246217769132073),(1306,1026913077574344741),(1307,139103992881254),(1308,75566497644411817886539930),(1309,101165808410761),(1310,1062975419295539364),(1311,91817140215858),(1312,9076798002144061104275),(1313,3837377677628765667349),(1314,584377824689584564925824147476),(1315,1139540463868788838),(1316,76473192148755271688798409),(1317,67707705040156482633744480),(1318,130855642439825),(1319,12349448352),(1320,3691421734),(1321,56628540252201),(1322,1026915276597567525),(1323,123155503587413),(1324,1044961020786090153),(1325,29017097570010325697298438),(1326,16980336853),(1327,1044961020786090148),(1328,257522056942901639629253148693),(1329,1098996520873828500),(1330,6715425587531502321816),(1331,382838957366747161),(1332,837755300986986549),(1333,139649520476204),(1334,7933059333877948137574),(1335,8191327264457341984921),(1336,17046929533),(1337,604182445806381056961495072864),(1338,31435797935126603150729241),(1339,3984965149811403948052),(1340,48362825728824130874597426),(1341,396188267521977052734062764082),(1342,1148555360443547750),(1343,30528623955072464741277704),(1344,4353823444802960932889),(1345,1008923424519356468),(1346,1008905834346872928),(1347,8449437544858776797320),(1348,96768365928601),(1349,1031419433027993733),(1350,50583374045204),(1351,109961364119641),(1352,123158725328985),(1353,1144024266716463193),(1354,999919527893885082),(1357,138003206545556),(1358,35228335144607766756400707748146356369),(1359,1026943871617933408),(1362,1053962173263970376),(1363,604184865318429938479321612420),(1364,3837170490052855488520),(1365,1582191373794258791633498526580740),(1367,1053962173263855674),(1368,139104595951660),(1369,1139548708125474840),(1370,1053962173263740972),(1371,16980541566),(1372,9297974263098257735804),(1373,1098979476296147091),(1375,1053962173263806516),(1376,139104596951092),(1377,31435797948646747076239365),(1378,1139541013557887076),(1379,9335119983066211516460),(1380,3837107435809445978117),(1381,2072749),(1382,137453652033695),(1383,30528623955072462795079700),(1384,463926291654434857),(1385,463926292661215268),(1386,116561655046169),(1387,101167217672229),(1388,8744225120831488237609),(1389,48380189507591),(1390,9334520931187173916692),(1391,1026915284315185189),(1393,9261364529219851952315),(1394,436899197540278292),(1395,17114833140),(1396,1053962173263708200),(1397,828761848849571973),(1398,139104597410027),(1399,65300374034207100688569364118008643590),(1400,2474746156930573076588095393259541),(1401,10883876259756947587076),(1402,396363501956341780),(1404,3247009785483343634437),(1405,134152700993684),(1407,3837251552646923583513),(1409,134152700993700),(1410,486445941138989091),(1411,3984965149811403989012),(1412,100067638698036),(1413,9335119974267567374380),(1414,382838957635182617),(1415,16980590773),(1416,139104126533676),(1417,123709957939360),(1418,1139541009933041716),(1420,3837125451857222836232),(1422,2072781),(1423,139100368863256),(1424,1135035763589218428),(1426,134698496720948),(1427,9003074083389556687011),(1429,2393517471826331020040672383205380),(1430,382838407476650009),(1431,9408938480160462266546),(1432,564532698138107373520033136656),(1433,31435318297265438485454873),(1434,1008905833206161504),(1436,31435318265738591692202009),(1437,562999987106652228),(1438,56628808704041),(1439,549471593823551514),(1441,55617266090219750353051716),(1442,1764762774113129236898307928883204),(1443,140204243247326),(1444,531457195313979417),(1446,499956736397221924),(1447,4501537032622934736915),(1448,815240603533221972),(1449,1062978718635786415),(1450,481942341511651369),(1451,123709488177312),(1452,9371666634660507205704),(1453,81919455436868),(1454,61661563200969705971122308),(1455,8781713156154645340357),(1456,923346236244992148),(1458,77077286047093522690736214),(1459,7379512870086816972872),(1460,69217681669002059599462444),(1461,1031425481885515820),(1462,32644723786277426981052457),(1464,4612154448320548675625),(1465,70126147119328882098208916),(1466,9408947486809692741830),(1467,47832447107097),(1468,14499438109751106387972),(1470,1139534415213011092),(1474,819750800968704165),(1475,604183655912945438888224719048),(1476,73752887684684622807531720),(1477,8560302678878136598664),(1479,7822162666963474751634),(1482,101167216762901),(1484,73752334255334215747051668),(1485,125906229469332),(1486,16980418686),(1487,1098997070629855380),(1490,11990680904179520684036),(1492,101166412439697),(1493,35667370430758769427931209),(1494,604186074354943536047022768328),(1495,463918595274367014),(1496,1098997070764351684),(1497,4353854988144777797702),(1499,1026941124987101316),(1500,9334881263146218397865),(1501,609131789255712101706524459157),(1502,6161744005855139651654),(1503,56221544649715656311455884),(1504,574464631308560197744541761685),(1505,139650259034238),(1506,3984965149811873849380),(1507,1044934630695026852),(1508,118780098020886115820675078),(1509,8449437547608025669768),(1510,11419141317886702109080378855371554576453769150468),(1511,3800425643785031442457),(1512,100066833784994),(1514,99517815881786),(1515,100065759912082),(1516,3800421132487614578713),(1517,73753035317191154599526573),(1519,35667112131297494144983062),(1522,604185469892033728732838142157),(1523,31435797935129352399659044),(1524,7969822189595405746312),(1525,959382731590189211),(1526,35667112131297494145056841),(1527,1053965472738410592),(1528,130307497607292),(1529,32644834507274265884655636),(1530,454892702174224403),(1531,6715371477258046119973),(1532,1126021967331369107),(1533,8560118005452542083217),(1534,8707678449441822711941),(1535,1026937276964839561),(1536,1139541012483833908),(1538,8560320691625230835845),(1541,17114833125),(1542,2150185509078721673959301611405318),(1543,17114833109),(1544,1026920231715643492),(1545,9371761233896812986494),(1546,1135006073687089211),(1547,4612154448320548937796),(1548,761192459732680849),(1549,8560118009301034123397),(1552,1139531116745236628),(1553,77078245480485829914345686),(1555,8781695137358022049953),(1557,31435650374687562141933576),(1558,8043622684385975894163),(1559,3800358068347996520473),(1560,7268485587786690797638),(1561,130306759041148),(1562,3726638666391285735444),(1564,7527046287531403542660),(1565,3984965149813551734804),(1567,486445391383437348),(1568,1144042962843959422),(1569,3837377684774920298501),(1570,3800421132487614603289),(1571,9335119974269716103252),(1573,9002826357370692771973),(1574,76773689407023226968768638),(1576,9297974255401676275756),(1578,99516809453721),(1579,75566940623002805772632227),(1580,139654889193569),(1581,563006585048506409),(1583,16980336821),(1584,65289410679056260041703569),(1585,47832447229977),(1586,7822234731704405164116),(1587,6644228134),(1588,1026937274548166740),(1589,1099007517265797284),(1590,972888033719558289),(1591,486445391383273517),(1592,125906229469350),(1594,2072811),(1595,986391133470040204),(1596,9003042531802678059156),(1598,81922005360693),(1599,486444290798067732),(1600,17114038326),(1601,138552692973652),(1602,3984960646214796615725),(1603,9334507393999207432212),(1606,1053968221517553861),(1607,140202765713462),(1608,579421832369809290518511001762),(1611,4320675717936463994628136173281428),(1613,1071986469257224337),(1614,130857723297937),(1615,604182446913329839115018109076),(1616,7711207445555250233352),(1618,129757943038097),(1620,138549740429352),(1621,8449617691592382103648),(1622,16980418747),(1624,138552827437142),(1625,7822234731705210650708),(1626,8264871014483444801632),(1629,4353827965996116385811),(1630,138550545735732),(1631,76473634906640188268044466),(1632,8449581680390435315910),(1633,30240126844950),(1634,7785057475544413298758),(1635,9335025395928627650713),(1637,8412616112100734443564),(1639,986391133470040212),(1640,3726679200437400870932),(1641,1139513522411446420),(1642,3800484190580187258921),(1643,450567),(1644,4949482416688578056022603790172324),(1646,887303694256808068),(1648,454910295165779973),(1649,815246651652546713),(1651,215511124738119),(1652,970580657874948922719985008662),(1653,463918595274367017),(1654,9371761230047717007486),(1655,1031425481885515909),(1656,1031425481885556869),(1657,1783493626253754412),(1658,122610110759111),(1659,6678527593585029709868),(1660,328789163828871193),(1661,138549740183592),(1662,9002853380617992831109),(1664,139103590449321),(1665,130857723297841),(1667,139105066909852),(1668,75566940623005555088785586),(1669,1031443076219084933),(1670,9002839869818506813524),(1671,31435797948640151952490501),(1674,76170185777458886386819196),(1675,8412688192242478907533),(1676,8265100700813488201824),(1677,959361839124422789),(1678,1130529414847176891),(1679,74357940935341590908985522),(1680,8265100711259184210016),(1681,631424986976054345315181068359),(1682,959369537115160733),(1683,631424986976054345316255056024),(1685,47832715681817),(1686,887297098059513989),(1687,2393579372455478598790872412848132),(1689,32644723754743982111301685),(1690,626453277144555715635190382632),(1691,382838957232463877),(1692,16980418779),(1695,16980418761),(1698,16980074677),(1699,17282012691426659095524608977703845892),(1700,1004350551364132889),(1701,7563980316871830511749),(1702,423386749323616326),(1703,7895737939986670592079),(1704,963835197349601359),(1705,16980025470),(1708,9297996750855864770585),(1709,1071982619355881673),(1711,139104127500388),(1712,102266795630643),(1714,1144036915261628574),(1715,1144052309028421790),(1716,9408947483511224983702),(1717,86321998758033),(1718,1067472972145860741),(1719,1044961021591658672),(1721,9408969993261010895003),(1722,981886984153948306),(1727,16980418597),(1729,959366237170933900),(1730,562980193548214313),(1731,3984951623619828949028),(1732,74357940975877835846017202),(1733,529902413682989954691817087001),(1734,1071984268153323665),(1735,70125372288515545213837457),(1736,4612082381929344245828),(1737,626473528976661823520239059092),(1738,75566866790984467414089906),(1739,9003065070144330571980),(1740,1135009372759621693),(1741,257522056795314166892698214405),(1742,4021719004379605180441),(1743,130307497607301),(1744,68723436593188),(1749,125906632220841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2445022,get4 s2445022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2445022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cd465a8d191539 0x2440d0816b13f2 0x2a5e3d287d700de 0x17962fb82fb0bc9) (w 0xe745b9846308e5 0x22c43c44638c9a 0x28cc3e24a99801e 0x2a762ef87e3068e)) (q (w 0x177c54c88ef1149 0x1ae445548ef858e 0x84c2ef88ef1543 0x177c4d687e291df) (w 0x2ab648d8aa09547 0xca43c18d2f012e 0x213415f85a104a2 0x1bac452821310f6))) (q (q (w 0x93c1638a5111de 0x2a8c0e281df0bbe 0x3232128c7e3153a 0x94464748ef965e) (w 0x2502128c5df1542 0x2886116831f1442 0x31ba467c8cf105d 0x2a842ef4a9d8b86)) (q (w 0x2af635c85de9547 0x2a8c192819d1335 0x2e12570c2510ffe 0x22c2fb8555051e) (w 0x248437e428f9532 0x1a3457bc35b0902 0x22c4c48bef15fb 0x2c5e4a883ba9603)))) (q (q (q (w 0x172458085d517de 0x22c0cd8597051e 0x2394167882e8b2f 0x3c2cb4b0186a6) (w 0x2b8657087a48b2f 0x2c6e4cd81a51235 0xc0a591c22904a9 0x11ca594c6511a42)) (q (w 0x2c042cb4b2f873a 0x9443ff86510f8a 0x268c5424b37902e 0x16841918b290c82) (w 0x2ca612887ff03fa 0x34843288afb166d 0x2ca659482510ffe 0xb6c0f683230605))) (q (q (w 0x11142238c22966f 0x75c3ee4b418c76 0x15bc5e347dd8fc6 0x252a5a5c1ed0452) (w 0x15c464f4b638b3e 0xe041e383af1006 0x14c509800f0116 0x1e0c4348a910b22)) (q (w 0x1f1407e865115c2 0x9443ff8cab0892 0x19446558449165e 0x2a4612887ff01fa) (w 0x23d42ac83a51509 0x1944045800f1522 0x22aa548c2510ffe 0xb6c41782831652))))) (q (q (q (q (w 0x2a4410c88f51a4a 0x2e6c3e281eb00e2 0x9443ff87a501fa 0x2cbe18c88689653) (w 0x1ffc07e865108e5 0xe745974b6f84a2 0x714655844916de 0x1f1454885871652)) (q (w 0x7ac03880fd1736 0x1e0c12887ff0f4a 0x170c31b4a9195c2 0x2a4445285df0fc6) (w 0x284446b87c48c6f 0x1ffc3d280fd0c6e 0x2a4445285c304a2 0x11ca31bc5df0fc6))) (q (q (w 0x15cc0cd8b410fba 0x2a7c3e286370ca2 0x22942ef87e30b86 0x1ffc3d280fd1522) (w 0x18de2ef8aa104a2 0x18dc1918b371495 0x1ffc32887a501fa 0xc8c539463784a2)) (q (w 0x1f7612887ff0f4a 0xc0e16b831b0605 0x23dc43489ff16c9 0x2a7c2e181d70b8e) (w 0x177c3f18597114a 0x1e0c3e286371122 0x27fa2cbc81715c2 0x165c5514a4b8b8e)))) (q (q (q (w 0x9443ff8afb0fba 0x2a465808aa094e7 0x1f743e285df14e6 0x9443ff8afb102e) (w 0x29ce08783f28fbb 0x1f141918ad71319 0x193c45285c311ae 0x1ffc2ef87e30fba)) (q (w 0x1cc44554ad784a2 0x71438c88690d72 0x170c31b88911422 0x1f8c3ee864f114a) (w 0x2b5c12887ff0bbe 0x1d645504731857e 0x23dc52588691136 0x1cc43e28a9f03ae))) (q (q (w 0x1e0c31b889115ae 0x193c45285c315c2 0x1f8c12887ff0fba 0xd6455047318bbe) (w 0x1cc62ef8731102e 0x7d45818a91102d 0x22943278731166a 0x1ffc3f185df18b6)) (q (w 0x2f1a3eec7c504a2 0x25ac4cd489b8426 0x2cd455e82251156 0x1f7419187310f4a) (w 0x21a2112c2510ffe 0x22445e385a50f92 0x1f8c2e187dd0c6e 0x9443ff88a50bbe)))))) (q (q (q (q (q (w 0x1f240f68b348f93 0x1cc412887ff044a 0x8c54241ed8fba 0xafc3988bcb13e2) (w 0x9443ff87dd0646 0x2d2c59a41ed83da 0x1ffc1188b34844b 0x8c60f6873104a2)) (q (w 0x1bf42e188f710d1 0x12041ad88a51242 0x1f142cb86290c9e 0x18dc44887e30bbe) (w 0x165e12887ff03da 0x8c435c88ab044a 0x1cc412887ff0bbe 0x19b42f2422583da))) (q (q (w 0x2a642cb82bf0ade 0x1ae4455819b0ae6 0x8940f685df0d2e 0x7b41ac8aa283db) (w 0x7146d087fe83db 0x8c61b38816844b 0x9466b5891d02c9 0x244172801702a6)) (q (w 0xa0c455401783da 0x84c113891b102e 0x2a1413e81c300de 0x2cd44ab862b01f2) (w 0xacc19181f707d6 0xd0c199422783da 0x25ac1b783230ffe 0x19e4159825b052e)))) (q (q (q (w 0x263c40b82cf0bbe 0x1bc556425b83da 0x96c0f682b304fa 0x89c11242b38bbe) (w 0x89615985df04b6 0x168413f82990c15 0x2a82113c1f90bae 0x20bc12dc5df06a6)) (q (w 0xee45dd4225844a 0x8943d242b38ae2 0xcce1928b1a844b 0x1f141ac8b01102d) (w 0x165e2ef8aa1044a 0x229454f8ac31655 0x25c32d82cf0e52 0xd6448d88170656))) (q (q (w 0x213455e88ab1342 0x1e9411287c510f6 0x165c0f687830572 0x224452b825b105e) (w 0x35cc20786b684b7 0x267c50f8a4d01c2 0x66c1a9835d1236 0x7b40ce8aa30ae6)) (q (w 0x96e2cb825b0f4a 0x179632880ff19f9 0xbf418082011509 0x18de12d865103da) (w 0x20ba37ecda1105d 0x177c1a187a50eba 0xbd4398c25b03da 0x2b423aec7c503b6))))) (q (q (q (q (w 0x241a1e1c9af0786 0xa9a3c1c39d098a 0x1bf204ec09d0dea 0x177c39487ff038a) (w 0x19342cb85d70cd6 0x5a153c25b03da 0x3c3b282a71a3a 0x165c2eb866b040a)) (q (w 0xa9e0f6825b0c9a 0x22c32285310461 0x11240e287290ffe 0x7cc00787650066) (w 0x19342cb85d70cd6 0x1e92118c25b03da 0xb9437e42a7854e 0x1ca43ff8205038a))) (q (q (w 0x165c2eb866b0bbe 0xb960f6825b0c9a 0x119c1188ae3119d 0x71417282a70e62) (w 0x193433587ff0eca 0x7b42eb8729001e 0x2fba118c59704b6 0xa9e0f685cd0bba)) (q (w 0x8c4067875d1149 0xb9612d8a83044a 0xa14307840707a5 0xa9c4a88aa08deb) (w 0x2fac23784cb0dea 0x309c509841f02d2 0x25ac4f681930aee 0x165c12d85df033a)))) (q (q (q (w 0x7b415c823105ca 0x5a4172816a82d3 0x64c20f8a128327 0x64e172823104b6) (w 0x2a5c46f8343105d 0x229411287c50bbe 0x205c0f682b90462 0x64c19283210ffe)) (q (w 0x7b415c816906de 0x2a5c41741698f4a 0x22940ed85df1b42 0xae411287c50462) (w 0xf34238419383da 0xc5e18b86d0854f 0xc5c2cc83cf054d 0x2a8c0cd85731682))) (q (q (w 0x64c3ff82b90c6e 0x8940f681690a2a 0x5a6172859704b6 0x20bc00b89ed1a35) (w 0x177c0f687a51b42 0x1ffc0ed862905ca 0x229412d81690ca2 0x5e11287c50462)) (q (w 0x5a620a84190ac1 0x2cca0c9c49d17d9 0x161c0b441ed8966 0x24c0424225849e) (w 0x154412c423189ee 0x18c5c582bf125e 0x221a12dc5a1098e 0x222c00b86bf1816))))))) (q (q (q (q (q (q (w 0x12b44788d50854f 0x96c3bd823110e6 0x8c6127888b054e 0x27bc153c6b9110d) (w 0x5a42c288610462 0x8943de85a1049e 0x21fc2bf8168844b 0x27ba112c24f044a)) (q (w 0x894294887f0b42 0x26e456587da8463 0x8c43de8749104e 0x21fc15386470ba6) (w 0x209a118c2250a52 0xd1c1a08887195a 0xd0c1a9882685cb 0xb943ed8acb110e))) (q (q (w 0x8ec367805485cb 0xb341e4801f0d86 0xbbc2b382f10e0e 0x199c5ba88730952) (w 0x21842c2819310ee 0x1054209824f007a 0x1f43a384170832 0x14bc30f8621107a)) (q (w 0x21fc118888b05ca 0x1ef202ac2250a52 0x1c1c3bd825b11e6 0x24c43ed82e50c42) (w 0x21fc118888b00aa 0x2120c9c2250a52 0x64c43984f711e2 0x894294887f00aa)))) (q (q (q (w 0x221a02ac2311116 0x232443f41938d7e 0x5c35f88870d06 0x222c112852900aa) (w 0x187c0b440558462 0x24fa118c479044b 0x96e20a84130b02 0x7b2172cba50729)) (q (w 0x331c3ce41ed8b22 0x203a1cac2a7062f 0x2534084811d1082 0xf3643b84450a02) (w 0x11141e683951115 0x12a400b887710e6 0xf0424a84af093a 0x104c20a81ed0ef6))) (q (q (w 0x21dc662846a872b 0x105c20a84c311c6 0x1af400b43cf8c92 0xf3e12782a7079e) (w 0x222c35f8c0f110d 0x33c49b44f7879e 0x724172458185e6 0x110c084858103b6)) (q (w 0xf3423c847f0c46 0x222c27b80170986 0x105c20a8453079e 0xe0441e83e10e8e) (w 0x18ec3aa42e5849e 0x474506880e879b 0x8ec1e6894d0212 0x140425e8055049e))))) (q (q (q (q (w 0x209c34787548477 0xa9c445823b1b42 0x1543348055110e 0xf3633481928477) (w 0x354443f823b002e 0xe041728873070e 0xf241e280450096 0x16440f6877b072a)) (q (w 0x15420a8413049e 0x1541e6404b8782 0xb962c5893e8477 0x1054209823b10fe) (w 0x28c43ed423b895e 0xd4c2fb88270bb6 0x15bc35f8887057e 0x222c02587bd00aa))) (q (q (w 0x221c4d6880e872b 0x1f6c0e280b10e96 0x22c32687450ab2 0x21cc1ca887f0ada) (w 0x12c3de80550476 0x64a11dc88b0a26 0x104c1e240b18162 0x8ec1c084af082a)) (q (w 0x162c058887e8477 0x222c28980550476 0x34e464640b18d7a 0x8ee15f89bf1a02) (w 0x784311812b05e5 0x21dc3ed847908fe 0xf3c4718acb0ef6 0xf141c0838710e6)))) (q (q (q (w 0x8ec43f858b0792 0x105c20a8413146e 0x2c400b82a70ade 0x93c02a804b0f7a) (w 0xa9c22283168477 0x12a43bd887710e6 0x8ec24a84b3093a 0x66c460891a8477)) (q (w 0x1542b7823b1116 0x2c400b804b0f7a 0x15c41dc83488097 0x1a143438a488163) (w 0x120c37d423b8c76 0x243c44482b3017e 0x15c41dc844516fa 0x128443988770c92))) (q (q (w 0xace24a877b095a 0xc5e33286bd1115 0x1bea1a4c2bf142d 0xe5600a80130016) (w 0x5c260823b0d49 0x1544398649062e 0x26721e6c04b10c2 0x13fc58943cf8aea)) (q (w 0x24842ec8199072a 0x120e21786110c12 0x25a45ab82b31aa1 0x13de58e83948567) (w 0x120c2bb88e90565 0xf34127842f079e 0x12c4308317002e 0x218402a851500aa)))))) (q (q (q (q (q (w 0x130400b42b38096 0x68e0d18016879b 0x5a241c4c3002d 0x10ac00b419f833e) (w 0x130628080168857 0x5a261c4fd002d 0x141400b44fd89fe 0x1406281801689ff)) (q (w 0x5a217c42f002d 0x10d400b44318862 0x140e28b8016886b 0x5a263c4c7002d) (w 0x12f400b44bb8976 0x12d625a8016897b 0x5a282c519002d 0x13ec00b41a98352))) (q (q (w 0x6660cc801689f7 0x5a0cbc197002d 0x69c00b41ab8356 0x145e2928016834f) (w 0x5a28cc51b002d 0x148400b451b8a3e 0x5e28e80168a3f 0x10da286c5130a19)) (q (w 0x144c26544378a26 0x6b628981ac8997 0x2962266c5130999 0xcb46cc45138b42) (w 0x148604489a48a3b 0x356a11dc3cd0475 0xc7c00245258852 0x160604389b6800b)))) (q (q (q (w 0x2f922cbc65f17d9 0x162418c45df87da 0x128e02584a28633 0xa3a24fc49f179d) (w 0x1984697428f801e 0x18de33188108b13 0x198626381a90a2d 0x12ec334cd4d10ed)) (q (w 0x24842bb86108d9f 0x5fc0d586f5812a 0x13da37ec5190a2e 0x1cc635284f78d0e) (w 0xc5c28a842f079e 0xace15987f70c96 0xc5e20b84150b39 0x1fdc3258c750e61))) (q (q (w 0xace15988610096 0x167620a841305c9 0x13043a947318952 0x105c11285968e8b) (w 0x21dc24e82258cbe 0x10bc30947478b0a 0x105c20a82308e93 0xc5c43942318cbe)) (q (w 0x8962c28224862f 0x197e21d849908f1 0x1fda3a5c0f31421 0xace1598055161e) (w 0xace159868509ed 0x199c27bc4c1168d 0x146c05785188eab 0x81c07b80648ebb))))) (q (q (q (q (w 0x1c0c1ed83d703fa 0xf34441839d0b2a 0xe0423540658a46 0x1c0e35c888a87b7) (w 0x89415988870bfa 0x1e762c58230844b 0x14c40788750f79 0xa9c1e4810f1116)) (q (w 0x21fc2c5879d08fe 0x21841dd8659044a 0x120c1e688770ef6 0x10542098495096a) (w 0xf6a1e4c2b3082e 0x104c23c83c50872 0x1fdc3288417082a 0x246a1edc49d0096))) (q (q (w 0x162c1ed4479886a 0x10ac28c47a58792 0x1f262228b868f8b 0x1d4a3eec2a71115) (w 0x1fc03e87a50f92 0xf9c1f283e10102 0x12c3fb86510f8a 0x1e96430887f0792)) (q (w 0x2d1c0cd89510729 0x195432c888b0ea6 0x1fc03e87a50ca6 0xf9c1f283e10102) (w 0x14623d2c3c90f8a 0xf243d287e3885e 0x14a432b81688f4b 0x1e9643f87a50afe)))) (q (q (q (w 0x1f8a3ffc2b3054d 0xd4c0ad47e38792 0x137400880fd02f2 0x111c28d89b308de) (w 0x199c3a3415b8d1a 0x56c1ca8b470ae6 0x19343e287ff1116 0x1f8c43083c90f4a)) (q (w 0xf260fa86fa82b7 0x2184025815b0fed 0x16142b3415b8fc6 0x1bec10982290cae) (w 0x3fc07b80eb1782 0xf0420c841512be 0x159e02587f703fa 0x1bee02583230fed))) (q (q (w 0x12d467a822510ed 0x159a112c3c1092a 0x56c11285a10df6 0x19643a2888a844b) (w 0x20403f807d0caa 0x159e1f383e507c2 0x1bee20a841303d9 0xeec24e82310bf9)) (q (w 0x1ffc44584c110ee 0x8943de85910782 0x134c235422582b6 0xe5448f89888463) (w 0xe742cf89970462 0x2182118c64d079a 0x8960ad8231044a 0x17d20b4c52902d1)))))))) (q (q (q (q (q (q (q (w 0x16ec3de87db03ae 0x66c15082ad0556 0x14542cc87610ae6 0x1ffc44584ff02d2) (w 0x159c112887f085e 0x6a409f416982b6 0x5a41ed88608463 0x5a643b815b0ace)) (q (w 0x43c4458875101d 0x1bec3de847f054e 0x33d43bd88610f3a 0x5a424a8483079a) (w 0xacc20b841510ee 0x56c2b3822510fe 0xa9e3ff888a82d3 0x5a60ad81690982))) (q (q (w 0x92e308824b077d 0x15d404a84fd0729 0xf741cb824b0aee 0xf340ad8c6d07ae) (w 0x5fc28b424b885e 0xf340ad8061012a 0x26cc17b89b482ff 0x134c27e89390c8a)) (q (w 0x5fc1ef89d509aa 0x56c0ae85770ad6 0x92c21783cd0ca2 0x5fc4ea83de82bb) (w 0x184415682af09fa 0x10bc1e6815b02ba 0xab427f87dc82bb 0x10bc0ae85750c22)))) (q (q (q (w 0x162c2bf87bd10c2 0xacc0b4857d0b1a 0x5760ad822510fe 0x222c27f89210b31) (w 0x218421780550ffe 0x56c0ae87f70096 0x227c04588ee82b7 0x1afc0ad415d888a)) (q (w 0x64a0adc2b3110e 0x56c18b41698566 0x1d4c11c875882ff 0x1fc1f083e502fe) (w 0x1f741f3807d0102 0x16c1ca41938566 0x1224225844d06fa 0x1ffc44585ef0982))) (q (q (w 0x164c11481690976 0x5fc3a985710772 0xf84040807f00fa 0x1ef429183e707ca) (w 0x2c5c6cf405b8326 0x1ffc445819b0bfa 0x15b40fe8aa70aaa 0x1fdc327815b0116)) (q (w 0x5fe02d88610096 0x15620c9c2070791 0x29040c98225801e 0xf1425e84c10702) (w 0x222c3bd85731aa2 0x196c3ff86fb02d2 0x12a404584150826 0x1fdc327815b10e6))))) (q (q (q (q (w 0x5fc3de85910096 0xc0a125c05b10c2 0x56c2ac8aa70062 0x218402587f70c9e) (w 0x10542098c30855f 0x16440ad88730952 0x16c430817f0f7a 0x191434682a682ff)) (q (w 0x154c2ea8395089e 0xabc0c9817f132e 0x203c29882d7001e 0x12c3fb864f0496) (w 0x12e045805b10c2 0x16e0ad873110e5 0xee425d842f07ad 0xee425d83d682ff))) (q (q (w 0x56c43984171a9e 0x64e0b4842f0a2a 0x1264252817f0ea5 0xf84040807f00fa) (w 0x56c43983e707ca 0x363c17d417f8a2a 0x25441ca83650852 0x203c0cd83b90ce2)) (q (w 0x196432d888b0ea6 0x20403f807d0caa 0x14541f383e507c2 0x18240cd87028497) (w 0xa9e1598887081a 0x10541ee83b90cd1 0x1b3c0ad8873082e 0x105415383a717fe)))) (q (q (q (w 0x12c0ad8873082e 0x145402d8860854f 0x12c43f8169054e 0x145449f886080b7) (w 0x21cc20a84130afa 0xa9e025887f02b6 0x162c1c386d50a89 0x92c44588610336)) (q (w 0x56c43986150caa 0xa9c02d804b10fe 0x56c2ce88728497 0x2182153c04b10fe) (w 0x16c12582a70326 0x64e35f842e80b7 0x16e02d82b3110e 0x104c02d82e510c1))) (q (q (w 0x21fc0ad8873082a 0x1404149405b8096 0x146428b86090c26 0x5fc1ee8bff081a) (w 0x21841dc8515085e 0x126425284a90ea6 0x1fc03e805b092a 0xf9c1f283e10102)) (q (w 0x12e025815b10e6 0x16e21881ab002d 0x106420a85871041 0x1f720bfc04b0cae) (w 0x12ec159805b1236 0x10545de8c708497 0x161402a87f70832 0x195c254825b1662)))))) (q (q (q (q (q (w 0x1fc0ad88730096 0x1f404083e107ca 0x12f4537405587ce 0x1bec0bf877b101e) (w 0x218401e80550f7a 0x1f7202ac04b0496 0x15615980550982 0x21da03ec1990129)) (q (w 0x105c20a80550cbe 0x12c32b815b10e6 0x7f4491404b82d2 0x136426d864480ab) (w 0x206269887c80ff 0x30c0ac85b50025 0x57c0148411020a 0x57e00a8c9082b7))) (q (q (w 0x5a63d087070ed5 0xeea0bfc1ab1281 0x486411822d0242 0x82600380110411) (w 0x281a125c42b0a2d 0x12c32e425b8096 0xa9e02586c88527 0x2aaa157c04b0e15)) (q (w 0x12c04142b38096 0xb96025870c8107 0xfa2181c04b0db1 0x12c48943178096) (w 0xe560258b2a86cb 0x23421d3c04b14b5 0x12c37243b98096 0xf260258c0c878b)))) (q (q (q (w 0x2d1201ac04b0069 0x12c1bb43db8096 0xf86025858886ef 0x23121f2c04b1a8d) (w 0x12c5e643e78096 0x104e02584de87d3 0x13d220ac04b0ef9 0x12c1ba44178096)) (q (w 0xdd636382a68097 0x50653188fb0281 0x194c4f584f71029 0xeec4a880128833) (w 0x22b40cd85c90baa 0x29f2214c08b051e 0x3c3b244318ae6 0x163446488b0889b))) (q (q (w 0x2354458444f8d56 0x1a9c31085bb0ba6 0x113e22781d312de 0x1aac2278b0f100d) (w 0x11ae56587ea889f 0x111c42f444f889e 0x193463586da89a7 0x6ac0cc86f489ab)) (q (w 0x145425d86fc89b3 0x68c4aa44db885e 0x13d621784d889bf 0x4fa27bc0f70a1d) (w 0x2502287c0f7064a 0xc840d4814300be 0x6e4019411d823a 0x1a442dc87430412))))) (q (q (q (q (w 0x15d463589970b92 0x55c12841b98116 0x128444742098d26 0x5ac0a9899884a3) (w 0x2ff22b3c09102ca 0x1fe40bc8d4b1ada 0x8242b38c2d0e9a 0x5e604882d916a2)) (q (w 0x159e2e485d51015 0x1d222b5c06104a5 0x173440545898b4a 0x68c28f45938bba) (w 0x183a2cec7a10b33 0x6743d045b5886a 0x212449d874c8bdf 0x185616c83251252))) (q (q (w 0x75415182a504b5 0x14c18c8c2f1552 0x2cf441546538432 0x10743d0465d8c2a) (w 0x194c3ef8b3d1056 0x161c422865d0efe 0x107652987fb10ca 0x33c18281c50631)) (q (w 0x20ac30a877f1382 0xb1416382cf0ff6 0x86432b841d0626 0x294c3fd441d90ca) (w 0xc4a20ec41d0c9e 0xf2416986250176 0x254444c86730bd2 0x164c5828545099e)))) (q (q (q (w 0x1f7c15c860b0b76 0x1d3c2c18b710bce 0x219410c85870cae 0x224c29482390a6e) (w 0x1f7a05dc897083a 0x17a62dd85db11ae 0xae411e81d70fbd 0x179c2f4860b0542)) (q (w 0x224c29b80bb0b06 0x8642c38239083a 0xf7621783dc8177 0x246c20ec6b91131) (w 0x160e54487a08a6f 0x1e8230ac5d9188d 0x6ac04a417982f2 0xaac307465d8332))) (q (q (w 0x130c23c859c8cbf 0x1ae444c86bf0b26 0x164c2ed88968b27 0xa022cec6a70b27) (w 0x1d43d0428191b6 0xfbc0bc85930502 0x183c35f842a8503 0x225c2c982b90502)) (q (w 0x58403b42818b3a 0xa1452780290146 0xae40fb832307d6 0x10d40cd860e80ef) (w 0xb3c051c91b11ca 0x1ae444c83591026 0xae403b87c10d7e 0x225c2c981791056))))))) (q (q (q (q (q (q (w 0x122203bc2810b3a 0x6ac48d41618982 0x343455d8cb282f3 0x25040d580048503) (w 0x16760d5836e8b27 0x19a61ae891b055a 0x14a402584ed0b2d 0x1dfc1938b1a8097)) (q (w 0x204c66a87c1093e 0x1ae463244ed9126 0x13b444c849f0efe 0x224c4098cd50f82) (w 0x5fe0bf895489db 0x13b435e84df0f41 0x19c61ac88988b2f 0x1e82276c4ed0b2e))) (q (q (w 0x1f7c62d87c1131e 0x123a2cbc89300ee 0x1f0465980bf018a 0x5fc25984cd13b6) (w 0x1d5c067818d0efe 0x245c5818afb12aa 0x19bc1e0803d0b2e 0xf82247c4ed111e)) (q (w 0xa043d04597812e 0x223c05d87c10646 0x123c40983c109da 0x1b2630a86a68cdf) (w 0x124a367c6a50d0e 0xbf45dd81350a0a 0xafc01e813586de 0x223c05d87c10646)))) (q (q (q (w 0x18b431383c109da 0x245c2e18c3f038a 0x224c24788130cde 0xbf2282c0770fbe) (w 0x71428284cd1776 0x18b448b85c3187e 0x1dc3ef866f0c4e 0x1f04191803d1126)) (q (w 0x223c24788130176 0x160a266c3c109da 0x2ec3e084cd057e 0x13b4447848f1026) (w 0x10bc330448f8782 0x13b62638516899b 0x1844282c5b10abd 0x21942d2842f0b12))) (q (q (w 0x1f0444c86bd091e 0x1f022afc7c1057e 0x10cc48d4583857e 0x157e2af848f10ca) (w 0x26342b181c51135 0x18442dd85e70b63 0x14a432b855f0c26 0x1f042d288930afe)) (q (w 0x123e2c1848f10ca 0x15fc29486570b61 0x170c35388968abf 0x1dc3ef88d70b76) (w 0x5a247c48f1126 0x130402d835b00fa 0x1b2444b4583885e 0x266a2d8c89718be))))) (q (q (q (q (w 0xc9435c88990bde 0x11e430845ef8b62 0x149c1fd466f8336 0x14c11f8b710426) (w 0x1f0443283bb03ae 0x15cc2be856f0a2a 0x6ac28f46c98336 0x202c29b842d0dab)) (q (w 0x1b242608951168e 0x224c3ef86bf0cde 0x14de0cd85730efe 0x14dc364c35d1241) (w 0x17bc2d8848f00ee 0x143203bc5b1083a 0x1d92247c4310902 0x66c2fe800f16be))) (q (q (w 0x172457e880a8a6f 0x22c32789890a6e 0x32744a0453780ee 0xeec4a88567051e) (w 0x10742fe819b0a6e 0x107603b800f0c9e 0x3c20e89ef112d 0x1ae444b441d80ee)) (q (w 0x1dc20e881b0b63 0x254429b83ba8bdf 0x17bc44c85fd0336 0x10740fe88a70ace) (w 0x51220ec0770c9e 0x10d43084537833e 0x17be5a883048acf 0x1b6603b86ed0b61)))) (q (q (q (w 0x6843d046718ce2 0x266c36c88991236 0x362a36dc6d91132 0x160a05dc8650176) (w 0x223c35f85838976 0x225c36c889914e6 0xc943bf80bb0dda 0x204c36d83230f82)) (q (w 0x1de03b841d0ce2 0x2ee2a984070c11 0x193c57d893b16a1 0x24a4678874c883b) (w 0x10722a9c93b0c9e 0x16145d5441d8636 0x1b6632784208ce3 0x2c0a36dc6510841))) (q (q (w 0x338c3d646e58c96 0x30ec1f8854c8deb 0xe1c37a87eb0b86 0x226436c88b10b16) (w 0x192c21043f18db6 0xfc437ac8b70843 0x1fac2e186f487e3 0x1eb436c88b119c6)) (q (w 0x22c41938b428df7 0x1bec3d680ef0db2 0x13944f488a28df7 0x2582381c4c7097e) (w 0x38c5f4470b8456 0x95412b8c13055a 0x15fc2be8063064e 0x25212ac6d91162)))))) (q (q (q (q (q (w 0x33b45f481450a42 0x15fc38582550452 0x18c2be86d91162 0x1c0c37a4255864e) (w 0x1b6c44c86fb04aa 0x316212ac3f110e2 0x21c426384218842 0x10bc1ef452187e2)) (q (w 0x3bc29b43df8b4a 0x148421083de8a6f 0x21c403182550702 0x14dc3d6425587e2) (w 0x125436d8899094a 0xfc4438806304aa 0x142c17e4255864e 0xc8c55d893d1826))) (q (q (w 0x1fac0d18a4e87bf 0x30ec23085c309ca 0x1b5c3f543f18b16 0x33c17e83eb038a) (w 0xf7c32588b707e2 0x2d621f8c7ad0646 0x118449a84e50346 0x187c6c883768843)) (q (w 0x7143f585c30a96 0x36406982fd07d6 0x22dc59d8421019e 0xc8c3b383df0c96) (w 0xfc43d682550f16 0x10861ef87ac87e3 0x138411444618c96 0xfac2d28bc70a16)))) (q (q (q (w 0x1fac15f81f704fe 0x18420fbc5bb0b86 0xafc2af85e70326 0x64c0fb87ac8327) (w 0x21c423088b70b4a 0x25aa0c9c3f1070e 0xc8c1ef836f0b4e 0x64e0c987ad057e)) (q (w 0x64c458864f0841 0x64e12a878b095a 0x64c44c86510841 0xf341d541939786) (w 0x3ac4d981f788e6 0x4632880070022 0x27da12ac5a31295 0x28c423543ab8b9a))) (q (q (w 0x2c3c4038b9d1162 0x31da1efc8370d56 0x288c104836d02b6 0x1c4c353862f0692) (w 0x1aac58783df041e 0x8240678b0687bf 0x16ec2ec858d1882 0x22c438986a70c5e)) (q (w 0x1aac5878807173a 0xfc419e883687e3 0x1fac5ce88b103c2 0x1aac58788071596) (w 0xf7c58e8c4087e3 0xf7e56583f10f9a 0xfc6217819f09d9 0x1c821efcc7507bd))))) (q (q (q (q (w 0x10864948aeb12ae 0x3132230c1dd1591 0x2cc04a446b93da 0xa14133840909db) (w 0x1c84017888d0046 0x1d40b38153029e 0x27944fc40238122 0x27b40118c4102ae)) (q (w 0xeaa011c2b708d6 0xfe4173872100e6 0x8e048802307de 0xc3c08582150d85) (w 0xf62048cb7913be 0x1c820a7c0a50142 0x24ec55d850b19de 0x96c37088d8856f))) (q (q (w 0xb9e087810d054e 0x35e0ec80d71285 0x244441b80230f59 0x361a1d5c6970686) (w 0x1552235c1e10b86 0xc8c3b6450b8116 0xa40b34521864a 0x1ae441a453782ca)) (q (w 0x110c088847a8a97 0x1b6637685e08abf 0x17843248a9b0d49 0x1e9c50280cf0906) (w 0x1bd610a830e8db7 0x1af43d086d90db5 0x1e5404b87d68db3 0x1e3c6708a3107b6)))) (q (q (q (w 0x1e5c3768acb0f4e 0x1b644208113058e 0x25ea36cc6b90f56 0x1e3435e86db8352) (w 0xe3c20b46d98db2 0x6bc49d87a7092e 0x3cc07189350e4a 0x1cac3cb865b019e)) (q (w 0x1d2a071c6d90f22 0x1e3405687250e3a 0x105e192864b1252 0x61c37184c7027d) (w 0x61e66982fd06d2 0x16344d88b5501c5 0x1e3c3d38af5038a 0x24ec24c843b05fe))) (q (q (w 0x1c943d082db12b2 0x61c06780f301ee 0xa8414884170472 0xc940d4892906de) (w 0x192c35e86ad0612 0x38e36c87910bc2 0x43c4c18d450f29 0x4c20c3c0e30ed6)) (q (w 0x14c15182a5074e 0x136428f449799f2 0x61e0c385e08db3 0x43c0c388410f21) (w 0x15ba071c0e30ed6 0x6f40408253001a 0x230c138833f0382 0x3ec03780a107ea))))))))) (q (q (q (q (q (q (q (q (w 0x55c0b2816701d2 0x147c2888d6707f2 0xafc1a887d7086a 0x3f40b2400d8346) (w 0x144424181570656 0x1f5c21a851f0a2e 0x61e51181a306a2 0x145c28884690411)) (q (w 0x1f5c31784350a3e 0x68c0c3800d06a2 0x23ec245851a801b 0x152a0c3c48301e2) (w 0x11dc35e800d020e 0x17ba083c3090d5a 0x24015802d108e 0x147a016c0fd08a6))) (q (q (w 0x23d42078c970856 0x59423988470892 0xb466e81a301fa 0x420dec1a31b06) (w 0x1fcc5f582dd0f7e 0x6f450580750306 0x3f46c18165005a 0xd0c3c440118346)) (q (w 0x2b2c13b81bd8ee2 0x340c384910022 0x68c18486ad08ee 0x14420c3c1070d7a) (w 0x1a1c56341c18316 0x2b0463a86a50682 0x440c38c150d4e 0x11dc0068491020e)))) (q (q (q (w 0x61e18486ad0d7a 0xca40dec9ff0379 0x70428d433f859e 0xc2419f832b0906) (w 0x305415c836f08ee 0x146c26b81648383 0x145a19fc48301e2 0x11a61e68351885e)) (q (w 0xb3c0e0833f0379 0x61c32886490346 0x61e35e86ad020e 0xdbc0b281831241) (w 0x13220dec32501de 0x70628f851b085e 0x25219fc44906f9 0x118a0cbc1a7032e))) (q (q (w 0x199c0b044638b46 0x1ee20b0c4b5088a 0x51207ac89701ea 0x145a245c1a90906) (w 0x17be4a0854b886a 0x24b44fe852f03d1 0x18c26383dc83d3 0x69e0d3851687bb)) (q (w 0x66c28a83bb07f5 0x16941ee452f90f2 0x1bee27e851e87bb 0x184a0c0c18109b9) (w 0x10d4282c6110a0a 0x12d448747038b42 0x160621985808e1b 0x1c760cf84830a35))))) (q (q (q (q (w 0x1e3a118c4830461 0x111c442473192ea 0x101c28b47438d0e 0x101e0d18bb10f92) (w 0x1faa3a2c6b90fd1 0x68c0b5474786a6 0x1fa435c87468e93 0x2346c44747841e)) (q (w 0x1d2e35e87ea811b 0x1dbc3f0811d0fb1 0x330208ec4990952 0x10bc1e68065010a) (w 0x95629a825480cb 0x214a24cc1f516d1 0x1d361e686a11272 0x11ca058c5150161))) (q (q (w 0x18ec342868713aa 0x1dee25a8bb08ea7 0x303c3bec6bf0fd1 0xd6c32e851e8f3b) (w 0x33c42b86a68f4b 0x1f4c164862905e6 0x18e431d863d197e 0x1a143438ab50c62)) (q (w 0x1f6e0d184688f7b 0x1e3a3eec35914d5 0x1ef44b647e3931e 0x1fa43f186ed15be) (w 0x147a3dec7df0fba 0x7ac3c747dd886a 0x1ef63ef87bd0f9e 0xdba3f1ca030fa5)))) (q (q (q (w 0x1fac35e865d1242 0xd561aa835706b2 0x125425684a50239 0x192c57d411d8f7a) (w 0x1fde2c88afe8fe7 0x2c341798d7f1829 0x36c1a987d30592 0xc6c3e783210ede)) (q (w 0x1fa23fcc7bd06aa 0x28042dd869b0d4e 0x29542c68a7705ea 0x1ebc08e87f90fca) (w 0xc843b780db063e 0x1ef41aa831b0f9e 0x1f9452a8c86823b 0x1dbc06d831f0f5e))) (q (q (w 0xd5418d87cf0642 0x1fac35c87e90f7a 0x1ae43f486ed023a 0x100a08ec11d0fd6) (w 0x23fc3d7435589ce 0x15742be85a1001e 0x1f4432d8943038a 0x16a42d585bb023a)) (q (w 0x1e92201c5bd0fca 0x1ef6260869b88f2 0x1d9402a85870f5d 0x1f94327857d0aba) (w 0x1ffe02a8a3c8ff3 0x1ffc3d788ff0899 0x100c3e7864f0ff2 0x4743e885bb0cb6)))))) (q (q (q (q (q (w 0x16f43f285a90b56 0x10bc13d8a8c8807 0x4743e887d90766 0xf2c00e81e684f7) (w 0x9ec1c3898715a6 0x108c2b185610436 0x1b8430586130bce 0x196c3d782bf0dde)) (q (w 0x79e294811d0fa2 0x10e419186670269 0x25e43e787e1038a 0x261c24f8ad3186a) (w 0x16943ec8ccb007a 0xafc514853d03ce 0x4743e881270f5e 0x4d42b785f6826b))) (q (q (w 0xabc2dd82bf062e 0x4d63d783550faa 0x79e3278055114d 0x250c34e81c51489) (w 0x79c3e782c705e2 0x1f443f285bb0ada 0x4d43f541e7823a 0x9ee04b891a826b)) (q (w 0x1f4c5a489c706ca 0x1f543f5873306a6 0x1f4432d813506aa 0x1f8209ac6b9023a) (w 0x1fac4bc89330f7a 0xd9620183810d72 0x4d61b2845d0269 0x278c0e28c550f1d)))) (q (q (q (w 0x14f43ec8ccb0b16 0x189421d87e086cb 0x10bc3b085290b06 0x4743e882cf0cb6) (w 0x1f3c21f87408807 0xd9461a858b13c6 0x1ccc20187d91996 0x4d43b785bb0faa)) (q (w 0xc944cd43658a7a 0xd4c3e944038352 0xabc18b83650877 0x1f543f5845d06aa) (w 0xd9434c861c86cb 0x1ebc0cd857886cb 0x1f4410982150436 0x1f64363830f023a))) (q (q (w 0xe3c311843f0fc2 0x2a341578317070e 0x11741aa89791412 0x1f4432d87d50e66) (w 0xd9427287eb023a 0xb4c5a743178d72 0x196c2c388fe86ab 0x3c64e891a86cb)) (q (w 0x16ec535844d8336 0x1ebc1b285bd0fca 0x1f4418b85ab0b52 0x16f40f3845d823a) (w 0xe6c53541e7862e 0x1dbc22e85a103ce 0xc5c2de87e5026a 0x6f60cf81bc826b))))) (q (q (q (q (w 0x1ae43f583530fc5 0xc5e4ff87e083cf 0xe6e08e87d10b06 0x2d244ed827b074d) (w 0x1ccc1cd87d9138e 0x4743e882cf0cb6 0x1f3c4cd83250ede 0x68c1a987d303ce)) (q (w 0x1ae43f586bf0f5e 0xc8c60a41e78f1e 0x9ee1a9899b0fa6 0x154171c64f05c5) (w 0x168446587cf0646 0x4743e88c7f0fca 0x1f640f3813508a6 0x160c1ad865d04f6))) (q (q (w 0x79a02ac1e70d2e 0x35240e0413592f6 0x4743e881350ede 0x5e402a87e108a6) (w 0x1e3a02ac6bf14d6 0x1ae43f582bf1342 0xb4401f41358646 0x1f443ea8733059e)) (q (w 0x13043f5403f823a 0x79e169824682f3 0x6e00d801f047d 0x4743e882cf0875) (w 0x1ebc35c87eb11ca 0x91e08e87d1026a 0x29aa13dcc1707d1 0x163411e82a10bee)))) (q (q (q (w 0x14542dd81350f5e 0xe6e123853d1996 0x28bc3f587590fc1 0xed4312830b0d72) (w 0x1b2c1f387050cee 0x91c32d87d50e66 0x1ebc08e87d1042a 0x266c3f5430b826a)) (q (w 0x1e3c3398325033a 0xc2c06983550ede 0x290c2de853f0736 0x163408e87d10cb6) (w 0x15401081350f5e 0x14f46658387071a 0xd5615085f48617 0x15cc28a819b0cde))) (q (q (w 0xc2c35c87eb0d7e 0x163429e82471996 0xf92185c1350f5e 0x6f43b780d901a6) (w 0x116c27384e50f1e 0x1ccc521830b1676 0x4d43d7858d00aa 0x187c21f827a837b)) (q (w 0x34c62a876e84f7 0x139c1f4830b8f1e 0x1f54399827b08b6 0x71409a87af0b1a) (w 0xe6e02a81bd003e 0xabe33a8677055d 0xabc312803f0d3d 0x15042a1830b0d8e))))))) (q (q (q (q (q (q (w 0xe6c22c8457071a 0x6f40e2801f0396 0x15432d87d50e66 0x1f4409a87af05d6) (w 0x22c112403f823a 0x1fac0078428837b 0x1264112c11d0d72 0x1bfc1c983c1037a)) (q (w 0x4d43ea87330d96 0xfc3f2864f048e 0xc2e02a80210702 0x249c35d83170edd) (w 0x6bc3278247044a 0xfc3f2849905a2 0x89608e87d1026a 0x28bc31b811309f1))) (q (q (w 0x1f6435d87e10cb6 0xe0c1da86b90d7e 0xc2c38a870507c6 0x1f5439986c70d96) (w 0x6f411281f50042 0x1f94327838100aa 0x1f4409a8247007e 0x6f424c80b5023a)) (q (w 0xfc3f2864f048e 0x68c0b240b58702 0x10e4065845b09ca 0x33c05a808b0c8a) (w 0x1e3c123857305ba 0x15401f87e50c9e 0x5ac208844c844b 0x1a3455a86bf0346)))) (q (q (q (w 0x91c3c782250d16 0x1f9424c8055019e 0x17f2112ca6b007e 0x164402983c7075e) (w 0x1ebc0de83a10fb2 0x1fac12380b5026a 0x2dac192876f0d72 0xc1416d82dd0e2e)) (q (w 0x1f943278055019e 0x306201fc225007e 0x2d648d88410212 0xcd209acc150875) (w 0x4d43e981470cf2 0x67c3f5835302ca 0x1dbc3c786bf0d72 0xfc3e782c701b6))) (q (q (w 0x4743e88055019e 0x68c53c40558d2e 0x13ac2af87e0833f 0x49c38e8a6301be) (w 0x1f4432d87d50e66 0x8963ef80cf023a 0x67a123c6670e19 0x33c08e87d1058e)) (q (w 0xd4c3e986790d7e 0xafc2b7866e833f 0x29441098a9915be 0x1dba185c11d0fa2) (w 0x12d424187e1093e 0x1f821c1c11d0fa2 0x2dc12380df093e 0x294442081b10212))))) (q (q (q (q (w 0xc2c3ed87d9007a 0x1543ef87d50e66 0x91e00f811d0fa2 0x6c606f81b103d1) (w 0x4d634b82eb0269 0x2ad20f4c4a900a9 0x2d1c0cd87c512a2 0x23f401e86670982)) (q (w 0x12541e084c10cce 0x1f7c24e87e1095e 0x1a9a185ca6b03d2 0x2ec437687c9081a) (w 0x1f8418587e90c92 0xc2e1e08495093a 0x1afc35c81790a31 0x5e423c87ea82f3))) (q (q (w 0x2ca0bcc6bf0d72 0x1fa20d2c1a50586 0x5e625c873102f2 0x1c5c00f81af0449) (w 0x120c68588fb05de 0x193422986bd05e2 0x6be08e87d1058e 0x32ec00f8ceb0361)) (q (w 0x17f41d883671196 0x1ccc3c781af0fd6 0xc2c229865b0faa 0x5e41dd87e1024e) (w 0x6be08e87d10782 0x30543c781070fd5 0x1f4417581af026a 0x1fa40bc87e1023a)))) (q (q (q (w 0x25dc11a87d2820f 0x15c2e4800f0f5e 0x190c1d18ab509aa 0x11b449c87170932) (w 0x23ec54d846f12e2 0x1f4435e84831a16 0x6be07b864d023a 0x1f441938ceb0f5d)) (q (w 0x17f45b581b1823a 0x1f3c07b81af0fd6 0x5e41dd87e1020e 0x152c04a41078782) (w 0x1204297829b032e 0x18d402b87af19aa 0x2a6c23789710c86 0x1f8408e87d10906))) (q (q (w 0x6be07b865102f2 0xf4a112c3050f9d 0xca11ac3ed088e 0x18ec2978473036e) (w 0x234c11a848f0c72 0x2f4429742358ae6 0x8d4112864105b6 0x3dc328811d0da2)) (q (w 0x2eda112c5730f9e 0x190424784731896 0x89401b86390c7e 0x1f3c07b86510776) (w 0x170400e804a806f 0x15141e3809b0b5a 0x26ac23983810a92 0x87410d85610f5e)))))) (q (q (q (q (q (w 0x27f41d88cd50362 0x1ccc0d780370a52 0x4743e8865b0faa 0x5e43f0830b0782) (w 0x41c3f2858b0fd2 0x763e780f70ca2 0xf2c0348423034d 0xe040a08045004e)) (q (w 0x11bc321805708da 0x120c1e0865101ee 0x743f586bd064a 0x162c185811d0f9e) (w 0x1faa00ec1070fca 0x1f4409a878f030e 0x1e3a01bc7e9023a 0x1ae43f588cb033e))) (q (q (w 0x1f843f4801d006e 0x7608e87d102f2 0x1d0c025c8530d4d 0x2b9c3f586bd0906) (w 0xf0400e86490dda 0x15e3178b9e803b 0x2a62083c9f30609 0x5740648717037e)) (q (w 0x199c26e8d27007a 0x741e084cb0a0e 0x111c1d2864d023a 0x27fc3e840c98d1a) (w 0x23ac1628141823a 0x193400e876f0a6a 0x1f4c167814082bb 0x130c26e815d1076)))) (q (q (q (w 0x12d43f0868d088e 0x743b7864d1272 0x15ca0a0c11d0fa2 0x24e406481410706) (w 0xdd2064c3a50c9a 0x4bc04d84430092 0x86c10e812d08fa 0x1f8408783b117b2)) (q (w 0x1ccc2b986670b0a 0x4743e8865b0faa 0x13ac0878bde8137 0x1c5c5dd8bf90fc2) (w 0x196c0458535007a 0x743b7830b0782 0x4b6223811d0fa2 0x1f3c6078c151195))) (q (q (w 0x230c38b87d305b6 0x26c09686450186 0x1a3406480cf08ce 0x1f4400e876f0616) (w 0xe941c0864d023a 0xb6c67b409b888e 0x1fac37687448187 0x26e646809b0193)) (q (w 0x1f841dd849f0bf9 0x302c3f486bf0ef6 0x1f4400e876f0782 0x32404d864d023a) (w 0x32625a84068137 0xb3c35e89ff0fc2 0x1e3c4ec811d0fa2 0x192400e876f0782))))) (q (q (q (q (w 0x4b63248ab10136 0x4c45a489c7074d 0xb3c3a387d28283 0x246a0aec11d0fa2) (w 0xca435e87eb1752 0x1f9450287ae82f3 0x4743e886ed1512 0x5ac1f68078830f)) (q (w 0x31843eb81651386 0x6740a28025027e 0x12a418587de833f 0x315424a819f0fb2) (w 0x1c5a0cfc7cf064a 0xae0b581bb0056 0xc020d3c90d0836 0x1fa432589290056))) (q (q (w 0x67c0d387df007e 0x6743e78c55064a 0x4ec08488408057 0x67e00e87d8807f) (w 0x31845ae41a7898a 0x11b43ec839f072e 0x67407881a7003a 0x59405880c6835f)) (q (w 0x4743e88cc30426 0x1f6a058c1090fb2 0x31e4b687e90d7e 0x2c409e805f16b9) (w 0xe7c3f28a55128e 0x1f641c08397073a 0x67400e846d12e2 0xca43d781a701e2)))) (q (q (q (w 0x760d783250f9e 0x12b43b780ef0055 0x1f3c3ed87df00aa 0x1af43ce87ea8057) (w 0x2c63ef805f879a 0x325a015c6bf0055 0xe7c2248c391aea 0x1aa4236846f081a)) (q (w 0xac3f48c210ea6 0x1d1c3e780fd0ca2 0x2254535402b8fbe 0xac3ec83bb19aa) (w 0xcc3f087e5036e 0x112422289f303e2 0x1f443e7865108de 0x1f7c2368971023a))) (q (q (w 0x8ec376870e8067 0xf3426941a78c76 0x6c62528054835f 0x6de22284b508dd) (w 0x4b40ddc3f910a5 0x6fe3ec86b90fd2 0x1f640df8aed0259 0x6fe35c87e90c92)) (q (w 0x33c3a986bd0e99 0x192408e87d11196 0x6fe0df86b90fd2 0x1faa10dc4f508d1) (w 0x1df4112c1bf181e 0x8d4123878e846b 0xbbc46582250fd2 0x1f4416387d90616)))))))) (q (q (q (q (q (q (w 0x8960df87eb023a 0x1e3a11ac57f0cc9 0x8943f486bf0fb6 0x6fe0df87eb181e) (w 0x8961ce85230ec9 0x19441cf80ff08e1 0x23d207fc6430186 0x1f3c07f84530056)) (q (w 0x6fc02f878f0057 0xecc048870080bf 0x49207fc65b15a2 0x2d4a11dc449088a) (w 0x66432e85c91242 0x17c3ec85170136 0xfe43e4829c8137 0x246c3f5424787de))) (q (q (w 0x4b414dc7e90d72 0x6ac0cc865d048e 0x26c28b87d90ca2 0x26e0df87cf00be) (w 0xc2c08e88bb0fa1 0x1f8408787e109d6 0x1dbc3ec809b096a 0x4743e8805f033e)) (q (w 0x1a94342812c8137 0x29aa0ccc651025b 0x26c0cc87e90f4a 0x6fc3e7805f0fb2) (w 0x1f640cc829a8137 0x10d40df87cf00be 0x26e35f805f8136 0x1fa43288ae70e95)))) (q (q (q (w 0x6fc3e7805f0136 0xbfc07980c280bf 0x26e192864b05fa 0x33c180863d0d51) (w 0x332c38c89e30b76 0xc943ec84a90b22 0x12643f281f1038a 0x26e32589270136)) (q (w 0x3ce26381a90289 0x1a9c587868710a5 0x7a41a887d88333 0x12b43b781a9092a) (w 0x1fa40cfc1b100aa 0x6fe02f87df0332 0x299c3c78a890edd 0x7c602f87df057e))) (q (q (w 0xb1c3f28d7f05dd 0x4743e881bf0f9e 0x237c0f887ae848f 0x1f3c08e87d1048e) (w 0x67c3ef41bf837e 0x17e0df87e900be 0x2ad2063c0c70f1d 0x1a4c348819f90c6)) (q (w 0x30543e980c70c52 0x17c3c7802b05d6 0x1a14343819e818f 0x31e063896d0c92) (w 0x1f420cfc6870095 0x30e20dfc11d1082 0x24145eb8007017e 0x1af427d4007823a))))) (q (q (q (q (w 0x1c6b4848d0fd6 0x1e22583ed024e 0x5e42bd88e50f5d 0x112c08e87d1058e) (w 0x189c003876f07e2 0x6643e7819f0d4a 0x4240df40078096 0x1e3c0cc87cf000e)) (q (w 0x12b41f8876e800f 0x1fa43c781b100aa 0x31c3ef80070097 0x2e40b7814a800f) (w 0xb9405e86e70662 0x10ec3f540b987ce 0x189405c867b0d02 0x16ec5f9854108aa))) (q (q (w 0x17c3ea87330d4e 0x79406d80550fd2 0x196c163896f03a2 0x96a05cc11d0fa2) (w 0xc4419b80970516 0x1fac163891b14a2 0xd2c5a486c50d7a 0x1bc430e87410df2)) (q (w 0x7446688ae50172 0x1f54399896f03ca 0xb1c02a805f0cb6 0x2e606d811d0fa2) (w 0x1f9405c82350e95 0x12fc3b784bb0dda 0x12dc3ef80550fd2 0x1f3a05cc007092a)))) (q (q (q (w 0x1543f480bd8332 0x125425b87df0172 0xee41894007800e 0x2634176818680ab) (w 0x214c27186651242 0x27fc3b786a70b76 0x18b432387e50f1e 0x1f3c163805f156e)) (q (w 0x1f8408e87d10332 0x2e63f586ab000e 0x31e08e8c630fa1 0x10bc06386610edd) (w 0x2e435e81990f9e 0x12c05cc0070fc2 0x17c01b87ce8097 0x1c3f0804b0fbe))) (q (q (w 0x2c401540078172 0xbac02587df0f1e 0x12d418b4007800e 0xb406188f50066) (w 0x57435f81a302d6 0x1f443e780fd0ca2 0x1f7c00e876f023a 0x1e3c00387d903d2)) (q (w 0xac09a8a6a8057 0x132a015c7e900be 0x1924096402d888a 0xde06d8c7e8067) (w 0x1f9466584f31a65 0x1f3c3ec805f0dda 0x1e3c00e87df0136 0x763b780070056)))))) (q (q (q (q (w 0x1bb43f284f3006d 0x7401580070fb2 0x7401987de803b 0x2f400387d90056) (w 0xd0446e40078056 0xae0f0854c803b 0x33c0f0858b15b9 0x12e067801c8067)) (q (w 0x25b434486ed1061 0xce00380330096 0x1bb43538d9312d9 0xf04019804b8c92) (w 0x2b0407e804a8067 0xb4236405f8c92 0xcc02f402d88e6 0x82430a40338782))) (q (q (w 0x1c4c31782f3019e 0x224c0f08a311056 0x17e16386a70dda 0x17e02f898f1025) (w 0x1fec32583230501 0xcf4415405f80be 0x1dc3fd81d31446 0xcc003805f0f82)) (q (w 0x2dc42088128137 0x21143bf80df0eae 0x2c603b87fb0e9e 0xa8c36183090445) (w 0x33e45fa87f70656 0x2c141c580b1024e 0x1d3c4228a770056 0x1fec3e081d70b22)))) (w 0x1a9a015c4f300ee 0x1f04449802b0bd2 0xcc02f809b0dda 0x2b800e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372529668),(2,12282306720),(3,1409068),(5,128657491853445),(6,76774685711362037464146016),(7,15638241382),(8,73752334147236826956562528),(9,128657491853459),(10,128657491853475),(11,999917878492004448),(13,468396903785209861),(14,32439150157844),(17,1144017121300422782),(21,1139505274261504073),(22,73752334210295467741446241),(26,163424709797464981081071755273),(27,3984951630217771130905),(29,17281708413190526589696146536373886992),(30,13423403111),(31,55616491349508645068398645),(32,1144045712696524903),(33,3726625139097782820889),(37,139102516740244),(40,31435650374687562276347921),(42,19607451713049867542484281890147794948),(43,118761551454356),(45,999917878022119520),(50,8449572673190710648928),(51,900803498022609028),(52,900812294115631236),(53,900812294652502148),(56,1490998),(59,14228562004),(62,95668317323360),(63,9076897086833690034331),(64,9076897086833958805682),(65,1823983139865886726),(66,14362927207),(69,15369789542),(70,74357940975869038209417318),(72,973056536625205465882197803012),(73,125908511531209),(74,11678236816),(76,468396903785332753),(78,1783452393560965153),(81,77077728656321715462619177),(86,139100369002659),(88,7821797808314857463812),(90,9408600670051469025333),(93,73753256709648536181686477),(100,73752887680181022508687456),(107,247727119315181573),(111,207993875130454222513822023684),(113,85770430505015),(121,7416419864085248671840),(122,76168304069934186304077908),(127,17115859182048210539405743432115732484),(129,122608030015637),(131,73752924555637177755795602),(138,10256777031044749778962),(139,116561655931021),(141,534855083523274103454310801556),(144,69218382699329952165290086),(145,819742003801809042),(146,963870386419851410),(160,160629229707630512415413097889595891187718),(164,1301589772346810386),(167,8560194582591139094669),(172,120409074008211),(173,4807456019166026561267962911826061),(175,70730204146705235658997925),(176,1148536116775272544),(180,7822122132361630359602),(187,52230493741087),(189,135805726416998),(191,12282404960),(192,9224371956382669463703),(199,3579064689608527888401),(201,139650124816510),(203,95668317397088),(205,17114718310),(209,10805813344),(210,936832844864520328),(211,76473819455145714495103072),(212,10805780576),(213,10805715040),(214,5940563246247708852321),(215,1031444725486919776),(217,10847144907794861588519),(218,3726467505962992566307),(219,1098996520873787488),(220,604185772123488610947104571494),(221,139104127639596),(222,1099004216314462310),(224,8191318255606269411424),(243,531454995149791251),(245,117110270763165),(246,360328107062009881),(251,4949472509541006689785598178263136),(261,1026919682631073957),(263,16980287675),(264,382838957232390169),(269,1044952225028030560),(271,102262970482746),(272,1135006622772535420),(274,9003074083390697840742),(275,1031421083436556457),(276,92919941062758),(277,96218610196582),(278,100616656707686),(279,96218475946086),(280,7859141721854412226656),(281,819750800968704162),(283,819750800901554279),(285,959382731321753751),(288,3837197511650619736072),(292,270245117720600596),(293,118761014427744),(294,76472380334370796231393426),(295,974901),(296,963886874463207449),(298,8449568162991865888931),(300,8560194570494699405465),(301,163424709612943488351884935172),(303,571990141984677923),(304,36876296268389996135145517),(311,1139541012483850294),(312,75566497644411817886523546),(315,572004985391734809),(317,170158465473155708746504125562889420455940),(321,69822948237350),(326,9076870068534930620518),(327,77078024074515998504714342),(329,314456719431473752424658894852),(330,100067035119783),(339,1783450743219552262),(340,6899870508621260685452),(341,11879686302),(342,11879653534),(343,1783494180170465346),(345,163424709428498565612926271492),(347,76775792588062404740620414),(349,1053967671761666148),(358,46733271146515),(368,1053962173263577112),(369,70126147101307335622434980),(371,10779734354274032176319467837779868041422905065476),(372,5071211541165355067697820354396340),(381,130857454641328),(382,101167217803412),(385,1769972933713297474),(387,609135717120774578350027063398),(390,3691298838),(394,454892702778204165),(396,3800358072196287201305),(398,6752323580378127450214),(409,17114243225),(415,117112149655684),(420,12550742169),(423,16980541619),(424,118760745992288),(426,40878588658329509370252511807982084132),(432,17114292368),(433,6863008545114228703285),(434,495452590436704297),(435,32989040255012),(443,30529029805961730265759748),(444,108312768168068),(445,109412279795844),(446,116009349562500),(447,124805442584708),(450,64875145912358),(452,3394597273063909433349),(456,207996898847158477818741964804),(458,292173798576740436888661393412),(467,3541982045879048208390),(468,1139513522411446436),(469,1143983582973763637),(470,125358554259597),(473,179226167279687),(474,179227241021511),(475,179227241136199),(476,163424709428498568361369796612),(477,14362935495),(478,9076870068534930358374),(479,1071984267951915110),(481,31133566426180300218638372),(482,122514281096285408026832659361243722809350),(484,262473817026188621641226010630),(486,119311307448416),(487,1139539913911959654),(493,215421516141046859845251235844),(494,905332388095271008),(495,139654956556414),(496,31132275073019899883421700),(499,262470491963644302907209203716),(500,1393938149156091566049246176426864532124647428),(501,99517413531796),(505,56628540153878),(506,120407396073604),(507,129203489095812),(509,9076870065234516426854),(512,468429892825489444),(513,140199880499296),(519,122608030015634),(521,2048763556935944383391690479837190),(522,19607451722954899014019324377672318980),(523,1139510221997285416),(524,129204831051872),(526,1031424932129775700),(527,125357748953229),(528,76775792385398771704602750),(531,1513262256791060496),(533,14027432032),(535,14027399264),(536,140204511576166),(538,14026940512),(539,941364485729419361),(551,9372085469425114095641),(552,138550679953462),(560,3837377653436489867269),(561,8449568162991865888916),(562,950371684984594581),(564,117111478550624),(565,4612140922125953703981),(566,118761551593620),(570,65289853454972069885542548),(577,119311307055200),(581,7859141721854277910624),(584,139650460467345),(587,15952520982216959485774336920085774342),(591,463918595274367001),(593,30528955996465790372315142),(602,119311441764448),(605,119311441666144),(606,119311441272928),(608,140202699579488),(609,140202699612256),(611,119310501748832),(614,13490135136),(618,8560320698775345209508),(620,1044949473564606560),(621,118210989703264),(623,100617461932128),(624,100067035111527),(628,20604981276272197532594124130300772356),(630,62870636657588969543925896),(631,3726571092053426774041),(632,1031449121452834983),(633,2072685),(635,972894631594729625),(637,122610245099616),(638,122610244640864),(639,140202699120736),(640,122609976205408),(641,122610110832736),(642,1144041862661013607),(645,9003074085041038721126),(646,1004422578033639521),(647,7969952806079697199254),(648,1144036915530088606),(649,125907236135081),(650,15638012006),(651,118761215754336),(653,122060287508576),(654,1135006072613347387),(655,122059750637664),(656,101716972601368),(658,130857253314761),(663,9408947487359381061734),(664,16577388646),(667,87971467575429),(668,15235047526),(677,118757994405984),(681,8449563650047194898516),(683,1031434277441839206),(685,71335072952453208495915140),(686,1062977070777794724),(687,4353854988144777551891),(691,1071984266475348064),(692,135805323763814),(693,70125113921492577663877265),(694,128108473950310),(695,15637749862),(696,16577650790),(697,17114783846),(698,16040943718),(699,16040452198),(704,905316444572622988),(705,140202162593888),(708,1062960024790573152),(713,12282306656),(714,1031441426146426982),(715,43827361287577307082596356),(716,122059750613088),(717,109962437927015),(718,101166882103392),(723,134701919838310),(727,604184865318240770800217137285),(728,138552693219412),(729,1031441424669900933),(730,1071986465498603616),(739,486445941139071012),(744,9335119974268909715500),(751,73753109117679898526916813),(752,16912711807),(754,959369537115234437),(757,1648378493627318318),(758,38085258972452033805811718),(759,118759538032736),(761,131407411396752),(763,1148547662922252390),(765,9003074083390160969830),(766,140203102093414),(778,1139541012484096084),(779,1053962173935091798),(780,900812295524974729),(793,9113754549483296104617),(809,2109625636493197938334576721207319),(814,11678261344),(815,1071986467646316702),(818,140204712730726),(820,140200081956960),(821,1099008066819752038),(822,1108014716520022118),(824,4353927053985891147849),(845,17114579040),(848,139105000063189),(851,2072812),(853,16980598910),(864,563006585048506404),(865,14499438098204019703812),(867,14647012050793696116740),(868,2089137),(869,15089733908562725355524),(870,51682885672982),(871,139104597213268),(873,1031423831544315944),(874,122059750514784),(875,4612140928723895820324),(876,1044957173300117600),(877,11342651488),(878,40878710345366445172223426327276044390),(881,60453080139246041629401236),(882,139100503318692),(884,139104597008557),(885,563005482449936429),(886,2072805),(890,531454995955261475),(891,1819481190579929104),(893,986402678342148192),(894,1044953874765234272),(897,76775238947041164449865824),(899,382838957232504857),(900,900808995714924616),(901,8560118008751278063718),(905,16980541627),(908,486444290798067748),(911,3837377660034230853640),(912,1144003375592931454),(913,1026909785281298532),(914,89070912028804),(916,125906229502054),(918,12550865056),(922,74357387276285060783947878),(924,1108014714238320742),(925,100063477383175),(926,9076829517442761146470),(932,86321596039264),(936,810737003167514676),(937,9335183038958217535636),(938,140203504885856),(939,1499289),(942,122060287385696),(943,75566313294082264026914918),(946,9003074085041038983270),(948,1099004214770999398),(955,9334782168009349824601),(957,1098996520874180704),(961,8449631219985866236036),(963,1071986465297473638),(972,819744202422255670),(975,128657491853468),(978,140202632413280),(980,1148528417710415974),(988,1134996176338190460),(991,1031423832416952468),(996,73752887684685722520486088),(1003,1532048),(1005,117111478526048),(1006,122056529289312),(1011,9076870066881837711462),(1017,139100503318676),(1019,328785315336847385),(1025,609136625364764877852272533606),(1028,819744746271850540),(1029,1053962173800874068),(1044,1031443076219478164),(1049,73753182891128349166551142),(1055,130307496837164),(1056,3691421718),(1057,1026913084486623269),(1059,117111143162004),(1061,531454995149824019),(1063,8707894651364685750405),(1066,842274847224823960),(1069,14647012061241271173124),(1075,117661167190105),(1078,64684246666843662741479449),(1088,8560230603689764896913),(1092,1098997070630109317),(1108,16980418662),(1113,99517614858400),(1114,1017922379719188582),(1116,7416383839136856023180),(1117,423386749323370518),(1118,138551887667272),(1119,96768365953177),(1121,120409074065540),(1123,905332389907341457),(1124,16980590821),(1125,32989040254996),(1126,16980287588),(1129,1026915284316102803),(1130,3984965149814423920681),(1131,486445391383207977),(1135,454896551404675113),(1136,69219342060636069860417682),(1138,56628540227625),(1139,1067421839351578684),(1142,454896551270432813),(1145,270245118056177705),(1147,3984951630217771065385),(1148,9002853382267797348521),(1149,1098997070629642387),(1150,9076798002144061595846),(1152,1126021967331868831),(1153,9076798002144061595798),(1156,9335160511064274591925),(1157,698125016478736434),(1162,130857454665897),(1163,134702322122836),(1164,130857723297961),(1165,2089104),(1168,1450142),(1170,69218419556783805007446152),(1171,134152566546579),(1173,1139511872942653588),(1177,391859901389021204),(1181,125906430894243),(1182,1098979476296245411),(1184,1499280),(1185,30240126828564),(1186,70125667436400930001584260),(1187,56631627382820),(1188,70124191579785292424700040),(1190,8191327264458147430550),(1191,1062977070777671843),(1193,101167352094880),(1194,12282405024),(1197,1098977826491883668),(1198,75566940622974765004636292),(1201,8707705475438841536675),(1202,8560118009301034098824),(1203,108314177724548),(1205,11678261405),(1206,16980590805),(1207,382835108740366361),(1209,138001259675772),(1211,572013781484757033),(1212,4612122915975459274772),(1214,130299040931876),(1215,1062975421309165769),(1216,8560118009301436801160),(1217,69822948237334),(1218,571990141984718890),(1221,16980418724),(1222,59380540940324),(1223,12282306717),(1224,7969952822024025161860),(1225,1031438675689709737),(1226,9002970490153102155909),(1227,1099007517265797316),(1229,17114267808),(1233,8560320698775009304709),(1235,1139531116543770772),(1236,9003042551046480740557),(1238,562980193548214308),(1240,3800484172986323378212),(1244,32439150157865),(1245,37782916828106975730958372),(1246,73753035317191153861173381),(1250,9002984002601855762589),(1251,531457195314110505),(1252,53199119402182096639008866),(1253,1062960024790573201),(1254,129757943038121),(1255,102816686669977),(1256,524947030216778343764529938564),(1257,65288783422205408773849233),(1259,9261328500421825994916),(1260,16980287614),(1261,3246955742287815188500),(1262,3726656682439263985684),(1264,6899893028268597837976),(1265,31435797948646748888268820),(1267,486445391383535689),(1269,17047142519),(1272,125906229543081),(1273,1031440325292630162),(1274,414379000178352148),(1277,531485236082286662),(1279,47832447205401),(1281,68723436593172),(1282,454893802491289620),(1287,1098981125563646100),(1288,99517145055380),(1290,2072787),(1292,3246874668697624141832),(1293,3247018800378709966856),(1294,3837377677628094578708),(1296,110513200898150),(1297,12550865053),(1298,75566866754954021261688934),(1299,6899875012220888047756),(1301,12282241177),(1302,101166412464273),(1303,4353827965997123420182),(1304,55529297059885),(1305,270246217769132073),(1306,1026913077574344741),(1307,139103992881254),(1308,75566497644411817886539930),(1309,101165808410761),(1311,91817140215858),(1313,3837377677628765667349),(1315,1139540463868788838),(1318,130855642439825),(1319,12349448352),(1320,3691421734),(1321,56628540252201),(1326,16980336853),(1327,1044961020786090148),(1328,257522056942901639629253148693),(1329,1098996520873828500),(1330,6715425587531502321816),(1331,382838957366747161),(1332,837755300986986549),(1334,7933059333877948137574),(1336,17046929533),(1338,31435797935126603150729241),(1341,396188267521977052734062764082),(1343,30528623955072464741277704),(1344,4353823444802960932889),(1347,8449437544858776797320),(1348,96768365928601),(1349,1031419433027993733),(1351,109961364119641),(1353,1144024266716463193),(1354,999919527893885082),(1356,140203101831270),(1358,563006585048571949),(1362,1053962173263970376),(1363,604184865318429938479321612420),(1367,1053962173263855674),(1369,1139548708125474840),(1372,9297974263098257735804),(1373,1098979476296147091),(1375,1053962173263806516),(1376,139104596951092),(1377,31435797948646747076239365),(1378,1139541013557887076),(1381,2072749),(1382,137453652033695),(1383,30528623955072462795079700),(1385,463926292661215268),(1386,116561655046169),(1388,8744225120831488237609),(1389,48380189507591),(1395,17114833140),(1396,1053962173263708200),(1399,65300374034207100688569364118008643590),(1400,2474746156930573076588095393259541),(1401,10883876259756947587076),(1403,140204511404134),(1404,3247009785483343634437),(1405,134152700993684),(1409,134152700993700),(1412,100067638698036),(1413,9335119974267567374380),(1414,382838957635182617),(1415,16980590773),(1416,139104126533676),(1418,1139541009933041716),(1420,3837125451857222836232),(1421,17114267801),(1422,2072781),(1423,139100368863256),(1424,1135035763589218428),(1425,60755311598652749063069798),(1426,134698496720948),(1427,9003074083389556687011),(1430,382838407476650009),(1435,1098977826223448212),(1436,31435318265738591692202009),(1437,562999987106652228),(1438,56628808704041),(1439,549471593823551514),(1444,531457195313979417),(1446,499956736397221924),(1450,481942341511651369),(1452,9371666634660507205704),(1453,81919455436868),(1456,923346236244992148),(1457,1031448573777617060),(1459,7379512870086816972872),(1462,32644723786277426981052457),(1464,4612154448320548675625),(1467,47832447107097),(1474,819750800968704165),(1476,73752887684684622807531720),(1479,7822162666963474751634),(1482,101167216762901),(1484,73752334255334215747051668),(1485,125906229469332),(1494,604186074354943536047022768328),(1495,463918595274367014),(1497,4353854988144777797702),(1500,9334881263146218397865),(1501,609131789255712101706524459157),(1503,56221544649715656311455884),(1506,3984965149811873849380),(1508,118780098020886115820675078),(1514,99517815881786),(1516,3800421132487614578713),(1517,73753035317191154599526573),(1523,31435797935129352399659044),(1525,959382731590189211),(1528,130307497607292),(1529,32644834507274265884655636),(1530,454892702174224403),(1531,6715371477258046119973),(1533,8560118005452542083217),(1536,1139541012483833908),(1538,8560320691625230835845),(1543,17114833109),(1544,1026920231715643492),(1546,1135006073687089211),(1548,761192459732680849),(1549,8560118009301034123397),(1557,31435650374687562141933576),(1559,3800358068347996520473),(1561,130306759041148),(1564,7527046287531403542660),(1568,1144042962843959422),(1569,3837377684774920298501),(1570,3800421132487614603289),(1576,9297974255401676275756),(1579,75566940623002805772632227),(1581,563006585048506409),(1583,16980336821),(1585,47832447229977),(1587,6644228134),(1588,1026937274548166740),(1591,486445391383273517),(1592,125906229469350),(1594,2072811),(1596,9003042531802678059156),(1598,81922005360693),(1600,17114038326),(1601,138552692973652),(1602,3984960646214796615725),(1606,1053968221517553861),(1613,1071986469257224337),(1616,7711207445555250233352),(1618,129757943038097),(1620,138549740429352),(1624,138552827437142),(1630,138550545735732),(1632,8449581680390435315910),(1633,30240126844950),(1639,986391133470040212),(1641,1139513522411446420),(1643,450567),(1644,4949482416688578056022603790172324),(1648,454910295165779973),(1651,215511124738119),(1652,970580657874948922719985008662),(1657,1783493626253754412),(1660,328789163828871193),(1661,138549740183592),(1665,130857723297841),(1667,139105066909852),(1668,75566940623005555088785586),(1671,31435797948640151952490501),(1674,76170185777458886386819196),(1675,8412688192242478907533),(1679,74357940935341590908985522),(1681,631424986976054345315181068359),(1685,47832715681817),(1686,887297098059513989),(1690,626453277144555715635190382632),(1691,382838957232463877),(1695,16980418761),(1698,16980074677),(1705,16980025470),(1708,9297996750855864770585),(1711,139104127500388),(1712,102266795630643),(1714,1144036915261628574),(1715,1144052309028421790),(1719,1044961021591658672),(1730,562980193548214313),(1734,1071984268153323665),(1738,75566866790984467414089906),(1739,9003065070144330571980),(1741,257522056795314166892698214405),(1742,4021719004379605180441),(1743,130307497607301),(1744,68723436593188),(1749,125906632220841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2445022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff4405896b199d 0xcac1c88a370b4e 0x1c4c058812701a2 0x33c010852d1446) (w 0x250c2a685471056 0x1fec0f0874f1462 0x219469f889300ee 0xa408240218612)) (q (w 0xda40b2816702b2 0x147c30a818b09ae 0x1b3c21785890b4e 0x2a2433280770346) (w 0x8463486bd057e 0x226469f80070612 0x2f12010c8650cca 0x31a41a6882b0682))) (q (q (w 0x7840108813131e 0x224c00380770ff6 0x8627988651a7e 0x1a9a014c4f318dd) (w 0x784010803392fa 0x34fc03b88930ff6 0x860158865000e 0x95202fc8d70f61)) (q (w 0x19243a9409b83de 0x3f400e8ac08163 0x1a1c0588aaf019e 0x2c74107896d0d0a) (w 0x2c60108649000e 0x33c07e801d0fe9 0x2c4107804b104a 0x86010802b000e)))) (q (q (q (w 0xc0a015cc9b086d 0x23f2025c5bf0b8a 0x44c15340b1896a 0xf7c3d640b98d8e) (w 0x2c6a061c359017b 0xae400340c78652 0x4161c287ee81a3 0xd4c18882cf0fdd)) (q (w 0x2b0c13d845a823b 0x4b62c784ab070e 0x4d6090822d0db9 0x1a0a5c953000d) (w 0x1f6c3c8415d94be 0x1fec25987f50962 0xb3c4c2416f895a 0x61e0eb854c82f3))) (q (q (w 0x22ea00bc197002d 0x8da0b8c17302e2 0x224055819792ca 0x184417d84371102) (w 0x67e0fc80068333 0xdea0d8c53906fd 0x6fe00a800b0026 0xefa0f4c1f3000d)) (q (w 0x19b42ba85710776 0x147c27e892083e3 0x13b20f9c4d90c26 0x147c24184fd00d6) (w 0x18042ff865d0a2e 0x341df807b0aee 0xfb44618a250776 0xbc239407b8d26))))) (q (q (q (q (w 0x111c03d83a50ab2 0xbe045864d035e 0x1ee087849b025d 0x33a2104c3671001) (w 0x22ba111c10f1792 0x7e412c42358d72 0x168431941f98b46 0x9565658006848f)) (q (w 0x27ea00bc42f002d 0xeb405942598cae 0x1fd446380610866 0x1fb41b286710f62) (w 0x246c0d082c306b2 0x14a43fe80850cae 0x42408e40618f22 0x47632b803d0926))) (q (q (w 0x272c12c8d231801 0x4741b287b10652 0xb0c1ac899b0fda 0x1e44030891b0342) (w 0x189c35b85e70c5a 0x2c9429486490c8e 0x18631484310d2e 0x32e06580c108e5)) (q (w 0x1a08ec64903ed 0x80c00341f78bae 0x9ee26084308407 0x2ea140ca4d000d) (w 0xa2e00780bb8baa 0x1a943258c8500c1 0xb8426184310a52 0x17642ed85cb000e)))) (q (q (q (w 0x23243c286a70b76 0x16845d640618d06 0x24844f087728537 0x147c5e284fd0682) (w 0x1c643bc851509b2 0xb842dd876d0b1a 0x1bb43c281e118ea 0x2c7c3b88acb000e)) (q (w 0x1764559896d0efe 0x28e42b5429d8d4e 0x2541b4877904e2 0x147c0c5871909ae) (w 0xafc2c985a709b2 0xb842dd829d0ade 0x1bb43c281e118ea 0x2c7c3b88acb000e))) (q (q (w 0x25b43bf862f00c2 0x1a9c2ec8ab30d4a 0x1e140f085bb131a 0x1dc456580070dda) (w 0x1de2030c6a7163e 0x1dfc030842f0e32 0x1e1455981e112da 0x1a9c37685bb0bb2)) (q (w 0x2c7c3b88acb000e 0x10bc28a84d880c3 0xa9e16d8c78853b 0xae61b2862111c9) (w 0x37a162c6e9000d 0x6e00d80df83ce 0x2162041c0830ded 0x2c4435341e78dda)))))) (q (q (q (q (q (w 0xbb635f88ae85cb 0x22844378093112d 0x11d44f984708607 0xc2e326832501ee) (w 0x1e0a18bc0770ff5 0xc9e326863f132a 0xcc6217859f0c25 0xc9419bca4f000d)) (q (w 0x2fc0a2433d8352 0x43c3d143658286 0x130424643758ed6 0xe0e22284b50cce) (w 0x37a1c8c2a50bd9 0x280c6d081d90392 0x37e16783090e76 0xf44055802700d1))) (q (q (w 0x3c428b846d027a 0x143c3c840278906 0xc5c0d48483004e 0xc4c084823901be) (w 0x22da013c127059e 0xe941bc40df817a 0x154c493893b0616 0x5bc3b841d9864a)) (q (w 0x9f613e800682df 0x46a133c267000d 0x23e194808f032a 0x4d20cac4bd0a35) (w 0x165c3eb430b8a62 0xe4e4b180068627 0x1b0a1cbc32319a5 0x88c380807b008e)))) (q (q (q (w 0x28bc16882d3076a 0x286203dc10f13fe 0x194c1f9422381a6 0x159408783b285a7) (w 0x1b0c3808c67061a 0x86442581d5038e 0x11c17383f2838f 0x71c11f8099169a)) (q (w 0x8642c382b905a6 0x13458c40478cb6 0x139453089788133 0x71c5ca8978838f) (w 0x75615a8006838f 0x1a102c205000d 0x176c00342018402 0xb4e2ee8006856b))) (q (q (w 0x1a173c5cd000d 0x9fc0034285850a 0x82e13a820a84ff 0x1a186c5e3000d) (w 0x9d403c407580ea 0x83613a820c80f3 0x1a134c269000d 0x173c003407380e6)) (q (w 0x9ae13580068737 0x1a136c26d000d 0x1bc003426584ca 0xe7e492800680df) (w 0x1a1b1c27506c5 0xaac00343a3944e 0xece47c80068557 0x1a1dacbdb000d))))) (q (q (q (q (w 0x2ee400343d3977e 0x56613a815887c7 0x1a138c27504e1 0x30cc00343e59392) (w 0xfce3df800687e3 0x1a1f5c3eb000d 0x274400343fd8ed2 0x10365458006880f)) (q (w 0x1a208c513000d 0x256c00342a98552 0x10a64c980068837 0x234a21cc2751871) (w 0x155c003443b84ea 0x112e3c380068887 0x57a226c729000d 0x89c003415f84ea))) (q (q (w 0x56e13a815a844f 0x1a22ac5e5000d 0x10840034457909e 0x116e32f80068843) (w 0x1a22ec2751829 0x9d401040238046 0xbe13a802e8043 0x1a0fcc1f9000d)) (q (w 0xa4413e4007848e 0x80419f4247852e 0x1e6c436876a8403 0x106c100830484eb) (w 0x9f642384730403 0x16e214bc38f1b35 0x330a135c53b04d6 0x65c12b4471821e)))) (q (q (q (w 0x11e621d8b8e832f 0x1f5a23ec1a90bdd 0x1cb2240c9cf0586 0x1c2247c7d70356) (w 0x1f6c3d64499858e 0x12c425688990937 0x17ea24ec1271526 0x265c62080850baa)) (q (w 0xe7466081af0126 0xf34217864d0b3e 0x24e01e85a6810b 0x146c313865d11fa) (w 0x12be25a84fb0f92 0x13164658593103d 0x22dc4b985bb0d41 0x7842358837178a))) (q (q (w 0x29ea235c58b1462 0x8c41b82c90cf2 0x95445b87ad0346 0x11ae24d887108d6) (w 0x250404a82270655 0x1d240b2806f0306 0x31f40d180d106de 0xbac0938023106e)) (q (w 0x1eb40c1c6ed116e 0x2a1a113c46b1162 0x4cc3e68045063e 0xbd440f81c513b6) (w 0x1f3415f849d1196 0x22c424d88710492 0x32124c22708d6 0x33c3d681b7069a))))))) (q (q (q (q (q (q (w 0x11ac458864d0492 0x10d42f989188493 0x1444646851f0b92 0x19c4a4449d8b42) (w 0x1c8421a81ef012a 0x127426b81550b32 0x68c15f8beb08e6 0x19340db85a1180a)) (q (w 0x14d40f784d4893b 0x12740a8814d0e42 0x35ba24ec5a1180a 0x84c23844cb8856) (w 0x15443af8253103e 0x359c2e484730082 0x147c30986111aca 0x22404384350142))) (q (q (w 0x228c24e816300f2 0x1eb40d18c05036e 0x132c3268127019e 0x26e43e682bf0b42) (w 0x20dc16482f1106e 0x11ac45882270492 0x8ac3f342278936 0x36c26242498aee)) (q (w 0x20da178c2271132 0x1eb4235c1d30046 0xbc43e68211161a 0x11aa113c2271132) (w 0x37a178c2f51406 0x89e11382f58d7e 0x89e11383ab01bd 0x11c0118b3d106d)))) (q (q (q (w 0x21c2235c85d0ece 0xedc02684db14fe 0x27fc1ca87011146 0xd1422688b10122) (w 0x12b442e8767059e 0x11ac4f5844f116e 0x1f3444c84df103e 0xacc12044718326)) (q (w 0x9062c880530262 0x21743b3807b16b1 0x1ee0d1846b095a 0x193c007808b19b1) (w 0x23dc04c88b1038a 0xb640118d9d0482 0x2be442e8471106e 0x16441e0846b095a))) (q (q (w 0x137c4f5881f00f6 0x64c3e688990f5a 0x1d92120c227100e 0x193c00782af11ce) (w 0x22c41ff838108b2 0xedc53f81ed078e 0x1d9c36386c30e02 0x113c45b84ad10ba)) (q (w 0x64c3e680530b22 0x7b416886f483db 0x4c4111810f0482 0x11ac03d805313b6) (w 0x1eb426f89eb103e 0x1f3444c84ad15f2 0x7b611388070326 0x4c402987db10e1))))) (q (q (q (q (w 0x6dc45184a1021e 0x1f340f6865101fa 0x6de11388070326 0x7b40db81eb103d) (w 0xbd43d68227100e 0x71467c8870836f 0x11820f6c66b044a 0x3fe2c680ff0432)) (q (w 0x3ae16e80eb07e5 0x340a112c5751231 0x172400781ed0aea 0x27ac03d881e83db) (w 0x89e0c987cd09be 0x1d945d682f916c1 0x22c007864f0cd6 0x10e40aa87208483))) (q (q (w 0xabe10381f505f2 0x2a9c0de80311a59 0x17542e48c41055e 0x1134007808b0482) (w 0x1f3415b881f08d6 0x6340c9864f09be 0x1322018c453036e 0x6f628b851f09f6)) (q (w 0x280c40f834d106d 0x36c120c3ab1196 0x22dc1e08031100e 0x2882018c7ad017a) (w 0x1f32157c2bf0a0a 0x299c40f82af05e2 0x167c40383ab01b6 0xc44388227085e)))) (q (q (q (w 0xc605e88b70f5a 0xeac46581291081 0x22dc0db8193100e 0xe046504227817a) (w 0xabe25a877b0a2e 0xbc308817b0101 0x7dc41b89211186 0x147c0f9814109fa)) (q (w 0xe941e58423013e 0x310422384730702 0x22c0f680cf0bbe 0x43c622812f001e) (w 0x14c2c882af1146 0x6343b382270f9a 0x2a4c438864d036e 0x49c0188899010a))) (q (q (w 0x11ea017c65b0612 0x4a4311849702e6 0x60c12088f303a6 0x1d9c20e88070756) (w 0x228c32c802f103e 0x164405e88b7055e 0x21c40938a9300a6 0xc444c864d010a)) (q (w 0x2063d681b7031a 0xc7c4a087030615 0x207c04087cd057e 0x22643268085005e) (w 0x1312017c1270062 0x93c0db83110252 0x164c40f82c70756 0x2f445b8193100e)))))) (q (q (q (q (q (w 0x3424880108063 0x137c23486510192 0x2b0c11183e8801b 0x4b402984e715aa) (w 0x226403d83c1070e 0x137c4f5881f001a 0x16340c6885d0ece 0xbc01887cd1162)) (q (w 0x1eb40db80bd116e 0x20dc01187ac801b 0x76c5e28da10b86 0x163400688070756) (w 0xbc45880310f9a 0x22dc35f80bd116e 0x3c2fb400d817a 0x8e19183e28023))) (q (q (w 0x29a41a986b90755 0x33e41438082805f 0x52a018c4250fee 0xea203dc3211456) (w 0x1d5c23c40818646 0x952042c6e50fe6 0x105c3c8809f9462 0x176468340c98f2a)) (q (w 0x1e4458781298d4e 0x1e543d382551462 0x1e4a097cd45025b 0xca0a0c34d14a6) (w 0x4bc3c887a71086 0x25bc0f082548067 0xd241a6876b0932 0x4b409787910066)))) (q (q (q (w 0x5a2019c6ed0f4e 0xd0416484530eae 0x2d4529878c825b 0x1ae43d683590f26) (w 0xb245018169019e 0x1eac17584530a3a 0xd4c3d640b58066 0x1e5401987ab0d72)) (q (w 0x100c3c840b5816a 0x130c3cf412f816a 0x1e3419186688297 0x1dac1ac8793008e) (w 0x1e443cb872b025e 0xc8c3c6412f816a 0x1e4c167833711ca 0x246c1ac87950356))) (q (q (w 0x2d43c8812f06a6 0xcc35f87aa816b 0x1eac35c87ad016a 0xb2c17740338066) (w 0x2fc18e40b58392 0x2bec12a824d010a 0xcc22986ed05ae 0x4b43c840858eae)) (q (w 0x21612a8795010a 0xb3412e8af30365 0x5e412f88f31a6e 0x1e5c39583410506) (w 0xa7205fc2cf0066 0x29c033817d035a 0xc8c60d82571166 0x1e34064856f057e))))) (q (q (q (q (w 0xee2053c8a90f4e 0x2d2408580991586 0x3260eb858d095a 0x1e6a096c6bd0351) (w 0x33c24a84bf159e 0x90c022813b0286 0xc94096836f0542 0x16340eb80c90ed6)) (q (w 0xa0c0848213014e 0x1e8c32a87971306 0x1e4445487a701c6 0x9540428793017e) (w 0xcc3ca8ae70f5a 0x85419781b4810b 0x27c3d340a795e2 0x21432587910c8e))) (q (q (w 0x15c43d140858f2a 0x9c43d6808d01c6 0x34d406280c106a6 0x20419180ad0766) (w 0xcb432582d9072e 0x1daa040c78d0d12 0x23606780db1832 0x78405082b50509)) (q (w 0x262c2b787a704a6 0x42404682f3038a 0x294442082bd0426 0xb1c04280330fae) (w 0xcc04280810f22 0x1bb43d340818f1a 0x1eb407187a2811b 0xf6a04fc5730ae2)))) (q (q (q (w 0x1e42050c2c719c2 0x1b3408980a11a8a 0x10c41b084eb012e 0x1a243cb80e30f5a) (w 0xcc0468081010a 0x2fe1a980848143 0x19f446a85c507cd 0x5dc2f586af0c36)) (q (w 0x1b7c1a5811516aa 0x1b1c00186f90e36 0x29444208215042e 0x281467080db01aa) (w 0x1e5c39582c711be 0x163432d832d0d2e 0x1eb405080850102 0xe019808d017e))) (q (q (w 0x1a8c162852715b1 0xc3c8864b1212 0x2342c6809f142a 0x21434480330102) (w 0x1e4c1a680848007 0x75c36b40038006 0x139c00f83768103 0x2db438c8545016e)) (q (w 0xe1c2dd8b3b17e6 0x1e6c30783110952 0x1ea421a865b059e 0xd7448d87931242) (w 0xc3d5872b06b2 0x66c1a987950b1a 0x1afc35c87ad0066 0xe1200fc0030f56)))))))) (q (q (q (q (q (q (q (w 0x1e541ac87930cb6 0x1eb454c83530426 0xcc00187ab0d72 0x178200fc01f0f4e) (w 0x1afc21a40858006 0x1eb40cd86111236 0xc3d582bf010a 0xcc00f878d0ade)) (q (w 0x7e0ea81f88007 0x10c2019c44514d9 0x27c3c940858296 0x27e0fb866a811b) (w 0x6a046c5310119 0x315a00dc8cb0432 0x5043c840a185b6 0xe4c39240b78f1a))) (q (q (w 0x1e8405b845501d6 0x2de0fb80d10006 0x1e4401780b50035 0x120c06381d90f1a) (w 0x17f42c2849f0ed6 0x10643d183bb0f36 0xd643aa897f0f26 0x1e5c39585330b92)) (q (w 0x1afc00187a10c9a 0x1bb43d586b90f5a 0x126401788f2816b 0x7643ca8791016e) (w 0x19343cb8483004e 0x1eac35f80030f42 0x196c18482390dda 0x160c01e40278432)))) (q (q (q (w 0x19413a402f82c2 0x9c5298791005e 0x1e843268309051e 0x1ae43d686bf0006) (w 0x320411c86ed0f56 0x1bb43d586b90f5a 0x1e7c261869a804f 0x1ae43d686bf0baa)) (q (w 0x19605a86ed0f56 0x1e4c017849f0f45 0x164c008879b0ed6 0x1e3415f8589018e) (w 0x1afc00187a1004e 0x1bb43d586b90f5a 0x303c3d0401180ca 0x28fc29740278006))) (q (q (w 0x316c293808d04f6 0xd643c9865b16e2 0x1eac00887a70b1a 0xb9c0424011804e) (w 0x1e4c05188e505a6 0x1e4c167801106b2 0x1ac43d2401186b2 0x1a34345879f0856)) (q (w 0x1b241a987950022 0x120c19489d28023 0x9c1c18374804f 0x197416783110212) (w 0xd4c1ad891b0f2a 0x1e4c32d80110f1a 0x4600187a106b2 0x1eaa013c5a51b19))))) (q (q (q (q (w 0xc3d086bf181e 0x1eaa008ca710022 0x1e8432486a50252 0xe00887ab0006) (w 0x463c48d591141 0xa017c00d0f15 0xc9421040658346 0x3cc51d813e810b)) (q (w 0xc94077808d898e 0x22dc35f802f0346 0xa741a840a387be 0x28c00140b5879a) (w 0x1a4043823a8147 0x122c27b8475004a 0xc94241847d0462 0x15341c086bf01ee))) (q (q (w 0x1e2c04281d70b86 0x28c458858d001a 0x9632881930f9a 0x22da034c0fd0005) (w 0x71c19e4025804a 0x204006878b064a 0x9444c83870952 0x28c43888b10b1a)) (q (w 0x2f40c987cd116e 0x9632782a6801b 0xc0178325056d 0xba006c00d0c9e) (w 0xa040c81f0eae 0x17401f40858042 0x28e0788002807f 0x2e6205bc2f50db5)))) (q (q (q (w 0xe7447080e50892 0x6c04f40bd8c9a 0x1cc203815c8037 0xc5298749001e) (w 0x33c16382ef038a 0x34419881a91196 0x22c435f8a3303ee 0x1f341d5808111be)) (q (w 0x27e0068807016e 0x27c229864d0035 0x34419888710b22 0x7140e486bf03ee) (w 0x237c51982ef1162 0x93c42e87670756 0x2040068807058e 0x37c05b87cd024e))) (q (q (w 0xcfc4e2400d805e 0x3bc001401b8006 0x20669587b4805f 0x207204fc24f1611) (w 0x1ae400640b786ce 0x2012060c4c3017f 0x36143e040c58d7e 0x15fc57b8aa48193)) (q (w 0x17643418ac50b16 0x38e4b7808481bf 0x212072c1e10b8e 0x1842668aa50e32) (w 0x300406f81e101ca 0x2c3c34d84c3158a 0x1a9c2dd85d9056a 0x365a06fc68318ea)))))) (q (q (q (q (q (w 0xf5a072c4830c92 0x2a942178515098e 0x16ec0f08719131a 0xde41bd8ac5056a) (w 0x185400a800b0026 0xefa072c5d901ca 0x2abc574823312ee 0x18043028291057e)) (q (w 0x25541b7848104de 0x340728abf064a 0x54009837b01be 0x3960d485d90016) (w 0x18f40d1896d0201 0x192c17f8a111166 0x2ba455f8323057e 0x263446b81c503c2))) (q (q (w 0x39456282b50b76 0x3ae2ec800b0026 0x1b942e380e31801 0x22d4574820d03ae) (w 0x2b1415a85d30b76 0x54009837b06fe 0x286a077c5d90016 0x2a9430b80cf00a6)) (q (w 0x26441e684b5023a 0x4c00a800b06fa 0x2a9426d861681e3 0x3c430a871913fe) (w 0x75c2e380e3157e 0x2b1415a85d30b76 0x1ddc07580ef04de 0x176400580150026)))) (q (q (q (w 0x1c2a078c0e500c2 0xa7432e81ab00ce 0x15bc15f83231166 0x78416380e281e7) (w 0x3c457480f31802 0x18407580ef04de 0xad4562800b01ca 0x1622071c6a70bb2)) (q (w 0x14541e740e5857e 0x191c14d40eb885e 0x3be2e583ef0a66 0x1ce2078c1a9117d) (w 0x3de2e58a47052a 0x358407ecbf705dd 0x75c56941018fda 0x38e63a80e2822b))) (q (q (w 0x21ac21580ef1549 0x15fc6af80e50c26 0xafc071857d0b0a 0x4762c58aa481df) (w 0x184c376842b0576 0xafc071857d01ca 0x1d42094c0ef146e 0x9bc030804301e6)) (q (w 0x162c38488b507ba 0x4c0d8837b056a 0x2b1430a80150016 0x3bc51b81290bb2) (w 0x47456240ef81c6 0x28dc10d86a70bb2 0x3be07780e30afa 0x15fc6af80e510d5))))) (q (q (q (q (w 0x38c37680ef0b0a 0x15fc2c387c681df 0x47653387b281e7 0x1eec0758b1d15d1) (w 0x3bc071858d0b16 0x3ac6af86a681d7 0x166c69f80f281d7 0x38e07180ef01d6)) (q (w 0x16ec01b40eb94ba 0x3ce107883081df 0x28d402fc05f1001 0x59c29b80788253) (w 0x10d426b8003025b 0x9541f685170a36 0x1bea097c0e30352 0x1a9c1b789210c0e))) (q (q (w 0x13f4480414181c6 0x235c4f387ba8287 0x2c5452987c68297 0x180c2ff828d0296) (w 0x4dc0b284d70b32 0x16ec31586270652 0x1a943ab80710282 0xeec00180210d4e)) (q (w 0x6a4266812f097a 0x1a1c58782550dda 0x24c249412f81c6 0x7041b481230656) (w 0x55c0a881551282 0x6f421a812d09ae 0x2c3c12a83ed01be 0x68c0a0812f01d6)))) (q (q (q (w 0x1a1c352862d0c4e 0x2cb4418409381c6 0x1ed2091c061162a 0x171c4b74141965a) (w 0x5060f081410b1a 0x12b40a08bb30ff9 0x1454094898c8283 0x48c0a083af029e)) (q (w 0xeb40ad84910b26 0x135c096816502ce 0x145c28f84bb09d6 0x1a9c2dd8093085e) (w 0x1bb41f681a30042 0x1a1c58780eb04aa 0x1954097806101c6 0x942010c0df001a))) (q (q (w 0x15dc3054093895a 0x86010800281bf 0xa071c4fb0329 0x219c04981238fb6) (w 0x246a049c4b1024e 0x125404984c10eba 0x19344d440938962 0x12c40758ad48253)) (q (w 0x3ee07d800281d7 0x3ac4378093017d 0x3ae0ce80028127 0x21ba096c5010129) (w 0xb7c68f412f8042 0x52e0f580028283 0x16c20a7cabb0005 0x8465e41518042))))))) (q (q (q (q (q (q (w 0x200c318814282b7 0x47c03f80cc8287 0x50c29889671066 0x146c25a84670776) (w 0x7cc21a809509fa 0x15d432e8c8d088e 0xe94285808b0aee 0x115a03fc64d0eca)) (q (w 0xf4430640cd8736 0x50e2198ca4823f 0x12020b0c5bf04c1 0x5ac0014169864a) (w 0x111c241846e82d7 0x11bc02b820082e7 0xac30440578ca2 0x5de0fd8a108057))) (q (q (w 0xb3406e81750771 0x29444208335012e 0x246c1a186791406 0xb1c42883531062) (w 0x1afc05f8021115e 0x5d61a9800c817f 0x320bcc3330019 0x5f635c80c7818e)) (q (w 0x4a20c1c4c10019 0x265c0df85df0c7e 0xe74217859f1982 0x4a632681af079a) (w 0xa0c9c19b0019 0xfbc2ef40f981f2 0x130c00641958c9a 0x3a607480028337)))) (q (q (q (w 0x2e2205ec3270179 0x67631a86270a06 0x1a049c4b30125 0x14cc066400783ee) (w 0x68e0ea8428819b 0x157a0d6c4ab0711 0xb0401341af8cc6 0x28632780a0804f)) (q (w 0x41a0d9c4b313b5 0x19240d341078c86 0x5e2638016834f 0x9f20dac08b0515) (w 0x1a040b041b78ca2 0x6e600781b882c3 0xe4209ac7570269 0x193c66c41c18512))) (q (q (w 0x7262538412838f 0xea048ccd70121 0xb54053403b8b22 0x76625b8902814f) (w 0x320f5c68f0019 0x1a2c00641ed8cce 0x7e6346800c83e7 0x320fdc5730019)) (q (w 0x1ad4006420186be 0x83e2f8800c841b 0x3210bc5f90019 0xd64006421b8d66) (w 0x8c6283800c844f 0x3211dc35b0019 0x13fc006424186ba 0x3635b800c8487))))) (q (q (q (q (w 0x1a52020c6ad0081 0x1ab41b4424d8d5a 0x54e0a9800284a3 0xa0aac1550005) (w 0x55c001414d829a 0x1d603a800282af 0xa073c0e70005 0x68400140e181c2)) (q (w 0x3b607680028343 0xa036c06d0005 0x1bc001407380e6 0x5960b2800280df) (w 0xa0b1c1630005 0xb9c22d400382ce 0x146c3ae807c82cf 0x164076814480fb))) (q (q (w 0x95e0ab816480b3 0x298a12ec0a308d9 0x28c237425f8146 0x107c0b542618906) (w 0x9c6037800284df 0x7b40c181d91299 0x36320ecc445096a 0x29421b42758a2a)) (q (w 0x9f62b789cc84f7 0xdba144c6bd0041 0xafc145c32901d6 0xa463248ac0851f) (w 0x60206fc2b101bd 0x10b430741818312 0x172c17441898bb2 0xa563248a5d0d46)))) (q (q (q (w 0x278a14dca351285 0x129414ec38703ae 0xc5c3fa88010f62 0x3841fb826b0536) (w 0xcac09e80cf01da 0x2ac057807106de 0x183c24284870afa 0x28dc2e580f70056)) (q (w 0x62414a82750dda 0x89c490823b012a 0x904006850d02ea 0xa240fd86ab0326) (w 0x15bc11940ab8042 0x540d8828d07f6 0x2ac00581bf0026 0x8ec04a8189044e))) (q (q (w 0x64c0fd82411242 0x29441b1400b8512 0x200447b87b08027 0x4e00983170fea) (w 0x27c0808a510209 0x15bc1098013002b 0x16ec315828d07f6 0x95435386a50776)) (q (w 0x3414a800b0462 0x9d4376822702ea 0x248411d80950312 0x64c0fd86ab0482) (w 0xa243558b0f0512 0x7cc0df828c8017 0x4e0fd863903f2 0x159a055c0690609)))))) (q (q (q (q (q (w 0x15a40bd87d70586 0x224043825081db 0x20d413b88a0810f 0xbc37182fc81ef) (w 0xac4490818b002e 0x49200bc1a906de 0x4060a2813b097a 0x4162d2842f1229)) (q (w 0x496120823b0129 0x49209dc06506dd 0xa7c020819700ba 0x1f2c15c881c80bb) (w 0x1f2c0c388ae827b 0x5ee15f813a828b 0x23dc43741878646 0x1de20c4c7cb115e))) (q (q (w 0x5ea0c5cad50952 0x167200bc017064a 0x5ee12081251242 0x20740d8c9771069) (w 0x60c0f680b0837f 0x60c0f6800c8163 0x9ae4d8881c8467 0x15a13bc17f1039)) (q (w 0x6ec350405780d2 0x9bc12e42958d0a 0x19468b816a854f 0xd3440e42b1896a) (w 0xb2416388350567 0xade03787d6856b 0xaee328893d1a29 0xeea15ecc631039)))) (q (q (q (w 0xd3a160c28d0466 0x14443742c58c5e 0xce4508033076e 0x1c1401989770249) (w 0x72c50786cb106a 0x21643b18651038a 0x14604b87cb0b1a 0x86404887010065)) (q (w 0xce087810910b2 0x42c0198051047d 0x63c0268109021e 0x20d2019c7cb0b1a) (w 0x201422a825b138e 0x21640ed81d70396 0x3fc53640198032 0x42442c876310de))) (q (q (w 0x14608788a1088a 0x8fc01d8d0f0771 0x14c085810d021e 0x271c5ea80aa8077) (w 0x64402825b0ca2 0x7140ed81dd0396 0x216432d80510076 0xb7455c40198f96)) (q (w 0x2ae2c8829c80a3 0x193c32089bd00a1 0x43614488048217 0x120c3fe89ff0ee1) (w 0x147c28b82cf0306 0x89c21a87ef0fda 0xc020c7c12502ea 0xa11fc2eb164a))))) (q (q (q (q (w 0x194073851f081e 0xb2e0d58a2c853b 0x5ee35f86b902f5 0x64c30884350249) (w 0xb4632d8a80859b 0xd6026803500a9 0x9ba02ac07502d5 0x1a402b81b7079a)) (q (w 0x179c15c819280af 0x22740c187dc80eb 0x49441882cf13fe 0xdb418d881902ea) (w 0x5ee35c86bf02f6 0x5ee0bd81790f09 0x24820dbc20d0a3d 0x1ae40bd426f8482))) (q (q (w 0x2360d4808c82f7 0x200a054c0a90c31 0x354c45742d58776 0x4ac01a42d982f6) (w 0x25540d08940806b 0x2b402387c68257 0x1d6c0178c110f0a 0x22bc12a800b10a2)) (q (w 0xb7e095881902f6 0x1f1c19280470f09 0x1d6c16d80ad047e 0x22bc12a800b10a2) (w 0xb7c095881902f6 0x1e140b48830815b 0x1d6c16c804712ee 0x22bc12a800b10a2)))) (q (q (q (w 0xb74391416982f6 0x1f1c19181771256 0x206416f80ad02d2 0x2b60bd88af0256) (w 0x357a095c29d02d5 0x206414d80cf04ae 0x1a9c3c280eb069a 0x200417283411062)) (q (w 0xd3440c4169815a 0x20c40b4896f058e 0xb940428a350682 0x8220b4c0ad1002) (w 0x1d5c40c4177815a 0xb9451a816902ee 0x3ca0bbc0ad1002 0x84444982ef0592))) (q (q (w 0xb9451a81770f0a 0x3ce056880102d2 0x3ca0b4c0db13e9 0x5d441840f3818e) (w 0x2b440082e50682 0x1e14056880114ce 0x30c40c40f381e6 0x233444940f381e6)) (q (w 0x1c1c44940f381e6 0x3ce14480f282ef 0x3cc45786b902e9 0x494485827082f7) (w 0x20041a186790592 0x82607988af015a 0x8fe24180a3054d 0x5ec41886b90411))))))))) (q (q (q (q (q (q (q (q (w 0x5ee07988af00ca 0x5aa104c2410555 0x3cc176425780de 0x1f1a0bdc17b0537) (w 0x3cc45780bf02fa 0x224c05688011032 0x3cc6c288ae817f 0x4920bec0ad1002)) (q (w 0x5f43e38329007e 0x5ec056880101d6 0xfe40c80bf0146 0x22bc0bd834702ed) (w 0x20043c282c701e6 0x28d417740bf815a 0xb1c07988af068e 0xb320bbc0ad1002))) (q (q (w 0x22720bec2bf0ade 0x5f401e89ff0162 0x19405f817708d2 0x20043c282c702f6) (w 0x206401f829b015a 0x2b60798234807f 0xfe0568227007e 0x2f9a056c2750249)) (q (w 0x1f2a05fc1db0b1a 0x1843c440f38042 0x5de31d823280c3 0x5ee0f9820f0465) (w 0x179c0c982010279 0x2ba20f5c1eb0466 0x64c22541bb8376 0x8d60d4823e8403)))) (q (q (q (w 0xa6e0c9856f0c21 0x40214ec0d114c9 0x23421d86e30152 0xbc19282fd0276) (w 0x103c03e408d80ca 0x5ac13880e1026e 0xdbc19580a980de 0x904092823b0556)) (q (w 0x386032830902ea 0x8ec15580a906dd 0x1940ba8241024a 0x147c0cd82e08153) (w 0x1d421a828102ce 0x494155813b064a 0x4ea080c0650482 0x38408085210412))) (q (q (w 0x147c0cd8abe81c3 0x1d421a828102ce 0x6a42a581248203 0x4ee0eb89ac826f) (w 0x131c18b88f70fe9 0xc2404681370906 0x4ee01f813b0b86 0x100408984d10789)) (q (w 0x271c1888335035e 0x1e0428b84951376 0x10d428f84eb0306 0x1dcc16783450cf2) (w 0x25c09d87750e4e 0x170c32d8175024a 0x19401f81d70b1a 0x1bac3d8411381c2))))) (q (q (q (q (w 0xfc089876d011a 0x237a089c0e10612 0x20140ba883508ba 0x1f2c184803f011a) (w 0x236070811300c2 0x236046822700e1 0x2072070c2270f65 0x16c0494113844e)) (q (w 0xbac532405b892a 0x90415581270277 0x4aa093c1250356 0x1bc0388101086a) (w 0x90409281270356 0x406046822702ea 0x10d4140816715d1 0x66c1218125041a))) (q (q (w 0x4940d587dc824f 0x40608081270257 0x84c3fb8c671019 0x149c05683bb07f6) (w 0x16342e188d716e2 0x60c106821b03ae 0x1f741208921044e 0x40404681250356)) (q (w 0x5d40404127807e 0x4ac040c1830f86 0x386046812701c2 0xa5c08481d9112d) (w 0x22841ca831103ba 0x25c02d82cf13fe 0x21640ba8125106a 0x339a02dc65b0b1a)))) (q (q (q (w 0x23542a4804b0792 0x85410c861f0882 0x6bc5bb847f08f6 0x12845aa81d7021e) (w 0x44c025c58d0cb2 0x1d8c27581831142 0x3843e5803f10b2 0x2072080c101011a)) (q (w 0x40411387cb00b6 0x16e01f808d01c2 0x1bc138810302d5 0x145c0c784c8811b) (w 0x1c421a81050dd6 0x4940d58175011a 0xc8c1138183041a 0xb2c01f805b0652))) (q (q (w 0x386095812500b6 0x27fc45081830da9 0xb1c1948789086a 0x38402d8323100a) (w 0x386070881d024a 0x38402d82cb0249 0x22e202dc021044e 0xec09840e180de)) (q (w 0x6ea01dc58d00a6 0x36542394101861a 0x40e32489a7108e 0x1694084c981032d) (w 0x18c1948757057e 0x49e014803e821f 0xa8430784330249 0x8644c6823d0b76)))))) (q (q (q (q (q (w 0x49c3d881d700ea 0x4c601f857f00e2 0x170c13c826b0f95 0x12640f0898d05de) (w 0x1ec462d880482cf 0x89c01f813102ce 0x212087c179021e 0x1cbc3d881e10946)) (q (w 0x43c02d80c70f76 0x25b43fd4085807e 0x21409387f5022a 0x216355810f007e) (w 0x2072063c0c719f5 0x21bc4a383c30eae 0x21406381d70d7e 0x5e4087805b007e))) (q (q (w 0xf640228222810b 0x9640b083af07ce 0x11629485e70bfe 0x133c02280270249) (w 0x1fd42d286a71802 0x73c0f18381071a 0x14a44c6854513ce 0x30c3f687f10e6e)) (q (w 0x1fbc14883170afe 0x1dc43d884f302ea 0xfc042802902de 0x49c279805e804f) (w 0x20d2013c0270472 0x116518802982ea 0xfc01380c5153a 0x3e41fb402780b6)))) (q (q (q (w 0x684092405f81ce 0x31e15f88b30187 0xdba087cd53004d 0xb3c1f041158186) (w 0x16c0638cfa824f 0x20d2013c10f004e 0x16fc0e081751692 0x1d8c3c488d7047a)) (q (w 0xae40eb86570afe 0x89c03886c10432 0x214087802703ae 0x2160058027807e) (w 0x90449080ad1179 0xa3c3e5410f8326 0x12641774131868e 0x16c35f804482c3))) (q (q (w 0x2b2022c085007e 0x64c3e5886f057e 0x16c04280c482cf 0x2bc1b74045808a) (w 0x15bc15f8611024a 0x11419180270326 0x21602d808519f6 0x2be28a83550159)) (q (w 0x75c11c81fb0312 0x64c005803f0b1a 0x4920b7c085004e 0x1120a1c5150286) (w 0x724437404582f2 0x16c0b785bb0286 0x1e243b1803f03ae 0x214013800b008a))))) (q (q (q (q (w 0x16340fd80ae82df 0xa941ca40af8326 0x196c0a284ef0716 0x216411c8227103a) (w 0x2bc437858d0b8e 0x2140eb80450f12 0x2be013800b007e 0x13bc15280190621)) (q (w 0x89c40e865b059e 0x21bc258858d0472 0x225c05785bb0286 0x20d4022878902de) (w 0x9c02d800b02ea 0x16c35f803f010a 0x452013c2550033 0x2c2c35340458412))) (q (q (w 0x2be0ea828a810b 0x50e0c980d10159 0x128c40e886f14a6 0x2bc3e581db00f6) (w 0x165c09241458ec6 0x21644b781e502df 0x207416388970f12 0x3bc1004189900a)) (q (w 0x45418f818902ce 0x1e2444b87cb03aa 0x216c67940ef900a 0x25bc1c781898592) (w 0x16340ed8a750422 0x1d8c0a2878901de 0x9c44b880510b2 0x3be00c805b007e)))) (q (q (q (w 0x28c07582570249 0x5ba0a2c01901de 0x20741638859062a 0x7543c48115063e) (w 0x234006418f900a 0x10240618013086e 0x8042b781750782 0x7540b381930536)) (q (w 0xfc0c781fb0f96 0x27643e5814500b6 0xd2046c01901de 0x20d438f816d138e) (w 0x4540ba82a10556 0x35c195824f10b2 0x163411c8309140a 0x44c402878917ea))) (q (q (w 0x276400c8145011a 0x1f2a01ac03f01de 0x23601a8027018e 0xd401381790f11) (w 0x30ac12d84148187 0x72402981cb0446 0x35e56189c7070e 0x21bc4ff80ff0285)) (q (w 0x163442c876301ae 0x35e167865b0962 0x1ee4039824707a5 0xe2c019407398a2) (w 0x33e401880830796 0x1cc16e8305038a 0x1d8c0a1886f00a6 0x271c258858d0472))))))) (q (q (q (q (q (q (w 0x106c068865b1692 0x35c48b807700d2 0xc640e8175106a 0x8642308033024d) (w 0x35c03b80690062 0x12c42c6823910b2 0x5d441a881d0cb6 0x23406181130612)) (q (w 0x16c01f8035004e 0x6602d86bf0032 0x592013c32319f5 0x1af400c403189ae) (w 0x8409888ec8067 0xfc3ab84990066 0x20d41c58312806b 0x11a44378a31128e))) (q (q (w 0x784163896f112e 0x16e032802110b2 0x1f2c02d859300e1 0xfc019802100c2) (w 0x10c01f405b806a 0x33c15888a08087 0x225c05a894313fe 0x8415a81e10086)) (q (w 0x164c40e4043807e 0x8403087cb0086 0xd601a805b0066 0x1f5c0e1806d0f71) (w 0x54c19c82130a4e 0x59411e85490676 0x33c13c816b106a 0x2fc055871908ba)))) (q (q (q (w 0x16340f084a9070e 0x8fc44b40438042 0x84266886f0086 0x6a411c820b007e) (w 0x20d2021c0350066 0xad44b7405b869a 0x123a036c02100c2 0x1ce4dc883510aa)) (q (w 0xcc02182390042 0xd600c86b9006a 0xd601a810d0031 0xd4021c6b90031) (w 0x1841928016806b 0xd200bc033006a 0x9da041c033030e 0x21643b18035008e))) (q (q (w 0x8404187cb002e 0x12c13b408d8066 0x145436c88a109d6 0x1d8c01a842f09b6) (w 0x8404187cb10b2 0x23400b803f0066 0x14b457787108097 0x34c52185c5084e)) (q (w 0x2ac38c83cb0a92 0x12c4378053070e 0x21643b184ad0132 0x1f2c2c681d7002e) (w 0xfc01980210106 0x22840b883a68097 0x1d8c01d818d055e 0xa8c02981d710b2))))) (q (q (q (q (w 0xfc2c684ef054a 0x2d4049886f04ee 0x12c48b8077011a 0x8400b80830f96) (w 0x5e0218033006a 0xaea01ac263167d 0x2eea01dc3eb0646 0x92c28d8517033a)) (q (w 0x12d401e80650562 0x27fc450404b888a 0x2074163804b00a7 0x12e01088050f12) (w 0x20e01084af1641 0x892046c42b0df9 0x234257808307e2 0x14c2b78017096a))) (q (q (w 0x207416381230096 0xec40287890b26 0x1f2c0578021002e 0xee0218021002e) (w 0x12e4028a5d0109 0x1ee2041c1a702d5 0x5aa042c0e901f6 0x107c081408d856e)) (q (w 0xa540b580550106 0xb244044055802e 0x3a450282f30f32 0x76c00b80cf01f6) (w 0x23407b4083807e 0x19404182b100aa 0x18400b801900e2 0x216c04e40558076)))) (q (q (q (w 0x1fdc0d98c43050e 0x15241b8801719f2 0xfc2c681db0c42 0x76c3fb803905e6) (w 0x1bc4a04039807e 0x33c032808382d6 0x5c02a812f0072 0x15609180610076)) (q (w 0x5c06880650275 0x20a046c03b0472 0xd344128039019e 0xe600b80650076) (w 0x23401c834d0ee5 0xec02a81db1b42 0x15a01cc123007e 0xe4025801700ca))) (q (q (w 0x44405c4039802e 0xe602180388077 0xe601c84cd0469 0x402021c0211009) (w 0x317c35382c50046 0x12e25689dc8047 0x21bc62f85d10d4d 0x8c0c387ca80ab)) (q (w 0x8e00c86b9002e 0x79421e843f09d1 0xe1c50e845f03a2 0x1014072886f0b16) (w 0x8442c87630b76 0xfc427e825080af 0x414072851f053e 0x15c01b812f085e)))))) (q (q (q (q (q (w 0x1940028019007e 0x3c403080db095a 0xd42041c01701a2 0x12c450812f0976) (w 0x12e06d802102d2 0x1f5c097806f0b01 0x12c02b8083006e 0x3c403084ad01b6)) (q (w 0x10c01080d10f96 0x19400b8023007e 0x622011c0190d72 0x36c4b7821115b6) (w 0x163400b84ad1586 0x15201bc03f03b6 0x1c0402683b714fe 0x2441498d2b09b6))) (q (q (w 0x255403881bf0022 0x216441a80370086 0x19545618065002e 0x163403084ad0032) (w 0x58a008c03f0046 0xf94134833b0442 0x1c404b83950c42 0xd3415b80430fae)) (q (w 0x2164008803701a2 0x1842568ac30042 0x8c2c680190caa 0x460328017007e) (w 0x51c379852b0069 0x59436389c70a92 0x33c06a80dd014e 0x21bc1c380bf143a)))) (q (q (q (w 0x1942c68655099a 0x1c433f88590ec6 0x20140ed801900f6 0x8c0088017067a) (w 0x145a011c835007e 0x1f5c21a81a50272 0x84011848f056e 0x1ae403280170022)) (q (w 0xe40a840118032 0x4601980190022 0x2e6a00bc40b04f5 0xb3200cc01100d2) (w 0x1ae409282c30d7e 0x1fba011c011001e 0x8c426a403382ea 0xb0c13a8b850776))) (q (q (w 0xef4146800d0112 0x7ec0c981250026 0x44045800f032a 0x34403f860a806b) (w 0x44094800f03ee 0xe60c9828c806f 0xfe00885b300a1 0x21c04a855101bd)) (q (w 0x54c0a680cb001e 0xfc18282070f72 0x193435e806502ca 0xd40088069004a) (w 0x6601188050032 0x8e0fc81f3157d 0xab408c822b060d 0x3ac047813f0236))))) (q (q (q (q (w 0x15c425c83290146 0x8a439e40258022 0x9431a833f0776 0x15b44d1864d04c2) (w 0x9600880bd0116 0xd201cc3bb0071 0xc7c09a403582fa 0xfe00885311442)) (q (w 0x502025c6b9044d 0x136008864d088e 0xb6008864d0059 0x146402804b0031) (w 0x4202ac64d0021 0xe7400840578b46 0x20e1cc801080ff 0x42044c64f0021))) (q (q (w 0x1684008408d83fa 0x2460fb8010811f 0x4204cc5350021 0x1554008409d8aba) (w 0x2ae1d28010814f 0x4205ac54f0021 0xe8400840b98baa 0x2fe2cf8010817b)) (q (w 0x42061c1f50021 0x7fc00840cb840e 0x3560f7801081a7 0x4206bc5590021) (w 0xe7c00840dd8b92 0x3be4eb801081d3 0x42078c9a30021 0x57400840f793e2)))) (q (q (q (w 0x3fe376801081f7 0x42080cb9b0021 0x16bc0084103876a 0x44639a8010821b) (w 0x42089c93b0021 0x156c008411597e2 0x46e63880108233 0x42094c83f0021)) (q (w 0x1b4c0084131929e 0x4e62068010826b 0x4209dc1c70021 0x2c9c008413f8822) (w 0x50e29280108283 0x420a2c1a30021 0x19ac00841479b3e 0x576221801082a3))) (q (q (w 0x42007c00f0021 0x165400841639052 0x5b6171801082d3 0x42045c08b0021) (w 0x2d8c00841719a7e 0x486090801082fb 0x420c4c1b90021 0x1354008418d88c6)) (q (w 0x2ee05d8010831f 0x4204dc09b0021 0xff40084107820e 0x6761818010832f) (w 0x420d0c1e90021 0x115c00841a3836a 0x1e0038010834b 0x420d3c2030021)))))))) (q (q (q (q (q (q (w 0xfcc00841ab83ce 0x7e00f8010835f 0x420cfc19f0021 0x28400841b3840a) (w 0x6d626580108143 0x420dcc2490021 0x33400841bb9b56 0x6560ca8010819b)) (q (w 0x42085c10b0021 0x52c028401189e2 0x1af401b40198032 0xa01bc055032e) (w 0xd1c0b0405182ae 0x13ec0dc807c8297 0x2a5203ec571096a 0xc622381570062))) (q (q (w 0x23cc3e5807d00a5 0x1af43c48019058e 0x2074045800f031e 0x29423386fc80a7) (w 0x20d402880310fae 0x1af403280530682 0x22c06b818f0032 0x1ae401b800f00aa)) (q (w 0x1460e280b68063 0x7c43dc81591641 0xcac12280f101aa 0x1441a08835091e) (w 0x65417586bd0246 0x4b2028c00f0116 0x3c37e851b086a 0xdc028803080a7)))) (q (q (q (w 0x3f2018c0190d72 0x8bc1df40518932 0x3d427e83bb012a 0x38c28d84350bfe) (w 0x63c0b986fd11f6 0x154229800f02a2 0x5a40d484830116 0x58c05a82d480fb)) (q (w 0x98412e825f0c6a 0x120c0458055004a 0x1ae435e80a300fa 0x8c400640258062) (w 0x1afc01280348063 0x164459c407d8d2e 0x9614480248147 0xeea052c3c1021d))) (q (q (w 0x3414681150462 0x3c0d180130056 0x360fd808b0326 0x1f40128055014a) (w 0x9607f8025006a 0x1340c4815f031d 0x26e441a800f032a 0x1f2c17585310116)) (q (w 0xdc35c8055007e 0x661448019004a 0xdcc41c80930145 0x1afc006402b86e2) (w 0x641138024801b 0xb4c1738b208033 0x3ec08b8284804b 0x14240c0848c806b))))) (q (q (q (q (w 0xb1c0e982f2806f 0xfe40e87cb01b6 0x182c00980310229 0x1afc0c982bf05f6) (w 0x59a018c56f03f6 0xf0401c404d8472 0x7ec04586bf009a 0xc635e80310ade)) (q (w 0x3c04880d10c15 0x9bc05640398326 0x20c04e404d8326 0xe44dc802880fb) (w 0x1af406286bf0f96 0xde2018c00b0062 0x40408982dd021a 0xe6191808901ee))) (q (q (w 0x1ee2006c0890019 0xbc08982fd0196 0x134006402f924e 0x182006c0310d7a) (w 0x12ec35c88a113fe 0xb1c2b7842f0dfa 0x251406a8b228063 0x131c031836500b2)) (q (w 0x166032856f0652 0x16465e803108a1 0x452018c04d001a 0x1f5c21a827d037a) (w 0xc403280190d72 0x16600686db001a 0x20d40ae834114cd 0x1ae444b8061103a)))) (q (q (q (w 0xc400c800d197a 0x16600686db00b2 0x7ec04581930581 0x64c05d80128107) (w 0x4e04186290116 0x342b7803100b2 0x34404886128063 0x14540068059885e)) (q (w 0x225c01f80608107 0xc400680190d72 0x342668cbd0106 0xa3407683be807f) (w 0x16c2041c00f0116 0x2b3404a40a38032 0x18b42ba84351642 0x6d430586130c52))) (q (q (w 0x3c068810301be 0x3404586b90252 0x225a052c03f0032 0x14a056c8130192) (w 0x15c410983bd0aee 0x22c450830f097a 0x14e007878900ca 0x55c1b581b51641)) (q (w 0xeec041857502ca 0x3c247805308ee 0x117441a8943019e 0xb1c0e988f312de) (w 0x2b435c881d0f96 0x340328cbd014a 0xfc0188019013e 0x3c02680128063)))))) (q (q (q (q (q (w 0xc6018800d0027 0x34401ac0910069 0x59201fc019001e 0x2d6c450404d80ca) (w 0x225c08584db060a 0x22c06b83810032 0x5aa029c089001e 0x4ec0b6811705ee)) (q (w 0x6404580d700a6 0x14e00780650112 0x21c08a80df0129 0x1340a98155029a) (w 0x30c06582210f72 0xba007c00f00a6 0x3a017c3250112 0x3e018800d0d72))) (q (q (w 0xc616e80e7035d 0x4a026c0cb05f9 0x34010800d001e 0x2f40d9809c801b) (w 0x4e0888bfa801f 0x4a01fc1c5007d 0x15bc18f89410242 0x7402c4013845a)) (q (w 0x18406d88350a2a 0xd340518cbd0d72 0x4a00ec6bd001a 0xfc4b740138a62) (w 0xb2400987cb1372 0x1ae444b8061106a 0x3400e834d197a 0x3411386bd0032)))) (q (q (q (w 0x4c3ab800c8027 0x25741a6824c8027 0x39c07c805f07ea 0x14c418d83010226) (w 0x4c00682d70112 0x2e005800d044e 0xcfa006c1490321 0x1540c6847301a6)) (q (w 0x1afc042809b00fe 0xb4c68440138136 0x111c19f81a5019a 0x11cc423863f0c76) (w 0x154239863500aa 0x2640d0817c8033 0x864168819c803b 0x201440e87cb058e))) (q (q (w 0x4c1e086bf0f12 0x21400c403f8016 0x16a00cc01d00fe 0x20143e580191372) (w 0x4e009803f0d7e 0x11cc02a8449020d 0x4c02a807f00d2 0x15c169807c8027)) (q (w 0x4c6414019833e 0x8dc2b587d68027 0x7540cf83a30552 0x11200ec00b00ae) (w 0xadc00e832b0d7a 0x77c189401d869a 0x2c16380db1286 0x21643c48805103a))))) (q (q (q (q (w 0x11c3d8403f8d7e 0x1fb43f887370ee2 0xfc00940538016 0x47a00ec34d003a) (w 0x138413980e90532 0x15c09f809104fe 0xfe1fc800b033e 0x3a404a83d5006d)) (q (w 0x1384132806f1142 0x9fc14281191266 0x244003838101de 0x2c004819f027e) (w 0x1e06d81d5007e 0x16dc270811f01d1 0x94590827f013a 0x1afc3c48805000e))) (q (q (w 0x15c0ea819f0032 0x25dc02240078016 0x1afc40e87cb106a 0x7400980070656) (w 0x117458640078016 0x1afc3c48805106a 0x1e00e8013000e 0x1e00386bd044d)) (q (w 0x4c404e800f06f1 0xc40d38091017e 0x3dc32080d68013 0x3e02b808d0072) (w 0x4e02b810b01ed 0xc6c57d81130441 0x4c3e58047103a 0x1d8c42c87890012)))) (q (q (w 0x2600580890d7e 0x1a009c1f90141 0xafc08440078012 0x2c05f832900c6) (w 0x34407089408013 0x182a00cc00701d6 0x179c04880d1017e 0x7c00c86bf027a)) (w 0x1a00cc00b000e 0x98012 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,10738679948),(2,12282306720),(3,138551955226721),(4,1135017619231154273),(5,102),(6,29017540233319650101968912),(7,1098988822212288681),(8,124806784991399),(9,9076784488044362489982),(10,56221766037663382830948390),(11,114912388030561),(12,138551954776108),(13,1098997070629716100),(16,2072672),(17,1130515668736655412),(19,1135008823070433320),(20,138546921832506),(21,109955659407385),(22,7859213803088084369505),(23,138550613057660),(25,98964502691892),(26,8560244123285209776172),(29,1764733060227308270370662765346820),(30,13423403111),(32,1076488965479981159),(33,98964368785460),(34,12349063212),(35,31132275073017152178167814),(37,1499261),(38,101167217672325),(40,6715371480556648177709),(41,6715425583132381184045),(42,2007253),(43,15638012073),(44,127556838490156),(46,4848075321335621548511563642773607),(48,83571205996568),(50,1319008),(51,900803498022609028),(53,900812294652502148),(54,5608368697543760453668),(55,9731940396),(56,1490998),(57,5111612929314856476245637959360553),(58,131400095686697),(59,14228562004),(60,918813498284212269),(61,12282175532),(64,67403813117030676197343257),(68,2007221),(70,12148088997),(71,1908905),(72,1941548),(73,13422501913),(76,1859747),(83,1099008067021586596),(84,84121096028204),(85,14295801989),(87,11342651436),(88,968391031161602144),(92,1941709),(95,1908937),(96,122610244362336),(98,138550545489972),(99,12148088958),(104,1450028),(106,11342749859),(107,1099005867595432100),(110,1941739),(114,129755862343776),(121,92367299018792),(127,253),(128,12148088980),(130,130855373971552),(137,12349513891),(138,15906586748),(139,116561655931021),(141,12148088998),(142,55012323281313351090896921),(145,14295834720),(146,1179774),(147,31132275091037047171973124),(148,15905816620),(149,14899200096),(151,109959485063240),(154,99516876472360),(155,118757524488288),(156,86870814924844),(159,13154721836),(160,1099008064605159587),(161,15973589193),(162,13960028204),(163,15906586757),(165,819723855215304740),(167,134152768102547),(173,98964570112052),(183,38084963644407818502742020),(184,2072777),(186,1532030),(187,1071974922975166560),(188,12147957886),(189,129207045701728),(191,12282404960),(193,122609975935072),(195,12148088928),(197,954873082366599253),(199,1044959372995371172),(204,4827787950300406179649483396931681),(205,122610244370528),(207,11342749740),(211,12148056108),(212,10805780576),(213,1015875),(214,414377899861417989),(216,76169189396542387269328937),(219,1076474670889287776),(221,12550840489),(234,11879653420),(245,76170259577938830865432672),(246,16577650814),(263,16040943742),(267,16040452222),(271,102262970482746),(272,1135006622772535420),(275,1499262),(281,1126030763155767392),(283,819750800901554279),(285,1433726),(307,102816082649132),(310,129205167022124),(319,1062946280492531756),(321,69822948237350),(322,1062946280089681964),(334,6715425583132918874156),(345,138551015473206),(348,60480052191273),(350,9297978736457355272217),(368,1053962173263577112),(393,56521082393530913417011204),(396,3800358072196287201305),(435,32989040255012),(533,14027432032),(535,14027399264),(538,14026940512),(558,1135006066237988909),(562,950371684984594581),(577,119311307055200),(588,12214247475),(602,119311441764448),(606,119311441272928),(614,13490135136),(624,100067035111527),(637,122610245099616),(638,122610244640864),(653,122060287508576),(655,122059750637664),(713,12282306656),(730,1071986465498603616),(877,11342651488),(899,382838957232504857),(939,1499289),(988,1134996176338190460),(1003,1532048),(1029,1053962173800874068),(1075,117661167190105),(1092,1098997070630109317),(1118,138551887667272),(1125,32989040254996),(1138,56628540227625),(1168,1450142),(1182,1098979476296245411),(1184,1499280),(1207,382835108740366361),(1244,32439150157865),(1279,47832447205401),(1303,4353827965997123420182),(1305,270246217769132073),(1321,56628540252201),(1331,382838957366747161),(1351,109961364119641),(1375,1053962173263806516),(1409,134152700993700),(1414,382838957635182617),(1435,1098977826223448212),(1438,56628808704041),(1444,531457195313979417),(1459,7379512870086816972872),(1495,463918595274367014),(1516,3800421132487614578713),(1557,31435650374687562141933576),(1559,3800358068347996520473),(1570,3800421132487614603289),(1620,138549740429352),(1624,138552827437142),(1630,138550545735732),(1661,138549740183592),(1685,47832715681817),(1730,562980193548214313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2445022 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xd0441a86bd02e9 0x207400487cb1466 0x1d5c00c86bf100a 0x1afc0174009800e) (w 0x162003c0070012 0x32f40cd400980ae 0x37405c851f157e 0x1ec403280e5085e)) (q (w 0x2414e4019800e 0x304405400980ca 0x10bc06e80b90a3e 0x76032812301ca) (w 0x7600e81230f81 0x66c10f8b0d05c1 0x2e428f86b902ea 0x194072842f01ba))) (q (q (w 0x4743b6401f868e 0x241a3801d003e 0x7605f80588013 0x1c00c804b0011) (w 0x8e402580528013 0x660038009003a 0x87a00fc1d30295 0xd1c17782c9069a)) (q (w 0x7400c801f03a6 0x102004c0070012 0x37428f819b053e 0x10bc0728105022a) (w 0x1b200cc0650016 0x48c00e889703a6 0x2440280190f96 0x20428f4009800e)))) (q (q (q (w 0x61c217876d0d72 0x3a00cc07100ca 0x53c09a400f8112 0x96044831b1606) (w 0x9400780190f95 0xc0a38078801f 0xb0c28f818509fa 0x50c30486111242)) (q (w 0x2fc03882b90bce 0x740058065085e 0x1c004817f001e 0xe0b88007099a) (w 0x1bc270806704a5 0x67c14280ab04fe 0xafc0018091027e 0x23c01a40078016))) (q (q (w 0x2600181d5033e 0x22007c0550035 0xcac0478007800e 0x89c35e8009808a) (w 0xe0401640198d7a 0x33c093804f1856 0xd041b388cb03be 0x2a3c2c28175106a)) (q (w 0x225c3c488590006 0x1af435f881d0016 0x3140018019117a 0x1c1c22e80288037) (w 0x126400d86bf0f12 0x6600c86bd018a 0x6e41a89b90f95 0x6635e82270031))))) (q (q (q (q (w 0xafc0cc820f00b9 0x2c0018329011e 0x744728cfa803b 0x31400580710932) (w 0x643ab80190d7a 0x2504003401981fe 0x51421a808f015e 0x26406a818e800f)) (q (w 0x222428d800f09f6 0x3e02a84b5088a 0x32a200ec01902b5 0x1e00c8021000e) (w 0x77c22e83131069 0x1264038896f0e0e 0x14005802110b2 0x3c35c8789112e))) (q (q (w 0x32a40328021011e 0x1c00c8021003a 0x1600c80211962 0x1e01086db1951) (w 0x1dfa002c019000a 0x182007c0930316 0x164c35c8805057a 0x8465480190042)) (q (w 0x6400380050032 0x1e0158774800b 0x1bc059813900d5 0xa741ab8941086a) (w 0xc11c80d100ca 0x840398804803b 0x7600c801d0472 0x2072012c0050d72)))) (q (q (q (w 0x2c07f807b14a6 0xacc529800a8053 0xa401082390036 0x1401286b90086) (w 0x60c09540058032 0x6c69587fc8037 0x1dc411387ed0066 0x2200dc019000a)) (q (w 0x260028227000a 0x49421a81b70c21 0x2c40074025857e 0x3e005803d10ce) (w 0x1404780650049 0x27fc3e140298032 0xb1c53387c10162 0x64002803d0f66))) (q (q (w 0xd1c014876d0006 0x89c005801b0012 0x2e43074009800a 0x8cc15080230856) (w 0x311403a8c2f0ffa 0x1fd43b887ed0432 0x7c022401b8016 0x2411c832b0036)) (q (w 0x89c0018019000a 0x23c0124009800a 0x19400e87cb0037 0x640048021000a) (w 0x6e0d4801a8013 0x4da00ecbaf0015 0x86400e87fd097a 0xc3fa801b0f62)))))) (q (q (q (q (q (w 0x28ba00fc00b0fda 0x73410e83b10076 0x1f0400a87c303be 0x120c25e809706ce) (w 0x4dc0ba8125092a 0x36143dd872f0f6e 0x2a41a380030cae 0x144005801f0036)) (q (w 0x7c00d80a9068e 0x5600c8009000a 0x122200fc0211141 0x60c0f684bd02ee) (w 0xae42f3801d003e 0x2072011c00b0432 0x6c07980230042 0x2c001803d025e))) (q (q (w 0x640048005002a 0x2d9a002c0090eae 0xc8c080893d029e 0x1eec00280890006) (w 0x1042da40098006 0x9fc133826d0fae 0x1404881a701a2 0x84c14140158016)) (q (w 0x1f2c0dd811b106a 0x21ba00cc00501fe 0x6c200dc00301fe 0x6435e80ff002a) (w 0x11a00ac00b0d72 0x18407f876310b2 0x5435e800b0d72 0x207200ac6b90032)))) (q (q (q (w 0x54038401981fe 0x1407f802e802b 0x1200ac6b9002a 0x5d43da4021818e) (w 0x50411d82728047 0xf4058817b022e 0x2c00280890006 0x244068827f050a)) (q (w 0x13440068132804b 0x402480d9035a 0x4940b78335012e 0x61a2800b059e) (w 0x2d2433c832d004a 0xc01e80b100ee 0x69a006c00b000a 0x2c403b800d0002))) (q (q (w 0x19e45a48d2b0f86 0x843db876d0046 0xf435f800f0012 0x195c00a80050006) (w 0x5d43b940018016 0x5d459e88248013 0x92006c00b0006 0x5d439f882d008e)) (q (w 0x240058319038a 0x3400e8b3d002a 0x410c80070d7e 0x1c400580150006) (w 0x2e423280128003 0x29c06b8b37022a 0x2284008823703da 0x84c0cc8bd9042e))))) (q (q (q (w 0x234047811b057e 0x3fc3c487cb004e 0x1404480030036 0x1e0058001002a) (w 0x34414280170c1d 0x1400181a70252 0x179c07f8763008e 0x1e2400581ab0572)) (q (w 0xe000800701fe 0x4001802101e5 0x69c0124007802a 0x7c3b181eb008e) (w 0x6c0d58c4501fe 0x1840058239000a 0x1c00a80010006 0x12000c0010032))) (q (w 0x6000801502f2 0x53c3dc82210099 0xc6c07f81130112 0xe35f80050002) (w 0xc002817f0001 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h64 h94 h95 h96 h110 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2445022 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4028,(R u1 Z5 1),(R u1 Z5 1)⟩,Z907,(R u37 Z1910 37),(R u120 Z2889 120)⟩,⟨⟨(R u7 Z316 7),Z4121,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1126 u94 94),(R Z2196 u171 171),(R u57 Z3123 57)⟩,⟨Z488,(R Z1337 u94 94),Z2414,Z3644⟩,⟨(R u71 Z742 71),Z1712,Z2650,Z3952⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4051,(R u1 Z44 1),(R u1 Z44 1)⟩,Z940,(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z361 71),Z4145,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1182,(R u60 Z2233 60),(R (R Z3205 u110 110) u128 128)⟩,⟨Z535,(R u96 Z1426 96),(R (R Z2485 u110 110) u128 128),Z3854⟩,⟨(R u96 Z798 96),Z1754,(R u120 Z2686 120),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4083,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z995 u28 28) u148 148),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨(R u65 Z418 65),(R u120 Z1227 120),Z2260,Z3317⟩,⟨Z596,Z1505,Z2551,Z3908⟩,⟨(R u65 Z856 65),Z1818,Z2770,Z3990⟩⟩,⟨⟨⟨Z186,Z4103,Z186,Z186⟩,Z1032,(R (R Z2143 u58 58) u170 170),(R u57 Z3014 57)⟩,⟨Z467,(R u121 Z1276 121),Z2335,Z3441⟩,⟨Z689,(R u95 Z1594 95),(R Z2615 u179 179),Z3930⟩,⟨Z882,(R u37 Z1873 37),Z2798,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4034,(R u65 Z22 65),(R u65 Z22 65)⟩,Z911,(R u101 Z1934 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u71 Z321 71),Z4129,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),Z2217,(R u121 Z3138 121)⟩,⟨Z493,Z1341,Z2421,Z3663⟩,⟨(R u71 Z749 71),Z1727,Z2657,Z3958⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4055,(R u65 Z66 65),(R u65 Z66 65)⟩,Z947,(R u120 Z2049 120),(R u121 Z2931 121)⟩,⟨⟨(R u71 Z366 71),Z4151,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1209,(R u60 Z2237 60),(R (R Z3209 u94 94) u110 110)⟩,⟨Z547,(R u96 Z1437 96),(R u57 Z2490 57),Z3896⟩,⟨(R u96 Z803 96),Z1760,(R u37 Z2703 37),(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z156,Z4087,Z156,Z156⟩,Z1001,(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨(R u65 Z430 65),(R u57 Z1242 57),(R Z2273 u124 124),Z3323⟩,⟨(R (R Z621 u5 5) u14 14),(R (R Z1521 u14 14) u32 32),(R (R Z2565 u58 58) u178 178),Z3918⟩,⟨Z866,(R Z1843 u164 164),(R u120 Z2780 120),Z3994⟩⟩,⟨⟨⟨Z190,Z4107,Z190,Z190⟩,Z1054,Z2159,(R u121 Z3038 121)⟩,⟨Z473,Z1282,(R Z2353 u14 14),Z3469⟩,⟨(R (R Z703 u94 94) u110 110),(R u95 Z1605 95),Z2629,Z3938⟩,⟨Z887,(R u37 (R Z1888 u5 5) 37),Z2817,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,Z916,(R u101 Z1941 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u71 Z331 71),Z4133,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u95 (R u71 Z1163 71) 95),Z2221,(R u121 Z3149 121)⟩,⟨Z509,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2434,Z3690⟩,⟨(R (R Z782 u14 14) u32 32),Z1734,(R u60 Z2667 60),(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4059,(R u65 Z70 65),(R u65 Z70 65)⟩,Z958,Z2055,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z370 71),Z4157,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 (R u96 Z1217 96) 120),(R u60 Z2242 60),(R u95 Z3253 95)⟩,⟨(R (R Z571 u28 28) u140 140),Z1457,(R u121 Z2516 121),Z3900⟩,⟨(R u1 Z814 1),Z1773,(R u101 Z2729 101),Z3981⟩⟩,⟨⟨⟨Z160,Z4091,Z160,Z160⟩,Z1018,Z2112,(R u121 Z2982 121)⟩,⟨Z443,(R u57 Z1250 57),(R u37 Z2285 37),Z3382⟩,⟨Z629,(R u96 (R u95 Z1582 95) 96),Z2586,Z3922⟩,⟨Z873,Z1857,Z2788,Z4000⟩⟩,⟨⟨⟨Z288,Z4113,Z288,Z288⟩,(R Z1072 u69 69),Z2167,(R Z3050 u124 124)⟩,⟨Z479,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2389,Z3500⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1666 1) 37),Z2641,Z3942⟩,⟨Z895,(R u101 Z1895 101),(R u120 Z2834 120),Z4020⟩⟩⟩,⟨⟨⟨⟨Z35,Z4044,Z35,Z35⟩,Z926,(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z340 7),Z4139,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1171 71),(R u60 Z2226 60),Z3166⟩,⟨Z523,Z1391,Z2468,Z3810⟩,⟨(R u96 Z794 96),Z1750,(R u120 Z2679 120),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z970,Z2064,(R u121 Z2939 121)⟩,⟨(R u1 Z398 1),(R u120 (R u96 Z1223 96) 120),Z2253,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z592,(R u95 Z1485 95),(R u121 Z2529 121),Z3904⟩,⟨(R u65 Z843 65),Z1799,Z2748,Z3986⟩⟩,⟨⟨⟨Z182,Z4099,Z182,Z182⟩,Z1022,Z2135,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z455,(R u121 Z1268 121),(R u101 Z2320 101),Z3388⟩,⟨Z644,(R u96 (R u95 Z1586 95) 96),Z2591,Z3926⟩,⟨Z878,Z1867,(R u120 Z2793 120),Z4005⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4117,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1091,(R Z2191 u171 171),(R u57 Z3112 57)⟩,⟨Z483,Z1328,Z2406,Z3601⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1692 65) 101),Z2645,Z3948⟩,⟨Z903,(R u101 Z1901 101),(R u120 Z2841 120),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4029,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,(R u37 Z1911 37),(R u120 Z2897 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4122,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1127 u94 94),Z2198,(R u121 Z3132 121)⟩,⟨Z489,Z1338,Z2415,Z3645⟩,⟨(R u95 (R u71 Z745 71) 95),Z1723,Z2651,Z3953⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4052,(R u65 Z63 65),(R u65 Z63 65)⟩,Z943,Z2011,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z362 71),Z4146,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1183,Z2234,(R (R Z3206 u94 94) u128 128)⟩,⟨Z540,(R u96 Z1431 96),(R Z2486 u128 128),Z3866⟩,⟨(R u96 Z800 96),Z1755,Z2689,(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4084,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z996 u28 28) u148 148),(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨(R u65 Z421 65),(R u120 (R u96 Z1228 96) 120),Z2262,Z3319⟩,⟨Z597,Z1507,Z2560,Z3914⟩,⟨Z859,Z1822,Z2771,Z3991⟩⟩,⟨⟨⟨Z187,Z4104,Z187,Z187⟩,(R Z1046 u5 5),Z2145,(R u57 Z3015 57)⟩,⟨Z469,(R u121 Z1277 121),Z2340,Z3445⟩,⟨(R Z700 u110 110),(R u95 Z1595 95),(R Z2616 u179 179),Z3935⟩,⟨Z883,(R u37 Z1875 37),Z2799,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,Z912,(R u101 Z1935 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u71 Z327 71),Z4130,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1141 7),Z2218,(R u121 Z3142 121)⟩,⟨Z496,Z1355,Z2424,Z3665⟩,⟨(R u95 (R u71 Z751 71) 95),Z1728,(R u60 Z2661 60),Z3959⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R u65 Z67 65),(R u65 Z67 65)⟩,Z950,(R u120 Z2051 120),(R u121 Z2932 121)⟩,⟨⟨(R u71 Z367 71),Z4152,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u96 Z1210 96),Z2238,(R (R (R Z3210 u94 94) u110 110) u128 128)⟩,⟨Z548,(R Z1444 u124 124),(R u57 Z2493 57),(R Z3897 u14 14)⟩,⟨(R u96 Z804 96),Z1761,(R u37 Z2706 37),(R Z3978 u14 14)⟩⟩,⟨⟨⟨Z157,Z4088,Z157,Z157⟩,Z1002,(R u121 Z2102 121),(R u121 Z2979 121)⟩,⟨(R u65 Z431 65),(R u57 Z1244 57),(R Z2274 u124 124),Z3327⟩,⟨(R (R Z623 u5 5) u14 14),(R (R Z1524 u14 14) u32 32),(R (R Z2566 u58 58) u178 178),Z3919⟩,⟨Z868,(R Z1844 u164 164),(R u120 Z2781 120),Z3997⟩⟩,⟨⟨⟨Z191,Z4108,Z191,Z191⟩,Z1056,(R Z2164 u110 110),(R u121 Z3039 121)⟩,⟨Z476,Z1288,Z2382,Z3472⟩,⟨(R (R Z704 u94 94) u110 110),(R u96 (R u95 Z1637 95) 96),Z2632,(R Z3939 u14 14)⟩,⟨Z891,(R u101 Z1889 101),(R Z2829 u56 56),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,(R u37 (R u7 Z1962 7) 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u71 Z332 71),Z4134,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1165 71),Z2222,(R u121 Z3150 121)⟩,⟨Z512,(R (R Z1365 u28 28) u155 155),Z2435,Z3745⟩,⟨(R u96 Z787 96),Z1735,(R u120 Z2674 120),(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4060,(R u65 Z71 65),(R u65 Z71 65)⟩,Z964,(R u120 Z2056 120),(R u121 Z2936 121)⟩,⟨⟨Z386,Z4160,Z386,Z386⟩,(R u96 Z1219 96),(R u60 Z2243 60),(R u95 Z3256 95)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1469 u31 31) u157 157),(R u121 Z2519 121),Z3901⟩,⟨(R u1 Z823 1),Z1787,(R u101 Z2732 101),Z3982⟩⟩,⟨⟨⟨Z161,Z4092,Z161,Z161⟩,Z1019,Z2117,Z2999⟩,⟨Z444,(R u57 Z1251 57),(R u101 Z2313 101),Z3384⟩,⟨Z631,(R u96 (R u95 Z1583 95) 96),Z2588,Z3923⟩,⟨Z875,Z1858,(R u120 Z2790 120),Z4001⟩⟩,⟨⟨⟨Z290,Z4114,Z290,Z290⟩,(R Z1075 u69 69),(R Z2168 u110 110),(R u57 Z3106 57)⟩,⟨Z480,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2392,Z3521⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1672 1) 37),Z2642,Z3944⟩,⟨Z897,(R u101 Z1896 101),(R u120 Z2836 120),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4045,(R u1 Z37 1),(R u1 Z37 1)⟩,Z932,(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u95 (R u71 Z1172 71) 95),Z2227,(R u64 Z3174 64)⟩,⟨Z526,(R u96 Z1421 96),(R (R Z2482 u110 110) u128 128),Z3821⟩,⟨Z795,Z1751,(R u120 Z2680 120),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4080,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z973,(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨(R u1 Z402 1),(R u120 Z1224 120),Z2254,(R u64 Z3267 64)⟩,⟨Z593,(R u95 Z1487 95),(R u121 Z2532 121),Z3905⟩,⟨(R u65 Z845 65),Z1813,Z2753,Z3987⟩⟩,⟨⟨⟨Z183,Z4100,Z183,Z183⟩,Z1023,(R (R Z2138 u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z456,(R u121 Z1270 121),(R u101 Z2322 101),Z3390⟩,⟨(R Z646 u69 69),(R u96 (R u95 Z1588 95) 96),Z2592,Z3927⟩,⟨Z879,Z1868,(R u120 Z2794 120),Z4006⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4118,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1094,(R Z2193 u171 171),(R u57 Z3116 57)⟩,⟨Z484,Z1330,Z2409,Z3613⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1698 65) 101),Z2646,Z3949⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),Z2843,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R u65 Z19 65),(R u65 Z19 65)⟩,Z909,(R u37 Z1913 37),(R u120 Z2898 120)⟩,⟨⟨(R u71 Z319 71),Z4123,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1128 u94 94),Z2201,(R u121 Z3136 121)⟩,⟨Z490,(R Z1339 u94 94),Z2418,Z3651⟩,⟨(R u71 Z746 71),Z1724,(R u60 Z2655 60),Z3954⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4053,(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,Z2029,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z364 71),Z4147,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1194,(R u60 Z2235 60),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩,⟨Z545,(R u96 Z1432 96),(R (R Z2487 u110 110) u128 128),Z3868⟩,⟨(R u96 Z801 96),Z1758,(R u120 Z2692 120),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,Z998,(R u121 Z2093 121),(R u121 Z2945 121)⟩,⟨(R u65 Z422 65),Z1235,Z2264,Z3321⟩,⟨Z598,Z1509,(R (R Z2562 u58 58) u178 178),Z3916⟩,⟨Z864,(R Z1839 u164 164),Z2772,Z3992⟩⟩,⟨⟨⟨Z188,Z4105,Z188,Z188⟩,Z1050,Z2152,(R u121 Z3036 121)⟩,⟨Z470,(R u121 Z1279 121),Z2341,Z3446⟩,⟨(R (R Z701 u94 94) u110 110),(R u95 Z1597 95),(R Z2618 u179 179),Z3936⟩,⟨Z884,(R u37 Z1879 37),Z2804,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,Z913,(R u101 Z1937 101),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z328 71),Z4131,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),Z2219,(R u121 Z3143 121)⟩,⟨Z499,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2430,Z3670⟩,⟨Z758,Z1729,(R u60 Z2662 60),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4057,(R u65 Z68 65),(R u65 Z68 65)⟩,Z952,(R u120 Z2053 120),(R u121 Z2933 121)⟩,⟨⟨(R u71 Z368 71),Z4153,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 Z1213 96),(R u60 Z2239 60),Z3211⟩,⟨(R (R Z569 u28 28) u140 140),Z1447,(R u57 Z2497 57),(R Z3898 u14 14)⟩,⟨Z806,Z1763,(R u37 Z2712 37),(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z158,Z4089,Z158,Z158⟩,Z1005,(R u121 Z2106 121),(R u121 Z2980 121)⟩,⟨Z436,(R u57 Z1245 57),(R Z2275 u124 124),Z3328⟩,⟨Z626,(R u96 (R u95 Z1580 95) 96),(R (R Z2567 u58 58) u178 178),Z3920⟩,⟨Z869,Z1845,(R u120 Z2783 120),Z3998⟩⟩,⟨⟨⟨Z284,Z4109,Z284,Z284⟩,Z1058,(R Z2165 u110 110),(R u121 Z3040 121)⟩,⟨Z477,Z1305,Z2383,Z3488⟩,⟨Z705,(R u96 (R u95 Z1638 95) 96),Z2637,Z3940⟩,⟨Z892,(R u101 Z1891 101),(R Z2830 u56 56),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4042,(R u65 Z33 65),(R u65 Z33 65)⟩,Z919,(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4135,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),Z2223,Z3155⟩,⟨Z515,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2439,Z3753⟩,⟨(R u96 Z790 96),Z1737,Z2676,(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4063,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z968,(R u120 Z2057 120),(R u121 Z2937 121)⟩,⟨⟨Z387,Z4161,Z387,Z387⟩,(R u120 Z1221 120),Z2250,(R u95 Z3257 95)⟩,⟨Z573,(R (R Z1470 u31 31) u157 157),(R u121 Z2523 121),Z3902⟩,⟨(R Z833 u145 145),Z1788,(R u101 Z2736 101),Z3983⟩⟩,⟨⟨⟨Z162,Z4093,Z162,Z162⟩,Z1020,Z2122,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z450,(R u57 Z1253 57),(R u101 Z2316 101),Z3385⟩,⟨Z632,(R u96 (R u95 Z1584 95) 96),Z2589,Z3924⟩,⟨Z876,Z1859,(R u120 Z2791 120),Z4003⟩⟩,⟨⟨⟨Z293,Z4115,Z293,Z293⟩,Z1076,(R Z2169 u110 110),(R u57 Z3110 57)⟩,⟨Z481,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2394,Z3547⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1677 1) 37),Z2643,Z3946⟩,⟨Z899,(R u101 Z1898 101),(R u120 Z2837 120),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,Z935,(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z342 7),Z4141,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1174 71),(R u60 Z2231 60),Z3178⟩,⟨Z529,Z1422,(R Z2483 u110 110),Z3823⟩,⟨(R u96 Z796 96),Z1752,Z2683,(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4081,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨(R Z410 u137 137),(R u96 Z1225 96),Z2256,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z594,(R u95 Z1489 95),Z2541,Z3906⟩,⟨(R u65 Z849 65),Z1814,Z2758,Z3988⟩⟩,⟨⟨⟨Z184,Z4101,Z184,Z184⟩,Z1025,(R (R Z2140 u58 58) u170 170),(R u57 Z3012 57)⟩,⟨Z460,(R u121 Z1271 121),(R Z2325 u110 110),Z3412⟩,⟨(R Z651 u69 69),(R u96 (R u95 Z1589 95) 96),Z2593,Z3928⟩,⟨Z880,Z1869,(R u120 Z2795 120),Z4007⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4119,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1123 u94 94),(R Z2194 u171 171),(R u57 Z3117 57)⟩,⟨Z485,(R Z1335 u94 94),Z2411,Z3632⟩,⟨(R u95 (R u71 Z739 71) 95),(R u101 (R u65 Z1703 65) 101),Z2647,Z3950⟩,⟨Z905,Z1905,Z2858,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4033,(R u65 Z21 65),(R u65 Z21 65)⟩,Z910,(R u101 Z1932 101),(R u120 Z2901 120)⟩,⟨⟨(R u71 Z320 71),Z4128,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),Z2214,(R u121 Z3137 121)⟩,⟨Z492,(R Z1340 u94 94),Z2420,Z3661⟩,⟨(R u95 (R u71 Z748 71) 95),Z1726,(R u60 Z2656 60),Z3955⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4054,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,(R Z2035 u56 56),(R u121 Z2930 121)⟩,⟨⟨(R u71 Z365 71),Z4148,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1206 u32 32) u56 56),Z2236,(R (R (R Z3208 u94 94) u110 110) u128 128)⟩,⟨Z546,Z1434,Z2488,Z3895⟩,⟨Z802,Z1759,(R Z2697 u124 124),(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z155,Z4086,Z155,Z155⟩,Z1000,(R u121 Z2096 121),(R u121 Z2977 121)⟩,⟨(R u65 Z424 65),(R u57 Z1239 57),Z2267,Z3322⟩,⟨Z599,Z1518,(R (R Z2563 u58 58) u178 178),Z3917⟩,⟨Z865,(R Z1842 u164 164),(R Z2776 u56 56),Z3993⟩⟩,⟨⟨⟨Z189,Z4106,Z189,Z189⟩,Z1051,Z2158,(R u121 Z3037 121)⟩,⟨Z472,(R u121 Z1280 121),Z2346,Z3449⟩,⟨(R (R Z702 u94 94) u110 110),(R u95 Z1598 95),(R Z2619 u179 179),Z3937⟩,⟨Z885,(R u37 Z1880 37),Z2806,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4039,(R u65 Z26 65),(R u65 Z26 65)⟩,Z914,(R u101 Z1938 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u71 Z330 71),Z4132,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1161 71),Z2220,(R u121 Z3144 121)⟩,⟨Z503,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2432,Z3689⟩,⟨Z776,Z1732,Z2663,(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4058,(R u65 Z69 65),(R u65 Z69 65)⟩,Z956,(R u120 Z2054 120),(R u121 Z2934 121)⟩,⟨⟨(R u71 Z369 71),Z4156,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1215 120),(R u60 Z2240 60),(R (R Z3237 u31 31) u191 191)⟩,⟨(R (R Z570 u28 28) u140 140),Z1456,(R u57 Z2503 57),Z3899⟩,⟨Z811,Z1765,(R Z2722 u181 181),Z3980⟩⟩,⟨⟨⟨Z159,Z4090,Z159,Z159⟩,Z1017,(R u121 Z2109 121),(R u121 Z2981 121)⟩,⟨Z440,(R u57 Z1248 57),Z2276,Z3352⟩,⟨Z628,(R u96 (R u95 Z1581 95) 96),Z2583,Z3921⟩,⟨Z871,Z1849,Z2786,Z3999⟩⟩,⟨⟨⟨Z287,Z4112,Z287,Z287⟩,Z1067,(R Z2166 u110 110),(R u121 Z3041 121)⟩,⟨Z478,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2385,Z3491⟩,⟨(R u7 Z707 7),(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2638,Z3941⟩,⟨Z894,(R u101 Z1892 101),(R u120 Z2833 120),Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4043,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z922,(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z334,Z4138,Z334,Z334⟩,(R u95 (R u71 Z1169 71) 95),Z2225,Z3158⟩,⟨Z519,(R u95 Z1372 95),Z2466,Z3756⟩,⟨Z791,Z1749,Z2677,(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4064,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z969,Z2059,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z389 1),Z4167,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u96 Z1222 96),Z2251,(R Z3258 u128 128)⟩,⟨Z588,(R (R Z1473 u31 31) u157 157),(R u121 Z2525 121),Z3903⟩,⟨(R u65 Z840 65),Z1791,(R u101 Z2742 101),Z3985⟩⟩,⟨⟨⟨Z181,Z4094,Z181,Z181⟩,Z1021,Z2126,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z454,(R u121 Z1265 121),(R u101 Z2317 101),Z3386⟩,⟨Z635,(R u96 (R u95 Z1585 95) 96),Z2590,Z3925⟩,⟨Z877,Z1865,(R u120 Z2792 120),Z4004⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4116,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1087,Z2170,(R u57 Z3111 57)⟩,⟨Z482,Z1317,Z2401,Z3550⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1678 1) 37),Z2644,Z3947⟩,⟨Z901,(R u101 Z1899 101),(R u120 Z2839 120),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4049,(R u1 Z43 1),(R u1 Z43 1)⟩,Z938,(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u95 (R u71 Z1175 71) 95),Z2232,(R (R Z3183 u58 58) u190 190)⟩,⟨Z531,(R u96 Z1425 96),(R (R Z2484 u110 110) u128 128),Z3824⟩,⟨Z797,Z1753,(R u120 Z2685 120),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4082,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z994 u28 28) u148 148),(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨(R u65 Z415 65),(R u120 (R u96 Z1226 96) 120),Z2258,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z595,(R Z1498 u94 94),Z2547,Z3907⟩,⟨(R u65 Z851 65),Z1817,Z2760,Z3989⟩⟩,⟨⟨⟨Z185,Z4102,Z185,Z185⟩,Z1028,(R (R Z2141 u58 58) u170 170),(R u57 Z3013 57)⟩,⟨(R Z462 u14 14),(R u121 Z1274 121),Z2330,Z3427⟩,⟨Z683,(R u95 Z1592 95),Z2594,Z3929⟩,⟨Z881,Z1870,Z2797,Z4008⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4120,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1124 u94 94),(R Z2195 u171 171),(R u57 Z3118 57)⟩,⟨Z486,(R Z1336 u94 94),Z2412,Z3641⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1704 65) 101),(R u60 Z2649 60),Z3951⟩,⟨Z906,(R u37 Z1906 37),(R u120 Z2888 120),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
