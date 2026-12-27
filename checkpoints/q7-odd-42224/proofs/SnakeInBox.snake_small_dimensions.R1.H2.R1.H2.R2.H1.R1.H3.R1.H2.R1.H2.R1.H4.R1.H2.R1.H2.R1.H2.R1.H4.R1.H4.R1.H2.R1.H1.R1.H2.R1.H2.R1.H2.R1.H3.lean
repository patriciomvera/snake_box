import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 105015911211163) (lf 13208364209366475784230) (lf 1695879)) (node (lf 11879587985) (lf 125908377182341) (lf 1974385) (lf 16912810108)) (node (lf 12819095703) (lf 5839167571) (lf 141304224555201) (lf 131954818023496)) (node (lf 129205167038635) (lf 123709890928797) (lf 3318163) (lf 129205167038635))) (node (node (lf 11074183301) (lf 68723570745373) (lf 7449976939) (lf 10470227996)) (node (lf 117108525703317) (lf 128106595131529) (lf 9445818464107210014896) (lf 12886425658)) (node (lf 106113677861009) (lf 120960776315076) (lf 3211529) (lf 16913129596)) (node (lf 3288719399) (lf 69825498701855) (lf 3457383) (lf 3288719399))) (node (node (lf 92919001391241) (lf 69823216705567) (lf 68726792429613) (lf 16912679036)) (node (lf 972865490711134344) (lf 5436448837) (lf 8523833435) (lf 13423345736)) (node (lf 6778298373) (lf 53332287348809) (lf 3522869) (lf 125359358771296)) (node (lf 62125695688749) (lf 141302345474257) (lf 3539315) (lf 62125695688749))) (node (node (lf 1302673) (lf 1614019) (lf 130307497500845) (lf 138548935098396)) (node (lf 8117288054694580748428) (lf 1695943) (lf 70927023726687) (lf 15301640259)) (node (lf 128104447402121) (lf 68725718605909) (lf 3195211) (lf 128104447402121)) (node (lf 132504104607913) (lf 13134568226422340206660) (lf 3473791) (lf 132504104607913)))) (node (node (node (lf 1597573) (lf 855787295844155546) (lf 62129454243913) (lf 1106006)) (node (lf 10134659219) (lf 56630687899719) (lf 62129722499121) (lf 13087637548)) (node (lf 53328528793629) (lf 5839151123) (lf 141303419248833) (lf 14228774996)) (node (lf 1053944579064422562) (lf 139103053717709) (lf 3473761) (lf 1053944579064422562))) (node (node (lf 73735) (lf 103916399599773) (lf 16040960235) (lf 1573016)) (node (lf 954848892909928580) (lf 8560262138234951729288) (lf 1007715) (lf 12482895930)) (node (lf 8265006124671624773776) (lf 120960574849172) (lf 3293455) (lf 123159530176596)) (node (lf 7449600047) (lf 122610177917086) (lf 3441003) (lf 7449600047))) (node (node (lf 7379382255801213173892) (lf 106115691405471) (lf 132507057873069) (lf 102265050841116)) (node (lf 50031738724379) (lf 15906513101) (lf 2072701) (lf 1572950)) (node (lf 125905692565667) (lf 14564368585) (lf 3440955) (lf 15033417824)) (node (lf 106114751783085) (lf 8302034753247350751392) (lf 3219847) (lf 106114751783085))) (node (node (lf 1695903) (lf 55530505183301) (lf 1957999) (lf 1573032)) (node (lf 2214846487) (lf 62127843418185) (lf 14093889002892771967038) (lf 16107044931)) (node (lf 1044931881915957412) (lf 68725987057693) (lf 3375445) (lf 1044931881915957412)) (node (lf 8855301943827497320592) (lf 13134568226422339960868) (lf 1245319) (lf 8855301943827497320592)))) (node (node (node (lf 1597587) (lf 4094124061) (lf 15638241481) (lf 15301927012)) (node (lf 1220629) (lf 1646665) (lf 111225898279994892218925104) (lf 116559775957036)) (node (lf 106113677910173) (lf 46734814781461) (lf 3227907) (lf 15034081376)) (node (lf 130303739076749) (lf 9298167940976811344028) (lf 3391845) (lf 130303739076749))) (node (node (lf 1122439) (lf 139101174472877) (lf 62129722712165) (lf 1245263)) (node (lf 86871553228934) (lf 1695949) (lf 2105577) (lf 123157785346106)) (node (lf 11208532131) (lf 12617996333166656897094) (lf 3309867) (lf 138552693194836)) (node (lf 16040468655) (lf 53332689952801) (lf 3441009) (lf 16040468655))) (node (node (lf 95118293049477) (lf 1153027620231151792) (lf 139104396091621) (lf 10469629980)) (node (lf 120409073885339) (lf 15906611405) (lf 14020088513050138345532) (lf 16107700336)) (node (lf 125905692565637) (lf 123709622395033) (lf 3211591) (lf 15301853284)) (node (lf 132504104607919) (lf 6913040483) (lf 3441021) (lf 132504104607919))) (node (node (lf 3288604689) (lf 55531042086981) (lf 62129856897071) (lf 1376335)) (node (lf 4228112407) (lf 62127843385361) (lf 70927023841377) (lf 1597566)) (node (lf 1400875) (lf 123709890978005) (lf 3490133) (lf 1400875)) (node (lf 516135) (lf 129757943210148) (lf 1376391) (lf 516135)))) (node (node (node (lf 10000343173) (lf 68723570860061) (lf 16175145129) (lf 16107233392)) (node (lf 86321931657363) (lf 99135754527523827993837576) (lf 141303419347153) (lf 11543560236)) (node (lf 106113677893785) (lf 12544200348022960848916) (lf 3449251) (lf 1695846)) (node (lf 8707709976289488486540) (lf 53332690034775) (lf 3539301) (lf 8707709976289488486540))) (node (node (lf 1122313) (lf 1135012671898615964) (lf 62129722662989) (lf 15033630816)) (node (lf 119307817394313) (lf 1794243) (lf 17181769944) (lf 138550948364346)) (node (lf 1351717) (lf 12617996332616565440534) (lf 3375413) (lf 835670)) (node (lf 16040452263) (lf 106390194929469984315408416) (lf 3391859) (lf 16040452263))) (node (node (lf 385031) (lf 565315) (lf 139104396091565) (lf 123155772080156)) (node (lf 1286173) (lf 647239) (lf 140754468831420) (lf 14228676692)) (node (lf 10847144907794593103878) (lf 14967087323) (lf 3408201) (lf 138554572243056)) (node (lf 106114751766673) (lf 6913024035) (lf 3359103) (lf 106114751766673))) (node (node (lf 10805715085) (lf 125908377215173) (lf 110620845065368920025317422) (lf 15033761888)) (node (lf 10805829783) (lf 132506252353681) (lf 17249050849) (lf 13422477384)) (node (lf 10994736874783114616866) (lf 121510733455517) (lf 3424599) (lf 10994736874783114616866)) (node (lf 1531963) (lf 13208364209916567371846) (lf 1572871) (lf 1531963))))) (node (node (node (node (lf 1106053) (lf 855787295844155546) (lf 1908841) (lf 14227767303)) (node (lf 14027071633) (lf 7822338331541218279556) (lf 62129856946257) (lf 1376382)) (node (lf 14966579351) (lf 6107603027) (lf 17248952545) (lf 138551887888456)) (node (lf 102816082649251) (lf 139103322218701) (lf 3375457) (lf 102816082649251))) (node (node (lf 13221666949) (lf 106115557187757) (lf 7315742763) (lf 1376408)) (node (lf 117108257235077) (lf 119311039013001) (lf 9445818464107209818288) (lf 12482797626)) (node (lf 123708011454617) (lf 990910679573102740) (lf 3162383) (lf 1032271)) (node (lf 4228259887) (lf 69825364451415) (lf 3506535) (lf 4228259887))) (node (node (lf 110511187435657) (lf 8523341871) (lf 59930162339885) (lf 1245310)) (node (lf 972865490711117960) (lf 6241755205) (lf 8523833403) (lf 1572943)) (node (lf 10773348923200854310916) (lf 53332287332425) (lf 3359031) (lf 15033221216)) (node (lf 62125695672337) (lf 123709622460577) (lf 3252619) (lf 62125695672337))) (node (node (lf 1433745) (lf 1630403) (lf 139104127393965) (lf 10470015004)) (node (lf 8117414157133615939732) (lf 1827023) (lf 14093889002893577404510) (lf 15302418532)) (node (lf 97318121808009) (lf 53332555767885) (lf 3244363) (lf 97318121808009)) (node (lf 132503030800529) (lf 13134568226422340206628) (lf 3506559) (lf 132503030800529)))) (node (node (node (lf 1204359) (lf 103366643761306) (lf 62129454227529) (lf 15033171975)) (node (lf 10403094675) (lf 98530627489893313900199942) (lf 111225898279995991999184976) (lf 109962706092076)) (node (lf 53328528777233) (lf 1744981) (lf 1157563658807279808) (lf 704591)) (node (lf 1417261) (lf 121510330736797) (lf 3490145) (lf 1417261))) (node (node (lf 188423) (lf 139100906021037) (lf 15906726059) (lf 1245251)) (node (lf 1237015) (lf 8560262142083443769480) (lf 1007699) (lf 13893058618)) (node (lf 1335331) (lf 48934106587159) (lf 3178785) (lf 125358553464916)) (node (lf 11879702699) (lf 1843297) (lf 3309935) (lf 11879702699))) (node (node (lf 7379454313395251101828) (lf 105565935485086) (lf 139104127639781) (lf 12886179868)) (node (lf 87421711769747) (lf 14832738501) (lf 14020102025499227553884) (lf 15033958496)) (node (lf 95119098552453) (lf 119311307448473) (lf 3522875) (lf 15301656676)) (node (lf 132503030849709) (lf 9445746397716005191840) (lf 3375485) (lf 132503030849709))) (node (node (lf 927837191354318982) (lf 55531042054213) (lf 62129856929895) (lf 1376323)) (node (lf 4228128799) (lf 62128917192781) (lf 14093884496544365527102) (lf 16107724912)) (node (lf 1044928033423917192) (lf 68725718556749) (lf 3391829) (lf 1044928033423917192)) (node (lf 499733) (lf 130307766132933) (lf 10469212167) (lf 499733)))) (node (node (node (lf 1597603) (lf 8389107771) (lf 15638241449) (lf 835591)) (node (lf 5704425491) (lf 44535120453701) (lf 132507192107217) (lf 11543429164)) (node (lf 106113677910169) (lf 12544200349672429731908) (lf 3252619) (lf 15301640271)) (node (lf 6936768500368374268044) (lf 9298154428528259072156) (lf 3424613) (lf 6936768500368374268044))) (node (node (lf 1237127) (lf 139101174472861) (lf 62129722712109) (lf 1695896)) (node (lf 119307280507017) (lf 1794253) (lf 2105561) (lf 125356808634426)) (node (lf 11476967587) (lf 12617996333166656897046) (lf 3522861) (lf 14228111444)) (node (lf 11745452199) (lf 106390194929471084095537232) (lf 3457393) (lf 11745452199))) (node (node (lf 112711552966797) (lf 1153027620231151776) (lf 132507057823949) (lf 13892812828)) (node (lf 120409073868947) (lf 14832738445) (lf 14020102025498287898684) (lf 16913006716)) (node (lf 1368103) (lf 15101272217) (lf 3227975) (lf 16107044966)) (node (lf 106114751766697) (lf 7181475939) (lf 3473789) (lf 106114751766697))) (node (node (lf 5436088337) (lf 117111747322053) (lf 69826572574767) (lf 1695912)) (node (lf 6375596055) (lf 62128917192721) (lf 70927023743073) (lf 13422420040)) (node (lf 32438747504683) (lf 139103322218715) (lf 3539285) (lf 32438747504683)) (node (lf 516119) (lf 127558718357668) (lf 11543830572) (lf 516119)))) (node (node (node (lf 11074084997) (lf 4094009373) (lf 15638012073) (lf 16912449543)) (node (lf 117108257235091) (lf 99135754527527676485877768) (lf 132506789224625) (lf 131952938975276)) (node (lf 123705863938201) (lf 12544200349672429617172) (lf 3482023) (lf 16107044943)) (node (lf 8707709974640019669132) (lf 69825498701915) (lf 3359079) (lf 8707709974640019669132))) (node (node (lf 1188959098322862084) (lf 1564735) (lf 62129722662957) (lf 15302066276)) (node (lf 720660063086346376) (lf 1925315) (lf 8523849851) (lf 12483280954)) (node (lf 6778298403) (lf 1777753) (lf 3424565) (lf 16107044950)) (node (lf 16040583343) (lf 123710025212065) (lf 3424627) (lf 16040583343))) (node (node (lf 385055) (lf 581699) (lf 132507057627309) (lf 125354795368476)) (node (lf 121506840682637) (lf 778319) (lf 140754468700348) (lf 1597526)) (node (lf 96218610196643) (lf 14832853147) (lf 3424585) (lf 16107159664)) (node (lf 132504104607917) (lf 1876069) (lf 3383707) (lf 132504104607917))) (node (node (lf 10805715081) (lf 117111478853765) (lf 131957436268750) (lf 15302197348)) (node (lf 12819112095) (lf 8265082710607389065360) (lf 17249050817) (lf 123158724870216)) (node (lf 102816082665643) (lf 139103053766813) (lf 3490135) (lf 102816082665643)) (node (lf 11584834534455803985946) (lf 13208364209916567371814) (lf 1572999) (lf 11584834534455803985946))))) (node (node (node (node (lf 1204357) (lf 104466222637226) (lf 62129454243941) (lf 14228185172)) (node (lf 14027202705) (lf 8412634141899923931268) (lf 62129856946225) (lf 102266124582956)) (node (lf 14966841503) (lf 5704933395) (lf 17248952513) (lf 13422805064)) (node (lf 129205167022243) (lf 123709890863261) (lf 3408225) (lf 129205167022243))) (node (node (lf 13221798021) (lf 106115557187741) (lf 7449960491) (lf 11543969836)) (node (lf 117108525670533) (lf 128107132035209) (lf 9445818464106941382832) (lf 13087752250)) (node (lf 123708011454609) (lf 120960776315028) (lf 3211535) (lf 1695870)) (node (lf 7449485359) (lf 69825364418591) (lf 3539303) (lf 7449485359))) (node (node (lf 110512261177481) (lf 8523341855) (lf 132507057873125) (lf 11275567132)) (node (lf 1269787) (lf 14027432133) (lf 8255266875) (lf 1695936)) (node (lf 95119098552483) (lf 15101272277) (lf 3473719) (lf 131956428636256)) (node (lf 1369121227842879504) (lf 141302345375905) (lf 3449251) (lf 1369121227842879504))) (node (node (lf 1302663) (lf 1613893) (lf 9298240007368015970476) (lf 11544100908)) (node (lf 8117414157133615939724) (lf 1958095) (lf 14093889002893577404478) (lf 835651)) (node (lf 128104984289417) (lf 68725987057749) (lf 3342667) (lf 128104984289417)) (node (lf 132504104607889) (lf 13134550210374361710628) (lf 3539327) (lf 132504104607889)))) (node (node (node (lf 1335431) (lf 1548349) (lf 16175145189) (lf 15033491552)) (node (lf 10403111059) (lf 98531217785703672605851654) (lf 111225898279995991999184944) (lf 11543371820)) (node (lf 1297054836638056464) (lf 48933972369429) (lf 3162371) (lf 1695830)) (node (lf 90673421238059478307602444) (lf 139103053717661) (lf 3514795) (lf 90673421238059478307602444))) (node (node (lf 319495) (lf 139100906021021) (lf 130857723322538) (lf 1597592)) (node (lf 5838659603) (lf 8560262142083443753096) (lf 811091) (lf 116560715481146)) (node (lf 2885984291) (lf 52232641470535) (lf 3178789) (lf 14227914836)) (node (lf 11879702695) (lf 53332690051153) (lf 3375473) (lf 11879702695))) (node (node (lf 42334217707533) (lf 105015844126878) (lf 130307900350637) (lf 13087506460)) (node (lf 102815008792731) (lf 15906480325) (lf 14020102025499227553852) (lf 15302393956)) (node (lf 125905692598437) (lf 14564368537) (lf 3350935) (lf 131956697071716)) (node (lf 106114751783081) (lf 9445746397715736690848) (lf 3391869) (lf 106114751783081))) (node (node (lf 2214731785) (lf 46734143692805) (lf 69826572574827) (lf 1597608)) (node (lf 6375612447) (lf 62128917192777) (lf 2105473) (lf 16912449603)) (node (lf 1044931881915957384) (lf 68725718556701) (lf 3424597) (lf 1044931881915957384)) (node (lf 303125) (lf 130307497435301) (lf 10470088732) (lf 303125)))) (node (node (node (lf 873787397950718084) (lf 33539064438813) (lf 128108474212521) (lf 1106022)) (node (lf 5704491029) (lf 99135754527527676485877828) (lf 141303419363537) (lf 123156845821996)) (node (lf 123708011454623) (lf 12544200349672429731860) (lf 3293443) (lf 15302516836)) (node (lf 8707709976289488486564) (lf 9298167940976408625308) (lf 3457381) (lf 8707709976289488486564))) (node (node (lf 1368199) (lf 139100905906333) (lf 68726792478821) (lf 14228324436)) (node (lf 88520954912905) (lf 1925325) (lf 1908953) (lf 12483084346)) (node (lf 11476983971) (lf 12617969311018801217558) (lf 3178801) (lf 15033172054)) (node (lf 12819226795) (lf 106390194929471084095537184) (lf 3482023) (lf 12819226795))) (node (node (lf 918820095555379332) (lf 1153027620231053472) (lf 132507057823917) (lf 116558702215196)) (node (lf 981871590655615122) (lf 15906480269) (lf 139104127525053) (lf 1572990)) (node (lf 6912532515) (lf 14564270233) (lf 3342663) (lf 16912449638)) (node (lf 97318390276241) (lf 6778806307) (lf 3506557) (lf 97318390276241))) (node (node (lf 5436219409) (lf 125907840344261) (lf 69826438324327) (lf 14228455508)) (node (lf 6375858207) (lf 101553901283135817486237712) (lf 70926889525345) (lf 13893173320)) (node (lf 32438613270563) (lf 123709890977949) (lf 3359063) (lf 32438613270563)) (node (lf 319511) (lf 57731273482311) (lf 12482723847) (lf 319511)))) (node (node (node (lf 13221568645) (lf 8389107757) (lf 1080992018976014504) (lf 1032199)) (node (lf 117108525670547) (lf 128107132035269) (lf 141303419117745) (lf 138550008840236)) (node (lf 106113677893777) (lf 121510599237829) (lf 3514795) (lf 16107823216)) (node (lf 8707709976289488437388) (lf 69825498701911) (lf 3408231) (lf 8707709976289488437388))) (node (node (lf 92919001325701) (lf 8523341883) (lf 68727060930605) (lf 1245286)) (node (lf 972865490711134356) (lf 1925339) (lf 8389615675) (lf 1572931)) (node (lf 3020201989) (lf 53332287348821) (lf 3473717) (lf 16912449622)) (node (lf 8781505959783715651750) (lf 141302345490641) (lf 3473779) (lf 8781505959783715651750))) (node (node (lf 9961593105864873607174) (lf 680003) (lf 139104127590605) (lf 10469818396)) (node (lf 121508719730837) (lf 909391) (lf 1153060608667254972) (lf 15033172035)) (node (lf 95668720124038) (lf 122060556427418) (lf 3457353) (lf 16912466044)) (node (lf 132503030833297) (lf 59930162520101) (lf 3408255) (lf 132503030833297))) (node (node (lf 11879456905) (lf 125907571875973) (lf 131957436039342) (lf 1376358)) (node (lf 10671579287) (lf 8855378520966094717072) (lf 141304224686305) (lf 125357748158536)) (node (lf 102815948431523) (lf 123709890928845) (lf 3539287) (lf 102815948431523)) (node (lf 11585104751533025091626) (lf 13208337187768711561254) (lf 1597575) (lf 11585104751533025091626))))) (node (node (node (node (lf 1335429) (lf 104466222637210) (lf 57731273498697) (lf 704519)) (node (lf 1204243) (lf 8412670172895966150788) (lf 62129856716849) (lf 12886310956)) (node (lf 1318945) (lf 6107619411) (lf 17248821441) (lf 14227767375)) (node (lf 1053937981860438178) (lf 139103322218653) (lf 3440993) (lf 1053937981860438178))) (node (node (lf 7231862348606289805445) (lf 139101174472891) (lf 109412288176133265261609002) (lf 12483493946)) (node (lf 702645114753925252) (lf 8560262142083443769540) (lf 9445818463007429755056) (lf 109963645616186)) (node (lf 8264866511433774596240) (lf 118761551593620) (lf 3244303) (lf 14227783764)) (node (lf 4228243495) (lf 105785658228184424664121374) (lf 3391851) (lf 4228243495))) (node (node (lf 110512261243017) (lf 106115691405487) (lf 139104396091627) (lf 94568469331996)) (node (lf 32437539397651) (lf 14832771277) (lf 8255135803) (lf 14228652116)) (node (lf 125905424130211) (lf 123709622493337) (lf 3359035) (lf 138553498501216)) (node (lf 97318524526761) (lf 9445746397716005191888) (lf 3187075) (lf 97318524526761))) (node (node (lf 1433759) (lf 46734412161093) (lf 9298226494919463764140) (lf 12483625018)) (node (lf 8117414157133615890572) (lf 1712209) (lf 14093889002893577273406) (lf 1597542)) (node (lf 792726454291169416) (lf 53332555767837) (lf 3178833) (lf 792726454291169416)) (node (lf 8855234388183685070992) (lf 13134568224772871192612) (lf 1245191) (lf 8855234388183685070992)))) (node (node (node (lf 1335443) (lf 4094124077) (lf 132506789388457) (lf 15301640199)) (node (lf 84672462880915) (lf 113263053914246) (lf 111225898279995991730552880) (lf 13892943916)) (node (lf 88521357631641) (lf 51132995624981) (lf 3195139) (lf 15033172047)) (node (lf 130303739125925) (lf 139103053652125) (lf 3375461) (lf 130303739125925))) (node (node (lf 581639) (lf 106115557073053) (lf 1941613) (lf 13423018056)) (node (lf 87421443301523) (lf 12175328519692063703106) (lf 203417839222866) (lf 12482953274)) (node (lf 2886000675) (lf 52232641470487) (lf 3309863) (lf 131955623329876)) (node (lf 12819243183) (lf 53332690018385) (lf 3408241) (lf 12819243183))) (node (node (lf 95118293082253) (lf 869299194305052832) (lf 139104127639725) (lf 109961632350236)) (node (lf 102814874558611) (lf 13758931085) (lf 14020102025499227422780) (lf 1572966)) (node (lf 125905424130181) (lf 15101272265) (lf 3547567) (lf 138553766936676)) (node (lf 132503030849705) (lf 9445746396616225063072) (lf 3416479) (lf 132503030849705))) (node (node (lf 5435957257) (lf 55530236715013) (lf 69826572574823) (lf 13423149128)) (node (lf 6375596059) (lf 53331750363153) (lf 70927023841393) (lf 1032259)) (node (lf 1044931881915941000) (lf 68725718491165) (lf 3473749) (lf 1044931881915941000)) (node (lf 169328817504276) (lf 129757943210180) (lf 1376263) (lf 169328817504276)))) (node (node (node (lf 1089541) (lf 68723570860077) (lf 16175145161) (lf 16107044871)) (node (lf 5704425477) (lf 99135754491495030974873608) (lf 132507057856721) (lf 125355869110316)) (node (lf 88521223381137) (lf 12544182333624451366932) (lf 3326211) (lf 835663)) (node (lf 8707655931444491223180) (lf 1826911) (lf 3506533) (lf 8707655931444491223180))) (node (node (lf 1630343) (lf 1135011022429847708) (lf 68727060930661) (lf 1245270)) (node (lf 119307280490633) (lf 1925327) (lf 17248887001) (lf 131953878499386)) (node (lf 93469629776035) (lf 12617996333166656798742) (lf 3211569) (lf 15301640278)) (node (lf 12819226791) (lf 106390194929471083827036192) (lf 3359091) (lf 12819226791))) (node (node (lf 918828891648401540) (lf 1153027620096835744) (lf 139104396091597) (lf 10469687324)) (node (lf 981886983952621714) (lf 663631) (lf 140754468831452) (lf 13423370312)) (node (lf 6912598055) (lf 1794139) (lf 3375433) (lf 1032294)) (node (lf 132503030833321) (lf 7181492323) (lf 3539325) (lf 132503030833321))) (node (node (lf 9731940489) (lf 112713432342661) (lf 69826438291503) (lf 1376342)) (node (lf 10805829787) (lf 123709085524113) (lf 17249050865) (lf 116561655005256)) (node (lf 58827831877675) (lf 139103053766869) (lf 3408215) (lf 58827831877675)) (node (lf 170428463366166) (lf 61029808365639) (lf 12483354682) (lf 170428463366166)))) (node (node (node (lf 10000375941) (lf 8389107741) (lf 1925227) (lf 1106046)) (node (lf 86321931657349) (lf 119310502109321) (lf 9445818464107210014928) (lf 11543756844)) (node (lf 123708011454621) (lf 121510330671253) (lf 3547567) (lf 16912449615)) (node (lf 1433647) (lf 53332690001951) (lf 3424615) (lf 1433647))) (node (node (lf 110511187370117) (lf 69823216705583) (lf 68726792429645) (lf 16107372656)) (node (lf 972861642219094152) (lf 1053962173398220994) (lf 8523833451) (lf 1597632)) (node (lf 6778363941) (lf 48934106603593) (lf 3506485) (lf 1032278)) (node (lf 1450033) (lf 123709890961617) (lf 3506547) (lf 1450033))) (node (node (lf 1187975) (lf 811075) (lf 139104127590573) (lf 131951865233436)) (node (lf 6936696433977169445004) (lf 1712335) (lf 139104060407996) (lf 15033983072)) (node (lf 97318121824421) (lf 1810525) (lf 3490121) (lf 97318121824421)) (node (lf 106114751733905) (lf 59930162274341) (lf 3441023) (lf 106114751733905))) (node (node (lf 14026940553) (lf 125908377247941) (lf 131407344681134) (lf 16107503728)) (node (lf 12819095707) (lf 8855446076609906966672) (lf 141304224686273) (lf 13422608456)) (node (lf 129204227498147) (lf 139103322218709) (lf 3211615) (lf 129204227498147)) (node (lf 11585104751533025091610) (lf 13208364209916567142438) (lf 13422878792) (lf 11585104751533025091610))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x148e2e385228a67153c299458d8b8a169a2adc5c50ab514a62e785288a4f173c293457b8b1a15ea2afc58d0abd16ce2da85b28b4316d42d0455d8b6a1572257c5bd095d16e62df84ae8b53170425745a78b7612ba294c5b9095d109e2d484268a4f169c213405d8a520172291c52300b91456293805c8003145400045178a2e00020aac26702a90a4e1a082928fa31f443eb47c380661f0a3bec061104903de12f884880d301a407b42878fa20a1a23ec4f3102d0b561c782d48697098c3f5427b869609ea094c083025111e620787f082b300b40ac42f585ae0bd21d3c2dd08f100ee16d83a6805300a401d428d805e0a32145c02f05150a0e1308282809700c402540498062012217ec2df05f90bee16f82fa85ff0b7c17f40b1806602c20d9c1b30ef9057601a815c850b0984142447b85ca11ea1d4c2e508f90b8e17183a8851f098c147447f85ca11fa447c46f07a20fea287c50f00011f2602088048bb707fc2a5c54f0a95151e2ed8546810302043e447818ba213420eec5db0f01072e0ee81cb00d522360be820482ff05fc09b48419082133a251c2c705a2128a445c21f04261922444c0d5040d221e0e982568a570e941d1879c85270ecc1498330821b017408685230b8e14aa442c06300c20932441c2e305be0f32440c23d0eb521fe25d84ce90fb08f4358487b8d621aec1ce86ae90f3013c06f48778976139a43ac30106290e4608c8123072121ce080806a8f87094c12b81010f8521c613282a690df04fc33d486d897a07f2435c0950c4121a60ef87c28ed70ad43b5486785ca0b7c252486586020cd21cac441087a1d321c8c39505660e42431c14f07e121860a2817d0325217e10981ee90bb0c1c1cc833090b712ec27884e68f7b013c08b80e68a1b171c2868000855b0d5420d8047055915e63de857890b3074c12848578eea172a3c3c7870629215620c84f7097115961b484ce855f15941574853871a0c92428c847101a133a427c2130fb921362ca83e290970d5420d804705510556204826d10920ff41fc815508d61db2424c3d707b21db2423c365062921161a784b8908712ac18a47b184d61ec2420c80d062920ee20c841310761d6a41fc4cd107b1e54248483b886e1d42101c0cd040520e620983f2906f0a241fe483583b207240354535838a14d402e47db87c216563ed8594906710dc26645258a4a0172418c289105f0f441fc47738ee607ba416c23b04a920ae1a683248ac7158c15747b187a20f822dbc3d106020c5c3d885690bb616da1f4c26b08160fa206bc08d01ad20a604a8367068620a23ddc26b0f7520a6135831a8a7708c427d84dc8a3706fc12742d58466046426e82d501cd035e07e80d68a3314ec29e85190a3617442ca84d109520f8a413c40307c20fa41e8813f0d31209603181d9049a09522bac5db0ae9208e09081df04a92086209814f02d5207e0a7828107e520762848123079d073e0e7806a9037028c193427b807e09ec154481983ca0744035481788de0e74274481589761332409c301066501be14c806f0529204626181fc8237046408d86ca901f06e40d8816c901b17442b6c5c50ad904a607c8128900b074c40247d982461f62405c1cd049e06dc0b6480988de122a2b0c561055d201e36684510da120160a28166900705f41054801830608123e6c2470f991ffe1ce84e681ef03dc3f6c207041603ec3f641c7838e01aa3fec41b0f651fee1c384da8ff308cc26d47f789ce1fd62ec85ca826305b4098816e8f4313d41b283b88b371e842cd47f3867a18da3f8c1d7029a05ba3f7c78703dd1fb60da806a8fd700dc14747e98462136a3f3c1d702dd1f9616682cb09ad1f8e1a987ae8fc31f1c15482ab04ea0bfa3efc4bb088213323eec4bd099d1f5e3eb828682530f1409447db8b6a174a3ecc50104ad1f5e15582a904e60bfa3eac12306a603023e9c0150fa3098413182a88f9f1dcc1f240558326065416a80548f9b092403547cb8b2a16d42b747c9835e03ec03547c785be0b8415547c586aa1eb23e1c1cd00d51f062d785918b9e16423dfc45909b10a1e15582a9058a0a1a3dec5190b0d1eee18083168f2f087c1b684d08ad71e5c2b547b98f72074c0eb86d08f731a1c0f0869a8f6f117c26c47b584f20fca3d9c35509711b6636c80148f630c0425747af89f212e23d6c4fb09711a9613c83ee8b2717142c945f78d4a17dc00a47ab8d9a048c3a047a98a020f3a3d3c1e102d91e960f084a48f47138c2ec85828f43176c2d6479f847a139a238c47108d61e7602e82af0a4a17242b0479b87020c923ccc34506fe0c922c5c58d0b1517362e687978b9e16123cac7790b5d1e4e2ec85ac8b3f17142cf4791829a1e3e20983f08bb3176c2ec478d8b3e17142ef478b8bbe15062e285788a3f147c2a04789895e133c2db85db0b951e1e28e853e8f0b026c192478386da133a3c0c5b7095d1dfe0f0811304a91df609a815c8ef7099418b457188aa0fc228ec51d0ae11de62e785cc8eef163c3bac5db0b35150e2ed85428a27000402e850f0b921492288c0010a2614423b9c53d0ee316d42ca476f8b9e15aa3b6c001055e14442e185628ed70af41c947698a3214ea3b3c4bd09991d9617c81e3094914d629185c70a691d8e35386b30d5a09ac18942bb857600523b0c15708e20fea3afc2790641) (q (ReplayFast.packedGroup 6 0xf1c35c833b069a21ec35683650765239e1e386b906a60d3435786b111ce1ab2443c20d043a222c35086850232221a47dc76f062523e6132835f064123de11d8107049d23d626587950f3123ce28286a091e309b4477c26701ed23b6281840d0971235e23788d68f3b1dd41ff45798af20eca1cfc39f07321e72475c3db07a2228c1fe88e98b4215ba473c365114520f641e84d291cb10f426948e389de2052470c403078e1ae420986b510ae1aca428c30106ca214246fc01d004a05aa46ec3c70d7210dc201841b0d6a1a9c1e882ed0512166a46dc413029a05a246cc2ed08121e6246bc62d0f1a0ffa42bc4371062215c40a48d588120a2414d48d38d5e0c0435883650d7621ec25d84cf0b9617442ea85750ada23462c582930625173626585cd076515e62bc8330919f0d7c1b4832501421922417c40508de20ba447c405111d20c62378830919b10dc35948cb8c5a12a41fc48c985120ffa2b5c56b076922c645883ee918f03040618089016123162b58312917f12fc45f48c386020cc221cc29507f21dd42ab4431886210e2460c0ab01811586237862d09d212fc2b048bf89821e7245ec4ad07f122ee0518327003a02fa45cc4c109c514c61798530916f09e442543c7878e1a8245ac4ad07cd06c620683ef058a129c24f81b108fd22ce206845107de0fc43f288b1804a0a0a457c37709b522b61af84da8b3711bc3cc859b07f1229e23787a290130fe42d1859f0af6177c1988443895622421e3c6b5078e21ec35d86af08861ac433384030826106420d86b30d6e1a9c1e8846f05120d041fc85a30b3e15ec2ef833703e611f23ccc4f3101117de08e81df04ad110e35a84430d4e13ec1e386b10f5a1abc43d82890bee08cc32488a7012a1e62453c33b0c4e0d34356876386ce1a8a2fbc33b09b613641af88a70ec61ab404a83010c920cc41bd85770bee1dbc45148a786be0cec35187998d5a1d8e1a686268d470c0418a833108ef1dbc2bb44438f8a189a1e3c6a1114e1acc22187ad069e1a9c1e384070d69110e20183c70836199a1e3c6b50d76229c35987990d5a13e435783010d4217d435186a90d4e0cfc1e3826b085e136426b823106be1a143b1844308ed229e45384130ccd229e35088a70f591e66350862706fe0d1427c8123079e1eb426b83210f320b241f5829d11310f1e20383d106020cfc1e3826b06be22ae1f088a98f960c4a1e3c33f05120c041e8826b07c2163c2cb85750abe0cc414a839705ce0f1c453c3530c4d11de2b787710aba15a43ba857507a20a241f0833107f201bc21084770a55229620c86b691470c0418586a7067e1d8a36fc6df11211aae25984d68bef1aac225845d0bed22863ba83fc83c7084c35041cf83c6073a44fc6d907c122761c0889b81420c922a2c5a10a8922660118284912f0c1c184876c8f27138c3c9848a912b20543ca848c91271dc42e984cc91230e742714849899a1e54245484587c212b41894825882221123d1c7a30765124634a822f0cb111c6248848d05e60bac23848178ab617420c4c1b503111e0e182831681d303a407983b48ac70c142944219897a08643c143a58ac6154c3ce83a505151fc611e84e4898f11ac1fc42c38956131426382c3055d009e02880268a1b1c24286445988b2118c3f5c71d0026002400880148fc3091412185248faf0b5c16e848e876f0b5c16d83b686c70bac1b183b285870c54161831681db03ac07684e68fa30b7416d84e28dc7097412f81dc88e7130c1d086e2847f130c11f847309c91bc633986f08f1717842d083f8887310e42b146f18012004c00885808dd711bc34446e788de138a371c24109cd1b7e3c9848c8a1b002428645ab8d8a16aa2f9c0090be51b7622884d68db7117c26f46d98f82123236bc4c30ffd1afe261862c8d1f025c3b6468989c619b63c583308c9b08cc310462d88de1392308c3d107f917de00485f68c1b13ec26d456187360e843ce44578d1e1a6c22b85608c0b083426d456180121582300c305062917f627d86d48b57004c00880090b810e9e21d83e880bb01742d583a68a630bac3ce4425884a05e6000853102f1158600880130ac117de00980110bed17ce00980110b751436009850c8bdb13ec27c86ca8b9f0fcc1f882cd050503f603081e6811b03f404680b08a5b08a402781928a271b74387860b0a2514460e9824e8573033c10342038572081a0e4c223039207643e6820300d50d6e1ad820a8573034c15c450d8022171a0a1c50d0a2214b42b1843f02851726362818100121b140be818100221702034c7e10fa10196032806886970b841a540158c3200522e2c60d0b89170e2f485c28b8317ec2e045c78c0a1b622dfc6090b7d16f630a85bc8b7717b42dd45b58c2216d22d3c61f0b4d16062f885808ac317cc2b0454d8bfe153215fc601057d098e01b8262836700d40d9428f85c20a3a146c2d905190a2e16c828a851b096c146428b84b60a2a15fc5fd057d004e00982be8013002415f401180220afa00ac6eb0029171636f80148b8718b400a45c18d7e00522dfc6db002916f637380148b77193400a45b58dc600522d3c6f10029160633680148ac31a2400a454d8dae005215cc2b90029098e131801484c3098400a45178a9a145a02ec58100b900062c080008aa7170c2a9454f8b921582287c5c90a1d) (ReplayFast.packedGroup 6 0x132c1d984831121246e20d834f0afd1b5e11e86d6912b10dc44a4595886e16541f34919844a044412748e5827215bc2b687710ba20f9c3a8814d0d3e08744724917922e141427d8758922f1b4427b86d2922b242c36a49138a06141c368490d8ea623ae28286ce91c31b24282873a8a4b106c29247e18d8e13ec398478d8b82141400a44438bda1d1a0c3c1b5030d0c46018803502d90a7e321841b0886243c32084bb062218d41a4863d0c6e0a7c2ee878d11ce18e23c6c4ed112211bc475429f862218d431e8349083617a4147829f0886243c32081390b2218a4282863f07ce18ec292c2790d4a0a9c15482c900fe23821f3c43712210c4622188eb0836110c14f890f0c82243425d84ed0c52141c31c8365062218940a6863b086e132c2e585d90f190c4614f8443121e190431485070c720d9425d84ed0c56179c3188139087a07040e184cb0b96175c2ec851f043a07bc04a8097012618841f3850f0256149411d823d00ba089415c85c3029e18ec1ea83108a4b18b431e43e78fc214941d084e68623132c2e8859307ce0c443c4491187a210141f1478d8c7a1e340f8862c921f13ec314490d86760d3c31c863706ca1214475c90f0c7d110e20d84b906760d2431a834f0c7218dc2218641060218cc2f4829f027206fc47584f30c5218fc02282a304661884244809506ce1e1a151c25104ae221407d806b036e06ec0b682a3094923ae20d84b906760d2431a834f0c7218dc22186410c6617a414f81bf11d6130c02e8629008b089c12887cd048e0114480c16d11e704c40ae48eb873a04e424385390b0618a424484db04ae21ae1af810707691226106823310d607ba243c39d090d110e1ce81bf06ca12ec27884850c7e110c243c5750bb2204c0f987fe8887160c2e583b309960b9c21784a683d7211c0f584ce853f06fc20d816902de054c475890d0c7e240425c829f069e18e431b864309e618f41f9846f0c7623cc221859f03e6177c23e448589ea12ec1ce84891122121c24285cc891317742f187790b16132c24483b2920312cc486863f11d606fc20d816902a618a427684fb0a0e190431c86370c8612ec20d863d0f1a11bc44885dd0f6a0fcc3b7863504ca2402482c43709762412486c41b037e05bc0b4890d121f1414314490d883612e41518902921714143ad49098d9614143a249078d8e1414397490591fa132a481c4a7094a06e4214847e92030c041b2831291fb11bc2e5877511e5110e1ce846f11e6168c2cf857b0bbe110c19948eb837e106c0b48153067623ac3da878d897213b431486430c6e18f431d857f0a0a1eb431c863f0c8211bc25d88910f1a23ce1e8840507f523ae20d833b0fe6239e2bf86288fe718d43f9863891c315fc28282fe91bb106c469c04702dd233e022816e919b174c2d985cb0bb210142378799075e138a462c04b0181229e05e8019018122963a4874709de1d12451c16900fa05aa44fc0950c69194e10f86d28acb12ec2b245f38ca617ca443c4ad04d622a41f4487b918a0eca404c28906820e7440484a9095a1a223d2c4ff0f49032e04c808f0176032c08b806a90b706d40db8136909b08540ff480b85da0eca3efc84d0fbd1f6611881d30fb103e606180f9017d1bae0d183b9076a01d407a85148d6706940d083fa82230474088806a8d5f032c354c0e301be0b4c02b46a78232095a333c01b009117d6283811f04ad16562ca88148aff141c25c403b8afe00ea2cdc2c5050911560ed845507de0fc42538151058a0a0a2a2c54507f90f1e2ee859107c103a621b889e80bb199c35d80e90bea017435386270ffa13b41e386b90976132c2e585d90d42017435386270ffa141435b83c70d7212ec2cd86b109da1ad423788910d5d03a62fa805d0d4e189c3fe84ed008e106c1aa83c70d721aec25d80e9099e083410e888b0d421a1408c85110182202c080824c81d3189c02e86a706aa172c2ec80e90d4117d62cd86b100ba1a9c3138355078e1ae41b288cf0d59166e02e86a70c4e106c1aa859a80bb189c02e866685df1764316405d80ba1ac41a9859b05de1a822cdc4b90a0e1a8202ec6b50b36104c1d583c70d721abc1a0805d0d5a0d3444384b90d6e13b417688cf0d7621ec25d88a680bb1abc14483410b360eac1e386b90602017435b84f50d5e1aec43d84bb0dd50176209805d10b5166e14883c70d721acc20385f50b3610dc35b86af06820a2444386ad06ca228c475856903ea15d4432459b8d660f1c35c859b0d6e1abc35486ad110f0d3442dc8f309711aa6359840705220d943d887cb1145166e35782ed080e0f44144859b0d7517d620c86b70d5e237435d40e98d7603a41e386b9097617d427189070972106420988cd0d6d17d648284b90a0a240a210c153027205a2177c6bb0832104c35b86b305de141c35888dd0d5d0bbe20c86b70d76017407483c70d72221c47086ae81d30f1c35c84ed09de229425c405d8d760a441e386b906760d4c1a686af0d621ab4278836511a60c0402e88e70626104c132821d0d0a05341f9405d8d5e0d343568301078e1ae41a986b106ca1aec2788901067612ec2fa86a90ad215b42ba85d90ba2161c409833110b6138c26588fd01d20a24121848308420bbc02e49078a0e21ea482c41912071ad423786b692030d4c43d48ff8232028405e48fd8d62))) (q (q (ReplayFast.packedGroup 6 0x24541efc41909710ca605a873304ca09ac3a8814f107102d605a86830c860a6e1a68005014600f445d80f9016102d605a8682852f10443da41b98302082a05ac0b5052e06e41488643069a028416541b9816a155c05a870506921e6c0dc80b506921e6c30f828f0e4a120414d8642852f166c14b8705069209e419342978b360a5c05a83df029a1a7c194875d043a104c48187570e7e0a24321834d064e0c943cd84b904ca17f2194c38d06520c941f686aa87bf166c14b80b507ea1a7c402875d071a0f7c192480588260fcc13283f1085e1d5c39f8289043a190c1a683250f3612e42fec35f0e9213b42698341102e24721fac41307e20a5c22f83f50eb9166e05a85578142190a14bc29707bf0d34321429788260a5a05ac683016a1d6c20c8643069a0a5e48a84b88253011c06182ab025202fa05ac643090202d434186630bfa166c3a4861f051e1cfc3ab8725069a0c9c192826506be0a6c38282cb05120d04209891d0ab21de414b875d1206155a14dc41b008e030c034808305550a5e20987ad0da902d634186630bfa166c3a4873f0eae024405a81b90daa190c1a6809b0b4e0a6c3d6875d052e07ba14dc4030836104c382875105120d0417681ef0a7214fc29e87750abe1dc4308829b1126054c01c88050d3d0a5e3b485d10a7a1dc43ab836907ce155c3a8883b120506e60dc86d4816b1a0c2cd86d5016a06e63ad891503c206e205ac643069a1b5409c86830cc617f42cd87490e7e1d5c05a869f027e1d4420983f107e61ed43d6842f04ca1c143ae828906820da448e88170aad02d6321809b0b4e0d3436a81390d06198c2fe859b0e921cfc3ab81d311ba1c141a082ed081202d414b8751082607ac3d6875c852f1d5c204859b0e920bb439f834105121a0c0e981390cc617f41e883fd0b3a168c3bc855f0536247401c826507be05bc19084b106be155c3ae8377071208c414b886d889e13622abc4f509a502d63ab873f03a62374382828902a607c40b38169026e00e405a84b102e205f414d82570d76155c118854710da1d720dcc41909720d241a681b8923b0bb420482948bfb083410f821b0eba1a7c2fe84db09b2113c1bb8389052d140e20c85030971166e48e859b0daa246c341459b923e003c1a282cb014e003c1a286830daa141c2bf81230832166c1b8837d124a0bf41e682e3020604143ea816504a924960308041124702c4060459b8642166c1e7492184de05041f2491f868a169c48e8683123e0b2c04d8642923f246c36a491d8d060d14209857f0da90fd60f586d4852f1c9400980110b4d07ae209814d07e60fc416689030e7e1d5c0e988db02de054c0d9801d052e07ac3a4857f12360d1414142978c3e1c941068213043e064c02e8663009e1f3410241eb882605bc01c8265052e1c14176840903d50a5e46e864283d713d4144834107ea0a5c25481ea920710bc21e83f1029a1a7a101c2c505f9061e1e8840707c5034e069800f000a0af410181870415239e2048289117b15d43ba88bd0669233e0ef88ce91ab112c26c477b895a1dec1f948a384460172450c43b11261f043cc4893827e10ec488485984622162422c25104a607340884837881211bc27988088feb1fd435f4611880e18423b2c57506611b7e20383d1106d199e0fa83fc8ab7156c314464d84d209bc3b645e984d60f922adc419008a14140f084b9003606e60dc84a1094a0b2417d849380c617a20dcc493094e193403181b90ab5193623f82b505f617a603f8900892710a4249847f1206018c2adc80f0cce05a21e1c4bb09e2138a024c4a1094a0b2404182fa803707841e1816902da006c02480630eca0be423f8429094d0f0e0f0890307860be412a81b702ba001c0248130884f0cd42bd85b882ef11ac0bb84268a8b15140fb4525887604fc3b98910877313442e8856d0b2621121cfc21d027e07ba036c28905da20f426985cb0ba217543ba855b0b160fe4359829b07720ecc235806d073d0b2e193832505960a12244c169114607a21fac409107e13340df85d102de156c01c88d4854710dc44983e6853f052c0b741eb9142155a022c41b008a18e41a788e6808b18a40f5863f07ea18ec32182a3053e18dc02284fb0c8212ec21b863d00cb101423786de808b18dc20d84b9069218f431a83d108de0c0402285290bba2242022c6330bd212ec26180450c8201740ef81cd044e1f34032806a83d7190c151841b0c52078428284b9069218d431b804503d50fd629286370c860a8c31985e9053e106c31481e103a6077c0e6863f0c4a01ac326864109f61eb419d83490c7a18d41fa84c300ba089c3e6806580ca094a1fac30108de0e7424388910d1214e42d685dd0a520fd4246842f07e2136409c84888c9b190c31b839d054612ec21e821d102a172c2ec84e308de18f2292c6370c860a8c2f4841b051e18a402281eb0c6a0d2429284b883d70e74180833d090e14e42b485830b9607ac32084fb123a0d7c1b3864d09b5247618a83b503da041c2448256808b18cc2f4841b0976130c320805d09f601120f5c4bb06ca07aa151c643083613b425c8637069218d4180833b0c6617a4279839d09e218fc314864103c218f4022805d0546130c11e82330c4202541b383150d4615a42ec81dd07ee13aa3d7c34f0f5d120e19e8365073a12ec2e885870bbe) (ReplayFast.packedGroup 6 0x1c9415387110a0e052431942a7826613d438c867305c20b7c25d846f0e1a20dc44886f50bba106c2c882ad0e120d24153826504f21c5421b83d1080a0f82156c4bb02661c6423784f50e1a22442ee876f106e1bd433982df06020cf41b283130c66099415642e585da10241b284bb09ea23d215bc28906610ac621e84cc849720dc37a41d784d610dc189880d099505261a9814882671c7417282df02661b14282849f083219ca0eac39d0ffe23dc1da41498246220a099c71d0ce605240eb84190266219a0c2c20d04ad0526339871d056e0ac40c284670266052436241858e3a0b7c17286c508321e920a4c40f03c2219a099c5050d8903460a4822d03aa1204006806d030a014c17786cb0d9e1a1c36480d1047611f42ee859111261b340a3819b10b61174225824b026616aa177c4fb038d0616036822d03aa1b1438c87110e1a20dc37a841b0f8a18ca099c10506f60bd2068c053045a081c10280d1026604d40c28183002615e4258848883ab13e43fd41498292089436941cb8876072a0a4c72100a612040a4874f028e104c1f883f3059a11940c285310416216c066824b0e4200340a4874f028e104c1f8805309020fcc16684650a62216c0c2820b019a01ac3aa88cf10d201b438185f50e7a20dc3a341498e42014c34e8755001a224c1e8843b080a163c2c987750bb216c436981c700da13b423781cb0ec205220e5c893080a1b620e3c2250bee1f34422419b828e1e3a0a4c2250e42014c34e800d037e070c2fa87470292200448c41498dda1c7c30d823b0eba1e64175852a81cb0fa420585930b620bb424540818ac22442029c1cb03aa08a4006856702fa014c0a48081039221840cc8193085e116c09c859b0d0619ec33e867f09760f4423784ef1222163c3ba85d907f607c42724081839608a4006817d00a615f417780810cd205140e3819b019a0392177c8610cd1072e114800d0ace05f40298013111a082c06682ef033210b40e581af07510bbe114805302fa00342b3820b019a071c446823b03aa0524224867b0cd207240c986830cfa04e425d84ef07ce0bbc2c744498ace004c224822900a605f410580cd038e19fa2bfc5950eb6132427a88a483ab08a42b3817d00a607542fe8681038e033410540e585a203920eac22902fa00340298199039208140d7857f0415014e11480531119071e006886103aa071a0c8c199032610bc09c83e2829305240c8819a8b5312ec3ff4191889a16a2029c17d001a159c1148053009e004c3e6820b01fe092c42d81bb032210b2308c6cb0da21b0436a88370d9d17f6231844f002516a623080128b3719ec33f84050cf9165627888a48aff03fc125457d845222322bcc4d905a2136a2b3c22901a2200a104c2470411158623786d88943129416484a08ab3139c0d484e28aaf0d4c25c4555888209ac1dc453188560812291c03104ae094c0d7807d10e5114e1b68301067e21021d2c3530a050bd6068835c8583096c1d241b188a606c2149c4ef1209034e00580d2851b0d9427884bb099e172c2ec8891067a15d4180839d066217442b683130baa162c14987ff0352204c07882dd00560ed41d980730a2a154c14682c10a46159c23782f48037142400d452b89e61582238c7d708e1055612c8154874b0b6c1d2451789e623321dbc3b70dd5131e12c864c80cb13cc0324487867a121a25ac2d70a61116616d852a80d31f1c034445789de22521fac33d10a1097612e8896865313bc2ca42c3880a20c2157c4070f6109b60b1845683f70d1c44e41eb922624220b1c44f08b1057e18183050a2e1554157828b098d032e27b87be816f0f341ac82e2816b022406040b384d6136426d842f06be22a43d840af91d20c5a043c107017900e619f828906020f44203826b07ca163c2cb85750abe147419a8299062e02ac01c8091017d01b6321806d067612d42598355065204e43ab873f0e0a0a241a98749016a1ccc180861f0e4a1c8c30e86ef03d61b543418751029e051c0a685a70d3e021c0af80af008202dc0b180b90166023c12b8255018a083411d87cd0d76032c04a80970cc608cc3ae8365097a07fc2a585730afa16a4189885d11dd032e0f785390a7e151c28e81ff03f60c5c161817504da145a057c0b50e661cfc180861f0e4a05b40e681df00d6044c05780cb0176198c048821b07e9057e09c815f02ba06dc12a825102320834331809507eb0d9c1ccc78703dd0ca638280b50e661cfc3ab868303d61d44147c3f307e20b34141800704ef00f441081ad82de06b40ae41eb86020f4420381ea80db190c036868284cf07742c7406d8e7e02d439983010c3e0a3c3ab86d507da09dc1948705067e102403684130ea20f440f5c26b0aad01b63ab84090e7e02d4399833f05120c04391861d0dde12e42bf87ad07ea13b43a4875d04ca09ac136826705da0d943a8857907e6240c0f5839911ca1a7c423821d012603dc036432989020c04392841b10961ff402387c5123601a413284ed0eba1d244678365067a2394189427787da120436a861f051e00f419487050836212c48d82ab04ee009446782fe86530fb436a80b50e661cfc180875705120cfc194840907ea104c3a883d10aaf155c2b4858f062e07b41f24557851215d43ba833503ea18421fac57f0f5a1d243ae891d06ca23ec2ac43ed8eb6)) (q (ReplayFast.packedGroup 6 0xc82274c4e309d2068c45f480b89f61a1a0d6c01d0359098619382610649201e21b872a8fdb11043f3c13f030d09b60db815c82c7058c13684470d351276345846309391f7e13f84470e891f46254847788ee0ada0e7c1cf0832129a3e3c7d109761c7a3e0c17510211efe45883f08f77014c2de45c38016000c2e143c7880a0f1a2fec4f90bf91ebe33c83450bf91e3e09f878e8f4b0f5c1fc478f88821f7a3c6c4150f691e1e237840907f1137627c837f09ba0f9a36cc35300491b1604e80a50b850ff61c58379007d00be017802d07f910ce21f83e087cb05f406a415f8602057a0a7c40707c904a60a7812882ef10cc0bb46bb867a1e3a355c33d0f0d0fee0a683fa85330d0414c46678812215a040c405010102be19f80ae829310240a442c1805e0b0208bc33d022d131611487a482ef13140bb4653880a228205dc003017515962788564890713bc241403f845200fa2d4c4f10b5118461bf86ba8aff13242bf45578a0e155a2b8c04102cd0f1e31683d1078d13de27c87fd0dfd137620d87ae89530cfc3dd449d8d1615f425441b18706118c26e4159856a06c2097c12f02b1097e12c825f07c1126625284a7088e11fa0d6c1ad11bd125602080c284b7096c12f83f8856f0c0419f82b688af11bc202845688f30af4444422d84d608b4265445f8cca032c33f442d804a18a21fdc4190ae1069e0d383fa884f118c2d54025804a01b2094c007025109ee23787750bb2232a13bc289080e0f4429484270b3a199a012c0250d9504a62098276804b0094334834d0696117c3fe8047083602cc42582ab04f612041398495093a1264098816d0f1a06cc04d842d064a1aac094445f804a117c364839d0d9e0d3436984f10d820d0414486110b5208ec11e81f30d420cdc2bb85750ef2160c27b84f1064a11e41af808d10fe08341034611873a1b4c27885dd0bc61de42bd858b066e02ac23c84f781421f1a23cc32510d602f222fc0250cd21b241a68855069602cc30843f78db21772141c7ed0cad02ce1a680470836212c15582730f7d00963638025067a1b22012c66901660fdc3698365097613c4364828d0ca6116c14187fd008e106c28584790fce0d2c01242838d920c041ce85f90d861b0414c889105061f02116c22d0ba10fde3698365097613c42fc86c306760d5436486c1073a0c04146845f05320f0c2ac8653048a1b14141c5830aea07741fb8786845b164c2b688b5062502ce363881b016619a419d83550d920e74360822d1016192a116c22d0d42130c30883010d82120420c84f70d9e0a243c385770a520f44366880710c61b7414183ee8167206c19d80b2903719a442a86c906961844023841b10960aac16287bf85fe018c04288f305e902ce1aa86c90d820c0430884f70f7e1b3c366840701651e0e049878290330b7416d84e881f311bc0e540bf81f202c405f473f873a0d0439f40d5840a0354105481788221a921fbc3f70d9d203609c89108c03024c30040d581fe03520dcc2e710e100fe06781b90021009614380250551009e01f80268d770ddc35d480b822e0a2436747bf88a213dc26c46c5876a1efc1d9454d813e1b12254c44f002200242a6445f873a0d9414c85a8875315bc25483a884fb117c38441518d2e09ac345402784fa054401347e788321f9a401c81310051f1e3e3864a900b011c13c84150551200e19b82890ded200641b854c8ff7028442947ed8cba197c41b864e8faf20dc39347cd8d261a2c41b869a8c670ddc31947b1819a1ec23e3c4490ac902be180826b015e0b0a3b1c41308321d041618744895f0b0c2d084ae822f02543b1410f813e02642e240bb807a027c08b80bb021e01aa08bc041022e02ea1f2c3d104d622a41f247c3869a1c9a3e0c559076a0ecc07687bf80e604323d8c10f01bd1bae01886ea8f4b002c067887900d51e6e27284e909760e7439e478f86ce025443a4787873a230a015c02b005e219430345c780a2171a037c0a100dd1cfe279880a85330c042ee85e30ede15ec468406f8132027c2e34029853201bc014472585ce2122390c69d045e1982386c2310f6d004e00480130e191c76173829485030a0440d4719887a20f238ac121022601aa388c0c3064e00741654283871e0a0a013c09f004d1c3600885c284c30de413047098456136237ac6f5067a0d0c37c46f58e4e0d0437b46eb808601aa36cc77910fd1b1604c85c08d770e2413f46ab86f200422dfc2110cc10afe0048011002616fa13fc0110012004c2e24261850209fc15f801100260982339c011002600242de464d8daa141c3a44633871216aa2fec37f07cd17ce33784070cf9166e4378664838f0fac26b41338266071a029c13300a5148e09985228b2b04cc434457d826617f22b3c133108904460998110839f04cc0e7400982660022008c133002115860998834839304cc0e440138266004a258c1330f85127e0998818891304cc3f6446782661f32035c13300d5116e369821d0d0d078e0f186d28893194c325440f8c96084402e43e786420c943f2889887531dc41f042f580fe02140b642ef882e12e2153c38d06ee0e242f9424b88321d4a099c1330d89052615787c1091504ce38682a70e4213ec33987190e4a04cc31987fd0292092a170c5911125092e125871085bf13ec11384d8855b046428842a78d8a) (ReplayFast.packedGroup 6 0x1d5a052c20d0426029436740a78e7218f405386ff0696006c1d580b30cf9029e03b86b500361d4c053874b02b61d5425e88330baa162c31e80a10cba0da439f875682b7029c367829109f618f41a683e6814f18f403b86b501421974053867c828f135c1f58320814f0d3420986cf0f5a01b43aa823d02c501de03b863c813b089c30640778146026c0508077012216f432e869900361d4c30a86cf0cfa0d343ab809d014e089c3aa83690472175c2ea851f0b160e7c3a581470e721cfc37f40a78d32197410d801b0ea61854053859503be044c12984fb0eaa08e42eb851f073e07bc3a581390826066c1f98181059a1192053c24f0e2a044c0ad818308f211ec0de409d869a091c2338715124901de04e865d03ca06dc2de80a702fa05743aa821f069a1b3c33e822303a60514430875700aa01e403b85650f92144406085cb02a608ec055854303ed0576115815d09b50796051863c836f026c31e40a58c1a1d5204ec0a5013a1eea00dc01b0cf9044611281e5023a044423381b683cb094c12b81e508cd006e4758481049612e431e87fd00350ce61fe80e2865f013c0288467057216f20b6c16d0ead0cae22884ff0466136218fc34d09710c46261879e856312f434c8217842e0ac2183c3730ce50bd63e583a684df12ec3ab41d180c201f449141b783a209420b6c28d0e71057627d85c8809302e440780488037120430a84b300da1ce441081e100361d0c0ae863d069a010405c83e90e5a09541068467051a11343aa81bb093211fc15a82fa82bb0784098816d02ba203c0db804904a9006e2ab801a84d310dc20583e08453078c22d80530a9a08a402980e701c6014406785c084c7130c0ee423986d213d411c425d84ae094409084668413109c27584ad0cd905fe09b867f005219d20b0c8a71189032e20b87b2805319f4282834d00da12e4206841702c2007417a83210136028c04884030cf60f4428280290412032c1c483770bde19c433b87af0de2160433786450cca0a241a0839d083e04ac131402986be17f41be83710d0200a4106821f043a222c2dd83e50c8d00a625d83d10bde19c433586770de216043378289083e04ac014815303ea0c1c2bb817f0b3a139c1fc826904de0974188417f827205fc2cd431189761e242708338860f1644294892106210bd60518285063e1f94162881d04131a04322867702c619e200ec2cb064e001400e41638b52087c2ee87790ac9058605081190e2104de0b182f5026e24342828917122607ac470834d07da16a41a585dd0bc61de42bd80b30e020d041448209015623fc32f8143843e159209bc34d07da1ff425c829b08061064209824b059618643ac87010dd21c6c30b873b0e9a0a241e880910142026c25d865f002a087c0958161005207d40a185a50b3a147c2c8852903de248409c8311026e11d421a81710a4d050e10f84bb07a20a2425c840307f211d41958309060e131c273813f0282050c188825d0b260dbc3c0432b87a20a2425c840307f212ec13b8529068215dc3b1833902460e5c27083cb06be1e22188c309060e0974263843280530f4414486df0a8a16742d1859f015a1644294855f0bbe24841958307065e143c275852108ea131c01441618806054c0ad81610a8a1c5446042f5920e1cbc3fe81e108320e9418884a1094a0bec03182f5008223ca188c7fd03c210641d2831107d21ca4234820d0e4e1cc439984f10f3617743bc873309e2106437b872d1012101c395881502b210bc3df416389f61ff40b1872f0dee1cb442a81e108320e94399833b06221ca4393839d05120fa411386ad0986113423484eb0bc617842bd85a10662200c25681f5080111362508049094a095444282fa884f1e2c27543e984a2095c38a81bb0091032e11880ca82c713ec3fe834d0f5a21541f6829b0e76100c209824b0e021c6c30b87fb0bfa0b2c3a683e707a20a2432f87450122026c1c4837706820e7400a87eb0256107c131869b02c608c426c4263827e086c27381ef04d209bc29c825d0ec9051e3c68415100a207c0a3826287ab222c2df43d3884e1a1a13cc3d30d810086010827906fe13e426b86a107d613541904279804210441ea402180420f543f18628804309e435287b508960084319832287ab1b0436a86cb07a7208426f86ce8773130c3f8436b88c211342d54361860210dc13583e9067e163c2cc85970772077428f851d06d60d841e983d503de1e0c347442d89f210b2213c44f084d139e3e781ee89bb07ac146891489a71f6c265401d803a02fa235c28d00d908e621e822109a508b6029862484130e7419b40ef848207fc07784e683931104116419988d61e920c0c4670a6103460c081c90331022e114811102f60822010c6690116083409c8021028e1b34068842d08320d1436786d10daa137419486d281a3022c01081450c5202841a682390b9212e2010c02101a1022e04588218da21dde334855b074a0092350c4db09b215e41bb844b0b55172627c802481170084334808b028a034226fc8370d91022e33480210116051c068c5c1013618a2045c687011604e4068440f91261ddc16140d181221b3436787731125022e334802101161a1c107821d04361a84325809d01a21702045c021028a1704045809d0892103c105818f09be0ddc1c485c88f971f2c254481b86fe)))) (q (q (q (ReplayFast.packedGroup 6 0x64048863d00ee1d0c1a386cf0246155c00780c3064e0a8400e4019831601dc3a1863d0d9e048c05b874b027e0d4c2ab840300321cb40fd865d043607bc29e877100361d54220851911f2209a00dc37f103617f414e87a8803301dc3a186cf016e1d2c09f801b0ea61ce417a86ff123619f200bc5030cf9003e31e80770e860d1c00084ed0d9e048c2ab88ed104a1d5c3a984ef05021d541bf881b001e1ea2000c67d0d9e0004052869900ee18f439c87430aae006404880170e5a13dc125832f0e9604fc17a4019802e1cb400080770e8600641c3865d012a0d7c367815b0c7a155c39c80a508061a6433e84f704960cbc19f874b027e09ac21d888709cd006603b87430d9e0004280836f0c7a048c3d4855701860a9403f84d70592125c17e401780ee1d0c000836f06fe0c9403b874306de1b3c00085010c7a048c1bf83cb072e029434c815b0122005c03682b109b61d2c113813f0d6a07bc29c85d90621005e31e80a300ee1d0c1b786cf0002048c1bf87a9002e003c2ab4017800201dc3a1836f1035003e03b87430d9e140416281c7050900060ad836f0d9e18f403b87430dca184c3aa80010e5a155c0f2875703f612ec32e867d065e0b34125829b0e96007441980910136172c2eb85bd0a8e176428f812b03de0e7c0a0869904461ad411e823f077207fc0fe846d018e05e2000c75502b61b3c31e80770e86155c201800f05ce006435a84bd002e00040df849b0ea620fc21b80dc802f12f40f2863d00ee1d0c367855702b6133410c865d047208bc3a98699081a11043a540018d9e01dc3a1863d0246029c12a823b00321ad425e82e703ca155c201830b02b60dbc37286130b96175c2a185470a3e07fc0fe817100021a64117865d012a031c42f8139025a04bc3ea80c3011202a400b801f032e10bc24b8753109220fc0d28424825f0794367836f00321ad42e585430bae147c25e815b0476151c0fe80010d3208bc32e80950c7a01dc3a18557054a1bfc2298738800308ec31e86cf00ee1d0c09186e50c2605cc0ba81650122025c04980bd000202ac297812f03ed05961cf80dd8e9602de197867c8033079431e80770e861b3c2ab80a70616056c1b781230c2a0894111865d0d320db404a801904aa09bc23384cf00fe175c3ea80c30a3e0e7c044874b0cfa04a4054401985ce100c0ad81bf09361c643a9400f8eaa079431e80770e861b3c2ab80a706160dbc09183cf079a0d7c1cb837d001e088c00c8255016e059403e80670206079c06581608033056c11d826f099e1fdc3ab400f86fa029c03b87430c7a1b3c091836f079e0f341ac839706be1d540f286b5109e172c2eb85d90a3e003c05e81030032095411d88770ead006636786150b2a19f2007c6b50c7a1b3c053875500ee1d0c09180910032037442f80a90ed60e4c11b8139001e0b44169818903a619f20c4c2550312065a1bec0770e8618f4367812306de029c1e687d5020602de36780a700ee1d0c31e812306de02da0f2c63d0d9e029c1b780770e86048c30a825704a606bc0f2806b010a02de05b83ce83cb048c12982570aae01840828101079a1f544538165054a012a0ecc12304a6095c2ab81d30ac207640828101079a1f54152816082b71b3c31e80770e861854106837d0eaa056c10e821f04261a6432e86b503ca1ec42b085f486fb01dc3a186cf0a02181403b87430d9e0e1c32e821b014a1a621b7c63d00ee0d4c3a141df844e097412981df08cd0cbe31e80770e86029c1a98307882612e2166c63d014e1ff2158c0770e860dfc31e83470ebd08e6112822f05621ad210bc4bd042d06c60dd847e814b01dc3a185010149058e10e843d11c5029603b8743046208ac0d880a481ab1d4c2778756814f01dc3a185070d9d029618384da80ef18f403b801b07561b3c33e80d5008e0d543fe80b3014a029c396875507221d5c06184bb0122056c0b140d580ee0d7c00d87530dfe035439682390eaa13d439c87570e7e12ec243858284731bfc06a872d0756029c39c87570cfa1b3c03b835f00361d4c30a84f3073a1cfc14c858506221dbc35a86bb0266197206ac6ff0cfa1b3c03b835f00361d4c1a680a50eae1ce41ce873f0472160c3aa85d90f5a0e341c483770622104c33986b5003a0b7c113809b0856035211cc6cf0eae12ec052801b0ea60bb433e807706be0d041ce873f0b9a160c2178437087a17643a586990622053411c86b481670d2c059423983a6088c30a819502f61c5428881b30ae2119a115c23110d901de03b863c83cb014c30a832e837b0d24192416d8756142a03bc07702da20ac396416d80361d4c1d581bd02da1d54053809d0e721ad43fc865d0d7615a42ec806d09e61b5a0b6c1bd00ee05b430a820d043e084c10e865d0d6a1a6408c87bd01c6119c0668561049d06f61d58024836f0d943ee41838f8a00920c0c2310db501de03b863c82fb095c12981d908cd01de33e817d00ee08340ad84db0ea901de39c80770e5a11ac3aa817d0ffa1bfc03b872d00361d4c1d58025013a136c3ab86b5046613cc1ce865d06220d9c14c417d80ee1cb431e83ab014e1d540be815b8426087410f86b502b61a620bec3ab014e1d54276809104de058e1fa873882b7197404c809f0f75029e27d8024814b006c3a984f300d901de03b86b5014a006c3a980a709e6) (ReplayFast.packedGroup 6 0xb6416b83d1080e09ac21c406b88321eb202ac4df0d81013e27284e304861162024c22300d5009633c863900aa1964024818b004a1b2c08d8491049e043c136813300aa196402480250236062c3658491049e095c02786b1042604d4326410f8266015432c8049004a046c0c586cb0922093c12b804f0d62084c326810f026b236c000818d0e81043e02481450266015432c80250236062c3658491049e095c02786b1042608ec0f58135032a10bc09b40258092074c01240558002012436581d30c72036409981870e820534087841300da236c09488dd0e8a05bc39a84bb02a606cc37d840909de0104144805511ae088c43e41878266087c31c818709921d2425d818d0ffa1bec0cb88a508320c7c3948735012a06220cbc6390ffa1bec09984bb043e065c3a28419063e1ca439a809508a5065e09986670e69063609984bb032d061e31c8133043e0cec0c6818703d5063625c81a508261d020c3c1870e521cd4000818d0df61024099821f0512073c000813300da238c23781370b9607c43ce41cf809204cc21784370f221d020c6c6390ffa02cc24081ea830f04cc10f830b06da025439a87f3067e1bec3fe84ed030e21fc03641878092175c28f86cb03de074c09c88dc82e709ac18c84ad04d1043e1fd804881ef033c19c4097886e238a049c121092901361e88267030d01260878049009901a61a588b6809319e431c848103d608ec20c87fd09721b2c0f0877f10460954024801e809b18e433c8695021e1b2c0b9874100da1cd409984bb0e8a13bc10e843d11c6172c2ec80010dce0e8c23785d70a66147c3ba85d1048609140f8806903de073c099843d043a1c3c3058301012e024c2c680f707b2144c0e1804d031901a609c81ed00021cd4099806d0976104c3a2812908de0d2c03481cf8e5202cc37d8409119101a62b6830b060216343bd85cf067601a2087c1330d2a08740878745087a04da0b9c13f02661d1410e800106521d2209bc06d0976238c27785cb0bb218b4000410f8cf218e436581330902106428281e1026e032c18f84b90676043c0b9874102b21efc2178445001e196408c80a504aa06c422641738d9618e428280cb0cf2106418f810f0e6a0c0425c833b0df604cc220800f0cb2029435884bd04ee0002087c13f02e61d02027c659006204741248247044a014c027810f01be131410085c50a5a052c33c410f8cb2014c087863880d3011c4678068838f084c3b341a5800204cc3fe84b90e6a1bec03684190afe199c3a24197826613b40f588330b961dd42ec864d0c5a07c4447418984d616da0c0c10504a505d6089803482e300c41034147844e02da099c7470bda04cc3a387490d961ca40a386390e821cd40ba81710df6136c106823104661a5432c813f012a1fbc254417582ea05c437d41758e820d7c0ba8695046201ac02e8735060209ac19f83130ad2098c1e8800082fb08440f741758e6a0c0409f81710df60cfc0a7800082e31ff433c41478d961ca40b8835f028e017416f822704fa15e4225869504fe0dec32c8095043618e439a81750df610443e241758e520c04148833f02e60e620a3c72902e21b2c0ba81470c7105d6106820f0f6e1a520a3c72902fa1cd4000835f0c161c3c0a386fb02ea05cc0f7417d8122025432c823305aa0dec46a827e82eb0cfc18084c30a7214fc2ba81dd0a3a0adc1898601074623c20b9c1390cf2104c14741718d9605c4209867882e3027402e84db028e1bec26b844b08ba09fc119865903021a5436e8745098608f400084b90e6a0a242378409067608241cb835d018a21342a485410b3e21940b2c1f507fd051e20887c50c7104ce3a38749088604cc30881650c720d340a3831e82cb04cc30886790c720d343fe83e68267059409984d708961d0415a82bd0fbe1bec365822b0d2a0004207873482cb1b2c1a4867908361eb20adc44b102d04ce365822b0d2a1bec00087350c720d3418f86790d96056c42a876302661d020adc44b08260fbc18e87ac82671d14097c2e10b3904b6449800082570c2c0f980ec8223084c08886b680d7037405b811300d5044610f821d0cbe014c34d40ed82fe18fa001c00303bd0376001817c81ab000c08840d180060342045c003011502de001825c8153000c0e740a780061c52052c0030265028e001859480ef000c2b3406b8006158202fc0030fa500de00182ba806b000c24f403380061222018c00308cd007e001806a8037201c3974019874203b41da4017872e13aa007c36d012a087c0f7853f0ed214742e8884309a1002e1b284f5081609ac21b800b095612b4269400d906e0002005c26b068613d41b281d707520c4a001c00d0006005c2f8800f00be00dc018800b0bfe106c03483550b85002e00b8609001a000c00585c5001e186430f88370c29005e0068031006617ec3ea85c2801f17ec2f88419006a00c43d3400180ee1d0c31e8353002e1b3c00786990c2a01dc3a1863d06a6000427681d9046203543aa400f800218f403b8743001e006c3aa835311da0352007c74b027e0064007872d012a1974048800109da01dc3a1863d0d9e048c39c801b0eaa08741b780bd0186148c11286b5097a19f431e80770e861b3c2ab84030e2e1b9430982cd04960d8437f401b8032003c39680950cba000427680770e861b3c1c387f8801f)) (q (ReplayFast.packedGroup 6 0x1b4094828d0b9e0874188c14d01d10c2625c834d0ffa1bdc1b282cd06761c140a8c43702a10c1625284a1008b124c12e400b86ca18a40228621001618dc19e8301051a084c10e805d01d202940a685050c7e120c2b683130607099441c4045843e0a3431b400b8c76156c31f800b008a18ba17fc1970182058401282a5097105de1eb817685f708f440840e3885e10f407180e885f30d9426541db83b603a2177c7e901d10aa62b78771050f0abc0004223844603a2089c0610226040c0b0427f885e10ec041c70901d1008e15582870552020c01142418aa609fa0fcc4f31121075628282ee835f094c12b8885020206bc00f40b3886e12f426483d1080a0be405981f91066172c2e987750bb216cc036846f09ca08fc017824100e902ce17c80e903a610dc25e822f03aa071c2e585d30eea176437185b300da101446c80b283ab061c0ea42f980da08f410b42f788de01d2096c65b025a198a170c42f08761364153c23101d104b6096866105c20004261865707a213ec161859d0b2214a4449830101d2195411882a685c3193c09a862082bf0f44135827102bd04b6170812d080a0002170c4ef0cc504b621b81c70ba2164c170812d01d10b86331818b086e071c2e985b30b9617642a382130bd603bc11f807508de0002153c4db04560a9a059c3d1005e11cc261846f047e20bc10a889100ea0a2c2a980b28533088c11886b8842b0e6c45c41a9860a0c0c15041a78352069a063c215098621343e080c684df18bc022862281cf039c397416985a61cda001c1690005099e1d6848a840f081c09180c280eb123403a848a83ab047c12b416f891a122c0d1807580ea0a420a9c16f04dd054625d848500c904de20887b281d31894332869f000204dc209869707a2106c34584190d36100c23786870f9a048c0c381530d2205440ea869d086e12ec27780e9078e06fc41641d587a2000c342869309860c042574153830e065c34b868b0d260074050864702a61a740b5c1a507cd054e10f8266826f000417081530d3e202c3fe84b90d0e1a2c1a686930f9a04dc1448691060222cc34286ab0d2e130c2bd83d10b71054e17080010d3a0754343869f09e212ec0a98691063e0d341a585050d260bdc34d839d008e10dc23784050f260b9c15541538d3e0f6c1b281530d36032c345815106861a4c180839d08ee0c4a0a9c365097613c4005843705261a2c2658153008e17440b585931019075634b80010d261a74170806d09e212ec1ce868705f21ff418f868b0dea1f3434882b703c20d9414682990aea08342c181d485f31a4c036839d09e20d2c17b84b300d2011c4258691055609941b28301067a0b9c43d42f78a0a1f3434f42e1832e12e40c38686842f13bc10b412591fa025a08ac16f024a045412a426d880e09b216ec20f027e139a092c12502de095216dc28908de13ac2f185e10af6168419884ad0f0d085e3fa821685b3129425384290361008e01180c280231174225801080770a1401d429f807a0a7a16bc6570cc60a3433041cf8246073c06142d587a2101c2f442d38ea220dc3a642d18506198a166c3550df10b26023820701810b1640085a6845b083c29241d7812600c20cac309015a0cca037c05300dd064e3138621045a1b120b4c1cd014d01ce03983b4810f021c1da407380e60eca0b3c1d702460952071c1d3082605340ca81b302d103760c380e280f3088c06e81d310b200c403c807b032606cc0b342bd85560b14154420580620812064c41b021e12e2063c0c701920a820cec19d032a01e40dac0fb0369039e31a8675090205fc11d80cb0a0a078420c88230efe095425c80e7003e02e440784a104ba12920dac1b5003d039e0cb84b9030e1b1a071c22301ba0944092803080df01bc02980e301ce033c2e342bb86020cfc18a40b3816610c2086c0b302190ac605984e8854302cc3b6429d816622fa0afc0b302bd0a460598534851f02cc29542858166153a13fc0b30a290556059815484fb13ec21640fd80ce03f213bc39d0dcd045608a801e83eb136c0c0c21103ea0604171426f834a136a086c0eb021903be26180ee84db08743c7426789de199a065c505019507e60fc83d4824f0eac093425d87560bea125c3ab05fd00961e68024848b0f2401242398796009211bc3cf004904960928024822b0454012421986ea0092108c373004908261b880248247048c012420786a20092100c3c1004907fe1df802483fb0be401241fb878a00920fbc2f7004907d61dd802483db0ef401241e7870a00920f2c3830049077e1c0802483b30e1c01241d78a1200920e7c347004906961bf8024832f0d4c012418d89fa00920c3c5070049060e1a28024823f047c012416f8a02009209bc22709fe078405b410f869e0092059c0010d861c8c31880b30e260b64338810f0e3620bc2ce859f0b22177c449868d026e00943ec871f09de1f1a09bc2db05ba0f0c279871f103213ec11d8858816718c4361867105b60b64209870b0aae009439180b30e3e1eb409a834d0de61c1c41b81170e360cac32840b38e46155c01282db05ba02cc1e185050bc6032c18f857b0de60adc38340b38e360b6c16e82d90aae009439183c3106e178c379857b01661aac383410f874a009420c850501960c7c37986f5021e1c1a09ac41b02671f8c0c1410f85ba) (ReplayFast.packedGroup 6 0x1d3c11e817f0426053a06ac00f00ba045c3bb80350902083406a87510e9e08f40bf814f851a1cda06ac20d001e017408b8777006a12043408029011602dc036407784d60d0c03b40b7847a13c40bf81b70ba215b433788290c8900a609f8481097a01b411e84f102fe0d9433783430391003e08b8777006a120406a80490052039c437867b0cde1a0432283430882003a014c7770092045c1a6831f00520004201823b003a02dc048820d10de07bc29e87710cf60f441f184410d01045e3bb8117005201b411d823d00ba089c05b41178cf612043bb80e7000200d42f986770d0619bc1ce82890072045c43786450116117a01ac4811042065c09184b9006a059c12b823b0052053c0fe8885004a08dc06a822706b21dac1c981b10945053e0cb84b9006a059c091814f02c202c4002c005009602220a7c0610202058201ac123006a126c0898024816f094c0ba80b6807700ec320403985aa165c2af858f0aea09ac1448039067e0c0415b8197052a0eb40a74077812a01da0e9c4f100d9073616c825481d3005433f404d809a03a20d4c70d01d105360a680e8807f00fc07441a5849603a20cec29901d101be03780e881bb0374074407980f203a20c5c19d01d103f60c580fc8093012407440f781ee03a20c8c22b01d105760ae80e881a30344074418f86d603a20c6c18b0d51062615680e8804f009c074417d898a03a2029c05301d105de2be80e882ab064407440d38316034a0a5c85901d1051e46d80e8828b1154074413d8efa03a2097c53b01d104ae22780e88223063c074405180a203a207fc23501d103b60e980e880af062c02b40bd831607a205dc46301d102960a580e881470514074408b845e03a2026c22f05590056368804d0c7e0054088865e80ef12f41b6831b0ae615b428f85d1025e05f2026c04d1216039c39d8187073a04ac31f80150002197c1a5815504e6172c380857505120d0419b404d81ce01dc02e80a50002197c31f834d0ffa012400183070e0203a43ac874d003a086c3f6813f01221dca00ac015044a01740268077910203b2026c015044a01741198759009a242c07f8186809b0054112805d04661d6411780e9041a18fc3fe8701009a065c07f806c809b12f418384b90e9a0e542018001027e09ac1e8804d05ba0c341878554802b18fc08c80bd0116005448b85f700ee1a9c25880a3039a02ea045c119032e061c2fb80770962229c05140158eb602f4045863f01fe01740a380a501d21ee402982ad002a00c404f829f096e024a07fc2130279028e3ad8119014a17dc35387fd00ba074c05187b90e0203fc08286a9012205ec1a181770eb2000439d8289073a22b4351417b832e009411c82c705f905de107813c817b18fc08c80e701da02841a6823b012602f40618511011a00f4354408b800a022c2fb863f0d4e046404c81d30d5e028a045c75b122e061c0458147843a04f2045c187122e1d6c045813d851a1cea045c7b901d2245c109805d019e022c1278249048e131404c863e82231b4404a81470222245c0aa821f0bae174428f856d03de04f433f81390e9a20a41cf87010f722372088c1470eb604442b485750e760e7433f873b0ffa000415b8700825f04bc1ee879682ab245c0a1890a828f061c0cb8155028e1d320aac187032e12e42018123012a000433f87fd0e0209ac39d84a90fa20cfc144856f072e157438e8024827b04f448b863f0e761aec0cb8147860e19fa09ec63f043e04f4380841106aa12e426e873a827b0db404a82bb0e7504be2b685d10ad204ec0a084bd0f2e077421a843f0351044635d873a821f04bc44740f38d9213ec00140c782f603a2056c367073a0c52001c003028d02a608880148113030404480c280d7029c12a403b8c5217b4054810f0306063431d803b09ae07943df84130c4500ee2f6818d0c76062411386270152060c31a82330c42227c11880e90c6e043c317833b00d618fc22e844b00260d5c180803b0a7215a40be831702720c0c311403b80020a2420483010bce15d43ba8335015a055418b85730ade15b428f855d02fa0a5409e82e90aea151c18085e70c56000414482b702ee0cd4079803b047a031a0c6c5ed031a0bbc0c680a9030618dc087862f0bda01ac31f863509b608cc09f8621113e0bd20c6c0a9030618d4087862f04d618dc180833b0bda01ac31f835f06260b8415440a9800217b405484db0bda02a40c4863b00d618fc0ec81a503ce188411580e9113e04fc449821b0ee5062626d88d503cd02a62f6806b0c7e08cc11382310c42189c0748001015208b431d83070c4502a6048889f034a0c92035c18d0c8618a405481d50c5e089c31384c304661884000806b0676060c31b8635113e22cc0c4863a83ab043c0ea40a9831a136c0ff81e7088e18a40c68623015210640f08067093107fe31481ff00d701ac31141e78422079400941e38e9e104c340414d882a0534469403f8236078c11480530432079c01f85c0849708ec11e88a304a104860008419106e1d62011c34b0a0a061c48b875d106e1c0c0118641016b106c1aa884b008e09d4155824b0242249405a809280471c0c20d83190c820d54023802305560af412543198e061904139c3490836212c02382730556092c09089250136024a18ac56b0d750c2625c82cd069a1ff437b83090dfa))) (q (q (ReplayFast.packedGroup 6 0x19ac2f786770de200640ad812b0cf6224c08786530b1e055c0f882f305d61764147401780da0d3400780e9002e1eb415382270002017423784c3009e19dc11e8019082219ec1e888930b1e1dd42ec8263105e0cb42754019869a003c074806d0cde20dc00c404f869a000427d800f026a0c1c00e816b012208b4026c1690df9005e0368009069a003c0748681000211bc011819d098608f4022831f0ffa0c1c39e81e30e06007409082c30136048c2cf89250bbe005c0bd40458002002400640238d02000400686810002003c074831f0ffa1cf40f1840f0e05006e3fe8702801b008c39e400980da003c0048355069a065c37b872f001a1f0a004c00900ee006c363804503be226a022c06d09de12ec2648449008a1b3421b80970b9617442e987750bb2164c2d985f9000211bc1e884050dce18b444981a7009703d403a404580da132422485f90d7a13bc25d86690002104c034846f0d921b0420482890056238c42485cb05e20ba43ba85d90332013a015c42f087a0c441f8401b80da002403b84ef0976003c0c38123008a006c000829b0ffa0c1c165809b01422494015817b072e1b9c2ee8779099e0d7c1908203046d0116004818700da01dc27786750ffa0c1c00086f70e5602cc1e8805d04da019200dc1870972100c091806d09de12ec000846f0032006c1528237004a0d7c0ef839700560fdc373401b824613bc103808901820284058802b0206040411c802504aa0d7c17381bf10fe1e542474019830e12e4091800f083a0a0400c809b003603040588061022605ea00dc04b00c201fc11b802504120b8a00cc123039e0c94025820900c201fc17180248013003c00d804501d2000403681d30032013425c80510d9a002439b405180da074c00c841100aa002433b404d83a601b4000804d0972006420986cc808b006c00781d300da1cbc363804500ba19d4183800101661caa022c6c7001e1cbc024843d043a238c2e885930cea00de007872f060e0004449872a80371324036800f02da00dc483804500ba014400d800106961c9c05a88370ded006e4838603001e074c25d872b0036014c2e585d10ba61dd42ec85930b660004237840507a21b9c4498761074201d2029c4bb1066050c265820d043a001c1af811900dd01160368037120e011437b87d70001011601b84c9001e05b4028890703a60004036823d0166085c022872a80a319d401bc00f01d200dc0e9806d0032000201bc4c9001e05b4026867701d20026047800900da12ec01b80568013074c03684bb011e00dc0a184cf000e0834004403783a6024c0364009887a023c21780a1023223fc192838b06f200dc028800901be034406b4037814e014c07b803704c216d2053c1d300ba213c049c5cb0bb201ac000408f86be0da444d800680af074c265404d801e074c0368015000211bc00c804d00ae10f404785cb0bb201ac1dc873700ba088c071408f8976133c0a1884f041a001c02e81890142075a02bc1d30976132c000800f002a074c2e585d30bb216cc03588d9001e0d2c13986f8809b0d7c1b4808f0f0a001c050811911fe024c05f80b1011a00f408080e1009a0b3c02b401988de12ec21b83d1080a00641f0858f0b2617642e885b109c6099c2654019814e10141e8843708de12ec1328259011e132c14985cb0ba6175428b802d0eea17642d9858b02a200641fc84e30c5a0854245847105160ec42a983b6814f0f4421b84bb11b216bc2c8877904d2132c132808f86be0da419180a1000d022e045800680ef003c0744073823e001a019c0cf057200cc105808f018e04040be406b897609da022c0ed0299001e322864b0002001c32d800f0cbe04b4324804500ca10ec33181870192193c32b82c30b3a16443f3406581da0372022c663001e197c022864f001a195a022c001001e197c003865b00ca10dc20d86570cc612ec237804503f206fc2ee85e10b2216844888421111d0196003800f0cbe04b4324866109f6000c3104007801e104c032864b000e01cc330806b05a1001e209818701920c1c0c188390b9e001c0d640738c9601dc32a80730426192410e80ed028e0834325841300ca003c0d982d1119e081203bc065001e0a5c168407389920b5a032c64b0826198c03286610f5a01cc0cb862080e7003c141806b8f8a1882032c0650cc5004616f822701a60042032c3110c96003c32f84bb09de10f410e88e30b9618842ec80010dce195c1ce8197030e0c1a022c4bb086e019201ac74f0e6e1cac3a88213051900ae10e8049111500a615782d5085e04e409f818a801f003c2ad8622801f1204410800f081a1414065831f097222cc0cb815900521a04007840d0a0a032c25c819702b200a418f87bf085e0514036833b0902039c27884bb06ca132c2e585d50aea17642c5802b0cee0d9425d84f1073a0a343ff83b500e61564110810c8053078402281cd094a029c05c880e801f003c20c84811042141406583df03c2065c014806b014e078448081cd0082097415a81b1094100a6007850507be065c0f080cb083200a412a80b9101e0c12014c00f0a0a0f7c0cb81e1019610640dd8304801f120400780cb1041003e240800f0a0a2082007c481006a1ddc08b800f00ba03540a786810902084c01481db04ae094408c823b016e05fc30e86ef0e0a01dc331414f8ea2) (ReplayFast.packedGroup 6 0x1e64246827105e60a1429b81c500b2016c15082b1075e180200bc00300da0024002800d0986017425f84c104fa09fc008815d06be12ac00b80f30ced005e202846f04b60f440178015027605041ce833d115609c415086010ad215d40ca401589e611bc20283d112220204072858f0b2e164c3ba85d90b1616c4017882f04b61acc3cc84b505e60bac1d0828f050a03ac2a883b5067a0a2a008c4f308de101409f8893021e072c32980e50b1e00b40e081c305d615d43ba85d9105e096c1608285096a0a3c2a880f105160cf4409400d87a200342ee85df0b22224c00883010b19004613e86c9054e19dc09a814b01da1be40148256801b11bc0fc860709e611bc272827d001a09fc11e805c801b13cc23784e3074213940fc800d080a0f442c785930eea16c441781a711b21e6414582f304810036237840507a2224c488825f07c2050409d800d0b5a05ba006c40507a21dd40af81dc800b000c004806d000a13cc00684bb086e0be42e585d10ba61dd42ec85930b6600041e8840508de224c01786e70c5a1e6424683a1034e0bcc148400d80da001434080010022003420d801680230d5400b400d8da6003425c400580221a040368009000600443698005030e012402e84c3032e12e420181230dda186c00780ed0192000409e825704aa069438183d108de05ec106872104d60e5c082809509d6007c27385e50bba067c0a0813b0a9616442b182fb055e108c0bc4011800a01b400184ef0022061c024805d002a02cc0004015830e012402e821300da13bc0018437038e172c2a385d901de08fc2e985b3032e12e4201843709de00042f782f6802300140cb8015000601b404b85d70a3e065c00486690036106c023801d0272028c05281ef00be02540088088803b23740df84570001006e0368003012e174421b80030012164c14386c0802b112408d803f013e030c01e8668800b000c0368005043a04fc19480008023046c003400580021b4c0cb81870972100c0018009027e1cf401c801b0d01000e002819706aa003c00180110df9000e0cb806d001e03a427980090db20d54185800108de005420981290966173c09c83110042000c02e83b9041e00742f280c50a3e07bc0488095000e046411985f7031900860cb8355004220dc184870280430b3439e843d05c9007627984c3077208f410785db0bc900160078005003a1b342088021026e05b41a586690252011c155820103f607b40fb82c9011202c404685c100ce0d740cd8131017a063a010c41102650076002801d030e1ecc06484110cf500760368009000a007401086e10c1e000439b802500ba009c00381190045009e1ce833d08de13cc35d80ad021615a42b681090bb2161c0fc847d06c6090c14e402580120c2c01a81350cf5008e0118249048e1bac4634021801e1044000834b0f8a02d4340846f004219da011c2250572093c0e8822502e2081406681ab003d00861b284bb09e6120c180833d073a15b43d181b906250076007874d08221ecc39d891703d60a341068213043a087c02e80070232009c05480890132010c0194005801e03a4000806d000a13bc00e84bb001211bc01086cd001e061c25c841d0f561bf439b8301067e0a24344839702f601040448924804300240118021067e1b24011800900420cfc0c383070ced008e3608187060e19ba010c06d08de13bc25d8009001e1024010835f06da001c08d8023030e0c1c11b823905ce0e5c08982e30f260acc21e82fd009204f2011c00900420db4003811b06be01b42648229081211bc27784bb0d920c0414486890cd20e5c209802b0e4a0912010c40900da11bc27784bb00421b241448669082600ac26585cb117a07cc13d402180da13bc25d800f0246061c1838021072e044c37382e30bba0acc1ac8779046e133c17e8085030900860c38123001e05ec012806100fe231a00ec06d04f20004004800500da003c074800f03a6007418586f506ca12ec23782e505da20dc204843d0f46181c39b83a10042008c3d080370b96174c2ec85b30c5a123c0d18071052100de0e984bb099e08340718014804711bc25d85830b0a16242ec87790b6618b4267848f0476083428d4021820e04643d080070b0a1de40a1401d86161bd41b287010df2120c180839d00d615b42a088470bc6204c048858b0156021a008c73705a60002002c00f00da00740028011000201dc02684fb060e005633788370ced0046002827900d9001600e85ed000a1b3425c84130cd1001600e85ed0012003c03681230002001400a8003060e017437e8737098608f419f82db072e05ec4428822800b048c3d685ed001e10740d48021004602c404480050022018c03e88850229008e033810101fa0452010c12302c20304031807d022a095c1138884803b1b4c00e818703c612e200ec06d001e1d6400080178e0620dc39e4009801201b400780e9002e1cc43f086c70cea000409a87270dee20dc0cb8123060e1cac161859d0b2200dc00cc0ed054e095a00bc00f01d20024036834d002e1b4c3348021000204d402a834d0bda05aa00bc06d0012003c074801700321a040118001008a1ff4076870304ae1cf441b812280330d3400780e909f600040a9857909b613641bb8019026a0c1c14d8003003a017404d804f032205dc16282be8033000400780e900da)) (q (ReplayFast.packedGroup 5 0x87c2298636801f002c008400d8016061c0c180070c45002e000800f0c7e09bc41b863680131dd40008289081205944734007860e001c000801d000600a400484fb054e22bc0c88013003a00a405d8389025d00260118077080a01b400584f307a200240148019003612ec0a18437003d002600e80090002001c0018641001601b427884bb0046179c1e88029000a10dc202801f099600ac1af81930c6e20dc0de862e801300a404580090006243c00a40098992005c01487e1001a0644004401b8006179a00cc0030c81005e1858007800e002e00b800b000618d200bc0030076000c014806d003a008c25d8077086e004404a836d0f2e17442b6859302e6005c013862e802f000c3114011830e022c039862301da095a005c0030c46000c014800b003a19041538152801701dc014806d004610dc277801d01da037402e80010426071c202846f024a115c2e585d3005a06842a385d90b6603bc03a40078006188c00180070c6a002c03640078006188c000807700061904003863480130044004400780da007401484fb0296006407d846f09e6008c003801b00c6093400b827f05da052200bc02909f6006403d8063029603ec0768901049a106c16f8021004a1272003c02909f600640a5823b054e008c20283d100da13cc0768031002e01740da86bf0bba16440aa800709b500a6036802300ee04fc01484bb09de00ca014c029000201b40118077080a0f4423788930b1e1dd4017825b00da01dc27980230ca603e444982f305d607042c787750bb2223c0f8828e8067087415180008063095c128801700610026004850c8057074c0e34029800600ea013c18701910096153807902220d6a00ac01509b5008e001863a8043027400e401f88de172c2e987750bb216cc3b086e7009618b200ec0030c51006e06c8126800f036c0034017823a001a00ac38d000d00461c78006801b0bbc363400986f6001a002c00f0c7d000e03b800100220174002800d0bda000c004806d002a005c0ec8007012a006c09182a704ae060409e81af01da0bfa00bc06d0012000c002800d0022017400a85ed002e136c07f8007012a006e36480af0035005e2f6819702460a9c0fa8238802b17b41e88893045a163c04a8263000e0c040ec87f90d910046002800d0bda01b4001827f002200542c785990eea147c00b809d0d920b0c00dc6c10ffa19a200bc003027e00240ec8007012a086c0f74015827e2442008c5ed02ba020c108804907a50036036846f000610141e88005001213cc00684bf0986130402e827d04fe00440ae835f002a050409d80170b3a1dd42cf876f0b2216b42ef825f07c2) (ReplayFast.packedGroup 1 0x3a01b400180010016061c137800508de003401d81630b96188c003833b001218da006c00504de002c006800f113e00ec31a84bb09de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h58 h90 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u28 (R u27 (R u26 Z1395 26) 27) 28)
  have u20 := (R u28 (R u27 (R u26 Z1396 26) 27) 28)
  have u12 := (R u28 (R u27 (R u26 Z1397 26) 27) 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1487,(R Z2620 u59 59),Z3920⟩,⟨(R u71 Z368 71),Z1758,Z2859,(R Z3997 u20 20)⟩,⟨(R u71 Z748 71),(R u57 Z2067 57),Z3306,Z4110⟩,⟨Z1058,Z2368,Z3756,Z1058⟩⟩,⟨⟨(R u65 Z69 65),Z1520,(R u37 Z2703 37),(R Z3939 u12 12)⟩,⟨Z479,Z1860,Z2907,(R Z4050 u32 32)⟩,⟨Z801,(R (R Z2164 u105 105) u122 122),Z3352,Z4129⟩,⟨(R u7 Z1135 7),Z2392,Z3789,(R u7 Z1135 7)⟩⟩,⟨⟨Z184,Z1569,Z2771,(R Z3958 u12 12)⟩,⟨(R Z597 u92 92),(R u37 Z1906 37),(R u57 Z3117 57),(R Z4067 u32 32)⟩,⟨(R u26 Z884 26),Z2228,Z3570,Z4147⟩,⟨Z1186,Z2475,Z3841,Z1186⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u65 Z1692 65) 101),Z2798,Z3978⟩,⟨Z700,(R u101 (R u71 Z1997 71) 101),Z3219,Z4091⟩,⟨Z1006,Z2335,Z3663,Z1006⟩,⟨Z1226,(R Z2562 u58 58),Z3884,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1497 u125 125),Z2653,(R Z3924 u107 107)⟩,⟨(R u65 Z415 65),Z1773,Z2875,Z4004⟩,⟨Z762,(R u57 Z2080 57),Z3310,Z4115⟩,⟨(R Z1075 u69 69),Z2372,Z3761,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1534,(R u101 Z2729 101),(R (R Z3945 u12 12) u32 32)⟩,⟨(R Z491 u90 90),Z1868,(R u57 Z2923 57),Z4054⟩,⟨Z808,(R (R Z2168 u105 105) u122 122),Z3388,Z4133⟩,⟨(R u7 Z1149 7),(R (R Z2434 u107 107) u127 127),Z3805,(R u7 Z1149 7)⟩⟩,⟨⟨Z189,Z1582,Z2783,Z3964⟩,⟨Z609,(R u101 Z1934 101),Z3158,(R (R Z4071 u32 32) u107 107)⟩,⟨Z897,(R u124 Z2263 124),Z3593,(R Z4152 u127 127)⟩,⟨Z1210,Z2483,Z3868,Z1210⟩⟩,⟨⟨(R u71 Z331 71),Z1724,Z2806,(R (R Z3984 u20 20) u32 32)⟩,⟨(R u7 Z710 7),Z2023,(R Z3236 u59 59),Z4095⟩,⟨(R Z1018 u92 92),Z2345,Z3707,(R Z1018 u92 92)⟩,⟨Z1232,(R Z2567 u58 58),(R Z3896 u12 12),Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u26 Z1506 26),(R u124 Z2687 124),Z3928⟩,⟨Z440,Z1818,Z2885,Z4008⟩,⟨Z787,Z2126,Z3321,Z4119⟩,⟨Z1121,Z2378,Z3776,Z1121⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1541,Z2754,(R Z3949 u12 12)⟩,⟨(R (R Z545 u91 91) u107 107),(R u101 Z1889 101),(R u124 (R u123 Z3083 123) 124),Z4058⟩,⟨(R u65 Z840 65),(R Z2191 u59 59),Z3524,Z4138⟩,⟨(R u71 Z1165 71),Z2444,Z3828,(R u71 Z1165 71)⟩⟩,⟨⟨Z290,(R Z1654 u92 92),Z2790,Z3969⟩,⟨Z635,(R u101 Z1939 101),(R Z3183 u58 58),(R Z4075 u32 32)⟩,⟨Z909,Z2267,Z3644,(R Z4157 u127 127)⟩,⟨Z1217,(R u57 Z2490 57),Z3876,Z1217⟩⟩,⟨⟨(R u7 Z342 7),Z1729,Z2813,(R Z3988 u20 20)⟩,⟨(R u7 Z722 7),Z2030,Z3267,(R Z4102 u127 127)⟩,⟨Z1023,Z2356,Z3713,Z1023⟩,⟨(R u28 (R u27 Z1346 27) 28),(R (R Z2589 u113 113) u122 122),(R Z3900 u20 20),(R u28 (R u27 Z1346 27) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1510,(R u124 Z2691 124),Z3932⟩,⟨Z467,Z1842,Z2899,(R Z4012 u115 115)⟩,⟨Z796,(R Z2142 u58 58),Z3333,(R Z4123 u115 115)⟩,⟨Z1126,Z2383,Z3783,Z1126⟩⟩,⟨⟨Z141,(R Z1552 u90 90),Z2765,(R Z3953 u12 12)⟩,⟨Z590,(R u101 Z1898 101),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4063⟩,⟨Z864,(R Z2196 u59 59),Z3563,(R (R Z4142 u107 107) u115 115)⟩,⟨(R u71 Z1174 71),Z2461,Z3835,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z312 7),(R u37 (R u1 Z1666 1) 37),Z2794,Z3973⟩,⟨Z652,(R u37 (R u7 Z1971 7) 37),(R (R Z3206 u122 122) u125 125),Z4086⟩,⟨(R Z940 u20 20),(R u101 Z2304 101),Z3653,Z4163⟩,⟨Z1222,(R u57 Z2503 57),Z3880,Z1222⟩⟩,⟨⟨(R u71 Z362 71),Z1752,Z2829,(R Z3992 u20 20)⟩,⟨(R u71 Z736 71),Z2057,(R u124 Z3302 124),(R Z4106 u107 107)⟩,⟨(R Z1046 u5 5),Z2362,Z3719,(R Z1046 u5 5)⟩,⟨Z1447,(R Z2615 u59 59),(R Z3909 u32 32),Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1494 u89 89),Z2647,Z3921⟩,⟨(R u71 Z369 71),Z1760,Z2862,(R (R Z3998 u20 20) u127 127)⟩,⟨(R u71 Z749 71),(R u57 Z2070 57),(R u124 Z3307 124),Z4112⟩,⟨Z1060,Z2369,Z3758,Z1060⟩⟩,⟨⟨(R u65 Z70 65),Z1528,(R u37 Z2710 37),(R (R Z3940 u12 12) u20 20)⟩,⟨Z481,Z1862,Z2909,Z4051⟩,⟨Z803,(R Z2165 u105 105),Z3382,(R Z4130 u127 127)⟩,⟨(R u7 Z1137 7),Z2394,Z3791,(R u7 Z1137 7)⟩⟩,⟨⟨Z185,(R u27 Z1571 27),Z2772,(R (R Z3959 u12 12) u127 127)⟩,⟨(R Z598 u92 92),(R u37 Z1910 37),(R u57 Z3118 57),(R Z4068 u32 32)⟩,⟨(R Z887 u20 20),Z2234,Z3572,(R Z4148 u115 115)⟩,⟨Z1198,Z2479,Z3854,Z1198⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u65 Z1698 65) 101),Z2799,(R Z3979 u127 127)⟩,⟨Z701,(R u101 (R u71 Z1999 71) 101),(R Z3232 u59 59),Z4092⟩,⟨Z1008,Z2340,Z3665,Z1008⟩,⟨Z1227,(R Z2563 u58 58),Z3885,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1498 u89 89) u125 125),Z2659,Z3925⟩,⟨(R u65 Z418 65),Z1787,Z2880,Z4005⟩,⟨Z773,Z2117,(R Z3314 u127 127),(R Z4116 u107 107)⟩,⟨Z1076,Z2373,Z3762,Z1076⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1535,(R u101 Z2736 101),(R Z3946 u12 12)⟩,⟨Z493,Z1869,(R u57 Z2924 57),Z4055⟩,⟨Z811,Z2174,Z3469,Z4134⟩,⟨(R u71 Z1158 71),Z2435,Z3824,(R u71 Z1158 71)⟩⟩,⟨⟨Z190,(R (R Z1604 u91 91) u127 127),Z2784,(R Z3965 u32 32)⟩,⟨Z626,(R u101 Z1936 101),(R Z3179 u58 58),(R Z4072 u32 32)⟩,⟨Z902,Z2264,Z3596,(R Z4153 u115 115)⟩,⟨Z1212,Z2484,Z3873,Z1212⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1726,Z2807,(R Z3985 u20 20)⟩,⟨(R u7 Z713 7),Z2025,(R Z3237 u59 59),Z4096⟩,⟨(R Z1020 u92 92),Z2346,Z3708,(R Z1020 u92 92)⟩,⟨(R u28 (R u26 Z1300 26) 28),Z2579,Z3897,(R u28 (R u26 Z1300 26) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u26 Z1507 26),(R u124 Z2688 124),(R Z3929 u115 115)⟩,⟨(R u26 Z450 26),Z1819,Z2888,(R Z4009 u107 107)⟩,⟨Z790,(R Z2138 u58 58),Z3322,Z4120⟩,⟨Z1123,Z2380,Z3778,Z1123⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1542,Z2757,(R Z3950 u12 12)⟩,⟨Z581,(R u101 Z1891 101),(R u124 (R u123 Z3084 123) 124),Z4059⟩,⟨(R u65 Z843 65),(R Z2193 u59 59),Z3534,(R Z4139 u127 127)⟩,⟨(R u71 Z1167 71),Z2456,Z3829,(R u71 Z1167 71)⟩⟩,⟨⟨Z293,(R Z1655 u92 92),Z2791,Z3970⟩,⟨Z644,(R u101 Z1940 101),(R Z3184 u58 58),(R Z4077 u32 32)⟩,⟨Z917,(R u124 Z2268 124),Z3645,(R Z4158 u115 115)⟩,⟨Z1219,(R u57 Z2493 57),Z3877,Z1219⟩⟩,⟨⟨(R u7 Z343 7),Z1749,Z2815,(R Z3989 u20 20)⟩,⟨(R u7 Z723 7),Z2031,Z3272,Z4103⟩,⟨Z1025,Z2358,Z3715,Z1025⟩,⟨(R u28 (R u27 Z1347 27) 28),(R (R Z2591 u113 113) u122 122),Z3902,(R u28 (R u27 Z1347 27) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u26 Z1517 26),(R u124 Z2693 124),Z3935⟩,⟨Z470,Z1843,Z2904,Z4013⟩,⟨Z797,(R Z2143 u58 58),Z3335,Z4124⟩,⟨Z1127,Z2385,Z3784,Z1127⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1553,Z2766,(R Z3954 u12 12)⟩,⟨(R Z593 u92 92),(R u101 Z1899 101),(R u57 Z3106 57),(R Z4064 u127 127)⟩,⟨(R u26 Z873 26),Z2223,Z3566,(R Z4143 u107 107)⟩,⟨(R u71 Z1175 71),Z2465,Z3837,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z314 7),(R u37 (R u1 Z1672 1) 37),Z2795,Z3974⟩,⟨Z693,(R u37 (R u7 Z1973 7) 37),(R (R Z3207 u122 122) u125 125),(R Z4088 u107 107)⟩,⟨Z944,(R u101 Z2311 101),Z3654,(R Z4164 u127 127)⟩,⟨Z1223,Z2541,Z3881,Z1223⟩⟩,⟨⟨(R u71 Z365 71),Z1753,(R (R Z2853 u115 115) u127 127),(R Z3993 u20 20)⟩,⟨(R u71 Z739 71),Z2059,(R u124 Z3303 124),Z4107⟩,⟨Z1051,Z2365,Z3722,Z1051⟩,⟨(R Z1468 u25 25),(R Z2616 u59 59),(R Z3910 u32 32),(R Z1468 u25 25)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1495 u89 89) u125 125),Z2648,Z3922⟩,⟨(R u71 Z370 71),Z1761,Z2863,Z4001⟩,⟨(R u71 Z751 71),(R u57 Z2074 57),(R u124 Z3308 124),(R Z4113 u127 127)⟩,⟨Z1067,Z2370,Z3759,Z1067⟩⟩,⟨⟨(R u65 Z71 65),Z1529,(R u37 Z2716 37),(R Z3941 u12 12)⟩,⟨Z484,Z1863,Z2910,Z4052⟩,⟨Z804,(R (R Z2166 u105 105) u122 122),Z3384,(R Z4131 u127 127)⟩,⟨(R u7 Z1139 7),Z2401,Z3792,(R u7 Z1139 7)⟩⟩,⟨⟨Z186,(R u27 Z1572 27),Z2780,(R Z3960 u20 20)⟩,⟨Z599,(R u101 Z1932 101),(R u57 Z3123 57),(R Z4069 u32 32)⟩,⟨Z891,(R u124 Z2261 124),Z3577,Z4149⟩,⟨(R (R Z1203 u20 20) u32 32),Z2481,Z3861,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u71 Z327 71),Z1712,Z2803,(R Z3980 u20 20)⟩,⟨Z702,(R u101 (R u71 Z2000 71) 101),(R Z3233 u59 59),(R Z4093 u115 115)⟩,⟨Z1015,Z2341,Z3670,Z1015⟩,⟨Z1228,(R Z2565 u58 58),Z3886,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1500,(R u124 Z2684 124),Z3926⟩,⟨(R u65 Z424 65),Z1788,Z2881,Z4006⟩,⟨(R (R Z779 u12 12) u32 32),Z2121,Z3317,(R Z4117 u107 107)⟩,⟨Z1102,Z2374,Z3763,Z1102⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1536,(R (R Z2748 u113 113) u125 125),(R Z3947 u12 12)⟩,⟨(R u27 Z509 27),Z1870,(R u57 Z2926 57),Z4056⟩,⟨(R u1 Z817 1),Z2181,Z3488,(R Z4135 u115 115)⟩,⟨(R u71 Z1161 71),Z2437,Z3826,(R u71 Z1161 71)⟩⟩,⟨⟨Z263,(R (R Z1605 u91 91) u127 127),Z2786,Z3967⟩,⟨Z628,(R u101 Z1937 101),(R Z3180 u58 58),(R Z4073 u32 32)⟩,⟨Z903,(R u124 Z2265 124),Z3613,Z4154⟩,⟨Z1213,Z2486,Z3874,Z1213⟩⟩,⟨⟨(R u7 Z339 7),Z1727,Z2808,(R Z3986 u20 20)⟩,⟨(R u7 Z714 7),Z2028,Z3264,Z4099⟩,⟨(R Z1021 u92 92),Z2348,Z3710,(R Z1021 u92 92)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z2586,Z3898,(R u28 (R u26 Z1302 26) 28)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1508,Z2689,(R Z3930 u115 115)⟩,⟨(R u26 Z459 26),Z1839,Z2893,Z4010⟩,⟨Z794,(R Z2140 u58 58),Z3325,Z4121⟩,⟨Z1124,Z2381,Z3780,Z1124⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1546,Z2758,(R Z3951 u12 12)⟩,⟨Z583,(R u101 Z1892 101),(R u124 (R u123 Z3086 123) 124),(R Z4060 u115 115)⟩,⟨(R u65 Z849 65),(R Z2194 u59 59),Z3545,(R Z4140 u107 107)⟩,⟨(R u71 Z1169 71),Z2458,Z3830,(R u71 Z1169 71)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1657 u92 92),Z2792,Z3971⟩,⟨(R Z647 u69 69),(R u101 Z1941 101),Z3204,(R (R Z4078 u32 32) u127 127)⟩,⟨(R u27 Z932 27),(R u124 Z2269 124),Z3651,(R Z4160 u115 115)⟩,⟨Z1220,(R u57 Z2497 57),Z3878,Z1220⟩⟩,⟨⟨(R u7 Z344 7),Z1750,Z2817,(R Z3990 u20 20)⟩,⟨(R u7 Z725 7),Z2034,Z3278,Z4104⟩,⟨Z1028,Z2359,Z3716,Z1028⟩,⟨(R u28 (R u27 Z1349 27) 28),Z2597,Z3907,(R u28 (R u27 Z1349 27) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u26 Z1518 26),(R Z2696 u115 115),(R Z3937 u127 127)⟩,⟨Z473,Z1856,Z2905,Z4015⟩,⟨Z798,Z2154,Z3337,Z4125⟩,⟨Z1128,Z2388,Z3786,Z1128⟩⟩,⟨⟨Z181,(R u27 Z1566 27),Z2768,(R (R Z3955 u12 12) u115 115)⟩,⟨(R Z595 u92 92),(R u101 Z1901 101),(R u57 Z3112 57),(R Z4065 u32 32)⟩,⟨(R u26 Z881 26),Z2224,Z3568,(R Z4145 u107 107)⟩,⟨Z1177,Z2469,Z3839,Z1177⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u1 Z1677 1) 37),Z2796,(R Z3975 u115 115)⟩,⟨Z697,(R u37 (R u7 Z1974 7) 37),(R Z3208 u125 125),Z4089⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z2325 u105 105) u125 125),Z3656,(R Z4167 u127 127)⟩,⟨Z1224,Z2548,Z3882,Z1224⟩⟩,⟨⟨(R u71 Z366 71),Z1754,(R (R Z2857 u115 115) u127 127),(R (R Z3994 u20 20) u115 115)⟩,⟨(R u71 Z742 71),Z2060,Z3304,Z4108⟩,⟨Z1054,Z2366,Z3724,Z1054⟩,⟨(R Z1469 u25 25),(R Z2618 u59 59),Z3914,(R Z1469 u25 25)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1496 u89 89) u125 125),Z2650,(R Z3923 u107 107)⟩,⟨Z387,Z1763,Z2869,(R Z4002 u32 32)⟩,⟨Z758,(R u57 Z2076 57),(R u124 Z3309 124),Z4114⟩,⟨(R Z1072 u69 69),Z2371,Z3760,(R Z1072 u69 69)⟩⟩,⟨⟨Z87,Z1530,Z2722,(R Z3944 u12 12)⟩,⟨(R Z487 u90 90),Z1865,Z2911,Z4053⟩,⟨Z806,(R (R Z2167 u105 105) u122 122),Z3385,(R Z4132 u107 107)⟩,⟨(R u7 Z1146 7),Z2406,Z3803,(R u7 Z1146 7)⟩⟩,⟨⟨Z187,Z1581,Z2781,Z3961⟩,⟨Z605,(R u101 Z1933 101),(R u57 Z3124 57),(R Z4070 u32 32)⟩,⟨Z894,Z2262,Z3589,Z4151⟩,⟨Z1209,Z2482,Z3866,Z1209⟩⟩,⟨⟨(R u71 Z330 71),Z1723,Z2804,(R Z3983 u20 20)⟩,⟨Z704,Z2011,(R Z3234 u59 59),(R Z4094 u115 115)⟩,⟨(R Z1017 u92 92),Z2342,Z3689,(R Z1017 u92 92)⟩,⟨Z1231,(R Z2566 u58 58),(R Z3895 u12 12),Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u26 Z1505 26),Z2686,Z3927⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1817 u107 107) u115 115),Z2884,Z4007⟩,⟨Z785,Z2124,Z3319,Z4118⟩,⟨Z1109,Z2375,Z3775,Z1109⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1540,Z2753,(R Z3948 u12 12)⟩,⟨Z520,(R u37 (R Z1888 u5 5) 37),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),(R Z4057 u107 107)⟩,⟨(R u1 Z823 1),Z2183,Z3505,Z4136⟩,⟨(R u71 Z1163 71),Z2440,Z3827,(R u71 Z1163 71)⟩⟩,⟨⟨Z287,(R Z1653 u92 92),Z2788,Z3968⟩,⟨Z631,(R u101 Z1938 101),(R Z3181 u58 58),(R (R Z4074 u32 32) u115 115)⟩,⟨Z906,(R u124 Z2266 124),Z3620,Z4156⟩,⟨Z1215,Z2487,Z3875,Z1215⟩⟩,⟨⟨(R u7 Z341 7),Z1728,Z2811,(R Z3987 u20 20)⟩,⟨(R u7 Z720 7),Z2029,Z3266,(R Z4101 u127 127)⟩,⟨(R Z1022 u92 92),Z2349,Z3712,(R Z1022 u92 92)⟩,⟨(R (R u26 (R Z1313 u25 25) 26) u58 58),(R (R Z2588 u113 113) u122 122),(R Z3899 u20 20),(R (R u26 (R Z1313 u25 25) 26) u58 58)⟩⟩⟩,⟨⟨⟨Z35,Z1509,(R u124 Z2690 124),Z3931⟩,⟨(R u26 Z460 26),Z1841,Z2897,Z4011⟩,⟨Z795,(R Z2141 u58 58),Z3327,(R Z4122 u115 115)⟩,⟨Z1125,Z2382,Z3782,Z1125⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1551 u90 90),Z2764,(R (R Z3952 u12 12) u107 107)⟩,⟨Z587,(R u101 Z1896 101),(R u124 Z3095 124),Z4061⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2195 u59 59),Z3546,(R Z4141 u107 107)⟩,⟨(R u71 Z1172 71),Z2460,Z3833,(R u71 Z1172 71)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1658 u92 92),Z2793,(R Z3972 u107 107)⟩,⟨(R Z651 u69 69),(R u37 (R u7 Z1962 7) 37),(R (R Z3205 u122 122) u125 125),Z4080⟩,⟨(R u27 Z935 27),Z2276,Z3652,(R (R Z4161 u115 115) u127 127)⟩,⟨Z1221,(R u57 Z2499 57),Z3879,Z1221⟩⟩,⟨⟨(R u71 Z361 71),Z1751,Z2824,(R (R Z3991 u20 20) u107 107)⟩,⟨(R u71 Z733 71),Z2055,(R u124 Z3301 124),Z4105⟩,⟨Z1032,Z2361,Z3718,Z1032⟩,⟨(R (R u27 (R Z1367 u25 25) 27) u59 59),Z2606,Z3908,(R (R u27 (R Z1367 u25 25) 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u26 Z1519 26),Z2700,(R Z3938 u127 127)⟩,⟨Z477,Z1859,Z2906,(R Z4016 u127 127)⟩,⟨Z800,Z2161,Z3339,Z4128⟩,⟨Z1129,Z2389,Z3787,Z1129⟩⟩,⟨⟨Z182,Z1568,Z2770,(R Z3956 u12 12)⟩,⟨(R Z596 u92 92),(R u101 (R Z1904 u69 69) 101),(R u57 Z3116 57),(R Z4066 u32 32)⟩,⟨(R u26 Z882 26),Z2225,Z3569,(R (R Z4146 u107 107) u127 127)⟩,⟨Z1182,Z2472,Z3840,Z1182⟩⟩,⟨⟨(R u71 Z319 71),(R u37 (R u1 Z1678 1) 37),Z2797,Z3976⟩,⟨Z699,(R u101 (R u71 Z1988 71) 101),(R (R Z3209 u122 122) u125 125),Z4090⟩,⟨Z997,Z2329,Z3658,Z997⟩,⟨Z1225,Z2560,Z3883,Z1225⟩⟩,⟨⟨(R u71 Z367 71),Z1755,(R (R Z2858 u115 115) u127 127),(R Z3995 u20 20)⟩,⟨(R u71 Z745 71),Z2061,Z3305,(R Z4109 u115 115)⟩,⟨Z1056,Z2367,Z3752,Z1056⟩,⟨(R Z1470 u25 25),(R Z2619 u59 59),Z3916,(R Z1470 u25 25)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
