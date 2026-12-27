import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11543085063) (lf 286725) (lf 286725)) (lf 1368201) (lf 15906513101) (lf 9298240007368016167084)) (node (node (lf 1302673) (lf 98967589650476) (lf 1302673) (lf 1302673)) (lf 3557187619) (lf 9076798002144061472918) (lf 860249)) (node (node (lf 47830433718291) (lf 16107044928) (lf 47830433718291) (lf 47830433718291)) (lf 68723839311931) (lf 1826911) (lf 3522821)) (node (node (lf 35736342749209) (lf 139653010145376) (lf 35736342749209) (lf 35736342749209)) (lf 46734143692805) (lf 108203214782563297027211302) (lf 3195211))) (node (node (node (lf 1409359877) (lf 14362001415) (lf 1409359877) (lf 1409359877)) (lf 1053937981860438178) (lf 53331750395977) (lf 8855513644349823500462)) (node (node (lf 14026940553) (lf 100067638165556) (lf 14026940553) (lf 14026940553)) (lf 6863008549520194945170) (lf 48933972287513) (lf 16846250171)) (node (node (lf 7896026205551489900678) (lf 16107044931) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 68723570745373) (lf 140202699579551) (lf 3227927)) (node (lf 1335331) (lf 8412670172895966150788) (lf 128108608659657) (lf 3490135))) (node (node (node (lf 581639) (lf 102264782405656) (lf 581639) (lf 581639)) (lf 8707709974640019669132) (lf 6107619411) (lf 1007715)) (node (node (lf 46730922074131) (lf 13087719478) (lf 46730922074131) (lf 46730922074131)) (lf 11437512784544503578646) (lf 977398781112287384) (lf 1148555360443678910)) (node (node (lf 102815008792731) (lf 14227767375) (lf 102815008792731) (lf 102815008792731)) (lf 35738356211743) (lf 7181492323) (lf 3178789)) (node (lf 55528357404677) (lf 99135754527527676485861384) (lf 16846266603) (lf 3359079))) (node (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 1531272257522401300) (lf 1728691)) (node (node (lf 117108525670547) (lf 123157785346106) (lf 117108525670547) (lf 117108525670547)) (lf 94905178124558541550600218) (lf 14698586269) (lf 925761)) (node (node (lf 1302559) (lf 123159530176596) (lf 1302559) (lf 1302559)) (lf 4362592289) (lf 13134568224772871192612) (lf 3522871)) (node (lf 8412526040113556504708) (lf 1695949) (lf 132507057873125) (lf 3408249)))) (node (node (node (node (lf 1106053) (lf 12214919222) (lf 1106053) (lf 1106053)) (lf 1044931881714614408) (lf 13758931085) (lf 1957999)) (node (node (lf 1433759) (lf 11543273516) (lf 1433759) (lf 1433759)) (lf 3691405331) (lf 48934106603593) (lf 8389615707)) (node (node (lf 47832446984211) (lf 13423370312) (lf 47832446984211) (lf 47832446984211)) (lf 33539064438813) (lf 69825498701855) (lf 3211529)) (node (node (lf 35736342700049) (lf 139653278580836) (lf 35736342700049) (lf 35736342700049)) (lf 97926090784102505085681668) (lf 9076843046387410583718) (lf 3178833))) (node (node (node (lf 4630683653) (lf 15301640199) (lf 4630683653) (lf 4630683653)) (lf 59926672416811) (lf 132506252353741) (lf 132507192107241)) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (lf 1387137825643986964) (lf 6510288921) (lf 8389500989)) (node (node (lf 10330573015638421454856) (lf 17046683715) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103916399599773) (lf 1843297) (lf 3424537)) (node (lf 11476967587) (lf 98531217785703672605851654) (lf 15638257865) (lf 3211615))) (node (node (node (lf 1630343) (lf 109961363914776) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 14295916691) (lf 811059)) (node (node (lf 15944596496389) (lf 117659958689846) (lf 15944596496389) (lf 15944596496389)) (lf 105015642841255) (lf 6376087579) (lf 9408965512754617893054)) (node (node (lf 981871590655615122) (lf 15033172047) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705583) (lf 15369789603) (lf 3309867)) (node (lf 12148056227) (lf 128107668906183) (lf 15772442795) (lf 3162479))) (node (node (node (lf 9887797121270329483268) (lf 13087506460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605713) (lf 52232641470487) (lf 974951)) (node (node (lf 117108257235077) (lf 138550948364346) (lf 117108257235077) (lf 117108257235077)) (lf 105015911276699) (lf 15101239453) (lf 3187075)) (node (node (lf 6375596055) (lf 138552693194836) (lf 6375596055) (lf 6375596055)) (lf 565315) (lf 1062977070778040484) (lf 3277119)) (node (lf 10846928735012479320070) (lf 1794255) (lf 130307900350637) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 1105987) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 647239) (lf 140203907735787)) (node (node (lf 1187857) (lf 116559775957036) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 53332287348761) (lf 8255135803)) (node (node (lf 87421443301523) (lf 14228676692) (lf 87421443301523) (lf 87421443301523)) (lf 35738221977629) (lf 105785658228184424664121374) (lf 3211535)) (node (node (lf 123705863954589) (lf 138554572243056) (lf 123705863954589) (lf 123705863954589)) (lf 125908377215173) (lf 7047274597) (lf 3391829))) (node (node (node (lf 11074117765) (lf 16912449543) (lf 11074117765) (lf 11074117765)) (lf 59926403915789) (lf 123709085524113) (lf 1085498367919587536)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 103915996995749) (lf 119311441764505) (lf 139105000063164)) (node (node (lf 10805780617) (lf 116561655005256) (lf 10805780617) (lf 10805780617)) (lf 139100905971885) (lf 123710025179345) (lf 3244315)) (node (lf 15235113123) (lf 8486466157489704943750) (lf 16175145161) (lf 3342687))) (node (node (node (lf 9739988966106397196292) (lf 123155503644696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449600047) (lf 8043744303020015894674) (lf 2023651)) (node (node (lf 46730922074117) (lf 138550679928886) (lf 46730922074117) (lf 46730922074117)) (lf 1499289) (lf 2056411) (lf 1040481)) (node (node (lf 85835946946058649289785356) (lf 15436734566) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 140200551866551) (lf 8634112179769926238370) (lf 3424565)) (node (lf 12148121765) (lf 8560226109437932765320) (lf 59930565189677) (lf 3309935))) (node (node (node (lf 95118293049477) (lf 116558702215196) (lf 95118293049477) (lf 95118293049477)) (lf 16174686383) (lf 103367511432038939215052822) (lf 7986798647)) (node (node (lf 117110136348821) (lf 13422362688) (lf 117110136348821) (lf 117110136348821)) (lf 9224227824150620029082) (lf 16980287693) (lf 3260675)) (node (node (lf 10671579287) (lf 126458199326806) (lf 10671579287) (lf 10671579287)) (lf 1614019) (lf 1062977070777794724) (lf 3522881)) (node (lf 12282355879) (lf 1925339) (lf 132507057823917) (lf 3391869)))) (node (node (node (node (lf 1597603) (lf 647175) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 1695943) (lf 140203907735727)) (node (node (lf 5435957257) (lf 126455380754476) (lf 5435957257) (lf 5435957257)) (lf 12282388643) (lf 53332287332425) (lf 16980598971)) (node (node (lf 118209782145171) (lf 15033983072) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311901) (lf 140202833862871) (lf 3326223)) (node (lf 123705863938193) (lf 125907840311429) (lf 7584161893) (lf 3539285))) (node (node (node (lf 13221798021) (lf 85772107743256) (lf 13221798021) (lf 13221798021)) (lf 6936768500368374268044) (lf 1728595) (lf 1085497268139327664)) (node (node (lf 7748434236364146507923) (lf 138550545711156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 30239992635415) (lf 123709622493385) (lf 140204310388959)) (node (node (lf 32437539397651) (lf 126457259802696) (lf 32437539397651) (lf 32437539397651)) (lf 1135011022027194524) (lf 1859683) (lf 3522845)) (node (lf 55528357404707) (lf 57729259970569) (lf 8255299691) (lf 3391845))) (node (node (node (lf 13490004101) (lf 138548666662936) (lf 13490004101) (lf 13490004101)) (lf 11745452199) (lf 1531272257522516036) (lf 2056403)) (node (node (lf 46732801122309) (lf 109963645616186) (lf 46732801122309) (lf 46732801122309)) (lf 34638576050203) (lf 15101288661) (lf 1024097)) (node (node (lf 10478020867438799912972) (lf 16913129596) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 140200551833759) (lf 59930430971973) (lf 3359031)) (node (lf 15369412773) (lf 647245) (lf 68726792429645) (lf 3391859))) (node (node (node (lf 385055) (lf 126454307012636) (lf 385055) (lf 385055)) (lf 16174686353) (lf 9076798002144061571270) (lf 17114783927)) (node (node (lf 7822230220957683957892) (lf 14362001472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1548349) (lf 1008926177527169180) (lf 3350935)) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (lf 1613893) (lf 56631493189671) (lf 3342663)) (node (lf 127005875364007) (lf 7315497029) (lf 139104127590605) (lf 10200743943))))) (node (node (node (node (node (lf 286727) (lf 11543830572) (lf 286727) (lf 286727)) (lf 1908903) (lf 14027432077) (lf 8855504637150434525356)) (node (node (lf 1433745) (lf 100067101294636) (lf 1433745) (lf 1433745)) (lf 3557187603) (lf 9076798001593970114710) (lf 206716105719896)) (node (node (lf 30238650343447) (lf 16912449600) (lf 30238650343447) (lf 30238650343447)) (lf 33539064504365) (lf 53332690034775) (lf 3547567)) (node (node (lf 18143888220177) (lf 126459138850916) (lf 18143888220177) (lf 18143888220177)) (lf 55530236715013) (lf 9076870068535266394310) (lf 3244363))) (node (node (node (lf 2483101701) (lf 14362402902) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430763) (lf 53331750363153) (lf 9372022478413690945710)) (node (node (lf 11879587985) (lf 102266661453876) (lf 11879587985) (lf 11879587985)) (lf 1482805) (lf 5973385241) (lf 16846119099)) (node (node (lf 1253401) (lf 16107724912) (lf 1253401) (lf 1253401)) (lf 103916399665325) (lf 8265145767599913156766) (lf 3277079)) (node (lf 2617548835) (lf 1630279) (lf 15638257893) (lf 3539287))) (node (node (node (lf 1122439) (lf 10201071640) (lf 1122439) (lf 1122439)) (lf 8707709976289488437388) (lf 5839151123) (lf 1007699)) (node (node (lf 29139004465171) (lf 109963377180726) (lf 29139004465171) (lf 29139004465171)) (lf 11437512780695877238806) (lf 1008925627771322520) (lf 1148555360443547838)) (node (node (lf 102814874558611) (lf 14228774996) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956087) (lf 6913024035) (lf 3211559)) (node (lf 55528894275589) (lf 114912455614661) (lf 15906726059) (lf 3408231))) (node (node (node (lf 24740957921293) (lf 102265050841116) (lf 24740957921293) (lf 24740957921293)) (lf 16040583343) (lf 14295916741) (lf 1126035161941164210)) (node (node (lf 117110136283283) (lf 125356808634426) (lf 117110136283283) (lf 117110136283283)) (lf 94905178115550791936065562) (lf 16980336797) (lf 794689)) (node (node (lf 4228128799) (lf 125358553464916) (lf 4228128799) (lf 4228128799)) (lf 4362575905) (lf 13134568226422339960868) (lf 3359035)) (node (lf 1368103) (lf 1679555) (lf 139104396091627) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 12483354682) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 1941709) (lf 62129856897071)) (node (node (lf 1695903) (lf 13087637548) (lf 1695903) (lf 1695903)) (lf 3959840803) (lf 5973401685) (lf 8389615675)) (node (node (lf 47832447049751) (lf 647235) (lf 47832447049751) (lf 47832447049751)) (lf 68723570860077) (lf 69825364451415) (lf 3227913)) (node (node (lf 53328528744465) (lf 131956831289446) (lf 53328528744465) (lf 53328528744465)) (lf 97926681079912863791333380) (lf 9076870068535266164902) (lf 3211601))) (node (node (node (lf 4630814725) (lf 15301927012) (lf 4630814725) (lf 4630814725)) (lf 26941055082509) (lf 123709085556881) (lf 132507192107217)) (node (node (lf 1543675923) (lf 12080242740) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 5973286937) (lf 1711436586065690684)) (node (node (lf 10330573015638421438472) (lf 17047249022) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 139100906021037) (lf 12986944728738332016672) (lf 3490073)) (node (lf 11476983971) (lf 127008023060679) (lf 132506789388489) (lf 3244383))) (node (node (node (lf 1122313) (lf 10201194520) (lf 1122313) (lf 1122313)) (lf 3154468903) (lf 14698602707) (lf 679987)) (node (node (lf 29139004497941) (lf 123157516910646) (lf 29139004497941) (lf 29139004497941)) (lf 105015642841239) (lf 12765696389844703002650) (lf 1040509)) (node (node (lf 981886983952621714) (lf 15034081376) (lf 981886983952621714) (lf 981886983952621714)) (lf 96114251527134608856825886) (lf 15772475619) (lf 3522861)) (node (lf 15369281699) (lf 114912455598217) (lf 9224444023324234498218) (lf 3211631))) (node (node (node (lf 86321394720901) (lf 109961632350236) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446957) (lf 103367511432038939215151174) (lf 974935)) (node (node (lf 117110136316053) (lf 139650460008506) (lf 117110136316053) (lf 117110136316053)) (lf 102816351084699) (lf 16980385997) (lf 3195139)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 581699) (lf 8707908163813707907236) (lf 3375425)) (node (lf 10847144907794593103878) (lf 1925327) (lf 139104127639725) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 1597575) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 778319) (lf 132507192090799)) (node (node (lf 1140957193) (lf 117659287601196) (lf 1140957193) (lf 1140957193)) (lf 12148170915) (lf 5973401673) (lf 17114833147)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311925) (lf 105785658223678075989245982) (lf 3244303)) (node (node (lf 123705863954585) (lf 139654083887216) (lf 123705863954585) (lf 123705863954585)) (lf 117111478853765) (lf 57731273498697) (lf 3424597))) (node (node (node (lf 13221601413) (lf 16912539772) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307651596) (lf 132505178546321) (lf 1085498367919587504)) (node (node (lf 12013707411) (lf 123157382692916) (lf 12013707411) (lf 12013707411)) (lf 12685058213) (lf 123709622509769) (lf 2089087)) (node (node (lf 7969714099905612644488) (lf 117661166649416) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905971869) (lf 15101272273) (lf 3277083)) (node (lf 8338730055520019054755) (lf 1646665) (lf 1925227) (lf 3490145))) (node (node (node (lf 9740205138888510980100) (lf 125354526933016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702699) (lf 1744981) (lf 2023635)) (node (node (lf 46732801155093) (lf 139650191573046) (lf 46732801155093) (lf 46732801155093)) (lf 1482905) (lf 1794203) (lf 1040449)) (node (node (lf 10478020867438799962132) (lf 16107044943) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 140200551866543) (lf 1876069) (lf 3473717)) (node (lf 11611185285) (lf 8560262138234951729288) (lf 68726792478765) (lf 3342703))) (node (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (lf 11879686289) (lf 122609976631495) (lf 7986667575)) (node (node (lf 117110136283269) (lf 647232) (lf 117110136283269) (lf 117110136283269)) (lf 9224227824150619963546) (lf 14295867549) (lf 3285391)) (node (node (lf 12819095707) (lf 131955757547606) (lf 12819095707) (lf 12819095707)) (lf 1630403) (lf 1892455) (lf 3547567)) (node (lf 15503581351) (lf 1053962173398220994) (lf 139104396091597) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 1105999) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167038635) (lf 1827023) (lf 140203773485287)) (node (node (lf 5436088337) (lf 131952938975276) (lf 5436088337) (lf 5436088337)) (lf 12282388627) (lf 6510288981) (lf 17114816747)) (node (node (lf 118209782210711) (lf 15301640259) (lf 118209782210711) (lf 118209782210711)) (lf 33538661785629) (lf 123710025162911) (lf 3522835)) (node (lf 123705863905425) (lf 125908377182341) (lf 7047258185) (lf 3359063))) (node (node (node (lf 73735) (lf 94568200896536) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 5839167571) (lf 974947)) (node (node (lf 1220629) (lf 139650057355316) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 123709622493337) (lf 140204310388927)) (node (node (lf 50031738724379) (lf 131954818023496) (lf 50031738724379) (lf 50031738724379)) (lf 1564735) (lf 6913040483) (lf 3490079)) (node (lf 55528894275619) (lf 99135754527527676485877828) (lf 7449960491) (lf 3457381))) (node (node (node (lf 110511187435657) (lf 139648178307096) (lf 110511187435657) (lf 110511187435657)) (lf 12819226795) (lf 1531272257522515988) (lf 2056371)) (node (node (lf 83418980840616371454885892) (lf 13893058618) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 94902964506261946789871642) (lf 16980386011) (lf 1024065)) (node (node (lf 10537361557) (lf 17046683727) (lf 10537361557) (lf 10537361557)) (lf 860289795624386718) (lf 13134568226422340206660) (lf 3408183)) (node (lf 15369281669) (lf 745551) (lf 68726792429613) (lf 3539315))) (node (node (node (lf 647199) (lf 131951865233436) (lf 647199) (lf 647199)) (lf 1466419) (lf 8191327264458147414166) (lf 16577781975)) (node (node (lf 7822230220957885309060) (lf 15033172032) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35738222026805) (lf 1135030266031145116) (lf 3416479)) (node (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (lf 46734412161093) (lf 108203214782563847118798918) (lf 3408201)) (node (lf 8486322024707295297670) (lf 5167947789) (lf 139104127590573) (lf 10201653272))))) (node (node (node (node (node (lf 286739) (lf 12080701492) (lf 286739) (lf 286739)) (lf 1450149) (lf 1679557) (lf 9298226494919463764140)) (node (node (lf 1302663) (lf 102266124582956) (lf 1302663) (lf 1302663)) (lf 3959873587) (lf 1777753) (lf 2056315)) (node (node (lf 47830836387863) (lf 17046683712) (lf 47830836387863) (lf 47830836387863)) (lf 33539064504349) (lf 69825498701915) (lf 3383707)) (node (node (lf 35736342732825) (lf 131956697071716) (lf 35736342732825) (lf 35736342732825)) (lf 55531042086981) (lf 9076870068535266394278) (lf 3260747))) (node (node (node (lf 4630585349) (lf 15033171975) (lf 4630585349) (lf 4630585349)) (lf 1053944579064422562) (lf 101553901350691461298487312) (lf 1974385)) (node (node (lf 14027202705) (lf 12080119860) (lf 14027202705) (lf 14027202705)) (lf 1387141674136125476) (lf 6510288969) (lf 2072701)) (node (node (lf 10330573015638421454868) (lf 16912449603) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103916399665309) (lf 9371954918371161129118) (lf 3375385)) (node (lf 6644129827) (lf 56630687899719) (lf 132506789404873) (lf 3359067))) (node (node (node (lf 1237127) (lf 10201096216) (lf 1237127) (lf 1237127)) (lf 3288719403) (lf 14430150867) (lf 1007667)) (node (node (lf 46731190509587) (lf 13893025846) (lf 46731190509587) (lf 46731190509587)) (lf 11437512784544503480342) (lf 1794139) (lf 1148555359906676926)) (node (node (lf 120409073885339) (lf 14362001487) (lf 120409073885339) (lf 120409073885339)) (lf 34638576148527) (lf 15504023779) (lf 3227943)) (node (lf 10773348923200854310916) (lf 119311039013063) (lf 16040943843) (lf 3457383))) (node (node (node (lf 24740957888517) (lf 10469507100) (lf 24740957888517) (lf 24740957888517)) (lf 1450033) (lf 972894631594852500) (lf 2023543)) (node (node (lf 86321931657349) (lf 126456320278586) (lf 86321931657349) (lf 86321931657349)) (lf 105016045559987) (lf 15101239501) (lf 7584096321)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (lf 11806208975238779502624) (lf 130307497681093) (lf 3391803)) (node (lf 56628540137507) (lf 1794253) (lf 132507057873069) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 524295) (lf 1335429) (lf 1335429)) (lf 32438747504683) (lf 1679501) (lf 110621361578709332567638062)) (node (node (lf 1695919) (lf 109962706092076) (lf 1695919) (lf 1695919)) (lf 3959840787) (lf 48934106603545) (lf 8523833403)) (node (node (lf 84023517438318590189256710) (lf 1597519) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570860061) (lf 52232909938719) (lf 3244301)) (node (node (lf 53330676293657) (lf 138553901154406) (lf 53330676293657) (lf 53330676293657)) (lf 125907840344261) (lf 9076870067985174806694) (lf 3244369))) (node (node (node (lf 78582687194285503361908741) (lf 15436144742) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 59926672416805) (lf 132505178579089) (lf 132507192107185)) (node (node (lf 1812127763) (lf 13893009460) (lf 1812127763) (lf 1812127763)) (lf 1387141674136010772) (lf 123709622509781) (lf 16980598973)) (node (node (lf 10268893333) (lf 13422420040) (lf 10268893333) (lf 10268893333)) (lf 139100906021021) (lf 15101321433) (lf 3522841)) (node (lf 15235080355) (lf 7896134315035445444742) (lf 16175145189) (lf 3277151))) (node (node (node (lf 40133852209157) (lf 116558433779736) (lf 40133852209157) (lf 40133852209157)) (lf 4228243495) (lf 14430134419) (lf 13651140118577370775602)) (node (node (lf 46731190542357) (lf 126456051843126) (lf 46731190542357) (lf 46731190542357)) (lf 9076653868811560468630) (lf 1827035) (lf 8523849793)) (node (node (lf 1286173) (lf 15301640271) (lf 1286173) (lf 1286173)) (lf 105015911309487) (lf 15504007331) (lf 3375413)) (node (lf 125905692565667) (lf 8560262142083443769540) (lf 1941613) (lf 3244399))) (node (node (node (lf 95117487743109) (lf 10469629980) (lf 95117487743109) (lf 95117487743109)) (lf 11879702701) (lf 103367511432038939215151126) (lf 974903)) (node (node (lf 99516339626117) (lf 548928) (lf 99516339626117) (lf 99516339626117)) (lf 7010609527555859234970) (lf 15101173917) (lf 3227907)) (node (node (lf 86441664369572614550798358) (lf 123159664394326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 680003) (lf 1044961022799544484) (lf 3408193)) (node (lf 12282290339) (lf 1794243) (lf 139104396091621) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 13422362631) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 909391) (lf 140203907735783)) (node (node (lf 2214731785) (lf 123156845821996) (lf 2214731785) (lf 2214731785)) (lf 12148170899) (lf 48934106505241) (lf 16980599019)) (node (node (lf 118208171548823) (lf 14362894422) (lf 118208171548823) (lf 118208171548823)) (lf 35738221912093) (lf 123710025195735) (lf 3260687)) (node (node (lf 88521223381137) (lf 139654889193596) (lf 88521223381137) (lf 88521223381137)) (lf 125907571875973) (lf 7584161895) (lf 3473749))) (node (node (node (lf 11074183301) (lf 17046683655) (lf 11074183301) (lf 11074183301)) (lf 103915728511147) (lf 132506252353681) (lf 1085498367919390896)) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (lf 846776247694688404) (lf 123709622509721) (lf 69826438225983)) (node (node (lf 1269787) (lf 123158724870216) (lf 1269787) (lf 1269787)) (lf 139100905906333) (lf 15101272225) (lf 3391773)) (node (lf 1351717) (lf 40136939708425) (lf 7449976939) (lf 3514795))) (node (node (node (lf 9731907717) (lf 126454038577176) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 46734814781461) (lf 2023603)) (node (node (lf 46731190509573) (lf 12482773050) (lf 46731190509573) (lf 46731190509573)) (lf 12215287960) (lf 14967070875) (lf 8523620417)) (node (node (lf 10478020867438799962124) (lf 16107823216) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 140200551866527) (lf 59930162520101) (lf 3506485)) (node (lf 15369347237) (lf 8560262142083443769480) (lf 62129722662957) (lf 3482023))) (node (node (node (lf 918820095555379332) (lf 123155772080156) (lf 918820095555379332) (lf 918820095555379332)) (lf 16174686381) (lf 135804653068487) (lf 17114783975)) (node (node (lf 6641530511650192507012) (lf 1695808) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9224218816401005428890) (lf 16980287645) (lf 3293443)) (node (node (lf 14966579355) (lf 138552827412566) (lf 14966579355) (lf 14966579355)) (lf 1728707) (lf 57731273482311) (lf 3178821)) (node (lf 15503646887) (lf 1679437) (lf 139104396091565) (lf 3441021)))) (node (node (node (node (lf 1089541) (lf 1695879) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 1958095) (lf 140203773485231)) (node (node (lf 14026940557) (lf 138550008840236) (lf 14026940557) (lf 14026940557)) (lf 12550824099) (lf 53332287332377) (lf 17114816731)) (node (node (lf 6715326495144419672198) (lf 15302418532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723570810925) (lf 140202833862815) (lf 3277077)) (node (lf 1008894837821505688) (lf 7822338331541218279556) (lf 7584161865) (lf 3408215))) (node (node (node (lf 188423) (lf 98966247473176) (lf 188423) (lf 188423)) (lf 8707655931444491223180) (lf 6107603027) (lf 974931)) (node (node (lf 15944596496403) (lf 102266795671606) (lf 15944596496403) (lf 15944596496403)) (lf 11437260579116744491030) (lf 119311307448473) (lf 140203773386943)) (node (node (lf 10404224882845128286226) (lf 138551887888456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738356244535) (lf 7181475939) (lf 3391779)) (node (lf 29140078338053) (lf 99135754527523827993837576) (lf 16040960235) (lf 3506533))) (node (node (node (lf 13490069641) (lf 94568469331996) (lf 13490069641) (lf 13490069641)) (lf 16040452267) (lf 12544182333624451366932) (lf 1859795)) (node (node (lf 117108257235091) (lf 116560715481146) (lf 117108257235091) (lf 117108257235091)) (lf 94905178124558541550665770) (lf 15101288605) (lf 8389402689)) (node (node (lf 10537361549) (lf 17047347326) (lf 10537361549) (lf 10537361549)) (lf 1144019320927797406) (lf 13134568226422340206628) (lf 3473719)) (node (lf 99517413499013) (lf 876623) (lf 59930162339885) (lf 3252619))) (node (node (node (lf 647215) (lf 138548935098396) (lf 647215) (lf 647215)) (lf 3691421747) (lf 9076798002144061571222) (lf 16577781943)) (node (node (lf 1237015) (lf 15301640256) (lf 1237015) (lf 1237015)) (lf 35738222026797) (lf 1135026967093543068) (lf 3449251)) (node (node (lf 1318945) (lf 131956428636256) (lf 1318945) (lf 1318945)) (lf 55530505183301) (lf 108203214782563847118798886) (lf 3490121)) (node (lf 1450151) (lf 14027432133) (lf 130307497500845) (lf 10469212167))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214255623) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1908901) (lf 15906480325) (lf 9298240007367613317292)) (node (node (lf 1433735) (lf 11543248940) (lf 1433735) (lf 1433735)) (lf 3691405347) (lf 53332287348821) (lf 8389615723)) (node (node (lf 47832447000599) (lf 13422362691) (lf 47832447000599) (lf 47832447000599)) (lf 68723570860085) (lf 53332690034719) (lf 3178761)) (node (node (lf 53328528777241) (lf 138553766936676) (lf 53328528777241) (lf 53328528777241)) (lf 55531042021381) (lf 8781695141208057757862) (lf 3342667))) (node (node (node (lf 2483200005) (lf 15033491552) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136125460) (lf 53332287234073) (lf 8389615725)) (node (node (lf 10330573011789929414664) (lf 16913031292) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 139100906021045) (lf 9371950412022486253726) (lf 3408153)) (node (lf 87650737709102135901454371) (lf 98530627489893313900199942) (lf 16175145191) (lf 3490139))) (node (node (node (lf 1368199) (lf 13087473688) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 14698586323) (lf 811091)) (node (node (lf 46732801122323) (lf 116560447045686) (lf 46732801122323) (lf 46732801122323)) (lf 12819292339) (lf 6376087635) (lf 1148553160883421374)) (node (node (lf 102815008776339) (lf 14362992726) (lf 102815008776339) (lf 102815008776339)) (lf 34638576148511) (lf 15772459235) (lf 3309863)) (node (lf 11611185315) (lf 128107132035271) (lf 16040943787) (lf 3539303))) (node (node (node (lf 42334217805837) (lf 10469531676) (lf 42334217805837) (lf 42334217805837)) (lf 35737416622125) (lf 1761367) (lf 1040503)) (node (node (lf 117108525703317) (lf 131953878499386) (lf 117108525703317) (lf 117108525703317)) (lf 105016045559979) (lf 16980386005) (lf 3162371)) (node (node (lf 4228112407) (lf 131955623329876) (lf 4228112407) (lf 4228112407)) (lf 1597507) (lf 1062977070778040516) (lf 3522875)) (node (lf 56628540203047) (lf 1925325) (lf 139104127639781) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 1105984) (lf 1597573) (lf 1597573)) (lf 32438613270563) (lf 663631) (lf 132507192090855)) (node (node (lf 927837191354318982) (lf 13892943916) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282405043) (lf 6510288983) (lf 8255266875)) (node (node (lf 84023517546408279781031942) (lf 14227767363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738221977645) (lf 105784551419033653416149022) (lf 3162383)) (node (node (lf 88521357631641) (lf 139653412798566) (lf 88521357631641) (lf 88521357631641)) (lf 112713432342661) (lf 1908841) (lf 3375445))) (node (node (node (lf 13221568645) (lf 16107233392) (lf 13221568645) (lf 13221568645)) (lf 59927477723173) (lf 132506252353737) (lf 132507192074449)) (node (node (lf 82814444134824463330082835) (lf 116560312827956) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685058227) (lf 119311441764553) (lf 16980484285)) (node (node (lf 10805780631) (lf 13893173320) (lf 10805780631) (lf 10805780631)) (lf 103915996946589) (lf 15101321425) (lf 3195163)) (node (lf 12013887651) (lf 8486430125394151096454) (lf 15638241481) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 117657945423896) (lf 40133852274697) (lf 40133852274697)) (lf 7449468967) (lf 14698569875) (lf 2056439)) (node (node (lf 29138736029701) (lf 131953610063926) (lf 29138736029701) (lf 29138736029701)) (lf 1499317) (lf 1794259) (lf 1040497)) (node (node (lf 18143888236565) (lf 15302516836) (lf 18143888236565) (lf 18143888236565)) (lf 105015911309471) (lf 15772442787) (lf 3391797)) (node (lf 125906229436579) (lf 7969930299079227113608) (lf 68726792478821) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 13892812828) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 103367511405016791359471638) (lf 7986798679)) (node (node (lf 117108525670533) (lf 1597504) (lf 117108525670533) (lf 117108525670533)) (lf 9224227824150620029098) (lf 16980385949) (lf 3252619)) (node (node (lf 12819112095) (lf 125358687682646) (lf 12819112095) (lf 12819112095)) (lf 811075) (lf 1062975421309026468) (lf 3440961)) (node (lf 15503515811) (lf 1925315) (lf 132507057823949) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 13422878792) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 1712335) (lf 132507192058031)) (node (node (lf 3288473609) (lf 125355869110316) (lf 3288473609) (lf 3288473609)) (lf 12550856883) (lf 5973401625) (lf 16980599003)) (node (node (lf 118209782161559) (lf 15033172035) (lf 118209782161559) (lf 118209782161559)) (lf 68723839311917) (lf 140202833862875) (lf 3293455)) (node (lf 123705863938201) (lf 125908377247941) (lf 7047274569) (lf 3490133))) (node (node (node (lf 13221666949) (lf 17046757502) (lf 13221666949) (lf 13221666949)) (lf 130303739076749) (lf 8265082710607389065360) (lf 1085498367650955440)) (node (node (lf 14161240211) (lf 131953475846196) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 119311441666201) (lf 140204578824415)) (node (node (lf 32437673631771) (lf 125357748158536) (lf 32437673631771) (lf 32437673631771)) (lf 851282596235411612) (lf 1013431976446263456) (lf 3490077)) (node (lf 29140078338083) (lf 57729259986953) (lf 7449960547) (lf 3375461))) (node (node (node (lf 10268778629) (lf 131951596797976) (lf 10268778629) (lf 10268778629)) (lf 16040468655) (lf 48933972254741) (lf 2056419)) (node (node (lf 46732801187861) (lf 13087752250) (lf 46732801187861) (lf 46732801187861)) (lf 1531963) (lf 14698569883) (lf 1024113)) (node (node (lf 10478020865789331144716) (lf 16912449615) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 140200551833775) (lf 55531981545509) (lf 3522869)) (node (lf 12148056197) (lf 8560262142083443753096) (lf 68727060930605) (lf 3359091))) (node (node (node (lf 647185) (lf 125354795368476) (lf 647185) (lf 647185)) (lf 132503030833297) (lf 122609976533143) (lf 17114783959)) (node (node (lf 7822230220957885309074) (lf 14227767360) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 9224227823600260169882) (lf 16980222109) (lf 3326211)) (node (node (lf 12819095703) (lf 139652339056726) (lf 12819095703) (lf 12819095703)) (lf 1859779) (lf 57731273252903) (lf 3227975)) (node (lf 127005875298467) (lf 7315529805) (lf 132507057627309) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 14228185172) (lf 872488965) (lf 872488965)) (lf 837765199746654370) (lf 1712209) (lf 140203773452463)) (node (node (lf 11879456905) (lf 139649520484396) (lf 11879456905) (lf 11879456905)) (lf 12550824083) (lf 5973385289) (lf 17114816699)) (node (node (lf 7895918115861830975622) (lf 15436636262) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570810909) (lf 140202699612375) (lf 3211543)) (node (lf 1008894837687255184) (lf 8412634141899923931268) (lf 132506789404901) (lf 3473751))) (node (node (node (lf 319495) (lf 100065759117336) (lf 319495) (lf 319495)) (lf 8707709976289488486540) (lf 5704933395) (lf 974899)) (node (node (lf 29138736029715) (lf 12214337590) (lf 29138736029715) (lf 29138736029715)) (lf 11437512784544503578662) (lf 123709622395033) (lf 1148555360443678942)) (node (node (lf 10404368998033204142098) (lf 139651399532616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738356211759) (lf 6778806307) (lf 3457315)) (node (lf 55528894341157) (lf 99135754527527676485877768) (lf 15906726115) (lf 3539301))) (node (node (node (lf 13490135177) (lf 98966515908636) (lf 13490135177) (lf 13490135177)) (lf 12819226791) (lf 1531270608053633044) (lf 1859763)) (node (node (lf 99516339626131) (lf 117660227125306) (lf 99516339626131) (lf 99516339626131)) (lf 94905178124558541550665754) (lf 16980336853) (lf 925793)) (node (node (lf 6936696433977169445004) (lf 117661971955796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592317) (lf 13134550210374361710628) (lf 3506487)) (node (lf 125905692565637) (lf 12175328519692063703106) (lf 68726792233005) (lf 3375481))) (node (node (node (lf 9961593105864873607174) (lf 139648446742556) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959857203) (lf 9076770979996205891734) (lf 16577650871)) (node (node (lf 30238247673875) (lf 15435874368) (lf 30238247673875) (lf 30238247673875)) (lf 35738222026781) (lf 1135030265628426396) (lf 3514795)) (node (node (lf 18144022470681) (lf 138553498501216) (lf 18144022470681) (lf 18144022470681)) (lf 55531042054213) (lf 108203214755541699262988326) (lf 3162443)) (node (lf 11879637129) (lf 1712333) (lf 139104127393965) (lf 10470088732))))))
set_option maxRecDepth 524288 in
private def p2479771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126456fc37f08c12b760ea856895b70de42304ad98cd2263a56bc5a30ad12b56069845c95a719a424f8ad18b2e1a0a567c1bf13112b3637189808f0b1b844c946f387be1bcc3c24acb80e6090a564c25903560892395c7b50e552b1e1ca856c958b1aac320855c93bf064c4ef49ab8d621a544d54ac38a8a19ec1d585a10b112b06358840514b92afe4d882a49577034c156479b8fee1e6a559c31d054902c605884d302911da638a87cf0ed12a862a283910b4215b254bc1db073615b23bfc7ff10d221bc3bf858f152e21d4559886b0b3a21ec2cb88790b3621dc2a28abb08522a8455ec6150cea26842c186bf0a320eb255dc77f156621ac2cb88790b3621dc2a2859d10f62a5c43a858f10de21a43ff88650da621fc30a86750c62160c2f783ad13422ae628c86be956f045423e4ab590de21a44d54ab395261dfc54b88750b1e21bc434842f10ca1b6c369887d10fe26ac558c611155f178c3184aad8c1e152c2c14aab8a2e1afa554c271011d2a9e2f08aa58a8e159a551c0e908c92a6632b86c0948f0de450f477f8efe2a6251ec693148d1dfe51e866b10e619a443c866710fe19943bf851910f6185435f8693153928f651e8aa190fe1b4c4324a9f8b6218e251ec683147a21cc2478875091621c42738a9d90fa2a6e36d8864947b28f454cc875152f1b8c4324a958866023a51ec6770a3228f4549c77f10f528f6437886910ca1b6c43e8693147a1afa3bfc6e110c91ba6374877f07bd2a4613f82fb05492a3e29d855c951b0b0415f810903ce0794377419f876216a41d6419d833a02040cf45b58b6a16dc2ad4a8b887611b2544c3bd01320eea543c2a70c961172542c68d05b92a0e30c82710c6d1e4e3fa87e50f252a0621c847c94ff0d34047834f82820d3c178434d842a0d3253ec3910acd29ee1d5848294f315242b447818f020f7a39bc32305e10d361a682ee8dff1bfc39b4a7785fa23a253ac6e312fd29ce1a98355011d29c647e85ed120129be28c86770d8529b632c847c94d7086417a4a698d321a7c4ca4a678dc6252a532c6e31195298e37188e094c309b40474a5f8db6210a52ec6950d2e0fca52dc4f512fd2966370887a94af278422e4a55861e0c4c44e4a53853e0a7400d4a518a8a159a527c5fb0ad11cd63f98734949b17b42b44a4b84ea17d431c4a498a8e26aa523c6150d81291619e836485ef1a7c17b4a43875619ec23f4a418fce27145164a3f8dc61b844be4a3d8c2226aa51dc6e3116528e651688fc946f0e442b64a358dbe23ea519c6d1120928c64f482a8945f09f41544a2d8a7616442af4a2b80360dc41b983d2938f271c2af4a298f761f543ca4a2784aa05bc04747398e061ce24d6c9ad0f7128963f987b89447126c5098a16944317d43584a058cba15245028464943f122c50ec43b08b9286e33b847c9433240c27388fa942f126c2304a15880e18e2397c7ef0e5d235e07188d6942728243414a1194121182507c88704ea2402506c5fb0d61282e22e8a09937a1f82488c9110035281e21783d4940b037400d48d7889202e2405c8d71016006a501c2d3114928060ba814893ff04943acc7590fee1c924fec07f07be1c443f7878093f71a4c35847b38f6a1eca4fcc44508fd1d86381876093ef1a6433147e38fca1f8a4fac5450b4616124f9c7c10fbd27c6222847c93df13b426e83f293db0c5c47849eb854e27a6381875693cf111423c49e58e9e278e3f9872693c3274c3aa470591e21c1436d893c93bf066c04747d78fae19324eec07f00a61c3c3f6870693b703c415a471980de090a37cc07f0df21c624ecc31d13af06fc15249d5835607ea4e9c6ff0f2d274613f82a6939f090c11f81a904491fc63f987f0939b27243ef47c18fee1f024e5c76b13931fdc3ac470d8fc61f943b746ef800e01fc37587ef0e2101a60ac815300d204e438686ed800e1bbc37649c78ea627163ea87ba93870be435849bf84fa0a9a3b8c7030ee124be07e82c08e0b242449787050c2226ac4df49c186a20cda4dfc9350dc623c24dec7f30f2126ae26d84eb07e51c1649789090d7e194433a8939136624f4382858f0b2224dc2f685690ace18cc31881db07fa09e41ce84e7086d1c1647887050dc624d24d2c08101060d6a382c9b3127a24bc48487050bc617cc4d549a3800e0f7c37687dd0f051c1635f89b3127a19e446189a50cee24cc362833b0cca24bc48486b109de139c26d84eb12620fcc24589a30d060b9c3ef88d9066e1c1414287590582041c169884893771f8434149b987e213f237ec6fd0ea126de21a82790c6d1bde00386f90ded26964d285f5136b24f44d9c6db11e126b63f987e0934b1b144d2826f04b618d44d188f1125e242436d86e3127a24d421489ab89b60fca4d2c6bf135219e446186c50cee19944d288f1135626b44d8c7e1135f1fcc3a749ad8db61b8c49e89350d620cd417c833109ce21ac454893101ae0a9a4d5c9330d061b6c4ce848b127a139c49849a98b1e269e13a8632934b205c497828504fa236445483550646023c13b8635013a074412149a38c22172c32886be93431a6c34e83f2832306640c8808e933f16440fa893887df0fbc00d460b83ce182c2be499d933a123c2528932933b25b424989349337123c254884e9333257c2478960932f265c4c185951309265e2cc85911315) (q (ReplayFast.packedGroup 6 0x102c206823e82bb011402388370cf20b3207ccb6702ba15643a88b2902ba219418f80d70fca23bc352845309fa13ec251874f0d96235448286d70d3e1b0c5378901099a14bc47c80f90b1e2bb23f2c67916851d465b3855910ca035c18f8b6911aa1d3c5b588428e9f1a2c13f84a316621b2c15386d7120a1d3c3a88b2b12021fcc3f288f10fc21fd456986830d5623fc2c785cd16b52dae168815c96d305741a88b428ab315645b3c5610dae283a5b2c65d0cb2172a2acc5590d8d268614b8329134127be14b89a18d42086c17745598ab22cdc47a88ef13de13b40ae88f511de1b2c482867913422d8e30886c08ab32cdc0ae86c711ea23bc4f7880f1686156455e4b6187fe102c31a4b5f8be215c20aec56102ba221a2b5c6a10b7a170c2b586c09373166c34147978fc22b4a2b5c65505dd156621a8a6c82bb1b2c36b8b371372158445f88f112022414336827d093e0574432831f01ae156415388fd0e9e1d542f887f30f6a1f843cb868315a611842c788ff06f215aa0aec27d0cda240440788f511de13b44f789a10c22057446a868b060e283c30885e514da18cc297858f0d8a1afc341833b0ca21f7c2e587f704161d8c16e415d93de1794194821b02ba172c13b826f0cbe023c0a082f482bb27bc10d86a102ba08fa5aec45508b10576194815c96b718543194b59893e126c49a47698be207542b844818c361b0223dc47b0ca6120238ac67b0756120227ec3e107d213f21a5c34b0ed201fa179c7cf0e290bb6179865b05d92ba63338ae896af126c245896c96ab134426982f096a719ac33688c896a317dc31a45d78bae03e21d0c37107412d3e2d28b4d8c2a18da5a5c5910d052d260a684fc968b035c58c4a6d8c22179431a4559863e035c13e866d054e1d3c3a887550fe61f943da87e10fea1e5c341845b08c2190c2ac86aa94a719dc28c84b314da1b0a497c33b125d26e65a288bf04fa19b44dc415d80e2057452982f488ab191c22a855e968f044c23e4b458b621b1a4dcc8f511de158436c86d70d9623ec4808a0f120a10bc07c84dd10ca0c7c06b82a70e9e1d5459587f30f6a210c3f08797137115ae0ea85450ad515862b08b438d9624125a0c43b08b503e631b8639081616f41f94035806a03e259fc4cf099a11e256cc66715b12cb620283ff0799175e1b88373079915862eb856116530b444214abd86ae0d640474ab3886214da2b0c5610d8d27663cd87de8d8f1b5c48046c58d8e193c3624561966e175c18e84530d4a210c45f866d04fa158443280d7054e1d3c3aa87f30f6a1f843cb89b9085e10a429788f109fa127c267845b165a10ec47c49b9901e23d44dc8485093e122c47888f90b62146454189df0a6d26e640788f50d06116c2c7843b150623e44ef84b515651eee1f389b88ac319b42eb884311ea23bc59b84ed09ba065c1f989d90e9e1d443a987f30fca1f543f087f50f7615843418485093e122c47888f9085e2ace28c85368ac30c742c78ab311fa06fc2ed859b0d5623c4320842f00be12fc59485609567163c308880f11ea23bc2f085470c6210bc4788abd0b2e23fa4ecc8f511de13b426e83f304fa2acc4ec81b511fa2cf62d68b3b8bc22ce62a38568966f1b6447d4b35883a105c31b4b33887611ba27fc5ab0acd13ee27f83e509f52cc631f863d16312cbe07e847c965b19dc20b842f085214cc23e8479008a0dcc1d789a10c2a1afa4e8c5451639175e18e84a301a61b6447a880f11f62cb415382ad13a21914325827d037e23543c988bf11fa17342eb89010b5a1b2c482869f0cf20d4436186c10a5e147430c863904f2023a596c31d0946034c36c88fb101e23d4477874f0ea21d543f987e50f6a1f843fa879708b618f432186830d561b5c365858f0b9a176c480890511fa2cac478859711fe151430a8abd085218c2595c4a301a61d543da879708b610ec47c86d911f618f436589050a321b5c480874f0fe61f84341858f085e2cb429b817d16552cb606984a3096614b447c843b08b61e5c3da8755054e2744365827d11aa241445f869f0cf20d443614b2b81a61d3c3aa87f30f6a1c9c3cb8b0508c2012c594c37907ad2c9e2e38220964b076c2b44b23838e086411c4b21843206ca58fc7ed0dce001a385c7dd0e1528265048458963b19d430a8582963719d42a6866296330a9c58bc9e108b51e1e189890487bf1e1c1ef4b15888a1192589c29106460ad2588c12b13ca0a9a587c27f05f60a9a586c27d05852c2e19e8af89613032c18282a6960f0804166442388460efa582c0d3025515062a085431345272e19e828506ca272c57c4b038c86116a559c27d15652c0608180ff0ddd274618389d095ff07642b64ae786fe2b9a57ec2a915f7192c22d47938d561e4c22d4af9820e19cc1604af7874a15fa394c7e50e511cb63f5812b0e071c0c39647118e2201fa57ac9e502552bce29d857a957f2afc3414af185a2234a577c5ff159529764e6868293571b8c48246ad8d262414495895d14ba2bbc4c985f30d5a26aa575c33d15d526ae4d58acc95df1a4c370890495db19ac21d86831412116a3dcc59f0ad11bee3dc86fb0fc21a0c31d863d0abe28a422e4aeb859e234a574c66d11a52b8e32384588f071e0c1ef47b98f221ee457149e393c61e42573c53b0ab52b96069845a95c7157c323845c95c3) (ReplayFast.packedGroup 6 0x204620288109797110422189a2979311bc23884430dda2f0a5e3c21d03652f1614c829b06e12f0e3c1850d0de92f0614382890dd52d4613b842d16a12efe1c88bbb0ad92ef628c89e6977719742324bb98c3a1b025dbc6090af52b8e571855a976b1cf43af4bb3823211345214a1d891a28722dbc5b70f212ec609b817f02a50d1e1a383450de92ebe22782950cc52eb649a83ab12d92eae21f845c8a7f0a2c29f871697530a3421f871697230a140818b90974f184434d86be974b1e0c29f86ec974719f42a681f70b090c1e180830711492e8621e8458973f20d449489fc970712ac4984b7586da0da422c491b96ea2e0c4fe4829929a246c41489fc973b112c3314b9b8cf21b0a5ccc04f025529ee33d8a7a972f18544c64b95885e24f25c9c5ab07392e461a382c0971f256400c800f002e1f6a3a0c9430e812e3634a86971255253e5c3894e971724ac2f98900971317d42ff8a7e970f17b42fc8a7f92aa006400780170035253e4c2894f0be600640078a7e970b21ec2f68876902f19b445046e9866621921efc37506ee198a1c5c3df0dd21bdc3ba828b102e0e2a287cb7b05e61eb45a0850e97070db41b4845c9703034c5874b7f88ba0e1c3754b7d8b1e18e25bdc43d08b513fe1c684fe96f30e342d0856696ef14e42ae4741801e1d02495c8f512552466007891896eb00f401d812696e71c6c3a94b71944a1dea5b7c7bf0abd2db62f98508933722b44cd4b6b831a061443a4b69918a006400780170fa92d9e3cd8724962f0dfc2af43a98dea1ddc1d4449d8876127458b491d8a7615fa284c00f12391416282850913f92d5e2468b409653223c44d85f31247003c4914a7f802e1e9a4eac43f08b5266e00c8017001e1f22495c019002e003c3e749278d1e0b723a4c0d3054d084e00387490425248e00b80190f41247e32e8478923b006400b880a9233006400b87ae8e8300643a049158ebe1cf423749118b9a1572486c90d10ba0bf4431490d85fe0c5444249098cea186c2c146ef922e252441286ee91df10d431c420183c60b0c07e820102651c6619487189183186c2a585ca914f08642b080189117266c4b6849710a121a613e8803054e26bc3ad4847908e21442558934908f12a42528848905711ec23e867b075d207e2a3866285ef0a5c1a882f6903b0a7c14e83ec90370a5c1a8869f05dd015602a80a6902f14fc3c84111853e11240888147828e02e2409c29d05e9204632c8464900709f416047ff84fa0afa2c3c5870ca2162a3a0c0170fdd071658f86ed0e821e0c2ec81c48fef0ca453f47f38ce62ca200dc82f00351f7641387dc8fb720cc3ed47d98ff61f623eac8090fa91f3e40787ce8f9320143e447ef903e24423e2c8230f891ed641687b48f5f1ffc3d747a790561e9a3d2c8370f491e8640187a08f03205c3c0419f8832067a1f9c81d07e51df640d877c86e701241b9436790220d9a3f6c04713a90ec620c83b0875b10641d643af88320eba1d4c41107510e9e20883a687530dac1d443a786d60e9a1f9c81307e5006600c83f2801f003c1f94017802e0fca00dc92300351f7648c801a8fb7249c00d47d9908e006a3eac8c100351f3e477801a8f93229c00d47c5922a006a3dac91f00351ebe434801a8f4f247400d47a59256006a3d0c88b00351e06484801a8efb243400d43ed87da006a1b9c37300350d9e1b3801a86eb0dd400d43e387c6006a1b8c37100350dde1bb801a80ff1ebc03f40078f5e001a378c7cf0de11d163ee87448e431f7439047778fba1dda3b9c7ef0f011bae3f786ea8e031fb438047658fda1f22057c773015d00b63b9802c8e971dcc3a547178fe61c5a387c7f30e1d1cfe3f987648e271ed4389416d8f6a05b239ec7b50f411cee3da877c834f1f540d3471b8faa1f12265c7f7099519363ed864c8e2f1f6432644cb8f4a132a389c7a70995069e39f81a68e1f1cf40d3416d8e7605b2057c71b015d01fe38b807e8e031c3c03f46f58e2601fa016c7010059001e37a80068de31bc40034a8d8cde2a322ebcb350bad2c0601e8b0094ff0a5c53f454186de1502576c48b15d92b061b88ac0940b0ddc50249dd80762772594c48d16512c162518b0494930ddc524460b8ce2182a547c591151d067e1b9819e869b0a5c1a6499f8b36267a0f4c03f03d107ae01f81ea8c1b1054306438b86d20e2a289c4130a25143e209850e8a23104c288438986d20e22029c03b00a5014601d8050875301041d443a780820e9a212c40f0849043e01e810e821b00f408646c986a21b221cec371073910de20b8436823f011408f411d808a0472090c0450241275612c89d48c43107431041fb808e07ea4cccb571331149620d852488a30dd4228439f86e20e7a2a8c3770aa1149e20d85268a47106c29143b186e60ec21d6c3730759188e20e8622875f0dcc1d74b2784ba2c9a058c15b01612d0e29d857c965719ec1d58582965310ec083846c85e70bcc03f46c98cf21a7c36446eb8dd6001a513c7e7138a158a3b3c7730ecd1d8e3fb87628147028c5134a6184e629823f2c6570b091f5e324855c8dcf001c0e286e70fda1d023c8c7f70fad09be13b826f011d1d5e10c82ee8ac31a8417740f98ac203e444347518916128c427474f89fa1a0a2acc4d1099a1b0a27ec7eb0fc21dcc3f987570f2213ee57d82a6847f))) (q (ReplayFast.packedGroup 6 0xca410c8073038e090211bc313117d01ce009800d0d460ca40398237114d2c860f78b2094d70504530c01314c22c8a11bc219002600343518329053a01cc037801914e6153c40986a102e61fdc1ae8b9d04c608dc2e5481d88161ac2351c329028a1a8c40e8a6a93ab03044ea4c698db22342200c637080218ca633c3af090531964e28a8e98c708744094c618bc2184431a4b4d8b3e2d32518ca310fd5317e30886c48fa301fc3e84c5d8cae1b0a5b1c69b16c52bf64de8afc972715bc2b484051725204e350881298b71a8c0a282f08ac3170c2b04c598bc62da25a3c44d168d1c8e1798723021d315e2f785e1171d1d663ac82c096430a742a681c7164131562fb85e5171d121e06b843b090e2c625e3c65d0acd066604181988c0f153c5e34047808e01242c34419883210742c346018c020f9c303438b86d20e2a287c4130a1d0666024819898a703345ab4c3b86d230ea5e1c41317851416209850497c319bc5f04add8b3e2b721c4c36907112f4e1948bd297970db45e54b9f92b62e7a453c29d114d30562d18c14959717dc5654b0984fe2c22573c59315cd2ae633b8ab88f7315143dc4bc7853a2f1a5bcc54516f113fe2f784fe96532e245944c0d8b4a3032609c5ed18252e262f58b88970f179c5c348c18d362302484c54b1211248e44789228a13236c284411181ba04425d2c6a11749067e024819e876301241d843af80920eba628c64f0ca2096c13185ca8f77257400787ba8ec32b6c2b3464d95f21d843264c4f84360bd2248c10709222eda626c4d909ca00623ddc95d0032005c3d241998c420ebc218853703321eea5f0c79b0f822f842374c4b8ca215a2624c1f50cfa228a22ec0d306fe11721e4c483079211f2623c5af0acd31161c88aa58b5e2a92451c5a31145310e34a8c418bce1ac21d6c049075930fe0668ae0987b15340f78584923b164c48e4b178b2614ec58b4af78b2614ec57b4c3b86fa0e0c4d14c238c72308c31b4c398d3e0d44360470f850a14ec33881e5041e06e42bf870f0f8530de228866280d701ac0af4c358d821afc0bd8522873f1194202839e823f06dc37640b5816a047a619c69905220c9c1784a4d83b22932618c407074130be1c389dc985b0eac1e94c2b886618e2614c6190d81309e1fd89fc984b107420d86be984716f43114171891a23e208fc171023d08463c182110de9308628b869d0d85307e01783a085330a641b946e58dba1b944c84c1d81ae032c4264c1b863e0c444814c158a8a076c0e583730b111cde1488736923326bc3f882a50c8a1aaa437c86f1231303e17c8b188b1719ec2d483ab0b152e9634c86a3171d2e7612d825f03652db634e867717390b7e18482de823b0fcc00b801906ea0dcc3e285190cee120c23c84b502390a8600c82a081eb005c00780f496b709f43368abe8543005c00783f305420f7a543c0d715d927e622e86470ab526b631f8649135a1a0a420c84111a91dd6336827d0636305229ec53d174912c608b867f096227e21c4cb1f0eea0e224d6c9ad0ab921061888a871836237406b8b5b11ca1b8c47086db0dc223a4473842f0b2216c45258885037e0ab43a989af138a1f845168c0f06f212142518bcd00be21025adca870b521b8c47086db0dc21b4c47488e7085e2db2543ca8711b2166c18886e311c22d6c60787eb13d20ab406b88dd09ce300660088e8981f303c37088e696b7236424f8c1c950f23645ad8a87183b237460dc6e311c21b6c27388e8950f0c4456980d706fe127c3f587e113d226f454342498492091c2be4b5b837e221447286db0dc21b4c47488e711d6169c2fa827516b530662d38b1c947b19d451e4b6d91b623ac35686150cea2ac435f86310a2e2db22afc2a50c92157a607c6830db619a433588e911ca303c46f4c1783761bb260ac1bf157d304e2cf8a5098230dfc50f4c0f8cf61b4c37188eb0d5a238430a8ab8981b183c2a58b2a9817183c2a58584980b236c2718c04959709d45654add8a8a17c456e4a95969e300c54a4c098da21ab2603c5e30d61301627b850893a3167c4e84c038c2a19d435f817b0d81300636d88d497ff16c431b4bfd951e2fee4d6868297f301741e84bf78fbe2b4a5fac7f1137a116432186aa97e709f41524bf18e0604a25f7c3a508e12fb63d485108ebb19c40838495074a2fb4237864b0c8e0b0c3ae857e97db19c43d1879f0ec21c6c16186490afd2fae28c847908f61964226811d02ee1b0a5f4c64b08dd034606080d10dd52dc62ad8b7107752f9e4de845883bf14040ef4af595ea0ab23ebc7d705492a6633a8615153216324ffc9ff10052f9621d846a97c7012c1df4be18c8e15ea1c9c39315452f7e3e0857a81f718e431882570c4503de07b800b01f52f7621d845b08d626f43ce4bdb81a621a25ecc37f1453156c514845897af06fc15649e3819a061422d89e302492f564f08aba979f13bc19b4b6788da2d9c0924bb7830e0492560c5ed0d622b0432b856695ab10142b841df976e1afa0e6c1cd03be0fba451c5450b110aa62d68a4c84b30c4c18088a2819f09645e74025819e00940958727135e26f4154802b15a9295e0e182a8804b008c0128a5697a72f443ed8757853a1d5a5e8c29f02860bc25dacaf9176a1fca5e7c1ab04412aa613c8aa894af295c1544bcd885e0f5a3aec71b0eb9) (q (ReplayFast.packedGroup 6 0x152c2c6478789ce011a351c667016a011c273896b046f034c2518b30816b02d4351866d046d1a8e05a80470cda22fc18884ef10c102d602386670246199415b86a30f0e303c05a830706a229ba183c2a3114e0c1c18988d4914f302c48140b58cd623e418980b48d470adc02386670246199435286a3181e02d4537835109de1c6659b831105f6218a351c529120a0c4453341e18dbe233a023c66d0cd619a40238c770cce19940f088fb12f625b446581f50e3228fc2d386150b16161449a85450d451c6646588fb05f2303c1888313061e0bec43a897f112a23841a8829717a22c8417889ef02ba1f740a287f703a61c6400746dd8dc623fa0f0c1e10952011c3718a94871f1b8c47b41e18cda19a463b86670cca0be460781e111fe23341c786dd06220c3c17d8879113223944538351052e27bc5e8815d05e21ed43fb814503a609cc577800e981f0a8c32b86590d261a7c60d8c0e83c307845d14c0f92060c1c46a4c0b85f623a25d1c6e310171b6448141e18cda320c5d18c7706a20784008800900261f3c17d880a83c3011c63b8ba306a2321406981f502461a9405a84a90546199456085a70c2a303c60581e0990b23dc17d88dc99071b8c45f4ba398ee28f45604b3791aa0c144324ac18dc62a5e36f8900816b19ac05a88f88e3309cc2ff8718946b0a8c09182d49147179c2b746b78cd219ac4b84047808e2cdc36d804680b307d422284af17660eac2d4858b158211e42c489090a3e1adc32f854d07be016400740478cda19ac3348c770546199464188ff11f222fc481844503ea1a4c4518a351202169c30a8c0b008e07865d181e0946b320c51a48a38b46151454b88a30cc5320e3348a3f19061b8c4bd4c838cda299463b8c810b4e185402382a30cca07d45d18c0b0b0a195c2a28a7503c32af435f82790a3e18dc3198401014217d400781e1041132062d38615008e19ac5a9897503ea1a4c51e858718060d5c1d6895112b102d633586690cca2d4c4b8897503ea02d263fc4f118dd31e663c89850b3624ea63ec351052e0b3263cc59d0b3224da451c1f50532228a05ac69306220bec43988df06a20a5c05a8c7898f731b42b64c79865a0bc205ac0b5059931de33389ab9356260214cc29b0531257627284ad12ba003c00b837313cd03d607a846498eb12cc29b4c7389b62da2638c00f002e00643e24c6f802e003c00c87dc98db0e6c1cb83f3002e00641b84c6b802e006400787b498cb0e5c2fe8570989b185455c4c2d885e30b2607c63d0c7e1a4c2f68c0f0d6130b630a85a50c6130962d28b1c97d71a7c5f5478180321e0260dc31305f608dc4748a6917d70a5c331441d93d210725c5c9010bc62e2a59ac5f3084e18c2560c045009211fa55ec94b0d861b042908aa98c32023a38ec63d0c7e261c4b4871d12792a5647b80d3166129ce4f0845c8d4718f431f89610d46258422e897894d72584277887094cf2604277887e949325ec33888ca89431a4c35f445d894211720ccc0490a3229bc35f81991295289e34d8b8e93bf13c449542c58cba118c2b7408b81160b12039c08b00e525760458c4c914f022c45340f5811603d208ec08b02390a8604582a092b3022c54a495581162b024a8c08b1551003e045800e802f022c00b401981160062051c08b0145252e0458abc928f022c539426f811609ba4a1c08b149123d604589de8fef022c3fb408f8116023a0c8c08b03210e3e4c6831311fd016602c838f185908de11b88d091b7138c2f587ba8297057c269814a918b23443398974915b2954481831d110d204e60d887d062621923c3c78713291c860458b55002e003c1f983de8e3b12843a489e108b91a8e4f08748883b0be4152441b8b4a10bc1e644178e42043a1f5c96910fa13cc2708b8e87d3128c341408b81161b8447a43e1820e2f6a06dc3a508d502c6378871d01b502360ec82a88117107420b80b112aa18c447a86a312b223142c7808b102629aa045c6d301620fa4046808b07d6106c1f0841d12ba1ab455c86c509ce251c1ad89430d620c9c19688ad150e21ba462ca6711e9223e0e88b129037080c16648138cf2206a3dfc49f06fe289c34146c981fa120a20cc67717d502c64aa80b107d22e243518c54816302c44aa8203082e10740fe86368163223c4098955083225444a583e907d6253c05887bf0d9223123dfc8db11ea0bf420c89510b9a1efc16788ad04fe1574152481b8d2630923dfc1bf059e22b2364c8f5011a022c20d841d056e0d6c6354207830a272a058c5cd0162173417c832711ea22b40df8207118a2fcc2aecc650ea5081e20d841d0d9229aa058c8f50d3214ec2c8855d115a0a4417a80b1040a081c59a40b1811602c415a455d837e0c3c2ae87bf13d22fcc46286d3103625724a5c95507d202341f583e1083a204c5c4894f044608840678699035e06a420c895111ea31b42c886d30dc625744a58ab9128e139c277894310de2bb405d80d7056a22b2636c41b083a0b9c635c6c514d71b4c4ae481392b21a8e36d88f48833169c20c42c589ee138c00c424182ce0492039c2c50652086403981c708160902162c32900260034351821900e600645358812857b0b1431f82bc94c303e447b49e593ca0492453c329043201cc453829d14c2050417a840b17492e7621d810708dd2c8e58f8706914f) (ReplayFast.packedGroup 6 0x340a016c0c9005907de24c81f68f7f166c3df4a8b995a2a32326c6730c9900b61c1802c8a7b19bc545436f86de14f255ec67915792ade33b8ab693ff011c4ff4869808e21a255fc047157d32de27a8cb688bb19dc22e43e18ce60f82103c2ff040d2f6e0238bda9567066c5594cc38a8a330a674c66f19d10ea602083a8869f0a5c1a74393897a0e4a651c05d19452bde3378af696df0ca45b74beb8cf22faa401c04710051ffe02387fe823319fc08c4c7f89ce31fa643c677190d31f633c8c7c890319d424048a78cea229a08bc67d022d31562fa8c5498af17b462b4d038a8a293a440c3271101031e063811b85060a9a022c0450236023a680cbc1058133fe0c280cd024933f6102863899f717d448f4c1f880a307a67cc5bf0aa133de13e87488f03005c007878099eb0be448684eb19ee33d43584cf78d2a1a5c4374cf58bd633ce26d886e99e313bc42f41dd83ba2c4a12ec87d01be097265ac36906de156a5b7ccb50d42005a016c065038201340168b6e99df07646734ced8b5a17b44a18566956712fc55941c983921f6a675c6510b95281e2d88a0699d310ec24480da99cf250c1544ce58876122c22d4ce383a207240eb87a094f3073c53c425d84ba21f2670c2cf11a1337e019839c8e4700f43914cdd8be218e208cc44d023211f24e7c5b10c61097607687da847f08fc2068b6104ba273a126c24d0af9336e2ff892a99b313dc271892a99af078c0258208996f1a641968cb6833306646094cd5887a10fc09f4cd3903a2d5427c4cd1870a118257ec9af15f9333e0fa89f499670a0c6594a058bc61eea074c0e9140933364e38bf2935732644d54b25964a0e72665c81d16b9228e2a388a29993301c4be4cc78a8e179c5924c998da23262662c59b0b69330e2d1856c949b169c2a28a4c9983164457949e193c21182659c0c71965295e06c8a569757031c5d549f78a9e27da0a4c2ef02920bd24fbc29d13ed02960528632997f22741808884997b137c6364cbb872a15c2591cb2300a105ce3c78458829305cc0a44cb9822a11ea65bc81d0d62138c2f18740996b0a7c0a18c4f002d32ce21f8b18965f195413d8661165e0b02658c1dd056931fe26f8c7e995f035c4df4cad807a00fc15e435d82de0d72655c5fb123d329644b837f11192906569837f14812a2e5458ca49953017c1c885af07a5329e592839d0acd329623883a51261328e2d88c9e9943151c2e548818656220264fc43307a9277e26f89de89af135c2284ae182822b8264ec3910b560f3264dc3f90711326636988fa991f1bac3a181e898ef063c63b4c8d89ee31ba634c6b1103a25f42f18b5d89c631ba48fc699123d13ee4d789bd09f52b860c7815e95b3138c647405b807a010423840438086016a52ac5ed0b5615a20a5c14b02e6057a471c6d31301236e42088e2875310441d447b9807a01045998820833310140cc466586e6120a12cca5511720c5c44041f786fe28944de8b5d15c1078612c83071171066660985ed073a00e43dc41178a9a07da024c0e301e60f7a023c665008e19a433681e10d6e2b6442a88cd022e31a44bd8519096a11ec02483af0332146408b84b508fa196423d8049094229bc13188db129531a60f086690db9078633680470cca32340f08c6916a620fc4048ab71932233a55bc4b50a3218542d38c4d08ba26dc362865904be2adc0474c998cda31a4649c6e1117d31a61688665191a078463481f508ba011c42b804719231b844214c698cd6011c168884e83c319b464888cb03c231a2648c1e1008e0b446484c59877a2a2402841e1991a19b43328c9316a6232c0f088090d2618542d38c0312a210046438c590c65324e02382d11925325e47c8c958dc625b2649c8510dc6210a648c8510db22162641c00f0032320a53ac6db14e9323e27b800e991b199c023885b05a22ba2645c433169d120634d848099131a7c5e849a78b4e269a643c69d0a3e1afa052c0a5086d32160bd835a949f07545274c83802e1f6263bc195011d1e9e007801700321e9a48fc32b0d610476007811c8333045c25a851908f60ebc23e84450cb2066455e842f033614da46dc8f515651f963188787814a18ca0fbc1f70b111c7640f8c6c8d8f0cec30485010d891a8e427866f10a9016e02d808e846f2074358887f11b6227a02cc6e11315011e02c866911fe011c05ac6db1319011e02c8669008e02d4273823712c9016602c8a348c7f1b6c468445d8c2a1f9202cc0b5008e18f431f866503ea1a8c3c3866b00b21c7447b88f912061d2428c8755123e274c478845d11fa1b1c4fa471d83ea320c38e4c1b8db631da38ec665008e306c28c891f13ea1b6c38e4b8389462e0a3f2c5a70fc9320e36d861518ef1b844c8419f8b1a067c2c240598cd61e1c35180b5008e016447c89030a3231dc363c6150d8d31de33588f903ea199463b85a70d8d01663328c1b00b21b6c0238519095a111450d80fd0c7e24f42558c83054e1d543958125190306146404c8381963206274887c98ef16142a5895d89b2257260dc66b0db625d2607c5a7166318542c347e58fca2ae23c3c6a30cce241436d89948d4702d402386650d461a4c3c38b310a321afc30a8237181723dc59bc6e112cd247e25985a90756247c2c44b318cd61a9447c8c8115df1b844b94a9592e61b8447c48a78c36)))) (q (q (ReplayFast.packedGroup 6 0xd7c01286d307721ab4045833b085a232433c8c970dc21b044b986111a3910b60238cf7135e325c37087e112e61a0c51e858f12e22b4c499842f09d6136c5588c70804b1b8c012835f06761b4c1dc86ad14de209c33b808b01a60a8c0918a3f0d861b0455e851f0a42184463785f3085a16045828125009603f41018297103a13dc19b819d081a09bc053458189f61c9a101c2cd040607f431c402586761b4c1dc86ad14de232c1af808b06820cfc19d86d307721ab453788270cee28fc36186c1147a1484304861912f6023c04880248773022c06980470db60cec25183b90cb6193c34e869b17d22e3c19e8b8111a21d544d78361183629d439587e10852049434180fd0b1e0b340fa81fd131a18e42c885ef130d0ee636d84a31066022c069804705460cec2c0827b0caa279414b81e11a2a1d242338361183629d43aa89af0d822c44554843513a61f8430a804b143e1a0c1d883790b1e0ee41e8893c8b031b6c25188330116034c02382a30676279433c8a6310fa34540c286e308ce10ec4bf8c1b0d861b046108aa9086a140430a861116ce0ec45c780fd059a2c1c10181fd0b0218e419c80cf0bde101c177898707a223a4539893c94c71b6c4f2833b0dc22bfa4f2c6db11a2022c21581071a2910ae1af84a301a633dc1b089e480ab10ac13980549143033457647f391c20cf446541b1867a2342045caef0362022c51d8aef0362022c3f988a10cf21b4c356833b18421b0437088b70c2213ac4cd47f395de06c4045810714761ec624684ef10be0334301ccff0e4e26f4672408b859e022a2e3c81d0d6216f41ef408b8da61ab4233833b0c06171c32a8a65067a1ec4370808a8f631b4c356845314c60c9c669408b86661ac42718b890116239c2f18c048117138c19986b118660bbc2b081410116148c59386c48b8f1b4c356833b0d861b042e38a65067a298a301c6e10fe613bc19d8c3709b60cf432a86d30d5a0cec3d888e7064e0bbc40e86b10b86180a3d8c107067a13bc246843b067613ac4f187b10a12140462f49e3864e278c6764c3790c203345aac4eb09b61be646786f90d8a2da42978a0d95da163c55847f38da613bc356833b0d861b0461085010b8e1ec437086f88f63123419e81070fe6218c3d1870319fd1be6467861109d62da22e3c29118660c9c17784d5103a171c1efc3f307bd143e1988a0c83632bbc36d81b1117106964de87110df2143c06887b10516144434884c90e2e069417141b1859e06c257fca750c0f264433c86c1184218442768b8e835b06b400a8c36836329d436d88d1020e19ac24681b10ca219d44c6860710fa033467f87270e5626f43f48a1d0d060de42c7859115fe261a303c6db11a206c433a833d11d20a445f4833b064a322417787ed03920c941488c5b029a0ad412e860719e506c636d833d11d20a445f48107091a119c19d84530d8614043f987a30e0633fc43e8325036232c45e94aef89462d5419e833b1a32346c4648aef0da619e435686c10c22325c68ecc2109d631c268dcd1916aa346c19d86d30d5a29bc51d4d1b86760cf41678d1a8c072e1c5c4860287bf005c1ef4d1b8da61ab45378a649a331b6c4ba8d150dc21b6c34e869b171e195c19d899114ea146427686c510fa1854529898d01fa19a467f872b0fd22b4c341893d0b2213fc4c34d1790fa13b44bf456d8ada261a68ac6e30db625d419d8a6f12fd2d56370833b0db6345451f833b0db6345c5f489751162237c1938291103a1ac45aa85e318e1345e19d86db1a2a2fa453186db067628ec371867712fe0c9c36186c1103a147c3088c6e9a2b2fa45378975116225cc46f8327103a1ac42f18beb89b631c25f4c6930d3e23a23bcc27d16311606216827717d10aee14b85c88483171c2e282f7016e2faa0b1c1630481009641289490df21de467b87550e561d343e0827d01a6011c5888125057603fc1d386470a86009437743a78b0215f41db83a69a1f034c67b848d1a17041c4f24c67820e2d9a529c5190c9e19645298c6695531b0c360851d1551280626a8a0099e713b400c4cb181da32c2542c1d1056906c634f8c5b17a21b041778451164e06c433140cf8b8e033a389c6890e25083e145820f150930be04b8d15185d33b634c86b1103a13bc6794cdf8bc621ba350c6a11a1d313e3508c4e997f0c6468b4a77997e0c5c53b44098812337a592c5ed128633b42d68b2481b303640de82ac871b0e346854d17862222e2679c5e319e53456573822d162d2f7e5ef87de96030afc16081e703ca2c0257acaf5024a0d940828bbf812e099c4ee4049872216bc0ec856d177e194432b8549009133266648c7e9a27032c4df49e193c20ab2539c43b14e62e02688c4f510e927fe0c280cb13fd343e2e182f49a1b0a1457c4d0b8bde15c24edc291064a276a380c7010f121092684c5ef0acd28de08389c90f3628da683c72502492fa62fb8638946f2fa457c40e9872216bc51b80e9177d00e601c83709a0b13cc2708b6e9a070cc4510493781e6038c3ec41d78b2e164449b41c983ae0722020c041007e15fa391c5d90ab5172633e81f5059902b60b280ad0e4515462e481b10aa11d663ac8cfe89af12cc1d743fb88c20fec0ac40b7816e135a1efc00f00320f7a021c043079d1c6638c885e995b035c18889be8e2710f43894a8d8b46) (q (ReplayFast.packedGroup 6 0xee621486150b4e102c318404d809a04aa150c5651862003467c41a5804a10e4325848301fa1d62018c3b908561b841dc82a10cf2069406980470da600c435684a309ee138c27e83e10dc625f4637815d174e1b041ac852287c3138c27b86e30d06209c4be8c6f06c2163c55e815d0f0e2ac21dcc3b9034a034c25184fd0efd0ee6277803085431b840d280d30da600c4356842d09de128c51f84f709c613f41dc832d0d5e0f8458c82a108763252150c047054619dc1508611174e1b04290835b04aa18cc22ec58f0d0510b64308cf713621dfa1f0c27d04fe22f20d2c1a5147606946788030834b06941f0842b8dc621d21f0c1a500620ccc27186e107731b4c356881d0d621b8c1b0cc6f0bc625f215dcb87129e178c4c242378ce628da106c16f06b50696167803109de296401884ef10c2069443986770a322e9c55a41a589de1dfc3ef89c90946009421d810715f2278c1428862806300c436d887d034a29d20d3c5410afa16ec0d341a59172069460d80d3008e08343a48755135e274c3f084a30d06163c4198237127a10bc5418191031233944ba42378cf22b4c2cd898d130e1854667420d8c4a09fc5f488e906a2181a0d2c8b9008e00944688cf707c21d344d7897513921f843ff81e309461a0c60d858f106611744c68ad3127a10bc0c48a8303210626217851918e90136027804d1601043e0b48510815b1a7c14880ac806300c4167810e81a303445bf41818b1e16445cb89b6829717bc2d58630821f1b6c43e8325065e22744ab883111a224944748c1b0dc629d4142866d094621f401286d3021e25d421d810715f22ed43ad875f13921cfc4de873d0fbe11bc34183610c9a1a4458180c1029606040c48511034a1ea4106872f027e0b6a0a5c02510fa128c4ab883111a224944748a751836043c4ba8285176a140457c875f0e7a041c21d866d08de27243ef86830b1e0bdc395875b0e7e1b8c36989cb025209a413383b7034a24f40b0842f15060d6a056c4dd015900c616780250da6048c11b84670876123436d883310fa2344462810714ea306c15d88e9050a2ed457c85010eb61d7c4e489bd0e561cf43ef8b330d060e8c2c782f706c219343428b03017600c40be8191014604a413183b7172a18da018c58f0772197c1498295163a1f6c0a5898d006600c42c8856c87730ad40ec89870b2213744c6867501590d862c783a30a7215d458e898c85ef13b4362861103e10aee23388c510fa20cc21d845314d20bdc1a98947032210d41b084ed0a6e13745c784c10c220aea1b0c5010d7a11b43cd87df0d06163c4db42f7852221f41788bd10392056c15a42bb8b6226da11bc6db10fa25d453a8c1b021f080c34e810e8407146433b86bf0c2213b40f8c4dd171d043e2768a26815b1afc30884ed07bd00961af80ad091a1b4c36d8025132a0cec11b88bb057605340c28d0f0dc2234c101899303e217342fa85ed113e0cdc4c48297037e2aec3aa87530e56271467f8a8f021d07c601286d3015a08dc45d82bb030a1b844c98d0f11a61b8c4c080d3091a10ec36d89950676114c54384fb15ca2c642c787270f3209ec13f8cff13d223ac07e8abb123e07c40da889f18962b3a15dc0250da61b6c4ca86e314cd08de01286d30db62654101832715d623aa101c6d30db600944ca86ad0d62207437186e11302264c26d8a0483e308dc2148202821f263c07e85c8815b1b4c19d80250db6265435681f112ee19fc05688bb021e0be418782fb103a1ac444f88eb0eae17ac14b8720821f1b8c01286d30db626544c0810f04831b844c985e30be6058e26d87ba821f1b4c0128981094602b445d80d3008e25dc0f8867f056e1b6c4ca892912b60cec22984eb14ce136c27e8cb309f606143dd86830e4e1b842d9816319fe264c07e810f0e3e08dc13d874916321d5421e86ff13a60fec3b9423784060b34217899f164a26220fec2f905fa0bfc11b4093819a1c0c049812a815b0b3c0f84093819a0614381873919fe054c0ac8093015907c6369802512ee2b3401286d311a60cf447586db132a13bc43f833b0d5a07c445d831104fa1d244d787e10eaa1bfc066818506820cfc57484a308562c4407e86e113261a0c0fe85e30be617b43dd89890a2a112c2cd8591127e29ec4c741fd89de21fc48f84eb09b6227c58c81590f7610f403380930b662e7a0f8c291064e207435884db0ac21eea0aec6111919022e20285f914a100961b0835f004a123421d86d307721ab404580d3008e0cec68786e30dc2193c33c86c30d8214045b380fd02ba28fc0f888e7170209fc3a68755135e2c443cd89d30fc2012c5f28a1d0d060e8c1da83790b1e10b449d41f188ce114c15d8c7d03e20904310415d8da61ab433c86c3099a1b4c35680d30876011c24686790d8614045b380fd05ee28f4360861103fa0574470897b18de2e042f9874d04061e6c2138ce9126907f6246843b01a607b613d8b1882bb28f433c815d059a206c55481ed03fa23bc2f98b29129e003c00b8509037e1ed413f8591157d0bde33c86c10d860a5c63e815d13ca135417b82f093cb31f40fe8679052e206c360861113ca080c50f83ff18dd0bde17b832b019d287e4778aa893cb0a5c30886790be60f7a327c3b90116034c19d8b55119516060df8531935a2afa216c3d10a620f4a012c4a306c2) (ReplayFast.packedGroup 6 0x1b0436185590c32148427c808f07fe103431c80a70b1e012c3968682808b286c241821109860f1431c401f8dc2013433c8031019a1b4c25180450d5a018403489730cd6007c04984db15da29fc2c7861b12121afc1d1850117b9024e2758044803f01a44b98953094600c40668185004a262c27584db19ca2bb453f87990b1e165c4cb87710e061ce42a3836519fe04ac0ac8a4f020a007c5df889a80d31b4c35686790a321afc1e186d30d5a29bc1ab86790a321afc233882f09460adc018898b0c4219a42de85c50d6201a456986831276163c4cb84b30ad22a94663811903960dc2034c953019a061401287eb09fa1dc404988b706ca099c198889a80c31b4c02286ad0946013433c8031019a114c275806100d228f430a835706a21afc28b80d10bc6152c2b286b1185a14bc1d686350b1a08d416481ad043d01a6018804d008a1b4c356806109d6128c0668185004a1adc03484350a2a136c068c67918e20f7c21d828f03da266a034c4eb0cf20a840348ba709b60fca034c4eb0a2e0fcc297851480c313ac33c851914de2e9c26d83df002e0064007866105961992022c0310db601344c880610cae1a1434e869b17d22e3c022806907722632034c6db12ea24944ab8831019a01a44c384ff07c224f2034c66b0876128c0668185004a14ec2c886830fbe1fac3f087c10ee21c0c4de853f17520d9467f812b01a2025c12481050e21011636d869d0d362e3c1dc86db0d3a1a6c5c78be910660adc022840b0db62634233892512ae20c408e40458a32252c52986c50c320112030c0310db620cc4c884a3009a033403489750cd60a840408435074e01846458b4d127a261c2cd8a13182101860188185009a1b6c4c8806912ea20cc1508081074e10d4066898d0762339457687990b2e1ce449e815900ba328c0308535014d0fd667088b8874f20cc4a842a18cf2252c554406980621b6c4928957106620c42518679056e03340c2802508ce14645378ab9189a2af45d383510c1226344748069171e047431482a10fd61f843b889bd06ca091622d864b16060912150c44b131a14642298ad3074e24f415084b316da0b2c50d4245830a009412243a795a624f4259805d1799047633484a3019a061401283f5023a19041d38b0287eb19a425180cd030a0094324864b08b60e9e3c787990f821dc40498365049209942c788ee823b128c0668185004a047420b83650eda1cd44de83fa80d3102c1fa86db131a19a40488467124a255c41884a3019a06140128069023a1904347869116061e0c3c787990eee1f043b8870301260d940958247074d01a636d892512ae20c425180cd030a0094034411d8122128c0668185004a105c08e8364882f128c0c2802504ca23bc2c78683048b1f7c12287ea879326f457d42458ec6024c12282dc80d3192c145845b0f321dc4381873901260d94095815904ce007c034421189060f241d7411d8ed61db43b787630e6a1ca416e8bb119fe26f422d89d5087a105c108404d8dc200c406684a3023a01344678973034b041c301404d8da600c45a981a50d5a13ac20c804d119212844668a3d0cea185460186bf06b6145c12d856516d1128627584a3006203340c2802518e6145421788c307c3165c576404d806206145a981a50da61ab427584a3019a013451e86750c2a300c250835b0a2e096c1f085658bc62302026c4a300620094026828511ca237c0838cff0e4a1cac4e482370fd20af42bb86828a2b18442f18ab10c6a163c13286830e1a0d9220cc03116a6069406684191192136c28a4561870e2bd228ac80909d62da437c8947086a283220cc6d30d5a13ac2518031019a061420c86750c2a128428b851507c30f8421d8c708a2b28f42f186b105ce230220cc6d30d5a13ac251804d04fa145419386b10bc6136c20c45159162041c3d8441984fa192c638899b020e278a1f0c5010a2e319c638404d89d6128c01880cd030a00943ac8107128a244c4b8804d126610bc5f583c78b622ac20d2c6db16a6128c0128975183623440838cff0e4a1cac4e482370fd20af41d1868303c6163c2bb8b31131904762518031019a1b4c33b851907c21ab453784a104c6135c467811d11ce08341ad828502ee06941e1c61b09d6136c53f41a58da61ab426b88cf0cda254c4908a6f0a3219dc2508263094603340c280250246262c31081a5009a16f449d84b3083214dc50d845b078e0f0c4de8bc70fc2265c341411d919e29bc28c86770942119c1aa851509b613ac08e45158b7a171435882e5064e198c45b84390ef1135e53785190cee12841318ba7189a13ac216820d06b606240bb83af0906198422583de885b13ac33b8519174e29bc233835509b604721f0c3e108571b6c4c843e180620f8431f86770a322e9c25180cd030a009433686db11d20a143ac80fd0856196434e848308fa2e3c25983b9075d10ae4748285124a255c5378ab9189a18644c6820d009a062449e43e18c7e00c436d827b8d3e29bc4198947086a31344c68ab90c120d54229895107c209ec215893d096616c402e86390bae0f5c1508b6c8857192433684a315a6165c3ef87eb0f821c0c2be82b919fd0f8649289570cda146425180cd030a00943ac80fd009a24f425985b11436112c2eb404d8cda128c56987df0fd62724381804c834b10e40d284d708f9))) (q (ReplayFast.packedGroup 6 0x1dc43ef89c912ea125c46881070cda20c44928129024a00840e4804d15f20af41b28d01050e091c13487090e8607ac1d2805283930084025866d1066255c19d833d067e0d040e48be910fa02f410183b3097227745038091076219d4554420392ea041c418892512ae24f41d6804f0dea1c443768bc10586078c0f28a99131906060f888330b1e08442178a830406261c0c08591011e263427284d90a3a19d45d38b8e840707641014211927a0eb42cb859b131a27444c34203897210bc55083b11939072619d833d11d20c944ed8c89039107f61b5836d08dd07ee1428b0a83e3146433b8ba712b907b600f81e18db625a20d6c91f09be2e220d2c5e9167106762d881d507222d7a0c8cc6d1a11058e0fa8c0e82b706fc5f9415199ae0b0a056c4ad1779029e2378471098e144202acd0b137d00960e18c16803f1b4c012801f00aa23ac18089950d5a07f202ac0550da600945664055804a1b4c00f805510fe0c5444f8319132a029c48f4055804a1b4c56680250da6058a012c01f015a015448686d3004a1ab417c8a21147e243417c84eb19ea1ac417f84db0bd61422090c315061e217a056c0ad004a015436986ad003e0be40908a21147d048600f86e310ea0c5444a40ad804a015436986ad003e0be435884db0dc20be408c831519da21ea02ac6d3004a1ab400f82f909de1b8c3708c68804b007c012869f0d3a1a6c0f08a770db623a45c7801f05fe21f417c81d11596306a012c01f00aa009405688e905fe21f2056c3190602218a012c01f00aa204c36d8025059e22e2012ca750dc2015436d88d10cda21f406684a3004a02b467f875907921c9a056c0550db6264443e810704f625d202ac01f00aa29dc05686db106629d460d82a104ee10d42768a6d03e102b60568a74823b1a0c4e68af8815b015400f81e114ee1b6c47488d1050a19b425182f9004a07443708c1b06c602b413a8975020e2be45da875f13921404395873d0fbe04940948b330d0602ec02583a3076e163c15a893d05ee082432f8293184a097c0fd40ad8406264202aca75003e02b41898833115a0be408e829706a20d344d087f718b62f4c0c8800f00de015208eca35015b02b405cc6db117102b653a8291003e0be409180ad0ca619dc33c815109da137408e82b50172048208ec14d05f203b406f815b023a318c00c4151829a01cc0e88b130db60972090c1c9062e338a08ec11d04b902b660d8291003e114c05682f909da13741ef8ba70c22147429781510c6a254413a812082a316fc35080b70cc504860088009002620cc08ec3170f4102b628c80ac82332e2459485e3113502e60a18bd101720d54090402f8896147c23e401f803e1b4c0ce887f030a054446986e11326046445d80470dc6260406986db132a128c41b895b004a04744c48117127e10bc2d88a4b113e06fc55d87550dfa26bc39589d30ede1f843418591131e00bc4bb85611439047627580d308a6339c59281b517aa04720cec01f0da61b8c4c081638db613bc4ca41518da6007c08c88bb0dc6260436d899509d6034c251892912b620d40128cf717b6040c3a687550dfa272439586ff13a61dbc3ff8a6709b62b9423081850f7610f4582836502b216cc04b8247184d04762f689430b561d8208cc2cf003e1b4c36d89950dc62604277887f019a0614370899319de262435684eb0946234c5748117127e10bc2d881190c621ac431c832709b6099447587bb148a183c3b7898f0fc62d2a08cc6d30dc609044c041178b361a0c068c7e1137a2b7a017c5a5085e12cc1d58bb308360f5408b802f06e1029e27585eb02c5024e0478947185101a64f98682809b234411b8974808b13e42f6840507fe33f42b8403188662a7a00fc6e1003e29d42518a3f008a1db437189af0062013451e835111c22e0416788b28063007c2518031008a1dbc3948cff0dc6209c3f18a3f0da629d4356806911961854601866d020e1a0c4b6858f190e2544319840106c10116018801f094628fc3698a750d5a06140a6802508a60d9413280450cf201340498a3c808b0094018818506ca099400f8a3f0da629d4356814d08a6011451e86750127185405386be809b00c453a80cd009a1db43b786e3137a1f8c4bd86690d06163c2c8897900c2076427d88b2809b00c453a80cd030a00941b286e3129225ec334804d0b9a17d42f6889512f2099c2c886830fd61f843818739137a289467f812b151e27e41158c2f02ca0542026c669104e25241328679056e1b4c0188a750d5a0534091819d019a061402683511296238404987e1137a339412240938cd22b4c34189350b1e30aa026c82708a601342ac896d09f22bb41ff8b7c80d300c400f8a7509460334022876d0ede26bc4de87e30dc629244bd88cb0d0633dc2c78591116625e40ec897d00c317b456d8570808b1b4c018801f14ea1ab425180cd030a00941b282650dc628fc524897b1196024c358806900c2114c0a680a71196292436986ad0946033401281230cee1afc30c80d1008a03f40bb89ff06b60c9c45940d188a610e4225845b09f226f41ff87e108ba18e2053c6bd099a2d8427c4093929203340c285cd0bea17b444a897904ce164434187eb0fc21c0c4de8a2519fe04ac4fc8103185d01a641386d30d5a0534091819d019a0614229804d00c306944b6404d8cee) (q (ReplayFast.packedGroup 6 0xdc6004837086ef00241bb43ed80120fb2395c00914550fbe00483ee86eb00241ba43e380120f8a394c0091055028e00480a28e4b00244a547238012251a137c00904dd1c8600488f4811f0024047471589262b42386c1ef09ad1bfe0658bb68dfb00241f786fd0dfd1be636d86f90fb51bfe37187dc8df300241f7801f0df21fba37ec52918fd1be63718c7e886716c42198bf88dbb032c363c31f137d0aae06b831f05ee0aac3aa86fd13a61fd42b9cb030d550bde322864b0f25016617b80588aa315cc2a8409f8ae6027a35bcc1900b10f0e1e1805885130a2402c416382c60162045c08b00b11a8e55680588d4330f402c468f9892016233fca8d00b119f666180588333066402c467b949a016233ac5730d6d19964fa80588c9f15cc351463f99160162311c9a700b1120624080588c4330b402c461f914e016230dcab700b1067e0cf80588c2f1c5402c4615964201622c5c58b00b1183e60a805881f715cc07d460795ba0162301c95900b117f659580588bd3303402c45c9947a01622dfcc1300b116a660180588b4f274402c45a5975a01622d1cb7900b1168646080588b3f242402c458d969e01622c4cb1b00b1161e58e80588b0b2b0c02c4583948601620fcc1f900b107ce0f9805883df07bc02c43ab875601622c0c61700b115f630f80588aef186c02c456d8c1e01622a6c54d00b107d60fa80588acb19d402c45618cf601622aec5a700b115662d180588a9716a402c45458cfa016229fc5a100b114d62d280588a2b15cc3f645098ae6188227fc58d00b1135e2c38058898f161402c442d8b1201621fdc58300b10fce2b9899687c3185402c43b18a9601621d7c54500b10bce2b983b0810f15cc31140858ae60eba009c59f00b1002600482f2802309f44eb81bf0ab900261f9869500120044009842d0f5e0f8415b8087010a0fec41384e70fde1f3c36986e10f4a20bc30885e31572208c245843b0832201468186b1064e0d6c10f8ceb0d81106613e831116890fce00980090022106426d83f2885b004c0048011085a1062250c0d3037e28ba23fc5e10c6110b627782f28837128c18b8bf685ef19d430a82f6860b0c1465743e18026004400483e10fde20243e7801f05a21fea1f9c4eb07e50f86009800900220f8420cc7dd07f71b8c40743e189ce0bce40786db1065016602c88fe816b1a7c36086c3016a2c9c17782ed053e280205ac015053a28041784059816a0bcc45a84a110f20c4420c896508fe016444c86dd12f60bcc45a86d3131e0fec370898b09de106c43c80d709f9016620c83e100b10fee36e897b0d320fec416849f091624e44b88a6f0a322acc4a343e18dba25ec17988b5061e2594369898f08fe1a641f084a110f2135c466842d098d135e16883fa898f0bcc45a827d12e210ec5a244a18dba13bc4bd447f88fe1284261c6d30d59128647284a1044e0bcc36e84c312f511fe02c86dd08fe25ea261cbcf0d61128602c86d3131e1b744bd889905e622d4277887909ce259406b8b0f135e1f8420dc2f30dba25ec34985f509ce259445a804707c21a0c2c789a90c2209d431c842908350f861fd86dd12f620b41f0848b11ea25c424cc61915710fee24c896507f610644c640d18946034c02380d104ed126642a801f11fd11fe2f185f30835106636e84e712f5103625e8ca88483166c4d6824085e723fc1798965003e0b4c42a42f385e60fec4c68699064e137c2788c6b0d620fec4c6840d11fd0fee36d88fe8793151c04642f391fe0b3c46686db131a19b436e897b0832259417989830da6263c35683c91316135c2758971091610ec26d8c6b07f61a0c2c7859b156210bc49c43fb8fc226f422c837f127210bc1e342f38dba25ec20c88ff0db626341fd898f0d5a13ac26d82f318d60cc435780590a8e184400685cb050e087c36282530a5e318220cc8ff0db6139c4c643a9852a235a179c4eb09b610646208c6a814f0bcc1d487ad014d119e21784b91939040e081817f024911763288c5c8837136c63544198d2e1a5463544178cee1b02206c5e300b10fee36988fe87c3122c24f86d312e224e40c4898e87931b8447f43c58bc217bc00740f589b203d218bc6690b2e0e9418b411b944a1fc456240bf817e046a1e1c54515ad073e2d78cba82271134089847e82cf110c2208bcb18761c8a086c2c3057e059c086400d801a073c5c943b98d362ee21dbc30f17ad0d7e1af8886874f16642c0436d8bfa17a4495436b8d161e421b1c50117dd062e027818b02510d7e2f58cda869b21942f18cd8813f027c041843318450cfe16a83a30e9a1e6c5f24317820e1e6c11b8be10d8e11c2181c9c705550c06192886485ff10cc31b42f78d3a2aaa16ac27f037e0c0c15242cb99321ab2164c0d301960a8647b84f510c90a26460848103520a1e173825b043d09ee254868284ef12ac4dc425d8d96240a124c3e507e21812122c0e3162509062cd84ab157d08ae2d68cdc8423276434141f7808e12642cd868303ee1f82101c5ab193d07260cd89aa830319ac1d285970afd01a6249866900d22bda058c4150fa21832026ca7503da048c36d889d05aa1b6c60d81f112ea125c46881070cda20c4492801f0546060434187df0fd601344e48703062a0d8c1af8129024a2be40108289050e02c2026c6db183607c464087eb0e06) (ReplayFast.packedGroup 6 0x8743e087df11e61b6c37186d30d06255c000895b0d5a0624232801f0916212c4a284990e4106264ad8467125a139c0c4894109162512279c31b13ad0d861b0895309631b84479446795a61196273894086c3011c1b587df0f8208742cb836112591036365895686c316b4151840d082a0d84425436b881a0dac4258047082a24b45698715128225140f8895b0d96139c4ab44158b5a12fc02f842f07aa0bcc20a845792b6105e36988f2882b10bc541872103110dae1b5840d80020ea637188f286d7011c136892d024616b4151836186c203d627280f486c3250416ac01f11e509b62558ad081eb0e4423384b9154e0bcc22284e901e908a624980da843b104420a857a840f13cc5d241dd81e60772050c27304da023a000c00111f5027604e80a1047a2b2410440018db600020fdc7f1137a0c842b9416d8b5e2b1a09bc28506d503a61c8805f01d210340e581db05e61cac22280dd08c904d62a4837682230ebc33140ff8756044a053ca0b0d0501161f086be8003011445982d311f61b8447d8851003e25844bf8045116625f4000897903b216b459d8c7e8003214402288b3059e232c000896d020e222c336897d11f6007c4b0897f104a252436989810d260ea41938331066623843f9889510ea2dac0fd8207043a1d7c13482670b22166c39e83e10aca029c35f81370a0205b2052c55d09ad000647d897f00021a4c471400191f61b4c02288b3059e232c4bf8417064e23841428331112a23ec3f982f910a20b541b08b6b003e258411484450cda25f441289491302029433b811112f2198c29c845706ca09a413384b10fbe1f844e48a2517220afc03f81e30e8e153c07f801d000207043ee813503d503fe16080ff122e25243778b0103722444165454f8b22166c1f0858b126912c613b8683126a16442f48c7e88af1114336876b0ede27243f182c104ee1a0c07e89350b2212bc2c1441790a223ec00f896112fe1b4c35683a9999225fa1b0c045116623ec00f896112fe196c1578cc885ab23ec428801f14b62582114c85111f6007c4b086d3130225fc349804511660a4c22286770cc6153c63f421d8cda21444b6888b14ba07ea09ac2850cda164434187df0fd61f844e487630ee228941608365151e03f411483a9026a0b6a088c8fb10a2007c4b0897f108e222c2d8867718fe1abc1b040618d2a0ec42b685ca808b23ec022897f147e018468882d505460534088833711c61a4c6038c7e8223053434c845718fe26ac35980a512f2164416a8895037e14ec34c830f0546178c30886b10222021410e89c105ce232c2e58b65199a2d6c328854f06f212144ce811315461f7210ec4170d82267433c8b5b1195044630885b1097a017c31987610e5a194432981110b960e4c10e872a88af0b5444a804710a2032c3698981014a25e40df8591076e1d4c4d789c50fc22a3c13b86830b9a24d444585b10cee31fc1b0c6110ec102964c085ed0b5a13c463f8ab10c22311405242d58c4a06b427a887504ea17d402388e111c61a4c26f8c7f09e229b430886330b5a16c44bc8935010a10dc041808106c20b544288b09136209da1b0cc350a4619e41ad86c485ab105c25889a480c325fc51f806100890b2e349815c80c3018463f869511c605762b2879280c3178c63f404592fe23ec16582d5008a01840ae8999147e17344b080470da626042fa85ed112a25e42d281bf11c214c43df8591126a17242d487230e5a18fa0aec5cd12c21b4c4c0801f10a21e841538753138a180c44a8a3f0c4a17b42f9836112f2321c0df8a8f07c101864bf82d5008a23ec188830f10ea1ddc44a404585961ac41658961008e23ec36989810eda0be43bc8793003e2144030848513322d643d085b1054e1d843a686090f8201144bc85910a7615ec1d18b3f165a057427c4045930216c43b0861112c223ec00f8851008a29540e785710a920ddc2028b47099a31ba022c98112c223ec00f885103b607540e587dd08ae2d1c266804480c3011c47d86d313021e4c00f885109fa2b4c34189350b1e164402f876112f218443d2896d096e1e84153875513a61184030837903b6072c1eb87dd084e2d1c26680168f4b10ec58c87a184fa0b44465477992c219dc33c896d1332232c21d87788edb28fc47d42d592c225fc16580d710ea1db416a83350d611e4e1f0855d0ec10b5644a896101ae21d447d86d313020b2c16a8979147e115e27b84e318de151c358832d0b5a0aa40ae86330396172c138821e85ab258406b887505961ac419688e1008e23ec369898109ee138c63781bf05aa1d4c4d789c50fc228fc0ae87830d0626645ac8457145a17a23c1c58f0b2215943b0476d92c2035c43a88fb12fe0b2c3b689790f0623841968ccb0bc628fa3bbc77712fd1e0e2d288950c0717d451f45a58b9a258402386d3130206fc16a87bf0e9a1d4c49a879b138a2a3c2a58565147e17cc1f085c90b521afc39685010c06097c26b85e318de321c1d185a513322f923bbc5eb0bfe2d723b6c5ed147d1d8636086bf0c661f940bd872304aa1c941ad475995fa1f823a1c31b17ad108e02784228e7f005410c80730291180611386008013002463b4039801200e2049c00901250126004804881d30024074473580122af230dc0090c35180e00486028e5f00245e241cd80120732396c00912a1))))) (q (q (q (ReplayFast.packedGroup 6 0x302c3718677096a13a459f8ba708f61d0409783ff00010cce33482770fd61dc43ef89c90b2214ec48782f906660c9c43888dd030a00b4142833d148a09a4253453d8d4a1b34026896a862f0b3c4b188c7062e25ac38a83a509260ecc2c88669020e09dc3ef879b046e2f8435a853c862f231c21387df062e1c56169884c8e23042423747018da623da37ac13902761502379c4e908f11bbe19889fa8bff17fc30d89688bff0cc42ff86b10d5a1a5434b87410da212f22ffc61b12d217fc2f5874109b617d436f89668aa31544331426f84de18d2287c6ad0a1d1af64b386b1103a178c2bc467b8da625aa338c5b10c65194e21783d48c2710a421a808f0e82184c2f186328c7f10d40004621996e21c2207cba70e81100e2fb85e50e81025613a86330b6224c431180850c6a107c2c781b5121e1b1419d840312be124c1d28621118e109c3ef87eb0fd2272418b87710e7621341dd83bf05a600ac457827d0db6200c4b4810b0d261ac420782f9012e02541b246218d8a19e439286bf174e2d4434e874088071b1431a8677190e1afc5d387410cb22d442018483047a05dc12d808e8c371b6c47b40ad8b6202b2301c67709d21b0a2d2c05d0411168e27686bd0b0f1cb431b458389b612f41d4457989b61d0226ac4d50a39153e59d8c7a82a704e405e815288ff15b423f40458aca01122a6c6ed0825150e66c886482cf159c2b48379036a2782013c02702cd001601380048a83009c4d1453f804e1c02253c027094d0dbe013836e8a6f009c61d4533804e2f2a296c02717910d2e013834a868f009c1a34529804e27f21c5c027071512c6013891a88d7009c3794465804e1dca22bc0270e2101fe013807e8827009c37a41c5804e0712208c0270a81103e0138a8a87bb009c4ee43db81a628c41f443d9893e1a0a01cc3dd07b60f6435686970d2a195c00b80190072159c2d686cf14fd0f7660484bc87b71a5c34a86ad0aa60f6a1ecc6ad0d2e1a5432b855307b2005c00c800f06e215bc1edc6cf129d0f6632b85f9080a15ba1d4c6d312550b5636788568573192415c818085531e6c4e4866d094610ec083879108de15e416140f59076007c4434027804e03d44ab421d983e0f520ffc4b308f1062631b81ff09ad03d636d88f280fb076459d407b8f8201ea02cc53f075e29f2013c8f30752009c258895300b21b4c4ad80778cee13a45d34059875212f429440278752251401388f300b219bc2098411085a250400f843b0916212c235879f0f361c6c3ef86e112a601dc496842f0d0612fc00084db032603d2013c45709d613b402c894500fa24b407a802703121f7c10e41898cde104c2088188804f016401388ab092e0b4c425421d80b219bc34140f580b2163c2ca859112a60aec39680ad885e18e203ec0590b2e251424980ad00f71f7c213407780b2165c337802711560f741ed83d900fa01ec03b821d055214e40468828815b19bc209879b0f8203d406d405991e60164370895280b30164056895b0aca1a4c357879280b302b44ad869300b224b4208840f103a1ac42e682d51282127c232894d0b360dfc1dd8b710ef6191c5f3446580b202b44ad8693103a1ac416a81990bce254c36f852c85ab10b426f86df05aa178c4a940ad815a01644968411081e199c2cd86d10a661a0c3f4873b07760dfc2324533893e11962168940815b0f741ed83d900fa01ec03b882900b224b405688ab0cf6119202cc05911e514be2a681ef03e10f4e1ea83d307fa003a296c81d0a53136c16a41a789d21afa002c005034d129e3388b00862f125418b441d8cde10721f2c03f191d0e9e2ea83a683230f940c84423894e108a06dc66f01b5109e337871480d3164c034418b894e062a07fc4b701fd052e213814a82b70c3c0ad45258b5a1da2291c42d14d513e629484f8886f14a421b451d8a52149228dc5290a45000629b80008337066c00041938326000226ec4dd0001136e26d800089b3136400044ad895a000225ac4b5000112ce2598000897f12fc00045198a66000221ac435000110c62188000885f10bc00045178a5e0002277c51b000113b628e800089d7145c00044e98a320002214c42900011396272800089cf13b400044bd89d6000225dc4e90001065e0cb8000897313bc00044998a5a0002233c4bb000110b62738000882f12e4000441588162b5202cc3a900021b4c370895b12a6188402c85e30be60b52206c56d155d0dae2fc85a285ab006400b800f0ef907c62b083ab085902b647986e1075200041d9802712a6157420b895b07c226dc47980ad075a161c26b865703e616a404740ad8c3607c4056884a855314ec2c9821c83131e6c3e0846b01eb191c10e4027804e000407a81890552254a0c4c0270dbe000207ac6d912ad009e0c4853b129a0a8c2588953004e16ac16a894101ea03a625e80e885ab062429d894d0962254c01382d5082a212a056c01f1281009e0c4836b12b610342a186470c92242c03b8819082610442078047010a24b42cb841d128a19dc056894115a6127c3f587e9157e27a439d82a70e92031c1df80271645107611489d90e291036206886d062223ca206c4ef12ae0c4c479436b88ca1034154c1890a762534324853906d60aa42d687eb036a10744aa44658d9e254a1b0c1cb0072159a0c4c4b112a6011c1b0894d0b22) (q (ReplayFast.packedGroup 6 0xac64d44818902224416880f48903221c2bc84808a5f152c2974481910e117e36d889c88a305ec22f41af8d6206ac26d84bd124506ae357869507e2159424085770b421afc0bd8287035e00542c481ab0c3e11cc22f842d08a11a062d985408983000421684c08cf716c417046538bf2179c00b464588ca2fb2170c05f097e194a16dc2db0c8a0b8230bc5ad152d171e370802e8b3f0a04373447b86fa17745b8445f899a146a1f9c6df0da2264a0c9c19b0326023a1b0c227066d00be02386e318360d844c2842d12ce007c0178857090a12fc25a893b18f225cc1bf819f8d0610ec504402f8cf621ec18883610da6264c60d86ad0dc6007c06b8857005e117c46783f30c2e25cc245847b033e1a0223dc0470e9d0fce4c28047127631e424f837f0d06029c3f5864b13d500be00f88570cf621ec06b847b06c22614369899318361ab43718047076e1d343aa89af1392274c3f0802f127631e41ec402f808e0fcc341848b12e619dc274860308621afc19d872504c6023c4678115165e00bc2e343f38b1e0fcc3408ce50b3e0eac4b9447b98361b8c25c847b18361b8c43d80d70d7911ee23d86e318361a0625e84db14fd11ee1b086d31326306c35686e3008e11ec113832b08be239c4678b0f135e1f840cf8683090a10b44b3801f0916127c42b89731276185e27484310e4a180a218c19b086200020cfc6790b1e0fcc63c859f076215dc0fa83ab033d11ee17c8361130a1b4c4c98c1b0d5a1b8c02382a3113606fc1db874d135e27243e087e10cf61bec19d89c1119e09f443482bf0c2e03f40f1847b157e163c1f983b10aca15dc263447b808e1a0436689730cee13a435f847b0c1215dc1d18af28df7011c301848112e60fcc34186cd89161af621689668cf716d460d461786c21b8c2428abf18f212fc20b861686c31b4c4c98c1b0d5a1b8c33d8b870d6212f421684b905f229fc4b3887b0a8e007c06b88570d7a12fc35a848b12e619dc2748b470d9a0d842b446cd8cf61b8c60d86d30d5a2e1c25e8a7f085a259c35882f90a8e12e443d80d70b5e1af235ac0470d6a059a35ec967008e24ec653849f0d6b163c3a7467b98361b8c26d445f88be1b8c60d842d12ce32b425c887a8c4f0c44689461790ae007c4b341f183e2185c0f180fd0bfd117e33d8973135e1f843aa89d30e9a1f044e4866d0da61b8c60d86ad132619dc27486030d7e0cec304880301fa10b425c84bd09b6259c3bf8a7f0232007c06b85770b8a215c56984b5127611ec23e83a30872189c22f868106f215ec623853b130919ee4d787e10dc6306c2168967091610ec313c4b908321dfa310c42f0c610c0618088d482db076c0b6461b85a6210a309c32711a909060df85db04810e76214839c8bff011c58645c98b5a329a2dac6e3097100de01b89048b53032c18f80470946168e27e83e88a7b14f445d4037806e1e1229ec9050a7a25ac36d89950af31b8c216453d85a6216c00f890487430e9429d837f0fbe1f843f4879b0f82289439d8ce916662bdc2bd8ae715120eec0b4824f0b6a189c05843338b6210bc1eb41c98bba17440e44205893e166c1bf8ae283c326f4512845908c210f421f80d508aa07260dc854082f326f45128ae2805700ac01482ac806f1b8c36d89950d5a078401b89890bda16b435884bd085a299c26d82f912d6035c3dd854702cd00de0f086db132a1b8c216896b003e216c0bc893f097e00da0bcc6e30db626540f0842d12d6011c2cd837f0d061f844de8a6701ae118201bc96b0aa610bc2d8805f14960f5c44f8379037e072400084bd09b6175c1d0872d006e05e409941c9832607240cb872d011e21fc31b80d70b02164437d41e18db626543718205131207840df889f04ea17d4056893f093e10b44b54205890a1b6c4ca86e30b5a12f421684db12d61eec24f8b3b127e10bc10285d683c31a0424286db132a1b8c216896b003e127c245885b127e25dc21785b100be292c1eb83d5113e0de41d5830f0a7633345784095812a2cdc37181e1066619ea291c72d0c69025604a86d312d61b6c4b486930dc62cdc312804d0d7a12e419b4317837e2d6a17dc59705f5025659b86db12d21b8c369896b012a18440f642fb884e0e945ef4095966e1b6c4b485f50dc609d405689310b2e1b4c4b588dd009a22bc17d827f04ea17d431a80ad1262013445783170a2e257c04a8493157d01360268c0a85fb151c30885cb001a0a1c360404d809a0bf2207c56707fa18c218bc67709b613a418b404d809a1c520c6c5ed081d013647b870112d606342ff804d12d207642d68b3b082a1b8c2bc404d856e1a94026440f80720c9c358438f89d601120c6c61b071e302c0c689690a7a0cce2ae86930b9201142d484eb0b461cb43094317897a103a0f6c4db0665063647b86e30a7a1acc169884d03da1ab40c68c0b062e24c431280ad0d5e1af217ec2cf118d063629e86b305a6213418b893112c616443348c0b0c4a17fc44882650e5a23dc0f686ad05fa0634371842f09da1af419388dd0a461a0c3f5877106ca291419d8b9b118d148e24284970002257c0518602831b06340c2852285fb0bf418a862111b914f6380896a862f0c5c47b4333897a1d0218bc2cf118e258c60586250bfe224418b884d0a7a25a419984c30dc61af218bc31712be0ecc04286d312d6) (ReplayFast.packedGroup 6 0x10a429140518b6221240d58051107d06ae2c784b9107210b442680910bc601dc42785b11092210c335848908761a4c35987f908320f0441e86ef0d6206ac1d085ad10a50f06426885b0d260fdc42483c10b1e1a0c3a8807701210fde569815c8783216c2178ab101210bf6191869f1441058e1eb84b305e5024626d847280a319e452f885910861b8c028883d05fa214c048867914be216442186e300a220f417e885302c60f042f185f309b6320a1e0c6ef01ea136c25e8041190601dc42742fd8d261acc2f6850f085a136c25e86b105fa320a028ca5f10b2210c371869302c6014442985ed097210b43588839109a0be460e814f893e13f4569405194be216442186e300a202461bf842d1099014652f885910861b8c34983b302c602142cb86250d66104c3fc8845085a213424f8a4115a6070c0dd87e10fd20e844de8a250e76213c5d5814f0e6a009437580910f1a1c2402883c107ee1092207c5ef081d058e0b18a5f10b1058e1d98469075a058a239c4bd190511a61f08c870596178c2f98c82888f13a402244418a6a17f2209c047059e20f21dfc5e30be60ea21a2c5f101e90b6e1a289c90ec61ffc12582da8407080c45c43bb89b2266a1b6c1e30b490b863348cc0816710bc05942c589b61e9a159c4dd042106662df8cbd03310a06083848d024d09ae21d810715f2123448a42678032003c00b837284af0c6c2434251803e214a116c84f003e257a0eac1d501e908a6223836d0589084610884bd1a2d08465c784b910dd080e36d88a483bf0bcc33d40b383260002058cb5f01e9027e33783a50f361f040ef8ce88137247c07a407f84aa1b0201ac5ab007212fc4aa842f085a18e431884b909b612f412b892b03262cec308840d0a8e000401a808f05c213bc17940358b56020404f8527040611d423b84730266198c15980b3006901ee58488da809f1fa439d87eb0e06013c1df809b0251010624986690082070426a4041892619a426a807b074a124c2cd804115121cec3f4842680832bdc1d2859b0cd214ec2bd824f0372124c37186830fc2010451285d50ab501061d284930a7619a42cd87df0fc21fa43cd87c1144a1cec020857b0ab60eec66285dd0a66094429f403b8dc614ec2cd826b04ce02c40e081b9045a109c3f08a250ab614ec2cd8669084e1f7c3e0804115ee1fa439d879b13920e94249836906fa01fc01d83bf0a7e08a4212816b02d234043c5403b8b3614ec24984270fbe1e6c3e0836915ee01fc1d286690af6272401d821104520a0410982b908dd0a06325844308d21bb41608341082508a61d284930cd208a423884430dda042c209421180760df41b483a5092619a42cd853304222f0c20e421180761c2c37680510202084423740b184ce09ac1d284930a7619a42cd85a106d20df41c185890da61a0c03482fb0fbe1f843f4803f0f36289439d8a8f077e17442db860d016201443e581050a1a0a02082c3a501b611c422081050a5116de2e8837d06d21c2438582811786110406d45a1892619a426a458984ce09ac24986e30a7619a42cd837d084a1e243b286d30d060bec3f0860d144a174454745078a761f7c3e080410da60e821f2c4ad13cd0a062e885dd08c901fe33483a50af6093c020828107ca1d1c221807f04a311bc0b48228849b094412645058a76010448e857b049e141430680b10f96141c23241e18bba17444de859b06fe2dd40f0445f8cf219dc46443098aca0f843b0420f86121a3416f820f0de9055e1bf849f08c21e643ca8739138a2c5c57381c10372177411886f502ad0e76217839c85131abc2c4828903aa117a086c71f021916263578c4513bd0a264ef88f1085a129422f8589051228ca2c4c1b511e20be42cb8b5b03b22292240c787086d117e4ef8547085a185c2b44337837e158a16bc1bb0d01091e3128a0f0ce1009e323802681eb03d444342138b7216da0d7c3410581053e2ad8ae70a721ada07ac6e30db6227407a842d112103d636d889d0dc61b8407a88850da6227c44d8481110612e442e858905f2220465780d70eaa274c26d84bd19ca248c03b889281eb1b8407a889b0db6227437186d30d5a227c02284eb023206ba07ac481110603d436d889d0ede1f8c16b866d0dc61b8436986ad1136227c0a785910d06084c26d81188427121421688910916127c449888d09d2180c21780ad014600020a7c89b112e16b44aa84b909b612f419b807d124503d622f86e3029e099426d84bd085a12e449186d3113e03d4370889b02321844217863481eb224416b890d01ea1a542d9885d0902220c19e82130bce1ac416983368427223424f848111060a1433688891002225c652859b0d061f7c3f089c90ec626f451282bf08b211841238643087e035422a82dd0346084a0a7c48111060cf436d889d0dc61b8436986ad1136227c2bc858905f20d9417c88910902220c19e82d70cda136c25e86af0972248c0d7885d066e01dc3088893091610ec2d08ba70d8a19442e5820b050e003444b878315da1a0c0a787df0ec60b6a2d0c4bd09b6248c2808517083a2abc2d8888c8b131b6c44e86d30dc21ab437184db02321ac226ac59117f628b20bac17509a9157e280841c87f30e842134111807204421fbc3f907ee0f02141c1e3168607d2140c57b0afe093c0f4402b854a157c3eb82810506))) (q (ReplayFast.packedGroup 6 0x1ae072800902ea01ac0c7825d006d01ae0ba800901ca196c32a86d300d600da0c7c65b0caa01ae03586c282eb0394004819500d605d40c78655029a1b8c36d8c1b16c613ac1084195831e1b4c01b418f831e0a4414b88a502ea240c36c89030b4a22fc0cb84bb11ee065427586cb006d06564788453093e0bfc36b88fd050e0f142d68194832f19841c98a6082eb12e400484e301ca0cb427b800f0cb608e428e817502f6065a11cc32d00d6196c2b586b0832f0bb42e186b0832b197c2b38399194d01ae39182e505d201aa0c7c32900e20394004815f05d62b84049c0a103a608e2004c009032a065c0c786d90126240a004c00915b1024e32d86550daa1b9404980368773011c40b40098012065432a86cd006e1c8c1dc46cd8da2065a078c0f1000d087610e83cc8b1b078410243d7885e16321e9c38f006d0aae0df82aa860706fc01b86d312020f4c06b831b0d9a1b9c242849b091610bc47c818d0b62017c03c827d07ae164429d837906051bbe4d887428dcf1b4c06b831b0d9a011c02f87430eaa26bc4e987e10d0616443688079097e0ccc52388f88d9b23c424f82ff03190f4e01b86d10d9901e625b805f0b6217a42b083ab00f22cfc1e946cd800e12e434cc6d304b91a5e25e84db171a0d7c35845f581ae1d0a29ec197000d130e25d881281cf039c00342a1861e0a8217fc59b062d0b7618d8cae80f3158403c42a186360a8216dc4bb000d092e3f08426847f12e400341eb8bf608fa0aec85912ea343447441218b2216641f0828681ff16c417f40f38a7a11ba003c865000e21c436d857910f903ae30285f501c703ac07180f30df224da03cc54b00be14bc07f872a800f001c54e4025885209ba003c8650d2e1dfc3f589e90242219400f883905a6217c13e800710ee16fc18782a5036a0f0c3708b84800f219400f800710720b4c42f877f0fd627a434c812102b61b4c43f8a9308ee0572003c4c3000e217c374801f05a620e2003c4c302420a8c003887706c216fa003c4c310c609fc17c812110ce1ff4432801f10721dfc3ef87eb13d2295c54880c70376009400387310e8e01e4168886080f31d8c4e4827f008e0cf415f81eb00f20b6c125813f0d220b72261c8650242130c369887f14b20114358881d099a337a090c865003e20e4366812105a61c62090c6cd10ca2a6c43e801f10720b4c09085fb14b11b3643286e310ca29643668a9b10fa178c2f984db10dd1b3654d887d0d9a217c43284530da621fc3bf84c3003e20e433486b109b612f443786e110f6003403b861110ee21cc17987830916141c33d886a8d9b2194366877f0fd627a413e86e710ee275c2c88a9b10fa1b4c43f86690dde136c25e886f0dc20a1c03b827510e602b4245850710d51bbe4328a9b10fa11dc52c46e790ca2a6c43e86cd0efe1fac4f48bf3036a136c1088b3d14b11b36432869790c2007c16888388a7b05a4322423f88ee0cc435886950d2e1ab41d48275047d02f608080bd024900de01b853c8b1309b42c4402b93d2289401541af84ea02b2085c10b035d0aae2ed82aa8d7b137c27886068d03216400f89688cff212400f89308ce3089411e46078032181a08ec66d0239193e40e8c430c9b136c4954639808e09dc4214623887e031422d461f8646235230bc6d90fb5185645f88c7003e20fa128c25112c5135626a89de8c0f005c00781738df21f6204fc43b0a760dfc04f817284a3094447e42fd89aa1ac207ac2fd01e908a611480f4847f08fc07a4605911e03d2137c26f01e9100e20180f48bf733ec07a41dd83ba03d22fbc73f01e9028605080f4813b027407a45f58c2a03d2113c62301e902d611380b48493089c124422b845603d2122c24501e917c654280f48bdf341407a41ad835a03d20d2c1a501e9149629280f4833b067407a45eb989e03d2067c227019d179665580f48b7f19fc07a4259844e09622dcca2101e916de5b780f48b4b089c45645a198ca03d22c4c60701e901ce03980f48aeb315407a453f8eae03d2293c73701e907360e680f48a1f089c593450d93de03d2284cb1301e901be03780f480db01b407a4217842e03d211ac23501e9086e10d80f489ab17ac07a448d844e1812038c07101e9086610c80f4866b0cd407a4221844e088210fc227043d088e1138222847b08f407a423b847603d2121c24301e9121e2f280f488f717dc07a44778bea03d223ac5fb01e90cae19580f486470c8c07a41d383a603d20e3c1c701e909ce13980f484eb09d407a41d183a203d2194c32901e90cbe19780f48673089c19c41a78cee069a154c69905dd09ae21d848b0cda09ac154864d0fbe15d4341447384c61422234c047161210ae4d883e8850f24043718901005e22dc1698857003e259c216842b120104e6480802f116d02be1468139017a110c05787a308dd085610a80f481d316bc0744239847203d20c6c2d1117d00362a386ad0c22172c0c6850f001a087c14382530d8a145c6304425809a22ba210c01f15ca116c06686e910bd104e27284d912550fe6210847a86630cc407a43f790860e8637183c085ab0e8416a43d98b3a0f621e0c3a11922215a1d0c05110b60c263698842812326f43cb40518ff21acc3498051097a10b4048884d0bc601dc5588309109e193c217851710922e9c2448651194e165c1fc88528357) (q (ReplayFast.packedGroup 6 0x201a050c33d057d01b604080a100da074c12142a18a2a08f211ac00d04690a7e1948006851b0c94003428b8b4e111c1d642538db625a411a82398dc6003211ac6e1050d088626c8417072210bc2d58c9d154e1394133421189d200da107c4810c6107e62c0825f09ad07be15d8c57132107b6271800683c3065400341df801a24f20d3c4e1000d05f64da84a9085a2e0a015c7eb00561f820bbc1f9098d0586340890282af13b41ac86c482771a741c740fb89ba001a072c42b157502362178636801b136c0064035859e22fa006c00d006e0efc216803480ff07bc0d940618aba18c201ac00d006e160c01a86950d6215740304067893e26f4512858c80c3019c0068037006a01fc38086d301ca23c42cd856d00c218943198253046a05dc193821f0d421c342b083ac80cf00d400680370bda0ebc00984bd085a160c03f8ca6806b003401b8067011a1b4c2f680390d620be400680370b06151c25c8007085a23dc45280d701f600d404a40fb85aa128c35a408d80ce003401b83c90b05019e21681a702ae10bc00680370c4a1b4c5c580fb001a00dc02686d3101a23b4072853b0b2207ac33385b30d2a1ac430986e903be128c04688f90966033435882f9097210bc0068037015a16c4396863102c21824277821d00020e8c0be857b0f8e1f0c3b38739137a05642108b7b00ce018c032864b041e0d24294408d819a1a3440688ed0a76199c21d8b570f1e1e543c889c5051a0a2c046820d02760782046c43b0d1a0e141c381ed0119077e1e081df097e02b4138872d09de02ca106c80d11da14ec2c88a390ab607260e081c8834f003401b8625085a03942c881a7041a178c0d78156841b055c217800d006e0ea42f980fb8b6203ea0d3c70102ef00dc07286d302ee22920abc00d006e160c006803703ae16cc2f18695085a039438086d311e2069c45281eb0d621ba40ab80cd0c3507b637a81e18a16132a0d3c00d006e127c1bf86670972001c06b8a1308c105de01b8667060606fc02882d481cb1b4c47e409f81ae26fc4d88ad2812b178c1f385470b9102361bf8385070e0e2a03fc42f0a6a1032028c4a307d2034c3ac4045837e19ac24b8531008726b41ed82a08037033418d85a2801b12f40bb82cb001a136c04a892b0c0e005c00c800f06e20dcc00d84ed0a2e1a4c0bb804500a2010c3c0842d0e8213a4638843b0abd014630c807f0c69011600d851702ee13b435c85228037003426d8693085a24ac022801b0cf219dc5b480e500a208343c040518e82122c3528211087610644cd81eb0032003c00b8377011a014200dc693008a003426d8177085a1d040078019002e0dcc1bb837106ea24ac30380950d7e006c23c861901ca02cc0c987810002165c04f862f0ace1e9a0bbc00d02ea05dc33481ed034e164423b85f30b9a00340f081bf0d061f8451282210472006400780170f021bf457387ee84731a4c27584df084a2b9c3824221801a136c106c019001e005c30383730cf507b62f9800d085a136c0f68019001e005c245801b0cee1f120f0c1770b9a069c0c7c591031d069e2f985ed001a0b120c7c66917f905de2f9800d0d2601142758019001e005c1bb83730d6d025624c809480a301443d340958d26025430186c30d8a117433c860902ee1a4c0228675090a003435284db097a084421680e50e822da4303843b097e1064382899b05f6023429d87a6812b003404a81748293235423480f5859e229204ac09501061a4c0228485001a1a94312818f08a6007c1e084bf096a1c1426d84b9097a08440728019001e005c21d859706ee03d44d28679013e1e9c15d85c881eb005c00c869306a22da420c899b052203d419382210291063e006818f08ce07b20c7c00d0d7a07b204ac723031e10b404a418f8d260114242800d0d4a18942298177003e0f0425f84b50e0a19d426d84bd0422039400c800f002e165c54383770f921a0c28387a7057607645c94177801a05d625e864c801b1a4c3088175001a1464558818f0b621c12099c67f11e101461bf8040801b1a4c0ba80450c22178c21686c50d621afc32885cb05ce02540068c510cf20834000842f00a21c141d28489083e0d6c0bb80770cea165c3418aed0fd202ec39d8be30265014630886930bc610b40ba86c50d621afc32885cb05ce02540068679008a014430a801f083623c204ac09511ed05d63088174831f1a4c2f186350766069c35f86c50d62194405185cb09820b9c11a84b905a60d820abc2f911da2034309815711f9003634981a703c224cc24f818f001a23e20f0c42f078e1a4c0d380e4835708b447c418f89d613b434981a702ea31c42f981aa82eb178c27685170a45003634981a7008a1afc22f8ad30fd61f844f484b901ca001c0068cad1161039626d84bd18e1003634981eb144a01140d388210d66114c2f186b1001a25bc0f08ae680d71b6c42c401b86ea0dcc242848b0de61f12004c01b00120a7c14e806b09721f6a035c29d053e002436d87ce803701ac194829f053a002432d86170b721b7c00d406b85220a7c14e80090f920a5c3ea83e307de0dcc1f6865b0cbe1b643ed832d0dbe006c3e783a90d620c3c01b85cd129e004435b4009856601ac00484e301ca0cb427b800f02ea063c11c42b3897201aa11cc65b180e0fca0cbc8a514c2240a0cac14d0565) (ReplayFast.packedGroup 6 0x1a0c31d863d1451067e335819e81e7084413c803680830b6c26c840b0b9a010424385750f4e099c0078019002e1e0412e83670f8a166c33584930d061f7c3f0879b144a1fc40f486ab0d0a190432186870d12156c07982c5073d07a618c892a821319ac2cd84930d061f7c3cd86430d0e1a240794041801a01044c386db11f90106006840b091a16f42e0804102120e7c04281c184ba23e2084c2db001a102c24685b30b8216f40848041073e0c84006840b091a075c0e0842711e1070629d85b30b9a1f7c3f0879b144a1fc42ad8cb50d56190c34488f101e719ac24983a506fa03cc20e41098b9a00343128831124a24f41cf80850a7619a412e8975092601a421383a50456063c0d187df049e18340e0879b0f9a1d1437681e908861c42020c00d081612342de85c10b66173431286db1062249449e839f010a14ec334825d12ea124c034842700820e94115818f03461f7c1c1837d049e18343cd85330f9a11bc3a286ed021207a212ec21104f20f92114c2730451053e26c80fb12d2035c0a7411d850a04720c9cb83093e2122026c2d3009905460c983b6809b18ac31685bd0c52102c0068399099a134426984cf09b203ec026825d05960b140b086db108603340a882f906420c341a288d50a4e0a4417a82bb0aa1054602688430946058433485cd04ba0bdc184875b0e4e1f8456988f107420b3c30a82bf064a09e447c810702a20a0215fc6690676056415f836d011d0c264de87f10ae50976184801f04b90ede242849f000213342eb878087531b6c34043a183b212340e8439f8aba0a9401b83130a2e05ec2c34199841e0f4c15281988733181c495439184e600da107c2a50cae0a8c145819984ce0fea045c00d033217b4009808b0ada083a1c7c6d100190e3647c8497020e19b447883ad04ee1f7c4e48237057a0e940f1838b858a0292082c445095a09e410881050e510dce04f88f086c31b5c3658901058a0d7629a862082e303840b8422985660c4a10cc449039a08a2103c29f0432081c0a282f486b713543584359962a23e21abc609062102de33180b705e10d561d88307006e13fc10883ac86a70acc192426b81da037c3e74171806e11cc192416f875605c41d183ab173a23e20b1c501042233a447c415986760ba4176816f117e235400082850d1612cc13588f880bb16c4217808f0e5a0d4c02e815902c50d4e39685b102b210ca1a8c72d17fd0d3e165831286931824162853b045505360a68360865f053427c4075829a01d207bc14d01ed001e1978006866b0cd4003433989ce001a037c06f000d03b60768006865b13d40034329865a001a06fc0df000d05160a280068283050400341438286001a043c6b3010d00de35f8036864b1b0c01b43138d8200da188c6c5006d0c3e2768036860f15dc01b43038c3a00da17dc353006d0bb61aa803685d70d5c01b42e986b200da173c51f006d0b96290803685ab15f401b42cb8c3200da164c611006d0b161f0803685771aec01b42b386a200da152c565006d0a8e34e803685171a6c01b42798cee00da139c679006d09b634f8036820b12bc4f8405b80b60412002c5930a09000e001800483fb07f42964117893e045a028c04700a109a633785068037128c00d409d84e6027208ec4970239040601c864e815f0404057403b84d200ea115c66f05f506262ae818881430a14050410b8ce6042a059c4bf0165086e334826c81ff09e407f4207853a17da0f7c4bf0861073e009847e80fb16b403e419580460b220c8c275045500c613c803082fb00245f940558d2a01520afc55303dd055e2d5838c8277076c0e74121895605f2077c25311ed02fe1bc8333120102d6017890280ef19641cf881109b2003a022c8a5008a23e202ac5e7194100be00682868047007c12980230dc612ea011c6db01de249441886e1005e01dc02a85530012011c00380cb030a02d409087eb13d21c0c05f82ad054e04ac011859e8243007c12986e30442162449e40b58db603bc36980370dc200bc02a801f04a6011c3718221127a16b405a89af0fc209b41d7828b0276036451340b58db603bc00386d305460ce401b8b090c4e23a405a88d081df1b8411c802e81c313ac01b407780aa007c12984ab095205f411085c680ab1b8c02a8007003e12ec12940738db61b843718987001a261202ac05500e61b8411c898480e701cc02ac1850196007c1298009008e1b6c37086e30da600bc01b800d01c20edc4d787e100ee125c02a868301de234409081570e59038637186e1005e003436980370db60614065801f04a6002402380e104ea03bc3ef87eb0f8227a438189bf00f6049446880fd0cf230e463e860902420a0a077c2770d0624f42c883d681c3125c03bc6db12ea306c03b809389ca13645c740738db6261a038c253003e0e82004c009062216d400340098622001c18980090dc60652004c3070622001c038800906260c3c03982f907ce0fc410d85eb0b6e050404940718622001c187830700e60c4c17c868108a603842f787db00e2081c1f5821b01de02240408141069e0bb40af872306b903be187830706261a04229831107d6086c00382f900e617bc049c7db00e2024a070c0ef01c21f6a0acc429142902d633c83510169047e066818702b103661f38190807f0364063811f054900f601e803f0bfe)))) (q (q (ReplayFast.packedGroup 6 0xafc3ef87e113921d8c4de82bb174217342e785d908d608ec1218733041601bc11688d50d1600d4251866d050a2e441718cd5027e0304053422d852208b215fc3e90cda00d2140c0ef05a6210c354859b09460aec3f0828107d10aee1bf859b02f10a2e3528196822b0a8c1458606812716ec3064041801a0b240494025851e12d4108827901e61964151847d0aea010408a802484df005c13742b985d2023a14ec3310d2d0a56272828f09b20e62147c28b059203ca125c7eb0fc21c0c4de812508b603f454040898112092a146c303003105ce1e0885881db03b40b9425b854a0a2c1aa422984da08a2116c0070459081e1368206845b08b40a0808e84ab0a8c1e9425384c60bb4047425184da0bec1a740c5818a06ba125c30f016508e6159850c840f0a7410341f1896608440f840e5808e0392116c291023508763368497020e1a0c4e682c2842f0cec2388be10a020d5a026c33b068601320a0c26d05da050208dc26d05f6046a0a0c29f02820bc210ac6d30d960e3c4814213801a07a6367828683af118c1cd872f0e39072616888d0836312d41878cb8809b09b4191804c8327084412e83110746182417082c483031b5c14341658a821bd434882de82a302ac300414f84220c9205cc65b0cbe048c00f80ef01720a54149817302a2059437184d909ca003c36d86d30dc226440a7801702d30b242e54165803e15e40774151824602e4149829502e6007c077865b02a213c426f833105fa003a0a8c0b9051e0a4400f80ef0db61b8c0a8809282bb06c447441518cb6195432f86d3183602ac16485cb062600dc10b8c84829f0a4c148865b0caa087c287825b062502e605c86e1027102e611c8023017104f60ae88e9067a240a09bc3fb01e60eb2098c2c50625046e10a82ee81c711340b6837481471b8448140619172008c481404d8c0a14fc0714001801a114c00084bf02c10006006845300c20f9c1f88b49085e01342a985b1043a0bcc006890302c21b4c29e821100010186229842f009a00342c886690aa602ac0f080a300c21a0c3ef87e10f8226f408d860905c20e8c09885b1043904c625f84b310b2314c4ba411b815610bc4e74061885e0034251848b10b225d410880b3059618d412a8310809b0034030804d0589019e2cd849f00ce26ea030c00d023625a42a98925106202ac030866706ba24f40f4859b093e0dfc34187e1137a289422c8461087a10fc0e4845480c3003408d896901560d7449e859b093e0dfc0cf897501e61964151828b00820ffc030411b801a139426c8b8f0ada028c145839e818b1b2c00b40ab802e1b2c00b80a3801a013636989028053007c1294017801a00a400b82cb0146133426c80b30752005c05184d9001a01340cb40a3802e013431685bd0c5200a4217840b001a2e3c2eb899b082e12fc3a0860701f1005e205801701e61964151828b0081005e014800d002e133426884d901f60f4c17980a301de122c055819f15da0de406680c5075210bc25f800102620f3a062c67b108502ae0778311085e00342c7863704aa02cc0b086db108605641a840a391f20bcc33d822c802f003400b89750db623e200bc0c5002e02ac2e0839f005210bc31b82f30cf619ac006842f06a20c3c188839101460bb40008485082e03bc12881610c2a10ec29d85910d061f7c09b8c00815716c4014401984e60bac18940178052102c2d88019002e003c1b88267085e02aa062c029085e102c2f085ab078a099c00c801706e202ae1e684bf07310106133821104f211e425a8398805301042f0840b0052003408d8b8e805304f40558041068a173400684c5099a134407d83d3072203cc0148321136619a4569849f0fbe1f845fa879b0f8226f43f8836907020dec36d87b90c461aac20886870a8223e445f81e5030100a63348831124a24f4468897515a6127c2cb8aed0876067c1d287df0052031420e837b0f361f042088b33045605a415c82130c8904f6020800d0c4a04f40af84d912d104f609e811b8082178420586db125502ae02085e1068a102c00686250c5201341628085023602ac0a8814f126213643c04151877610920a7c5e1068a102c2e6831d027a0f143a08019002e0ddc2a7825d036a31c448c824a827b1364077411b927a057c45c80fb0636053a055c04d001a114c36d819680830104039c07311f9010620580410b1e075c162820f073d010600685cd008207a415d893103260034020840b05ee0fc45a484870b660aec0a882bf05ea03cc499866b0d061f843f887e90fbe24c40cf8aed0b9a07a405589ed023502ae3cd8385005202ec07989330876205448381b50aae06e4146850108da02ac2a086f10d121c4c39986ab02ca0c2c09e428d806e0e4432a88c3056a04dc14688d885ef003402082bb02a2102c15f82f501e624cc33586830fbe24c457680bb087617340f4848d0f02133407d83d307222a1c29d818f118622a40da81370a12236217ac041057624c400685cd03d201340c9c8a90db603e20a8c40b057e24c42458193126603cc31485bd0c5a18ac1658150857f0a8c1458780857700342e6804103d20aec24f80ee8577173414086830fc20aec1bf80ee85771fc451285cd02f2156c2b184250c8206fc3558403063e03ea140c63b0c7a011c5ec842483d324f44c389690b36127c1bf81790fc2) (q (ReplayFast.packedGroup 6 0x12c5f8401792ea041c24b866d183602e4091893d075a09dc1a487df0fd627243cd8771027a09b400b836506760c4c18883630549005e132803b0149001e0088009011a00040398007002e306a003c1230172008c45c8007030a19b449e82770fbe272460d829512ea007c09e4041858a05441ae40098022002403540258db60722004c2d3001202340e4400980220adc00080730012080c370815b04fa0a1c3a689c90f821b6c05f802512ea124c0208045127900963368105125e064a004c001002201cc04688b9009a1b8414380170012097401280850589002649e859b10622494370828704fa002433682b712ea0eb424983490d062d6c3ef87eb0376070c4e4876313d20a9c06186f70fa60314474815d0142078c1c5853b03ce08ac3068093124d031606282fb05da023c21a826e818b0c44187851704dd02961e982a5058a1574351840107bd013616d8000803f125408380eb009a18141d280bb046e341a003c00701e217c2000c001001a0a1c370801080030044052801f01de0044039808d018a24f40008c1a818b0b4424f82d3017f234410182590dc20bfc18b8287127a1644053408d8db60042022c42f0119007e00880ef003e01740398011008a1b6c25a82110dc20a1c00b8025017e0b2c162808f010a06c205fc19b0c7d011602280a581de007c02ec6db02e5011607782d116a61b6c4ba848b0dc20a1c022801784ea005c0564045927a166c341848b069209a411382550ae9009e14f81410236023a008c045085a01140088903004e0a540c0402780ba004442188f9092e03d401380bf12060c8403985db008a004442181bf04821b5c29888f11202163c0524045817e017413980111086009c03980ef018a240c356800d050e16640228211064a0acc0a4404580e6009c008805d017e03bc0628903001a0a1c2cc85d510860b3c02240c59086128c15580f4817f0b6c11f80f312020174008884300e602fc06a88f0817f03bc06880f480bb02fc21680bf002222fc421807312061b5c480829500ba16c4052c42f004e139426c80c480bb23e408384970cda23c41d6827706921f7c4e4879b00ba0c4419d8237057a0e940f180a480bb140418780e108e21cb41d2805c81e71b5c48140bf81de02fc006828701e603e205fc073004e004442188bf0cda03bc05f88f10946240c2ed80f9019a07ec36b879d0fc224041f485b1085e1644152836102de0b1412486a303120f44203892a81e701cc0088843019a166445f866d07d21f844de80270baa128c51289f9070e0e1405f88f101e62bb447c40f38d5a22fc25980f3042209e406684a30cda16641f487eb0e06040c3f089bd0fbe1f04406817513aa2dec12585b3060e0dbc0c1860b096103e611f8073004e004442188bf0cda03bc05f88f112061b5c48080d58b6210bc01380fb067203160a8892b059218c205fc0bf1206045c066823e817f09dc3f0837f0b36128c2ed817880230b4400840778b320a1a008c07700e600442cc8591050e029e21782c5011b02241a8401180e6280c013801100ee0b6c45f827d09e61d4c4e2805f08ce28642ed86d7017e0cda03bc8bf0022009c03988f10b3601dc24982db0eea280a03bc8bf11f2004408280fd04ba0214108827900e6119c0598027140604b4097827d011a13cc3a689c91006080419d832504b601da046c2db002101be108827904da03cc129832480bb0a942ae82c50d461004495401185a222fc07780b3004e01cc02e8903001a0a1c2ea8599047e01bc4788a03063606fc2fa877500221d343a9848b0a9627244e288f916ee07c2037c3d90fc226f4512820480bb0b4c07c88a4804f009c481842d004e240c14e88a5008e01cc00682870b3203bc037884309461a0c3f589e900ba01ec195869680df06340138903053a229402e80d7008e01cc00682870b321ab403788f904f2084407983250c12098c0ba83070a76045c47881ef011e06c417683a3108215ec5b9830480df009c481829d114a011c039800d050e166424586830fd627a465782f90d2d017619a8696804f009c037807305a6210c36b8901141e0a5404682cf117e029c1d983ad11f20d2433584970d061f7c3cd89c9020e01741428af9018a087202ec3b303a2235430f826d03ba09143e7853f06760e32013c06f00e6229402380d5004e210c36b8901141e0a5404688f9092e1a0c3f589e900f61b7413688bf04e608a41598251064a0b241a482c5061e0384495805d11e1009e36b8901014e01cc40688ed114a035436b8901141e0234037810d11f2063402384930d061f843f88a25063e09f45ad81bb038604242e786a70aaa009c38b410981561aac06086410212156a086c28f082502362c785910b360b1404688f081ab0b6c03740c58676078c1888363014902ce336818c80df02cc45280ef00de01cc36b8901014e166c1bf849f018a210c0668a11057d03162cd849f06fe067c476880d0246063433686830fbe1f844e489bd144a0aec22c84611742188c2e785d90c96035422a81c508ca068c08640b381de01bc039831f01ae1b5c4808a0f018a23c421785b1035e18dc243847b05960b14495859101c216a40598842818b011c2cd849f0e9d0306162822680df01cc36b8901141e0a2c03780a7818a23c2037c0ef03a2001c1698843094623b42cd837f0502) (ReplayFast.packedGroup 6 0x59c000410582da0002074c0e90001040e20a800081ff0dac00040f98ab20002079c665000103c6347800081db0f0c00040eb875e0002072c5850001037e33e800081bb0f1400040d582760002068c191000103260a58000818b069400040c38a4a0002060c19d000101260248000817f29e400040b394aa0002058c8a3000102be6368000814b312c00040a18c1e0002004c00914e102660588000812f207c000408d8bce0002040c1cb000101ee0ed800080f316ac0004073872a0002036c5f9000101ae1cb800080d315a400040678ade000202dc571000101462a48000809b151c0004043868a000201dc5ad000100d62f68000805f0764000402d8b5e0002015c2b10cc5004e00082a5075e004c06c82c50d460662004c553000300240004027805e22e200cc6cf016900460ef893a8003004400086cb00021b4c05a40118d9e0002004c6d10001001615283b1060e131a001c285068e129a000c0010dbe0004052800310160a1c162855d054a1ab4035803702f61cb431984cd1715000e05280730022002400188f10032009c45288430002166c29d802d0db2240c356802b01de024c30980050bba174401a88f9074a19a429d84a50b3620341678683045601a445f87df0fd6093c083870f0f361c0c0c581fc806b0a1c052807300020044004800311e2166c36c8903000a173400c8843005603bc01388a50d5a13c44ef82c901260c9c13c8313006e05ec2918437059e2692002c0a500e60044004800311e2006401388a50002166c25286690db2240c3568843005603bc04986130a7600b40c388ed006a23e41d280af07f2277c2d9803b0f6e1ef43cd87c10e762bdc1708423049e001402d403b894a166c29d88f9074a0fe44068a8f0ab606e429b85330a06107201ac027114a19a44218035144a1f8413b40358d5a024c01a859b0a76156c1be8a8f0372184c0168669050a1a0c3ef87eb0ec61ce422282790c260be435688ed101a0abc33189df0b8a054c2d9831306760592015c53b187e0dfc3cc87950e72271458b855b046208bc08f40279086032c37786388033000405286d912060004052800311e21294039859b00221ab400c80ef01260b4c17c88a5037e2d6c0c64019814a02cc00188f1101a0024008806700e5000e00086df014a000400c88430006202c14382c5054a16c4356806b01fe00dc19d817b0a021cb4047863305d60bec12f8b8b117e23542c584df050a23e45da80ee80070294000880b014a01cc0088009101a0ecc00c8843000212a401388a5059e02940398011001220341d98019108600042548027114a0a1c356800301de024c30982f9117e00ec47c82af005500ee33480730952164434187df13922e443f587030f820a1429d8187020e0474248821d017a04a412680c903ca0f74031809701321fa43d987e1144a1fac3a58739030e12a4406807302aa14ac26482d9041a08cc2ee838880571ab42d88279088a198c4ef86af0b8a0c4c01b863302f61cb2001c0a500e6004400483b30032210c00080cd101a12a401388a50cd216440c388ed059e1a0c4508a23117e1f7c3f587e10fd21f9c1c283870f821c0c4de87b30256040c311845b16f6192c01586eb08ca06e40f2800280571c243d480530a26026429540278cd216440df831b0d060394015401985a60294000880b050e00043568019054a01e403b4019814a063403980010022029445280090b221ab40df827d0eea13cc24d848f0ea603bc47c89c5012609e42228a39029a0e4c1bc89df007627dc06e83ee8013000405080a50012229436f80168013000403680a5108612a4050801100e6011c0df8019120200242ea8043074d006600c832d01dd006642181bf0d5a07dc4788027117e0134162806b01fe006415c404d8b220142013c843037e07dc47880d309521ab42508027093a0a94162804d11f200dc2f4808c80db0b4c050832d014a000454b80ef00e6004405288a5014200040c6849b037e02cc35681f711e216c401382a5058a01ac03c80ff006e23e4280817b011e0bec0fc833f11a9009e0df86ad0b22063c5ad85cd1385004600086e3014200040398027050e07ac23b88a50182011c2c88081108612a413d87df0fd61f044f4870300da22fc139801100f61bfc14b82b3045203f43048283059900464218591008e09ec3f08a25137a12a4476880d0d5a0cd4008835b11aa03bc0ca854304fe0f6c05f8b7b19a2275416b406d800201cc050802700d902060c6806d850e11dc06081eb114a283c35682b700da030c07781ad09be13c44ef82c9048e18d421b8081134a0c4c18882790a35030e2c880470936035c34189c309f901b63568040804f1b7c0004011866a1ab410382970566004411c802705e20d7c0368398817f0e1c0e18a2c81430284052c6e300010286405800080db050c03683e281271ac426f8b8a811b0b9c1cc4077858a01ac228803680d70a94098404d858a14d459a404b81be03b2022c2c508810046159801080830cd435881ed023100ee242848f06b1007e0a689df059208a200bc6e90d5a24041a686b080230514178400980ee01ca003c279029d00060088235002200240118001011a0fd2000c0110012048c03980010cda0234003804d062a061460d829512ea125c0838017082e16c421780410b220bcc34183d50fd6))) (q (q (ReplayFast.packedGroup 6 0x16543348843114a007c36b8903085a006c077401f800a229400b80030b2a210c00c80ef0dae11a4481813111a90066009842d12061b5c00140178026000c36b823f1205004e36f8003800a24043348843101a23b40418013003e03bc2518003016a00dc0668017026602142cb8ad315da1f7c3f587e103561f0438189bd03f609e4108801908c22dec22d85df0ba610e43238465090603f40938125076a05fc2bd857f049e115a00bc84301de020c00b807d005e053c1cc82a301c202ac002842f00f202b4052872d02b20c9201bc0051202020c001801f01de00ec00b807d005e0144099808515a61f7c3cd8163015600140778ad30fbe27240178669010601a405280bf0a72195c32e865f064a012c01b833b059e0ad430488bf060208ac14282c10d9206aa028c14f01f60e6200bc00d032d000e00289010106210c009801f01de005c36c8903006a00e40668187094619a440688ed0076014401786b100b6029408182f90c260de41978a17144613343c787990b2e00dc19289c90e061ce447882cb0256047c018808f00ca018c1748053117e1c2c0014051800a007c07780831086004c00b80cd0946240433488a50db203dc030831b0012006c01c80350d6213ec328865d0cbe165c0a6872711e2094437f803101aa023c07e81470269005e01d8051002e202a028c4a31202229436c806101a600e401a86b10a860be40268108803f001400989011086020c0008903003e052c042812111e2097447c8055117e016419080f5000a086c3f589e901962c24153805111a9016600f82da80ab001410d87df0f360e942cb8669101a01dc038401f8106004c00f80588003240401c809309be04b44ef827300020b2414680b1045201540d4821e803f240436c890300720234049801f01150166196880a808f010c01c808b09be09cc4ef8001009a054402c80968027001400989010086210c061804706f203bc25180cd010e06bc099809108c1021e06680430db2285c481879903d6026c4f488a516122352023c005120209d40a1803b0086020c060813b018a01a404288f1073214e426f89030db20974319804711f1004e05089030db2240402180830076050c0618275010e06bc0628013081218cc04c823d05960a7c11240a180720102043c9010076050c06180c5034e02ba041c21503d1003e00286250076010c061827501a218cc1fe8087001e020c10483cb086d023603e89de80d70014312803b00860344061814304ea030403581450c6610dc0418086811700e4312812d012501fe00283f102e101de002879b0b2e19a41d2811d020e085a038c1070eba08dc238804f03ce05ac1a5400f801e0012036c07f17c9019e4ba800d12e501463248229008f1824115401983062e62009c051038e01a2007c261010d001e32b865f009a0f7a002c00f059e003c1688013014e003c2a2807107ee03bc45284a3008e001c002813301160a1c2ce83d908d21f8446a89bd052e044421c8ae4800b004c0538071114a001c0778039001e1514075854b01fe04f400481f500320014080892b029a03841a940198026029c03888a5000e04f407586a501de002400c4007801e029c01c806701160a1c06481f501f203c400283ad0dbe001c25e82c700ee099a033c0a7001e1514075854b01fe02340648067016e07d40788105000a01b413382230222113c1ba80a1036502de2a580390a8a004c075829705660ca405b82a90bfa033c07240c9814e1a943688018811b00e409f83350d6101fe0878b3280db041414c40678a8a03ac16a817680b30a6c0a08066808b01cc0e9805a801f011405380e301d604f401780d901be01b404680c9054a03b402c822300fe03cc1b884db001d03ce01c8baf025d01fe01780eb052601fa02cc29109b60162071c045014e032411f813d0026003414380ef0772038c07981170fd627a416e8c92822f003414380ef07b21b8447840e3801a0a1c64980e3047e04f4009800d050e03bc07980d705ba1d544e98ce5001a2a52079c6e11149038e29780e28193011410980a7808a1a6406480a68097012c13540c9808a1a640c080eb058a157408d842f0192045c0cc40a781e603e4009811b014e058209bc0ab0159046e09b80eb058a046c1074137854a03ac162813681e7306c48140e3854a03ac10883ab01c607fa03bc56108960442022c6d1008a2e8a004c0d709360c6c36f800902190116022808b1581011636f8039054a03ac143804500ed03b615282d501e5036601780ec81470de402d40998132102412140598072054a009c0590d322e8c009828701b2028a079c1f301e5004e2ae801282a701b404683de8027052c0094059885a1b7c0a9805901160a1a02cc05909be0522096c12d117d054e35280d98d321b6406c403b80760a1a06cc0f902a60604009c0eb01b20b140098199051e0eb20a9c14b030100060eb800082a30864000408b8116000209ac1350001038e0718000812b0254000414f82ae000206cc0d90001052e11080008293057c000405580aa00020a2cb3d000104060808000828707540004141839a000209fc475000104f62df80008277168400041318bca0002097c65300010446088800080b30164000412d8512000201cc0390001046e20780008233153c0004117839e000203ec07d0001043635a80008213) (ReplayFast.packedGroup 5 0x400d80c280330a1c00c800d0dc6229400e801f117d00760008005002600e401a86b105f2007404a88f1013e150a00ec03501aa04d43e780810165006600182d10032080c01186e30026001436985a5050e00ec00e81a10102008401286db124a2344008827d0b2e127c569809f16b61f7c3f587e9004e06f44e4879b13d21cec4ba803f018e10ec1d2810b01b61eac58f85110e0e131400381490145008600180890e5a04da00ec005002600ec36985a5050e19a401080250db6004449288d10fb6165c24f8ad3013e09f400e807b16b61f7c3f587e9036e1e6c4f4873b007e031c3d58b1f0e0e009c4ba83a5000e01b41bc84c501ba016a013c28f03c100960028013007a20544e48bf68043000c25f805f00421caa011c001032d00860018057097e01cc19940198032007e16880028033001400982870086006401c800d0dc6126c45288bf0d62010417c80d7013e0434478813500f2011200cc001050e010c01d827501862e8c00c801b873a034200cc003000a050c02b803305420822009c0ef0003005c00c8001001a04e437080128033004c37082030006001400081390296021400c80e7002632fc05d801b00220b4446889bf0da626bc12e87e1084e25d200cc019000210b200cc0130dc2000c0098019036a080c0128005000204e40a58085002605f44d787e10036004421386d304ba019a00dc6db002700042168003000a03a40428013114a0004481801b0176039c16888bf0d8e1b2c4d7825d0fc2109c47c401b914a240c00d86d7003304e401d80188037000c0c68005000600040da84c3120603a404280130b2e2d6c365849303810066001800109b2119c0a28119015e2eea000c00305a61b7c37180190db2240c3688000803304e437186d9120601ac023401785a6000a009c003000a03a44784007800e0ef462c81bd00420ab2003c1230007001c00c8002800f000c003805d000e000c05c8013002e125c26c801b085a25d200dc003010609e4222825d09ca099c08a8096802f0014001801b002602e400380170106007c042825d059e00140c286e1050e0044033800d0b2e086c1d28831124a23443ef87eb020e1d7411b87030252049402781e503ce0d0405e80210a99006e00382da803300a4371805c802f000c36d8007000605cc01186e1004d004e36d8002800f1b8c001c0050006165431286691086020c00980170036006407784a307d203343f089bd0dae240c01c8101097a00bc03f892b000e118422d8379087200ac058402f800a000c33485951086006407783e9002e128c06687e1010626f413c8b410355007e20b80488037001400b80130006)) (q (ReplayFast.packedGroup 3 0xec003800100720a1c01a800d0dc6229435882f90032005445f827d0da2002c12b8009029a23e4328825106e6000c01884b7168e0b94047400b807200d435883290a86013416481690c6609c410f400780020a1c00c8015001617ec01c8041006a003401d80c3028609d40688145080a18cc04e800f059601d43384001803e008c371801900020964101800500261b4c05482870cd200ec01080850db6009400d892511a200444ba827d0b2e127c56983a5157e1f7c3f587e9036a06dc0de879b13d21cec58f86eb0e0e1ea4003806d06f213140a4805a8003008c371801900160004143401b800612d413c81128003) (ReplayFast.packedGroup 2 0x5c00086e1000a004c0038023114a00042ca823f150e00140098003114a002418d80070046000447c818d013e23c43678101042205340f7806e8013008c452800700060014009823f028604fc01c86b105f205d4062818d005a0dca003c6df0003000c16880050026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479771 : (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) p2479771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  intro h58 h60 h64 h84 h92 h96 h110 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3901,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u92 (R u84 Z1004 84) 92),(R u101 Z1934 101),Z2801⟩,⟨⟨(R u71 Z320 71),Z3999,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1244 57),Z2221,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z497,(R Z4075 u96 96),Z497,Z497⟩,Z1504,Z2382,Z3338⟩,⟨⟨Z764,Z4152,Z764,Z764⟩,Z1727,Z2620,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3923,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1072 u69 69),Z2022,Z2855⟩,⟨⟨(R u71 Z367 71),Z4017,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1282,Z2238,(R u121 Z3149 121)⟩,⟨⟨Z544,Z4095,Z544,Z544⟩,Z1520,Z2427,Z3425⟩,⟨Z811,Z1763,Z2676,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3944,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1127,(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨Z444,Z4037,Z444,Z444⟩,(R Z1364 u28 28),(R Z2273 u124 124),(R Z3259 u128 128)⟩,⟨⟨Z628,Z4114,Z628,Z628⟩,Z1559,(R u57 Z2499 57),Z3488⟩,⟨Z883,Z1844,(R u101 Z2734 101),Z3784⟩⟩,⟨⟨⟨Z247,Z3963,Z247,Z247⟩,(R u71 Z1174 71),(R (R Z2143 u46 46) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z473,Z4058,Z473,Z473⟩,Z1471,(R u110 Z2362 110),(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z705,Z4133,Z705,Z705⟩,(R u64 Z1616 64),(R Z2566 u58 58),Z3579⟩,⟨Z915,(R u101 Z1889 101),Z2780,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3906,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z1019 84),(R u101 Z1938 101),Z2806⟩,⟨⟨(R u71 Z330 71),Z4003,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1251 57),Z2225,(R u57 Z3111 57)⟩,⟨⟨Z509,Z4080,Z509,Z509⟩,Z1508,Z2392,Z3352⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,Z1734,Z2644,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3927,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1080,Z2051,Z2886⟩,⟨⟨Z387,Z4022,Z387,Z387⟩,(R (R Z1312 u28 28) u58 58),(R u60 Z2242 60),(R u64 Z3173 64)⟩,⟨⟨(R Z571 u28 28),Z4101,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1534,Z2435,Z3434⟩,⟨(R u65 Z843 65),Z1788,(R u84 Z2683 84),Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3948,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1139 7),(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨Z451,Z4042,Z451,Z451⟩,Z1378,(R u37 Z2291 37),Z3263⟩,⟨⟨(R Z647 u69 69),Z4118,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1568,(R u121 Z2523 121),Z3524⟩,⟨(R u84 Z892 84),Z1852,(R u101 Z2745 101),Z3818⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3967,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1196,Z2183,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z481,Z4063,Z481,Z481⟩,Z1485,(R u110 Z2368 110),Z3318⟩,⟨⟨(R u7 Z723 7),Z4138,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122),Z3610⟩,⟨(R Z938 u20 20),(R u101 Z1895 101),Z2786,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u37 (R u7 Z1971 7) 37),Z2834⟩,⟨⟨Z334,Z4008,Z334,Z334⟩,(R u121 Z1268 121),Z2230,(R u57 Z3124 57)⟩,⟨⟨Z520,Z4086,Z520,Z520⟩,Z1512,Z2406,Z3384⟩,⟨⟨Z788,Z4163,Z788,Z788⟩,Z1752,(R u60 Z2649 60),Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1095,Z2055,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z418 65),Z4026,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1319,Z2253,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u92 Z589 92),Z4105,(R u92 Z589 92),(R u92 Z589 92)⟩,Z1544,Z2466,Z3445⟩,⟨(R u65 Z856 65),Z1817,(R u84 Z2692 84),Z3757⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3953,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1149 7),Z2112,(R u121 Z2936 121)⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,(R u92 (R u84 Z1428 84) 92),(R u110 (R u101 Z2310 101) 110),(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z673,Z4123,Z673,Z673⟩,Z1592,Z2537,Z3566⟩,⟨(R u84 Z901 84),Z1867,Z2760,Z3824⟩⟩,⟨⟨⟨Z290,Z3971,Z290,Z290⟩,(R u84 Z1215 84),Z2195,(R u57 Z3014 57)⟩,⟨⟨Z485,(R Z4067 u96 96),Z485,Z485⟩,Z1496,(R u110 Z2372 110),Z3323⟩,⟨⟨(R u71 Z742 71),Z4142,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3619⟩,⟨(R u84 Z948 84),(R u101 Z1901 101),Z2792,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3917,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1054,(R u101 (R u71 Z1997 71) 101),Z2841⟩,⟨⟨(R u7 Z341 7),Z4012,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1276 121),Z2234,(R u121 Z3138 121)⟩,⟨⟨Z535,Z4090,Z535,Z535⟩,Z1516,Z2414,Z3390⟩,⟨Z799,Z1757,(R u60 Z2658 60),Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3939,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1123,Z2064,(R Z2911 u128 128)⟩,⟨⟨Z436,Z4032,Z436,Z436⟩,Z1355,Z2260,Z3254⟩,⟨⟨Z605,Z4109,Z605,Z605⟩,(R Z1552 u96 96),Z2488,Z3458⟩,⟨Z871,Z1834,(R u37 Z2714 37),Z3776⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3958,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u71 Z1167 71),(R (R Z2138 u46 46) u58 58),(R u121 Z2940 121)⟩,⟨⟨Z460,Z4053,Z460,Z460⟩,Z1461,(R u110 Z2356 110),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R Z678 u46 46),Z4129,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1598,Z2553,Z3572⟩,⟨(R u84 Z905 84),(R u37 Z1873 37),Z2770,Z3835⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3975,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1227 84),Z2217,(R u121 Z3038 121)⟩,⟨⟨Z491,(R Z4071 u96 96),Z491,Z491⟩,Z1500,(R u110 Z2377 110),Z3328⟩,⟨⟨(R u71 Z749 71),Z4147,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1712,Z2610,Z3651⟩,⟨Z961,(R u37 Z1911 37),Z2796,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3902,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u92 (R u84 Z1005 84) 92),(R u101 Z1935 101),Z2802⟩,⟨⟨(R u71 Z321 71),Z4000,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1245 57),Z2222,(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨Z499,(R Z4077 u96 96),Z499,Z499⟩,Z1505,Z2383,Z3339⟩,⟨⟨Z769,Z4153,Z769,Z769⟩,Z1728,Z2641,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3924,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1073 u69 69),Z2029,Z2858⟩,⟨⟨(R u71 Z368 71),Z4018,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1288,(R u60 Z2239 60),(R u121 Z3150 121)⟩,⟨⟨Z546,Z4096,Z546,Z546⟩,Z1531,Z2430,Z3427⟩,⟨(R u1 Z814 1),Z1765,(R u84 Z2677 84),Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3945 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1128,(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨Z446,Z4038,Z446,Z446⟩,(R Z1365 u28 28),(R Z2275 u124 124),(R Z3260 u128 128)⟩,⟨⟨Z631,Z4115,Z631,Z631⟩,Z1560,(R u57 Z2503 57),Z3500⟩,⟨Z884,Z1845,(R u101 Z2736 101),Z3786⟩⟩,⟨⟨⟨Z261,Z3964,Z261,Z261⟩,(R u71 Z1175 71),(R u110 Z2148 110),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z476,Z4059,Z476,Z476⟩,Z1472,(R u110 Z2365 110),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R u7 Z713 7),Z4134,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u64 Z1622 64),(R Z2567 u58 58),Z3589⟩,⟨Z917,(R u101 Z1890 101),Z2781,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,(R u110 (R u101 Z1939 101) 110),Z2813⟩,⟨⟨(R u71 Z331 71),Z4004,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1253 57),(R u60 Z2226 60),(R u57 Z3112 57)⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,Z1509,Z2394,Z3353⟩,⟨⟨Z776,Z4158,Z776,Z776⟩,Z1735,Z2645,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1088,Z2052,Z2888⟩,⟨⟨(R u1 Z389 1),Z4023,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1313 u58 58),(R u60 Z2243 60),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R Z572 u28 28),Z4102,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1535,(R Z2457 u46 46),Z3437⟩,⟨(R u65 Z849 65),Z1799,Z2685,Z3753⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,(R u7 Z1141 7),(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨Z452,Z4043,Z452,Z452⟩,Z1379,(R Z2299 u46 46),(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R Z651 u69 69),Z4119,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1577,(R u121 Z2525 121),Z3534⟩,⟨(R u84 Z894 84),Z1857,Z2748,Z3820⟩⟩,⟨⟨⟨Z284,Z3968,Z284,Z284⟩,Z1197,Z2191,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z482,Z4064,Z482,Z482⟩,Z1490,(R u110 Z2369 110),Z3319⟩,⟨⟨(R u7 Z725 7),Z4139,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2590,Z3614⟩,⟨(R Z940 u20 20),(R u101 Z1896 101),Z2788,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),Z2836⟩,⟨⟨(R u7 Z335 7),Z4009,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1270 121),(R u60 Z2231 60),(R u121 Z3132 121)⟩,⟨⟨Z523,Z4087,Z523,Z523⟩,Z1513,Z2408,Z3385⟩,⟨⟨Z791,Z4164,Z791,Z791⟩,Z1753,Z2650,Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3936,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1100,Z2056,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z421 65),Z4027,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 Z1325 92),Z2254,Z3211⟩,⟨⟨Z594,Z4106,Z594,Z594⟩,Z1545,(R u110 Z2472 110),Z3446⟩,⟨Z859,Z1818,Z2700,Z3762⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3954,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1158 71),Z2117,(R u121 Z2937 121)⟩,⟨⟨Z456,Z4049,Z456,Z456⟩,(R u92 (R u84 Z1434 84) 92),(R u110 (R u101 Z2311 101) 110),(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨(R Z675 u46 46),Z4124,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1594,Z2541,Z3568⟩,⟨(R u84 Z902 84),Z1868,Z2762,Z3825⟩⟩,⟨⟨⟨Z293,Z3972,Z293,Z293⟩,(R u84 Z1220 84),Z2207,(R u57 Z3015 57)⟩,⟨⟨Z486,(R Z4068 u96 96),Z486,Z486⟩,Z1497,(R u110 Z2373 110),Z3324⟩,⟨⟨(R u71 Z745 71),Z4143,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2594,Z3620⟩,⟨(R u84 Z950 84),(R u101 (R Z1904 u69 69) 101),Z2793,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3919,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1058,(R u101 (R u71 Z1999 71) 101),Z2843⟩,⟨⟨(R u7 Z343 7),Z4013,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1277 121),(R u60 Z2235 60),(R u121 Z3142 121)⟩,⟨⟨Z538,Z4091,Z538,Z538⟩,Z1517,Z2415,Z3410⟩,⟨Z802,Z1758,(R u60 Z2661 60),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3941,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1124,(R u57 Z2067 57),(R u57 Z2920 57)⟩,⟨⟨Z440,Z4033,Z440,Z440⟩,Z1358,Z2262,Z3255⟩,⟨⟨Z609,Z4110,Z609,Z609⟩,Z1553,(R u57 Z2490 57),Z3465⟩,⟨Z873,Z1839,(R u37 Z2716 37),Z3780⟩⟩,⟨⟨⟨Z185,Z3959,Z185,Z185⟩,(R u71 Z1169 71),(R (R Z2140 u46 46) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z465,Z4055,Z465,Z465⟩,Z1468,(R u110 Z2358 110),(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R u110 Z685 110),Z4130,(R u110 Z685 110),(R u110 Z685 110)⟩,(R Z1600 u96 96),(R Z2562 u58 58),Z3574⟩,⟨(R u84 Z906 84),(R u37 Z1879 37),Z2771,Z3841⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3976,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1235,Z2218,(R u121 Z3039 121)⟩,⟨⟨Z492,(R Z4072 u96 96),Z492,Z492⟩,Z1501,(R u110 Z2378 110),Z3331⟩,⟨⟨(R u71 Z751 71),Z4148,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1723,Z2615,Z3653⟩,⟨Z969,(R u37 Z1912 37),Z2797,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3904,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 (R u84 Z1007 84) 92),(R u110 (R u101 Z1936 101) 110),Z2804⟩,⟨⟨(R u71 Z327 71),Z4001,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1248 57),Z2223,Z3105⟩,⟨⟨Z500,(R Z4078 u96 96),Z500,Z500⟩,Z1506,Z2385,Z3341⟩,⟨⟨Z770,Z4154,Z770,Z770⟩,Z1729,Z2642,Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3925,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1075 u69 69),Z2035,Z2859⟩,⟨⟨(R u71 Z370 71),(R Z4019 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1310 u28 28) u58 58),(R u60 Z2240 60),Z3158⟩,⟨⟨(R Z569 u28 28),Z4099,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1532,Z2432,Z3432⟩,⟨(R u1 Z830 1),Z1773,Z2679,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3946,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1132 7),(R u121 Z2093 121),(R u57 Z2925 57)⟩,⟨⟨Z447,Z4040,Z447,Z447⟩,(R Z1366 u28 28),Z2276,(R Z3261 u128 128)⟩,⟨⟨Z635,Z4116,Z635,Z635⟩,Z1564,(R u121 Z2516 121),Z3501⟩,⟨(R Z887 u20 20),Z1849,(R u101 Z2738 101),Z3789⟩⟩,⟨⟨⟨Z264,(R Z3965 u96 96),Z264,Z264⟩,Z1182,(R Z2167 u122 122),Z2999⟩,⟨⟨Z477,Z4060,Z477,Z477⟩,Z1474,(R u110 Z2366 110),(R u64 Z3284 64)⟩,⟨⟨(R u7 Z716 7),Z4135,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1627 u28 28),Z2573,Z3591⟩,⟨Z932,(R u101 Z1891 101),Z2783,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3909 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1025,(R u110 (R u101 Z1940 101) 110),Z2830⟩,⟨⟨(R u71 Z332 71),Z4005,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1254 57),Z2227,(R u57 Z3118 57)⟩,⟨⟨Z515,Z4083,Z515,Z515⟩,Z1510,Z2395,Z3375⟩,⟨⟨Z777,Z4160,Z777,Z777⟩,Z1750,Z2646,Z3691⟩⟩,⟨⟨⟨Z61,Z3930,Z61,Z61⟩,Z1089,Z2053,Z2889⟩,⟨⟨(R u1 Z398 1),Z4024,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1314 u28 28) u58 58),Z2250,(R u110 Z3194 110)⟩,⟨⟨(R u92 Z575 92),Z4103,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1536,(R u110 Z2462 110),Z3439⟩,⟨(R u65 Z853 65),Z1813,(R u84 Z2686 84),Z3754⟩⟩,⟨⟨⟨Z156,Z3951,Z156,Z156⟩,(R u7 Z1146 7),(R u121 Z2106 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z453,Z4045,Z453,Z453⟩,Z1393,(R u110 (R u101 Z2304 101) 110),(R u64 Z3268 64)⟩,⟨⟨Z652,Z4120,Z652,Z652⟩,Z1590,(R u121 Z2529 121),Z3563⟩,⟨Z897,Z1865,Z2753,Z3821⟩⟩,⟨⟨⟨Z285,Z3969,Z285,Z285⟩,(R u84 Z1209 84),Z2193,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z483,(R Z4065 u96 96),Z483,Z483⟩,Z1494,(R u110 Z2370 110),Z3321⟩,⟨⟨Z728,Z4140,Z728,Z728⟩,(R u37 (R u1 Z1677 1) 37),(R Z2591 u122 122),Z3615⟩,⟨(R u84 Z945 84),(R u101 Z1898 101),Z2790,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,(R u37 (R u7 Z1974 7) 37),Z2837⟩,⟨⟨(R u7 Z339 7),Z4010,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1271 121),Z2232,(R u121 Z3136 121)⟩,⟨⟨Z526,Z4088,Z526,Z526⟩,Z1514,Z2409,Z3386⟩,⟨⟨Z795,Z4167,Z795,Z795⟩,Z1754,(R u60 Z2652 60),Z3712⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3937,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1104,Z2057,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z424 65),Z4029,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1339 u122 122),Z2256,Z3231⟩,⟨⟨Z599,Z4107,Z599,Z599⟩,Z1546,(R u110 Z2474 110),Z3452⟩,⟨Z864,Z1822,(R u37 Z2703 37),Z3763⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3955,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1163 71),Z2126,(R u121 Z2938 121)⟩,⟨⟨Z458,(R Z4050 u96 96),Z458,Z458⟩,(R (R (R u92 Z1443 92) u96 96) u124 124),(R u101 Z2317 101),(R u64 Z3274 64)⟩,⟨⟨(R Z676 u46 46),Z4125,(R Z676 u46 46),(R Z676 u46 46)⟩,Z1595,Z2548,Z3569⟩,⟨(R u84 Z903 84),Z1869,Z2766,Z3830⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3973,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1221 84),Z2213,(R u121 Z3036 121)⟩,⟨⟨Z487,(R Z4069 u96 96),Z487,Z487⟩,Z1498,(R u110 Z2374 110),Z3325⟩,⟨⟨(R u71 Z746 71),Z4145,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2597,Z3632⟩,⟨(R u84 Z952 84),Z1905,Z2794,Z3876⟩⟩⟩,⟨⟨⟨⟨Z35,Z3920,Z35,Z35⟩,Z1067,(R u101 (R u71 Z2000 71) 101),Z2847⟩,⟨⟨(R u71 Z364 71),Z4015,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1279 121),Z2236,(R u121 Z3143 121)⟩,⟨⟨Z540,Z4092,Z540,Z540⟩,Z1518,Z2418,Z3417⟩,⟨(R Z807 u96 96),Z1760,(R u60 Z2664 60),Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3942,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1125,(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨Z441,Z4034,Z441,Z441⟩,(R Z1362 u28 28),Z2264,Z3257⟩,⟨⟨(R Z620 u5 5),Z4112,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1554,(R u57 Z2493 57),Z3479⟩,⟨Z881,Z1842,(R u101 Z2729 101),Z3782⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3961,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1171 71),(R Z2141 u58 58),(R u121 Z2942 121)⟩,⟨⟨Z470,Z4056,Z470,Z470⟩,Z1469,(R u110 Z2359 110),(R u64 Z3280 64)⟩,⟨⟨(R u110 Z687 110),Z4131,(R u110 Z687 110),(R u110 Z687 110)⟩,(R Z1604 u96 96),(R Z2563 u58 58),Z3577⟩,⟨Z907,(R u37 Z1880 37),Z2772,Z3854⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3978,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1239 57),Z2219,(R u121 Z3040 121)⟩,⟨⟨Z493,(R Z4073 u96 96),Z493,Z493⟩,Z1502,(R u110 Z2380 110),Z3333⟩,⟨⟨Z758,Z4149,Z758,Z758⟩,Z1724,Z2616,Z3658⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u101 Z1932 101),Z2798,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 (R u84 Z1011 84) 92),(R u101 Z1937 101),Z2805⟩,⟨⟨(R u71 Z328 71),(R Z4002 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1250 57),Z2224,(R u57 Z3110 57)⟩,⟨⟨Z503,Z4079,Z503,Z503⟩,Z1507,Z2386,Z3351⟩,⟨⟨Z771,Z4156,Z771,Z771⟩,Z1732,Z2643,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3926,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,Z2049,Z2862⟩,⟨⟨Z386,Z4021,Z386,Z386⟩,(R (R Z1311 u28 28) u58 58),Z2241,(R u64 Z3160 64)⟩,⟨⟨(R Z570 u28 28),Z4100,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1533,Z2434,Z3433⟩,⟨Z833,Z1787,(R u84 Z2680 84),Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨Z450,Z4041,Z450,Z450⟩,(R u92 Z1368 92),(R u37 Z2287 37),(R Z3262 u128 128)⟩,⟨⟨Z637,Z4117,Z637,Z637⟩,Z1565,(R u121 Z2519 121),Z3505⟩,⟨(R u84 Z891 84),Z1850,(R u101 Z2742 101),Z3792⟩⟩,⟨⟨⟨Z267,Z3966,Z267,Z267⟩,Z1184,Z2170,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z479,Z4061,Z479,Z479⟩,Z1475,(R u110 Z2367 110),Z3317⟩,⟨⟨(R u7 Z722 7),Z4136,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1659,(R Z2588 u122 122),Z3596⟩,⟨Z935,(R u101 Z1892 101),Z2784,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3910 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1028,(R u37 (R u7 Z1962 7) 37),Z2833⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4007,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1265 121),(R u60 Z2229 60),(R u57 Z3123 57)⟩,⟨⟨Z519,Z4085,Z519,Z519⟩,Z1511,Z2404,Z3382⟩,⟨⟨Z785,Z4161,Z785,Z785⟩,Z1751,Z2647,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3932,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1094,Z2054,Z2891⟩,⟨⟨Z410,Z4025,Z410,Z410⟩,(R u92 Z1315 92),Z2251,(R u110 Z3204 110)⟩,⟨⟨(R u92 Z578 92),Z4104,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1543,(R u110 Z2463 110),Z3443⟩,⟨(R u65 Z854 65),Z1814,(R u84 Z2689 84),Z3756⟩⟩,⟨⟨⟨Z159,Z3952,Z159,Z159⟩,(R u7 Z1148 7),(R u121 Z2109 121),(R u121 Z2935 121)⟩,⟨⟨Z454,Z4046,Z454,Z454⟩,(R u92 (R u84 Z1422 84) 92),(R u110 (R u101 Z2307 101) 110),(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z653,Z4121,Z653,Z653⟩,Z1591,(R u121 Z2532 121),Z3564⟩,⟨Z899,Z1866,Z2758,Z3823⟩⟩,⟨⟨⟨Z287,Z3970,Z287,Z287⟩,Z1212,Z2194,(R u57 Z3013 57)⟩,⟨⟨Z484,(R Z4066 u96 96),Z484,Z484⟩,Z1495,(R u110 Z2371 110),Z3322⟩,⟨⟨(R u71 Z739 71),Z4141,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122),Z3616⟩,⟨(R u84 Z947 84),(R u101 Z1899 101),Z2791,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1053,(R u101 (R u71 Z1988 71) 101),Z2839⟩,⟨⟨(R u7 Z340 7),Z4011,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1274 121),(R u60 Z2233 60),(R u121 Z3137 121)⟩,⟨⟨Z529,Z4089,Z529,Z529⟩,Z1515,Z2411,Z3388⟩,⟨Z797,Z1755,(R u60 Z2655 60),Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3938,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1121,Z2059,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z431 65),Z4030,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1341,Z2258,Z3251⟩,⟨⟨Z602,Z4108,Z602,Z602⟩,(R Z1547 u96 96),(R Z2486 u128 128),Z3456⟩,⟨Z869,Z1828,(R u37 Z2712 37),Z3775⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3956,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1165 71),Z2132,(R u121 Z2939 121)⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,Z1447,(R u101 Z2320 101),(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨(R Z677 u46 46),Z4128,(R Z677 u46 46),(R Z677 u46 46)⟩,Z1597,Z2551,Z3570⟩,⟨(R u84 Z904 84),Z1870,Z2768,Z3833⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3974,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1224,Z2214,(R u121 Z3037 121)⟩,⟨⟨Z489,(R Z4070 u96 96),Z489,Z489⟩,Z1499,(R u110 Z2375 110),Z3327⟩,⟨⟨(R u71 Z748 71),Z4146,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2604,Z3645⟩,⟨Z958,(R u37 Z1908 37),Z2795,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3922,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1070 u69 69),Z2011,Z2850⟩,⟨⟨(R u71 Z366 71),Z4016,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1280 121),(R u60 Z2237 60),(R u121 Z3144 121)⟩,⟨⟨Z541,Z4094,Z541,Z541⟩,Z1519,Z2420,Z3424⟩,⟨(R Z810 u96 96),Z1761,Z2674,Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3943,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1126,(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨Z443,(R Z4035 u96 96),Z443,Z443⟩,(R Z1363 u28 28),Z2267,(R Z3258 u128 128)⟩,⟨⟨(R Z621 u5 5),Z4113,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1558,(R u57 Z2497 57),Z3483⟩,⟨Z882,Z1843,(R u101 Z2732 101),Z3783⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3962,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1172 71),(R (R Z2142 u46 46) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z472,Z4057,Z472,Z472⟩,Z1470,(R u110 Z2361 110),(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z699,Z4132,Z699,Z699⟩,(R u64 Z1610 64),(R Z2565 u58 58),Z3578⟩,⟨Z909,(R u37 (R Z1888 u5 5) 37),Z2773,Z3858⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3979,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1242 57),Z2220,(R u121 Z3041 121)⟩,⟨⟨Z496,(R Z4074 u96 96),Z496,Z496⟩,Z1503,(R u110 Z2381 110),Z3337⟩,⟨⟨Z759,Z4151,Z759,Z759⟩,Z1726,Z2618,Z3661⟩,⟨(R u84 Z1002 84),(R u110 (R u101 Z1933 101) 110),Z2799,Z3898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479771 ok2479771)
