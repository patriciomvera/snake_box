import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2425679 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12482723847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503646887) (lf 123709085556881) (lf 132507192090855)) (node (node (lf 918828892453707908) (lf 13892943916) (lf 918828892453707908) (lf 918828892453707908)) (lf 417827) (lf 123709622509781) (lf 14020088513050138345532)) (node (node (lf 47832447049751) (lf 139651399532616) (lf 47832447049751) (lf 47832447049751)) (lf 139100906021021) (lf 140202833862871) (lf 3326235)) (node (lf 103914386137229) (lf 98531217785703672605851654) (lf 62129454227529) (lf 3359067))) (node (node (node (lf 4630814725) (lf 15301927012) (lf 4630814725) (lf 4630814725)) (lf 127555698213000) (lf 1744981) (lf 132507192074449)) (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (lf 105015642742935) (lf 6376087579) (lf 1040509)) (node (node (lf 7896026205551422750854) (lf 17047347326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 17114325179) (lf 123709958095064) (lf 3424565)) (node (lf 6375858207) (lf 128107132035269) (lf 8255283307) (lf 3457381))) (node (node (node (lf 581639) (lf 10201194520) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 52232641470487) (lf 811059)) (node (node (lf 1677893651) (lf 126456320278586) (lf 1677893651) (lf 1677893651)) (lf 1531963) (lf 68725718556701) (lf 3326211)) (node (node (lf 972878684850667656) (lf 131956428636256) (lf 972878684850667656) (lf 972878684850667656)) (lf 1556664) (lf 59930162274341) (lf 3244351)) (node (lf 6644080675) (lf 1794255) (lf 68727060930605) (lf 3482023))) (node (node (node (lf 110511187435657) (lf 10469629980) (lf 110511187435657) (lf 110511187435657)) (lf 1062952877763674252) (lf 48934106603593) (lf 860249)) (node (node (lf 117108257235091) (lf 15436636262) (lf 117108257235091) (lf 117108257235091)) (lf 4094124077) (lf 139103053717709) (lf 3293455)) (node (lf 120409073901723) (lf 46734412128261) (lf 108203214755541699262988326) (lf 3244363)) (node (lf 11611185315) (lf 13758931085) (lf 139104396091565) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 13422362631) (lf 1597573) (lf 1597573)) (lf 12416508069) (lf 132505178546321) (lf 132507192058031)) (node (node (lf 1302673) (lf 125355869110316) (lf 1302673) (lf 1302673)) (lf 3691405331) (lf 123709622509721) (lf 139104127525053)) (node (node (lf 100615582834835) (lf 14362992726) (lf 100615582834835) (lf 100615582834835)) (lf 139100905906333) (lf 122610245099679) (lf 3457315)) (node (lf 846763051944411276) (lf 8486466157489704943750) (lf 128108608659657) (lf 3211615))) (node (node (node (lf 11074084997) (lf 16107233392) (lf 11074084997) (lf 11074084997)) (lf 32438747504683) (lf 51132995510293) (lf 1085498367919587536)) (node (node (lf 14026940553) (lf 131953610063926) (lf 14026940553) (lf 14026940553)) (lf 101167352037526) (lf 14832853147) (lf 1024097)) (node (node (lf 84628054252200188107210772) (lf 126458065109076) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 17114325167) (lf 6913040483) (lf 3359031)) (node (lf 12819095703) (lf 8560262142083443769540) (lf 109412288176133265261609002) (lf 3408231))) (node (node (node (lf 1630343) (lf 123155503644696) (lf 1630343) (lf 1630343)) (lf 59926403964965) (lf 103367511432038939215052822) (lf 2072789)) (node (node (lf 5704425491) (lf 13422362691) (lf 5704425491) (lf 5704425491)) (lf 94905178124558541550665754) (lf 123709890978005) (lf 3457285)) (node (node (lf 32437539397651) (lf 131956697071716) (lf 32437539397651) (lf 32437539397651)) (lf 581699) (lf 13134568224772871192612) (lf 3178821)) (node (lf 11476967587) (lf 1925339) (lf 68726792233005) (lf 3539315))) (node (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 5973401673) (lf 8389615707)) (node (node (lf 117108257235077) (lf 16913031292) (lf 117108257235077) (lf 117108257235077)) (lf 68723570860077) (lf 9298167940976811344076) (lf 3162391)) (node (lf 981886983952629915) (lf 117111747322053) (lf 130857454854310) (lf 3375445)) (node (lf 15369281669) (lf 663631) (lf 130307497500845) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 1695879) (lf 1597587) (lf 1597587)) (lf 15637880999) (lf 8855378520966094717072) (lf 140203773452463)) (node (node (lf 1433735) (lf 139649520484396) (lf 1433735) (lf 1433735)) (lf 1387139474911428628) (lf 119311307448473) (lf 8523604031)) (node (node (lf 118209782161559) (lf 15302516836) (lf 118209782161559) (lf 118209782161559)) (lf 34638576148511) (lf 9371954918371161129118) (lf 3211559)) (node (lf 990895282651824268) (lf 57729259970569) (lf 15638257865) (lf 3318163))) (node (node (node (lf 13221601413) (lf 17046757502) (lf 13221601413) (lf 13221601413)) (lf 96218878664867) (lf 12544200349672429617172) (lf 1007735)) (node (node (lf 1812111379) (lf 13087752250) (lf 1812111379) (lf 1812111379)) (lf 3825655833) (lf 53332555817045) (lf 3187075)) (node (node (lf 101715094462601) (lf 123159664394326) (lf 101715094462601) (lf 101715094462601)) (lf 140200551866527) (lf 6913024035) (lf 3506487)) (node (lf 18144022470681) (lf 8560262142083443769480) (lf 130857723322538) (lf 3359083))) (node (node (node (lf 9739988966106397196292) (lf 138548666662936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 130304812884139) (lf 122060287959238) (lf 974951)) (node (node (lf 46730922074117) (lf 14227767363) (lf 46730922074117) (lf 46730922074117)) (lf 105016045559979) (lf 121510733455517) (lf 3383707)) (node (node (lf 10404369013426501156891) (lf 138553901154406) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1630403) (lf 130307497435301) (lf 3227975)) (node (lf 3020202019) (lf 7315497029) (lf 132507057873069) (lf 3424633))) (node (node (node (lf 95117487743109) (lf 138548935098396) (lf 95117487743109) (lf 95117487743109)) (lf 12819226795) (lf 6510288981) (lf 8523833403)) (node (node (lf 954848892909928580) (lf 13893173320) (lf 954848892909928580) (lf 954848892909928580)) (lf 8389107741) (lf 9298167940976408625308) (lf 3326231)) (node (lf 51131384569883) (lf 125907571875973) (lf 130857387475110) (lf 3490133)) (node (lf 56628540137507) (lf 1712335) (lf 8855504637150434525356) (lf 10200743943)))) (node (node (node (node (lf 2483101701) (lf 14362402902) (lf 2483101701) (lf 2483101701)) (lf 101166211170440) (lf 5704933395) (lf 9372022478413690945710)) (node (node (lf 927837191354318982) (lf 109963377180726) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638307581975) (lf 1008925627771322520) (lf 17114710238)) (node (node (lf 118209782210711) (lf 16107823216) (lf 118209782210711) (lf 118209782210711)) (lf 11732696719070564040734) (lf 106389051217826615441096736) (lf 3195179)) (node (lf 2080595991) (lf 99135754527527676485861384) (lf 16175145161) (lf 3342691))) (node (node (node (lf 1105927) (lf 102264782405656) (lf 1105927) (lf 1105927)) (lf 129204227498147) (lf 121510330671253) (lf 1007715)) (node (node (lf 10403094675) (lf 116560715481146) (lf 10403094675) (lf 10403094675)) (lf 1515703) (lf 68725987057749) (lf 3252619)) (node (node (lf 828746454143238280) (lf 138552827412566) (lf 828746454143238280) (lf 828746454143238280)) (lf 12819341497) (lf 57731139264549) (lf 3440955)) (node (lf 10625756950164884619280) (lf 12175328519692063703106) (lf 59930565189677) (lf 3244399))) (node (node (node (lf 10268778629) (lf 102265050841116) (lf 10268778629) (lf 10268778629)) (lf 130304812884109) (lf 999917878962077846) (lf 8523800631)) (node (node (lf 5704491029) (lf 15033983072) (lf 5704491029) (lf 5704491029)) (lf 855787295844155546) (lf 123709890928797) (lf 3162383)) (node (node (lf 120407194837147) (lf 139654889193596) (lf 120407194837147) (lf 120407194837147)) (lf 55531042054213) (lf 61029942616103) (lf 3457353)) (node (lf 6778363941) (lf 15906513101) (lf 139104396091621) (lf 3539321))) (node (node (node (lf 95118293049477) (lf 11543273516) (lf 95118293049477) (lf 95118293049477)) (lf 16040583343) (lf 5973385241) (lf 8389615725)) (node (node (lf 47830433718291) (lf 125357748158536) (lf 47830433718291) (lf 47830433718291)) (lf 12685107357) (lf 105785658223678075989245982) (lf 3522841)) (node (lf 85837127663781805736230924) (lf 8412670172895966150788) (lf 57731273498697) (lf 3424599)) (node (lf 12282290339) (lf 1712209) (lf 62129856929895) (lf 11543085063))))) (node (node (node (node (node (lf 1106053) (lf 12483354682) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 132505178579089) (lf 140203907735787)) (node (node (lf 647185) (lf 116559775957036) (lf 647185) (lf 647185)) (lf 417811) (lf 119311441764553) (lf 16980484317)) (node (node (lf 84023517438318590189256710) (lf 14227767375) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12684992669) (lf 123710025162911) (lf 3440925)) (node (lf 121506572181645) (lf 127008023060679) (lf 7047258185) (lf 3440987))) (node (node (node (lf 78582687194285503361908741) (lf 15435874311) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127555698196616) (lf 51132995625029) (lf 132507057856721)) (node (node (lf 5436088337) (lf 123157516910646) (lf 5436088337) (lf 5436088337)) (lf 855785096552431766) (lf 6107586587) (lf 1040497)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 12819292335) (lf 123709958095056) (lf 3473717)) (node (lf 10671579287) (lf 114912455598217) (lf 7315742763) (lf 3506533))) (node (node (node (lf 1122439) (lf 13892780056) (lf 1122439) (lf 1122439)) (lf 1053944579064430763) (lf 103367511432038939215151174) (lf 679987)) (node (node (lf 46730922074131) (lf 131953878499386) (lf 46730922074131) (lf 46730922074131)) (lf 67624059232283) (lf 68725718491165) (lf 3350935)) (node (node (lf 972878684850651272) (lf 138553498501216) (lf 972878684850651272) (lf 972878684850651272)) (lf 1540280) (lf 13134568226422340206660) (lf 3277119)) (node (lf 2886000675) (lf 1925327) (lf 68726792429645) (lf 3359091))) (node (node (node (lf 13490069641) (lf 13892812828) (lf 13490069641) (lf 13490069641)) (lf 1062952877763625100) (lf 5973401685) (lf 1693418338057388088)) (node (node (lf 117108525670547) (lf 16107044931) (lf 117108525670547) (lf 117108525670547)) (lf 4094124061) (lf 121510330736797) (lf 3326223)) (node (lf 120409073868947) (lf 55531042021381) (lf 108203214782563847118569510) (lf 3260747)) (node (lf 15369281699) (lf 15906611405) (lf 132507057627309) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 13422878792) (lf 1204359) (lf 1204359)) (lf 11208532105) (lf 132506252353681) (lf 140203907735727)) (node (node (lf 1433745) (lf 126455380754476) (lf 1433745) (lf 1433745)) (lf 3959840803) (lf 119311441666201) (lf 139104060407996)) (node (node (lf 118207768879251) (lf 15033172047) (lf 118207768879251) (lf 118207768879251)) (lf 1135011022429847708) (lf 140202699612319) (lf 3178789)) (node (lf 990878240020267148) (lf 1646665) (lf 15638257893) (lf 3244383))) (node (node (node (lf 13221568645) (lf 16912449543) (lf 13221568645) (lf 13221568645)) (lf 32438613270563) (lf 12544200349672429731908) (lf 132507124990160)) (node (node (lf 114358941221000) (lf 138550679928886) (lf 114358941221000) (lf 114358941221000)) (lf 855785096552431766) (lf 14967070875) (lf 925793)) (node (node (lf 84628054252196339615170568) (lf 131955623329876) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 17114325151) (lf 7181475939) (lf 3408183)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 16040960235) (lf 3424615))) (node (node (node (lf 1122313) (lf 125354526933016) (lf 1122313) (lf 1122313)) (lf 59927477723173) (lf 122610110881991) (lf 1876181)) (node (node (lf 1946361877) (lf 13423370312) (lf 1946361877) (lf 1946361877)) (lf 94905178124558541550600218) (lf 139103322218715) (lf 3482023)) (node (node (lf 50031738724379) (lf 138553766936676) (lf 50031738724379) (lf 50031738724379)) (lf 680003) (lf 13134568226422339960868) (lf 3195205)) (node (lf 11476983971) (lf 1053962173398220994) (lf 110016824881924623630434348) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 125354795368476) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 48934106505241) (lf 8389615675)) (node (node (lf 117108525670533) (lf 17046683715) (lf 117108525670533) (lf 117108525670533)) (lf 68723570860061) (lf 8265136760400524181660) (lf 3211543)) (node (lf 981886983952621714) (lf 125907840344261) (lf 1071984270166769830) (lf 3391829)) (node (lf 1026915284114751620) (lf 647239) (lf 139104127393965) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 14227767303) (lf 1597603) (lf 1597603)) (lf 12416491657) (lf 8855446076609906966672) (lf 8855513644349823500462)) (node (node (lf 1433759) (lf 102266795671606) (lf 1433759) (lf 1433759)) (lf 1387141673934684180) (lf 123709622395033) (lf 69826438225983)) (node (node (lf 100615985488019) (lf 15435874383) (lf 100615985488019) (lf 100615985488019)) (lf 69823216705591) (lf 9371950412022486253726) (lf 3227943)) (node (lf 2214846491) (lf 99135754527527676485877828) (lf 132506789388489) (lf 3490145))) (node (node (node (lf 11074183301) (lf 85772107743256) (lf 11074183301) (lf 11074183301)) (lf 102816082665643) (lf 121510599237829) (lf 974947)) (node (node (lf 1812127763) (lf 109963645616186) (lf 1812127763) (lf 1812127763)) (lf 466999) (lf 68725718605909) (lf 3195139)) (node (node (lf 119307280490633) (lf 125358687682646) (lf 119307280490633) (lf 119307280490633)) (lf 140200551833775) (lf 106993846205060452603936802) (lf 3522871)) (node (lf 18143888220177) (lf 8560262142083443753096) (lf 1941613) (lf 3539307))) (node (node (node (lf 9740205138888510980100) (lf 139648178307096) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 103915460010125) (lf 999917878962077846) (lf 974935)) (node (node (lf 5704458261) (lf 14228676692) (lf 5704458261) (lf 5704458261)) (lf 105015911211163) (lf 139103053766813) (lf 3178761)) (node (node (lf 10404369013426501148690) (lf 139653412798566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1613893) (lf 1062977070777794724) (lf 3342663)) (node (lf 55528357404707) (lf 7315628109) (lf 139104127639781) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 139648446742556) (lf 95118293082253) (lf 95118293082253)) (lf 16040452267) (lf 53332287332377) (lf 8255266875)) (node (node (lf 954848893111279748) (lf 116561655005256) (lf 954848893111279748) (lf 954848893111279748)) (lf 68723570745373) (lf 1826911) (lf 3375385)) (node (lf 51131384602653) (lf 125908377182341) (lf 1908841) (lf 3539285)) (node (lf 56628540203047) (lf 1695943) (lf 9298226494919463764140) (lf 10201653272)))) (node (node (node (node (lf 4630585349) (lf 15033171975) (lf 4630585349) (lf 4630585349)) (lf 127555698213028) (lf 6107619411) (lf 1974385)) (node (node (lf 1187857) (lf 12214460470) (lf 1187857) (lf 1187857)) (lf 93696104730989123407855654) (lf 1794139) (lf 17114710206)) (node (node (lf 6715326495144419672198) (lf 16912449615) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819325111) (lf 123710025212113) (lf 3457325)) (node (lf 4228112411) (lf 110514274869385) (lf 1080992019110461640) (lf 3375461))) (node (node (node (lf 73735) (lf 10201096216) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 14832803989) (lf 1007699)) (node (node (lf 10403111059) (lf 117660227125306) (lf 10403111059) (lf 10403111059)) (lf 12416639129) (lf 53332555767837) (lf 3285391)) (node (node (lf 972861642219094152) (lf 139652339056726) (lf 972861642219094152) (lf 972861642219094152)) (lf 12752224440) (lf 59930162520101) (lf 3473723)) (node (lf 1335331) (lf 1695949) (lf 68726792478765) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 10469531676) (lf 110511187370117) (lf 110511187370117)) (lf 846771849111306380) (lf 122060220711062) (lf 7986798679)) (node (node (lf 5704425477) (lf 15301640259) (lf 5704425477) (lf 5704425477)) (lf 103366643761306) (lf 139103322218701) (lf 3211535)) (node (lf 102814874558611) (lf 46734143692805) (lf 57731273252903) (lf 3490121)) (node (lf 55528357404677) (lf 14027432077) (lf 132507057823949) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 13087637548) (lf 112711552966797) (lf 112711552966797)) (lf 1071961176664260774) (lf 6510288969) (lf 8389615709)) (node (node (lf 30238650343447) (lf 126457259802696) (lf 30238650343447) (lf 30238650343447)) (lf 16980091067) (lf 123710025195735) (lf 3195163)) (node (lf 86322065875085) (lf 1630279) (lf 7584161895) (lf 3473751)) (node (lf 15503515811) (lf 123709085556937) (lf 69826572574823) (lf 11543830572))))) (node (node (node (node (node (lf 1204357) (lf 1105987) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 132506252353737) (lf 132507192090799)) (node (node (lf 9961593105864873607174) (lf 117659287601196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959873587) (lf 119311441764505) (lf 16980484285)) (node (node (lf 84023517546408279781031942) (lf 14228774996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16980091053) (lf 140202833862815) (lf 3490077)) (node (lf 121508719730837) (lf 7896134315035445444742) (lf 7584161865) (lf 3244381))) (node (node (node (lf 9463472261) (lf 15436144742) (lf 9463472261) (lf 9463472261)) (lf 1400875) (lf 46734814781461) (lf 1085498367919587536)) (node (node (lf 9731940489) (lf 125356540198966) (lf 9731940489) (lf 9731940489)) (lf 104465954168998) (lf 104576584825608357357961242) (lf 1040481)) (node (node (lf 18143619768341) (lf 123159530176596) (lf 18143619768341) (lf 18143619768341)) (lf 12819292319) (lf 123709958062288) (lf 3506485)) (node (lf 12819095707) (lf 119310502109321) (lf 7449960547) (lf 3539301))) (node (node (node (lf 1237127) (lf 116558433779736) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 103367511432038939215151126) (lf 13651140118577370775602)) (node (node (lf 1946329107) (lf 138550948364346) (lf 1946329107) (lf 1946329107)) (lf 94902964506261946789871642) (lf 105181121531399715726917660) (lf 3416479)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 1597507) (lf 13134568226422340206628) (lf 3350935)) (node (lf 87650737709102135901454371) (lf 1794243) (lf 68726792429613) (lf 3391859))) (node (node (node (lf 13490135177) (lf 116558702215196) (lf 13490135177) (lf 13490135177)) (lf 1433647) (lf 48934106603545) (lf 8523849851)) (node (node (lf 86321931657349) (lf 16107724912) (lf 86321931657349) (lf 86321931657349)) (lf 8389107771) (lf 139103053717661) (lf 3358995)) (node (lf 837756402579759250) (lf 97926090784102505085681668) (lf 131407143297191) (lf 3342667)) (node (lf 11611185285) (lf 14832738445) (lf 139104127590605) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 647175) (lf 1335431) (lf 1335431)) (lf 15637733541) (lf 8855446076609906966728) (lf 140203773485287)) (node (node (lf 1695889) (lf 131952938975276) (lf 1695889) (lf 1695889)) (lf 1387141674337452068) (lf 123709622493385) (lf 2089087)) (node (node (lf 100615985504407) (lf 15034081376) (lf 100615985504407) (lf 100615985504407)) (lf 1564735) (lf 140202699579551) (lf 3309861)) (node (lf 990895282651873428) (lf 48933166964805) (lf 132506789404873) (lf 3277151))) (node (node (node (lf 10000375941) (lf 16912539772) (lf 10000375941) (lf 10000375941)) (lf 58827831877675) (lf 12544200349672429731860) (lf 132507124957392)) (node (node (lf 1204243) (lf 139650191573046) (lf 1204243) (lf 1204243)) (lf 104465886920854) (lf 122060556427418) (lf 1729451534465237088)) (node (node (lf 84628054252200188107210760) (lf 138552693194836) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 140200551866551) (lf 6778806307) (lf 3424567)) (node (lf 14966841503) (lf 8560226109437932765320) (lf 15906726059) (lf 3457383))) (node (node (node (lf 40133852209157) (lf 126454038577176) (lf 40133852209157) (lf 40133852209157)) (lf 90673421238057828838834188) (lf 122610110881943) (lf 16913301716)) (node (node (lf 46731190542357) (lf 647235) (lf 46731190542357) (lf 46731190542357)) (lf 94905178115550791936065562) (lf 123709890977949) (lf 3514795)) (node (node (lf 32437673615379) (lf 139653278580836) (lf 32437673615379) (lf 32437673615379)) (lf 811075) (lf 130307766132901) (lf 3227973)) (node (lf 93469629776035) (lf 1679437) (lf 132507057873125) (lf 3375481))) (node (node (node (lf 24740957888517) (lf 126454307012636) (lf 24740957888517) (lf 24740957888517)) (lf 7449600047) (lf 5973401625) (lf 8523833451)) (node (node (lf 954848893111279762) (lf 17047249022) (lf 954848893111279762) (lf 954848893111279762)) (lf 4094009373) (lf 9298167940976811344028) (lf 3227927)) (node (lf 1286173) (lf 125908377215173) (lf 127558852591782) (lf 3424597)) (node (lf 1368103) (lf 778319) (lf 9298240007368016167116) (lf 3441023)))) (node (node (node (node (lf 873787397950718084) (lf 14228185172) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637880997) (lf 5839167571) (lf 9372026984762365821102)) (node (node (lf 1695903) (lf 12214362166) (lf 1695903) (lf 1695903)) (lf 1387141674337337364) (lf 1008925627905638600) (lf 115457101795695841518534718)) (node (node (lf 118208171532435) (lf 15436734566) (lf 118208171532435) (lf 118208171532435)) (lf 69823216672815) (lf 1843297) (lf 3309863)) (node (lf 2214846487) (lf 99135754527523827993837576) (lf 16175145189) (lf 3514795))) (node (node (node (lf 13221666949) (lf 94568200896536) (lf 13221666949) (lf 13221666949)) (lf 129204361732267) (lf 14832836821) (lf 974931)) (node (node (lf 82814444134824463330082835) (lf 12482895930) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3825655833) (lf 51133398294557) (lf 3219847)) (node (node (lf 119309428007061) (lf 126458199326806) (lf 119309428007061) (lf 119309428007061)) (lf 140200551833759) (lf 1876069) (lf 3359035)) (node (lf 53328528777241) (lf 876611) (lf 62129722712165) (lf 3178861))) (node (node (node (lf 84122371432581) (lf 94568469331996) (lf 84122371432581) (lf 84122371432581)) (lf 130304812884133) (lf 122060287959190) (lf 974903)) (node (node (lf 1946329093) (lf 14362894422) (lf 1946329093) (lf 1946329093)) (lf 104466222637226) (lf 123709890928845) (lf 3211529)) (node (node (lf 87421711769747) (lf 138554572243056) (lf 87421711769747) (lf 87421711769747)) (lf 46734412161093) (lf 1892455) (lf 3375433)) (node (lf 6778298403) (lf 14027432133) (lf 130307900350637) (lf 3473785))) (node (node (node (lf 112710479126669) (lf 100067101294636) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 5973385289) (lf 8255135803)) (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 11658900734477227884572) (lf 105784551419033653416149022) (lf 3408153)) (node (lf 51131384569877) (lf 7822338331541218279556) (lf 62129454243941) (lf 3359063)) (node (lf 10846928735012479320070) (lf 1827023) (lf 9298240007367613317292) (lf 10469212167)))) (node (node (node (node (lf 2483200005) (lf 15033491552) (lf 2483200005) (lf 2483200005)) (lf 127554490237064) (lf 5839151123) (lf 132507192107241)) (node (node (lf 1140957193) (lf 13893025846) (lf 1140957193) (lf 1140957193)) (lf 93696104730989123407855638) (lf 6376104027) (lf 17114579134)) (node (node (lf 7895918115861830975622) (lf 16913129596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819325103) (lf 123709890961617) (lf 3375413)) (node (lf 4228112407) (lf 119311039013063) (lf 1925227) (lf 3391845))) (node (node (node (lf 188423) (lf 13087473688) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 990910679573102740) (lf 1007667)) (node (node (lf 84672462880915) (lf 123157785346106) (lf 84672462880915) (lf 84672462880915)) (lf 12416639129) (lf 68725718556749) (lf 3293443)) (node (node (lf 972878684850667668) (lf 125359358771296) (lf 972878684850667668) (lf 972878684850667668)) (lf 12752224440) (lf 55531981545509) (lf 3522875)) (node (lf 2617548835) (lf 1794253) (lf 62129722662989) (lf 3309935))) (node (node (node (lf 13490004101) (lf 13087506460) (lf 13490004101) (lf 13490004101)) (lf 1062952877763674276) (lf 1777753) (lf 7986798647)) (node (node (lf 83418980732527781374738436) (lf 15302418532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 104466155389082) (lf 123709890863261) (lf 3244303)) (node (lf 120407060603027) (lf 55530236715013) (lf 108203214782563847118798918) (lf 3162443)) (node (lf 6778298373) (lf 14832738501) (lf 132507057823917) (lf 3219847))) (node (node (node (lf 918820095555379332) (lf 109962706092076) (lf 918820095555379332) (lf 918820095555379332)) (lf 450611) (lf 6510288921) (lf 8389615677)) (node (node (lf 47832447000599) (lf 131954818023496) (lf 47832447000599) (lf 47832447000599)) (lf 103916399599773) (lf 140202833862875) (lf 3244315)) (node (lf 121506572230805) (lf 56630687899719) (lf 7047274569) (lf 3490135)) (node (lf 12282355879) (lf 132505178579145) (lf 110620845065368920025317422) (lf 12214255623))))) (node (node (node (node (node (lf 1335429) (lf 1597575) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 123709085524113) (lf 140203907735783)) (node (node (lf 1187975) (lf 123156845821996) (lf 1187975) (lf 1187975)) (lf 3691405347) (lf 123709622509769) (lf 16980353213)) (node (node (lf 87421443301523) (lf 14362001487) (lf 87421443301523) (lf 87421443301523)) (lf 16980091037) (lf 140202699612375) (lf 3178785)) (node (lf 121508719730829) (lf 8486430125394151096454) (lf 132506789404901) (lf 3277149))) (node (node (node (lf 10000343173) (lf 16107044871) (lf 10000343173) (lf 10000343173)) (lf 25841543503907) (lf 48933972254741) (lf 132507124990184)) (node (node (lf 14026940557) (lf 126456051843126) (lf 14026940557) (lf 14026940557)) (lf 104465954168982) (lf 14967087323) (lf 1024113)) (node (node (lf 48929945346069) (lf 125358553464916) (lf 48929945346069) (lf 48929945346069)) (lf 17114325175) (lf 123709823844560) (lf 3522869)) (node (lf 14966579355) (lf 128107668971721) (lf 7181459499) (lf 3359079))) (node (node (node (lf 1368199) (lf 117657945423896) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 103367511405016791359471638) (lf 2072805)) (node (node (lf 46731190509587) (lf 139650460008506) (lf 46731190509587) (lf 46731190509587)) (lf 94905178124558541550665770) (lf 105181121531399715324264476) (lf 3449251)) (node (node (lf 32437673631771) (lf 126459138850916) (lf 32437673631771) (lf 32437673631771)) (lf 565315) (lf 13134550210374361710628) (lf 3547567)) (node (lf 11208532131) (lf 1925315) (lf 59930162339885) (lf 3506547))) (node (node (node (lf 7379382255801213173892) (lf 117658213859356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3154468903) (lf 6510288983) (lf 8389615723)) (node (node (lf 117108525703317) (lf 16912449603) (lf 117108525703317) (lf 117108525703317)) (lf 33539064438813) (lf 139103053652125) (lf 3178773)) (node (lf 981871590655615122) (lf 97926681079912863791333380) (lf 130857454854342) (lf 3342675)) (node (lf 15369347237) (lf 15906480269) (lf 139104127590573) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 1105999) (lf 1335443) (lf 1335443)) (lf 12416508041) (lf 8265082710607389065360) (lf 140203773485231)) (node (node (lf 1302663) (lf 138550008840236) (lf 1302663) (lf 1302663)) (lf 1387141674337452052) (lf 123709622493337) (lf 8523735135)) (node (node (lf 118208171548823) (lf 15301640271) (lf 118208171548823) (lf 118208171548823)) (lf 34638576148527) (lf 8265145767599913156766) (lf 3162407)) (node (lf 990895282651873420) (lf 57729259986953) (lf 16175145191) (lf 3293535))) (node (node (node (lf 11074117765) (lf 17046683655) (lf 11074117765) (lf 11074117765)) (lf 10994736874783114616866) (lf 12544182333624451366932) (lf 132506990739664)) (node (node (lf 1543675923) (lf 12482797626) (lf 1543675923) (lf 1543675923)) (lf 1515577) (lf 1810525) (lf 3162371)) (node (node (lf 84628054252200188107194376) (lf 139652204838996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 140200551866543) (lf 7181492323) (lf 3473719)) (node (lf 999903581552459926) (lf 8560262138234951729288) (lf 16040943787) (lf 3539303))) (node (node (node (lf 40133852274697) (lf 131951596797976) (lf 40133852274697) (lf 40133852274697)) (lf 95119232770189) (lf 122609976533143) (lf 1040503)) (node (node (lf 1677893637) (lf 1695939) (lf 1677893637) (lf 1677893637)) (lf 94905178124557991190806554) (lf 139103053766869) (lf 3547567)) (node (node (lf 10404368998033204142098) (lf 131956831289446) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1614019) (lf 15906676901) (lf 3211591)) (node (lf 1351717) (lf 6241755205) (lf 139104396091627) (lf 3408249))) (node (node (node (lf 42334217805837) (lf 131951865233436) (lf 42334217805837) (lf 42334217805837)) (lf 11745452199) (lf 53332287332425) (lf 8523833435)) (node (node (lf 954846693886673028) (lf 13422420040) (lf 954846693886673028) (lf 954846693886673028)) (lf 8389107757) (lf 9298154428528259072156) (lf 3293463)) (node (lf 51129237069845) (lf 117111478853765) (lf 1071984270166769830) (lf 3473749)) (node (lf 30239724199971) (lf 909391) (lf 9298240007368016167084) (lf 3277185)))) (node (node (node (node (lf 1089541) (lf 14362001415) (lf 1089541) (lf 1089541)) (lf 15637880969) (lf 6107603027) (lf 9372026984762097385646)) (node (node (lf 1695919) (lf 13087719478) (lf 1695919) (lf 1695919)) (lf 1499191) (lf 977398781112287384) (lf 140203773386943)) (node (node (lf 118209782145171) (lf 16107044943) (lf 118209782145171) (lf 118209782145171)) (lf 11732696719070832476190) (lf 53332690051105) (lf 3326247)) (node (lf 4228128799) (lf 99135754527527676485877768) (lf 15638241481) (lf 3228003))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (lf 102815948431523) (lf 14564368533) (lf 974899)) (node (node (lf 10134659219) (lf 13893058618) (lf 10134659219) (lf 10134659219)) (lf 466969) (lf 53332555767885) (lf 3227907)) (node (node (lf 119309428007049) (lf 131955757547606) (lf 119309428007049) (lf 119309428007049)) (lf 9371806279240076607646) (lf 57731139264581) (lf 3391803)) (node (lf 10625756950164884652048) (lf 876635) (lf 68726792478821) (lf 3211631))) (node (node (node (lf 9731907717) (lf 100066027552796) (lf 9731907717) (lf 9731907717)) (lf 130303739076749) (lf 118761685827734) (lf 8523800679)) (node (node (lf 46731190509573) (lf 15033172035) (lf 46731190509573) (lf 46731190509573)) (lf 104466222637210) (lf 139103322218709) (lf 3227913)) (node (node (lf 102815008792731) (lf 139654083887216) (lf 102815008792731) (lf 102815008792731)) (lf 55530505183301) (lf 57731273482279) (lf 3408201)) (node (lf 3020201989) (lf 14832771277) (lf 139104127639725) (lf 3506553))) (node (node (node (lf 112711552868493) (lf 102266124582956) (lf 112711552868493) (lf 112711552868493)) (lf 16040452263) (lf 48933972287513) (lf 2072701)) (node (node (lf 30238247673875) (lf 123158724870216) (lf 30238247673875) (lf 30238247673875)) (lf 12685107373) (lf 105785658228184424664121374) (lf 3490073)) (node (lf 85837127663781805736280084) (lf 8412634141899923931268) (lf 7047274597) (lf 3408215)) (node (lf 10847144907794593103878) (lf 1958095) (lf 1957999) (lf 10470088732)))) (node (node (node (node (lf 4630683653) (lf 15301640199) (lf 4630683653) (lf 4630683653)) (lf 1044936279761125512) (lf 102157552558725185994768402) (lf 132507192107217)) (node (node (lf 2214731785) (lf 116560447045686) (lf 2214731785) (lf 2214731785)) (lf 93696104703966975552176150) (lf 6241869851) (lf 140203706269886)) (node (node (lf 7896026205551489900678) (lf 17046683727) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12819325087) (lf 1013431976714764496) (lf 3391797)) (node (lf 6375596055) (lf 128107668906183) (lf 7449976939) (lf 3424613))) (node (node (node (lf 319495) (lf 109961363914776) (lf 319495) (lf 319495)) (lf 837765199746654370) (lf 1761367) (lf 811091)) (node (node (lf 1220629) (lf 125356808634426) (lf 1220629) (lf 1220629)) (lf 1515673) (lf 51132995575837) (lf 3318163)) (node (node (lf 7969822186296669536392) (lf 126458870415456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1556668) (lf 59930430971973) (lf 3244349)) (node (lf 2885984291) (lf 1925325) (lf 62129722662957) (lf 3342703))) (node (node (node (lf 10268844169) (lf 109961632350236) (lf 10268844169) (lf 10268844169)) (lf 1062944631225090188) (lf 53332287348821) (lf 7986667575)) (node (node (lf 86321931657363) (lf 15435874371) (lf 86321931657363) (lf 86321931657363)) (lf 1548349) (lf 139103322218653) (lf 3260687)) (node (lf 120409073885339) (lf 55531042086981) (lf 108203214782563847118798886) (lf 3195211)) (node (lf 10773348923200854310916) (lf 15906480325) (lf 139104396091597) (lf 3391869))) (node (node (node (lf 918828891648401540) (lf 11543371820) (lf 918828891648401540) (lf 918828891648401540)) (lf 483379) (lf 5973286937) (lf 68726792364093)) (node (node (lf 47832446984211) (lf 138551887888456) (lf 47832446984211) (lf 47832446984211)) (lf 139100906021037) (lf 123710025195679) (lf 3277083)) (node (lf 121506572230797) (lf 98530627489893313900199942) (lf 7584161893) (lf 3539287)) (node (lf 15503581351) (lf 132506252353741) (lf 110621361578709332567638062) (lf 12214919222))))))
set_option maxRecDepth 524288 in
private def p2425679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21cc35286a30d4221a443788710fbe217c202845d10c62174293898b14fb173c53cc5990c5d113e01680310276113c1d547df88ea1d72233c66308ba29e4433846708d2118c434885f10ca1f7c29084d710e21a9c4378a7b880a14923efc66314f2219c233886908c62194234885f08da20cc22e87df14f621ba3efc50510c62174202852709aa1f7c301862b10c61fdc2e88a7d01320ca4543c2bf068129f6431885d0fee018431680ab0b1a02041c48031075529e653e886908e21aa453c4a858c9221c2541c409013129f622e88630fee1404541886f0d4e21c434c869d04f20cac04c85250a42101c26b8a7c9507117443187f70d321a74305832b13060262540c6a310e6194c32a886710ae29fe28089b094fb219423a885e94f7194c33186a708c629e6438875d8c922192358c6b10eba0ee253bc5290a8929d61c48591070916962d5861504f209cc16a459f8b3e16942a14a73834e12ac2884a71882a1112537c39501420e4a536c0d308ee0a3c321842e94d719c4163499993320a32534c60b0c59299e3f1876d8fa61db2532c65906260a72531c2750441298618982c894bf0e0c22d47058ebe0ee2366c6cd0e09297644982e110e90cc619783310131296e280869c94b3078410c4a1f863a287a52aca550131295e19682a694ab08cc19782d494a71aa44384a5187f6149a527c4df149b1014249852694970ca41958098838f08840e3822294930c6c1534a47936a10ba522c1e70445290e4da8292948325d45164a3f8bc218ba51ec201043d28ee303869a94730e0c22b4a378faa265c51549a99352151a51ac6a310a528ce353884e8fcb1f043f24a3183f20aa2517c9c9052128b613e82b3052128ae29485770a8d28a6193869a944f0054512c34f06a20eba511c9990a8d288612d825d07ce01f250fc31f013128763d087c10edd286e352892e943307f41104a178d5224b238dc7c10e3525de4bb879c942b1f843ce49ff88e227fc5014a13844608840e381ea8ddf0c8416b46bf8d7e1bba508c3b1075e0f541bc4a0f88c6283620a842e94171774504c4050c5d281e17884c10d0128161c1856c940712ec238843094030f7c31746fb8fba1bea4ffc9f10cc527f64f8843093f71f3c33149f983ce165c10e49f78922038409f47198fba1c624fac2bf043127ce21789f1931a1f3a469c8d3002927be20283b093db2054482809893d71014293479f8fa61e7a4f4c8b1100600524f3c49302811ba63ed86e893cb069c0b349e38252278639487eb0de5277e04283b90db61f743af49dd862622623c9c7950f251eae3e987aa8e671b3c39947e98fd61fa24edc7d30fa127662c5856893af269c3e649d5834602ec08d49d38fa61cb23bcc7d30ef127460d284ac939f177413180a70c5d273626e84cd0795272e23688f493931b3c39349c78c3e148a4e2c12b13871c7c3f086f4936b265439245a18d32182c30385a10ae6202c47882bf068226ae193898092f71f0c32246e3810a014c36c87db0da51b460ab82d68d8701cc13146b5810a1b0c37145a18b4223fc34c860711f626c444c865d0c1617dc15989b50d3a1ad438f86c50f9e25ea35ac6d1113209f415986b505191b4617289aa8d6b26ac186889904fa0acc32e880b11e20b94147832b003a026404d897b0f9a1b4439487a70cba23bc4648809053a0a6c05781f303e2000435985950d6a23e436d874f0a5202142ae810106fd270603980aa937f0bbc4dec1d9051926ee190869c9373072c10349b78b661a024dac5a111fe26c434c86070c161a74478880b061a226413e82b311f619744658387130220fc4bd87cd0da21ca414e80f501fa116c47a497b8cc61aa44bd845d0a4a23da4d9c7270cc61b3c3ec4981857e0cac04c805f130126c6193869c935f09fc340828f135b25fc3f149958d9a1dc24c9c27f051d258e1318261039209123efc4c909aa0f2a3dac7e10fbd1ae620585228b431a744c9869d132a191c47c86990c0e23ec2bb8651061a1924479880b11e2232c1c386030c16186c13e85a111ea114422d845d01ea198c14e85cb934a1f322d0c27d132a15dc3288529061a19dc47888cb1192202423184150cc61f343e786d10d8a1ca43e1871f0ed61e7414e829b0c8a03fc08081f303e21ae42d985a10b960a3414882df01b21a2c4b1885e8b9707640ee8541000210ac35783d30d621ed42e546b9901623c447788c9101215142a181dd06be000435986b70d6a1ae436d8761010a026c04c8331116619cc33a83b893570c8445949a98f36269e3f587a6934b1fac39449a38b2a088c054862e934305e40bb806d0292051c4cfc001010a1acc3ee86da933b00044cdc6b90d6d266639189978f821e824cac2b313270c9c44c499184fa0a3a4c7c0f5053926363f0876a9317132c26d83ca93130d7c4c3c00107721adc3e58760930b0f242774983881614924c0c2210446071c103497f8d8e1c824bec40b0c591b0600086c30d8125ee40588f10d5223dc195840b013125e63ef89778fc21f3a4bac7cf12e71f8438f49718ae6189a4b7c6a911fd25b6181833e92d7163c4b4c2010441259e45988bf117225961ac842a878f0f1c00a496389a6139c1e5496192c2119c23d88f492c324c423488f692bf119c23e884692bb248c233892492b7256c4a3857b1291256e2bf8577129d) (ReplayFast.packedGroup 6 0xcac45e80990cd6017c1a18185027203d414e872d0e521f4c3f587390fc61c74163868104922be2278c6a7128113b627883bd09d92cee1938a8696730a940fe8099021a0a9a0cac47901a60adc0ca84af05de1bb435486a712821d34147899304fa22f4451876186362cc23a6c4af0d422514486881d084219dc38f87210e4a1f843e987950f9e1f8c3b88663085a15cc31d84150d0224c42d9874d166a1a7434c83290656181c04c893f08122aec47b474d8a0e13a41eb862e8ddb18dc31a8b10832b0adc069847905de12bc597871d0e3e1c8439287eb0fc21f4c3ca87290e6a1bd43e787e30ee210c421686430c6a18ec20a8419082e198c34086a70d4215cc2d985c50b9216ec0ca89570d6e146c31746b788f212bc06987250f2a1dc4216841512760adc38f87e10f9e18d4331857308621bd435b8901072204ac07a862f0a3a115235bc405166d06562b982b701a611e41a38b330fbe245c49b83b90ec21f2c35b86ed0e9a06541b388fd0036121c09580f508a9065641382b701a611e41a3835b07220004584812b032a041434e830d06420a6c46181c3058d2cde24385248fbf15cc59b862f07e2101428e845508a201141a887df070d2cde2b988d51032242459a8405070a23d42be8b1512692cd62b9862e9667146c280862f126d2cbe17784af051e264c31b863d0c8609f4533842d0b6617043b4876b0fd61f843ba87cf0cc61a842b98b2f118622a44ab831b05721a7415384f30a0203d45388936965f18bc1f8840b0a362cbc41888c7115a287c598c2b906812cbe34c869d0c160c841958b2d90060262595c5af04812ca61ac858508ea0adc3624b2783c208dc12d4b2583fe18242b44b2380c60882590c27f05ca0a4a58fc7db0d5e000258ec30d05352c6e07e812a9633019411046d78f961b5a58bc9f108552c563038566961b19ac34086a70b662c32589c41516230a3c4da842c961f0f9403e47658eca0ee2586c62f12ad2c2e23980d3161304bc4e1828e960f09f414f4b0581960b8c1474b03856e214a580c59512992bfe15b80d3025d1be631e86410d021be42a243af80ca0eba57ec52f0a62261a57dc63b08592be613e898a95ef03ec07b899e95eb09f4148499385ca264a569c35915a52bce1488af18c8610b2533c68114ce10b23f2c0fd0cbe0a723d0c37d0ac11be63f287a08d9f1b3c37c46db8db60212577c5290ab92bb6186834095472a8c3314aeb834e05aa574c10b01792b9e2e5866295cb08041524ae392ae1aac4a24ae18c7e151256ac653082a198c4f8842c8d8b2b5436287cf0cc618cc31a8547143a10ba56fc11705512b7632a88ac95b71d841dc4ad98b6610c456bc4af0d152b563b5879d15952b4e294854295a3044422b45178a2e04a22c0c3590b02152a37bc0bb0ded2b3e06c8acd89762b22565c5470c7e10ba564c46f15892b1e1ac8a0c958b0d642184ac382220a9a560c65112a52afe184868a957b034c2174abb8ca211d455cc57d0cc52ade15e82a6956b07644a64ab3860e1a2c1f3819095630ff43174a51892629423b1c1f905491aee1dc86bb0ec52abe13781cb04891bde0d1816a8d971e5437b46c78e421c8c36386cb0fc61e8434086390a892ab608882a88b130e0c2c4856c95571954159847b0cc52aa61818342954f162c10d4aa392ea0a32550c0d305292a763f5877494a70c6c16b498b85de0a323a1c4a902cd1b9e36f87bb0e85037600080dd0d5e1f6c37344678fee217443184670ae6294c434898b10be1614437857d10da160c4358a9f10e61a8454e4a9f8c0e159c1c28a9b8a021a624c5ca5310d2119c2b9886310ba1fdc54f8487131621c435386a110de21cc2028a9b12fa21b41c4857710d629a4505862f0bb60f2c550809900c602ac1d6837101012a8627e832b0d392a6e529886908ce262c43886a710de101435088730ae62a66301862c952f0cac34d498b88ce294c4348a9f090e15cc431885d0fee262c54d839d07122a5c54c886f0afe2a2a4c5c46714a621a455088730d4621bc545840510ba218c4c585730aee21b451f862d0c5e18242ef83cb0a46218c3fb84ff0132018c0558081006200bc1d6856504392a862338a5310d215cc43187f70c8e21ac2bf857710de21b4202897d94d2181c4be869b0d3206b404c4a9f88ce2a7c550846714a621a42028aa2954b180c54c4aa38ae6218c42e87f70c5a18bc2d58aa310da0e242bb886b0bb60f2c27d85249543119c52988690ae6218c42e8a9b154221b42bd857710de21ac20283a906d60f2c31785d910e21a8443984fd0a492a8654d846714a621a42b98aa1080a18b4551c86310ba181c43986a110e2262c2934aa188ce2a7e437857f10d61a9c54ec64710e12a6e2338a5310d215cc54e840510de15ec54d886c953b119c2b98a9d10da15ec2bb886f10d617343174a9d88ce15cc54dca970acd2a662e78624952f1804306886f152b1a8c4394a938c02159a548c4fb08a12a3e0868098951b13f434c4a81839e0a32529c6ab10de294c2338a810d4a21ca540ca810c0e21b42bb8a8b8c8e21aa540c69b0ae6218c3fb832906560264313862d0bb21024435858310bd119e233864f0ca21954439886d10ae2a0443486ab10de2a261938a3a9503119c32988670ca221b432788731502140443787df8c0e1a62233c66308ce)) (q (ReplayFast.packedGroup 6 0x195445049c1881227025abc5e30c5526065ab8b7691630acc15b883686f30d3c1bc47c385ee1e9e190833e8f3b22c44e688588a7316340d0c6070c5904c60ca84af084219dc35486a70d4204c443a88a9115a225c3ff889d11462e142028b87114a2d8c4e688a110ae194c20a846301b210b43b587e10f9e06842c6897c834322743ff88a70aee198c15782b7068220dc2cc8a69130104c635086a70d52065425782b304fa04c444887fb1102221c4468b63110a105423181a1171e21520d0c405099a220443d8b7a82631a8435484210cee1f0c29c84ed103a24344a28303026210245c641318cee108427683030d521a844a281a1127a243440e8b870f3a1174231847912622124098833f09d20c8419485e307ca258a098c3030686129c34e8455149604c44e0479d8d521a844a28b7d0566195433187cd0f9e1fac3f087a70f3a16645be8303121a2074317862d0b6617dc303893f0a5215742a1837b06a60eb40318b8c96fb15cc2bb862d0c0e24fa29cc1a10d4212bc2028b8b0a7225345be84cd171221cc22e8b609713129c2924b7d91da2e2229ccb8b0a7211742318b7c972305b42774b7d880a2df4292850111a914e62028b87034209f415984af0a722374410891116c624cc20a89cd10d62e3e17880d9162114e62028b87095e2d845c58539100e27343fb4b8b8b322d1a29cc4af16c2101429c885d12da292c0398ab580c602aa29cc4af16c210145b18ab50a72034c5c484a7099a14942498832971310145bd4b878c0617443154ab5880a166455a886696c30bc406c8a5584fa0acc32a828f0e3e1c8439287e10fa61e543e787e30ee2198c21684310c7614fc34047c383421a8435386a9095e255c4a08919105225245c387c30a722d8c49b47c38d4e0364069886f109e1dd6181867d857e0d0a29cc41504fa0acc32a8ad5085a1da43b887eb0f2a1f0c3928291051e14e433e864483431a8435386a9084219dc5c2895712822d8433b86a708421aa43508b8512ae25045c38827122e09f41598655071612bc5c48937082a2954249884f01a603f421687690ed61dc43f587e10f2a1ca43ba86f50e4a1f9414f8a71025204ac14882690342006404f86e294ab19dc21086a90d422e143538b89126e255c4a08b87105224642578b8b109e1494279850514aa03644378303171a01844e04b8d94960cfa52acb8b109e1054414891904fa0acc32a8ad5085a15cc3b487710fd61e543ba872508860a3c4c9837b05be230c1d8806114a92e2e20a82b30caa034c07e8ad5085a15cc3b4876b0fd61f843ba86f5088e04ac1bd804b07612e26353882912321aa44a086a112ae2d8e2438b62970f20a448c845d08c62d8c49b4b619052246428d8b60970b17742c9862f168e282c20484ed103a2514525896c931f0c344c7410781be041c09e4b83835202f25b8c17f05b5109631f84250a8d1cb60858454873b079c2a94195832a0e743968b70970310542164b7f8bee18b255ac4cd16ed26de1fb83f30add1cb65bf82ef048e19dc35486a1128a24844188853120211d415f834306822e044568655056609f439685730b2a2ad4551472d8cee248441882bf06860d045c0872d0616287c02f840b169e088c1f2802f01011cb64568341061a0d0c4768921095e133417c818516ee231c28e866b027a03d40d4829d066e1cb413c87d30c4e1f8c4db4b8186360c8c192830b0132061c2058b4e96ff1aa43508945124223b4429849316fb101429284a716f716645bb4b7983fa0a925bbc62d0c5e0f8c2d583ca96eb0c6c1854b73806603c25b8c39d16df1a9c5b6c6a112ad2dae25384509583193c5604b6987ba0f5c1d44b6780ca050a5b2c325064602625b1c5010a4a2d862038b4a96bf0be442b46f98df21b1c1464b558c0e2d544be4a9f8c0e161c2b48b15008e0d441f98a9e96bb19ac1634b5b8a3618aa5aac40b0a362d525acc50108a12d5e1a7835107512d56525869e873b0e7459fc327166128ce1938340866b1224519433386660cd404c4b3d880e1492519c50102221152467c11102810e761ce8b3d032a233c51982470cee2cfa5a9c6a7126d2cfe28e82bf167e017c543834302860c840c2830a967f0fc459f48cf873a0654519839d048e233a5a8c6a711512d3654e87cc965f1174231852507ea140428288190131233e33b82bf06820d0c190830b030e2d3c59f86a712310e7659e8195048e19dc5a68b2f057e0d041a18321061613740c38b4f167e0fdc1e188cf0c560e742f94b4f80be02aa597c247169a0bbc257883d108620dc32a82b304fa2d4434e8321107219ac292845d169e18bc31685b307c6180c34083cb0fce13343a388330e4e03645974b51908620f428084a7108e118c5a7862f0c5a0f8c30183ca969f15cc2ca8aa303b2212a5a6c67707e2102c28d8b3f0fe62d2e525869c967f0afc1a0834306420ca4195830b0132061459f4985877e26125a4c51b0d312cf63548b3c873b0afc1a18185030e0e7459fc045008604e21cec595168e0afc1a0832b064e0ca404c8981167e017c58a814301560e741c24b4787ee0fc43164b4586420d025a1c415088d17062e285c112912d060ff86110ad12cfe02f81390446071c08581e900292cf60ca88490cee1084276890d103a0bbc25782bf1676228c32a82b304fa2a1c18683210652) (ReplayFast.packedGroup 6 0x19e021806688230fc4208440f87e2103a209c3f1082510361f8840c823b011408e4121808a048208dc0450235047e022811e937309bc4dc461387ee184a103c047040d25765c2895c8a230fd42884377869e0dda30ac3f70c29185e1fb86168a270fd4289450f87ea143a1c4c35107110e161a883848c330fdc30c438786a20e1a595c273165529ce1fa8a7293ab01144ea4bc1880e02625dfc8c10afa22ca5dec5010a412eee1c185669773105407e8444875f0e0c1d746df8dbe02123dfc6f10e8a1efa5dac145031d1ace3598000976702fc0c64a5980be29625d6c23904b92dde2fb855e8e8f1f544cb854a8e7b1d1c39e4b7585922c341464b5d85922c3638e87358fd61cd24e6c6410a89266e08b82a68d5f00040ef86af0fb61c2a4c2c501080a121c28f497b8fd625ea3afc23705a91bf60a7800113361bf21dcc3b90bfa1d7c3ee87b689db0b4c12d419580b20502098c1950262261427644ef80be2d3c0a183e5005a0202276c9cd10aa0364178888110f612bc2108677161a20d42768479056e1bb435087270cc622443538573111a1dac27783d716ed2c3615d834116ea0d0a4e6cb0d110221ec35086a911221a9c443888d165e2732586c3270e5126160988b5d13092bc62318479108d26164c284ed16611f4e39386628ed7129c34e47278fb21f3c3a387e10e4e1dac3ddcaf1051d1c8617b833e8e3f0f8c1f2826089db19dc21087bb09da12bc18d8b4906360c9c3508b6f1062214c4638b6508f2034c15b840b0dda264c38f87210fc21f4c3e787e30cc615cc586498585760d04210867705762eb43dd898516c92eb600580450006010c0788138930b0c9c33b84210f7626142768b6f00be0c8c19382bb081625ac1a18b4f0c3209643154b618b662e8a5aecb5d02612cb645b8b2c96bb0c0c5aac2b906852cce11d82d4965f180c34d4a55839e09723e8c60b0d351dc61eb83e30c551d3635489408b4317742a94131832a12bc098874d0b4221d443e82b304fa11d43b8885505e203645b086a10d4e0a3c4448891111a1c7c54f87e1175e222a3b8c6a70e9a06542d0888110f62734098887d08ea21d415986550ff612bc210888d0ee221dc17286a11122180c3e889a396b61a7c5258967881618aa3e8c87d0b66173444487d10fbf160c3314771832a168435b87298d42224235bc2f90f4d16863a68131084219dc35386a10d6e1eec2d088990ffe22a4456885705e203643e1889304fe1ca415788b106860d04525840b169e094c12c89a30c991ca623a87ff095e1bb4147871f0fc21f3c55d8663114e15cc5aa45a1895e1954159827d165e2d242d088c311fa21bc335847501b22d8414789490e3e1c8439287e10fa61e543e787e30ee2198c34084310ae616cc5d645a1965e2d2413e82b3095e1ca4459885f120219ac06c828f0e3e1c8439287e10fa61e543e787e30ee21a042d987df08c611e447a883f0a0216823efc0d9056619542578663085a15cc20a8b330fbd1ca65a4827d056612bc23a8a550e521fdc06c8b61051e208438f8a9f0fc22ebc41247298cee10843dd8b4908ea09f41598655095e259c5ae872906822ecc3318abb08ce15cc2c180d916aa0a3c4a3872503ce154c3ca83530ee210c25d9c27d05661f643a38727051e036406982bf10652ebe3e78aba8e5309f41598655061a292c19c840b0c5e15cc33187cd0fb21fac3a387290e4e0a7414780f5017e0364069883316e3017c09c4b5d96920cfc1868a4b081618bc2b9866315461f343ec81cf0fd61d1c12e87350e4e089414780d916ba21624b3c475095e10842d985dd0fa2198c55d85730b062d544a347d18fa21f3c3e987e10fc61dac340863b0cd6259a5a4c2f105ca2162597c2f716922cbc3d3890096930bdc3d38956965f0bdc25787a714ab11d413e82b30caa21cc17880d916c20a3c5d7894c8d6f12bc5b886b707ee0fc40468097113a22dc48c8921165e1954159866b05ca2d1c31585730b6625e633189790d011ade5a486b71016232c47e8a5512012d2644b87ff115222b452ac9cd170e25b42058a4a8d6f1adc403882910622d244e646b786060d0c4b6847516e212bc15f86b711862394427895705ca27340698a4b14aa01cc4a485d503ce098a35bc96d17662ed435b8a4b08162e1a35bc27d056612bc42988c701a60b941478a550d6e253428d8bb78b2a18ba5dac303139a23b4525832900e6258a5d9c16d095e17442ee89cd0f3a237441e82e501a629525b8cb7107ee0fd44908bb186421a7a5b8c30312da0c844ab88ed139a17445b84baf8e3e1c942ee87e10f2a1f3c3b88663086215cc5d6c35307392d263018b49170d2eae2ca886e96e3273411d8b7104c12ea6212842a96e30bf45b8474d832a1d343548886974b07b4110474d82622e8421086770d521a9c35088a31282251432a82b3174a21240698ba9117a0b943a68992975313b45d3c3030f4d2e9633b877509d92e8e3038626973f2e7c0424ba188ea11c447b4b9f8db21f6c3834b9d8bba0e725cdc5f70c4d2e660458089066d2e5e0698852972b085c1d54b938c1a1a6a5c7c3f507e214925c5c1ed053511661c184588f770eec1e084ee8dcf0afc19d4317862e1b9c04246df8f761b7a56ec64f15b92e26238847910912e16238846312612df61bd83ac96f712a416b4b638ca6))) (q (q (ReplayFast.packedGroup 6 0x75455e863f082e30ea4f1c9e30fed319e22b8451035602dc08d4c6587ba0de2631c143016e0482630c4150885317e31f855c98bb269c2ae4c5b84fa034c28b8bcc81e70ca430940ed81da001407949e1853e27840954c59882a10b4221898d0eed315e13c861298ab034c46e4c538a86314650e842a989f034c626c1d90529312e4bd871c989306d40944c4787ba154a622c8930cd622aa621c635082a10642b086b30e9e0dfa61ec26f187931060ee8290948f006400d8a46987f056c16b4c2d8fca30b43e44c3d83960902536c973131a29b261dc5b50a85291e5238290987310141d94c3789aa0ffc2934c338576044461989e697831484293850517812a3e26484fd0a41081615d8b65054a0a9c1028a8e986b106c20e898698670aec0308c3196ca0d02143c28705121aca5abc40316ad183e307869a985f150c31f842a8b470b2405982c70592168c0a787010ec930b63be8730941b11945064c2b88ca2e02614c523074e1482188c311061e1af2613c5db0b9a2f12609c90b182530964a289011276308e20284870a4d308620c842e983f14ac2a145bd850a03ec2de4c1d8c7e158260dc6030d31306656d852d1339305e18982ce982b209c47189de9827206c46b89de982311fc4794c0f864e0a9a606c1990591302e1a583470855302601d8b9f13bd17e62fc855c980f14042914c058c7619cc33a8bef0ec916f6188829c8b6b16f42da85410eca1b0420c80c3085d300e48e8013001200443d947dd920a1f725e8c5e517a130061ff852297ff17842f58bfc8bcb17642f28bfd9232004c004801100292f464a489110bbe004c0048bd097e717845f94bfb83da157a538c65314e12fe6202852297ef22342ec888897eb09fc5e6449d893a10b43c3cbef0f0d2fce2f3894897e30f442184bef885a0f3c21747878d761e1c26246d9882e052c25a849d0db12fb624e84f4973f0d2c1a3842e893b105c24e842c836f2e7c0db4beb86960d344bd4be9860a0d0a5f3c30d06752f9605c80ee97c7105c258842c8fbb00243ee4b7d96fa110a5dcc009177100ee01e803b02551d5e50a875697c303d40954bdf913a004c00480110f591bce54e86f297bb11cc06684bb08592f6e1ac85468ea31af43a883488a2f03f420a84730e3a1c9454e86cb132a145a5ecc5290ac1145e3e4851708592f160048bc497af06940d684ac97ab0c1407bc5e10d1502d620c80f701692f4e440888d0bbe2f1e0048bc697a300443c84bcf883210b25e6c0d3051d2ece0a28bb2979716fc2c04bc981ea29925e3c01100261e0a5e2c013002227a25dcc01300221e523eec0130fb92ce63f287c9061a13cc34e499f8452267a599c35b08612ba6398877d088d196632c829a94eb18342b349cb8816149a4dcc40b0c5d26ae599801091db243423e884291d31ec4236879891cb214c23e894491c3257c498846d1091237613e87f7051e23664b9872a91ab214c23f890091a7234c4e5883e91a711a423f8846919711f423d883e912f0cb416e487b80c21024055485d81c22ba241ec2810506267240ac7e105ad204619682d4900f015c05547f784fa0a723f5c27d05351f860b183c4846f241411b823b00121f7600887c68fb70ca44d547cb85fa2dea227c48b089d1f2632f8bb8802b20a400a47c1903a1f023d9c82d0f651ec63f987b08f5b1ffc3d647c7902a234a3ccc8190f311e5e41287968f2b1fdc3ca479190421e423c7c8310f1d1e0e3fd87828e8b202c3a247c587e629d21e5c81107950d460248350868b20141a24389808e26e21c3c3f307110e161f9838487030fcc1c3434987d60d221bfc3eb06fd0d261a4838086ff0d241bf43cb900e0f2a009c0130795002600483ca802300441e5401591ca00523e0c8d900291ece47480148f6320f400a47ad912e00523ccc8d500291e5e47080148f2b217400a479191ba00523c7c8ed00291e0e43d80148e8b232c00a43c5878a00521a8c35100290d161a28014869f0d3c00a47178e8a1c5a380c7450e011bc63a286f0810b1e4404240018f2200023c0c7910f1d14ce3e585328e271f2c38947518f961d42382c7dd0e091ace3ee86b28e971f743a546c98fb61b22387c7db0e1d1b963f086e48e6f1f8439b477d8f2a1df23adc7950eb507163e081c480471f0401147678f821eb23acc7c10eb116a63f585a88db31fac36c40b58fd602d2322c7c70c891c263e486448dcb1f1432245a98f6216a2370c7b30b5114ce3cb85328dbb1e6429944a58f06129236cc7810949107e3b3841e838b1c240e240b58dca02d2042c6e101091b2636c80848d7b1b7404240238d92008a000c6bd0001268617389a096530af459c4981968e260257bc03d15ed113e012844e95fb034c59443b987de0ee256ac34d15f928962318ad48b4b0fdc2d24a11944a2842371c03b0dc52ee62328bb894b30afc52c4aff88f22bfa559c4e715652f0e2cc8b22873b162c1ce479d916e1e725c2c57714ed29d61a88a7494cb0a145324a458b2a291250cc2b91431282e2c98a0a83eb00fc0fa41f7807e07da20fc34b083d14ce1a685328bff0fbc2ff4367868e0d9a2fec3ef0bf913e61f684f889eb0fb427a44f787da13da1b2c34706c9014e01d805280a300ec028438180820e021bfc04106fd041601e8104820700f40814b258b1e2c921bac34f06e9) (ReplayFast.packedGroup 6 0x50c0a082a1016e0864019864901e105ce57e8cb302e61984331845d116e200c3ce8839057e0d0c1a082df061a192445c80d908ea118c45988bb00ca30cc0a0889301ea23723cecafd196605cc3308b8d0cc5198657e8cb302da22dc40185730b0615dc2bf866111662304461879d080a282454b8a3f0bbe173c3048877178a07642658a4d1846149c5fc88391176123427984ff019622e404c8295082a018c38e80ab153a02040188b7c82e705cc57eccb1118905ce3ec89c9116e05cc2b985830aee15fc45988c11186101451f8a97141221dc30085df05da07645e282950996149c06c848d117105ce57e883902e62e3623c8a9095fb1f644e4880110ee0bb40ec829501b22a4632488b890030afc5f441738f9e26343ec89c901962b5c0ec81d503ba21dc32488b9100205cc147827d1126195e15c8be882e7192445c80cb0f9e26340b986571175200645b8801115e22d425784db099610b42188bc50832105c1af8c728caf0c1432488b90f9e28544c687cd134e22dc40088af116a1a2c5ea85eb0bae230c5e28afd09f622cc2438b8d1522231c1bd83830cae230256bc7cf142a26343ec89c9052a0a4416f86490c82190c45c8545085a16cc56b4cb38ca6195432788bb112629fc4634cb185e20f32657c35908ea1b12656c603145114ee51d83290a750d9658f874906c932ae4bb854499531844194869a947b0af451e4ca7857a04340a04ca5857a25aa651c3cd1189328638986bc993f19244624c9d8b1e2c5264dc28d193319042a34c9783aa267264ac1d91545324e06c8c9186b2283a647c607153532363008bba987718042b44bbf8c02189a5cdc30d067d2a5e202862c950717740f3839d04c600c432583e106e91e762b98a83118a1aa435386a1117a230c463879d11662efc2c18a9f117d1e7635388c30d5222f42028a990f392a0e54b8a8311652a5e2c18a9695072a0c5cd88c295072a0c2b982df1532179a541c2df116e200c3418b9b1186176445f857711822c9429d88c70d4a22f45fc833f068606b415c83368a7714e429d8a82973715fc54bc647117d179e3458a970c5d05ce329847905be30ac25781730d162f542f388c3117e15fc33187d90d9e04a407e8b5511252e3645b880305be148c2038b8c8f3b1aa435088bd118e166416f862d067e1a5c5fc82f10f392a665cd8c27118a1a8454c88c6984f173c3174b9b916e200c2028409117a1a944638a4b165d2a5e45b880307fa10142048bc5117a1a944638a4b0ed529ee2cc8b9a92fb0b7c15c8679864e0cf2079c4a70ed603cc34c45b78b0e2c5229dc607152d0f3635486a70d4222f446188c712fa29ec60386a9117a1a9c46186a1118e25f453d869d0d42231c35388c3100622dc35488bd12fa16cc53d8341184e30ec30182b9112609f432a82bf107219e440088af116a141427e850101322f1445d89b9079a11b42b985950cc62a8c45f87cd0a7607740ea85b7186a25ea61dc62b0d3e102c2828098984f16cc45b860b0c56189c34f83ff0b2a084427e88bf04f62f142e2823510ed29ee2d988b71006292c205862b0c061a5c35c8a7b026222e253dc8b709aa13245e2497d8d42231c35388c30d5222f445b880314f6230451d8a4b0816163c4be4a7b8d42231c53d8ad395a6301e157834095a70c9c159889294f7200c45b86a9117a1a9c46186a1118e2b4c45c855514f622ec61d88b308d22efc32886630f9a1f3c4d287b5191a323c27e8c070816292c34d4c079006155453d88bb08d2194433187cf142a309c31588bf180e2e140ec8876991f2b4c45c86a1118e1a9c46186a9117a22dc401869f061a0c9c525889308161ae429284af091e1a0441c863d0fc9323656988b918761f344d388030d5222f435388c30d42231c2aa8a7b117622cc1be8bbf0ca217dc2ae85290c9622fa613cc8d0c5622dc6134c8d89fa13242914c3b8d5222f435388c315a622e424684051876149a645c60b0b3218b2644cb85190f25dc3314c3b8d4e230c35488bd080a2b4c45c848d09922d2e2cc898094f71404240845114f60e02569cad30d42231c35388c30d5222f445b88031696141427e85011876101429c862d0c5e0e1c301860b178a02641ef8c8580c60eb261dc5011176105423186530a0a13cc45b8803116630ec4be862d11821a5c1be834108860abc54e8c7d8f9a2aea61dc8b71006102c52587d101312d2e35088c70d4e230c35488bd116e200c61d840b169530ee35488bd0262148a569c6a711862b4c2cc88b2980f22dc5c38c7c95a711d45698839057e15cc35388c30d5222f435088c71466224c32a8803116e0d04525840b056604c413e86630d72301c3e687d909e622ec54e89c914e20a3c07a80bf16e12b4e56982af0d4e230c64288bf06b229b42c787cf18762302642c6a70b2a230a569c6a1118e1a9c46185730b2a163c45f88c115a628543e78abb056a28cc4494c8384fa0a324e2c46501fa09f406989c5179913de3c484f6990306ac08d477b8cba1dfc3bd87330ece0a7c320856098ff190c2234c7d8bc62f1263dc5430eaf1d5c1c94c7981ce04f263bc7670edd31d64e6828c97f717dc5fd4c738b3a261a638c9c9051931be0138033043d31b60f2807904c631ae12d85ad0489195e2ba86570bf62bba634c6070ae130ee15b8aba95fb11fc2c2835915fa)) (q (ReplayFast.packedGroup 6 0x34442698bdf02fa228c3ff889d0d4a22b430186b70d3629745258aa91a3e1b0a0bec8ab09be228c26984e717be34440be8d130ffe22743018cbd0d3216c434d8225061a06b41908a4b1a4e224c315827f014e06240a2816b058a003c39c823f12fe2a04131417d895e02fc590817d1a3a1adc52e8d250b5a16bc21d88ab09be1394451889f1a4e11c4376872712e2198a21dc17d1642347444e87ff0cee10ec4d14d1d915a10ec44f81311a392bce4c68af29a4f0abc1a149a38d6e34941df83c90b5a16bc4d184e89a4b090c138833e9a471aa44514d198d4222b20becb2110ea05f405f84af1a32227c27288ab05b6224c68d864b1149346e17785c503b226b268ccd19164221d40be84df09a6139c3238d110686228c5ef88a5055e07642d882db0c02180c4498a5d08e2229c560827f0aee2a8a688c3e31a2126b633589ac9643348c68d49ad964226b43404d2387c617445ef84cd11461784690c6a91155346e68d818304c2098c0e487ad01c6227c09888ab09a6139c1a18bdf0b5e347e10a86269a3b22ac35284df1145346e0c180eb0066227c13185e11a3304c44554d1782be0b5a68ac5ad05a9343668688ab05ca224a686c2df19d634342f08a5c9a1b0b7c67580050d16134c52e807904c600cc0c4896d034a05aa675c0071a1a33ac34584df11461adc689c6a5115933ae2ef85cf17be057c67582d69a23134c687c5cf17bd34362f08bd500f23374269826104762f7a396c5010e59342e2ed85cd1805342628084890a41341e30586269a0b178c2e88c029a0708ec2e886010b6133b625d80d9082a117c5884cc18b5a0b7262dc15f09592f060ec889096e30afc5b8449d973e12721a5c34b178131561588c5498870ac462d4289856e0a2205ac0c30169058e00581628beb011c024856a8bdf17bc1df85f4893b0fb424e4bc18c7e310a3bdc65f0ef51e8e32d87a28efb0d1c3be40f3879203ca4f1c2b113c5291e06d8a46971f2e3c5e046d98cea1b6262fc65b18bd31ce15c8cc08227002c0894365868e0d92636c00718d930d61a58c34982b245c60a4b058b1631ca569c2b315a5271615889c4851309fc58240b5851202d2666c00b19d9331e2cb8ccc991b165c66346c386061b0a538c46314e12f4e5fb8bd297ff16346464bf78bae2ffa2f2c5d30bc92fce5f98bf6978f22045e34bc5916e2f123e2c0490f890e1e0248386870301241c04d0185fa06440c6807902b61e3a67ac921001233d22fcc41708321b043a9876506fe17e2384c7e50e661c2267fc23305a933f6253851298ef14a420a837d08c20d642b08c77085d1e8e230837d082a14a42bc83590a8e1e6c3d18a9d0eb626542238395085e03d402580bf027d307611d82da8ef70a7c3bd872f088e1d9c60e4cfb8112017c090814099f3132426a801299ef0d740ee854699eb248400980110f1d33ce1ea841099e314a42bc854499df0c242eb868a805301c401480aa902b0c7416d81c90481058e0b1800f000a0f2440a4ced82c6003c00283c905f6205640a8ceb85b60c741204c5f953a269c62f844699d308046704ce781a633961ac842e99c70c6c152439f88b60e7c22a4a05840216445024ce18b1615b266fc4af159116d60ea85b4870b01241c24cdd860e139c3454cbb83b216fc65d4cdb860a0cf266cc0cd1599330e0fd856897b315e45ec4117822e116a5edc5790a522f6a3d0c5790a521e823bec35706ba261a3b6c3590ed91916223877d0c891e7e1df8cc28edb1a043f1876d0f3e30ba66bc69b0d3206b42874cd5808a011c1544cd3843600a41104cd183ca088a667cc1d088d333602e83710759332e10082a899930b94170888e99830c6c6604cc780ba33160f4822299870f242754cc185f20cea65fc31b067932f619487d0997714a42ba854482272d94089809899730ac44544cb78b5618622afc5290aea157a089c113054d32d603282229967018c1114cb18dbe1bfc4ef814f0ce60b22026c0cf009a04ba655c4fd0d39327e3008570993300ac1bc4c95898230aa641c0d901962112639c1e903c60d442b64c33929a2404567892e9773032c147486390c62ee2618c6ab0d46251260cc27f0cd62d744c5456f8b220e0c2b74bad85ce0b2256bc3c50f320d44022845a95a709f432a8aa29533000c014802f0156292a548c0d9144927ae24689ea900717445d6476f885e18fc2a145b58a8216d420b842e8bcf18dc3208cab0cc505ce45b880302e622f435586a51186231c2f3847b08fa22cc41c85990a761f6c54345e78ede23140b988bd0d4a1aac46188c715a6306446086510aee2a442cc8663186222e406c84bb15ae1c9c0ec82df153221dc2f085e698631dbc64f4a91983223042bb865102e622f435288c70ede23144598c310f9e26345678a9098632aac3318893056e0c9c5438838983305cc45e86ab11861a94463876f118a22dc401858f0a76181c5d188b3145217842c1889310ee2f0e32a82b304fa0bb464a4b8d8a563062155c10d05552df608489f695fb044424284568f3b0ae41008bc318611dbe0b986a9117919861598c8282e72bf40b982b710720acc44982af02da2fa443b866109261dbc2c188b28cc322dc40183410cc22d923b7c1d905da05cc15b88390912124c24788bb116622e41ac80d919261dcc3b789c9132e3264149466180be) (q (ReplayFast.packedGroup 6 0x24763038568923311dc673491599021142012c02519f11d7e012875e9223009454c4113804a044a3cec0250f3914ee012853a840b00941024009804a0022008c0250021243601289aa802700940094909804a2d92199c02506650cc60128330920b009452548f1804a2ca2476c025143d1f6e01287da8133009404c48b791220bbc4ac489d83120644254816a910301ec12d871f0066064240ac477102a2f32421cb05154d20564da8ce68fcf02a4110474781ea292232cc3c9099e19621b6c36d08791966496887109c61344601443b86a60eb2012c0251a490fde15a87e487eb0bb44c843f38d821d4a012c6a300490fc61598af8878703f462a43c186fa110a1ddc81505ad0cee15d833a871b0424154425189be0c043454025804a24641f883f70c5508460f2843a83970a1432c4097852a12bc16f868a812b11d41ac87470cc5023607a845a804b246404b85dd12220f045fb8d05012a16cc0e588ed122a084444e838d011a0acc01281cf170a1e9413e8c70811b15dc32883f107ea1aa448682f7116e0acc33585230a4a12bc22e8978804b084444e82b30bba244447689150aee096c47689150ca20f0404683c307e20eec1fb86a10c5a24842cc825111e222dc1f988631442009410c82bf108611fc330c9b305110fce354890d07e20fd4291813109b224121c6c919012e0f045fb8d050d42248412882e5116d072e48c80970bba24441e08bf71a0a16cc0e5821187ea0fdc3508921064e1a7a0e5c3f707e218b42cc88f10b1e24542b98211039607b41e083c307ea0eec44e82b304fa0e343f5830d0d3e248432c8bc505ee0cf21c6c5290e561cbc4d28a150ece1f342a18bd9071a198a0e5c6510caa2454100889c812f072c0f68881012a16cc48c83f307860fc41fa83bb07ee1f9c31689110be615cc2c78599122a23c429480970ca222dc0ec827f05c22e143cd87a5134e27242b0828d06fa0acc15b8909113a210c088845a842308445a341cb910224640e583c307761f9c2f941cb923223b448a809507820f0c5e880970395090e6668722839723b448a85b307e20fdc31685730d0a22dc294827f03b20b842a287a51392349c14640978b661a140ec852907820f0c1f883f507760fdc2bb85450f4a27245d889210d4a243469488630c920b54482831b01b228b444e40958b6624641e080970786072c5fb8bd317a2090c1208c3d11da245417d800f078202541e183f107ea0eec1fb8bb1124207643528b85121a1e9469489c910c6059c1768a530cc222723f3c595168d072e48e891903960944350892084a30fd41fb8bb08397089404b83c3116e091412181cb04a21f9c48a88ed8b1e26da3f3c5dd123a244433585b307e20fd41728d2706860ae415f889d0aee194469587d90fce198c340845d11da12bc28f4d2b85ca09fc33583f507ee1cf4163830d06261a7c4904d2989be148a692c3f707ea1a644904999997607644cc4d2385f20d0a68ec19d0251346e49380d3109534661ac86c4964f270c094475f85fa1d7c5934d13981603243594c45963e1b4a3afc2fd188a1d7a686c27d0fc931160068073143d196618986589643179c14845b581a631042da829094ef034c21640c381862f3a52ec32105a9277e1ea843c82fb18b41ec8626829b277c35b88ad02fa05345ea83ce93bf05f40a68bd511561ffc44e89df14ba06424efc89302fa05345ea88ab05ca09fc62287ff113a02fc1a182af1326277c52ec0731a25277e38e8735031e0514164830d12d905360be8875164205340c8818d00ea029c0a28a77115a0d0c35b833f055e224c1868a5d115634345ef89df114a0ba40ec8c189a1b29dc4568b2102fa05340c880a7031a12ac29186b700ea297469188aa94bb224c4568343055e21d40be868b1502191c2d98bdf114a12ac0ec8a5d04fe1a6414686070e46229c666c997170929de590817d029a064403a818d0d1a1a844558a81067e2f7c0af8b98829b0d0c157814d115a33341e7c6a11155053666688ab10ea0bbc05f8b21013605f435b833f11263114186827f13261c743918735132e0b1c164822d045208ac0a2818f00ea029c1e788a503b205321e7c9df079e2f7a4efc5cd0c0618aa1e7c4ad09fa348a0d0c58703410536455887511361ff444a85350b8a346c24f8a770be616ac31685730a9615141e7852913be229c0a685390efa226253bc62b0c5e181c2b98a77114d333605f887502fa1ffc44e868b068616cc2ec82af114a19240ec889f199a22b435b8a5d052a1c943918995132e2e14453853b1132160c675c35908ea1dba666c17d15021a2c2ef8bdf0c922c8419f868d173233ac666867d01dd28be51787d8964321d40be87ff113a2c8405f8343055e3434449833f061a292c45686711a3222ac34585d90bbe229452e827f03b20a4438e8735059205140c7802d00fd346644e87ff1a270cfc5258d189a23163c30c4d0d8ffe227450f833e96eb057c0c74b2182fa06445ba83db07ce063459087ff113a026419f82790c552dd60be818d028a064443a87ff113a01fc19f8343061a292c50f82af115a224c686867116ea34644554b758c8e22940ec827f16e92c860d2833e9503173c34549a38c061a7a21dc07904c508f618e823d05a905f621d817d0262227a3b6c5c50ed910ee0be84d91a4505f645584df09ce) (ReplayFast.packedGroup 6 0x31de32d8c76935b0b944d64c55854a31525bac30116e90bfe17f8d4a9ac3196c6b0475180821d42609c06318251e8632d87a09a6f0bf469b47f7854a1fda3f5c2a50fd5351628a8d448cb3108432c4d058bc23412685c5d91a1534be1f08d2e9aeb0324563c283051d0a1e143829c8cdf19b433787878c761e1a230c461132226d45634d7392e626342da4d7184fa2f324d5c011001226aa6b7c4db0bd61a2a6b6c5eb17bd2afe26f8abe9ad70b1c6b4c1c303ed0d1e1a3834d0a85359e0ad818d099a137469b41fd8b3232cc0fe821a9967166465980989acb017c0a14b3d89262cf26b1c5b3170927be2cc89ee9ac3105423083c098ef15e463b4d5f882a118c2164153894610640a94d5d804210c26adc03106e935662ee862e8e3f1c7c1f2877104e6258a6abcb430de604aa3c3c78715f5355639e87729aa7177c3454d518e7e0bd24c4c1d51311353e025821c9a9b105c20c814e898b26743c284c49a97175c11d825c96eb134c5ba4d4986be10c2579c97315e534d61418d349a8f1d2c1b34d4588fa2e244224d4383c207ec10e459f8b06167a577c57715dd35060de81f69a7f036c1b18d3d136a10c269ac0c91a6934f606d8c40984303246104d3b86e2154a5e7c0c9179d0c26622805081ef0c2407b4d398b9e1f7269bc15b183a004269ac419162134ce06c89909a5f00c41bb43f387e60d22695c3e700fd28de444835910f91f5655d8359146d1d663ac87d499ab30c44a049f793ee03a41a84a3d8402162c5828a3c9827166420483b08987130c60943d1822204f21b2c3d106c9314620e80af088d303602c80e502712ea62b98ba4974f14a41ac8c510a8d1eee4b9898d0f752e0625d8a909583139c67a4ab786fa217a53fc4bb01b22e02537c173117d1d461f58750902f00f40208b43102d1cb6073872c94b30d6450a898d17522b22529c2010b1e15b2478c0df01ca1eca3d6c0df01ca1e62396c0df01ca1f1a2d1cc0d0b450a963968d2b0ca2195445382a5109a04445608327156d1cb632a82a511e2294c5378b63106e1ffc2808489174e1cb464782bf177a14941eb841101162a1c087834306421eb444f81310d0e22aa3d6c18509ae03a418587ad03f62962537c8f114a629fc4788653054a2cec4234a538caa294c4518cd51a410e561ca8a6f00a13356478865514a62d8c4518cd51a5d3046608869c99ab181c2c7817d153e343c3134ba789160e0c0328591075e29d41d883d517be141c2284a5391e219541528cd514a60c9c5d34d3183b2221a694c8491a331aa44284ce7911e0c0c4384a538ca6294c355893099ab20dc4248a8915bb1aac4274a058012004c50248f18c9e194c49d82a510a623c456e4ba782220af45d34ccb881214e2608c50d01312e9e10082a296c3017c0a04b518b1e189a54fc5070d31281600887b0821f04f40a1810f00be026248cc0090022004c3c847cb8f96316a478c1110c6d0cce15e83329087080c2b6433399aa0ccc4784815861a17dc279869e80ab01540a14637857a332a318c059027e00cc10c42a5856e0a92200c5070d390a9615286510caa210c2008d2b14fe229a200c2a51086195409186350c6e339c28089b111ca22642008815115618c444f8bcd0e4a265448c88a5153e2d42318c65510860a940918ce70a0226c440a88ab080218dc4be885701961a9c14788a90c62163c5b0481582460a9432a884319ce100428089b111ca226431a86370c92191c44f88151149100628089b1080222ac17282ef05e2224c43a8ba710ad100628089b1140a0b7c3ff869914b632a4306860706422414449840105c6215a502c64912fa22ac17888569087194c152864f02462b74560893b0402210c49784811822256435389570b1e30ec5028c3709f633d2502ca050b1e0ae4100896b19a6019c05485249823193c4218b478c9224ba421c64f15ba2b04329893b140a2d1c421894d120218d431b8814968f0b7c5aa48438572080456f88429533241434f497d890213645de4631890218c44bf87e30d0212bc5de48e5890e2d1a3e2c479182115c62b887c50ad1009626480248ddb18342b8440189be1a2c32385230802029c2f88191031e31b45f242a591ca2a643288655054a24a4453893f01a611e415c897d0dda12e425d895110da0c1c33c42a58caa23946948655153211f41528d19113e034c37684b9097622ac42b83071a650a9632a88e5054a0b7c698832111260b8c42b8d33829a34ba698c655147634be35588a89a5b163c48e4d25860e2d5254ccd250ca2192454c4d2b8ca2194c49a4d2591ca19546928d29854a228a692c6a90caa346432488aa9a330a944724cf98d562552673cb63054b080419382b90549333664089490b0623f2196c32d055932062c2857f11f12b8e18082d691cb193c0918add15822394329820112760ae45028adf1202320449780d315c6163c10d8843039e25342c18d189903193c4a28c718c922f663548958804b13542408025001200441a8845093bf277c2934bb188ba2c425b2c19103160be40b54b4787062d62594c2e310e12be6004801100261e62553c0110012004c3e04a9992a21aa449f4a538ca62d8c544893694970044009834e9493004400980090f2d28860658854943f14042408450936f0dbc21e49ab80261d124bcc0450092115a490c60b0131))))) (q (q (q (ReplayFast.packedGroup 6 0x26c2048db3156a16cc2ef80690102093400b82290dc52446108884d08fa1a944a986a912a237a445382b304fa37fc1528825067e0c3419089051182270443680cb036a0a24584871d12e6012c4d287cf0fd637543ef81ed0ae623ec10e84091b662ad44888a3f0bbe02024e0c82512a60cfc482809b0642230418682b304fa244c4118649125229b45e68c5511f61c7439180fb00c610246d98ab5134a1c6c4e085b300d21fac44581d9049a08a46504211857e0d0c35489511bd2229c1598dff05f60c14460888b1bae25cc3e782110ae6166455588fa84230afc3528953104a2baa075c3070cf9038e3af80eb0f2e056c0718d77031903ae10880eb0bc617442688a489c0f0adc2c185e71ab1381665f88c09c0709fc0ec8d589bd30ae43528de8996f102404585990c5a32dc6d94cbf85f632fa19dc2f906360cea662c059198936fe0fc8dbe9c0301cc03c88ed187e1e5a166c27f059937fe4a386a91bfb191c4a84965882a25926fdc649125127be2c189ef11f537e652e83210b5e1a7a6fbc149016937d63c08bec9be703ec0d8812894970c8452d40f38a02209459e8d090a4a241407983d7149629226f8c90506812f2e4128905172a1ae42ed85cd09fa2922221c443179537be35289529bdb1a9c4a74deb8d56253a6f4ca3312a532866508d6898d702640398c6b0d85352e4a882df05de0bc4172888b10da230426c875f01d61e5c0718d4a81d701e40754de78d46254a6f2c6a112a134ee17e818e977f1a844a94b338b9a176c00447518ea21122012c50116660092575c7db0681205615a86510afa0df440a4ac78b1a2efa518c30d0fed27de0608ac6843f01942c8821e827f019424282bd02222bf451889f7027d0f862cb8d3a832f12ac575403180620f841bc408581fa034c13e82a50ed21dcc4d28a9d13921b3c686829f16860a440958129032e09a400c809f0dc602141be87151a81378e152827f0ce225ea085c10b08ad267e33882c914d6051c0a4899e986b0f5c20745c3883a106c61a877d0b85067614f829b033a040a5cac9051b7a259a5a4cb950751292e34e860f0a362e3a1b7cdaf05190da61b7836914952ca65a48b289aff0adc07e8d7e9bc315fc6d0477b86fa1dea6efc44b07092cce2808c1a948311e40698a410cc51f460688b3286630cc43e8869d034e0b5a6eec09f036d31fe18988dc902b03f454e8c7f18be20542244ddb861a1faa511ca230525184e16a86130d353766204862c99ff0c7467f4c57951a315c6554dd784fe0764170828c85a30b44138823e9bab11f433147df88fe1f7a6e9c3bd079217c26e8c3bd079217ca50ec4690cc5110e50e8c9087e7118c20a8a71088603fc1f944278f361c7414a8427193535662c186c5856e11fc551428b8b2a3562064c2a506b211bc2c186630d8a1f3c06480db142a0a2c52c4dcf8f2e37362bb87909b9716541114dc98ca60df42be856093af11a432889d70f41371e325894a9b8b140450f8c1b004a261464783809b27364c44b4dc38bb618ba636c08b18d92c9e59389909b8312045de4dbf83c6086a6dec6970d7136ee4d28b8a9b331714678c1d919e1325e6cc8990896f077464b44b1850a0fda214cd6f19561a7448689e4851712dc2588429051536e63318bf78b960fda368c6d101312f4e5fb8bd30b9e22326dbc0fd13c535ce069898d142a35cc3b74db58a0e1152536c2a508f2160c1ac866314da1f3a21dc37b08751f4604c83310fa123666b888d90fd5275e4eb86629b5336a449a4c95819a32526d9c40914f10e7e22d839f070136c62ad86628f0f19cc33a87868b0307642c04d49896e35226d7c27d04fe224a6d6c4f3185936ae55385cf128117962f28bd10b9e252263fc65f18fd312e3358c4a8a17142c34e4b37880a140459b4da98786229a6d3cbf9092e1482600c4dd1801369613f8b109b47191c4a649778b06198c4bb8cea924326e44904da183b2367e2f38aa28c2716bc13986129b3b105c2164d7d90e213744a14177897605da68ec4031af9205e1f68d948de7119421f88170de600ea0cbc1971a39366e0698d7108ca366607e8b269b2f1c7454e87c89b2b0fac630890692431a7434d85051241279625589e49b272cac34d436181a20d825c6c4f30f910a2e5c6854684570a2c1158a6a8cff19fc2184d5b87c2356a625c27f1896264a6c8c46308ea23d241ec99d107a07444c54d8186d636026c7c4cb1301363600580030f61317662e87cc9b170a6c14e81f303e22bda6c4c0cb1321361e06080b3025136162d682da9b070a143f24d818bb6154a2e4c5c90b761d9263fc0fd134a2a7463f4d7f81962372075c0eb032135f62f1862e9a5f34bc21e4c7f98fe1f924dbc0e9136d35ee01b834e9af303642304abf8bc22afa687c5df1a1d015607480549aef138c2688d369ad715f42bb88f88083010401f856093df019424989ee8b87170c2a146bf8e2a1afc0814d67850a19c46b581ca86c30d842184bb397660b222fcc4150bf1344e06d8d1294b311bc52c4ba78af22e9a04ac583012929fe22f8a7e875f16441d7466f87ae0f6434545f98c6a17e2332c6650cdd1c2632f870892d30ae44b44b8d869a2e32680c75f1a0130661748c1893c70a944f148dd854a2372551c2a51545352e17e8d6693bf13544ef43af89160eba1e1c65f0785) (ReplayFast.packedGroup 6 0x146c5ad846d0b6617342e8862d128e222c2b98da080bb01a449f8331125221344f58dc1067e23ec46982df00ba16cc30984fd0e3629242e685d10cfd1c6e2d9884d0bb6178c33fc947111607647034613938e1a7a02ec069127e0cc449489eb1b82234c02e89730f9e184a02ec069127e0cfc16f867f0e36141402e8b2f14910176034893f00ba2734426882507fe18bc315860b0132208c03a886d019626444884823842e02aa38dc069127e268c29183ff149119fe0348cab127d184e4e68069127e0a9441286630ae62482198c3310c26254435089530d4e253c33f8131084201a449f88250bb6173452484fd0e361ae4482471b94b6369a198c61312a221344e682a506621a844a986a7129e11e4331857302621084034893f104a18bc4dc862707fe24143018a5b149213f46d343318c262544426847901a627343ec87cf13921e5c4c9886d11820be438d833111151c6e3098951109a01744e682ef1ae2244233fc61312a2213423c80d3139a1c6c33f87d90f9e27243cb899310da0be4460467f909a27343098951128e19fc47d813108f201a449f82a5104a198c350857312b6254c504840517f22a5c53484fd0a0a16ac04c8a4907ce2ad238dc84d139a184c4a889470cfe23ec098847900d224fc152871b0cc61a842b9895b12a62a5c19f869717f11c6e4a3861312a2273442687d913920cc444581d905de2a82198c84d139a034c23c861312a21f3c3cb886d0fb227244c988c10262108438d83308cff11e406982a50fbe29b41ac87cf131a19fc4bb4613909a11e406989cd054a184c47d898505be208c34586470b66251c4bb89f10fbd208e30988fb00d224fc426847901a62734152891311be208c25784db0996191c52489470b3a1f7c30b87ce930b184c47d884d139a29b432389468c27191c3098985109a034c02e8947131227045ea888b03b228b448849c1928e2614034893f109a11e406989cd054a253c4ad86630f9e28544e0868b0b662c840ec888b1ade292462b8de6935b263421186e50cda19944c38171016926264a38613130a01a449f884d08f2034c4e682a51312198c3e78a15135a253c4e0868b0b66175c59081d91115270616f83051382222a4d6c985109a27345ea8a8111160b7c62749898ae6256c2028c268c2701a449f884d08f2034c4e682a51226237c41184af09b6132c524859d0c8e251c34186130c2e1f3c33185731411185e4c68af3086236745e781dd1311184e426898500d224fc26f886d0512230417d84db0996292411e86830c8e12bc23c80d3139a0a944ad86130cc6185c39385b105da08ec4454985909a11e44e682a512e61f3c33189850c8e256a4c2c9cd109a11e415289730f9e198c2b9871d153a01a449f805d0c8e251c3ef88fb05721014453862f0b9e177c52484cb00d224fc2028c230a462e3449a479785e213043dd405d80ba01a449f87970c92352a3cbc797118209fc02e89cd109a01a449f898512a21a9c350894f12a628cc6e283430682229c49a830d1afe0fdc436872b09b20c0c4b98bcb1116375c4a349858c9201723cbc05d0f2e233e32489508f2f1a845a2895280bb24a402e8797129e1f863538dfc8f2f24a402e88cf03d2078c3cb81cf109a034c034893f104a1654323895102621a844a989850b6617342ed8a4909fa12b43f0815d118221b426089ac930b26e46f848cf80ba233c32380930b2a254410d822303da012c5df884d139a01a449f8a33114e35c44e2871d126a26946ed8a5a919f253c35389510c8e017602e809385be0d0a02ec947119e254442689cd00d224fc53688fb130a10142cc862f147e18b42ef85cf1492132c02e834118460c346d4405d8b3220945198cb70c3224240498a190ec607f402e81ea95c709f413f8e05114d26164268479139a0a944ad86630fb2272457148cf909a27344678a6d11f637b442688cf026201a449f86a112a626145198aed1b512b8e42689cd1ae22fd445388c106360d02467c2f105ca233c436433183220cc469d4ae1817e23724e6c2b71099111657084448973019425c49c1937a07642df89cc886710cc21c81428c270c8430949118572229a467cd2311811c6e3af88251c011b4615f80650916050a276c065057e088a25cc48b119d0cc607680b902f603bc01984ed067d01a60348dea849709fc172828c84230c0c4768cff0da1038e476809902ae2b8a034c515104a01a416f80e311f6166410888c1049621b435482ed12a2222c3248bd50bc21e7c6d9862719fe0cc430c424b904a01a416f82111182038c47d833f0d6e32dc476421181c623ec2cc806905c60b94170886d12a2222c07b85e109a6139c3138a490c0637ba071cde900d20b7c4538dff0b062aac3e7898d01c6230417182e505c221b44a8888b0cfa03dc42684af09ca24a40698ac881c737a403482df114e37fc2c18aab0f9e28544c6847b0566244c46f8823058219f4426821110da038c49480d306b203245648ceb1842092c25b84b91aa1038e16f864901c62544177888a842301a416f867d109a37a44538dff0b062aac3e7898d0d5233646fd895080d337a4453827d1bfe244c41282b30d52254435289530422213423e8911060e0bec182886d1182222c06581b50512076464b8b2716121c8c6ac893501f61c6c47d8cbd00d209364828c1080d3)) (q (ReplayFast.packedGroup 6 0x34001800b0e3627a43fd825706621a8c3c786490f8e03bc3238d0905660b84410881908c6378238dc7fb07b6095c1988655011e021c006800300161c6c416868b0c9216cc3e380ef0c8e208415981d9012a202c5278a51092601fc2f889790a422dd468a83210a251c6e1ed800d0006002c350854d8f4e1e3a1edc2f905be095c05f851502da0cc432a8049001a000c00589e9050a0c1c41686a10d4e1e3c41482b313221c743928973134a1b2c3e783db1b1a03bc2de8a1f01e62064474830f01fa23021edc3310566095c05f8049001a1cb46848a4d1032202c2308abb104216dc4124257811e021c001800b04ae0efc1e483db105a33bc03f819103160c040b543db84ae0f241df808f010e0034001800b0d421e3c1ed807f16c90f6e047800b06060cfc0c6832102d5095e1988655011e0034001800b0a9a1c6c4f48285060606340a2819702d6148422e8257105a1a8433586a70f1e20a419f8bf911f60c341a1880b004a0abc2be86630f9a1cd417282c884af1534181818d011e002c38d81970a462274043804700862afc34583db04ae30a410e454d8a9a023c04380030016233c41683070d1634ac44e48cf801a000c005854d13d21fec19886550d420ba4353878f1052233c1e584fd15ae14845fc845d10160acc47d80250afa198c56987cd039e20543df87f291f7181c54648cf8d4e20a4006800300161a843c789e905d20cc404783bd07fe05ac293818b08ba0f9c5db882103b22b4c2b98ba31b9d1536048800d0482021c00182f9032201fc1f388cf04a2153441848cf85f2297238dc2fd0e35230640780390252377409548a78966367209dc0bf0122023c0438043008a036406589ed0fe6123c09d488b85c634ca436c043008a122409d43db87b610423ffc049008610141d647e18092011420a845b10311efe023804313e91c6e0c8818d00f6057c1e546c7808e010c2cc821c8d73033c62045fd857e05022a6c6a11059138611082190a9a07aa19ac4e107950cc63ff8047008a0ae41544265848a097209bc57305e2032c14786a712e620a43e785990cc611fc40540f3934a1f9440c897d0d4220c2034c0130489017605c8196804b0174012888b00d220044a84069804a222c034893f104a1a843538953129e03cc09889290992135452486030ba22d6c4b38a9881e71a844a9882501e6241419a40f381e6009444586a7129e1a844a98069127e0174412840b0d722e1c27e8a490bc601dc5ca80ab026e0d02079c6a7129e1a844a98069127e209449089cb197a0262012c0f312a2009402e88250d421a9c4a9894f057e165457540f38c8e009601282651252036443680bf00d224fc02e8947066212242fe8951060e137c559868b0a4213ec52485cf01e517f61988265131224a2198c94703b2099449489350662254417785c50bfa01a449f88250d421a9c098846312a6253c4e5871b120a301c6cf45fd80ba01a449f82a508ba124c47d8583012a1a8456982af0bfa254a198c1d9004a099449480d910da02fc034893f00ba0a9418384df15661a2c0c681910b660cc424988fb1a4e0252198c069127e20942938521014e12ac0d380991492144c194860e84cb233c01280bf00d224fc02e848f13be1a843538953129e2a3c5248603153624d43258264804b1f844a381d9004a24d4132892908c60cc44a882ef0b8a1a843538953129e1c6c5698d9f114e0abc51943318fc2009449a82651252251c0ec805d00d224fc19887bf149a23ec6488773057e244c36347bf80d224fc3f0894700ba00941c3833113de24d4132892903b212bc26f8d5f144a21b43b982af05da1b1e4e48ae305250cc601289350fc20994494894703b2253c4ad86a312a6110c47d8331095e289415782b30bfb28cc453433180d224fc02e8493129e1a8c4a9882514a22e3c19883290c1e2922132c9470c920174034893f091e07644a88d4b0b8a1a843538953129e1c6c5478c371492180c51488a707e22b4c3638469095e293447d402580d224fc02e848904ca24a4324802484cb099419aca8700b909964c489510fc2251c07983350c360174034893f091210fc123898309e6140c132840b0a4e137c15f84ee84cb0c343f0894703b2017409182a5104a24244768099114e36bc4608265056628b417086710e3a237439a87e905920b1c34a80b3033208b42fe87bf0205260e0ec8069127e017441285211306149426f8909080a21b4453838111f60bb44f7847515a50cd602e8069127e122441289530a02296c4c1890481e70174034893f09120764152894f0b7e1a8c4a9833501e6229c47d82b301292626034893f00ba1a840988d0912a500964a886a10d4e254c4a7802517791f863f0805d057e2094323895115d62efa3f0c7e10b2a253a4c2c9b31a652486282852092270174488c2bf0125237e15f884d85f60d0a38dc05d00d224fc2c189ef11f62cdc1c3467f8d361a7433f8b2b05a919fe00789e505ad0cc61e48c5680bb01744a783310d4e2542198c3311bf5017602e8953066224a43248de48c2709e430c405d80d224fc1988929139a2134152882500ba0c341908905064e23046d7840b114e371449a846d0fca1cac4d289730f9a0a24331886d0ae613646de862c80bb0174034893f066224a44e6884d09ae13542648d4b1492296c30189a3126a) (ReplayFast.packedGroup 6 0x922a6c5890049138651c802483ff07fc01244cf8aca00920fdc1fb0049080e101802487070e0c01244538c120092214c61100491046306802487b718040124201840200921e5c5550fb50e262c78024870f162c01243818b22009219ac58d00490cc62aa8388840f155410342438ad6009209dc569004904de2b6802481e7159c01240918aaa256a047c6070049021e2aa83868093155430c40478aaa166a021c555070100e64b58024801b161c012400b86421a6a001c00d0006002c01c882d0d522074021804700920f2c26a83da8093010c01c882d0d4e20a4354881d001a000c00586a10f1e180c024862b0a36306a024c039105a1a9c41485d1010e1fea023c00b008600e441686a9103a003400184c907b5010e04780490662195402186630fb227240478039105a1aa440e8003001600340798795066209f4178813b051d010e01c882d0d4e20a4005800d0006010c350878f0ae6011c5d18824811f0acc1984049807220b435388290d522074006800300161a843c78091149a202c6848242808f00e441686a710521aa440e85730afa28244054043808616cc01c882d0d4e20a4354881d001a000c00586a10f1e17442f185dd0796208404788fb004a00e441686a9103a000c005800d01e61e54198865505660bc409d89910e4625cc4cb87cf170a198c0e787bf0121010e02480470086003400184e080930cc41598039105a000c005800d01e61e543fd82f30d52207409d899112e61f3c13e86a710521a843c786550092011c02182bf1b1a024409b8663043a023c2db8551004a1ffc2be880a848711a440c4091807220b4354881d001a000c00586a10f1e012422e8b5911d1021e001800b001a03cc3ca8039105a0bcc2d986a710521a843c783310092011c37685cd004a2084022c27d056626f40ec82428073000c005800d01e61e541988049008e021c13e82b3008a20a4351878f0dda009401c85d70ba61fec41082ed133100e601c868b060a17d2022c54d0073003400580030122207426b87c7095e021c0798795066201240238045007220a4351878f0dda00942bd827d056604ec5488819149614044f487e108a60b8c5d84039801a002c0018091103a135c3e384af010e1674079879506621954402880f007203c4159813b066a2a4440c886d1b1a11e433187cf0c2e1b1a19ac0870092011c00680030016191c64f8dce8123021c07985150c921e7a043c00d0006002c21480910f821aac04388288123132c26d83ca810f133c04383ca811f0034001800b0ae61042043c00d0016000c21483350f8e129c26587c10d4a1e3c3f08471011e03cc3a184af0f2a0cc4048808704fa0acc06c8b1105be0b8c3778b2c899f0034005800308520cd43e384af06620f5c1f184db0f822cd431785950b32208440582b306b211c4001800b001a03cc3ca83310caa198c4ff87cf019a29643f981cf0f7d0cd62678334885310a441886a30a9a20a22fac5f50ff51b1e32388208beb000c005800d01e61e541988049008e192432387c710420bb42fa81d915a615cc2b68dce8853000c005800d01e61e5419886550122023c043854d10521aac40e82b30c92191c3e388210afe17d433187d9139234cc16f82e305da2cb43c1832108521bba2fac45d08c625e440c454d8c8e2084001800b001a03cc3ca83310caa2f543fd81eb04fa0acc17689bd12e61f3c36387bf10161f7c6c640f3866219540068003001603cc3e086a90d561a9441688290f1e192418387c708e215342fa8025113a1fcc15986630f9e2854460871b17aa191c34587fb104216cc0ec8b84918302440438049001a01141e485cf1502180c2d8869b19ae0c8422b848b047e30d45c3489d8a9a0034001800b01e61f04354882d0c921f1c23886ab10520cc432a8805101e00e415a86630fb21f3c4e4889d095e1c6c2ce86471042034c30b489d801a002c00186490f8e0cc45ea86470ff6208406981d915e91c6e26984e7079517d6024804718d115360068003001603cc3e086a9105a1a943c786ab105215cc32384119b9e181c2fa40f3801a000c00580f309be136441683db82621f1a12bc5cd0c49065e23c82b5102a31f2079c087001a000c0058257032e15341de871b0f1e13f4290852301e61044246849301dd03ce005854d000600340cb871b0f1e13f456b843f0a4211741ed82570662195407b833f11f62fe4416830d06420d0c012880b13d20abc09a857d050a198c6c68da701e61f3238dc6a30d4220a455f882c8a9b1c6c0cb83db011e0034001800b079635bc03d882d031e1a842a6816a8e37065c1ed8257017e0cc432a800d0006002c677882d0d421a9c3c78829067e17445c3860306420d0c2028a9b12e227a4157880b103211a433187d91392264a0cbc3db011e021c001800b0e36065c0b5889d031e0efc03f4197832e20b43538829001a000c00586a10f1e1fec38d89e905d219ac1ed8087077a13f447d807f0a422fe4012818f08ba202c0a2857d17360cc4142865505921ce44ed82b30cc522760cb882d0d4e20a4006800300161a843c7871b07b6023c1e5816b07fe30040c783e7113a1a5c315489d87b60cfa0cbc3db0d1616cc38d87fb06621954043800d0006002c44e88290bbe176403f8821031e19240cb87c717f20acc0ec8095101522761ed868b0b66))) (q (q (ReplayFast.packedGroup 6 0x260e15c8cbe92f30e242e7895387b6189a49ac22b11c91fee097812b03662bda09fc13f00862bf23dfc27f05c60a322a6c28912ea1f7a132c5831b3d025e3ec89c90f9e025c57941138ff60adc492847901a60a944a1854d04ca228c69282b910d232fc45e82890e4a25cc36587cf118215cc2d485770afa24f447b85d91b7e32346d987c1112e2de408945a9840200e4154804b17c1099630d82b708f2034c09182a5052e09f43df89450b5223042b982650bb2173c2ef85e11b5624f444387df0aee076447b8af50e3a269454e87e912a624d445e816312fa25e449883f70d221f224bcc38312f218024bec11b03520cfa4bcca73026e259e61e82da926b0a94338831305c224d24a9c2a505be0bec45e8671062624d60e58a65078607b407a89310ade17dc412860084cb254c15b82a501a611e42d488c10ae6189c2fb862f0f7e25143ef857711ee0f6c2298db307fa2a9c132888703b22bd438e8725134a1fa44ca893505be0bec45e8671062629941e1869501ea24c42798600926b1a2c25784a7095230ac30b8931117a2f243004265860a2f5426984a90c2e258c587800703ca099230bc74d05ad16a640d88d712161f343ec87cf139226345168991039e0b7c323893d03b2221c5ea85e1095e097430b843115f6089429583590a8223dc53d85a88f7f09f415b847901a60a943df8a2d0c8e24f40ec888717aa17842578cbd1212230451287cf1262263412684311b660d6447b49098ae615dc2b647bf92e625ac3e78931118215cc65e824d0f7e15dc2be893d11ee17646d947bf8c36023c2b6817d153e36aa2a6c7fb056e249415289431282259c451827d186224d4186832b10220ca419087bf1ae20f0c38e8973126226943e7829b118207b42c2857b0afe23dc2a6893c8f7f22f404d827d056e11e406982a51036235c48582df05c20b8c323888710d224f42bf88c10f9a1f643e789a5139235cc5168d3d06b2073c6c588f712120e0403187be926b0adc06982a5126a25c44c8493592e61f3c49a88c092e30b7c19f496b8e3a269454e8b3892cf250459f8c308ff7250c3fd8848926b15fc4a947fb8ff60afc49280eb11be21a445e80d9012609fc49a88a3056634cc38e89a519aa256e1a0895185660afc152830d11ba0a6c07a81ed1022017c0a08221043211742b981cf154524d615f87fb12820d041938c308ff70afc492895112b6228c4b38341128e0c1446f88bd04fe03ac43480d9112e017c3fd881911ee25ac2ca893d0a520d6449a496b912e017c15f822304420a845b880330c8e284a4b3c2bf0ae6259c47b857d0c1a25a63a1805f112d259e15f859b1032257644b834092b70afc0758869012625444a28925054a0acc13e8d330e3a269433e82fb117a0c4c0e5895b03da2e8403285990441256e38e8973134a1f3c14d866303da15cc110806511ee160c4a94951924a03ac43480d9057e0a9459d88a3056609f44a88cbd150e09341a1830d00be0b7c46e8d3301ea1c744b98141134a1f3c22e829b1752198a4a8c925126225744a889538c8e24f24a8c9510b0615dc29d88f692a30364152866315221f6425789c917aa221c4a7c2ed1899251e15d8342927f0af43a1493585be0c146988a2292530b8c14949219552223248ec9c91bad245654e89a7199d17be12385ee92271fdc07a8b7084232dbc4aa40bb918602ec3d3400380060842071c00301c50936001824c9213000c635480f8006203a1b4c00306d124160018b8e91f7000c6bd48ed800632ca0fec00303f9043e001810e8b37000c2cd453b800614ea102c00304090d3e001834e878b000c1e248e98006289a1e3c003078d225e00189089023000c482474d800623b21e5c0030795026600180988177230c19080bb11520b7c17d82f912aa21bc13e881112560acc196874d126d204646182fb05ee192c2f7474d94961d32196c0d90982118c589411d88d22ae205dc811023a02ec660411d85f6255417b80bb112e30f4671832d05761a746c986a90356003c4a08a4b023902ee17c80bb13ca1a7205dc0bb0572295a408c7c31022345461e82b919c52396173899e919f000c2808a5b167a2412460c4790cc50bf61708e028053000c17e83d707c601e40ab888104c608cc0148098829b215c0a688a8913b120c228486d81963122421c59908123212418c0cb105b0bc44c84829922a115a412c4f30d291ec63d884790c921f1a410c4c101b20bc430982930e4a25fc4ca87e3103b2bec34046138c7a190c53345558aaa184a40cc555196d203e2aa8aea804b2b1c012480b993a009210fc21f0049201669680248fff2474012439f8aaa0e7a3fdcca500491fce54980248fc3330c01247db99d200923dfcd4300491e7e52980248f3b28f4012479593b200923a1cae500491c6e47280248ddf332c01246ed96a20092363cb93004918de64780248c332a240124611908600921d7c3af004918364b480248c1318dc01245718ae2009222cc4590049181e68180248c03297c01241a1834200922b7c56f004917d667080248ba72c1401245b7995200922cdc79d0049164654180248b1f2eec012458d97fe00922c5cc3b0049162651d80248a7714ec01245878b6e0092102c205004915b65d180248ad729d40124569964a00922b3cb4100490e761ce80248a7314e40124565962a) (ReplayFast.packedGroup 6 0x201637f88410aa223bc55d87c08aa316542498065187228242a884ec8f83192c48146ff8dfe1cbc089871d153a0a9433d88ef0b2a28242ec891b0c96240c23c88170d422cdc48f46ff8dfe1d9e089872f8d521c36323891a8dff0a9433d88ef0c96240c0698a0b0c8e21fc48d82ef0d42264448f86ef967e226a33dc47f1571153623483c08a1b0fac1f7855c8a171f6c45644f185ee0d0a0a7c2f704b5049e02f895c8227044c4e3814f1676049a13dc9690071049e09382b31145053e42482b7024f044c27881130a1a09ec45e814f0e1a24f428581cf03c207943e082a5049625cc3e78127057e0d0c37f82550cc611742a68ba112c2249408580e1008619ea2a6cb3b0b3227342b68d07040d049e089827b117a142c0e7824b0e46265c386893d0a1a049c43488490a9a23dc3978db31ac61bba285c70d127a143413d88bd024e21a43b3850b057e212415282890a9a1c7447b89a70b32018c20486ef0c5a08742bb852917f5142e3b380890116142c386893d04f622f40938869029e23b447b880510921536152854c900b0d0c02f82590446188c05547678a1a1c3449e827b117a049c4348811150e1cbe40885890aee1944424828912e61f3c33188e10c0332f4126450b8c02142c2cc88f70e1a24f41c485290ca2053c286890904f622f409388690a9a212415f8b3b150e017c451830d043207b419887eb04be1cbc053876716ee18aa300c50b0b3223dc1c486510e1a24f4286827b117a049c43488110a9a2012285c70d127a143413d88bd024e21a40a7856d1a0e189c31786510c061804408850b150e2a9c42483fd0a9a23da40dc9c905111c36286827b029e079c2ee85950b420a2c683862707aa180c553850b0c03029c054825f155e087213dc14f02261f0c4e34127824e22f408986b7138d049e0a78303024e0cfa130c735134a0a1414d82c703da089413d4127829e1c344f8884906062d544518285061a044c09381cf04961c744d287e512620a9414e80f50e46265c0f3893d05ca356435388f71282206c13085b30bc617445c286a1154e180428389449037053c4f981128e1b044c093814f060627d2093c30d029e0c0c5aa88a3050a044c33589f11092091c46b881b044a195417282c70e7225fc4e989db13ee264c125829b053a0fdc06781ed037a049c49880010cc61a9c350870d128225144a181de93eb096c4f9c0731022271a4f8c775029d27be13b820693db166465a49eb955e097a4ecc6b70cfd25ae228869f0086023a485c1fb043d221e6b2881d90220d0237fc5770b0615fc47b89410dde2044543467b82261a9c4a08389011e162431688110152050a286c9c70225130e02f822289730e04032860c88030aec25c416f8aee166a0a7c14f1146044c3508b3f1289053e443814f02de130c286830d08021bfa136c26d0bfd10062ca811305de100433d8805950e212233dc2b304fa2f344b987cf157623dc33d8aa70bb62ac2200c11304fa0acc350894505de10044988a87109225ac5e6467b82261a8459789448a1b053c186816f022616244e344c3910e053c0b7830d022619dc49e89df07121a844a2808f0d8e130a24fc0d909822c420b7c4f10225053e1598113110e127c0a781cf03ae1a9c4a08113054a09f43f5880513be24f40f6890b11ae165410d82bf109234346c589310136271c408850d0499053e0898887054a09f424f829d0fd620144ef893d03da0fc44b987cf0d4e25042ca89d90cc61a842be894511ee27344248d0d1262053c2d986271b66182c126414f82260a9444383f112e61f3c13e849f053a1fac0f6880512fe1f8c4ef893d13b21a844a286a712821654331857d11ee27344248d0d12621c944ca82ef0c962494069881d02de053c286c60b153e27aa0a7c2a5110e044c1f889730f9e09f424f829d0fd607b4402897f0fc6277c49e89d905de1c944ca80f50d4e25042ca86a1128a198c2be88f7139a212468689310c962494069881d02de19ec41088690e3a1cd435b88bd029e0b2404c81450a1a06ba4f5c60f0c1605f455349e5997a02624efc2ef0b8a01124ecc1130d4e25042ca845d01ea27644b0804308ad27664e68b890dfd273615f8b18900b044c35381ed0226250440289c78d4225123ffc00d0ffd127e24f88bd04fa044c44382ef0e5625cc4c581cf137a24f414789c7128216544e688490c96034c49249cd857e088c02f874d0681271e3538112893f044c44382ef04fa1cac4b9828f131607440eb89bd127a1ed439b890b11ae206c33582c70592092411680b10d021b0424f8765097a1bfe325892482df044c3508945064222f433586a712822044159827d052e221c177830d095e053c39589730e6e0dbc4de828f0592073c49e80bf02de05142ca8869031a062c19c86bd814a088a0a7c09b117a044c35389410d42251433b82b304fa0a5c1528887053a1fac0f686ff029e03ec0cc8d291832073c02f89f4829f044c45e866b05de242c46b881b0d7a053c4e3849f16b91bfe0f681f31009130e2b6817d0be5053e08988bd0cd60bbc48588d710361b7c35e86ff138e1c7439a82c7059208b405984c3029d271e177836f051e0074057883c938313043b649b98706042a4d1c9f30cc5267e047869893130e2412149438aee160c047856f11ed044e4a186490225142e408850b0131)) (q (ReplayFast.packedGroup 6 0x1ad604186b48dbf020c36f46db81061b6a364c0830d91241e0418ada920b020c56a490381062bda371c0830dc523de04189a091df034c51788c091db11d433148e18a06148246bc3ff0a3522f6146829504fe22f23edc7db04022b7c1c248cf8d462232466c85701b2227a45ec8b901b2216245ac865179a20ca451c6a3109d05ee0bd802d07ce03bc0b18d85002121fe039874c901f137c244845087db101c08943e989be1472184c383090e0ea2041c3ed07d2246c1848083101e23bc48b84050a7221fa2c6c405084e13ec1c1858d06d20ea244dc3ff09aa1472443c40b102121fe350891e901f0fa4407486989be306a430c4db0d152106202862e902f07ec1f5481589be1a62406c4530c592016249851a90030b9c49a43f38cbe0fca32ec65d1b151fb61898d66810b0ac404247878cd61e1a3e0c46b10291d9e1588c9681930c24064475985622c9a2a6c65b0a99127e178849e865b0bc419647578b7e3782397c2a5189509ee15f827a8e370c844ec43c18cb60f0208ec65b023915e62bc89d68b0316fc2c0470d8562366a37fc59913991bbe15f8d648c6f122c4dc460d85623432293c2b11ae114961608b288a4716545ce4515892226da24ac5150929126628a849889d7145427544e98a2a13a2207c515081d104e28a8412881b145420645118a2a1442287c5150a1d044e29281128a43148c089451f8a42044a28ec51f0225146e293811289f713ec08944cd899a044a265c4cb0225132626481128903120408944898912044a243c4870225124e24981128a1b1474089440b8816044a203c4070225101620281128a0b146c08945038a06044a280c505022513fe27f811289fb13f408944df8a02044a1ffc3ff0225135626a811289bb137408944db89b6044a1fdc3fb0225136626c811289af137c089448f891e044a246c4d70225109e246811287df0f8c62343e98c8e0fa408983ed81060c2447786ab122e14ec352891e87d30fa418488ef07da109c42082b707de226c286827d090e12344838903185a0c3418988b50aa30bec19f43ef861223bc041859b07dd14361f48083061223bc1c086a3122e10146c78526884f020c18488ef0702124c032860d057e200444d89e70286237c43f82b301ea02fc45a82e118fd0fae1c1813687d3192448183e908c60fac48343e987d2243a1f5c30911de247c041871a87d30c2447786491206247c04183ed054a14ec2db89170afe0fa442082b711821f3454e871b1b290fa63248903123e0fb41f582bf0926019446789050286241c25780bf18b10c261f583e90a1a16142a8890308ea0c2442086371236200443f84270dde243c2c083590ead1bbe31b870c884f16fc21346378d4e1432184c551120611d428685850612044c1f682a5056e034c46087cd0fb22a744e48d950c6e246c4028993123e292c45a46378aa2240c23a83e907d614342c282b7054a23043eb875b07260d6421345518a1a1924407450d8612044c1c58083122e0e24286891f0c6e0e142b2450d8aa211d428689028aa3245c15285510dde20143eb875b07d60fa4323890f0b060e4c1ac88688ddf198c3508583084e246a2a8c083055e0adc159884104f6226a184c6a5123e1bbc48183090c96243a184c3090b06247c2a887d91392020c04783890d52246c2c48a29064215b444d88b50bc20acc6eb887e8aa311ec15285508ddf11ec1f583e9054a1cbc487858306b20e4c3ad87d70aa3198c55582b70dfd1436324880484a31d6433140838106044c286825086131aac48b42518d52246a041c2510a52243c3e082510a52243c377891f0ece245c04188170fda1904184855110810c261f682a5179a11e438e8b37153a3652041c2510a52243c377891f0ece245c40b87ed0a6218fc32088cd010620341f683eb07d20a9402188ef0afa15344838a1f12062aec23a87d90fae2a8c4e4875b051e2f346ba8397003a0c222a6c54d169a047240bc81710fe221c43082f10e19221e55f891b05ca1adc45a476784a214a43b3481785de1c323b3c767121d203e353891a8fdb1bbc48f82b705661bfe4208b3b11351bbe402850d84a214a4213c647121d0fbe351891684a30a9437f890f0aee14343d587ed07da0fbc12882af056e0acc420889b1676247c40288df116a19c41a0830d0d29094615286ff121e15dc28689a70f9a198c37788050d4a044c128887f0c92240c23c88011081094637f890f0aee0a9428689a70f9a198c3d48a150f5e27240ec8dd7170a22d42d9825110c21924176842712051bbe37f890f0aee0a9428689a70f9a198c22e880f122e1ea450a87af1392247c40b89031146246c35481130dde21fc2e281d90a891bbe45e8861110e1bba45ec4d912da272c408488785e2264405f80cb10820afc44348a3854a1bfc48785770a1a269c3e6880f122e198c48f881710d31924481484985da26f240bc4711576118c08988ef166e241a407c2a50dfe243c2bb850d134e1f343d48a151976203c43f88410d4e200448d480f8af60a9415b88c10d4e240c324891a8dff1bfc48b87678d4e1c3237fc6ff056e0acc420889b1676203c48f46ff854a1bfc3e689a70a1a15f44778767101f191c402c6a112351d9e37f87cd153a0a9448f87670aa22104325890308f22cdc40b46ff8b2a1bfc420880502261a9448f82bf101d) (q (ReplayFast.packedGroup 6 0x10fc35282df086e192435088c4886f136419f8a2f0e9a102c290851b0a2610dc4a1471789262d9a312c4050c491b7615f838903fe086a361c18d005a063a272c8df117d1346313806507cf071c4f7431780ca12440a143018252200409542d983b21714703424f85720804671414f853209a406589910e4a1b2c6f9812b0eb2027c18b41078d422dbc127814f0d520e1c33b82bf126a09ec1a08343020e0b64185874d0816017c055862f07ce020216cc5230516192c0dfc3ff06e9041e456827d057e0d04186834305a60a941c3853502da348c18188c71732224433581070436073c0f1828d1832292c38e89a50e6a1fac3fb82c701ea06641148d69038608b409e87110e2e1b7424786fb12f6353449741078cd609f415288eb105e07b40fd81ff0fd61e3c04c872b015a041c4b98737091e122412582c7125e24ec0eb81bf045a105436086dd0dc9093e15b82b310a609ec456414f8d420b4c1c3814f049e331458142d38cee0b9417888b7118e009c439424f8d420e1c325892f029e334c662834103da0804429830d11b222b20a7c6a10c9624bc35482b9029e22b2119c45303fe1e520a7c2b3026219dc5b782bf10a6149c38e89a503d20e1c0a781ed043a012c01589c50aa624ec599879509f6062630f8520829f0afc42981e9070e09f415287eb053e0c3407a80fd067e24ec0a78795043a114c01580570aa6026430f88e0829f0e1c0ff820f029e026420580ab04ae18bc29083e702b713ec67a414f870e140c0d7852107fe053c0ac845b099e055c0b0830a82af1774376414f9666254c67a413599a607b457687ea80f7029c05283ac80531d3419f40278ebe009c1df83c9047634dc3c7807903ca053a013c2f7005204d40138cf502be34ec0398616804f1d7c03d818f02b6055c3c780331102009c131823307b202ac04c41359a0200a617b8029026a0f8c67a84a7049e1f2c43f8188849f00a40c184d0826b0bdc12786c30e9a04d2127c2d300520bdc16c824f09a100a60af8cf50ebe056c014878e826b1d7c1318079187e1e3a012c2a5160d000e00182a5004a07243248307125e1a2c23a84af09ae191c4a685830cc61f3c4c680eb172e2b22012c0030b6617642f0894d112207641528649125e072404a4003826a19244978647129a0724152800311220764692897901d622b42bb8a4110a5000e48081350b9e0c1c323894d004a15dc18084e5125e0a944d684090006231c13f859901d6189c42985af14aa23ba4d6ca7d02690c0609a82db860e2a02120c405100904d653380f711220c1c1238135118e299c323894d03b229a415286490d1624bc2d985df19ea07246eb80950e3a240454e8405100a214c69289ad115a2e3461241c985663494456413594d2299c18086490d16177c67a815f02c6250c68b8c5b05b606b461e82710132090420580070392146c077813502660862534ca6701ee22445348a730602354c67a4a7394ce224453483010c921a2c46f894302f62dd2534ca67054a191c4a681d9118e09fc1708649060e3494497868b115a03ac2d9885308fa0adc6ac8c430a4e2a8c022890112761c742b98383026e26940f68b1d067d299e2698ac094bf19244ac4a5d81960bc415284c108f2296e39388c094b3109c44e851a94af034c51644e38ad20262169c75f0e9a01cc17b84d105a6056c0af878f110233d2268cd3b09a233d427184e714ad13465ba84d114af2564098892e94a70df462880dc94a3166420283b283a7171c2dc81d2949f11d42c183590a8633ac2a58c1f0c7e14b400e80c708561b0425a84bf0ec9035e4c68a15085610c420b841901ae10940e9c1d3123529364c68a15185d00865b78958803f008400f82949497039406f878e949311d45a3491d83da04ea3cec91d0fb1182630481090f3928f60ec8ad2947715f408e837d18b928e6351892a9417121c50544c389860262517c31f067d289e2b6808f02fa18b42f9840b10221b1a50fc4cb09b61f7250cc5030225282e20284df0225282624984050a3627d608984a7169523de04d865c8fdb1a8449640ff81fe111a0dcc1b911ed1e0649586a3125d128614286710fda0b2438a84a10f0213d24f9c1490296246a4f8c38501e5279e26f845093b3137c29043e988ba35141f449d7890e14724e9c5df1a710fc60ec83f0847b166431340e385f62a04275823d01c50ec620283b0939b102c08949cb85f20cfa4e3c40b12b926e6205862a936f0b8445c49af8cd626ba4d6c4cd0a4126862f185d10fb9261e2cc884092d3137c34e496180c608724a2c46d1245250e0af818c926b124c49a406182220aec0a08061112e2b0a4a0c0990c0a189a49ac64b126a24ba49ec405066a121c1c183090a360ec45b48c98926b1014098851a913b13542648cf48b1b0e0c44e83350b19095e1ed8256926308e42eb825c924b175c6b64517854a09fc147871d134a16f428b87e50e1a27141878801813e06da041c08310011fee04187fa923f020c4d645c38106170a042c0830109239604188e48f0f020c3c345c98106172248dc083130d1976041865c8ccb020c33245f9810617e22dac0830b691df6041877c922f020c65845a38106168a18bc083062d243e0418c048623020c18841b7810606da484c08318111ac604186b08d77020c35d470581061c123b2c0830ec9) (ReplayFast.packedGroup 6 0x12441d584070301072615e8140821b0af45be84910b3203a447d83a1021a29a41938762821b0af4219851a806f0af406d80e900a210042cc8597006e24ac35585710926072408683a100620de45a783bd07ba0ccc289851c8393036c02884010b32021c24983ab080e0ccc3c04037810e00dc01981c912561aac38b41c98922145415386ef07560f5c209405181d2083406d82bd00a2072411781e9005e011c59d892f0d4a0d0444b89c7169d08be074820d01b60af43e381e103c62ab40238b3b125e1a943508341125a225c692840b10022d3a0e4c2bd02122b7c1518c0f125e1a9409f8a3880a308bc1508051078a072418ccb3b0f1d072606d804315fa12e423485730ca203a40e78297037607840f180470c362cec41788eb112225344a382df0a5e231c13f831907822a8c3cd88731b3207244ac452f81d2083415e8ce28783036c294846906fa194407481cf052e09fc18c871d0f360a4c5158b8519ee02fc06283570b7208a448d80f507810c6613f852906fa1cd44d387a10aba09ac0fa87130e821ee42ff8673045a0b1c166819b063112e659d893a878b014434682a101b6010c57e82bd0d4a123c1538ca701ce12e41e2851309de1a8c00a44ef8682273444b44b981d2036c15e81e103c6011c1a088970816106e277851a80a308bc07482bd006608a415380db008611ec07a80e903d2011c59d8afd0d4a24ec06d8b3b01d207a44a6852906fa079444888eb0c3600bc00b85730ca20af4091894706820b7c18688970636026c40388c707f209fc1e0841b00a219cc11685b9058e33c44cb873a80a30df448387050dae1edc02883970eaa245462f826b0bfd106e1ab85c718f50f0633a841b0c890a9e2478142845f08bc47942a182120384114422f96762404350864911fd08a615e8138841709fc49441b985420d020c0c89704f504fe44b80e9057a04fc09c803316aa271c5a782530302200209fc0e9057a082c02f8897054503a60dc813f01d208a43518936845306e425c82bd024e05043528488837304fc07484b9057a049c0a08b3b1276255c3558488827f03a425c82bd024e04e405f814116aa0b7c59d80db068227b4111831b0ae616540dc893b1202231c4a6813f091209fc294892f0d520d644ac8a2317d22f020dcc6a5057a2cec5aa8a6703f212e40938141027203a41a088970912271c3d68b4f005a1ebc3508081060a24e2074c4b9057a049c09c80bf14ce07b459d80db01d215c411186f70e5a06e4480895718ee2c020dcc2290dee0af425c80e90ae20a9c18d822f118606e447e422f84521cb409382bd16aa036c59d8a67097204e40748571054e225c21f80bf03da271c5a7802d045e1ebc63b8081060a0d3635088fe845f23c4114c6f716aa0af453384b9024e04e407482a7112e07e4606818101be2d3c4e380148373299c0f6872d01b612e415e8127027202fc63b86f7044606e45d5886a837319c406d8a6703da0af425c8127028211745aa813901d20a9c11185730e5a10541e087030e7202fc63b86f7112e026c18682df02461cf4320834d0a6214bc4788a6b0592052c0a381b904521a84446830512a906e641386db0d92305438c8707097e06e411743c186fa196c3bc87ab07821a3c2b148f1824e0af459d84b9027203a41538223112e10fc4e385950d422d3c4a5802d17d2200604087af87ca200239ec4150cb637243d4827f0dc91cb637b8127057a2d5406d8b3b14ce12e409c814101d215c424782a7044615cc44b809b06360c340fc81ed05be23cc497892b11a2204c39688b90b2a2194493827f0d4214a43d0892d0f5e1ea45f4873d142a220c67b88e58456239237bc2bd097203a42b8812701b62cec111861b008e191c0104127857a049a2b8c06509260502074c0db16760af40748341112e206453444b994ce10361508a8681d310fc59d82bd14ce0d040fc88970542017c5b8814101d21252154c30711e109ee15e834081d303a407086a50f1d0816253850e81b7080453380db00be081206dc205013618240e78201057a24fc556830d064e0aa40f080db0c9209ec12782bd16aa0c2c073814314d2123a06dc27b049e12e4326840d11fa230c4a489371256223413f82e101d629f443780db1486324a206c0eb14f50aa610082bd155a24fc19382a902120c34102808b013618240e7827b049e12e453a8017006600bc0f28807028615c430a83bf0792103437b848f0a1a062c53e8a7b94f61a8c4398901127624bc448844381b2110a53ec82711c623f44618949126e255c495888d10de09fc6498d55010515c6100857080431a8c0104a7b8d46253253ac3c70c2a15c2539c1cf017e0a4a534c6ab0d4a255a533c2bd024e086252ac2b311b9290621e83d50c960dda4f7c3fb0a35279e24089e6935b19bc20385f1013216ac2808698926b101c04c48e189b6132c5fe48d9880e146a2acc1ed0ae617dc2ac813a88b30fac22c88b783da03d4012487f890e13823e5c64b0121172e290851f080a125a21bc6a5086e0c4c324864b0d42136444082df06860abc1428655129623fc2e584690b0621fc3318bf70f95220621384050a3521fe26c848f01ce147c255818c8b970b7c66483431a0a0abc1428655057e261c3e588ff07ee172c3ef4801877a0ffc29081ad0a251f2e17288508ebf1a8442844378d1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeaa1e5ca410a350e56324888f0d521fe416588750caa0f2c442888f0c96222413e838d0b060acc33183dd0fb2272414686a1112207544c8801d017e1f5c3ad838b070a048c43c848f087a0d4c067880b10aa0df40628c4507290f7644782cb10ea0bc40fb8855086e22421e5c649111e0f742428649111e1aa435083cb1122102c408896887971aa4350841b0a390e361c687290546220c234888508f611741c584df08a2010c26f88150822147c26a82c589922f1a151c475032d07de33b82f1079621520e0c08f07121a7c2b284df070906860ea864b111102be00e89a502da0b2c43a82b3032e220c43c87f903420f0443e804303820c343f587f7037a03d405782a301ba1f0444241c1803a269c0fb81bd038225a416241f7953a0b2c43a865510f21fe44b488850f82294a0d0c1a1061a16220d0c2cb10ea0acc33b87eb03da1ffc1c48a26819f0b2c43a82b3032e220c32a86a9078221f406787cd0cc6160c2be88890b12221c0d040cf8d6e21dc335819711061aa41e0887d017e0b2c43a82b304fa269439a89a7082607dc067858903e214c4021802501ea0a8c162cdc9110907de26c82cb10ea0acc186881106721fdc20580f513b20b1444280fd1069033e4d2819711061aa41e0887d017e0b2c43a88790ff2124441a80cf01821acc38881f7110a137c240896a83ef2694159827d01fa1f943e0802504d207da209c4d9031a05145cd82c8879733242094197832e034c41a80bf0d4222441e587cd134a12461658875056610ce543830d122620421e5c2cb10ea0acc3508891032e034c41a86770caa1aa433186a70ae6223454388110796102c0d08a268837137c44841978d520f7439482cb10ea0acc20d888508420b2c43a8655086620d40cb8663144a1f342578a9d08af2e342e54197906a108433b8573032e10144c385390c5a16ac2bb88890bb62f1c27e81310b95065e44282cb10ea21f41c2819708ad10ce20d8677059621d432a82bf06820d0c40882df081604fc249887d070a10cc3318abb0ae6115e2c38a26883721a433b82cb10ea282c20d8457055e0ad41a0883510221224205813e88af21f416588750caa10cc3318abb0ae6023c54f817d178d10ce16588750fb227244c8441b85be1c6c664887688271adc43b440d85960acc43a4401871215b2165c2b905950f7e25e8bf087bb1a9c44643a18d4a2242199c64711110b2e16583a108ba11e419942cb96620c34193831b112e224443b834305be19c432783a1059609fc14186a30d4a0c1c446885508160364147871d12e61fa43e786630ae618bc31686890bee209429043d78c920a0a1e2c3890c5907e6100838103f10e86441838d07421ca21e0c4d911010e8644183a1075722341d3c6a707190e8644183a10c92223c19382cb054a192c2c48a29111217dc3018529178e1aa42c4896909aa22044428a3b10f90e8644183270d3a13f418cc64906310e36324888e86cb1acc2ae85610e2209ac0fa42838d42223a00fc28d193631d41408283003e0d921bcc4050a390cee1c088168667118c23a8835110a018443e42cb856e0b2a18cc6a9111d0b2e00a8834858b123c09e4255884e0952035c06d00d60af614288e48557206444b42a988122ad2151c48108ad0a8617081d9144509ee316862f0b56155212ac599080a261c31683a91ba216ac1b44253834612b2114c2b9041b08041c0874303f30ae4591889683932d5412a862e837329fc06c8a42821b1664086418189fa132c290413f80be02ac0a1841b0306146a093c70509ed0436032849307610426162863d059503a61df83df00ee27aa06dc6ab092501463248938808f37243d085310d5d00de02c8cd0802b049c15e8051155a03a400a81c90212011c01b80db0066060206dc015057a050a01bc051057a088401b8599021a011a01bc2bd01d2036c01b8047002a0724084814303c610840e78b730d5203ac4a588ff0f4624e2023c01500a20af4150822101d2036c09f81e30372011c59d84ef0682144c25388970816146a0dcc2bd01d200540a181c9021200dc2108b73057a050c13d8b55112e061446c413f81d2005415e81430066072408480db010e00dc0e788fb0f3204fc3c887a30e8a0eac203895c827f00dc23180e90066042407a8051057a088421080db0ca2079c2cb8b730f061d1419d837d13d22d0c13f82e10efe2724539401580a20af409f838d002904fe02882bd006e1084074800703c2078c09f86ff167612541a089c7112e2d3c3d7808101d6193209fc0e903c6014415e822101b6011c249810d86820c9c534401580a20af411080370842036c074801512ba07a408683a7092a102c023401580a20af411080e9027e2cec3d9878f17d21a8c0f58595002904fe350831880a30af40dc8050821b00bc403405196aa03a4114827b06360c9c44b8033057a08340fc80511426043452586a105510436323830a80a303a415e8be904a62d3c02886a9138e2dba028c9590d4a1a8c4e38954806f0af401b82a3021a01443e381090282303c13d892f0d4624ac3528489027d014601b80e9057a0142086c2a301d20af408680518066014411442a3857a071a150c32505550436086848f054206063528318821b0af40e48051881a088201bc0510b3200dc0868181167629a2117c6a31291060606d8401010e) (ReplayFast.packedGroup 6 0x223c39480af111e0d2c43b801d06420bc44e58854815f054444282cb10ea0acc3248883015e1a940cb8255015e233c0cb8151110a02bc352864911061014161880510690b0e16588750caa0acc23186630f9a269400e82df173618320cbc151110a0b2c43a80af0d4a191c444864911060acc13e801d05be15fc4468987067e0d0c5e9830d057e132c41a8dad0b9502be44884b9015e054444286491106118c16588750566195433187cd032e095625784d7152221520cbca9d134a065c05788910c92220c1658875056609f40a88885167220d4249851b019e0fec194860f178d065e0578891003a0b7c26584fd0c8e1a2c6e984050a41064e34c869b0656143a057c64911060b2c43a82b302a222144488647111202bc5c088550caa118c33187cd134a09f454e8b3909dd05461998487003a0b7c0a8885505c621dc3528891064219fa0a8c16d066611742418883032e223c2458835090e191c444825502a202bc1d0415181a60b2c43a827d032e0ad400e865510f21fe446088ef0f9a1f3c0ee81d5134a1cd44c68d4917c605440618afb096e1cfc17a85bd0dfa1a94448827d0d3a0c3440887eb053a0b3c04d82671205054616588750caa0ad446087cf142a26343ec86cf04fa23bc0ea81dd0f9a034c0cb888f003a0b7c43c87f9095e1a2c2d9876f0a7a108c4bd81510cda19cc44889bb10ed054648d8765016a1c041618d870326054212ac45d032e223c2258395077a095466e4395832e223c3238889059621d413e82b50caa21e43fc8395095e134c5e3859d076215cc2bb857f0fe622321d8cd3f01a6230447787cf03aa26346ce80c31a92246a1d5ca2f0f4e14421cac197111e007416f868b072a141c1d04395832e0954447434b85ca0072199c333111e1ca41ca88830666223c24883a68667024c41a82cb10ea195415a839511060eac42a8333076215dc46087cf131a033423c801d05be0f7434584af08620d2c2a0809687bb16cc1a5c39511060eac42a8093106a0ccc1d885290aee0b2c43a8655056a23043e78a150a8a073c2a1836306be26343e680cd08f2007443c87f904fa07541a58bdd085a0e9c25a891f11210d2e16588750caa0ad446087d90d9e1f344d380cd08f20e2c43c87f9069617e40f681f3111a1fec2cc8d4e87630e541d5885501260ccc29a801d05be0b2c1c1838105c621dc270882913aa001430b806314210eae1d584d309de048c1d88db508aa224435284fa8763007416f82cb13aa25f405b818c87570b2c43a8395056609f4323888911061954049883501a611e41ee83ab01ea0a7439889a50d961f3409588c1009615cc05785770afe22441c1888d0d4a0ec21eec30d12e200721d5c093106a007416f83dd074e135c44883ab0d150f7616588750c8e22241ca8883056609f400e82df0caa21e43528891015e375447787cd03ba2694270865d01360f5e408833e81270afc049801c87571a8c5e9439587560a0e42a801d0c920bc4447401d872a0a0c165887505660074441846108c611d4442887d07ba0f5c4c843dd8e3a269400e888308c211c423c883508ea21f41ca82cb10ea0acc15f88df07ba15c2230c395059621d4159801d11061954199853508c2223428a887d09ee1c744b98a9d0f9e198c2bb86a5127a261c202888517a6132c28d8521092613cc3e4883489ef0b2c43a82b3003a13dc4414515859621d419982b3003a220c32a85150b06261442a449592ea34ca230c6a3072b0b2c43a82b3003a220c32a8891072a22142318197111e118443e849510aa34cc4b987cf0cc612e60578332892b00744418395110a118c0cb888f059621d418380eb106a2e6c1e14461803a220c1ca888508c6065c44784610a2a2152230c01d1106118c0cb888f059621d415980d908c20cca1cac891059621d4159801d110619541ca888f092a21f423a84b909be145442a8d3312e61f3c55d8663133e16144464515859621d4159801d1106191c075888914da20d225cc6ab059621d4159801d1106223425c87d9139213de699852710aa13be075883489730acc5558abb0ae6160c5f9856c892b0e5444782cb10ea0acc00e88830caa0e9c23883d713221aac4b9888d0f9e14ec65e8663049a15dc5f98db287af007444180bf01a61b4441a43a7890e137c4b483ed10210e5600e88830262065c248845d071b137c28f4319880a146c08984fb16950b163558bf284ab1aac5e941df8926050a0d0c4ab034e143a00ec6490039033e28f851b0a0224d200ec3d711220074325888f0d521a9c44680cf066a289a067c01d111e1aa4353888d07ae2244162864b010e0952057c5770afe14ec446401d87ae224400e83a7111a023c324888f0d521624408840b07890076324888f0d4e0b2c43a82b30caa21f41c6857d0cc61f644e489910c92223c1eb8891111a00741ca80cf144220d200ec3d711222234165887504fa0acc43e838d0afa2a8c32a86630fb227244c8801d0f9a19244478319015e13542648855178e03142ce88690c06221416588750caa0e34159857d0cc61f3c50a88790ff2068434c8b1f09e61c2c2a681df0c7e170a162c483080a137c434889b058a1472248c471032d12165e786b31a2635745164437880a044a20dc6491105104e2bb8c8714550f765e488768757192444786a90d4e0f044464395872a)) (q (ReplayFast.packedGroup 6 0x148420d8836807303dc15788b1068200e4041c2ab03f100e641f80f710a60a845ea8647055e22c44e3801d109607640c482fb10720c1c41982df0fe220ec290851b06820c3444b809b01060eec6ef803904020e24308805703d6086a1ddc2a117aa0074323884b03b22f6c277408384fe1e6c3d287351392020c06a829283130a841528bd5003a1a2c32385b31096076432488450776101441f818901290eee150868b0bbe2f5400e8647109607645408a050b660eec5c287a513922d540ec8837116209f457a8dd7109202fc41c894310650eee150868b0bbe192442280f717aa0074323884b03b22a0450285b3054a0e245aa8569067e22c429081ad012a12ac04c8337107e0eec4b389608543131c4bc84d71066123464182a1098e173c42284af0c5e261c2ca883f109611d4343835916aa10c4458898d175d0a86202883f091a211426b8833095e03dc42984750c9e191c343884b19060d642c18431131a1f3c331818996aa22c207bc2a101ee131c5528505183503de07b85df0b9e281427e81890d3103de323884b05421a34324868b0ada211416f86510aee1444202883f08ea13b441b88b1147a0fa400e87d901ee272469988328a2318bc150c2a109ef173c30185b118361a6c138850113720262150c2a109ee1a64310852089ef13cc26f84fd108e28142ef8649108a105427b808f130e20fc27688b10a9913de1ff862a854315cc25784d71066123442284c710d2211c2cc883f054222c454843e9908a214c27b883f080a21042b9866315e20fa443484c689ef2aec20043b38766121c04344c78996131a27ac4750e4e2aea277c649108913b62778851054318642be8327136232b451485f705422814283876b108e191c5ea837d0c92212c00e8461108a14a41ac81d913510a8630c857d0bbe33743248833108a320c276864717aa1a2c425801d05f614a41ac883904fe0a82276c5df0c9233744198c83108a13b430c857d054a191c343884b0cf20d6415789fe89df1aa4276c3270d3a32b41938619054a13cc26f84fd108e28141ff84ef1096176c31584ed068218fc157854c89df0c9c294869b09db17dc6038a3a898f136c50244b996ae007225bc5dd003912964e7801c82130c3c4d287350fd6099c0844491861e07bc3f5448383da2582230c65115dd079e2cb81e709d9112e2668394888b121c089444181fa1194095441b89e60c4c34a440d882a03f43f2846515d10ee63f4890707721aec29986950f1a378c22084f487bb004c004801106a10ede1768cec875703f406984651aad0e8613f82e319d902a60f3801c811718b40be840f0fce022c0548397838e081a1cac39509b635f21cacc0309ae218a1afc285062629aa1a5c5a100390cce5f4801c85ef0bdc00e42f59a3a0072167c2f719fd0b361908cdb0cfd09be2028335061108fe595823f04de04ea165c30500390b0e294835906be17e2141c2830d4e21c2151c2b7056620cc00a8856850721ac14188570566119c3ec89c905460c146eb801c854721ac14188570566119c3ec89c90f9a1a8c439867d10661f3c4c689a5050a19542bf885b0fea1ae4324886511de073c12a885f067e0c34408829b013607b432e838112c10a0e00a8833056e119c3ec89c91bae195c00e41bf851229ba096c0cb129d028e17b83051189013e3eb875b0fb21b3c0278397014604b20cdc48108a1035e2e385b9131a160c1ac8c0b01ad058e1738671175a08ac4f94151880a06fa060c6a510a500b63248151060e066c479801d050624ac3238927054a076401685770182135c202868b0a3616cc22e8c88818324ac18388f30c8e249c2bb81d9018216cc66e868b09a62d546d987dd113e03ac13e8d4501c626dc55140c183b22e143d286a5139224bc6eb86b7117100b606088f30a7624bc14b86a501d614ec18384d7080a0cfc4c385690a42274c0d684ab066e06340c78163005a03ba141c307033623cc00e828316aa227c3518647124e15fc00e85bf0c3624bc2db86ab060e191c493801d03b20a9426b83a7019e1a2c491845d092626b433188450a421f343e780fd09e62a7450a84448507191c4938cbb0f4a27246eb88b9142a1f3c2ba82a51a460afc35186ab0cc62114497846d074e248a0cdc01d012719240a880930183349444f4093832e0afc4228647124e024c17e88b88127024c26984e70fba135c18383ab1bf2286a049c197057e211413e82a5060e204c46886770d16191c2d9892703b20bf42c187df11721f643e789db1392285414886b90126151405f80c106ae18e431f852d0a56250c4ce877d13a61e1449586ab02da272c2638191031a1d340a280a7094a13cc2904197860e0d0a0a8c151056e21120a8c0150566227a057c27f076e08b433982cd058e066c37e409383b2152a00ec1970836065c20681510506135c00e82df0d1616cc3238889012602bc43e82cb10ea19540fb4283832e106c04980d3032e1034057887d003a0b7c16588750caa191c44487df03ee1f3c2d9898d19be1a2a12ac47f0b6a07da049c093106907de3ef87cf131a11fc0698976832f223c00e81f70e510546141888310aa0074171887702a220d4057887d0546237c447415181b202bc43e82a3111e11d400e82df059621d432a8647111228dc2c187df13461f3c31f898d142a2b642a140af815e) (ReplayFast.packedGroup 6 0x25444b4424b82d60acc461807510de0a144958677065a1aa409889370422137c125884f0603122428f424b9256230c0b58285056601d443780d905c60a3c4bf87e30cd6130434085b30cee084419689370caa1aa439289950e3a26940c988e3104e11e40cb8df70b7a1b6421883df0ae60d4c29f8949074e0e742b388fd003a09343e885bb0b92026c48d84910d69064e0c989570d4a24ac0c98957118601d44378301109e1a844aa824b032d0c06461816b0326255c1898285125601d443782bf05c603641598a55051e03d44b985710f9e2aec47e41939256064c238807510de12ec461816b0caa0b8c06c82b30e4e1aa433189550497191c048419382d624ac461807510de064c4278479056a065c2be88fd044609261d3893684471054066828505c61d9c6bf89c5036606c41878a470dc5064e495816b0caa230c03a886f057e064c1598d330e3a25cc4d28a9d0f9e2aec47e83a70ae224dc07a8463082a00946d88446832f0a940cb416b925622a40b5864712aa2cfc5b7416b91860054427807510de05ac59f89570c9e065e15b828912ea23020c9c07505c621ba0b5c2b9199a024410640b98902115203ac0750172065c4aa40b996de01d4111884f02da209c05c892b08f20a9415b80d31a4624841a188c305c20c1c13f8bf512aa1c744b986a9026226943e78a330cc622a42b98517126e27641a0830d10220a6c0f687e6817301d405c8d23118502e6324895500ea088c427866b01720ba415282b704fe1aa426c838d126e11b451988a901fa05ac18688110c1a295439589a5017e25cc39b87cd04960b2433181cf028a15cc35e818a82d701d41a040b9924201d61248955060e0cfc1248955060e0db44618223109e0c044958479054a0ae445482af02da209c186807512ae2e64534867109ae1a2c32385b3129207dc47e80b9126e121c28f850309f602645e9827504f20b84022856e8173034c13e8415010a30b4384852b093901d61248955060e0db44618223109e0c0449580d308f20ae4454827d054a0abc0b6882710220cac0b5868b0c8e02e42d9894900e601d40fb801d0be223f41708a3d0b56145c02285730b1e24da0b5c479054a238c41384af09ae139c2698bfd0b3a191c4a483b10ae63334048856b08220e0c0c940b98d16191c0c78191017203bc0b58c6d1ba509261b688c30446213c180892b01a60ae4454827d055e05b4413813105ca264c35485170e3a2dbc49b873513b2092419c8968849319ac19f8249061a029c5da82c886db0be4180892b054a0abc111884f06da255451789cb06421d3453484d70d16191c2d9894903ee23f403184070156146c2908073090e374c2894301860219244aa836d8d6e2dba180c64911860ae4454827d054a0abc111884f02da209c4aa82e506da02fc147871d0e4a269436585bd0d522dbc26c838d126e03f423683f7061e0c021b6c9550d52230c4aa83d705ca088c42784d9042200744aa82b911520e341f48427019e0db42db89490b8201121f4c93708da00744aa88fd05b2192c4a4438d89020e321ebc3030d5213640c8807304930f5c5b74223857e0d041118015115209f415980bf0cfa0b7c183828f12aa1c744d2895116d9088e11180eb12a9088e11187750039088e35482ef002a22a433b824908ba123c2448717126e23f41c28b6f07d2193438b88fd002a22a413e82b30682204402f8b710432088c07a81ed0ae61dec1c343e984fa0acc32a81cf051a2a8c38e85730afa269409b83bb83da2bb414d4249877625243778647045b255440e8b6e81630a340e881d7051e19ac16382c9045a0924058868101ba20f425984bd120d0eee1dd814300b214d438b8343060e193426c83ca87770eec4958015115214d41598c79062e03d466688fd15561f343ec89a513921fdc18683e9003a00b41f8895487d30c0c37343bb8a6a04f40a180f500ca333447e83bb002a22a21ddc82705662aac06487cd03b2269400e87f706062f9a12dc25b00390e4e278801c860b120426f8454855720cc07e8866816f050405b814284170bec16b41b988f21924491892f074e1f12060c03915ba00e415c81b90cf203020dccd251066260c41c864710961924422803905be0c1400e827f01b207640dc820b108e1c943918995132e2b3c41f859b170a16cc3528db30c02214a01cc039109e0aac41b88b1146a00e44278647109615fc3248845054a0e4c3318af108ea0e9c41f439384fa00e44278647109615fc3248845054a1f343eb89a50eb60fa434c869d061a0a7407a83bb108e0e9c22a845b107e11741bd804306b20e4c20883f9098e14821ddc64710961f644e483e90d3a0c8441c8dd7003a0c144088649087e0eec26581810a3e0fce203849687d309f432488450c8e212c3ec89c91a7a1f3c50a87cd153a00e442787f1107613cc27e84df108e0fa400e830507750fa62bf85bf03b232ec2c085450a5a0fca1ddc27d0072213c323884b0afe192442283e91066320c5488d33052212bc17181cf0d1620e417f83ba87d3135c677868b077717ac50242ab83f22cfc42942a189f6147a0fcc039114506262c288ec807303dc42982a117aa0074323884b03b2062417d883904fe0b7c15280391bae1c7439187e9132e07e441f8583154611d427741f98ce210142cc89870c5a16cc2fb8b850b36))) (q (q (ReplayFast.packedGroup 6 0xda436587d70cf6093a1b4c12f00960ae46e5435f86be192c4a6435f86d224041e082b7054a14d43ef87cd0fb21cd44e485390c922564298887309b202e4013835f118e0c3413f866b1766264a298c0cb0a6114e616c8a5e8a670adc4c889930a6222b44638c7310e514b624084c9054114ae021856886d310841e082b7054a23ac417838b080a192c4a6859906d210fc2c685770a52198c3e687d90f9e269c4e48a1513ee007c0ea81dd0d661d3c1bf8b7f0ab90da61b483c9080a29621b4c93b084e0da4295889d13de33d2295c58b0a560804456452b878214ac3b343698c962534213840507820adc152808707520d4c1b4841303b207944c343c188f224bc325852d0246235423e8479125e11b449d858d129a14a42bb840508ba28641e088730a621c7439189a7132e16644c388190c5a16cc04c85f704ee2e142a18461039e0d4c1bd8b49043514c64a682b7132206fc4a788ad0a5f0ae41c9452d8246235423e8479125e14ae06583c110e5148e13e8daf16be053228bc0d309820bc421889b50a4d145606982b10a2d144600a88a0872f0e5c11044f19266310c42544ef800e0914125427b84f60d0221cc2390b6100d621c803518c913b632a82b51b71031e20c80c70859131e1b182c281a30d8c0688aca83cf1874108401d83ce0072123c721003900de01b801c847f091c11f41c983920072259c2471ba500b6123802c827f091c09f40a381460072074c0e90039128638f801c804f009c00e449d848e33220abc15700391266492801c8837268400e43e9926200720bdc24702f50e761ce801c87bf181c00e43d78b220072167c2cf00390b4612382d08797091c6e8428b851600721dcc52300390ec660e801c85ff0bfc00e438d9a0a00721b6c80300390d7e4b6801c846f08dc00e4349921a007218bcbd500390c3e3e1801c8617291400e4309947e0072181c9f9003901ce039801c80e301c400e4235846a0072118c231003902061238080847708ec00e42398472007212cc25900390b362eb801c854f175400e4263848e17ca12fc2470be101e603c801c80ff091c03f425d92c60072125c25f003901de03b801c849317a400e422d8bd600720f5c24703d5084612e801c8413098c00e4205848e0c2a0f2c5d1003907862f1801c834f178400e414983ca007205dc1e1003902e6181801c80f7126422a4075845a213c05c8149049e22a415a86550422255417d82c100ea09f403d8a6901760c84105868b059a1a7433f86490c8e12a40d38205125613ac1f28263039e085410488ef07d6333203dc0b90292093c454827d045a213c03a886f01960ad432a821112aa0bec324892b08f20924125830d0e9a0a9c3458647095e252403d88fd049b1f7c1ac89fc80f724ac116884f056a19540a4838100c6101c05580310612093403d42a784222554324892b0b6602e40a4824f115209f4116884f056a1954108895505f6191c4a485a503ee23f41c0858f01e6093649b837b0819092e10889550aa202e2124c0b90422255417d8149058202ec190868b0d8e2382108c22d109e052405c807510de1aa45b786a10642093c4b48cb9126e0bc4108422d81720afc1248955168a2dba0a4c22d12aa0524427824991be02e2116c6a112ae02e41908149150e213a0a4c2b70292255405c807510de1aa45b786a1064225a449b82f1167e0846236807510de032c05c82c1104e22a44c88d7f01fa070e0a7871d03272694012414982920abc32880b911c61924323892b12920244460898305f61f343ec88a9134a272413e8d3d067e05ae18688f70e990526324892b0172260c45482b50ca209f43238949012223bc0ec8392817302e435489550c92052205cc0b911522cfc0b581488173052405c80bf00ea21bc065884f057e0c5c15380590326123c377822c8327123c24683ca8173230c03a886f05c60a140a480b9109e05ac159828f0e3a26940e140b991860a14159807510de0b8c14787250d961c744d286550292209c2de819312ae084405c893707ee03f43b3830d053e04ac0d98249061e1ad2124c1ed126e25cc3e7866312ae1c7454e81490ea609242798449071e156c1a442498ae61a7c124851f084e23f41c2857d026d092626484d517fa1f2c20840b989be02e407a8a55061a25a2108c47f08da092447e419382921a340b5c64904210526461807510de238c413892b02d61954142819305c60364159828f0e3a1c944d28735153a1fa44ca824b029211e40cb85bd0db20db41af824d0ce20c4c0e58d7f0942156434a424d904e255c35685b716721fbc49b86df013609321afc285061e0a6c133835f058e1ab431d86730fde2fbc35d436d85660a1406c82e3051e1c744d286550b7a37dc0cb8725132a1b3425d8a03036a2c2c0bc8391003602743718053092231120a4c92b118605ac14282b300ea21bc06c82e3051e1c744d2884f02921a944ab81c392a22a1a0a4c84f057e24ac461816b050a0acc03a886f01b20b8c14789730f9e1c944ca871d134a064c32a88e3029224dc2318415141e1b643318bef0202256c4ab41018e6a26943388313039629941af8de304ce070c08085370b4e0ee20a4c84f1256230c0b58285056601d443780d905c60a3c38e8735134a064c21f836d12ae19c418981cb14ca0d7c16482671ad2051c0a486be86db) (ReplayFast.packedGroup 6 0x1fac3fb887303da03d40828291039e1a8c4378647071221ac10e81d9014a069c1044105817e034c5b8883281f303e4159885681f3260c068ca8b01a2216415182cb0f3a119a068c8590c8e21ac00582a308ce1f644e48dd7050621bc18b81a712f21284200886310e61a94265409d833e049a005c00b10e2027442c80d105de1a84353887306422a1c21082a308ce1f644e488b5167e148a068c09d10b2002c43886a1061e21ca04ec2a308ce1f644e487cd134a002c43884210a4a09fc4c988b5017e1a844398b3b0866215a005c6470ca2216c4358577001621bc04e82c105f6237c4c182a31066215c291846711de1f340e781dd03b2269417f81a7062e0414167816b01f22dec431409d90d615dc3288859013a20cc06882b9056e09fc47781d90665034642c800b10de21ac42b82b308ce1f644e480d11bae0c5a068c8570566119c3ec89c910d6002c437885901a2375c0d340d1895e215c15984670f9e2634435800b10de0274419847901a2034c2188d5f06b2219c42f8db30c010346435809d106611e442b82b308ce1f3c4c684af0186216432887cd134a16f43ec89c90e6a0a14294857710b61fd44398671039625ec0f884170ce20a1435c88ef0a4e375c37e81cf05be305c1128210813b216400a82bf10ae0acc04e87d91392375c199400b90d61944141885911be260c17d883310ae0ad423387cd0f9e269c4c68a150016157c0f880d103b20492068c4790a5215dc42d87f50a8e2e1406882c30b661a2c2578a76824b2a54082c30f10b1002e2fb85fb001621ca04ec2b308cd01ee03d809d17b101ee04e895905a604144a68135115a01ec19f8153071610144c385990c5a16ac52c892f0262148461284f302ed01ee04e8959026a22b413e82d3056e0a94082894d00f60c340d889010fbe1f343ec89a513920a74092853283630c3409a88ad013a25641698105080a261c2cc862d0b56155452c892f127a0f0c49d415385a60adc15281231202235416c87df01720bdc3ec88731036231a09ac09d12b20b4c15b82a5020a25340918b5505720d04041831b1202235446382d90fbe02e43ec881b10e50416082809d12b201ec475882f08f204d40d881b3019a13040a982b705a61e5c52e8d350dea15cc2be8309115a09f42938517093e1c94391897f06a60d6c1aa863b0c7e105c4ca87e307721a042d985bb0aa6246c48481cf044e07bc0e24153826a054c04e8959120230942028593192a14843b484f3153a1f24107413582a602744ac81351202309420285930a420b4c2798177041f22b42cd82b904f505de6cb8526826b21cc23c842102a602744ac812307160a9415b80d302ee1c743928973134a2a7436587cf0cf60e1c2b48531061222b409a82570816083c22b893a84af095c0ad8cf4841f14c404c85030a420d7c0338213041e00ac2a9861f0f290d7e281853f116e14e209acd23068204d41868b990fd6019c5d24309857216a20bbc2d31322264c4568761118d056e28d852109f6125a0a9c09d12b204c4082c64b125d02766d18649125e0adc152847900f6000c43981b3036a23ac04e8b55067e22b4186827d020a12bc26584db1a7e33d44bc857715ce1972082c07b000621cc0da8649125e027419f830d16aa22b415b831705da29b41e18c24813b192449782b700f6000c4398479036a0b7c17d8a6d118e24040cb89870aee1a242cd8c25044622b203dc2a5056e027416f82d312b2000c43982ed05c6191c0d38317118e253432482cf125e11e407c807b130e132c4808cf506b20f7c17f81cf082501ee04e82df05a62564001887305da069c18b82e3118e0b3c32480f900f613aa07cc3bf0cde1dc4688862e80f702741698959000621cc17188c705be0bb40d38649125e260c4568479062e032c0918b7b094e0c343a68db713c636cc49d80f500f5027607c8bd9000621cc06580f907820adc15288eb105e056c38e872512e619244d286cb0d9a26543e7892f10da2bfc0bb8bdd1406198c25d8a7f1b0e06641c8801b02f2027402986e30daa1b4c37d86b30dd2054c248810482b7032c15b82891322231c4c188ac81f30d7c49783c1056e0a9407c894d14da24040ad89730f9e198c2bb893d0b3612f449d415b856e253453689010b3210140698aa10a660764184895881f30d7c49780d301f2231c2a083690a820e2c07c88c706be24bc2ca853101a60f0415b82a50e4a25cc36589950f9e2bfc3318abb0722191c285843112b212bc26088731396056c3a6454181f2231c2ca835f125e034c1e082b7120210144c3862d0b6617642e68959026215042aa8049139609dc43984c11042184c0e78d4f16111506480835f125e166c61284bd8e1a22b207cc35f125e034c1e082b7105e09fc5fa8b090e4a25fc36589950fc604a42a0838b130e16cc2ec89590cd626bc09888a7140e12f461284150a2a03e43978a47115a24142cd4541856e0f041af892f01a62fd439286cb025203d415289730f9e198c4ca871d134a09fc584804b0b2a14c44808abb0722191c285843112b212bc2608873046614fc04c815b8816095c0ad85208a7f1654298850308b614e40f684cf0402189c45685cd0fd633d41868159035d14e62ca821d0b16174c67a815d0959142e49d83850ece142a298c3ff1b850da61e082b7054a264414a88ad039e)) (q (ReplayFast.packedGroup 6 0x186c5e881a70b6607640cc40958bbe004c004801106a219244e9809508ea04344d540958bbe19244e98013001200441a783510c362f440d385b301ee000c32781d9028e02540cc89ab080a0cd424983a8828f0acc00a8d0e81ef186c27b81470b66177c0d380f703de137c27e8af917a2060432981d9041a00e41208b3b1356343c23482b302960254016420d83b2194c23682b71b3e179c0f8c8ef005907be07b8521110e1a720c0c5df0c362f442c185770a7626aa07bc147034e177c27b861b09962f44009800900220d440c080f70f6207bc2b985770ac907be26582a5091a287c33b8395095e071606682b705da296a0c0c1470d1219f20a3c1ef038a192427b8677030207c426d8395143e004c004801106a2203c0a384630022002400980150cfa2edc2008bdf059624646e68bc283e30714290862b0d2e2a1a0e2c64903de07c44c381c483e303dc0f781810c9213dc33b84db072a287c009800900220adc5db8987080224644d58dcd0faa065c0ec830f02e507be20588110d3a14044f241eb8cee12bc2658395143e2a440a341c58a42146c26f8496836319243ee419f8aee06663288c88828f132c26d8af8828305b422541278086116a092c4fd0d42000a081c14904b5035e06b8a4e816718fc29b842e80d701ac05986a5024902ce352849280d7076417682930e4a265438e800f002a02cc5e1806b113102ce2c186a50d42122447f88f511be105450788b30a6e378a007c2ed03b2108400a800f1132160c035863d1b5e270446f88aa80d70d641498a230e4a18fc4ca8ce4801f0afc176816d03b214d41598bc3145a15cc38e8341134a0c343f58a5503da03d4669821b027a03c400781ea80470764091845d08c611d409388c91012005415f889906820d0c13e8a2d061a0b7c38e872314aa1cd407a8b6102821d3402588b30ce21a84164822b11fe02cc0cc80eb0206002c375806b0d660d8c011412788e21174092c241080a27d2083c975129d039e06c894e8173017c05b8cfa80f7146c67e8112804f039c00540218172002a001c12704fa0a94475882f0566000c429807b12ae051c29a857f024a008446088ef0f9a1f643e781cf03b2077416589a51392263412a8901004e06fc16782ff0c2a0cfc186816b0fd60e0448e4027824e0acc13e800310a601ec4ab81470afe0a9401088ef01a611e446087cf131a285441788eb0fb227242da876f0a7a095448081d90f9a269c4d28125059607740ea81070016009c19f88c7061a1e1c3f287f70dca24ec07a82c310fd049600181248043000c429807b12ae2d1c01041478006214c03d89571b460082083c003033e214a058c4cb0541000e001895901622dba07cc371075d02c607c8a090006256416980f90246049c159827d11d620bc480814708ba123c244892f12760cb400582bf1a462a1c1a188c7061a02e40a5894d020e2aec3e687d90f9e1cd44e487b50161052e2c18a3c828f000c09382b3057e0d0c1a0830d028e25342ca814b0e3a26943fb87eb01ea07b45b0813d04361d3405481e3149608120a5c2bf000625641698127056609f414b828d1322073c05f821b027a1bbc13a81a90e9a0cda0a3c2bf06820c341a18901000625641698127056609f414b82a511d620bc0a383f1051a264405c8393039e07740ea80bf0016231c09e8d33018a19ac07a81a90d821fdc19b872b134a1b7439b87cd0a52047416486e50296107a0a3c9010b060c3415f800312b20b4c07c8123024e0acc13e8297054a1c744b989a50e6a1f3c3fb87eb0cc603d40f6847508d22d84318813d125e24ec3a680bf01ce038422a88c7001608143c785030cd602ec19b82c90dba052c0a380b30a52040c39786f1083d000e07c8127056609f4323894d036201d4001800b057e0d0c1a082df05960c344de871d134a1fdc07a85711202160c5248bc28363192449780f9024e0acc15282bf03621c744b989a50f9e0624480857101ea28c41a041c185da34ca052c48b014903e635489591b4603e453441b1824e0acc46f88c701d6222c00540f998e224bc23885350d52256409382b3054a000c00580d90976237c46383a105c624ec69987270e4a198c4ca8577186603e4501402d85da00b4005419f80f6054e3558074826b13640054127824e04d446388ad1a4a00540058853051225cc3e78b47115a005442982b700f601d415c82a5118216142bd820d120104d64568983024f22b400a812590a601ec0108074820b11c406c8be281a3214449c8d831189002e068886f001621943538a8481a3041406886a110e50416438800b0eb9034600588650c9221c435482a308ce1f344d2800b10ca2cfc42b865501a20c34190881110b20a1414e80f5020a0c141554105891e0afc5b040d1967e215c32a82a308ce1f3454e800b10ca2a1c41980d109e613f426f8867055611b422480cf156e0702067c427080a322c5a580ce81a3034443582a308ce1f344d3800b10ca1a7c2fb808f08c204144338ab7084e10da082c9e71416010a068c00b0c96219204ec09d088d02961c08065067618dc474400b814a21c4353800b10de0e24052887101a221cc047862d0b122044354840a81a302943508870814b002c06880a5049e215a07cc353075d0296068855104fa034417d80f908ce1f644e487cd134a002c18683210e9a) (q (ReplayFast.packedGroup 6 0xb7c08b41279ad6066208dc33f034a0cdc13a81270275040617d802881d7039c15c89c68163006c0078023012a13ec26584ad0d160bec075804305be039c2058145001603dc001864f03f2192432381010c4e133c2b480990162068c1a082ad055e045e08b81bf1b5e1c7439a811b117e22943388a60823705cc2c1867113ba0b2208bc7c5022103ae075845a82030e24021839f01d7045c4ea40e7803602542658649001e056a00dc0950996101400d803b89f6275a00dc03b0036261a01dc0f70006003c15b81f8803716cc32480f70006003c0fc802f003603dc0418b30805f11e44a2401b812a132c07b8003001e07e4011800b01960c5c323801b0dea25cc017894f114900be04a84cb01ee000c00781f90046002c06583f5062d006e1c580950996192407b8003001e07e4011800b0196193c18b86470036249c491889f005a01ac022894f1be61d9c6bf871d03661a4418a8a9d0ea1006e080804b080a0e2c04a84cb01ee000c00781f90046002c065864f062e191c017801b114a039c38e8a9d0a4213cc27f80eb14e1006e01d864f01fa37cc09481b30a4213cc3e4877f0eee1ccc4c68b9f141e006c02986e30daa0c54143402f8b3210143168095099603dc001800f03f2008c00580cb062e191c1de88a112660bb45e18d3303b2011408c87250e4626544cb8521016613fc2a4809906a62ad41d68081099e00bc4b041018b32101431680950996192407b8003001e07e4011800b0196193c18b8647077a04ac29084f309fe01ac07588a112660bb45e180450232026455a8063006202041d6802f099e0872075c599082a03f445280e7041a1c743928119153a265404c8c61157a018c21d406b924603f444f402381ee003c04a84cb0c920c5c1de83070d16008c2028521095605940c6818f067e05ec5aa8b98804702542658307001e192418b83bd01ee056c2058165067e12ac0af815902ba225c2e58337023614ac22d400f81d6002c007845d0c92025426583170c8e03dc0018023055e213415980151b5e2294035889e816313fc4e84023801e117404a84cb0482192418b80f700060bb401181d911be05cc13f8aa30b0623cc035c0d900d5008e04a84cb062e03dc0078489054a117412086490c8e126c001861b124e23e449984e5082a036446d82ed04fe369414784bf0e3a1c944b989950f9e00545078abb0cc60404452400f8cfa02542658647062e192412080b10a3e13fc1de851b081612ac0b2809909e60e1415282df05f6008c007892711f224cc20a854d08a607fc4c4400f8016076445e89730f9e003c47989230b062872007cd9101b2003a011c0950996191c18b86490482147c27f83bd0a36102c2558165013203dc00182af06820c8c00582b3113e22944668023001d0596183818f0d8601fa0a3c313096104662b985771019045e22d811702320592086c389080a0434032862d099e088206bc475131a285406b410f83b6074a085c489021d025632480950ae603dc001861b021625e40a385df17a2274c009800900220d3c1a881a70b061d14137879f080a043457c8d0f075a07e402581d9116209f40698291138611020a3c10b12f202542b989870c5e191c1ff89190b0626aa085c0950c3615f42bb85e5130e065204ac0f7000602542e78649028e002c32781b105f6042c0fc89870c8e1f1415b8111936606fa085c09512f202540a381b105960bec16f85cf0c920efc07b800303ce122408584051432044c3158605013221ec22780808217002c021810b022207c44668daf113211d40f741f18c9e058c06c82b3132225cc3e786630046065632388f882c70364159899112ea2aea088c59d1026234445c88f304fe227c15983130c8e249c29480451bae171c38e87230e6a265c67b816282170aec088810b027a065407841e7812a00540d882cb05f6051c005864901ee000c0f3889f114203646d7846303df191c03588a483cf03dc00185cf028e002c0d882df05f60b2c32781e701b236bc159828f12e61f3c3318abb08c6261c47a41e78b9e192449189870c8e23cc4938469029506c62e7864701ee000c3278147001619244bc8b55130e19f40fc82b7067e06c43e28663113e234449387cd0fb2320c13e89a5139206fc620816a8363173c3458343067e03dc001867d03f20adc25786470c9e051c00581b10cc61f644e481ef0c5618bc2d78215038a079a0f7c40b0e9a06fa0d8c4790cfa00e20a3c4d705b5025e23c88c101a6025a04ac147012a3374005886105f60ffc32380f70006261c317862b071215546038a870333193c0fc81bf12e61f3c33181818c921f120a3c147056e0acc01c801517bd051e04a898713560044004801301ee000c3278147030207e43d8867b0fb21f3c4e4898d03320bec1838bc50512002a0ccc987135619dc3458647095e0e542468a1f1232033456241818c92005415f80eb0fba2f7c1a1800b15760b7c24a4147812a261c4d58013001200441a8864707121e7c48c862f17be102c0c081470c920afc07587dd0686002c23a8bc3059506060e781d9062e0b2c26b8b0f0411051e07b800303f209f432788ef0361025607b80030c9e186c2ef81a717a2004c0048011012a07e43d882b7028e060468781d904fa07c451e41818bbe0024009801106a21e7a0a3c5df0012004c00880950f62) (ReplayFast.packedGroup 6 0x1641f185b3095e03fc0f2838d12320f740048013002226ac0cd83450f32160c32984690cc61f343e78a9d142a1ed417886810c7218ec33386690a8602740fac08f075903fe09a800f00b20f8c2d984af04c616ac07f894b11f20bcc1d68043033624cc08e87cf0f6a1a0431d866b0a9a328c27982bb05fd03fe00783e304c616ac2ce813500b216cc25780ff05e60eb46b581db83b21be20dec2bf030e0d0204ec65308d20df41ab809d0a9903fe02c85b3001e186c41588e711fe0eb402185290ca2066c49c84690af204741be8267033e06f43e6826b0bfe076c54e87b90e2626740fa841d01fd066e0af819a877b16ac01a43b5895e1324193892d01b213d21d9c00f0b9a0f8c60181310763192c3ee43ab850a0a32101c7c508ea20fa02cc0590b56187410182af001e22c41a083af0756023a1d7c27900920e5c02f814280b3080c458800f07c60164157834107520ebc19386a1030d0ebe1598bde830f19f400782bb0286063c2058259169d04e6253800280b3080c45883c903ca04e43118203055e0f8c007867d068201642478b91030e2d3c1d5814385a60b3c04c4059855e044c09f81ad00b104e610181e5055e003c33e83410c5a102c286874d031e061409e81a900b302641d582ce806b1664202862c8067124c0328717006a2942002c00500b2086401981430272122409043ad8712000c282862c87571a841d4c2b31155080e1578203064b0ab41a0431b86460d02101c015001e0adc3af4055928e003c1568897064a102c08984a7061e0f440c28b91091e0ab444b83250636102c02a816902260c3c0308ad1155a2174021820306a10c8e44b83230816012431643a7855a0c121b8c6a1129503ce1b8808f06020b4c1678099066a000c1d382c3070a03ca1d3c371011e0c0416982cf01320e9c4bc83dd01e50e9e2ef84030c550e8644c889f114a07e441b42538356094a018c84300620aa21cfc1d901b22b341768a42819f0c1c067868a872b0e243174321860e0c843454381895e12ec1bcc3070d150dc6352800e866b0cd46ec43698902057c22a400b80e6002a11dc3350c49059e11d83c907620b540d28166836f07cc0db435f804e04d421e435b88d62c6a02dc05b01ca050a1a7c1cf043607fc261434d80c6101c03980aa86770b6c04c4337864e14820a4c599080a026419b806302920eca19bc5990292210a197c1e50c5503ce1c480f2865b0aac18042058bee023c294826682db05b4275418f82da0812078c16d01e102060b6808080fb05b403e416782da059a0b4c16d02d103b60b680ec8017063c005418b8316002a0c6c18d00150cae26b800a865313740054327899a002a039c0730015061e0c3800a8307060c005407980f2002a072c0e5001506160c2800a85f30be40054307860e002a06fc0df00150c86273800a82ff05fc005415582aa002a0aec15d00150c56346833680931a34024430f8d1a144a001c69900050c1634e800286031a6c00142ff8d3e000a16dc50100050b66208800285af0cbc00142d38656000a167c32900050b0e2838002857b10a400142bb8642000a156c32700050aae30580028547180c001408f811e000a150c69700050956152825484471194111429385ce0af2057c3b5015d038e071800e812f0a9404b41c588f207120dcc46d03710a461df84a0851b11b4276428781760fa2141c65f081909ee15283aa83ef0a940fb426f85ca26ba133c65b1475095e23f8e06810b11940424243856220c201fc4bb007d08ae2c6893c844f124c21b4083864e020a110c6510cf5083e06c879683f30adc5364061892601820f8c4770fa1039e29a80e683df164c6c041eb83d20f820f3c2671ad1074e1658ce680a311fc02841b1891a07aa0d1c2a5012206fc23682b7136506664ba83f4832b13f400140d581aa031448d417989fe02620a4c3ff140100fe06681b502f100f601e803f004a1ff2038c071029208220c8c3310495060607a8ae082f708ec2d84165854a19ac13f8bea82bf137c00140938196034c049800a82b3005445241418d4a1a84007894a8277345c00541278322002a08dc45304ea090a08bc897081618ba080c48709f6044a07bc4090c5d03ae1d1862881cf17946858954819f134c00540b18282002a04ac00f11fd014604a8051000502560c0834c80f70f6c376405188fe11f422e805109be01ec3e289e70086025428f84c909aa26aa04ac411102901ee23e83a700a311b40178051012a048c23688d308fa117403d84fd06f22d4a04ac02f08fa132403dc12311a600bc23e846d0c9224e40678b52804715fc6e3401b89f60c02007c00f012a132c32480b10036008c17d874d05ae12ac2e540238046006e324801b001e02c424b80f70112102c03d40238162006c1c2864901ee000c00781f90f8a008c005864f012a132c32380e70b960adc27f8099037e09e413a89730f9e198c2b98d6b0485039e058864901ee000c00781f900361f14011800b0c9e0254265864701ce172c1a084ff055e02640df89730f9e198c2b98d6b08a6189a073c01b01620e14324800f092e008c00580950996191c07b80030a36172c1a086230c3e13fc1578099024e07fc12140b18036008c00580f70006193c00781f9012a132c324864709f612b40a280e7081602c4311861f01d60adc4ea81010236))))) (q (q (q (ReplayFast.packedGroup 6 0xd0209fc2db060904f61568300813f050c04f413982be066c17f837b0bee11840474137811e000a094c6a700e903e600685ee81b7057c18240a586020b442d8409f811e0c02011c0150572214415b828910da1d1c462401991fe252c2cb80230032019430483a90d56039200cc8ff0b2e0fac49c865300322144236864b125a08a445582b501fa198c3e68a9d026e2d0a011c94b11fe00640f682011156027c49c80a510a203f4011813c814b029410088ab0caa07b400c864b00ca24b41d484630cc61f344d2802501ea17f2052c0db040222ac0f6801910a203f4011892d0d56109a011c851056a1954011409f9296006404f86ab090d027e10088ab014a214415a865503da192c270892d01ea008e46081930f9900662bf857b0b0a23fc35580f910a204e40f682011156008c00c8939090e0e0c22886a302bd006615a865508da0062011c0f910a2034c011892c803303f401287310d961cac4c6897304fa252c4f08af50252006404f864b00a624b436a8415157a2fbc6a340f98b0a23fc2bf894b0af6019430486ab0ae60ea407240a581f20292072c0650c1222ac24982bf003a077c2b880b7017e03d409f81ed03f600943d9872b01ca25cc1fa413f843e31bc0f187b2827315ec2bf894b0ae6161447f83eb127220ac4288229021e22ac09c813d8c9624b209cc2b708da194c20a80d3010a2fbc5078139026f0dec09b413981a6105407e8283168609ec3bf8a4713921ccc1b38af5053e1d24134870f1a81043e13f827d118a093c45540d5826a1204697812680ab0034007867d002a0afc1a08055176e1654205850d0c4e33140a1874d04f20c540d4813d030a192c0a8818f0771015606a897300a90356007894b057e0d04186801511561cac3d4810f02720ea43fb80f508aa141428180d48273003c4a587cf001a261c47f8583002a22ac32a893908d20ea4331410f801e00344c388ff0a1a12243158395127217dc1be846080ab003c4a5800d130e23fc257898d00aa11742478489125a259449c4055801e0054455867d05be0afc1a0800d130e043c02a831f0352231409e8285017e0ea4147410f857e0d0408781ad03521152087c015057e0d04006898701aa1414205809904f2189c1c4804308a103561a0800d022618ac0af827901320c5409f839280ab0d0400780d707fe035402a88aa81af0034089862b094e0c3c15040d5801a0d04205809904f2189c2b9800f04e209d41ff829711fe24e4234834305be165400280d503a601f412581cf15a503564a588ff08d20b7c0a540b18bee118202cc00f11ce20ac00684af00b224b406a808f07b6193c05880d7130e23fa06bc58308ea035c4fd40d5801e0164496853511ce20ac00684af01aa193c11d88ff068a160c23a83590cc61f3c4c68a15085610c420b8419021e109206ac00f00b224b400684af047623fc2c1847506b209ac07f893880b3003c26a84c918060f6c376800d80b2003c1f1800d00ae0ef46014059801e003402b861b01ce252c1c680590b6612bc47f83450b0604d417681d91b3e095c22e8851057e19f41a0818f0e9a102c09f40578d4201aa006c057001a124c2538436801b01ac3508057064e132402c85b3095e003c30d8345096e04e406a800c827312dc00783e3057e19f41a08cc50257063c040874d08162d3a02bc327099212a4253849b00d6193c02c85b3095e003c30d81390fda080c350882b11ce23fc1a2885101da12dc06a80cd038a0bb40068d350f761bd418483cf04fa34cc588871d0e4a272431d863f082a1cd44ca8939086207c41aa839104662bfc09581b301ea116c22a850d0c5a17dc26781af0b6602f42a7821d00ae0d440dd81cd1236089437041af813206bc186874d0526328a09cc4c900d6003c3f6800f027204c44284139806a01ac25786a1064e1014254800f027209e41398101019a24e46af877313920a2416e88c48273016403584af08f21a84007882b064e033420283c90092040449c8d5f0ee602143678309115501ae04e8139094e089c19384c9001e101402c85b3095e0e9c080811308ba06f44918813125a227c42282f11906090c0358d7f04de070a0dec4af026220ac49c88ab10a210540428a76827304e42d5861d013a10141f1800f1806260421381310fb904e601a809d82720ecc04e4139827202742e684b700b20f8c007861b0c3e023c06a8131037a23cc26489aa837b15f42e683e30762194402c84a709920c9c1d3889f0226117433187d9139220b40de8c8281ab23fc073832705da0ed204ec05907c616cc257800f013a0d1406a88f9124e11d40fa85ab011e246455d8327041e1f3a0fac0d5013a249c47c81f508ea016407f89330ca6198c3e68a9d075a3584279800283eb35ac1d640d581aa35ac0fa40d5801e12bc2d98059013a0d1406a813111e5035600784af0b66016404e834501aa117423484751246057c089861f0816050c17f40d580b216cc25782a50cc61f643e789c9142a1ed41a383c306b20d5c40983c10a8a07640ea841b0936129c19383a705e2227c340882d0cce03521e0c0590b6612bc3208639137e0f021e1c7b5142a16cc2578a4d0a86152c31c81d907831a0420d82f1064d0d1647f894b125a160c23a8359149a1f3c33186330c6a314a135c653082a2c5c33140ff82be000a04ec1350992) (ReplayFast.packedGroup 6 0x65408088810b95018608481450566005c4a5806105e204ec4c889730f9e23e40218163023a05fc493413b80c202fc06580d91096249c15f848f06821bbc0a140f788ea083a030c06101df005c1b84061812201840a0822f00c3229415988a501de0294425827d002e252c03082ef054a236c40f80f7026a042430d888111f2014409b88bf0276198c56987cd0fb2075c0e88735139227dc41e80af028a1ee4021815902ff066c499415981fa0a341be826d18bd05161c481ae827715cc6b581ae826f0aec090c2f9067d042600b81a9129503de425827d002e252c03082ef054a249c5e689730f9e04c446086a70ae625240d78d6b130e00d420283cb05560a8c290891905b60522077c0ef014a009c247813506be146c28f83d5032a246407b894908160a8c0a1830081ef186c15f86ef0e2e33ca077c0170c99018603080a5802e1aa44a5406180420cfc00b894b00c222fc0778927026a1a8405240ef8042005c4a581310d420cfc052c30d002e252c172866b04fe00841568143114a01cc00582b3024e051405f82c9161a0a3a030c021002e252c19f86a10575005e07b81a1021203bc42582b700c2029400b88a513060e9c45f827f00c61aac18385e519da0482031c2ad05720cf200bc0ef1096034c09b810900c211f415b80a5054a236c40f827d0a4e13c4355871d0e4a25cc4a485e5134a1cd44ca87cf01e6177c1618dd5060a000c6b5830d0576050c30f88dd0fd622fc04d806301f6155c0f9865d0d6a1b6c00b890f0df602ac4bd82c901023532084c061014a042417682c482130b7c052813705c222fc09d861b0212179209dc1c300c104de03082c50149042615d813a81df0294342867c80c3003c4a486a303420184452809185720c92030c00f01de0c1c030884b05f622fc0cb8091199a15cc15281bf12e61f3c4a482b703121c744d2822302fe24ca030c1a1002a22940ac82bf01de0bec45f827f014a003c16584b3060e0b7c4a482a511b6108406c81371a66018448c872512e612d425f859d0b5626543e786b101fe06243a4893311f2283c032871709260d9c05b801701e103be00789490d4603bc007867d16aa22c4452884b12920a9440f8649124e149c38e8973134a1f3c46081890ae633340488109117e05fc49982230a2905fe243815f08b103be00780ef12920b8445f86a302130aec19f40ef96aa229413e867d1162212c05288db103e0b3411689190c92132c4938d1b08f207340ca80ef060a12b44c8830d0576050c0a2871d0e4a237445f809b02121cd44ca80fb0d6a243c16440ef832a0c1425682bb02860b3c45f82e302ba01cc09380ef0207001c122810282db0aec18040c381a6030a0b3c2cb0cf904861618932819f050c18240c3810a30aa052c649054a249c05281590186003c4a481670cfa237c00a82bf0d0e22fc452888b0e3a25cc4d287cf031223e424980650ae2147c05b80f503560484532815e8187070c49380a501e6033c06180d901c70c1c33e40cf8ae635ac00a82bf09a21bfa061c92708e20e040528159054a198c4888726814b249c067859d07920efc15288db103e212c68d82b708f202944a4800f070205b40c181d103ae05fc46087cf0e4e263417080c317c610c445f891b01c60d546d988f882ff02944a4800f02fe033a0c1c00f056e060c067416d814a2524007892710960adc06783c9077e0b2c18b816d00f2073c0c1c09702ff1a942b9817b8546189a03cc36d0422082411a818302fe01cc03c8099067e2e0c1e340a58d5602940b3c32b06f1029630d89271096033c0b3868b05960bec45f81970ae6024435182d90fc202920b3c84b019e0f241df84af0d0e068c0bd82e3117e059c1a486a3057505ee42584af03461a1c30d892708f20adc68d80cf054a1c9c35186630312024416c8b5501fe05ec4528933044622fa0d1c61b124e033c15281c50ae6024435182d90fc20c042d882bb047d01860078949124e0a940ac828f0e4a25cc4ca87cf1abe24cc0c488f900c22294543830d14aa0afc07a8570819f033c0d0c649124d033e067891906420a9407b81a1097611c4355894901e6068c0de884b056e065c0e28097117e0bdc18b81cf07ca08220dec0d9054a0564331872705c613920d1c573156235aa0acc2b302b10686190800f10c20b7c17d88bf026e229415683a702be24cc00a82b91096068c3a1413789b6003c15282b31a6625cc3e781370cc6117423a89ef11f104de1598949199a16141fd88051096088c499815f13ad03de35281cc819f077c35281a1114a077c06782a50c92249c06c84bb037a1a2c253830508e20acc15d8143117e0b8c39386ab0cc625242b980f7026d06f616582df03be033c3248927097603640d088a504fa0a9423882b3076e1c9c35589330cc625241618573026e0c1407b81428343077c06781f1055a0e9c32482c30342129c493893304161a2c06c84bb082a117c45f82df037a36920f8c6a503bf033c00784cb0c922524345892705f622fc0ef88a50d4607c20dec2b7037907c60ca83a683bf0a94159888b12e61f3c3518195060a050c290851f080e11746408662839b003c11741c38d5625220dec0151095035e06b851a83770a8429041b38a42015c31541af811e18b4205809e83531a9c4a441379ad604dc66641938d4601d20a8c05f0286)) (q (ReplayFast.packedGroup 6 0x3c03a85bf011a0a9401786630fb227246eb820d1175029e0a182bb0012192403882bf0072003c03a82af002e0cac0b982e7014e02ae0af81cd0ead029e017875680e3002415f8039055e003c00b82cb0c9201c40af80db0576050c16780ab0d16147c29082cd08ba121c0538ccd0206002c0b982a50cc1002e0058be5024d02ae03880db05760afc01c82af065605cc04682a503721982038c2cb067e0b2c32482bf00720ae415782bb05a6050c08f80b102e603b406880ab057e0b2c32482bb028602c407682b905a6047c15784cb02d202340d882cd00e202f414383c681a3050c16982bb061a0b2c0ca82a102d20344345822d059a126404683ab15f103461658683017a01c404681b108720f1a058c32b00ba02ae28f83f30a41004e337825e802305fc00b40098122002400883408013005c00480110026050c1a182df05a6023416782bb061a22ac32a83a90062057c0358851039a0442035c489021606045b04031915624e46bf80a5034207ec47f8d791259004e0a1834305be023416782bb061a22ac0e983a9147a004c22e80b902be0612008c0091156005c15782bf10a209f4008806b019602ac0ec83f505da356438e88ff134a269c018847908da24b449c8139033601d44cc838280630bb45e18757006102ae00b800911560abc15f8851002201ac32a8247037e1c744b989a70f9e1f7c47f808d0cc62304236892d1272066c0af837b070602c417f408d8afe00c2035c06b08da036c49c4077893a2312035c1c3067e0b7c3ab8a3d006306bc03a401180120afc42882af002e195418682bb028623140098011037e0b8c4b98d7f0f9e24e43ef815f03e223fa009c8c510a2375c17e871d11fe269420380d102be1112008c143061a002413e82bf10a2005c0398011035e102c14680ab1272085c0af810905ea0cdc60140118672050c186800904fa0afc42882af002e1954473882b00ea15fc146893902be061c0e684070cc623fc3e687d90f9e26944e4898d053a095407a4009812200241a080170d4e01d400480110b8a0abc0a28013041500460e18017002205cc175866b0026036c0a28651002e06bc15786630fb227240e182bf00620bfc06b8987080a01ac2904031828a194400b81af055e198c3ec89c90f9a0afc19f81c302e613cc01882ab03ea06fc4d38a9d108e20dc41f826106fa1e8414c844880630b6c0a28087057e0abc00b8099081601dc04680d7084e00c206bc017037e211c102883e811b18ac3168259104501de2058195028a021c157851b18260034080862b0c5e085c055807715f208144d54013857e05140e2800d0262261c02188d300a2066c4224011868204840d782af057e091c1798011048e0abc0a285c5041500462e281da8013005c15d81430246002400885c505e61a9c03a8145035e102c32881130a4211742578ca30cd61a043f189db0cc60abc0c7834280230024091814305a60b3c15682bb061a005c0948145035e102c0d9865102261484151845d001a261c317804300220d0c16f84350026122445883a10cc61f344d28173050a023414e4013841e07ec3264011801a261c1868017055e0afc19c8173042a198c148866b05d608443e6822500d21cd416384c9050a0e82004c12302860aec00b80d70d4e01d40d7840b0366044c290833705461174257832901f204d400487dd178a004c00889870cd60ba43b68744830b122408581850a3d035e091814305a60b3c15d802100e6035c094840b02121484006825c830f01cc29080ab0652084c104825b0b5a17b206bc0210cfa01cc094840b0552035c2908135092d048e15d81ab0686048c0c78123028606ac1a182df054206540af82ad061a061c35380750816078425c832f1afe2be2107c129092e102c06b4187830e04a20fdc48f0171061e0a1840b0c5612e419781871409048e0a181ab0686057c15082d3002e00840fd82b7024604d4107845d11b20142107c5c50d4e01d40a2820b83b2067a091c1230d4e01d42058035092e035a0fdc14303560d0c01082d302be0ab400b86a700ea051420580d70c9a123c4ef883683bf211c28881a101720acc0ec88f508ba09920d5c2ad02be2d8c16982bb002e0abc0d581fb02e60bac353807503be06bc33187d9139236bc5dc41fb802e0ce41568143057607ec3538075029a277c0a241fb80ba04d4326405d80e6002c02e812683570ce415f82ad054220dc3538075028a277c0d541f5855600d205cc2bf017103d607a8369125906be2b98577035d076e0ed84af038907c624383ec83c3102c0ca82a109720cbc5ef41df88ba11b40288937080a035a0e6c45d07da01420e2c45d0a36147c202815f11a5070e010833e83570cfc0d58142837b135446b41ab881612e419781b3032a2812067c15f090e0fb406741a9854a034c3798514827319541b4898f0271068e04783c4834301942498c630ae1060e0ec8a5682ff15fc03a417583b2110a0a4c2a50b0611d43e94141811e1bb209dc4630ca6198c3e7898d06b232440ba826a82130a8c07f41018546141419740ef82be147a052c03910a1005e052801680c30b5c1964057866a027a019c0330481005e0778091002e252c452810100c204240a28987006a101402b85ab0556098c0a482db0a41040600b894b021201844c3840500ae07940f088051232) (ReplayFast.packedGroup 6 0xbb403a80150cfa0afc00788ab031e0d04186831f0e9a0c74035803080830024350801703b201d4020804500c6003c05282b7021e01644558b550b360b7c6ac88fe80b3005c02c800f0012043c0ec864f00ee24b444088ff0b061b143ef82df0f9a1f6419f89a513920c3451683f7017e035449c4077801e239c004801703b2193c23c80d3030623bc38e87250b06265447f8665016608ac4bd84151271011602080750012193c00b8063001e029415b8045008e2d5415c82f90682231404182fd11fd011600788e70aee076413e88ef125a04d444088ff00a21b1417e87df08260b7c46287cd06ba0cfc4d2816a808301d400b804500c6003c00a82bf00aa011c488810d11fe052c22e84690a36147c49c840b0081011603a8009002e14a400a8523008e0acc031800f11ce19f448882bf05f226f40228341118a1c742e3830d0ce2378c4d287350fee0b2425185a280c71a94004404791560c1c0a640418a06138a009c2c30609002600486a9002500be1558626804f0ab43b14013804e192400982b70179004e01780130082011c3ec89c9037e017615d8246808f010400b80270c920a940048dd50fbe15dc02b80108083004c0138649005e005c0048851008221440238cf9057e0e241a78089013d011e42882bf0726231417181d503ba073c00a88ab04fa0a94473882b0aee017447f8aab0f9a1f644d289a71392264406286b30dd6018c0f680470339018e15f8151043101764f68cf88083009c324802f002e004c004801511560afc1c988c505c61efc3918973132e1f3c355807500ee15dc5c28aab0b6623fc03286ff047a16641f3402f8026009c324802f0012005c0208cf90042015c04781a3028204dc1c583d9071a103c32c805d00050106010857710a20a9415b8dd506860ae4455827d0f9a269447387d913921ae405c402f802601c2013c009002e009c017892d0082214415b800908e60a9400b80631156008c3b987d9159e375447f85770b360042011c9c90d9e008a031c8e710561aac03a80630aee160c02b406388e60adc25d827d1a7e030c0da80d9054a198c4ff88ef0fb21f3c3eb835903aa2724367898d0f2612140978df3020a014a020c4bb01b2005415f83a90082018c16f82e302e60aec37340638d56052402b8074808311c425d80d9054a239c41585770cc627fc3e687cf06b2269c4c68af311fe10b40e781d5098e27b403a402f804e03240048d4500260b2c00b802f108a0a94641809300c6227c355807501e6069c18b85770cc61f644e48a2d037e073c15d82d504122dec1f28236805f004c16580630012005c01c84bb1a8a0a9445885770cc61f3c4c680c7181614a43e689a7008228546418b810e4e2bcc567802f05c6075435981730e9e0dfc23085f702d903260098166804f004c0048017004e01c442882b7125a11c4010834305721aac03a80c900ae05042d981f6819322ac13e892d10a20adc15288e7004215dc33188ef0f9a07744d280b9867e01e618688f7028501c6010867c807303cc0a940278012004c355802100ea069c18b8071026e009c12e807302860cfa013c021068601e41518d1e8027009c01c80130012005c05c82b70d5202f6060885081730bb40ec86ab00ea1aa403bc057021e160c23d8aa280af023c02b88fe804f00e4004802700ee0adc68c4077804e00e400b80130012054c0ec80b90d522144087813708fa01dc55140b98b0602e2013c039001202f401340c1802a0ea205ec2af06820ab435483a8804f00e400486ab004d00b60478056804f01d448880170012004c05e802d011e076409e85231546015c23d8026805b004c04780170b06015c013c8f3057e009c01640bd83b20a9423880c10cc61f344d28075011e04f405e803d019103062c180bd80ea02e6047805712dd024e15b80c1116100e600980f3007201d2046c177127100b600980090712023c0d1817d00ae189c1a0840f07960b4c5b886ef00061134287401f850a0c4432e40138026002400b801f0ca215dc3548851056e37543ec89c91bae23140968136803f004c00b8009003e19442bb802d08fa0adc06581070cc500b62bb80c1106e02e45e1401f8ca215dc29481d9017a11f415b8dd5011a1f343ec87cf005a269c4e48a15052a0104049801e817b1aac18380c1029a02f41708137107102f60ec857715a602e63248d44814f20fc44c80cb05620fd2038c2cf0659004e0538009002e004c038847b002a19f416f814b1a4101c647f89df00e1004e00b8009014e15dc07180b9002611ec5e180150c92227a05cc57700e22f0c238864911e5004e0ec84bb073e190c00940b187fa300a055c0150171029e0048065057e00540a980a18b32025c1a040538daa1e2402984f90142146204bca63072d023615b8577033e16cc04b4071802a226201cc6ab001100be1b181dd1455004e2378ba6801300243248009002600e400b8341001e01d41a182cb05f60b7c0a1802f056e02aa017c2b7005d00e6004864900260d04004800f002e004c008814305a600e41a1830706660b7c007807500e2122434380ee80e316fc00a80b90342077c22e8bc3113e05d444c40138012192400480130672036c17d801700e20afc01c82af005d004e19f80090c9201c415f8039055e003c00b82bb014e1a2c017815f01fe14842d58012805f))) (q (q (ReplayFast.packedGroup 6 0x344290803b09e60232034c2bf020e19f41a080ff0255015e0018145025100b620280450c5d002e001807f01de00b400882a5026e051403a800b057e01c46d786a7125a22ac1d48057118a062417087cd0fb226944e4828f017e042c1c283bb01d9002e001807f028a01d409b802d00220a94458800b0d4e24b40528057118a0624170897517e9002e001813701de00440548021067e04140a18095017201cc12d810300d20c9c005407f805a000c047811f0d42064c03882bf01e619f402a8341020e03fc091838502360c5404481ad034a01fc28f818b01be04cc0e387b2824715a418a81ad0309047e047802d00220a9400188b11b5e1a8449680a51156231410180d3062619c43518075023e0b8429381a918aa1c74392897301f6269439a87e9132a1f3c0e582c71182079c2ac87151bea1a5208fc02101c5023e17c867d000600b417c80110d421a8c03a833f0e9a102c1ca800d02b6039a016c08f071600b4094805681eb070c1a68142811f000c08f80f5011e0f3a07ac0f5079d047e07982bf0926019405b805b11d202d4485408f84fa0acc08f808f00ea10144c3800d0a42146c27984870d4224e405288c5062630b2047c38b011d03d600182f9023e03d433e827d0566048c19f800d080a0c34290851b0d4213cc24380a5185a24e2091c38b00ea1a8400440f580060e2c4c380f4823f00443f640f580ea023e3538008807303d427440038072000a014c02900c5000e352800301e61aa4355805712aa0e2c04789f080af015c004807481df0af4077400381e61aa43558955011e189c00180e6820b0044054811f02090486284825308a90316062811f9ab60822077c1ff01dd046604a80b91805044e0b288ae8203023c0804041808201d2001c2c30005044606583f481cb032c15280fd1afe0d6c348838f0891006635189548013002400c400581ca0012087c1ef0009039e0738004821b2edc00241078a620012054c0a90009007600e8004820b0e74002410182ae001207fccc5000903e63ed800481eb0fbc00240f3870e0012077c795000903b62fa800481c70f5c00240e183d6001206bc28b000903561dc800481a3342c00240cd998e0012064c5d30009031e6468004818b0d2c00240c18616001205ec303000902ee2e6800481730a9c00240b583c60012059c1e90009028e0048366813f176c00240958492001203bc3730009018e2a98004808b12dc00240418b2a0012019c4a5000900c6323800480530dac00240178b2e0012008c64b0009002629a800580c6002400880050fda0014020801180121a8400880310042005c5aa82af06660ea200bc01100620084004864f002e011403a867d16aa02940a6847901a600cc03b809503ee00a40498073055100ce069800f1056030c01989390126121c18c409580620044010867d014a034c23c8b55067e00243278017095e01dc0fb8093080a00d44c3852104f20e3427f831480ef003c473882b0b660f4c4c388ff0b060d6465789a303aa077420b8419098900460048011000a1fb40028011008300240078a38806711e412640118082004405280cd0062005c019809500ee011403a800f080a20ac53c800d071a00ec49c80c3144a05bc45540778062004401980a5002e12bc0228075080a29e41c68077014609640cb81190a420aa40bc4077880a29e42d9800f11ce20ac2578011012a029400b8b55115609f403b85770456148419f893909e60c34616407784fa12fc25a80cd08f200243278017118201dc3e687d90f9e07740ea89c9131a2854293876f02e2108c29e80b512f619b448d4095856e0292019c011014a033423c80090c9e005c019804501260adc12640338022029406684790012193c00b84b5097e011403a8093001e0adc0fc858306b21f7c41588e7195e0b7c09d89a30f9a1f643e78b5503ba075431d84190fd21b3c4c68a151156246c4ce833f1be6167c3c5830d17da1a52008c0090c9e00c435086a3002a01d406c809f056600cc02a8093002211d404a86628023005c2bf858300220904049409f82ce22aa04ac7d9139224444c84029804200a2049c09511f90016022800480670afc019407b83ca01ea041c2f1173635fa002c0090d4201d400780310106123c15f801500aa01c40de851f0682146c12081ad0816026413a8271000a01f41bb843d01c21ecc05d821b0c46092a041c00f00620024327801710a20adc04188ab04fa024c47f85830fbe1f344d2809f016624e41468147061a091c46240b3871200c424081bd0a5a02cc1c689528167003c2968c02813f00c400b800f10a20adc45580090c9e23fc3ef87d9139202cc3e68a9d134a160c028827d11ce14a404f893901fa0df4133828d0d261122059c2df1b12008204fc4810086027c63380d4813f09f400b82b70d7200c40df816b048d024e4c3800d1101020e0078031056e0024327801716aa0ae42978021037e25cc3e787df11fe10142138599130e0724006838d03fa13fc28e4077856e23bc23c85e680b30adc477403180620116351800880831a84004403180121a84018804100c601d405282b7002e0024327812d12e61f3c3ef8723132e0bb40ec800f11fe10140078017130e16cc0068b8511021484115859b125a13cc49c8177115500c600486a100c600c403a800f018100c60318041002e) (ReplayFast.packedGroup 6 0x9447a819b01b604244798143135604c4205815a804b0bbc33b80fd010635fc012818f0582053a00dc005026e22cc00d80238286102c086862d013a06ea00dc80905de036c47a8515002223ca00bc07500160024022804101ae102c0a1813f005d0026005801b002e1a8c00180090ca2001403a800f0d42024c2be8469008219f400a82bf00460d0416f83a91156148c186811d15461f340e789a51716086a004c6a300ea000c022804101ae002400a82bf015200dc083840b043601f40c840178d46005a00dc6a30035008602882031089006e0058075001e005c00d80208047003c0208068803701d43508003057e0d040208015012e017c0838489001e015400d851f01ce300c2818940802f005c03a80270006002c00780050082008c45886a111fe214445580cb03320882013c017001601d4007804100221a84428892d0032008e5988003064602ec08b40198006001400788ff056e2aec3ec89c90f9a26942be88e70ca2148c0238059179a075c16f849d067e05ac46240178032005a010c6a11271006600a80110031005e002801700a220fc23a801d8022211200bc01700161a84003c00300ea003c328800511fe21442be82b704a2000c022804101aa035c0548627020e0d4c1fc840b0732012c060821d05720cc413b82070496001c03e401780ea002c004c0d70816010403881c30042225c004400b8d5600c4005801500161a9403a8003000a0afc020834101160a8c1d7400b8052000c00b800511961944458800b12de15f433187d913921aa442881111155002e00188b1002e001446586510d4a25bc291857d0cc61f644e4800b0d5221445e6849d026e231200bc00b0842005c001800b0842001401186a911fe22ac00e8162804701d4006c02100820026004800c803b0b7c00640198006001415f8075008202a406a80450436356c0c84017800a0ae403a80410152035400680c1043600ac17b806701d20dd2006c005015201d4020802c8013000c0028021008a0354054820900ee0844039833100ce0872002c031000a000c01188510ca2002415b8017001a25542bd8011125a23040cb87d9139200ec0e080911155005e0118019001b008c00e800d10a10016008801d0926002400b82bf00ca1c5c07f800480471a9c03a86a10022000c0138023010e04c400e840500ba00240fa8987019a027c040852105520cea013c01d00f624aa011c0cf003b008c3548009002e019400e86a50d56255400182bf002a0d0c0c78061072d008e01386a910a224e44af882b0012004449684bb018629fc45580230ee5009e354803305721a9415680271336031c3d940338012214406582b7036a11f421f838b115609f4008892d09761a94355803307ea0bb4392875916122c4436689950f2603ec20b803f086201b403780530e96028a019c955001202a406a803306a61cac4c68a028013002401c8493002e0afc032805b016e071c47440398012015c4288063001a2554008892d006a22ac3518090806b000c15b86510af623043ec89c90a4e0b8446286a3026d00360018011080a261c01a892d001a034405d8521032a13ec2798039009224e4455827912e205da031c05d003203d202bc00900ae22c4031807f0d4e01d409882ef130e101405d809f0a42146c24386a1026e06541e68a0517be06a457c407f825201ee0088987080a003405d809f0a4204943ee406382520176022898680af1a84048403980060ae400b898701760c6a004c009002a00243548cf90006019415f80a0805f00bc04c4009801200a63528090801300a400588b10012000c2388651002e1aa441588e710a222ac46280d31b5e12745fa81a90d4a1aac38e8725127201d44d289950b7a2f8c01980b501661ecc01c80e70c4e043415180b0806701d400b810f0066004c073817b180500e600180ad17ea1c944ca871d0e6a2694161801302ba0c340a18079095a1fac04d84af03e60d8448b4033802e0c340a184830fd5002645880290016000c23886510042108400b80a900121aa442880d3006600e408c8c0301c208440318209047216bc1e38331046a0d4c03980bd01320e8c1d2839b02aa18a40c6807518ce15ec49c8415134500ce455882b0152005c0108057010a24e435586a500ea00cc0a1801280af034c238802100ae054c00180a901aa01141a98211041228342188331046201cc49c84af017a02641d2812080af0f240a980030152005c06a804504220cc412280bd04e603aa014c6a5026d002e0088a16801302a400b80950051000e0018009040203cc15c80f90192086a004c229000700c40014005816e03c2001c00500160044152800300ae24b445583a901b201741fa89730f9e051403a818900110176008892d020201d400481890fb22724445803b80ba2312016c04501890016008800b054a000c07986a1125a22ac1d480d9000a23fc23a802d05da0fd438e872512e61a8c54e86cb132a1f3c03a866300d2029407289390ad201ec00680d102b613ec205803b013101ee2b480f3020e0044496862f0c4e102c1ed80991806140c01d84af0a1a2dac2188455099e0d4c08a80c900c500ee2568bd702c2063c19f402d800a064c05480f30022041c02280d500f6038c2b48d5b06ea0bdc2774005802224b4079838b000a00240528075005a10144c382ed001a)) (q (ReplayFast.packedGroup 4 0x2724000800d05c200d41b789f7125a075c0e8819b133a24e400f837d01fa013a006c0030016194400480050042004405288b1006220ac47388ff115604dc6d782210f9a26943ec86cf118a16f40e18003061a050c03c829b013606dc02640018006002c00880a5006222c400288ff04421f644e487cd0e6a15f400481371b5e231445588e7105600840218955001a010400c82e10046041c1b789f70026075c0e88939015e00043de815880231a9c00480911162000c03a800b0012010400b800500421944021801b0afa198c3ec87cf1392004407b801d0336320c416889e803b000c328857d0cc61f344d2803d0fb227244d382ef003a20dc44a88a113ee032c1be828f052a190414081d706c9007600186510afa198c3e780f70fb22724121801c8027066c08480130fb900460018005004219442be8663008201d401180108043000c02188d303360082011c0050045004629187d913921f344d2803d00ea04dc1778025106e224c5fa8011113d009600180050fb227244c580db11a607440eb82ef051e04dc3e68113153a1cd42be8651004a0df4628883d0f720f34057815901ba10840988d6109e6172a012c0db05de00944238bf50022248a012c2ef0799006e00188b1001600240838005008620fc404889900a2006c053871d134a) (q (ReplayFast.packedGroup 3 0x240008007000600c41d4400380060afc543814306860b7c15d8daf059e0c340a880050af6003c00182bf0ca201ac055845d1546198c0e787cd1b760862003c00b00020024353800580820afc03a80230681000600480910006002c00880a5000a0024010865111620004003857b001a032c33187d913920fd4007c0311155003600180011162002c00880a5000a002401888ff04421f644e482890075001e00180011162002c00880a5000a00240108651012615f40658075000e198c00787d9115627241fa4001800622c40058011014a00140048021008600c409b882b11ce23fc45588c50afa08843e687d9134a) (ReplayFast.packedGroup 0 0x80150016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425679 : (runProg 6 (evenMask 217) (s2425679,get4 s2425679 0) p2425679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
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
  intro h26 h58 h60 h64 h80 h84 h88 h96 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2425679 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z952 84),Z2052,Z2833⟩,⟨⟨(R Z298 u69 69),Z4007,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 (R u26 Z1244 26) 57),Z2250,(R Z3183 u58 58)⟩,⟨⟨Z512,Z4113,Z512,Z512⟩,Z1536,Z2414,Z3449⟩,⟨Z695,Z1788,Z2659,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1021 84) u88 88),Z2117,Z2891⟩,⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1384,(R u37 Z2291 37),(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z545,Z4131,Z545,Z545⟩,(R u96 Z1583 96),(R (R Z2484 u80 80) u128 128),Z3566⟩,⟨(R u7 Z725 7),Z1856,(R u37 Z2708 37),Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1072 u69 69),Z2183,(R u57 Z2927 57)⟩,⟨⟨(R u26 Z443 26),Z4060,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1447,Z2348,Z3327⟩,⟨⟨(R Z597 u80 80),Z4149,(R Z597 u80 80),(R Z597 u80 80)⟩,(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),Z2560,Z3609⟩,⟨(R u1 Z821 1),(R u101 Z1895 101),Z2768,Z3830⟩⟩,⟨⟨⟨Z185,Z3969,Z185,Z185⟩,(R Z1126 u88 88),Z2225,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z470,Z4094,Z470,Z470⟩,(R u26 Z1505 26),Z2372,Z3388⟩,⟨Z641,Z1730,Z2618,Z3665⟩,⟨(R u84 Z891 84),(R u101 Z1938 101),Z2794,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3915,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z998 84),Z2056,Z2839⟩,⟨⟨(R u71 Z320 71),Z4011,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1251 57),Z2256,Z3204⟩,⟨⟨Z522,Z4117,Z522,Z522⟩,Z1546,Z2421,Z3483⟩,⟨(R Z699 u80 80),Z1817,Z2676,Z3752⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3932,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1025,Z2135,(R Z2908 u88 88)⟩,⟨⟨(R u71 Z367 71),Z4046,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1391 u89 89) u123 123),(R u101 Z2311 101),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z569,Z4135,Z569,Z569⟩,(R u96 Z1588 96),(R u57 Z2490 57),Z3572⟩,⟨(R u71 Z748 71),Z1865,Z2722,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3953,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1083,Z2195,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u26 Z450 26),Z4079,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1470,Z2356,Z3334⟩,⟨⟨Z605,Z4154,Z605,Z605⟩,(R u37 (R u1 Z1672 1) 37),(R Z2566 u58 58),Z3632⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),Z2773,Z3841⟩⟩,⟨⟨⟨Z247,Z3973,Z247,Z247⟩,(R u7 Z1146 7),(R u60 Z2231 60),(R u57 Z3111 57)⟩,⟨⟨Z481,Z4100,Z481,Z481⟩,Z1509,Z2376,Z3422⟩,⟨(R Z649 u69 69),Z1749,(R (R Z2642 u113 113) u123 123),Z3707⟩,⟨(R u84 Z906 84),(R u37 (R u7 Z1962 7) 37),Z2798,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1005 84),Z2060,Z2850⟩,⟨⟨(R u71 Z328 71),Z4016,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R u26 Z1312 26) u58 58),Z2264,(R u64 Z3221 64)⟩,⟨⟨Z529,Z4121,Z529,Z529⟩,Z1565,Z2432,Z3500⟩,⟨(R Z704 u80 80),Z1834,(R u84 Z2683 84),Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3938,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1050,(R Z2143 u58 58),(R u57 Z2919 57)⟩,⟨⟨(R u1 Z392 1),Z4052,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u26 Z1397 26),Z2330,Z3318⟩,⟨⟨Z580,Z4140,Z580,Z580⟩,Z1595,(R u57 Z2503 57),Z3578⟩,⟨Z759,Z1869,(R (R Z2748 u113 113) u125 125),Z3801⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3958,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1111,(R (R Z2217 u105 105) u123 123),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z455,Z4085,Z455,Z455⟩,Z1475,Z2362,Z3341⟩,⟨⟨(R Z623 u5 5),Z4160,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u101 (R u65 Z1698 65) 101),Z2586,Z3645⟩,⟨(R u26 Z869 26),(R u37 Z1911 37),Z2783,Z3860⟩⟩,⟨⟨⟨Z285,Z3978,Z285,Z285⟩,(R u71 Z1169 71),(R u60 Z2235 60),(R u57 Z3118 57)⟩,⟨⟨(R Z491 u90 90),Z4104,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u26 Z1519 26),Z2381,Z3430⟩,⟨Z662,Z1754,(R (R Z2646 u113 113) u123 123),Z3713⟩,⟨Z932,(R u101 (R u71 Z1988 71) 101),Z2802,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3924,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u84 Z1017 84) u88 88),(R u57 Z2074 57),Z2858⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4038,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1358,(R Z2275 u124 124),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z538,Z4125,Z538,Z538⟩,(R Z1578 u32 32),Z2457,Z3519⟩,⟨(R u7 Z716 7),Z1844,(R u84 Z2692 84),Z3774⟩⟩,⟨⟨⟨Z88,Z3944,Z88,Z88⟩,Z1056,Z2161,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z418 65),Z4056,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u96 (R u84 Z1425 84) 96),Z2341,Z3322⟩,⟨⟨(R Z593 u80 80),Z4145,(R Z593 u80 80),(R Z593 u80 80)⟩,(R u96 Z1633 96),Z2545,Z3593⟩,⟨(R Z783 u32 32),(R u37 (R Z1888 u5 5) 37),Z2760,Z3821⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3964,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1122,(R Z2221 u123 123),(R u57 Z3012 57)⟩,⟨⟨(R u26 Z459 26),Z4090,(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1497 u125 125),Z2368,Z3382⟩,⟨⟨Z629,Z4167,Z629,Z629⟩,Z1726,Z2601,Z3656⟩,⟨(R u26 Z882 26),(R u101 Z1934 101),Z2790,Z3864⟩⟩,⟨⟨⟨Z290,Z4003,Z290,Z290⟩,(R u71 Z1175 71),(R u60 Z2239 60),(R u64 Z3160 64)⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,(R u96 Z1529 96),Z2408,Z3439⟩,⟨Z678,Z1763,Z2650,Z3719⟩,⟨(R u84 Z945 84),Z2011,Z2807,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3908,(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,Z2053,Z2834⟩,⟨⟨(R u7 Z306 7),Z4008,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 (R u26 Z1245 26) 57),Z2251,(R u122 Z3201 122)⟩,⟨⟨Z515,Z4114,Z515,Z515⟩,(R u96 Z1540 96),Z2415,Z3454⟩,⟨Z696,Z1799,(R u60 Z2661 60),Z3737⟩⟩,⟨⟨⟨Z61,Z3929,Z61,Z61⟩,(R (R u84 Z1022 84) u88 88),Z2122,Z2897⟩,⟨⟨(R u7 Z343 7),Z4043,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1388 u89 89),(R u37 Z2294 37),(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z546,Z4132,Z546,Z546⟩,(R u96 Z1584 96),(R (R Z2485 u80 80) u128 128),Z3568⟩,⟨(R u71 Z742 71),Z1857,(R u37 Z2710 37),Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3950,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1073 u69 69),Z2191,(R u57 Z2928 57)⟩,⟨⟨Z444,Z4061,Z444,Z444⟩,Z1457,Z2349,Z3328⟩,⟨⟨(R Z598 u80 80),Z4151,(R Z598 u80 80),(R Z598 u80 80)⟩,(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R Z2562 u58 58),Z3610⟩,⟨(R u1 Z823 1),(R u101 Z1896 101),Z2770,Z3833⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3970,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1128 u88 88),(R u60 Z2226 60),(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨Z473,Z4095,Z473,Z473⟩,(R u26 Z1506 26),Z2373,Z3390⟩,⟨Z644,Z1732,Z2619,Z3666⟩,⟨(R u84 Z894 84),(R u101 Z1939 101),Z2795,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z999 84),Z2057,Z2841⟩,⟨⟨(R u71 Z321 71),Z4012,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1253 57),Z2258,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z523,Z4118,Z523,Z523⟩,(R Z1551 u90 90),Z2424,Z3488⟩,⟨(R Z700 u80 80),Z1818,(R u84 Z2677 84),Z3753⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3935,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1028,(R Z2138 u58 58),(R (R Z2909 u88 88) u128 128)⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z4048,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,(R Z1392 u123 123),(R u101 Z2317 101),(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z570,Z4136,Z570,Z570⟩,(R u96 Z1589 96),(R u57 Z2493 57),Z3574⟩,⟨(R u71 Z749 71),Z1866,(R u101 Z2729 101),Z3787⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,Z1094,Z2201,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u26 Z452 26),Z4080,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1471,Z2358,Z3335⟩,⟨⟨Z609,Z4156,Z609,Z609⟩,(R u37 (R u1 Z1677 1) 37),(R Z2567 u58 58),Z3633⟩,⟨(R u65 Z849 65),(R u101 (R Z1904 u69 69) 101),Z2777,Z3854⟩⟩,⟨⟨⟨Z261,Z3974,Z261,Z261⟩,(R u7 Z1148 7),Z2232,(R u57 Z3112 57)⟩,⟨⟨Z484,Z4101,Z484,Z484⟩,Z1510,Z2377,Z3424⟩,⟨(R Z651 u69 69),Z1750,(R Z2643 u113 113),Z3708⟩,⟨(R Z915 u90 90),(R u37 (R u7 Z1971 7) 37),Z2799,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3921,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1010 84),Z2061,Z2855⟩,⟨⟨(R u71 Z330 71),Z4034,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u26 Z1313 26) u58 58),Z2267,Z3231⟩,⟨⟨Z531,Z4122,Z531,Z531⟩,Z1566,Z2434,Z3501⟩,⟨(R u7 Z707 7),Z1839,Z2685,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3939,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1051,Z2154,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z398 1),Z4053,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u60 (R u26 Z1398 26) 60),Z2335,Z3319⟩,⟨⟨Z587,Z4141,Z587,Z587⟩,Z1597,Z2511,Z3579⟩,⟨Z769,Z1870,Z2753,Z3809⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3959,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1119,(R Z2218 u105 105),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u26 Z456 26),Z4086,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1487,Z2365,Z3351⟩,⟨⟨(R Z625 u5 5),Z4161,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1712,(R Z2590 u113 113),Z3651⟩,⟨Z871,(R u37 Z1913 37),Z2784,Z3861⟩⟩,⟨⟨⟨Z287,Z3979,Z287,Z287⟩,(R u71 Z1171 71),Z2236,(R u57 Z3123 57)⟩,⟨⟨(R Z492 u90 90),Z4105,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1520,Z2382,Z3432⟩,⟨Z668,Z1758,Z2647,Z3715⟩,⟨Z935,(R u101 (R u71 Z1997 71) 101),Z2804,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3925,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u84 Z1018 84) u88 88),(R u57 Z2076 57),Z2859⟩,⟨⟨Z334,Z4039,Z334,Z334⟩,Z1363,Z2276,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z540,Z4128,Z540,Z540⟩,(R u96 Z1580 96),Z2463,Z3531⟩,⟨(R u7 Z719 7),Z1848,(R Z2694 u124 124),Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3946,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1058,(R u122 Z2162 122),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z424 65),Z4057,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u96 Z1426 96),Z2342,Z3324⟩,⟨⟨(R Z594 u80 80),Z4146,(R Z594 u80 80),(R Z594 u80 80)⟩,(R u96 (R (R Z1653 u80 80) u88 88) 96),Z2548,Z3594⟩,⟨Z811,(R u101 Z1889 101),Z2762,Z3823⟩⟩,⟨⟨⟨Z182,Z3966,Z182,Z182⟩,(R Z1123 u88 88),(R (R Z2222 u105 105) u123 123),(R u57 Z3013 57)⟩,⟨⟨(R u26 Z460 26),Z4091,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R Z1498 u89 89) u125 125),Z2369,Z3384⟩,⟨Z631,Z1727,Z2604,Z3658⟩,⟨Z883,(R u101 Z1935 101),Z2791,Z3866⟩⟩,⟨⟨⟨Z293,Z4004,Z293,Z293⟩,(R Z1177 u88 88),(R u60 Z2240 60),(R u64 Z3161 64)⟩,⟨⟨Z499,Z4109,Z499,Z499⟩,(R u96 Z1530 96),Z2409,Z3443⟩,⟨Z683,Z1765,(R u60 Z2652 60),Z3721⟩,⟨(R u84 Z947 84),Z2048,Z2811,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3913,(R u65 Z21 65),(R u65 Z21 65)⟩,Z961,Z2054,Z2836⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4009,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1248 57),Z2253,(R u122 Z3202 122)⟩,⟨⟨Z519,Z4115,Z519,Z519⟩,(R u96 Z1541 96),Z2418,Z3456⟩,⟨Z697,Z1813,(R u60 Z2664 60),Z3745⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3930,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,Z2126,(R Z2906 u128 128)⟩,⟨⟨(R u71 Z361 71),Z4044,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1389 u89 89) u123 123),Z2299,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z547,Z4133,Z547,Z547⟩,(R u96 Z1585 96),(R (R Z2486 u80 80) u128 128),Z3569⟩,⟨(R u71 Z745 71),Z1859,(R u37 Z2712 37),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3951,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1075 u69 69),Z2193,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u26 Z446 26),Z4063,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1468,Z2353,Z3331⟩,⟨⟨Z599,Z4152,Z599,Z599⟩,Z1659,(R Z2563 u58 58),Z3613⟩,⟨Z833,(R u101 Z1898 101),Z2771,Z3835⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3971,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1129,Z2227,(R u57 Z3106 57)⟩,⟨⟨Z477,Z4096,Z477,Z477⟩,(R u26 Z1507 26),Z2374,Z3401⟩,⟨(R Z646 u69 69),Z1734,Z2639,Z3670⟩,⟨(R u84 Z902 84),(R u101 Z1940 101),Z2796,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3917,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1000 84),Z2058,Z2843⟩,⟨⟨(R u71 Z322 71),Z4013,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R u26 Z1310 26) u58 58),Z2260,Z3211⟩,⟨⟨Z525,Z4119,Z525,Z525⟩,Z1553,Z2427,Z3495⟩,⟨(R Z701 u80 80),Z1820,Z2679,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3936,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1032,(R Z2140 u58 58),(R (R Z2910 u88 88) u128 128)⟩,⟨⟨Z387,Z4049,Z387,Z387⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨Z571,Z4138,Z571,Z571⟩,Z1592,(R u57 Z2497 57),Z3575⟩,⟨(R u71 Z751 71),Z1867,(R u101 Z2736 101),Z3789⟩⟩,⟨⟨⟨Z156,Z3955,Z156,Z156⟩,Z1101,Z2203,(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨⟨Z453,Z4081,Z453,Z453⟩,Z1472,Z2359,Z3337⟩,⟨⟨Z611,Z4157,Z611,Z611⟩,(R u37 (R u1 Z1678 1) 37),Z2580,Z3635⟩,⟨(R (R Z859 u89 89) u113 113),Z1905,Z2780,Z3858⟩⟩,⟨⟨⟨Z264,Z3975,Z264,Z264⟩,(R u7 Z1149 7),(R u60 Z2233 60),(R u57 Z3116 57)⟩,⟨⟨(R Z489 u90 90),Z4102,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u26 Z1517 26),Z2378,Z3425⟩,⟨Z652,Z1752,(R (R Z2644 u113 113) u123 123),Z3710⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z2800,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3922,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1011 84),(R u57 Z2067 57),Z2856⟩,⟨⟨(R u71 Z331 71),Z4036,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R u26 Z1314 26) u58 58),(R Z2270 u124 124),Z3237⟩,⟨⟨Z532,Z4123,Z532,Z532⟩,Z1571,Z2435,Z3505⟩,⟨(R u7 Z710 7),Z1842,(R u84 Z2686 84),Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3941,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1053,(R u122 Z2155 122),(R u57 Z2921 57)⟩,⟨⟨Z410,Z4054,Z410,Z410⟩,(R u60 Z1404 60),Z2336,Z3320⟩,⟨⟨Z588,Z4142,Z588,Z588⟩,Z1598,Z2541,Z3589⟩,⟨Z771,(R u37 Z1883 37),Z2754,Z3810⟩⟩,⟨⟨⟨Z178,Z3961,Z178,Z178⟩,Z1120,(R (R Z2219 u105 105) u123 123),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u26 Z457 26),Z4088,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R Z1495 u89 89) u125 125),Z2366,Z3352⟩,⟨⟨Z626,Z4163,Z626,Z626⟩,Z1723,Z2594,Z3652⟩,⟨(R u26 Z873 26),(R u101 Z1932 101),Z2786,Z3862⟩⟩,⟨⟨⟨Z288,Z4000,Z288,Z288⟩,(R u71 Z1172 71),(R u60 Z2237 60),(R u57 Z3124 57)⟩,⟨⟨Z493,Z4106,Z493,Z493⟩,(R Z1524 u32 32),Z2404,Z3433⟩,⟨Z671,Z1760,Z2648,Z3716⟩,⟨(R Z938 u20 20),(R u101 (R u71 Z1999 71) 101),Z2805,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3926,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u84 Z1019 84) u88 88),(R u57 Z2080 57),Z2886⟩,⟨⟨(R u7 Z335 7),Z4040,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1364,(R u37 Z2278 37),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z541,Z4129,Z541,Z541⟩,(R u96 Z1581 96),Z2472,Z3563⟩,⟨(R u7 Z722 7),Z1849,Z2700,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1064,(R Z2165 u105 105),(R u57 Z2925 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4058,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u84 Z1428 84),Z2346,Z3325⟩,⟨⟨(R Z595 u80 80),Z4147,(R Z595 u80 80),(R Z595 u80 80)⟩,(R (R u96 (R Z1654 u88 88) 96) u128 128),Z2551,Z3596⟩,⟨(R u1 Z814 1),(R u101 Z1891 101),Z2765,Z3824⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3967,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1124 u88 88),Z2223,(R u57 Z3014 57)⟩,⟨⟨Z462,Z4092,Z462,Z462⟩,(R (R Z1499 u89 89) u125 125),Z2370,Z3385⟩,⟨Z632,Z1728,Z2615,Z3661⟩,⟨(R u26 Z884 26),(R u101 Z1936 101),Z2792,Z3868⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4005,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 (R u26 Z1239 26) 57),(R u60 Z2242 60),(R u64 Z3162 64)⟩,⟨⟨Z503,Z4110,Z503,Z503⟩,Z1534,Z2411,Z3445⟩,⟨Z685,Z1773,(R u60 Z2655 60),Z3722⟩,⟨(R u84 Z948 84),Z2049,Z2829,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3914,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,Z2055,Z2837⟩,⟨⟨(R u71 Z319 71),Z4010,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1250 57),Z2254,(R u122 Z3203 122)⟩,⟨⟨Z520,Z4116,Z520,Z520⟩,(R u96 Z1542 96),Z2420,Z3469⟩,⟨Z698,Z1814,Z2674,Z3746⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3931,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1024,Z2132,(R (R Z2907 u88 88) u128 128)⟩,⟨⟨(R u71 Z364 71),Z4045,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1390 u89 89) u123 123),(R u101 Z2304 101),(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z550,Z4134,Z550,Z550⟩,(R u96 Z1586 96),(R (R Z2487 u80 80) u128 128),Z3570⟩,⟨(R u71 Z746 71),Z1861,(R u37 Z2719 37),Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3952,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,Z2194,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z447,Z4064,Z447,Z447⟩,Z1469,Z2355,Z3333⟩,⟨⟨Z602,Z4153,Z602,Z602⟩,(R u37 (R u1 Z1666 1) 37),(R Z2565 u58 58),Z3620⟩,⟨(R u65 Z840 65),(R u101 Z1899 101),Z2772,Z3840⟩⟩,⟨⟨⟨Z189,Z3972,Z189,Z189⟩,(R u7 Z1141 7),(R u60 Z2229 60),(R u57 Z3110 57)⟩,⟨⟨Z479,Z4099,Z479,Z479⟩,Z1508,Z2375,Z3412⟩,⟨(R Z647 u69 69),Z1735,(R (R Z2641 u113 113) u123 123),Z3706⟩,⟨(R u84 Z903 84),(R u101 Z1941 101),Z2797,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3919,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1004 84),Z2059,Z2847⟩,⟨⟨(R u71 Z327 71),Z4015,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R u26 Z1311 26) u58 58),Z2262,(R u64 Z3219 64)⟩,⟨⟨Z526,Z4120,Z526,Z526⟩,Z1564,Z2430,Z3498⟩,⟨(R Z702 u80 80),Z1828,(R u84 Z2680 84),Z3755⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3937,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1046 u5 5),(R Z2141 u58 58),(R (R Z2911 u88 88) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4051,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1394,Z2329,Z3317⟩,⟨⟨Z572,Z4139,Z572,Z572⟩,Z1594,(R u57 Z2499 57),Z3577⟩,⟨(R Z754 u80 80),Z1868,(R u101 Z2742 101),Z3792⟩⟩,⟨⟨⟨Z159,Z3956,Z159,Z159⟩,Z1108,Z2214,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u26 Z454 26),Z4084,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1473,Z2361,Z3339⟩,⟨⟨(R Z621 u5 5),Z4158,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),(R u122 Z2585 122),Z3644⟩,⟨Z864,(R u37 Z1910 37),Z2781,Z3859⟩⟩,⟨⟨⟨Z267,Z3976,Z267,Z267⟩,(R u71 Z1167 71),Z2234,(R u57 Z3117 57)⟩,⟨⟨(R Z490 u90 90),Z4103,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u26 Z1518 26),Z2380,Z3428⟩,⟨Z659,Z1753,(R Z2645 u123 123),Z3712⟩,⟨Z928,(R u37 (R u7 Z1974 7) 37),Z2801,Z3890⟩⟩⟩,⟨⟨⟨⟨Z35,Z3923,Z35,Z35⟩,(R u84 Z1016 84),(R u57 Z2070 57),Z2857⟩,⟨⟨(R u71 Z332 71),Z4037,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1341,(R Z2273 u124 124),Z3257⟩,⟨⟨Z535,Z4124,Z535,Z535⟩,(R Z1577 u32 32),Z2439,Z3506⟩,⟨(R u7 Z713 7),Z1843,(R u84 Z2689 84),Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3943,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1054,(R u122 Z2159 122),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z415 65),Z4055,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u60 (R u26 Z1410 26) 60),Z2340,Z3321⟩,⟨⟨Z592,Z4143,Z592,Z592⟩,Z1605,Z2544,Z3591⟩,⟨(R Z782 u32 32),(R u37 Z1885 37),Z2758,Z3820⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3963,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1121,(R (R Z2220 u105 105) u123 123),(R u57 Z3010 57)⟩,⟨⟨Z458,Z4089,Z458,Z458⟩,(R (R Z1496 u89 89) u125 125),Z2367,Z3353⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,Z1724,Z2598,Z3653⟩,⟨(R u26 Z881 26),(R u101 Z1933 101),Z2788,Z3863⟩⟩,⟨⟨⟨Z289,Z4001,Z289,Z289⟩,(R u71 Z1174 71),Z2238,Z3158⟩,⟨⟨Z496,Z4107,Z496,Z496⟩,(R u96 Z1528 96),Z2406,Z3437⟩,⟨Z675,Z1761,(R u60 Z2649 60),Z3718⟩,⟨(R Z940 u20 20),(R u101 (R u71 Z2000 71) 101),Z2806,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3927,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1020 84),Z2086,Z2888⟩,⟨⟨(R u7 Z339 7),Z4041,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1365,(R u37 Z2285 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z544,Z4130,Z544,Z544⟩,(R u96 Z1582 96),(R Z2482 u128 128),Z3564⟩,⟨(R u7 Z723 7),Z1852,(R u37 Z2703 37),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1070 u69 69),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z440,Z4059,Z440,Z440⟩,(R u96 (R u84 Z1437 84) 96),Z2347,Z3326⟩,⟨⟨Z596,Z4148,Z596,Z596⟩,(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),Z2553,Z3601⟩,⟨(R u1 Z817 1),(R u101 Z1892 101),Z2766,Z3825⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3968,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1125 u88 88),Z2224,(R u57 Z3015 57)⟩,⟨⟨Z467,Z4093,Z467,Z467⟩,Z1500,Z2371,Z3386⟩,⟨Z635,Z1729,Z2616,Z3663⟩,⟨(R Z887 u20 20),(R u101 Z1937 101),Z2793,Z3874⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4006,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u26 Z1242 26) 57),(R u60 Z2243 60),Z3178⟩,⟨⟨Z509,Z4112,Z509,Z509⟩,Z1535,Z2412,Z3446⟩,⟨Z687,Z1787,(R u60 Z2658 60),Z3724⟩,⟨(R u84 Z950 84),Z2051,Z2830,Z3906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425679 ok2425679)
