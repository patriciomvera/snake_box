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
private def s2435538 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139650057355316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 59927477723149) (lf 1777753) (lf 68726792364093)) (node (node (lf 1433759) (lf 15301640271) (lf 1433759) (lf 1433759)) (lf 12416622745) (lf 139103322218653) (lf 3211559)) (node (lf 10268893333) (lf 1548473) (lf 1071984270166769830) (lf 3506535)) (node (lf 1351717) (lf 1925339) (lf 9298240007367613317292) (lf 94568200896536))) (node (node (node (lf 78582687194285503361908741) (lf 13087752250) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11745452199) (lf 6510288969) (lf 1040481)) (node (node (lf 82814444134824463330082835) (lf 139652204838996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33539064504349) (lf 140202833862871) (lf 3440955)) (node (lf 120409073868947) (lf 46734412128261) (lf 15638257893) (lf 3449251)) (node (lf 15369412773) (lf 663631) (lf 9372026984762365821102) (lf 139648178307096))) (node (node (node (lf 1368199) (lf 14227767363) (lf 1368199) (lf 1368199)) (lf 33538661720085) (lf 6376104027) (lf 3416479)) (node (node (lf 46732801155093) (lf 131956831289446) (lf 46732801155093) (lf 46732801155093)) (lf 139100906021021) (lf 15101305041) (lf 3260747)) (node (lf 8117414155484147122316) (lf 7896134315035445444742) (lf 1941613) (lf 10470088732)) (node (lf 12416508069) (lf 123709085524113) (lf 1007715) (lf 138548935098396))) (node (node (node (lf 42334217805837) (lf 13422420040) (lf 42334217805837) (lf 42334217805837)) (lf 104465954168998) (lf 53332555767837) (lf 3162391)) (node (lf 84023517546408279781031942) (lf 12819325087) (lf 13134568226422340206628) (lf 3211615)) (node (lf 1843359) (lf 7969930299079227113608) (lf 139104127639781) (lf 14228185172)) (node (lf 32438613270563) (lf 12544200349672429617172) (lf 974903) (lf 138550008840236)))) (node (node (node (node (lf 1597573) (lf 109963377180726) (lf 1597573) (lf 1597573)) (lf 130304812884139) (lf 48934106603545) (lf 16980353213)) (node (node (lf 1187857) (lf 16107044943) (lf 1187857) (lf 1187857)) (lf 94905178124558541550665770) (lf 9298167940976811344076) (lf 3391797)) (node (lf 14563877001) (lf 581699) (lf 1908841) (lf 3178861)) (node (lf 29140078338053) (lf 7315497029) (lf 61030076833839) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 116560715481146) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 123709622509781) (lf 1729451534465237088)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 68723570860061) (lf 140202699612319) (lf 3547567)) (node (lf 15944730714125) (lf 117111747322053) (lf 132506789388489) (lf 3187075)) (node (lf 30239724199971) (lf 1712335) (lf 132507192107241) (lf 102265050841116))) (node (node (node (lf 40133852274697) (lf 15033172035) (lf 40133852274697) (lf 40133852274697)) (lf 11363464594523139899412) (lf 104576584825608357357961242) (lf 3547567)) (node (node (lf 99516339626131) (lf 139654083887216) (lf 99516339626131) (lf 99516339626131)) (lf 12684992669) (lf 7181475939) (lf 3391829)) (node (lf 1302679) (lf 48933166964805) (lf 68727060930661) (lf 12080701492)) (node (lf 12416491657) (lf 5839167571) (lf 811059) (lf 102266124582956))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (lf 1515577) (lf 68725718491165) (lf 3408153)) (node (lf 118209782161559) (lf 17114325175) (lf 130307766132901) (lf 3490145)) (node (lf 1843357) (lf 8560262142083443753096) (lf 132507057823949) (lf 15033491552)) (node (lf 129204361732267) (lf 47834326425623) (lf 7986798647) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 1062944631225090188) (lf 48934106505241) (lf 8523604031)) (node (node (lf 1187981) (lf 17046683727) (lf 1187981) (lf 1187981)) (lf 105016045559979) (lf 9298167940976408625308) (lf 3522869)) (node (lf 32437539397651) (lf 1630403) (lf 7584161895) (lf 3359091)) (node (lf 10773348923200854310916) (lf 14832771277) (lf 132507192090799) (lf 13892780056))) (node (node (node (lf 13221798021) (lf 126456320278586) (lf 13221798021) (lf 13221798021)) (lf 3959857203) (lf 119311441666201) (lf 3219847)) (node (node (lf 29139004465171) (lf 126458870415456) (lf 29139004465171) (lf 29139004465171)) (lf 68723570745373) (lf 1843297) (lf 3211591)) (node (lf 10478164998020038606868) (lf 125908377182341) (lf 1925227) (lf 3441021)) (node (lf 10847144907794593103878) (lf 1712209) (lf 1085498367919587536) (lf 10469629980))) (node (node (node (lf 110511187370117) (lf 15435874371) (lf 110511187370117) (lf 110511187370117)) (lf 846777897163456660) (lf 122060556427418) (lf 3195149)) (node (lf 1237015) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3539285)) (node (lf 12819095707) (lf 99135754527527676485877828) (lf 68726792429645) (lf 12483354682)) (node (lf 127555698213028) (lf 5839151123) (lf 2072789) (lf 11543371820))) (node (node (node (lf 647215) (lf 138551887888456) (lf 647215) (lf 647215)) (lf 3825639449) (lf 123709890977949) (lf 3195163)) (node (lf 6715326495144419672198) (lf 140200551866551) (lf 61029942616103) (lf 3391845)) (node (lf 1843345) (lf 876623) (lf 132507057627309) (lf 15436144742)) (node (lf 837765199746654370) (lf 103367511432038939215052822) (lf 8389615675) (lf 13893009460)))) (node (node (node (node (lf 4630585349) (lf 131953610063926) (lf 4630585349) (lf 4630585349)) (lf 3154468903) (lf 53332287332377) (lf 17114579134)) (node (node (lf 1712273) (lf 125358553464916) (lf 1712273) (lf 1712273)) (lf 103366643761306) (lf 105785658223678075989245982) (lf 3506487)) (node (lf 102815008792731) (lf 55531042054213) (lf 7047258185) (lf 3252619)) (node (lf 12148121765) (lf 13758931085) (lf 140203773485287) (lf 125354526933016))) (node (node (node (lf 319495) (lf 13422362691) (lf 319495) (lf 319495)) (lf 3691405331) (lf 123709622395033) (lf 3293443)) (node (node (lf 29139004497941) (lf 126459138850916) (lf 29139004497941) (lf 29139004497941)) (lf 12685107357) (lf 15101321433) (lf 3457353)) (node (lf 10537361549) (lf 56630687899719) (lf 16040960235) (lf 3277185)) (node (lf 12282355879) (lf 132505178579145) (lf 1007735) (lf 123155772080156))) (node (node (node (lf 13490135177) (lf 16912449603) (lf 13490135177) (lf 13490135177)) (lf 93696104730989123407855638) (lf 51133398294557) (lf 3260687)) (node (lf 47832447000599) (lf 34638576148511) (lf 55531981545509) (lf 3490135)) (node (lf 1302685) (lf 128107668906183) (lf 110016824881924623630434348) (lf 13422878792)) (node (lf 127555698196616) (lf 51132995510293) (lf 1745077) (lf 123156845821996))) (node (node (node (lf 1433745) (lf 14362001487) (lf 1433745) (lf 1433745)) (lf 1515703) (lf 139103322218709) (lf 3522845)) (node (lf 10330573028832560988180) (lf 140200551833759) (lf 108203214755541699262988326) (lf 3539301)) (node (lf 87650737709102135901454371) (lf 1925325) (lf 139104127393965) (lf 16912539772)) (node (lf 1417261) (lf 122060287959190) (lf 8255266875) (lf 125356405981236))))) (node (node (node (node (node (lf 1106053) (lf 102266795671606) (lf 1106053) (lf 1106053)) (lf 90673421238059478307651596) (lf 53332287348821) (lf 14020088513050138345532)) (node (node (lf 1695903) (lf 15302516836) (lf 1695903) (lf 1695903)) (lf 12416622745) (lf 139103053717709) (lf 3309863)) (node (lf 10268893321) (lf 12752224440) (lf 127558852591782) (lf 3539303)) (node (lf 29140078338083) (lf 1053962173398220994) (lf 1957999) (lf 98966247473176))) (node (node (node (lf 9463472261) (lf 109963645616186) (lf 9463472261) (lf 9463472261)) (lf 12819226795) (lf 53332287234073) (lf 1024113)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 68723570860085) (lf 140202833862815) (lf 3522875)) (node (lf 837756402579759250) (lf 55531042021381) (lf 132506789404873) (lf 3473785)) (node (lf 15369281669) (lf 647239) (lf 9372026984762097385646) (lf 94568469331996))) (node (node (node (lf 1630343) (lf 14228676692) (lf 1630343) (lf 1630343)) (lf 11363464596172608782372) (lf 6241869851) (lf 3449251)) (node (node (lf 46731190509573) (lf 138553901154406) (lf 46731190509573) (lf 46731190509573)) (lf 12685058221) (lf 15101272273) (lf 3342667)) (node (lf 2080595991) (lf 8486430125394151096454) (lf 62129722712165) (lf 11543085063)) (node (lf 11208532105) (lf 132505178546321) (lf 1007699) (lf 139648446742556))) (node (node (node (lf 9887797121270329483268) (lf 13893173320) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 104465954168982) (lf 68725718556749) (lf 3211543)) (node (lf 100615582834835) (lf 17114325179) (lf 13134550210374361710628) (lf 3277151)) (node (lf 1286297) (lf 8560226109437932765320) (lf 130307900350637) (lf 14362001415)) (node (lf 58827831877675) (lf 990910679573102740) (lf 8523800679) (lf 139649520484396)))) (node (node (node (node (lf 1204359) (lf 12214460470) (lf 1204359) (lf 1204359)) (lf 130304812884133) (lf 6510288983) (lf 139104127525053)) (node (node (lf 1140957193) (lf 16107823216) (lf 1140957193) (lf 1140957193)) (lf 94905178124558541550665754) (lf 8265136760400524181660) (lf 3424565)) (node (lf 7969822186296669536392) (lf 680003) (lf 62129454243941) (lf 3211631)) (node (lf 55528894341157) (lf 7315628109) (lf 110620845065368920025317422) (lf 13087473688))) (node (node (node (lf 10000375941) (lf 117660227125306) (lf 10000375941) (lf 10000375941)) (lf 16040583343) (lf 119311441764553) (lf 3162371)) (node (node (lf 15944596496403) (lf 138552827412566) (lf 15944596496403) (lf 15944596496403)) (lf 33538661785629) (lf 140202699579551) (lf 3178821)) (node (lf 51129237069845) (lf 125907840344261) (lf 16175145189) (lf 3219847)) (node (lf 56628540137507) (lf 1695943) (lf 132507192107217) (lf 10469531676))) (node (node (node (lf 9739988966106397196292) (lf 15033983072) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11363464596172608667668) (lf 14967087323) (lf 3383707)) (node (node (lf 99516339658901) (lf 139654889193596) (lf 99516339658901) (lf 99516339658901)) (lf 16980091053) (lf 6778806307) (lf 3424597)) (node (lf 1564831) (lf 40136939708425) (lf 62129722662989) (lf 12214255623)) (node (lf 15637880997) (lf 6107603027) (lf 679987) (lf 11543273516))) (node (node (node (lf 918820095555379332) (lf 125357748158536) (lf 918820095555379332) (lf 918820095555379332)) (lf 31339772813337) (lf 105181121531399715726917660) (lf 3473689)) (node (lf 100615985488019) (lf 17114325167) (lf 130307497435301) (lf 3514795)) (node (lf 1253521) (lf 647245) (lf 132507057823917) (lf 15301640199)) (node (lf 102815948431523) (lf 103367511432038939215151174) (lf 7986667575) (lf 13087703092)))) (node (node (node (node (lf 1597603) (lf 123157516910646) (lf 1597603) (lf 1597603)) (lf 1062952877763674252) (lf 5973401625) (lf 115457101795695841518534718)) (node (node (lf 14026940557) (lf 17047347326) (lf 14026940557) (lf 14026940557)) (lf 104466222637226) (lf 1826911) (lf 3359031)) (node (lf 50031738724379) (lf 1613893) (lf 7047274569) (lf 3391859)) (node (lf 11611185315) (lf 15906513101) (lf 140203907735783) (lf 116558433779736))) (node (node (node (lf 1105927) (lf 131953878499386) (lf 1105927) (lf 1105927)) (lf 3557187619) (lf 123709622493385) (lf 3227907)) (node (node (lf 46731190509587) (lf 131956428636256) (lf 46731190509587) (lf 46731190509587)) (lf 11658900734477227884572) (lf 12986944728738600517712) (lf 3342663)) (node (lf 85837127663780156267462668) (lf 7822338331541218279556) (lf 8255283307) (lf 3539325)) (node (lf 11745419427) (lf 53331750395977) (lf 132507124990160) (lf 13892812828))) (node (node (node (lf 13490004101) (lf 15436636262) (lf 13490004101) (lf 13490004101)) (lf 1499191) (lf 1810525) (lf 3162383)) (node (lf 30238247673875) (lf 9298010295745849426076) (lf 1876069) (lf 3359063)) (node (lf 14966579355) (lf 99135754527523827993837576) (lf 68726792429613) (lf 1105987)) (node (lf 127554490237064) (lf 1744981) (lf 2072757) (lf 13892943916))) (node (node (node (lf 9961593105864873607174) (lf 139651399532616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12416639157) (lf 139103053766869) (lf 3244315)) (node (lf 7895918115861830975622) (lf 140200551866543) (lf 56631493189671) (lf 3424613)) (node (lf 1008893188419813520) (lf 12175328519692063703106) (lf 139104127590605) (lf 16107044871)) (node (lf 1053937981860438178) (lf 122610110881991) (lf 8523833451) (lf 116560312827956)))) (node (node (node (node (lf 2483200005) (lf 138550679928886) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 5973385289) (lf 140203706269886)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (lf 104466155389082) (lf 123710025195735) (lf 3522871)) (node (lf 102814874558611) (lf 46734143692805) (lf 7584161865) (lf 3375481)) (node (lf 11611185285) (lf 15906611405) (lf 140203773485231) (lf 126454038577176))) (node (node (node (lf 581639) (lf 13423370312) (lf 581639) (lf 581639)) (lf 3959840803) (lf 977398781112287384) (lf 3318163)) (node (node (lf 46731190542357) (lf 131956697071716) (lf 46731190542357) (lf 46731190542357)) (lf 16980091067) (lf 15101321425) (lf 3490121)) (node (lf 14832345243) (lf 98530627489893313900199942) (lf 15906726059) (lf 10200743943)) (node (lf 15503581351) (lf 132506252353741) (lf 974947) (lf 125354795368476))) (node (node (node (lf 7379382255801213173892) (lf 16913031292) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 93696104703966975552176150) (lf 68725718605853) (lf 3326223)) (node (lf 47832446984211) (lf 69823216705591) (lf 59930430971973) (lf 3539287)) (node (lf 15100797085) (lf 114912455598217) (lf 132507057873125) (lf 647175)) (node (lf 1400875) (lf 12544200349672429731908) (lf 1040503) (lf 125355869110316))) (node (node (node (lf 1695889) (lf 14362992726) (lf 1695889) (lf 1695889)) (lf 12416639129) (lf 123709890928797) (lf 3522851)) (node (lf 84628054252196339615170568) (lf 9371806279240076607646) (lf 108203214782563847118569510) (lf 3359079)) (node (lf 11208532131) (lf 1794255) (lf 9298240007368016167116) (lf 17046683655)) (node (lf 59926403964965) (lf 118761685827734) (lf 8255135803) (lf 126455917625396))))) (node (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (lf 90673421238057828838834188) (lf 48934106603593) (lf 16980484317)) (node (node (lf 1695919) (lf 15435874383) (lf 1695919) (lf 1695919)) (lf 1515673) (lf 139103053717661) (lf 3522861)) (node (lf 14563877015) (lf 1597507) (lf 1071984270166769830) (lf 3359083)) (node (lf 55528357404707) (lf 1679437) (lf 62129856929895) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 12482895930) (lf 10000343173) (lf 10000343173)) (lf 16040452267) (lf 6510288921) (lf 1024097)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (lf 33539064438813) (lf 140202699612375) (lf 3244349)) (node (lf 981871590655615122) (lf 97926090784102505085681668) (lf 16175145191) (lf 3506553)) (node (lf 8412526040113556504708) (lf 778319) (lf 9372022478413690945710) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 11363464596172608782356) (lf 6376087579) (lf 3514795)) (node (node (lf 46732801187861) (lf 139653412798566) (lf 46732801187861) (lf 46732801187861)) (lf 12685058205) (lf 1013431976714764496) (lf 3440973)) (node (lf 4228112407) (lf 8486466157489704943750) (lf 59930565189677) (lf 11543830572)) (node (lf 15637733541) (lf 132506252353681) (lf 1007667) (lf 98967589650476))) (node (node (node (lf 95118293082253) (lf 116561655005256) (lf 95118293082253) (lf 95118293082253)) (lf 101167352037526) (lf 51132995575837) (lf 3293463)) (node (lf 118207768879251) (lf 12819292335) (lf 13134568224772871192612) (lf 3293535)) (node (lf 1286289) (lf 8560262138234951729288) (lf 139104127639725) (lf 14362402902)) (node (lf 96218878664867) (lf 1761367) (lf 8523800631) (lf 100067638165556)))) (node (node (node (node (lf 1335431) (lf 13893025846) (lf 1335431) (lf 1335431)) (lf 846771849111306380) (lf 53332287348761) (lf 139104060407996)) (node (node (lf 3288473609) (lf 16912449615) (lf 3288473609) (lf 3288473609)) (lf 94905178115550791936065562) (lf 9298167940976811344028) (lf 3473717)) (node (lf 1269787) (lf 811075) (lf 7047274597) (lf 3285391)) (node (lf 55528357404677) (lf 100344827939109294114897932) (lf 132507192090855) (lf 109961363914776))) (node (node (node (lf 13221601413) (lf 123157785346106) (lf 13221601413) (lf 13221601413)) (lf 1071961176664260774) (lf 119311441764505) (lf 3187075)) (node (node (lf 29138736029715) (lf 139652339056726) (lf 29138736029715) (lf 29138736029715)) (lf 68723570810925) (lf 8265145767599913156766) (lf 3195205)) (node (lf 51131384569883) (lf 117111478853765) (lf 15638241481) (lf 3391869)) (node (lf 56628540203047) (lf 1827023) (lf 132507057856721) (lf 13087506460))) (node (node (node (lf 9740205138888510980100) (lf 15301640259) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12685058213) (lf 14832853147) (lf 3178761)) (node (lf 99516339626117) (lf 16980091037) (lf 7181492323) (lf 3473749)) (node (lf 1826975) (lf 57729259986953) (lf 62129722662957) (lf 12214919222)) (node (lf 15637880969) (lf 5704933395) (lf 13651140118577370775602) (lf 13087637548))) (node (node (node (lf 647185) (lf 126457259802696) (lf 647185) (lf 647185)) (lf 3825655861) (lf 123709890978005) (lf 3490073)) (node (lf 118209782145171) (lf 17114325151) (lf 1062977070777794724) (lf 3228003)) (node (lf 15100747921) (lf 745549) (lf 139104396091597) (lf 15301927012)) (node (lf 129205167038635) (lf 103367511432038939215151126) (lf 1693418338057388088) (lf 109963242962996)))) (node (node (node (node (lf 873787397950718084) (lf 125356540198966) (lf 873787397950718084) (lf 873787397950718084)) (lf 1062952877763625100) (lf 53332287332425) (lf 17114710238)) (node (node (lf 1187977) (lf 117661971955796) (lf 1187977) (lf 1187977)) (lf 104466222637210) (lf 105784551419033653416149022) (lf 3408183)) (node (lf 10404368998033204142098) (lf 46734412161093) (lf 7584161893) (lf 3424627)) (node (lf 12148056227) (lf 14027432077) (lf 132507192058031) (lf 117657945423896))) (node (node (node (lf 73735) (lf 138550948364346) (lf 73735) (lf 73735)) (lf 3557187603) (lf 123709622493337) (lf 3252619)) (node (node (lf 46732801122323) (lf 138553498501216) (lf 46732801122323) (lf 46732801122323)) (lf 12685107381) (lf 123710025212113) (lf 3375433)) (node (lf 10478164998020038557708) (lf 8412670172895966150788) (lf 7181459499) (lf 3359103)) (node (lf 12282290339) (lf 53331750363153) (lf 132507124957392) (lf 116558702215196))) (node (node (node (lf 10268844169) (lf 16107044931) (lf 10268844169) (lf 10268844169)) (lf 34638307581975) (lf 53332555817045) (lf 3211535)) (node (lf 47830433718291) (lf 1564735) (lf 57731139264581) (lf 3408215)) (node (lf 14966579351) (lf 99135754527527676485877768) (lf 59930162339885) (lf 1597575)) (node (lf 1044936279761125512) (lf 51132995625029) (lf 1876181) (lf 116559775957036))) (node (node (node (lf 1187975) (lf 14227767375) (lf 1187975) (lf 1187975)) (lf 12416639157) (lf 139103053766813) (lf 3277083)) (node (lf 1253401) (lf 140200551866527) (lf 108203214782563847118798918) (lf 3457381)) (node (lf 2617548835) (lf 1695949) (lf 139104127590573) (lf 16107233392)) (node (lf 1053944579064430763) (lf 122060287959238) (lf 8523833435) (lf 117659824472116)))) (node (node (node (node (lf 4630683653) (lf 139650191573046) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 48933972287513) (lf 1040509)) (node (node (lf 1543675923) (lf 131955623329876) (lf 1543675923) (lf 1543675923)) (lf 1548349) (lf 140202833862875) (lf 3359035)) (node (lf 120407060603027) (lf 55530236715013) (lf 132506789404901) (lf 3408249)) (node (lf 15369347237) (lf 14832738445) (lf 140203773452463) (lf 131951596797976))) (node (node (node (lf 1122439) (lf 647235) (lf 1122439) (lf 1122439)) (lf 3959840787) (lf 1008925627771322520) (lf 3326211)) (node (node (lf 29138736029701) (lf 138553766936676) (lf 29138736029701) (lf 29138736029701)) (lf 103916399599773) (lf 123709890961617) (lf 3195211)) (node (lf 10537312397) (lf 98531217785703672605851654) (lf 16040943787) (lf 10201653272)) (node (lf 15503646887) (lf 132505178579089) (lf 974931) (lf 126454307012636))) (node (node (node (lf 24740957921293) (lf 17046683715) (lf 24740957921293) (lf 24740957921293)) (lf 105015642742935) (lf 53332555767885) (lf 3358995)) (node (lf 47832447049751) (lf 12819325111) (lf 59930162274341) (lf 3359067)) (node (lf 1302681) (lf 119310502109321) (lf 139104396091627) (lf 1105999)) (node (lf 32438747504683) (lf 12544200349672429731860) (lf 974951) (lf 126455380754476))) (node (node (node (lf 1302663) (lf 15033172047) (lf 1302663) (lf 1302663)) (lf 12416639129) (lf 139103322218701) (lf 3178789)) (node (lf 10330573028832560988168) (lf 1564861) (lf 130857454854342) (lf 3408231)) (node (lf 11476967587) (lf 1925327) (lf 9298240007368016167084) (lf 17046757502)) (node (lf 59927477723173) (lf 999917878962077846) (lf 2072701) (lf 131953475846196))))) (node (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (lf 130303739125925) (lf 5973401685) (lf 16980484285)) (node (node (lf 927837191354318982) (lf 15436734566) (lf 927837191354318982) (lf 927837191354318982)) (lf 1531963) (lf 139103053652125) (lf 3375413)) (node (lf 10268876937) (lf 565315) (lf 130857387475110) (lf 3441003)) (node (lf 55528894275619) (lf 6241755205) (lf 69826572574823) (lf 102264782405656))) (node (node (node (lf 11074084997) (lf 13893058618) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 5973286937) (lf 925793)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 68723570860077) (lf 122610245099679) (lf 3309885)) (node (lf 1286173) (lf 97926681079912863791333380) (lf 15638257865) (lf 3539321)) (node (lf 1368103) (lf 909391) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 40133852209157) (lf 14362894422) (lf 40133852209157) (lf 40133852209157)) (lf 11363446580124630417428) (lf 6107586587) (lf 3522821)) (node (node (lf 46732801122309) (lf 138554572243056) (lf 46732801122309) (lf 46732801122309)) (lf 16980091061) (lf 6913040483) (lf 3375445)) (node (lf 1302683) (lf 1646665) (lf 68726792478765) (lf 12080021511)) (node (lf 15637880999) (lf 8265082710607389065360) (lf 811091) (lf 100067101294636))) (node (node (node (lf 112711552868493) (lf 117661166649416) (lf 112711552868493) (lf 112711552868493)) (lf 104465886920854) (lf 68725718556701) (lf 3375385)) (node (lf 100615985504407) (lf 12819292319) (lf 13134568226422339960868) (lf 3318163)) (node (lf 15100780689) (lf 8560262142083443769480) (lf 139104396091621) (lf 15033171975)) (node (lf 102816082665643) (lf 52232641470487) (lf 7986798679) (lf 102266661453876)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (lf 1062952877763674276) (lf 5973401673) (lf 2089087)) (node (node (lf 5435957257) (lf 16913129596) (lf 5435957257) (lf 5435957257)) (lf 94905178124557991190806554) (lf 9298154428528259072156) (lf 3506485)) (node (lf 32437673631771) (lf 1614019) (lf 57731273498697) (lf 3482023)) (node (lf 55528894275589) (lf 14027432133) (lf 140203907735787) (lf 10201194520))) (node (node (node (lf 11074183301) (lf 125356808634426) (lf 11074183301) (lf 11074183301)) (lf 3691421747) (lf 123709622509769) (lf 3195139)) (node (node (lf 46730922074131) (lf 125359358771296) (lf 46730922074131) (lf 46730922074131)) (lf 68723570810909) (lf 9371954918371161129118) (lf 3227973)) (node (lf 10478164980977407000588) (lf 125907571875973) (lf 16175145161) (lf 3416479)) (node (lf 10846928735012479320070) (lf 1958095) (lf 132507124990184) (lf 109961632350236))) (node (node (node (lf 9731907717) (lf 15302418532) (lf 9731907717) (lf 9731907717)) (lf 12685058197) (lf 14967070875) (lf 3211529)) (node (lf 7822122132367603810436) (lf 103915996946589) (lf 6913024035) (lf 3490133)) (node (lf 10671579287) (lf 57729259970569) (lf 68727060930605) (lf 12482723847)) (node (lf 101166211170440) (lf 6107619411) (lf 2072805) (lf 109962706092076))) (node (node (node (lf 647199) (lf 131954818023496) (lf 647199) (lf 647199)) (lf 3825655833) (lf 139103322218715) (lf 3522841)) (node (lf 118209782210711) (lf 105015911309487) (lf 1892455) (lf 3375461)) (node (lf 1843353) (lf 745551) (lf 139104396091565) (lf 15435874311)) (node (lf 129205167055019) (lf 103367511405016791359471638) (lf 8523849851) (lf 12080242740)))) (node (node (node (node (lf 2483101701) (lf 126456051843126) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 6510288981) (lf 17114710206)) (node (node (lf 14026940553) (lf 123159530176596) (lf 14026940553) (lf 14026940553)) (lf 855787295844155546) (lf 105785658228184424664121374) (lf 3473719)) (node (lf 10404369013426501148690) (lf 55530505183301) (lf 62129454227529) (lf 3506547)) (node (lf 15369281699) (lf 15906480325) (lf 140203907735727) (lf 123155503644696))) (node (node (node (lf 188423) (lf 139650460008506) (lf 188423) (lf 188423)) (lf 3959873587) (lf 119311307448473) (lf 3285391)) (node (node (lf 15944596496389) (lf 139653010145376) (lf 15944596496389) (lf 15944596496389)) (lf 12685107373) (lf 15101321437) (lf 3408201)) (node (lf 10537361557) (lf 1630279) (lf 109412288176133265261609002) (lf 3383707)) (node (lf 15503515811) (lf 123709085556937) (lf 132506990739664) (lf 117658213859356))) (node (node (node (lf 13490069641) (lf 16107724912) (lf 13490069641) (lf 13490069641)) (lf 93696104730989123407855654) (lf 68725718605909) (lf 3244303)) (node (lf 30238650343447) (lf 34638576148527) (lf 57731139264549) (lf 3473751)) (node (lf 14966841503) (lf 99135754527527676485861384) (lf 68726792233005) (lf 13422362631)) (node (lf 127555698213000) (lf 46734814781461) (lf 1876149) (lf 117659287601196))) (node (node (node (lf 1302673) (lf 14228774996) (lf 1302673) (lf 1302673)) (lf 101717107974297) (lf 123709890928845) (lf 3490077)) (node (lf 10330573011789929414664) (lf 140200551833775) (lf 108203214782563847118798886) (lf 3506533)) (node (lf 2886000675) (lf 1794253) (lf 130307497500845) (lf 16912449543)) (node (lf 1053944579064422562) (lf 999917878962077846) (lf 8523833403) (lf 123157382692916)))) (node (node (node (node (lf 4630814725) (lf 12482797626) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 5973385241) (lf 1040497)) (node (node (lf 1812127763) (lf 138552693194836) (lf 1812127763) (lf 1812127763)) (lf 33539064504365) (lf 123710025195679) (lf 3391803)) (node (lf 120409073885339) (lf 55531042086981) (lf 128108608659657) (lf 3424633)) (node (lf 12148056197) (lf 15906480269) (lf 8855513644349823500462) (lf 138548666662936))) (node (node (node (lf 1237127) (lf 1597519) (lf 1237127) (lf 1237127)) (lf 1482805) (lf 1794139) (lf 3350935)) (node (node (lf 46730922074117) (lf 139653278580836) (lf 46730922074117) (lf 46730922074117)) (lf 139100906021037) (lf 15101305049) (lf 3244363)) (node (lf 14832345229) (lf 127008023060679) (lf 130857723322538) (lf 10469212167)) (node (lf 8486322024707295297670) (lf 132506252353737) (lf 974899) (lf 131951865233436))) (node (node (node (lf 24740957888517) (lf 17047249022) (lf 24740957888517) (lf 24740957888517)) (lf 855785096552431766) (lf 68725987057749) (lf 3522835)) (node (lf 84023517438318590189256710) (lf 12819325103) (lf 13134568226422340206660) (lf 3277149)) (node (lf 15100797081) (lf 8560262142083443769540) (lf 132507057873069) (lf 1695879)) (node (lf 58827026571307) (lf 12544182333624451366932) (lf 974935) (lf 131952938975276))) (node (node (node (lf 1433735) (lf 15034081376) (lf 1433735) (lf 1433735)) (lf 1515701) (lf 123709890863261) (lf 3162407)) (node (lf 10330573028832560971784) (lf 1564857) (lf 130857454854310) (lf 3457383)) (node (lf 11476983971) (lf 1794243) (lf 9298226494919463764140) (lf 85772107743256)) (node (lf 59926403915789) (lf 122060220711062) (lf 8389615677) (lf 138550545711156))))))
set_option maxRecDepth 524288 in
private def p2435538 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc6428b84e693e303144f7c46113d527b627185c707bd27ae20a89e693d30c644a049e786320f824f2c5dd1189278e06083de93c3177420d89df8a2617b24eec27d04c5276e1dc85b693b3040c0e746c1836a098231bc3730c6e1b02034c0690429275e110817f03ed19b6375866c8a3f0cfc28f850293ab178413684210bd923b6164830305da23b24e9c52103a1274646d8242939f030412549cd8e6e1b4a4e0c2dd0529269615682429303113409248d58e821eb43d989a50a1226043dc88d50f5e146c3df85130f7a14643dd89cb0f8618744e049cb8b2613f41a088df8942185246ac9810f72269428487b30f5a1d0446f87c10c4618743df87c3077e272c0ab87bd0a1a1eec4ca85b70ad20e0c46a849d05da18624e5c9810f72269446f87c10c461efc1df861d0f8614244e4c58f0b69271e176861691bf26944c087b911be1f0c30f87bf13760efc3d985090e8214343de85b5138b165447048df934a26043dc85090f661d042e787bb0a2a14343df87bd077e055e4ca859311be185c30a8157010d270e0b0817112d927062e787c0937f163427e49bd89360fd24d4c49d0c29260631389810f7d0146028832d06c926064c089a5135218843e149a99352164c3de850d1377173c3dd49a98c2e14243d9874105d60bb404385af0b6a159c1e187bb0a321eba4d2c9a50bb617742f087c30f7a1e9c4d487b90c4e1efc4dcc2e912d526a64d285df0f6e17743de85db0f8626a425087bf136f164c30a49a58bda26943e186210c3a1ee43e0816f0efe107c4d149b58aba26be29785b6934b17b44d287b708161ee4209816f0efd26964d787b9082e18944d249b38ba21f024d8c3c3010d26be3d98741094226ae30a8619045626aa4d6c6150c32165c4d5c2ed11a926a630f87c30bbe17843db87a7134f128438449a58f82268e2e887b49343131c27045a18a7216841158225052512be0a9844f095d267e1e483ec933b0d4c04783509337030420e82450b960f7a4ccc5f70511265e4798242932b165c2da49938452075a4c8c7310d971c84365498f8bca0b6c12c467783ce19da4c6c22703ad262e19f83fe93131af41b9467785de0a4a322c6450ced261e17982f5010d2616250861885c30b7c1704147828e25ce14a8299029625ca4c1c2f104c5260631287c092ff0bac176808692fb075c0bd81d892f70b741314979921a0f7a4bbc19d03b125d6486824892e7088c043497191b6257a4b7c56f0b6d25b62cb808692d7164c30b4969867e0fea4b3c72311e225724b2c61f0f41258e311879c92c3244c123495f845e09b4123495d898e1434271495b85d2185a4acc01512af0c3c1888364873f0834107839f00d50b8617080868deb1bd438786cc92ab06e44a9c2e504bd25460dc81d68cf3192433c494f8c4a227a46ec8dd0de1253639786f0929718943ff4933882e24cc49b494983b2075c0bd81a4928f0b8c14a466585620a9441a463b8c7619924a2c36706ca0e3c19a4943880e25061e483de927f15ac49ec3bf0b6d24ee15784670c0524e619f8502926f118420b83e0926b0e5c2db46718e5619c2499c9270bd924c60cc892f84fe073a496c19d0a5a074a495c285039d24a61ef892791ce1c72421c84300291bce39086f2904320843a88014924b174c2ec889e8cc31ca4330492382a60492349c0f90d261cdc333492180e60dcc32a872b0d791ba637586e88d37192434d47358e6e1cd238fc7210e3d247e29084fe923b240438d491b829e029c07849198ad6085404985b6922f11fc2388382922b104c43349138c921a42488c0fb121f1a243978668921b18cc347472d85d21cb2485c7110b99194e039804d0ca61ca4326483982320a5232dc065042918fe039863f0cb50e2e1c588710c2a165c30c88630eb20bb441c80869213062c121490785c61862477c17f037d23b60b2808691c3058446ac171010d20e6312817110d11d5e34885ed0c921c9a396c28505da021c02a88e08e130ba430c464b8792173231ac6430e6118ce32286ce8c6308c4122462d842a084c0be81f68ab31cbc396438b8c3223b430c85d30fda23bc2e7886b0c2a164c436850d0bba0b542e888650eb2218c41d83430b1e165c2d3822f0716219c1fa83ff080203442f682590a6723fc38d438b845e23bc28685dd098e0b542fe8863107620e43ab8407079217b438d871d0c96190434987110d121b24378825904ae173406d80dd035a06ac31885410a660e2c1218247053a031430688d50f5d0e2e0c5818f09ba00041ed862b071618b438485588c631d64431886110721d5c27084df031e0c7c000862f0c6618c431a86550d7e01cc044808705ea208c2fc85fb06e5241613f830292071bbc480c7370df523fe39b869291fb14ac0ec80970b6d23ee09a813100be044408788f9800201cc317872b0ca923de00088f58c6a18ca479c68d11e31c3c37a48ef84da23b6174880891d708bc12248e981a20962473c72f0d91239618f88e380020dcc31987190d7d23860eb81d902f606fa321c6430d15237e1e285b48c7b000431f863c91bb1cbc38e48db8e3a2366397868882cf1894438415b82ce056c04348d78a4a06f40eb48d588ea121c1c148d391a6102c210886691a7228c207886891a3102c2128794919f22542058896919b233445c85111175233628a850d1181) (q (ReplayFast.packedGroup 6 0x2042378ca4f14dd19be13682710f090cd61878334896b148c2c985b487831894311861d0782206440e874d101a135c40943c18c3a188c31284bd07821f8c3a287d30fb2135c3ef43c18c3a18941e985fd096a26b4246876910fe22dc1e08391078612244bf844b0c3605644b643c18bfa0f4c2468625078222bc337841f14da1e5a337c6250c3a22dc525826d0bc217b438d87270e3a1cdc354872f0df619bc378852f149621fc3b485b70b6a15042c185930b2e22c447684c709ea137c19b831306c60a140228a1d0f2d292e284850d0b6a164c45849ad878218745258a55117e26b430e845308e21f0c0b785ff083e1e824d6c85f135929562fe8a4b14aa29cc26b4a7f824e123a539c41f07a629b439e4a55878229543b6888309ad29561df871108a617fc52584d70eaa245c3a04a4b8a5e296a4d6c3bf14e51c462c7855f0b6517fe15780c5045e09b42f082450d121a2c347872f0e421bac38e87310d9e17b41ee83e10b86136c30144d7896e26b225ac3c10c46189422985fd116622ec53f84d7096a22a42608a4a89af188c31288b3018a05a43df44b5879208bc13685e113ea0f7436386cf0e6e1bac388868f048e091426b85ff0b990f0630e86230c4a0f4c2fe8a55119222cc1e085fd0c460f4c312861d14aa22cc53f826d08a6292c45483c9096a10e43ce80c101b20f74540c6c90da71cbc33480f8896b17f41e986250c3a29543118a4b115229fc22984b5079209b42f080c101b227d41ee85090d8e1b2439b872f0da619a41f780fb066e01141b34a4b8c461894459822f04da114c0b781690f3a1efc0608a4b055e091253fc3d3083e12d6536879c87831dd444584b5078129f6068825a94ab15ac29485b714b624fc1e1848d0ed222dc0ac8a5491d30b544744a758b8e0f5c2714963833a13b225ec4bd12c629d253dc3c907b929e62c185b494ef0ebc1d5850494eb189430e88b702de1e82539c52f14dd29c60dc826094df16d42db839b0a720e0a536c16302de1232535c6230c3a23224f2c5db13c90b9e17382e5010d0f061e08a5c9397164c28e84ff1466010418883ab139529a625083f4949f0c3c188835e92c7293c4b182e914cf12dc30c4a6585ee0be404349ab8c4622a24b1c9ab097a258c0b78a4e94c7188c40c4a5f939a1c6a4d5ca4f097a05bc26082ad0e7a1e443c285e104da08bc52f89aa94c30bac4704a5f8f221e2c250844b0f2a101c52f85b70b6a0e6c2c7838294bf142429589d103161e6252ec97f0c31293e3128a4e94b70ebc1d485b494b30f241f7454f8aa6153c45d4a578376167427f4a4f897a293c3cb4a55810e165c2d785b30a520e441e34a4f8bfa0f4c0b1848c8923188c459448d89220ddc24648fd84c206e404380e704c512f607a841f018209c425e8453055a1abc31286231166187445b86bf048a092c31885c50b9608bc0c0818b105a264440988af05ba150413c83030c3223f413182b902aa05ca35fc4530c3a22dc43f876907a617f4344868b0d1e1cbc39086eb0e3a1cc436785ed07ba14242e183c90c06228c2a086bf14a6186430a82eb05da164c04388b10786278443446bf894a12241c885b68d5f16fc2de8a2e897b09c4060841f055a114c52786890d161a3c39787210dd619a438e87310d9e0f841ee85cb0b7a170c1e483cb0bda180c311861d0a1215042a985570a8e1abc46484bd096a16da25ec41f08a6030434786eb0d9e0f741e488ad04e21a24397871d0b7a17b428483e10cd21afc439834f01f603442db84bd07f11afe1df8a4a8d5f142413880c1083e0c1c52889b7111222a41b986bf0e321abc52a832710de006421780fb01a20fe252ac2710182107c1a78a24949709c4344872f0e3a107c060868f0dd61b3c1ee85bd0bda14242178a4a936f142452a85b707520efc25e83f907ea00fc18889b70685295628488470eca21ec52983bf0682219c2898a33114d294e28485b694a312d425085b71151293e1568453048a18c42df85c50b9608bc4c883dd0a82153c36386c90e6e1cbc369871d0bda18742848a4f1066206446482dd04f218641318493094203444cf88a8949f13042db4a4d8ea2021a525c0c10d121a3c39786eb0cd21b3c50e83e1008a0c4c1b44a498a7a07ca523c3190a36106c1388640948b064c0f5820c948706ec2ca84fe9483015c0eb4a3f84620a8c1244a3d8e5218ac0004a3b81b203ea51cc05903ad28de06883ee946b034c07d4a338b2613f24aac27912a928a62f886030c4615045144107812a0094083805a94630f24517c245121a0f72516c39d00d528ae13f82508d871b0c1b94a298b6e2322513c4190182289607f890f0489288e117825a944302e41508244943f0b141284a1d84e2030407f4a1b80b20d9250cc5c307b9285e11789a491f3035c06988f8942b08bc1234631854618c2509c1a704c927ce18c89f29423091c507c5cb07b92646301899107b9283606c85eb04b1282e19c84f88c93192433746558caa01ca504c4c709e927464e885ec940f03a40854a058af201a2501c1bd04c128064648627116d27d62ef83c90bda249c1ee464193ea190438e85ed0b7616f427186f507bd27fe076826493fb178440e49fb8d7e0dca4fcc54107c227de229860c93eb1b2437889ec93e7131c26f464b898e0f242f383df0c961b1c39b87108a2f) (ReplayFast.packedGroup 6 0x1c5e3b487168e2b1de438a47138e7a1c4a387c74d0e1d1c1e3a487068e331d8442147058eca1c1237fc7710dfd1bb63a086ec8dd71db437546e78efa1b9a372c7450dc91b763ac86dc87071d7c1c146d98eba1b62188c04306210c163a98304868b0104477434387560d121a0c3ab06810cf61d5834286130e8c184433b87460cea184c30906790cee184833a87071d541c1401380260e0a004c009070500460088382802b215c00a47179096005238ac85b00291c4e3c580148e1f201c00a47078fd60052382c84700291bfe42980148ddb1eb400a46eb909e0052373c85f00291b963e680148dbb20ec00a46d9907e00521bfc37f00290c461888014860b0c1400a430f861e0052000c6e700011b1637386e489a31c6426846ad8e562622317c72b0c5d1aa639586ac8ca31cac328467f8e5219fa0bcc6a902f1028635480a080431aa401046858d521a1232ec7210cb9195e39786568d3f1cbc34f46bb8dd61b6235cc6eb0d7519ee38786fe8cbf1c3c35c46478e6e191a224c737089118e639b86388b9b1c5c2e6465d8e2a173232bc7130b9914de38385368c8f1c1429b44d18dda1342224c6dd08910e36362838c82f319ec0bc40a18cbe028231cc65d014101ce32b80728043191c01040018c72000247dc2a511f523f613e88fc8de3296c37848f9806e23e24fac0c1148d0dce1d3837292af101c4fa45a1875e16820a3c083028d25164ab89448ca700d43294a1b8812286a50ec41f143910de2978a4080a310dc02849a18a1a26824c7c237131d25de295897692a309e44a8493f8a5224fa0d7c039035d06c601c81b089a30c342684327860e0c9a24cc3a5093112561d28494892f0e9424b4325860e0c92026c0350099012e01a804a867b00ec19e433b80760cea070c03701c1037e01b80de935b14945214333861e0cca02dc03d00b50f1e1d483c681e700fc07940f1807e03c2477c22111dd167e1d7859e837f01040df48cf935a233a2d1c3af0b4512b61d684ac868b0c441a2434186220d022d2c3af0b490d0e1888342949308945244107807a041a257c3ad095d246e01f891a94df131c27b4a6d9062144c4114a29867e13f250dc3c901b20fb248bc33f1435196632c8072921706ec116462f8c5e000247ac58309ed1c2e39188f109cd1a8e35486a28d7b0a2c343869d8e6e1a72345c7310c0519ce2e484e08c5703b4131458b8002064431587290cf912f625083bf085e1312247c737121512360f582928783045400088f50ce50dce1b9858b0d7a1cac385413b897a04ec1e0848d0f46031415787d30f9a114c1e985fd14da1e04345841f04e21abc30e86910bda1f8c31185090fbe1b24247839114dd123624687d30f9a187431287e30c461f643ef85ff122d123617486ce878304ec1e0848c8e1b101c20f87948d1303bc131448d8bfa0f4c386848d08a62a74345861d14522a4425b86190d111b4e13081b911c11a263be87a111c2107c060827112aa1a2406886d295431a442f646c988961862344c6890d911a46393871d0d521cbc34886c98d92283e507824494531c3424682b711da28a4470848f03ce2a7e1cd839d042528a601f804104cd1a2e2fe83d30e1a123422982dd15220b74174861d14d61df43d0883705ce107c0608271078a1abc31886890d161cbc390871d0e6217b42848a28953b17f41e98a6c9537165c2d94a998a822a1a1e0c16907812a5e01f804104bd29364138a4c952b07b414945ff8b1e185a244c181041d0f0631183c10276189430e848905d222da244c5fd07a612240b281590bfe021c4b18a898b2e185a533c391073616ca4b1c625116517fe31288b6878318943b4438b8ad613b209dc4bd08a60f0409d838b0f8e1f3c136822f0836258c3d182af018a17fc30e8623048a1f6c3f187df0d12272c3978a930fb9294629c8616936f14642f6496382d204ea367c61d0fc50e2e09d83c107a617f4311861d02d21c341c5874d1032135c40e438b88a61784136822f14ce2a441c5883310de1efc2f8841b018a17fc12288bb0d121a2c347872f0e421bac38e87310d9e17b430183e10a1215044b1438b94ce2a44117826d08a62a2441187af10e617c406282450d121a2c347872f0e421bac38e87310d9e180c2a089b7080e219c250838a936f031413685e108a617b41ee8509079229444db4a89952208bc136845308362a2454a8741018a17fc122876d0d12272c3978a930ee12a562fe83d30e1a135a549c71d13c12a4615782a30f51299e2fe83d30e1a299c548875909ae21ca533ca6711912a462298a8914cf0b8c5334a8f824a0a52544c41b045e09b42f087c3055e03142ff8245151222fa546c52b0b6d2a2e171861a95131a24347856b0e5e1bac38e86cf0bda0f8428489638626258a35fca7507b504ee25e813b0c4a1f6209dc3c1150a0f4c2fe86250c4618743b48813116622dc2f0826d15121e5c060813b105a0a8c35f863082771234171816502752a262fe8a6c950f164c2d74a858836105c4344a838ad6258a539c5830b5d0bee03c807705f50d8606087a0839b07341b04a558b32185a1fec33f07f91c361ba837b091d196638686588277123416484890276056404381e7052d27f62ed89fc949f105c20f8796949706040e949ad882e101c45148ed889a0a52244c37506f6122237dc5df0bc2))) (q (q (ReplayFast.packedGroup 6 0x23da5a6c18b13a12d2e2c988de96930854106855f03ed2bb60b28aec945316345144b4784fe07425a2c58d09fd2cf62c685ae95db056404349c3877e16d24d8c4b5138626c2364c60d0d9216da2bac3c90bbe107c14e88270ea22bbc55b8453105a18345568575106620bc28a85ed0e4e192407c80d101b2200c4aa88e08ccf209c3a888e102de2984175878710062614137882b0826036457680f90cce23fc4e685d30fce1744117898910512bb605c85d30fcd29ce13f87e6939329cc54d88350c3a272441b4a9b8aba16da539c8270ea20efc1e1882d0c4220dc4bf85fe8d93209c3a883b9077e0f0c521882d0c4220dc4bf86c894db14bc5394a61853a09e452ec2e90605271e28e8a329387164c4e341578c3a20dc31188330ea2209c312882d02ae15044e18711967a238425d8a9a82af187441b86231066189441688270ea21c44418896b12fe0f1429281568e23187441b8625105a1c444e18269104e1d440b788e10f0e09bc53888029387209c3a88a608e231d444138625105a188c419861d106e270c41484ef14ba20ac5a28823081e29b42ee85ed16922d1c24e8711078a25fc30b47118ea2209c2778a5d1056103c2ee85ed0e3a253457685b3105e1c444d087c9031617643f34b478c3a20dc312882d104e1d445a34b49938620a45a2871b12021d444138625105a188c419861d106e13bc52e882b10460ce453685dd0b0613d426385d5105d2bb64138751169216cc4138aec969312745a3ca610c352d163a888270c4a20b431188330c3a20dc1df88e11687165c5a0c52f0b692cfe4d08aff91ba17b252ec4a108520fd419e83bf09ae13124e1caff0c3a20dc31188330c4a20b44e18a5c9663015c1b149c38946209c3a889c3104e1d441e2897f1512021a52ecaff0c3a20dc31188330c4a20b4413875116620f1452e4b318c3a20dc31188330c4a20b441387511387270c2da4aff8c4620cc57f852f10451c46413871116612bfe312882d15fe2cee0b7878695ff2cec57f827f16752bfe134862310661f9c59f882f0632266c292871d15fe20c259fc6230a5620ca59dc61d106e188c4198625167620b259ec9c30c352cee28488270ea214ac292882f106227cc4a6871d13c209bc40182e90da52ce611782429223102406c822f0182244454e466b91e219aa59bc15501e12cd61e385b69667172c1f74b318ae2290a597c67b0d992cb63398242965705241314b2982ca0b9c1814ac98b062b22593c53111c52c96489824283ab009401781d4964701140eb4b21841a2c7e29d81f6963b142c2f1858714112c6e2c9850695ff09c44f049f5884e146c18c89f5030e278c2e383cb15fd1cde349873696330fec1fa8155014603c258bc3c907d52c561a884f512021ad2589c5c709e92ace11780c115662a72588c22b0b3d2c3e060883e961b137c37ac6f507b52c2e0608b098316092a583c3ed157203e2582c5bd07920f3427c862f0d620cea580c221160125e60c78246802f005c00c89789607046c14a4b0182fe07ca4cdc8d911ce266a57fc54309bd25e64bc824695fb036407c4afb829203c257cc3bf06d12bde1e783d111c52bd62cd861695e7137c2e383da95e31e9416487c4928310244a04aef881229ea16cc2d905ae01ca576c5690ab6290a56dc87d15b52bae1e683de95d316442d94ae78476132c32b4ae58992137a2a5c23701ae152a571c58f0c292b864fd84cb11ed2b7e16d828e95bb0f2c1ed4adb8ece21244904ad9884e219256bc2e904c5033616282c30f4503263dc80c9019a1c5a56ac30b060e0f6a569c881109a1dac4904ad1809203fa2c2c58509e92b3e2eb88bc8a970b6412c45438a96150c26e86c30c7a0f3405783de959b223c009800900221c52395c8770e552a9e2b98aa6959715bc2bc80148ae7159c2b980159116004c004801100292a9e45d88830ada004c0048aa68d4f15bc3534ac9834e13da563c5df133d2b163ef85670fb52b0e1188a9c8dbf17843f24449870e112201ac037006a03f2353c5751175000600086a688d70e241f0438787ba0e1c1ef44498c6e1b7c23544418796044c22c8449079611041ee4ac1879611541ee472b80121caa55fc1110519286e0048a1a957b1be42714aa38fe22a8a55dc0d101f51c3e4068013001200443874ab9939a199a55bc419017611841ee4ab58632138a559c0d908322ac6347866d01f12abe26384f8948700245214aad85962aae2b7860c8c730f34069863895531f4c3ef856d148f00245234aa780221baa552c3cd07b92a8e009801100121c1a54ec0c104892a56068898e948f004400986e49487004c00888209437004c00886ec8e57004c3954989941a1c8416a89158926186218dc31b07c11a6634c86bb07dd17962f2825691df166427e485f878a16da42dca950021215e43f84250f21214e1f1884f814a0a52425c71308261c12423c7a1084a22da421c8d11146104c3cb483f845e1cdc12288d90d2920ee40484270f09201e3d0842710e51fae3f589150f191fae20784270f291f363d68797084e21a23d6c42508421e323c5c2f105351d86119823511ed1d7e1bf82948eab0bc4149474185c2021c08c82968e6f08bc12c472f845e095a1bfc12106fd1cb643b81eb03da0024395c0110e311ca6175872c828f01f40a347218bd6286a00ac7750029) (ReplayFast.packedGroup 6 0x1a8e15182310be20eb41d786a305120b5416d861b11252f9e1348be5911e01ec0e781d10a5e016c0b7862510fd2f8e1d783ad0c2a224a4cbcb670316265a5f0c2b902ca0b841814bdf913203043cc4a4586321902246c2bd091a29125eecad5016a18ba5ebca3d0c99123615e8bd709192f6e109820d0a8206042704bd9845e28325ebc00d00ca0b822f2c2db0bc92f5633382468a8703044bc8543048d2f4e06083dc97a302bc5524bcf85c60a4a14bc2df052d2f360f2820c97831d344068aed16d220740b48bc0979716d41c985ae979323c44d04bc78632106c364496192c21c9a5e2c5250b492f0e2ae860c83df0b7c0f782929717154c5c54bc18c42204a508c8e7142128fe1568553031618d62f88a3f0c6a180a5dfc62510352ef60e585ae9777079c1064bb9823e0a525dbc53b05252ed62ae870e976715a42ad8acc9763165c2d74b9f8ae2157c5664b6d83da157c2c6853e961f118406283c9080628ba582c53b05350c5e13c8b6c86170c2c18b4ab384d62c3a31cc26b156516061388638847302bc11c412180160482280c041008614022bec57d06f2160218bc5c71609042e2f3810a860f0c1c18b4b2985922ca239bc26b0e6d005e0638016888317ec2204b138bce2c4a5b5c27916d503ae00580ea96eb09e45944325860e0c9257bc30b15ed1d0615c874093ef14844fb4b2b84f22e7a510c26d0e9d2446135891085f30be459540698ae201a231cc231144108e611c863893e7143c4f94af18a5a2dd232dc2c90cb52b1e2038ac695532b14554414780ee051a514c52314512b2e0668af0958b159456545738ac215ca353c6a71589291e3e98a469487209c521434380860d0a19ec04306792eae4498009175516161e583cd0c7a1acc361833b0b092cbe0f3829287bf131c1e48339080a0c6427c8b2f07bd042e20283390792131c287831909c61bbc37b89cd0d7218cc1f7835307be034402280a902152ebe0f68298881b036420680f8975b11b423b80129757224c00980110dcd2ea6263850f09c11d7e16885650c190486090800f000a0e043af829905be07ca589c9cd12022c4c1f74ba3837a2e8a5d3c0c106320f7a5d2c2dd04c10d661ff835907f124e60de852712712e8e29085029743114c4f54543830e150a5cfc95103722e7c01381d08683010c1a04b9f80f2016c4a84b9d85ce1a2404342ef83720bbc1304b9b859a121c3064b67831615345b34b9985960c0a027c04f03b12e5e138826f0fc92e5605d89ee972706dc27f4aaf8a1e2aba5c8c1e30c8d2e3e07683fe956b143c2638ab49417143c2638a0a876b0ed41ab4317862e0c744714b8d8b5e16d41c98099078d2e2e18c8b8097130c642338b80970f0c0c1758aec970b24c43a44b838792119c05d899096e30de45b84b818c061cc436586f315e52dfe01f804104c92df60dc82f704c12dee051826296f306f41324b7796ee1ffc14f87e096ef0a8c15387c49677029c59d4b6b85ba2daa5bac053034607625b9c195033e1b9a5b8c38109150cd61cb833496df0b741814b6d85d22dae13081b915d92da61758a8896cf131c28584e081d70b9c075808696cb053430c4b63903209ac3fe4b618a7216925afc4c70a1613da075c0eb04c52d6602c81d896ab015c0ec4b4d8cb219d449081150bf20a2a59dc14f01e52ce624e8618964f16342834b1d80520cd2570c46715dd286e06280b90f2527de0d181970622140a4e4c8bf10e622844f888008f671ecc50d49c58c4e187c45b49bd846217c435e89a48a0b149c19f8504904720dc15487c28ea30a94145474f845e17844e846d3818a255a364c3df0b8e137a2a1c4dd0a860f2c1ef46678b7e17245ac85ec82af209c3a88157105a189c3108833106e199c210842510461e1c2978b5b0e5205ac0ae86170b2e2932333c74f106a055c41686210c4e20cc41b86d3137a20c42ee850d0cce14bc2f689c51052031423089f70d22062c14e89c90f9215bc36446d3904e1d4413686d2938b1d3c5aa4667937a20c428685dd02ae20b431088370c4e20cc3a788351046271438e88e713e2199a4fac56d0b6d2716413875113aa17b4369c80304e2256c3698786937b055c41686271066188441b874f106a209c3a8852516b6164c543882312b615bc28c88030f9225b62f0826d045e0aac5a6481f89922b823a7c1570c4a20b2369c16b02ba25b22bac26d1671055e0ab82711675055e59d815716be15d43a786d30bd91d3e41387510e9d15d62ba815782ae20d22bac8270ea215d43a7c5090a32143428a8823106220cc4e289c28aeb05bc3c385750da7107c333c5d1105115d638e88e70e4e244c4138751017227dc0c58187031e1f242e888290e9e15d4122822f100609e436982e511c115d62e8882901721c7447385750cce20aa3a7c8270e9e207c412845308fa11bc1ee83e114860f341e5831f164d199e16585d110521c744a688e70e362404413874f103e20943068aad0af215944198a4313ea208c2178667137a20dc19b833f163a20c24fbc71d129a239c39389130496091c14e85d10b92172c41484e107ba15044fb4b5f8bbe17842ed882b1006269c41b4157855e055a5aec319083619025adc96b05d626c2192ca3d0d560c925acc8dd09c12d5e2ce82eb0c2d2d562e8883496a714945194b51848617242714b4f830e)) (q (ReplayFast.packedGroup 6 0x1fc22dfc2d50b06124c30d45b984fa2de2078c27101e1056e252861881e31abc2ee85e10b7203c45f889a7102d03c635785b90bc216f42df8be709421c24530880902b61a5c40d80f1101e2a743478633130e20544e58a6281e317842dc86af01ea2f9c25087090d2e206c0ad8a61101216fc0b485d50f4e205405c85190c46091440c80f10a4a2a6234bc6af0bc216e45f3815b09421c2453088090b7a16fc2e885cf101e1a5c40a415b89421c243a6898516ae0b8c401815b05421e9a2dcc5df0d5e176c07a877d13fa279445689390b72232c31188c90a4a2cac3e945b98bb616e456cc5d1114116e62ed89fd04f227940de8ba5106e177c456893915b216e445f88730b7a16fc34b4ad98efa0a74150888b0f8516e613c81bd13fe1aca078c4a108520fe42dd85b90d1a190c478873109be180c189845307c6028c0b080f094c310bc5ba48e1883e2b62423c46d11c1141e2cc85068d5f211c59b85dd0bc22f9444d88171162030420f827914c21abc22f846111861ef41668a5c97cb17844238bef0bc22cdc2128be517d6203c06086af08c22fea5f2c5e1108e2f945fc82e310060a845fdc7a717822fda5fcc5e112d62fde313881897eb14944d84bf38c4622725f6c2cd11152cde5f685dd0ba22cda449c279112601045d24bf18bba177c4534bed908e17845f68bef97ca204a5f6c6250bc22fac2e8881a97d72f944234be98c4e231a5f3c6fb17cb06f41748be384f209825d6cbad117614644374be1823e2d6a5e4c2f104cd2eb628d851510d529160dc808694030b0414a48478bb603d44fe89e5108e177c0de88ad04f224e44ff8873175a22840608a010a4a07443598181117e14645224bad8bb622dc5d3c5d1173b189446548e188ee10a4470800900220c441fa4b87880228ba5bac33f14d12dae15087c08e0b002400880130e092d6e008800900261c5a59bc8c3165318944584b258bbe1bec4dc88a895db0044009830e9567004400980090dfd2a2e05c87a294ef128421483f494cb004c36e4a5b807e010c1fd4a178b2e021a4fbc33d07e9274e45789f3116126c62c984fe930f10745d3497f8bd2179c4084973966e0fd2011c02317c123f60118b8691c3008c5d6448d80461232449c02316d503ae01180ea911f008c5ce488b80462dd218bc023062d221e0118b288e23008c3884883804626c243fc02315d921ee0118b5a8013008c00440118046004242dc02310b51d0601187408027008c00942e780460b9a431c02314c9209e0118986901b008c4bf44d78046135a3f8c02311f91f4e01188e08f23008c4b942e180460b82394c0230e51021e011808682b7008c0ad470b8fc60ab44654697883a1a5c54e46b393ee274a351c19b03a600a401283e28d2f24345d345e591e2137a1d7c09703ad0eb6068897a8047008c5f143ab84de28321d4c2ab11d50e7e31e86b28047187c011437d84da285a1bdc0d915650dd619c83ea8197032c50f40238046222c1d483af0b650d260cd802b042907d60cc8a2a838f08dc2f2417d858e1832042c24b08a60a74306408388360c6438585ec80f725344f94023911605f42b5888306f62b145cf80830a82021453b888703ea20340e3807b0692008c0c0819913421fc437c822f164901ee1d683af0c3a224c17e861a804707d440683490ad6220c53b88870a1a2f943f8820d14ee221c2ee837b00f60df41d48375075e18742da88930a5e1a8c431882707561ecc1cf8023039e0a143c884270eae16021d5c62502d221fa0e3c88b02fa0dec5628b9f010a0a7430e88930d46209c15181c6869309b40e3c7f103322f92042c88b02fa15ac441837b158a2e7c0418541010a1fc40e381f5875a0ebc30e889305d2186a0e3c3af075216d429788630a4a221c28481c703ea069c1bd837d075a0dd4406826d045e0d2439782d50c36224c2f28a43056e0c0a1a4c4c70d2a1a5c47f894d0cf61c6c26f8aaf069217b2042c1c7010a187444982c314b902161d783a90b6a0714292808500f606fc00382c31456083409e839e83eb17742f08887037a20320bec1f5034e1f4c041854111160eac1be83a9075a0dd41d7888f0b6a220c2bf85090a4a14bc4438863098e05f42ee88270ba61fc40c58231053e268437786f91202244c27c8243067209b4138887b101a1e4407483fe838f071c52d41f58fa6222c0fa837d06ea223c2bf48778a5606845a341f5911629dc443808306f60df4553817d03e915d65e4868c83eb29dc443854107520ebc2da8509104e174c3f884c7075e08c40c5829f09c21be4489824304da09c4406879112b605bc449862110fd05f62a0860717ce062c263837b06fa0eb41ba83af0a1a138437c89131516224c310887f02d21ecc2e8829310ee0b74062895f1019020e2a0888b06f602141be817d158a2aa455381f503e62c0453b88870576003c1bd808306fa0eb41ba83af0ba62a2c3f88893031618844d0887f0df205a448987b3024a0aac4e0857510192f9e2e987f0911f14ac52d417d911e222c0be86a30c3a224a351c3ad075e2a2a0bec1db010a0df441381f703ea001c0be817f04121a8c4438a778a4a29da351c56b0d461fc45f2cb47145624c442bc52f020d1a8e44788830be215041d483ad05462f9c5f28279050a203428685dd0d461c9c39985ed0c06100442b84530989) (ReplayFast.packedGroup 6 0x23cc15e4c438a2a310a642c46307b531560c081d892e3107c06089710bd90c6e05f831a904f209c62a861902a60a52641c5b50b6e0cd4003803103a608a40df45bf81b2273455c8b130b7e0fc2640c2d50e5d167e149859f0c2d2ce61e185b4965f0b7c5974b1193522c4459c42bd8462062c14f8242852f0af443f81e7052d31fe05d840c85230a4411181f098fb10942f649b7884e26da1f5c377070215fa184c40707922b1c1f580db0611304628c8271084e27421ecc52b1821031e1f88a5f0bd902d60788319082a14642f686410e3a02d4063894d07b21afa375c6ff0a1a1baa63dc14901e531e60d08c778a56076263ac17110c505ee0bd826098e7177c19c851309f131c61398260923b103c2ee891d141531be2ea88bc908f128453b8ae3108e12f45a5833c985f30bc3c54c6d8ad216da635cab111d531a60cb81d098cf078c0f08306986730cc4754b4f831e2d3a632c5d3119530b611b83aa88bb308459c861910b621121ecc45d08aa0f646164c638bda14cc1d5457b955e15ea0a0c091028120e641c808698c32b14554855d0fbd317e06c873698bb0304473894d0a861b224cdc0f1083e146418c85ed13361c7262dc50d0bd927de21e89f698b3230c2e987fa98af22e42eb87fa97df2fbc56787fe98ab021c4138a88923b24742f64ae181762b82629c3c3135d314659c8a550029248e04a81d690c7218c491435987fe0d6419e45178316145a600c45d1801200e11782311005313e5ad855d116515ce2b98aa70aba22ea55cc5eb157112a62548618989b02240264c4b85e20982624c231145d311e2e788be988b14642f688dd178d310e0c58c418cce27422cfc53d044a167a61fc3cb07b911fe3e0847f116930f623081309877231c61cc5d30ff930de1d28a168ec721e43b14c358182308c2048c3381b22ac2618c0d9160d285e1d18b1710f1248e30c86170946285a422c44f12451d8e4228763124130be5248616864302fc1904c2d861a138a599c23b03c22662300c27518350e6630083e0805b0e64016476191ee1d840c189a495bb0cac599445788ae2b72120c3190836146404182410d9130ae00580030e2530a612b8259035a06ac47c4c27815a027c07c4b338ad213b22abc5570a8e1b0a55cc0d911fe273459949dd817220fa01ac03515722772599cb331419307e018830e976b15b45da4c038a261434435403b807600e427c45518aa2137a5bcc27516f12fbe2e785d30ff118ee341863b01bd2f7611b85f7183e071a190c32107c111261e48448804302dc01049a7818e2f7235fc4150d7d1bd628786f48107146404149178806269a2c2c527122d0e4e1c883930c1911262de8584863b17bc2244021863a008240fc5e717dd0c36186881e937b0a9c4de473781e21cda41fc0f1107d274607889d0922f10c448b437b8bd60dea1efc5e707bd18d61518634857f0afc6014a0b8bce282a397c0f10e5d2ffe2588bfe83eb0b0c0fa40cb8502032a5cfc56f173d2ece2b38bb2984b01540e74a37816a27a611a82448beb00fc0778086889317cc2fa85c30891243620288eb121a27a2509c3c913d21b1c19c89cd146e284a2a1c8d911ce150a611c22f15392996008800914c9308623e85790c19307e14481b182ee06c260ec5b50b6e15742d24abd86c610bc1a1402180be063402380211579306e2978aaf03720742557c52f16aa021a509c90114262aba60cc5411341305e232831f07b50f7e28783de982b2c04547c381151d111e1e4840707b9045e22383cd022d067e0cc8195033e1b92609c01f07c100b60168332982315ac2db4c0f81da0fe254fca9f073a299c112862c981b296455c80fa8893112450c48fb91f6017409a4c0b8ada1832604c21b09ed301e35282b291cb061c4724c05808a074a601c56503da083a600c31f07c1284646c8a1097ff1094527879297fb1ae41aa4bfb832606dc0e94a098a1a28220bac17503612fe6063832315d624341f04aeb818e25e22e6c6330b992aae05a8aea954b02d4552404b97ae012a168c2d1155517962ae872a873f03144754309873e0c222e0c6cd0b8217925fbc7db06321f3a4b3c9e10632259a391c19b0dcd197e32f872297e327144594bef933e0fc419c886495b711a456d438987120c925f5c195033e1c5a54bc62f0d0206ba522ca97148a097a37ac4c706321bd42714a0f91b2239c5074a7b88c21b4a531c4871755279619c87ae93bb00dc01d83f0937315b455149a788c2031453d499d82ae20ba35fc319129a239c35f89ea8df706f429285028b73009c018836281e316e45f885dd0bc2205c078879b01d2279417489dc8b73178407886fb0b7205bc3c245b98b721bec4d385b90bbe03c43ca869782d61a5a37dc5e11372204c37d8bbe86a70d4c4ce804a8df716e42f089b90df6204c5318bf6964b05ac255c4ab0c31298e2c985251796261c5da85ae937316e42f080f113722c941748a6297cf062c3ec4be58f2e2dfe312879e964b177c5928627114526e63c2879713722dd6313879c8fe3002400987f08b73176c2ef88ad01e21e842dc89fc94c703a413e8a62966f0f0c25a468b88ce1a2a255c4ab010d2a660b582e713b9298e0de825e94c305ac0ae8086939714942d74987894a18523f8c0110e251abe004801100261baa2dcc0e90b711a5e13e8b7f10c6)))) (q (q (ReplayFast.packedGroup 6 0xb7e44d8a8905be068c0cb86ff03021e6c05b87fb018202d445887710a56173c461813b0c3a231438885410ab615a4559849d08a20dfc08e88310f7a119c31a471190be203438842df95122cd42e782df0a56230c0e881d9034e011457b879b016e1fec4fb80b511621dc463a88171846244434388a711fe32044c24b359182188c46185cf15130b7c5444aab808a073a16fc29d016a22c405b87fb0ee20c0c0b487d30f7a0b7c6474a8991721e6c4fb80b5116202dc3fd8771133621b455583bf0a5e2a242da868f0cda1f4c50e804513252aae3cd841f016e1fec4fb80f1119a17b4393891315112a664ca87d295131e6c4fb80b5116202dc3fd877118462b0c40b883105de1f4a4fbc79b016e09c43fd49f581d22a62339c90903161534339492385c6167a41cc2dd0525209e13c8816820b298408289548e53016414281d88beb2d3c35245b985ba2cf205ac0b50be9164611882a30485108e16482e1165e20e208cc2e1010e046450040b5896202dc3fd87710e520a7405a886d0a5e108c41885910f7a189415588c30fba1744556856f16e2314c2d78b2f104e16922c8c771084620c405a886d0b22008a211c0b510da14bc39480b70ff60a84151829f0f7a230c3ee82d10ade11d424385af1566163c4fb40b588461ca440b8c59016e1fec28c89d50e3a239c05a883105420a8c14f87bd11861f740b182d10f36114c242889b018227aa05ac0b70ff61dc42118729053a205c62c851913aa1c744a688e7084209b444288510ede0a1c443879b12461ef42dc889b01820c6405a89eb178e2aac0fe8b4f08be301a2dcc29d016e1fec2e885b911860ab43ee49238ee21ca414e88870f3602dc3fd8423102e316428c89d50e3a239c3128b951652230a443c285060d1646142852f0e5212c405b87fb05fe221c547892310620a8c14f88c30fba0b442b78475090e16bc2c88ab292471ca414e8bb9052607bc1128bcb1565221e3b88729053a02dc3fd887f0f7a189415582a111861f74418856f18a6051c0434729816e1fec21188170ee209b431288c30c422314394879b084a221c16687bd017230cc4538b6909560bf449144ab901a12aa443c8870e52188446284b10ee20bfc49189f50f7a2a2443f49f5824e2d940b949238e521e6c2128625118618844628423102e02dc3fd826d01e2059404c87bd017230cc47588a711b2185c38e86190b1e31f4252850913ea2aca443c7290f3618844628423102e02dc3fd826d01e21dc447e83030f7a0b5440680b911d61a1c46c88ff0e3a1cbc63e81a70a12248a394c621118a1dc41428729060605ac40647298c4a230c2118817016e1fec1368c5905760b2c41887dd057a236438e87290a1214bc4ea886c8e53188446287710e522a2453045b98ee2323414b85710abe047c559442399261e6c2dc886d084609e462c84b10ee2221c3de8a8f192a2e3462a808705f216941bc8539166931565c68887151e21b43cd8279016e1fec04a809918aa16dc2a085390b4a297414e8c9784e214643338c10992b324c3cd85b910da108c13c80b70ff603c428482710c4a17b44618727122616046488830910f21b43cd8279016e1fec3b88023110e222c41887dd053a2c86118818b182116e605b84b118b2134c13c8c930c42231452e82e905f21b043b88c1b164214bc1668b9902e6069430c8057078600c42dc836907e60d0a5b0c3c300f214bc2da8b6118a5324e34b89f699230aec5b74c69836a31a2647c2a11061323643f829703ce04e41094c6784620a3262cc8b90c4a315e2e788c29653174444d40b784fe02da547c079010205ca4e1c11104711a2606b80f889af0b8c4c240b78d120b1c4618a8f016e1e6c26b857b82de22c226bc689058e2c8205bc689058e230c312823f1162315c2bd881704de178434482b510620b1c461823705861f7416287bd053a22143b8876f1386187446284bd10da02dc59444bd89ae12f2594c553067a21b421389b70c3a1c7446288e714ee311444d49c38d120b0c3ee82c71186154c15a88310be20b143de829d114e104c5c189c2816f02dc05585530be214644db871b0e3a1a744a685590c0611a422d812b061a0a3463384de8d131a2411f8c568d1308fc3448c5893ef188446246898d12270e2ec889a8d131a243de83030ee21874462816510191a264fb80bb08ce107c2bd881704de178418182d513861a242f6871b0e3a23fc47383dd07c2172c18c825710da069c21b8a8f8c4623024e1c4d30ee21424466851910da189445889c304561f4a4fbc23f0f3631640b78b288d131dc44068af68beb189c460457b84e61dc464688c3058e2974462862111620c0c17287d283e7098c2fa868902e21b0431589c105262a3c092884503e60ddc4fb857b042932363b8861d0c4a188c46288b118ea2302590c6251185196e04380651642196a645c8c3055e32260b487bc990f187c4624b6b8c3a230a59ec2790d812bde30e88c495db165c3e945bf84de177428983390b7d2a062918b3c93d302b44f4455181b2030454043cf81e208c42fb848e809f068c02740e581ca0fea183c30302d60b820a2c3d1079e2bdc183855081bf096c12b814501bd07360e6835e820304040518afa865b200c1214329865a0ca45764a91990e2a445b54c878ffe0aa43d249dd972e03644ee48f396ce) (q (ReplayFast.packedGroup 6 0x1d21fbc0330ef218943b4800d0006002c30e86e700861004534884a80eb010401e81cf03020e44006854100661de431187750c4a1da4001800b0c3a1b9c020803d03421db403e81d70b52149446f80b500ea26821c8c0330ef218943b4863504de1e6a03fc6350006002c00687fb0dda00cc3bc82b1007e1d24020803d1342060449740758eca18d42f0800d0006002c4a6871d081617b201fc22f04da24240c585748067000c005800d0ff61bb431a8043008201d42e98749045e09b401f87750c3e1b9c28380b5006615942b087450eda0aac4cb4033806618341658826807f19cc019c00d0016000c03f876908f21c6422980750ff61bb431a8043008200fc01987750c3e1b9c28380b50a22174c3a4822f04da1ef4369876509ae1284410874d07ee0a845c340338ba60034005800300fe1da423c871908a601d429887fb0dda18d42f087530eba00cc3a4826d0f7a0e440b78c2b083e17b438e86ff10610e4603a804300820034001800b0b9e2c9c375407f80ea1fec25885d116e101d600680030016117403f87170c4e01d43ba407f88de11f41c14075872201d41c1407d801a000c00585090a0101d6006800b000611742398719089611bc38b86210dce1d3420b807d0ff6260422986ed0c6a01fc03a85d30e9208bc13680c5145e0a74150894714990e46006800b00061174239871908a618d41c8839b08fa1c5c52985b70a5614bc3b68759090609b440b44838632105c001800b001a1fec37686350bc217b4499871d01761afc39e81810e2111ce239848288bb11743be861f0ce61dd2413c8270e8920c62e7876c904f000c005800d0ff61bb431a80430082174c2e885cf0e921c643b682ab104e062c51085090a061baa22ec003001600343fd86ed0c6a178403f807d00ea19cc3ba86270ed2174c3a4826d0ba2173c38c876d0a2a209c2f6872712260e7c14e82a10556293437282e308ba251a413c401080e296c3b248178ba61d22339c5cf0eda000c005800d0ff61bb431a85e10ba62ab43a48745034a08bc13682ab1212236438e86730e221d644db8c2a8ff71fec0b1873c8ff71fec0068003001605a438b86250ef2174438c84170c4e1dd431a85e10ea61d74019826f0bda1c9c38e8913104e114c40b85310ba6173c3a4876d01821bfa413c00d0016000c2e887190c6a2ab42e785d30e8a1db43a480c10316285240bc475090e0e0a3fdc00d0006002c0b487170c4a1de431086e70c4e1dd428485cf0a031bac2c985008fbb164c4d447bd81721e6e0b7873c8edf010c01e83bf06c51d36021803f07920ffc3b24711808200f44954673808200f429781d28caf02f44bc440b8816212a274c1d7039e13a40d2448389060e0a31ac74d008200fc13c82648817102c0b787688c0b07dc107457b8a120abc05c82450c4623643ba871d0a5e17b42138758816f1d5c1cf40b5816e02d42bd45a3850a0aec18343998c2e18641cc8a4905250e660078845052902de05b88c10732188c461439987322ca205bc0b7118a0e6444d85d116d50b7e11585a4816f0b7c17f80b5116202dc3fd89f70f3603c43b887d302e205a42cb87bd0c3602e425084bb114e16d420985090bda1c9c32480f901b2218c40b43998c0a168c461861d118a188c460839905be02d445887710ad2156c559849d05fe2bb430d46058b46230c3cd89f7016e1fec07886050c3a231431188c1083e17b428480b511621dc43884399816e1fec3cd89f70b46230c45c839910da107c05a88b101e21dc430285ed0c3a142446688c5077e2a62302c79b016a22c405b87fb13ee030420f85a311861c741bf8c888733107c06080f1136e266c18c871d11ce0e6462245a38f36107c05b87fb018227dc07885a310da181414e86350c1a173c2a088b9188a249c4db46358b4621b405a88b10f36107c05b87fb018227dc078888510a21dbc229847d08de173c55988b90a6226dc37f871c8c0b168c436879b13ee02dc3fd899b0b9e22e22d1c5cf0b4618d43cd80b70ff6030416f88b90c0a195c55687dd0316257c4134657917218d405a88b10f36107c05b87fb018227dc07888c1119a17b438e894d0ce618342a08bd503161f746108ab31622321a18ec8e707aa195c2f9831d11c604b411c46059172168c31a80b511621e6c20f80b70ff603044fb80f10c0a17b438e894d10622304339860d0a8215945ea818b0fb919ce05b87fb053a0b2c33987dc906318d43cd89f7016e1fec5568bc30fba0a7458546058a1223341df8a9a8b4702d4458879b083e02dc3fd80c113ee03c444288510ede114c23e846f156614c42e788b90c0a168c37f871d0bda142449e46ff91ce28441f08c3f154a063c47245a38f3618d405b87fb016a22c424087bd0b0220c415d847d08de2acc0f786050b9e114c20f80c113ee03c446689230bda168c348853f055607b43ee46358f36107c05b87fb13ee03c446c871d0bda18d42e788cc8c6b02dc3fd89f70f36107c07888d90e3a17b4284868f0cda02d445883d305be173c45c89b710da09e41df8a1d008a320c55e8af886ff0abc2338a0e85bf0b7c05a88b1016e1fec1bf85d119150dfe16f8635016e1fec3cd80b5116205a43de80b905be27dc3b886230c3a23044628c75108e0dfa31ac5d111850dfe40b88a7082630ca16fc89b15120b7c460862318ad) (ReplayFast.packedGroup 6 0x20b2082c8b5020a1e5a085c5151181041608288b3050a225c0b187b911ae042c409826d073e1a3446c88f10e3a2fc41248b990fb221b42cc8b6713c222bc43480590a5a264c30b424985d621b2085c5a3105a08c414281630f72235c44b80c5020a22cc447828501e221b44aa81b901a203a408181cf114606041e482490d0e27341f684930e122712082c285112e230c40988df02d605743888a45010e041407481030372228c4a881cf0a5614bc0c088af021621a2472c30311bf0b9443648dd8e22015417348c592a221b2447c88f119d230e14281630f72235c46188b7112e03c4136822f073e1a1c47f88df057620b416d81c7118a069c46e48df850a225c181886d05aa089c46288dd950a016429781d691af0a7415088cd860e20b2462c68711b223fc38e82570bda069c28481d700b221a428c88c091872da443648c18b9e22ba45cc2ab161122c61508248914f03644c7489b92260af242fca6b118d04de419885f026d000e0018bec8b47000c2d1488f800627d2082c0030209108e00184228233000c08c48878006221a255c0030955222e0018c8c897b000c25e41f3800607ca32dc0030cb50a5e00182968653000c19448858006307a183c003060d220e0018c748c03000c300487f80062aba43dc003183521b60018a6090c7000c59240238006008a429c00311f92146001888e9097000c445431780060c5a2cac0030b292036001887e8ac3000c2b0430f80060c3a3c8c00312b11d06001874085cf000c173475d800620322bec0030f210b8600182e0810f000c043413785c61864171857d128e2944227801507360e5c3ae885307c604dc422475d897215f44a3844f11661d742e888508ebb2b1433bc625118d15f633b87fd0ba62f3c3ae857d03ce1f4a3aec963118d15f62eb857c8cef227433b875d0f7d20c6463862502d222ca3aec003001a2f3c112887e8cef0b8c33b8819024e1d7415782ab118e1f7c43188a9080e2e64418846111662cbc3e9475d824e09b411785e105c60e7c34788d90c661c7442588c710c622a420389170bda22cc2e783430eba15e41cc486385c6241c1cc84a51589217e41982e30cee206414e82b505760ae43fe88c70f7e08bc42f889d04da212e423884b1151217e41982bb056e21462ea857c9097135c4b14847818a119c2038a308eab103c4ef46778cee211c3aa8b04908f0aec46382b70eaa1e2c5808ba5179209ec30c8c2f0c4a055400788b309ae03ca3aac2b90eaa211430c4755814e09e44c14677976e27043aa81f90cee231c384844f155119de3aa867712c61f4e00187d28eab1d545db8b0104f22e92418c269050a09fc3ce87fd017615445774827883e17b2410c29f1641205e3d38bc110311fee21583f48fbb02e407c47bd8a5e0f0c598479b81721df615788ea8ef325cc1fd47198926184a389c713083e174438c47758b2e0bac30d477188ce031415784ef04921a3c32186330e62171650c860289df17142e5899085bf13bc16f476f89de2d820f9c4ef03e502d654080b48edb2d4c05a459f89de167a3b4cbf501691d964d880b486b313bc1ac475d98a202d23acc9bf01691d4e2778c1c8e9f2e4c05a474d96f202d23a4cba301691d165fd80b48df71bec05a473d923e02d2388ca0301691bb627789d28dd72cdc05a46bf939602d2359ca55016919ce5a580b48b0b161405a43fd87fa02d231ac6b30169170649c80b48b4b2db405a459d931602d2282c505016916665ab80b48b2b220c05a4593945202d22c6cb45016915ee4b580b48ac321ec05a4527950e02d2292c8ef0169148e4d680b48a43242c05a451f94ae02d225ac4b50169147651980b48a0f147c05a450392d202d20ddc1bb016906de0db80b4867f0cfc05a45018b2a02d227fc59d016913f62cc80b489d3163405a41bd837a02d2241c525016911ce29080b488bb149c05a440b8a4602d21a2c4ef068906fe27781be87ef13fc05a43918a0602d21c1c4fd01690d0e27788cc867b164c05a407f89de0d0a03ac4ef0b49010e277833c8083235c05a403d8a3a02d2019c5c107b50036171861680170ad44a34003807a0104005800d00060e4402186e5070618d42f080750bda1c9c4898033170901f616a830280670e4401987790c4a1da4001800b001a1fec3768635045e0abc3de824480eb00cc3bc86230eea002c006800300ea1874373850900fe2a1c3b84043870600cc3bc86230eea0034001800b0c3a1b9c0218041163601f21c1c0330ef218943b4816f07ed01f603a80b500fe000c005800d0ff61bb40198779056201f401987790c461dd431a8041007a21dc29581d30e9206043a7407f80661de431187750c4a1da42848513127a1d6203ec0330ef2188c3ba800d0006002c30e86e70c6a17843b6807d0aa617b446e807e80eb01d42a080330ef2188c3ba86250ed20034001800b0c3a1b9c020803d0abe15c42b583830eda01f43ee80b5170a00cc3bc86250ed2000c005800d0ff61bb431a85e104da0abc3de88eb0d1a2364478871d134217b40c0871107ed01d603a840b008200f4006800309d1102e03a87490c6a09b401987790006002c00687fb0dda1d1415886250ed21ef447588d90e3a08bc31187750c3a1b9c2f08043008200f41428c2b07ee15ec2f681d300fa271c27580b50ede144c3ac407584fe))) (q (q (ReplayFast.packedGroup 6 0xc5c0718beb01950c5e082804f0fee09dc04ecad70659013e082832d013a204c34b809d10261f64027812b0f9a293c44b83170d1a23c41be85d5115d0df608285530316268404f43178f2e09c408282ad0baa22bc0c582bd049620b405c88930f71013e08284910f2e09c404e8813020a1f64156804f115e154c0c58c97188221a40adc50d013f06f413c843705ce1c42027c105065a027c39389130f2e09c42958797013a204c08287d9055a08fc2fe827905d20c0c63482f902b62cac5c68087101a292402782d30f161c5c053898282b709e417c887b0302092c05c83170f71027e295879704e20274409810501e208fc2fe85ed0c3a22dc13c82e90af60c0c634851310d22bc438b862b04c60c5c59d8c2f05a502763ec809d02560df41fd82d5013e14ac08282ad0c3a22dc0ad85690c8e1e5a2b4c26d045e2a7446c871d13c221a42ff8b5b0ad2276a0adc105045e09b430e88b7055a056c45188470f72058c3cb88c3153917fe082861d0bfe22da323c15d02d6181404346118af622da1fdc09d05aa0fec09544438c3a04121fdc1050af60cb21bec7d9013a04ac16a81050bfa22bc28384830c3a22dc19e86b3022904ae2488104813b09b408287d9025602740c081890c4622cc08280f1045e1cbc2218507115e069c43e88490a560744142879717b230a44518089065a1d7432384aa813b04143ec80f1045e04ac12c872f0886141c45781a706fa236438e8623116614ac1fd85ed0c3a144c45b88690a0a1e5c5ec88a3013a15042d78c530b2e12aa04ec10501e21f641be88d90e3a08bc09582590e5e069c22186430e62141c45783fb0c3a22dc31188b30a5617b428988690a0a1e5c5ec88a30d1e18cc15685d5112e03042e2809d0c22191e2cb89870c09184607887d9020a08bc09582590e5e069c2218507115e0fec2ea88970ee220343dc460595ea165c5e58b5a8a872da40434507855a154c01f43fb820a188c459852b0802034428388d300860fea283c505149e027a282c2851471110e0828623034e04144598769065b187445b403d807a1d92095c22f020a1f64156869511b226940c08909115e091409588b30a560cb43cb85d50182225a196c2850e5207445c6822910d904ae3118104813f175444b409d820a187445b82e3105a17c43ae826d045e1f6415682d5013a1a5446c869f048a0a2c09581650f710276044882d020a188c459861d116e17f4136822f04a603c43ec82590e5e069c196809d01ae050c5f289bd03020154495409d820a20b42f882ad10fa21243b38073013e027422186bc865b069c0d68768822b149c5e5857e813f041441685f1055a21f442487670cb201cc33a809d0d0e1a74144828b03c6027c56d8114813b0ab41968245003602743b044e988ce2e2a264c33f01c912be49485ec89530cf430a4105916a04142e987f6820b22d42e8810486f71d742548086853309e4648426589061574120c4e90b5d048611882a10485042e2c088db136d021639389130e3a02145084105820a09c444b841f018203c445a810b0242204c00182790f72324441685810d1e2364336871d104e1424120850d0a2622bc434856718d22bc4629871705ce29c40754241837a01041328045157504862d38271083e030407a80f104a608bc12088b70992209c28485070ace15742b6856f189e22bc3ec89b70a1a062c4348a150d0e23fc4e687350a0a0dec416812115f60a6445183ab0c221c8214cc33f0b3a12bc1c88b0105310dee07885f705b60a7c1bd450581e20a7415d882d0bee0b6c1bdc1c7131e0dec0d380d1114614142c187190b39141e460827101e2030420f84c9104e14242d785830b6e090445b89b70a1a21a4274850118a60ee45ad85070fb2062c50a86870d1e23fc39a86330a860a7415d882d0bee0b6c4c7837b0c26034445184930b39150e306845308961134577857d114620b454a859c8a0f0b2c5568475089a15f43168a2d000e066c30244c98ece212443e871b0e4e1c7448988e712be23ac0c0829d0b9e22bc0c587d9155a15bc229820f0dfe0f8450c81db09920c6426e886914da191a120c22f04e2107c06080f10482257c2e788af03161f64556856f08a62da4283882712ae1c7445188e709560f84629831910d1141e284850d0a4d090646c88c30e3a228c413850916d212ac120850d0a2622bc434856718a509062d3833d0a4e2f2c4c38c4e82170414138889701e222d4459888f102608bc4e2810b05aa0bb43ae82eb05c60904611837b0d0e236445188ff0e3a095c41381a70a36144428a88690a0e22ba120c82d011208bc138841f018203c43b3884910fa0a7414f82a10b9e1f643dc88af0a2a209c38d87270e3a23fc4898c5d12be2bac18c8181185221a432d845d00ae1d12085c27101e2042c45185cf0c3222bc24985150e42297c413410b84e20304078810b11d60a744af818101ea185c30c84a50482166c5478b5b0b9e28145f388ae8217236438e810b104d09061178271083e03040788767109221f42e788af0a2a209c393871d12261924473894d0a86257c5758a1d01f209040c380d901a6228c31784ab0c9e3132461c68711fe27344c4488f9166041444b88b5111e2714174827904e2107c06080f106060a7454e868f11b219b438e80f9104e034428881bd04bd223e13c82311922) (ReplayFast.packedGroup 6 0x1dd42cb84a5014a08b2095c75d0af614342ee87970b02236438e85ed108603b65b484aa8127002c07680930fee0b0c0488214812703b4049852f10d202f445784830bba02b441680690f72042c0b5879681db024c29788690906177405e88af01d202b441680690f72002c3ae813d0fee042c3cb815d010e165c2d9812b01d904f6161890482570e541e340ed81d2024c241852f10d2177405e88af015a20b403487b90016085416187f702161e5c0ae85428193236c2c04093817a22bc07480ad105a01a43dc800b0a4e2ec42d785b70bba163c049808706f605745ad879707720e544348215136e0b0c39387f71226160205ec0e9015a002c0ce856b0a560e2c1ec8bb10b5e0e3c2c78b5b06f6024e04980970422275c0e940ad80160adc05681eb179e03a2056c00b056e02b43fb827f020a187445b82e3060502b6056800b056e09e45b740ad80160adc4438813020a01a43dc82af01e2002c15b8797151e02e4475868d11b223c438e86230c3a22cc45b82e30af606fc056814702e502b60058095013202441ec88af0a1a26dc263886917b6314c297820703a501a6034882d020a124400582c911160a5c2b8855f17c101a60828491088622dc00582c91096204c06483030bc220340b187970eea03b42cb88af015a1c6c4db88690a5e16bc2af80690af6210c62d40ad888622dc00582c9019220343ba8105060609fc3fb82a31096204c2f08159046e17c40b18797024e21243b388ff0d3a152c09581db03d2319c03488a3108612b406c8c33087e096c05e80ad0b3206ac1e04069801612945ad8605039601a2095c90111fe002c16480c9101a03b44578443116e165c3ba884b10260c0c2f08105046e17c4290822d0a1a131c0d381c1091e13e412d8069041e0fa42af88a3094a2d6a08ac69d11fe08dc12b8289034e076c11640ed833a15ac295820f044a16ba064c00b0256058c3cb82c91096204c11b82d5020a03b406487f70302164434388ff141a228c078825901a21a34478819d115e0a8c608862310d222cc08a82130a8215c42af89a10c3a2d6c2ce84a5116d04560058115020904ae08280ed00160b2409540ed84462032064c00b033207d409380ed019104ae106811580ca1d7419640ed8592203409e8bcc81c705042be40cb85e2167a052c1a7123a228a029c229037d013e2978b58807b275c108400b8016038c09581050bfa187445b833d007a120c2c681148017002c41680e300a602a40658797009e1fdc2b48897083e04ac08287d9014a204c30e8237116e0f5c24180c90a4e1504075869501d9029607181bc8017013c3fb80e300a602a406587970ad2225c20f812b020a1f641eb84830bae032445782b108ce154c27780eb0d2a03b45a38beb014a002c19640ed820a04ac07180cb0f2e069c0de88130bc209bc12b861d05aa1842071c0530152032c3cb804f0fee15a444b841f025604143ec827f01c622bc0ca85530a1a131c41680ed0e3a239c4a680eb178e13843dc80c910d206042978b55168e05fc0d9874081db038c0ca882d009e1fdc457850d01da09fc2ee80cb0f2e15a444b882704de2dbc40941958fb2041415385f100a615a444b804f0fee22bc2a9824f04ee06040ca89a101921bcc3454277809e1fdc13f812b00a6073c42b8b46849f013c3fb850d020a1f6402980a901961e5c2b48897083e1d9c0d3824f0f7203240d9880c849f131c2a982a70be2119c0758b811716264430184ef0dfa0c8c399830b03c206140bc41b5834e2d1a076c04f0fee093c02940eb8ab2239c15884670b89014e076804f0fee17fc4098273020a1f642eb88af0aa615a444b812b04ee1bb44d08869030214bc43d8b4703b22d5404081b500a603ac38b4277809e1fdc2eb88af0bfe204c13981050fb2154c2b488970de61cc413b8a5d065903b62ff88130256013c3fb84830e9a027c0de86fb168e0d040768bea8bff17fc02787f7020a175c457812b0a46191c28c88690b2a0cb2323c12b0bfe032c3cb804f0fee09bc2f081050fb2175c45785530ad2225c20f85ed0e3a156413b8a2b0302020c434861d0ac222da13bc105053a0b1413b45ff81961e5c02787f704de178408287d90bae22bc2a98569112e107c28685ed0e3a09fc4a68559134206041288a1f053a09de3dc846704ed15a602785d90fed0f5e0ca81b709062d1a18bc007001e28ac2ec80ce81971f6408280e3115e154c06540e3809e175c3fb40cb809e1fdc06580e3062e03a4141810507f60b143dc84670ad1038e02787f701d20a0c2f780cb01c6204c2f081050fb221f442487670e661cc433c86f302d610dc26389a106fa05740b184df030a20b404387b9046e17c410b85d90cba225c1eb846711f517be284850d0a32145443488b300b2075c37581bb02ba021a2b4c5d9112d10de082862311660fec17e857a87f70924181437d856a0c1a18bc283020a180c13b85f1119909de08286030be20ad441640cb81d2013c3fb87d9020a0a7415382b1105a1ee417180cb16062faa074c32d0209039e02a81d881c7013c3fb8277020a0c5c07180e706fa03a42f885ef105a22dc16e82b51896305441c40e98fb204141be87b90562013c3fb831701d2228c07380e30bb2175c44b88cf115e119c1e486230aa6180c45987310d960f6c18c886917d618021bec04f0fee)) (q (ReplayFast.packedGroup 6 0x9ac61944b184d631aa056c5e7015912b601c8a9689470abc42344a18a9a310a04ec285013909ee13d88e4893f179c3aa449d8a1e247224dc54d0a2d12461358c34891714bc28244818862132223ec26b184511ee1438a9088f314ac541443d896210f20b9c4b102e511de258848a878f12c41e34471896212b2005c4c5001505b60b6800a82e305c4005415f82be002a0b0c161001511be24d800a88db11c4005444388de002a21cc46d001510de25f800a886b12e400544298852002a217c42f001510ce21c800a87d3130400543d78986002a1e2c3c500150efe25d800a87770efc00543b7896e002a1cac4a300150dd624f800a86ab127400543498942002a183c3bb00150bc623b800a859f11f40054277876e002a12ec47b0015093e240800a83d710d4005419388f2002a0b4c169001505be219800a82bb2da440641058026004400486d881d303a4005804b0082218431388890ac2188444840e9832604140208861074a03c40b7878f04e203a4405815d085e10cc43c887501b203041e48b0681d30104430804b013e03a20aec16f0f1e064c405822f04e2012c020886108ba1f4c0b481bb0f6202e42e8887502ba07ac15582a10fa22cbc41241eb84e20104430804b18d630d4068850310f1057614e830116462892095c33f07210416448804b0b321f4a020c1050016097409588750836010428d810500160e9407882710182209c38d8727139a244c50b815d111a05fc318889109ae20920aec12b10ea106c1d083a30082146c13880f1104e1c9435c8351063207aa095c0410ba20cb2020c10500160d1c025888909060104448867306821472020c0410836057443a4041911203c4020812b02fe1c9435c83a30742173c440851906a20c64127412b8bda187428c81eb11190106025826904e209b43c78041101504163108891025621d408285d5110104160828519112209dc393891300960cf42418625111a15ec4ad82e30a4e202c412856f04da0af43e84277884203c413b412b88420e8c1d080f10256220428c831906a21ae439282778bda275413882f082bb17440bf41478cbe17b20a0c3a707460e84263850f06322c52025c04b001609dc07241058c4e2222072c6251119012e07284c71102051c07284c711020b3c44881411112012c08283070b920d240ae878e86930e940788a9d083e1a1c25e89cd142d012e07284c711020b3c4488105060e133c2e385c9107a01b43ad83a507460e84078804310c2144c056887914ee21d44f0841b0e4e1c944e889130d72091454e8a3706aa006c02540ad815a297c3aa410582d21ec4157810482830394263814111010cb6311888c860f0b3c448827104da0bc63c7869710150b3e0bf827781ca131c0f5c5cf110103a630f888881cb0394138826d0f1e202c34b88910c420652072c0f101d2220428680a512021c6c2f680e502fe188400581938ba221d420f825c81cb03a4440850d01e202940c988890e06244c44881eb111a189400581690f62039415788eb017209760b7878e83d703c407488810a1a0294480871b032622242f6889103d6093e2e88874840f0aac48441eb882e2784203800b10c212f443c419381e203a4440850d014a240438d81930f1e06ce313819582de002a0c9c51101e209c4413862310ea174444640e981d222240a0c623020903a6074827104da1e3c405869703262242074c0f101d21c6c48080a50a2621840a081938b9e05fe30e888c828303a438d89cd01e222440a0815d0f1e175443a841f097a30da074c52b01d21e3c0bf800b0c4a188444688910ace16bc2cb886c82ff03a43c7815d10c227840a3415d8a5610e402c8af9127a13ac39441478baa21d2074c0e90256002c34389cd01e202f4430852b127a159c44685d510ea107c61b861d097a2242074c0e90283002c095c625020b173c44640e981e202f443085d510ea030449f85cf0fa22234156861d11d62244072c883101502f621389de815b103c1ba40a587460e9c27a40a384622742049c2b7060d01a615b8bbb1019009614083fa8017002c03480250f72024c3cb827104de1fdc40982cf1095024e01281630f710096082832d004a1a5c049409d90da06e44ec8954808323740204093804a01a4134800b102609b43fb82c3020a18741fd88b6804b01a43cb802504de204a012c797024e01a4134800b020a09c43fb8199058607d418b8093004a1c5c051809c8127041400580690f2e09c43fb82690bb20b0c0cc8127062e175c0fa85fd126202740de81b9014609740678349005631ec10681f3163d01a60828491020a03a4056882d001602f445780930302064c0cc819b0fee1c5c078859111b21c74034828507f617bc10585ed0802029446980e5008610da052c6970a5e14142938bb1037d01a608280ad105a024c0c0800b03321fdc2c8868d11e202f445780e900d21ee43cb80a510d204ac6298c190dd5024e05e88af01d202b441680690f72024c0a0827f050a1fdc3cb80f10b0202943438869120214bc02b83c30dd616d40e9850d098e2b220a0c09300ee01e405e88af015a20b403487b9001621fc434816b0f2e02943fb82c3062e042e0488b48814b03c4085409381d2002c049855f0ae22d6c05e88af015a20b403487b90eba15ec09e850d0fee04ac14283fb009e05741048869010e) (ReplayFast.packedGroup 6 0x16fa0dac5bf003e1e8420f81b50bae22fa0dac81d003e1e84186831904de27f42e988cb10e6188c46485490a1a06d441345498c4a13ea22fc523101906d6186831910e6174c465845f036a15042a488c90c4a14120dac623119206d42c185e90b69117e2978a6a861b3194312830d0e3a007c3d0881d04de27f422f468b87761312272c62502d1117e2f689b714d6143422bc4fb10e50c3600f87a111ce0c3434587c2861b2534473801f0f4209fc3bd82c50ba6232c22b845f015202fc057825103ea06043f1855309ca171c642830c8d1702ec345445f91ce0f8422f81688d3f0eec1b446978376075a345c68b07c119562aa85450ca91a2e2338c6489cf106c28c831909be2f1c2738ae50b8e132c00d80b307b618f422c846506e1007e2e9801e8cb7239c4a683db07c20f2c1e680c314ea19560c284c28c23239c4a68af28b8b29ac46545bf8bb2228200fc6051195007600f801d0495165644d87268a3f062c51044f78c3e227224ec2e1052504062eb810081cf039c04344358a4e0cf45e585b50afe0f143ae86b2820324942fe81010caa1714241861d11420cf42938bcb0afe2b8c292851f0b2a0d04312834886f7110c167872a85f30d240a0c1710eea0502080c68b0f26127413f810104de203c5be82f90ba6021c44f862502e1040608088650caa0dec21a83ba86f7127432a810110ca14bc3458793113214342ee85b70b6a2d0c2a08583036a31f42f68401082622542df817106f61bc20dac50d098e177438d871d1202253427b89a1030206d224ec8a10c4219540808865114214bc1dd85050b6a14e416f8611120904063458100886b18944924101924a18942e287d51132196c407879304de17744db871d129a24942a98ba9031a060438d88ff068e127444a827f0086210408082b50c3a20a445082370b3a1d7416a84b48203094458c8101086a0ffa25ac0890969196e13a849d112a195432d8a5d058e227c312834902e21dd4428449d868e2264263840f093a1a5c450827315ae0ba40688c71034e31cc38086bb122a207a34bc49d0c42187444f8673858e191e03886728c230b1c25cc61d113d127632d880f093a069c34b849f0e361c7425c894d0f260a0c44c85c50faa24942a98ba90c22060461286468d2f1a5c407449d9132127434bc26f0f261a2e30289248d070ad417189048cf709cc5b744bf82e21d72222c2370bee12fc1458683088a1b1424a46758222044c261467384e60c0a32fc341070519761a483f48bdf08541078091029516fe20085ee8297052c2df45c5924a17145f945ef97fe17ba085c199058609ec09e831705ce0b9408545c58c3a228431281710b89196e450861d12491966217800a8cab227431189248ca705840b880868bcb15b42f246478eba1874450463f8a5e16ba08cc2bb178611dc0f781188c6f0eec1b3461185020c0c30282c7113d181631281948bff0f142d945c58eba171404383950c3117162cb877506aa17142d9830715ea1caa2e2c5710abe1caa2dfc223010d141629785048b3b0d2430c459380ae074a2c8c2af096d15a615b8557860605c4170455188262252071c11f01c513ee1dd840b098b05c40b084c4863b0cfc3fd840b0b250106020831c828b01040a244f38082155a261c04111c512d602084c2861b01041864449808211221d3c04116990b6602082d8874b010449043a3808218da1d0c0410d590dc602086c286df010431f436b808219621a8c0410ca90cb602089fa80e70104039417f808223e2082c0410ca503a60608961104d03963a481bd13fe0d02052c26f12ad01c60b882e680df1ed454e877e80db187c3ce404b939a23fc2f0841f0792036424783ef09e6096a020c0e9111a1894020804b0fde0dc4036807106d60dbc03785dd07460e942e2887501ca21e42038b170dae19ec0528ad301d205fc448888d04fe068408288610a5a2d543118889077626540a0c161010d0396074888d0b7e0392082c37100da01c41b5836f00de171443a80410bba106c0a08ad30a26012c3f783a707460e8413f832d111221dc0d38c7909f601145fe870081cb03a4446817101ca1d742b440e58b3a1864448404181d222342a880410b8a21d41b8836f06d601c4037806d01ca1004203841708361d8c430833f08160eec25a8367126a2c72072c0e90b220e8402088810c0a218428c85c510ea0c641d183510d6a273430885ff01ca0c1c19e81048c23171443a83a510f2177c50b41058692261c57181048c0b17fc07485e9111917fe24180e9111a1874448833d0b6917be1a4800a8bd318941dd44b58816171443a837106de0dac038806f00da101c20b84b50ec5179e19f842f06bd12d619f842f07760d7a020c4b510c201042eb87ee896b03a40bf8891111a18943118889077612d22e2c5c501cb03a407240a58a1a02922e2c0e9111a17643f7804100960cb44308889077612d42b44593877605bc237833f0b260ca41af45bf869215a2052c4c701491676074817e8b2305fc448458d860e0bc400545698c3a22422a8c62311110cb6074832c8a2f0d24571450f859e1832282c3bb0b6d06de0db812a81d303a42e987ee89af0d2430a44c9801605340b884c5810e14042da43098bd60c22261c5e9185113062f38a12897f0b6c5ee44bd84d6154225dc23f13b912e620885be896f))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec3f183c50eba16720bdc6250c3a05ec005415f843a1b3c20787d7084e1e042108401068e0d241fa804309ae13fc0af451d8872291a235c41b0191118e157815d0f450be619e84830c3614741a48340852f061c2ea87da819b140411640c9819a1f14064827b818a1e8c060825f82c61e020bdc3490fc5033613f80c90c4a18743f180cd01761b5a066c7a3019a214a064c625033e1b3c01387c70bc20be43eb83c90ca606543ba8781092609bc61840a38906149a013c279004d01c6231846a804f028c038817b0fc6009c3e783030c3a1f8416380c90f8905ee52e809d0f0205ec3e286cb05d2009c3e786eb053a266c3a4874d04f61f6a0cfc6230fbd028e05187c50c421f8c0bdc5d30e821f82051c6210fc60ba401387cf0eb61c0c0c086250fc2297415d829d0f92189c05187df0a2615ea013c0270d8500be31087e2804f009c12f862115ae1f8a013c0f5004e097c3ad87030302034459d802f0f8a174c362402f8eb61bac36580c11562091c1258231053a27043e44027852e1d6c381862b02f61b9401780270d3e1e040cf85c08d3f10c4503419f8bba0a5c315875b0e0605ec372825f03021bac0cf81a30f8a1f6c365850d0bda03a438e85cb11ce098455b81b9101a1e8a14bc2970c6d097e038825e852f0ba43f182e70c3e1dbc3ef425f84be0a5c2ce87e2852f08d43ad870304be05ec31586e5004e2214217818105460a7416382bb0f8a1f24051861f0a121a7c3ef425f813a1e043ad870303021bac3eb85df07921d8438e8297053a0bf43b1823f0d96273c2f687490e9a1a1c34787c905a618cc4f1825f079e135436ac5cf0fb5097e3b0875b0fae177c37586d507921f8c384849304be0fb23b1c761052e1b5437587d70f8a0b1c3f0861d0c461f8c3ef8ad701a22b1c24981408ec31f5c04e87810eb61c0c0c0829711ce2364375829d0ec21b2c4e747618dd61f1456582c715c21f82051c75b0d96028a3adc6eb0eab107c20b86d68e071c0c17487e305ca1884329473396f60942381c6eb0e661f14181874d0f460314381474d8e920b343f086250d791c0e39987c501e21b2c181829d0e921f24118824511b21c742f6868f0c661a1c4e687a305a61c0c3a687e28e0717b428487028e9b142437587090e9a189c48b89370fbe1f5c189857b094a143463084ed0fb51d3638484930dd616743eb825f158d1d2615d87458fc2187431186250fc61f7c5b486528e67174c3f087330fc61d0631287228e67174c11a472396fa194a38bc5d104691c2e24185b48c6f06f422e86368dd71f54375821c81931b2c078809d04f20a6400187810e221f243d180c901791bae37586ce8e0709e40e886210e0306e432946eb8faa1bac37846ff84f20bbc32946f18fbe1bb6311821c8dd71f542e887e116d2189432946818ba21b121c4c1a714de06f210ec5d10fc106be31784f509f21a0410e81ae846b18743f0401d84862d445968233046a00741c446e78bb21f520dbc45d036d1b662ec87c48daf06543c046cb84e21b0a362c6250fc11b0e04e8780865305bc19441d98a5a076212fc0d115ad06963b782e6801f09e412f8c7b02e20524002800f034a073c43d805a8d7b0c0c0b482d2865314bc1dd85050b6a0d7c1f5853906511aee20485531705053e0a784508d6b09e4356c1bd08ba1c4431bc27914820b9a2c5c4f10545133e151820b0b6d10ce48b80c512e909f6297827c872f18743ff427d80b210cc31b40678f7a00c443f403d86f20e5c033803c838701fc0de410398e6282c267858a813b027408181c284f7173c169409d813a23120e2c61f1175027604e81c504fa09ec17e82608bd308c445841c3813a09f40e1805505ce097a2e2c61d10e116fe22584708b73187c2e2453d8c3e22fa278c627091b1884464416d84da20fa0afc16d02be021a244c2cf08860052242c1a70a12160c27883f687fb04ac1fe81a701a2047a22fc61d0f3d108e310816881b70f4406d83ec86c3168c3c1430d8b4620ba168c5af00b2014e4be8052858309e452e87c30c420a8e13c829780e20c0a0dac279037a2e9209cc255017212c2034c5fd05460abc385883700d21f0a08dc17102c2021c28081bb0e7901a624682970272046c3918068823f03c451140b5816a174c40080f1023e06d42e882cd1142183420d8453049e173c45f85190bda1c74473816306c227aa08fc5d3100202d42a085670ade22fc3f1818b01e2174445081b5010502d608f85d11142173c2e988bf100206d407880b50fc6062c001826502c6207428689710f4102d6439811f0aba0b342e788bf016a14341608485114203c416883c3084620dc118852f02c616bc3d0853d091203a2168c9b5023d0b0608f8275859a2f0a0dac01f100209b4001881c823f06d416887e304ea047c1608c0b1755047e3f18275023e280417f802284eb06d42e988010b9e22fc41b829f059a000c306881d0a8200fc22f41b588ea298a085c691104d029e400801f836a007c162884a803f174c465810b036a09d416e8711056a175c2ec801f138216e413081b912f62cec0538b730dce07cc015825082171f0c41b88230c4a17c40da86231192042c186454985ce29c4428430d861a15242eb88730fc622fc28c84e90b7d15260da82750a5e027c1dd85050b6a14e416f8a7100e90c3600f87a1083e) (q (ReplayFast.packedGroup 6 0x1f6c4db80c90e3a15044738ba10c1905ee3c080b702c60102064c9b70e3a239c21380c1188902de01787cf004e1f1c13687c50ba61f8423586e6808300bc3e780b70faa11ac3f0827b016e1f543d1801b05421f240208781005e1f3c23585a30fc10106062802f0f9e11ac3f0841b00360a7401387c70bc2173c3ed8bf70a3226dc257871d0b8e239c4a689f909bd00be02087e10c4a01043f0801b005e1f14157819e805f1b9c02087e1005e103c3eb4041819200bc3eb80410c4217443ea85d30f8a1b5c01387c70bc209b420385ed0e4e192406c817a8193010431085cf0fb6142428a850d0d161f7a020c7e309ae00bc3eb85d10faa101c01387c70ba61f1413685e10bda1c6c4e688ff00821f8c2e887d5004e1f1c2e987c504da08bc01787d713121b5a056c6150c2e0bb423840418ba21f5401387c70ba61f14136802f0fae1f8c2e787db015a29ec3d185e1080e17b438d88ff045e27344c4825e805f010421587d5080203243f0827b008210bc00d829d005e1e8c15087c90c421f8c1718398805f049c020840108561f5406487e108621e0421785cf0fb606440bf80ad005d05fe06080270f8e08bc064826f003617843e58743104e03a438d871d031e061c47f869d11ce300456081eb17a228645a786a50566152c1e086210fc608bc30c82d50eba1cbc12c828f011208640bf41eb804e1f1c2f0826f104e1c744a688e70e4e192411780e9030e063c38d80c101921f8400d829d0f961d0c229860d0a821b2426c83d5091e07ac2f985f90fc6241c3e441eb8986309c11c4191880203243f083f303d60ddc0c88b9a83d703243f085cf0fb6009c3e3822f04de17843e5874303d6114c23a8a470a620c2c284850d0a2a1d643ef430b97f2030441380e90e3a061c4738c3f17a23004261423583de20320f5c0c90fc2006c14e860d03d6129401741eb819206443f0419f82d21e8a020c0410fc21b3c0f587d500821f841a98434808308d43c080270f8e178413781eb0faa067c3d186d506521434413871d11ce02ec20f801b053a0c2c306845307c201042e984dd010a1f12185c541008307ac3ea819f0f4608d43c086d50652131c28680270f8e178413788270e3a2534270818109be0c8c18f88e70e3602ec20f801b0f961d0c2e987c5045e061c1858ab707ba10d422c80410fc50c2e01387c70bc209bc41387270c921c6c48080bb083e0d1c3e58743061611240d387df01fe14bc602432983d6067c3d182350daa134c00d829d004e0cfc22e85d30f8a0a843e485030ef2246c002857d00ae251211ac19f0f46006c11a87c9054209ee2e987c4846b006c14e8886833f05a440686210fc62da40cf41eb83d602de3d1801b0bb217443e282af0fc1006e13d823500361f543aa827b004e1f1c21687c504da178436a83290fbe12a405b87cf08c6236438e85ed0a1a18843454463885a1f1401387c704da006c23187d4816f10b43e280270f8e1b54136801b0faa178428e8519016e1e8a254c3290fbe10b43e280270f8e09b400d87d50bc2142429785ed0f9e1c9c28e89130a2d0ca630f827b804e1f1c21687c504da006c3ea85e10fc609ec3eb840701921f8419487cf09521e8c1cf88d90e3a17b426bc0ad0da912a600d87d504f61f5c21687c5004e1f1c0b187810c7205a2194c01b0faa09ec3eb840701921f84194851d0f450ca600d87d5080e03243f080270f8e10b43e2826d018a243436a427b8fc6009c3e3842d0f8a09b400d87d50bc20ca43f0827b0f9e106c26b83490a3a1e8c1cf88d90e3a27842f684a90a361f7a28ec0270f8e10b43e2826d00361f542e781630fb6266c3c04517873e1e8a26bc627004e1f1c21687c504da006c3ea87df09ae1c9c4898463873e11f423144d784da27544f085090a321a9c293427b86521f8401387c7085a1f14136801b0faa178421a841704f623ac31388d90fbe1c742b08b690bda12ac28686a718a509ee21687c5003609ec3ea446384be1e8a21ac4bf0b390ca600d83290fa910b600d87d50ba61f84194c3530192107c36b42978c4e1a9a0c8c62718c105ee20f80270f8e09bc0b480f901761e8a00dc01b0db1057e15a8904828b113c0a984708037174438b87e3003617543f086250c461f7c0a2840b0869051600d87e10c4a188c3ef87170fc610b42ea807f065102b628685150ac21f7a00dc7170fc6006c37687df067a17443f086250af61d741e2870a803717443f08623004e1f1c13685e10f9e057c28985ed0e4e244c47585d10fc2006c0bd84e515161e0200dc7170fc61f7c01387c7045e09b43e7815f0a2627442f085ed0e4e244c475801b0ba21f84340816905e210e43d18a47016214c428b858f0fae009c3e385e102be09b428985ed0e3a25343e58743052e185451e84930cfa02b40c885c7028910b621583bb0692145c2c6851d0015103e20380c886a7105c0644283954a18bc4d38c1312bd0766141805903b1090e2e887d4843b143457f895c83d7174427287e0833f189c3ef417b8de217443f086250e86009c3e385e102f61f5c3f085d50fb61b64117815f0a3209b42f6819f0e4e244c121861d0fc6061c475801b01521c9435c8347068203d43e581eb07c60c4c272876d0f460ce40588bd706a5067e3f082af08c61e8c21187e282f717443f0819f085a17443f086250c3a) (ReplayFast.packedGroup 6 0x18942f688c70ad7173c1a144e5815a227441980150f7e13940ca879d083e15ac3fe85250afb10d4454456b858e0c22292c0bb054212da272c833015a08dc44e80150f7e231c2f8843511521234025c26f15c2012c363448d832a1e72052c0bb01490d8607884e4815b227440c80ad0b9e231c31284d714d502b6419809d0f3a00543df8361091a135c46485db015a1396138858111b6209a246c361117620cc13c82a9002a1efc04e879d0176107c23084f10c4a256c1748a5d118e160c3888261058e17741c487fd0dfa09c450742a9802a1efc15082a918750d8613c8bad06861ab2185c42907f102b63fe85d310bd00560b4848d1062005440682cd06c100562b5879d04d209fc13c87fd103203c4117857d113a107c27288c7059a0bfc406816909e200542cc860d0b9e22ec1a185ed01d22bd430c871b03162aa424989cd094a1c844544015883e03c442a877308a6093c2438475002a14c42e788bb061614245d683430a4a13f419f80ac8afb1744418456b832a189446382cd032a0ddc27845178bae1ff21f7c5d90ff90f463128c3a814308f408880ab07a2028436d83ee83cf079c00d420d841a006a049c0930035103e20787828997186c1a4816909371dfc06c87b688670aec14a42cb82021fca020c08316ea020c13c82cb14ba0102165c0030efe0a643c385cf0f3217443c98083053a0b1c1658783003608c4062818b086617a43ca868f0d1a18cc47889f10f1a027c4d085410c42314c07687a08107020c163808300da1e84184c4bf1209020e3c180830f3a145c3c2866f12ca020c3ce85cf0f3214542e8879301e20c242f684350e190c2618486150c3208ac3294309845e17443c985cf0f321c9c4898aeb0e3a253438d89cd01061e7439d878909260d541a487950612006c165856a861314542a6818b16ce126c27084cb061115ae11780830f3a173c3cc85150ba21e4c2be877f14361b4c1cf824708a60a840c0860d0f0e0afc2b5457d849e1d7c306856b8af21fc228bc06d0f42135e13c872281c711bc607845102c2048a036c06d0107135c2e98783155a006c2e787990316020c15d878704620a7407182bd0d1a23c42b5878d0a32274420d85168ad70eec293c52f0a0a15044d084c481c7173c2e9878304d2038c33741a5834a18da071c08309ae174c556817105fa194c0dc8549001d020e26b85d30f0603c4556801b0c1a173c2a08799031617443c980e307761e3404182a30cdd038e26b860d0ada174c3c18aad0036173c3cc818b17861fc42a0852713421be448982a303161e14337822f142a0af410380a90f0e038c3bf45278906131226bc52709ae0994127877f0326286c1f484d70aba1e4c22985b70a0a14ac3c687990836182418c82a307c219bc4738a92844715742c7853f15c6185c11183950bfe021a29bc369085e01fa26bc44309ad149e2e987828a3b106c34889e08a2f17443c944dd8b66165c32944d7859e1fc2268c56b003512a648c801a83530b5c0d4872e892b069c2c9447f8bba2822238c5d10fe5077e2c481df0a6d0676296819d0e5103ee06c840901f50f9e165856f0bde0c0a1b9c3c901b228342048698865b1cd419683730746134430986e3079e0f9c24a446b80260024008831088c70aac587445581b203042048c0c889308c41508b0e875f067400d40978b6a2f2c1e383af00f2025c216c97d037d10ae21582cf08fd10ae566824f0f65108e11b82db1331103e20f87f30ba2104c3fa8425072e10d4400438b8716006a1fdc55d13710fce15b801a87b70adc59743a185c62e641cc4377850a0fea1b0c2eb060508861dd840b0bcd07c652481f104420fda1a9c2cb00350ca62638319063e1122147c28f0c461f02173c27104da1dfc04e87a6851f1eec160828f0f4e0b9446a87271226187c3e182e70efe17443da82e501822354393841f0c9203e406c87b70c4e10d2173c2850ba61e9415e801b04922e62172c26d0583174c3d2428f851e1e9416382c0851f02743bf82790b4e09c446a872712260af400d82cb14ba162a13dc5811339097e14c82a304f2297404e801f0f4220dc40080f104be02d418187c305ca0b9c04c87530a12160413888db18f9097e13c8a5d0546189c4644259817222e2121c2b7059620d211ac7ff06c21f9a10fc42907e907ae2a285550741067e22a83da8323087c604417f8aaa1514473851906322b5432d417b854a17dc3a88b330ce905761e5845907b502de18c841b07c21b44366867911e22ad44f9818d030a15540ff86750265010631087a0804f19bc5cb878280471744013802302d22274310815d1141008e00d80230c3e22842cc880c804704043f985cf11322d9c37c8913057a20a44a6871d0a1603c401182850c3e189c2f687931142104c21a8894805f1744013802f0082000c407404180820a143c985cf113202dc4108828816f02dc23a84870e560b3411a40b780820a143c9822f01e20b3430685cf1132062c41089b710521c9c48982470152038c2f2889d0c4e05a2020c2cd060605943ae84231141009e013879304e200be2e987f2804f02742e9880f04da1fca00dc74504861d1405b804102fe093c00d829d0c1a15042e787db02f600bc3e780270f8e1784064827a82ff1d1413d8745048605ec0608745016e00bc3e7801b053a009c3e385e10b9e))) (q (q (ReplayFast.packedGroup 6 0x194c1fa80430a45070e1e981cd04e203c442e877b068e0eec2ea88bf0a5e070c1f2831d0a1a131c2f6871b0e4e1c744808913129a27a400e8187031e18bc358833b14f213d20e1c16f0776073413880f1091a1c9c21e8649122622b40e68271096e207412580ff030201141b381c303a512362ea88bf091317b4222c50d09f5073620f88a10baa111407a8807084a107c4508413115a0c7445f84c70a1a0eec200816102d21f0c24286870d1a2404478852f0a0a1dbc2da8541010e160c11489a109be11fc0c08313066e07340e84485917e09c4475827b1172207423cc27901b91116212843d817210b60b487c287ef08bc40b436f86de13ca0ebc42d03ad0fbe05c8590866b229431c879880cf01dc62987bd00ce0cd21f5c5e104de318a1f3c3cd01660f720cec323065102fe19180bf13d9006e0ce801a83f30f9c00d41f183f207c21edc4cf0035008e0fc802287b307e435e42438486006a007c1f9001d00f601e801a87a32a7c00d43cf83f22dda1d1c5ef003504f609e801a8743169400d439987b6006a148c1f905210cb60fc83ea86170f6400d42ef88f2006a16ecbaf00350afe15f801a83eb07d400d42d38d46006a164cb9f00350b0e5cc801a856f07e458042a98e5a006a12bc85b00350946556801a849325dc00d421992de006a10ac92d0035084e498801a842307e44a4406580ca006a0f4c1e9003507960f2801a83db07b400d42098412006a107c5650035082e2b1801a83e707e42bf41ef8c5a006a0eac2110035072e109801a838315dc00d41b18af2006a0cdc20f0035066610a801a82ef07e416941538abe006a09cc571003504de2b7801a8223082c00d40eb8336006a067c1990035032e164801a815f0b0c00d40ad887a0fe2015c0af1469005606788c70ba6032c3ce80ad005606d440c826f0bc2033c46382bb050e00543fe822f01d613c409b82e3086618341d08619073217442e7844d02a616fc44e8477073a08540c081cb038203a40958bac81d703ac06788c7015a174444e87fd01961e7401581b5103209bc2f082bb022215042e788bb0b420324437845d07ee06ec3294111819e231c05682bb0c1a12240f7865281d702b406788c7057600ac143813705c618343598488819f032c3ce802b015a00543df862514d60b8c0da86830b3a1ff45b188a9055e04e2065c02b019e231c535862502ed00ae06588c700561e74067c5a30159032e312848d00570444463861d015a00ac3fe80150f7e044446381b1117607cc05c80cf00360adc157862511920b8c2ce80cb027222a2067c18b1172153c2ba402b815a07cc0d883431176044446380f50bba00543df885504fe0ad40758251005617640548819113a107c233882712ae1c6c38e88a911fe239c1ee83e10b960c8c0b68293052a213c1a2891b108a033c1ac81d481d700543df81990bb2006c44e854f083e02ec41380eb0e3907ce056827104de1ff440c82b50cf500ae16e82b504a21ccc2ec80cf12f60bbc4e0802b03e62cea0d8c1b104e2145a0d8c111118e02b400a87bf0c4a29ac34182e30b3a1ff445482af09ae04e620980150f7e02e440c88eb0976036409c868711fe047a088c0ad0222232415d82e30b3d044608882690bba02b400a87bf0ba2174c2e7889d0ffa22ec1a180bb104e1c9c4898621117205f600d83db0ca505b616a84b505c1044661c85d1113a02b414c881904de0aec2ee8015045e173c1d088bb068623240748621031603762b4801a815b037431288c70ba202b206ec1111032135c06e80ac822302b41f78111002a1efc05c848c8223123441980150f7e0a840568111119205f40b684b7115105b61a4830b01a205b416a859c82fb104c2be4111815a183c06ec5d110bd02b641980150f7e21543b9889d015a094c2f0823707a205f43fe82a1018a09b412286870d1e23fc34e89cd0e6a18cc15480dd083e0d842a58441022206c410c85f705b6071c25d8445090a184a10cc773119218a42cc89890e7222a41b58089095506c611b82d704ae086421182890c52170c2fc8739070e0e8a088c26d046e031415082450d0e23fc2f0854b13860d8434786330c8a118449b8a27026a0d3c00c808b020a01340d48bd681bb05f43fe889d106602b413680150f7e0f443ce80dd0c42112446488a90b32092443140dd82fa1ff444e8833015a08dc13680150f7e0314150824511b21c7434786330d0e0f442f08855022222a420383c9128611042f6838701ba23240bbc5990ca5037634e88ff0bee0b6c0e3898f08460f3c10c817701ba135429a832c82231e740be87fd113a20cc056823704da00543df80c505420914343869d11fe0f441f284a3119217dc16d81c7131e108c14582190362043c088863a894709242ce42a982fa1ff444e8833015a08dc13680150f7e17f442f84a31152189421a417d8bae02b4272879d04de00543df889d0b160aa41e885e1106622ec0be886f0ba6231c2f8861d11920c24161801b0d7622a419f842f0cb905f600a87bf0176107c4db83190e3a239c62283e10a82114c233817d118d13962c5819485530aa441943d187a2232431083d1119218744638c39113a0f444648833002a1efc0ca879d0c3a231c2b5836087a313942c483d08b17174c33b4589913a139420b80150f7e118441980ad0bc20a84062826d0d22) (ReplayFast.packedGroup 6 0x32c0004003803e2004001822f01e209b403787a100d22324076811709a614540a1882701d21c9c0c58913029605f413d414b81da02fa0a1c06f0f4201a44648ad90b71045e03787a100d2232462385b881db01bc07687a0820b0cbc2c2406f80de065205ac2ab073d0036218800c80df18944658c4709e22e9c450841709a618944658003003e200413680f1016a000406284610b4620dc22482a1115a0e7c348868f0bda18cc28689c900de24da011c2ab00460002076c06901d7189c00a40e184ba0002001c0e101d620dc40e801f1002000c04e80010f42160446c871d15b2207404e87a1003e20041388069002a09e407888270a361444356887281d7207414c80e1903a02743d080690b720052069c417018a2b0205fc1690001029e0ab8a728003029c3df80010f6a188c4d940a7817e029c30e87c2817f1f0400089a2814f00043da85d10f82189405340ad8a5e2ce2053c4bf09ae1e9c2f080a711aa1c6c4e681950efe050424983490f6e126c20983f10156279417c40ab87762d0c32940a780021ed417385d90f49028e27084df031a0614192400d88ba01640db84810f21000600687c10c4600043df8483001a1f0405187c3067a16d42bd875d0c4a0f12051c00d0c3a1f02012c1e70a410036000800d004a06d43d34025801a168c012406f86261612012c00d0ba61e94117802511aa1c9c3248913050e17f41e987ab0e7e1dfc037841f0182091c2e787bb031603e415980d30be9009601282e50f4d009614c800d858226ec00687a905ce0d4c2ca88d4801b1ea42e987a50b9e1eec00082e711aa1c9c48982bd051e1efc128813704ca0f4405187b30f861884221400180021f0430e80010f821f0c312800d0f4a00043e086230f7e029c56580250efe02ac46a871b139a12fc18182730ca61e9c3ba859709260d242658ac70f6d029e00087c1001a1e940ca877f0156235405687a70d060c243d4829d0be208dc05340ad801a1e9400087c104e61d02055c0010f8209a413787410f4d029e05385d70f75029e38e8559129a1c6c2ee850d098e154c26f848f07aa180a006c0010f8200343d480a7055a1894311819507a60b9c46a8727122601bc37f83f6814f00343d482e711aa1c9c32480010f820fcc312861d110e1f0c151877f05c616743d3841f0182126c07c400d85ce2354393891300021f0411f83d308f608c4302806e8003173c2ee87bb0a1a003405382870ba61e942d1829905ce1dfc1fb80e9030e062c00040a7801a1efc3dd850d0bba1ea4053877f015609e405f80ad0f4902fe138823101d206040c581f8815b02ac16382a30c42097a055c7a9001a1efc3dd87a705ca235439389130156094415e82c081571e9c17288d50e3a253439389130f7600343df80a70f5202ac2a081370c1626844f982bd03021ebc3d283170a5e09fc5a38303044e06fa055c4530f4e0b9446a871d11ce1eec00687bf014e1dfc20f80ab0ba61e9406083e1088e0c643db87af18a603b2055c7bb001a1efc053877f083e1e9c17288d50e3a239c2298bd10f52177438d88ff0a961c9c489869d046e131c28687ab0e7e1f0c2fb81c7091e06ac1e582c10bee08dc32b80e908fa0af41e08181053a2b7c0ed819a814f1ea404e82850ba61e9c3d282e5014e1c9c48982bd026e09441a982c306ee0bec0a583a3039603ac516400d8f76177414787a90b460a6415d877f0f4e09bc46a871b0e3a2404473894d001a2d7c0d580ad0156174c0c587a4815b107c263850d0f561cfc27189a1017e0ca42a0860d0ba6114c5e987a481571ea414c87a70b461dfc13788d50e3624042ee800d16be06ac000c7a905321e9c2d1877f04de235439386491226107c2fe87ab0e7e174c3d280c108fa063c07c82b301a60002006c5830b0e00343e140a784da2352045c0d5015603e2034c0a701e209c4045829d00d2232c05a87c305560a842e7813704a220dc45f85d10732228420f80e1015a1414221887317560c641d082bf03020872056c08b053a01a446580b50f860aac09b8251054220dc1cc85d101c202b423b40e186f20e4c5338bc50b6d02b60458069119602d43e182a1106e0a7415581370ba2228414c881d083e094405c80f511da112c16a82e118be1cdc62988ad01a202b2045c1c3173a02d43e180b90386073413880f110ba1dec10c86870d1e23642e888ff0cda1914319871d11421f7450e8c3d156e24dc2f68461122e309c0a1834f003204d4045804d020a193c32686710c5e198408b81a901c1086605c82710b0223ac41b82991039070e0e188a1039a09c4078842d117e266c439821911b21c74244421984e222fc4cd88730a5e0eec06089cf0572062c10c88ca885b070c45080c1085a20dc22b843d08ae070c450827111b21c7425144578a56070c45080c1039a09c443983bb0a0a16d42a085670ab6232c22b807502d208a43e184670ee213bc0c08c05144910b60e188a104e22b0c3218731095614142a08567119617c449d842c895709c40e188a11586236438e88730947278408d448d860e31b2242c52b1656194a21ec1cd04e203c4475824b103a060421e866d0e4a02f40da443d81fe011413c8c768387070c2ea88be8387070c439827101e2134c4db8727122610b405c8484857309c44758631090a207441b87c305720a8a18ec42908de)) (q (ReplayFast.packedGroup 6 0x6920c9c52915b902ae21380aa822f064c08b428f81e20d0c13d841304e21d5a145c00f00290a1e46d83a8826b0d540014131826204d402f867485030c1c49a4039817604d201bc0370072047c3a5427d868a0752046c08d076909d60f6853e84e70d24001426791760974307853c84bb0ddc001402f817203040178000848f027440a423d8c42187400788bc83c702bc106407380e60e9447b81e3047a2afa111cbb90001088618c84050c9507e6140837c83cf15145c841cd87e60a4a0e5c3c30b6d06a61ad85b0834b15cc5d988c682d311d40004141801e21c207dc2b50aad03e610989d7041902ae07c80ab000503e60d485c481df09e42a440ab884a10d407a87eb0432109420985d1115602ac4d540e383ce194a036c51518dd003e0a08003032a01b407d84430ba6174412885cf0702176c0b4800103c2003c47080e308760d040b880ef0576155c170860d04d2150414a849d089e2cec15b800b04ce16b42d58383180617b4393871d12261924473894d038603fc0d280450556292c4e740ef8ca6148c07d844301de18342a0800f02d200040a08003032a01b42e985d10b9e0a8c5cb81ca81df0bf414e80e30ba20504001819500da003c47080fb0886174c0b4800103c2176c12885cf087e194c180821d172e03bc0e6827b0d0e1a3c46c88ff0cda18cc38e812301f217b428c84db03f22504433421d94e2194a077c0e30ba20504001819500da003c47080fb0886174c0b4800103c2176c12885cf087e2e5c0e681cb04f6200c46c8a250e3a01142f685090d2d038e0ca80fb088611bc22880ef01c6246c1eb83f8839701b447085db180617b40e5871d0ff20b2c03d87ec81c70a6407780fb088605a41eb80e283b7148c32940ef8442087400780fb088617440ca846f08a205a400081410006176c03685d30906010c1118269172e076c077422391c2174c0f085ed0e4e192407c80d106b1088600780fb08860654329846f08a213140218b2b12360ffa10ec00f0b9e142460184c4834b1fe45e387ec801f03ec22183bb001e00fe2378658801f003c01f8504801f0504001819500da174c0078b96807f15042e88141000606540368219007e003e1dd819501f6110c2e982510b9e0504297809f034a1d4c0dc800e8433107c2a8403f81f6110c2e985d10282000c0ca806d02d200040f085db04a2173c01f86690cda236439285ed04321f9445c8814843303ec22185d30ba20504001819500da05a400081e104a2173c1d484450ff1070e3f9880f004623aa01fc0fb0886174c2e881410006065403681690002078412885cf007e2bf43f28815088a070a01fc0fb0886174c0b4800104a2173c3fa8811114a0aac01f84fa83f3225406c880e83c302ec05c87f283b70aec2ab41cd8fd21d1c3fc82cb0fce1fd43f685f7080e0f2418c85190bda12bc38e80c30166239c4a68ae70c7a305c273854506e106de16d8c2c824720bc45288a7102903be1ff8b8f01de048a0bdc1e103c6130a037c41b11ce25340374143831a195207dc5d1028614240a080030b4e05ec13281cd0ada2a9c2f28013001200441878311026e146436e82210df60eec13e8705176a0d8c036804501f606dc38340fb831619bc11780c1048e243c07d41cd82f609940a185090a0a16dc2e783070d5e1464532417b8286169c289850d0ae614140fc41438282000c0a185310aba17440e680010bb6076c14e82bb06a6065403682650a0a173c470817b04e21d5c13d417b8ba2141447081410006174c16587e90e8e1f9c3f687f90176131c05b802108ca05ec13c84c10fea05c42a441f98b9e21aa0eec0c504da23ac46d89e083b71574306865307d22ba20e6c24f04e905f634e8422829702ec2204085883e209c06080848287174c0a181410006052c1c282cf060e143c5cd85cf04a20a7415d800102fa1fe43f385050b6e16cc3f6848305be01d411484c7032a01b4207802117c605ee3a387e90bb62e5c3f285ed05b608dc38d869d0846078c0bd417d8296050c5cd80010a1e0aec2e78141000614140be81950397176c036827b11b21c742f681a98ba223820bec271038d052e551814b04e209b4041809d0e1d052e0a1850514ca004400480130282000c2ed814b032a01b438980bd0e4e1c7448988e702fa0aec1668a430b0200020bec50514ca17f430685cf08a610ac0c9837b0d5e02ec4f3414b8286120c2d785010ca5050e0a080030bb6169c2b68137154e004c0048011032a01b4389814b028605f45da81b707f6062c11781a8836f120c13f84fb0ca605c402d8696835306dc28f417d8ada0024009801106221bea0a5c56d04e209bc55186731769050e2b68009002600440ca87130b4e2a9c09b854102fa062c0a141418b4e088c0a585410ada04dc2e9814106920d543828aa707f606a40e181c7832a020a0e1c18b0bbe104c1388c410cce06de0748022835315b42d38aa70a3214342b08a64821702ec13882ab0215052e26e83c50eba18641ca8542822f17f4229844308560dec0a5811682ff14340bec5dd167d052e3698aa28287174c551411788860b3c38240a381e21b7a045c4130aa6177c2f687270e3a19244a685590c0611a427d808b098e028a076c4c307fe06ac53e40cb8be21a8439882890516180c0ee8113021e0dba037c17f09cd01a646d88b8803f) (ReplayFast.packedGroup 6 0xf14036404b847a18940de82c5056a02bc14e823f105e08dc13785e104a621ac0558c03008602f438d88ff139a012c44c8071114a048c06c83ab06720b541f88b1301db124c1b740718c3a087a025c26f10d602f438e855911ce1c6c47f8043015620bc11b85e10be217f4426876b04ca119c05d804b0566270c0a5860300e222942a3827301d908fe2fe83410a0a14e419686af04ca0c240b08280847b205430e862505d21c04638421b8c4622ea0dec6250379084e0b28086837b24142fe817104ca0bb208dcc0302362eb20dac23f17dd06ce17b8260818f1f943c1802701b2031a0bac3970c42003c30f801482770c9419e412b85d20cba036c2ed00d9047e139821f06520cdc2c1847f054d046e1538002822309cc19e4105865e0a4429f406d854e0cba00bc09d04f21e7c13885810fba0eb441a400d917a00340d988710a5a04ac45585df002e1e7c20985d5113e1ad440d826f01b217b438d89cd02222962006c8bd10e2005c0d381bd1036003445581050f3e0364036811a820b06f400b85d50bae0b740ca87ff113e29ec0b1406d8f3e09bc2f0806c801b22f400b800d0c4e10ba006c1bd103600343cf826f0bc2069c2ea8503113e0344036c8270e3623fc08f85d70ffd005e288851b10e2189c0d9879f002e069c0de881b020a1ffc036813b115610bc19f83f50c3e09ca09dc26f082604ea036c1050ffe06cc3cf80c100da227a09dc0d90d26047a082c515159d0036082800c802f144428a88bd0a12146c438812b11561e7c2eb87ff0d6a03cc40d80170237175444f401784e2104c2ef83c901820afc1c38943002e044619b8390802f03041e480d905be296416186db002e244c34d8327142a096c355821b0cfe05d2079c231045e20d40da881a81c3160c23f407b8a0a0016002800f073603cc08d83591599001600780f30236169c0d288bd05920444002854108a621c41bf80e100f61ffc155818b058206543cf411b8c3a0442079c19508720444002854108a6003c2d380f30c3a01ec1bf84d105ca046a079c4390222003c25c800f01e61e7c09d82130f0503ce1a080050222114c20f861d069e02ec1dd844d0bb6003c2d480f30ffe194c1158501044a0e4c21783850da21c9c1ee83e10bda172c189850d047a0da42688045055628921c9c0bb1156111c36883859226160414d88348223194c175811087070c2432942e590e206943ff834f05560b921bfc871117a227c28c841b0632184438e85ed0b7616f4586437d84e6000a10fc273043d0d7e171833c86b314e41a042e588a610e41a7889f018a1472072c23705c101ee0ca823f00f61764165407b8bae039460183d303e603942f180050a82003c2f6861d0e3a01ec45e40e589060392113c79f117a21c42f680bb0e3a239c172421381e60d020f9c8e108361e32072c0f301c906863f585ec81e709fc0794107815e191a03dc07b10e103ce29c85a90736003c083400581e609a42d4800f073614e40028107820e07441148652800b001410940f3800a03cc109416b82d60bb2083c1a103e6033a079c0f30736003c32983e90b6a14ac08381f3044e04f2079c0050736003c1c08195004e03cc05f42ed85da0bac04343418a5e0eec2da42dd903609b43ff4213832a009a072c3e90b690016072809d04d20012079c5d914fd0016329817102c206e44a9887b039e016c00280ef01e5039607282e90223194c1db830906510396151811104d20e6c007821303e613ac16e86b5037a039431a42dd8a5610dc06a817107d20d7c077807e84270a8c04e839b001e0e0422f8271042629fc16283968427003c04e845f04e218741e9800f124a1ffa0fac2e90679041e297887703e607d4083821284cb187445e415585ba0a9c19782ed05d6021c0f6800302aa0c441a0835882ab0b74153832f05da0bac043815504ca11ac1ac41558ada0ef42d9414f82aa053a033c30100cd0dee0c580c513de0aac4ba4169859a05a43064349859a0d24306437788a611841b9c2cd0c190b76310800e83db102c59c41cd885209cc1fc415181c60732092c1ed07020b74149815102490dc62088a3a86df160c19440e7830207440dd80e6850314bc1dd808706de015c140853686df14bc14087bc86b7054c2d9435989060e0a1aac309065d05ce1848086824f049c0b9424f824e11da0bbc12702ed01ae093806a824b049c0924001849e00021a7c46d000105660ac800080cb0194000413f827e00020b2c1650001058e0b18000859b0b3400042c5858a00021a4c4870001047608e800080eb183c03a40038c2a000a19ec61900050cbe30b80028653186c0014325872a000a18dc4fd00050c5e2cd800285e70bcc00142f585ea000a176c2ed00050bae175800285ef0bdc0014311894a000a187c4ff00050b8e171800285d30ba400143098b2e000a17dc58f00050a9e19e8002816f0a9405b40cb854e032a17cc4090a49046608c800e810b03c4042410b883e042a173c2b109d10b9620d8c4485c3104c1f540d5813a1212050c0d501410b7e2f58372858703c422a40c981e20322160c427192d0afe20484bc84d709ac3cd403988c200e20f3c5f903cd077e26681de833f0f2c0cf40bd8bba02f215cc0c506fd0ade138899a83c7033c0f141d98342076206dc5eb01b50ace20e831a852b027459541a589a6)))) (q (q (ReplayFast.packedGroup 6 0x209c209889f008f22ac10f8273066e0cfc0708328806714540084013822222aa008c0710029002608d81f10002188c00a81b500e2015c03183030ca6065414e8309043a02fc1948273077e1fac2d9854100120f64008803304de004c404403380021e34009c033006900463f58329092600042ee81a10e361c74473801100262b8401ac5d90201004e41585f10bb208c2008c7870be201e2004c5b3065209cc3f581350926015c0da85dd00e204f41ad8139004e0124004870515461fc4009870f002229941828035008e0392031c0010c46005403881b503e209a413f8285011602fc3298309043a0ca4139806281170a1413f80bf0ca60c2410e8329037a09cc09a815302721fac3828aa30fe20fbc3874079920227343ca87850f1a045419c8a0b04aa0fc202bc071036a057c05f808b01ba194c0ca80790612087401380570652018e3f580628117057c0da828502a2022c20785070ca6087441d408b817e057c142815104d206d4038833d00c7154c0bf818b0f061f943a385dd0bda1c6c4e682b1092609cc3fa80d9158e031c1f683390b86022c3f6404982ae1f9a023c2d704d61a1c47f80f10a961a34478868f0c8a19b44e680b9055e0dc406d8049008e0d441b586510dc6125c1b6845b022628fc0318132846322545c48866843b0c241a040db8bd60364208837101b60fb41f88049069a0d2c2e382d9169e138a038c5090a1a01c20e6c2730479047e2f081cd11d2047a0dcc5150029015e139837d00ae0cf2019c46705620b9c2e18032836706e40d9421b81e2146420d8aa083db0a9c35f40338aa60c640198b8a8397020c3cf405784560bd4043400180ae00020e2c2f306a905160f6806c8003086c000811b85d209e410e4001902a0514000804b87060d02000c145036a012c3fc826d000222f408d82af039623ac46c871d10d6010c0ee849f038a22620e5c11b00961fe405c81ca8447106c15c421b800209920e2c21f114906d62418070828b000410d88bc823702fc02bc0010c4a22f2000c145038a088c02587f9048e1e6413881b50002015c40a829903ea20bc118823f0c4e0b342b98b0f023508fe17482790605015e123879900961fe411181b504e20004078825308fa0cd431388d9117615cc38e8155062231f419e850918060bb4175805705fe075a111c1b5009600043fc822305560a5a111c29d0002012c3fc824f053e20bc11f85a7044615ca11fc23f0369093e0da82970001088e1718222848f0004303825c836b003c45d861f038a06543cc81b5057620bc166800f00961fe41b08343049e2054123812a849f003c0da82cd032a1e6402587f9057620bc1b08343175a142413d82710d0e23fc17c824f114906d600788bb0c3e06d4007804b0ff2099c151866f102a1e6407885d1113211f434388d911fe1c744138509175a0d0c12784911149093e217827307f9091e1878652836b06d402587f9055602fa0dac001041e06c435781b5026a08f619e81f182e20bb20c1c2e3065d04660608118824b0d4c12e411b8622229208cc2bf15dd00062e88001032a08fc44c800100961fe40aa811b023203140b1411b8a12300c04e828505a2122a08cc899082e0ddc000823d0096046c1c083790ff203c42f68691053a1834127816280032264025811b0a620e041bc87f901e221343b5879917be09c420f80011176003c1bb824703e2060c0c48125104e1c7434888e7053e2f4456083e1105e130c08c831518a621aa092c0011176003c092811a83e3003c02587f904e207c408d4247800222ec00788990f32012c3fc827102360e041bc835304a2093c082818103e30214092c6210a12042e17d85ae820b04fc0cc40018c4e04140008372820b169c44c879900961fe408d810b0c1a0d4c15d882f06c214241a1861f06361d3c082410b8f32046c1c0837900961fe42298609021607c4150882f024a095c30f82e283e31e64229810b0c12169c44c841f00961fe41388bdf023603c4348861f0bda0d0c18d82a306fa09d440a88a505f220ba085c5a71132012c3fc811b01e2042c28483430c3e0c6c3a7832f0a7e0b8c0f8411b823607162e888988237046c357834900961fe40788145038a118420b862711760554123825b0f3209c41b0810b010a20bc1f9825103020e740cc425b80961fe406280f1047a17b434882a10619091e28489db180508f602587f904da091a0e2c34900961fe4007850f057620bc0e2881505d207d413988a5013a09e43cc828f0e210716167800f00961fe40e28361039706543cc41c580961fe45d68277032a1e6417c88a504e619620a2c6210369046e0e2862100961fe40a28815038a05a407885d111320314230823d0c1a112c19e841704da0b8c176882f05421a4431385ed117614240e5811a847b0d4c14e81c502d2174444c846100961fe40628145102a08bc078841704da118c3488627114a17b445d83110a12046c19e81cb05d905160e2816900961fe412d82e903ea174418881450896226445284330c1a031423083c9080620bc14e823d1891096e31081c5801e110c45d81c50c1908f6138823c838b187c09a82fd067906d600781c48097012c0da423f8c4e22ea11ec09d0f31012e02586050f3106f61df85b2824709bc2f0841301b217b4299825a8097086c312804b09061874038c2a70b6a) (q (ReplayFast.packedGroup 6 0x9e4313801500de00d40f68541019101be3ff881b045e227c3cf827101e2216428685ed01d21c6c0c788ff00d3019c0ac81650115019e16a84b505d901760aa80ea806300240098627003e005409b82510062018c02e813f03dd017600f802f020a0bec5de4013801203ac00982a7090616d404c806c80af0564109402380461e7a020c03501e6146421089d0806b0a9c0a28870805705940364023813a0b7200ec2710082009a009c00100460074009800901d601745bf8625006a206c0158067106900d613f850d0c4a0ba46388263036605240438099006a314c2a08056806b21c4042803480af1774286887b168206042c189a112060e22015c05d16fe189442c8777124a09bc2ee84250a1a17b438d88ff0a961c94374871d11ce1c9c33c8649054a118405d803900ae0f8402f817f030a00aa02ec27f00b9019e171815e80bb0b14017c30302ca0bb2011c5d3003b004c0048001003a252c2ee850d0c4e18943cf827118fa1c9c48982bd106a096403188c6803b002407580010012004c00e802308e2004c0008009003a008c3c1802f172e00c40fa814d010e08fc28683d3010a1fb4629806707f60c4403f402f80020024009801d00461e0c2ee850d18fa1c6c480802f05d209e4095858307120982017c0090bba004c000801d00461e0c2868c7d0e4e19e420787e5005e150402e87e705c60aec21985d10c1a043416581e108a604bc1008c3c80bb17742868c7d0e4a1ba438e88e70e4e192438d88ff0fd2152c238805788c22e5463f80bb126e052c07f832303d60132017c0010012004c00e80230fca17743c1850d18fa1c94374871d129a239c3938649081e1fa43a389a1030a06342e882cb03c211845ca8c7f07ce2b0407f86890c5e0132015c2a50e3a239c39386790e361a7438f8461007202ec18f814b0262286402e81df00e5008e2ee850d0046109413880b900d217b2011c50d00821e14037896c803b0b3400e840f0f06097c01380eb0046018c01587e68047174416585dd0a1a17b438e88e70fd21d1c2a0837700462f4429787ed12ce0c640cf814280570b342e882cb0bba14342f6871d129a097c3f287e90e8e131c4d084df13e606140c68313063e1fb4297802307f610fc015832f015a0bb2015c5dd0a1a17b439386490e36240426385830b5611fc0f3833709860d8c022802a80470d240b485af05f62a8a00ec5dd0a1a131c0c58079084a09c463e80570e361c9c38e80231202244c4a6824b007600bc00e40798c4e0054020881700f20a7c031878680f3062c2868a2100df17445ff406385c6071419e814d042500c61758354802702740008063002600c4004816303f2059c312877710b2206c41a806f1249018e2e98012808f05ac18140138062002400080131296027428680470842058c4b68bbe808f21c42838046802717f4000803101ea00240b1806300261d1c3f48235013a1f94238806f846e0a9421085dd0a1a131c230831900de020c37e86b700f215542a280b70166030c0a184c302f62ad40d581790df1004e0008009006214340b18063002610844b6809d0ba2203a045c173065d018e28687ed008e25b420b85d110c9004e0c5846106f6172c009405187722b32018c00901d60004004816300b20a1404e84c70a5e122c027806303ae069c0c0830306122d042d7832907621504249850d0bba268437786f712021ba427c8337049a01640008211006201441b28401096611843f9896d101d02162638b9506321b44366867911e22ad426f81ff03fa00e2041c3cb02ba17ec2e640798632118426389f3161a1bbc37c86f70de6170c1e583cd0d3a1a1431989ef0186020c0bd828d051201e4094810f03220614101808d00e5020e03083b3071901e610281290519013632786e1009a126404784b280c726340eb405784e214340bf85410109011e04e880880670c8c0c7895c8027105437a4009800200240078013002a011c16382cd00ae0d4c15d804901ea1534329811b05fa0444019897f0a162e5c47987e5081e1fd411b85ed02fe036409187270302069c324807880af071c004404782e20bb41814033861e0cba009c00905fe044413f85d100260a14041827904d2003c00080bf03c2004405182190bda1c6c39389cd122622e40e187e50fea1c84249833c80270024000801305fe0442009c3530ba20a14041827f001e005413482ff017e194c0a880a7002618340d8820f067a0cbc09a830f0e562a8c285836080270edc1948033062e0b3c08b401183720002004c11b0002002440d805703e2011c05f81950f3e004c00887ff04de178420980d900c60ca4329830f061208a401980150bda1534393817f0c92060403ccaab01f9018e2098493006617b438d89cd133e2492008c26f045e081c00882ab0d0e104c055841f11fe2404031404783e2015c00080091036178409e80bf01ba00cc16e87ff106a06543cf827b06c21a1c46c889f12021c744db85ed10e2104c02340718f3e227c05d88590eee0004438822702862d7202bc00910360004134827f050a1ffc3cf822f017e02e402b818b07520aac608868710e223fc4808011083e104c031c89f1156047c10f8015132e0cfa008c2ab12da128400840578002002440d826904fe0a143cf82ff017e1ffc2f0815104f61a1c46c89010e3a26dc43880330bda) (ReplayFast.packedGroup 6 0xc2c000407985de000203bcbb3000101d6578800080e70e2c000407184920002037c215000101b6105800080d3065c000405583460002029c009064d013e0e0800080930cc4000404189da000201dc4d1000100ce2958000805f12a4000402b8b9e0002012c32b0001008e29680008043175c000400b8baa0002004c4d30003008c05f80090002002c25c800b0002002400784f6800300ac010802f032a00240e5800104de187c145810710350006010802f015e0004012827f002a0c0c329822b068100060ca81cb0176107c010802f015e00242ed80010066009428c8b5d05160604113813d0a820e8a019c5d310e100be0158195039602ec0108001006600ec0178025002a00c400783bb135e0014164803f115604644ab815b103500be01081950066072c0008025002a00c40178243088a0d82017c021077626bc2a0800f10b21ddc0ca803b03960004151881b088a08bc23284590176107c00485db0002209c017871b0e4e1c740c781871226239c4a6847d0d9204b41ea84d90472123c2f984c28077072c1388b970ffe0d4c1514033832a072c05d841f0012176c0008021004a0054018801d001e09c415b8519044e2d7414e82a10a8206040cd80e302ad00c614587fe803b0504437400b804a002430e8015032a003c01085d90ffe00242ed80010f3e09c4018881b045e002c4388519136e1c6c47f801d006622ac1708123036e0b540d388350ca6038c066403389060084214803b063a00cc164824080770bc418384c88067003c18e8acc803b000400787ff0f3e09c440d80090bb621c44db872712261c6c47f8859017e08bc00082710cae008413d816d02a1002e0078031103600842ec87ff00120eec05f816f0a5e14141a080b9000a0b2409c815309f6002c03a817108de08a411288ab00fe0b4c209801d06ce01ac18081c9041900c600780210bb21ffc13880090bb60004151827908f2007c13d88d90e3a26dc43883bb02de14bc28283db000a0b2443d8375001500be13880e9083e199a010c021004b187c00440218056005401289250046009413f80fb001e02fc3328835005e008427d80311036191c17e87108063000443883190a3202ec20f80f50012176c13788270c82089c38d81fb02f900860118009004a09fc05f802f0176107c00780fb106a17dc42c85db0002131c2868031103600cc438802102e203bc4558653067208841ef8217014208ec2564033817e02ec20f85050a5e1504329808112aa254430080d1008a060407b866b134100c6000850d098e107c1e980090bee03d400785db04de08dc16d882705c21c6c45587351386123c1e5807107760d0403d842f0b061c64005402f804606540e5402b8c3a0022012c009004600943fe800f072d0096004861d005600940118015039609c400080090bb6096446c871d136e1a34478818b001e21c41dd8527000100ae0118194804b02fc011c62100110046188833c80130024312801080270c242d740118026004406780af027a0b8c17683a3012202540f1853b01f1006617486c0802300642e887ff002209c401140118032174401287ff0026002401584250172004439389130c9200bc13d818105c60fcc05c80f5060609e440d8627081a0054455833d029a0c4409382c901220662008c02b000200642e887ff01e2002463e89b70a1a00d4008402f9226285400b881a8057004c00c85d1004a0004004879f00561e7c0178be9050a120c073807700d900be3ff879f050a024c41a82a1030e063c0c0809d103608bc07888590eee1434017862710e200544ea871b0e4e23fc480891311d602a4058862f0cc600c40d3810301bd00c61428047039e0154176886d02120c2411682090b660f1c1c78a6707c500be0278be8805700642e887ff004a00040098009013a206c1428093106a0a84090868d11b223c438e8627002a010428689a113aa15044388059091618fc2978052804b004c00c85d102c60024000802500562fa2012cbe90ffe007c286879f01e209c463e802f04f2206c117871b11fe216439389130cae01a200ec4b718be0a7403e401980260024000803100321ffc44f801d0f3e09c4004841901e20004012881b002e1b4439389f118fa21c4286809f0021005e4898649002d009642c87770c4e0054012850d0a3200d2012c41904e211841178bf90232031407885ed126603a4393871d0e4a0c640c389130c92239c374828301fe1a24069804c803b1ffc23080c5013a0a1416e801d00660a8402482e310da0c3c01240338c4e086c01a8014803b105c23080c501e221643bb850d0bda24cc38d871d063224044738a1110e20f740c08187033a013c00a4019806201bc0048bff00260d4c00080190fe61e4c0788a1b003a08fc4078627002a055409b82510a1a17b4393891312be09ec0c082e305260664476839d055100660098353047e0024000805d004e028c2308bff098e14342f6871b0e4e1c7439288ff1202192447386e900762b541f380330f061f940f080a501fe2e5455b868912662b0400c85cb009a019c317832f035623d2019c46117fe028c013850d0bda1c7447383e715aa131c38d89010076253450d8a7b0d2228444f880330542061c31780490d620cec23f8583030501be00981248063004c00480010062058c3ff879f04e2227c20b801f005e))) (q (q (ReplayFast.packedGroup 5 0x6e14e80088033000c0008285002a00cc041807900760744016827c801b000413c80150066020c03c800900e2074401483f300b600f419940098002020c00a8033006900160018001003e00ec03c8083033201240cd8065068a016c0e940018056006c010800300321e7c2ee800100121ffc138800d000a231c288800b113e107c41383610e4e244c324879f0ffe02e400980b50236206a009c83505c60444455879f08f22bf440d40058032002c002889e801b0064005889f001a001600c879f083e1ffc004800100260aac1dd879f017214141a081610ca605c40028077044a08ac01f88ab096e206c1518279148a05dc59d829a803700040ca40198c46005430e804b0003000431280810012008c02c801b0c42189c4638003050a02740238177038a075a000c021000218943cf88ab11a21ffc004800b113e118408c89171036005c36840018c4a008400082790c420ba400c862b00ea1c52000c0090f3e1ffc05c8271084a0f941a3881b045e002c44f84610c42189c00083a905561a3c2588a25145e191431986e901ae0f2c01c83e100be018402686a900a500064638009010601e400083130d2a239c49b401380761412004c0bf02c6008400440118026021a004c0090c4209e40d980568013010401280270012000c20b85dd004618943bb88590f3e1ffc40d88350182200c1e78ac30922188431386870d1e22ac00a88ff0c66152c560800100d2015438a804f011e16bc04682fb00a1000600a8023000200bc008808f02162b32027c00301362b0c34786330d0e1a7447f83110022047416a82ed00ce1144397808908a606b419083a6805f008c16a82ed092a1cba004c041004a007c04180090c4a1e7c3ff802f00da2b340cd81e900ad00be40d80830046007c02782bf1156189c3108015005e0bb4008404f8182105c00f804f01d6000c041807900760c4c0cd819912820f841a281e500ca22ac229806f010e0d74049404f870203ac0018083004601e401d819b068a07dc037822503510106313862100c60052012c00b129d00260418023009e0022001c025000601f43294035807601ca012c0030c3e076c00a400380ba000a004c0250081000e310800300fe18943138009118e0d1c153865e801300d4004801480fb0c3c03e400380fe189431388c7054e16bc001808e8127129c0a783f880e701cc016819880fb06ec03e406d809e01b4566403380660052001c3110005024605c83a8801b187c463400980120032000c1930001023e0d28000811b2a34000408b891a0002042c0d50001020e1d780008037006c000408183b2000203fc473000101f639e800080f7) (ReplayFast.packedGroup 4 0x1e3440480ab017e0fbc0e68866800f0054004800b007600cc03d83c505da04ec008400580060054004800b0bba00043f6840f0f06144c08d80270fca02f438d87270e4a1c7c32486b9000a02fc00387f50672036455c80c716260b540764007800600043f687470fd2010c10f827302221fcc0f0835f05aa119c56887e7046e032a002c009000e0012005c61f0015006e05581f30f25002e0048195001600540ba800d0006002400780010032009c30e88710f3e206c05c82870179006600080848017006c04e800b0031006e000801b01561e3420d801f80161e4a00dc175001a002430e80178006005400785dd000221c43cf851304e2051c003c003007600cc03c807b010616bc045831307620f141ab804500e2074c13c8345045206fc0ea800700d5003605f80098c4e00ac004809d0012188400a800300020a140198097061221b2004c00300021eb4004800d1296059c312879f04e202f400b8726801b00240008033052a015a004c003001200043d685dd004e00344a581670a2617b439389130c4a1e7c048881a801b000c013800900021eb42ee86211296059c1fb85130bda1c9c4898015004a18943cf8a9d079e018c41a4009804a0f4c0068003004a0f4c00080090c4a21c43ff881b00360772004c015000b007c01980050011)) (q (ReplayFast.packedGroup 3 0x2e42f6872712260ea4015881a8023001401587fe801f000c0068027001200140e580010016006c01587ff10e202f405c8727122619242c08012800f000c0068027001200140e580010016006c2ee801d0062144c05c8015002e17b400787271036244c1d440058c4600540048019004e000c004800b000e0014000801b0bba010c00885130bda1c9c38e8913017e088c00f821f14361df4407401f8006177428985ed0e3623fc01b872712262404156801f0f0a201440889e901720ce4122824b0b9208cc0c481ae803f000c2ee85130bda1c741118727122609ac00f401b8006010c3f5821f00350046004800b0002) (ReplayFast.packedGroup 1 0x8400481950016002408d8003001200140e580010016006c2ee8027001a001c288800f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2435538 : (runProg 6 (evenMask 217) (s2435538,get4 s2435538 0) p2435538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  intro h58 h60 h64 h80 h84 h88 h96 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s2435538 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4033,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1096,Z2223,Z3178⟩,⟨⟨(R u71 Z330 71),Z4120,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u96 Z1432 96),Z2371,Z3500⟩,⟨(R u80 Z573 80),(R u96 (R u80 Z1644 80) 96),(R Z2643 u113 113),Z3791⟩,⟨Z864,(R u101 Z1901 101),Z2805,Z3941⟩⟩,⟨⟨⟨Z61,Z4052,Z61,Z61⟩,(R u71 Z1167 71),(R u60 Z2240 60),(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z410,Z4139,Z410,Z410⟩,Z1506,Z2414,Z3593⟩,⟨Z644,Z1730,(R u84 Z2677 84),Z3861⟩,⟨(R u84 Z905 84),(R u37 (R u7 Z1962 7) 37),Z2856,Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4085,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1305,(R u37 Z2278 37),Z3331⟩,⟨⟨Z456,Z4158,Z456,Z456⟩,Z1536,(R u80 Z2476 80),Z3666⟩,⟨Z703,Z1813,Z2753,Z3898⟩,⟨(R u84 Z998 84),Z2055,(R u57 Z2923 57),Z3978⟩⟩,⟨⟨⟨Z267,Z4103,Z267,Z267⟩,(R (R Z1389 u89 89) u123 123),Z2342,Z3422⟩,⟨Z519,(R u96 Z1582 96),(R Z2563 u58 58),Z3752⟩,⟨(R u96 (R u80 Z794 80) 96),Z1866,Z2784,Z3922⟩,⟨Z1028,(R Z2143 u58 58),(R u60 (R u57 Z3003 57) 60),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4038,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1111,Z2227,(R u122 Z3203 122)⟩,⟨⟨Z334,Z4124,Z334,Z334⟩,Z1469,Z2376,Z3564⟩,⟨(R u80 Z590 80),(R u37 (R u1 Z1672 1) 37),Z2647,Z3810⟩,⟨Z881,(R u37 Z1911 37),Z2819,Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1174 71),Z2250,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨Z440,Z4143,Z440,Z440⟩,Z1510,Z2424,Z3620⟩,⟨Z657,Z1749,Z2685,Z3866⟩,⟨Z928,(R u101 (R u71 Z1988 71) 101),Z2886,Z3964⟩⟩,⟨⟨⟨Z159,Z4089,Z159,Z159⟩,(R Z1313 u58 58),Z2299,Z3339⟩,⟨⟨Z472,Z4164,Z472,Z472⟩,(R u96 Z1540 96),(R u57 Z2493 57),Z3708⟩,⟨(R u80 (R u71 Z736 71) 80),Z1820,Z2764,Z3904⟩,⟨(R u84 Z1010 84),(R u57 Z2067 57),(R u57 Z2927 57),Z4001⟩⟩,⟨⟨⟨Z293,Z4107,Z293,Z293⟩,Z1394,Z2349,Z3433⟩,⟨Z529,(R u96 Z1586 96),Z2580,Z3762⟩,⟨(R u96 (R u80 Z800 80) 96),Z1870,Z2791,Z3926⟩,⟨Z1053,Z2185,(R u57 Z3014 57),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1125 u88 88),Z2232,(R u64 Z3221 64)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4130,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1475,Z2381,Z3570⟩,⟨Z605,(R u101 (R u65 Z1698 65) 101),(R u60 Z2652 60),Z3833⟩,⟨(R Z887 u20 20),(R u101 Z1933 101),Z2836,Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4060,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1242 57),Z2258,Z3320⟩,⟨⟨Z446,Z4148,Z446,Z446⟩,Z1520,Z2435,Z3644⟩,⟨(R Z675 u16 16),Z1758,Z2700,Z3876⟩,⟨(R Z940 u20 20),Z2011,(R Z2908 u88 88),Z3969⟩⟩,⟨⟨⟨Z182,Z4093,Z182,Z182⟩,(R Z1335 u89 89),(R (R Z2325 u105 105) u125 125),Z3373⟩,⟨Z493,Z1546,Z2511,Z3715⟩,⟨(R u71 Z745 71),Z1839,Z2770,Z3908⟩,⟨(R (R u84 Z1018 84) u88 88),(R u57 Z2080 57),(R u122 (R u121 Z2978 121) 122),Z4006⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4112,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u60 Z1410 60),Z2359,Z3443⟩,⟨Z540,Z1592,Z2601,Z3776⟩,⟨(R u96 (R u80 Z804 80) 96),(R u37 Z1880 37),Z2795,Z3930⟩,⟨(R Z1070 u69 69),Z2195,(R u57 Z3112 57),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4046,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1141 7),Z2236,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4134,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R (R Z1498 u89 89) u125 125),Z2408,Z3578⟩,⟨Z628,Z1726,(R u60 Z2661 60),Z3854⟩,⟨(R u84 Z901 84),(R u101 Z1938 101),Z2843,Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1251 57),Z2267,Z3325⟩,⟨⟨Z452,Z4153,Z452,Z452⟩,(R u96 Z1529 96),(R u80 Z2468 80),Z3656⟩,⟨(R u80 Z680 80),Z1773,(R u101 Z2729 101),Z3890⟩,⟨(R u84 Z948 84),Z2049,(R u57 Z2919 57),Z3973⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4099,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1364,Z2336,Z3386⟩,⟨Z503,Z1565,Z2551,Z3722⟩,⟨(R u96 (R u80 Z787 80) 96),Z1852,Z2777,Z3916⟩,⟨(R (R u84 Z1022 84) u88 88),Z2135,(R u122 (R u121 Z2982 121) 122),Z4010⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4116,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 (R u84 Z1425 84) 96),Z2367,Z3458⟩,⟨(R Z569 u16 16),Z1598,Z2618,Z3783⟩,⟨Z833,(R u101 Z1892 101),Z2799,Z3936⟩,⟨Z1076,(R (R Z2219 u105 105) u123 123),(R u57 Z3123 57),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1100,Z2224,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z331 71),Z4121,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1434 84),Z2372,Z3505⟩,⟨(R u80 Z577 80),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R Z2644 u113 113) u123 123),Z3792⟩,⟨Z869,(R u101 (R Z1904 u69 69) 101),Z2806,Z3942⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4053,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1169 71),Z2241,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨(R u65 Z415 65),Z4140,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1507,Z2418,Z3596⟩,⟨(R Z646 u69 69),Z1732,Z2679,Z3862⟩,⟨(R u84 Z906 84),(R u37 (R u7 Z1971 7) 37),Z2857,Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4086,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1310 u58 58),(R u37 Z2285 37),Z3333⟩,⟨⟨Z458,Z4160,Z458,Z458⟩,(R u96 Z1537 96),(R u80 Z2479 80),Z3670⟩,⟨(R u7 Z716 7),Z1814,Z2754,Z3901⟩,⟨(R u84 Z999 84),Z2056,(R u57 Z2924 57),Z3979⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4104,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1390 u89 89) u123 123),Z2346,Z3424⟩,⟨Z522,(R u96 Z1583 96),(R Z2565 u58 58),Z3754⟩,⟨(R u96 (R u80 Z796 80) 96),Z1867,Z2786,Z3923⟩,⟨Z1032,(R Z2165 u105 105),(R u57 Z3010 57),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1120,(R u60 Z2229 60),Z3204⟩,⟨⟨(R u7 Z335 7),Z4125,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1470,Z2377,Z3566⟩,⟨Z596,(R u37 (R u1 Z1677 1) 37),Z2648,Z3820⟩,⟨Z882,(R u37 Z1913 37),Z2829,Z3947⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4057,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1175 71),Z2251,Z3317⟩,⟨⟨Z441,Z4145,Z441,Z441⟩,Z1517,Z2427,Z3632⟩,⟨Z659,Z1750,(R u84 Z2686 84),Z3868⟩,⟨Z932,(R u101 (R u71 Z1997 71) 101),Z2888,Z3966⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4090,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1314 u58 58),(R u101 Z2304 101),Z3341⟩,⟨⟨Z478,Z4167,Z478,Z478⟩,(R u96 Z1541 96),(R u57 Z2497 57),Z3710⟩,⟨(R u80 (R u71 Z739 71) 80),Z1822,Z2765,Z3905⟩,⟨(R u84 Z1011 84),(R u57 Z2070 57),(R u57 Z2928 57),Z4003⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4108,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1397,Z2353,Z3436⟩,⟨Z531,(R u96 Z1588 96),Z2586,Z3763⟩,⟨(R u96 (R u80 Z801 80) 96),(R u37 Z1873 37),Z2792,Z3927⟩,⟨Z1054,Z2191,(R u57 Z3015 57),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4043,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1126 u88 88),(R u60 Z2233 60),Z3237⟩,⟨⟨(R u71 Z364 71),Z4131,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1495 u89 89) u125 125),Z2382,Z3572⟩,⟨Z609,Z1712,(R u60 Z2655 60),Z3835⟩,⟨(R u84 Z891 84),(R u101 Z1934 101),Z2837,Z3951⟩⟩,⟨⟨⟨Z88,Z4061,Z88,Z88⟩,(R u57 Z1244 57),Z2260,Z3321⟩,⟨⟨Z447,Z4149,Z447,Z447⟩,(R Z1524 u32 32),(R Z2457 u16 16),Z3651⟩,⟨Z677,Z1760,(R u37 Z2708 37),Z3879⟩,⟨(R u84 Z944 84),Z2022,(R (R Z2909 u88 88) u128 128),Z3970⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4094,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1341,Z2329,Z3382⟩,⟨Z496,Z1551,Z2541,Z3716⟩,⟨(R u71 Z746 71),Z1842,Z2771,Z3913⟩,⟨(R (R u84 Z1019 84) u88 88),Z2117,(R u122 (R u121 Z2979 121) 122),Z4007⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4113,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u96 Z1421 96),Z2361,Z3445⟩,⟨Z541,Z1594,Z2610,Z3778⟩,⟨(R u80 Z806 80),(R u37 (R Z1888 u5 5) 37),Z2796,Z3931⟩,⟨(R Z1072 u69 69),Z2201,(R u57 Z3116 57),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4048,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1146 7),(R u60 Z2237 60),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z387,Z4135,Z387,Z387⟩,(R (R Z1499 u89 89) u125 125),Z2409,Z3579⟩,⟨Z631,Z1727,(R u60 Z2664 60),Z3858⟩,⟨(R u84 Z902 84),(R u101 Z1939 101),Z2847,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4080,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1253 57),(R Z2273 u124 124),Z3326⟩,⟨⟨Z453,Z4154,Z453,Z453⟩,(R u96 Z1530 96),(R u80 Z2470 80),Z3658⟩,⟨(R u80 Z682 80),Z1787,(R u101 Z2736 101),Z3895⟩,⟨(R u84 Z950 84),Z2051,(R u57 Z2920 57),Z3974⟩⟩,⟨⟨⟨Z189,Z4100,Z189,Z189⟩,Z1365,Z2339,Z3390⟩,⟨Z509,Z1566,Z2553,Z3724⟩,⟨(R u80 Z788 80),Z1857,Z2780,Z3917⟩,⟨Z1023,(R Z2138 u58 58),(R u60 (R u57 Z3000 57) 60),Z4011⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4117,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u96 Z1426 96),Z2368,Z3486⟩,⟨Z570,Z1605,Z2619,Z3784⟩,⟨(R u65 Z840 65),(R u101 Z1895 101),Z2800,Z3937⟩,⟨Z1083,(R (R Z2220 u105 105) u123 123),(R u57 Z3124 57),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1101,Z2225,(R u122 Z3201 122)⟩,⟨⟨(R u71 Z332 71),Z4122,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u96 (R u84 Z1437 84) 96),Z2374,Z3534⟩,⟨(R u80 Z579 80),Z1659,(R Z2645 u123 123),Z3801⟩,⟨Z871,Z1905,Z2807,Z3943⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4054,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1171 71),(R u60 Z2242 60),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R u65 Z418 65),Z4141,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1508,Z2420,Z3601⟩,⟨(R Z647 u69 69),Z1734,(R u84 Z2680 84),Z3863⟩,⟨Z915,(R u37 (R u7 Z1973 7) 37),Z2858,Z3962⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,(R Z1311 u58 58),(R u37 Z2291 37),Z3337⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,(R u96 Z1538 96),(R Z2482 u128 128),Z3674⟩,⟨(R u7 Z722 7),Z1817,Z2760,Z3902⟩,⟨(R u84 Z1000 84),Z2057,(R u57 Z2925 57),Z3999⟩⟩,⟨⟨⟨Z287,Z4105,Z287,Z287⟩,(R (R Z1391 u89 89) u123 123),Z2347,Z3428⟩,⟨Z523,(R u96 Z1584 96),(R Z2566 u58 58),Z3755⟩,⟨(R u96 (R u80 Z798 80) 96),Z1868,Z2788,Z3924⟩,⟨Z1050,Z2170,(R u57 Z3012 57),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1123 u88 88),Z2230,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4128,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1472,Z2378,Z3568⟩,⟨Z599,(R u37 (R u1 Z1678 1) 37),(R u60 Z2649 60),Z3823⟩,⟨Z883,Z1931,Z2833,Z3948⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1177 u88 88),Z2253,Z3318⟩,⟨⟨Z443,Z4146,Z443,Z443⟩,Z1518,Z2430,Z3633⟩,⟨Z662,Z1753,(R u84 Z2689 84),Z3874⟩,⟨Z935,(R u101 (R u71 Z1999 71) 101),Z2897,Z3967⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4091,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u122 Z1332 122),(R u101 Z2311 101),Z3351⟩,⟨Z483,(R u96 Z1542 96),(R u57 Z2499 57),Z3712⟩,⟨(R u80 (R u71 Z740 71) 80),Z1828,Z2766,Z3906⟩,⟨(R u84 Z1016 84),(R u57 Z2074 57),(R (R u57 Z2929 57) u58 58),Z4004⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4109,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u60 Z1398 60),Z2356,Z3437⟩,⟨Z535,(R u96 Z1589 96),(R Z2590 u113 113),Z3769⟩,⟨(R u80 Z802 80),(R u37 Z1875 37),Z2793,Z3928⟩,⟨Z1058,Z2193,(R u60 (R Z3076 u58 58) 60),Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4044,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1128 u88 88),Z2234,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4132,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R (R Z1496 u89 89) u125 125),Z2404,Z3574⟩,⟨(R Z621 u5 5),Z1723,(R u60 Z2658 60),Z3837⟩,⟨(R u84 Z892 84),(R u101 Z1935 101),Z2839,Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4063,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1245 57),Z2262,Z3322⟩,⟨⟨Z450,Z4151,Z450,Z450⟩,(R u96 Z1527 96),Z2463,Z3652⟩,⟨(R Z678 u16 16),Z1763,(R u37 Z2719 37),Z3880⟩,⟨(R u84 Z945 84),Z2029,(R (R Z2910 u88 88) u128 128),Z3971⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4095,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1358,Z2330,Z3384⟩,⟨Z497,Z1553,Z2544,Z3718⟩,⟨(R u71 Z749 71),Z1843,Z2772,Z3914⟩,⟨(R u84 Z1020 84),Z2122,(R u122 (R u121 Z2980 121) 122),Z4008⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4114,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1422 84),Z2365,Z3446⟩,⟨Z546,Z1595,Z2615,Z3780⟩,⟨(R u1 Z814 1),(R u101 Z1889 101),Z2797,Z3932⟩,⟨(R Z1073 u69 69),(R (R Z2217 u105 105) u123 123),(R u57 Z3117 57),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4049,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1148 7),Z2238,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u1 Z389 1),Z4136,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1500,Z2411,Z3589⟩,⟨Z632,Z1728,Z2674,Z3859⟩,⟨(R u84 Z903 84),(R u101 Z1940 101),Z2850,Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4081,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1254 57),(R Z2275 u124 124),Z3327⟩,⟨⟨Z454,Z4156,Z454,Z454⟩,Z1534,Z2472,Z3663⟩,⟨(R u80 Z689 80),Z1788,(R u101 Z2742 101),Z3896⟩,⟨(R u84 Z952 84),Z2053,(R u57 Z2921 57),Z3975⟩⟩,⟨⟨⟨Z261,Z4101,Z261,Z261⟩,Z1384,Z2340,Z3401⟩,⟨Z512,(R u96 Z1580 96),Z2560,Z3733⟩,⟨(R u96 (R u80 Z790 80) 96),Z1859,Z2781,Z3919⟩,⟨Z1025,(R Z2140 u58 58),(R u60 (R u57 Z3001 57) 60),Z4012⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4118,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1428 84),Z2369,Z3488⟩,⟨(R Z571 u16 16),(R u96 (R u80 Z1635 80) 96),(R (R Z2641 u113 113) u123 123),Z3786⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),Z2801,Z3938⟩,⟨Z1094,(R Z2221 u123 123),Z3158,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4037,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1109,(R u60 Z2226 60),(R u122 Z3202 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4123,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1447,Z2375,Z3563⟩,⟨(R u80 Z583 80),(R u37 (R u1 Z1666 1) 37),(R (R Z2646 u113 113) u123 123),Z3805⟩,⟨Z873,(R u37 Z1910 37),Z2811,Z3944⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4055,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1172 71),(R u60 Z2243 60),(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨(R u65 Z424 65),Z4142,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1509,Z2421,Z3603⟩,⟨Z652,Z1735,(R u84 Z2683 84),Z3864⟩,⟨Z917,(R u37 (R u7 Z1974 7) 37),Z2859,Z3963⟩⟩,⟨⟨⟨Z156,Z4088,Z156,Z156⟩,(R Z1312 u58 58),(R u37 Z2294 37),Z3338⟩,⟨⟨Z460,Z4163,Z460,Z460⟩,(R u96 Z1539 96),(R u57 Z2490 57),Z3707⟩,⟨(R u80 (R u71 Z733 71) 80),Z1818,Z2762,Z3903⟩,⟨(R u84 Z1005 84),Z2059,(R u57 Z2926 57),Z4000⟩⟩,⟨⟨⟨Z289,Z4106,Z289,Z289⟩,(R (R Z1393 u89 89) u123 123),Z2348,Z3432⟩,⟨Z525,(R u96 Z1585 96),(R Z2567 u58 58),Z3756⟩,⟨(R u80 Z799 80),Z1869,Z2790,Z3925⟩,⟨Z1051,Z2183,(R u57 Z3013 57),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1124 u88 88),(R u60 Z2231 60),Z3211⟩,⟨⟨(R u7 Z341 7),Z4129,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1473,Z2380,Z3569⟩,⟨Z602,(R u101 (R u65 Z1692 65) 101),Z2650,Z3830⟩,⟨Z884,(R u101 Z1932 101),Z2834,Z3949⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4059,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1239 57),Z2254,Z3319⟩,⟨⟨Z444,Z4147,Z444,Z444⟩,Z1519,Z2432,Z3635⟩,⟨(R Z674 u16 16),Z1754,(R u84 Z2692 84),Z3875⟩,⟨(R Z938 u20 20),(R u101 (R u71 Z2000 71) 101),(R (R Z2907 u88 88) u128 128),Z3968⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4092,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u122 Z1333 122),(R u101 Z2317 101),Z3352⟩,⟨Z488,Z1543,(R u57 Z2503 57),Z3713⟩,⟨(R u71 Z742 71),Z1834,Z2768,Z3907⟩,⟨(R (R u84 Z1017 84) u88 88),(R u57 Z2076 57),(R u122 (R u121 Z2977 121) 122),Z4005⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4110,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u60 Z1404 60),Z2358,Z3439⟩,⟨Z538,Z1590,Z2594,Z3775⟩,⟨(R u96 (R u80 Z803 80) 96),(R u37 Z1879 37),Z2794,Z3929⟩,⟨Z1064,Z2194,(R u57 Z3106 57),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4045,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R u60 Z2235 60),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z367 71),Z4133,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1497 u125 125),Z2406,Z3577⟩,⟨(R Z625 u5 5),Z1724,Z2659,Z3840⟩,⟨(R u84 Z894 84),(R u101 Z1937 101),Z2841,Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4064,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1248 57),Z2264,Z3324⟩,⟨⟨Z451,Z4152,Z451,Z451⟩,(R u96 Z1528 96),(R u80 Z2465 80),Z3653⟩,⟨(R u80 Z679 80),Z1765,Z2722,Z3881⟩,⟨(R u84 Z947 84),Z2048,(R (R Z2911 u88 88) u128 128),Z3972⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4096,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1363,Z2335,Z3385⟩,⟨Z499,Z1564,Z2545,Z3721⟩,⟨(R u71 Z751 71),Z1844,Z2773,Z3915⟩,⟨(R (R u84 Z1021 84) u88 88),Z2126,(R u122 (R u121 Z2981 121) 122),Z4009⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4115,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1423,Z2366,Z3456⟩,⟨(R Z568 u16 16),Z1597,Z2616,Z3782⟩,⟨(R u1 Z823 1),(R u101 Z1891 101),Z2798,Z3935⟩,⟨(R Z1075 u69 69),(R Z2218 u105 105),(R u57 Z3118 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4051,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1149 7),(R u60 Z2239 60),(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨(R u1 Z398 1),Z4138,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1505,Z2412,Z3591⟩,⟨Z635,Z1729,Z2676,Z3860⟩,⟨(R u84 Z904 84),(R u101 Z1941 101),Z2855,Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4083,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1288,Z2276,Z3328⟩,⟨⟨Z455,Z4157,Z455,Z455⟩,Z1535,(R u80 Z2474 80),Z3665⟩,⟨(R u80 Z693 80),Z1799,(R (R Z2748 u113 113) u125 125),Z3897⟩,⟨Z969,Z2054,(R u57 Z2922 57),Z3976⟩⟩,⟨⟨⟨Z264,Z4102,Z264,Z264⟩,(R Z1388 u89 89),Z2341,Z3410⟩,⟨Z515,(R u96 Z1581 96),(R Z2562 u58 58),Z3746⟩,⟨(R u80 Z791 80),Z1865,Z2783,Z3920⟩,⟨Z1027,(R Z2141 u58 58),(R u60 (R u57 Z3002 57) 60),Z4013⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4119,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u96 (R u84 Z1431 84) 96),Z2370,Z3498⟩,⟨(R Z572 u16 16),(R u96 (R u80 Z1638 80) 96),(R (R Z2642 u113 113) u123 123),Z3789⟩,⟨(R u65 Z849 65),(R u101 Z1898 101),Z2804,Z3939⟩,⟨Z1095,(R (R Z2222 u105 105) u123 123),(R u64 Z3162 64),Z4032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2435538 ok2435538)
