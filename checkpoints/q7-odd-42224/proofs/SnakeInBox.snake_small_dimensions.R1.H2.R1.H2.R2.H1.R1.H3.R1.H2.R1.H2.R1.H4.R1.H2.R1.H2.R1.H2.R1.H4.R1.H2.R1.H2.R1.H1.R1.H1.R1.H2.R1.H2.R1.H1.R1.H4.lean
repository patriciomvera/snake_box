import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2478430 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14227767303) (lf 155653) (lf 155653)) (lf 6912548903) (lf 14698586323) (lf 2056419)) (node (node (lf 9961593105864873607174) (lf 13423181896) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702701) (lf 1794139) (lf 2089185)) (node (node (lf 118208171548823) (lf 15033172047) (lf 118208171548823) (lf 118208171548823)) (lf 4362592303) (lf 15101321437) (lf 3326247)) (node (lf 14966595743) (lf 57729796874309) (lf 1925227) (lf 3342687))) (node (node (node (lf 4630618117) (lf 11543969816) (lf 4630618117) (lf 4630618117)) (lf 10920940888539839889416) (lf 102762089264516544363790356) (lf 16712130775)) (node (node (lf 10805715081) (lf 116560715481146) (lf 10805715081) (lf 10805715081)) (lf 1466515) (lf 53332555816989) (lf 3293443)) (node (node (lf 14563942553) (lf 2031830) (lf 14563942553) (lf 14563942553)) (lf 1144019871287591070) (lf 57731139264581) (lf 3506487)) (node (lf 35736342732817) (lf 876623) (lf 15906726117) (lf 3457383))) (node (node (node (lf 581639) (lf 92369446043676) (lf 581639) (lf 581639)) (lf 130303739125925) (lf 119311441649815) (lf 17114833147)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 1581225) (lf 139103322218709) (lf 3260687)) (node (node (lf 1286173) (lf 17047683198) (lf 1286173) (lf 1286173)) (lf 811075) (lf 61029808136231) (lf 3547567)) (node (lf 8265006124671624741008) (lf 7315497029) (lf 1957999) (lf 3449251))) (node (node (node (lf 6198790635083801870468) (lf 102265856147496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449600047) (lf 119311441764505) (lf 14020088509751603462204)) (node (node (lf 10537345173) (lf 2031683) (lf 10537345173) (lf 10537345173)) (lf 138001260044443) (lf 123710025195735) (lf 3522841)) (node (lf 990879889489084556) (lf 117111478853765) (lf 57731139051561) (lf 3178833)) (node (lf 95119098552483) (lf 1695943) (lf 958515) (lf 10200743943)))) (node (node (node (node (lf 1335429) (lf 15033171975) (lf 1335429) (lf 1335429)) (lf 783718705347707014) (lf 14698569875) (lf 1859763)) (node (node (lf 927837191354318982) (lf 1753260) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766673) (lf 6107586587) (lf 2072801)) (node (node (lf 1253401) (lf 17046683727) (lf 1253401) (lf 1253401)) (lf 69823350956063) (lf 7181475939) (lf 3457321)) (node (lf 12819095703) (lf 99135754527523827993837576) (lf 7449960547) (lf 3490145))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (lf 1400875) (lf 102762974726248130400518164) (lf 2040055)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (lf 1466517) (lf 68725987057749) (lf 3457285)) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (lf 1441187619047702576) (lf 59930162274341) (lf 3522875)) (node (lf 53330676293657) (lf 1794253) (lf 130307900350637) (lf 3211631))) (node (node (node (lf 1630343) (lf 10469531676) (lf 1630343) (lf 1630343)) (lf 8707655931444491223180) (lf 9076798002144061571222) (lf 17114816747)) (node (node (lf 15944596496389) (lf 139650862661696) (lf 15944596496389) (lf 15944596496389)) (lf 2039977) (lf 121510330736797) (lf 3358995)) (node (lf 85837127663781805736280084) (lf 1859779) (lf 128108608643271) (lf 3375433)) (node (lf 3422904355) (lf 14832771277) (lf 13503516619794991923246) (lf 3391869))) (node (node (node (lf 1207006482650996740) (lf 11274936360) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11745452199) (lf 136903762043081) (lf 2089087)) (node (node (lf 14295441557) (lf 17046683715) (lf 14295441557) (lf 14295441557)) (lf 1126004372998013082) (lf 1843297) (lf 3326235)) (node (lf 2214846491) (lf 125908377182341) (lf 128108608659657) (lf 3227987)) (node (lf 11611218085) (lf 53331750395977) (lf 974899) (lf 11275395112)))) (node (node (node (node (lf 1335443) (lf 2031623) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 51132995625029) (lf 8389566549)) (node (node (lf 2214731785) (lf 2031788) (lf 2214731785) (lf 2214731785)) (lf 1466419) (lf 16846135515) (lf 1843393)) (node (node (lf 10330320810210796666888) (lf 125358553464916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 69823216705583) (lf 15772459235) (lf 3309867)) (node (lf 18144022470681) (lf 8560226109437932765320) (lf 16040943787) (lf 3391845))) (node (node (node (lf 11074183301) (lf 116558433779736) (lf 11074183301) (lf 11074183301)) (lf 102816082665643) (lf 121510599237781) (lf 2056315)) (node (node (lf 1812127763) (lf 12885450816) (lf 1812127763) (lf 1812127763)) (lf 3422871575) (lf 68725718556749) (lf 3547567)) (node (node (lf 87421711769747) (lf 126459138850916) (lf 87421711769747) (lf 87421711769747)) (lf 1441187618913386528) (lf 107598678076771388835266596) (lf 3326269)) (node (lf 106113677910173) (lf 1925339) (lf 15906676909) (lf 3342703))) (node (node (node (lf 40134925950981) (lf 14362574876) (lf 40134925950981) (lf 40134925950981)) (lf 3288719403) (lf 1777753) (lf 16846119099)) (node (node (lf 10182728842672787832836) (lf 1753155) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 34638710399019) (lf 8265136760400524181660) (lf 3227927)) (node (lf 88521223397517) (lf 46734143692805) (lf 8781695141208057757862) (lf 3490121)) (node (lf 11476967587) (lf 15906611405) (lf 140203773485287) (lf 3539325))) (node (node (node (lf 112711552868493) (lf 125355600674856) (lf 112711552868493) (lf 112711552868493)) (lf 16040452263) (lf 123709622493337) (lf 14093884496544365527102)) (node (node (lf 14295408773) (lf 123158724870216) (lf 14295408773) (lf 14295408773)) (lf 68723570860061) (lf 53332690018385) (lf 3522845)) (node (lf 2080595991) (lf 1630279) (lf 136904835915977) (lf 3424597)) (node (lf 15369314469) (lf 14027432137) (lf 811091) (lf 12483354682)))) (node (node (node (node (lf 872488965) (lf 17046683655) (lf 872488965) (lf 872488965)) (lf 57727112224777) (lf 48933972254741) (lf 1040503)) (node (node (lf 5436219409) (lf 12482797626) (lf 5436219409) (lf 5436219409)) (lf 3959840803) (lf 9224371956933029675162) (lf 3227907)) (node (node (lf 10330573015638421438472) (lf 139652204838996) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106115691405487) (lf 15772442787) (lf 3359031)) (node (lf 53330676293663) (lf 630851) (lf 1941613) (lf 3539301))) (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 1053937981860438178) (lf 990910679573217428) (lf 8389615675)) (node (node (lf 10403094675) (lf 13893107776) (lf 10403094675) (lf 10403094675)) (lf 1396180759832051750) (lf 139103053766869) (lf 3326221)) (node (node (lf 120409073885339) (lf 16644882534) (lf 120409073885339) (lf 120409073885339)) (lf 1597507) (lf 1044961022799544484) (lf 3440961)) (node (lf 106113677893777) (lf 6241787981) (lf 139104127590605) (lf 3424627))) (node (node (node (lf 79791760605864921497911300) (lf 16644276252) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3154468903) (lf 53332287234073) (lf 14020088513050675347516)) (node (node (lf 10537312403) (lf 15301640259) (lf 10537312403) (lf 10537312403)) (lf 94905178124557991190806554) (lf 69825498701855) (lf 3408153)) (node (lf 121506840682637) (lf 117111747322053) (lf 1908841) (lf 3244363)) (node (lf 8338730055520019054755) (lf 663631) (lf 1071986469257216176) (lf 3441023))) (node (node (node (lf 139271) (lf 12483657786) (lf 139271) (lf 139271)) (lf 35737416572945) (lf 136903761928345) (lf 2089213)) (node (node (lf 2080579607) (lf 139651399532616) (lf 2080579607) (lf 2080579607)) (lf 1564735) (lf 12986944728738600517664) (lf 3391779)) (node (lf 86441664369572614550798358) (lf 7896134315035445444742) (lf 136904835899593) (lf 3359067)) (node (lf 15369281669) (lf 6107603027) (lf 2056439) (lf 1105987))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228185172) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912532515) (lf 14295916691) (lf 2056403)) (node (node (lf 1302673) (lf 1409103) (lf 1302673) (lf 1302673)) (lf 12953460911) (lf 6376104027) (lf 2089153)) (node (node (lf 118208171532435) (lf 2031695) (lf 118208171532435) (lf 118208171532435)) (lf 4362592287) (lf 15101272225) (lf 3375401)) (node (lf 10671579287) (lf 44535120437257) (lf 7449976939) (lf 3375457))) (node (node (node (lf 4630683653) (lf 102264782405656) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929608) (lf 102762974726248130400632852) (lf 17114783975)) (node (node (lf 11879587985) (lf 14362820666) (lf 11879587985) (lf 11879587985)) (lf 12550824099) (lf 68725718605909) (lf 3326211)) (node (node (lf 14563877001) (lf 16913186940) (lf 14563877001) (lf 14563877001)) (lf 1581121) (lf 59930162520133) (lf 3522871)) (node (lf 53330676293661) (lf 876635) (lf 16980484331) (lf 3539303))) (node (node (node (lf 1122439) (lf 11544002588) (lf 1122439) (lf 1122439)) (lf 130303739076749) (lf 118211661586583) (lf 16980599019)) (node (node (lf 15944596496403) (lf 126456722931776) (lf 15944596496403) (lf 15944596496403)) (lf 1581209) (lf 123709890928797) (lf 3293455)) (node (node (lf 33537319477269) (lf 139654889193596) (lf 33537319477269) (lf 33537319477269)) (lf 1614019) (lf 108203214782563847118798886) (lf 3211591)) (node (lf 1335331) (lf 5167947789) (lf 69826438324327) (lf 3187075))) (node (node (node (lf 1155085) (lf 105564391079976) (lf 1155085) (lf 1155085)) (lf 91277957943850287122169894) (lf 123709622509769) (lf 16980599005)) (node (node (lf 117108525703317) (lf 2031811) (lf 117108525703317) (lf 117108525703317)) (lf 855786745484361882) (lf 140202833862871) (lf 3195163)) (node (lf 990878240020267148) (lf 125907571875973) (lf 1621353597059760200) (lf 3211601)) (node (lf 11342749859) (lf 1827023) (lf 1007735) (lf 10201653272)))) (node (node (node (node (lf 1597573) (lf 15033491552) (lf 1597573) (lf 1597573)) (lf 1035923583082487942) (lf 1744981) (lf 1728691)) (node (node (lf 1187857) (lf 15033794656) (lf 1187857) (lf 1187857)) (lf 12953460909) (lf 104576584825608357357961242) (lf 2072769)) (node (node (lf 13745439023113) (lf 17047347326) (lf 13745439023113) (lf 13745439023113)) (lf 4228341807) (lf 6778806307) (lf 3506473)) (node (lf 14966579351) (lf 99135754527527676485861384) (lf 7449960491) (lf 3514795))) (node (node (node (lf 11074084997) (lf 109961363914776) (lf 11074084997) (lf 11074084997)) (lf 32438747488291) (lf 119311307530437) (lf 2040041)) (node (node (lf 1543675923) (lf 16644522042) (lf 1543675923) (lf 1543675923)) (lf 1351829) (lf 53332555767837) (lf 3482023)) (node (node (lf 10404224882845128286226) (lf 16644833376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1441187619047702560) (lf 107598678076773038304280644) (lf 3195197)) (node (lf 53330676293649) (lf 1925325) (lf 139104127639725) (lf 3244399))) (node (node (node (lf 1122313) (lf 109961632350236) (lf 1122313) (lf 1122313)) (lf 1062946280693907596) (lf 9076770979996205891734) (lf 17114816731)) (node (node (lf 46731190542357) (lf 13422362691) (lf 46731190542357) (lf 46731190542357)) (lf 2039961) (lf 139103053717661) (lf 3195157)) (node (lf 85837127663781805736280076) (lf 1613893) (lf 131407143526599) (lf 3408201)) (node (lf 6644129827) (lf 14832738501) (lf 16040943847) (lf 3416479))) (node (node (node (lf 1207006483456327693) (lf 116559507521576) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 12819226795) (lf 119311441666201) (lf 14093884496544902529118)) (node (node (lf 10537312389) (lf 17047249022) (lf 10537312389) (lf 10537312389)) (lf 1126002723126591642) (lf 53332690051161) (lf 3375389)) (node (lf 2214846487) (lf 8412670172896167502018) (lf 128108608659625) (lf 3277139)) (node (lf 95119098552453) (lf 53331750395921) (lf 1007715) (lf 1409031)))) (node (node (node (node (lf 1597587) (lf 2031751) (lf 1597587) (lf 1597587)) (lf 57727649128487) (lf 51132995624981) (lf 7852564565)) (node (node (lf 3288473609) (lf 16912842876) (lf 3288473609) (lf 3288473609)) (lf 483379) (lf 14832853147) (lf 1144052860462039232)) (node (node (lf 10330573015638421454868) (lf 126458065109076) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 69823216705567) (lf 15369789603) (lf 3326251)) (node (lf 35736342749213) (lf 8560262138234951729288) (lf 15772442795) (lf 3424613))) (node (node (node (lf 13221666949) (lf 14362542104) (lf 13221666949) (lf 13221666949)) (lf 102815948431523) (lf 119311307415701) (lf 8523849851)) (node (node (lf 5570224147) (lf 13087801408) (lf 5570224147) (lf 5570224147)) (lf 4228177943) (lf 68725718556701) (lf 3326217)) (node (node (lf 102815008792731) (lf 16644866148) (lf 102815008792731) (lf 102815008792731)) (lf 12953575585) (lf 107598678076773038304034852) (lf 3350935)) (node (lf 123705863954589) (lf 1053962173398220994) (lf 16980484301) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 123155772080156) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 53332287332425) (lf 9372081034554964132026)) (node (node (lf 86321931657363) (lf 1753283) (lf 86321931657363) (lf 86321931657363)) (lf 34638710399003) (lf 9298167940976811278492) (lf 3277079)) (node (lf 121506840682651) (lf 55530236715013) (lf 9076843046387410583718) (lf 3539273)) (node (lf 11476983971) (lf 14832738445) (lf 9372022478413690945710) (lf 3359103))) (node (node (node (lf 95118293049477) (lf 16644374568) (lf 95118293049477) (lf 95118293049477)) (lf 16040583343) (lf 136903762026697) (lf 14093884494345342271550)) (node (node (lf 7822122132367603810436) (lf 125357748158536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723839311901) (lf 53332690018337) (lf 3522847)) (node (lf 4228112411) (lf 12027628456416746422278) (lf 16712016101) (lf 3473749)) (node (lf 11611185285) (lf 15101206729) (lf 811059) (lf 12885426183)))) (node (node (node (node (lf 2483101701) (lf 17046757502) (lf 2483101701) (lf 2483101701)) (lf 57727649128457) (lf 51132995510293) (lf 974951)) (node (node (lf 82209907429036952849055752) (lf 13087752250) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959840787) (lf 1810525) (lf 3252619)) (node (node (lf 10805780631) (lf 15034138720) (lf 10805780631) (lf 10805780631)) (lf 106115691405471) (lf 8634112179769926238370) (lf 3408183)) (node (lf 18143888220177) (lf 745549) (lf 68726792478821) (lf 3359079))) (node (node (node (lf 73735) (lf 16644243480) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 972894631594852500) (lf 8523833451)) (node (node (lf 12013707411) (lf 116561118134336) (lf 12013707411) (lf 12013707411)) (lf 1396180759832051734) (lf 121510733455517) (lf 3162383)) (node (node (lf 102815008776339) (lf 138553901154406) (lf 102815008776339) (lf 102815008776339)) (lf 565315) (lf 1062975421309026468) (lf 3473729)) (node (lf 123705863938193) (lf 7315529805) (lf 139104127590573) (lf 3506547))) (node (node (node (lf 110510650499205) (lf 138548935098396) (lf 110510650499205) (lf 110510650499205)) (lf 4228243499) (lf 123709622509781) (lf 14020088513050675216444)) (node (node (lf 117108525670547) (lf 15302418532) (lf 117108525670547) (lf 117108525670547)) (lf 105015911211163) (lf 12913153249393756454942) (lf 3424537)) (node (lf 121506572181645) (lf 125907840344261) (lf 57731273498697) (lf 3260747)) (node (lf 1351717) (lf 647239) (lf 974965) (lf 3473791))) (node (node (node (lf 647185) (lf 12886310976) (lf 647185) (lf 647185)) (lf 1369121227842846736) (lf 9150593986187843240136) (lf 17114833121)) (node (node (lf 10256524826167014998022) (lf 14227767375) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4362592315) (lf 12986944728738600452128) (lf 3457315)) (node (lf 10805829787) (lf 8486430125394151096454) (lf 128108474212521) (lf 3490139)) (node (lf 1368103) (lf 5704933395) (lf 2023651) (lf 1597575))))) (node (node (node (node (node (lf 1106053) (lf 1753095) (lf 1106053) (lf 1106053)) (lf 6912598055) (lf 14698602707) (lf 2056371)) (node (node (lf 1433745) (lf 1695916) (lf 1433745) (lf 1433745)) (lf 97318390276241) (lf 6376087635) (lf 2072825)) (node (node (lf 711652314142883974) (lf 2031823) (lf 711652314142883974) (lf 711652314142883974)) (lf 8523358271) (lf 1859683) (lf 3408169)) (node (lf 12819095707) (lf 99135754527527676485877828) (lf 7315742819) (lf 3408225))) (node (node (node (lf 4630814725) (lf 105563317338136) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331913224) (lf 102762974708232082422267924) (lf 17114783959)) (node (node (lf 14027071633) (lf 123157785346106) (lf 14027071633) (lf 14027071633)) (lf 12550824083) (lf 68725718605853) (lf 3350935)) (node (node (lf 1269787) (lf 17047404670) (lf 1269787) (lf 1269787)) (lf 35738356260913) (lf 55531981545509) (lf 3359035)) (node (lf 35736342700049) (lf 12175328519692063703106) (lf 15906726061) (lf 3211625))) (node (node (node (lf 1237127) (lf 102265050841116) (lf 1237127) (lf 1237127)) (lf 792728653582860428) (lf 9076798002144061571270) (lf 16980599003)) (node (node (lf 46730922074131) (lf 16644571200) (lf 46730922074131) (lf 46730922074131)) (lf 2040001) (lf 123709890863261) (lf 3326223)) (node (lf 51131384569877) (lf 1630403) (lf 108203214755541699262988326) (lf 3227975)) (node (lf 6644080675) (lf 7315628109) (lf 69826438324271) (lf 3219847))) (node (node (node (lf 15944059559941) (lf 11274838056) (lf 15944059559941) (lf 15944059559941)) (lf 11879702699) (lf 136904298930391) (lf 16980484317)) (node (node (lf 10268876933) (lf 16912449603) (lf 10268876933) (lf 10268876933)) (lf 1126004372998078634) (lf 140202699612375) (lf 3244315)) (node (lf 990879889489035404) (lf 125908377247941) (lf 15638257893) (lf 3244369)) (node (lf 11611185315) (lf 1958095) (lf 974947) (lf 10469212167)))) (node (node (node (node (lf 1204359) (lf 15301927012) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 48933972369477) (lf 1126035161941164210)) (node (node (lf 3288473613) (lf 15302230116) (lf 3288473613) (lf 3288473613)) (lf 11879686289) (lf 14967087323) (lf 2040033)) (node (node (lf 48929945346069) (lf 14363033684) (lf 48929945346069) (lf 48929945346069)) (lf 4228341791) (lf 7181459491) (lf 3522857)) (node (lf 14966841503) (lf 114912455614661) (lf 16040960235) (lf 3539297))) (node (node (node (lf 10000375941) (lf 10201194520) (lf 10000375941) (lf 10000375941)) (lf 1342130966160039970) (lf 121510330785941) (lf 2040025)) (node (node (lf 1812111379) (lf 138550948364346) (lf 1812111379) (lf 1812111379)) (lf 11946721428) (lf 68725987057741) (lf 3514795)) (node (node (lf 10404368998033204142098) (lf 138553498501216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11806208975238779502624) (lf 107598678076773038304280612) (lf 3244349)) (node (lf 87046200935750735069642768) (lf 1794243) (lf 16980484325) (lf 3285391))) (node (node (node (lf 22541129293829) (lf 10469629980) (lf 22541129293829) (lf 22541129293829)) (lf 1062944631225090188) (lf 9076798002144061472918) (lf 17114816699)) (node (node (lf 46730922074117) (lf 14227767363) (lf 46730922074117) (lf 46730922074117)) (lf 136352328122520) (lf 139103053652125) (lf 3277077)) (node (lf 85837127663781805736230924) (lf 55530505183301) (lf 9076870068535266394310) (lf 3424585)) (node (lf 87650737709102135901454371) (lf 15906480325) (lf 17114718439) (lf 3441021))) (node (node (node (lf 95117487743109) (lf 14362673192) (lf 95117487743109) (lf 95117487743109)) (lf 16040452267) (lf 123709622493385) (lf 14093884496544902529086)) (node (node (lf 117108525670533) (lf 116561655005256) (lf 117108525670533) (lf 117108525670533)) (lf 35738222026781) (lf 53332690051153) (lf 3391773)) (node (lf 4228128799) (lf 7822338331541218279556) (lf 16712016103) (lf 3375445)) (node (lf 125905692598437) (lf 53331750363153) (lf 1007699) (lf 1409159)))) (node (node (node (node (lf 1597603) (lf 16912449543) (lf 1597603) (lf 1597603)) (lf 26940786647049) (lf 46734814781461) (lf 2023543)) (node (node (lf 5435957257) (lf 17047060606) (lf 5435957257) (lf 5435957257)) (lf 417827) (lf 14967070931) (lf 3187075)) (node (node (lf 10330573011789929414664) (lf 16644735060) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8523341871) (lf 15772475619) (lf 3359023)) (node (lf 35736342749209) (lf 8560262142083443753096) (lf 16846250155) (lf 3457381))) (node (node (node (lf 13221798021) (lf 123155503644696) (lf 13221798021) (lf 13221798021)) (lf 129204227498147) (lf 121510330671253) (lf 8389615723)) (node (node (lf 82814444134824463330082835) (lf 109964048269376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7986470935) (lf 123709890978005) (lf 3178765)) (node (node (lf 102814874558611) (lf 138553766936676) (lf 102814874558611) (lf 102814874558611)) (lf 1581247) (lf 1062977070778040516) (lf 3375425)) (node (lf 88521223381137) (lf 1679437) (lf 16980484269) (lf 3359091))) (node (node (node (lf 40134926016521) (lf 125354795368476) (lf 40134926016521) (lf 40134926016521)) (lf 4228259887) (lf 53332287332377) (lf 2072701)) (node (node (lf 10268876947) (lf 15033172035) (lf 10268876947) (lf 10268876947)) (lf 94905178124558541550665770) (lf 1826911) (lf 3326231)) (node (lf 121506572230797) (lf 55531042086981) (lf 9076870068535266164902) (lf 3162443)) (node (lf 12013854883) (lf 15906480269) (lf 1958125) (lf 3383707))) (node (node (node (lf 112711552966797) (lf 138549740404776) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 119311307448473) (lf 17114587327)) (node (node (lf 1237015) (lf 16644636744) (lf 1237015) (lf 1237015)) (lf 1423172670715281436) (lf 53332555735073) (lf 3178785)) (node (lf 6375596059) (lf 12027736546106338197510) (lf 15638241481) (lf 3490133)) (node (lf 15369347237) (lf 14027399313) (lf 679987) (lf 12886007872)))) (node (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (lf 10920688686960707141640) (lf 64327672045589) (lf 17114800375)) (node (node (lf 10805715085) (lf 109963645616186) (lf 10805715085) (lf 10805715085)) (lf 1532083) (lf 53332555817045) (lf 3260675)) (node (node (lf 14563877015) (lf 15302574180) (lf 14563877015) (lf 14563877015)) (lf 140200551866543) (lf 1876069) (lf 3424567)) (node (lf 35736342732825) (lf 876621) (lf 68726792429645) (lf 3408231))) (node (node (node (lf 188423) (lf 138548666662936) (lf 188423) (lf 188423)) (lf 97318390292645) (lf 990909030104334484) (lf 8523833435)) (node (node (lf 10403111059) (lf 14362869824) (lf 10403111059) (lf 10403111059)) (lf 1396180759026647062) (lf 139103053766813) (lf 3211535)) (node (node (lf 120409073868947) (lf 139653412798566) (lf 120409073868947) (lf 120409073868947)) (lf 581699) (lf 1062977070777794724) (lf 3506497)) (node (lf 123708011454621) (lf 5436448781) (lf 130307497500845) (lf 3539315))) (node (node (node (lf 110511187370117) (lf 139648446742556) (lf 110511187370117) (lf 110511187370117)) (lf 7449468971) (lf 119311441764553) (lf 14020088513050138345532)) (node (node (lf 14295408787) (lf 15435874371) (lf 14295408787) (lf 14295408787)) (lf 138001528610987) (lf 12913288357932668928030) (lf 3473689)) (node (lf 720662262378037388) (lf 112713432342661) (lf 57731273498665) (lf 3293515)) (node (lf 55528088969251) (lf 778319) (lf 1007733) (lf 3506559))) (node (node (node (lf 647199) (lf 1409091) (lf 647199) (lf 647199)) (lf 1369129474381430800) (lf 9150593986187843141784) (lf 2089209)) (node (node (lf 87421443301523) (lf 1753167) (lf 87421443301523) (lf 87421443301523)) (lf 35738356244511) (lf 12986944728738332016672) (lf 3506467)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 16712016073) (lf 3277151)) (node (lf 2751782947) (lf 12470404363979179180050) (lf 2023635) (lf 1105999))))) (node (node (node (node (node (lf 1204357) (lf 1753223) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 14430134419) (lf 1859795)) (node (node (lf 1695903) (lf 14228488276) (lf 1695903) (lf 1695903)) (lf 11879686313) (lf 6376087579) (lf 16980582625)) (node (node (lf 963857191877664902) (lf 16912449615) (lf 963857191877664902) (lf 963857191877664902)) (lf 69823350956079) (lf 6913040483) (lf 3424553)) (node (lf 14966579355) (lf 99135164195684672269221896) (lf 7315742763) (lf 3440993))) (node (node (node (lf 78582687194285503361908741) (lf 10201096216) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879653543) (lf 102762974726246480931749908) (lf 16577781975)) (node (node (lf 7674638256168252833928) (lf 125356808634426) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466533) (lf 53332555767885) (lf 3391749)) (node (node (lf 32437539397651) (lf 125359358771296) (lf 32437539397651) (lf 32437539397651)) (lf 35738356260897) (lf 59930430971973) (lf 3391803)) (node (lf 53328528744465) (lf 1679555) (lf 139104127639781) (lf 3309933))) (node (node (node (lf 1368199) (lf 105563585773596) (lf 1368199) (lf 1368199)) (lf 1062946280693907620) (lf 8191327264458147414166) (lf 16980598971)) (node (node (lf 46731190509587) (lf 138551351017536) (lf 46731190509587) (lf 46731190509587)) (lf 1384601) (lf 139103053717709) (lf 3457297)) (node (lf 85837127537679366701088780) (lf 1728707) (lf 108203214782563297027211302) (lf 3342663)) (node (lf 2886000675) (lf 7315496973) (lf 69826438291503) (lf 3375485))) (node (node (node (lf 42333143965709) (lf 13087604776) (lf 42333143965709) (lf 42333143965709)) (lf 11879702695) (lf 123709622509721) (lf 139105000063196)) (node (node (lf 117108257235077) (lf 16913031292) (lf 117108257235077) (lf 117108257235077)) (lf 1126004372998078618) (lf 9371954918371161129118) (lf 3277083)) (node (lf 1302559) (lf 117111747289221) (lf 136904835916005) (lf 3342673)) (node (lf 15369281699) (lf 1712209) (lf 974931) (lf 11274616839)))) (node (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 48933972369429) (lf 8389566565)) (node (node (lf 5435957261) (lf 15436447846) (lf 5435957261) (lf 5435957261)) (lf 12953460881) (lf 14832853203) (lf 2040001)) (node (node (lf 48929945346057) (lf 123159530176596) (lf 48929945346057) (lf 48929945346057)) (lf 8523341883) (lf 15504023779) (lf 3195179)) (node (lf 1318945) (lf 8560262142083443769540) (lf 16846282987) (lf 3375461))) (node (node (node (lf 13221601413) (lf 13892780056) (lf 13221601413) (lf 13221601413)) (lf 1342130966965370923) (lf 121510599237829) (lf 16712016089)) (node (node (lf 5570207763) (lf 139650460008506) (lf 5570207763) (lf 5570207763)) (lf 4228276247) (lf 68725987057693) (lf 3522821)) (node (node (lf 10404369013426501148690) (lf 139653010145376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1441187619047604256) (lf 107598678058756990325784612) (lf 3277117)) (node (lf 88521357631641) (lf 1925315) (lf 15906676941) (lf 3309935))) (node (node (node (lf 22541666164741) (lf 116558702215196) (lf 22541666164741) (lf 22541666164741)) (lf 1062946280693858444) (lf 9076798001593970114710) (lf 16846250171)) (node (node (lf 46731190509573) (lf 14228676692) (lf 46731190509573) (lf 46731190509573)) (lf 1531963) (lf 9298167940976811344076) (lf 3211543)) (node (lf 88521223397525) (lf 55531042054213) (lf 9076870068535266394278) (lf 3457353)) (node (lf 11208532131) (lf 13758931085) (lf 16040911023) (lf 3506557))) (node (node (node (lf 95118293082253) (lf 123156577386536) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 136904298930389) (lf 14093884496544902398014)) (node (node (lf 14295474325) (lf 14362935368) (lf 14295474325) (lf 14295474325)) (lf 68723839311931) (lf 53332690051105) (lf 3440925)) (node (lf 6375612447) (lf 8412634141899923931268) (lf 15638257865) (lf 3391829)) (node (lf 11342749829) (lf 12396576851988690042896) (lf 1007667) (lf 12482723847)))) (node (node (node (node (lf 873787397950718084) (lf 16912539772) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727649128485) (lf 51133264076821) (lf 8523800679)) (node (node (lf 5436088337) (lf 105565599039546) (lf 5436088337) (lf 5436088337)) (lf 417811) (lf 14967070875) (lf 3195139)) (node (node (lf 10330573015638421454856) (lf 138552693194836) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 8523341855) (lf 15504007331) (lf 3309873)) (node (lf 53328528793625) (lf 647245) (lf 9224444023324234498218) (lf 3506533))) (node (node (node (lf 7231862348606289805445) (lf 125354526933016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167038635) (lf 990910679573217476) (lf 8389615707)) (node (node (lf 10134659219) (lf 12885549120) (lf 10134659219) (lf 10134659219)) (lf 1396149972701069334) (lf 123709890977949) (lf 3195149)) (node (node (lf 120407060603027) (lf 139653278580836) (lf 120407060603027) (lf 120407060603027)) (lf 1581217) (lf 1062977070778040484) (lf 3408193)) (node (lf 123705863938201) (lf 5436448837) (lf 15906480301) (lf 3391859))) (node (node (node (lf 40134926082057) (lf 126454307012636) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 48933972287513) (lf 14020088513050675347548)) (node (node (lf 117108257235091) (lf 15033983072) (lf 117108257235091) (lf 117108257235091)) (lf 94905178124558541550665754) (lf 69825498701915) (lf 3375385)) (node (lf 88521223348365) (lf 55531042021381) (lf 9076870067985174806694) (lf 3195211)) (node (lf 15235113123) (lf 8707854109071898083468) (lf 1941713) (lf 3408255))) (node (node (node (lf 918820095555379332) (lf 139649252048936) (lf 918820095555379332) (lf 918820095555379332)) (lf 35737416622121) (lf 136903762026649) (lf 9408965512754617893054)) (node (node (lf 1677910035) (lf 138551887888456) (lf 1677910035) (lf 1677910035)) (lf 1423205656064114716) (lf 12986944728738600517712) (lf 3359011)) (node (lf 6375596055) (lf 127008023060679) (lf 15638241449) (lf 3539285)) (node (lf 125905692565637) (lf 1728595) (lf 111830139851395718072385586) (lf 1597447)))) (node (node (node (node (lf 1409392645) (lf 92369177608216) (lf 1409392645) (lf 1409392645)) (lf 10920940892388331929636) (lf 102762974726248130400632900) (lf 16712130791)) (node (node (lf 11879456909) (lf 12482895930) (lf 11879456909) (lf 11879456909)) (lf 1466531) (lf 68725987057755) (lf 3285391)) (node (node (lf 14563877013) (lf 15436791910) (lf 14563877013) (lf 14563877013)) (lf 140200551866527) (lf 59930430972003) (lf 3473719)) (node (lf 53328528777241) (lf 745551) (lf 1639370194860933196) (lf 3424615))) (node (node (node (lf 319495) (lf 139648178307096) (lf 319495) (lf 319495)) (lf 95119232770189) (lf 990910679573102740) (lf 8523833403)) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396180759831953430) (lf 123709890928845) (lf 3244303)) (node (node (lf 981871590655615122) (lf 16913465468) (lf 981871590655615122) (lf 981871590655615122)) (lf 680003) (lf 1892455) (lf 3522881)) (node (lf 123705863905425) (lf 6241755205) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 11544100904) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 136903762043093) (lf 114852565098911132447113276)) (node (node (lf 86321931657349) (lf 15436636262) (lf 86321931657349) (lf 86321931657349)) (lf 102816351084699) (lf 12913288357382577569822) (lf 3490073)) (node (lf 990879889489084564) (lf 125908377215173) (lf 57731273269289) (lf 3342667)) (node (lf 55528088969221) (lf 909391) (lf 958547) (lf 3539327))) (node (node (node (lf 647215) (lf 1597612) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 9150593986187708924056) (lf 17114800353)) (node (node (lf 118207768879251) (lf 1753295) (lf 118207768879251) (lf 118207768879251)) (lf 69823350956091) (lf 12986944727638820388896) (lf 3522851)) (node (lf 12819112095) (lf 1646665) (lf 15638012073) (lf 3318163)) (node (lf 3154452519) (lf 14430150867) (lf 2023603) (lf 1695879))))))
set_option maxRecDepth 524288 in
private def p2478430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28124dec29f137926c614989e0840f00fc10343fd867e0ff21f7c3d907dd17261ef85c889bf0f7426f44db87ba136a02cc03b00b10dd6020837486e701041b944dd87ba137207dc03d01f50f961f28a5286db0d144d8406186860db2021c04300c104160228104820f0114083420b808e082a104c0470411139e1f184e686d70d0c1b5436f86860dba28dc3490a350df61a2837c86f30d141bc45d387ca174a1bdc34506f5164613685908ce70f8c33940bd808a02f254ac5070a852a4e50c865a9523189c1bb854c85d30ba40404a8f8bf614ea546c37711451a5e34b8002951708041104a89846a091a394c7410e511c963ea8724950f144c0ec496f8faa25ba140c28d05020222542c23305c92a0e32782e492cf017c4b34a81846a07623abc3a50b921d5c3e287a894ff1124303854e94fb0f441e9824a85130a2432d4a7b8c9e08dc1724a798b6214f253bc7d504521c9416a4a75869e1bd6533841e889b020435d87c30de9060e313818285b71f5416d4447888e17f42264a738c66196a360c62706ee1132174c7ad0d810b8e174860505c529c614581b912cd29be1e884ce9387124c536815d00e6270a536c49109260b9a4b3c3f512cd29ae037815c94d30ddc2224a678be210542974a6581fe1122531c5c10cd92986247848d0889297e1e583c9071d297632d8a5b8bda107a52cc3b1099d295e07a844894ab03d426a844894a7143c28885d28b23164411c4a5183c208cc1224a4f826a057a526c7cd0cad292e319866e949303dc08a4a4782be057424783d3099d291630d893c94870f4c03b4a418c7228fe257865a8ebf1d7c1d249df8bc2277a51ec29d055928ee08b8a07066128e61ff845d087128de25c8498946b16442ec4a33887628c630582ac945f18442548422943317b42114a0d81f203dc34d49fd85de27f24f1c34f143126ae2fa84228513278c211427f851209fc0444709833e13fa370c45914191b7e4d586de8db71f0436d46b18d621b8235ec6bd01011aae3558708945b0b244a04a2b8c0218ac29b4a2992a20892383c7c10e0d289e0fa82ac944b159429b4a23819628324cec29305f60804500899d04452886510894092a325443834a21859221da320c6410d0a250250fc2ed143d1d663ac83a4943f06741954a1d84520b5250dc7090f661b724bbc1190edf25dc3b74a198a0e14aa50bc4550352044a50ac4ab1421284e29785f108492846229834f084128360cf8a0c941f115c506c05702311d6e03a81648d3f0e9434f875a941701d4127430b83fe0c2c15c4a098f161b7a503c9510db5281611b824c9407187c2b889e89403186c10082b893ff188449249fd8c720bec32c895b065127ee2ae8201043d27e6100855f044127de347867d108e0c1442e40a3814602224fac50f06be15a429c44e189c2101422249f3860a0ca24bac9750e4927c6200843693df254c3e340e781ce10ea3aac359086d0a0e147828301111a5634a8755074927b617384970ced27ae319865893d30ddc4db86070aa502460498091065d19ce0c3849709cd19c633985e30ce1279e31f82d493cb17a42f7866e93c71f343b8c7c10ee1278630c830f0575277e2f7865a93bb0d7c29a49db8b0e14c24ecc6010ccd275e1bb844e93ab144c29b49d38eae0e924e8c31d063e02224e7c1fb03b1273618788c8939708cc17549c981c6132c1ff843886370c6418d49c185ce0bac0bf89c085a70b4c09549c78fa61f1a4e2c233048d270e15282a3002d27061358088937f143c29a49bd83ca0ab2467c8cf02991bb63e586ec937716642ec49b98b5a14da4dbc3770c4e112a4dac6390cb526ce2f6865a9363187c310837c935f17ec29b49ad86be14e21eac245048e0f5403b431b863602224d5c78b0f9d26a63bb814d0de31ac437847918f961e42371c7c50dc5269e06e89a48e1f1f14387495f8c0a199a467c95f0dd911e6467801688eb11e423a8914934b100c05f47938f821e4a44dc89b0fe2005a4d1c2cb058e21ca4d0c47908d624824cfc7d30f0526764a987029337144c29c4999861e19ba38cc7190faa1b5a4cbc081074a1af43e28756932b0ec42694993869610ea215c607085614e24c8c7350655263e2618438931b256c19847898f161e224c5c3ff08951e7e3e0879e8e471ac439149898956068c27c47d38faa1f4a4c3c79f0f821f622b5c6470c19060e287856b0a9d02f60c180bd02092616287854e93070ffc22449818fb21c763e0871c92ff1004306497d8402150a4bdc1a9065d25e61ff844492ef1f2c36c47b58bee196c3da89758faa1f1a4b9c0d7080610e24b8c4b30cb525be3da85f692db03bc156496b80de093a362c7470d4b020435286c492d312bc27c496780de029a4b1c57312c525962d881f50a6d258e2d885368eeb06a419546ad8d5a1dd211dc24f0496074411d495d835225724b0c95b0655257e3e5873692bb0cac32d895b8e6e1f263e587c892b31e3c3cdc7d50f35255e15c89558e6a254e3ea871892a31f0439c469b8006020434b87c50d791a66001869b0d311e563d987948e7f1ac439f494f81ea0aea4a6c7cb0edd252e06082ac9293000c1d286990f7e1d6216dc719057506ee16d824a836706ec0d98088928f227445388a1069e107a1d7c3af002d10a610085430be60ae2210c4210bbe10a24a2c35f086d) (ReplayFast.packedGroup 6 0x364075889a95af014c0d2811895ab076c10f4ad385da068c195401b843e006c1114ad181b203ac3c54acf85262ae2566c49d09f12b2e01e803b022d2b261dc83b708412b1e1a383490c192b161ec83dd09f90efe21183bf08492b0e19f833b08492b060ca82fd06552afe2dd8666957b09e40d2832e89170fe424e84d709152aee0b6816f0cdd2ae619f834112dd0c4e31f84d906252ade0ee850b0bbe25ba4ecc9d90a751ffe3ff88750d0a21ca55ac5c10a9d2ace1fc849d08450c4e189866e9563190c2d3866694ff0bfc50f48b9917229fa184c30706121aa234ac3ef0d2a1d82511c0cb0956288c36c894d14212abe0d4819d10a52ab622a80cb0956108a555c50f0ace14da554c34b0a5d2a9624e84a70ebd2a8e1f683e9153d1ffe3ff8aa315492a9e30d82010aba141c2a24aa5927e0b144634aa38ffe2a6e3428a9a90d3002c4344aa181020ba438886e7045a04b416c4a9f89ae13644cb4a9d80a6069c08c4a9b8d16231254cc04f044102d61fd80f70169236e00588da952f0fec2114a7f802a004c005877a8fff1ffc533c3230599281607580d90efd1ffe34288ad11261ffc48b49d38ac20e224a5c58b01021ebc2e447ff85f60a4c41e890711ca252c42d819d0196287c39a87370e72254c4a686db1402283c491893b11ee15c423487fe9297299c316883d13a629ec17d8293140224ec491890711ca205430c89b1057203d40fd8a0311ee281414982fb0c320ae40fd89b101ea18fc5008829035215b44a5832f0e6a1f4c336866f0b82135453f494b88ae015c14982fb0c320ae40ff89b101f2280413c821311020dd4066894a95071bf436e49d393a629ee33e894293a7274c502c68d1259274e38e87d90c320bec31f866f09aa19b44a987350e42282438d872702820a4c41e8907102a06a422a84d909ae0cbc491827904ee188404082e90e221b9c4e982d90b1608b40e18a050f41299e0398a5381d6059251bc0f51361281606c840702be02f422449d3825a02b407b8112929704641a886dd11d71bf41c448e7888e11240248405080e00541a348e386e2111a46fc58b0007000c388822c91b7004c00a874e91af0ddc2a688d38c0e11123fdc2b905761fec45148b383b6252a440c30f0c320a4c4d8886705711ffe44084550ffe24b2440c3770232044c025804f00a603d41c98867136e0d2c15c83f70bb61092433c1ff10cd21fe162889687b7015c1ed4869802a004c3bf486783fa28321edc1150e3226c21bac3db0d8a0dd23ffc67f0ffe250a403c807108520a630f8621123d203e29c8537079a0182403c2ed10f1200e40182fb10f1200e19587390db6046402b88808fff18644d882b90ff703d40fd8a028ff3186415c47f7895e068c0a447ed90d2219434d47e991aa2404404869a8f031a943c045d18ba214542cb47e384662a0c00a47d5854a29ec00947cb854a29b426481350026193c17347c5888e1124313837a8f870a9415183ac80bf017c1fa80a68f831f0453e824b079e10f23e0c3d1079a10f23dbc6510f6e0b9a3dfc4d70ebe1a7c36486a30a1625ba3dec2a5134903f6152840301fa04ec05f4555892619442aa87bb85460baa3dcc60b0879155632883ad0f6e0a9417545518aa217ec2aa47b7827a0eb23d9c34308791eb645c8237001622e4119823700261dea00bc80b002d1e8640b87a08f171f8c3c5477f90261dfa3bdc7f50ef511e640184788ef3201c3bc476b901e1daa3b4c80d0ed11d7640d875c8ea31fa43a8474f8fda1d3a399c64514090ece3ff83b2807300e4399434580920d1219cc7f906710db61f0836c86fb0f841be437987c20de21bdc3e106f50dd61ed837486e70f6c1b94375867a0dd21b9c33d06e50ece3fd83b2802b00541d9400b80160eca009c0130765005e46b80168f43239c00b478b9052005a3bfc8e3002d1dee45980168ef3234c00b476b91be005a3b4c8db002d1d7647580168ea3219c00b474f90fe005a399c7f7002d0eb61d68016868b0d1400b43398672005a1a3c347002d0e9e1d3801686870d0c00b43498692005a351c7330d451cc639987308e271ccc38947018e661c02374c7330dd11b5639986d48d731ccc35c46b38e661aca1d2c77f074902063bf808080071dfc001469d8f5a1a721fec7bf07f91b463df86d08e8b1efc3a247418f8a274a34bc7c50d2d1cae3e2872a8d971f1436546b78f8a1ada357c7c30d5d07363a081cc82f31d040bc40278e82009a386c7410e191be63e086f88e9b1f043a646f78f961bda35dc7cb0d751a863e586a08e4f1f2c39346f38f161bca38ac78b0ea11afe3d986be81371ecc04d46a78f661a9a37fc7b30f411bf63d9874e89171f5424542638faa098a361c7d50d8502d63ea80b48bef1eec2fb46fb8f7a17da37cc7b90bed1bde3db85f689171de424546f38ef6122a1fec76907f91b263b583fc874b1d741d242638e2a098a0e6c6ff03991b1e37e81cc8d871bdc0e646bf8df6073235dc6f9039905e63798178816b1b2405a409b8d8e026a040c6c301011abe35d80808d531afc04040278d5e009a353c6a9004d1a86353802680071a84001469d8d3a000a351c6a30005270e1d689c2941b00f45064a138c26284a3abc3df0ead288e2298a2293db19444f645df8bbe299a4f4c62713d128162008a36940711a450149e18b56)) (q (ReplayFast.packedGroup 6 0x3040778845095e0bcc5c14ad98c3211641ff805706fe10ec21c834b0936267c26a87c501ea045c36b86dd12a61bf415f82130711267e337899f09f1255e1ff845f0c422d7c4c580b7031610e44a3c48d09cd119608a887904f209dc5ce8b6d0d0a22b44508457175222a4100868d114a06a44ab82f3108a11944a38965167a07d43048ad90559119602b871b0db21c14500811908ca27e25d4cb6d1142115c02b87ef0a7e2c944538561069e1a3445281a9128e1b643a58117071203e41ba49478d0a22b445084a9114e15845b6845706fe1a1c3f78899113e25343c88a11128e2d0406680c507f2177c2ce8ba58b3607744a4411596da015c34288ad0d0e226444f81150d1a229422c81a9174a22842548b9b12f61cd439b87390e7a254c4a686db0f12045c08c84ff019a0e041f6841f10ce17d42f382b8974b228c5cd8ba4974f19b44c082be822b2e6c4518b6d00ae1a144568899113e18845d288a108ae1a3445281a9095225ec39b87390e7a253436d87070e9a1e2408a8117044613fc1f68866974b2db402b837f0d0a22b43f883ff08be19f434688af114a186422c81a912f61cd439c87d30db6292c5b38116931f03bc4c74ba381820462232c0c105222dfa08acb6d0d0e03341a881150712109423280f506e20fdc22588a2974304545cfc0c5019a1a5a5cecb9d0ada22a2518c0ef1462263a5cec55916da1fbc44c889f0c3608042be8573113a229c02b8b9b173a1cfc391870d157a0ae415f822104460a5414b80f903be09dc34d4b9d8ab215f444e8573114e2e6c2838b6d00ae14fc3f8837b0402186c34288ad0d0e1fbc44c889f0f321e8c3ef8543114619f44578a4b0b8e170c26a8b5f11420d3c4f1852f0b3a077c0ee8b9d044609e454f8b78973b1c0c38389530e720afc55e8a0c97370c145ccc67d115d2e5e18183010e461c34110822303be077413c8a0d0d7a2e565a682bc972718dc32d4b918cb619641e2849f0eb12e3e194833116c60c040d58996971b09e40d58330971717ac32b446588a21a144568421114612a423288a497131f4c5254b878656281c08b4b85833e25a25c1c65b16b21f3a599cb330715266e2b9899a970327ac182896096ff076c1564b7d8cce180429b40b7889611140c580b702092dee391878c96ef0df4234837a96d718ec5b54b7387fe10da5b5c63d132d2da635e872b05ed26b628a860c913718f433548618be214c2403c5f50bce2bba3b7c19d08461dbc089468791561a1c450861116d5200e1b480310a791a1e3438b6901ba03c444d4687915618ac3438b7310451a1e455868716ee21845b480c10d0a1a3434788ad114a225c308860f0352228445389ad01de2cf440388028d0f2dec44e88ab0d0e22844d6c8ab16d21a14456860f0556229c28989ac8d0f184422a88ad0d0e22925bdc45911562de634688a496ef0b244554b6996d2228430888ad0d0a22aa5baca0112aa0cba5b9c2cb11552dc62b080571437089450d811696df0b244304b6d8596208a5b4c8ab16d2229c3078b6b8d0a22b25b4cb6916d60ab430582a1053e10ec1b4889a96d722ac22f88a296d307d443c4b6781ea13543e24a2994520cc24dcc57713712d9637c87cc96c70c0c0cc832a92af06a430d895d065617bc4ab4b6192a60ae25afc62108be25e25aec3f107ad2a161518a8496b70a9409a82e68d6f0b2443a4173829205340b980690d6e1af25acca090f12044c52a84f88d8b1b141b94b5788e2182c26180e308712d5637f871e96a710dc21c803306dd2d4602780c902312d3e2f7866c969b0a5414b8696969703a451e4b498c0e10ea5a3c98d0cc12d160ed821c956f114c25486110cb61f343c987710f8e0d3c2b08a1116822ca420f859d0b3617d42f383fb0bbe1d7c55b81df0d452cae30880cb09662cac58a4b438c3e154c2a6827184e2082253cc1f514f12d061a78561167f14ac2f8841e967b144c4b24b3b85ae02c459cc2d505ae161c09686e90ebd2ca630883f909462ca432d4a4789d219542238445017a0fdc52380c1145d2c9e42b80eb164d2cde06c82ac966b184422a84a91656195a599c6fd0ee52cc6150829f0efd2cbe22a8a2e92bb1844254895c965b0a843064b2b8f9a1dc42104b298f9a1dc420f4afb92022bea593c85701b21daa592c50f12c92c8e0378164964305c409642fd82d605dc27c416985fa05a41954b1f8e1e2c763d485c8963703ac06c847896330714110429b85360fec37b4b1784be095c10f4b158c720bc44b8416982d20b5a589c2570ead0c2e149830a861b0a4c07c830c96231d642858698961f1f944248996961b09dc183832896171d643a28372961301cc0b24a138f2225341ab81df14252c1e1498a00960b0c3c33647a7861e0b6213ec71704f9167e2cf83a50f4d2c0e371812c96030fe420f4aff8b8a19b257ec81911d2265a57dc80911aa265a57cc279034a0cc257bc9270d0224da57ac19701f2045a579c17105ad2bc642980d901d6005a0e5c96f03960b621ecc3d907ba13da56dc33f0676107a441c50b15b51fae44187eb10fa265a4ebc62713ad2bbe15c886705752bb6289834895d70dcc2a24ae98a2614ea573c57500c12b9602781df04492b8e0398036861b0c3415d4ae189aa19ba0cdc0530336046256fc5ad11192b7618b83150d792b6e0ee852c95b3) (q (ReplayFast.packedGroup 6 0x61419081d904e6090c2cb45bf8b7e16ac00a4bcf83ca25b25e6c359099210da076c36101da10ea4afc95f0559206640c867f10112f2e4a0868112551fe618787f894b30eac52c4995875626525e4c6450ccd272e09c86510f86272a509c0cd14252a5e0628a9686330c641714bc786d21ee25e2c4a9084119ae0f382ac84c319bc130866a9787069c0298116978325343e4880695cf14ec29b83cb15cd1eee32787ba977f168429b4bbd8ca204e41734a65880e29925ddc305126d2e263ba8b890e69113631988ad13d6196c2ce849f132d06b622681ac976319343f8479f8a0e1864100855d0a8a1e8c3cf87230fb22d064f28a008cc310e4330865c966f045c38c82be964b080430d8057172e2c92594c3ff12f202dc0c5865d000e0412592c2010c36015c391870d14020afc4fc8223052a077c13c82771419109630987770f321094459852e957307ec55a45cb846e16942e5859695472d2429a47bf95721efa19ec33d15451dbe065876e961f0cf458740b5818a02d211cc00d0471011e02380490aa11efe1ee87be961718445924aa387ba2c2a3b7c6110edd197e308865e88cb00ec232434d86760d324bbc3dd1545201e30889768a0300fc280433f867e201a214c61b08512c6e3098b40953f0f7454f4b0f87ba2ec252ec61114b91a1e308868695fb242457e47ed909a2c3a3f3c7e70fd91f8e15187e294830bc452048458b6e211258ac637165102d614b80b48fef0bcc3fb42398ca208e2456c60f1159278e2ad89e2944b143c512448b85422cda1bac63d09150106020837495bf1a3458a487f8ade21fa44fc5ad113d2b460778b1a91b7038456848858b6a2b7a2e8c6490ba121a644288da81fb241443440d781ae03f25bbc04916ed0df6024837c86f701241bd490b82ca057c03981350eb91256485800b09291196029804f08c92ee639186fa8edf12cc3b74bb78f1e14ba541ca83022d264e0608992976b08dc1754a478c720bec5234bb3940e044a4ffc59907211ede165883e8c3b18744ff449592160054009875c87af1ce41974241922a0ffc490406d8a0e156c296402b80da001c01a802b047a090417380a707ae054c09f418d831a12542734239827a0a94008800707621edc11c82ea9763135c585457b8af614d21bcc04906f12cce599841e975f182c2224bad87da06ac27f4bab826a058a1a6c34d06a625225cec673089d2cfe42a80eb1739197e32f87cd0ee21e4c59f49e38c26278a52ec94d0f922972330c4c90976002a32ec43b08720f2c1b743918cc2177432e404b87ce012c1c843078c2e0c1c2e3866c9753032c2598288973b1da406c88549737191c5194b998d0a24b2144c61105112e4e3478685118d2de6347867d11912dbe2cd859d0ebd2db6347877a968b10e421b80dd068508e613582389673186456e86bd09b219ba592c6570f9a1e4c29884150f692c5634788be9623184458a4abd9066243422a891a951b2ce44f5426f835209ba544c5150b96155a523c29305de28044f7865a94670a7417345b9920a169c2dc8868814705ec05145b3920a16cc2d1886884df015c22c811883b309ac13781d8938f0ecc0098015068e0d143bc84e30c4a113c2228467020926ce2d28a8893570d8451949779432195a456c6350b361962455c21f04a208ba250c4a109ae13e2454c509162122962528b929147095c1298542913f15944df489d8aca2c9244cc5b30ccd1fee0dc87fa90ff172c28a8a9090f3172c28a854e908b0a1c50547fb836202223f8c11511551fbe4a9894d13560aea3edc9c70cd9045608a8b6e8d370ffc22f84388d0f1f244a684a913662cba280c1ff03fa1a6a1c6c18b0209045643f8b9b02290db65a282ac822b045444e8b6d0d0a22b434387ef1132227c280837106da228433e88af0c66186434688a50352115425488a3133e0ddc26c88a90fb62af419782770d7a1a943b387f1071a1c6c39087c90f12195c27f83bb07dd1fc622a85f5052a2d345cf804f12ee2cba3edc2010d0a22b43198619133e135c3438899113e1cd439b873d12a61e6c3e987c90f120e34336865709fe17cc2e183bb0a8a15742cf436d86da2e621c6ca010ff622a21b6c8a30fb6186434288ad0c6621e45b687f10a020db408a889d08e62e7434387ef1132227c1bb83ff1152112410080f5057e1c6c4a9871d0d1a1f2439a87d9114a2af433684d909ae25ec3ba85c10b86171c4cb827505e612b4422865701de166421d838d0bb121e626a87db8a02045444e87db151a22a23edcb990402186c2808115113a2e741b88685115a18cc33787df0fb61c8c37f8a010be615142ae88a706be29e443c4501822a22745ce8b6d0212228c31084690cfa22bc5bc8a4707fe2d7c4ab80b70a0210e25bcc6190d0a22b431986210e361f5c3368a4b0b82135422284470c0e03d42a682bf040222a2523c8a10cfa22bc30c8685115a18cc451862116da045444e8469148e2de42224a47929a228433e88af0c321a14456863316da291c5bcc4d50cde1f743c48b79170706a456c4a479146101c1fb88a10d0a22b43108b6d0212045444e84690d0e111c082817d0d1a229422a8aad148e211256cc455095213e2232cb4d0d7904564518b9b0c4204545b681090d0a22b434387f108ca117c1ff868d114a19f422c81a9115e18cc4ab837115b2) (ReplayFast.packedGroup 6 0x9d44488c3d1266047c2b089330b6a0a74323846b11ea245422889bd147a076c0f9811d183601543bf87851272101c27f86270c1a0f9c5ce85490a96176261ec11f17b130e652d866c956300f401f82b684e309c423bc46108ee2482322cc2b1562180c322836508793026017836e97ef0a9407f8c0c8b97191c60e85a70a2a172a27ac389070a084427a832e913f0a94606417f82fe0c82366c34f129a306c508841f03ba077c1fd869d0d9a03423adc93906d7157c47a427185960dac49541cf8aa615340e782708a0b0a7421482ad0a0a076c297456b944e181444f4429853a15aa0bbc79b12a60c141008a0116822f542148295052e05dc2e380fb0d9e1b4c620869686d70b2c462836b10e511ee0f982ac86d711ec0918121023e1d6c30282a713422cc44488c09113e01cc1b5475b88f60474090811f1342245449088f5185a24cc5fb88910c4e20444708903055a07cc0f2877f080e303405f81370fe218fc55b893f1826169c3ad801297ef224431382ad03e607943bf8407181a02fc3f8813705de24fc60985a717ed30ce0288211169a0ae2617c3570a5d3026039816502ba00dc2498c08914f1da449a8c0d05de229a58bc4d909ae0d3c3c8852f183617ac28484a709de19b43a0832f162e09e435e4c27826a2d6c30180be9683254c3e98b4088f724e423d89a111e911ee08e8121023e11441bf847b0037006c4624b7f984e0ab200dc01b0bfe0ab40ed8c2d060a21cc02ac55f120623844088915126610941a785070a5e1e3c3cc89530f361f4c3868a01085227e414a829713ca171c0288055185d006e1bf837b187221cc1bf837b003610966198914803730f4182855f0212240c4708811122a24cc1a7850700361e3c5bf852e8037080428389530f361f4c5008bd5085230dc14b89e50b8e136407d86cf0da610945a682e90e1a006a620c2e9003709e400d4c3f83f2079c3bf4c39987230f630582a1053e113c339815d0efe01cc4484c3b8522254c5004c39855a07e40f3877f173b101c5ce80be985b289c4484c0d880e3032610c2751122289c2d881f5049e2ca60398b3095ab08041978b750e720a443838ad5055907de32e80350875037e1b181f701bd12e625c8b28831b06341734bff826630b2184cb0d18420cac1848330871f0d7c2ba838e89e713cc1954acd89ae2b323d9c3470f6506be0d78bfe986f0fdc2f68ae1089d30d633683070b862a7a619c613126530c6140824e985f1a5c26c86bc835b0ca41958279035930b60d7815c897b12f42734c2b8b5a199a535c00d026a29ac0444c298b5a15d429b4ae98b762ba2613c1e703f21dea612c77903e62222611c66d0c66248a184c279061130860c981a10d512afe0028778913f227c55f4a158956253450a8c1b018e033c60fc1dd0d312896354830904ee0cba44fc89f0796289260ec5b50ccd306e1a78791129a1bd45084c19833213e2512c89f0b5a018401a8a24982f0354072877e982b04d40ae44cd831e05721b5c165006e13341b545b38c0610142d986669677078c0f7877e95e72bcc59d4c138c8626b2608c3f10bae2f265e480fc981f03740788ac6981b04d405f4c018016005460040e786d2039a605c64d16b530261e584ce980f0da40fb853a980b18644a14ae3912216dc2d280fc80430f0c010817281bf037c57145bd8b7a16a407e4c0385f61fc2600c0130f152ffe0da8088931b068c4c685da938f002c4e3496781be034c3bf428d851a06d44b34bfd897e03f24f8c53b0b7a16a407e84b513e1291630c8a44919318644644bfb8c3224925fcc619107d2fde0b2807501f9038e24d84af0872038c42c4bf5924a185c48f45a7897a133407e41638b4e14ea04ec15f02c605f404e81c0979b0ffc22e8bcc97e7004c0058015002d2fc60ed822097df0fbc27b436586d20d941d98bed802600541a14beb86ca16f429e4be3808a0124225454f8b9a153a594c4c7117128fe1ff8b2908950e361c684448bb7178c2ed8a3e810f0ffc5f14009810e0022121c0870485198604386608b7f021c2df40a3810e028a4e3c087138d1fee04387fa8017021c0054013810e004a3e5c0870f951f5604387d484ff021c13f48e7810e239a00ac0870029274604389d08503021c1404283810e0a0a4e0c08713810c6e043831a8113021c04441b3810e06ca53ec075048a29f4018816497d310dc019843897cf12e426380fc97cb145432785ca97c711744a24be18c86191407e4bdf8b322aaa482c0a10085221644285b1112523fe48a8859099624fa27ec211022d0ee627c83b909f917a62f285e907320e7434b822f039920be075807302c5051613a824e828705140a184f887c7079c0fc8403068d0f8628586c283a7074c1044087920a021c165882e810f24141f0808707c60424314862d11fe1114223840702092f760f4824697b70bec5694bd983ea28f2469c8d30aad2f5e0d586a497ab080415b41eb83d62f4e016824e8ff30a4c3fc432d84f20cb25e8c9f312b627aa4e5c29701ee0af2139c6110c1e2442121c2810b6e092a004c0090466090c2db8272857f099c10540098466090c139800f0012272c2d28014856f0afc2f482b68fc729f426747bb8be6179415c427383ca0932121c00f0012272c03a87e30466003c00489cb054601d403780150636274428c87bb0c9e)))) (q (q (ReplayFast.packedGroup 6 0xcf6439801b023e27241ff8859060a03a421c8be70ad624cc19e89390c4e145460984290fe218fc569873512a61f4c5708a56867b21640d180e9060a08042ae88910b6a2b5413a833d0a6a1fc219ecbe70c8603a45a5829d046e0cf40f982e50496035c5218085064115ae1ff80e901ce2cc4616456986c614f20a1c4530c2212a452587d70fba25343668789028628422a5c3fb01f514d64aa8ad2827f061409f45058c2212a4319830508a6141438d8785175a14d432b87cd0ee21e4c58d453589b2135c1ee859b0b3a2a7c3af81ff0daa0ae415b829701f5141622985610d9913ee31f87f9130219ba278c2a5026a2ed4009401b8596006a0bfc26b02fd006e00d88c4897b080454a427b84021fe200dc01b10e5019e1298257169e0ae202ac099009b020438b827a8037013421289330036047c182891510222384084892100ce114c47a80550e6a254c27884d509b21b0425e893889e31f4c4a98b410cde279449c86310c7e0aec3f880f50319015647a8921084a24cc48a84ab060a068c2a4893f02122b4c2a5832f0fe2224413a8647053a16d427a8c17055a0cf407f818d1272015427844f583ca2712278c5070aba2d043cf87830f1e0dcc27d87450eca0fbc1aa83bb0a55019e490891509560c1440888e100ce1cd439b873d12a625343c4898909aa136427784bd12721b0447a8561183622cc50840679242245425583050346152449f881111c2240c0a08ad30a960cbc3f8889104ee191c60e806709aa136451286bd09e224e4020862709ea23d41bb856f088a297c20284d089eb158450a834f0e361d2c619838889e31d14100855d0a0e12f438d871f142a1bfc575406784ee12ac18281a31312267c3c187850bda18ec31e87d316822534338841f06aa1d5a026c01b060a245425581a30a9224fc28287350fa6254c39d881111c2240c084892109ea114c47a856912722d045008bd509ae136427885ef052e19b418380fb0b861b3c36986d50ebe2d34174806704f2013404d44f59242006c08f8305122a12ac0d18549127e141439e87890e6e253439a895313121354277889103ea289c0608c1709ea1082282cad30fe222443238bd903ea16ec61580e5182e144c57344f586962ba200dc8591242006c43944ef8bfe295a00dc0e1060a047c0848915003624fc31984a90c22037c49981d11496135402a862714ca09c430884a90c662044470890314e62adc3e386c111e909c617787f1112228f4004827083a324fc40980e10fae1f2432d865711220bbc2cc87f108ee00243bf81f300e6093c5ff828081bf07443f88a4712722274448401b922a038408f8109003624cc21280df09aa01543138a6509de23d41bb8baf09e913be40888e112060c142298561069e141438d871f12a61c7436686ab0dfa1cd43ec84ef09da2c5c19782150715141626a830514ae13d61568891067b26f4138c1f30efd015626c84d709aa10944998915102223841828939040215742838055097a1c6c38f87910dfe150c2a285c306e209c4296852f07820cf225ec5070aba08045008bd5052e03d407d84470d9e0dc45a6854512b2040202ac37f00aa0dec138c1db17ad037e2128933060a245440888e11206038408480df127213d447a82710e3a1f6425e427184e21fc43fc89b103f603d42b789e889eb24e43138305102223842298561069e13d438d871d0f221b343ec849b0cde141431f87f089eb0d3c2b084531272189c182881111c214d43ef87d70fba1cfc3c886cd0e2a126c28287f10ff226c427a889101ea0dc460e8603089514162d985048a6b24e418284bd8cde18fc3f882718b96224206fc655060a08042ae850716821e7c39a878f01be0dcc3a187470e5604045a68a010e3e1c7437f87d90a8619bc2e3863f04e20bdc195410183be30ba06fc55d060a114c02a89e303b61664156895f0522126c50086cd0e35006e070811f0036135408080e1112226f451381f509161dfc5d780df06f507460708477053a30fc156401b860a245407084bd127208045a087030e6a14d438e87d903a223d4229801a8a6b08045008bd50ff20a4407a87f1055a303461f41d19026038433786710c6218fc2e08c2b0fe2169c23b829d0b5a15d42888597055a14d40e881f9068512f607081018ad215ac448401b9272038408f88f506f61d6c61085ad065e087c0c781db00360ab44af8101097a2eba360c7d312a61b0252bc2910c16295c15d46c186ee1b0407a88d38c4e0adc15d81fb0bde279433684d50b82234a0c6c6c1136e19cc305818c81bf017406f4bf7812a13fa2b4c3770c4e15a428781cf18512f5e1568baf8bfe2eba23bc0d317ed047e23b811e973b1184490411f8596047a4aac9550ff1047e08f892a8a9709e40d0832e823f047c16588c4823f047c1658872823f0b2c08f45498c22098e179826284e306645eb411f84e2047c48a893f10b212ac182861105e6068c131c96114e5047e490827110b2068c48a84ab060a114423582630bba10944cf84d51122047c44e8a2706f617fc305811d089d098e23588f503462454255881111c2240c18284510a921cd439b873d129a1e443c484a1131213fc5d684d907d2047c2a589330ac2285458d86a90eb2160c2c3827703fe098a2a5c891113a289c61d89388a9311ac47a81a3122a12ac569832f0fe2) (ReplayFast.packedGroup 6 0x8e00d862d0c5620cc00d883d0c22098c40e87e1104e02ac01182ef0ec6208408a882b0012236c5ec88370a0a15840a140ab803620f43088263103a12a4229882b01561d8e41e82ef10420454004829d11b628f40f9878b001a04d4606809d02062964140875b04620c84535808914da02840528c0107960e523adc5550fc51d1631987350e6e1f4c3e4866d0cae17044dd46fb80122812349c01d0d251b9606c80eb0f4118f6029899689e71a943b38611095218cc56684ff0c7a265c1f7859b069e13cc32b463d8c2216742dd8a4c803b1a1400e463b97660cba00ec01d125517763c084da8b9712ac06582ff0352115450f854b8a9600fe39e8789035211541c1803e8b67172c57780590bde2ce21ebc8d11196280c46e429983522a7413c86db07ad072e392849d094e12ac06680c5082610745678aa50eb21a643748299025a072a2d1c84901b203ac19c45639082217c00480d901d61d4200ec6850039152e39c873d0db61e245fb8118870713642d9899f0f0a2534247402795920edc1de876d0eee009c4a98058807f115427f8acd0e6a1cdc39c87d3129a1b6c04a403b807a00ec01f8b3685b706a426c85b301f2267c3c185ef05b5087606280cd0b96089410e820103fa0ac45cf86990f4a1d642b1863b0c26142433686fb0b06105429841ed853a217c436884103e630343a8409588aa2b2c2e5811908422b2419d85a2812307fc10e810b056d01665a68aee803b0c1400e40558d4a1d9c026805707dd00760f6885909561d6c0658811120606a422a80550fbe1f5c3ee873f0d6225343c4832f023210842d984ff01a20074564838307de01643b082770d5d01560f6885909561d6c065881111c2240c0d4845500aa1cdc39c873d129a1b6c3c4842102322b342d984ff012a2b242d14055912207b442c84ab0eb6032c4088903035211541978a7f0fe2191c60e80550f1a1e14358894d0f22046421080910696123c4cf866d09b2095c02680570436152c47a8355126615d453c454b89ae19b440888e1186a24e4589889d0b061624212852d1265123e2ee8a1880ab216453f81a9065e12ac06588111206115456689890b6613fc06884d5124201541da83e9077a2b2426888f50eda1ddc247879b0d621bc4089814701ea02c409789d70dca1b9c49c874505d20c1c1b9825704a617ac2a3405588aa06a425584ff07ce03442d98989159a29fc3f8829d065e22442da881111c2240c3b187db10e601542a5866d0bde18f45b0876c8fb709d440888e1120609dc5118b6b0fb624ca2d1c3830ec507b645981ed0936224417bc1e9183a21145f041ed8eb606a445982f70fbe1f5c39f894d065e09d40f685a285ef1d6c0d488b305ee25543c6873f065e09d42d1c8f5112215fc0f485b50b46122c127807316621dfc15689b302b630424aac1a908aa13fc1f388f50afe168c44845a7853a30344aa45a383d20a1c2da8845048e168c2d38bc892ab2cec15642f791660bdc4aa878485ef1d6c40888b3041a115417b873712ab25340f6c1ed112118f62ee85ed0846107c060834f055a07c449941ed83da07a414385b51266093c508807301822cc415642f78352238427f83e90b96050432a87750b660154336863f0c7618f417b87310ebd234e2b08c1a8b770edc1dd85ba8ec70fbc3b187610e821abc31d8afe9167006c16647db902219b42e085d90aca238461a89388b47168c51a43c3878605ca3adc6850e291c5e05e809c8e2b006c41d46b38d4a2a7c3b38bee804f013c013405988aa108427f8119012a2b241c183ef00b21acc3b346ff90a62abc2a4c4b30a9117162e287588dab013c08c46d38b5608dc123454b8b660f642a546cf8c7a135c33746cd8af214f429b836315d9006e165801b12811b2e1af89f507c610ea0b1c51102c50a162d5823713c2091c14280768c87060427344f38b761f32055ca730f8e1f443e9873f09e6292a011c4a90c2229cc3e787890b661f343b88adb060a18cc3e387d30cda172c3e8873f12a62ac44f980d104ae02ac35e85f5169a28bc011841e8b771e4c3b88861083d152e197854b09fd02ae15c80ab057516ce26c8c1880ab0cbc27f825700a9152e129805481a306ac197809909fd006e163801a8157172c05584230bda152c33686d304be0ba2055c5cb015603ec36786d30d960ba4068825f004630e20f6c1ed0b7616cc2d385111371172e1ef83dd0ce116ce2bb8b7c8b5b07b44d7401b8596006c495459782ba057c03a823f0aaa133a221c95309de110c156844703e607941a244438fa6254c07a844311a515be4ef8a008ad7188434d843b06be0dec5af844b0316251a00dc2cb0036231229acb670cdd11de3e3865a889b18cc1828a470cb617243ed433d8c1e113209fc2e5027e0baa00dc2cb003507464a98b4114aa2f5208fc57913b9039e0d182f30655006e00d892081bf17243ab87b107d61a9200dc873067a006c1ff811f01be17841828813127e183c07489330876039c1af8b3101c61cd444881f517b225b43f88ad310b1038e4a987d305762d9c52540df87fe24fc182863304c6216407181d11496135406f87f105de291c53989390f8e189c4a98a370891037e18280df126603a440888e112060ffc0848477053a09c44b68a7303ee1f1c3e886c10e1a24e40bbc55d02ed098e0d184af04c5)) (q (ReplayFast.packedGroup 6 0x3d404e8651047e08c4267815d07960f240be81070112022c0508143065e1cd439b873912a61f4c3e4870700b22f54336865701221ea42cd85c8828701544a6879101a223c42b08a7481a311a42be839480ab1c6c36c84fd056d00ee46a880912021af428087e900b22d3428580278d7e1c7a012c59b0a59008e01381db00aa19a41918023004a00ec00d893f055a0a7430282cd16621fc42e58859112230740398665050e093a02ac0d1004e008c0128055127e076c4398859112216d414382f702b6093a068c0c1007606a418284550956034413a854b065d034601d83230cd2006c0138023004a01542e58141081624fc0ed87f110e622443238c1d0b6a07ac127824701e60f4c03b82310172020c1908b9a80ab00941918669003600fe10682cc807700ec012c2c9004a008c3428874804b1a140f6845503520c14011802703b62054472890702ae248c01f81150c7e0a4c2dd80250182031406682ad00aa104c20e80d112f61cd43e981cb12de162433640d1852618fc13b82790d7a0e0c5cf81c50ded015630481150b760a4c31f8621035213e426a80550e6a254c3e987f914ae280433681fb0c5e2ad449d4055920e239440a81a903b6034451288930d3207744b18934804b06a422a8157159a0a6401284a7043a25ec10a820f02321c643fc403f804607b4182892311ca205401381db064619a400d829d055a0304012849b09561b9442d402588aa0a640d48055007e04644bd86d70db2254c3e9894d0286009421041ed864619a400d8023012b1a1441e4061805e0182011c6330c22009c0ed8023012a0c14131895d05de1fc40c0c29d00d60ab2055ca0510b1025622a81a9095218cc30881db05920c14131895d133e0bbc1ee84d7022a0a7415680c10ac6015408c86d70db21b6c3e9894d17821e1c3368adb084213fc2c18529076e167a011c6690646006c41d8655064619a400d840b0592207c182802280d7224437d885880ab115414c8215007e25ea01dc3230cd21c52013c6690646102c349803b05920c14013403b860a19a4191840b0d2600ec16480aa807719a4191840b0d2618cc4ae82ef0fe20a7422a84a90352267c26c861104c60b2402a85631082217c156800903e607b43a880f5015200ec3c1878d12a61f4c39f86b105760adc336832f022e285c14a825f012603343f3403b8cd20c8c2058693003a0b2422a84a90c6606a44cf805510da257417787f110be1844131884100120a742b182ad03e61d440f68103003602f404e804501ea289c4388865007613641ee84ff07ce0a043ad82310112022c279806b065e18ac3a2406b84a6095c5d3405588aa06a401d84a90c2201543c28157129a2b6a02ac455095206a427f83e70c66257417787f1053a1844131805506760d0443e884915b600243b687770ee61dc42d187d30e7e1e543e68a270cda25ec32b88d90b8209d42cc852f0ab2176202ac455095206a427f86690646102c00e8693007618cc4ae82ef0fe2267c26b84d907ba13543088263012a09d413c8277047213cc02a83e70c5a18ac314806b11120e7448e406b80761abc3b083ef0d6a01ac1f3829d0646006c2058181073a21540048b3f055a07cc453876901ea02a459b81170a021b741a880cd0d4d0e760fa83e48303210c0c0888c84731844254863307760edc32b8b350f8e03344a987d3028506063578761132e0fbc2c0837f030203ac06c82ab101e144c3a74181853a0ab40fc81e70e9e04d411c8c0d080e21a404e84450b5e0f2c4df837a804f007405588e5102a21d40ab80271245055e0d484550f061e344a987d30e7e1ac44bd85050285009e34986290c5618b400e8875015606a422a801b159a009c08a8293073a126c3ff889302ae022c14c8279038203041978b75030205f439a893b0892101c22141578b76172c42d8893094e0a4c31f8907102a23940d48455070608744bd827504ee104449a888503ea051c0ab824e8b770c344c083128823184c3c8872705d2265c373850905361bdc096841113b60b6210ec4550e6a1ce410e86db0a090e762e5885b052618fc22a81a9159a241c40a88e509fe0b6c04a827904ee224c1c1839d126a07d459e8a79028e122c01987a0873b1e444a687270d5e1d8422a8613152e16cc1f7839d07760edc550850b0a6116ce30988d287071c6c36c85051101051e513860912c9009e22a81a9159a0074483881511ca006c01387750e6a1ce44a987d30db614140a18095093612ac253885b043a0a6444980c10da9050e13c82770b65009e22a81a9159a0074349862b120e2054472801b0286032c2558383053213fc04a889307ce09d413b82e90d5e1af43738761028e0aac1f289351446009c1f743e58b6225942ec824704620f920a3c4ab01960b3c22a8bd9147a24d40f981e50c26288c3d083ef015216ec1de812f0dde051a0a1c2cf120e2054472885b0286126c372c89300121b9436ac009053a28f40f987a1026a027460645c580122f644b280eb01b20d22282c0cd0da908763e9895315de16cc2f78297052a19b434c85c48287115416d809504f209dc5b4409588aa0b6c0d484ff159a0cbc39a87370e721cfc4a987d30f221b6c3838095019a02442d98053175a2f0c1f5821c812b1ce436d8737129a1cd43e981a908aa0a6404a40ab8036207c182801d0d26) (q (ReplayFast.packedGroup 6 0x97e2838bb91401025616588310596097c04a43a38b7e199a12fc2cb0592207c346883504be20dc1d18573028e20821d1c2cb060a0b2440f80ef0556207417984af04c6039c2f087350e6e254c3e48a0107222f7c41c425f906a0c143348bf90646183c1318821103a03bc253825f05de208c14e8a3d03e61e2c19ec15b06771324184c4bb0359097e182860f04c620744108633105a209c3f08257149620cc26a845f07fe188434d84490936132425d80f50cb630043e3895303a226c441c8be51045095e3ef87d70e7e1f245c68b63161a0cf2103c59d0906265a0d0c0f101ba1e2a07dc61906a2007407d8689127d05be14989530e4a1f4c3fc89e70cda097c2c582070b921c043d840fb86a2240c47088111076007427483050c2218cc12b87f105260bbc4d180fb10b20c2419d80e1036e24e432d849b0962224444e815f1266049445682d7065e1c9c39a87d702dd03ee07d82ef052618cc2a481c5032606843e387d112a61c943e9873f0ff2279c33689f304a6252a184c2930402280427d89530839095e1a88903102220ec00e8305061224e412b885901c206dc4488be500120bdc24384c5096e03f2184c3511076268c4818811003a03ec42c80e1036e224417b85a281f718cc1798549038a064c3e387d112a61cfc5008bd506120a5c36880fa84af18cc00e84e905e615240e2819303421f1c3e887d30e7e19b433789f304ae0ba4040877d0f5e17241d184da8bd30bdc0f145db8b3a14aa2c9c59303ae146a0c0c1811121172e0f48a3c8b8b18641a845bb8c3200722dac00b002a2b1a2d1c1e3147905ae0b58abb0bde0aea243c967090d081e149863f040e1fe20b8c7d312a605d40b889e505750a164f0802d050916261fc86f280570ea401543ab88a60eaa27dc61909f512f630d84bc87b30f64359457d8e1e17a2041c561164900ae041802a87bf186436040df87be037a2a5c5e7186d0eae3098c1a850b0eac14244fb861e13ea1a0c341115114ce179898c89fb002448541018c26040225ec55d097913ce1528c2689e30bcc2ed44a7853e2f3a134c3cf1811074e13481d2891317c4213418183d206020b7c16f0cdd121617782f30909121e0b280730efd121644887f100d62f62221c6110962167432b441d8e6a05ba208c59d0b362c4a204c6a316dd0f96428888903ea171459e848b157d0ede075839d83e628f21c1c72301ea2f5210ec19d019608740e243518d1a007219dc7c70fa21f4c39f816f14950cbe149863312a61c943e9830b05ae19b452584870ead0cb6319865913fa1f1c3e689530f261fe41078532840f0b540e382068653158c51e42f7826a08e40af429980ae088a135c55f06e5099603a806f138219440d64239896e13140d6c4f10c9e004a0b7cb0d065605bc0d6421d8dbe044a0f7c19d0a9107b631388d683d722440f1c1f303ca1dfa0e5c1a10659071630882f312e1055e251865a828712241fd812e8047008c0f481e303de1d3a011c85f03e607943a8401d804600744954037879a00da00ec023003a0b24437401d80460074495403b92a61f4c3fc8ab90cd900760118b990046222c3348323003a076c182801b106a202440589010c2218cc37f8141091600ec5788017147a01cc08a82ef028629cc32c849b0b3220bc0b2824d049e0994051403b864619a400d8023106a0c1437f81410c661844445801d03b6235440489010012045417782930286055a00ec0230cd20c8c205801d125a00ec08a82ef003620d418286ff028218cc30888d51012240444581c515e20a4c0a18a730cb212c4251816705de2354404890115822c3457c89970b36249c2b9814682871f1c0a1895303fa1fe20e2c023111619a4191840b003a24b401d811505de006c41a83050dfe0504319861111aa202448081c303ca0a4c0a1815794e6196425884a302ae059e39a89530e4a2bcc4d841578b320bbc46a880912020ca45608b0d15f209d44cb82470b36075c4b1892682870a4c17786330f8e1f444a987250fa61cfc4d8830b061a279c16b8a4b0cda2be4058858b090e2a82048c1e713a900ee33483230816008c14e801b106a0c1400e892d0dfe0504308880b1116002457882ad03e6005c09a8597031e055c048815b093600ec0a1415b826a02745d580bf00ea180c20484f08123008c1918669003620d418286ff08160a740a0800915e20ab40f98017026a02420a1c1430c75055e07a8c0d1235050e08980550fde1b5a01dc40b0046202c3348323003a006c41a8305125a1bfc445814100122bc414e82ad03e6005c09a8597031e00ec048cabd08ae303408188f1013a070404280a1014a0c8453680d107961f5201dc3230cd2006c0118835019a0c14205801d125a1bfc4458009053a050457882ad03e6005c0548bd9124e18cc30888d51012050c01d832f0e6a1cdc39c89530fa61f243838a4b0cda195c04889fb0b3616742e487570f561ea42428699169a142c37c403b9116002400b813501520b3c4968323003620d446a88091016240413a827704f2055c3e486570b3600ec0b38321010a09ac0e0875b02bd00ee40489010d7a00ec387822e82af1c6c02a805901f21af20a1c3230cd2006c0118835019a0c14205801d125a1bfc004829d02822bc415681f3002e04d45ec89270c66184446a8809101624046138b5b05c6) (ReplayFast.packedGroup 6 0x5161bc814502d3187c2b3850f0a9a073c2ea8aaa828b05a40848305028a246a0b4c16911dd05de34680590082006c22f837902ee1fc443681cb0c3e159c2878553039e2d0c29c81d508660ab20e5c2ef05fe246c3ba873512a62c1c48f417788be0de40e5861f0ace143c2a681cf168614dc29c842b054605da0e5c45f12360c142288109028b15cc0a282f30325051640281a90eea1cd439b873d0f921e240a283e482ef1634306865106c90516319866917ea1f4c3368a4b05e612bc468839109fe247c4778583060e25da041c621131500ee30c803a80b30b2434686330082006c02c87f105fe0bbc2e2890f10d606a4195873512a61f4c48686210c320a4c3fc866d140207ec2e089130ae6261202cc3050b8a23b4487886b0ae6020c1798887109e2cf402c40838eea1ce436d826f01822f64443406d97f60d44486405995a22f62020c0590d6e006c084804100da01640418371060a19a4602845f07fe23dc40a88e5120e205c49a85610d1a24b40a287390f0e1f644bd8275112605dc24d869b16e62fa4155826906de16dc127417784f209dc22c81a90ac2015c18282db09f213fc26a83e912ee1f145b5850901ea19b408b8b3700aa160c36b820f0f22254c29685e10575051622c80570db61d341378993071102563e989530c7e14d44d8406d9246016602c806d008224741ff845f11e6203400d81090cd2015c5dd80830c320dec346892708b2081c17782f30fe2223442a8be501de1982036c2c910e10166020801b00da0bbc3f88059012a117c1ff82f30592158c0fb8328812b04241798323059221042b183290046100c09a81f70f7a11bc083809d03121f2a02cc06d05de1fc41798041003605141ff845f053a1a3402c80ef02ed0166084808306e2117c31083ff17c6212c55788530fca2124421884d00ae158422c821304ea016424d869b16e62fa414b82ab0466025202cc0570ac21164109827904ee1864182863305b6267c35e84d50f8a03d408b86d70dba254c37e81cb00b10a5e5f48b4484271864182897b0e6a1ce407186db0e0e045c1588222828b0bcc084814503270a74191888910a200244b680ef067a30920a2c2f308de0a744448851001225b44c78403184901b6020801b00da051422f868d05920ffc307886f03520c1430c832b04c62e2439a884109aa254c07784ef02ef07dc4b6414580da0b24436406d8c1e010400d806d028a232c18286190d1a23c40d482630eea2e0442587350b3a166c47780ef065e117c1ff81f7147a1fc20a2c06d00360834020810900ae051422f83ff0c42020c5f1837b0d1a05dc182861903261164103c1a917122d9c5c341938ada214c44580ef0cc210ec0fb85a510f209a40e9824c82ef15843078633033a0c1430c8b8104c60cac2ce859b1012235448087350e6e1ce43e980e30f921c1c3368295052e2294589875f15ca1a8a0a2c0570d1a05a4468817700ae15840a2417783be07743348bfb11fa2014109891a828b19a45fd88fd100a064c48d406d80360104084853f06f6020c03688ee8107117c3108a3e80db006c02b86330aba183c47e88d1065a2224402885100da020c07784a703b61f442458a3d0cb21de43f8859900e605144ce406d91a223f402b860f0c66201418289f9010605dc38187990fa21f7c0ca81a5168201b4456865b060e081a196c32d03ba077c0ce86170c1e2014182808304022e0419587d10b3a166c39a88a512a61d6415c82970d310cb60ce805702ef0c144fc8951065505a622c891a80830b2430c801b0d1a0d4440088fb119a23b448b891110d6243c02b860f08b2221c1828263109e05dc02081db03be077410982ef02d22282109c3050352183c5c38b89170203dc26b84088083243c02b8917121a221c307830504c6213c0d484590ac2233447d880102120c8c0c982ef11420a740048ad1147a07cc23c800d0152056c09a889f0936165c07a810305b6070450d8b37022e022c13b86dd0082140437e81cb86a60e220c9c3050352183c319825717122e04514866d09ae10420bbc30503520d4447684590ac2183c3198057119a23ec400853f010608041bd87530f461f7c4868b37097a292c183862101ea03dc2e184d70a9625dc12f838b052a0d320b4ca3d00122b42094c511177d03ee25a8bfc812b09a41b783cd049100d601a8342803719a419180fb012a245441d89a3173a186400d8689127e05dc499812910b2130c5ab8973187e25b2094c91501d20c8c334861900361a2449f863309d20c14481881105e6224444e8bd912721fc4100829309f61fe438d89530e4e1cd416b81cb161a05a409485dc82ef19a419180fb012a20ec30c801b122a2e74448817710b206dc26184a712e6121a0bbc0fb012a20ec4d183051122183c3198915173a186407488e105e605dc39a87370f9222b432d865909360f144b9843903c60fdc5a587f10526097c197417785e6183c31980fb012a245441d89a306462e74334861900360c14481881111c20cac0e58b0d032602043d78213093612d425f8a7301fa1f1c3e885810fa61c3433681770b91084e17983050656064c58681cb13e6224430786330c3203a4481881111c225cc21c843f03c60fdc1a58b4b0fe20a4c20e8659065a1f1c10989530f7625ba20ec0810f5e0bcc30786190b3a166c4cb84a50899))))) (q (q (q (ReplayFast.packedGroup 6 0x12c41868a8c80db0a4c177801b0c66007c481881113e60cac56081a5039601343ef82510e520b52023c01b003e0424191803e8087248400fc2c90d0a006c00f88750076010c2348621021219a43468c05060a0d4448b83ff12ae0dc41bb806d1276026c49a401f8d1a00ec021801b021219a400f895700da011c17782f30fe2051442083290ac6217c5e6802306121a6a0a2c03b00360424334895706ee0dc41ff84690c4205140778bcd01da081c34d843b03b612ec1a5830502ce058c4468009035a1da20b1c60f02c5059e4478009035a1daa0b1c55d0a0e07445db414590aa215c182809b8f3e2a9c26a87a307061122036c37707fe11a41af856b01e20374155899b0689011e01d80430036042433484690d1a007c4ab837707fe1884036804710de21c442083050c1e098a036c6690076010c234868d0036042400f895706ee29141ff862101de1a6c24d806d00b306a4182832b17121cd439b84d512a61f2422489df129d011e00d8aaf00b2215c182804680b319a402c8927177624c40a280e680b3006c557860f060a0cac131873503a224a200fc3230cd200ec02184690d1a188400d8109003e0bbc17987f1053a01642b88377013602743038603080e154c0c6810503a60624172409d86ee26dc22280b7017a062c4a3809c813717144274059803e0bbc3f8829d05e619a400d803b008611a434683230c420424522835110d6221c4278913060a00245688a27147a244413981db03e615742838479001a101c09a889f03a2165c081878f0382028429783f50696034200fc01b0076010c234868d0c66171443588fb1002233448781a9060a18641958b890e6a1cdc39c873b09aa13644a987d30f921b6c1ef866d1226171c2e18bd5140203dc2f0829513be11945c884ad09d613b408c8699153e007c13c809a808f07444c840438076006c084805908e61a340b185710086011c0c98922808f248c023886c808727d402182ab02dd011e3348bfb003604241918305123606a448e8b890eea23f446888051112183c26b873704ae098c0b387c9184621443f88a730b8203bc253829d040e126c02381f30305058e01d805908e61a3400d810906fa248c0c9816303e1064e00d810905de0bcc0c987f083e3248c436891d0cd22fec182860f00760dfc00d88fd11a2201448d891f04ae06a45c4877518462e0439a85c30b3a1e6c5878aa682df012436541698c0e145c14b41638af2010e1af838f07260fd42eb804310062a8a0a2c1d10e6901b6319886f124e24a4307830503a211da01dc21300da23d4409881111c200ec00d832d125606a422c814502de0ffc182861902d224cc12981f102c61fc431f829305da29fc39a873d12a61c943e980950f121fe416a82d70cde19b412c812509aa162c4bb873309fe16e424d895f086627620b1c647053a30ac1568be7086a058a0b4c06d028a05bc205820d065a24ac01d88f512062044470865500360a143f8889103d205a442c88ff12da181460e41698c320c1422c81a905da29fc39a87390e7a1d343c484a102d10a160b78145065a00ec109806d0caa006c08483230c8e0c1c0a0889103d2307451e828517cd0c1e205885911fe03bc38b85a684a7102c32a825282df01b419685bb122905a631f87d30cda19bc4a9845902de1fe44d8855b060e15042e1820301ee05a2196c6890075094e42c88ff01de1912109c06d1241051600d806d0289060e0ad87b282d325dc1a6838480db1a1401d40598cd201b201dc03b112205a41098619060a24fc02c84850c660bfc48a824104a61cd44a987d3149619b426a85c1065a178415d82b901ea07ec0c1837b089e17ec2bb8964865b00ec182893f0c66186402c8485042605a444882ff122a090412987350fa619b452587370f92147448188e113d629cc2c183c50906167a17fc93f003607bc42c8577167a25945028609144d0b6e05e849884a7006c3ba832b1256067412942718b5e14f2129c85908b6263a109c03b1241083e077896d16122cc2103c29d12d9075607880dd0efd072e183804c832b128c1fc828880b300ec49f890311c2006c499860f00b224ac0d48169060a1864131801d1122216448a81e901de060424587f104e2059c26b8b8880b300ec4998813003613a402c87f105fe05a40ca89150c322484120845b012a072a0cac20d007624fc17782ff0c1e18cc47a89031022238400d8457069e2cac58a861902ce06540d281d517a227cc2ce859b0e6a265c3e9830702dd075630c82ef05fe18cc0ea816f0f8e110c456804d0d3e094c3be84db09f5059e14982ef05fe183c3198b81065616740b341d58c66141c2ad804d060e261c45141cb931e1cd453f885880b300ec0b4801b127e24cc307829d112207a40bb891500b2060415682f301e203745c0877f0b320a1c27a4177860a006c49f81ef030105a601d801b028b0424533404191222164035804080b322440c7819d10b201ac2f4896c80832ef407e8a3d098a01d45d581e2807700ec3468041003604243348059180a0d4448b895706f622744494059924600ee164868d00b218cc020801b021219a40bb81450fe20bfc17781690c42255c1bd85670a1e2274445877500761cd20b4c37910da05a40e54145821219a40a283ff0c42255c1bd85670a1e0a74306864f0ca20d9421d82ab0a71) (ReplayFast.packedGroup 6 0x1a344a0410f8f261dc400d845505d21df426e86e70c22043c15a82b3055e03dc5cb812b042e06940ca84b10b3a0d544308426834b18dc2518588832b1e4c3088997034a166c28486f9081a14c20c6caf900a609e439c86db0e0e06340884079804a006c03c8acb0db21a1c0e54079804a006c17c8177030601e4167861105d2020435786a50efa1c443b08747040607c40e687c70fa21f343cd873f0d621dc43c98331022604642828a0f15860ad415982af043628341b981670386051459f82050bd617c42868195077e265a102c1c30a8a227459341cd804a006c17c8177030601e4174877d0d5e1d8410181f100d61a943a3861102ae081419887350e6e1ce43cd894d0db62b0c08981190a0a283c0b382b505660abc506837304a2070c4568635039a143459f865903b608642cc8aab0a8a2c9a102c15700d61a943a382f902ee060c3088275040a044c36b86d90f362534561816704a222b431a86590b3213d459f81f515562c9c100861b0425081613a815700d61a943a382f902ee060c1678611056a0acc1578167040a1b5c36c879b129a2b0c1098251932e12c45494213915a18d432c85990b0a160c27a8b3f03ea2aac593854704d6150a102c1570d4a1d1c04087110c2204642828a0f042a074c1b98a0d039a08bc4cb84b10cb617ac24786ad0d8d07360e188ad0c6a143459f865903ea16642c185871556073459387a30a8d080e03c801b09521a1c36c8785141e2e0c27f84df07360fba0f8c07901021c441678611003604343e387d10f9a1cfc35887710f26044c08c850515860acc1578a0d02de0cc40a2c21504360f84441859b045d04360ab810d096207bc1c8407995ae281c57c40258606009201cc15713be1b0c4a4402580360be406081770306033406282cf00f2009422a8417081e106401c87d10f9a1f3c3c9816f03a614040e580810d7a2e7c0a2871103e208140ee857c828b03040bb8183019a0314280816f059e0ba404086bd173e1df4373871103e2081428584dd0256178c37986bd0c222e7c4cb81dd0b3614c201cc29d0c22055c32d83910c6218d40f782e50fd62bf457d82370cfe0102012c07900360be40bb8183019a031416780390f8e1f443e687cf0e7e1ac43b887930f120cc456582e901021af43be86e70e2204ac0128399073612c42808b4d173e051410284df077105163588acb056a05142be40258d622b2c357876105d21df435e87890e1a0334062861104062b6c2808b4d173e009427f8ad907de015c08b82b509be18dc1fc8b150f6a0e0458c40258d622b2c35e8b9f019a2d34062850101021c44174877d0182184410285e30bca179c15a816f09ba045c0ee86f3043600944cb420581820b3c0b7850b03ba073411786350b362c2a101cacb0d7a033406280c10c2212a4251841b082605bc1a081a503e225bc15a8117042a086c0b141f1969a074e470867d11d1069631a8afd0d022bea01cc01b018200e4258839107820eec52e878509fe07ba01cc15700f20be414e8611034a196c1c886310c6a166417382e50fda1fac09981350466016401c8339132d0696254801b034a072e40c8810834b12a40ab80c1003604360b788ad132e2bf433e88e080f3033406280c1053a184417c801b021201e40bb818315f21cd439b89530f92055c0d2845508ae043420b865b13be0e442f186310c6a0b9c17281ef057a02f40e981fd0402072c4a441ef8b3a05ba0e5c3d711c1069600d82f9018205dc0c18af90e721c1c13c8053053a063451d41938f92055c4a686110cb60e4452e8adb0c6a0f0434f418d85660db20c1c84110ee302c011832882ef0b240c0416f853a059c5138af682cf2254340888a82af184431b815682c70d042974145842a045a076ca630bb1007600e83410a5e2e94295409b8c9e2ed2043c29d001a03645d5826505ed018606c84f280b3001403981f3186100ee1e78060803f0d6c138401d89462c0200dc01f00860074205865500360424191803b17ce23fc44885ab00b20bb43f88237059a0a1c5ee4059803e006c1828043003a00ec260892b06462f9c44881090eea1cd439285ab059a0a1c0f482470da608a43f8829313cd011e15c82bb040a080c506403b803e010c00e803b124211744488c1d0c061d545f0401d803e245430c801d0d12010e00f803b003624fc021840b008e24ac04d848506be0c1430c87751712248412087350e6e135422e808712a61f241ef849b127201641c889df0bf61664500857b10e5026e00f8933003e24fc307801b008e24ac021840b00760424191809b060a098c4488859048203b4598896d01f707a4166409b803e010c01d845d1241011e021801f007611b4023835f013622440fa89f0813711b4303851101f62512023c01f127e24cc307803b008611b4205863300362244182804710e607a45188859033a0bcc5c0832b0b321cd41f9857f050e1f4c2ec85c10cda19c430a86171242135449c824114d1010e00f891500860c1400d81090646224417f82cc80db024461f85690efd010e00f89150b76007c48a803b07e624cc49f801b0086118c18281ef10b2011c439889102ee07a43f8884500da24e4313837710fe138407e406d85260bbc00f887311220a1c01d857f003607bc30c86110c66240c470850700da1cd439b874512a61c943e4829b0946)) (q (ReplayFast.packedGroup 6 0x2b601880dd0ef6079443d40a38c9e04fa02ac0db00a9028606e8a3c81270bec583407b8c9226b2001c67d00050156152833c807b02f4082817d02b9000e33c893f002e2454439803d0cd201ec00186050c9a1fc40f4896d00aa2164499860f006e2f2a03dc017122a063c0ce81a910b224ac26181e9041d000e439803d00f624fc00b8915021207a4051832b0e6a1cdc4a987250dda1f24049892b050e000c490862507fe0282001c017122a238440880c1147a1fc431c829305ae0b540568229017e216425784f101920e4415c8587038e096400140a183d202843f8863905260b5411480bf10b212bc0a6839100c6166412440bf92da2ca412240a183d2204c0c08087024a1fda049c66909d22f2a043c29d147a183417581d7181d01ee00b891510e600f40f482f905f61fc451e8a8503a90156300864b0c9216f41b2853a806f0bec520895b01cd00960898a551709005e00d807b1282006c03d8037002e22bc1778092802f01ec00d894100f6006c00b885d006e0bcc0494017803601ec4a0868500f6006c4a08141053a206c00b840b06460424164889510ee0024011875d01b2122c09a808702b62f640ed809b125e165c24d89370352056408786030ca202fc24a817d07960f240e08107014203d422a88951282206c12182dd01a2009447c85b300a9043e09a8b5b02fe0baa07dc23b00de022203dc67900f502d65c5852c81470bbc3f882f30302299a03dc109006e01ec33e8a6680f70b2449f82f305de06043f84037803600dc4a0801b006e1a34497807b01271a144a1404f8e920e2201bc67d009e032c0ce801706561cdc33c8681006d0236100861b0bea17c45008b550a8d013e33c804e810f04d411c808680f7115400b807a80ff28045aa8aa680fb2a0c1c4404f8cfa013a03dc1a906561cf43c48ac500f901e64b08658809f24fc00b804f0c72257400d8bca809f2ec43f8804f00f6115442c8079125501f600b801b00f901e618e807880f70c7449f8903002e006c03d892b00fb06a4254895d065617bc2f186370e6a1cdc39e895303261e2415d877d170603e426f407b90b201e640981b310b20a74448806b0bd20ab2027c859053a2d6c4488a8500461dfa01bc93f0d0e24aa00bc017003600dc4a18685006e006c4a0404d81f60ab2020c3b3002616d201cc4ab029100de33e8017004319e449f40198b7a224200bcc0305f2005c1ee8903003224040d48021109a0bcc065804e8043240c00d861d121219343fe83a1073e0e5c03f807d00f60a745ad87eb150a008c5634019803619fc4844017853a0be400d832302120064192832705e6005c2748455004219343278651112a217424a800900ea008c3ae80d9026a122c0308a2702b605740ed893707920f2c0be81c10142009607a864d021201e44a0810716e2034447c402381d611ea010c01905e60be400d8021112a21745428b5b076e1d72010c01900420bcc4fb885880430be40108b5b004628f433e81e2804719f437d40218cfa224200bc01905e60a7417c801b002e193432786510046206c497889510ba12540d9800904620b8c0a78135055a07cc1d3401780320bcc14e82f900360b9400b881b125e225442e8a85046e08c45de8b5b0eba12540d98024802f0064179801710a619fc42c4017853a0be41738021021202f414e82e702a2053c0998b5b177a0b941918039150a08dc11880411016005c5f981c1014607cc050803712d501060d9800500921de42718503088d00e644588890c4a138c33b826d0b22003c0d9402185f20064179801b0041006600d82f90032063c0ce81a90042008e326864f0ca224bc44a885d092a0024262807509fa058405c80eb0eb9008614e82e5004224bc44a885d150a08dc5de8b5b092a00943ae4021853a0b941738167150a08dc010802310a2246c5de8b5b0266271c3bc8025898a01d45294023950a0a74312867f10a6202c5788b5b08f62b1a010c29d008224aa00cc2f9004a008439b801904aa0cc2010c0cb0041006601280cb05f2008439b80190661008625986ed0f9205240e281250c6228ca00cc30300360b3c012801908aa072c25980cb0c22008c13c81d305d21b9c01c87d10f9a1bc43b88149029a050c0108426807312cc3088157038a0e4408685ed0c6a167c1e083c71352109a011c0250966032c17c801b00461f443788149024a28cc3268a208047009401e82750966050417c840b021207141c880390c621664011403d91220b2442f4023946602e4079802317a500e601281c50c6a17b42f586310606006422a801b09660e4417c81cb01960a7430881d3009a024c0468a33029a07bc172816f024a1bac3778229016a1b6c3b88111084e0acc29483570071006625980cb00320cc439b894d0f92123c0e24019821e00f425980cb02561f443e686b10de21dc408c814d0842024c00c83c28257043c01e84b3019607141c8848f0eee1ac43788119029a024c00c83c702e5043e10e85ed0edd01e60bb8182804b0c041818024809f1a1c3c28ad8804b01e4012804f00d504360ab88ad132e12c42ce8390809f006c22a867d0d1a24ba012c01b05f201e422a81cb053a00940bb8183031a020438886bd059e18440e9816f021a1f1c3e887cd0f9e1cfc35887930662043c088804f042211940a28697016a0494519864d125e) (q (ReplayFast.packedGroup 6 0x2d0c06f41a79556037a0d2c5d101bd06764db80de832b0ddc06f41938b9e037a0c8c51701bd063631180de8307189c06f41818ae2037a0bfc53f041505f62ab80de82f7154406f41778aa6037a0bac5cd01bd05ce29f851a82df145406f41678a1e037a0adc53f0ba5056629f837a829f159406f414d801e00340028479002e1fd41628812828f0b2c409411f8d32047a0a2c0571515050e0d384fe823f1cb417a411183b62aa2087c4a91369040e3fd81110462054412540ff87fe118421c40f381ca0ab206fc0df1186006c49e867d127103b615089a681bf0b1449c40db8c6e127c32b40b98c7e2662056c5c90f62135c26c80df0eae12b427f81a70d49029607c819102250276255870881330b5c4ba8658811b2c7c11640878aea051a03ec1a700a613fc04c822480ab188c03d404f80022312023c40701fe112a01ec36106b22fb2019c3b3002a002c0098343068e10da014c63f1609009e25986570f9e032c3568420804b157c14c400782720572000cb930d1a2b7c5bc867d0596209443d804f117622f40128007004e03ac0148033108e00041788897053a0b24431862b0c5a29e402a88c10c061014511813f116a1eb41f88394804f07cc1658825117a188422a84a9119218cc51e82ad112e18b4305830f004e211c1788000804f001c039803d0892135433984cd133d00965c98adf0d1a21ec0278b79010e26f43bd862d0c6619f416588bb116222dc3f98825117a009442382c910c6188422a84a911921a143fa80a90542122c2038a2703b618ac4608047019a01f404e8897026a056c44f80270b2e040c046810f03820a0438e8651014a1f6453780ec813b209422a88c9116e22c404e84d5133e13ec0cb81a70a010276149882508aa112422280f506e226c403f871b118616cc04e88b4804f076c054813502b6227c2cb80f50206063c08782810382267c32887e30116136426b81ad0452140435486bd076a0adc34c8b4d0682009a03ec2a1144e23042038863117620943fa82f9061e225c09a815b113e2ef42cb84cf01ea063c482864307960f24222839506e222d402b834f0ac201f2023c8b1116e1fcc41288bd080e02a44238455095218444648633008e1db43bb877112a61f4c35887cd153a196c221808f011a2a7c5258317132e0ba41ba86e705a5023618a81ff06160adc44b80f5113d011e45888b70fe6209445e8455095218444648633165e2acc50884210bea22d41aa8357013a230c0568a0916b22a740cb808d0b8e0c5425e8b55008d0236362808c815b157410087210f9e1c2c500808f04420c5c18a863c804b209416488630c42115425486110fe622dc4588001033e032c1788897147a2f640ed81e5118218b43bd80a9080e2d643e7870b0cae110c0478025165e2acc21085f50be20e943ac83570a4e1c4434c81fd11561b1a012c19f0eee1dc435887870049021e45887f317262b7c5bc867d0596209402788bb117a11542548611119221ec31980c10c5a01541fb8407145e03cc3bd876d0eee1dc400481e50592047c4a987d30d621f3444b886311822a74221808f061e0c2c54f8a4a80ab030445888b70fe62e4c56f8b790596209402788bb117a1884254887b0c661fd405b837100aa0b241bb886311860aa4155808705f20c3c18b8315112e023446085b114561b34051c0b905cd023622a84a90c222a9c3d1879d0d6225343e48a9d1566110c0478996810f115425486110c6607443b687c7165e2acc21086570bea02341e0858300fe167a02ac3710596209422a88b506f6227446082c914220d3c431877300ae1584475404f8d1a19f41658825119221ec5bc8adf17261fd402a889705260c3c45e845f12ae0ffc164837110c6013c04380ad01de0374423877b023e2304307807f1482230c3e383770129021e1b883ff08be036c32e88c106ee01fc461404f87fe117c18787f501e2036c21d88c106960d8445a809508b2015c2b0804e80ab19f4342829d00aa050c078847a80ab19f41658055053a004411981e50c5218b4043813f0146180c45c85b7049a0f3c1e98436810f07943fa84010ca2021c33980bd089222f20a1c2cb00aa0a743fa877b01ba100c3168b45087626541e588b9027a155453689a5046206241904055853a129c01180550ef5047e289896281c71cac17a40db81c618a431588c7028610e433284b90cc6024428880db0a6d038e3148b790fea19a42b980e3023e10ec5a483e30a71047e346836906ca100421c8491023e143c4bf82a1053e2db208fc56b1179038e2b982c910c619a4464868d117e0b2c41287f50a2204a42d082a703ce047c5518b7f01b622d41a584030c9e163c02b8459112e0a4c18788bd12ae15ac071837110f21d241c3820907ce099c2ec414387fe22f2047c6350b36195a000c19f08aa12cc0658611116e22c40a1878509fe25a40a287770ee21bc43e68039029a2c440ab865b02ea023c1de86350ebe1ae4374812f000201a20a2c0cb08aa12cc210861102862ab4462819f08aa1e144b484d50db2032c0a280f50225051645e862107ee1124227846916ee22d41a788c1113a21ea0a1c611129a1f24549412b8c4e0ffc306829f052d04463fd82310631016602c8073105e05ec0b241058036246400b883e81b707e43bd84031659034618882d504ba19b205fc6230a9d) (ReplayFast.packedGroup 6 0xcac499868b127e18cc30782530536158447a861911c2156410081fd03fe07ec3f88293061e0234011849b02c2147c2cd859d01f61d5c14280290dd21c4c3ef87d7045a1c8c39486f705b226c40598b2081f70a4c30c84d701721f7c3eb87230dee26c41fb83f901ea248410d8914811b0c3c30c8a4105e21f1c39287d30119008e00d88c5040207ec4908859051608ec0ca81c10c1206440bd80230156064c2ea8115041603ec098815e82c318cc32b87c70fa619b449085c1032a05ea05dc651037a099409c8161017601bc104432b840207e60b3855902e5069e161883a817f07ec0d38201017d07d60fa829a834f08042ac81fb034e158433e88f502ea07ce0bd8195124107be17782f3055a1fc442c829b01a6078a0d3c67d126506260da821282e7259414d41158322080a02ac1f30535004653c829a8007000c008867d0036250c42e80550fe201ee51e81ad014210c40f7823303da09c41e883d30499015600d8a2d10ee126c01b860f126e00f617782fb17b60b7c39b81a70f9227fa008c2c50001000e162849b03d207cc0f281f505960aac15386290c5a041c25d81b50876081419d81150002006c00182ef14f5000e00d843b0cba00f403d81a905260bec195873512a60044500800310ed00460b780550022249203dc83d103e20dc41f860f148e01ea083c1f9080610ec32e83cb04e20ec424884930c1a03b40b98307020e0624536811500022144491891d0c1e00da0fcc1bb03f209c2135c1bb03f209aa141c293061e279a04bc261012e0a0a194c4a90c22195a193c619062e0abc1648b94864b015c2b08457069e2ccc1c5874b129a1e4450982b886230a2c14d42df8e6a1cdc4a987c90add0af65e182010c360af45ea8295062a0c5c15782df1741036e254894d0f221f2454b80db06210c8626b889a835706640d58282863f127420f423788b220ea0cbc0bd089d03460cb831701a1071e2578708833b0ffc3418237032a03e40c18a611471061e1b080f1087503e60c1819c81a303e40b884d902f10236149802901a2279c2c581c7011905260c381488637023c32b859d05090ae62f883fb0bb6007208fc295023d06761ff845d032a06744bc818b042d0a6e448867d0d1e225400d887a84b702cc1fe41f1858221ca0f7c1f103f206ec1388032825f1b8c09741b5880607ba069c64d01a62d6c0a9831d063e06d453540bb82be00b40b040a38176028a04bc4f9012e13da0e4c3150cd904063e4808f0f220c442ce829b04f20ba43888319039207f4117825b0571033e06783570912040218cc69905c2077414a81fd0d750c4604788830cae17ac295810106aa0ba2104c20904310c3626484bb09290c260ef8a98801b182c150800c860f060c0ca8a608607128417b43018f56172217fc1b91645052624b8216824f049c0618148808b060c1ff8044846b03a44de40df846a16ac12340ad82d2037a021c04301590bde0218694803b010c00e42e980862522086c0430219058e021816285c3010c1a042df8086119216ec04306990b5e0218aa485a7010c59c42c98086140215fc043067d0aee0218b8e856b010c55b42b380862bba157c04315b90aa602189968537010c1d2429980861a7a14bc0430e810a16021875e8507010c35e408180860202140c0430d5d09fe021886684f3010c3ac42758086220212fc0431419096600d804e84af17cc15885448303189412b82590889010e481825f030222dc021867d121101160ca804484bf1a144814181858a240a00ec60f0039025630c809480230604008416d8c36097a04cc6390131034631f80d082d705b40b541458abe05120b8c61902e1011e23580468053186401440b98c3202e2047c60f011d09ce274847e84e313a4269426d89d21342135c4e9099d099e274847c842f13a427341bf837e085a132c4b7042d098e25a821684b3119c10b425789c6085a12ac681042d06de0db821684a71a4410b42518d1a085a124c471042d090e33d8216837b06f410b423b830606540bb423987d212b427f41ad81e20e72008c621032a06b4008800c846f060c0ca80b6842f085c495417d8b8205f20a7c513040502fe0a78167017d085e16288bf0036085a10ec829032225fc09f40f383e603ca023c195008d086e22e819c8433022417342178cfa24ba07fc0e901fd04fe0088233001204fa081c3ff03061832002c0050205037e00280de807b001401e41af800a06ba01ac005006903ee00280fa812b001404a4169800a05a2109c005052d08460028c0e841f00145a2420b800a1fea104c0050f8508160028342840700141a441f9800a0eb20f8c005075d07be002834683db00142aa41bb800a0e9a0a9c00513a1053600289c2828f00141404133800a0a0a044c0050635020e0028088805700141e483d100e604cc0a9827f14fa093c0dd823105c20b7c01580888093136455d84f8808b1174222400f800a0d141a38109002e11e43bf801b0c3a1de422f800d871a112a002c00f001a00140a3877910260124022845f0105051e0068005001e05340a3878a825714fc2c940df8256037a02ac05501bd01ee03d80de817f02fc06f416982d2037a0f3c1ed01bd073e0e780de83af14fc15f41d397ca037a0e8c9d701bd073654480de8397227406f41c59522037a0e0c87f01bd06ce43c80de835b)))) (q (q (ReplayFast.packedGroup 6 0xa7404380a30caa074c0028651017604e402d8218800b0c4457180fd000a00aa02dc14100d600240dc82df048e053402d826a810f00044908039000224cc2ae821d118a089c0ca825303ca000410e88c5007224cc2ac819d044e10940518633122a05dc06588e106fe1154043819f004e166c2ce804b8a4e2f143bb87710d621e1c0cd8303038d009e0cf84550196009c5e0834b0db21e1408c804b038d01b6000821d118a067448a8039126601b404384550fe2157421281e500061fe438d87210e3a25343e487890fb2010c21085270d16201c49f40878952028a021c7c9129a1c9c18782930c32115431f881111c2032c06680c5010e1bdc20980a314960c4c014808f025a097402140a38d1624fa043c5f10a16142429086a305ae107a036c00104c100e6000803903f101865988c3f00c100e601c81ca80c32a1c3bf4039800203ec0f2821d009e15640ce825300da024419a82c310761a2c49f89151022238401c80ab05e205cc04387f10c02028a01cc455015212a431986110cb61f1c3e889530d6209ec3f8803902ee018407a82bc807318cc25486110cb61f3c3c487c70fa2034437886b112a611540cf80cb175212845a8819b00720afc09782ae815702ac043419d800206742ae89330ab20944132c35f00210676000819d04c3087412988c4833b067410e8001058623120cec21d00022314128892108ba0672119c23305f90946113800103f30dac0fc4227800223d42b0893280470fd4011421d803607920dbc4bb02ed05862fe86070c7e058204ac30f0129041e0db81068437000412982111795084e00b88c48423006c46240ef81de05da096c63305260c3c3d386cf025a1ba418d4207800221ca0fbc2610601064e3c8894d0952064c20f81df05710796000894082ef000442c40138802004a06fc0df044e05da0d0c60305b1037607480dd01e2003c0d041ab87fe086a0c3c731050905a6304853a829b0a9409a809b02ba01bc03a8089029a03f2083c00912ce293c14640e381c60aba082c07502c903e649f8611006d031e07882fd0c1209f2057c2a101ba09f2046c30f0c7e05b203dc63900f2026458181aa802b02bc364400b802a002a019c3fb018e108a000c67d00660b2c1628105000100f63dc830d087900ce1628001003619f4019845f124900ce33e801b067628b443b82cb04a21a144a1861d064601ec01980f903ca099442e84af020e1fc401b803d0c1e0232083c651043a095c17c80be81f3094400d861d0cfa1a144a182cb067601ec0198323042612ec248860d04222d24156827d03ee0d84083407b803628b443b883f06460a7c150829d0eba1fc4078818705de05a421d88f9124a1dd41a5836908b2015c0068739011a0dc43a689d2806719f400d868504a203e43f881ad04de081c050807b0eba04fc327803284df06b419d867d00360b2c41f82510d0a187419181f503ca003c10980dd051e041a07cc01b0cfa1a144a182ef067628b443b82cb107e09441918169124a1dd439a873912a61b6c04980f911f209bc06082ad04fa07da19dc67d00360ffc49242d9880210b416c433981e201544d540138c0606b409f81b48017004c005832a865f068c25788cf01cd0cb6307852e8657003c3c54317855601540f281b503ed0c3612281b500aa0ab214dc94f11cd00ce3018437042600cc32983cd079e08c4116403180620a6a015c02b053502ee05d829a80f701ec14d42ff8b960a6a069c0d30535037e06f829a85fb301c14d42df85fe0a6a11ac235053503ce079829a835b06b414d421d843a0a6a09fc13f05350016002829a83a7074c14d41cb83960a6a02cc05905350b661d1829a82ef05dc14d404d809a0a6a147c33b0535026e04d829a851b121c14d428b97d60a6a143c28d05350026004829a84fb289c14d4265894e0a6a12bca850535093e3ea829a849b1f0414d424b94a20a6a0a6c14d0535051e0a3829a848f29c414d4245937a0a6a11fc3d5053501be037829a847b08fc14d423b847a0a6a119c5a9053501ce039829a846308cc14d422d849a0a6a105c24b053501d603a829a80e301c414d4209848e0a6a0f9c24f053507a62db829a83c3078414d41e583ca0a6a0f1c287053506f60f4829a836728045ea80f511c6095a080c1570201064e254894d0f221bd45e2417d864e0ada0bdc0c5149105e627a829a82ef1464540417184620a6a0b5c245053505a617d89cc8103020413e4087810e0a6a0b3c29f0cd504ae14e842902560baa0b0c9530fa61fe433681fb02f90526149896e82631f244a6835514b6110a07dc5b1053502fe17984af05be039a059c5f90bfe17ec4148103124100c62bb85ac805b1f4c4a984d9062e0bf40b8816b02f1008e14785d8800700b401881090402008c41480bf0ab207ec000801b020a06cc059856111f21a14239825101f605dc0b4830d00060a6a07dc01b032a2492059c08d02ce05ca046c93700362302018c023017e00b4000801b0f6d00b61628023817e250419589330036231412981fb040215642b088f50536008c1458031005a250400d88c5066a0b0c490823b080e180451980bd02920742016c1e3005a28f2018c1fb0baa07ca016c1e309ea093c016877e805701d401580d9182900ae1458a0b00ea00243bf803500622d74015815c804702fc4a0801b118a) (q (ReplayFast.packedGroup 6 0x4c4000803f00f104c6000893280f3000410d893f10e606a417d82ef0c72183c03c859903c607ca097c12f05fd02b622e80ad060e03a2097c25701b904b6134805c8257005c00c4125800224fa091c001042600e2005c00b117103a60d580e90089048626a80f503a103a60c580e8813703cc04d411d828209c203bc14100ed046e0af8176823306c40bb407380e605da075c0eb02ed043e0dc8176821b132c0bb40d981b205da03ac07502ed041e2648176820b04e40bb410182aa05da07fc15102ed03e609b817681e704d40bb40e98cd2085a073c66902b5039627281e481c319d40f240df8d06079206dc18d03c9035e31281e481a719340f240cf88ba260a05fc61101b5025e02480968163186c0d9402d8c3200b2055c0010599029e3098324811b0a4c046409f8c8e04aa026c0010099019e18a8066813b183c18d409983c2037a043c2f3065d01ee258813080e30fe418f406f8c3625f2006c5ff001901b622a809c80d70a8c09f4069800201aa030c5110465017e0008ae2803f15d400f403181f600c202dc00103d50016000800480b3097446f4051800223d201cc001107500be00088e08057131c44c401980022452009c1db042a2e8c156400984aa0792003cb650cb100160038005122a03a411a801303ea09f4004801902d1004e009821a8043182c18640139266001448a8235000e03a4161821103ca23144d180130fe2039449f860f006e05dc5718021007a01640da820f08ea0484082836e804318e417782fb0526126c2648a470cb603f40d28a770f8d004e161821103ca0084161821103ca001448a8b4b03d6035c0038655028e004c07f89208027034c14e801301d209c41e583c907a6093421d81710242048c05380f2800f001448a80e9058608440f288c50762001c0158be70976124c49f8177005e24cc3078039006e07ac02a82a70fe2035c0768a6d03da051c08d811d02a608f402f831680570b0c462821103ca001448a80e90752001c200843d087211d40908679127e08d4004893304d20dbc0b28055007205da004c0af06d21dfa003c4010492098c21c400581ca0b0c1088bcb000a2b8c004802b0fe20a7449f82c30422079446289a300a217544f682f9063a054c05f817700d601bc0d7800680a30b0c108804783ca18944904009858608445e582c30422079401587f1053a24fc002802f126623144d18047010e0bcc0bb806b00121dfc039818d02ea2b8c4f68139063a06bc0ae4047918a24fc04f8599042207941c887d10f9a1cfc3b88793008e23d42298b1a808f06340ba8ae313da0be40a980e7050e05da015c93f000a1664205802f084a24cc161821103ca23144d1881105260bec177863900da2b8c240821b008e00dc01587c702ee27f403c809903d6254c39280e104ee063c0cc812505aa01ec0ae8229016201cc15b8b310efe04544e74005881600bc2128933058608440f288c51346018415581eb054e00143f880e5127e07bc31c806d179600ae0c6881111c20ad402d88f4800b018415381eb08160b0c10881e50c9a034c002823d05d60b9409e82f902a601c407e81a5005624fc333826d048500ae161821103ca07ac0698177118a268c05f8bca800b00bc49989a300561574002822680570184072893f058608440f281eb0156082c0b880f30116027c46282ab054e07bc06981770c9a0b3c05481db081600bc212893313462044470805104ee00ac02f818f037e01a439a873712a625343c887c9019e13c4080406981ce2d8c17c810d050228cc3e887cd0d6a049409e86f10ee21e4c0a5824f019e0ed4034402b9266204447088f5069e2f2c0d1845307560ad439b87850c6a2d8c11c802a80a3102c21289331022238407c805f11ea01440d18bca80a30d3c5a383311452167439b80510f221f240ab816281f3063c0df83310a661cd439b8953129a1e443e480cf020103ce3268153010604ec51940e58586084406ac67903c902ae161821103ca018432682a704760bac1728185028d024e164821e80c30b0c10881e500c2024c60b8a3c813f12a424d84b3020e05da049c64d0462095c0bc822d013e054a036c0930e361f2417d82930c72011c0364061881600bc21282c30422079446280610fe2086c17d8293055a19e4598893f05de18e401b804702ee1f1c0398725143a08b2030c2c30422079446280e102ee19e4055402f83960b0c46289a301e61fc4049871b0e4e0bec14981f504220794030827d0c122cc433c893f090a18e416a80fb045214ec017822c80c30b0c46289a301e61fc404989530e6a1c6c39382fb052608440f282c701c2039406a817705da018411482d50c7224fc5ed824280c307d403081d702fe021411f40f383ea0b0c10881e5058e0a7451e864d01e6305c06a85130462095c03081d902fd021e10888c503ca0bcc04340bb8036079417c82fb0fe2193412b40ab8fe203e410d406d82da01fc1fb837100d9021e069817680db0604490405d82ca05da023c61105de043a015cb15171a0aec13b82a8800b26840158005031a15640368921032a011c1c9805d0efd01b60ba806d010e248427281e6810f03f40e0892080db06341ae81bb00b7011c49040398c1e00dc5a587f0805700140ba8559032207144904005843a000446281a700720004499855d043a2314113819d00da) (ReplayFast.packedGroup 6 0x2406a802b0fe22484059804511ea015c097822701de09140108001001206dc07e805f005a01cc080877f1662197407682ad01ea11044d881cd0e3e07ec3558bf0805b05bc10581f30b2a0a9c081402b81de03541228001035a0a7402e877f036e026c07e40278232043c0998089010605c4015820a803b0064001c0010006001e49f800900362a6a001c001000a048c002883b013e000c0988921102223840438a2311ea00b4013800705e20072013c131010e027c51180cb006a067c22a84a9001218cc30985590aba0654013859b009500b60988087013e288c065803508aa12a430987df0fae1f74358894d0f921e240cd8ab3011e0bdc036401d801218640658035013e115404384a90c6604c4309801d129a1f245098193017e00cc5568ab3011e027417085290bea0ba438981fd0d7608bc12e81c8803b04c4043809f1446002430c80cb006a067c22a801b0e361b64382878503360294089850500da019c07b827f07de087c60f87648007027c25480090c6604c4309801d0cb61f1c4a988e1010e204415a88f51242001441d820d000e1564001855d00a5001e04f84a9001218cc09886130cb61f443e384550f9e1e24043802d0c321f343b88a970d621f4c4a987c90036001c1448a9d084217d41ab82b300d60c5419381dd04bd001e04f84a9001218cc09886130cb61f443e384550f9e1e24043802d0c321f343b88a970fa61f2400d80c1019a01d4035865f03b6149420a800705220ab201ac09f001218cc098859d06aa2cd200ec09f0012001441d84551022238404384a9003604c430c801d0ac200d402b80a707da1c6c36c87050fae2bd40bd806715ca038a00ec09f10222384002883b1242021c22a820d095204c447a801d0ab2000c2ae804300a61c6c4a68bc10a4e1082029c0090ff2014c03487f08087238404f8005107611540438811003a016c098855d0006156447a8921041a03040298b7b0085016e0438003013e12a40048633003604c430987df0fae1c8c4a687c900f61fe402d4043818204c404388e11022001441d809f001200742ae80030ab223d44908455041a12a4319801b0c26014c38d894d0f9201ec021805b8652023c17a85270e5e01c414c4053832a060c00487f90fe20a74156805b039e0cd4079860105cd0076043809f08aa002400d813100a6020400e87830f1a1e144a986b100f10206043809f08aa002400d81310fbe1f5c358872300f325345098080803b014c098801d0b3a166c0438009013e186422a84a90c66006c309804900f225343e48a13152e2cbc559831b0bea0a5c13c82e90e621d0c18c82f506e60b44115802900fe1d5a03cc0090c32027c38d86d9153a0f64185831505ea1b3c0c34053803a021c0048619013e1154319801b0262184c06680c500f21e0c3c687850f12254c3e986b10e1a03444a681930216148c294841500a62f0c2fb82b1044101e606280cd003a021c0048619013e11542548633003604c430980750fbe1f5c3ec87230e1a064c2918529082a01f437c8275023d01d606280cd0012186404f8455010e12a4319801b0262184c02480750a16077414a806b0dee1e442ef4075818a0334098859d0b36027c22a84a9001218cc5cf82e909ae025a035c7050e36002430c809f00fa019c049401d810e002430c809f08aa12a4319801b0262184c05f83290e361b6438287850fae1f340248771152e01ac066801d02160fac0a1406b813e002431983290f9a1dc40438455003604c459a83570101007604381310c26027c004863306521f343c9888308aa12a43b88a97017e1f5c30c878500921f1c38286d90e36006c066801d02161a7420a807d0e5e149403c82f480bb017408d807500e603cc08280fd00d61dfa05ac05501d60ab204fc00904a60962035c64f00d5026619c8188810f002400d800b009d01e631f8148808f06543e98953061e02e44d881610241011607480470089018e3e980090262142428582e10f7e1a640fb8320809b03bc08383670079011e0db8497023500de000860f0a0e280438d87910f9214ac19486570696245424d80ef0079002606f8008806b183c1a78192805703fc171400f8f921e4430780b480170b041034009809e01340078641026a001409b802b037a00e40008035055a037404c800b008e19040158001037a00e401a82ad01ba068404c8be700c600dc30d80bb01e2002403c87f117b60a4c39a892112a61174072829a80f3190401c8035037a0ab406e81a100c600ac000809917ce00dc03c809f01c202f40678920806f00240ac803701ae03940cb873280c7036c0c8860c809b013c01c8109002e00d40268018806f099c5a9400f824a013c01c8009026a04c430781e3002e006401a8109037a013401b87f101a606b40508a3d001e03041258063010d04e603b816a809b03bc02641378032005c01cc005007104d600280aa8217020407182c9021605f2071c2c900ce088a040ca9d145e09d407182be80cf019c040412f825a00f206ac10700ea0172069c2f9060a01e6069812e807f15d41324035806a126c084829f05420cac14e86090fe200fc000893f05f60bbc31c821b002e00643ba87370f920e4432d85990c1e0bf4499403f8036035201ac109053e0a8419580170032037414e87b9178e0d841348035003603543f883230212))) (q (ReplayFast.packedGroup 5 0xde0578002806b09f4001403383ea000a018c031000500be1458002805b04a4001402b8122000a008c011000500a65478002804f15d4001402586c6000a010c53b0005007629e80028037144c00140198a22000a00ac1730005004e07d8002801f15dc00140098396000a003c00301de059c057827d0efe01845e3804d0041000e01780030032002412c8001000e028c000800904b207c400a809f0262183c00787f104f627bc520400f8002002412c81f1040200e404f8015033e0a7400788f508b2006c36b8703028a004c012401b8002003c47a81ad0012096400a809f026207c410083110c6615742838619007220444a9879b0fa6272c03785c70036076c0ef81dd01421a5c3bf82d302f208c404581e90271006e02b80270e160882007c00904b2000400a809f095e04c40f883111242000c12086330c1e1574283845d001e1e3c3e386570b3205e40ea8a3d022210ea007c37f001209640008015013e12bc09881f104020c4401c88111242000c12086550aba18644a9879b13962a9c1b987430036070c0bc86970b32077c184800f0e09006e3cd895308ba0a740988001001209640f8855d002a027c04c81d508760f2c08e848d14da0be405840078002001c00486190072000412c81f1013e00540cf88110262183c257892100361fc41788a410f8e1f444a987250fa6011c35886f10ff20a0c01488f50dc2049c0fe80c900b1006e0008039001209640f8809f002a2484257819f035a007447a822708b2015c01580a103b6006c36b87030f062d4408b822100fa09fa015c00904b20c4414e81ad00021dfc08a81790206194402f401b8fa6002412c8001002a027c257813100722044188805708b218cc3078619033e000c01387cf0e161e5c0478657044208942cc859d03fe07f40bc877f015200ac196801b0be61b645a880628057027c004813106a60b7434b8b1d0641006e3e98953002a027c25780090c6604c43078619033e006c001832d0be6018c0648b510d421b6c03287870092019a013c7d300ae027c22c8015095e002431981310c1e18640cf801b000628243c486e116a22bd411c84a1170a030c03587910f92058c04782dd052a1efa00ec09f001202b432880e8802b002412c802f002a0074086800101de248401e8337147204b200ac015001500860db80fc802b049401c801d0212000c04f80090262183c31980210aba000410080270fe20c3c149808d09f601fc01b84d70b36167414c8279161e005412d823707b5009e013802a804300e400e8311066e0082013c10f0232020c0778333048a00040d6802702e21dfc02f80f905c500860778001013e) (q (ReplayFast.packedGroup 3 0xb6a005c003009d001e12c800381be094c0028009000e002c011801d02b2000401980130622248410481f3000609cc01d800d0052008401a8607016d000e01c80330002007401b803d07fe000c598877f004200d4118843301821fc437080950dad001e00e80010066006c00380130622007a011c01d00a1007e0218020803b037c00e80330012009c0168311003e004c01281f300ee02140738022803b011400e401b808a182400d80b5040500760198013004e00ac00e802504090066300860900320102012c02500aa0072022c2a101b200d2021c03b03e5000e0a78002807f00fc001401f803e000a01ec0c70005) (ReplayFast.packedGroup 1 0xa000c0558039001604ac01f80090002056401c800b0256005c0198007001e00440188015005e24841208601003203944bc844f085e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478430 : (runProg 6 (evenMask 217) (s2478430,get4 s2478430 0) p2478430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  intro h22 h27 h43 h60 h64 h90 h92 h94 h120 h122 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478430 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3921,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z926 27),(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4005 u22 22),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u120 Z1212 120),Z2276,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z526,Z4118,Z526,Z526⟩,(R u27 Z1558 27),(R u128 Z2464 128),Z3506⟩,⟨(R u71 Z740 71),Z1830,Z2700,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3941 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z994 u28 28),Z2139,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z365 71),Z4056,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 (R u90 Z1271 90) 121),Z2333,Z3325⟩,⟨⟨(R u92 Z591 92),(R (R Z4144 u43 43) u60 60),(R u92 Z591 92),(R u92 Z591 92)⟩,(R Z1604 u91 91),Z2544,Z3578⟩,⟨Z772,(R u37 Z1880 37),(R u120 Z2780 120),Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3960,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1109,Z2205,(R u121 Z3132 121)⟩,⟨⟨Z440,Z4073,Z440,Z440⟩,(R u92 (R u90 Z1431 90) 92),Z2367,Z3386⟩,⟨⟨Z652,(R Z4166 u60 60),Z652,Z652⟩,(R u37 (R u1 Z1678 1) 37),Z2613,Z3620⟩,⟨Z809,(R u37 Z1911 37),Z2806,Z3861⟩⟩,⟨⟨⟨Z188,Z3983,Z188,Z188⟩,(R u7 Z1149 7),Z2253,(R Z3184 u64 64)⟩,⟨⟨(R u90 Z478 90),(R Z4097 u60 60),(R u90 Z478 90),(R u90 Z478 90)⟩,Z1493,Z2409,Z3439⟩,⟨(R Z702 u94 94),Z1753,Z2663,Z3689⟩,⟨Z891,(R u101 (R u71 Z1997 71) 101),(R u57 Z2918 57),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3925,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z964 u91 91),(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4009 u22 22) u43 43),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1222,(R u37 Z2294 37),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,Z1563,(R u57 Z2493 57),Z3512⟩,⟨(R u71 Z748 71),Z1842,(R u37 Z2712 37),Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3947,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,Z2143,(R u128 (R u92 Z3085 92) 128)⟩,⟨⟨Z387,Z4060,Z387,Z387⟩,(R u92 (R u90 Z1317 90) 92),Z2341,Z3334⟩,⟨⟨Z609,Z4148,Z609,Z609⟩,(R (R Z1628 u28 28) u64 64),Z2560,Z3596⟩,⟨Z777,(R u101 Z1891 101),Z2786,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3966,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1125,Z2219,(R u121 Z3142 121)⟩,⟨⟨Z451,Z4078,Z451,Z451⟩,(R u92 (R u90 Z1435 90) 92),Z2373,Z3401⟩,⟨Z675,(R u101 (R u65 Z1704 65) 101),Z2623,Z3652⟩,⟨(R u1 Z828 1),(R u101 Z1933 101),(R Z2829 u56 56),Z3874⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3988,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u71 Z1167 71),Z2257,Z3211⟩,⟨⟨(R u90 Z482 90),Z4101,(R u90 Z482 90),(R u90 Z482 90)⟩,(R Z1497 u94 94),Z2435,Z3449⟩,⟨(R u7 Z707 7),Z1758,Z2676,Z3701⟩,⟨(R u90 Z901 90),Z2022,(R u57 Z2922 57),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3933 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z976,Z2122,(R u57 Z2952 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z4014 u22 22) u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1235,(R u101 Z2310 101),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R Z567 u28 28),Z4134,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1568,(R u121 Z2519 121),Z3524⟩,⟨Z759,Z1867,(R u101 Z2742 101),Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3951,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1051,Z2156,Z3105⟩,⟨⟨(R u1 Z398 1),Z4065,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u27 Z1355 27),Z2346,Z3339⟩,⟨⟨Z626,Z4153,Z626,Z626⟩,(R (R Z1632 u28 28) u64 64),Z2566,Z3604⟩,⟨Z787,(R u101 Z1901 101),(R u120 Z2792 120),Z3825⟩⟩,⟨⟨⟨Z157,(R Z3972 u43 43),Z157,Z157⟩,(R u7 Z1132 7),Z2223,(R u121 Z3150 121)⟩,⟨⟨(R Z461 u26 26),(R Z4087 u43 43),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1449,Z2377,Z3425⟩,⟨Z680,Z1727,Z2643,Z3658⟩,⟨(R u65 Z843 65),(R u101 Z1939 101),Z2843,Z3879⟩⟩,⟨⟨⟨Z289,Z3993,Z289,Z289⟩,(R u71 Z1174 71),Z2262,(R Z3235 u64 64)⟩,⟨⟨(R u90 Z486 90),Z4107,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1510,Z2440,Z3458⟩,⟨(R u7 Z716 7),Z1765,Z2681,Z3710⟩,⟨(R u90 Z905 90),(R u120 Z2049 120),(R u57 Z2926 57),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3937,(R u1 Z36 1),(R u1 Z36 1)⟩,Z986,Z2132,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u7 Z344 7),Z4051,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1253 57),Z2325,Z3321⟩,⟨⟨(R Z572 u28 28),Z4139,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1581,(R u121 Z2532 121),Z3572⟩,⟨Z768,(R u37 Z1874 37),Z2753,Z3783⟩⟩,⟨⟨⟨Z88,Z3955,Z88,Z88⟩,(R Z1072 u69 69),(R Z2166 u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z418 65),Z4069,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R u27 Z1363 27) u28 28),Z2361,Z3380⟩,⟨⟨Z635,(R Z4159 u60 60),Z635,Z635⟩,Z1659,(R Z2591 u122 122),Z3616⟩,⟨Z798,(R u37 Z1907 37),Z2796,Z3837⟩⟩,⟨⟨⟨Z164,(R Z3977 u60 60),Z164,Z164⟩,(R u7 Z1141 7),Z2241,(R Z3180 u64 64)⟩,⟨⟨(R u90 Z472 90),Z4091,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1473,Z2392,Z3433⟩,⟨Z693,Z1749,Z2647,Z3665⟩,⟨Z859,(R u37 (R u7 Z1962 7) 37),(R u120 Z2908 120),Z3883⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4001 u22 22),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1199,Z2269,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u27 Z499 27),Z4113,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1553,(R Z2458 u64 64),Z3479⟩,⟨Z728,Z1813,Z2687,Z3733⟩,⟨(R u90 Z910 90),(R u57 Z2070 57),(R u121 Z2935 121),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3922,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z932 27),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z320 71),(R Z4006 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u120 Z1217 120),(R u37 Z2278 37),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z532,(R Z4126 u60 60),Z532,Z532⟩,(R u27 Z1559 27),(R u128 Z2480 128),Z3508⟩,⟨(R u71 Z742 71),Z1831,(R u37 Z2703 37),Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z995 u28 28),Z2140,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z368 71),(R Z4057 u43 43),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1279 121),Z2335,Z3327⟩,⟨⟨(R u92 Z592 92),(R Z4145 u43 43),(R u92 Z592 92),(R u92 Z592 92)⟩,Z1606,Z2547,Z3579⟩,⟨Z774,(R u37 Z1885 37),(R u120 Z2781 120),Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3961 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1121,Z2211,(R u121 Z3136 121)⟩,⟨⟨Z441,Z4074,Z441,Z441⟩,(R u92 (R u90 Z1432 90) 92),Z2368,Z3388⟩,⟨⟨Z664,Z4167,Z664,Z664⟩,(R u101 (R u65 Z1692 65) 101),Z2616,Z3644⟩,⟨Z811,(R u37 Z1912 37),Z2817,Z3866⟩⟩,⟨⟨⟨Z247,Z3984,Z247,Z247⟩,Z1151,Z2254,(R u128 Z3187 128)⟩,⟨⟨Z479,(R Z4098 u60 60),Z479,Z479⟩,(R Z1494 u94 94),Z2414,Z3443⟩,⟨(R Z703 u94 94),Z1754,(R (R Z2668 u56 56) u60 60),Z3690⟩,⟨(R u90 Z892 90),(R u101 (R u71 Z1999 71) 101),(R u57 Z2919 57),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3926,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z968 u91 91),Z2117,(R u121 Z2944 121)⟩,⟨⟨Z334,(R Z4010 u22 22),Z334,Z334⟩,(R u120 Z1223 120),Z2299,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,(R u27 Z1564 27),(R u57 Z2497 57),Z3514⟩,⟨(R u71 Z749 71),Z1844,(R u37 Z2716 37),Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3948,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1034,Z2145,(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨(R u1 Z389 1),(R Z4062 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 (R u90 Z1328 90) 92),Z2342,Z3335⟩,⟨⟨(R Z620 u5 5),(R Z4150 u60 60),(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1629 u28 28) u64 64),Z2562,Z3599⟩,⟨Z778,(R u101 Z1892 101),Z2788,Z3821⟩⟩,⟨⟨⟨Z141,Z3968,Z141,Z141⟩,(R Z1126 u94 94),Z2220,(R u121 Z3143 121)⟩,⟨⟨Z453,Z4079,Z453,Z453⟩,(R u92 (R u90 Z1436 90) 92),Z2374,Z3413⟩,⟨Z676,Z1712,Z2632,Z3653⟩,⟨(R u1 Z830 1),(R u101 Z1936 101),(R u120 Z2833 120),Z3875⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u22 22),Z3990,(R (R Z271 u5 5) u22 22),(R (R Z271 u5 5) u22 22)⟩,(R u71 Z1169 71),Z2258,(R Z3232 u64 64)⟩,⟨⟨(R u90 Z483 90),Z4102,(R u90 Z483 90),(R u90 Z483 90)⟩,(R Z1498 u94 94),Z2436,Z3451⟩,⟨(R u7 Z710 7),Z1759,Z2677,Z3703⟩,⟨Z902,Z2026,(R u57 Z2923 57),(R Z3901 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3934 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z977,Z2124,(R u57 Z2954 57)⟩,⟨⟨(R u7 Z340 7),(R Z4015 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2311 101),(R u128 Z3313 128)⟩,⟨⟨(R Z569 u28 28),Z4135,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1569,(R u121 Z2523 121),Z3525⟩,⟨Z761,Z1868,(R u101 Z2745 101),Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3952 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1054,Z2158,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z402 1),Z4066,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u27 Z1358 27),Z2348,Z3359⟩,⟨⟨Z628,(R Z4155 u60 60),Z628,Z628⟩,(R u92 Z1638 92),Z2567,Z3613⟩,⟨Z788,(R u101 (R Z1904 u69 69) 101),(R u120 Z2793 120),Z3830⟩⟩,⟨⟨⟨Z158,Z3973,Z158,Z158⟩,(R u7 Z1135 7),Z2234,Z3155⟩,⟨⟨Z467,(R Z4088 u43 43),Z467,Z467⟩,Z1450,Z2379,Z3427⟩,⟨Z682,Z1728,Z2644,Z3660⟩,⟨(R u65 Z849 65),(R u101 Z1940 101),Z2858,Z3880⟩⟩,⟨⟨⟨Z290,(R Z3996 u60 60),Z290,Z290⟩,(R u71 Z1175 71),Z2263,(R Z3236 u64 64)⟩,⟨⟨Z488,Z4108,Z488,Z488⟩,Z1516,Z2442,Z3467⟩,⟨(R u7 Z719 7),(R Z1787 u43 43),(R u120 Z2684 120),Z3712⟩,⟨(R u90 Z907 90),(R u120 Z2054 120),(R u57 Z2927 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3938,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,Z2135,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z360,Z4052,Z360,Z360⟩,(R u57 Z1254 57),Z2329,Z3322⟩,⟨⟨(R u92 Z578 92),(R Z4140 u43 43),(R u92 Z578 92),(R u92 Z578 92)⟩,Z1582,Z2537,Z3574⟩,⟨Z769,(R u37 Z1875 37),Z2758,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3957 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1075 u69 69),(R Z2167 u122 122),(R u57 Z3116 57)⟩,⟨⟨(R u65 Z421 65),Z4070,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R u27 Z1364 27) u28 28),Z2362,Z3382⟩,⟨⟨Z637,Z4160,Z637,Z637⟩,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122),Z3617⟩,⟨Z799,(R u37 Z1908 37),Z2797,Z3840⟩⟩,⟨⟨⟨Z180,Z3978,Z180,Z180⟩,(R u7 Z1143 7),Z2250,(R Z3181 u64 64)⟩,⟨⟨Z473,Z4092,Z473,Z473⟩,Z1487,(R Z2404 u43 43),Z3434⟩,⟨Z696,Z1750,Z2650,Z3666⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),(R u57 Z2914 57),Z3884⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4002 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1205 u22 22) u56 56),Z2270,(R u128 Z3293 128)⟩,⟨⟨(R Z515 u43 43),Z4114,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u27 Z1554 27),(R Z2459 u64 64),Z3483⟩,⟨(R u71 Z733 71),Z1814,Z2689,Z3739⟩,⟨Z917,(R u57 Z2074 57),(R u121 Z2936 121),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3923 u43 43),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z935 27),(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z321 71),(R Z4007 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1220,(R u37 Z2287 37),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R Z540 u91 91),(R Z4127 u60 60),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u27 Z1560 27),Z2488,Z3509⟩,⟨(R u71 Z745 71),Z1839,(R u37 Z2706 37),Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3945,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z996 u28 28),Z2141,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z369 71),Z4058,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1280 121),Z2339,Z3328⟩,⟨⟨Z599,(R Z4146 u43 43),Z599,Z599⟩,Z1608,Z2551,Z3589⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),(R u120 Z2783 120),Z3794⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3964,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1123 u94 94),Z2217,(R u121 Z3137 121)⟩,⟨⟨Z444,(R Z4076 u60 60),Z444,Z444⟩,(R u92 (R u90 Z1433 90) 92),Z2370,Z3390⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),Z2618,Z3645⟩,⟨(R u1 Z821 1),(R u37 Z1913 37),Z2821,Z3868⟩⟩,⟨⟨⟨Z258,Z3985,Z258,Z258⟩,(R u71 Z1158 71),Z2255,(R u128 Z3198 128)⟩,⟨⟨(R u90 Z480 90),Z4099,(R u90 Z480 90),(R u90 Z480 90)⟩,(R Z1495 u94 94),Z2420,Z3445⟩,⟨(R Z704 u94 94),Z1755,(R u120 Z2674 120),Z3691⟩,⟨(R u90 Z895 90),(R u101 (R u71 Z2000 71) 101),(R u57 Z2920 57),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z2119,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z337 7),(R Z4011 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u120 Z1224 120),(R u101 Z2304 101),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z550,(R Z4132 u43 43),Z550,Z550⟩,(R u27 Z1565 27),(R u57 Z2506 57),Z3515⟩,⟨(R u71 Z751 71),Z1845,(R u101 Z2729 101),Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3949,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1046 u5 5) u22 22),Z2150,(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨(R u1 Z392 1),Z4063,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),Z2343,Z3337⟩,⟨⟨(R Z621 u5 5),Z4151,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1630 u64 64),Z2563,Z3601⟩,⟨Z780,(R u101 Z1898 101),(R u120 Z2790 120),Z3823⟩⟩,⟨⟨⟨Z153,Z3969,Z153,Z153⟩,(R Z1127 u94 94),Z2221,(R u121 Z3144 121)⟩,⟨⟨Z455,Z4085,Z455,Z455⟩,(R u92 (R Z1445 u91 91) 92),Z2375,Z3417⟩,⟨Z678,Z1724,Z2641,Z3654⟩,⟨Z833,(R u101 Z1937 101),(R u120 Z2837 120),Z3876⟩⟩,⟨⟨⟨Z285,(R Z3991 u43 43),Z285,Z285⟩,(R u71 Z1171 71),Z2260,(R Z3233 u64 64)⟩,⟨⟨Z484,Z4105,Z484,Z484⟩,Z1503,Z2437,Z3452⟩,⟨(R u7 Z713 7),Z1760,(R u120 Z2678 120),Z3707⟩,⟨Z903,Z2029,(R u57 Z2924 57),(R Z3902 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3935,(R u65 Z33 65),(R u65 Z33 65)⟩,Z982,Z2126,Z2999⟩,⟨⟨(R u7 Z341 7),(R Z4016 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 (R u27 Z1250 27) 57),(R u101 Z2313 101),Z3318⟩,⟨⟨(R Z570 u28 28),(R Z4137 u60 60),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u27 Z1571 27),(R u121 Z2525 121),Z3536⟩,⟨Z764,Z1870,(R u101 Z2746 101),Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3953,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1056,Z2161,(R u57 Z3110 57)⟩,⟨⟨Z410,Z4067,Z410,Z410⟩,(R u27 Z1360 27),Z2356,Z3372⟩,⟨⟨Z631,Z4156,Z631,Z631⟩,(R u128 (R u92 Z1639 92) 128),(R Z2588 u122 122),Z3614⟩,⟨Z795,Z1905,(R u120 Z2794 120),Z3833⟩⟩,⟨⟨⟨Z160,Z3974,Z160,Z160⟩,(R u7 Z1137 7),Z2236,Z3158⟩,⟨⟨(R u90 Z469 90),Z4089,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1469,Z2382,Z3430⟩,⟨Z687,Z1729,Z2645,Z3661⟩,⟨(R u65 Z851 65),(R u101 Z1941 101),(R u128 (R u120 Z2887 120) 128),Z3881⟩⟩,⟨⟨⟨Z293,Z3997,Z293,Z293⟩,Z1182,Z2264,(R u128 Z3247 128)⟩,⟨⟨Z493,(R Z4111 u60 60),Z493,Z493⟩,(R (R Z1521 u22 22) u26 26),Z2450,Z3469⟩,⟨(R u7 Z720 7),(R Z1791 u43 43),(R u120 Z2685 120),Z3713⟩,⟨(R u90 Z908 90),(R u120 Z2056 120),(R u57 Z2928 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3939,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z991 u28 28),Z2136,(R u121 Z3026 121)⟩,⟨⟨(R u71 Z362 71),Z4053,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 (R u90 Z1268 90) 121),Z2330,Z3323⟩,⟨⟨(R u92 Z582 92),(R Z4141 u43 43),(R u92 Z582 92),(R u92 Z582 92)⟩,Z1594,Z2541,Z3575⟩,⟨Z770,(R u37 Z1876 37),Z2770,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1103,(R Z2168 u122 122),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z424 65),(R Z4071 u43 43),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R u27 Z1365 27) u28 28),Z2365,Z3384⟩,⟨⟨Z644,Z4161,Z644,Z644⟩,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3618⟩,⟨Z800,(R u37 Z1909 37),Z2798,Z3841⟩⟩,⟨⟨⟨Z182,Z3979,Z182,Z182⟩,(R u7 Z1145 7),Z2251,(R Z3182 u64 64)⟩,⟨⟨(R u90 Z476 90),Z4093,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1488,(R Z2407 u43 43),Z3436⟩,⟨(R Z699 u94 94),Z1751,Z2651,Z3668⟩,⟨Z868,(R u37 (R u7 Z1973 7) 37),(R u57 Z2915 57),Z3885⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4003 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1206 u22 22) u56 56),Z2274,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z520,(R Z4116 u43 43),Z520,Z520⟩,Z1556,(R Z2460 u64 64),Z3485⟩,⟨(R u71 Z736 71),Z1817,(R u120 Z2690 120),Z3754⟩,⟨(R u27 Z919 27),(R Z2086 u43 43),(R u121 Z2937 121),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3924 u43 43),(R u65 Z21 65),(R u65 Z21 65)⟩,Z940,(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z331 71),(R Z4008 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u120 Z1221 120),(R u37 Z2291 37),(R u128 Z3302 128)⟩,⟨⟨(R Z544 u91 91),Z4128,(R Z544 u91 91),(R Z544 u91 91)⟩,Z1562,(R u57 Z2490 57),Z3510⟩,⟨(R u71 Z746 71),Z1840,(R u37 Z2710 37),Z3760⟩⟩,⟨⟨⟨Z61,Z3946,Z61,Z61⟩,(R u92 Z1001 92),Z2142,(R u121 Z3039 121)⟩,⟨⟨Z386,Z4059,Z386,Z386⟩,(R u92 (R u90 Z1316 90) 92),Z2340,Z3330⟩,⟨⟨Z605,Z4147,Z605,Z605⟩,Z1609,Z2553,Z3591⟩,⟨Z776,(R u101 Z1890 101),Z2784,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3965,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1124 u94 94),Z2218,(R u121 Z3138 121)⟩,⟨⟨Z447,Z4077,Z447,Z447⟩,(R u92 (R u90 Z1434 90) 92),Z2372,Z3395⟩,⟨Z674,(R u101 (R u65 Z1703 65) 101),Z2620,Z3651⟩,⟨(R u1 Z823 1),(R u37 Z1915 37),Z2824,Z3873⟩⟩,⟨⟨⟨Z262,Z3986,Z262,Z262⟩,(R u71 Z1161 71),Z2256,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z481,Z4100,Z481,Z481⟩,(R Z1496 u94 94),Z2432,Z3446⟩,⟨Z705,Z1756,Z2675,Z3696⟩,⟨(R u90 Z899 90),Z2011,(R u57 Z2921 57),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,Z971,Z2121,(R u57 Z2951 57)⟩,⟨⟨(R u7 Z338 7),(R Z4012 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u120 Z1228 120),(R u101 Z2307 101),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z555,Z4133,Z555,Z555⟩,(R u27 Z1566 27),(R u121 Z2516 121),Z3519⟩,⟨Z758,Z1865,(R u101 Z2740 101),Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3950,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1047 u5 5) u22 22),Z2154,(R u92 Z3098 92)⟩,⟨⟨(R u1 Z396 1),Z4064,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u27 Z1353 27),Z2345,Z3338⟩,⟨⟨(R Z625 u5 5),Z4152,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1631 u28 28) u64 64),Z2565,Z3602⟩,⟨Z785,(R u101 Z1899 101),(R u120 Z2791 120),Z3824⟩⟩,⟨⟨⟨Z155,Z3971,Z155,Z155⟩,(R Z1128 u94 94),Z2222,(R u121 Z3149 121)⟩,⟨⟨Z458,Z4086,Z458,Z458⟩,Z1447,Z2376,Z3424⟩,⟨Z679,Z1726,Z2642,Z3656⟩,⟨(R u65 Z840 65),(R u101 Z1938 101),(R u120 Z2839 120),Z3878⟩⟩,⟨⟨⟨Z287,Z3992,Z287,Z287⟩,(R u71 Z1172 71),Z2261,(R Z3234 u64 64)⟩,⟨⟨(R u90 Z485 90),(R Z4106 u43 43),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1504,Z2439,Z3454⟩,⟨(R u7 Z714 7),Z1761,(R u120 Z2679 120),Z3708⟩,⟨(R u90 Z904 90),(R Z2034 u56 56),(R u57 Z2925 57),Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3936,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z983,Z2130,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z343 7),Z4050,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2317 101),Z3319⟩,⟨⟨(R Z571 u28 28),Z4138,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u27 Z1572 27),(R u121 Z2529 121),Z3550⟩,⟨Z765,(R u37 Z1873 37),Z2748,Z3782⟩⟩,⟨⟨⟨Z87,Z3954,Z87,Z87⟩,Z1058,(R Z2164 u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z415 65),Z4068,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R u27 Z1362 27) u28 28),Z2359,Z3373⟩,⟨⟨Z632,Z4157,Z632,Z632⟩,(R u128 (R u92 Z1651 92) 128),(R Z2589 u122 122),Z3615⟩,⟨Z797,(R u37 Z1906 37),(R u120 Z2795 120),Z3835⟩⟩,⟨⟨⟨Z161,Z3975,Z161,Z161⟩,(R u7 Z1139 7),Z2238,(R Z3179 u64 64)⟩,⟨⟨Z470,Z4090,Z470,Z470⟩,Z1470,Z2385,Z3432⟩,⟨Z689,Z1732,Z2646,Z3663⟩,⟨(R u65 Z856 65),Z1957,(R u128 (R u120 Z2899 120) 128),Z3882⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3998,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1187,Z2265,Z3263⟩,⟨⟨(R u27 Z496 27),Z4112,(R u27 Z496 27),(R u27 Z496 27)⟩,(R (R Z1525 u22 22) u26 26),(R Z2456 u64 64),Z3477⟩,⟨(R u7 Z723 7),Z1799,(R u120 Z2686 120),Z3715⟩,⟨Z909,Z2064,(R u57 Z2929 57),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3940,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z992 u28 28),Z2138,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z363 71),Z4054,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 (R u90 Z1270 90) 121),Z2332,Z3324⟩,⟨⟨(R u92 Z588 92),(R Z4142 u43 43),(R u92 Z588 92),(R u92 Z588 92)⟩,Z1595,Z2542,Z3577⟩,⟨Z771,(R u37 Z1879 37),(R (R Z2776 u22 22) u56 56),Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3959,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1108,(R Z2169 u122 122),(R u57 Z3118 57)⟩,⟨⟨Z436,Z4072,Z436,Z436⟩,(R (R u27 Z1366 27) u28 28),Z2366,Z3385⟩,⟨⟨(R Z647 u69 69),(R Z4165 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2594,Z3619⟩,⟨Z802,(R u37 Z1910 37),Z2799,Z3854⟩⟩,⟨⟨⟨Z185,(R Z3980 u22 22),Z185,Z185⟩,(R u7 Z1148 7),Z2252,Z3183⟩,⟨⟨Z477,Z4094,Z477,Z477⟩,Z1490,(R Z2408 u43 43),Z3437⟩,⟨(R Z701 u94 94),Z1752,Z2657,Z3670⟩,⟨Z880,(R u37 (R u7 Z1974 7) 37),(R u57 Z2917 57),Z3886⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4004 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1210,Z2275,(R u128 Z3296 128)⟩,⟨⟨Z523,(R Z4117 u43 43),Z523,Z523⟩,Z1557,(R Z2461 u64 64),Z3486⟩,⟨(R u71 Z739 71),Z1818,(R u120 Z2692 120),Z3756⟩,⟨(R u27 Z922 27),(R u121 Z2093 121),(R u121 Z2938 121),Z3920⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478430 ok2478430)
