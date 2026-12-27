import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001415) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 55531042054213) (lf 4353927054535982366758)) (node (node (lf 918828891648401540) (lf 138549740404776) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716705222793) (lf 14027432133) (lf 139104127590605)) (node (node (lf 117110136316053) (lf 116561118134336) (lf 117110136316053) (lf 117110136316053)) (lf 11879686313) (lf 9076798002144061571270) (lf 974951)) (node (node (lf 10537361549) (lf 139653010145376) (lf 10537361549) (lf 10537361549)) (lf 101716973658265) (lf 1135030266031145164) (lf 3162383))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 125908377182341) (lf 57731273269289)) (node (node (lf 927837191354318982) (lf 138550008840236) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204227498147) (lf 1958095) (lf 16040960233)) (node (node (lf 84022336846697872777953286) (lf 14362894422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405331) (lf 53332287332377) (lf 8389615723)) (node (lf 14966579351) (lf 1126002723126591642) (lf 140202833862815) (lf 3309867))) (node (node (node (lf 1122439) (lf 11544002604) (lf 1122439) (lf 1122439)) (lf 30239724216359) (lf 40136939708425) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 139650057355316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707655931444491223180) (lf 6107619411) (lf 1007715)) (node (node (lf 1253401) (lf 125357748158536) (lf 1253401) (lf 1253401)) (lf 32988906012692) (lf 123709622395033) (lf 9372081034554964132026)) (node (lf 106113677893777) (lf 17114341563) (lf 7181475939) (lf 3309933))) (node (node (node (lf 110512261111941) (lf 17046929534) (lf 110512261111941) (lf 110512261111941)) (lf 6715398561535624495238) (lf 745549) (lf 68726792429645)) (node (node (lf 29138736029701) (lf 13087752250) (lf 29138736029701) (lf 29138736029701)) (lf 1958063) (lf 14295916741) (lf 2056419)) (node (node (lf 7969822190145161576584) (lf 17046683727) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 64874877435926) (lf 15101288661) (lf 1040449)) (node (lf 11476983971) (lf 1581121) (lf 468429893160960036) (lf 12214255623)))) (node (node (node (node (lf 1597573) (lf 15301640199) (lf 1597573) (lf 1597573)) (lf 55528357404677) (lf 55531042021381) (lf 9076870068535266394310)) (node (node (lf 647199) (lf 102266124582956) (lf 647199) (lf 647199)) (lf 8560081976655523119240) (lf 1679557) (lf 9298226494919463764140)) (node (node (lf 117110136283269) (lf 126456722931776) (lf 117110136283269) (lf 117110136283269)) (lf 106114751733905) (lf 9076798002144061472918) (lf 7986798679)) (node (node (lf 720662262378037388) (lf 138553901154406) (lf 720662262378037388) (lf 720662262378037388)) (lf 833265998702641304) (lf 1135030265628426396) (lf 3293455))) (node (node (node (lf 10000375941) (lf 13087473688) (lf 10000375941) (lf 10000375941)) (lf 125906229502117) (lf 8412670170696942895236) (lf 7047028777)) (node (node (lf 3288604689) (lf 105565196386356) (lf 3288604689) (lf 3288604689)) (lf 1053937981860438178) (lf 14027432137) (lf 15906709681)) (node (node (lf 100615582834835) (lf 15302418532) (lf 100615582834835) (lf 100615582834835)) (lf 12550840499) (lf 6510288969) (lf 8523833403)) (node (lf 35736342700049) (lf 33539064504365) (lf 9371954918371161129118) (lf 3342661))) (node (node (node (lf 1122313) (lf 12886179904) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 3837319128084159954952) (lf 4501501009324950700074)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 14295916691) (lf 811059)) (node (node (lf 396334361072549908) (lf 14227767375) (lf 396334361072549908) (lf 396334361072549908)) (lf 101716973740197) (lf 1008925627771322520) (lf 68727664902204)) (node (lf 123705863905425) (lf 17114341551) (lf 15772459235) (lf 3342703))) (node (node (node (lf 110512261243017) (lf 102265856147496) (lf 110512261243017) (lf 110512261243017)) (lf 22542605918217) (lf 1695949) (lf 15906726117)) (node (node (lf 10182981044251920580612) (lf 116560715481146) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 35737416605737) (lf 119311307415701) (lf 1859763)) (node (node (lf 1270064574955216914) (lf 125358553464916) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 12282388647) (lf 14698586269) (lf 794689)) (node (lf 8338730055520019054755) (lf 106115221553312) (lf 128108474179749) (lf 12885426183)))) (node (node (node (node (lf 1597587) (lf 16912449543) (lf 1597587) (lf 1597587)) (lf 99517145063587) (lf 117111747322053) (lf 9076870068535266164902)) (node (node (lf 1302673) (lf 109962706092076) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 1679501) (lf 13503584176538449985582)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 5973401685) (lf 17114783959)) (node (lf 6375596059) (lf 67624059232299) (lf 69825498701855) (lf 3277079))) (node (node (node (lf 13221666949) (lf 116558433779736) (lf 13221666949) (lf 13221666949)) (lf 8412526040113757855906) (lf 98530627489893313900199942) (lf 15638257865)) (node (node (lf 11879456909) (lf 12080242740) (lf 11879456909) (lf 11879456909)) (lf 33538393350181) (lf 123709085524113) (lf 130857723297968)) (node (node (lf 118209782161559) (lf 16913031292) (lf 118209782161559) (lf 118209782161559)) (lf 12282388643) (lf 119311441764553) (lf 16980599019)) (node (lf 106113677910173) (lf 68723839311925) (lf 15101321425) (lf 3195211))) (node (node (node (lf 40134926016521) (lf 1278031) (lf 40134926016521) (lf 40134926016521)) (lf 100616656707747) (lf 128107668906121) (lf 15906726059)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 8043744303020015894674) (lf 2056437)) (node (node (lf 88520954929301) (lf 15033172047) (lf 88520954929301) (lf 88520954929301)) (lf 1098979476296319124) (lf 1794259) (lf 572024230805094494)) (node (lf 1335331) (lf 17114292407) (lf 15772442787) (lf 10201653272))) (node (node (node (lf 7379454317793297612932) (lf 109962437656616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 468400752277372936) (lf 1794255) (lf 130307900350637)) (node (node (lf 99516339626131) (lf 126456320278586) (lf 99516339626131) (lf 99516339626131)) (lf 97318524526761) (lf 1761367) (lf 16980549845)) (node (node (lf 120407060603027) (lf 123159664394326) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 15101239453) (lf 3227907)) (node (lf 55528088969251) (lf 811075) (lf 8707908163813707907236) (lf 13422362631)))) (node (node (node (node (lf 1409359877) (lf 10470227992) (lf 1409359877) (lf 1409359877)) (lf 125906229436579) (lf 117111478853765) (lf 57731273498697)) (node (node (lf 1433735) (lf 117659287601196) (lf 1433735) (lf 1433735)) (lf 10994736874783114616866) (lf 909391) (lf 16040911023)) (node (node (lf 47830836387863) (lf 1695939) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 48934106505241) (lf 16577650871)) (node (lf 10671579287) (lf 549471593488007194) (lf 123710025195735) (lf 3244321))) (node (node (node (lf 73735) (lf 126454038577176) (lf 73735) (lf 73735)) (lf 8412526040113757855876) (lf 7896134315035445444742) (lf 15638241449)) (node (node (lf 14026940553) (lf 123157382692916) (lf 14026940553) (lf 14026940553)) (lf 130304007577771) (lf 1728595) (lf 129757943038128)) (node (node (lf 6715326495144419672198) (lf 13893173320) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 6863008549520194945170) (lf 119311441666201) (lf 17114816731)) (node (lf 123708011454623) (lf 11658900736126696767532) (lf 15101206689) (lf 3211615))) (node (node (node (lf 84122371432581) (lf 15033663584) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 8560262138234951729288) (lf 9224444023324234498218)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 1433771) (lf 48384216547396) (lf 2056439)) (node (node (lf 6789122479188201341064) (lf 15435874383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 16846151899) (lf 1040509)) (node (lf 11208532131) (lf 17114259615) (lf 55531981545509) (lf 11543085063))) (node (node (node (lf 112711552868493) (lf 117659019165736) (lf 112711552868493) (lf 112711552868493)) (lf 101716705222823) (lf 1925339) (lf 15906676909)) (node (node (lf 99516339658901) (lf 13087801408) (lf 99516339658901) (lf 99516339658901)) (lf 11879702697) (lf 4353854988144777674774) (lf 16443416757)) (node (node (lf 981886983952629915) (lf 139652339056726) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719513) (lf 16980287693) (lf 3326211)) (node (lf 29140078370853) (lf 1859779) (lf 1892455) (lf 1105999))))) (node (node (node (node (node (lf 1106053) (lf 14362402902) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 46734143692805) (lf 135805324288167)) (node (node (lf 918828892453707908) (lf 139649252048936) (lf 918828892453707908) (lf 918828892453707908)) (lf 128105521160329) (lf 1712333) (lf 139104127590573)) (node (node (lf 99516339626117) (lf 117660629778496) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766673) (lf 8191327264458147414166) (lf 974935)) (node (node (lf 88521223348365) (lf 126459138850916) (lf 88521223348365) (lf 88521223348365)) (lf 106115288604825) (lf 1008926177527169180) (lf 3211535))) (node (node (node (lf 10000343173) (lf 102264782405656) (lf 10000343173) (lf 10000343173)) (lf 125906229469349) (lf 8412670172896167502018) (lf 7047258185)) (node (node (lf 1187857) (lf 139649520484396) (lf 1187857) (lf 1187857)) (lf 129205167038635) (lf 1712209) (lf 16040960209)) (node (node (lf 84023517438318590189256710) (lf 15033172035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840803) (lf 5973385289) (lf 8389615707)) (node (lf 1826975) (lf 35738222026805) (lf 140202699612375) (lf 3309873))) (node (node (node (lf 1237127) (lf 12080873524) (lf 1237127) (lf 1237127)) (lf 56628003282983) (lf 3837319128084159971396) (lf 7449976939)) (node (node (lf 1204243) (lf 102266795671606) (lf 1204243) (lf 1204243)) (lf 1062946280693907596) (lf 5839151123) (lf 1007699)) (node (node (lf 18143619768341) (lf 126457259802696) (lf 18143619768341) (lf 18143619768341)) (lf 29140413874196) (lf 1008925627905638600) (lf 2072701)) (node (lf 123705863938193) (lf 12953510063) (lf 6778806307) (lf 3244399))) (node (node (node (lf 92919001391241) (lf 94569274638376) (lf 92919001391241) (lf 92919001391241)) (lf 8486285992611741450374) (lf 745551) (lf 68726792429613)) (node (node (lf 46730922074117) (lf 109963645616186) (lf 46730922074117) (lf 46730922074117)) (lf 1450033) (lf 14295916693) (lf 2056403)) (node (node (lf 7969822190145161560200) (lf 17047347326) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 531454995955236886) (lf 16980386011) (lf 1024097)) (node (lf 12013854883) (lf 35738154827808) (lf 486444291670442020) (lf 12214919222)))) (node (node (node (node (lf 1204359) (lf 15301927012) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 97926090784102505085681668) (lf 9076870068535266394278)) (node (node (lf 647215) (lf 105564659515436) (lf 647215) (lf 647215)) (lf 8560118005452542083208) (lf 15906480325) (lf 1957999)) (node (node (lf 6641530511650192507012) (lf 138551351017536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460905) (lf 9076798001593970114710) (lf 7986798647)) (node (node (lf 1302559) (lf 139653412798566) (lf 1302559) (lf 1302559)) (lf 864792845495894168) (lf 1826911) (lf 3326223))) (node (node (node (lf 11074117765) (lf 109961363914776) (lf 11074117765) (lf 11074117765)) (lf 125905692565637) (lf 8412670172895966150788) (lf 15638257893)) (node (node (lf 5436219409) (lf 12080144436) (lf 5436219409) (lf 5436219409)) (lf 1053944579064430763) (lf 15101206733) (lf 15906513073)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 12148170915) (lf 6510288921) (lf 8255266875)) (node (lf 53328528744465) (lf 68723570860085) (lf 9371950412022486253726) (lf 3211591))) (node (node (node (lf 22541666164741) (lf 1278019) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 114912455614661) (lf 16040960235)) (node (node (lf 10403094675) (lf 12214460470) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 14698602707) (lf 679987)) (node (node (lf 396330512580509704) (lf 14228774996) (lf 396330512580509704) (lf 396330512580509704)) (lf 101716973625493) (lf 1794139) (lf 16980549869)) (node (lf 123708011454617) (lf 17114341535) (lf 15369789603) (lf 3252619))) (node (node (node (lf 6198790635083801870468) (lf 105564391079976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786663433) (lf 1679555) (lf 16980484331)) (node (node (lf 86321931657363) (lf 117660227125306) (lf 86321931657363) (lf 86321931657363)) (lf 26941055115281) (lf 14295802005) (lf 1728691)) (node (node (lf 87421711769747) (lf 126458065109076) (lf 87421711769747) (lf 87421711769747)) (lf 100617327796375) (lf 16980336797) (lf 3162371)) (node (lf 1351717) (lf 565315) (lf 130307497435301) (lf 12886007872)))) (node (node (node (node (lf 1597603) (lf 16912539772) (lf 1597603) (lf 1597603)) (lf 125905424130211) (lf 125907840344261) (lf 9076870067985174806694)) (node (node (lf 1433745) (lf 11543371820) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 663631) (lf 16040943847)) (node (node (lf 30238247673875) (lf 647235) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 48934106603545) (lf 17114783927)) (node (lf 6375596055) (lf 270248416591036442) (lf 69825364451415) (lf 3244315))) (node (node (node (lf 13221798021) (lf 117657945423896) (lf 13221798021) (lf 13221798021)) (lf 8412490009117514285188) (lf 98531217785703672605851654) (lf 15638257833)) (node (node (lf 14026940557) (lf 13893009460) (lf 14026940557) (lf 14026940557)) (lf 59927477755949) (lf 14027399313) (lf 1071986469257216176)) (node (node (lf 100615985488019) (lf 17046683715) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 119311441764505) (lf 16980599003)) (node (lf 123705863954589) (lf 68723839311917) (lf 123710025179297) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 1695900) (lf 40134926082057) (lf 40134926082057)) (lf 127004935774371) (lf 8560262142083443769540) (lf 16040943787)) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (lf 1450159) (lf 1744981) (lf 2007267)) (node (node (lf 119307280507029) (lf 15034081376) (lf 119307280507029) (lf 119307280507029)) (lf 9002839869819446395028) (lf 2056411) (lf 17114816735)) (node (lf 2617548835) (lf 17114292399) (lf 8634112179769926238370) (lf 1277959))) (node (node (node (lf 86321394720901) (lf 11274936360) (lf 86321394720901) (lf 86321394720901)) (lf 468400752277356552) (lf 1925327) (lf 139104127639725)) (node (node (lf 117108525670547) (lf 138550948364346) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783085) (lf 4353854988144777773126) (lf 16980549813)) (node (node (lf 120409073885339) (lf 125358687682646) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974313) (lf 16980385997) (lf 3252619)) (node (lf 29140078338083) (lf 1614019) (lf 9003056068993060733092) (lf 13422878792)))) (node (node (node (node (lf 4630585349) (lf 92369177608216) (lf 4630585349) (lf 4630585349)) (lf 99517413531813) (lf 125907571875973) (lf 57731273498665)) (node (node (lf 1433759) (lf 123156845821996) (lf 1433759) (lf 1433759)) (lf 102816082665643) (lf 1712335) (lf 17114718383)) (node (node (lf 47832447000599) (lf 14227767363) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 5973401625) (lf 974953)) (node (lf 1302683) (lf 12550824091) (lf 140202833862875) (lf 3277089))) (node (node (node (lf 188423) (lf 138548666662936) (lf 188423) (lf 188423)) (lf 1368103) (lf 8486430125394151096454) (lf 128108474212521)) (node (node (lf 11879587985) (lf 125356405981236) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 5839167571) (lf 974947)) (node (node (lf 7895918115861830975622) (lf 116561655005256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 123709622493385) (lf 17114816699)) (node (lf 88521223381137) (lf 12953542839) (lf 1013431976446263456) (lf 3244383))) (node (node (node (lf 92918464454789) (lf 15302099044) (lf 92918464454789) (lf 92918464454789)) (lf 100617059360931) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 29138736029715) (lf 139650191573046) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 48384216547348) (lf 2023651)) (node (node (lf 7969714099905612644488) (lf 15436734566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 30239992635415) (lf 14967070875) (lf 8523849825)) (node (lf 11476967587) (lf 864793395251757214) (lf 59930162274341) (lf 11543830572))) (node (node (node (lf 95118293049477) (lf 123156577386536) (lf 95118293049477) (lf 95118293049477)) (lf 128105521160359) (lf 1053962173398220994) (lf 16980484301)) (node (node (lf 117108525703317) (lf 109964048269376) (lf 117108525703317) (lf 117108525703317)) (lf 12953460911) (lf 119311441748167) (lf 1135041811574325428)) (node (node (lf 981886983952621714) (lf 125359358771296) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107875993) (lf 14295867549) (lf 3350935)) (node (lf 24741763391493) (lf 1613893) (lf 4353927054535982596166) (lf 1695879))))) (node (node (node (node (node (lf 1204357) (lf 15033171975) (lf 1204357) (lf 1204357)) (lf 29140078338053) (lf 55530236715013) (lf 135805726941351)) (node (node (lf 647185) (lf 98967589650476) (lf 647185) (lf 647185)) (lf 6789194545579406164104) (lf 15906513101) (lf 130307497500845)) (node (node (lf 117108525670533) (lf 123158187999296) (lf 117108525670533) (lf 117108525670533)) (lf 12953460909) (lf 9076798002144061571222) (lf 974903)) (node (node (lf 10805813397) (lf 138553766936676) (lf 10805813397) (lf 10805813397)) (lf 864792845495992488) (lf 1135030266031145116) (lf 3244303))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 7822338331541218279556) (lf 7047258153)) (node (node (lf 3288473609) (lf 100067638165556) (lf 3288473609) (lf 3288473609)) (lf 129205167022243) (lf 53331750363153) (lf 16040960177)) (node (node (lf 84023517546408279781031942) (lf 15033983072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959840787) (lf 48933972287513) (lf 8389615675)) (node (lf 1318945) (lf 35738222026797) (lf 9371954918371161194702) (lf 3244349))) (node (node (node (lf 1368199) (lf 12215091254) (lf 1368199) (lf 1368199)) (lf 56628540153895) (lf 3837319124235667931144) (lf 8255283307)) (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (lf 1062944631225090188) (lf 14430150867) (lf 1007667)) (node (node (lf 13745439023113) (lf 138551887888456) (lf 13745439023113) (lf 13745439023113)) (lf 270245118056103956) (lf 977398781112287384) (lf 8389615677)) (node (lf 123708011454621) (lf 12953510047) (lf 6913024035) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 98967321215016) (lf 110511187435657) (lf 110511187435657)) (lf 8486322024707295297670) (lf 876623) (lf 59930162339885)) (node (node (lf 46732801155093) (lf 12482895930) (lf 46732801155093) (lf 46732801155093)) (lf 26941189365801) (lf 117112149942421) (lf 2056371)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 64874877337622) (lf 15101288605) (lf 1024065)) (node (lf 12013887651) (lf 12953526449) (lf 486445941139210276) (lf 12482723847)))) (node (node (node (node (lf 1335431) (lf 15435874311) (lf 1335431) (lf 1335431)) (lf 88253503491431971867082756) (lf 97926681079912863791333380) (lf 8781695141208057757862)) (node (node (lf 9961593105864873607174) (lf 11543273516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034123400) (lf 13758931085) (lf 69826438324327)) (node (node (lf 7822122132367603810436) (lf 139650862661696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879653521) (lf 1777753) (lf 7986667575)) (node (node (lf 2214846491) (lf 139654889193596) (lf 2214846491) (lf 2214846491)) (lf 864792845361676440) (lf 53332690034775) (lf 3178773))) (node (node (node (lf 13221601413) (lf 10201194520) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 1630279) (lf 128108608659657)) (node (node (lf 9731940489) (lf 13087703092) (lf 9731940489) (lf 9731940489)) (lf 1053944579064422562) (lf 14027432081) (lf 15638077617)) (node (node (lf 100615985504407) (lf 15436636262) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 5973286937) (lf 8255135803)) (node (lf 10625756967207516225552) (lf 68723570860077) (lf 1843297) (lf 3227975))) (node (node (node (lf 40134925950981) (lf 1597596) (lf 40134925950981) (lf 40134925950981)) (lf 88859811120685952352403462) (lf 110514274869385) (lf 15906726115)) (node (node (lf 14161191059) (lf 13893025846) (lf 14161191059) (lf 14161191059)) (lf 7449468967) (lf 14430134419) (lf 549504032302579762)) (node (node (lf 396334361072549896) (lf 14362001487) (lf 396334361072549896) (lf 396334361072549896)) (lf 828761849185206420) (lf 549490837693284378) (lf 139105000128748)) (node (lf 123708011454609) (lf 12550856879) (lf 15772475619) (lf 3187075))) (node (node (node (lf 7379382255801213173892) (lf 11274838056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 468400752277372964) (lf 1794253) (lf 15906726061)) (node (node (lf 99516071190675) (lf 123157785346106) (lf 99516071190675) (lf 99516071190675)) (lf 35737416572945) (lf 16443416725) (lf 9224480056518695862450)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 12282290327) (lf 15101239501) (lf 3195139)) (node (lf 24741763391523) (lf 581699) (lf 9003074085041039229124) (lf 1105987)))) (node (node (node (node (lf 873787397950718084) (lf 17046683655) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413499043) (lf 112713432342661) (lf 1908841)) (node (node (lf 1695889) (lf 13892943916) (lf 1695889) (lf 1695889)) (lf 32438613270563) (lf 647239) (lf 17114718443)) (node (node (lf 47830433718291) (lf 1695811) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 6510288983) (lf 16577781975)) (node (lf 10805829783) (lf 549472143847866410) (lf 69825364418591) (lf 3277083))) (node (node (node (lf 7231862348606289805445) (lf 123155503644696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526037914533249156) (lf 98531217821735768159698950) (lf 128108608430249)) (node (node (lf 10805715081) (lf 116560312827956) (lf 10805715081) (lf 10805715081)) (lf 59927477723173) (lf 15101206673) (lf 130857723101360)) (node (node (lf 118209782145171) (lf 17047249022) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 123709622509769) (lf 16980598971)) (node (lf 106113677910169) (lf 68723570810925) (lf 15101272273) (lf 3293515))) (node (node (node (lf 79790579942186610048679940) (lf 14228357204) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 100617059377319) (lf 7969930299079227113608) (lf 15772442795)) (node (node (lf 14161240211) (lf 125356540198966) (lf 14161240211) (lf 14161240211)) (lf 16040468655) (lf 46734814781461) (lf 2007251)) (node (node (lf 88520954912905) (lf 15301640271) (lf 88520954912905) (lf 88520954912905)) (lf 1098977826827436180) (lf 1794203) (lf 17114718431)) (node (lf 2886000675) (lf 17114292383) (lf 1876069) (lf 1278087))) (node (node (node (lf 95117487743109) (lf 13892911144) (lf 95117487743109) (lf 95117487743109)) (lf 97318121824421) (lf 1794243) (lf 16980484325)) (node (node (lf 117110136283283) (lf 139650460008506) (lf 117110136283283) (lf 117110136283283)) (lf 11879702701) (lf 4353854988144777773078) (lf 16443547861)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 15101173917) (lf 3260675)) (node (lf 55528357404707) (lf 1630403) (lf 9003074083391570215076) (lf 647175)))) (node (node (node (node (lf 2483200005) (lf 94568200896536) (lf 2483200005) (lf 2483200005)) (lf 95119098552453) (lf 125908377247941) (lf 7047274569)) (node (node (lf 1695903) (lf 125355869110316) (lf 1695903) (lf 1695903)) (lf 129204361732267) (lf 1695943) (lf 140203773485287)) (node (node (lf 47832446984211) (lf 14228676692) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 53332287332425) (lf 974937)) (node (lf 14966579355) (lf 12550758555) (lf 140202833862871) (lf 3309861))) (node (node (node (lf 319495) (lf 139648178307096) (lf 319495) (lf 319495)) (lf 30239321546787) (lf 8486466157489704943750) (lf 15638012073)) (node (node (lf 14027071633) (lf 126455917625396) (lf 14027071633) (lf 14027071633)) (lf 792728653582860428) (lf 6107603027) (lf 974931)) (node (node (lf 7896026205551489900678) (lf 117661166649416) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 33538661720085) (lf 123709622493337) (lf 16846250171)) (node (lf 106113677893785) (lf 12953542831) (lf 1859683) (lf 3318163))) (node (node (node (lf 92919001325701) (lf 15436316774) (lf 92919001325701) (lf 92919001325701)) (lf 127005338427555) (lf 8560262142083443753096) (lf 68726792478821)) (node (node (lf 46730922074131) (lf 105565599039546) (lf 46730922074131) (lf 46730922074131)) (lf 1433767) (lf 396363501956268052) (lf 2023635)) (node (node (lf 7969822190145161576596) (lf 16912449615) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 30239925518358) (lf 14698569883) (lf 8523849793)) (node (lf 12013838499) (lf 1144019870683611294) (lf 486445941139456068) (lf 12080021511))) (node (node (node (lf 112711552966797) (lf 125355600674856) (lf 112711552966797) (lf 112711552966797)) (lf 128104447402121) (lf 5436448837) (lf 16980484269)) (node (node (lf 99516071190661) (lf 12885549120) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766697) (lf 122610110881991) (lf 2023543)) (node (node (lf 10805813403) (lf 126458870415456) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 16980287645) (lf 3178761)) (node (lf 55528357437477) (lf 46734412161093) (lf 4353927054535982596134) (lf 14227767303))))) (node (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (lf 55528894341157) (lf 55531042086981) (lf 131407143297191)) (node (node (lf 385055) (lf 100067101294636) (lf 385055) (lf 385055)) (lf 8560118009301034123428) (lf 14027432077) (lf 139104127393965)) (node (node (lf 117110136348821) (lf 125357211287616) (lf 117110136348821) (lf 117110136348821)) (lf 11879686289) (lf 9076770979996205891734) (lf 8523800631)) (node (node (lf 10537312397) (lf 139653278580836) (lf 10537312397) (lf 10537312397)) (lf 864792845495992472) (lf 1135026967093543068) (lf 3260687))) (node (node (node (lf 13221568645) (lf 10201096216) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 8412634141899923931268) (lf 57731139051561)) (node (node (lf 5435957257) (lf 102266661453876) (lf 5435957257) (lf 5435957257)) (lf 837765199746654370) (lf 12396644407632502292496) (lf 16040730801)) (node (node (lf 87421443301523) (lf 15301640259) (lf 87421443301523) (lf 87421443301523)) (lf 12282405043) (lf 5973385241) (lf 8523833435)) (node (lf 35736342749209) (lf 68723839311931) (lf 8265145767599913156766) (lf 3178821))) (node (node (node (lf 1630343) (lf 12483526714) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 3837319128084159971336) (lf 7449960547)) (node (node (lf 5570224147) (lf 13087719478) (lf 5570224147) (lf 5570224147)) (lf 1062946280693858444) (lf 14698586323) (lf 811091)) (node (node (lf 18143619768329) (lf 139651399532616) (lf 18143619768329) (lf 18143619768329)) (lf 32988905898004) (lf 1008925627905540248) (lf 8389500989)) (node (lf 106113677861009) (lf 17114341559) (lf 15504023779) (lf 3309935))) (node (node (node (lf 110512261177481) (lf 100066832859176) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 12175328519692063703106) (lf 13429788191944845393964)) (node (node (lf 46732801122309) (lf 13893058618) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622121) (lf 14564368581) (lf 1859795)) (node (node (lf 1270046982769172498) (lf 123159530176596) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 12416639143) (lf 16980336853) (lf 8389402689)) (node (lf 15235113123) (lf 12953526433) (lf 128108474425541) (lf 12483354682)))) (node (node (node (node (lf 1335443) (lf 15436144742) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 97926681115943859833552900) (lf 9076843046387410583718)) (node (node (lf 1187975) (lf 13087637548) (lf 1187975) (lf 1187975)) (lf 8560118009301034107016) (lf 1941709) (lf 13503516619794991923246)) (node (node (lf 7822230218758660702340) (lf 13422362691) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953460881) (lf 48934106603593) (lf 17114783975)) (node (lf 2080595991) (lf 1531963) (lf 69825498701915) (lf 3211543))) (node (node (node (lf 11074183301) (lf 13892780056) (lf 11074183301) (lf 11074183301)) (lf 6641602578041397330052) (lf 56630687899719) (lf 128108608659625)) (node (node (lf 10805715085) (lf 109963242962996) (lf 10805715085) (lf 10805715085)) (lf 1417261) (lf 15101206729) (lf 130857723298000)) (node (node (lf 118208171548823) (lf 16912449603) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 123709622509781) (lf 17114833147)) (node (lf 88521357631641) (lf 35738221977645) (lf 15101321433) (lf 3342663))) (node (node (node (lf 22541666230281) (lf 13423050824) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196643) (lf 119311039013063) (lf 16846266603)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 14698569875) (lf 2023669)) (node (node (lf 396334361072533512) (lf 14362992726) (lf 396334361072533512) (lf 396334361072533512)) (lf 1098979476296319140) (lf 1827035) (lf 2089087)) (node (lf 8264866511433774596240) (lf 12550856863) (lf 15504007331) (lf 3219847))) (node (node (node (lf 7379454313395251101828) (lf 13087604776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 468396903785332744) (lf 1925325) (lf 139104127639781)) (node (node (lf 117108257235091) (lf 125356808634426) (lf 117108257235091) (lf 117108257235091)) (lf 11215908654132681342992) (lf 9002984002601856041108) (lf 16980549861)) (node (node (lf 102814874558611) (lf 139652204838996) (lf 102814874558611) (lf 102814874558611)) (lf 9076626847213796245654) (lf 16980386005) (lf 3219847)) (node (lf 29139809902627) (lf 680003) (lf 9003074085041039229092) (lf 1597575)))) (node (node (node (node (lf 1089541) (lf 17046757502) (lf 1089541) (lf 1089541)) (lf 125905692565667) (lf 125908377215173) (lf 7047274597)) (node (node (lf 1302663) (lf 116559775957036) (lf 1302663) (lf 1302663)) (lf 58827831877675) (lf 778319) (lf 17114718439)) (node (node (lf 30238650343447) (lf 1597519) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 5973401673) (lf 16577781943)) (node (lf 1319071) (lf 549472143847866394) (lf 105785658228184424664121374) (lf 3178785))) (node (node (node (lf 1105927) (lf 125354526933016) (lf 1105927) (lf 1105927)) (lf 8412526040113556504708) (lf 127008023060679) (lf 15638241481)) (node (node (lf 11879456905) (lf 117659824472116) (lf 11879456905) (lf 11879456905)) (lf 97318390292621) (lf 8265082710607389065360) (lf 130857454665904)) (node (node (lf 118209782210711) (lf 13422420040) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 123709622509721) (lf 17114816747)) (node (lf 123705863954585) (lf 11658630518499585720364) (lf 15101272225) (lf 3178833))) (node (node (node (lf 79791760605864921497911300) (lf 14362574934) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338443943) (lf 8560226109437932765320) (lf 16846250155)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745452199) (lf 48933972254741) (lf 2007219)) (node (node (lf 101715094446217) (lf 15302516836) (lf 101715094446217) (lf 101715094446217)) (lf 1098979476296204436) (lf 14967070931) (lf 1148555360443678942)) (node (lf 3615787041520735256611) (lf 17114259631) (lf 59930162520133) (lf 11275395112))) (node (node (node (lf 95118293082253) (lf 116559507521576) (lf 95118293082253) (lf 95118293082253)) (lf 128104447402149) (lf 1925315) (lf 15906676941)) (node (node (lf 86321931657349) (lf 12885450816) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 4353827965996922093590) (lf 16443547829)) (node (node (lf 981871590655615122) (lf 138552827412566) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719529) (lf 16980385949) (lf 3293443)) (node (lf 55528894275619) (lf 1728707) (lf 9003074085041038983332) (lf 1695751)))) (node (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (lf 125905692598437) (lf 125907840311429) (lf 7047274537)) (node (node (lf 1695919) (lf 126455380754476) (lf 1695919) (lf 1695919)) (lf 102815948431523) (lf 1827023) (lf 9372022478413690945710)) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 6510288981) (lf 8523849851)) (node (lf 1302679) (lf 16845856923) (lf 123710025162911) (lf 3211559))) (node (node (node (lf 581639) (lf 11275567144) (lf 581639) (lf 581639)) (lf 56627600613411) (lf 1646665) (lf 1049465172316979368)) (node (node (lf 14027202705) (lf 138550545711156) (lf 14027202705) (lf 14027202705)) (lf 1062946280693907620) (lf 5704933395) (lf 974899)) (node (node (lf 7896026205551422750854) (lf 123158724870216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 32988906012708) (lf 119311307448473) (lf 16846119099)) (node (lf 123705863938201) (lf 12953542815) (lf 6913040483) (lf 3342687))) (node (node (node (lf 110511187370117) (lf 16912711804) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298467) (lf 647245) (lf 59930565189677)) (node (node (lf 46732801122323) (lf 12482797626) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 48384216432660) (lf 2023603)) (node (node (lf 7969822186296669536392) (lf 16913129596) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 64874877435942) (lf 16846119067) (lf 1040481)) (node (lf 15235063971) (lf 1144016572148727966) (lf 486445941139456036) (lf 12080701492))) (node (node (node (lf 918820095555379332) (lf 126455112319016) (lf 918820095555379332) (lf 918820095555379332)) (lf 128105521160357) (lf 7315497029) (lf 15906480301)) (node (node (lf 117108257235077) (lf 13893107776) (lf 117108257235077) (lf 117108257235077)) (lf 97318390276241) (lf 122609976533143) (lf 1040503)) (node (node (lf 10537361557) (lf 138553498501216) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 16980222109) (lf 3211529)) (node (lf 29139809902597) (lf 55530505183301) (lf 4353900032388126785574) (lf 14228185172))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x263e4b2851512cd 0x26464b88517127d 0x264428a85291279 0x13d436583608a2b) (w 0x15ac2bf847a9323 0x17f4364835e9327 0x11dc00a4995848a 0x265e20084d888ef)) (q (w 0x266647188ef11d2 0x266e31982590519 0x267610882210029 0x6ce0e181b30141) (w 0x267e39b873908f5 0x1a5432c86db0ead 0x86c114863e9343 0x26963b189449347))) (q (q (w 0x1ad425a893f0e9a 0x1d344a249a7860e 0xf2c47d87651353 0x1fcc49c89a70142) (w 0x11ea4d3c7570d9e 0x24fc25589ab8ac6 0x24443b28769128a 0x1ad44d088fb1272)) (q (w 0x269c17a82d90792 0x269e3b288fa9343 0x12d405049ad8792 0x1d8c47d893f0796) (w 0x26be3f989390eca 0x26c633e8945135a 0x15144d9c38307d1 0x2840e685bb0ac2)))) (q (q (q (w 0x1d8c47d893f0796 0x26c435b863f0eca 0x19fc23d87110fe6 0x26b449c89110cda) (w 0x19f44a286790e1e 0x269a4d6c7571342 0x19f44a289ad060a 0x1dec3bc49a19342)) (q (w 0xc3435b47798002 0x76413249ad896a 0x1d224d8c28d051e 0x1c941d689b58cb6) (w 0x26bc471830f0d6a 0xf2c1e483c10142 0x1fcc49c876511f6 0x26a44d7c9a11122))) (q (q (w 0x1eca4d4c7570d9e 0x423387710f96 0x26aa4dcc407136f 0x24444d4866b0cf6) (w 0x26a64d789451272 0x12ec26d80d906a9 0x81c45785671276 0x11ec2df85df03d6)) (q (w 0x19d4335867b1282 0x24f449c89110cb6 0x1b3c4d4874d0a2a 0x1c3c4a187110dbe) (w 0x25144d088910eae 0x15bc25b49a1935e 0x894240830d084a 0x17bc2f686b10d5e))))) (q (q (q (q (w 0x187c4a088710cea 0x25144d086150c2e 0x1b6c3878943135e 0x24e448887570d9e) (w 0x158c2b9847a9343 0x26ae4c9884e9353 0xd024d7c11106c1 0xc5c19f49bb862a)) (q (w 0x24e448889aa937b 0x1dc24d5c9a10d2a 0x1dce00087718ee6 0xc5447183d11191) (w 0x1f3c3c149bf862e 0x2706000808d0eda 0x8ca4e1c1df0ba5 0xdba119c005001e))) (q (q (w 0x271600a82630192 0x16fc4e3c1fd0bbd 0x23ec1e088e29393 0x273603b82c69397) (w 0x269a4e7c0f906a1 0x15b423d49d1878e 0x76c15649d38ac2 0xd024eac2c70586)) (q (w 0x198c2ef49d7862e 0x276e100833e93b3 0x27464d589d11289 0x17ba4eec6790bdd) (w 0x26c24efc6790452 0xf2c18580a100c6 0x131428549b18706 0x46c072893d1276)))) (q (q (q (w 0x20ac1b083410222 0x1c2c488843b1362 0x1fcc46483151286 0x9141af49e19272) (w 0x269c4f0887113c7 0x1a5c4a1870b0d36 0x274446483151342 0x27864d589450756)) (q (w 0x274e49c891113a5 0x19dc4f2c56508f5 0x1b342df89410bde 0x274c49d84bb109e) (w 0x24fa4e9c9391222 0x73405049e78ec6 0x274c4f349e98372 0x1c4449e833f03d6))) (q (q (w 0xeac4f086cf0db6 0x250c38586950e4a 0x26ac4a289a10d2e 0x274e4e888c9062a) (w 0x9924f0c1c10141 0xf044d349e783c2 0x26ac4a289d311c6 0x81c19f49d3915e)) (q (w 0x3024f6c3b513d7 0x7e419f49ef80ee 0x17ec08f843093e3 0x1e0c3d585bf011a) (w 0x1db431c876f1282 0x924123800110e2 0xd841af80c5048a 0x1c2c49b890f0fe2)))))) (q (q (q (q (q (w 0x7405080a30edf 0xeac4d383410796 0x232418a87f31272 0xd0400e876e93e7) (w 0x28447d80a30762 0x27cc47183d50782 0x232418a87f31272 0xeac1d889ca8edf)) (q (w 0xc543b7833e9397 0x22bc4e989cb1192 0x250c4e8869b0d16 0x26ac4a289a10d2e) (w 0x2343bd878a8edf 0x27623c5c7af0ef7 0x7ac11189410b7e 0xa3414289a31122))) (q (q (w 0x2d41f449a39286 0x21c41be89a31397 0xc741af823b048a 0xf0405088e3061e) (w 0x1a6c3b288fb0796 0x250c38587f31272 0x18e44a049a38d2e 0x17f4364836293a7)) (q (w 0x41c1aa49d98e16 0x1e043e6877c93e7 0x23224fac08d00ae 0x25144d089d11346) (w 0x26c23b7c76f1356 0x187c43849a3878e 0x250c3f989391346 0x187c4a149b18c2a)))) (q (q (q (w 0x27de0e480a093a3 0x269a4fcc329069d 0x26ac4a2869b1362 0x1dbe3b789a10d2e) (w 0x23ea4d0c4c50a01 0x15d44f249ab8766 0x27ee12285fc9363 0x182a4fec4c50a09)) (q (w 0x1bb24ffc5c70c5e 0x3d41a84a018e6a 0x13142834a03865a 0x281e397874c940b) (w 0x4ee1b7819f0275 0x119c3c187cf0f61 0xc2c35b4a09811a 0xe04111828a9417))) (q (q (w 0x1be44b64a0d8c76 0xe044354a0f8de6 0x72c43d4a1186fe 0x274c4384a1390d6) (w 0x23843f3801493a7 0x24443f9899c942b 0x285e26480d6933b 0x5250cc0ef0029)) (q (w 0x3bc0af491d923a 0x1a0c3a64a1b8a7e 0xc2c4454a1d8dde 0xdf41424a1f8602) (w 0xd42510c2fd0436 0x28961968a2381da 0x1412513c6f306a1 0x12bc35c4a298e22))))) (q (q (q (q (w 0x28b633c83051457 0x1444517c4bb09b9 0x172c50c84ee9463 0x56a50cc6f50dce) (w 0x19f43a64a338396 0x28de195834e946b 0x8da51cc211069d 0x28ee147828d03b2)) (q (w 0x28217bc2f70141 0x28fe1698a3d832e 0xd0a520c3bf0141 0xfd422c4a43862a) (w 0x1782522c01507e6 0xdba523c5bf0c2e 0x17ca524c2510662 0x141a525c6f5082e))) (q (q (w 0xd3a526c4370e2a 0x9641454a4f8de6 0x294e33a85ee94a3 0x1bcc52ac215069d) (w 0x296634185ee94af 0x17b252dc21506a9 0xb640504a5d8b8e 0xcdc19a801494bf)) (q (w 0xebc1d888a094c3 0x299617c828c94c7 0xa3a533c29f057d 0x282534c28d03b2) (w 0x11ea535c3c90796 0x297a536c7310e66 0x218252fc3a1032e 0xef45204a6f8ec2)))) (q (q (q (w 0x1cd439d898c9483 0x29ce0df815a94e3 0xd1a53ac29f0741 0xf540504a778032) (w 0xea44434a7987a6 0xc2c1f44a7b9186 0x29fe1d288f294fb 0x17ba3d8c7b108cd)) (q (w 0x105c2f64a818b96 0x2a1616e828c9507 0x2a1e1e683cf0141 0xd82539c54114e5) (w 0xb541464a898e0e 0x6fc48242d585be 0xbe435b4a8b837a 0x1ca41ca4a8d8d36))) (q (q (w 0x11140538442951f 0x2a4625d84f4814f 0x2a4e0ce855b0b51 0x190e32186470bb9) (w 0x10dc52686e70c1d 0xc5c1d583448c8f 0x2a563e7876c868b 0x47412482471381)) (q (w 0x177a54bc36106be 0xe8c19f4a998b7e 0x10dc2834a9b862e 0x12cc0504a9d8262) (w 0xc3c17d80a0953f 0x1a5c12c860a9543 0x2a9607f84ee9547 0x2a9e33485c90bd9))))))) (q (q (q (q (q (q (w 0x1d5a554c2f90141 0x132c2804aab8b36 0x17343044aad8b32 0x19ac3574aaf8d26) (w 0x2a82559c6951563 0x1a5c35b8ab58796 0x2ae60978504956f 0x18243ab859d0871)) (q (w 0x2aee34b870f133e 0x1bd411284210be5 0x105c31685f2957b 0x1f343c64abf8b8e) (w 0x3a600080e90ed6 0x27e23c6c2250515 0x5da560c6f706fe 0x11ea561c0cb0aaa))) (q (q (w 0xcfa562c48f0ca2 0x1c11c4ac7876a 0x3941a342318462 0x2b261dd88488473) (w 0x29b63a6848914d9 0x2b2e122862104dd 0x186c566c24504d9 0x13962728424959f)) (q (w 0x2b4601d803d06c5 0xd361a686d706ad 0x27821abc62f050d 0x278a4f0c3e90796) (w 0x18b430749e38e16 0x2b4e2e38715086e 0x27da56ac13106dd 0x9c21249f7836e)))) (q (q (q (w 0xa2c2f785f30916 0x27c256bcabd044a 0xa8c1624ad9862e 0x2b761d48ad895b7) (w 0x2b7e3a486c10bbd 0x26a2570c41b0be5 0x14b40a549a98b92 0x6640bd4ae380a6)) (q (w 0xb5c0f082ac8333 0x2b9e120835e95cb 0x17d2574c07d058d 0x18f435c4aeb883a) (w 0x2bbe18586b895db 0x258c398899310c1 0xd0a4c9c72f126a 0x7ac54d4af181ca))) (q (q (w 0x2bd607284dc95e7 0x262a57bc62f0bdd 0x14c0a74af98e02 0x2bf61fd84de95f7) (w 0x28ba57fc40109bd 0x147457f4b018802 0x178436384dc9607 0x33e0678198960b)) (q (w 0x141a0ccc23b04d9 0x16fc2ee4b078262 0x2c2e25d84d89613 0x236a3d9c7b308cd) (w 0x4d41b74b0d8e0a 0x2c4618e89e2961f 0xd52589c62b0bdd 0xdf41a74b158452))))) (q (q (q (q (w 0x3241a84b178446 0x17b258cc37106de 0x136a58dc4130c6e 0xb741b74b1d8976) (w 0x1b6400780c9138a 0xc741af49c58dca 0x2c8603e82c4963f 0x2a6a0cec19d02f5)) (q (w 0x41c1a84b238402 0x2c9e2df85fa964b 0x2823c1c7830119 0x17fa179c30305e6) (w 0x1c341b04b29885e 0x8ec1384b2b8236 0x2cbe36584da965b 0x10045844b318686))) (q (q (w 0x2cce1d589d69613 0x270259ac2011485 0x2b1a59bc1170226 0x1bdc58b4b39862a) (w 0x2cee36184da962f 0x13ba59ec6c50e91 0x2cfe37c83530dd6 0x1be427786eb06a9)) (q (w 0xdbc16e8a3c9683 0x2d0e2528446947b 0xd025a2c31506c5 0xd525a3c3170746) (w 0xec44864b498652 0x2d361be834c9697 0x1b25a7c49100fd 0x55605a802302aa)))) (q (q (q (w 0x141c28484cb0b51 0x1d342a88ac496a3 0x2b1637183f70daa 0x2d4e38786970c11) (w 0x52a5aac42d09e5 0x44427b4b578226 0x2d6e1fd84d896b3 0x25aec0690519)) (q (w 0x13ca3b5c7cd0ed6 0xa325afc4c10b1a 0x182a5b0c30d00ce 0x1b3c36982570d32) (w 0x2d9614f81e896c7 0x2d9e107829f0579 0x2da62e385c90d3d 0xd025b5c679058d))) (q (q (w 0x149c0728b6d965e 0x267a5b8c3b516df 0x2d4a5b9c73b11c2 0x1a5c3ab4b758b8e) (w 0x1e36030878c96ef 0x16162c4846d0b09 0x2842c4c30907d1 0x201c1c183c90796)) (q (w 0x134c2c281bd12a6 0x2b744764b798e86 0x20d45bc887b0782 0x13da5bccb71120a) (w 0x1b4c2f84b7b8976 0x126c35b45f78bee 0xe0c53e4b7d8942 0x2de63b18b7894fb)))))) (q (q (q (q (q (w 0x16c45bfc6cf0ead 0x19a42e486af0bde 0x27b40f589070c72 0x1a544cf83151672) (w 0x23e42ba856508f6 0x23144248b7911fe 0x11ec2b288189703 0x1f445354b838d2a)) (q (w 0x126c25a85b91366 0x81c41b4b858616 0x11ea5c3c639067e 0x2e0a5c4c48f0d2a) (w 0x2e1c35c86b7091e 0x20a44178821062a 0x2e0e5c2830b076a 0x26ca5c2c0630181))) (q (q (w 0x2e041858b830396 0x2825c0cb7916e2 0x127c2ce85a11006 0x2e0e28685110b76) (w 0x284021804102c1 0x2e1e2dd849f0b42 0x14140e486eb1479 0x1a42ce813102c2)) (q (w 0x148c28888fb1206 0x23fc1bd87130a1a 0x2c744814b8b8fd6 0x58c0b080d90262) (w 0xf5c1ec80a0971b 0xa125c8c063171f 0xa4015815906da 0x1a5423d85650106)))) (q (q (q (w 0x2e14248899f0eae 0x16d42d78b8f061a 0x2e441bd8713171a 0x2e3647c88ff0fd6) (w 0xabc5c681c9171d 0xf1c5c587eb11fe 0xbde18482f69717 0x2e2c5c6c3c71049)) (q (w 0x2e065bc8b711702 0x21ac1e88add11b9 0xcfa5c5cb81078e 0x2e4e0fc8b91862a) (w 0x2e041da886b118a 0x11c22d4b959716 0x16ec2d08aa10082 0x21c25cbc1cb0a82))) (q (q (w 0xfd422949d193a2 0x187443f4b9987e6 0x20fa4e8c9d10c52 0x230a5cdc86f1362) (w 0x2b7459c8b9d8782 0x235a5cfcb9b03f2 0x1a545cf4ba18e0a 0x1b8c3ab4b9f8942)) (q (w 0x2e9625a8a6a9747 0x2e6c43e86690d5e 0x27c44f688750fae 0xc5c5ce4ba7876a) (w 0x2e9e5d38ba9862a 0x2eae4338add1739 0x16c42d08aa10d69 0x2ebe3928394975b))))) (q (q (q (q (w 0x196414883c110d2 0x2e6c39b86690b92 0x2ec61da89f110ea 0x18fc5d883151755) (w 0x2aea5cfcb9f174e 0xfd424e8ab70956 0x171c3058b53008a 0x2aee34b870f0c56)) (q (w 0x18425d3cba5156d 0x1aba5d5c045008e 0x11a424d84730d12 0x1a5c3878bab174e) (w 0x81c0fc887c9763 0x198c59e833e9767 0x2aec5d98b3911aa 0x2d4a55dc3b5173e))) (q (q (w 0x2ec45d385c7093a 0x1c3c34b86311756 0x21d44f1895a973f 0x153c5c44ba7919a) (w 0x2e5c2dd86b70d72 0x21bc50986370a82 0x7e45d988751036 0x2b1a509c4af0b5a)) (q (w 0x2dc455d8a131752 0x2de45ca8b8b1702 0x16ec2588a6a9427 0xf0c0504abb8b3a) (w 0x120c2294ac7878a 0x1bfc57c4b798912 0x15442a7850095f3 0x2e260cf80a09703)))) (q (q (q (w 0x2e2e0de81cb0b09 0x1ae4247864b08f5 0xeec47a4b958d6e 0xcfc18a831711b6) (w 0x2e5e3ac83b503f2 0x72c5cb8a7d1105 0x1d8c3ac8981107a 0x2ea62b28b94972f)) (q (w 0x2e5c5d5c7591219 0x17c2509cb711426 0x21222f8c21f0b8e 0x12bc5ca8b718aca) (w 0x284c3b18905143e 0x2e5e31e88ff11f2 0x14125d8c23b06bd 0x13542f04bb58256))) (q (q (w 0x29841d04bb78d8e 0x35a530c07b0302 0x8041a14bb9833e 0xc5431b89071777) (w 0x2efe1008ace977b 0x17dc2448b7108f5 0x2efc483834303d6 0xb8c34a86971212)) (q (w 0x12bc5de86b90d5e 0x23fc47c8759121a 0x19b44f24b71862a 0x23e45b8848f1092) (w 0x2796509888b11fe 0x27945b8c7631209 0x1ad417a8b8693cb 0x58c336869500ca)))))))) (q (q (q (q (q (q (q (w 0x15942a084af08f6 0x2414545890d0aea 0x23fc47c87630eb2 0x3640728849104a) (w 0x2796509888b13ca 0x13625c3c2a10cb1 0x27925dec4bb0a22 0x23145cb886b070a)) (q (w 0x29ac4c043858676 0x2df451684b3100e 0xc1433c86370d72 0x276a4f2c7590ec6) (w 0x7345354b97862a 0x2aee29a8aba977f 0x8045cb87471531 0x18c443c89750e8f))) (q (q (w 0x215a5e0c6150c7a 0x2ea62578bc11752 0x1a545e0c66d0d69 0x16fc3a286cc9787) (w 0x15d45cd885d172e 0x2e5423d863d0c62 0x1d1625783150e0a 0x15942dd85411031)) (q (w 0x2c7407287450a9e 0x12bc55d8ba90976 0x19c11a4745977e 0xab403b80c1057a) (w 0x21341e083c914d6 0x2efc3a280090026 0x12bc5e189e50676 0x15041c44745860a)))) (q (q (q (w 0x18f40e283e90b76 0xc1424f8b7d10a6 0x26c43ea4ba9895e 0xcec5d487450fde) (w 0x1d1618284af1786 0x24a44ab89b110b5 0x2f0c4f28745178b 0x215a3a2c305095e)) (q (w 0x2f0c4d88bbf1576 0x2e0a5e3c305095e 0x23c04c87d11716 0x24825c1c52709a6) (w 0x2efc5e385bb0b3a 0x14342888b83095e 0x1d0c5d484af0e8a 0x278c4c547458676))) (q (q (w 0x2e5431e86311106 0x24d42578305062a 0x1d642b288609707 0xcec5d487451706) (w 0x1a5c4be47458eb2 0x2e0e30a86170d6e 0x21ec22b806714d5 0x1774100842d07f6)) (q (w 0x25f42df8a990bf6 0x1adc32d868b0d2e 0x2e0c4a988070d72 0x1d1c4be4ba9860a) (w 0x2ea431e863110f6 0x1d644c08b830e0a 0x27944bd8763060a 0x12cc53547478ec6))))) (q (q (q (q (w 0x254c4c0874713cb 0x1d8c1c28745100e 0x80454c47458eb2 0x18dc32d8863113a) (w 0x2e5435a86150c7a 0x1a5455a8895111e 0x1f6c44785651362 0x227c42084af112a)) (q (w 0x1d14451889b173e 0x1d8c1c28a130e86 0x26c442247458eb2 0x234c18284af1786) (w 0x221c46d88c7119a 0x284c3b187590e8a 0x1a5c35b4385870a 0x26c442347458c62))) (q (q (w 0xfcc215474791c2 0x23865cc8b948857 0xfa25c1c67f0d69 0x1dc0c44b95860a) (w 0x2e7e18a835e9733 0x23424f7c4b313dd 0x16025d4c7030e0a 0x25c25e3c46908e2)) (q (w 0x278a5e4c51f0a22 0x80444e4bcb862a 0x147c2938834979b 0x2c3637f8b0c979f) (w 0x227a3c3c7c50f0d 0x2f4611d824515a6 0x2f4e38a84370a11 0x140e28186dd0a11)))) (q (q (q (w 0x14263f38abb11d5 0xf7a55dc0e51079 0x1ac25eac0930122 0x87c2fb4bd78d16) (w 0x1f343cb4bd98cf2 0x147c49f47978f02 0x1e5c0464bdb8a46 0x2f7634b86b08f2f)) (q (w 0x25ea5efc6790bed 0xcfc5cb81eb16d6 0x21ec47680770756 0xfa41c183c114d6) (w 0x1d0c2c28bc71716 0x16161828315100e 0x3941e08b3311d9 0x234c4c08585106a))) (q (q (w 0x134c5b887630eb2 0x16143b1889a8b0b 0x2edc26c45859426 0x1cf453082c296d7) (w 0x184a530c9b10546 0x19b45304b8b8d9e 0x2f861c483e8978f 0x1ba4050816d0741)) (q (w 0x298432c830705ea 0x29864d8866d0546 0x19645f1c2910729 0x2f0c2d887570db6) (w 0x24225f2c6950cda 0x16843ab870f13c6 0xc1c17a886b0142 0x1c941d58be5143e)))))) (q (q (q (q (q (w 0x267c34a8a6111ba 0x23fc47c85751362 0x243442483150fd6 0x1d642c28a13118a) (w 0x24d45e389b0933f 0x298618283c1102e 0x298653083c112c5 0x2e6c49483ab172d)) (q (w 0x19b433c89b10e8e 0x7ac5f182be9737 0x23d439283ab067e 0x2f0c4ea4bc7862a) (w 0x29ac1e484b500ee 0x2e6e5308b9b178e 0xeac5e3c0e51375 0x19b44d887471052))) (q (q (w 0xf2403b89d497c7 0x2f9e4d8893514d6 0x23d407283ab0681 0x2f0a5f4c315107a) (w 0x2fb65358beb896a 0xe0c5f18be717d2 0x7141f48a611736 0xeac39b8be49737)) (q (w 0x1f9c40b89b10e4a 0xc545308b9b0fde 0xc145f64b9b860a 0x231c3f188db1362) (w 0x26d435a4b9b9736 0x239c39283ab060a 0x29845cd84a10936 0x2e6e1e0886094c3)))) (q (q (q (w 0x26625f1c3ab108d 0x2f963a486c30e4a 0x148c269865b0cf2 0xa445d7884697d3) (w 0x2f8c19f81eb057e 0x2f8c18a8be9060a 0x1bb25cdcb9b109e 0x2e6c42241e383c6)) (q (w 0xe143ac899f14c2 0x1d64451499f8b0a 0x2e6e44583c114c3 0x2f925f4ca13133e) (w 0x1ad25f2c65b0cd2 0x29ac5f6c30f096a 0x228c34a8be517df 0x2fa444483ab0eb2))) (q (q (w 0x148c3ed888b09a6 0x223c4d883851122 0x1614509899f112a 0xe16509899f1082) (w 0x1ad22c2c0e51661 0x2f96241899f891e 0x2fa63ac83c71301 0x2fc61c28b710ec6)) (q (w 0x2fce40d8201106d 0xafa5f5cbeb171d 0x2fac5d54bf583d6 0x23fc47c89b10fd6) (w 0x58a4d8cbf1070a 0x2e3c5d54beb80d2 0xc1c3f588ff070a 0x194c16149b19362))))) (q (q (q (q (w 0x2fde03b84b50d6a 0x1f9c3a38ac70cda 0x2b1a5fcc3bb11ce 0x205c1dd8be717ee) (w 0x1d6432d8963078e 0xeac39283c70e92 0x4c42814be797f2 0x26c41828be697ef)) (q (w 0x21244d8c38517e2 0x2fc63ac886097cf 0x149c2c24bf9878e 0x123c24882c28b0b) (w 0x26c45fc8be697f7 0xf1c53049b1870a 0x1244014808297cf 0x2e160318b8502c6))) (q (q (w 0xe144d88be71115 0x1dc43c943859426 0x7a20b4c1690002 0x1944f747718542) (w 0xc1c17a80a08f27 0x27be36483429363 0x1b242ef4a138bbe 0x2fe633f82c297cf)) (q (w 0x7a25fec6e10c15 0x3941a04bff8b96 0x2ee05d8a3e9803 0x110a51fc4010bc9) (w 0xa8415f4c038802 0x301e122826e980b 0xa12604c4010889 0x1db40004c0b80b6)))) (q (q (q (w 0x1b6c36785f48edb 0x454a878e981b 0x1e1e3c3808c8f1f 0x2a5625d811b09e9) (w 0x303e38a84370c11 0x2a4a608c5bf0bf9 0x5fc5614a93893e 0x55602081549587)) (q (w 0x10ea038c04100e1 0x128434f443b87ea 0x10e61fa84388d3f 0x169221ec3f50879) (w 0x127c2d345a5893e 0x16ae24f85aa8b4f 0x270a2e9c3f90ba5 0xfcc21449c387f2))) (q (q (w 0x109e1f984268853 0x1342211c3f30845 0x127c2d444d187ee 0x263e5e4898e8b53) (w 0x982132c04504c9 0x1141314261808a 0x279e16b89e684c7 0x4e209ec0430279)) (q (w 0x10c09f41398086 0x12de24d84b6827f 0x1aa036c04100d9 0x104037406b8082) (w 0x10961f9842480df 0x295a501c6f91405 0x1bd455f4a578656 0x2da62508b68957f))))))) (q (q (q (q (q (q (w 0x277a5b1c63316c5 0xec09149df8dee 0x49601d81248247 0x10c2253c493094d) (w 0xfc2194431807e 0x10d601f84348867 0x15a02ac03900a9 0xfac20540578072)) (q (w 0x103e1f5840e8817 0x1a3a2cbc4970b2d 0xfac206468f8932 0x1a4624c8690881b) (w 0x482125c03d0495 0xf412641218076 0x28360348a0c849b 0x2a22516c6371459))) (q (q (w 0xcac52d4a89863a 0x2a6630b8a9894b7 0x139256dc67315b5 0x239c3a344e587e6) (w 0x17c631785f08e8f 0x191a5b0c63d16c1 0xfe44d446478e2a 0x2a562898a949353)) (q (w 0x27224fac03913e9 0xfe450c49c98c36 0x29b61f98a6c9433 0x2b5a58ec5111639) (w 0xec59b4ad78012 0x271600889c4966f 0x2eb2470cb7d11c1 0x1c2454b4bad893e)))) (q (q (q (w 0x1dd63ba8000952f 0x232000c7770001 0x1e0404647778f0a 0x2363c4808c8f03) (w 0x1e02233c7b508cd 0x1f3c3b647818f9a 0x1e163e787b08edb 0x1dd23c4c7cb0f59)) (q (w 0x1ef400047758f8a 0x2363de808c8003 0x52233c7bd08cd 0xfcc00a43f987f2) (w 0x11ae235801487e7 0x521fbc3f70029 0x11d400a43f587ea 0x1eb648b801488eb))) (q (q (w 0x523d8c9190029 0x223c00a47b59222 0x1f1643780148f7b 0x523e5c9350029) (w 0x213400a47cd9252 0x213649680148f9f 0x52437c9210029 0x23e400a488f915a)) (q (w 0x231e4638014915b 0x52414c8290029 0x249400a48f99262 0x46008847a802b) (w 0x11ea004c00908f5 0x1fbc23d40138026 0x10c61f6843088f7 0x10d2219c3ed0865))))) (q (q (q (q (w 0x1254218443587da 0x10ce24a84328863 0x1ec221ac4950869 0x127421d47b18ff6) (w 0x10e624e84388877 0x279a21ec49d0879 0x11c1fa47ef808a 0x1eb63fc87ac87eb)) (q (w 0x139223dc7fb08f5 0x1fcc3da44e58062 0x1ef63ed87bc8f6b 0x1f2a3e2c7d70f89) (w 0x202c3e647cb902e 0x1f3e3ea87ce8f9b 0x21ba3eac80f1099 0x1ffc48e47db9006))) (q (q (w 0x1ffe3ef888e8ff7 0x231a426c7eb1159 0x1f44414486f8fc6 0x223e40988f89053) (w 0x271200ac8070029 0x239c28448ad8016 0x231e1e489a28a13 0x19e400980090469)) (q (w 0x23e616182bd0cda 0x11d2488c0110ff5 0x1b6c308417582ea 0xcdc1d0460d8c1a) (w 0x5d639f847502ea 0x216a48bc31506c1 0xe8248cc83f0402 0x1cfc0ba891d866a)))) (q (q (q (w 0x1bd42fa41758aaa 0x24962e186cc9243 0x2902494c5c10d99 0x16c060492d8606) (w 0x2be412f87ca9263 0xc6c3b949358dfe 0x12cc06049a38632 0xcd423a49c580ca)) (q (w 0x172437649e7866e 0x1c5421d4bc98dea 0x20aa609c5030a0a 0x24fa60ac52b0a52) (w 0x305660a88350a5a 0x305e41e852d128d 0x306649c852912a5 0x306e34e85cd0cb1))) (q (q (w 0xa1a60ec4b50d71 0xaf20abc28902ae 0x189443d4c1f80ee 0x1a743044c2192f6) (w 0x1c1c1af4c238e1e 0x309e0fe8272984b 0x17cc2f7848b0849 0x30ae1d288469853)) (q (w 0x1e2c21a4c2d9082 0x7b4137478b892a 0x100c26f4c2f847a 0x90411e8b369863) (w 0x244600989109867 0x30d600980110f9d 0x30de00980111429 0x30e600980111051)))))) (q (q (q (q (q (w 0xc745448c3306bd 0x4c3de4c3b8e0e 0x1e8414c4c3d8022 0x189c60442998002) (w 0x133400983f68f43 0x140c28280470996 0xcb407883509813 0x3106195888e987f)) (q (w 0x213252ac32b14a9 0x310e00980110012 0x4c00880090ffd 0x311e25f84da988b) (w 0x30f2624c0110f99 0x225433d8c3d8012 0x3136025826e9897 0x53c0a4804f166d))) (q (q (w 0x163c2c88a08989f 0x16460048c368b1f 0x30de31384011609 0x91430d85bf0bfd) (w 0x10042f04c518e16 0x3156193834e98a7 0x98a570c22d15c1 0x16a4280426385ba)) (q (w 0x444374c57826e 0x316646680130012 0x316e06c81110295 0x7ac11d835306de) (w 0x3176193827304e2 0x271a622c8b31889 0x186c2ef4c5f8cb6 0x315c2834c618b7e)))) (q (q (q (w 0xec01c814a98af 0x319625586b898c7 0x30d25e6c1f91799 0x184c4ad4c358012) (w 0x310e47f8c4298cf 0x31a61f483c505e5 0x2442635c58b09e9 0x8ec30549118012)) (q (w 0x31b62ef826d0b7a 0x2a82637c4bd09b5 0x443e24c71878a 0x2d1a639c0090026) (w 0x89c1a64c7581ca 0x31ce43a8c7298ef 0x7c42e18bb70d99 0x1e5c0d64c798646))) (q (q (w 0x69c0c981488f2f 0x31f63b6879e98f7 0x31fe1fb83f90dd9 0xe2a640c04b029d) (w 0x320e1aa834d064e 0x3216193837106a1 0x9ba643c5c50bfd 0x8a44bd4c8980a6)) (q (w 0x40c4144c8b9136 0x2ba40094c8d81e2 0x1ccc61c4ae9842a 0x53a61cc82f0e62) (w 0xd3a647c04f0352 0x177a648c32706e2 0x8045094c9383e2 0x325e38288a4992b))))) (q (q (q (q (w 0x311264cc3171801 0x216a64dc7310e66 0x19d444e4c9d8cea 0x2a463818a90993f) (w 0x19ec00980091891 0xbac1394c4992ae 0x312633a8c489943 0x1cc441780091871)) (q (w 0x252c4884c398e66 0x24008888e9223 0x9c2651c95f0026 0x2612652c27303a6) (w 0x172c2fa4ca78dee 0xd7c61983609953 0xdc463883e89957 0x32b626586ec98e3))) (q (q (w 0x255449388091411 0x324e2e18c92995f 0xe62568cad10fc1 0xfac26c4cb1831e) (w 0xcb44374cb387de 0x6360c68398996b 0x5265bc053088d 0x32e642c80f10206)) (q (w 0x111265dc52d1275 0x12f426c4cbd80a6 0xbbe3d182ee997f 0x1e8e1d383ab1151) (w 0x330620482031609 0x330e37b8229069d 0x33161a681eb0bc9 0x1c5c2e7825f0c15)))) (q (q (q (w 0x33262ce8b76998f 0x332e3e9884b1411 0x33363d985c30ee5 0x333e07881030f59) (w 0x334634a87370ead 0xd82669c6c70bfd 0x2b9a66ac31d022e 0xb2c1364ae7863a)) (q (w 0x12fc3664cd7859a 0x2492192c32519b3 0x3c43fd49258646 0xc0c5354cdb8206) (w 0x17044e34cdd87d2 0xc0e18189cc99bf 0x1f52670c5c713bd 0x25c2671c85d01e2))) (q (q (w 0x1aba672c93f086e 0x104c0084ce78896 0x114c349802707e6 0x97c304845b155a) (w 0x12bc29a8ad3086e 0x258c4a389790b8e 0x1c0c57c8b0d102e 0x1642674c6fd0dfe)) (q (w 0x136a675c6770cd2 0x3c41aa4ced8a42 0x28be2898a2e99df 0x33c609a84cd1499) (w 0x33ce42781030f69 0x33d6422810310dd 0x338e42e810319c5 0x8a467bc22d0f79))))))))) (q (q (q (q (q (q (q (q (w 0xd441a6832d0656 0x33ee2e589de99f3 0x177467ec6c709b1 0x3406200862719ff) (w 0x982681c22917bd 0x198c4e34d0585be 0x342634585fa9a0f 0x342e36986e709dd)) (q (w 0x17ca686c59d1341 0x343e37a84171a16 0x2e0e18384ad1705 0x2b3a688c11b06c9) (w 0xc843b64d1383fa 0x4544e04d15863e 0xccc1f941158232 0x130c4db4d178662))) (q (q (w 0xdd41b744c18982 0x197c66f4d19864e 0x346e257845c99bf 0x178268ec1950271) (w 0x27be10089ef0402 0x43268fc3fb08a9 0x86c4fc4d21805e 0x2aa61868aa893f3)) (q (w 0xd0a691c1e10551 0xb5c6914d258416 0x1db43d584309a47 0x1af425d84bf0bfe) (w 0x34a63c881229a4f 0x34ae461872511b1 0x13ba696c42107e5 0x88c5a64d2f8a7e)))) (q (q (q (w 0x34ce2e3860e9a63 0x2cfc196832b1a59 0x8ac23b4d2d86a6 0x34243ab4d35842e) (w 0x8841088a149a13 0x29b437085ec9a6f 0x17da69cc6750e9a 0x266269dc421005e)) (q (w 0x12ec26988e30a1e 0x27be07289ee9333 0x344a69ec27f0469 0x1cc43a64d1385d2) (w 0x35060e085889a7f 0x10926a1c7790f51 0x1af46554d458066 0x8046304d478d96))) (q (q (w 0x352620c8aa498c3 0x3fc277802702bd 0x35362e686ec9a97 0x140a6a7c6c70bf5) (w 0x12468f4d518222 0x12ec2794d1f8bc2 0x35166a285ec9aa7 0x2d426aac21b149d)) (q (w 0x4e25a8c5030346 0x141c28081a10192 0x1b9c36d8b068343 0x356606281209aaf) (w 0xab26adc23b0c01 0x357616382bd0ca2 0xa2a6afc21d00f6 0x27ba6b0c023005e))))) (q (q (q (q (w 0x7045634d638802 0x359e5f3833e9acb 0x13da5b9c56d16e5 0x162c6844d69885e) (w 0x35ae36e84ee9a13 0x35b62e385cb04c9 0x1db26b7c67f0b21 0x2dea6b8c0dd01c6)) (q (w 0x35ce385811b085e 0x35d632e81f1136d 0x9826bbc6cb09ed 0x18442e78d7985ba) (w 0x1e0a6bdc69716a6 0xcb450a4d7d9a2a 0x67c09c4d7f8656 0x16742808503099a))) (q (q (w 0x13dc36583629b03 0x1c2c08d8519085e 0x90411e89c09b07 0x361618086b09383) (w 0x278a6c3c6631111 0x27a41f44d89967a 0x23b447387e70792 0x23d43b288dd0ec6)) (q (w 0x239c3f38ab50eb2 0x1d9446e875911ea 0x36362918d009b17 0x23c26c7c6c30e91) (w 0x3634477862b1b12 0xdc41be88c310d2 0x36266c5876511ba 0x1d946c48385114d)))) (q (q (q (w 0x1d1e34a87469b13 0x35be4738bc31add 0x1ad46b78d071111 0x1d8c476859b0eaa) (w 0x208a6c5c75911ea 0x16ec28485411a22 0x230c4f482451b16 0x1c042df83c70792)) (q (w 0x18dc43488f111de 0x238c31e84af0e8a 0x1f9c30a8ab51b12 0x23743b188ed11ce) (w 0x14263ac88f50eca 0x1d8c47687470d6d 0x1f9c5d2875911ea 0x23743b188ed11ce))) (q (q (w 0x14243ac88f50eca 0x1d1e21784f28a13 0x2e962df8d0710d1 0x239c3f38ab50a11) (w 0x1d6447a876511ba 0x12bc5df85ba8a13 0x167429789a10876 0x18f45d24d898e22)) (q (w 0x238447788890c2a 0x2eb455086691ade 0x16442dd86950b42 0x23d42b68561177e) (w 0x239c3b288dd0eb2 0x1424474853b0fce 0x2e963b188ed095e 0x1ad25d6c8e719d5)))))) (q (q (q (q (q (w 0x1f9c2b08bad156a 0x1b145954ceb91ce 0x16ec29e87491046 0x29ac46189e9096a) (w 0x239c3f383c70792 0x1d9446e876311da 0x1424474875911ea 0x162c6c784f28d8b)) (q (w 0x10bc28b87010d8a 0x36244758ba511c6 0x23d428488e90bf2 0x23b43b288dd0eb2) (w 0x1b163f388e70ec6 0x1b2420289c106bd 0x177c2f2811d023e 0x167447585171322))) (q (q (w 0x1f9446f88e50b16 0x2dcc3ab4ba58e0a 0x21a444481fd174a 0x18cc4778d6f11c6) (w 0x33ac35a87450c2a 0x28c25a8ab70ac2 0xf2c53588c31542 0x23c434b870f078e)) (q (w 0x1f9c28488e90d8a 0x23743b188ed11ce 0x14263ac88f50eca 0x239c2b685610b21) (w 0x23bc66e8d868d8b 0x2654434863906fa 0x1b144748385114e 0x1a2c34a869711e2)))) (q (q (q (w 0x307438286b50c2a 0x230c55089e9096a 0xf1c1e583c914d6 0x196c46e88e70fce) (w 0x1f9e12286008d8b 0x1d6447a86c50a11 0x14263b2876311da 0x1a5c38781a30ead)) (q (w 0x265637a8a828d8b 0x2dd2541c59d0ead 0x1bbc3a64ab78c56 0x2dd60de89b296e7) (w 0x2a7a5d2c63d17ad 0x34e254fc7450d8a 0x12342124bd78dde 0x17bc163802d0dea))) (q (q (w 0x171c33c821f0be2 0x2b4c6828c0e8be3 0x12440404c1d8b8e 0x6c40504cdd8312) (w 0x33ae2168d528363 0x35be34985cd0c15 0x361e185837d050d 0x362634985cd181d)) (q (w 0x33820d8c1c10361 0x1bbc2f64ce18c56 0x18ac6c6c5c71b17 0xcfc36485e09b1f) (w 0xb2c16485fc9b23 0x58c0ca815e9b27 0xdec0968160832b 0x365e21b8d0c9b2b))))) (q (q (q (q (w 0x102a528c37b14a1 0x2a7a205c76b0f4e 0x1cbc3628aa10792 0x27964f287448f4f) (w 0x4c438c85331409 0x286e0948a1a9b33 0x33326cdc309158d 0x1b1c2ee4ccd8b82)) (q (w 0x36c1a14d9d89ba 0x27ca06dc2010636 0x19b460249f38df2 0x11ec19c8c7e980b) (w 0x219a19cc0110012 0x42a6cfc88703f2 0xce26d0c0110012 0x14dc09c43398026))) (q (q (w 0x1674388850b0a02 0x4c1fb83f50fb6 0x288a6d1c47b0022 0x28da511c32d06fe) (w 0x142a51bc6f70432 0x127c25087111746 0x1c446564ba3893a 0x27c1ef4da58e72)) (q (w 0xb740f44da7813a 0x10dc3084da985b2 0x30d2308c7150c6a 0xfd4307485390a6) (w 0x30d62e382250426 0xa2a587c333161d 0x8d26d5c287016e 0x358a6d6c005001e)))) (q (q (q (w 0xcc41fa4d638c4e 0x36c6013842a9b5f 0x36ce0ae802302c1 0x184a6dac06f02c1) (w 0x17d26dbc5cd0d26 0x19d4536874d0dc2 0x19c1474a6d8dde 0x36ee034828e9b73)) (q (w 0x1d5a6dec64b0d3d 0xa3224fc4a1093e 0x11626dfc041008a 0x122c2154dc1886e) (w 0x88c5294dc388ae 0x1f34078885a94a7 0x28e61958a389b8b 0x371e10882210f95))) (q (q (w 0x2b1a6e4c225051d 0x36fe6df828d00ce 0x22126e5c1f30ee5 0x22826e6c3ab075a) (w 0x37366e688bf0752 0x13da6e7c25906dd 0x8741474cd399a6 0x374e17f805b1ba3)) (q (w 0x375614380250519 0x375e021804506dd 0x37662778489084d 0x376e3ab81a30b4d) (w 0x6c26eec0730311 0x37126efc3e90792 0x1ac26e2c85b0206 0xc42124de18cb6))))))) (q (q (q (q (q (q (w 0x37960cf836e9bc7 0x379e1ff8405136d 0x2ca26f4c4a50891 0x142a594c6190b7e) (w 0x19226f5c4cd026a 0x171c1324ded852e 0xc414785f305a2 0x37be00380231ac2)) (q (w 0xa2a6f8c6eb0a01 0x10e26f9cdab00da 0x375c09d4439808e 0x37d61fd84428277) (w 0x1cc46fbc66f0e99 0x34ce3178d329bf3 0x36fa6fdcd41158d 0x1e326dfc2590c6a))) (q (q (w 0x366c6df478d8c76 0x302e10e8c0a9b7f 0x34ca6fec40109b9 0x13da6ffc2590e2e) (w 0x76c1544d4f9a9e 0x177a700c3bd0742 0x1f2a701c5bf0c32 0x38164b180130022)) (q (w 0x381e202820b0bc1 0x38262b0856d0025 0x1d32705c2451b05 0x105c2774e0d8ce6) (w 0x384605c806a9c1f 0xd4a709c2a30741 0x385e07e8e158442 0x314e2df861918a5)))) (q (q (q (w 0x16aa0bec17d14bd 0x12c6be4a5f8a9e 0x247024d7d809e 0x11c21d4e0592c6) (w 0x10f6023843c8877 0x16426bfc3291afd 0x225461e459191ce 0x308e2e68c22987b)) (q (w 0x327a60dc7371835 0x3e46464c9f8cfa 0x336e0838cda991b 0x36226c7c6751b1d) (w 0x1c646f54d898c62 0x2c3e38c8b0e9bd7 0x312a49ac9351619 0xfc3c54c4b8cfa))) (q (q (w 0x2a462888a908f17 0x33ba58dc6771635 0x1bdc67c4cef865a 0x2c4e2e38b1299f3) (w 0x2a0a583c719160d 0x18645844a838e22 0x302e17f8c0a9613 0x3072456c0051159)) (q (w 0x143c6b94c1d8c5a 0x30d63178c349ae7 0x2b5a54ec5391539 0x375c51e478d8f1a) (w 0x2b5e38c8c56947b 0x34b262bc8511995 0xfbc2604ccb8dea 0x34b60038d5e8983))))) (q (q (q (q (w 0x102a6afc70f1af5 0x18ac2f8440b87d6 0x35ee1bb8dfa8be3 0x353a6dfc3771b7d) (w 0x125c2c74d4f8e12 0x45601d81148b1f 0x351a688c70d1a21 0xf44e04d4787de)) (q (w 0x264638689909383 0x35f26f3c3eb1bcd 0x1b1c6934d7d8072 0x1274250860c9a4f) (w 0x114023860c9bf7 0x1cdc39c85909c33 0x1c6454e4e1b8e76 0x17c618085f0953b))) (q (q (w 0xd421f7c3ef1a4d 0x562693c0f906fe 0x17b270ec38300c6 0x196270fc6f51a16) (w 0x3886151866d0d26 0x388e33f866d1945 0x80c17682e7166d 0xd945658271063e)) (q (w 0x914385805313c6 0x389634d86b085cf 0x2d92613c627184d 0x2d9619a85cf041e) (w 0x389e10a8227111d 0x38a633b86691945 0x173c1e383c904c1 0x38ae387860d0c12)))) (q (q (q (w 0x492716c61b1a0d 0x2ed2092c7870f22 0x2dc5c44bb5899a 0x2e2602083e905a6) (w 0x15ac16182a318b1 0x19f4182807b0afe 0x38c6335874c9c5f 0x3162719c3bf1541)) (q (w 0x15fc2b58e358cd6 0x38e6379874d1c6f 0x271411884230069 0x208402c80f716ea) (w 0x233452080730b0a 0x235410388cf0fc6 0x5f271dc8a5110e 0x38cc71d417d8382))) (q (q (w 0x1b5c37886ef02fa 0x38e471b874d0afe 0x1f8c46687351c5e 0x6240cd817a82fb) (w 0xb1c14e802f0362 0x29ec182807b0586 0x31643988e39114a 0x1f8c466857f0ad6)) (q (w 0x5f671b817d000a 0xaf2717c76311a5 0xe1446c4e338536 0x233c163867d1c77) (w 0x40c082802f114a 0x38f6182818707c2 0x161213fc27f0d61 0x22944108e3f83d6)))))) (q (q (q (q (q (w 0x3ac07880f3119e 0xb0c16381db10de 0x38f671e8305030e 0x2362720c3e10709) (w 0x1594469867d0ec6 0x38f4247866d18b2 0xe840ee82369c7b 0x5d462c873d0cd2)) (q (w 0x38dc46c83451186 0x7ac45287e3091e 0x77419b886e82eb 0x233a721c73d0742) (w 0xd144614e45870a 0x5fc01781eb1c86 0x17b2721c8a501b2 0x15a462c4e4789d6))) (q (q (w 0x390c7228e498af6 0x43a721c8a507c2 0x8c411b8383001e 0x3164398874d0dde) (w 0x15f42b5857f07d2 0xbc0ba8e4311b2 0x38f40c2817f01b2 0x230c53d89bc821f)) (q (w 0x1d3436b83a102eb 0x316446a8731040e 0x15ac2bf8a6d1c6e 0x38f4443817f119a) (w 0x26f633485ee8463 0x8c61f082311c75 0xd1248ec73d1239 0x19a44904e3b840e)))) (q (q (q (w 0x24744618e3b11aa 0x392446c886f0ba2 0x15f408280f309d6 0x3640878231119e) (w 0x229471e888702fe 0x367c06c8344821f 0x29040ba4231914a 0x43c185830f1b3e)) (q (w 0x38f43f188cd114a 0x5d63988c58821f 0xd162b5857f1c72 0x1cdc6cfc75911b5) (w 0x1a544da86589c73 0x34ac1d68e391b3e 0x23642e8891d1186 0x23642b28e2e9c73))) (q (q (w 0x3162721c10f068a 0x15d47174e399c72 0xd1446c8e431c72 0x43c08180f110de) (w 0x43e71e888702fe 0x160271cc2d90555 0x11e4328865317de 0x2fbe1e08e3908de)) (q (w 0x41c1a288d91b3e 0x43c71e87e3119a 0x147c1038b309c87 0x15dc37788d311aa) (w 0x13b44678e4111b2 0x229471e888701b2 0x5d43a64e459c86 0x5d62b5857f1c6e))))) (q (q (q (q (w 0x39262b2857518b1 0x39140ba8d9f11b1 0x18e42768e469c8b 0x38ec1188bef11aa) (w 0x230c44380d90e86 0x19543288e43114a 0x23343f183c11c72 0x43e0878e3d1c8a)) (q (w 0x234c467851f16d9 0x43c46c85770afa 0x229472283c114f6 0x43e06c8e3d1c86) (w 0x2cc0c481650725 0x2a8446186b5062e 0xa440d183c114d6 0xf243ab86590362))) (q (q (w 0x5963f188cd0d2a 0x43c0b2875f11b5 0x1b4c1a288a51c6e 0x15fc62c86d10d9e) (w 0x15dc46981750ad6 0x194c1d0410f91b2 0x271425981810d6a 0xc0c69e86b082cb)) (q (w 0xa845358aa113c2 0xf0432c81a314f6 0x236c34a83c90eae 0x234c3f188cd0ebe) (w 0x5f436886cf0da6 0x22940ba86ef021e 0x38dc2b58c59068a 0x43e46c85770afe)))) (q (q (q (w 0x1d220bac8d30ec6 0x2ad41f4417d8cc6 0xd1604687c68463 0x6ae0d5804f0299) (w 0xb1a1c9c32b1969 0xeb43a444ed80f6 0x196c33688870f8f 0x29ac4618d2b17da)) (q (w 0x1f8c46683c10d2a 0x5d4724810f0e86 0xd52087c10f1b3e 0x38bc46c41758432) (w 0x29ee103834693c3 0x2ad620085231b39 0xa9448e4bed8c46 0x32d611489f297df))) (q (q (w 0x121635b84850d61 0x364695c1eb0699 0x9363cf824c9a7b 0x33023cfc0dd188d) (w 0x39426d4d9f81c6 0x1cfc4f38a749c5f 0x1445a149e782e6 0x29d6247874c80a3)) (q (w 0x4a5a1c3b1068d 0x8544f94e378d0a 0xb0c33f88f89c73 0x1a1c339801291f3) (w 0x36a40cd80a09c77 0x1f400985d1123a 0xcd41078b67183e 0xa7c006800713ce)))))))) (q (q (q (q (q (q (q (w 0xb8415d86589c7b 0x66c54383dd1b52 0x29e42e8891d0e7a 0x1f403b80131482) (w 0x3400389e7066a 0xc5459542bb853e 0x38de3388e369b53 0x279c48e857b0025)) (q (w 0x390e14f800d000e 0x2bae10b868515d5 0x279c4d88e3d11f1 0x66c15d800d000e) (w 0x38f619a829f0742 0x391610b8e370589 0x38e4721839f1c79 0x7ac2ef439f866a))) (q (q (w 0xb0c15e865b1c73 0x2d961298b649c87 0x2362723c3b11189 0x392645f8985166a) (w 0x39c06f878f1ab1 0x85439a8e3c8f1f 0x356614f82bb058a 0x392405d80d90311)) (q (w 0x22044d8816d079e 0xb0c10a820f1ab2 0xa7c15d8e45058a 0x3566006800713ce) (w 0x279c6ac8e3b1c45 0x1db26acc00d000e 0xd7a659ccb301be 0x1aa724c6c90d76)))) (q (q (q (w 0x10044a24e4b816e 0xaf410a88f89c9b 0xa7c4968b650576 0x393e006800713ce) (w 0x2d0c728c3851201 0x2ec0f5818901b2 0x4c0b6867f058a 0x38f447c873d1362)) (q (w 0xa7c006800713ce 0xcec6ac839f0576 0xd721cfce4f16ca 0x233a1aec3650d7e) (w 0x3e41a64365959e 0x279c336801296cb 0xb0a729c00d000e 0x24740b68e531362))) (q (q (w 0x279c14f82bb0026 0x260248ec00d000e 0x2312729c9050eba 0x1d9c4838909159e) (w 0x38f439d85751ca6 0xaec72281eb042a 0x356400389e7053e 0x279e00682e3123a)) (q (w 0x279c71ec67f0589 0x279e48e829f0576 0x247414f82bb17f1 0x26c45fc49e793ce) (w 0x394e14f8bf89c8b 0xc1c53c875d1105 0x24744f38e5310d6 0x279e00682bb1ab2))))) (q (q (q (q (w 0xaec4f3820f1c79 0x2fe24f3c91d053e 0xa7c15d89e7125a 0x20da4f3c91d001a) (w 0x39125fcc96901ca 0xaec48e89e7079e 0x38f24f3c00d053e 0x1d744604e3d842a)) (q (w 0x356448e8e3d1152 0xe7c727829f0576 0xf54722439f93ce 0xa7c15d891d073e) (w 0x1bcc51c42bb801a 0x15ac009439f86fa 0xc5c5d7491d8afe 0x2e525d7c95f0756))) (q (q (w 0x2d34510863d02aa 0x4320aacd8706fa 0x254c1f481c50396 0xd3c1a686f90ec6) (w 0x309618e8c249ab3 0x9145d18d11129d 0x30944b18875119a 0x20bc09c88cd048a)) (q (w 0x2746ac837f06e2 0x2ebc459815510ea 0x1d644b14baf92be 0x256c309870f1a23) (w 0xae43b288ff175e 0x7940ed81e103ce 0xab4155800f000e 0x27c23984a111ce)))) (q (q (q (w 0xae64af8291093a 0xd8a5d7c70f093d 0x34426acc3210226 0x1d9447f4e3d8782) (w 0x257c15c8e3d1c8b 0x18e41858b7c8573 0x35a63658d689c7b 0x2cac08d851b1272)) (q (w 0x2e8c140894f08ae 0x20bc09c83dd16fa 0xd3c1b98381119a 0x81c1fd88b30de6) (w 0x1c0430b8a990bba 0x196c24e809f013a 0x128450585bf001e 0x81c54c42818936))) (q (q (w 0x2cac08d8d689c9f 0xf742968ba3129e 0xe04466882f0272 0x1bcc1a7839f06e6) (w 0x24e43808e4f1166 0x27c04e82810c7a 0x37ea140c00f0cb6 0xa044ad8ba38c66)) (q (w 0x252c2be88528503 0x18c449c85e50802 0x7f4238847308d2 0x2a644ad4d698c2a) (w 0x7f432d8d691ca7 0x37ec7294d6990ea 0xa0443a81fd1ad2 0x15dc42942818cb6)))))) (q (q (q (q (q (w 0x7940ed82809ad3 0x312c62482a91a46 0x27c23982b90cfa 0x81c2ef41e588e2) (w 0x27456183548503 0xca41d08e390de6 0x16fc30b82811166 0xd3a154c65b0e6a)) (q (w 0xa0215cc37d1c72 0x127c6d34d238b7e 0x22cc15c86df064e 0x1ec215cc5bf1a46) (w 0x8841b787b18192 0xdf41a783511b4e 0xa044594da7873e 0x1b9436c872f1b4e))) (q (q (w 0x22ca140c5bf0572 0x185414086f31a46 0x196c24d84a11416 0xf6a140cba312b6) (w 0x348e04f809d06b2 0x2a626d3c713093d 0xdcc1a74e3983d6 0x2a640f582071166)) (q (w 0x1ec272ac6df0d9e 0x28e41a7836f005e 0x1bcc1b9832706a2 0x395e397849e8f63) (w 0x39543d88e4f1165 0x1ec65d1895b0cb6 0xa043d88d231199 0x11c42398c490552)))) (q (q (q (w 0xa065d1895b03ca 0x361a3d8ce3d1c89 0x257a691c6390446 0x11cc23486890f62) (w 0x256a140c8950502 0x369c38783db0552 0x2744b189931cae 0x9e45be409d813e)) (q (w 0x1d8404e427984f6 0x11cc23485d50d12 0x38a204ec3e1112a 0x2744ab8c490eca) (w 0x2760f2847108e6 0x1bcc1a786e50571 0xc5c1d4833e84f7 0x22cc3d8c2070573))) (q (q (w 0x256c15488e704f6 0x1a2430a863304ee 0xc2c71e86b712ae 0x128413c809d11fe) (w 0x196c239849b08d2 0x276140889503ca 0x7964ad82591199 0xd8a04ec09d10e9)) (q (w 0x1c140f2427b818a 0x28e413241e58e02 0x2c244a586f918aa 0x256c13b8279013e) (w 0x1adc31e89390c66 0x9e618084a10936 0x79411d8b9f1199 0xa061e3896283cb))))) (q (q (q (q (w 0xaa63b2875911fe 0x196c13c88b303ca 0x11c433e8e2310ea 0x79604e867912ae) (w 0xf841c285711295 0x11a4429876312a6 0x554459847108e6 0x256c71c88751c8a)) (q (w 0x21d432d81e51746 0x255c238867d1c46 0x2e9a04ec09d0cf2 0x239c1e388cd063a) (w 0x1d644b18ab70782 0x2df20aac267093a 0x19d44af81550622 0x99c04f80950cf2))) (q (q (w 0x6646fd4155813a 0x257c33e83108333 0x128447f87650d6e 0x99c04f80950936) (w 0x18940cc4095813a 0x22540fe8e5312ae 0x128435b82e3060a 0x27e4ab865b0936)) (q (w 0x2520ccc2451849 0x25604e8155013e 0xf045d3831d11cd 0x99c688809f919a) (w 0x1b8411d861282ab 0x239c24f831d06be 0x1d644b183c10e1e 0x1c1424e84a102aa)))) (q (q (q (w 0x2744af82a9119a 0x7963888d8082ab 0x9e672b870f013d 0x254a24fc1fd1ca5) (w 0x252c2b78b7d8ebe 0x18c449c85e50802 0x258c0fe8615093e 0x28fc2b7894a893f)) (q (w 0x18c47294ba392ae 0x258c5be8ba31272 0x7f430a826704f2 0x36644a7427992ae) (w 0x11042c7882f09e6 0x9bc17282eb00a6 0xffc309823b04da 0x271c2f285bd0d8e))) (q (q (w 0x12844a98c1919be 0x1c5c48a87f7093a 0x24e437f8a3f1296 0x256c3188d6903fa) (w 0x9e41e389631392 0x11cc23481551896 0x185404e865b08e2 0x309a0aac957012a)) (q (w 0x1c3c24f427980a6 0x271c11d85bd0c26 0x1a2454c895b04da 0x11a425082af05d2) (w 0x185432d849d08e6 0x1d9471143ff92ae 0x55447f84710cfa 0x22540fe83fe893f))))))) (q (q (q (q (q (q (w 0x255c0aa88ff093e 0x258a0aac095013a 0x1d64154809f813e 0x18ac4af876511fe) (w 0x99c04a81550cea 0x1be46424095813a 0x254c3af8280813b 0xa061e38d1082ab)) (q (w 0x1bcc6488d211909 0xffe6b4895e8553 0x11c423984690502 0x127e083809c8503) (w 0x55647f828102a9 0x2b0449c8053105d 0x7e44ab88b30c6e 0x9b413881eb03fa))) (q (q (w 0xc1444a82e30c2a 0x163e3318a988503 0xa061408c2511cd 0x25472b86cf140d) (w 0x1b8436c86128fef 0x2e2a417c49d0942 0x256c417874d0da6 0x258c140823b048a)) (q (w 0x1d8c4af86b50fee 0x25424e849b0942 0x1fde0aa88cd11fe 0x256c1228281013d) (w 0x27e46682670c56 0x2b3c4ad8baf1a21 0x233404f895703fa 0x27e182889505c6)))) (q (q (q (w 0x128411d824518cd 0x127636c86e1093a 0xa044b18b1f1c35 0x1c14234809f093a) (w 0x254c35a83ff119a 0x11a425081550fee 0x25423884730936 0x86c5a6409f91fe)) (q (w 0xa0610e84ec82ab 0xffe06c81eb1699 0x27c43a830b0d69 0x25424d84a111fe) (w 0x1276122835c813f 0x13b637b82291691 0x254a3fbc765013d 0x35a204fc09f0ed2))) (q (q (w 0x27c238847308d2 0xd4204fc7f712be 0x1aba234c32706ea 0x27c04a849b0942) (w 0x27e094836e812b 0x982238c6f91649 0x170c0eb447383c2 0x126e07e834c83af)) (q (w 0x86411684c907ed 0x170e07c84688943 0x2c523fbc9c106c5 0x1e74106482f8dee) (w 0x88424d40018002 0x1e763bc87ae841b 0x2bd200dc01b13e9 0x15e442948758802))))) (q (q (q (q (w 0x328a44ac57d0ace 0x25b442f857b0ad2 0x233c2be88449167 0x173471048cd91b2) (w 0x239e39e89891142 0x23fe64f86791141 0x245623c85671165 0x24e631884af08a5)) (q (w 0x252e4c18d631285 0x24f44b28d6312e5 0x173439e8e20929f 0x15662ac86ec92a7) (w 0x255e05c80bf0519 0x171c61a878d1be5 0x30d41ab495b8c5e 0x257e5a5898c86af))) (q (q (w 0x258e42f83b11091 0x298c48583b51115 0x2364386897693eb 0x6242aa817a9583) (w 0x228c1da898c8aab 0x2bd672388d8959f 0x18603084151b81 0x2820d9c0950365)) (q (w 0x25446340a1812a 0x231e04a8a40882b 0x29aa520c095150d 0x2544f44a6b812a) (w 0x27de04a89f693d3 0x2a824d4c0951351 0x2545624a87812a 0x28f604a8a3c9543)))) (q (q (q (w 0x2efa4d8c0951361 0x25453c4ac5812a 0x2c5604a8b8e94f3 0x2b1a05dc0950175) (w 0x2540094ac7812a 0x24b604a892c8027 0xbca592c0951811 0x25400842f3812a)) (q (w 0x2604a80088023 0x31c25a5c09518d1 0x2545744b7d812a 0x2aa604a8aa895d3) (w 0x1e9a5c5c09517ad 0x2540d847a7812a 0x2d4604a8b508363 0x359254fc095153d))) (q (q (w 0x25469c4b8f812a 0x2e9e04a8d7a9747 0xce24f2c09513c9 0x2546d14339812a) (w 0x2efe04a8da0975f 0x366a536c09514d9 0x2547044bd7812a 0x8c604a82309813)) (q (w 0x23e260cc0951bbd 0x25471b48f9812a 0x319e04a8e3a98ab 0x36fa17bc09505ed) (w 0x2545c44c69812a 0x279e04a89e69713 0x247215dc0950575 0x171c4ee4095812a)))))) (q (q (q (q (q (w 0xd9c306491d843e 0x15e462149dd8d2e 0x344639b8ca298e3 0x182a69cc52510e9) (w 0x128c35c4d658d2e 0x7641304d6985c6 0x171c10f85f29af7 0x15ac3398c729b03)) (q (w 0x36862b589109b37 0x26046d1c57710c1 0x259c2bb88549b4f 0x25ec584897c9b7f) (w 0x259c69c897a9b83 0x358c4b74d398d7a 0x25b26efc883130e 0x251a6b1c9851ac6))) (q (q (w 0x358c4a24ddf9bbe 0x11c2834d639102 0x345c6564dfb8086 0x171c58d841b1c0a) (w 0x362440b86ef1b1e 0x38263b48980995b 0x381270dc6ff121a 0x10dc6c489390822)) (q (w 0x10dc29a8aad0a6a 0x1bfc381897915f2 0x18944f74aad8dfa 0x24e465683fb130e) (w 0x10dc58686fd1326 0x1c0c4bc853515f2 0x257c1a049398dfe 0x25bc0728939195b)))) (q (q (q (w 0x24e637f86bf155a 0x15bc556c7651319 0x388637f8e1b121a 0x2e8e377862b1745) (w 0x377c0728cad15f2 0x386c49c8e2112de 0x24e637f86bf1106 0x1832656c4171b1d)) (q (w 0x15f442e4ddf86da 0x80454d88e29c43 0x38de464894107a2 0x1da471dc57d1091) (w 0x39162be88589c7b 0x1c047104e3d9c7a 0x29c419786ec9c8f 0xec41d18af511e6))) (q (q (w 0x394e00987b494e3 0x1da472ac7631215 0x25fc3b289049caf 0x38f671e8e571cb3) (w 0x220272dc63116a5 0x397e4358e5d8eca 0x398646783d111d1 0x398e4b28437156d)) (q (w 0x1da448080e519d9 0x23b2732ce3d0d7a 0x30041d18e6787a2 0x259c38288d30d7e) (w 0x39ae1d883409cd3 0x38f47328e691209 0x18c43574e3d9272 0x97c09d4e698d2e))))) (q (q (q (q (w 0x10b425184468277 0x1a5c3158ab70d5e 0x1d140128e4a9cdb 0x3240854e4b957e) (w 0x15c42778a290046 0x392c21e84c50b3a 0x12bc31b845d08a6 0x14ec085c6f5082e)) (q (w 0x398c4b54e4b92ca 0x42e72585350216 0x392e21c8ab712e9 0x1d5c2b7869712d5) (w 0x39be2ce872f1cc7 0x1a5c514836d0c15 0x131429785c70c56 0x39bc4b688d91312))) (q (q (w 0x42e0858e4b0b3a 0x39be381856f12c9 0x39bc731c59d1cc5 0x39be38086fd0e5e) (w 0x26244bb853b1b2d 0x1c0437e8e6f12da 0x15bc4a74d978e06 0x1bf43978e630e06)) (q (w 0x1cdc4594e638e02 0x26244bb86971506 0x1bf40858d971cc6 0x38f449c81410676) (w 0x42e38287030e02 0x25a26cbc9db12e5 0x1d940854e6393b6 0x4400487da8217)))) (q (q (q (w 0x1d5c734859b0cf6 0x1a5c2578cc71562 0x2ea44ba872f0c62 0x1c0c38086fd12ee) (w 0x39c62bb885c9cdf 0x1bf439787570d2e 0x38f449c859d0e02 0x2f4c34b8dde9ce7)) (q (w 0x23644c48631086e 0x39bc2ce85351ce6 0x24e471e87050e02 0x253e725894e9bbf) (w 0x1bbc739c6750e99 0x39b273bc72f1ceb 0x14c54187391c52 0x26244a286970c52))) (q (q (w 0x1c0c269894f1cee 0x1a5c4a54e6d8e02 0x39b46b1872f0eae 0x1bf46ef894f0b3a) (w 0x134c38187011272 0x39a24a5ce3d0216 0xec4600494f895e 0x42e35f810b1296)) (q (w 0x2dda4a5c5711091 0x242437e8b778e5e 0x1c0c481859d0e02 0x377e1c2890a9ac7) (w 0x42c4a589011ac6 0x42e38e8e3d1272 0x1cdc39c856d18e5 0x1c0443f86971506)))))))))) (q (q (q (q (w 0x24e4381810b10f2 0x2ddc440471d9c7a 0x1674380887f0dfa 0x38f449c870310f2) (w 0x1a5c54149398216 0x39473589389297 0x42c435871d10ee 0x18c4715410b8d7e)) (q (w 0x13ba38ec4370d2e 0x1bb249cca0518b6 0x15f44304c5b8b96 0x2632715c6ff1ac7) (w 0x26047158e3d8ec6 0x39ae37f896f0dfe 0x4400980090fa9 0x39e61e388449cdb))) (q (q (w 0x39ee2be87050216 0x39ec73ec3c711b1 0x39ee73587050216 0x39fe008801307e5) (w 0x3a06210841d08f6 0x234a73dc7631cf5 0x42c73d8e83878e 0x2ea273dce6b0e0a)) (q (w 0xf1c4674e85878e 0x39ac382810b1cf6 0x39ee004822e9cd7 0xcfa743c76312f9) (w 0x18944a04e898756 0x128c35a4e8b8c52 0x3a3e48c833e9d1b 0x2602748c76312d9)))) (q (q (q (w 0x39437f86bd19da 0x33b635e8cec9d27 0x3a564be871d12e1 0x3943828ced1d05) (w 0x33b60858e6b1d26 0x4400480130029 0x1bfc6d1898c9cd7 0x4400987da9d27)) (q (w 0x158c62c4e978012 0x1d5c1e388d70d3a 0x1bf42b98e850b3a 0x1c1473e87050e02) (w 0x3a662ba885e9cfb 0x1cbc39b87391946 0x42c6768e931cfa 0x3a4e29a85ba9cfb))) (w 0x218274dc38512dd 0x1bfc74d86ff0ae2 0x39f4676810b07c2 0x1d3b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(13,193140409339130255956431208457),(40,31435650374687562276347921),(42,9740061028098951421956),(43,9740205152083120300036),(48,574474001664461018863875989637),(53,756688309946753156),(54,900803498022609028),(55,900812294115631236),(56,900812294652502148),(70,14942214005766452543494),(74,139103925723293),(78,959372835784401044),(79,74355727132375418844422291),(80,95668115996806),(83,3837319124235667931153),(93,11879587974),(103,119859250946199),(109,454892702174224403),(116,207993875130454222513822023684),(133,864783495418257433),(135,106115087179830),(138,1764762774112797123438590556241924),(144,10256632915856673923090),(145,10256777031044749778962),(146,1744480360882367976155257424183302),(156,819742003801809042),(157,4990044755480781345436412457189522),(158,963870386419859607),(159,963870386419851410),(170,869294245496037524),(171,70124191552762045392953493),(178,340321583913678083759410442833820384436369),(180,222849155601905810708910620676),(186,9003042531802678059156),(190,563017030409093165),(198,4501271293853754990623),(202,7969822189595405746312),(204,572013781484757033),(206,1004422576154566802),(208,609131789255712101706524459157),(213,3579064689608527888401),(216,869290396399935622),(217,1013405584475791494),(235,3726467505962992566307),(241,75566940623001156505100451),(242,77077323008161509486805144),(262,828761848581136517),(280,1148524020200898694),(281,1026915284316102803),(284,382838957232390169),(293,10847144907794660253730),(294,14462706750640181534754),(304,819750800968704162),(305,126455112851618),(306,1035927981531652258),(316,3726571092053426774041),(317,4353679326865300561939),(319,8781713130314444120229),(320,8707655931444424056965),(332,2150098839976533167854894152990724),(340,626461740068109465145184551058),(348,32439150157860),(349,102815948365981),(362,8818588603513530818696),(371,17282053283480547152454367223877017625),(375,14905257468874591666192),(377,869292046472691846),(379,869292046204256390),(385,8707732492637753811089),(402,4501537032622934810643),(412,5071211541165355067697820354396340),(418,13540261456164526620678),(422,101167217803412),(427,609136323243927384943985213586),(430,3691298838),(434,524941586582277891113919782948),(450,68725181513781),(457,819754649997312054),(463,1139516820744904867),(503,2109625640120602663034315274764292),(505,887298196832829572),(506,109412279795844),(507,950348591616016516),(508,1022406185653944452),(511,869294245226520597),(517,207996898847158477818741964804),(518,11953940561512800755716),(519,11953940565911115702276),(522,77077581325616839629414534),(529,1026937276964864197),(530,954875284611965060),(531,1026932878649892996),(532,1026937276696404100),(533,1026937276964839556),(536,179226167279687),(537,179227241021511),(538,179227241136199),(540,14362935495),(541,15436677319),(542,15436792007),(563,14942340130748496445506),(564,1098978926540300436),(565,923326993851793540),(568,959367887847833757),(569,819750801170038951),(570,986377388634980484),(571,1058434982672908420),(573,128657491853447),(578,130857454641328),(589,828761848245592197),(590,56628540153878),(591,959372835784401053),(592,8449568168490229342342),(595,1513262256791060496),(603,1008921229187940496),(608,262469585527588075253608267780),(616,981902380739747986),(626,950371684984594581),(630,1031427131153162388),(641,999917878962077846),(644,102262970482746),(650,123159665246297),(682,56220954281838906400981132),(684,74357940935343790536409266),(706,46732801245209),(708,869295894494970001),(711,563006585048506404),(712,1053962173263855674),(715,12913288357932669026334),(722,1144037465621479638),(723,1008928926708973726),(724,1144037465621479582),(725,1144036915530088606),(737,1098978926540333209),(745,1053968771944571042),(760,1040457421427155113),(763,1062977070777794724),(774,1071984270166769830),(776,8781690628810659405990),(801,499958389490360388),(803,70126220906306276448059542),(839,1648378493627318318),(840,1648386740300103726),(847,1144045712696983726),(866,140204511649951),(910,9408879927316784357544),(930,1148544912532775088),(931,35667112131297494145056841),(949,14351864145614343290884),(950,14499438098204019703812),(951,9408965499557927657544),(952,71032730632416633300484259),(953,14647012050793696116740),(954,14794586003383372529668),(955,14610172612439680614406),(956,15089733908562725355524),(957,15089787958356128956422),(960,14351918195407746891782),(961,14462598659850004201478),(962,14499618272979467206722),(963,14794640053176776130566),(964,3252551),(965,3763523139640452431888),(966,604184865318429923084078465157),(967,14124386227962115924295612256487645190),(969,60755016468759768793817233),(971,237708063957665923211175526406),(974,12064467880474358890500),(975,48384216080403),(976,30528623955072464741277704),(977,864790092890742843),(979,9408979015304679530630),(982,89070240825423),(984,55529297059885),(985,14610298737421724516418),(986,900808995714924616),(990,774708206148550700),(994,756693807639068712),(995,563017030878847021),(997,1144003375592931454),(998,1026909785281298532),(999,89070912028804),(1002,1035916984536039526),(1005,963859390498111574),(1011,35667370430758767548620841),(1015,126456052408487),(1019,160626238498417080042890779954383341879300),(1021,954852191243370580),(1023,810737003167514676),(1044,729666712316706840),(1047,1031423832416952468),(1062,864780198695960640),(1065,128657491853468),(1079,819744202422255670),(1082,30528623955077412745027609),(1095,1134996176338190460),(1098,16980459733),(1110,75868581511854835132178579),(1113,138554169589844),(1123,106115422617734),(1126,100063880314934),(1136,8560271153681214808240),(1139,9298217461874705612844),(1148,65893098789592479042961548),(1151,1067479014090506284),(1160,1053962173800874068),(1162,120410818445396),(1163,64874877460502),(1164,1026913084486623269),(1166,9003056070092773499049),(1168,8707894651364685938852),(1170,4501537034272000925731),(1172,4501537037571811065906),(1174,869297544299389062),(1176,62870636635070970534658181),(1178,1144006124372000887),(1180,334878394885607740970786123729457201225736),(1189,1148555359436939479),(1191,1148547662855545033),(1193,129208119943341),(1195,8560230603689764896913),(1197,40878710350326970631920519491712385170),(1199,9372081002112122069045),(1201,1135012669683114037),(1223,123159665344601),(1224,423386749323370518),(1225,16980598910),(1226,8707908163813708046537),(1227,454911946580967497),(1228,8412616119797450186810),(1229,8523224525002375504008),(1230,7379512873936181411912),(1231,130855844028592),(1232,9076798002144061595846),(1233,14647012061241271173124),(1234,138551887667272),(1235,109964048703560),(1236,139103590703329),(1237,7379562389336584855597),(1238,1071984269763879057),(1239,83021047193650),(1240,97318390186118),(1241,869291496448458905),(1242,130300517498940),(1243,2150158270771006118228631549427716),(1244,144296506903552030783294527340900364894212),(1245,32989040254996),(1246,9003069581441411858596),(1247,1148527860974526515),(1248,1582191373794258791636246970105860),(1249,1053968771944571045),(1250,7416383839136856023180),(1251,3984965149814423920681),(1252,486445391383207977),(1253,869295894964609161),(1254,8707655931444088512657),(1255,9002839869819446337689),(1256,126457260343401),(1257,1049448671051579432),(1258,71335257271255916770336908),(1259,32989308690452),(1260,4058752127205888016406),(1261,454896551270432809),(1262,9408884439712303358135),(1263,1044961022799421613),(1264,138553498976310),(1265,56628540227625),(1266,9408879919619665952902),(1267,1035930730243580061),(1268,1013416030708703366),(1269,454896551270432813),(1270,563005482315694125),(1271,31435797935126603150729241),(1272,270245118056177705),(1273,959366238378950813),(1274,1135012670756855861),(1275,1013405584475758726),(1276,9002853382267797348521),(1277,35667370430758769427669033),(1278,9076798002144061595798),(1279,9076870067985375895718),(1280,76473634987712128386293938),(1281,117110337872019),(1282,9076770979996407218326),(1283,140204713083116),(1284,2150158270771006118235229424582662),(1285,1071984268623225001),(1286,8449514108801221181593),(1287,134702322122836),(1288,833265447134036008),(1289,3984965149811403948052),(1290,837758600931737658),(1291,7859114700806403817619),(1292,567045152502920110435027959940),(1293,64382716314359581811826824),(1294,139105000005805),(1295,97318120980524),(1296,7121258459103539544200),(1297,1098984424098439315),(1298,1098979476296114323),(1299,1139511872942653588),(1300,9408839395470833500310),(1301,1062977070509400240),(1302,1031448023216431277),(1303,391859901389021204),(1304,47834460618772),(1305,68010047216041584393093256),(1306,139105000128685),(1307,125906430894243),(1308,1098979476296245411),(1309,4706083584322330994628697533776004),(1310,74355727132375418508853392),(1311,3984965149813551734820),(1312,102816619298950),(1313,30240126828564),(1314,574469467638996418572978274436),(1315,56631627382820),(1316,9076626847213192241302),(1317,8560320698775009566884),(1318,8523368657784919367830),(1319,1139511872942653604),(1320,70126220757662197494259848),(1321,76473561146694288360775849),(1322,1098979476296278179),(1323,1139511872942612643),(1324,76473561146694288360710308),(1325,1098977826491883668),(1326,9003074085041173471428),(1327,139652943757470),(1328,139649520476204),(1329,1135001668459929653),(1330,8560118008751278309512),(1331,8707705472689861066915),(1332,8560118009301034098824),(1333,140200685731974),(1334,16980418724),(1335,17046929473),(1336,343045504566643912998627618667337106243637),(1337,68009493651589786521206920),(1338,139105000128717),(1339,270245117116358661),(1340,140200283078790),(1341,454896551270391828),(1342,106114214789273),(1343,9297996750854388424749),(1344,9003074085041038721187),(1345,1148555359906701527),(1346,8560118009301436801160),(1347,106114751643782),(1348,69822948237334),(1349,725165861937872960),(1350,1148545462288375977),(1351,571990141984718890),(1352,51682885672982),(1353,139653010940059),(1354,4353854987594887520281),(1355,17115575208504904992873408160784760836),(1356,59380540940324),(1357,35738087759908),(1358,8523364151435908800665),(1359,77078245412911491317088390),(1360,16980271275),(1361,77078097843478997297979561),(1362,73752444949314404688797829),(1363,1099007517265797316),(1364,97318121750662),(1365,9408965512754617917659),(1366,139654889193537),(1367,1108014716520554694),(1368,1139541563380924624),(1369,1148557008972873936),(1370,3984965149813551734804),(1371,140203236565190),(1372,74357129233564152391524505),(1373,9371630605862749773845),(1374,8560320698775009304709),(1375,1040457422299799716),(1376,1135024766056366199),(1377,10604470421),(1378,1148541612990931078),(1379,106115154182278),(1380,102816619397184),(1381,3800358072196287201288),(1382,3837386668332997222436),(1383,9372080991117005791285),(1384,100063477383175),(1385,1040457422434017446),(1386,74356870835014338048475289),(1387,628941247846624910751009652919),(1388,270248416792387625),(1389,9335110950025413558412),(1390,32439150157865),(1391,4612172464368527048740),(1392,73753035317191153861173381),(1393,328785314464317460),(1394,128655344099495),(1395,531457195314110505),(1396,584378428746742609997659922589),(1397,73752924623208766164541603),(1398,1062963874759049385),(1399,1062977069368484009),(1400,382835108740366361),(1401,90714071851061),(1402,9298023804337721360437),(1403,73753182900152593737392292),(1404,17047535735),(1405,3246955742287815188500),(1406,108307801612308),(1407,454911946580893716),(1408,3726638667490998689812),(1409,454916894383218708),(1410,31435797948646748888268820),(1411,7969961829224420925593),(1412,486445391383535689),(1413,48384350789700),(1414,17047142519),(1415,968375087236694163),(1416,56628808704041),(1417,1099008066954502308),(1418,140200014643334),(1419,1031430429688086697),(1420,609140250924671058331470971027),(1421,1099004218328064201),(1422,5839167508),(1423,64875145912358),(1424,8707786535833684967581),(1425,454899300452180009),(1426,609137229680181815514833797252),(1427,4353927054535982620742),(1428,4353895527688249614374),(1429,47832447205401),(1430,752158315597078536),(1431,48384216293396),(1432,396363500009848852),(1433,68723436593172),(1434,454893802491289620),(1435,1582191373794443236556237485244420),(1436,562980193548214308),(1437,67625871384596),(1438,68726724984883),(1439,65289853454972069885542548),(1440,7969952814327443783828),(1441,562985691106279444),(1442,531454996156563478),(1443,35738087759892),(1444,1098981125563646100),(1445,7121271975400248180870),(1446,869294245227561108),(1447,85771571798148),(1448,76775866352538295910056086),(1449,1148545463832297670),(1450,7342335617775384059986),(1451,3246874668697624141832),(1452,5571448183400665071686),(1453,108307801612370),(1454,70125113957525223174881433),(1455,4353868500592994476102),(1456,905324691513983121),(1457,134705677983913),(1458,828761848245624985),(1459,6899875012220888047756),(1460,1144045712361414830),(1461,31435797948646748888268821),(1462,396363500479750164),(1463,46733271146521),(1464,123158188236864),(1465,139105000063205),(1466,869291496448434329),(1467,1148557009711063262),(1468,1044953874564718790),(1469,4353827965997123420182),(1470,869295345544462470),(1471,1148555360376570078),(1472,1108005919353659590),(1473,130855642439825),(1474,35893375083005421655375114166913409169),(1475,75566645439072129009426595),(1476,869295893890916489),(1477,16980443365),(1478,1148518520494489624),(1479,869295344202260614),(1480,32989040255012),(1481,270246217769132073),(1482,106115221528736),(1483,454896551404675113),(1484,6383294111765882896529),(1485,842267696707403820),(1486,1148524020065845302),(1487,64874877460518),(1488,126456051982438),(1489,16980435173),(1490,1062960024790573167),(1491,869295344739131526),(1492,14362787959),(1493,139650862653504),(1494,1067479020399444026),(1495,5172593872879682568648620455788630),(1496,91817140215858),(1497,1026913077574344741),(1498,9076798002144061104275),(1499,3837377677628765667349),(1500,7748434239113194012819),(1501,454892702778335252),(1502,5839167556),(1503,70730204146705234585125013),(1504,1071985917890527405),(1505,1148547111555825837),(1506,128658163114084),(1507,382838957366747161),(1508,75566940582470409327886514),(1509,56628540252201),(1510,1026915276597567525),(1511,123155503587413),(1512,567041525171874219228609716263),(1513,8523395679932774949014),(1514,139650460467345),(1515,869295345276100742),(1516,1044961020786090153),(1517,123158724812885),(1518,1148547662922703024),(1519,1044961020786090148),(1520,58337386221993389181894808),(1521,837755300986986549),(1522,15973589168),(1523,486445941139071012),(1524,1008912431685017696),(1525,65289410679062857581273236),(1526,486444290798067732),(1527,129205166956698),(1528,17046929533),(1529,8412471985915394564120),(1530,1062946280693907493),(1531,8191327264457341984921),(1532,8412670144302153113621),(1533,112711754424490),(1534,9261373541367982907558),(1535,8449410519962276364451),(1536,382838957232504857),(1537,31435797948646749693878342),(1538,1058442681066487971),(1539,3837386668332527419400),(1540,128657961689251),(1541,6789181034780523896965),(1542,1112518865702125732),(1543,8781695141208057897161),(1544,4353927054535982620710),(1545,67103352950441143751065734),(1546,123158725328985),(1547,1144024266716463193),(1548,9408708773486836031622),(1549,1148547663124029610),(1550,69823915659915026832359586),(1551,6494033130150792765585),(1552,1026943871617933408),(1553,1148547113166889158),(1554,69822948237350),(1555,3726571092053426774024),(1556,604184865318429938479321612420),(1557,837755296960454701),(1558,837764099160416317),(1559,3837170490052855488520),(1560,396363501351895045),(1561,1582191373794258791633498526580740),(1562,74357461333478982599090322),(1563,30528623955072462795079700),(1564,1139548708125474840),(1565,2576059158259343650326785458044932),(1566,1053962173263740972),(1567,1098979476296147091),(1568,9297974263098257735804),(1569,1053962173263904832),(1570,1053962173263806516),(1571,48384216039443),(1572,1139541013557887076),(1573,1139541013557887020),(1574,3837107435809445978117),(1575,119792354467904463218360025467838519214084),(1576,463926291654434857),(1577,463926292661215268),(1578,1067479020399337635),(1579,47152018080079915230937104),(1580,1053962173263822902),(1581,75566940623002805772632227),(1582,334878394236491395816100643687565768204296),(1583,8744225120831488237609),(1584,486445391383273513),(1585,48380189507591),(1586,1062977070509433008),(1587,1139541012483776675),(1588,8523301091694068703366),(1589,8227779330014840504342),(1590,40878588658345829868817308748528033828),(1591,50033685340180),(1592,9335106463470901002304),(1593,1053962173263708200),(1594,382841706414252057),(1595,828761848849531013),(1596,2474746156930573076588095393259541),(1597,3505277726508231893012),(1598,10883876259756947587076),(1599,619044377583409274917980520580),(1600,3246811622151467204613),(1601,73751559361460586662789268),(1602,1098984424232886420),(1603,4353900032386247475235),(1604,3837251552646923583513),(1605,8264956587270854148140),(1606,815240603533221912),(1607,3246919713490326421521),(1608,1098984424232886436),(1609,486445941138989091),(1610,3984965149811403989012),(1611,100067638698036),(1612,382838957635182617),(1613,1139548708125704244),(1614,139104126992484),(1615,139104126533676),(1616,3837125451857222836232),(1617,1135035763589218428),(1618,468400752277348360),(1619,1135041808419487844),(1620,9003074083389556687011),(1621,2393517471826331020040672383205380),(1622,1139537714687418569),(1623,564532698138107373520033136656),(1624,4501271293853754974231),(1625,973047470382525619916536594436),(1626,8449568151997353664669),(1627,31435318297265438485454873),(1628,1008905833206161504),(1629,954873078138699801),(1630,31435318265738591692202009),(1631,50033685340228),(1632,31435797948646747076198405),(1633,1031425481885761709),(1634,55617266090219750353051716),(1635,1071984270166646947),(1636,9408965512754148155607),(1637,567041827846105093127747567750),(1638,2048768509300306193827614299308036),(1639,815240603533221967),(1640,140204243247326),(1641,292185285143085369019565654038),(1642,531457195313979417),(1643,499956736397221924),(1644,4501537032622934736915),(1645,815240603533221972),(1646,51989713908682455394680964),(1647,481942341511651369),(1648,127008962420909),(1649,1035927430970384486),(1650,8523404677778193956936),(1651,8781713156154645340357),(1652,9371990950467184025672),(1653,7342335617775384059989),(1654,1008898683494113305),(1655,1098977825887854739),(1656,8523368657784315240595),(1657,7379512870086816972872),(1658,6715430083433273114678),(1659,69217681669002059599462444),(1660,1031425481885515820),(1661,1044961019779457187),(1662,54431731851332),(1663,3984965149813753159748),(1664,3984951631867844042793),(1665,1044961020786155693),(1666,1076460377775333538),(1667,4612154448320548675625),(1668,5172633493304110454576081011466310),(1669,1022435876964696212),(1670,77078097811945552831226054),(1671,70126147119328882098208916),(1672,9408974522701309378684),(1673,3800484178484351311913),(1674,14499438109751106387972),(1675,887309743919513732),(1676,9076622342513851834518),(1677,8560302678878136598664),(1678,819743653069250706),(1679,4381515518200931344485162485579785),(1680,7822162666963474751634),(1681,1031430429688012966),(1682,454892702778163205),(1683,9002880402216092672153),(1684,14757782585029880373266),(1685,101167217672229),(1686,56221544649715656646959237),(1687,73752334255334215747051668),(1688,1031430429688012948),(1689,9076838541686392299686),(1690,8671001134076987064454),(1691,6863004039872313966650),(1692,564568365581987292977748680729),(1693,8707908163812835106949),(1694,101167216762901),(1695,139104597410027),(1696,869295894494945425),(1697,11990680904179520684036),(1698,4949492321115697447297210518143141),(1699,25088088696799575236804612),(1700,73752444949314405024342149),(1701,604180029024783596613562187909),(1702,75566940623006105717063858),(1703,33249297426088779860983830),(1704,999917878962077719),(1705,4353854988144777797702),(1706,9334881263146218397865),(1707,8375794705194437501081),(1708,531454995149824019),(1709,6161744005855139651654),(1710,56221544649715656311455884),(1711,9408884439712303333544),(1712,8560118005452541960325),(1713,139654957015166),(1714,9408947490659057287334),(1715,3984965149811873849380),(1716,129757941997617),(1717,9113790569483148492948),(1718,1031449121452834983),(1719,1108014716520554662),(1720,118780098020886115820675078),(1721,3800421139085892444185),(1722,1393944954803470532306562123364968728857985028),(1723,4353827965996116631574),(1724,100066833784994),(1725,819750800968704165),(1726,1582191373794627758048966672064521),(1727,99517815881786),(1728,73753035326200002047746217),(1729,3800421132487614578713),(1730,1071986469256929449),(1731,8560158544446459527332),(1732,129208120172745),(1733,9335115478367811158212),(1734,9335115478367945400516),(1735,139103724937412),(1736,3837377668281373466660),(1737,4353900032388126613551),(1738,65288746528717261757423752),(1739,68916667311839967506219049),(1740,968391031162069145),(1741,76473302766145676642590760),(1742,32644834507274265884655636),(1743,31435797948646747076239365),(1744,9335106460171761852500),(1745,139654957113470),(1746,9408938480160462266546),(1747,139654956302432),(1748,47832447229977),(1749,8560118005452542083217),(1750,1026919682362613907),(1751,896316943174353028),(1752,1026937276964839561),(1753,7969822190145161576581),(1754,4381495706021261492624337459609732),(1755,1108014716453175462),(1756,70125113957525223174865041),(1757,70125113957525223174865049),(1758,1144045712898310318),(1759,139102448779348),(1760,69521647352004485703180361),(1761,4807505549160268381303404256886916),(1762,1026920231715643492),(1763,9371761233896812986494),(1764,70126146975193350909526149),(1765,982944340424173133789904551940),(1766,1135006073687089211),(1767,74357461130824696754151574),(1768,70124486732196270763475077),(1769,8560118007651766509701),(1770,8560118009301034123397),(1771,1107986675685277831),(1772,604183655912936430039030988932),(1773,77078245480485829914345686),(1774,5903665253400882323589),(1775,1135012664918409269),(1776,130857454403693),(1777,954875284611965077),(1778,9076626847213796245663),(1779,2150185509078721673959301611405318),(1780,31435650374687562141933576),(1781,999917328065290387),(1782,36876296268389996135145517),(1783,4949482416687028394395379795402885),(1784,9076798002144061472947),(1785,574464631308560197744541761668),(1786,7268485587786690797638),(1787,1139548161054695653),(1788,139104597401829),(1789,1108004270019068039),(1790,3726638666391285735444),(1791,1040457421293019305),(1792,619040748924423076706566578330),(1793,486445391383437348),(1794,1144042962843959422),(1795,3837377684774920298501),(1796,139653010145345),(1797,3800421132487614603289),(1798,1139548161054695597),(1799,73752924578172770226610324),(1800,941344691298836612),(1801,9224430485583491866778),(1802,73751264213560905203613829),(1803,73751264213560905203654789),(1804,130857454854279),(1805,139653010686071),(1806,58336906516562834594365585),(1807,71335183677956398759051412),(1808,139103657697382),(1809,1135037412856406140),(1810,1148547662922252463),(1811,9297974259800998035580),(1812,1135037413594972284),(1813,139654957015159),(1814,4612149944720921305129),(1815,396363501956145177),(1816,139105000128747),(1817,6899875013320668119180),(1818,9335119974269179052086),(1819,631418336186283898456255143977),(1820,90716957892709),(1821,139102516674624),(1822,139654889193569),(1823,90715413979161),(1824,106111261384757),(1825,53199119402182096639008866),(1826,139103255044192),(1827,139103657697399),(1828,6644228134),(1829,9408870919567705948246),(1830,9298059801251587727429),(1831,486445391383273517),(1832,954868682507943989),(1833,70730204146716229030150216),(1834,138551350796352),(1835,16913006689),(1836,138553499058272),(1837,1148544913740734662),(1838,138549739921448),(1839,138551351377960),(1840,1148534458849640502),(1841,68916593515856473413271593),(1842,8265006101577786105881),(1843,1148541062563495994),(1844,1148547662855405769),(1845,1053965472738410592),(1846,1053968771273293926),(1847,9408852905169263755383),(1848,139103657795686),(1849,139105000128741),(1850,16980590821),(1851,17114833125),(1852,140200685830198),(1853,579421832369809290518511001762),(1854,756672915105554457),(1855,8634058123378244501636),(1856,1053968221517553861),(1857,1148541063234584630),(1858,140202095419511),(1859,126458870603878),(1860,562982392571510820),(1861,125357748199465),(1862,130857722839121),(1863,8412471988114887712818),(1864,138552692973652),(1865,8302034750498034753696),(1866,631417127297902764157481779286),(1867,1053962173935091798),(1868,138553566273660),(1869,9371900821843076448309),(1870,1144006672315228185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26825dfcbbf09dd 0x3024004801107ea 0x1d5a604c56d0a5e 0x158460487370d3a) (w 0x2ea446b88cf0b3a 0x1c043828385078e 0x1bf46768e7d1d3a 0x36ba085c10b07c2)) (q (w 0x13343764ced8666 0x37544e5806c9b5f 0x504319830b051a 0x386c634837704b2) (w 0x205c57c8b0d0216 0x3a042f949cb8dfe 0x386e1e888ea98d3 0x22544594e7d8746))) (q (q (w 0x33b46994e9d89a6 0x39f45d44e9f84b2 0x2aa454f4e7d8e06 0x183436283d70872) (w 0x2ea44bb82590e5e 0x18cc34b8e190e06 0x2411b82889d43 0x1ac424280b90cfa)) (q (w 0x1d5c18685a30d6e 0x1da44bf4ea3962a 0x182c37085c71d46 0x1bf412c8cc71ade) (w 0x18cc34b8e190676 0x3a9608589cb1d42 0x1c14752876911a5 0x3a9472389889d4b)))) (q (q (q (w 0x3a7c3764e478e02 0x3a9631785c7157a 0x35bc70c8cc71d45 0x1bc475286330d2e) (w 0x242c26282590e5e 0x391c4848903118a 0x272c085833b0dfa 0x391e38287030e02)) (q (w 0x2dc67238b710eca 0x9643078dd519d9 0x43c4224e478dd2 0x272c751c3c7021f) (w 0x25d25b8c70516e2 0x17d2753c7010e06 0xf1c46b4ea98cde 0x1c0c73e89029d57))) (q (q (w 0x15ac2bf8c589cfb 0x24041d188e89d5b 0x3ac61d188f29d5f 0x29c448587a311b9) (w 0x1b44371872f0e76 0x25b2538c33b0dc2 0x171c69c4eb38eca 0x1a5c308860b127e)) (q (w 0x25c446982590c66 0x42c37e8e6512fa 0x1c0c3808b711396 0x1c144e58ea30e0a) (w 0x272e1d188468c23 0x332473e4b719092 0x1bfc37e8da314e2 0x242a69cc3590c22))))) (q (q (q (q (w 0xec446e4da39d62 0x1e8e19d8da30f46 0x34e44af8da387a2 0x15dc4224d398dfe) (w 0x399669c86110e0a 0x34e4732870515e9 0xe8c1e888f09a73 0x34e457c87011212)) (q (w 0x39943808ba09ccb 0x15bc3084ba19a72 0x34e4600896e9a73 0x34e637f8ba10d7e) (w 0x399634e85cd0c25 0x33243a18ea10215 0x184437e8d390e5e 0x1bfc556890c9993))) (q (q (w 0x2a340504cc99992 0x34e625786c5135a 0x34e25fecbfd1505 0x1bf470c860b0dc2) (w 0x183269cc6970c6a 0x10e470cc6330d2e 0x302269ccd391d43 0x182c2e68c098ac2)) (q (w 0x42c12c86fd0c66 0x34e42ce86970c22 0x332408582590c22 0x1afc60089649a73) (w 0x18cc5fe4ea38e06 0x32ee2938cba97fb 0x42c3088bfd1d45 0x42c12c86970dfa)))) (q (q (q (w 0x33265d08cc91a72 0x23625fec69717f9 0x23142b78d398eca 0x3a8e66486110e0a) (w 0x1c14758cc01119d 0x2e8435f8cc91d46 0x3a8e600896a9993 0x12bc554856111c1)) (q (w 0x141421d81370c7a 0x14bc26289a11bf6 0x3a9c2ce810b0dfa 0x1c1446b861115f2) (w 0x1c047518cc90e02 0x4de35f8ba11992 0x2e8640b8ba710c1 0x1bfc0858137161a))) (q (q (w 0x33262b888448217 0x2e725bbc59d16ed 0xf1c5bb88d90756 0x18441e38cc896ef) (w 0x3ac438281370216 0x1bf474283c716ee 0x184408587050d7e 0x1c140858eab026e)) (q (w 0x1782085c1370e02 0x80409bc4010c4e 0x1aec4b68985128a 0x4de35d81368c23) (w 0x2ec5bbc02f0509 0x2e7602e8db302be 0x562664c62f0f19 0xdbc7238d610176)))))) (q (q (q (q (q (w 0x37ee02e837b04b2 0x1af4200851d09b1 0x391e0dd81628a3b 0x391a742c0650141) (w 0x1aec2f04e4780ca 0x3aae5e48e809d47 0x39a2758cdd71629 0x19d46c784390896)) (q (w 0x2fc3584eb5956e 0x3a0275cc6af1d6f 0x6ec3c94ebb8e6e 0x7242dd4793860e) (w 0x140c21d8b15095e 0x3af609885370b3a 0x141275fcaa91335 0x218a3a9c6e30ea6))) (q (q (w 0x328a6cdc83f1b36 0x245d74ec18aca 0x3b0e2b48e80975f 0x1f3260dc2a31835) (w 0x3b1600480110026 0x282763c1bb0141 0x5740b1812f00c6 0x3b2e00888289d93)) (q (w 0x2966377821f14b1 0x1ac424480bf096d 0x18ac6c78c0f0d5e 0x168c3ab40bf8b8e) (w 0x18cc6c24ecd8e72 0x9e0138dd89b0b 0x282767c201026d 0x2482768c1c7036a)))) (q (q (q (w 0x282769c4210456 0x2b4c607806505be 0x1ae276ac5c70c5a 0x1dc2aa4ed7861e) (w 0x3b6e25987449db3 0x2632552c4211549 0x3b7637f890d0ece 0xdba76fcecf130d)) (q (w 0x3b8e5a88ee199da 0x1f2a699cee11a65 0x3b86587836f0662 0xcc3e58d171b5d) (w 0x363c37789931626 0x36be2e388170cea 0x228c772c3af13e1 0x1bbc6d78b13042e))) (q (q (w 0x1afc37e8edd0cea 0x24343818979161a 0x37ec6994ee78dfe 0x1092699c37b04b2) (w 0x363c6d78489000e 0x10fc5568ee98ade 0x220c773898119d2 0x205c37e862b1a66)) (q (w 0x1c0c4bc8b0d0262 0x1bfc486810b107a 0x228c3c98a40955b 0x4dc1d788f5128e) (w 0x25bc430833f1536 0x20f458686bf1c56 0x261c10088170216 0x257c19f4a418dfe))))) (q (q (q (q (w 0x1afc1008a4119d3 0x290637f890d130e 0x9643198dfb1dc5 0x1bf4520888306f6) (w 0x25e45868131102e 0x1bfc085883d0e06 0x158c00489349483 0x33c46c486470ae6)) (q (w 0x25e458689470c62 0x25bc09b86ff0e06 0x25e458681310ade 0x2904085883d0e06) (w 0x1bfc55689870402 0x261c35f820119d2 0x3b82520c6ff155a 0xdec12c86331bf6))) (q (q (w 0x183a556c131102e 0xcc412f86ed09f6 0x171c31586ef1b5e 0x3b744c98edf09f7) (w 0x14dc4b789471302 0x220c52085330a72 0x20f458686fd155a 0x1bfc38189790216)) (q (w 0x33c6075886099d3 0x2d44676836f126a 0x2c3409886fd06f2 0x42c41e870312f2) (w 0x24d41b74b518dfe 0x1bf46cc80ef19da 0x1c0c4bc8b0d0262 0xe144c649358dfe)))) (q (q (q (w 0x205c37e8ed51dd2 0x24d44b7816107c2 0x36cc0ae8b51078a 0x25e4674813106f2) (w 0x1bfc085883d0e06 0x2eec4c34935961a 0x57406c86bf126a 0xde438189790262)) (q (w 0x42c41e8b0d19d2 0x18c56349358dfe 0x205c0b089351106 0xde438189790262) (w 0x1bfc085883d19d2 0x264c27d4935961a 0x26043b1898d09f7 0x2c3437e89350a6e))) (q (q (w 0x42c41e870312f2 0x14cc4b78edf0dfe 0x25e449a8539128e 0x1bfc085883d0e06) (w 0x38745bb87ca926b 0xdbc563833100c6 0x220c12c8bd7161e 0x1bf46748379126a)) (q (w 0x25e45868131102e 0x1bfc085883d0e06 0x2d461e18ed0926b 0x260476e86fd09f5) (w 0x24d45a88a410a6e 0x20f440b870312f2 0x3b7c58686ff0216 0x14cc29c896f128e))))))) (q (q (q (q (q (q (w 0x25e449a8b511482 0x42c41e88170e06 0x220a27dc6ff161a 0x20f44bc84fb155a) (w 0x1bfc08586fd161a 0x1da441a44fb8e06 0xdb43a948178216 0x1a5c3158a830c16)) (q (w 0x13ec37e85c7102e 0x20843818833104a 0x208a3a9c10b0e0a 0x13ec54d881787a2) (w 0x42c3828821104a 0x99c085875317e6 0x24d63b489708ea7 0x2fa520c6f51549))) (q (q (w 0x2a9634b80bf8cea 0x25da556ceb509f5 0x240c4b88aad0ece 0x23fc5894b518e06) (w 0x2dde19f89f103d6 0x25fa552caa509f5 0x2a945ddc7690eca 0x1d9c46c4aa596a2)) (q (w 0x24145d18e5499d3 0xec419f4aa5954a 0x80454d8e1a9a67 0x13ec3818ba912e6) (w 0x15f47304daf954a 0xf444e54e2b8e0a 0x233427d83a31c56 0x398a466c7430e0a)))) (q (q (q (w 0x1afc74786bf0afa 0x233655288cd04ce 0x396a715cda315e9 0x13ec21b8d579aae) (w 0x1da44ed897a9cc3 0x1c144668e2b0d7e 0x355a466caa509f6 0x3a8c200893f19ca)) (q (w 0x3396610897b0402 0x99c27d87030ed2 0x221c60d8eac9aaf 0x177c1d788c30cb6) (w 0x804422833f1536 0x1afc6ab88d50c4a 0x1d4c27d87050d76 0x306e4668daf154a))) (q (q (w 0x134c73087670c21 0x99c27d870319ca 0x23346d78aa50ea6 0x33a446946119836) (w 0x18463828c1b0c22 0x240c3828e611189 0x233630887530e06 0x2404466813711f5)) (q (w 0x184448382011c76 0x368c46248cd954a 0x241c10088cd067e 0x1c1435f8aa50c22) (w 0x23362b7861189f6 0x3a8c2008e6f1279 0x2ab44b986250402 0x13ec38188cd12ca))))) (q (q (q (q (w 0x2c92466c6110e86 0x28a426585730012 0x15cc62c4aa58b3a 0x1a7455281310ac6) (w 0x1cbc466859d0eae 0x1d4c27d87050dfa 0x1afc69948cd8c22 0x4a40758a72954b)) (q (w 0x17dc20d844d07ea 0x1a746118671198e 0x15d474b444d8c5a 0x2ea4381844d0aca) (w 0x7ac0fc88991c96 0x215c27d8701154a 0x25dc1d88d970e06 0x252a226c7030d7e))) (q (q (w 0x4c4514ca290dc6 0x13ec2268a738b3a 0x1cdc39c8012889b 0x18442268d38954b) (w 0x11363828753119a 0x11344818a731189 0x1c1438187530c22 0x2d446cb444d89f6)) (q (w 0x1c0c27d86bf1cfa 0x3b3c72589728c23 0x14f42a08965127a 0x1c0408588330c22) (w 0x184622684fb0e06 0x13ec08588171041 0x1d323a9c3a30e0a 0x29c42ea86ef193e)))) (q (q (q (w 0x1bf437f870509f6 0x4dc4774817875e 0x1c141e88e371d5e 0x205c29983a309f6) (w 0x184422687530a72 0xcf426d8968826f 0x14cc35e81370402 0x11343a988170a1a)) (q (w 0x3b3c46441378c22 0x1c1409b88d5119e 0x1d4c29c88170a66 0x1c147158611089a) (w 0x1afc5bb413789f6 0x1bbc2ea8743026e 0x259c767893e826f 0x20d44bd85330a72))) (q (q (w 0x113409b87690216 0x241a09bcbbb0c22 0x14cc4808ba31d9e 0x42c412853911f6) (w 0x395409b8611089a 0x252a09bc137120a 0x1d9441d47538e5e 0x4dc29b88250ea6)) (q (w 0x13ec085844d0c22 0x240098eca826f 0x18461e38820889b 0x43a3a9c0310be5) (w 0x4dc1e381370e0a 0x15e4226413789f6 0x18d45798a50902f 0x332474f48cd80d2)))))) (q (q (q (q (q (w 0x294636b86e904b2 0x14cc6cc8d4b07e9 0x81c44d4a718262 0x100458a8ea31816) (w 0x24fc00a897b0006 0x29ce12c84fb12ce 0x20d430887691049 0x24d649a89028c23)) (q (w 0x2ab6435876910f5 0x213400186331bf5 0x2a745388a730ed2 0x1b5c375833114a2) (w 0xdec12c836f161e 0x1bf449a8131155a 0xf1c38d81370e06 0x13ec382810b0c22))) (q (q (w 0x3b3471a86b08c23 0x18cc3628aa9090a 0x219c3f1872f0d2e 0x1c1437e86111752) (w 0x3a8238dc13709f6 0x240c1e888eb119a 0x964085883309f6 0xf1c381813710f2)) (q (w 0x29c02a48cd89f6 0x1c6c4f04935888a 0x35a308c7050c22 0x14dc514471b82de) (w 0x206c43c81310b3a 0x4dc27d87030216 0x9645fe49e18c22 0x13ec30889e1119a)))) (q (q (q (w 0x2ae405048cd8dfa 0x2ff44d686e305ba 0x167434b86331296 0x219c3f189e18a6e) (w 0x18444668ba91042 0x42c37e84fb026e 0x1da448441378e0a 0xf1c09b870109f7)) (q (w 0x1c0438288d715f2 0x11c75e4611826e 0x235c098859d0a06 0x20e475385370e0a) (w 0x18444be8af90216 0x4ea085c1370e02 0xcc22b4137801e 0x3dc3fd413b804a))) (q (q (w 0x3dc3ed461181d6 0x3dc44748cd81d6 0x8041a34a2981d6 0x29c63ac885e94a3) (w 0x1ba539c7350e99 0x65c0ac8aad804a 0xcc5894ab98122 0x2be66c78675084a)) (q (w 0x2c962008b6b1605 0x298c45f83b31109 0x2d463358c4a94c7 0x9b2308c0fb0c21) (w 0x122457c4b7785d2 0x2dec4004af99b1e 0x26025d1c03b007e 0x24325fec7690ec2))))) (q (q (q (q (w 0x2ff65fe89050ebe 0x11a2605c0f70ffd 0x89c00a44698de6 0x8b44264c1b842a) (w 0x66c0c44c4b8432 0x26c41634c9f8aaa 0x19d431b85ee9993 0x33a633d8c4499cb)) (q (w 0x2c0b78b990141 0x352e0208e849a67 0x38126abc42f109d 0x6bc0c44d978afe) (w 0x4863c881209b47 0x33226d7c7591215 0x15ac7354cc98cf2 0x38ae53a866b1bf7))) (q (q (w 0x1d644404e358e9a 0x98e1318d189c6f 0x346611682190029 0x562725c1af1d8d) (w 0x282730c0630376 0x3dc7308159035e 0x8843ed4e6380ba 0x8843fd4e6f8422)) (q (w 0x2aa41424e7d8422 0x84411080149d0b 0x3a7e12a82849d1f 0xa1417882ff0141) (w 0x2aa45344ea1841e 0x33b45834ea38c7a 0x1d6445f4b078dd6 0x383e37a8e0e99db)))) (q (q (q (w 0x28f2205c47f0815 0x11fe0af815d016a 0x114a753c7190262 0x38b2756c4170c6e) (w 0x5b46d14e2d8b7e 0x13462ae84d09b47 0x24ea638c56718e1 0x3abe54884f9085e)) (q (w 0x116275ec0d91639 0x3b1e03484170c76 0x3b2e076812902bd 0x3b3e18c831b01d1) (w 0x3b566ec803309dd 0x2dda38dc4cd0e35 0x312c1aa4b77848a 0x8b44374c4b8dee))) (q (q (w 0x8b410c87c49dbb 0x227420088909dbf 0x3b8e20485e09dc3 0x2802341c68314e5) (w 0x7ac2f04a018652 0x18240ec8d049dcf 0x65c1ee4d058c1e 0x1e763ce843287bb)) (q (w 0x289a38dc12b0e35 0xcdc38d4ee98652 0x3b7610c8edc8e37 0x3bae01d803d06b9) (w 0x1c6a776c2451651 0x1b7c6f8471b81d6 0x171c6828ce49be3 0x1bbc21b87150c5a)))))))) (q (q (q (q (q (q (q (w 0x3bbe113835499cb 0x299a771c2031dc5 0x9146084a67842a 0x27642168d509823) (w 0x2766122861f0c02 0xcdc0b78e130021 0x3bc633589109aa3 0x31da281c12f0a05)) (q (w 0x66c0bb4ef381fa 0x311e06f8c4682ef 0x222277ac5671d01 0xe821d3c8a1074e) (w 0x19ac735417782ee 0x38ce1788e329def 0xd3a77cca1f058d 0x273a77dc3810446))) (q (q (w 0x21324e7c6f30702 0x83651c8a25041a 0x28943fd8e7d0935 0x283c77ec3811472) (w 0x3c060738d249dff 0x2c92781c209148d 0x2c9a782c51f0c46 0x171c5294b278c2e)) (q (w 0xe0410d8b6494a7 0xd32784c8571e0f 0x87477c4f0b8436 0x6540504ef980f6) (w 0x2e42786c0f91c8e 0x18cc5294f0f840e 0x3c46311864294a7 0x3aa2106c3810419)))) (q (q (q (w 0x3b41a94ea98b92 0xebc7874f13865a 0x3c5e747834c9e2b 0x3c665bd87ab0865) (w 0x1f2a78dc0ff1431 0x381278ec0ed01fa 0x12842774f1f8cd6 0x1f2a250c417157e)) (q (w 0x28e45128dc70936 0x8b41a6449b8702 0x3b92791c0fd1e43 0x2f3c4184f25862a) (w 0x1dfc02b4f278a56 0xc6418d88750eda 0x1d6441d48758d96 0x3cae335844c9e53))) (q (q (w 0x1132796c5c90bdd 0x137a797c57f0ad6 0x1ec23b4f31880e 0x201c7358d5115b6) (w 0x310a403c7350576 0x26e256dc57f0ad6 0x1e941dc49b983ee 0x3cd63438c429e67)) (q (w 0x32363798a391919 0x2c92613c2e9184d 0xdcc1a84b258c4e 0xcb43de4f37864e) (w 0x3c408187c49e73 0x3cee41f88630576 0x3a1279ec2910731 0xb6c4ea4e859bca))))) (q (q (q (q (w 0x2fec2488be505b7 0x14c31482728923 0x3d063b188809e7f 0x3d0e0788103111d) (w 0x3d1626681350a09 0x33227a3c6790d71 0x38c6404f498456 0x49601d81249903)) (q (w 0x293a7a5c02d0849 0xdcc4404a4f8652 0xa841624f4d91b2 0x61c2b5809518ce) (w 0x2a0610c8a80812b 0x1f12633c1a90f05 0x3d3e4318227042a 0x86c10882210f79))) (q (q (w 0x88c76f4f4f9e9e 0x20fc11087ce9dbf 0x12ec28787469ea3 0xfb41f885fa9ea7) (w 0x3d5e06c84da9eab 0x2a627acc211111d 0x385c63f4f5b8cb6 0x385e36986e10b9e)) (q (w 0x17b2605c0eb1815 0x1bbc31c86751352 0x35866b08df29ebb 0x18f45548db90141) (w 0x4cc0b580d69b73 0x36e412a82868267 0x10aa7afc63d1552 0x33d45a44f618912)))) (q (q (q (w 0x42677c84519de 0x15d467acd510e7a 0x89c3ea8d518aca 0x279e4f38ce31692) (w 0x2d22671c05304e1 0x7541254f3b9e76 0x3cec6a88f4e83ab 0x3cee7a1885e8497)) (q (w 0x279e42e89e7113d 0x33bc1138d5110dd 0x33be42288870576 0x3027a1c2271691) (w 0xb8c358405980b2 0x3d962b188529ec7 0x214a7b3c5771085 0x15cc7b4c7310e66))) (q (q (w 0x440048e529ed7 0x3db63408c3c9ca7 0x319a580c50f1601 0x196c35741a7834e) (w 0x3dbe32685d298cf 0x2b527b8c67d14e5 0x1bdc6414ad58e32 0x3dce68a83609907)) (q (w 0x3dd606f831b0681 0x29627bbc0630509 0x32347744a598b8e 0xe4e1938392991b) (w 0x38a2239c2d708e5 0x19f47114e298cea 0x2d961bf8b649c47 0x23fa48ac4d31229)))))) (q (q (q (q (q (w 0x1c3c73248ff8baa 0x3b363888ecc9ccb 0x2a02754c6ef1d51 0x16b47934a818dee) (w 0x3d1638c8f449e4f 0x1a0a605c0f91815 0x42c5cf46838dde 0x245e0858916973f)) (q (w 0x3872575c5cb15d5 0x18bc6c04e1d838e 0x2476315891c9b03 0x3b2a500c6f31401) (w 0x1c245944ecb86ea 0x352629f8d489653 0x3bea529c6ef14a5 0x1c247a94efb8dee))) (q (q (w 0x4ce19981329ea7 0x1827bcc10b1689 0x123c6cd40618c6a 0x4de19881369b37) (w 0x3a82758c37b1d61 0x1c347764ea1801a 0x304630d8c109ddb 0x3d22731c0031cc5)) (q (w 0x8946f74f498006 0x278638889e09bdf 0x2e72752c7171d49 0x67c55c4b9d8006) (w 0xfc61f88ccc9573 0x1282666c7091d5d 0x375c74244a18dea 0x1b6e36d8e169baf)))) (q (q (q (w 0xb9a54bceeb152d 0xe443a42e78c4e 0x21d637a8aea8073 0x4da575c3291985) (w 0x1c4c75841378e2e 0x30463858c109987 0x28fa70bc6f51d49 0xe0436d4a3f8c46)) (q (w 0x32ce0738cb28db7 0x29624ecc70b13b1 0x12f42a64a598c5e 0x2dc65b888428a9b) (w 0x22ea742ca390f9d 0x273a752c6ef0de6 0x34dc1a649cf8652 0x3abe6a584549a6f))) (q (q (w 0x1d4e1aa87531851 0x3ac6004801318fd 0x10ea06ac0d509a1 0x79c2e944d18a6a) (w 0x1c5c6e741e78caa 0x6a400d45d386e6 0x6a633085dc8037 0xfe01f803d0bfd)) (q (w 0x250232ac2211eb1 0x2ef26e7c61d0c2e 0x8b41a94bbd8802 0x3d44144f5981fa) (w 0x15a467a4f7b8212 0x1dd40904f7d8af6 0xce01983f28243 0x3c6e5258f1b1a1d))))) (q (q (q (q (w 0x26f27bfc4170c76 0xaec66d49bd8b92 0xd3c1958cda9f03 0x10142224f83869a) (w 0x35de6bb8b2a9f0b 0x52713ce271141 0x1ae27c3c0f3020a 0x336c2764f898cfe)) (q (w 0x46c6bb4f8b8576 0x1cfe39f86ec9aef 0x3e3608480f50029 0x129a7c7c6770bd9) (w 0x2f22253c7810f6e 0xc9c65a47818e7a 0x2f2619489f28f6f 0x217265ac6770bed))) (q (q (w 0x3e4642b88451c16 0xe827c9c31d1655 0x14c61346518ca2 0x940118d0e984f) (w 0x116422980b900d6 0x86c1c5406b882e 0x9241238b369a1f 0xd4a7cac35f06c2)) (q (w 0xc4144f979dce 0x18f435b4f998016 0x3e763358f649f37 0x3e7e4238f51149d) (w 0x3e7c4e780f91a6d 0x1bcc1c08a251472 0x32d62098cb4939f 0x34de0738205068d)))) (q (q (q (w 0x17ba7d0c6371715 0x31966328d459a8a 0x29fa7a5c48d1e95 0x384a1d3c3a70766) (w 0x35d42ee4a7f8e7a 0x35d665f83f10bc2 0x214a328c73d0ca1 0x19c0604e138cd6)) (q (w 0x29d42bb8f9c9f47 0x3e7637987350e9a 0x3dae51a85771ed5 0xa561918295151d) (w 0x1532191c3f10bc1 0x200450443f18e46 0x8b41aa454d923e 0x40c58e87da9413))) (q (q (w 0x40c7774fa581b2 0x3e9e3818d529ddf 0x25327d1caa91f45 0x15327d4c4951aa6) (w 0x125c7d4454d929a 0x12b41838f889f57 0x3eb63b488b89f13 0x3ebe42f857512fd)) (q (w 0x1cdc6518e991775 0x9b274cc7650e72 0x447584fb183fa 0x3ed62ba8ca29f67) (w 0x3ede0fe862504d9 0x3ed639b87391f69 0x21627d9c47b1f65 0x343c1a84fb98ed2))))))) (q (q (q (q (q (q (w 0x39458e4d0f86aa 0x12243408d8c9f77 0x3ef64c9874c9b1b 0x3c7a7dfc5771319) (w 0x3c7e53a874d0ad6 0xdcc0788dc7069d 0x217a79bc3271e6e 0x1a545d74fc18eca)) (q (w 0x3f0e2b28575175f 0x1d5c34a85751f65 0x3f1e28488f29f8b 0x1a547e4c5751d81) (w 0x3f2e2ce87110eae 0x217c4bb8bbb1f6a 0x18f44d64fb58eca 0xe2c75e83509f9b))) (q (q (w 0x328c2a286951f9a 0x31ac2ba85bb0aca 0xf4c53c81b3096a 0x204c25d84d30652) (w 0x6ce2788ac110be 0x6cc560cf9311e5 0x1d9446c811b1776 0xf840a08fb50a26)) (q (w 0x3af639b8fc48367 0x220461f8655069d 0x3af46514f4d9e9a 0x1c4c2ce85750aca) (w 0x2f0c7604ebd9776 0xb8c17488a11d83 0x2aac7144fb5896a 0x26244c2894f0d2e)))) (q (q (q (w 0x18a430f8625128a 0x4541218988929f 0x28bc1b380211cca 0x31741388ca504e6) (w 0x328c0a38143085a 0x162c2cd8c6b09e6 0x12ec497895d0e26 0x149c4098b150146)) (q (w 0x15947e241478e06 0x28bc0a383e2945f 0x3af44bb8713129e 0x1ce46884147864e) (w 0x2c542ba8fb5028e 0xc9c1ac8f4d1026 0x6cc3b2885f1776 0x19dc31b86ae828f))) (q (q (w 0x3bbc6a887da8367 0x28ba4a7c3290576 0x165a517c73b0652 0x28c02b4aab8326) (w 0x2a0c1ea8bae80af 0x2ebe278873b0aca 0x2112468cbc711a1 0x162c7a94ca5978e)) (q (w 0x12bc2ce8e929a23 0x111c1fe84a69d27 0x2f1c46c4ebd888a 0xf444794f4d917e) (w 0x19c22b4fb5862e 0x3d347da8c009f8b 0x51e0a38765117e 0x264c71885731ec9))))) (q (q (q (q (w 0x3d363b081470aee 0x31226bbc70d1aed 0x1da477b4f658cd6 0x1d844c98a750e9a) (w 0x3ee47a681470ad6 0xc5c46141479e9a 0x36a44b848c3862a 0x31d43b488ec9e9b)) (q (w 0x142c26885049f9b 0x3f3e17183e289a3 0x22e27e8c4b315d9 0x2eba7a6c8d31e9a) (w 0x3f2c42f4baf8aea 0x51c37986d10eca 0x3f4e0a386f31776 0x13427eac4090bb9))) (q (q (w 0x252c268c6d50d9e 0x3f667b388be9faf 0x3f6e46c86ef11a9 0x2f127eecc7511e5) (w 0x3f6c1e88fdd0dde 0x2f162ce86cf19a2 0xe2652cfc31949 0x300411c814b0416)) (q (w 0x149c30b8f5514a2 0x23c201cc0e50216 0x32941e8803918ea 0x28c7ec8917178a) (w 0x67c08880430142 0x2a0c268868b0d36 0x51c368859d1296 0xe63b28fd309e2)))) (q (q (q (w 0x2dbc01c8fd31f59 0x13461e88fcc8073 0x2dbe45b86f312ed 0x2f167528ca7117d) (w 0x69c53c80570299 0xc74124877f11e6 0xd7424e8f731ae6 0x257440885271656)) (q (w 0x15e08d8813125e 0x262434b8c6b0ead 0x46c58e80e300ae 0x12ec5d4852711b2) (w 0x69e3798f6680af 0x2dbc36886cf00ae 0xe40a3876500af 0x329e3798bba994b))) (q (q (w 0x3292752c7691e9a 0x51c01c8ea511a2 0xf4c1ea8db891a3 0x230c4df81eb10ce) (w 0x300411c8a511602 0x50419d838701ca 0x1f8c3b28fdb07c2 0x3a9465288d11b52)) (q (w 0x2dba461c1470072 0x234601c81470eca 0x29460a387651789 0x291a652cb1d11a1) (w 0x1a4420385fd03a6 0x1f24395872d0f0a 0x4543bd8783124a 0x185c38184bb0232)))))) (q (q (q (q (q (w 0x33447e441158b7e 0x4546c983e28f0b 0x28c3c28c6b0286 0x204c479885f162a) (w 0x1d943678761125e 0xf4401c8ba31f56 0x12ec29386170b7e 0x38c46181470e06)) (q (w 0x23440a38ca5034e 0x1bcc45e403994a2 0x396c4a241159312 0x1bcc6a98b01085a) (w 0x1d5c2c587030da6 0x69e36786d10d2e 0x2c042168e5b115d 0x1c0c36981a71aa6))) (q (q (w 0x1b4434b87570b16 0x309c45041a78d9e 0x1ad454f8e23128a 0x50c2e98fcf1102) (w 0x2c5425a8c6b0222 0x1c0c36b86f31026 0x1a5c1eb87570b36 0x69c7ec86cf0da2)) (q (w 0x51c3b28039022a 0x234425d88c30a4e 0x329c45c403994a2 0xe63b481470072) (w 0xe446183d11fb9 0x31d447741a78eca 0x51c0d386ef07a2 0x211a0d3c0391186)))) (q (q (q (w 0x134c2ea86fb0aee 0xe40d383d10676 0xe463a81471186 0xe426888c2828f) (w 0x1da46d34039828e 0xe40a3c765131a 0x3cdc43040398ec2 0xf8e7738354834f)) (q (w 0x16e02d821d0069 0x92e41f824b10c5 0x5bc06b83d50279 0x13462ce8a2e827b) (w 0x204c37dc3b30f79 0x1e160058003001a 0x194406ac0d50dd9 0xc043c247c98c9a))) (q (q (w 0x16c43e486b51552 0x3ecc66886950b42 0x134c26885750aca 0x2362268c3290072) (w 0x3cea3e4ccef0766 0xecc7a746fb8df6 0x6a32ac2670caa 0x52c63d8a310492)) (q (w 0x2a541ae8d730292 0x279c66780d90236 0xaec10d8b49129e 0x6e1338527055e) (w 0x5fc37d8bef0025 0x1952124c10301e2 0x15941248355027a 0x1c3c3e4801b0aea))))) (q (q (q (q (w 0x1b7437e87110e26 0xca401c814109a2 0x4f61e88bae8037 0x76c0ef80d50741) (w 0x4f41e8838b069e 0x50408180f118fe 0x1e1419484d307c2 0xf441c540d58072)) (q (w 0x35419483e106a2 0x5fc1d040d58282 0xd3c08186fb03b6 0x1c4c1c58c3f06a2) (w 0xe41f0814101aa 0x351c26d40d58652 0x3643128cc1191e 0x1f2457583511016))) (q (q (w 0xf840a083d10716 0xabc12583290a4e 0x46c24e413d8072 0x3a5c62c89e702ff) (w 0x11dc38887130e1e 0x4f423a8c7f08d6 0x3bbc6a8824b0f5a 0x6c06a82af0576)) (q (w 0x22fa00dcbbb0652 0x6e00d80d58eca 0x15a09ec59d1fad 0x6e00d8765175e) (w 0x15e2ba856508f5 0x6a0efc7651025 0x25da00dcbbb07a2 0xf8457a8baf1b52)))) (q (q (q (w 0xf4400d80390762 0x3f2c4bb401b9776 0x23cc46c831d1656 0x9265dd801b0eca) (w 0xc1c25a85751d81 0x1d944098bbb162a 0xe400d83a70492 0x46c09e88568037)) (q (w 0x6c7e0413d8222 0x1da471a401b9d32 0x6c4c986f30aee 0xebc62242498ec2) (w 0x15ac3a68b510cd6 0xebc45c424b8afe 0x92a1d0c5771136 0x1a5432c424b9326))) (q (q (w 0x15fc2b58e6b0546 0x92c36985770cfa 0xe412487690742 0x92e3b0801b1326) (w 0x3ee21d0cf9d0035 0xe861d0846b8496 0x2104268c3af1085 0x3d9c09e89168cab)) (q (w 0x1d844c98a35108a 0xe412583a10caa 0x4f61e8846b0036 0x1da447683a31171) (w 0x4f400d80390aee 0x1bcc51a42498492 0x30b43b0801b1326 0x2dc401c813d0492))))))))) (q (q (q (q (q (q (q (q (w 0xe41f0813d0492 0x40c07887ca8037 0x4f61b98f0a8073 0x6c3b087651f7d) (w 0x218400d87611c12 0x343200dc01b0ec2 0x168c74042498a5e 0x15ec2b48e6a8497)) (q (w 0x11ae10982868743 0x3e3a36ec2591c31 0xbfc69646fb9d02 0x19c479647858126) (w 0x230e76184ee8f93 0x3aca468c6770d71 0x334460449258036 0x217a4a7c59d0e22))) (q (q (w 0x2eec49287650ae2 0x12641a2869093cf 0x1a461008272868b 0x1c0c217861d0bfd) (w 0x7247688bfc945f 0x2a560c9891694a3 0x88c575c639051d 0x1324263817a95eb)) (q (w 0x2e8e39b8d4c9603 0x2afc10c822d07e9 0x2fbe3b28c42975f 0x302619383731c29) (w 0x242c44583ad11b9 0x1d9445043a7874e 0x31ae10c83f6985b 0x31d64c487651211)))) (q (q (q (w 0x3412635c22d18d5 0x7f44354c7b8e1e 0x2a8a647c9071116 0x3d1a551c7130c66) (w 0x9447504ca58c72 0x13cc08e879c994f 0x1e7628884bb1522 0x1e2408e843309ed)) (q (w 0x1e742c987b3136e 0x56208ec5110976 0x3c093823701da 0x19c40084127800a) (w 0x1c3c6b242378d0a 0x2402338c6330b27 0x2a4607286859c76 0x2c52667c72f17f9))) (q (q (w 0xef40d84cef96c2 0xa8c49682c29a1b 0x29ac0398c9e925b 0x29b2696c0050782) (w 0x159c40b4d4783d6 0x35460fc8b389a9b 0x25926b2c73d0dd9 0x12cc35b4da79c16)) (q (w 0x38261578ef89b53 0x3856424866b15b5 0x30c2671c62119c5 0x2dc22b4c3181c6) (w 0xc7466a87f69c33 0x38d60728a428fef 0x3cd271dc4fd0871 0x1c943664e5b8ce6))))) (q (q (q (q (w 0x24244e489069d33 0x396c4454ea190d6 0x29ee1d78a7a9cb7 0x3b1c55e821307e9) (w 0x39fa752cf7f0c76 0x3472208c4190822 0x12da68ec1510192 0x36cc6da44838906)) (q (w 0xfa40e388c69b6b 0x133409585069cff 0xc5c39486cc9d83 0x12342154ec38216) (w 0x156c0ce448d805a 0x2bde2e38af6833b 0x3b1e03486350515 0x2e8a773c5111f4d))) (q (q (w 0x9140924eef8e1e 0x18dc4ca41258f16 0x18c434986b0932b 0x38e0718b049df3) (w 0xad615982b51e7d 0x2efa6bbc42f1aed 0x31546544bbf8ac2 0x19a433b800898ab)) (q (w 0x1b443728d269e17 0x3cb618b8e889a4f 0x217279ac7591315 0x39846614f378ae2) (w 0x3d1e1bd81290666 0xcc41288f771985 0x4a41314f4d86f6 0x1d944c44263801e)))) (q (q (q (w 0x25f47388c749eab 0x3d8422a44fb89f6 0x3b440ac4c7581fa 0x4a407680690786) (w 0x2f5c1f44f6186e2 0x2df41e189e897af 0xf1c4c5875f12fa 0xd324f4c4fb101e)) (q (w 0x1c943e34f678212 0x2c5a7bbc6630f8f 0x6c41184f7f8652 0x217479a880f0792) (w 0x2b0c3288e009f1f 0xca47748a4f077e 0x39b42b5885c9587 0x262419d811514ea))) (q (q (w 0x26243a6866b1f1e 0x45619d8f8f022a 0x1cc4736857f10b9 0x262408a8f9d8e66) (w 0x1cc473641159f1e 0x19ac7364f8f8e66 0x1e2e164878a9f5b 0x792562cac51d25)) (q (w 0x3cdc4b541e58a5e 0x4541bf88390a4e 0x28c0928ebc9f67 0xd841af811314d6) (w 0x14c4b58cd515ce 0x10ec4a189d103ca 0x20343ac898b158a 0xdfc41c8959101e)))))) (q (q (q (q (q (w 0x16b4382837d10fe 0xc742788fb3022a 0x4964f488d711e2 0x49609283c11e69) (w 0x35f43cd81ad0299 0x262c05185950f0e 0x90447883c1118e 0x2cac1ae8991063a)) (q (w 0x2564495880f101a 0x16b443f811b07c2 0x12bc29d8eac83cb 0x4940f289748b2b) (w 0xdf41bf88391f66 0x4564f488d7022a 0x454092ce711311 0x21742b58fac822b))) (q (q (w 0x1bcc7ce874d14ea 0x262408a8e8683cb 0x1d8c4c4411583ca 0x45608a84fa83cb) (w 0x28fa27dc7611f79 0x3f41aa47878cc6 0x203618a89ec8f37 0x24ae20b853f1e35)) (q (w 0x1bbc2bf8f8f0e99 0x260c42e81e50cea 0x11ae128846a83cb 0x262a4acc05d1b91) (w 0x36f47e849758ebe 0x12cc049863d0d6e 0x21744078ba69307 0x39b24e8c7691212)))) (q (q (q (w 0x382433f866d0ad2 0x27a47be87d493d3 0xc2c5ba47d58576 0x27a642e87691212) (w 0x21742be8bc712d5 0x274446b8115117a 0x27a441c87631312 0x27462b38b5091af)) (q (w 0x227a4f4c3831cfd 0x38843ea8989076a 0x2c0a3eac115117a 0x1f546dec96b01ca) (w 0xc2c4f4883910ba 0x1da448488d703ca 0x1f5608a88bd101e 0x2dd441c857d1b79))) (q (q (w 0x23c41d5885d1312 0x79408a88bd0faa 0x1da448488d70616 0x194c71f82be8fab) (w 0x15fc358896b1cda 0x19f441c857d0ad6 0x21744c4889f16ea 0x45445e83ab0752)) (q (w 0x1da448488d70616 0x235e3ea89430c7a 0x250c1e08983118d 0xc2c46b88f10faa) (w 0x1f5640787691212 0x59246bc30f118d 0x29cc36b88c7061e 0x15fc2b58e6d0cd6))))) (q (q (q (q (w 0x262c3ad89890e6a 0x217440781bd0782 0xe220b2c7691212 0x7041f48dbd8776) (w 0x5944638115061e 0x242442e87d5101e 0x235c1f441658ed2 0x2622686cd0d11af)) (q (w 0x3c144b5857d0eb6 0x45445e81e50402 0x1f5443f81651286 0x242442e83c11316) (w 0x29ac4ba41658ed2 0xd0c07288390f26 0x250c19f83a9113e 0x203c2be896b1e0a))) (q (q (w 0xc5c10087691212 0x45445e816511e2 0x1e4e3ea887f03ca 0x8043c98e891311) (w 0xc5c0f287d510fe 0x45445e816511e2 0xe0c147416590ba 0x28ac63241e580d2)) (q (w 0x1e4e37786751352 0x1f560b28f3712f9 0x3d540b28e7112f9 0x311c10589b8901f) (w 0x20e659884df18de 0x389242ec2e10d3d 0x1d844c9487f85ea 0x198c59e89f0913f)))) (q (q (q (w 0x4541c288bc91e3 0x4943ea896b101e 0xab208ac16512fa 0x1d7c00a41258026) (w 0x1f561e387ca82cb 0x204c0ef87eb0eb2 0x1f8c00680030016 0x203e2be87ce83bf)) (q (w 0xc00585770f9d 0x264a0efc1df001a 0x77c0b248bd8ebe 0x1f54006800b0006) (w 0x34001800b0fc6 0x5943b4884c82cb 0xc00581df002a 0x1e941db4165801a))) (q (q (w 0xede0708d2483bf 0x3cfc565878b04dd 0x14c603478b80a6 0x9b4052826e8fab) (w 0x302c1bf8158814b 0x10400680430fbe 0x1dcc0ef47e3837a 0x1fcc70587d683bf)) (q (w 0xc2c31c86b88faf 0x288425787d68fe7 0x59402083051786 0x11c0228e65022a) (w 0x1cdc34a8a831006 0x3e941e085548083 0x1a5454181c5012e 0x3e6402080810e6e))))))) (q (q (q (q (q (q (w 0x1fec1c287df0fc6 0x2c3ac87cb0ae2 0x204c3b287eb001a 0x23c00180570aee) (w 0x19a435740418aea 0x15ac2bf847a808b 0x202c072883880af 0x281c37986ef0fbe)) (q (w 0xdc02b86410cd6 0x1fec28f87ed0ff2 0x1f2c3b188130afa 0x2c02080150ebe) (w 0x2f0a01bc00d0006 0x14e41538483060a 0x19646ed83c10a0e 0x281c36986cf0daa))) (q (q (w 0x10c23c866b0d2a 0x2640478047001a 0x264c01b87d100ae 0x1d7c40987eb0f96) (w 0x10400a87630ed2 0xde00680030016 0x1d32020c6f3140d 0xdc3e740438de6)) (q (w 0xe001800b001a 0x452005c62b0229 0x17e421d400d9336 0x11e2fc869e806f) (w 0x45202bc5f90879 0x173408a408f8b8e 0x2662fc89c2812f 0x4520b2c6050229)))) (q (q (q (w 0x182408a42a78d2e 0x10f630781148877 0x45223dc60b0229 0x184c08a45c78c1a) (w 0x9962fc82648b9b 0x452302c5f90fdd 0x18b408a46098c62 0x183638b81148c17)) (q (w 0x452307c5f90c7d 0x18bc08a46138c6a 0x18b631981148c57 0x45220ac5f90829) (w 0x1c3c08a462f8e2a 0x180e30181148c63 0x45212cc2590229 0x1a4c08a45cf8b9e))) (q (q (w 0x18d634e81148c67 0x45231fc6990229 0x97c08a4437886e 0x94e129811484bf) (w 0x452303c6070229 0x97408a425784ae 0x1a4e526811484bb 0x45234bcad30229)) (q (w 0x2afc08a46478c8e 0x1a765a981148d33 0x45234fc5f91159 0x2d8c08a470f8e8a) (w 0x1c5e61181148e2b 0x4523a2cc6d0229 0x2f7408a47d1998e 0x1f7e55b81148faf))))) (q (q (q (q (w 0x4523d3c7a70229 0x363c08a46c58d8a 0x1fae58981148fc7 0x4523f6cd6f0229) (w 0x307408a47ef9b12 0x200e6af81148ff3 0x452405cc0f0229 0x17c408a4813953e)) (q (w 0x22b667081148be3 0x452484c9e50229 0x36dc08a4943986a 0x25d654e811492d7) (w 0x4524a9c9530229 0xd5c08a495b92b6 0x25f65e9811486af 0x452030c0610229))) (q (q (w 0x277408a49899b02 0x252e4a581149317 0x45238ec71d0229 0x3ad408a499b93c2) (w 0x26e670b81149353 0x4524e1ce690229 0x3afc08a49dd94ba 0x247648e811493c3)) (q (w 0x4524f2cd850229 0x17e46e04a219db6 0x29766568114949b 0x45205fc0bf0229) (w 0x4dc08a49ff93fe 0x2a0e6728114826f 0x45254ecd050229 0x2be408a4a5394a6)))) (q (q (q (w 0x12862508114953f 0x45252cca590229 0x174c08a4ab79bfe 0x1b6e36d81148ba7) (w 0x45255fc5f91edd 0x17e47c84aaf955e 0x2be66c6811495a7 0x45236ec6dd0229)) (q (w 0x2e8c08a45938b26 0x19c633881149627 0x452551caa30229 0x3b1c08a4b3d975e) (w 0x2d8e2fc8ea096a7 0x4525d1ceef0229 0x31ec08a4af795ee 0x45677c8114975f))) (q (q (w 0x98a0f3c5f903cd 0x17e44c142638bf2 0x17e62fc885c9307 0x142c345858b0ea1) (w 0x8ec08885cd0fb6 0x309454489e31656 0xc741fb83f907ea 0xfa242ec0030e52)) (q (w 0x96421e4bc386fa 0x3f125e9c62d0c1a 0x1fea5eec63d0966 0x1d94447801b101e) (w 0xe4c3898c7e901f 0x2dda1c9c00310de 0x14c42804b778c3e 0x303e08788c4980f)))))) (q (q (q (q (q (w 0x28fa60ec431190d 0xb441304c2383fa 0x28600180a0986b 0x286220ac0030829) (w 0xc4634a198006 0x29ae0018a6a918f 0x2a1a4fbc00313ed 0xc4d84a878006)) (q (w 0x29e60018a789363 0x2ea58ac0031629 0xc56340bb8006 0x304e0018c12958f) (w 0x11da1fbc00307ed 0xc52244778006 0x11d60018474948b 0xfca1fcc00307f1))) (q (q (w 0xc17943f38006 0x2d2e0018b4a85e7 0x31fa5bec00316f9 0xc6654c478006) (w 0x2aa60018aa898cb 0x345a636c0031a69 0xc3d34c7b8006 0x6c600181b08f4f)) (q (w 0x2e3a409c0031025 0xc5d34b8f8006 0x24260018908974f 0x3062118c0030461) (w 0xc17b4c198006 0x266e001899a85ef 0x3b224f0c00313c1 0xc7684c7f8006)))) (q (q (q (w 0x32b60018cc8990f 0x1282663c0031e19 0xc36d44a18006 0x33260018f5e8db7) (w 0x3a8a665c0031b71 0xc7d14ce18006 0x34160018eb099cb 0x39fa68bc0031a59)) (q (w 0xc7524d258006 0xce00180329a5b 0x392a677c00319dd 0xc2084d358006) (w 0x31ae0018c6a8823 0x2942496c0031259 0xc7b04a518006 0x2b160018ac49abf))) (q (q (w 0x27a2495c0031255 0xc46b49e98006 0x34360018d0c91af 0x1bb2001c00317ad) (w 0x9c25ebc4c50c5e 0x2a22158c26f0562 0x37e47354d6f8236 0x360642c857f0ad6)) (q (w 0x15fc2b587311cd5 0xea444d8859143a 0x34d40488ed89b0b 0x36267a383d71986) (w 0x3636731812d0141 0x543c2828105e2 0x3d1c1bd8d890662 0x1e162bf8dfa8503))))) (q (q (q (q (w 0x25ea6c4c6ef1bed 0x363e0f5820114da 0x23b418b8d85067d 0x363c377867514e6) (w 0x2dae5b58b049b0b 0x24fc5ed8db78802 0xc3c5e5811497b7 0x235c1bc88c711a6)) (q (w 0x39ac41a83e11516 0x452545c57f0ad6 0x3b0c44d85bf060a 0x2edc54588ed0f62) (w 0x15fc2b58b311cd6 0x152c4db4a8b9b1e 0x7c20385c101be 0x17942ef8a131cd6))) (q (q (w 0x196c335867b1926 0x248c4a888591516 0x2a2e6c78bdb100a 0x15fc52387ef1bf5) (w 0x99c6108bdb09ae 0x23b226bcd8f12f6 0xd0c46983170776 0x135c42c4db99486)) (q (w 0x259c545898f1b72 0x30844bd89811b1e 0x2b1a26bc2671b0a 0x263e1bc83e9061e) (w 0x3a0a545c6ef1b01 0x30845ed87a71796 0x363c26b8a8b12f6 0x135e4b3897f04ce)))) (q (q (q (w 0x2a2e1858b7510b1 0x263c5edc3c3190d 0x135c545887a931f 0x2e9432444d7906a) (w 0x170420085db127e 0x20e426f8b3b0522 0x81c44d867d057e 0x290c0f58a6d12f6)) (q (w 0xc2c402892312a2 0x2162324c52701ca 0x25fc32488d3174e 0x2cc2324c4d712ce) (w 0x259c29380e51b1e 0x192426b897f10f6 0xa9c05f89a889af 0xb4c58a83da817f))) (q (q (w 0x1ac475c81a314f2 0x399c46946498eae 0x26045218b471073 0x26a626b89050ec2) (w 0x226c3418b4711d9 0x26a410081f912f6 0x26a626b890512fe 0x2a2e50e8ee51135)) (q (w 0xc5c5458b2312f5 0x52545c905199e 0x1c6c1ce82a51bba 0x1a540dd8ddb0cb2) (w 0x15fc7358b3b94f2 0x1d3436986cf0ad6 0x1d844c0801b106a 0xebc6b34ba5920a)))))))) (q (q (q (q (q (q (q (w 0x2e9432d867d1136 0x333c4bd8c210402 0x2e961338967120a 0x2e943778df70f09) (w 0x36442c8a8b11da 0x25fc26b8ccf1352 0x333c3a58e2a8f0b 0x26a642c84d712fe)) (q (w 0x1922545cccf0e99 0x20e25d2c2a70c5a 0x81c1d78a9b1e1e 0x226c54586ef12f6) (w 0x2a2e48287611302 0x68c14082d907b5 0x1a546688b3b0cb2 0x2cee10e80148503))) (q (q (w 0x15ac2bf82811cd5 0x2a2c3a686d30d9e 0x333c06c88591352 0x260400d883512fe) (w 0x259c26b89050ec2 0x201a140c78510f6 0x15ac2bf871b1676 0xc5c41c471b8576)) (q (w 0x1d844c08341062a 0x1c6c44d4807920a 0xe8c1d7885911da 0x20d458e8971100e) (w 0xa044b389050036 0x25fc26b878510f6 0x135e15d8f868503 0x58238dc53f1a59)))) (q (q (q (w 0x18cc358478580c6 0x201e316830b0cd6 0x1cc404b86330cb1 0x25fc72282809073) (w 0x547478f668503 0x14c434949a99406 0x2a2e31685c68d27 0x1d3259dcc3f1e2d)) (q (w 0xa9c3ab4c878cb6 0xdd41938f58999f 0x360633a87ea9a5b 0x98a504c0fd1411) (w 0x89c3cd4d858e26 0x363e08388588f37 0x2c5c54db99172 0x39ac77b8d3e9b83))) (q (q (w 0x1bcc42c857f0ad6 0xa064bf82811172 0x25fe59e80f50941 0x3726195832d0029) (w 0xa041d68c771135 0x37de52a8f8c98ef 0x1a226dac12d1b69 0x39aa6fcc7d7090a)) (q (w 0x23c2c94dfb8af6 0x2e4c43d4dff8016 0x3826140889b076a 0xa046ff89ed12f5) (w 0x1d644c04e17862a 0x8ec1408e171c43 0x2d761c18b5c9c2f 0x38961408b391135))))) (q (q (q (q (w 0x28c715ca6b1c41 0xa1c1c188351f2a 0x2544491830b0c72 0x385c406897b0476) (w 0xa040858315173e 0x38940f582051cb2 0xa0444d87431c12 0x385e2e583f89c13)) (q (w 0x2ce2712c3a110b1 0x38247414e3f83d6 0x388414087431cb2 0x2d845634e098502) (w 0x2eea5b0c25906ee 0x393a5ddc2810e86 0x1a421c4e458cc6 0x392e1bd86dd13c2))) (q (q (w 0xa02732ce210501 0x6f41184e678eb2 0x22e4734ce6506fe 0xa043a18e591c12) (w 0x17bc1688d7a9cdb 0x39c66ff808f0fae 0xf243628a871025 0x2c6c7358e7f8e72)) (q (w 0x3b3421c4e83811e 0x3a0c33b8e6b1d0f 0xa9c34e8e710cd2 0xc744764e83811e) (w 0x3a0a744c3c113c6 0x39b442c4e838016 0x8c40e38a6a9cdb 0x3a3e5dd8904838f)))) (q (q (q (w 0x43274cc31d1d31 0x3c5a6834f0df2 0x4361be832b000e 0x3a8637c8f8d06a5) (w 0x1be443d8e891d05 0x3a8e4698e091172 0x3a843748abd1b91 0x22e4111863906fa)) (q (w 0x32147514ea19c12 0x382445c8f8d0df2 0xdf41a94ea19d42 0x376a751c32b0422) (w 0x376e37184c5098e 0x3a962e782530ce1 0x844129862d1b0d 0x18bc2a388c29d63))) (q (q (w 0x10b43598a9d0c66 0x17ac22484450946 0x1ace005808f07f6 0x1acc75acaa70741) (w 0x18a40298f3f05c6 0x39b441a893f182a 0x2c43d81070df2 0x22e468c84c903d6)) (q (w 0x105c75a46b39c12 0x382445c86f90d66 0x10846e446b38016 0x2c35989f30be6) (w 0x382445c86f9011e 0x309475089808d67 0x27cc5e4832b11da 0xf8460786b3048a)))))) (q (q (q (q (q (w 0x41c698887b093e 0x2f2670488b910b2 0x17244ca87d5127d 0x20d42b48dfb0cd2) (w 0x2f240f5861f1cda 0x41c698887b0d66 0xf8442c849f181e 0x38e2359ce091172)) (q (w 0x25ec140889b0cc6 0x272443d4bc98d66 0x21640838bc9169a 0x25ec3318e091172) (w 0x2f26140889b0d66 0x26041e481b11a2d 0x41c4f98dc90eb2 0xa0470488b910b2))) (q (q (w 0x23b463b8ade9a2f 0xa041948dc90692 0x2c4c1d0434983d6 0x1be431882a71bb6) (w 0x345c61083491792 0x25ec140889b0cc6 0x22e442c81070d66 0xd261408e211c12)) (q (w 0xd241be8ea31351 0x22e437c8859020e 0xdf459d43499c12 0x1ace70488b910b2) (w 0x26a6193837106a5 0x308c49f8b2b1d29 0x308433181fd17ce 0xa0444d8e8312f6)))) (q (q (q (w 0x20d443d834912ce 0x2caa59dc8d31cda 0x2cec7324bc997ce 0x382445c8c850d66) (w 0x345e7448e2098ef 0x1acc43d828118ee 0x382445c8c8511a6 0x31de0bf89708d67)) (q (w 0x21ec1be8d2b1531 0x1bdc4bd86631392 0x22e4140889b0d66 0x24244c04d199c12) (w 0x7ac51f893f0eb2 0x198c1a48967169a 0x226c35986f712f6 0x346470488b90502))) (q (q (w 0x1c7471049098616 0x308c5e4893f12e2 0x242443d8c2103fa 0x20d41a489671a32) (w 0x1bdc4bd86631cda 0x226c70488b90d66 0x2fa446946b38502 0x234a359c2810d66)) (q (w 0x32e410c8c911a2e 0x38b44bd86f70d66 0x382445c889b0502 0x8ec6c3490990f6) (w 0x26040d882309793 0x216465c8e67049e 0x22e4484837d0d66 0x293449f424f9c12))))) (q (q (q (q (w 0xd244b38d870c7a 0xa0444d86631212 0x293670488b912f6 0x93c52682111971) (w 0x24243598e091172 0x2c5c0118dc8849f 0xdf418586b315ea 0x93c70488b91212)) (q (w 0x24267588cb8849f 0x382445c825f1971 0x24fa526c24f0d66 0x2a1c40986631846) (w 0x1bdc36283c912f6 0xa0443d8b3b0da2 0x93c1a489671136 0x24241a4ce091172))) (q (q (w 0xa0452687591302 0x93c3598e091172 0x18b43f68df88d67 0x18c46ff83490616) (w 0x1d0c3ac8981054e 0x93e359824f0502 0x93e12783c71cc9 0x39621a4c7390dd9)) (q (w 0x93e1408743049e 0x1ace193837306a5 0x279a409c08f1329 0x3df400a489b8e86) (w 0x22e2484c24f0576 0x27a526c1eb1e5a 0x2b94160409f8666 0x2bd631e8dba95cb)))) (q (q (q (w 0x2cee4768b1f11a5 0x1407b807b193d 0x234c612898097d3 0x1dc11d825114d6) (w 0x40c6e482bd03d2 0x55465c8a550da6 0x241417e837d0436 0xe5265cc24f1776)) (q (w 0xfa41be88b90756 0xbf414882d90362 0x234c18e82810e4a 0x2eec482824f174e) (w 0xaf403b8e2a9a2f 0x2eec482824f05fa 0x293268cc2811a2e 0x34641408d171972))) (q (q (w 0xa041e08e20949b 0x29344768cb9920a 0x121c25b4a4d9776 0x3f447ad8a209777) (w 0x293652688589a2f 0x346617f82f10141 0x21ea5ddc0b31775 0x6c4828a4d1d12)) (q (w 0x2412695c967106a 0x234a6ddc01b078e 0x259c41a8dbb1a56 0x32e2695c2811c42) (w 0x32e64b388350036 0x25ec6108d9f1955 0x28c382831d115a 0xf1c53588d30712))))))) (q (q (q (q (q (q (w 0x248c73389811832 0x2164526887b12a2 0x20d400d8905060a 0x32e44768d2b049e) (w 0x2ff25e7c967179e 0x23b2610c3d10776 0x39a442c4cb98332 0x34ac1c288b89a57)) (q (w 0x2f3c4b3828107c2 0x4247a149679d1e 0x32e44c04bcf8df2 0x21ec42c8c191a1a) (w 0xe241278305149a 0x32e64698a4d0676 0xd341a882271b91 0x34ae4b386f9049e))) (q (q (w 0x372204cc0991b49 0x1be45a083550832 0x31dc43d4b4192ce 0xf8a63bc835149a) (w 0x13bc1fd84191b92 0x293443d861b0df2 0x31dc29884c50b7e 0xf8e4b3897b11a6)) (q (w 0xf8c45c8cb91cb1 0x35aa1f1c2810e86 0x3cb447644198d9e 0x29345e5887a9973) (w 0x291c0f58b409ad7 0x30425a0c9670a7e 0x293443d8ddb0d16 0xdfc6954dbb92ce)))) (q (q (q (w 0x10642778dbb17fa 0x22e437c8b4107f6 0x234c1f1853f1ad6 0x2ff21f1c97b12ce) (w 0x306c1a94419931e 0x8047964b419b0a 0x23b4526887b0502 0x27445c8e8f0776)) (q (w 0x25ec4b383e31d1e 0x216426b88ec87c7 0x259c12782810756 0x306e10084d7868e) (w 0x25ec526887b1172 0x37da6c2c3e301b2 0x259c12786f906e2 0x2cd26c2c3e31b0a))) (q (q (w 0x36ee526887b01b2 0x6846e4c7111c41 0x21ec1408c51085a 0x36ec45c8101149a) (w 0x14c44b384c511a6 0x36ec45c810118ee 0x25ec4b38d8511a6 0x363c4b34c7787c6)) (q (w 0x22e41008b429b0b 0x36463b89051b0a 0x21ec4bd828107c6 0x306c43d43e3949a) (w 0x3644bd8a4d1687 0x2f5260dc9671b72 0x1adc5a484b71d12 0x7ac48282e3090a))))) (q (q (q (q (w 0x2b2c1738ce30d16 0x248c46982451822 0x1be460d897b12a2 0x293443d805312ce) (w 0x3962173c3e3127e 0x1d0c41a82e7013a 0x29343078c1b0502 0x2d0204ec96707c6)) (q (w 0x93c193841906ea 0x259c37c8c1b149a 0x37645e78b3a85cf 0x3bb44b88533098a) (w 0x27417388d3048a 0x25ec526887b049e 0x1c0460d83e3127e 0x314204ec9670df2))) (q (q (w 0x1062173cacb0882 0x23b4029883507a2 0x178417388d31e5a 0x80430d85bf0502) (w 0xf8c49f809d1172 0x1066526887b12f6 0x1a5458a84ad1cd5 0x36c4db854b1c42)) (q (w 0x10bc4b88d99106a 0x1ac435c868b0bf6 0x9cc13782e3047e 0x197417388d30832) (w 0x381c2f0865b0cc2 0x27445c820118c2 0x248c40287010c1e 0x186c140896712a2)))) (q (q (q (w 0x25ec2df8a4d10f6 0x2761f18037127e 0x8fe20b853f1431 0x259c1278f7d10b1) (w 0x541408f2d11da 0x172c45c81eb0456 0x105c4ca8d0317be 0x259c12786790c6e)) (q (w 0x1a2c08c8d4e87c7 0xb2405586b5094e 0x187c79f826f05c6 0x2ae2518053085e) (w 0x32a46858f8710b1 0xfec05581eb1242 0x14c223844508fa 0x254440288350a8e))) (q (q (w 0x259c37a824f0cf2 0xf8c49f842f0a2a 0x13c4526887b0c3e 0x2c5459d40ab813a) (w 0xc1c4d88bfd07aa 0x110c25186b5060a 0x16f4345892107f6 0x19e44b38a2f0c02)) (q (w 0x24fc2178515049e 0x293443d861f07c6 0x466384809d09e2 0xc144d883d917f9) (w 0x1d642cb4307849e 0x129c3bd84610f7e 0x353c36387470326 0x1066384842f0bf6)))))) (q (q (q (q (w 0x106434583070d69 0xa044a888050946 0x24fc28a824f0cf2 0x274278861f07c6) (w 0x21ec12288d30486 0x2eec1634243949a 0x17ec20cc68b0d6a 0x19e449083070b7a)) (q (w 0x24fc2178967049e 0x1c2404e861f07c6 0x21ec08c824511a6 0x29c1214307949a) (w 0x46418383fb0886 0xf8c49f842f0a2a 0x13c4526887b0c3e 0x30844694119813a))) (q (q (w 0x90e526887b048a 0x171402680e90685 0x90c517826f0d92 0x5479680c311da) (w 0x322c11582171172 0x2ac0a0811903d6 0x201430f83e3127e 0x93c15782811246)) (q (w 0x259c2698a4d10f6 0x304a055c09d0baa 0x1b7c3888a171526 0x1314760812b01de) (w 0x2e1c74041198a66 0x1bd46548ecd154a 0x13b2121c875042e 0x309445c88ed0202)))) (w 0x259c12789811ad6 0x60f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(1,869295895434567840),(4,128657491853445),(5,15638241382),(6,6789226074625289551974),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(13,5704785945),(19,4949472509238775234879745149796489),(25,108312969625746),(27,13423403111),(28,9371761230047985442942),(31,531481937547378695),(32,140204713017525),(33,139105000063157),(34,1071985919501574352),(35,1144045712696524903),(40,31435650374687562276347921),(42,9740061028098951421956),(43,14362927207),(44,62870636594534725597626501),(45,59243748495756043683463301),(48,65289927282490106413359206),(53,574473397201542202150809305240),(54,900803498022609028),(55,900812294115631236),(56,900812294652502148),(70,14942214005766452543494),(71,15369789542),(74,9334831714203461722261),(75,15772442726),(76,5172618634400920372840645967257703),(78,125359358795872),(79,9076626847212990832787),(80,11678236816),(82,468396903785332753),(83,3837319124235667931153),(85,123152215310423),(93,1450145),(95,1148557008570155110),(103,119859250946199),(106,138550545227828),(109,454892702174224403),(113,257522056795314166892698214405),(116,207993875130454222513822023684),(133,974901),(134,58337349278959048456372376),(135,12953501750),(138,1062978718166024294),(140,67707778957747613972242579),(142,95043462222458291947203576251559880482925205348466692),(144,1338772741642229448518014897012740),(145,10256777031044749778962),(146,8634058123377506631851),(147,4624845003556936266237876657873032),(153,7748456757111532191891),(155,7896035226495378194534),(156,819742003801809042),(157,8560226109437932511365),(158,824258249222332564),(159,963870386419851410),(163,17046683713),(170,869294245496037524),(171,70124191552762045392953493),(178,135805726416998),(180,222849155601905810708910620676),(186,9003042531802678059156),(187,75565907348601459046580370),(190,563017030409093165),(191,463918594066292761),(198,4501271293853754990623),(202,7969822189595405746312),(204,572013781484757033),(206,122608030015634),(208,609131789255712101706524459157),(211,9372044968370992652414),(212,4612154448320548937796),(213,3579064689608527888401),(216,106114550341789),(217,1071982619355881673),(227,140200686059673),(234,10847144907794861588519),(235,3726467505962992566307),(239,10967429190486405794223907274424893444),(241,75566940623001156505100451),(242,70125113998057619821199513),(243,125359560679527),(262,9002875898615861289024),(280,140200686059680),(281,1026915284316102803),(283,1067479020399337619),(284,382838957232390169),(287,8449631219985866236036),(289,5172603779724948783098008924692643),(292,9408947486809692741830),(293,77077655108106030602166469),(294,14462706750640181534754),(295,15033794656),(297,92919941062758),(299,96218610196582),(300,100616656707686),(302,96218475946086),(303,100616522457190),(304,819750800968704162),(305,74355690229874573739974759),(306,819750800901554279),(316,3726571092053426774041),(317,4353679326865300561939),(319,8781713130314444120229),(320,15033401440),(330,571990141984677923),(332,2150098839976533167854894152990724),(339,17114718310),(340,626461740068109465145184551058),(344,3837197511650619736072),(346,4021719004379605180441),(348,32439150157860),(349,102815948365981),(362,8818588603513530818696),(365,591806674035683027318484590732),(371,31133566426180300218638372),(375,14905257468874591666192),(377,106114751766686),(379,106114751733918),(385,8707732492637753811089),(387,628942759224976569565165576230),(401,17282012691426659095524608977703845892),(402,4501537032622934810643),(412,5071211541165355067697820354396340),(418,38085258972452033805811718),(420,77078097897519443577815218),(422,101167217803412),(427,609135717120774578350027063398),(430,3691298838),(434,524941586582277891113919782948),(450,68725181513781),(457,631424986902096203095028564022),(463,1139516820744904867),(464,1053965472402481248),(467,1135012671697289277),(475,454892702778204165),(494,1144019870683611297),(503,2109625640120602663034315274764292),(504,563001636575420442),(505,108312768168068),(506,109412279795844),(507,116009349562500),(508,124805442584708),(511,869294245226520597),(517,269896318663066720822047588356),(518,11953940561512800755716),(519,11953940565911115702276),(520,1053962173867958469),(522,9408884418819636011111),(524,71334888399424837295308911),(529,1026937276964864197),(530,954875284611965060),(531,1026932878649892996),(532,1026937276696404100),(533,1026937276964839556),(536,179226167279687),(537,179227241021511),(538,179227241136199),(539,118210990497894),(540,14362935495),(541,9076870068534930620518),(542,9076843043636752203878),(550,1053962173263577112),(563,14942340130748496445506),(564,1139511323186634900),(565,70126146975197199670255779),(568,959367887847833757),(569,100067035119783),(570,120407396073604),(571,129203489095812),(573,9076870068534930358374),(575,609131788111892360949530804372),(577,123159329702032),(578,130857454641328),(582,125358554259597),(584,8707917157816138596525),(589,9372044967270675587198),(590,56628540153878),(591,959372835784401053),(592,69218973125754596474650726),(595,237708971168674583382570696710),(603,1008921229187940496),(608,262469585527588075253608267780),(616,810733699196231725),(619,8264812434146472525844),(626,950371684984594581),(630,1031427131153162388),(637,139104597409857),(641,8191327264457341788313),(644,102262970482746),(654,535983887504547913),(678,529870376669163829950157144080),(682,56220954281838906400981132),(684,74357940935343790536409266),(706,46732801245209),(708,869295894494970001),(711,563006585048506404),(712,1053962173263855674),(713,1148545463496261734),(714,1031448024021803206),(715,12913288357932669026334),(722,1144037465621479638),(723,1008928926708973726),(724,1144037465621479582),(725,1144036915530088606),(737,1098978926540333209),(739,1071984267951915110),(742,9076870065234516426854),(743,15235047526),(745,6752323580378127450214),(760,1031434277441839206),(763,1062977070777794724),(764,139654017663079),(769,135805323763814),(770,100067035111527),(771,131404995551334),(772,15638012006),(773,128108474212454),(774,16577388646),(775,1049464070926041191),(776,729669461565677652),(777,128106594902118),(789,128108473950310),(790,15637749862),(791,16577650790),(792,17114783846),(793,16040943718),(794,140203773485158),(799,16040452198),(801,499958389490360388),(803,70125667499472766603804774),(804,77078245480485830719766720),(808,1067482316853887130),(810,810742501396193341),(824,1148542161136173158),(833,139103590375597),(834,139101106503744),(839,1648378493627318318),(840,3837377660034230853640),(841,7933059333877948137574),(843,1031442525658071142),(844,1031441426146426982),(846,1148545463496523878),(847,75866884406888206613766247),(857,9002835366219215044756),(866,140204511060070),(877,68613218786218541195608166),(878,1148526768912932966),(893,604185469892033728732838142157),(903,1148532267679088742),(906,134701919838310),(907,1148547113166618726),(909,69219342060636069860417682),(910,9408807862025627959398),(927,74357940935341590908985522),(930,40878588658308655252281199112474664996),(931,35667112131297494145056841),(937,4949482416688578056022603790172324),(949,14351864145614343290884),(950,14499438098204019703812),(951,9408965499557927657544),(952,71032730632416633300484259),(953,14647012050793696116740),(954,14794586003383372529668),(955,14610172612439680614406),(956,15089733908562725355524),(960,74357608907455764484284594),(961,14462598659850004201478),(962,65288783422205408773849233),(963,4612140928723895820324),(964,3252551),(965,17281708413190526589696146536373886992),(966,604184865318429923084078465157),(967,14124386227962115924295612256487645190),(969,9335097462319765684400),(971,237708063957665923211175526406),(973,9002826357370961207429),(974,160630226750391142434515309491985634607108),(975,48384216080403),(976,30528623955072464741277704),(977,1135012671696379957),(979,1148557006690852966),(982,89070240825423),(984,55529297059885),(985,14610298737421724516418),(986,900808995714924616),(987,8449568153097066619037),(990,774708206148550700),(994,756693807639068712),(995,68726724976685),(996,9003069581441411424420),(997,1144003375592931454),(998,1026909785281298532),(999,89070912028804),(1000,1071984266945257574),(1002,31435871668052554829561881),(1003,1148547662922252390),(1005,963859390498111574),(1007,140203102093414),(1009,139103590449254),(1011,35667370430758767548620841),(1013,1099008066819752038),(1014,1108014716520022118),(1015,129207046316134),(1017,1062975420101042345),(1019,160626238498426985074362314996870866403332),(1020,69218936178212807294337126),(1021,954852191243370580),(1023,810737003167514676),(1025,9408884421569287618662),(1027,1139539911294394470),(1029,8781695138458540515430),(1030,563005482449936429),(1031,729663412841750553),(1033,1062975420436652134),(1035,9335106463470900674584),(1044,729666712316706840),(1047,1031423832416952468),(1052,1139540463868788838),(1062,864780198695960640),(1065,128657491853468),(1070,40877046982260345371783521509178679321),(1079,819744202422255670),(1087,1148547662922244269),(1095,1134996176338190460),(1098,16980459733),(1101,8389140505),(1103,16980598849),(1110,125906229502054),(1113,138554169589844),(1118,16980598881),(1121,604185469781294710348062105748),(1123,12953542800),(1126,7895936133009253769302),(1128,1044961021591658672),(1131,106115422945440),(1136,8560271153681214808240),(1139,9298217461874705612844),(1144,4612140914978658295849),(1148,65893098789592479042961548),(1151,130307496837164),(1156,8265100714557383409760),(1160,1053962173800874068),(1162,14698586236),(1163,3691421718),(1164,1026913084486623269),(1166,1099004214770999398),(1168,8707894651364685938852),(1170,138552692711449),(1172,4501537037571811065906),(1173,8560320691627378376857),(1174,8707921654818763284620),(1176,62870636635070970534658181),(1178,5354813653491273922465216791248900),(1180,334878394885607740970786123729457201225736),(1185,74357387276285060783947878),(1189,1148555359034204262),(1191,140202833797333),(1193,129205167038566),(1195,8560230603689764896913),(1196,70126146975193350909665413),(1197,40878710345366445172223426327276044390),(1199,9372081002112122069045),(1201,1135012669683114037),(1203,15034122336),(1205,1108014714238320742),(1210,7933045818130055766118),(1214,8191327264457543041126),(1215,69218973125754597682880614),(1217,9371851309737919520871),(1220,9003042540048679772262),(1221,9408884421569489068134),(1223,12953510041),(1224,423386749323370518),(1225,16980598910),(1226,1062975421309165769),(1227,454911946580967497),(1228,8412616119797450186810),(1229,9408852905716872323174),(1230,7379512873936181411912),(1231,130855844028592),(1232,9076798002144061595846),(1233,14647012061241271173124),(1234,138551887667272),(1235,109964048703560),(1236,9002880403315805683860),(1237,7379562389336584855597),(1238,1071984269763879057),(1239,83021047193650),(1240,11879686302),(1241,869291496448458905),(1242,130300517498940),(1243,2150158270771006118228631549427716),(1244,75566313294082264026914918),(1245,32989040254996),(1246,1099007517265797284),(1247,1148527860974526515),(1248,1582191373794258791636246970105860),(1249,1148547661311844454),(1250,7416383839136856023180),(1251,3984965149814423920681),(1252,486445391383207977),(1253,837755296960454709),(1254,8707655931444088512657),(1255,9334867745748587855912),(1256,139104127459372),(1257,1049448671051579432),(1258,71335257271255916770336908),(1259,32989308690452),(1260,67103352950386161659338793),(1261,454896551270432809),(1262,9003074085041038983270),(1263,1044961022799421613),(1264,6789226070776260657254),(1265,56628540227625),(1266,1071986465297473638),(1267,16911966233),(1268,869297544232247449),(1269,454896551270432813),(1270,563005482315694125),(1271,31435797935126603150729241),(1272,270245118056177705),(1273,959366238378950813),(1274,1135012670756855861),(1275,123706736386201),(1276,9002853382267797348521),(1277,35667370430758769427669033),(1278,9076798002144061595798),(1279,9076870066881837711462),(1280,9335160511064274591925),(1281,117110337872019),(1282,9076770979996407218326),(1283,140204713083116),(1284,9003042531802677977221),(1285,1071984268623225001),(1286,8449514108801221181593),(1287,134702322122836),(1288,833265447134036008),(1289,3984965149811403948052),(1290,837758600931737658),(1291,7859114700806403817619),(1292,69219378967641615043338372),(1293,64382716314359581811826824),(1294,139105000005805),(1295,97318120980524),(1296,1148528417710415974),(1297,1098984424098439315),(1298,1098979476296114323),(1299,1139511872942653588),(1300,9297888682611179692156),(1301,1062977070509400240),(1302,1031448023216431277),(1303,463924643527991334),(1304,47834460618772),(1305,68010047216041584393093256),(1306,139105000128685),(1307,125906430894243),(1308,1098979476296245411),(1309,4706083584322330994628697533776004),(1310,74355727132375418508853392),(1311,486444290798067748),(1312,8449581680390569140357),(1313,30240126828564),(1314,70125667436400930001584260),(1315,56631627382820),(1316,9076626847213192241302),(1317,8560320698775009566884),(1318,15033770080),(1319,1139513522411446436),(1320,1144009973669503121),(1321,1139536611954204774),(1322,1098979476296278179),(1323,1139511872942612643),(1324,1139536611417333862),(1325,1098977826491883668),(1326,1139536614101950566),(1327,139652943757470),(1328,139649520476204),(1329,1135006073687121981),(1330,8560118008751278309512),(1331,8707705475438841536675),(1332,8560118009301034098824),(1333,17114341520),(1334,16980418724),(1335,17046929473),(1336,16912711807),(1337,139104597409979),(1338,139105000128717),(1339,270245117116358661),(1340,17114292368),(1341,454899300049461268),(1342,106114214789273),(1343,1058448728716058778),(1344,1062977070777671843),(1345,76473007667795487293243494),(1346,8560118009301436801160),(1347,12953460894),(1348,69822948237334),(1349,1071965574308085862),(1350,1148545462288375977),(1351,571990141984718890),(1352,9334917227613417316373),(1354,52230493741087),(1355,2089303614319446410262867207127044),(1356,59380540940324),(1357,35738087759908),(1358,609136625364764877852272533606),(1359,9335151505514421616742),(1360,16980271275),(1361,1148542162075721830),(1362,140204578537635),(1363,1099007517265797316),(1364,11879653534),(1365,12913288357932669026327),(1366,900812295524974729),(1367,1108014716520284262),(1368,1139541563380924624),(1369,1148557008972873936),(1370,3984965149813551734804),(1371,1031433178601300070),(1372,60453080139246041629401236),(1373,9371630605862749773845),(1374,8560320698775009304709),(1375,1067478471247413351),(1376,9297996750855864770585),(1377,626473226486754321905472676012),(1378,1148541614467653825),(1379,12953510032),(1380,102816619397184),(1381,3800358072196287201288),(1382,3837386668332997222436),(1383,9372080991117005791285),(1384,100063477383175),(1385,64684246666843662741479449),(1386,7932928714643804045465),(1387,628941247846624910751009652919),(1388,270248416792387625),(1389,1139539361471373376),(1390,32439150157865),(1391,4612172464368527048740),(1392,73753035317191153861173381),(1393,328785314464317460),(1394,584378427566128469632441680012),(1395,531457195314110505),(1396,584378428746742609997659922589),(1397,8449437544858776797320),(1398,1062963874759049385),(1399,1062977069368484009),(1400,382835108740366361),(1401,90714071851061),(1402,7416419876731041906841),(1403,9003074083387744747622),(1404,1139538264443166822),(1405,3246955742287815188500),(1406,108307801612308),(1407,454911946580893716),(1408,959382731590189211),(1409,454916894383218708),(1410,31435797948646748888268820),(1411,7969961814379738636420),(1412,486445391383535689),(1413,48384350789700),(1414,17047142519),(1415,968375087236694163),(1416,56628808704041),(1417,77078097897524390775898214),(1418,17114259600),(1419,1031430429688086697),(1420,609140250924671058331470971027),(1421,1099004218328064201),(1422,5839167508),(1423,64875145912358),(1424,8707786535833684967581),(1425,454899300452180009),(1426,30528956009983187666411556),(1427,531485236082286662),(1428,463926292795432998),(1429,47832447205401),(1430,752158315597078536),(1431,48384216293396),(1432,396363500009848852),(1433,68723436593172),(1434,454893802491289620),(1435,1582191373794443236556237485244420),(1436,562980193548214308),(1438,69218862391245859177250918),(1439,65289853454972069885542548),(1441,67706044675519876451180564),(1442,531454996156563478),(1443,35738087759892),(1444,1098981125563646100),(1445,869295895434600608),(1446,869294245227561108),(1447,85771571798148),(1448,139104127500332),(1449,60755311598653848641806438),(1450,7342335617775384059986),(1451,3246874668697624141832),(1452,5571448183400665071686),(1453,108307801612370),(1454,70125113998057619821215897),(1455,4353868500592994476102),(1456,905329640255856742),(1457,68915856024422285364953133),(1458,869294244891959449),(1459,6899875012220888047756),(1460,1144045712361414830),(1461,3837377679278167588900),(1462,396363500479750164),(1463,1103499564772147252),(1464,864793395117391933),(1465,139105000063205),(1466,869291496448434329),(1467,3800322043399536713764),(1468,1044953874564718790),(1469,4353827965997123420182),(1470,106115154485408),(1471,1148555360376570078),(1472,1108005919353659590),(1473,130855642439825),(1474,35893375083005421655375114166913409169),(1476,869295893890916489),(1477,16980443365),(1478,1148518520494489624),(1479,106115154321565),(1480,32989040255012),(1481,270246217769132073),(1482,106115221528736),(1483,454896551404675113),(1484,6383294111765882896529),(1485,842267696707403820),(1486,65288783422208707308732549),(1487,3691421734),(1488,1144020420506493054),(1489,9408938485107660308582),(1490,77078245480484728254832742),(1491,106115154387101),(1492,14362787959),(1493,139650862653504),(1494,1067479020399444026),(1495,631419546071901722800456769638),(1496,91817140215858),(1497,1026913077574344741),(1498,9076798002144061104275),(1499,3837377677628765667349),(1500,7748434239113194012819),(1502,55531176370249),(1503,332154474597789664431181628708856704237720),(1504,1071985917890527405),(1505,869294245697364128),(1506,134698496720948),(1507,382838957366747161),(1508,8560158544446459510823),(1509,56628540252201),(1510,1026915276597567525),(1511,959369537115234437),(1512,567041525171874219228609716263),(1513,1017922379719188582),(1514,139650460467345),(1515,75566866754954021261688934),(1516,1044961020786090153),(1517,106115154321561),(1518,905332389907341457),(1519,1044961020786090148),(1520,58337386221993389181894808),(1521,837755300986986549),(1522,15973589168),(1523,486445941139071012),(1524,6862968006126955864197),(1525,65289410679062857581273236),(1526,486444290798067732),(1527,1053962173263904893),(1528,17046929533),(1529,8412471985915394564120),(1530,1062946280693907493),(1531,8191327264457341984921),(1532,8412670144302153113621),(1533,112711754424490),(1535,8449410519962276364451),(1536,382838957232504857),(1537,31435797948646749693878342),(1538,1058442681066487971),(1539,74357129229059453252870342),(1540,9002835366219214913669),(1541,729669461565677620),(1542,1112518865702125732),(1543,12214337590),(1544,495452590638030889),(1545,8191327264458147430550),(1546,123158725328985),(1547,1144024266716463193),(1548,1148524020201029789),(1550,807172572763133256171920867363),(1551,6494033130150792765585),(1553,3984951630217771065385),(1554,69822948237350),(1555,3726571101399275610137),(1556,604184865318429938479321612420),(1557,837755296960454701),(1558,138550008356908),(1559,3837170490052855488520),(1560,396363501351936005),(1561,1582191373794258791633498526580740),(1562,819752450236145826),(1563,30528623955072462795079700),(1564,1139548708125474840),(1565,2576059158259343650326785458044932),(1566,1053962173263740972),(1567,1098979476296147091),(1568,9297974263098257735804),(1569,1053962173263904832),(1570,1053962173263806516),(1571,75566940622974765004636292),(1572,1139541013557887076),(1573,69218087537911223741988928),(1574,3837107435809445978117),(1575,119792354467904463218360025467838519214084),(1576,463926291654434857),(1577,463926292661215268),(1578,73752924587170621149184163),(1579,47152018080079915230937104),(1580,1053962173263822902),(1581,75566940623002805772632227),(1582,334878394236491395816100643687565768204296),(1583,8744225120831488237609),(1585,48380189507591),(1586,69218973125745250625945748),(1587,130857454665837),(1588,604185469892033728732838142116),(1589,1031440325292630162),(1590,1058471818124632210),(1591,50033685340180),(1592,1139539362880946240),(1593,1053962173263708200),(1594,37887379405293939354674200972111290504),(1596,2474746156930573076588095393259541),(1597,108314177724548),(1598,10883876259756947587076),(1599,534855083523274103454310801556),(1600,3247009785483343634437),(1601,69218087537905727257641108),(1602,1098984424232886420),(1603,139105000128621),(1604,3837251552646923583513),(1606,76471458001670711253639192),(1607,8412580083309285474341),(1608,1098984424232886436),(1609,486445941138989091),(1610,3984965149811403989012),(1611,100067638698036),(1612,382838957635182617),(1613,1139548708125704244),(1614,139104126992484),(1615,6862909457681928568972),(1616,3837125451857222836232),(1617,1135035763589218428),(1618,1031438675689709737),(1619,55617339989819574940057736),(1620,9003074083389556687011),(1621,2393517471826331020040672383205380),(1622,1031419433430794380),(1623,564532698138107373520033136656),(1624,4501271293853754974231),(1625,118780208786929396962467846),(1626,1044961021390299300),(1627,31435318297265438485454873),(1628,8264979083278489657380),(1629,116561655046169),(1630,31435318265738591692202009),(1631,50033685340228),(1632,31435797948646747076198405),(1633,9408663734191557648528),(1634,55617266090219750353051716),(1635,534850852282936980198168666248),(1636,7416419880579332604062),(1637,7416419875631530279070),(1638,64080447601127274652033046),(1639,1148555360443547750),(1640,140204243247326),(1641,292185285143085369019565654038),(1642,531457195313979417),(1643,499956736397221924),(1644,4501537032622934736915),(1645,815240603533221972),(1646,51989713908682455394680964),(1647,481942341511651369),(1648,7416419872882348507272),(1649,3800358068347996520473),(1650,62871558972274656884695180),(1651,8781713156154645340357),(1652,9335119983066211582004),(1653,7342335617775384059989),(1654,138550545735732),(1655,9408744802284324855974),(1656,1143998427992055934),(1657,7379512870086816972872),(1658,8043699253277296402579),(1659,69217681669002059599462444),(1660,1031425481885515820),(1661,1044961019779457187),(1662,54431731851332),(1663,3984965149813753159748),(1664,3984951631867844042793),(1665,1044961020786155693),(1666,619044377583661507287331520658),(1667,4612154448320548675625),(1668,5172633493304110454576081011466310),(1670,106115422945437),(1671,604172774326037168582135316628),(1672,1004359347591618633),(1673,3800484178484351311913),(1674,14499438109751106387972),(1675,77076437384276694008635428),(1676,97318390276254),(1677,8560302678878136598664),(1678,100066363891861),(1679,4381515518200931344485162485579785),(1680,7822162666963474751634),(1681,1031430429688012966),(1682,869297544769175705),(1683,1130509621490065561),(1684,14757782585029880373266),(1685,1008907483748663392),(1686,9003042532902390931589),(1687,73752334255334215747051668),(1688,1031430429688012948),(1689,463042169349179571497212215443),(1690,95668317429913),(1691,382838957232463877),(1692,138550679445558),(1693,8707908163812835106949),(1694,101167216762901),(1695,139104597410027),(1696,869295894494945425),(1697,11990680904179520684036),(1698,604186074354943536047022768328),(1699,16980418597),(1700,9002970490153102155909),(1701,905319193217540233),(1702,1139539362880618520),(1704,562980193548214313),(1705,4353854988144777797702),(1706,9334881263146218397865),(1707,900805694293991495),(1708,531454995149824019),(1709,6161744005855139651654),(1710,56221544649715656311455884),(1711,60755643703105816869675155),(1712,574464631308560197744541761685),(1713,139654957015166),(1714,74357940975877835846017202),(1715,3984965149811873849380),(1716,129757941997617),(1718,1031449121452834983),(1719,572004985391734809),(1720,118780098020886115820675078),(1721,3800421139085892444185),(1722,11419141317886702109080378855371554576453769150468),(1723,3800425643785031442457),(1724,100066833784994),(1725,819750800968704165),(1726,1582191373794627758048966672064521),(1727,99517815881786),(1728,1139544861512597606),(1729,3800421132487614578713),(1731,8560158544446459527332),(1732,139105000055013),(1733,9335115478367811158212),(1734,455617249233495442757501714565),(1736,3837377668281373466660),(1737,4353900032388126613551),(1738,65288746528717261757423752),(1739,9372085528807668424830),(1740,968391031162069145),(1741,1139541009127276584),(1742,32644834507274265884655636),(1743,31435797948646747076239365),(1744,9335106460171761852500),(1745,6899798442230055862412),(1746,9408938480160462266546),(1747,529902413682989954691817087001),(1748,1071984268153323665),(1749,8560118005452542083217),(1750,1026919682362613907),(1751,138551351042112),(1752,1026937276964839561),(1753,7969822190145161576581),(1754,4381495706021814930979194659872912),(1755,3837377679278167629860),(1756,1008923424519356468),(1758,7121285487299111747736),(1759,139102448779348),(1760,16980418662),(1761,4807505549160268381303404256886916),(1762,1026920231715643492),(1763,9371761233896812986494),(1764,1112512267692253280),(1765,982944340424173133789904551940),(1766,1135006073687089211),(1767,125357748199527),(1768,70124486732196270763475077),(1769,8560118007651766509701),(1770,8560118009301034123397),(1771,609122116668419432823647404168),(1773,9408947493957122302163),(1774,5903665253400882323589),(1775,1135012664918409269),(1776,130857454403693),(1777,954875284611965077),(1778,9076626847213796245663),(1779,2150185509078721673959301611405318),(1780,31435650374687562141933576),(1781,999917328065290387),(1782,36876296268389996135145517),(1783,604184865318240770800217137285),(1784,999917878962077875),(1785,574464631308560197744541761668),(1786,7268485587786690797638),(1790,3726638666391285735444),(1791,140203101831270),(1792,619040748924423076706566578330),(1793,486445391383437348),(1794,1144042962843959422),(1797,3800421132487614603289),(1798,1139548161054695597),(1799,8449581680390569533588),(1800,941344691298836612),(1801,1139541012484030620),(1802,139104127287360),(1803,125909316288644),(1804,70125372288515545213837457),(1805,1148535565005275194),(1806,7121204404911619604625),(1807,71335183677956398759051412),(1808,139653010137184),(1809,130306759041148),(1810,128657894580320),(1811,9297974255401676275756),(1812,130307497607292),(1814,563006585048506409),(1815,396363501956145177),(1816,139105000128747),(1817,6899870508621260685452),(1818,382836208453320729),(1819,138549740429352),(1821,122610110759111),(1822,139654889193569),(1823,743162661684289581),(1824,106111261384757),(1825,53199119402182096639008866),(1826,563006585048571949),(1827,65289410679056260041703569),(1828,6644228134),(1829,77076917031147808721412198),(1830,9298059801251587727429),(1831,486445391383273517),(1832,954868682507943989),(1833,1053962173263970376),(1834,138551350796352),(1835,16913006689),(1836,138553499058272),(1837,9335119974268372779052),(1838,138549739921448),(1839,138551351377960),(1840,55616823408919120069165201),(1841,55617007930405251917725829),(1842,17047486560),(1847,7896021708000048857174),(1848,631423173218448596388965318758),(1849,139105000128741),(1850,16980590821),(1851,17114833125),(1852,140200685830198),(1853,579421832369809290518511001762),(1854,7822234731705210650708),(1855,1148538314993180774),(1856,1053968221517553861),(1858,73751264213555956528857220),(1859,1148548761561661639),(1861,125357748199465),(1862,130857722839121),(1863,15033958496),(1864,138552692973652),(1865,1148541614467653792),(1867,1053962173935091798),(1868,4612217497064990793783),(1869,9371900821843076448309),(1870,15705219196),(1871,55617340003333672759754888),(1873,9002880402215488741524),(1874,140199075274854),(1875,65289927187904619238072468),(1876,1139539913710534820),(1877,619044377030187124733630783666),(1878,8449581680390435315910),(1879,534852968530387177594783252633),(1881,138552692867137),(1883,1071986469257224337),(1884,130857723297937),(1885,9408970007007054176453),(1888,9076770979995400216723),(1889,572011034249224245),(1890,1053967671761666148),(1893,7969817698090406273160),(1894,140203706245335),(1895,207993875831552096154192756740),(1897,8707894651364685750405),(1898,604183655912936430039031128212),(1899,1062977069368483985),(1902,8449428540408032542774),(1903,1031423831544315944),(1904,8412616112100734443564),(1905,3837377684775725506565),(1906,292763116193030185),(1907,51682885673030),(1908,1139513522411446420),(1909,450567),(1910,3800484190580187258921),(1912,9335119974269716103252),(1913,828761848849571973),(1914,1139539363954860229),(1917,1031423832416919705),(1918,9002965970608408698964),(1919,7822234731704405164116),(1920,454910295165779973),(1921,463926291520135173),(1922,454916894383218724),(1923,815246651652546713),(1924,7896021710199340605526),(1925,130307497607301),(1927,454896551404675117),(1928,499958389288804420),(1929,9002839869818506780819),(1930,454899300183744557),(1932,970580657874948922719985008662),(1934,9371761230047717007486),(1935,9372085537605506277502),(1936,1031425481885515909),(1937,1031425481885556869),(1938,292764215905984553),(1939,116558433886297),(1940,138548666687512),(1941,9335119974269178806296),(1942,68723436593188),(1943,1139539359122522136),(1944,454911946580926484),(1945,14610379787920225026092),(1948,6678527593585029709868),(1949,1135006622772535420),(1950,770182610449481754),(1951,328789163828871193),(1952,138549740183592),(1954,999917878961954963),(1955,77075773269958246540673171),(1956,1031419433027993733),(1957,116561655931021),(1958,77075773301490041740353689),(1959,815242252061605928),(1960,6678464537692285845544),(1961,463922444504834121),(1963,81919522545746),(1966,1139536614907216041),(1969,130857723297841),(1970,139104127500388),(1972,139105066909852),(1973,139104597319853),(1974,76473302901284455144849452),(1976,139104597008557),(1977,118781315506006525321723908),(1978,46733271146515),(1979,68726255214637),(1980,30240126844950),(1981,7859128216003466666008),(1982,959369536578232467),(1983,1031430430090764457),(1984,6899897530218219479124),(1985,9002839869818506813524),(1986,31435797948640151952490501),(1988,127557107556497),(1989,8449451058406706356308),(1993,47832715681817),(1994,2393579372455478598790872412848132),(1995,4949363559935925648426429181608004),(1997,1071971074013790377),(1999,626453277144555715635190382632),(2000,16980418761),(2003,423386749323616326),(2004,7895737939986670592079),(2005,963835197349601359),(2007,138552223432800),(2008,3837377657285250457638),(2010,9408974485311604564019),(2011,454889953663721510),(2013,47834460495897),(2019,138550947840058),(2024,1062960024790573201),(2026,3984965149814424248325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c4d086950495 0x19e437a8ca90e22 0x5418385cb042e 0x14cc4698a410232) (w 0x131404e824f1b32 0xdc4b380ab12e2 0x1a2c1718e8c8233 0x30543008ce3088e)) (q (w 0x14c127809d0cf2 0x21ec21f8119106a 0x16f42ff4243949a 0x259c121893f132a) (w 0x274380824f0cf2 0x387c011823e8487 0x105c4ca845900d6 0x303449c40238c6e))) (q (q (w 0x2812035c4c50dea 0x92e4b382811b92 0x2e043768ebb15ad 0xd8c469871918f6) (w 0x17f4364824b0222 0x1ad435c868b0bce 0xfec21084490946 0x9bc17181eb00d6)) (q (w 0x20d460a805319c6 0x19e4011893f0232 0x25c426286f5049e 0x90c216870112ce) (w 0x21ec04e80ab0c3e 0x139c4904023949a 0x7ac12786790b7a 0x14c04e861f04de)))) (q (q (q (w 0x293443d8533106a 0x259c0118531127e 0x17f2035c0ab12e2 0x93c33c806b0832) (w 0x9bc0f58ce305c6 0x14c04e861f0e02 0x14c449f8533106a 0x2ac4b889670046)) (q (w 0x259a011ca4d10f6 0x17241d0406b89ce 0x19e479681eb1242 0x4661408967049e) (w 0x23b419787810741 0x131442c806b0232 0x25c4469871912ce 0x23b41e8898080d7))) (q (q (w 0x13bc06c8b330eb2 0x4661408967098a 0x85c2e587711185 0x52c00a885901b2) (w 0x281441a8111026a 0x105c63d80371b32 0x131437a824f0842 0x234c38c823b12ce)) (q (w 0x8c122806b12e2 0x2740558a4d10f6 0x25c437a806b0232 0x8c12288d312ce) (w 0x293443d809d0156 0x22e43db885880d7 0x234c4b3824f00d6 0x21ec04e8023048a))))) (q (q (q (q (w 0x14c41a406b949a 0x21ec2988533127e 0x22e208cc967149a 0x387c68180d909ae) (w 0x19e44b38637082e 0x366441a4243849e 0x90c49f803700a6 0x259c03582690232)) (q (w 0x234c04e80ab12e2 0x293443d8023048a 0xdc6cc8c1480d7 0xf141e385a88233) (w 0x3d14587854f071a 0x340c2e58a19002a 0x105c4ca8e1f1a76 0x1ac28681190c6e))) (q (q (w 0x8c11d824511a6 0x27433c80ab12e2 0x259c526887b049e 0x22e40f58cb8802b) (w 0x19e43f58281115a 0x259c12786f5002a 0x19e43f5822b1212 0x93c4b386f5002a)) (q (w 0x12a44e1402390b2 0x3645a1897a80d7 0x259c6dc8a4d0046 0xe842418bc0813b) (w 0x18fc055c967049e 0xc1400a81b10382 0x2f5c2a34119849e 0x2c040698ed50cae)))) (q (q (q (w 0x25c0bd83030586 0x2ac0cd866d12a6 0x259c0c483a10ad2 0xc1404e8023002a) (w 0x2aa069c24f0232 0x93c18280d300ee 0x34c31983a081a7 0x3882069c01512ce)) (q (w 0x90e00a8281054e 0xb0c5f481db0469 0x19b44a9830300ee 0xdfc12183a10156) (w 0x293408c83e901a6 0xc14011801512ce 0x1d0c72c8859049e 0x254c71240ab8502))) (q (q (w 0x259c069cf2d11da 0x25ec1008281002a 0x93c526887b0046 0x8d622584ee8233) (w 0x8d2121c98b1005 0x376c121870f089e 0x34ac73282a70c62 0x46445c8e8f060a)) (q (w 0x293412780ab0c12 0x27604e801512ce 0xa0400a80d3049d 0x27437c88b90402) (w 0x21ec011897b12ce 0x2c8c4404015949a 0x17ea011c98511e6 0x16ea04ec4950932)))))) (q (q (q (q (q (w 0x21fc4d889f70b42 0x12bc2a086370d72 0x145c3a340ab8cf2 0x4662968cb681a7) (w 0x8d600a857710a1 0x90e3b2876912ba 0x92e085861f0139 0x15c2628571177d)) (q (w 0x105c2ca853b154e 0x3a4a127c56d0dea 0xa062578a8d13ee 0xc2c51585eb03c9) (w 0xa044b0876111fa 0x12bc68d845b00ae 0xa0631c854100d2 0x2572181c30b16b9))) (q (q (w 0x258400a87631cee 0x3eac56288fc860f 0x93c4a4801b0a4e 0x25841838281105a) (w 0x93e31c810b0676 0x2e2c183c75912b9 0x27430e8937049e 0x92c43986390216)) (q (w 0x255430b809c8497 0x2e2a125c10b0496 0x92c2df89550c72 0x224c7b58014849f) (w 0x23943778add0ebe 0x19d4127887314e6 0x16fc4aa83070dde 0xf04472424f8496)))) (q (q (q (w 0x25741d883ab11fa 0x1521c6c8510aee 0x743b682690efe 0xd046008f75088e) (w 0x2524291833f0c02 0x34c4a687110492 0x42c01b89370c3a 0x125c24c84950926)) (q (w 0x1b2448980850fea 0x25841c685c50d8e 0x252202ac24b049e 0x20b447e82498036) (w 0x19e40558a2d132a 0xa044f888728157 0xe343648c01105a 0x258402a80ab1126))) (q (q (w 0x16f42df8955049e 0x90c47e40ab8496 0x25242ca8057158a 0x16fc4aa80550156) (w 0x15612789610496 0x2552055c76312b9 0x1d8c4ae872f1cea 0x92c2df8055002a)) (q (w 0x27202ac24f12c2 0x92e27982438d8e 0x125424986191805 0xa066a1840e849f) (w 0x214208cc6290231 0xe86183838d8afa 0x44409889171195 0x2534262859d1826))))) (q (q (q (q (w 0xf8c1d0896087c7 0x145c29180151292 0x20b421f850d0a52 0x103e24984950232) (w 0xe363b1838d12b9 0xec406c8a3311f9 0xa0220cc33f0686 0x44420c820103de)) (q (w 0x13e44ae86cb0986 0x14f41f1856f09e6 0xe844b0838d002a 0x1fd424b849509a6) (w 0xa06085891308be 0x232a1c6c6e31295 0x304c0888131168a 0x1540858269071a))) (q (q (w 0x252a134c59d0a6e 0x9a479688e50e76 0x1544ae830712c2 0x2aa134c0550fc6) (w 0x9a400a838d8fc6 0x25242008fab12aa 0x12402683fb0502 0x20b420784470886)) (q (w 0x124c08586290232 0x13621f8055092a 0x300a134c0550719 0x9a44aa82818c46) (w 0x9a629484950926 0x239433e87b11125 0x23f418583c10fae 0x18b43b1876912ba)))) (q (q (q (w 0x2584026887300aa 0x257459c88ca871b 0x224c0f580bf1546 0x23c37a89890be6) (w 0x25241c689550c56 0x134439805504d2 0x2aa134c9610b5a 0x124c22140bf817e)) (q (w 0x9a41fd8529092a 0x188c05f895484d3 0x25842d6805504d2 0x158c74040bf8ebe) (w 0x9a618587931eba 0x110c200856f1291 0x201c13489550c46 0xc1c31684950926))) (q (q (w 0x13443980bf002a 0x1d8447e426980aa 0xe844a4426984d2 0x20b2134c2690a46) (w 0x9264cd894f0492 0x1b8412b86c50141 0x92421c869d0b8e 0xa9c4d68a6b11fa)) (q (w 0x154316826912c2 0x540268873087e 0x10dc21e404d817e 0x1d7c4b040bf8c5e) (w 0xc2c4f442498f4e 0x1da412488fc84d3 0x4400487ac8493 0x15bc00a438d8026))))))) (q (q (q (q (q (q (w 0xf8e3198ab08743 0x158c1c6857f10a1 0x92400a84af07c6 0x182402a804d126e) (w 0x103e026893700aa 0x5220cc53b0029 0x14f400a41c5838a 0x11062d78014887b)) (q (w 0x52225c5770029 0x6fc00a41c38386 0x113e2b88014837f 0x52241c5730029) (w 0x15b400a44c38aea 0x12ae255801489af 0x52273c59d0029 0x168400a45158b36))) (q (q (w 0x14f62cf80148a77 0x522a3c5b10029 0x12c400a44af895e 0x12d625a80148963) (w 0x522b6c5b50029 0x150400a456f8b72 0x14d629a80148a83 0x5229bc5370029)) (q (w 0x16cc00a452f8a5e 0x72e0e580148ae3 0x522b9c5b70029 0x158c00a45618ac2) (w 0x15962b280148ac7 0x522bac5990029 0x6dc00a41b98372 0x7360e68014836f)))) (q (q (q (w 0x520e4c1c90029 0x16b42d240158b76 0x16562d685a68aef 0x12da2ccc5ad0b51) (w 0x16b42c044b78b5a 0x160e2d685828b03 0x15220e7c5ad039d 0x16b42a145498b5a)) (q (w 0x166e1d08dbe8a87 0x29422cec63917b1 0x12a40d9459f8126 0xe1bb80028367) (w 0x3392181c63d0605 0x99c4e745a18122 0x169e38487468b4b 0x1f522d4c46d0df5))) (q (q (w 0x1c2406945ad8c42 0x146628c8d768b5f 0x3e522d8c00b1ce1 0x1c1c42e45b38e16) (w 0x16de386879c8b6b 0x14d42dccfa71299 0x2a1c31f86b68b77 0x139c3ab45e78142)) (q (w 0x29d42b1838c8bd7 0x1ccc241838c8c33 0x182425783e30c32 0x103c45886f30492) (w 0x125c24a8ee68493 0x103e2738bf687c7 0x118c0448dc1195d 0x1194042808b08be))))) (q (q (q (q (w 0x186e1d089488c33 0x100430d46218a46 0x188c3af86210886 0x24dc24a84930c32) (w 0x19ac1c646198492 0x124c140461b8ace 0x195e2918621892a 0x13445886f3153d)) (q (w 0x24dc4a48657195e 0x117c23180890492 0x1a7623280850116 0x1a7453a861b0e99) (w 0x24dc02688b10de6 0x18644b0872f0492 0x23f400d882c8493 0xd3c64883750c33))) (q (q (w 0x139c2a6461b864e 0x125c12185a68d3b 0x253428b82438e12 0x12bc35c46fb8c3a) (w 0x125c24a824a8e0f 0xf8c4a4424b8e12 0x90e30e824287c7 0x1c2e25d851109e5)) (q (w 0x224c32d89c912a9 0x264c51a80411ce6 0x22c4379875f12c2 0x1d1e439824900aa) (w 0x315a3b8c0fd1699 0x2141108b4d0206 0x118c22f808b0112 0x1da447e874708ca)))) (q (q (q (w 0x1dee12480551162 0x1dec3d68c3f18ad 0x117c0458089010a 0xe7c379846508c6) (w 0x1d1c3b488fd06fa 0x8d412480551162 0x9262738cd0846b 0xcac5d147478e22)) (q (w 0x135c2b087ad071a 0x1dee277810901ea 0x88c11681011c21 0x1a64250845908a6) (w 0x182c20c897f082e 0x12861fd877a88b3 0x1f7c3bdc75912c1 0x90e121823512ba))) (q (q (w 0x21ca3bfc6230495 0x258402988cb0dba 0x13e418384470236 0x90c4aa86230efe) (w 0x20b449b84390e06 0x14bc21e8419129a 0x125c24a84930a1a 0x12844b04447846a)) (q (w 0x13cc18384430972 0x8d424b84950926 0x145c02688b10df2 0x1e0622386230943) (w 0x33443c9c30712c1 0x15343178561071a 0x22c04480850f02 0x135c232846308be)))))) (q (q (q (q (q (w 0x1e0649b8955046a 0x33441538ecd0719 0x1bfc38189610a9a 0x22404287810dfa) (w 0x1194231845f0116 0x2ec470478189ae 0x182425780150ac2 0x272223c4470f02)) (q (w 0x1e0630b85bf0e02 0xc1a223c955088e 0x15841c6479d846a 0x135c20b8637154e) (w 0x1bea223c4470dea 0xe3466886310e22 0x135c3ce89610ac2 0x1eb2223c447126e))) (q (q (w 0x187430046fb8432 0x1eb411d82530e02 0x42408080f51ac2 0x10fc24c849518ca) (w 0x42602688b10446 0xe0447e89e71059 0x134458823506fa 0x38ec121894c8c03)) (q (w 0x90e21f850d0a5e 0x90c31c86010211 0x1a744b04109888e 0x22404286ff0e06) (w 0x1194231845f0116 0x125424981188487 0x145c12587de8c03 0x2584273894d0872)))) (q (q (q (w 0x21cc314843f0f3a 0xe32084c4470212 0x2a9c125c54f09ae 0x1a7637a84170c6e) (w 0x111c34e8109126d 0x1a7654388e08213 0x1d1204ec5bf0139 0x196c439889303fa)) (q (w 0xa9c1718aa91362 0x182438789c30c62 0x1e744b0853b013a 0x90c0848955095e) (w 0x72c0ae470f888e 0x24dc3c084a08f5b 0x90c08489550e1e 0x232a250c94d088e))) (q (q (w 0xc1c08d89610dba 0x1dfc300887309f2 0x106471d882d126e 0x2534250850d087a) (w 0x255411a8497092a 0x90e22382430212 0x139c183c79d12c1 0x114a121c4470486)) (q (w 0x15d421b87ef0822 0x111a208c4af0832 0x14ec3c9424b8496 0x92c31986b71552) (w 0x185c4398937095e 0x90c30a86250c46 0x111c0848955046a 0x42611a895d0ec6))))) (q (q (q (q (w 0x2aa04ec6170139 0x1d8c25840ab846a 0x4bc0508d4b08b6 0x10dc11a895d12fa) (w 0x12c422d42438a72 0x14e429e80a11a96 0x202c16f82430156 0x182c21b8697011e)) (q (w 0x92e1118f128487 0x12541218ee71299 0x90e0848949092e 0x23f21f1c10907c5) (w 0x4244a4801b0e3a 0x20b41f1854d04ce 0x22422f84630486 0x1e4c23280850116))) (q (q (w 0x1841c64243846a 0x140426584cd07ee 0x1e744b0871709ce 0x1a5c12980ab0a6a) (w 0xf8c2a6862f086e 0x117c0458089010a 0x21cc305846508c6 0x3a1c78540618486)) (q (w 0x1e744b082a70fbe 0x18ac1118c290bde 0x22c437b8109011e 0x90e0308937009a) (w 0x17ca1f1c22d0df5 0x2ed41f184478016 0x110c29b84e707f6 0x258441686311f56)))) (q (q (q (w 0x1c143ce86010156 0x148c04784950926 0x22c437b81091292 0x90c4398629009a) (w 0x1862250c061126e 0x30a40188d2d1352 0x1bdc08489490be6 0x13e649b804d1162)) (q (w 0x148c24a84931be9 0x21cc31481091292 0x90e03089370486 0x133c3768739060d) (w 0x2a9c2f68677071a 0x2c27c83e30486 0x1284465860d064e 0x24dc02688b10dee))) (q (q (w 0x2522026c08f00c2 0x114a030c1090cae 0x90e21b8535095e 0xc1e21b853508a5) (w 0x4244a484971f52 0x128605584af0c12 0x144428f82430a99 0x117c0458089010a)) (q (w 0x4244a4846508c6 0x386424242438c12 0x3b341c68b150952 0x232c15384370fde) (w 0x1c0c38289610a9a 0x22c04480850dfe 0x1824232846308be 0x1abc153877a871b)))))))) (q (q (q (q (q (q (q (w 0x13e611a895d0916 0x186621b85350a01 0x125422d84370b71 0x16ec0848949092e) (w 0x125427c84231b62 0x1340848949092e 0x182403089368847 0x1344aa80ab0846)) (q (w 0x1824601893680c3 0x252424a84930c2a 0x108e02689550212 0x188c2008c670bb9) (w 0xe344b08937054e 0x4244a486bb0dfe 0x108c030804d12aa 0x4243108948871b))) (q (q (w 0x24da211c04d12aa 0x1841c684230942 0xe363b184ae80c3 0x186030823512ba) (w 0x124c0308281126d 0x25540848949092a 0x12246d84061809a 0x12bc121828188b6)) (q (w 0x153449b84370c12 0x1434288851f0a46 0x22c044808500c2 0x2524232846308be) (w 0x2552026c04d0212 0x22c438083e3013a 0x132030c04d00aa 0x1bdc30d409d8f02)))) (q (q (q (w 0x214030809d195e 0x118c22f808b0112 0x22c4084894908ca 0x14d47a2804d00aa) (w 0x12c40e6801480c3 0xf8e30f87e68487 0x1343808499092a 0x90c53587928847)) (q (w 0x161a249c535046a 0x172c6d285f30826 0xb441328cc70656 0x88c31d8a0d051e) (w 0x18429a82350dee 0x20b4439838100d2 0x22c408489490036 0x1d844b0804d00aa))) (q (q (w 0x32bc1f1849311fa 0x125403088cb013a 0x22c04480850932 0x1c04232846308be) (w 0x3bec4394061809a 0x2fdc6f888cb13b2 0x126400d882d0a6e 0x148c1278caf006e)) (q (w 0x4244a48061126e 0x22c22f84630112 0x1544588465010a 0x356c691409d809a) (w 0x1544588499092a 0x148c1278caf0c3a 0x4244a4804d0e02 0x22c22f84630112))))) (q (q (q (q (w 0x2fda02ac465010a 0x108c41688cb0a6e 0x23f402a88730c02 0x18449b8037013a) (w 0x139c3c94055809a 0x28202ac23500aa 0x1c2c4a640618372 0x252424b849500aa)) (q (w 0x2ac02687010212 0x207400d888a809b 0x1d9404a883a80ab 0x40c00d8829042a) (w 0x21607c805501e2 0x40c42682150129 0x21402a808981e2 0x33ec483408b81f2))) (q (q (w 0x33ea04ac6150c2e 0x84000409d8c72 0x1c0454c8d9d064a 0xcec75280950b7e) (w 0x99c0e888f70fd2 0xaec46e87250a4e 0x242c5d5809d120e 0x40c42680d90116)) (q (w 0x214412805501e2 0x61c163408b81f2 0x40c4268215143e 0x154045865b01e2) (w 0xb1a045c08501f2 0x2c8400940959362 0x172c2e781e70ba2 0x15fc72a84c2813b)))) (q (q (q (w 0x1bb2055c2a1024a 0x1562084c55d0abe 0x39542b241e78aae 0x26c415e40898112) (w 0xaec05582c4846b 0x301457440ab8136 0xd9c0f4424f842a 0x93c4d880ab056e)) (q (w 0x21341958215013a 0x310a04ec0f10206 0xe2c04e867f0cda 0x7a2044c08901f2) (w 0x44c11d81691e7a 0x2a4027814b04e2 0x2b9c6378c4f0f2e 0xc743828d9f19aa))) (q (q (w 0x1894293872503a2 0x2cb41b7409d809a 0x52c0a781110152 0x1dc11a40a9809e) (w 0x1db43c1818b0142 0x97c12d85bf064a 0x74447b87e903c2 0x367c15d88dd0e4a)) (q (w 0x13441285270c4a 0x1e5c597818c8157 0xdbc14881110292 0x2a439280ab03d2) (w 0xaec46e809d118a 0x149c31287e911ee 0x2ae02680d9104a 0x6b43cc879f0ee5)))))) (q (q (q (q (q (w 0x3641b781110292 0x74447b88250fd2 0x338c1f784da8293 0x8ec12f85bf1b26) (w 0x2a405580870292 0x237404e88c503a2 0x367c3f488f70576 0x36441285270c4a)) (q (w 0x139c30c88fa810f 0x137448681370802 0x21c35e86ff0e02 0x237404e88c50a4e) (w 0x1fa441288f70576 0x1b3c36a8e5501b2 0xd3c48589070da6 0x21ac0448a57146e))) (q (q (w 0x213410a832b0116 0x40c07c8055010a 0x2e3c5a5405581e2 0x21e2588454810b) (w 0x226364835b145d 0x22e364835b0bfd 0x32141a5869f0551 0x2a60098e7a813b)) (q (w 0x310a055c57f10a9 0x1cc444a41378ec2 0x215460088188293 0x2740cc88ce829f) (w 0x24444c9800b0afe 0x1cd447487310e66 0x8b410c87fb1446 0x88c0a488770dde)))) (q (q (q (w 0x23220c6cb8b14da 0x288c2bf809d0332 0x18dc3da88e30022 0x1cc439a86ef0016) (w 0x88c0a489930e66 0x6b65368219045a 0x88c0d6863710e1 0x2a0d6cb8b14da)) (q (w 0x1b9458c41e18332 0x7a61f08c0f0db2 0x3b741548b8f16f9 0x1bbc137823b03d2) (w 0x185453681eb0292 0x288c4c78edc83d3 0x264c37781e103d2 0x3cbc04e423594da))) (q (q (w 0x3b72127c731131e 0x2a12dc8211446 0x88c0a486ef049e 0x309412d82b794da) (w 0x29b4377805304d6 0x734563425b9326 0x8d612d823484d7 0x1bbc62e82b71715)) (q (w 0x148c5c586150db2 0x6361b8818d035a 0x2e2c0c68053056d 0x78476e418d835a) (w 0x3cfc0f0882084b7 0x8d40c6825b1446 0x2e2c53681eb0dde 0x7a20c6c1ad1326))))) (q (q (q (q (w 0x208c029800b1596 0x1bbc0c68a151446 0x86411681eb0e6a 0x6360d68b8b14da) (w 0x31cc0d6c57f107d 0x29b411187330e62 0x18e42f6418d831a 0x1b842448d8a83c3)) (q (w 0x6b60d686390cea 0x4c639803303c1 0x1cc437086ef0022 0x78633a8a6d0e66) (w 0x10e20f4c25913fd 0x8d655b8259161e 0x96e002800f045d 0x120a0d6c1ad03c1))) (q (q (w 0x1d7c24141e1917a 0x4c01987e2856f 0x1ccc39881e10022 0xde45a5432594da) (w 0x3da40de819918b2 0x2a418b8af11872 0x7844888591188a 0x6340d68267064a)) (q (w 0x264c39987310e6a 0x63653681eb0292 0x2cda0d6c04d152d 0x13461d41e1809a) (w 0xf8e0268776864b 0x30ca1f7c04d0f65 0x1340464413809a 0x108e0268466811b)))) (q (q (q (w 0x130222ac04d1955 0x1344e0445f809a 0x11960268de688c7 0x16ca233c04d1af9) (w 0x1341914489809a 0x124e02684a68647 0x35d224ac04d136d 0x1343fb4497809a)) (q (w 0x136026811c8933 0x1ccc4c982b7026d 0x3aca08ec18d0e62 0x2ea20c6c44f0896) (w 0x92637e8b0d0492 0x4215bcb7f0e99 0x19a433b84391d9a 0x23c2d88baf054e))) (q (q (w 0x129e3188cce8943 0x1bb2022c6330089 0x2cc2260c3270c1a 0x137607281f90a4e) (w 0x19ac702856b10c1 0x2304379874d14ea 0x2cc227cc99309ba 0x2304072854d8402)) (q (w 0x28743a689870de6 0x149c27c88a30cfa 0x15f44b744f99326 0x1824208455789f2) (w 0x13143178437180e 0x156622788608823 0x157626b85611c09 0x31a22afc417154e))))))) (q (q (q (q (q (q (w 0x179a2c3c6f5137a 0xc1a2d9c1cd0372 0x182429a84370502 0x7145be4281895e) (w 0x16662ad8598860f 0x3b540b18027167d 0x9e08086f906fe 0x16e6080837f02b9)) (q (w 0x2b1a2ddc55912dd 0xde40e5816100ca 0x2446da45e78262 0x96c0ed80328c03) (w 0x19a439e865912a6 0x23c31989bd154e 0x96e0df885483b7 0x240230cc5631221))) (q (q (w 0x146c4b2461b8ec2 0x7a630681e88c43 0x195e33486771221 0xa2234bcaa90d6d) (w 0x18f4383406780ce 0x1aee3b289008d3f 0x244236ec2d90141 0x215237dc67f0cda)) (q (w 0xea447447078aca 0x1c3e66889108e17 0x215238bc4b50d69 0x28dc3fd473d837a) (w 0xca41bf8a251412 0xb9417581e08eef 0x16b46718c2f03f6 0x23a23bdc24500a6)))) (q (q (q (w 0x21523bfc7771622 0x225c58888e91f16 0x246c3bf88310ef6 0x39ca3bfc93b0c3e) (w 0x1dfc45a4781823a 0x7ac2d6477f9796 0x20c457180d906aa 0xc7445a88e90eee)) (q (w 0x1dfc1b18313062a 0x1dde49d82450e02 0x1ddc37b8bcb1169 0x1dfe25a80148eef) (w 0xd8a3c1c6f70f01 0x119419086cd018e 0x3b344b7871f0d1a 0x1bec64985dd0a96))) (q (q (w 0x225c18286b10cb6 0x1ff46088d070d16 0x24ec122861f0e02 0x25a42df82670c1e) (w 0x225a063c96d0eee 0x119632d867d1392 0xc1413681fd112d 0x1a2c23286b105c6)) (q (w 0x25a430780c71822 0x91430f82670eee 0x1196257845a818f 0x25ba346c7311221) (w 0x2dd442a47778eb2 0x15943b3896c8f27 0x283c68747978ad6 0x29d433586188f33))))) (q (q (q (q (w 0x19ec77846198e9a 0x25637d80948f3b 0x1ece0dc81cd0141 0x1ad23dbccdb1731) (w 0x1e5c04a47bf9362 0xf0448083d50436 0x1eda04aca7900ee 0x307c1c5839d1a6a)) (q (w 0xe2e7c082bb069a 0x70c0dd87670f31 0xe2c11387fb1a66 0xca415d8f81012a) (w 0x26c41e88a7907a6 0x21541e0890107aa 0x25b45078f70812b 0x70c04a87768387))) (q (q (w 0x1d8c38386fa812b 0x2161b880848387 0x70e0e1867d12d9 0x1ccc055c0ab1221) (w 0x70c379874d0e62 0x1c1e18286ba8717 0x215216dc2db0585 0x2540e182db00fa)) (q (w 0x1d8c255407d88de 0x70c383807d0d6a 0x1b7203ec38b12da 0x60c03f42db832e) (w 0xb1c5ca8029015e 0xc1410d837d02aa 0xafc05782da80ff 0xa9c35a40af858e)))) (q (q (q (w 0x60e53589e3096a 0x25bc1e388cf063a 0x1fc43b87630eb2 0x70c04a88e9060a) (w 0x1aec03e838b12da 0x140203ec38b12da 0xc04576407f89ce 0x1ce439b8910812b)) (q (w 0xa9c304806b0c92 0x70e21c843a80d7 0xe2e7c18c3f1cf9 0x1b7656381cd0005) (w 0xbdc383c1cd07d1 0x72a3cbc3cb14d6 0xe040e345838b06 0x24043b28efe8f33))) (q (q (w 0x21dc28c88310f32 0x1ede4b488cf1dda 0x146441887591dfd 0x3bb443b87b712de) (w 0x2df23dbc969119e 0xc1c42a426b84d6 0x1f5630d87b70ebe 0x1f9e43b8c271061)) (q (w 0xd123fac37306ea 0xe5c1ca8191052e 0x28c16686cb0d86 0x17ec1d28ccd09ee) (w 0xdbc4748111162a 0x1ff4594823b07a2 0x10fc30b85bf0e02 0x25bc389842f0a2e)))))) (q (q (q (q (q (w 0x25a403e88970fea 0x6463db87d5064e 0x25bc0c883c71201 0x21520c8c7b70faa) (w 0x225c7168877174e 0x141a14bc96900fa 0x21dc73e80c9019a 0x9ac296854915f6)) (q (w 0x263c06c81a51062 0x283c6488c8516fa 0x1c6421f8037052e 0x186c14bc19112ca) (w 0x1e74335809886df 0x25bc4c9834f0e9a 0xc9c4b68a0f06de 0x24043b2819112ca))) (q (q (w 0x1f9c4804099852e 0x2641b8837306ea 0x2664b4807d112e 0x225c6898efd10ed) (w 0x25a404c88cf00fa 0xa5c3b28a0e852f 0xdbe3b48618852f 0x226c4b68a0f113e)) (q (w 0x122214bc2971062 0xe2c42a43738146 0x2594063887706fa 0xa5c480843f0322) (w 0x142a1cac099119e 0xd340d08d1d0ae2 0xdf4185803707d2 0x6444b280c710ee)))) (q (q (q (w 0x1b3c14b8901087e 0x198c70181eb0daa 0x2644678395141e 0xe5e03e889712d2) (w 0xe5c2a481a10699 0x283c3318e0303d6 0x225c1ca86cf0daa 0xdf401b896900fa)) (q (w 0x26446780c710ee 0x240421f819112ca 0xc2c3c941a1852e 0x240406388770342) (w 0x259404c88cf052e 0x238204cc43f0322 0x225a0c8c63d0616 0x64443b807d1c5a))) (q (q (w 0x12bc0e580150a9e 0x25a404c893b0a82 0x120c34686188343 0x153c0d0896d141e) (w 0x12bc2a081cb002a 0x9ca0d0c0991276 0x31d40b142979a3e 0xdd468988ce872b)) (q (w 0x21dc1698d4b072a 0x1a5455986b50c7a 0x25b4241879d1222 0x153c4b4807d112e) (w 0x5427380570a76 0x26449d84af0a82 0x684480876112de 0x6860d089010eca))))) (q (q (q (q (w 0x6821cac63d1519 0x321c54c41a184b6 0x38b44b68a0f1326 0x225c4b481fd0e9e) (w 0x7ac68b425b80fa 0x2aa41ca828f0142 0x21dc31e838100d2 0x26449d896904b6)) (q (w 0x49c0d78854872b 0x49e03483811cfa 0x1a2c2168dc30d5d 0x99400385fd0bfe) (w 0x49c145823b07b2 0x1f431e838100d2 0x25a430b85bf0e02 0xe5404d80991276))) (q (q (w 0xe5412d8876872b 0x66453988e8872b 0x196c331896d141e 0x7f44c788cf1532) (w 0x24044b4807d112e 0x357c13243978ec2 0x29a435b8e7d05aa 0x1a4185830303ca)) (q (w 0xdfc1cb88770c7a 0xe544b787611202 0x68216ac0991276 0x1e644b741a18ebe) (w 0x1a6c6f043038342 0xa340f582651532 0x1a431e8af514d2 0xd4c3678648872b)))) (q (q (q (w 0x99407c832b154a 0x1a9c093828b10aa 0xe5455486ab05f2 0x1a40d0896f0606) (w 0x25a403e863d0702 0x26449d82d50952 0xe5c12d896e824f 0x49e093887704b7)) (q (w 0x21dc0d08cc312dd 0x12cc093832704b6 0x49e04c893b05aa 0x260a0d0c75f12dd) (w 0x192c2fc425b861a 0x18f4257869f0d6e 0x25bc3af80991276 0xc2c30d42d590ee))) (q (q (w 0xb5643b896f05aa 0x2494379899306dd 0x49c418830b1202 0xc0e16a874f10ee) (w 0x24944c986f30c31 0xb543a781271062 0x12cc535436f8ed2 0x240416a80991276)) (q (w 0x7ac5e442d586de 0x1a2c1caca990bfa 0xb5435c86b70cb6 0x25a430b85bf0e02) (w 0x26449d88770c7a 0xb561b789010606 0x185c2df87010729 0x15fc04e8c908607))))))))) (q (q (q (q (q (q (q (q (w 0x1ccc0cc8911119e 0x1d344b788e90e62 0x25b4507804114e6 0x225c4e4865b0cc6) (w 0xb54133896900fa 0x18400a409d824e 0x12bc27382430792 0x6e429e801480c3)) (q (w 0x158c2418910824f 0x1c44668876512da 0x120c38741b989ce 0x25b438984410ac6) (w 0x2ddc33188cf052e 0x25bc0dc80571392 0x185c2df84af0ec2 0x25a40fe80991276))) (q (q (w 0xb5404e890105d2 0x24043b4807d112e 0x1cc40554099813a 0x25b4507879d0e9a) (w 0x2742b58854813b 0x1cf4118409d92da 0x2741bf875912de 0x1adc25a8a6a8157)) (q (w 0x16f42e641b9854e 0x14c1378d070476 0x21dc49d843903fa 0x18c430a862d0c12) (w 0x2f9448842d5854e 0xb542738ecd19a2 0x25a444b87630372 0xb5615386311062)))) (q (q (q (w 0xb541b7c3cb150d 0x2ac04e809900fa 0x27435d809d0eee 0x2c67389dc80fb) (w 0x244204cc2a70fbe 0x2c6c04c86691cfe 0x26603e808f0dee 0x195c2d88eb9158d)) (q (w 0xa9c04c84391d9a 0x1d9448087770fbe 0x27603e800b0dee 0x277435784811a89) (w 0x23c00586f700d6 0x25b2035c2a700fa 0x1f4005809d1716 0x2ae3ac896c813b))) (q (q (w 0xb5603e809d14a6 0x3b3448080990871 0x25bc3ef82a7124a 0x2bdc32b8a5305aa) (w 0x1f437b809d0446 0x1fec61f88548133 0x1f437b822d0432 0x27604c883106fe)) (q (w 0x21521cac515094d 0x264418809d16ca 0x2760df81628133 0x3aca16ac2d512dd) (w 0x26448086f71b02 0x133c1a4439780fa 0x1bdc318806b0cae 0x1fec1968099011e))))) (q (q (q (q (w 0x1f41cb822d0432 0xb7c5b4406b85aa 0x1ada04cc5ef0d62 0x1e0c05542d5896a) (w 0xf1c4b742df80fa 0x70442a434985be 0x8c416f896f14d6 0x369a1cbc2df12de)) (q (w 0x182063c93b018e 0x25943b180618a6a 0x25b416f896f02fe 0xdfc41880c70f06) (w 0x233c1cb837d10ee 0x1ae03e806b0692 0x1bdc3b2878112d9 0x1ae035890100fa))) (q (q (w 0x1f62f684810d5d 0x1bdc5128f230ff5 0x1da42cd40c7946e 0x92a0bfc76512da) (w 0xd1a125c6f70702 0x282010c021003e 0x4a40758e610266 0xb7e37b849a8267)) (q (w 0x34b414582f904c9 0xe04003805d12b2 0x126a1a4c2230dee 0x7d424a43978df2) (w 0x133e3798c908953 0x1792283cf0710c1 0x228c3318ab507fe 0x261c31184010a0e)))) (q (q (q (w 0xffe1cb896f05be 0xffc283c7651219 0x126e379849a87ff 0xffe1ff853d931a) (w 0x12a6332865f0951 0x3c1c45186630a79 0x14f643082df130e 0xb7c4c383811989)) (q (w 0x14f629e886101f2 0x152629c8b0b12f1 0x6522b8c25714c9 0xa346e38aa901da) (w 0x1854034838116a6 0x17e616f89870c2e 0x6540b1859f0141 0x15c42fc82531e3a))) (q (q (w 0x185416f89870c2e 0x14f42a4838100d2 0xffc4a3839712de 0x126e24d8e3c85bf) (w 0x14f61ff89470a82 0x152631e84af08b9 0x152204ec0f90139 0xb7c1fd853d0936)) (q (w 0xb7e1ff894700d2 0x25bc28f809d10c1 0x1a416f850d072e 0x2761c083ff128e) (w 0x64c16686430689 0x2dec59485fb014e 0x10bc2df84011ea6 0x371c01c834c85bf)))))) (q (q (q (q (q (w 0xe5e1be8c3f1472 0x228c3318cfd0bc5 0x3641a6815503d6 0xe5c379898d09be) (w 0x20f400d890d06fa 0x21821ffc861013a 0x2434379849b872e 0x14f604e883d0036)) (q (w 0x361c01c860504a5 0x86c15f81550c7a 0x196c33188a3143e 0xe3435b4155921a) (w 0x243418583030d16 0xc0e04e883d0036 0x18f4181815510c1 0x263404e883d0036))) (q (q (w 0xffc20089470a7a 0xfa438a81b082ab 0x2184185837d072e 0x27441e801b121a) (w 0x1bdc24d415582aa 0x6c4868155130e 0x20f4293809d107a 0x358c4c64155813a)) (q (w 0x554486896f0eca 0xc0c37c849a8607 0x26f20aac15512de 0x2e8448643038446) (w 0xe5e3b2838d82aa 0x6c4b786f9034d 0x27441e8155071a 0x55631d8a4a813b)))) (q (q (q (w 0x15a40d3ce9b1319 0x15fc0d3438d8ad6 0x23041c68e050af6 0x69e15d81890072) (w 0xe740b98bfb1c09 0x6c41df82f3034e 0x24344638077077a 0xe36336892c834f)) (q (w 0xffe46d8e351079 0x236a24dc56b1b2d 0x304429ec83d131e 0x1ad4441868b0aae) (w 0x4547d08987012a 0x25624d866b060a 0x4542ab8bcb0a79 0x14f64a3849b0cd6))) (q (q (w 0x20f43298bf515e1 0x220c31e8b750d62 0x231c47a83170a7a 0x15f44b780950966) (w 0x251c24d866b060a 0x155e18788c6812b 0x228c3d8853d11ea 0x23047d08987012a)) (q (w 0x19ac4c9874d0de6 0xffa29ec9470936 0x220c5d3830b16ea 0x25445182070a7a) (w 0x3e8437989871182 0x264c2be896f0e9a 0x2564a3849b0cd6 0x2541ffc1471219))))) (q (q (q (q (w 0x264c3798f1e812b 0x15f451f896e8937 0x19f44c388a3040e 0x230404a865b0cea) (w 0x2aec581453d8936 0x81c4418a1f16ea 0x1bbc4c38f050402 0x15f44b7874d0896)) (q (w 0x230429e8147121a 0x2564c980950936 0x28947798a550f95 0x14f61018c4c8937) (w 0xe320d3c3e1034d 0x11e467a87cb00f6 0x69e15d81a708de 0x12521c6c5331481))) (q (q (w 0x8f43b64571880e 0x34547b9835f0226 0xe479087ca8af7 0x307201cca37187e) (w 0x45c1f181e10f12 0x38452145e38236 0x69c43040e183fe 0x1d0c1d58acf11ea)) (q (w 0x109625584248757 0x169440c8c8d1045 0x20941be881a8b4b 0x1bcc10645f99422) (w 0x17f625786ae841b 0x29c230cc7611091 0x186e3af88550742 0x216c20084070099)))) (q (q (q (w 0x39c1fd86410fc6 0x158c58e84d910a6 0x212c3af87050906 0x186c25d85110fa6) (w 0x8f45e5875910be 0x72c53e404d973e 0x20fc3af86190c37 0x15045f5404d809a)) (q (w 0x1f3c7a887708c87 0x1bcc512883f073e 0x15040ae465386fe 0xd341ef819f1572) (w 0x2c7442a46579dd2 0x99c32b80d90202 0x72c1f482d30ca6 0x1d7c3a7835906fe))) (q (q (w 0x1864026884314e2 0x1d342b18e12809b 0x1d7c379873514ea 0x206408d8a89108e) (w 0x210a30cca71009a 0x206408d8619122e 0x6ec699404d809a 0x3ac53c83d307aa)) (q (w 0x72425880148c33 0x195e2738b150963 0x282346c4c907ed 0x1fa353c1c9036e) (w 0x1fe29784c50e22 0x334a35dc54f0b29 0x15040b046c38e02 0x18e445d470f80d2))))))) (q (q (q (q (q (q (w 0x3bc07f87da8e2b 0x1dc601787b48e7b 0x1dde0e5843d02c5 0x1e060e5877f158d) (w 0x1e023c4c02b1261 0x26f4155478194be 0xc046f286cf079e 0x2ffc23582cf1552)) (q (w 0xdec19882510426 0x263c3b088fa8557 0xccc661894708d7 0x18c02e82ab0f6a) (w 0x2aa4579828e8f27 0x251c1e883d911c6 0x23ec12588af0ec2 0xdec30a8793131e))) (q (q (w 0x1e6630e86171282 0x4b43cece63109d 0x1ed44ac8aa905f2 0x185c4a082ab0f32) (w 0xbe61bd86150c3a 0xf443ccc761128d 0x37423dbc7b111c6 0x1da447d47d580ba)) (q (w 0x330c3cc47e7931e 0x1fde3da83310feb 0x2aa405082551baa 0x1fee4c788fb06f6) (w 0x6dc0ac805d0fed 0xdec3f387fb025a 0x1e223f3c98f11f6 0x1da418681c9096a)))) (q (q (q (w 0xc341478a690f6a 0x83c0ab478980c6 0x9443db88910602 0x1743c987b51282) (w 0x263c47d87890fce 0x29a43b8415786f6 0xf644a34771851e 0x55c3b88aa90ec2)) (q (w 0x23ec1bd87890fce 0x8441454157931e 0x330c04e421184a2 0x884147830d0ec2) (w 0x23ec1bd82110f6a 0x1fd2108c327131e 0xc9c108877180c6 0x263c47d8157115e))) (q (q (w 0x263c3b888fa82af 0x39844274211864e 0x274661836d06f6 0xd4c3678dd70ec2) (w 0xc9c4c788fb06f6 0x9443898dd68ee3 0x3f43b087b5013a 0x263c47d837b0ee2)) (q (w 0x8464ce8211064e 0x1e643b8c9bf067d 0x23ec1078891075e 0x251a3c4c1eb131e) (w 0x22441d7846b0ee2 0x7ac3c487b5043a 0x263c47d8211115e 0x81c1d7833e88d7))))) (q (q (q (q (w 0x1dc64c788fb137e 0x9541b6837b0f39 0x1dc44488301050a 0x274c3cc837b00ba) (w 0x844457826702ae 0x55e235898f11f6 0xcc47a6830d1985 0x55c3da87990423)) (q (w 0x55e4c788fb08d6 0x330a1b6c6f91811 0xbc474f446b8662 0x1dc67a3884e85e3) (w 0x251c4df834101b2 0x23ec12588af0ec2 0x92c45783af131e 0x1dc23c4c98f11f6))) (q (q (w 0x25043db88af01da 0x23ec3c48761128e 0x1dba3b8c157131e 0xc0425a86b50eaa) (w 0x2514661867d0e5e 0x1d843b48765028e 0x55c19987711122 0x2db20abc98f11f6)) (q (w 0x3ac286817f1396 0x5640b080d901de 0xdec1e887690392 0x5623b7c0630252) (w 0xdec3b7859f19e2 0x51a2cfc0630252 0x167e199859f1986 0x174031846b0fb5)))) (q (q (q (w 0x103e29b840e88d7 0x25e23b7c0630141 0x1dc64c789030ec2 0x1741bd830d15d5) (w 0xdac7314789844a 0xdec4ac878d05a2 0x36323c6c6d70dd2 0x18e43c6479386f6)) (q (w 0x1e243b88cc310ae 0x1e364668f468f13 0x92c3ccc59f116d 0x263c48187890fb6) (w 0x375a3c4c7710e9e 0xcc4128821308d6 0x1c4c1bd8789001e 0x2a6c45b47898ee2))) (q (q (w 0xa2c16887928f3b 0xcfc0f58857051e 0x22dc3ed805717ba 0xc9c19983311546) (w 0x1dc41bd86e90626 0x15c12c428b80d2 0xa2c6618cef17ba 0x27aa145c77106f6)) (q (w 0x25cc19388b70626 0xc043ea47b58f12 0x1f6c1bd87b51132 0x392a3dac3330662) (w 0x1ede3b88cc30122 0x36407e8a7b116d 0xcfc6298ece8fcf 0x247c400814114f6)))))) (q (q (q (q (q (w 0x25cc49e898f1206 0x39bc45b87f58f12 0x5c554828f03d6 0x1fde031809106f6) (w 0x18c1bd830d14d1 0x5e23fdc7711986 0x285c37c8abf0212 0x72405e85430d72)) (q (w 0x3b2c0768f4702b2 0x1f6c51d812907a2 0x2aa4031871306f6 0x3b63b88cc30122) (w 0x1fec07680050fed 0x1dc466187891132 0x86c3cc40ed8f6e 0xbfc6e9828f0fb6))) (q (q (w 0x24403180ed194e 0xdec14587b51986 0x1dc43a7898f1206 0xa2e3c6877081db) (w 0x3c4c35987e70725 0x25dc5b788b70e5e 0x2c246298663040e 0x263c481837b06b2)) (q (w 0x1be4359428f8ee2 0xd403987928727 0x22dc2cf87db10ae 0xa3c4b2873d0726) (w 0x954128827d04ee 0x1dc43a7898f1206 0x81c3fa4035927a 0x5c1b688b700e7)))) (q (q (q (w 0x1e244b9862d0c7a 0x1e74475427d81da 0x8441e881eb1cde 0x1c4c04f898f1206) (w 0x9f21b6c37b0ee2 0x27c1b687db0e7a 0x3b4316863d006a 0x1dc4389878912e6)) (q (w 0x7ac147427d86f6 0xdb413e896518a6 0x18b43c48973006a 0xd6076863d127a) (w 0x1e4a107c20f0421 0xbc4466807b00b6 0x167c23587db10ae 0x1d3c4c7890306f6))) (q (q (w 0x3c2445b405b8ee2 0x16e3b8820f00b6 0x9dc10e809f0fb5 0xd444c820f00b6) (w 0x1dc4389837b01da 0xbc44e68792806b 0x196c42b830106f6 0x2bd417c85bf0bba)) (q (w 0x25cc1bd8301001a 0x11ac01a83fb0f12 0xcc1f988990ee2 0x1e4572400d806a) (w 0x10aa02dc46f0916 0x1e600284271436 0x120402d82770d71 0x18c17f80790916))))) (q (q (q (q (w 0xccc1e8809f1986 0x1c4c1bd8899001a 0x3601a87890ee2 0x122c13b82750d71) (w 0x330c03180790902 0xdec3c487710666 0x3bc50b405b806a 0x3b4664842881db)) (q (w 0x1e4236817900b6 0xa2c66183d900c6 0x14199812907a2 0xd43c4877106f6) (w 0xcc1bd8cc880b7 0x330c048803500b6 0x12d406040798ee2 0x1e24039897281db))) (q (q (w 0x1cc1a688b680e7 0x964006837b00f2 0xfcc01880170066 0x215a006c03500b6) (w 0xfcc006836b1cc6 0xd41bd825500b6 0xa141868b14801b 0x3404f846b0066)) (q (w 0xd43b8871306f6 0x7ac737879c801b 0x11ac1e888eb1bae 0x34007833104a2) (w 0x1c4c4c7890306f6 0x3c1c44c400d8ee2 0xe8c1d288b710ae 0x263c481800d1c36)))) (q (q (q (w 0x302c730400d8ee2 0xf440bc400f9086 0x37ac0cd855b0b32 0x4c4266813301ae) (w 0xc61bd8ea70a6e 0x4c41bd8e631091 0x3c144834033931e 0xb4c14281eb044a)) (q (w 0x23ec480803304aa 0x57c29b85390a66 0x263c098837b00ba 0x14e401b80308067) (w 0x2c3c753825504b2 0x263c019884d0666 0xdec38c81311492 0x263c07588488063))) (q (q (w 0x2122019c00d0062 0xc4019884d01ee 0x1c640988a49131e 0xc63b4800d06f6) (w 0x2e740e483691479 0x1c64098837b1b66 0x582019c00d0a6e 0x2fda01ac0630392)) (q (w 0x28438781a3006e 0x95412c8035147a 0x14dc0198b0715aa 0x3438c813106f6) (w 0x1d84460400d8062 0xaac4ac87fe8063 0x330a019c37b1552 0xdec19882131b56)))))))) (q (q (q (q (q (q (w 0x175404f87ff0e2a 0x16e1bd88c10e26 0xccc094800f1985 0x230402d82510ffe) (w 0x1504232400f86f6 0x1d84007405b80d2 0xcc1ec8030801f 0x3c00285d50e2a)) (q (w 0x9545548284801f 0x6540b181c90142 0xce1bd8769087a 0x229c45f872502f9) (w 0x221432a83cd0742 0x3c45d8033043a 0x58c0e480a1037e 0xdec3b4843d032a))) (q (q (w 0x1d641d088be8067 0x1e666188c100e7 0xcc099c7ff0662 0x57c0b181290392) (w 0xce3b4843d06f6 0xf5c460876900e5 0x4b40db815c80e7 0xcc03180730142)) (q (w 0xce3b4843d06f6 0xcc40318cc30061 0xcc07f80ef0ffe 0xdec01a80788063) (w 0x1ffc1988769087a 0x1ce01980ff01de 0xcc07f80ef0265 0xc345c240798ed2)))) (q (q (q (w 0x329c03c84b5087a 0xc4039812d02a2 0x3fc07780fb0ffe 0xc63b4837b0066) (w 0xce3b08b151181 0x3040b181871709 0x27a039c1c900c6 0x2ca452487ff0476)) (q (w 0x341bd81530052 0xa45ac81588053 0x22bc287842f00e6 0x1c24060848d17ba) (w 0x392c55484b500ae 0x12ec45d84f106f6 0x2304389800d116a 0x24400780310ec2))) (q (q (w 0x1da401981c900c6 0x1ffc03a80ec8063 0x329c68c81c90252 0x1ce031837b0122) (w 0x392c25a80290181 0x1504457807302b2 0x3445d84f106f6 0x3c3b088c10e26)) (q (w 0x34643b481c900c6 0x3e01980910062 0xc400780730069 0x3e1bd87690066) (w 0x11fa014c0631629 0x1732018c375064e 0x164c15386090872 0xd6259813a8067))))) (q (q (q (q (w 0x28ea02dc63d00b5 0x2aa466580a1006a 0x190424a40358c7a 0x1d625985a080e7) (w 0x1aea03cc43d0f59 0x19bc7b640ed8346 0x3fe08e874d0ad6 0x15f4227875b1141)) (q (w 0x15f4450412d9146 0x22843b28b9a8267 0x25c6b2413b8afa 0x22642f3889082a3) (w 0x54e2888523103a 0x1da40afc44b1081 0x3ab20bec88b02f3 0x12bc20c845900ae))) (q (q (w 0x6de3b2888a832b 0x33da0aac5cb02a9 0x182405f420f8432 0x8464e8874c817f) (w 0xe82128c57d1081 0x8420542558ed2 0x36446b383190636 0x113c4204021867e)) (q (w 0x1d940be88a084eb 0x1bc4108417d9116 0x228213bc72f0423 0xf1c0be427d8ec6) (w 0xa3e3788a748517 0x2282178c28b14c1 0x225c178825184a2 0x1ecc54383e885e3)))) (q (q (q (w 0xf141e388a30ebe 0x54a18dc17d0786 0x5f428685270a3e 0x297c258415385e2) (w 0x179c1e383c5158e 0x1bcc64243318a82 0xdae18b8af086d3 0x2cc21b6c6291911)) (q (w 0xddc4318153179a 0x22141bc881d01ca 0xbc40be831b06e2 0x5f608e8b7282a7) (w 0x1d64450815311fe 0x8c20a9c28b1146 0x3362145c1cb06fe 0x187c4fd42f18642))) (q (q (w 0xf04444431b8e0a 0x1d1c58e88988727 0x1d8c2618565187a 0xe8e42087591146) (w 0x228c50f8c191081 0xe961be83e10eb2 0x1f6418e831f03bd 0x77e0a98887111a)) (q (w 0x9ea1d2c3a5036d 0x74137427b8642 0xc741c940198032 0x228c4f18153110e) (w 0xe9443181b70eb2 0x125a1e1c153110e 0x1f5c53041a98352 0x218c312826d05c6)))))) (q (q (q (q (w 0x3b84304865b074a 0x22621e6c3c30baa 0x1d645bd88a30e3a 0x1c8c21986cd06b6) (w 0x1f643bc84950f5e 0xf0c0db8705111a 0x218c0a98887047a 0x8c4451435b874a)) (q (w 0x210438f837f037a 0xd6c06e82f1103a 0x6dc32e85d7079a 0x54c4438705176e) (w 0x7c1d288630c4a 0x3b8420084070746 0xb8c3a242318baa 0x182415381b905e3))) (q (q (w 0x1d6445187630c62 0xf0c0db8ee10462 0xe9443186250baa 0x18941d18bb709b2) (w 0x6a20dcc3a510c6 0x2072118c6c7097e 0xd6e42080dd16ca 0x1f64118c23109b1)) (q (w 0xe944318625111a 0xf361d181b9003a 0xfbe390872307dd 0xfbc36681df0e91) (w 0x17642ed835b0ee6 0x7c41e684d5080e 0x1f640dc81eb003a 0xcec1d18705111a)))) (w 0x54c44383a510c6 0xec1b707c2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(1,106115154387104),(4,128657491853445),(5,15638241382),(6,100616656592982),(7,6752319071829623316532),(8,128657491853459),(9,128657491853475),(10,999917878492004448),(12,468396903785209861),(13,5704785945),(14,54710239580528810906001452),(16,257522056647681663110960414726),(17,76170739188781147551703093),(19,4624924244112600568754731773853849),(20,1148518521636069513),(24,74356907723997784650727572),(25,9408947487359381061734),(26,37887075134480309149838163857531715720),(27,13423403111),(28,76775792588062404740620414),(31,531481937547378695),(32,140204713017525),(33,139105000063157),(34,1058473471150522470),(35,1144045712696524903),(38,85770430505015),(40,31435650374687562276347921),(42,7084364962158684577836),(43,14362927207),(44,62870636594534725597626501),(45,905332388095271008),(48,1148536115969925216),(51,70125113921492577663877265),(53,14228562004),(54,900803498022609028),(55,900812294115631236),(56,900812294652502148),(57,581859022099272413831183253508),(58,905316444572622988),(60,64382421166437909583265888),(62,73753256709648536181686477),(63,1148536116775272544),(66,869295345544568989),(67,65289410742128094764662880),(68,3800421132487614685207),(69,35667149065308140458106903),(70,1823983139865886726),(71,15369789542),(74,139654956556414),(75,15772442726),(76,628947293139877835838764408996),(78,139650124816510),(79,9076626847212990832787),(80,11678236816),(82,468396903785332753),(83,3837319124235667931153),(84,70730204146705235658997925),(85,138552693219412),(87,1062946280693858465),(93,1450145),(95,1017931726775959654),(99,8449563650047194898516),(103,119859250946199),(105,4353895523839958990921),(106,138550545227828),(109,454892702174224403),(112,247727119315181573),(113,257522056795314166892698214405),(116,207993875130454222513822023684),(118,14967029857),(127,9335151505511736909868),(132,9076897086833690034331),(133,974901),(134,58337349278959048456372376),(135,12953501750),(138,1062978718166024294),(140,360328107062009881),(142,16980599013),(144,1338772741642229448518014897012740),(145,10256777031044749778962),(146,8634058123377506631851),(147,7969961828124573556832),(150,1144031414884474924),(153,959361289167011884),(155,1053962173263904895),(156,819742003801809042),(157,959369536511123500),(158,824258249222332564),(159,963870386419851410),(163,17046683713),(164,16980598997),(167,7822122132361630359602),(168,74357940975869038209417318),(169,12282331180),(170,8449568162991865888931),(171,900820542130692168),(175,139099764424748),(178,135805726416998),(180,222849155601905810708910620676),(186,9003042531802678059156),(187,75565907348601459046580370),(188,139099764170796),(190,16980476133),(191,14227767361),(193,631420753780137102086414680105),(198,86318105919553),(200,8043753308019576283305),(202,8449572673190710648928),(204,572013781484757033),(206,122608030015634),(208,139652204601428),(211,9371815286988483043454),(212,1393938149156294397575643011937518569675341828),(213,3579064689608527888401),(214,255041944664582898012739731460),(216,106114550341789),(217,130857253314761),(219,105564660015148),(223,88521223381088),(225,74357719601438152717828198),(226,106113677893728),(227,140200686059673),(228,88520954880096),(229,106113677860960),(230,106113677795424),(231,5940563246247708852321),(234,10847144907794861588519),(235,3726467505962992566307),(237,604185772123488610947104571494),(240,163424709612943488351884935172),(241,75566940623001156505100451),(242,70125113998057619821199513),(243,9076897086833958805682),(244,1071982617677865062),(262,9334917291942633218112),(263,8449424031860602847276),(264,139104999874604),(280,20771297054828577727777186794400956420),(281,1026915284316102803),(282,69218382699329952165290086),(283,1067479020399337619),(284,382838957232390169),(287,8449631219985866236036),(289,8191327256760424734816),(292,129204831051872),(293,1031423831812808851),(294,14462706750640181534754),(295,344407464801790364965535164327890248327192),(296,117109532098604),(297,92919941062758),(298,16980287553),(299,96218610196582),(300,100616656707686),(301,1144024817613283431),(302,96218475946086),(303,100616522457190),(304,819750800968704162),(305,74355690229874573739974759),(306,819750800901554279),(308,106115422822553),(309,106115154485344),(314,117109531869228),(315,140204712828972),(316,3726571092053426774041),(317,531454995149791251),(318,138550008619052),(319,8781713130314444120229),(320,8412683688093162455136),(325,1148524019999514720),(327,139104999874765),(330,571990141984677923),(331,35893375125102029574022451082675167268),(332,2150098839976533167854894152990724),(339,17114718310),(340,626461740068109465145184551058),(341,8560320675132556468377),(344,3837197511650619736072),(346,4021719004379605180441),(347,9408979025752523374814),(348,32439150157860),(349,102815948365981),(362,1071984266475348064),(365,11476934800),(367,20937734515468317633197828346332389382),(371,31133566426180300218638372),(375,14905257468874591666192),(376,40878588658329509370252511807982084132),(377,106114751766686),(379,106114751733918),(380,7379521881134630510695),(385,9003069581441411489961),(387,869295345544437856),(397,495452590436704297),(401,2109620689871344523598971118075908),(402,314456719431473752424658894852),(408,905329640255725664),(412,5071211541165355067697820354396340),(418,38085258972452033805811718),(420,70126146961678702662951015),(422,101167217803412),(427,609135717120774578350027063398),(430,3691298838),(434,524941586582277891113919782948),(436,1139516820879220884),(437,382838407476576281),(438,328785315336847385),(439,17114341553),(441,43827361287577307082596356),(450,68725181513781),(453,73752297244741481088131156),(454,8449577176790941769861),(457,1148524019394756652),(458,1148555358630625376),(459,1144013822496850045),(463,1139516820744904867),(464,16980287584),(465,774687861089075220),(466,815246101896470572),(467,1135012671697289277),(469,9371815253450156384309),(475,454892702778204165),(481,815246098943500332),(494,1144019870683611297),(497,1783450743219552262),(503,1783494180170465346),(504,563001636575420442),(505,108312768168068),(506,109412279795844),(507,116009349562500),(508,124805442584708),(511,17047224446),(518,11953940561512800755716),(519,9408807860375689306208),(520,968391031362732128),(521,163424709428498565612926271492),(522,9408884418819636011111),(524,119311307448416),(529,1824016129241743426),(530,7822360849539354624096),(533,1026937276964839556),(536,179226167279687),(537,179227241021511),(538,179227241136199),(539,118210990497894),(540,14362935495),(541,9076870068534930620518),(542,119311307055200),(544,14967054432),(547,9003042556542897651814),(549,16979828832),(550,1053962173263577112),(551,14295474272),(554,292173798576740436888661393412),(556,8449568162992670687328),(559,32039744327097051387052036),(561,163424709428498568361369796612),(563,163424709797464981081071755273),(564,1139511323186634900),(568,959367887847833757),(569,100067035119783),(570,120407396073604),(571,129203489095812),(573,9076870068534930358374),(577,16980222048),(578,130857454641328),(580,31132275073019899883421700),(582,125358554259597),(584,8707917157816138596525),(585,29017208385589903601303558),(586,262470491963644302907209203716),(588,19607451722954899014019324377672318980),(589,76775792385398771704602750),(590,56628540153878),(591,959372835784401053),(592,42374091848060881067499055235248316518),(595,140204511576166),(596,2211032737889233837254991509766148),(597,14027432032),(599,14027399264),(600,8191327256757740380256),(602,14026940512),(603,941364485729419361),(608,75566866754951270469378150),(609,13758603360),(615,1139516820879220900),(616,810733699196231725),(619,14295867488),(622,382835108404863001),(626,950371684984594581),(627,140202699579488),(630,1031427131153162388),(636,9372085469425114095641),(637,139104597409857),(641,8191327264457341788313),(643,139650862661757),(644,102262970482746),(650,140202699612256),(652,463918595274367001),(654,535983887504547913),(663,119311441764448),(666,119311441666144),(667,119311441272928),(669,140202699120736),(670,3837377653436489867269),(672,119310501748832),(675,14966988896),(676,7969898771131109802080),(678,3726638666389339316244),(682,56220954281838906400981132),(683,12953542833),(684,139652271947872),(686,1144042962507776096),(687,628947292992290363655790248032),(688,14698586208),(689,16980336736),(690,14698127456),(694,14564335712),(695,14027071584),(696,17614319690375003425671461013129576452),(697,14563942496),(698,122610245099616),(699,1144036915530088545),(701,973056536625205465882197803012),(704,1135026967093543009),(705,65894279507324980532838553),(706,46732801245209),(707,8560320698775345209508),(708,869295894494970001),(711,563006585048506404),(712,1053962173263855674),(714,1004422578033639521),(715,12913288357932669026334),(717,16979329108),(718,125907236135081),(722,9334881263145613475864),(723,3800452665933491224649),(724,73753109117679898526916813),(725,1144036915530088606),(726,3800358072196287201305),(727,463922444504809545),(728,77078024074515998504714342),(729,8560226105037402456160),(730,4989873899201702315859107291406361),(731,16949563708187679802494784191038799876),(732,65289853441459620326613142),(733,139646433230932),(737,1098978926540333209),(739,1071984267951915110),(742,9076870065234516426854),(743,15235047526),(745,6752323580378127450214),(753,10779734354274032176319467837779868041422905065476),(757,9408965512754617835616),(760,1031434277441839206),(763,1062977070777794724),(764,833265441161150488),(766,1071986469257158752),(768,534850550051491080441796223129),(769,135805323763814),(770,100067035111527),(771,131404995551334),(772,15638012006),(773,128108474212454),(774,16577388646),(775,1049464070926041191),(776,729669461565677652),(777,128106594902118),(780,9408681745840482754707),(781,106114214731872),(784,963886874463207449),(789,128108473950310),(790,15637749862),(791,16577650790),(792,17114783846),(793,16040943718),(794,140203773485158),(799,16040452198),(801,60755311598650549368684640),(803,70125667499472766603804774),(804,77078245480485830719766720),(808,1067482316853887130),(809,9334921795541388173352),(811,77076990962256885499240544),(824,1148542161136173158),(833,139103590375597),(834,139101106503744),(838,117112149655684),(839,1648378493627318318),(840,3837377660034230853640),(841,7933059333877948137574),(843,1071984268623028382),(844,1031441426146426982),(846,70125741290956511709241502),(847,1062960024790573152),(851,95668317397088),(861,122609909088353),(865,31435871735624143372337174),(866,140204511060070),(877,68613218786218541195608166),(878,106115154387040),(893,1067472972682731604),(899,869295894964609120),(901,7822257202967123238957),(903,60755311598650549368701024),(907,1071986465498603616),(909,69219342060636069860417682),(927,74357940935341590908985522),(931,140203504885856),(937,4949482416688578056022603790172324),(949,14351864145614343290884),(950,14499438098204019703812),(951,783719254499467401),(953,14647012050793696116740),(954,14794586003383372529668),(955,64382421166437909448949856),(956,15089733908562725355524),(957,2109625636493197938334576721207319),(959,999917875270656096),(960,628938829847308128515878232160),(961,16980418741),(962,65288783422205408773849233),(963,4612140928723895820324),(965,17281708413190526589696146536373886992),(967,14124386227962115924295612256487645190),(971,1148524020200972384),(973,9002826357370961207429),(975,48384216080403),(976,30528623955072464741277704),(977,1135012671696379957),(979,1148557006690852966),(984,55529297059885),(985,106114550341728),(990,774708206148550700),(991,1071986467646316702),(994,756693807639068712),(995,68726724976685),(996,9003069581441411424420),(997,1144003375592931454),(998,1026909785281298532),(999,89070912028804),(1000,1071984266945257574),(1002,70124486732196270763614341),(1003,1148547662922252390),(1007,140203102093414),(1009,139103590449254),(1013,1099008066819752038),(1014,1108014716520022118),(1015,129207046316134),(1017,1062975420101042345),(1020,69218936178212807294337126),(1023,810737003167514676),(1025,9408884421569287618662),(1027,1139539911294394470),(1029,8781695138458540515430),(1030,563005482449936429),(1031,729663412841750553),(1033,1062975420436652134),(1035,9335106463470900674584),(1044,729666712316706840),(1047,1031423832416952468),(1052,1139540463868788838),(1062,864780198695960640),(1065,128657491853468),(1079,819744202422255670),(1095,1134996176338190460),(1103,16980598849),(1110,125906229502054),(1113,138554169589844),(1123,12953542800),(1128,1044961021591658672),(1131,106115422945440),(1136,8560271153681214808240),(1139,9298217461874705612844),(1144,4612140914978658295849),(1148,65893098789592479042961548),(1151,130307496837164),(1160,1053962173800874068),(1162,14698586236),(1163,3691421718),(1164,1026913084486623269),(1166,1099004214770999398),(1168,8707894651364685938852),(1172,4501537037571811065906),(1173,8560320691627378376857),(1178,5354813653491273922465216791248900),(1185,74357387276285060783947878),(1193,129205167038566),(1195,8560230603689764896913),(1197,40878710345366445172223426327276044390),(1199,9372081002112122069045),(1201,1135012669683114037),(1205,1108014714238320742),(1210,7933045818130055766118),(1223,12953510041),(1224,423386749323370518),(1225,16980598910),(1226,1062975421309165769),(1227,454911946580967497),(1228,8412616119797450186810),(1231,130855844028592),(1232,9076798002144061595846),(1233,14647012061241271173124),(1234,138551887667272),(1235,109964048703560),(1236,9002880403315805683860),(1237,7379562389336584855597),(1239,83021047193650),(1240,11879686302),(1241,869291496448458905),(1242,130300517498940),(1244,75566313294082264026914918),(1245,32989040254996),(1246,1099007517265797284),(1250,7416383839136856023180),(1251,3984965149814423920681),(1252,486445391383207977),(1258,71335257271255916770336908),(1259,32989308690452),(1261,454896551270432809),(1262,9003074085041038983270),(1263,1044961022799421613),(1264,6789226070776260657254),(1265,56628540227625),(1266,1071986465297473638),(1269,454896551270432813),(1270,563005482315694125),(1271,31435797935126603150729241),(1272,270245118056177705),(1273,959366238378950813),(1274,1135012670756855861),(1276,9002853382267797348521),(1278,9076798002144061595798),(1280,9335160511064274591925),(1281,117110337872019),(1283,140204713083116),(1284,9003042531802677977221),(1285,1071984268623225001),(1287,134702322122836),(1288,833265447134036008),(1289,3984965149811403948052),(1294,139105000005805),(1295,97318120980524),(1296,1148528417710415974),(1297,1098984424098439315),(1298,1098979476296114323),(1299,1139511872942653588),(1300,9297888682611179692156),(1304,47834460618772),(1306,139105000128685),(1307,125906430894243),(1308,1098979476296245411),(1312,8449581680390569140357),(1313,30240126828564),(1314,70125667436400930001584260),(1315,56631627382820),(1319,1139513522411446436),(1323,1139511872942612643),(1324,1139536611417333862),(1325,1098977826491883668),(1326,1139536614101950566),(1328,139649520476204),(1329,1135006073687121981),(1331,8707705475438841536675),(1332,8560118009301034098824),(1333,17114341520),(1334,16980418724),(1335,17046929473),(1336,16912711807),(1337,139104597409979),(1338,139105000128717),(1339,270245117116358661),(1340,17114292368),(1342,106114214789273),(1343,1058448728716058778),(1344,1062977070777671843),(1345,76473007667795487293243494),(1346,8560118009301436801160),(1347,12953460894),(1348,69822948237334),(1349,1071965574308085862),(1351,571990141984718890),(1352,9334917227613417316373),(1354,52230493741087),(1356,59380540940324),(1357,35738087759908),(1358,609136625364764877852272533606),(1359,9335151505514421616742),(1360,16980271275),(1363,1099007517265797316),(1364,11879653534),(1365,12913288357932669026327),(1366,900812295524974729),(1367,1108014716520284262),(1371,1031433178601300070),(1372,60453080139246041629401236),(1374,8560320698775009304709),(1376,9297996750855864770585),(1377,626473226486754321905472676012),(1379,12953510032),(1380,102816619397184),(1382,3837386668332997222436),(1384,100063477383175),(1385,64684246666843662741479449),(1388,270248416792387625),(1389,1139539361471373376),(1390,32439150157865),(1391,4612172464368527048740),(1392,73753035317191153861173381),(1395,531457195314110505),(1399,1062977069368484009),(1400,382835108740366361),(1403,9003074083387744747622),(1404,1139538264443166822),(1406,108307801612308),(1407,454911946580893716),(1409,454916894383218708),(1410,31435797948646748888268820),(1411,7969961814379738636420),(1412,486445391383535689),(1413,48384350789700),(1414,17047142519),(1416,56628808704041),(1417,77078097897524390775898214),(1419,1031430429688086697),(1422,5839167508),(1423,64875145912358),(1425,454899300452180009),(1426,30528956009983187666411556),(1427,531485236082286662),(1428,463926292795432998),(1429,47832447205401),(1432,396363500009848852),(1433,68723436593172),(1434,454893802491289620),(1438,69218862391245859177250918),(1439,65289853454972069885542548),(1443,35738087759892),(1444,1098981125563646100),(1445,869295895434600608),(1446,869294245227561108),(1447,85771571798148),(1448,139104127500332),(1450,7342335617775384059986),(1451,3246874668697624141832),(1453,108307801612370),(1455,4353868500592994476102),(1456,905329640255856742),(1457,68915856024422285364953133),(1458,869294244891959449),(1459,6899875012220888047756),(1461,3837377679278167588900),(1462,396363500479750164),(1464,864793395117391933),(1466,869291496448434329),(1467,3800322043399536713764),(1468,1044953874564718790),(1469,4353827965997123420182),(1470,106115154485408),(1472,1108005919353659590),(1473,130855642439825),(1476,869295893890916489),(1477,16980443365),(1478,1148518520494489624),(1480,32989040255012),(1481,270246217769132073),(1482,106115221528736),(1483,454896551404675113),(1487,3691421734),(1490,77078245480484728254832742),(1491,106115154387101),(1494,1067479020399444026),(1496,91817140215858),(1497,1026913077574344741),(1499,3837377677628765667349),(1500,7748434239113194012819),(1502,55531176370249),(1505,869294245697364128),(1506,134698496720948),(1507,382838957366747161),(1509,56628540252201),(1511,959369537115234437),(1512,567041525171874219228609716263),(1513,1017922379719188582),(1514,139650460467345),(1515,75566866754954021261688934),(1517,106115154321561),(1519,1044961020786090148),(1520,58337386221993389181894808),(1521,837755300986986549),(1522,15973589168),(1523,486445941139071012),(1526,486444290798067732),(1527,1053962173263904893),(1528,17046929533),(1529,8412471985915394564120),(1531,8191327264457341984921),(1532,8412670144302153113621),(1536,382838957232504857),(1538,1058442681066487971),(1543,12214337590),(1545,8191327264458147430550),(1547,1144024266716463193),(1553,3984951630217771065385),(1554,69822948237350),(1557,837755296960454701),(1558,138550008356908),(1560,396363501351936005),(1562,819752450236145826),(1563,30528623955072462795079700),(1564,1139548708125474840),(1566,1053962173263740972),(1567,1098979476296147091),(1568,9297974263098257735804),(1569,1053962173263904832),(1570,1053962173263806516),(1571,75566940622974765004636292),(1572,1139541013557887076),(1573,69218087537911223741988928),(1576,463926291654434857),(1577,463926292661215268),(1578,73752924587170621149184163),(1580,1053962173263822902),(1581,75566940623002805772632227),(1583,8744225120831488237609),(1585,48380189507591),(1589,1031440325292630162),(1590,1058471818124632210),(1591,50033685340180),(1592,1139539362880946240),(1593,1053962173263708200),(1596,2474746156930573076588095393259541),(1597,108314177724548),(1598,10883876259756947587076),(1599,534855083523274103454310801556),(1600,3247009785483343634437),(1601,69218087537905727257641108),(1602,1098984424232886420),(1607,8412580083309285474341),(1608,1098984424232886436),(1609,486445941138989091),(1610,3984965149811403989012),(1611,100067638698036),(1612,382838957635182617),(1613,1139548708125704244),(1614,139104126992484),(1615,6862909457681928568972),(1616,3837125451857222836232),(1617,1135035763589218428),(1618,1031438675689709737),(1620,9003074083389556687011),(1622,1031419433430794380),(1624,4501271293853754974231),(1625,118780208786929396962467846),(1626,1044961021390299300),(1629,116561655046169),(1630,31435318265738591692202009),(1631,50033685340228),(1632,31435797948646747076198405),(1633,9408663734191557648528),(1642,531457195313979417),(1643,499956736397221924),(1646,51989713908682455394680964),(1647,481942341511651369),(1648,7416419872882348507272),(1649,3800358068347996520473),(1652,9335119983066211582004),(1653,7342335617775384059989),(1654,138550545735732),(1657,7379512870086816972872),(1658,8043699253277296402579),(1660,1031425481885515820),(1663,3984965149813753159748),(1664,3984951631867844042793),(1666,619044377583661507287331520658),(1667,4612154448320548675625),(1668,5172633493304110454576081011466310),(1670,106115422945437),(1672,1004359347591618633),(1676,97318390276254),(1680,7822162666963474751634),(1681,1031430429688012966),(1682,869297544769175705),(1683,1130509621490065561),(1684,14757782585029880373266),(1686,9003042532902390931589),(1687,73752334255334215747051668),(1688,1031430429688012948),(1690,95668317429913),(1691,382838957232463877),(1692,138550679445558),(1694,101167216762901),(1695,139104597410027),(1696,869295894494945425),(1698,604186074354943536047022768328),(1699,16980418597),(1700,9002970490153102155909),(1701,905319193217540233),(1702,1139539362880618520),(1704,562980193548214313),(1705,4353854988144777797702),(1706,9334881263146218397865),(1707,900805694293991495),(1708,531454995149824019),(1710,56221544649715656311455884),(1715,3984965149811873849380),(1716,129757941997617),(1718,1031449121452834983),(1719,572004985391734809),(1720,118780098020886115820675078),(1721,3800421139085892444185),(1724,100066833784994),(1725,819750800968704165),(1727,99517815881786),(1729,3800421132487614578713),(1731,8560158544446459527332),(1732,139105000055013),(1738,65288746528717261757423752),(1740,968391031162069145),(1741,1139541009127276584),(1743,31435797948646747076239365),(1744,9335106460171761852500),(1745,6899798442230055862412),(1748,1071984268153323665),(1749,8560118005452542083217),(1750,1026919682362613907),(1751,138551351042112),(1752,1026937276964839561),(1755,3837377679278167629860),(1758,7121285487299111747736),(1760,16980418662),(1762,1026920231715643492),(1765,982944340424173133789904551940),(1766,1135006073687089211),(1767,125357748199527),(1770,8560118009301034123397),(1774,5903665253400882323589),(1775,1135012664918409269),(1777,954875284611965077),(1780,31435650374687562141933576),(1782,36876296268389996135145517),(1783,604184865318240770800217137285),(1785,574464631308560197744541761668),(1790,3726638666391285735444),(1791,140203101831270),(1792,619040748924423076706566578330),(1794,1144042962843959422),(1797,3800421132487614603289),(1798,1139548161054695597),(1799,8449581680390569533588),(1801,1139541012484030620),(1802,139104127287360),(1803,125909316288644),(1806,7121204404911619604625),(1809,130306759041148),(1811,9297974255401676275756),(1812,130307497607292),(1814,563006585048506409),(1815,396363501956145177),(1816,139105000128747),(1817,6899870508621260685452),(1819,138549740429352),(1823,743162661684289581),(1824,106111261384757),(1825,53199119402182096639008866),(1826,563006585048571949),(1827,65289410679056260041703569),(1828,6644228134),(1830,9298059801251587727429),(1831,486445391383273517),(1832,954868682507943989),(1833,1053962173263970376),(1834,138551350796352),(1835,16913006689),(1837,9335119974268372779052),(1838,138549739921448),(1839,138551351377960),(1852,140200685830198),(1856,1053968221517553861),(1858,73751264213555956528857220),(1861,125357748199465),(1864,138552692973652),(1867,1053962173935091798),(1868,4612217497064990793783),(1869,9371900821843076448309),(1870,15705219196),(1873,9002880402215488741524),(1876,1139539913710534820),(1877,619044377030187124733630783666),(1878,8449581680390435315910),(1879,534852968530387177594783252633),(1883,1071986469257224337),(1884,130857723297937),(1888,9076770979995400216723),(1889,572011034249224245),(1890,1053967671761666148),(1893,7969817698090406273160),(1894,140203706245335),(1897,8707894651364685750405),(1899,1062977069368483985),(1903,1031423831544315944),(1904,8412616112100734443564),(1905,3837377684775725506565),(1906,292763116193030185),(1908,1139513522411446420),(1909,450567),(1913,828761848849571973),(1914,1139539363954860229),(1920,454910295165779973),(1921,463926291520135173),(1922,454916894383218724),(1925,130307497607301),(1927,454896551404675117),(1928,499958389288804420),(1929,9002839869818506780819),(1930,454899300183744557),(1932,970580657874948922719985008662),(1938,292764215905984553),(1939,116558433886297),(1940,138548666687512),(1941,9335119974269178806296),(1942,68723436593188),(1944,454911946580926484),(1945,14610379787920225026092),(1948,6678527593585029709868),(1949,1135006622772535420),(1951,328789163828871193),(1952,138549740183592),(1954,999917878961954963),(1956,1031419433027993733),(1957,116561655931021),(1959,815242252061605928),(1961,463922444504834121),(1963,81919522545746),(1969,130857723297841),(1970,139104127500388),(1972,139105066909852),(1976,139104597008557),(1978,46733271146515),(1979,68726255214637),(1980,30240126844950),(1981,7859128216003466666008),(1982,959369536578232467),(1983,1031430430090764457),(1986,31435797948640151952490501),(1988,127557107556497),(1993,47832715681817),(1995,4949363559935925648426429181608004),(1997,1071971074013790377),(1999,626453277144555715635190382632),(2000,16980418761),(2007,138552223432800),(2008,3837377657285250457638),(2010,9408974485311604564019),(2011,454889953663721510),(2013,47834460495897),(2019,138550947840058),(2024,1062960024790573201),(2026,3984965149814424248325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481207 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12820dcc08f088d 0x54c3ac88a30016 0x10fc0dc820f03bf 0x1f643bc87a9081a) (w 0x1bdc1e183a5111a 0x7c1fd801d113a 0x2cac44c435b8746 0x77c51187f9103a)) (q (w 0x74437b83c3036e 0x7444e820f063e 0x77e0a98887074a 0x2dec2db811f0b2d) (w 0x22443fc88990e0a 0xff421987590ec6 0xd6c3dd87af08c2 0x22343ec87730ef2))) (q (q (w 0x6e40ef8219003e 0x227437b83fb0746 0x221c1d283c3003a 0x6e410780c302a6) (w 0x7444e86f70786 0x12e426c41df87f6 0xcb40ef808f0dda 0x227437b83c30c62)) (q (w 0x1d8c261435b803a 0xd6c39b8739187a 0x7444e820f1082 0x10b43ef435b94c2) (w 0x22443148053088a 0xe9443181b90836 0x1d6445183c303be 0x6dc67c837f103a)))) (q (q (q (w 0xd54195832d0f7a 0x227437b83a301b2 0xe4a00ec35b003a 0x6de44289f51b9a) (w 0x22140dcc7650709 0xcec0db41df803a 0x148c0ef41b78e86 0xe4e294827486b7)) (q (w 0x22840db812d1081 0x6de1958f38825b 0x1d7c4518d4114d5 0x1bbc07f43a38706) (w 0x54c59a888681ff 0x22445e88b9e874b 0x225c28885231132 0xe9444e8153110e))) (q (q (w 0x36407d80f9110a 0x77c07f88a08787 0x218c1d2889d0786 0x221407d889701b2) (w 0x11b404043a581f2 0x337411980cf0aaa 0x67c7238069118e 0x6f40b1802502ba)) (q (w 0x148c1c988968787 0x2d9428683c31122 0xe4e442837f19f2 0x327c0ee802b0f79) (w 0x280c238813b0057 0x289401583508277 0x7445086f31dd2 0xdfc1c9813b112e))))) (q (q (q (q (w 0x760de888516ca 0xae0ac8111122d 0x4ee2be827d089d 0x149c40e80f90039) (w 0x2214227889703be 0x1d944458763003b 0x5e461641338266 0x2d442b5884082f3)) (q (w 0x9f628f81de83bb 0x9421c9c47916a1 0x1d8c13a42518eb2 0x94445182771142) (w 0x105c30589dc84a3 0x4ce099884084eb 0x3144218857b0f55 0x131409f42778e0a))) (q (q (w 0x3f40db43c38992 0xdfc379834d069e 0x2daa0dbc1791116 0x224429186291dc2) (w 0x83c44e8f4f03d6 0x222c3798a23036e 0x72c0b141b782f2 0x2d443a6420f8a82)) (q (w 0x15ac2bf8c3d0e62 0xf36420834f8de6 0x2224304819910c5 0x15d469288e10322) (w 0x12bc0938015150e 0xd6c4488153110e 0xdfc28888990a1a 0x77c293881d0396)))) (q (q (q (w 0x225c1e688a104fa 0x49e0bc888b04a2 0x226409380611145 0x77c13e88910a22) (w 0x222c1e688a106b6 0x49e128889702f2 0x2f1c4208b751039 0x6461288897143e)) (q (w 0xc5444e8d47067d 0x54c4438127110a 0x2e5c0c8886286b7 0x22140a9888706b6) (w 0x6460bc888b024e 0x5e41288385112d 0x49e4508127110a 0x245c44341918322))) (q (q (w 0xd3c442811102a6 0x1d7c53588a286b7 0xe940ad80650896 0xe960bc888b037a) (w 0xe941c183a30e1d 0x5e444581bd06b6 0xe8e309864686b7 0x12241d2c0a314d5)) (q (w 0x82c1af823b0746 0x22343af88a315e2 0x2cd443183150e0a 0xd3c442889701ca) (w 0x222c07f889d04a2 0x112c0a9888702f2 0x1c144d7835b103a 0x221c1a78885062a)))))) (q (q (q (q (q (w 0x2a840bb435b82a6 0x1cd437584cb099a 0xd6e1ad884082ef 0x222c13e83850039) (w 0x76450884102f2 0x946128889706b6 0x31bc3cf8f310929 0x3c040728af103ee)) (q (w 0x1f642b58c3d0c82 0x54c4438315111a 0x77c45080ff113a 0x14340ef88a10afe) (w 0x14c444b8539103a 0x221213ec84104a2 0x77c450834f869e 0x14c444b827d1082))) (q (q (w 0xd8a0efc2510a1a 0x16342db425188c6 0x228c0ee8a0684fb 0xf2c35d82b683bb) (w 0x287c5ba42b78c6a 0x30f415b8bcb10c6 0x20742bf874b0ad6 0x21044c983151656)) (q (w 0x77c44c88a303ba 0x54c44383cd110a 0x54e0af81791116 0x54e0a9875f02bd) (w 0x4b4442401d803a 0x54c00e88970322 0x740998896825b 0x1ca00ec12d0676)))) (q (q (q (w 0x3945f6407383ee 0x2c0c19e8f04825b 0x64407f889d0896 0x225c0db88851122) (w 0x7409388410276 0x2c0c44e4133903a 0x210400e889101fe 0x7609980e5024e)) (q (w 0x210400e857d112d 0x49c420834f024e 0x7642081270896 0x179207fc3a913ad) (w 0xf040d04127840e 0x1cc46c441338896 0x4cc3d888e88277 0x15fc488813b12d2))) (q (q (w 0xdf41c541338ad6 0x240409988b50de6 0x343415c88e88267 0x21dc03588b503f2) (w 0x15fc09d8da082a7 0x4cc0a9890082bf 0x233a0a9c57d003a 0x3a44c780c5122e)) (q (w 0x22d43fe891b1062 0xd64126417980d6 0xdb41c482e50eda 0x5e40a08f3f01b6) (w 0x284c0938c93080a 0x7f431487fd1236 0x49e03588b510ee 0x2cc1c486110311))))) (q (q (q (q (w 0xc3c35a83bb073a 0x20e446381b1054a 0x15ac48883bd0c66 0x23a4093865b0afe) (w 0x1ac45a887715ba 0xb9c1dd88ce824f 0x2b744748127148e 0x25a403588b503fa)) (q (w 0x4cc0a9815f10ee 0x49e00e857d1202 0x1e9c4b7875f0895 0xeec1b241339276) (w 0x1ec401088e90566 0x1ac45a82070ffa 0x24ec7d089690c2e 0x231c385833e82a7))) (q (q (w 0xc2c7e888cf062a 0x196c0a98877174e 0x1ac45a82071c9e 0x4cc49d8fa112d2) (w 0x4ce4808127003a 0x4ca0a9c9c910c9 0x3adc25b41338afa 0x5e6257842482bf)) (q (w 0x18b45d282f70d61 0x6463628631054e 0xa9c3588a870c91 0x34a0d0c6c50c62) (w 0x2682069c4f70326 0x1d8416f41b18a5e 0x124a0dbc5bf007e 0x3c44332845f01a6)))) (q (q (q (w 0xfc2fd85dd0886 0x145c2df87010c46 0xb340fa8769085e 0x188c38085bf0bf6) (w 0x188c0538b29085e 0x3c0c523842f0a2e 0x34e04a8860814f 0xe0c0e341dd878e)) (q (w 0x77e7c4801c838f 0x33a20fbc9b111f1 0xc1400e424d8cd6 0x10bc6848f52854b) (w 0x367c11842b38e12 0x8c631385250802 0xade11a825912b5 0x72166cb4b0039))) (q (q (w 0x113c42142df97be 0xb9629388b50a56 0x17921a7c31d151d 0xa8c1ed435b83fa) (w 0x1b4c339865905b2 0x1a9c00a43658da2 0xe8e3b288a88717 0xf36651844b10a5)) (q (w 0xf361e684831f5d 0x2e41edca6904c9 0x121425b89570126 0x87c00e440b8d6e) (w 0x109608e8a1c881b 0x72213c5cf07f1 0x6c41b442993be 0x2400883f48887))))))) (q (q (q (q (q (q (w 0x123c68244478026 0x383c37584c9098e 0x85e10b801c88bf 0x18cc31784390b8d) (w 0x19f405744618fda 0x144c0a54465860a 0x1d644a2414b8236 0x1bbc77a8a9e88d7)) (q (w 0x1d84485446d8fc6 0x11fe2b283cc88e3 0x120608d8d711e31 0x9a245c7591309) (w 0x124e29b81cb098a 0x79631d821f03c9 0x2c9a10fc4af0715 0x19e400e438b8e02))) (q (q (w 0x10e44a18154892f 0x55626284c90d1a 0x2f5a250ca570039 0x8a400e44cb8df2) (w 0x1336304880a8453 0x7226ac4e7094d 0x1d945c6450f9706 0x14a637f8513907a)) (q (w 0x10fc54f851d106d 0x20cc26a84d30de6 0x20f439787010e06 0x1476085881f0dfe) (w 0x1fbc0d0867b0899 0xa9c766872f0c12 0x131458988168343 0x684415851d1062)))) (q (q (q (w 0x14a441d86f31d9a 0x20f44198327054e 0x1bfc3808703103e 0x1f20d0c6fd0216) (w 0x1136005807d8cee 0x206228ec42f0715 0x18242d945298896 0x28d400e4543895e)) (q (w 0x156e3b485288aab 0x206212dc25b16c1 0xccc376458d8266 0x1cc46a645938d1a) (w 0x1666378867d0e9a 0x1664269855b0b19 0x5f633a817c8b1b 0x156c4128ba71031))) (q (q (w 0x2fcc267881e8b33 0xeec411459f83d6 0x20c45988bb71d86 0x206c2948f270c4a) (w 0x133c127874c8b43 0x196c2d0881f0de6 0x20f2127c5bf1532 0x20f2127c24f078e)) (q (w 0x3c1441587a70ebe 0x14a4412824f1062 0x5f441b85990b3e 0x5f62c6855b104a) (w 0x20922adc0e71981 0xc14248458d8ec2 0x15fc61c43058d0e 0x3cac3a645999032))))) (q (q (q (q (w 0x16662cc86f314ea 0x16662cc856b1031 0x720bac32b02e9 0x1686772859f9ee2) (w 0x64074c27b01d1 0xc6c1228e488033 0x23604682ee84f7 0xbbe4558783125d)) (q (w 0x13ba18dc7631309 0xdfc0808b3f18d6 0x315400e45b38dea 0x176603588b48b6f) (w 0x1bd43738d49047d 0x12bc31b86b8847f 0x179e3b289028bb7 0xdfc2fdcb950039))) (q (q (w 0x3240b1460b8396 0x113c728461182c2 0x46c42b46139092 0x139c28246279032) (w 0x191e262852f0e22 0x3a21a2c2eb0689 0x2ccc79681ff03de 0x3a618e835915a2)) (q (w 0x10f422785b91085 0x21220ffc5d90396 0x3a40ff8901089e 0x50418e83630222) (w 0x7fe069898c81d3 0x28dc2d9842107e5 0x31e1bf80c71446 0x257a172c2e5103d)))) (q (q (q (w 0x21aa1b1c7430756 0x13ba1d5c8c5001a 0xaf400e45b387e6 0xa6e14d801c857b) (w 0xe0c04d81b518fd 0x1096212801c836b 0x231a2dcc6e90db5 0x299c00e464986e6)) (q (w 0x19761be8ee88cab 0x1eac0a5804b0ed9 0xc7c19084330902 0x52e08d8b2b16f6) (w 0x127206ec0dd16ad 0x46c21843218ef6 0x1eac724835d0bfe 0x35640fd81ed0eda))) (q (q (w 0x178c24e41ed848a 0x9bc0528cd70096 0x187c13d832103da 0x3282025c705048a) (w 0x1c442f540a5809e 0x2dac69e84de83db 0x86e10d801c83f7 0x72180c3010039)) (q (w 0x8ac00e42ff85fe 0x89e113801c8457 0x7210ac2150039 0x19f400e421d843a) (w 0xd7633f801c8643 0x72218c66d0039 0xafc00e42c7858e 0xb0e161801c857f)))))) (q (q (q (q (q (w 0x72160c2c10039 0x275400e42c5858a 0xc4615783108903 0x8ba040c2af0101) (w 0xbf400e422f855e 0xa7e14f801c85fb 0x1a2203dc07b0039 0xa8400e449d855e)) (q (w 0xa8e151801c8543 0x72041c2af0105 0xa7400e42f585ea 0x1de03b801c853b) (w 0x722f1c9b10039 0xbcc00e45eb96ce 0x17fe4fc801c85e7 0x72336cc6d0039))) (q (q (w 0x355400e46739aba 0x19f6602801c8cf3 0x7233fc2af1c01 0x388c00e46879c86) (w 0x1ace417801c8d13 0x72276c4ed0039 0x247400e42bb8576 0x1b1615789f48d77)) (q (w 0x7236dccf50039 0xabc53146e7995a 0x1c2e7a4801c8dfb 0x72387ca590039) (w 0x29fc00e46838d06 0x16762ce801c8e2b 0x7238cc7c90039 0x38cc00e471d9efa)))) (q (q (q (w 0x4f609e801c8e3f 0x72390c2af191d 0xabc1d3473d94b6 0x1d16652801c874f) (w 0x8ca11bc2370039 0x17c400e4233855e 0x1d2e4f2801c8be3 0x723adc8ad0039)) (q (w 0x383400e477192a6 0x1e261578ac28ef7 0x72054c2af0151 0x2f3c00e478d9a32) (w 0x1e66779801c8f27 0x723cdc79b0039 0x3b4c00e40af815e 0x216042801c8f3b))) (q (q (w 0x7224dc49b0039 0x1bec00e46198c32 0x1e9e3df801c8df7 0x723d4c2af1b99) (w 0x124400e41a7834e 0x49e15781268923 0xd2099c2af0265 0x1f5400e4035855e)) (q (w 0x7de0fb801c855f 0x721b2c3650039 0x79400e446588ca 0x76182801c83cb) (w 0x1dea02ac0551091 0x110c48343058e62 0xb6416982bc8887 0xb660808f7a85a7))))) (q (q (q (q (w 0x20623d6c80f1051 0x1eb23dac84f15a6 0x31c23dbc0110012 0x102407143938726) (w 0x110e221896881c7 0x2314467801b1041 0x1efe3b1888e8f7b 0x19623e4c6391379)) (q (w 0x1eda150c5d10542 0xf6c14645d18026 0x1ede1f985f287b7 0x1f56415801b1275) (w 0x1f6641d801b12d9 0x16023edc2331a41 0x18043c047e3895a 0x155c69246018396))) (q (q (w 0x47e08f83608aaf 0x1e0646381cd11ad 0x1f9e1f08315181d 0x157e31b86f50abd) (w 0x236a3fac3010d3d 0x23423fbc9bb0dba 0x3943fb47f98956 0x15644b7801b121a)) (q (w 0x7e40d388f48ff7 0x220c11c8c9910c2 0x25bc00d890d0ff6 0x1d8c0ff47fb8ab2) (w 0x7fa3fdc7fb0ffb 0x23d23fdc7fb06c6 0x205402581a71622 0x200600d890d1266)))) (q (q (q (w 0x13c14087a1128d 0x11543d58979086a 0x1d6c4c3857b1656 0x24cc40a831d075a) (w 0x2c3427c898d0a4e 0x243418388db1002 0x274441896f0036 0x53420982b0900b)) (q (w 0x3812158c62900a6 0x25e426185650fde 0x24cc40a89470296 0x1d4a0a5c8010a4e) (w 0x7ac37b800b011e 0xac461180a5130e 0x23d419481a7056a 0x149c6408933100a))) (q (q (w 0x52c314843f1002 0x24341838b0d11b6 0x220c4b788610036 0xac63fd88c1013a) (w 0x2c1f789b513b9 0x261c23e83fb0dee 0x10d43d08119088a 0x20543b9876d0f56)) (q (w 0x13e44c685271266 0x27444180530c52 0xc7c11e835e856b 0x37408d82b1056a) (w 0x20040a58053029a 0x21841838b0d11b6 0x6c293890d1902 0x230404e888312de)))))))) (q (q (q (q (q (q (q (w 0x1ff4430844f0ff6 0x7ac79f8946829b 0x14f213ac7eb04ea 0x9de3128277048a) (w 0xac619680f50d65 0x26341f083850b75 0x6c2dd42b581a6 0x9d43198f62863f)) (q (w 0x112213ac6690016 0x7ac1fd8f3f1ad2 0x17243348587154e 0x2b1a1f7c62900a6) (w 0x3d4277856d0182 0x1c43e5868d11b6 0x8642f485ad0106 0x5040f58229045a))) (q (q (w 0x113c04e88830dee 0x9ea041c94709ae 0x128c46d86b50d16 0xfec27584491352) (w 0x19a40d280830bea 0x9d431480530b92 0x251c0a08c1707de 0x220c2b0855d0abe)) (q (w 0xad446086f7013a 0x20e0a6831f121a 0x236c2fa84eb1351 0x338c139824503d6) (w 0x18a413a808305c6 0x251c33485c900a6 0x220c37b855f0aba 0x243415a88c1013a)))) (q (q (q (w 0x52c46d4083863e 0x2744418307161a 0xad446080f590c2 0x20c4b7831f121a) (w 0x20040058d448297 0x381446d86690b92 0x21842618565060e 0x20c4b7814b087e)) (q (w 0x230404e86f71106 0x20e18f890d056a 0x1fda0a5c2170b6d 0x42c0a683610286) (w 0x1b7446d831506c6 0x34c4c683971182 0x50e069898d0a0e 0x15644b7823101e9))) (q (q (w 0x24344c38933102a 0x20c0a188830eca 0x218207ac0d3131a 0x3cb433188f5034e) (w 0x23041b182011ace 0x18943b2890d01ea 0x20c4c381431106 0x26343b180d3131a)) (q (w 0x2c3eb408381a6 0x31cc1be867881eb 0x1bcc0a4874c8287 0x740a141498642) (w 0x4dc18084908287 0x264c372814310d6 0x1d3444f87310e66 0x212209bc3210de6))))) (q (q (q (q (w 0x214154414395b6 0x2400885b518b2 0x50c00e85910026 0x1ccc4c986d90282) (w 0x1d340a4889f0e62 0x21609b83210de6 0xdfc69385830bf5 0x1cc4399801d0b32)) (q (w 0x52419086f30e9a 0x1cc444f8143010a 0x7619086f30e9a 0x2f8c1e0875906c5) (w 0x3cfc164808c810b 0xb3209bc4a506da 0x211a0a4c37917b6 0xdf4527414d8782))) (q (q (w 0x199c21187c0834b 0x8042678842834f 0x263c3ed423183d6 0x210a13ac4cf06d2) (w 0x8c413382750572 0xdac12742b590b6 0xad400e81491086 0x134c0cc88450462)) (q (w 0x8c6133884710b6 0x21841e38b111089 0x2d3a118c8470462 0xb6c05782c3043a) (w 0xc840e383e917aa 0xe0c32988430f62 0x20fc1858847131e 0xe6414882be815f)))) (q (q (q (w 0x2bc43d8816903d6 0x5a6394831d076e 0x1ccc39881cf0799 0x2f0c3a68bd5032e) (w 0x12f40b488430de6 0x1ca461286cd048e 0x1d0c42587d310c2 0xc7441f830b0b7e)) (q (w 0x1e7c423870119aa 0x2bc40c8527108a 0x29aa0b4c85b0462 0x137c200884f1fa2) (w 0x5a4020884301ca 0x2064293883f0616 0x5a6118885b015e 0x18f46c382dd04c9))) (q (q (w 0x7ac4278843021a 0xc8454c8b090f62 0x20fc42381690cb6 0x436118885b015e) (w 0x2b1c782825b109d 0x133c36e83c703d6 0x8c441f810d10b6 0x81c23282cc82d3)) (q (w 0x91e18b8af103d6 0xddc12381691085 0x20fc0578819021a 0x43642d88470462) (w 0x1e241be89c9107d 0x1bcc539859f0cb6 0x5a6086873510b6 0x8c61dd8bcb1089)))))) (q (q (q (q (q (w 0x5a4421810d107e 0x2bc41058648848f 0xeec40c88450fce 0x5a4421824704d2) (w 0x436425885b021a 0x1bbc2ea8c9d14e5 0x1e0c0864169821a 0x105404c8286848f)) (q (w 0xe0c64e86390616 0xcfc56c81eb107e 0x1bbc2ea84d3029e 0x43421283a9062e) (w 0x91c4218169108e 0x134c4c7814e8133 0x217a086c3a9062e 0x210a0a7c0991c82))) (q (q (w 0x214a0b4c14f0516 0xdf43cb42478a2a 0xf1c422804b107e 0x212c3e981691032) (w 0x20fa0b4c14f1086 0xc742fd89e306fa 0xf1c42381cd108a 0x210c0b483c114d6)) (q (w 0x1d8c42f414f829e 0x1d64430814f0132 0x212204cc09910be 0x5a604c814f8eca) (w 0x64c2e2878f09b5 0xbe42d782b316f6 0x212c3e9884f1aae 0x2184389889f0e02)))) (q (q (q (w 0x12ec288816910be 0x6c40c8845001a 0x15c02d80991092 0x6c40c800d09e2) (w 0x2644248761108a 0x352c5ad8086849f 0x144425d83d70142 0x150432b885700ae)) (q (w 0x21841ec801b1032 0x21e04c88490ec2 0x1b242e2878f0681 0x16bc1598b7b0326) (w 0x103c42b84bb1aae 0x21c42780370a46 0x1f4c127883f0c3e 0x6c40c87011096))) (q (q (w 0x1c4c0b4885f113e 0x21243b08861108a 0xc6419f424f8132 0x1da4127425b83de) (w 0x2122127c0991092 0xa2e04c82878ed2 0x215c25d8f5708d1 0x213c01b8523081e)) (q (w 0x93c421828b010e 0x217c00d8819108a 0x21243b0886102d2 0x19ac1e640878132) (w 0x217c379874d0ac6 0x2e4c3418918849f 0x211c12788431722 0x21c44f883f1622))))) (q (q (q (q (w 0x5a442f80991092 0x158c3e483cc8517 0xa2c5c886ef03d6 0xace0b4885f010e) (w 0xad60b4832110bd 0x1a7c28881b7109d 0x214c3a3830110ae 0x1c0415a85630906)) (q (w 0x5a442f876110c2 0x216c4f586170516 0x212404383150566 0x13ec42440878132) (w 0x21c42186f30132 0x214a043c16910be 0x217c335867b0ac6 0x1692043c08702d2))) (q (q (w 0x1da4043428b8702 0x93a043c0991092 0x227c5e588430ed2 0x212441f816910be) (w 0x12843e7424f8132 0xc9c1ba879b144a 0x21246158b710de6 0xad61e88a6e8567)) (q (w 0x206412788450566 0x21240b4885f0036 0x137a127c0870132 0x148c6298401067a) (w 0xc0453c8fd1109e 0x210c04384d10642 0x20641c7824f0516 0x1d8443086ef10b6)))) (q (q (q (w 0x217c04c88490036 0xa2c268859f02d2 0x217c00d8819071e 0x21c04c884902d2) (w 0x1e6474242b3849e 0x86c37983811e26 0x93c1598c2b16e2 0x20640b4885f010e)) (q (w 0x21e04c88490036 0x1d3453a854f1c25 0x1d844308099894e 0x2620b4c087113e) (w 0x31aa127c0870e5e 0x133c64284c1019a 0x174a159c08f023a 0x7415482750192))) (q (q (w 0x134c1598327190a 0x5a4424898f010e 0x12447b4874c8193 0x9d618282a50642) (w 0x211c064810d1085 0x3260b4884904ea 0x3dd41498c7d03a9 0xd3c14a89f11a6e)) (q (w 0x212c3e983a9184a 0x150a086c31d010e 0x2d40368197039e 0xdf46ea828d1786) (w 0x20fc057862d0616 0x118a057cdc110b6 0x335408980a51b3e 0x2960fe86250a4e))))))) (q (q (q (q (q (q (w 0x213a05ac75f0395 0x3642868539186e 0x9cc024815902c2 0xdfc05a83e905c6) (w 0x18940fe80a51032 0x3094088823b015e 0x215c37f884b1512 0x210c6e0885b009a)) (q (w 0x9d40648845021a 0x2124423824f10c2 0x34a2052c08702d2 0x170414c87751962) (w 0x3b0c0268a8918f2 0x1ec442587d30e52 0x2edc06f8af11e02 0x80431283170686))) (q (q (w 0xf8a057c10b15ce 0x212c3e98773074a 0xe440eb40b590c2 0x1782064cc79047a) (w 0x436360872d0ae2 0x1f4c14c8cb10169 0x212c3e9810d1096 0x4363958928816b)) (q (w 0x2d41e38ae71089 0x211205ac62510c2 0x2d405781618292 0x2bc440c8f010f62) (w 0xd0c5db810d01be 0x42c18b82010c4a 0x21141e38860815f 0x189463c80c90e52)))) (q (q (q (w 0xf1c1b08844816b 0x218454481608193 0x206405a80af0192 0x804578833f0686) (w 0x2be18b87b10216 0x214c430875f0ac5 0xc8440384910322 0x1ec4057883f05fa)) (q (w 0x1bbc42d86d1010e 0x211c05286f31086 0xa417f8284815f 0xa612c837b1986) (w 0x21141af823b0ce1 0x2a6c41f81eb0052 0x20644308b230f62 0x2bc424801b0ec2))) (q (q (w 0x210c42d810b062e 0x1b4c36b86f30dde 0xa64238087014a 0x544026862f10ad) (w 0x32c1e0867f10c2 0xe7c2ff8f9f019a 0xca432e81a506fa 0x20fc39a838f0de6)) (q (w 0x39470e8818814b 0xc8416340af81b2 0x216c1448207015a 0xd0c0f58a6d0c5a) (w 0xc2411d8111015e 0x21c4638b9f122e 0x29442183150052 0x20fc42480870052))))) (q (q (q (q (w 0x21841908190814b 0x1cd40438f150ec2 0xe3c40c828b1086 0x29400d883f0052) (w 0x7ac64e8af6815b 0x1bbc38783af067e 0x210c18a80ad10b6 0x29400d88190516)) (q (w 0xa41c78087107e 0xa439a8098814b 0x26642d80870dde 0x2a0c37784d3153d) (w 0x21c430804d10ae 0x264052826706b2 0x9f424a409990b6 0x21840268856815b))) (q (q (w 0x213a057c6310c5e 0x10b44018609132e 0x2184253858b09e6 0x1cd428884bb009a) (w 0x99c38283590052 0x1360438099014a 0x1cd426a83c1050d 0x13442b80870052)) (q (w 0x271c3328494816b 0x1a3c3a886c10e4e 0xee40918cdf152a 0x1dd43d287c30f22) (w 0x245c11e82410ee6 0x3c0407280df173e 0x1f4c18a8b97166a 0x1c141c787431096)))) (q (q (q (w 0x13401480a50c4a 0x26405a88610ec2 0x16f462f40b5810e 0x1bcc500874d0b3e) (w 0x215c0bb80b51086 0x26431280af009a 0xa439a8087014a 0x211415a8028809b)) (q (w 0x21140148ac9009a 0x12ac3d34029809a 0xa40a7885e809b 0x2960fe87868133) (w 0x1ad4291865b1a01 0x2a1c51084b5109e 0x21c15383cb14d6 0x217c3b1875910c2))) (q (q (w 0x2c7a05ac0990052 0x211c1e388450e0a 0x21846ff83c10476 0x21c014885f0eb2) (w 0x26604c80b510b6 0x58a05ac02914e1 0x12d2064c0fd00ba 0xa9c35b8a6b0ec6)) (q (w 0x217c18580b510c2 0x26441f862d0052 0xa442f814f010e 0x21e17e81e48053) (w 0x129a04cc4c50d25 0x95442f40b5848e 0x212401488550eca 0x2be05788448197)))))) (q (q (q (q (q (w 0x2ba066c4970fd5 0x91400c40af8c1a 0xc9c1aa40199376 0x48e2648c6a81fb) (w 0x210a0a7c32b18b5 0x586065883f0462 0x1e4c15886550f9d 0xa94014885502c2)) (q (w 0x1d320b0c4970196 0x1bd42ea811d193a 0x620b4c02910aa 0x20fc421808504b6) (w 0x206421e81c7018e 0x213c3ef861d0a32 0x211412488570872 0x19a41e38747132a))) (q (q (w 0x32c42587d30b92 0x1d8c01488550dea 0x5a442f875910c2 0x1f9c04289f082ef) (w 0x31c423884302c2 0xf84425843d01d2 0xa442a86f50196 0x99c0b4885f0ec6)) (q (w 0x216122870506b2 0x31e03f8061006d 0x210c06381950f69 0xd642d880851796) (w 0xa442a86f50196 0x217c3ac88610ec6 0x32c73c826702d2 0x5a442f875910c2)))) (q (q (q (w 0x19dc2b08852810b 0x217c3b1802910aa 0x215a074c17702d2 0x206442280c70a32) (w 0x71c36e80f5109e 0x21441f830b0d3e 0x1d8c065802910aa 0x5a442f875910c2)) (q (w 0xf1c065408581d2 0x3a6014859a818f 0x2bc26a8bb10065 0x1c146838e2d0b7a) (w 0x216c31280c7108a 0xce074885f010a 0x278c1ae84310169 0x31c42280cb0306))) (q (q (w 0x31c422831d0066 0x2be1e080ca8067 0x1ce439b84d710a5 0x215405788470066) (w 0xce065836f0052 0x2be21e83830f09 0x44405786470c4d 0x211c3d9831d06c2)) (q (w 0x20fc1e083c914d6 0x31c42287050066 0xce065802910aa 0x210a057c63d1b51) (w 0x1dec33587b10082 0x2154378808510b6 0x217c74e872f0052 0xcc3b1802910aa))))) (q (q (q (q (w 0xce5f880cb029a 0xa442a87311d39 0x19ac74e404190be 0x215437880410e9a) (w 0xa6019885f0052 0xce41d8ac112ed 0x72020c0831079 0xa200ec6f30b3e)) (q (w 0xdfc24d4085838a 0x83c5c4815c816b 0xdfc07c80c78a82 0x24343b18041038a) (w 0xa40a38095131a 0x1bc04883c2812b 0x1ddc0138b3f004a 0x72c21e860100f2))) (q (q (w 0x1d8c080837f0926 0x7f433185e507f6 0x1894041883d016a 0x2744418095130e) (w 0x41c01440258df2 0x96012898c804f 0x20c41e837f03f5 0x944b784010a46)) (q (w 0x2544a389870c4a 0x2634283809d1106 0x112c014402581a6 0x1e637b817480df) (w 0x51c486837f0071 0x9437b80290082 0x236c4c78040804b 0x6fc014403987fe)))) (q (q (q (w 0xa204ac6430107 0x2af40aa409d889e 0x964047860d1372 0xa205acab70c56) (w 0x15f401440cb8266 0xae031802a81a7 0xffa074c0fb0051 0x3d63fe808314fa)) (q (w 0x1c6c07784c91a5d 0x332077c6f5082e 0x51c74d40198032 0x6207dc0251182) (w 0x18a407d84d30dea 0x243415285db128e 0x7bc0a38763092e 0x2e4c19f898703d6))) (q (q (w 0x24cc40a8363172e 0x9446083150216 0x3d444181410072 0x961d780ca8033) (w 0x66020801903fd 0x36ba01cc44f12c5 0xa422580418ec2 0x3d61ca80188197)) (q (w 0x3ee37b8edf06a5 0x24aa07cc0f90051 0x41e0808e0f0246 0x62091c9f30051) (w 0x62099ca790ebe 0x42c64b41478ec2 0x6ec09981be829b 0x5561d188be8267))))))))) (q (q (q (q (q (q (q (q (w 0x241c0b0c7651309 0x1e3410e82bc82d3 0xe6c6ee417583ee 0x620c1ca7902ef) (w 0xf0400c41918eb2 0x22fa0d2c75f032b 0x5dc46341bb8ec6 0x15fc718800882ef)) (q (w 0x6fe37286d70ad6 0x4cc07b8183028d 0x233c6a88876828f 0x640bb8dae838b) (w 0x51c09980f70306 0x22a4728890a8267 0x4ce0df8132828f 0x1d341d78f0f1891))) (q (q (w 0x1d8c4478269109a 0x11dc23a86e50dae 0x4cc3ff832f10de 0x5de1948337066a) (w 0x1b9436b85550f7d 0x5dc19b83350266 0x1d8c2d0888e82ef 0xca436b83130ffe)) (q (w 0x69442681770f8a 0x5de19b8133066a 0x60e23b84750799 0x5dc1e0884d0eca) (w 0x6fe19a83370266 0x640bb87590305 0xcdc19a8133037e 0x8c1e888d88267)))) (q (q (q (w 0x645c880290896 0x3ed446c40238ec2 0x22040fc8b91067e 0x5de1d787610032) (w 0x23ea0c1c17f1201 0xfd402d41bf8faa 0x2400885d118e6 0x6c43b41cf8026)) (q (w 0x15fc01441d590d6 0x7be185869e83cb 0x18ca0fdc1cb1365 0x150435a86b90c1e) (w 0x11cc4b541ff8ada 0x314a107c66b1072 0x187c43e421d83fa 0x14dc63f42318c2e))) (q (q (w 0x82425442418d4e 0x4b632d812c848f 0x18820a9c1531175 0x18fc358424f8a4e) (w 0x9a63ec890a84ab 0x93e295809d049d 0x7b2030c52b00c2 0x394a0f6c7370c6a)) (q (w 0xdc0f6856109ae 0x93c0308cbb00fe 0x1ba030c52d0a56 0x1844d3407f8a56) (w 0x25140c8807f128a 0x6f4014406180fe 0x6462b4802880ff 0x1cfa0dec06f1289))))) (q (q (q (q (w 0x11fc01441ed865e 0x9ce2e18028849f 0x1be426387330981 0x9f62b5802884eb) (w 0xa2142c49f0051 0x30fc01442878aca 0xa3603780aa8517 0x1962149c06f19d9)) (q (w 0x1584740429588e6 0xa6637a89dd0c66 0x79c06b84e91e89 0x35e09a84c50212) (w 0x52084c4b31dad 0x37b209ac5350aea 0xdfc2ab42a98cbe 0x57e0af86ae8563))) (q (q (w 0x1ba110c2211699 0x5860b082b38ed2 0x49e07281270051 0x620e3c1c70031) (w 0x135c22342b589ce 0x12bc31b8ead154e 0x1bd42b08419082e 0xa9e15380188573)) (q (w 0xb02081c1030051 0x1f8c02c42bd8c0a 0x62405085e302e6 0x223c69a807b1b46) (w 0x28a400c861907a6 0x20ec01487610576 0x1f8202cc17f0036 0xee01d803d1ef2)))) (q (q (q (w 0x34dc7ba8dcb067d 0x1724319847a807b 0x11bc2d441738016 0x3cc44742c18dea) (w 0xcec0ba40f3820a 0x1c74447807b0ad2 0x22cc15180290576 0x1e8c1d887d909a6)) (q (w 0xf72082c3af07c2 0x5b41e7818914f2 0x1ec082809b0122 0x1f64079871d111e) (w 0xf843d182bb0762 0x5d2079c029075e 0x1b6c0b6888f00f6 0x11bc23c82a30e2a))) (q (q (w 0xec41d782bb0676 0x1e8c01480f30266 0x16423f40f387c2 0xa41d883af1d3a) (w 0xacc07983e10f46 0xa400d818c80b3 0x145400c40f38ed2 0x2adc2788438820b)) (q (w 0x8fc0774133801a 0x5b6037890a81df 0x20e2030c52d00c1 0x1bdc69641758cd6) (w 0x8fe31b8cb4831b 0x1d1215dc30d1fa1 0x3cc54842c38602 0xb362928c308593)))))) (q (q (q (q (q (w 0xc0a16dc6f71411 0x2c02242f98c72 0xbfe2a084b0808b 0x322155c6390555) (w 0xc3405740c98702 0x53e37b814e815f 0x22a083c53f020d 0x18e41a4408b8d7e)) (q (w 0x87e2a0821e8607 0x47a183c08f0899 0x1cac154411f8e1a 0xc2620882808553) (w 0x76a186c3b511e1 0x4cc15b41db8016 0xb2e1658344856f 0x117a189c5211649))) (q (q (w 0xccc06b43198dea 0xc7e775857a81af 0x1e2a0dbc709036d 0x14c44fe432f8c52) (w 0xcd639d80188667 0x6219bc7130031 0x1cdc00c433d8e22 0xd1639c80188683)) (q (w 0x621a4c6310031 0x1d5400c434f87a2 0xdae34a801886c7 0x621b6c69b0031) (w 0x168c00c436f878e 0xe3e1ec801886f3 0x621c8c3d70031 0xf2c00c43958792)))) (q (q (q (w 0xe661ea8018872f 0x621cdc3d30031 0x14ec00c43a58c6a 0x663ab8018875f) (w 0x11a1d8c74f0b55 0x1d3c2bb40478e9e 0xf063a787408773 0xa21e1c74f07bd)) (q (w 0x5c4014416f82de 0x5ae0b5802882e3 0xa20c0c1810051 0x3ac01440f181e2) (w 0x7060e0802881d7 0xa20c2c1850051 0x1ec01440f781ee 0x61e0c3802880f7))) (q (q (w 0xa203bc0770051 0x130c01441af835e 0xa60c48028878f 0x626345851d054d) (w 0x1e9a1e4c7630139 0x2aa47cd43cb8862 0x18245aa8aae879f 0xf2c33183cf16c6)) (q (w 0x1bdc4838bbd11f6 0x1d0c36781470a8e 0x144438183af0b16 0x1d8c15a89030976) (w 0x1d641b583c90306 0xad4688890287a3 0x143c390878687a7 0x18b400580a1120e))))) (q (q (q (q (w 0xa9c2e6843b05ba 0x60c1d786cf0da6 0x4141e88c430792 0x1d6415a843911f6) (w 0x162c47d85af0ec6 0x60c15a89030976 0xf263b187590792 0x143a1eac75906c5)) (q (w 0x6cc48380a11c5a 0x310c25583cf10d6 0x237458888c487af 0x21ac1eb839b0722) (w 0x12ac1d783d5079e 0x1d6408283d11886 0x21aa1eac3c90ec6 0xb8c11d89071f6e))) (q (q (w 0x11ec0d983cf06ba 0x182415386af0d6e 0x310c25583c907aa 0x1b4c08283af07a2) (w 0x6ce3b187590d9e 0xc7429a8b2b1205 0x65c46288dd002a 0x310a0cbc38f0732)) (q (w 0x1d8c1e4c287078e 0x1b440d9801906d6 0x21320d9c7590d9e 0x10e21e8c10301e2) (w 0xe9400c85cd056a 0x2f2c46243d5812e 0x58a1ecc8a907af 0x237202fc05f01ee)))) (q (q (q (w 0xe4c3a643dd8f62 0xe6c1a782608727 0xb5c75c831087bf 0x1dc43f68633022a) (w 0x9f40f28c4302ea 0x231430488dd0c1a 0x2e5c47d83170cb6 0x80478289db1ace)) (q (w 0x45603782670c4a 0x1a1408a8dc1120d 0x60a0bacddf022b 0x39540ba82d7813a) (w 0xb2472a4115822a 0x17f20bac201068e 0xccc60943e38c12 0x1314297833d056a))) (q (q (w 0xfbe1538a8a8667 0x12da1ffc6091b51 0x79476240b38166 0x10463168aee881f) (w 0x5ea209c75f00dd 0x105601482c71b5a 0x108e1c1807f07d1 0x18cc0af444b8616)) (q (w 0x11b433a800b15f2 0x9343a6444d80de 0x1bc42bc85671936 0x78e2e781e2889f) (w 0x116e2298db108b5 0x1ad212ac2fb04a9 0xce222fc67b095a 0x1bc42b3874d0cd6))))))) (q (q (q (q (q (q (w 0x11965d98a428673 0x147c20081fd1609 0x176445788bb10ca 0x3ac23b82a108ca) (w 0xe240ad80d901ee 0x2e405e8c0f07d2 0x1ad427e84ff0c2a 0x201c335820f02be)) (q (w 0xce41ff844d07c2 0x2a1c1ca80a108be 0x642ca819506de 0xd244c982a7072e) (w 0x98205cc06f0826 0x109c21d85cd0c5a 0x2422380110026 0x117c1b780b901d7))) (q (q (w 0xe5c54383950142 0x153c20982a70692 0xa9c1a489930032 0x19ac07540b98826) (w 0x117c05c80430a9e 0xe541b78a870142 0x264c1538019072e 0xd5205cc4130692)) (q (w 0xcac37c81e309c6 0xc744cc88ea81d7 0xad4607824906be 0x4c075806b0b02) (w 0xe542a78d7b04c2 0x2e41f08019032a 0x2c15383490476 0xe5413040f78c12)))) (q (q (q (w 0x3dc1a283410026 0x56e1cb8a8681ef 0x3de15380f717ca 0xd04107c4470875) (w 0x9261a486e1068a 0x35ec13080eb0b01 0x641ca854f0a8e 0x56c5f286b70492)) (q (w 0x2e41a482a701ee 0x160426583b881d7 0x3de19585cf0a8e 0x1602150c02706a9) (w 0x148c6fe41238246 0x12e406c848b08d6 0x67c0cd8c130052 0x28404084cb00d6))) (q (q (w 0x15bc25a856d0872 0x10c407b8123095e 0x764009843b0cd2 0x1c2e7825d0656) (w 0x1adc35880eb0172 0x1d7c07540f79af2 0x173c28281c28247 0xb741e18261033e)) (q (w 0x12bc25a856d118e 0x3dc2a785510246 0xb5207bc6b701d6 0x180c0b288c7061e) (w 0x59604e85448247 0x1bc14387591945 0x1144060419b891e 0x19441f281810d6e))))) (q (q (q (q (w 0xca40cd864b118e 0xdfc2a2856d0ae6 0x24c04883c28387 0x23cc6b789768123) (w 0x1bc60787591076 0xdfc1b883e103b3 0xec40e1801484bb 0x231c3d983bf096a)) (q (w 0x9740cd8479077a 0x3e455c834c8387 0x76412ec1a3043e 0xfa418582fb150e) (w 0x9ac3c083e1010a 0x182422e41d98386 0x9745434261895e 0x9760e583e905f6))) (q (q (w 0x3b1216ac3370031 0x310a16ec3450682 0xd2410742fb8ba2 0x1a5a107c24901ea) (w 0xd2400c85470346 0x14dc09f43398c5a 0x282a09fc16302b2 0x2820b1c63d095e)) (q (w 0xfa21dcc397072a 0x151400a43bd810a 0xee419e87b3096a 0xee21dfc019072a) (w 0xb8402383db00c6 0x220413d88d880c7 0x11463ac82a6884f 0x123c22ec28705f5)))) (q (q (q (w 0x2384729445f8c96 0x143429180150a9e 0xa1c5f783cc88cb 0x1a941de848f0c96) (w 0x1196353846488d3 0xa1c62c827b18e5 0x192c345848f08a2 0x117c1c0837508a3)) (q (w 0xfdc2d9445f88d2 0x1be400480130022 0xfde2b0843d0202 0x117c21ec2871945) (w 0x117e325848f00de 0x192c247806f0879 0xdf41b8845088d7 0x1146235846908be))) (q (q (w 0xd6e440835b1309 0xef222fcc3501ed 0xef2234c37d0616 0x19a40cd446b8d56) (w 0x11440478669041e 0x308c4a2446d891e 0x1d64237c881130a 0xc3c23683b908fb)) (q (w 0x1bc23586b7054a 0x27403584510cb6 0x11fe1f2846b88d2 0x76431780f708f5) (w 0x1274327864d077e 0x11a404e848f00de 0x151c235837f06e2 0x3de228847f0d6e)))))) (q (q (q (q (q (w 0xefe65d85231055 0x464651842d1701 0x1d6441d8881128a 0x10c41dc81c30c5e) (w 0x128c25a856d01ee 0x123c037847f0d6e 0xdfc234809d08a2 0x78c22f40f788d6)) (q (w 0x11ec22385530aa2 0x83c0e1862f0876 0x3dc33486f7011e 0x1144247846b06e2) (w 0x11b207bc469013a 0x7640ad41198c12 0x182435b81190612 0x46604e8451095e))) (q (q (w 0xf5407583670779 0x3dc31686a90c9e 0x17320f1c3490232 0x111c009801107f2) (w 0x154c07a43678012 0x9ac075836707ab 0x1144247834903c6 0x3ae08c80f70c5a)) (q (w 0x11f4218419b8336 0x2c31680eb0336 0x274035811901ee 0x2612075c65b00de) (w 0x272434440f79392 0x4d43ac865b130a 0x3ac03781c31c6e 0x2742288163095e)))) (q (q (q (w 0x208c3f2804a8233 0x66e6078b1111be 0x19cc0bd834b0051 0xa1c009801100ee) (w 0xf84247819b0862 0x5ee1bf837101d6 0xc742df8fd50911 0x21b4433886910fa)) (q (w 0xe54051817b1036 0x4641cb81950772 0xdc41bf83e507ce 0x11440b180eb0cb6) (w 0x1c1a08cc09d00d6 0x5ee1cb83b9150e 0x66a0e1c06f1c6e 0x58c07583e104ba))) (q (q (w 0x23ca0cdc78108a2 0x97646c81e38332 0x70c0cd82a50779 0x8c422881630232) (w 0x11440b180eb04d6 0x5429a81d88233 0x2a1c05d83b90346 0x46431b86b7061e)) (q (w 0x46604e84af08a2 0x10ac37c84e102a1 0xc4400380b704c2 0x11ec168844107be) (w 0x18241a486b70032 0x6c2003c4af0652 0x620a8c2b5067a 0x33fa0cdc2b5067a))))) (q (q (q (q (w 0x6c631185230802 0x70e4a2898512da 0x81c0ecc2870df5 0x33fc2f285d90463) (w 0x27b40ec42618cb6 0x8c42ef41d98d92 0x98420085d903b2 0x12d41dc41d98cb6)) (q (w 0xad4130c0150463 0x20c44b281830396 0x143403085170a46 0x196c04e81c303b2) (w 0x72c13041d980de 0xd141a08e5284c3 0x1a8c1b6846485a3 0x66c350864b0d4a))) (q (q (w 0x24ec28883bf127a 0x394a188c48f05a2 0x123c325834b850e 0x123c1a543bf83b2) (w 0x1b3c1aa434b83b2 0x59a1efc0190dbe 0x1e543a4818f075a 0x12543ba872307e2)) (q (w 0xf7c2c584f5018a 0x1fc448781eb03ea 0x3640cd893d0976 0x26aa062c407003e) (w 0x31454c8adf01d6 0x2c2c58e865b0386 0x66c49e87031276 0x76418882d1077e)))) (q (q (q (w 0x123c1a584310c82 0x22ba062c06f013a 0x76449d80c50372 0x1bc32d809d0386) (w 0x92419c8870818b 0x373c3118e8b054e 0x31624780c50c2a 0x241c1c280eb1175)) (q (w 0x58448341678eca 0x2240d680a30772 0x13dc16a819311aa 0x59c7a9842f0b16) (w 0x2c7425d8b0b003e 0x249c0cd89730e06 0x1bc32d81c30a46 0xb7404e89691282))) (q (q (w 0x3b1200fc48f018a 0x31400f864b050e 0x6545d6401f891e 0x310c3a487250113) (w 0x19a4247865b0eca 0x22462140c5803e 0x125c06283b3075a 0x123c143806f1946)) (q (w 0x4e200fc01f0cd2 0x14dc0cf82fb06de 0xad419e85010a16 0xbea044c011088e) (w 0x115c2a080b70772 0x4435b83f308a6 0x18dc78584470026 0x7c257848f0cd2)))))))) (q (q (q (q (q (q (w 0xa942a082fa818b 0x111c25786b708a6 0x4c008800907e6 0x123c5f78ca28013) (w 0x80408c8c448023 0x18f463980111532 0x127476280090c12 0x31400f848f0cb6)) (q (w 0x46400f400980de 0x4e1b78be08023 0x123209cc3950f65 0xe544e28eaf013a) (w 0x150409c84af0772 0x4c2a08261075e 0x1aa406280110272 0x7c30480570c7a))) (q (q (w 0x39743b280f68023 0x182431e801116c6 0x1bc062801f0cb6 0x3f1a008c0090862) (w 0x1ef425d85bf1d32 0x10640c1844304d2 0x2ec1cc8015074e 0x397c1e783af05aa)) (q (w 0x4e381806f095e 0x4c2a0809d08b5 0x12bc35b848f00ae 0xce472f4013803e) (w 0x2b7a009c06f0026 0x99c3b289070e42 0xe9c00388a88177 0x196c05d83b50766)))) (q (q (q (w 0x193c037801f091e 0x1e133864d0862 0x1bc0038fb11309 0x18940b440078862) (w 0xd2423d823b000e 0x1adc171864d00de 0x2d8a003c01f095e 0x3dc133865b0eca)) (q (w 0x1bc32d8013000e 0x1adc0ad84310c9e 0x7c25780090022 0x46445b4007818a) (w 0x7c0b18879061a 0x3144b9806f12ee 0x123c0038e970862 0x1bc00389770bce))) (q (q (w 0xd040444007850e 0x1c0cd86e3068a 0x17441c24007891e 0x311420c85411222) (w 0x123c0378ca311c2 0x192c350801f095e 0xa1c00384510d4a 0x2600d817e800f)) (q (w 0x21aa008c759000d 0x2740e14013822a 0xa1c0088e290cb6 0x2bc445f40bb80de) (w 0x196c4e48be701d6 0x58c44081fd0c4a 0x123c651864b0176 0xa1c3448e29130a))))) (q (q (q (q (w 0x44037809d12da 0x116c6758976818b 0x12bc4e486090612 0x3ae037896d130a) (w 0x14444bb8a990611 0x150400a858b01d6 0x2144b680c51076 0x58c44081fd013a)) (q (w 0x1a2400386ff0cb6 0x328c3258e29130a 0x1bc24782870022 0x4423880bb095e) (w 0x1ac4062c06f000e 0xd141a083cc81d7 0x3de58589770336 0x12f425f8247176d))) (q (q (w 0x148c20084d909be 0xf8c4a281c30c46 0x17544978811018a 0x456037809d12da) (w 0x45408cc633049d 0x4e65bc845a822b 0x22fc56e83bb11e5 0x1d84485816384d6)) (q (w 0x2204345836b084e 0x1bc0b1416780de 0x12bc174829682c7 0xb8c566416983fa) (w 0x59c0b186b511b2 0x1bc44081fd0c2e 0x185c0b4890b02c7 0x18f444084af0b7e)))) (q (q (q (w 0xad400a416780de 0x242c13487610106 0x59c02b816302d3 0x134c257806f0c7a) (w 0x5a6037816882cf 0x15c0b481ef02c5 0x175406281670272 0x134c12784af022a)) (q (w 0x22fc13588d88273 0x12ec4408e2f0096 0x9a441d897703de 0x4e428685410a6a) (w 0x24bc40880c509a6 0x25b209cc06f022a 0x1bc09c8163813a 0x251410e816282cf))) (q (q (w 0x59c03781151102 0x153c1d8836282cf 0x5a606280150d6a 0x231a0bfc4eb1bc5) (w 0x389c1a6418f80ee 0x10ec0cd8438833f 0xd0414a85cc835b 0xb5a0dcc349074a)) (q (w 0x1444a241c38036 0x1464bb8099086a 0x1ebc02881990771 0x7c45a4877911e6) (w 0x24bc40886f903d6 0x26605188810c4a 0x91418f87ab00a1 0x14608d8111125e)))))) (q (q (q (q (q (w 0x9c404c82ed1215 0x46c089805104de 0x18940d5804f0222 0x2b9c47940519102) (w 0x7c445f879303c2 0x5c497820103fa 0x251413b86928133 0x1314088892f1022)) (q (w 0x118a0d5c11b12ee 0x46c137832f1f0a 0x44e0298113022e 0x1be45738d7f0541) (w 0x7c404c88bf03c2 0x44c0f582010406 0x220449787050356 0x44e1968c408133))) (q (q (w 0x45e29b83af0a05 0x1bdc3748ae10225 0x1e742c9866c8227 0x3aaa0d5c5c9042e) (w 0x766270842118f6 0x52130c4b30d69 0x104c45f426f8396 0xa5e209890a84e3)) (q (w 0xdac1e542a18eb2 0xcec5e2835085a3 0xba60e6858885bb 0x584483875902f5) (w 0x8c435b417b8ec6 0x119c1284231854e 0x9ec1534251809e 0x4435a42ed8d16)))) (q (q (q (w 0xc3617684b50613 0x21f41b888d50772 0x58448383e506fa 0x5ee3ac876302f6) (w 0xdfc03f815b07d1 0x31e0e580c68623 0x20da05bc0b71559 0x249c404804b0622)) (q (w 0x241c1b788d50172 0xcbe0bd898502c2 0x2df20a2c14504a1 0x5844838369030a) (w 0x21f20c2c17b130a 0x371441b839f0096 0x2e4493880901f2 0x26140b08907003a))) (q (q (w 0x9460c288d502f6 0x21f41bf804b106d 0x2024195839f05ba 0x241c00e80b9124e) (w 0x23540bd898502c2 0x23ba16ec251030a 0x12c0cc88370562 0x2e44938809065e)) (q (w 0x26140b08907003a 0xcb43e642b182f6 0x21f41be8221144e 0x235412882dd0562) (w 0x241c0bd8985030a 0x9f4207417b82c2 0x11da110cd3f030b 0x1dc03d80a11772))))) (q (q (q (q (w 0xb1c14e81870302 0x1b5436b867d057e 0x7ac5984181854a 0x2fe411081850302) (w 0x20dc293817b1176 0x2cc445d418792d2 0x2502128c52702f6 0x125446383fd0576)) (q (w 0x1e7c63784df11de 0x7cc1028b6d0752 0x149c0c382511766 0x249c404883717f2) (w 0x5ec0c286411176 0x2f2c43e418592d2 0x2e44c788d50896 0x6160c2817b1176))) (q (q (w 0x6160c286f10441 0x6160c2827d1ec9 0x6160c282b3120d 0x22ea0c3c09d12d1) (w 0x6144c2817b070a 0x2714307417b830e 0x5860b0817a830f 0xfa40bdc39705e5)) (q (w 0x5840c2831a8443 0xae01583b882c3 0x616185862d0461 0x87a128c2b517ed) (w 0xbd42f1821f875e 0xac61ff83b8853b 0xd3409482151099 0xdd419b80310f32)))) (q (q (w 0x12fc77181a88063 0x23dc3f484d90d8e 0x148c200886b0c4a 0xbb43d341a991f6) (w 0x5446280c5075e 0x6a42a084af0062 0x22a407c809d0306 0x21ac04181610c26)) (q (w 0xdac4e483e28063 0xa1c1e380c51886 0x584331878711f6 0x21ac018872105ae) (w 0x63 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(1,106115154387104),(3,15905833056),(4,14227611673),(5,15638241382),(6,100616656592982),(7,6752319071829623316532),(8,15905824864),(9,7084306385121254539317),(10,999917878492004448),(12,1126035162746568830),(13,5704785945),(14,16980025388),(15,130305550696544),(16,257522056647681663110960414726),(17,564551437373782131361689542692),(18,1139456889307177005),(19,14295670933),(20,87971266199692),(21,3914960666522248937716767368077365),(24,564558692552270036341405515840),(25,9298122885734654246967),(26,37887075134480309149838162207525896237),(27,13423403111),(28,9298118385429803147317),(29,12214247431),(30,982950083301499211987584131078),(31,531481937547378695),(32,16913006719),(33,139105000063157),(34,129207985897574),(35,1076488965479981159),(37,31132275073017152178167814),(38,8781713141308351840300),(40,188588245513975520574236316363325810469368716865970180),(42,7084364957756342927404),(43,14362927207),(44,4362575925),(45,905332388095271008),(47,7969898764533436194949),(48,13422501913),(49,39715433032384131882314864019211755623),(51,70125113921492577663877265),(53,14228562004),(54,900803498022609028),(55,2072672),(56,900812294652502148),(57,39048121122404051682412207356361359364),(58,905316444572622988),(59,9731940396),(60,125906229420180),(61,9463439404),(62,9003083092240293970125),(63,12953329817),(64,918813498284212269),(65,10805780576),(66,12953329760),(67,8449514115398290841644),(68,70730204196261326381629536),(69,3837386676579804274711),(70,19344621101943064459608070),(71,15369789542),(72,102266796384383),(74,7416419872881677336672),(75,15772442726),(76,343040019959445598535219022315768848244752),(78,1744992),(79,9076626847212990832787),(80,11678236816),(82,4612140928723895820329),(83,31133566489232894897692717),(84,70730204146705235390537773),(85,138552693219412),(86,9683585817366372338850920081747791491992215666692),(87,130855373971601),(89,941364485729394785),(90,9224403478279714316390),(91,900817243528798345),(92,16980123750),(93,15906439264),(95,1017931726775959654),(98,1941600),(99,7416460413524660879456),(100,7969808684294551576709),(101,12885942368),(102,1099004214166470700),(103,119859250946199),(105,2072789),(106,138550545227828),(107,4990076945549871640387038838448275),(109,454892702174224403),(110,3247009793179455217672),(112,247727119315181573),(113,31435797948646746740695045),(116,14295441557),(117,130857454403680),(118,14967029857),(119,1031441426146467993),(120,12147925139),(121,532505),(122,1126020311822418016),(123,623993715535236734696118984772),(124,12147957909),(125,69217792390006044389163048),(126,1098978926540390548),(127,32439150157844),(129,12147925125),(130,122610244370528),(131,8560320691627378516121),(132,1062977068898721937),(133,974901),(134,4353913542086423437362),(135,12953501750),(137,76170886956406666973044860),(138,558502435665739821),(139,7932991751842769649760),(140,131399961854048),(142,16980599013),(143,47832447205407),(144,1338772741642229448518014897012740),(145,9113560869956146217056),(146,8634058123377506631851),(147,76467251603519573124653077),(150,8744211601234835447833),(153,8449509606301105332326),(154,8080642292567367745632),(155,16118532504828590916540500399706284038),(156,7416149619516814041133),(157,16980467941),(158,824258248953724972),(159,3732414025609069881270933371551840),(161,139103925960768),(162,160624244433294611387716967714339827032068),(163,1135023667216285760),(164,106115154255916),(165,9003042552144851132460),(166,12215287927),(167,9224480048271284674723),(168,968391031161602144),(169,68915413302564516335616045),(170,138551351476276),(171,900820542130692168),(173,12953460862),(175,8781713156154846675041),(176,1867876),(177,138546787385428),(178,977398780306587744),(179,756672913897947181),(180,65289890402499013377245280),(181,10671579283),(182,105561438552128),(183,12550627475),(184,14698111123),(185,1108014716318695526),(186,475399504041487908612635697177),(187,9297915686061095690285),(188,954878033189175392),(189,106114751381548),(190,139100503080984),(191,112163609419925),(192,9039967574835309346860),(193,14228652116),(194,869287645271605344),(195,4726365991507688231897576397439079),(196,1076429586952806473),(198,1031424932129742981),(199,106115422593068),(200,1794261),(202,12953542782),(203,4503209975822620253811684745412633),(204,572013781484757033),(205,1126030763155767392),(206,122608030015634),(207,76169115852773669334908972),(208,100615515463704),(210,12953542753),(211,37480722275692616723480620),(213,41543364945227193804792254998085148716),(214,5071211539351892587326175722651744),(215,10805829785),(216,59380406591561),(217,134703060328512),(218,65289927228429318027944084),(219,257522661737852841371265212481),(220,584378731273421983326170759270),(221,138550545489972),(222,109959485063240),(223,954873085051469896),(224,12953329809),(225,105559559249945),(226,64079783811091639048773677),(227,106114214731902),(228,88520954880096),(229,106113677860960),(230,106113677795424),(231,70730204146716775429972008),(234,954868685393428505),(235,3726467505962992566307),(236,75566940555442764249604279),(237,73753145997634154232348774),(238,139101174423678),(239,127557107327020),(240,163424709612943488351884935172),(241,76169189396542387269328937),(242,2072781),(243,9076897086833958805682),(244,1071982617677865062),(246,74357940935341590908985527),(247,1062960025931423840),(251,65893098762568131694133292),(253,869291496448401504),(255,584378731347294524715394343008),(262,9334917291942633218112),(263,589330189420595642534363709536),(264,139104999874604),(267,125905155678252),(269,99517145063468),(270,3800484189480675549225),(271,7416374831387845312608),(272,869295893890711596),(275,99516876365868),(276,125906229436460),(277,125905155432492),(279,6641584561993418833965),(280,8560158541694794252384),(281,1026913085091373101),(282,69218382699329952165290086),(283,1067479020399124524),(284,382838957232390169),(287,125907840344228),(288,64986551989824697419333728),(289,8191327256760424734816),(291,269901457261869364899290955782),(292,9261337509270549151846),(293,1031423831812808851),(294,1139541012483833908),(295,15704490080),(296,65289927250955012343316576),(297,92919941062758),(298,1062977068361703526),(299,96218610196582),(300,100616656707686),(301,32988905938979),(302,76169189644242017451827241),(303,100616522457190),(304,1071986467176579217),(305,74355690229874573739974759),(306,819750800901554279),(308,1135023667216056444),(309,106115154485344),(311,8191327260608715497568),(312,98964570341428),(313,134152700993689),(314,76472897005352040682397798),(315,2089338279058619450611052665053190),(316,3726571092053426774041),(317,60480052191273),(318,2072795),(319,8781713130314444120229),(320,8412683688093162455136),(322,117110941868213),(323,1794144),(325,134152768102547),(326,116556756156500),(327,139104999874765),(329,98964570112052),(330,619041959436878880845826687143),(331,105561640108096),(332,72242025630137906023415904),(333,102816082649132),(334,7416388338886380355628),(335,102815814148140),(336,12885942336),(337,129205167022124),(338,12953460780),(339,16040050790),(340,4058765636908144353325),(341,1031424931324518553),(343,70124486732194070666453036),(344,8781555508725532311654),(346,122609975935072),(347,609140252252913194481826996326),(348,125908377215072),(349,129755862343825),(350,584362711161498060632718368812),(351,1062946280492531756),(352,1044961022799683789),(353,125908041408556),(354,1062942981554798636),(355,1062946280089681964),(356,1139516262397976597),(357,311994441502340579984106831878),(358,46734143332357),(360,1058460272245588012),(361,96218274431020),(362,1126030763625996414),(363,12885688404),(364,959366237305085976),(365,1031423832416788613),(367,1044961020786016300),(370,98966247776308),(371,31133566426180300218638372),(372,869295894494847072),(374,131400095686697),(375,125902403428404),(376,40878588658329509370252511807982084132),(377,106114751643692),(379,106114751733918),(380,1099007517064077481),(381,1053962173263904920),(382,106114751733804),(383,999909628463685728),(384,11879653420),(385,8449424030210529992807),(386,139104597401644),(387,1099009166331715686),(388,1071971072335650912),(390,53198086186347338425360425),(392,106115020038270),(393,30528955996465789567008793),(396,5071211539049734932918414081597588),(399,118781315506006526596947972),(400,16980484140),(401,2109620689871344523598971118075908),(402,314456719431473752424658894852),(408,905329640255725664),(409,968391027940376672),(410,16845856894),(411,16577388670),(414,16577650814),(416,16846250110),(418,16846119038),(420,16576921702),(422,101167217803412),(423,12550856830),(427,609135717120774578350027063398),(429,623990694770214206912927924269),(430,15906480172),(433,16040845438),(434,626471715366562445699417620524),(435,74357719610440953254690918),(437,16040943742),(438,16040452222),(439,12953510014),(441,43827361287577307082596356),(444,122610245099646),(450,68725181513781),(453,60480052568134),(454,8449577176790941769861),(455,12282224766),(456,12282355838),(457,76473782561657570028159020),(458,12953444478),(459,12953313406),(460,12550660222),(461,12550791294),(464,16980287584),(465,105565196886068),(466,131407411134566),(469,7084238822330750910504),(471,122606217838688),(475,454892702778204165),(476,12953190526),(478,106115221553248),(480,9298289545313575714943),(481,837769597927276671),(483,1679456),(484,128655746138176),(485,1071985917890379820),(487,1071971074013733022),(488,864790645130305600),(489,552179290609664534924084453440),(490,120404979794016),(491,7084369436065793482793),(492,7084369478399608487977),(493,574459795531526292528778248295),(494,7084387449364791337005),(497,1071986467175972960),(503,891805646093008998),(505,108312768168068),(506,109412279795844),(507,8634035605379034062944),(508,124805442584708),(511,1071967224045117542),(517,4827787950300406179649483396931681),(518,125905424130092),(520,1062963874222121062),(521,2072703),(522,2631798307170481285616743178768695237205393452),(529,106114684625049),(530,16980418604),(531,9297978760649094578279),(532,1044961022799421484),(537,179227241021511),(538,179227241136199),(539,118210990497894),(540,14362935495),(541,9076870068534930620518),(542,1135035762649038944),(547,128657491853511),(549,12953395353),(550,139103590482022),(551,139102516576308),(554,292173798576740436888661393412),(556,8449568162992670687328),(558,1053954475876876384),(560,1058473469204021350),(564,106115020169312),(567,623990695951003994810305126445),(568,138551351042172),(569,100067035119783),(570,120407396073604),(571,129203489095812),(573,9076870068534930358374),(576,71335257271255916770066476),(577,16980222048),(578,130857454641328),(580,31132275073019899883421700),(586,262470491963644302907209203716),(587,15906676780),(588,19607451722954899014019324377672318980),(597,14027432032),(599,14027399264),(602,14026940512),(614,1071980970558169190),(619,14295867488),(622,382835108404863001),(626,950371684984594581),(630,1031427131152957484),(644,102262970482746),(647,130855642210348),(649,824242303149252632),(660,139098422247448),(666,119311441666144),(667,119311441272928),(670,3837377653436489867269),(672,119310501748832),(675,14966988896),(676,7969898771131109802080),(678,3726638666389339316244),(682,139105000128556),(685,31435797948646747881676805),(688,14698586208),(689,16980336736),(704,1135026967093543009),(706,46732801245209),(707,8560320698775345209508),(710,105563317854232),(711,563006585048506404),(712,1053962173263855674),(714,1004422578033639521),(715,12913288357932669026334),(718,125907236102188),(723,3800452665933491224649),(726,3800358072196287201305),(727,463922444504809545),(732,8375637053915691892838),(739,1071984267951915110),(748,14227767348),(749,1062975419631140960),(757,6899875010021461950508),(760,1031434277172854828),(763,1062977070777794724),(764,833265441161150488),(770,100067035111527),(771,131404995551334),(772,15638012006),(773,869294244153262124),(774,16577388646),(775,1049464070926041191),(776,7969822190145161552008),(781,106114214731872),(789,128108473950310),(790,15637749862),(791,16577650790),(793,16040943718),(801,60755311598650549368684640),(804,477901376246550317024478961668),(825,56221544649710708374732844),(835,53199008586589874149933100),(836,130306758639660),(838,117112149655684),(840,3837377660034230853640),(844,1031441426146426982),(846,70125741290956511709241502),(847,1062960024790573152),(851,95668317397088),(857,1031423832416747564),(861,1099004214502015020),(865,31435871735624143372337174),(866,1135012663307706413),(878,106115154387040),(883,1031414485225668652),(894,1135006066506440749),(901,1031411185482768428),(907,1071986465498603616),(908,9003069581441411350572),(911,6899870506421901688876),(912,8412580081103282741285),(926,1098977825820672044),(933,1071986465028489260),(941,125906228920364),(949,14351864145614343290884),(950,14499438098204019703812),(951,783719254499467401),(959,999917875270656096),(960,106115422945376),(961,16980418741),(974,8707894651364685422636),(975,48384216080403),(976,30528623955072464741277704),(979,1071986467646193708),(980,1135006066237988909),(982,729666712316706881),(984,55529297059885),(987,604184865318429912088492261508),(990,954868686333870134),(995,68726724976685),(996,1099007517063979172),(1000,1071984266945257574),(1011,106115086327859),(1013,1099008066819752038),(1014,1108014716520022118),(1017,1062975420101042345),(1018,1062960024320213036),(1020,1044961021390094432),(1030,563005482449936429),(1033,1062975420436652134),(1044,729666712316706840),(1062,864780198695960640),(1095,1134996176338190460),(1113,138554169589844),(1123,12953542800),(1136,8560271153681214808240),(1139,9298217461874705612844),(1151,130307496837164),(1162,14698586236),(1168,8707894651364685938852),(1178,5354813653491273922465216791248900),(1185,74357387276285060783947878),(1210,7933045818130055766118),(1223,12953510041),(1224,423386749323370518),(1225,16980598910),(1226,1062975421309165769),(1231,130855844028592),(1233,14647012061241271173124),(1234,138551887667272),(1250,7416383839136856023180),(1251,3984965149814423920681),(1252,486445391383207977),(1264,6789226070776260657254),(1265,56628540227625),(1269,454896551270432813),(1271,31435797935126603150729241),(1272,270245118056177705),(1287,134702322122836),(1288,833265447134036008),(1297,1098984424098439315),(1304,47834460618772),(1307,125906430894243),(1308,1098979476296245411),(1312,8449581680390569140357),(1313,30240126828564),(1314,70125667436400930001584260),(1315,56631627382820),(1326,1139536614101950566),(1332,8560118009301034098824),(1338,139105000128717),(1339,270245117116358661),(1344,1062977070777671843),(1346,8560118009301436801160),(1347,12953460894),(1349,1071965574308085862),(1356,59380540940324),(1358,609136625364764877852272533606),(1363,1099007517265797316),(1364,11879653534),(1365,12913288357932669026327),(1367,1108014716520284262),(1372,60453080139246041629401236),(1374,8560320698775009304709),(1379,12953510032),(1390,32439150157865),(1395,531457195314110505),(1400,382835108740366361),(1406,108307801612308),(1407,454911946580893716),(1411,7969961814379738636420),(1412,486445391383535689),(1413,48384350789700),(1416,56628808704041),(1419,1031430429688086697),(1423,64875145912358),(1429,47832447205401),(1434,454893802491289620),(1438,69218862391245859177250918),(1443,35738087759892),(1455,4353868500592994476102),(1456,905329640255856742),(1467,3800322043399536713764),(1469,4353827965997123420182),(1470,106115154485408),(1477,16980443365),(1480,32989040255012),(1481,270246217769132073),(1483,454896551404675113),(1487,3691421734),(1499,3837377677628765667349),(1505,869294245697364128),(1507,382838957366747161),(1509,56628540252201),(1513,1017922379719188582),(1515,75566866754954021261688934),(1520,58337386221993389181894808),(1523,486445941139071012),(1536,382838957232504857),(1543,12214337590),(1554,69822948237350),(1562,819752450236145826),(1569,1053962173263904832),(1570,1053962173263806516),(1571,75566940622974765004636292),(1573,69218087537911223741988928),(1577,463926292661215268),(1585,48380189507591),(1591,50033685340180),(1592,1139539362880946240),(1593,1053962173263708200),(1599,534855083523274103454310801556),(1601,69218087537905727257641108),(1602,1098984424232886420),(1608,1098984424232886436),(1609,486445941138989091),(1610,3984965149811403989012),(1612,382838957635182617),(1620,9003074083389556687011),(1625,118780208786929396962467846),(1630,31435318265738591692202009),(1631,50033685340228),(1642,531457195313979417),(1647,481942341511651369),(1648,7416419872882348507272),(1649,3800358068347996520473),(1654,138550545735732),(1657,7379512870086816972872),(1663,3984965149813753159748),(1681,1031430429688012966),(1688,1031430429688012948),(1692,138550679445558),(1698,604186074354943536047022768328),(1705,4353854988144777797702),(1718,1031449121452834983),(1721,3800421139085892444185),(1725,819750800968704165),(1729,3800421132487614578713),(1738,65288746528717261757423752),(1740,968391031162069145),(1741,1139541009127276584),(1743,31435797948646747076239365),(1749,8560118005452542083217),(1751,138551351042112),(1755,3837377679278167629860),(1758,7121285487299111747736),(1780,31435650374687562141933576),(1783,604184865318240770800217137285),(1785,574464631308560197744541761668),(1797,3800421132487614603289),(1802,139104127287360),(1803,125909316288644),(1811,9297974255401676275756),(1812,130307497607292),(1819,138549740429352),(1823,743162661684289581),(1824,106111261384757),(1826,563006585048571949),(1830,9298059801251587727429),(1833,1053962173263970376),(1834,138551350796352),(1835,16913006689),(1837,9335119974268372779052),(1856,1053968221517553861),(1864,138552692973652),(1870,15705219196),(1873,9002880402215488741524),(1876,1139539913710534820),(1884,130857723297937),(1888,9076770979995400216723),(1893,7969817698090406273160),(1903,1031423831544315944),(1922,454916894383218724),(1925,130307497607301),(1927,454896551404675117),(1938,292764215905984553),(1940,138548666687512),(1944,454911946580926484),(1945,14610379787920225026092),(1949,1135006622772535420),(1951,328789163828871193),(1952,138549740183592),(1957,116561655931021),(1978,46733271146515),(1979,68726255214637),(1983,1031430430090764457),(1993,47832715681817),(1995,4949363559935925648426429181608004),(2000,16980418761),(2013,47834460495897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481207 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3140e7836b0f4d 0x541d78105078e 0xc20d4c541095e 0x80401140318eca) (w 0x584018816d00b2 0x25c21b81b88047 0x314c15380f68373 0x1bc4a285230802)) (q (w 0x236417680f6839f 0x73c0f5834d06ea 0x5844a284010a46 0xb420e7c0f900de) (w 0x12bc00a824f075e 0x1bc45f81cf0a82 0x20c011809d0306 0x1bc44040238062))) (q (q (w 0x8e0188023039f 0x1bc4a2821d0229 0xc40b082d70272 0x8e01881cf0046) (w 0x12bc3d383af032d 0x240c585840111f6 0xbec1a0836b0336 0x149c14383c7018a)) (q (w 0x8c0b082d7104a 0x45608187ac8063 0x3cc0cbc5291075 0xc601180310eca) (w 0x12bc30482f10d6d 0xd2415380a511f6 0x18940fe81831392 0x584018809d0cc6)))) (q (q (q (w 0x70c0cb403182da 0xc601180310eca 0x7543b283a11101 0x8c018886b1036) (w 0xc6293854c8047 0x66a04dc09b043d 0xdac0cd40a58dc6 0xd3c21341c38682)) (q (w 0xcd40cd868b054e 0x224097804c83ab 0x1b8c1a285050d12 0x14dc15a833d0336) (w 0x135c1fb404d8386 0x3e450886428113 0x51a097c2670106 0x28441a642158e86))) (q (q (w 0x188c67f421f81f2 0x1ef2159c5270802 0x1af409e81d306be 0x15419180010d96) (w 0x32fc3cf82cd09b2 0x23dc3f482b30cc2 0x87c41285270676 0x100431182670436)) (q (w 0x443fa40018306 0x58410a800111f6 0xa9c3a540018046 0x15612c83ee8023) (w 0x60b6809d0001 0x4f60b086630361 0x23ec09783851151 0x5b40118001027a))))) (q (q (q (q (w 0x964545412f8306 0x4be04e812e827b 0x12bc153809b079d 0x149c3318cfe8363) (w 0x74e0b684010c46 0x310c10ac36b0d5d 0x12bc14383c7018a 0x60c0e988fb0c7a)) (q (w 0x8c000812f104a 0x1a22000c09d02c2 0x6240db874b07aa 0x20c0d4412f8a22) (w 0x2514311812e8353 0x1a7a097c2670352 0x25da0d4c301000e 0x4be0c18765025e))) (q (q (w 0x6c0dbc765032d 0x4be09781d38306 0x45a0e4c1c90efd 0xdb415380a1006e) (w 0xad40d4804d0392 0x409787650a6e 0x40e981610046 0x45e3b28000809b)) (q (w 0x23640aa86fd1e1d 0x1b4c3748f96825f 0x624316843b0b7a 0x100421c80a70692) (w 0x6a64bb843f0c46 0x3e40d480951289 0x4f204ac12f0702 0x10fc62981890872)))) (q (q (q (w 0x26c02b89e0827b 0x4f44a2806900b6 0xdec4bb800f040e 0x27c2dc8bd2801f) (w 0x100421c80a704b2 0x223a02dc37b087e 0x3247658d9519c2 0x16c4a2854100d2)) (q (w 0xdec00783910d4e 0x45c4bb8095066e 0x3e0b080010046 0x3e4120836d01ed) (w 0x1004291812f0702 0x251202dc4f1001a 0x3c08b805b0272 0x60c000802302c2))) (q (q (w 0x1bc00081d3009a 0xa945f04001813a 0x2ae405b813e801f 0xd341de80c70466) (w 0x8e04280f906fe 0x12d423983cb06cd 0xa1c1e381f705da 0xd641cb83b900ee)) (q (w 0xe14432404d8692 0xf84026805b90ee 0xe240c380ea809b 0xee4179807707d2) (w 0x1a2c0008085072e 0x13402d835904f6 0x136000809d07c2 0xe5c1dc82f30619)))))) (q (q (q (q (q (w 0x17e40bd83bc80b7 0x41f0804d00b6 0x72415a8168809b 0x72c1cb83b9096a) (w 0x72c1bf822080b7 0x1947268b0a812b 0x151c4bb80c10a22 0xe9407b4065856a)) (q (w 0x2514200852318a6 0x1dc127806505fe 0x72c1cb83b905e6 0x22fc100809d12da) (w 0x5844408001012a 0xc22026c04d032e 0xbb425a8065950e 0x25600083970772))) (q (q (w 0x16e1cb8a8700b5 0x206c011880d10c9 0xd640008161012a 0x1ea45cb4095809a) (w 0x8c45f819511e6 0x4440835902c2 0x8e0268095032e 0x41f0836f181d)) (q (w 0x90c03040238046 0xc34607404d8a1a 0xee400082f307c2 0x41b78001072e) (w 0x143c1e58c72812b 0xebc1dc8363096a 0x21e204fc001020a 0x1ae43078b2b0a6a)))) (q (q (q (w 0x5418480c5054e 0x219c0e684b5063a 0x6541b783b910d2 0x254152809f0002) (w 0x19204ac0230002 0xee44e484b5054e 0x2540008663072e 0x1f1c434406582c2)) (q (w 0x5843318001032a 0x2642032c09500ca 0xad44bb851b0236 0x25b204ac8d90b16) (w 0x80c07181110666 0x2cac4bb845506c2 0x23cc051804d063a 0x189449781950772))) (q (q (w 0x446c80950e0a 0x8c032888102c2 0x582011c00106de 0x5940b4404d82ce) (w 0x1dc0e684b500ea 0x1202032c2f703f6 0x1dc03281c3018a 0xe5c17b8395032a)) (q (w 0x19600083b90046 0xdac1e38f770b21 0x19425a8309050e 0xe5c17b819502c2) (w 0x19600083b90046 0xa0c0e181df0879 0x12d459580c112ee 0xc541c1883b00ee))))) (q (q (q (q (w 0x194011837d117e 0x41f283e70772 0x1d43d888f280eb 0xdf445f8161032a) (w 0x236403280010046 0xba41dc406580ca 0xdbc03280010046 0x395c000c06f0002)) (q (w 0x19603b89c48047 0x21aa03ac7690001 0x2fa04ac0010ed2 0x2b41af89030476) (w 0x324c2ef85bd0b82 0xf6447d810b11ee 0x136420383151e0a 0x231459a80df176e))) (q (q (w 0x147c2ad87e90402 0x75a04fc6251152 0x240c14880ad047a 0x6e404b83a50cb2) (w 0x231447d88f70fd2 0x1b3432280a78286 0x42c4c9865b0bae 0x2edc26c8407062a)) (q (w 0x8044628b3501be 0x2de312851f0ab6 0x2b448182ed0999 0xf6405b809e815b) (w 0x27e45482011e0a 0x240c4ba86d50e99 0x152c2198e5b16be 0x37c65984950f56)))) (q (q (q (w 0x177c64a84070b82 0x23dc54c8c930bca 0x80478288fb0216 0x22a428f855b0fd2) (w 0x1cb40d340b78c4a 0x43420385d70d9a 0xc5c1a18bb709b2 0x80408588f70e86)) (q (w 0x2dc312851f1152 0x237205bc993104a 0x27e04f80b7069e 0x27c05bc0d30305) (w 0x8c0008161003a 0x324c2de80ac813f 0x23ec47b87e9138e 0x29a056c62519be))) (q (q (w 0x136420380ad0cb6 0xc5459a80df176e 0x3c144c988c507b2 0x22a428f8cdf0ab6) (w 0x2b7446e834f0c4a 0x1d32053c0b71152 0x2b637989931c2a 0x58404f8721014e)) (q (w 0xe4a04fc0230002 0xe3c2ca40a78de2 0xd9205fc36b0032 0x1332063c0190346) (w 0x1d404f40c9854e 0x37e0788114813f 0x60c071c9930421 0xa9c076801881ef))))))) (q (q (q (q (q (q (w 0x1614053818281db 0x264c00e88a90402 0x41400d80f6820b 0x3de04f802302c2) (w 0x22a2018c0e50061 0x41601880ad815a 0x414056802502e9 0x41400d80b6820b)) (q (w 0x40b0809f01ee 0x366c3a6401b8046 0x6e00d8094813f 0x291a04ac1a11041) (w 0x31a07bc4090416 0x1554367814306d6 0x2fa063c3591326 0xcdc4c9814304fa))) (q (q (w 0x31c46283ab09e2 0x31c01140bf84ce 0x3cc43cf8072818f 0xc5c57880f718de) (w 0x23740c182c90286 0x1fa44c9834f014e 0x2314412852b11ee 0x22a400880bf018e)) (q (w 0x40b0801d0642 0x43b480230036 0x29e079882080e7 0x23741cd83990141) (w 0x2e4432d83a90576 0xf7205fc2071532 0x640d180a10736 0x2fc1a482a7015e)))) (q (q (q (w 0x81c4c98f0511f6 0x31e1c789e0817f 0x6c1c783910069 0x1a4063805700e6) (w 0x15201ac01b06f6 0xd447d843918a6 0x2fc46283ab09e2 0x8c00d82670002)) (q (w 0x1cc03a88a9040e 0x8c069818302c2 0x8c00d8075041a 0x209410385848037) (w 0x8c0398161016e 0x1d4056801b00ea 0x2a141ed401b8046 0xd619583f28047))) (q (q (w 0x263c185863d0045 0x15600d80690706 0xea402bc19510d1 0x5841038b911796) (w 0x1ce00d83e1181e 0xb8c35a84b30771 0x91454c826d0cb6 0x1cc43281fd05da)) (q (w 0x58430b83e1181e 0x6c02a836f0036 0xee4543826080ab 0xc4400d4075872e) (w 0x9419f405580aa 0x21943f382071e0a 0x40e3898f10e2 0x2b600d816100aa))))) (q (q (q (q (w 0x6c133898f00e5 0x196c147815e816f 0x8744e482ed116a 0x2dc457836f114a) (w 0x58405682670c1e 0x264c00d80550002 0x2de0e38f40815b 0x291c173898f11b1)) (q (w 0x2dc0fe8763128a 0x6c0008161015a 0x15600d831100aa 0xea4056c1951045) (w 0xf840be8c0f1e1e 0xfc0938020816f 0x1614010c025068e 0x16fc1f08207016e))) (q (q (w 0x311201fc7010c2e 0x79413e86b106d6 0x115c02480dc816f 0xe2c154842d092a) (w 0x1262df868b0d46 0x152c02480af0771 0x22bc31e80b7049a 0x7d410483fb080e)) (q (w 0x16fc54c85dd1612 0x77445288ab0fba 0x113c2ec830b0c2e 0x100465f82468093) (w 0x1e7c31e88af18a6 0x22ac3ee865b016e 0x2be22785d90616 0x2bc0ca8049114d)))) (q (q (q (w 0xfc172881f10ca 0xfe00d816100aa 0x99c02a817d00e5 0x16fc01880208093) (w 0x1240fe87010c2e 0x8600d83e102c2 0xdac10e8075115d 0x9f42278c450bb2)) (q (w 0x840a9865b03ca 0x58400d803f04ce 0xc60ca88f28043 0x6ec722803f8f62) (w 0x6c00081610042 0x3c408184768043 0x1ce0e083b88093 0x31cc057c30b1786))) (q (q (w 0x19ac3798a7504fa 0x196c4e489930086 0x6c0b089930086 0x1cc1f440438042) (w 0x2de18e848880e7 0x6c00080af1e81 0x23ca010c0430042 0x197c165819519aa)) (q (w 0x204441d89c904da 0x9ec0fe87010c2e 0xdbc607858f048a 0x10c01081fd07c2) (w 0x8600d816100aa 0x10e01080b90035 0xe5c54382b11349 0x112c4404055854e)))))) (q (q (q (q (q (w 0x1f9c19f40bf876a 0x43b1803e818f 0xfe02181610036 0x22044a2830b0561) (w 0x10c0dd40f7854e 0xfa201fc03f0002 0xc2c35b83b9017a 0xdf401082a70c5a)) (q (w 0x10c7a0803f0036 0xbc415840438002 0xd2423780bd8c12 0x58431281fd04ce) (w 0x84153801b0172 0x4241dc41058086 0xc4401f410d8c12 0xc4c4a2403f8036))) (q (q (w 0x4082865b021a 0xfc41d816103fa 0x10c010801b0172 0x18941a480bc820b) (w 0xbac22a40bd854e 0x1c141ad8279080a 0x24bc133836f11b2 0x2f44a2862517ce)) (q (w 0x10c0fe803f1076 0x8400d80b902c2 0xbac04c8360817b 0x2364382831d04f2) (w 0x14ac312826706de 0x2f432d810d128a 0xfc41d810512da 0x405c819511e6)))) (q (q (q (w 0x58402180210036 0x9fa010c0010ec6 0x183a01fc18106d6 0xdac75c804380ea) (w 0x79413e8c730772 0x6c0e380210642 0x1ca03ac01b0172 0xee201fc2fd007e)) (q (w 0x65401f848100ee 0x264c2aa8321072a 0x49415f403f85fa 0x6540c081e504fa) (w 0x7ac19082a5072a 0x21dc04f881b0b0a 0x6c010803f10ca 0x1ac201fc0751326))) (q (q (w 0xa9460782ed0086 0x52413383e10642 0x1052021c01b0042 0xe5c1dc82f300ee) (w 0x1d6010801b032a 0x6c05c8043007d 0x1cc1b783888087 0x99c00d8021054a)) (q (w 0x1ca01fc043007e 0xbf4211404382f6 0xa9c15282b08133 0x23644a28bcb013f) (w 0x220410081491e0a 0xdcc1dc40bd8132 0x24bc578820b020b 0x236418a896d1076))))) (q (q (q (q (w 0x4b4008410d917e 0x1cc1bb810d01ee 0x20ec4b6888105fa 0x268c799410d917e) (w 0x2bc42048115862e 0x189410089ef0472 0xf8405e883b021a 0x25b445f892f1022)) (q (w 0x6c0008161007e 0x84071403f8042 0xe0c01588d8817b 0x1d2015c07f131e) (w 0xac03f89150d12 0xfc05e88bf01d2 0x11ea015c01b0042 0x1d61a48097074a))) (q (q (w 0xc5449783b70209 0x20ec039837711b2 0x1a2204bc8bf05fa 0x25c4408011122a) (w 0x2f4440802b02c2 0x4600d8021007e 0x1a440c58ae70289 0x65417182f311e6)) (q (w 0xe24085892f00e6 0x99c1ac8b3501c2 0x22fc41d80db0c4a 0x25e1b788d880e7) (w 0x6c015801100e6 0x58401f80bd0042 0xae010801c8023 0xac44080af0035)))) (q (q (q (w 0xc4441d403f8022 0x1ce00d80110056 0x3746f481e10931 0x1004189805303e2) (w 0x27a05ecd9f15ce 0x2f44a28b2b04ee 0x14ac312892f1022 0x19ca05ec31d0e0a)) (q (w 0x389c447807b05a6 0x1124202805080f7 0x7ac79f8137011a 0x14c03d832d06aa) (w 0x20441f0809f128a 0x2b9c295862504ce 0x1cf4152870519aa 0x2f4507806b004e))) (q (q (w 0x14e46c819511e6 0x91429e8051016d 0x2f4035802700a6 0x14ac3128267125e) (w 0x65447988d90e0a 0xfc039809706b2 0x40b080110056 0x43b180210036)) (q (w 0x4638280948003 0x200dc37d1e81 0x1d8414b40218ebe 0x2fc4f5402b8002) (w 0x263c3f3802100de 0x58a015c1610056 0x1bc103831515e2 0xfc36e8c0e807f)))))))) (q (q (q (q (q (q (q (w 0x1bc0cb890b1102 0x43b081610042 0x99c026402b8056 0x43ac802b0042) (w 0xac13880008057 0xfe3ac80008057 0x11a40b6402b8056 0x8401580010ec2)) (q (w 0xfc0b0802102ce 0xf0c17087a68057 0xac00081a30a8e 0x43b0816c807f) (w 0x14603788be809b 0x394a029c52715fd 0x1bcc2b18483060a 0x11a44404073928a))) (q (q (w 0x32c000875900de 0x4d4470407b8002 0x6f429a84af0c7a 0x1bc7dd805312ee) (w 0x22040fd819701ca 0x584028806f054a 0x1d64042802b00f6 0x43b0816d0002)) (q (w 0x67a029c0010eb2 0xdfc07c802902de 0x45203dc8bf031e 0x394578823918c6) (w 0x189401585271b3e 0x1ca046c1610402 0x1eac02784350f42 0xc7c1928f930502)))) (q (q (q (w 0x2df4607825d0066 0x24bc479808d00a2 0x367c042802b0ec2 0x149c04e80010dfe) (w 0x5840298625032e 0xe7479d80288067 0x11543648687053e 0x1444638c0f0146)) (q (w 0x23415283bb031e 0x367c037892f0066 0x1bfc3b081970a4e 0x58402986250002) (w 0x36da019c0850056 0x9bc25789450a46 0x93c062803f03fe 0x182c0a488bf0402))) (q (q (w 0x1894133802b054a 0xfe019816100a6 0x251462988e7049d 0x63c4638201138a) (w 0x1bc01f82a500f6 0xac02981610066 0xae0008759010a 0xce113810306a9)) (q (w 0x43ac802b0099 0xac04e828c8057 0x2ca000c0210002 0x9c6984021890e) (w 0x1d8c11840278002 0x2c3ac83b9061e 0xde42c3402b8002 0xc3c1ff8d7b0872))))) (q (q (q (q (w 0x11ec21d80190126 0xd2415383b90492 0x4047800b0582 0xa9414c86b0807f) (w 0x136000800b092e 0x3952027c75b0001 0xa9c21d40538ece 0xa9c557820e80e7)) (q (w 0xd24047800b0582 0x14c04e407b8002 0x1d7c04e402b8056 0x22fc013803f00a7) (w 0x10e42648b3c804f 0x92421d8bd70dda 0x1bd400582a70582 0x2360008349011e))) (q (q (w 0x3cc485409388e2 0x9e0158027012b 0xae1a283411889 0xbdc095825706ad) (w 0x1fc0da815d18fe 0x18bc299838301d2 0x10e403940978002 0xd24047809700e7)) (q (w 0xfc00080ef0c56 0x28e0c2803e813f 0x207c1d18759013d 0xcb41a9409f804e) (w 0x37cc12982d91052 0x18ac55e822306fa 0x2ce000808f0dea 0x88c1258ea30f6d)))) (q (q (q (w 0x23c37a862b157a 0x2ca05bc0010202 0xfc00082230d32 0x2cc05b803e8167) (w 0x2ce04f80270eb2 0xca411d8b1f1045 0x2c153808d08f6 0x163441080110692)) (q (w 0xd4a008c001011e 0x88c12585f3006a 0x1bd43158abd0702 0x2de0008101011e) (w 0x3aa05ec75d1ca9 0x2242308633186a 0x23c00585870432 0x42b08459016e))) (q (q (w 0x2cc00880bd0113 0xfd205bc09f004e 0xcb41958439071a 0x234083843b0dd6) (w 0xd24047800b054e 0x4405b80bd8002 0x46013809f0166 0x20ec044875f0179)) (q (w 0x460138011117e 0x18345b08377056d 0x1d641b740278002 0x1bd426381ec8113) (w 0x224008409f8002 0xc62059c155117e 0x105c409853f154e 0x2de000800b0dea)))))) (q (q (q (q (q (w 0x205ec6f50001 0x1bbc00040bf8c76 0x36e37b80008197 0x206ec2230001) (w 0x18e400040e18cea 0x3a624b800081c7 0x2075c4290001 0x172c00041018b92)) (q (w 0x42e2fb8000820f 0x2086c5f50001 0x17b400041158bde 0x46e2108000822f) (w 0x2092c41d0001 0x107c00041278d02 0x4b633b80008257 0x2097c41b0001))) (q (q (w 0x86400041358c6e 0x4e61168000826f 0x209ec2250001 0x17cc000413f8426) (w 0x54e3378000828b 0x20aecabd0001 0x24840004161962e 0x59616f800082c7)) (q (w 0x20b3cd310001 0x37bc00041699716 0x5d64a1800082db 0x20bdca370001) (w 0x348c00041819c52 0x61e2768000830b 0x20c4c8ff0001 0x2904000418b9d02)))) (q (q (q (w 0x68652e8000833f 0x20d1cea90001 0x312c00041a78dce 0x6d654080008353) (w 0x20dccedf0001 0x320c00041c18e16 0x7266a28000838f 0x20e5c59d0001)) (q (w 0x32a400041cd8e32 0x75e161800083a7 0x20eec2370001 0x1fac00041df9e16) (w 0x7962f8800083c3 0x20a5c14b0001 0x1a64000400b8016 0x23e047800083db))) (q (q (w 0x20f8cfa10001 0x63400041f5932a 0x7de16d8000831b 0x20fdc2350001) (w 0x92c00041db83b6 0x7fe17c800083fb 0x2022c0450001 0x7a400042018b0e)) (q (w 0x80e181800083d3 0x2103c7830001 0x474000407d80fa 0x4ee09d8000823b) (w 0x2104c8130001 0x1aec000420b8556 0x84610b8000841b 0x2109c3070001))))) (q (q (q (q (w 0x176c00042178f3a 0x86e21280008433 0x210ec2290001 0x1acc000421f85de) (w 0x21e04380008443 0x2111c40d0001 0x53c00042258456 0x89e3fc8000829f)) (q (w 0x2077c0ef0001 0x3ec00040b5816a 0x1e603c800081f7 0x2066c0cd0001) (w 0x1f2400042299efe 0x8b63f980008457 0x2099c1330001 0xae4000417382e6))) (q (q (w 0x8ce16080008463 0x211ac23f0001 0x44c00041ab8356 0x8de70b80008227) (w 0x211cc44d0001 0x35b400041d983b2 0x4414280b28003 0xbec1ae8162847b)) (q (w 0x1d6404641638316 0xc9c11e8093064e 0x31a008c0110166 0x3140f0408d876a) (w 0x2ce05e80cc8127 0xd041d2829500e9 0xfd40ee81170316 0xd2404780bd153a)))) (q (q (q (w 0x31e11282110446 0x28a0eec3790031 0x1bb20f0c76300a6 0x181c199824901a2) (w 0x1a341f9807b0872 0x37cc0a28253024a 0x23c05e862d02ba 0x206a068c1ed0692)) (q (w 0x34400980f31e4a 0x2cc1da81e1070e 0x1d8c02980110676 0x29c05188c48167) (w 0x1d8c02980b3014f 0x31c12480f48167 0x23c0058233054e 0x31e059876300a6))) (q (q (w 0x1ec10781c30871 0x8c40478233054e 0x2cc71f80a680f7 0x4402980c70ec6) (w 0x18a465e40a78e86 0x3cc02a890a8167 0x10e202ac43f1076 0x6421d818106f2)) (q (w 0x2c109824902be 0x661a4808f054e 0x29c02980bd00aa 0x20ec079890b0146) (w 0x8e202ac053014e 0x62a02ac0550342 0x2a410040a381ae 0x2c119809f03b6))))))) (q (q (q (q (q (q (w 0x4a04fcadd11e6 0x13410680398072 0x44079875f017a 0x45c0518438814f) (w 0x183405e808f0412 0x1834047809e8147 0x242c01388810676 0x29c3ac80bd01e6)) (q (w 0x9e794801100aa 0xbec13a80f31151 0x9e2098026813f 0xfb448780610165) (w 0x1d8c00c406187d6 0x3a405e82090033 0x58a026c04d004e 0x2d41118075068a))) (q (q (w 0x15404782590c5a 0x395401c4075804e 0x44079804d00ea 0x154013836e8073) (w 0x4c15381e8809b 0x3cc01c804d0d8a 0xe6008802700aa 0x15401c85131075)) (q (w 0x82411c4027804e 0x54c04f4039804e 0x23c05c8039024e 0xe602a802702fa) (w 0x31c40ec81ab0345 0x4c01283210ace 0x2d430680bd09a6 0xe407980b9023a)))) (q (q (q (w 0x4e02a802702fa 0x9600980ef0265 0x111c117825f02e5 0x67c58381e70402) (w 0x366409884c50a0a 0x943068013017a 0x9e005808f0466 0x10ec07780970871)) (q (w 0x23c153800b007e 0x395c02983490026 0xbe017822e8073 0x14c01c800b00f5) (w 0x6ac05183f48073 0x1f4421d8249042e 0x2c11980e9019a 0xd2405e808f054e))) (q (q (w 0x9a01fc03900a6 0x2da013c0130a66 0x9c21c81ed005e 0x8cc3e8843b0492) (w 0x4c04782a70016 0x4419d80250692 0x34c0298039007e 0x5947a582c68023)) (q (w 0x961fd810a8027 0x50a013c00b02d1 0x7740c0402f8276 0xc2c24286b10492) (w 0x18b41a48763054e 0xfe13380f68073 0x1d8c01f843f00e5 0xe43168349011e))))) (q (q (q (q (w 0xa9435840398ebe 0xfe153800b01d2 0x136153815b0561 0x220401f8add0061) (w 0xe43af81bb0ec6 0x5b41f940398172 0x5840b3817b065a 0x6201fc37d01b6)) (q (w 0x4e4447401981b6 0x288c07c817b069a 0x1d7c026801880a7 0x3b200cce570072) (w 0x4741a4808f0192 0x663af80190472 0xe6008876304d1 0x23c153800b08f5))) (q (q (w 0x8ec5cf40558692 0x640f7405580aa 0x7ba039c019018a 0x1cc0204075818a) (w 0x1ef2026c04d00e7 0x6c4008815500aa 0x13600c8073009a 0x231c25a80c50821)) (q (w 0xea45e340558032 0x65c46c88f303ca 0x64676875912da 0x186c02a804d0022) (w 0x6b202ac0410032 0x1ce1a4808f054e 0x23c153807d0491 0x154039c0730da2)))) (q (q (q (w 0x13600c862d009a 0x12bc15280e90d71 0x1ee304801900ab 0xf8400883850389) (w 0x12bc022824e80fb 0x6403d8ced00fa 0x171a022c041009a 0x2c047843b0246)) (q (w 0x1f600880aa80f7 0x25e20180e71461 0x2c15281190d61 0x27e00c87590312) (w 0x18bc11d87ed049d 0x28e005897706be 0x13c421c811900f5 0x27c43d488f30146))) (q (q (w 0x1d6446c8881062a 0x53400c8ced013e 0x1060208045009a 0xf8a022c00b00e5) (w 0x1e02282a7000e 0x4a020c0190082 0x2c152804581d2 0x4240e4404d8022)) (q (w 0xa41e380c50102 0x1ce0428011011e 0x28203dc0db0125 0x5ac048818104aa) (w 0x223c039816f02e2 0x1ec09b81391e76 0x2e02780db0016 0x13e1bf80db00a5)))))) (q (q (q (q (q (w 0x643ac800b08e1 0x3c4110400b8082 0x5fc0a54041865a 0xf42029c287078e) (w 0x4e41a6407381be 0x64005800680f7 0x42a005c01900de 0x36aa00cc12f044a)) (q (w 0x7ac026408f82ea 0x2b1c0fd808e809b 0x23e12c862d06ee 0x23cc30480ff00a9) (w 0x33b43ac819701ca 0x1d7c00583bb00fa 0x23e306808e80fb 0x220456e804d15e1))) (q (q (w 0x65c4798317011e 0xeec676875912da 0x1d7c008800b00fa 0xdbc026c7611b5e) (w 0x1340038e570016 0x1344c7800a809b 0x443b08146809b 0x2aac5bd407d809a)) (q (w 0x13472b8006811f 0xeec1e0404d80fa 0x40c0248475188e 0xdc41a8817b01e2) (w 0x12619380db0c1a 0x124008875904d1 0x36c139804d0016 0xe2008c00b009a)))) (q (q (q (w 0x1c005801106de 0x36c00582730022 0x7d2003c027009a 0x1d8c74e81010302) (w 0x231a005ce910322 0x17ac38f826500ce 0x1c05f82fd0446 0xe243af80428023)) (q (w 0x461dd818f0022 0x39452182050c91 0x22fc46c8007062a 0x9e3b1892f1076) (w 0x1f7440f804b10c9 0xe600388a51156 0xeec00880270015 0x147c57e81ca8023))) (q (q (w 0x1d8c41d88bf01ca 0x23cc0cc8042804f 0xe243b188d91102 0x1c008800b004e) (w 0x23cc3d48c98804f 0x9c3b1883b117e 0xdba005c0110016 0xfca005c00b0ebe)) (q (w 0x4d40da810b0032 0xfe2008c21d01d2 0x36c37481070066 0x10400840278082) (w 0x58437481448067 0xfe05f80dd007e 0x12605f811302c1 0xdc4642817b1e75))))) (q (q (q (q (w 0x124440804b11b2 0x2044497883b0066 0xce00380db0ec6 0x2a024c345029d) (w 0xc2c011400b8066 0x1c09a838300d2 0xa940328ac68047 0x1ac2019c00b00fe)) (q (w 0x1a2c07482a5026a 0x21c0198763084e 0x2a019c0070016 0x69447940238046) (w 0x8c4408b930752 0xcc3b188bf11b2 0x13a011c00b131e 0x2e00580230ec6))) (q (q (w 0x8e005807510c9 0x390403a809d10ed 0x13609a80548067 0x8e00580330045) (w 0x13413380890071 0x232019c00b0046 0xeec284403983f2 0x7e41da833f062e)) (q (w 0x8c02680330072 0x13744b640238016 0x220441d8231009a 0x2c01188bf00ea) (w 0xa1c10a8c728047 0x4d43ac83c7018a 0xfa019c469095e 0xa2c0dc403f81b6)))) (q (q (q (w 0x13606d83711922 0x13401f80331101 0x1a2c06286ae8067 0x12bc09a8c0f04f6) (w 0x9ac019800707c2 0x1a72011c00b0046 0x150425781350136 0x2c0118759050e)) (q (w 0x29141858a688067 0xe0c034805f0c22 0x8c2a08085017e 0xcc4213403f8016) (w 0x4d406286af0d16 0x1c0058023095e 0x2e0f88033007e 0x47406580e10e99))) (q (q (w 0x181403682888047 0xb1c08d82bf00ee 0x2c07481cb0446 0x112019c0070616) (w 0x2c17e822301c6 0xe2407180338066 0xdbc3af803f8086 0x8ac45940458ebe)) (q (w 0x23cc1d48b9103d6 0x1364b680bd032a 0x13444081f90b59 0x1d7c3b1883b11b2) (w 0x6ec0058045134a 0x1ea4018404d800e 0x1343b1883b1802 0x1143af81bb0fce))))))))) (q (q (q (q (q (q (q (w 0x23cc56e88808063 0x1d7c1b78030808b 0x102c1b580628063 0x2c1c180e30616) (w 0x278c7a0404d800e 0xf8460787e7009a 0xc43af81bb000e 0x1a018c031131e)) (q (w 0x8c018404d9796 0x26456380328063 0xce0eb84b501c6 0x38da02ac0310525) (w 0xce018806f0066 0x8143d4864911e5 0x1f9c6078af11802 0x1c037892f07c2))) (q (q (w 0x1d6441d896d0006 0x38dc042806f013a 0xcc018806f00aa 0x1bc30d8e368007) (w 0x209a001c0310006 0x704038403380c2 0x2b1c25a80770182 0xa94042800f078a)) (q (w 0x1e02007c00b04ce 0x22fc56e88f31b7a 0xc4007826700de 0x1560018759001f) (w 0x86c0a48bcb11b1 0xeec46c405f800e 0x1bc1338045009a 0x1543ac805100be)))) (q (q (q (w 0x3112001c0310006 0x22d2022c1c3050e 0x11445b8d73013a 0xdbc452800b115e) (w 0x38c1858227000e 0xc40018865103e 0xdbc001803e808b 0x7c116403f8006)) (q (w 0x7e00583b9096a 0x21e202ac0310006 0x2f1c43b81511656 0xc01b8867062a) (w 0x15440d800b0062 0x1c022803f076a 0x267a01fc00306de 0x66c171802b0956))) (q (q (w 0x382c1768ce3116e 0x22bc40f88a5048a 0xe4021402b800e 0xfc13383890056) (w 0xdbc00580310006 0x7c440402b8006 0xac0378003001e 0x22c1af400f8062)) (q (w 0x1c0421785170d86 0x16a015c0070c3a 0x91401588b70a6e 0x2c457801f10ca) (w 0x21da01cc007114a 0x303c1c2809d009a 0xc01c801f07c2 0x25da01cc031001e))))) (q (q (q (q (w 0x294280403f80de 0xfc15a833d0a6e 0x91413d868b0056 0x1bc46c4043800e) (w 0x6f400f81cf0086 0xe4003800b006e 0x263c018800f0006 0x23c6a94003801e)) (q (w 0x28e41458cf2801f 0x36c005837d02ce 0x7e00588710006 0xa8c46380470e2d) (w 0x87415282bf0536 0xc6003800301d2 0x614479823b1849 0xc10388810452))) (q (q (w 0x2c10389448073 0xc40f140438006 0x1d6401c875f0436 0x24bc0254031800e) (w 0x65c00182071022 0xc43af80070eb2 0x2362018c7590072 0xc40874039840e)) (q (w 0xc103804e8063 0xa018c7590062 0xe541564045815e 0x5440e18f4b03a6) (w 0xc06d800b006e 0xa9415f82c7000e 0xb34082404781d2 0x5440358007063a)))) (q (q (q (w 0x1c001800b006e 0x206c02b8f9310f2 0x1d8c00f804510da 0x2c44471401f8062) (w 0x136003800b032a 0x1f94475804b008d 0x1c2d681eb032a 0xac5888031015a)) (q (w 0x9140198763009a 0x1c018800b003e 0x1394024401f821e 0x5147518181025a) (w 0x4132833d022a 0x102c6c1836d12ee 0x38c0c2830b0476 0x20ec440801b01ba))) (q (q (w 0x36c0058043040e 0x1c00f80310006 0xb1c01086b48003 0x2c10e8189054a) (w 0x81c408804b0006 0xcec10f827b0d16 0x81c41d80070006 0x600f80010006)) (q (w 0x7c0008045039d 0x874023400b8062 0xfc40881d50096 0x10c10f8e0b040e) (w 0x1c13380030676 0xc400f8001032e 0xc00f80390016 0xc418880028003)))))) (q (q (q (q (q (w 0x3cec03d40018002 0x5ec06d828b111e 0xc0008371040e 0x9ac000400b8ec6) (w 0x254000c00b0006 0x1d8400082a08007 0x6e01380ea8017 0x62a00fc07306a9)) (q (w 0x88c0e581cd0322 0x4a010c0bd01c6 0x88c18080210fea 0x51a009c0e901c6) (w 0x14c03940218002 0x87400d81c7026a 0x6cc009809d0042 0x410d890b0ec6))) (q (q (w 0x40698e548027 0x3952018c09d0057 0x51a017c001005e 0x1172019c00100de) (w 0x7a01cc001046a 0x36c08a81b50dd2 0xe405d800101ba 0xcc06d81ff01ba)) (q (w 0x7e017803101c6 0x4d4357836b0791 0x2c0628001095e 0xdac1a082d48067) (w 0xe400083c88073 0x231401981bf07a6 0x23dc00f886b0096 0x60c41280130fd2)))) (q (q (q (w 0x4005802f0062 0xc41d400b800e 0x4e3b2800a8007 0xe00980d30005) (w 0xc3b48009036d 0x260a080038016 0x111449a820514ed 0x40aa400b8012)) (q (w 0x3ec01a81448027 0x3740718381046e 0x1c00181fd0406 0xae3b4802a803f) (w 0x272017c76500a1 0x40c1402b8056 0x472b40318056 0xb415e82888067))) (q (q (w 0xc003822300ba 0xd60bc81d6805b 0xc040e58033005a 0xb601580e901c6) (w 0x1c45483d710d5 0x1d9444740398002 0x3a409a80188087 0x1163b281ce8033)) (q (w 0x11e0038bcb005d 0x12601980450071 0xe402480471a71 0x86c016c02d0066) (w 0x82c15783f28073 0x38c18081cb06f6 0xac01040478006 0x942024c0430043))))) (q (q (q (q (w 0x482025c0030a6e 0x2dec7ba804d8326 0x12ec217825b0b5e 0x24bc0de89770a46) (w 0x16402287651022 0xdc3b0804b005e 0x1c0402480170032 0xe4023803306b2)) (q (w 0x1c01880090042 0x3a414e82188033 0x25c02640458006 0x16bc5bd8f75008f) (w 0x25dc29184bb085e 0x1d94408892f037a 0x16402280370096 0x640e8876101aa))) (q (q (w 0xd6438080330042 0x1c01880090072 0x4bc2a440198436 0x2914001805d0a82) (w 0xce001854100d2 0x42a01cc1c3049d 0x3c1fd854b03be 0xe44bb842f0016)) (q (w 0x3dd43dd876b0efa 0x4f45c881f3007a 0x18742918315002e 0x6f449788d9111e) (w 0x1c04019803b0eca 0x38c13387610d8a 0x5e00080070062 0x26c55480c50431)))) (q (q (q (w 0x60401240338006 0x165c3be854b0016 0x47c2d387bb0ed6 0xf47ba84bb085e) (w 0x2e4401c820512ee 0x6f418a861d0a46 0xec3b2892f11b2 0x5c0e8813f0066)) (q (w 0x1d84362826701c6 0x5e0008031000e 0x1d9446c8b931101 0x843b48017004b) (w 0x400c81550d8a 0x56402e8042802f 0xe445bd86a70222 0xcc2888157085e))) (q (q (w 0x1c04006837b0416 0xc400187690ec2 0x1d940bb400d800e 0x5c010800d0026) (w 0x3952006c0230032 0x2d1c47940198002 0x1d8401cc34f0eca 0x36401080170026)) (q (w 0x72a006c023001a 0x3b0200bc02b006a 0xd60018537067a 0xfec2a581810215) (w 0x1df43dc800b001e 0x7cc102876b0eda 0x148c217833f03d6 0x6f44bb83150c3a))))))) (q (q (q (q (q (w 0xec01a892f11b2 0x38c01980370eca 0x1d84061870104ce 0x55401280070062) (w 0x1da4006802d0dfa 0x2dea005c0010042 0x10bc2d7825b008e 0x6f44bb85230976)) (q (w 0x1d94408892f1102 0xdc017804b00b2 0x1c043b08045002e 0x1da400680c3000a) (w 0x2400583590042 0x562002c0070062 0xe44041838f0ede 0xc01c837b01b2))) (q (q (w 0xc5c1a788f28013 0x243b2888113e2 0x1437e80130ec2 0x843b4800b0252) (w 0x160118003001a 0x21aa004c0011215 0x446e400b8002 0x3e01b8006801b)) (q (w 0x2132009c0011205 0x40d440178002 0x865bb80068003 0x960018263000d) (w 0xa016c18d0005 0xac2c0402f83ee 0xd658880068067 0x1a015c02b1e95)))) (q (q (q (w 0x20c001400784f6 0xe60d78002806f 0xc201dc0f90005 0x9cc00140319616) (w 0xfc3b280128007 0x54285850d0062 0x11e40ce80cf0066 0x1ab41568029003a)) (q (w 0xb1c09582cf0072 0xfec1f982c5034e 0x6c086800f0056 0x1e40c380e90022) (w 0x1bac36f80270082 0x87401d80db06aa 0xec00f400f800a 0x4600280db04ce))) (q (q (w 0x20425a80b10d69 0xa406283c70d16 0x4607816f000e 0x36c194802f0006) (w 0xdc002803b001e 0x401a800c8003 0x943ac83368003 0xb407e8137002e)) (q (w 0x640048001181e 0xec00880db0016 0x1e3b28001800a 0x1c440802111b1) (w 0x36c194835503d6 0x1401d8011001e 0xd446c40018002 0x4003888111e6))))) (w 0x1406d80030022 0x46 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h64 h94 h95 h110 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3923,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z879,Z1726,(R Z2619 u179 179)⟩,⟨⟨(R Z296 u69 69),Z3997,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1013,(R u101 Z1932 101),Z2796⟩,⟨⟨Z482,Z4070,Z482,Z482⟩,(R u120 Z1221 120),Z2217,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u110 Z687 110),Z4152,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1434,(R u110 Z2376 110),Z3382⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3943,(R u1 Z45 1),(R u1 Z45 1)⟩,Z904,Z1758,Z2657⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4015,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1056,(R u101 (R u71 Z2000 71) 101),(R u120 Z2886 120)⟩,⟨⟨Z514,Z4088,Z514,Z514⟩,(R u57 Z1251 57),Z2236,(R u57 Z3110 57)⟩,⟨(R u71 Z749 71),(R Z1498 u94 94),Z2418,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3961 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z922,Z1822,Z2700⟩,⟨⟨Z386,Z4033,Z386,Z386⟩,Z1125,(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨Z546,Z4108,Z546,Z546⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2267,Z3155⟩,⟨Z798,(R u95 Z1583 95),(R u57 Z2493 57),Z3816⟩⟩,⟨⟨⟨Z183,(R Z3979 u14 14),Z183,Z183⟩,Z964,(R u37 Z1875 37),Z2770⟩,⟨⟨Z454,Z4052,Z454,Z454⟩,(R u95 (R u71 Z1175 71) 95),(R u110 Z2148 110),(R u121 Z2939 121)⟩,⟨⟨Z597,Z4130,Z597,Z597⟩,(R (R (R Z1364 u28 28) u31 31) u155 155),(R u110 Z2356 110),(R u64 (R u60 Z3271 60) 64)⟩,⟨(R u65 Z849 65),Z1606,(R (R Z2565 u58 58) u178 178),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3927,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,Z1732,Z2641⟩,⟨⟨(R u7 Z315 7),Z4001,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1019,(R u110 (R u101 Z1936 101) 110),Z2804⟩,⟨⟨Z486,Z4074,Z486,Z486⟩,Z1225,Z2221,(R u57 Z3013 57)⟩,⟨⟨(R Z699 u94 94),Z4160,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1444 u124 124),(R u110 Z2381 110),Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3947,(R u65 Z66 65),(R u65 Z66 65)⟩,Z908,Z1762,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z342 7),Z4019,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1072 u69 69),(R u120 Z2049 120),(R u120 Z2898 120)⟩,⟨⟨Z522,Z4092,Z522,Z522⟩,(R u121 Z1268 121),(R u60 Z2240 60),(R u57 Z3118 57)⟩,⟨Z775,Z1505,Z2432,Z3641⟩⟩,⟨⟨⟨Z141,(R Z3965 u14 14),Z141,Z141⟩,Z935,(R Z1844 u164 164),(R Z2722 u181 181)⟩,⟨⟨(R u65 Z415 65),Z4038,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1135 7),(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4114,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1316,(R Z2275 u124 124),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z802,(R u95 Z1588 95),(R u121 Z2519 121),Z3825⟩⟩,⟨⟨⟨Z187,Z3983,Z187,Z187⟩,Z973,(R u101 Z1889 101),(R u120 Z2780 120)⟩,⟨⟨(R Z462 u14 14),Z4056,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1193,Z2158,(R u121 Z2943 121)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4134,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u95 Z1378 95),(R u110 Z2362 110),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z859,(R (R Z1658 u94 94) u128 128),Z2583,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3935,(R u65 Z32 65),(R u65 Z32 65)⟩,Z892,Z1749,Z2645⟩,⟨⟨(R u71 Z320 71),Z4005,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,(R u110 (R u101 Z1940 101) 110),(R Z2830 u56 56)⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,Z1229,(R u60 Z2226 60),(R u121 Z3037 121)⟩,⟨(R u7 Z720 7),Z1456,Z2392,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3951,(R u65 Z70 65),(R u65 Z70 65)⟩,Z912,Z1787,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z363 71),Z4023,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1087,Z2055,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z529,Z4100,Z529,Z529⟩,(R u121 Z1276 121),Z2251,(R u121 Z3136 121)⟩,⟨Z787,Z1513,(R u110 Z2463 110),Z3663⟩⟩,⟨⟨⟨Z160,(R Z3969 u14 14),Z160,Z160⟩,Z945,Z1864,(R u101 Z2736 101)⟩,⟨⟨(R u65 Z427 65),Z4042,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1161 71),Z2112,(R u121 Z2931 121)⟩,⟨⟨Z573,Z4118,Z573,Z573⟩,(R Z1337 u94 94),(R u110 (R u101 Z2307 101) 110),(R (R Z3237 u31 31) u191 191)⟩,⟨Z811,(R u95 Z1592 95),(R u121 Z2532 121),Z3896⟩⟩,⟨⟨⟨Z191,Z3987,Z191,Z191⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1895 101),Z2786⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,Z1209,Z2170,(R u121 Z2978 121)⟩,⟨⟨Z632,Z4140,Z632,Z632⟩,Z1421,(R u110 Z2368 110),Z3321⟩,⟨Z868,(R u37 (R u1 Z1678 1) 37),Z2590,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3939 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,Z899,Z1753,Z2650⟩,⟨⟨(R u71 Z328 71),Z4009,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),(R u120 Z2839 120)⟩,⟨⟨Z500,Z4084,Z500,Z500⟩,(R u57 Z1244 57),Z2232,(R u121 Z3041 121)⟩,⟨(R u71 Z742 71),(R (R Z1473 u31 31) u157 157),Z2409,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3955,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z916,Z1813,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z367 71),Z4027,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1106,Z2064,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z540,Z4104,Z540,Z540⟩,Z1282,Z2258,(R u121 Z3143 121)⟩,⟨Z794,(R Z1524 u14 14),(R u110 Z2476 110),Z3752⟩⟩,⟨⟨⟨Z178,(R Z3973 u14 14),Z178,Z178⟩,Z952,Z1868,Z2748⟩,⟨⟨Z440,Z4048,Z440,Z440⟩,(R u95 (R u71 Z1169 71) 95),(R (R (R Z2138 u46 46) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨Z593,Z4122,Z593,Z593⟩,Z1341,(R u101 Z2316 101),(R u64 (R u60 Z3265 60) 64)⟩,⟨(R u65 Z840 65),(R u95 Z1598 95),Z2551,Z3901⟩⟩,⟨⟨⟨Z289,Z3991,Z289,Z289⟩,Z1001,(R u101 Z1901 101),(R u120 Z2792 120)⟩,⟨⟨Z478,Z4066,Z478,Z478⟩,(R u120 Z1215 120),(R Z2195 u171 171),(R u121 Z2982 121)⟩,⟨⟨(R Z649 u69 69),Z4146,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1426,(R u110 Z2372 110),Z3327⟩,⟨Z875,(R u101 (R u65 Z1704 65) 101),Z2594,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3924,(R u65 Z19 65),(R u65 Z19 65)⟩,Z880,Z1727,Z2629⟩,⟨⟨(R Z298 u69 69),Z3998,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1016,(R u110 (R u101 Z1933 101) 110),Z2797⟩,⟨⟨Z483,Z4071,Z483,Z483⟩,Z1222,Z2218,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z689,Z4153,Z689,Z689⟩,Z1437,(R u110 Z2377 110),Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3944,(R u65 Z63 65),(R u65 Z63 65)⟩,Z905,Z1759,(R u60 Z2661 60)⟩,⟨⟨Z334,Z4016,Z334,Z334⟩,Z1058,Z2011,(R u120 Z2888 120)⟩,⟨⟨Z515,Z4089,Z515,Z515⟩,(R u57 Z1253 57),(R u60 Z2237 60),(R u57 Z3111 57)⟩,⟨(R u95 (R u71 Z751 71) 95),Z1501,Z2420,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3962 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z924,(R Z1839 u164 164),(R u37 Z2703 37)⟩,⟨⟨Z387,Z4034,Z387,Z387⟩,(R Z1126 u94 94),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨Z547,Z4109,Z547,Z547⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2270 u124 124),Z3158⟩,⟨Z799,(R u95 Z1584 95),(R u57 Z2497 57),Z3821⟩⟩,⟨⟨⟨Z184,Z3980,Z184,Z184⟩,Z966,(R u37 Z1879 37),Z2771⟩,⟨⟨Z455,Z4053,Z455,Z455⟩,Z1182,(R u110 Z2150 110),(R u121 Z2940 121)⟩,⟨⟨Z598,Z4131,Z598,Z598⟩,(R (R Z1365 u28 28) u155 155),(R u110 Z2358 110),(R u64 (R u60 Z3276 60) 64)⟩,⟨(R u65 Z851 65),(R (R (R Z1627 u28 28) u31 31) u160 160),(R (R Z2566 u58 58) u178 178),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,Z884,Z1734,Z2642⟩,⟨⟨(R u7 Z316 7),Z4002,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1020,(R u101 Z1937 101),Z2806⟩,⟨⟨Z487,Z4077,Z487,Z487⟩,(R u120 Z1226 120),Z2222,(R u57 Z3014 57)⟩,⟨⟨Z705,Z4161,Z705,Z705⟩,(R Z1445 u124 124),Z2382,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3948,(R u65 Z67 65),(R u65 Z67 65)⟩,Z909,Z1763,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z344 7),Z4020,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1073 u69 69),(R u120 Z2051 120),(R u120 Z2901 120)⟩,⟨⟨Z523,Z4093,Z523,Z523⟩,(R u121 Z1270 121),(R u60 Z2242 60),(R u57 Z3123 57)⟩,⟨Z776,Z1507,Z2434,Z3644⟩⟩,⟨⟨⟨Z155,(R Z3966 u14 14),Z155,Z155⟩,Z940,Z1845,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z418 65),Z4039,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1139 7),(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4115,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1328,Z2276,(R u110 Z3201 110)⟩,⟨Z803,(R u95 Z1589 95),(R u121 Z2523 121),Z3854⟩⟩,⟨⟨⟨Z188,Z3984,Z188,Z188⟩,Z976,(R u101 Z1890 101),(R u120 Z2781 120)⟩,⟨⟨Z467,Z4057,Z467,Z467⟩,Z1194,(R u110 Z2161 110),(R u121 Z2944 121)⟩,⟨⟨Z626,Z4135,Z626,Z626⟩,Z1381,(R u110 Z2365 110),Z3317⟩,⟨Z864,(R u37 (R u1 Z1666 1) 37),Z2586,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3936,(R u65 Z33 65),(R u65 Z33 65)⟩,Z894,Z1750,Z2646⟩,⟨⟨(R u71 Z321 71),Z4006,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,(R u37 (R u7 Z1962 7) 37),(R u120 Z2833 120)⟩,⟨⟨Z496,Z4081,Z496,Z496⟩,Z1235,Z2227,(R u121 Z3038 121)⟩,⟨(R u7 Z723 7),(R (R Z1468 u31 31) u157 157),Z2394,Z3445⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3952,(R u65 Z71 65),(R u65 Z71 65)⟩,Z913,Z1788,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z364 71),Z4024,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1091,(R u120 Z2056 120),(R u120 Z2908 120)⟩,⟨⟨Z531,Z4101,Z531,Z531⟩,(R u121 Z1277 121),Z2253,(R u121 Z3137 121)⟩,⟨Z788,Z1515,Z2468,Z3665⟩⟩,⟨⟨⟨Z161,(R Z3970 u14 14),Z161,Z161⟩,Z947,Z1865,(R u101 Z2742 101)⟩,⟨⟨(R u65 Z430 65),Z4043,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u95 (R u71 Z1163 71) 95),Z2117,(R u121 Z2932 121)⟩,⟨⟨Z576,Z4119,Z576,Z576⟩,Z1338,(R u110 (R u101 Z2310 101) 110),(R u95 Z3253 95)⟩,⟨(R u1 Z814 1),(R u95 Z1594 95),Z2537,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z284,Z3988,Z284,Z284⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1896 101),Z2788⟩,⟨⟨Z473,Z4063,Z473,Z473⟩,Z1210,(R Z2191 u171 171),(R u121 Z2979 121)⟩,⟨⟨Z635,Z4141,Z635,Z635⟩,Z1422,(R u110 Z2369 110),Z3322⟩,⟨Z869,(R u101 (R u65 Z1692 65) 101),Z2591,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3940,(R u1 Z39 1),(R u1 Z39 1)⟩,Z901,Z1754,Z2651⟩,⟨⟨(R u71 Z330 71),Z4010,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1051,(R u101 (R u71 Z1988 71) 101),(R u120 Z2841 120)⟩,⟨⟨Z503,Z4085,Z503,Z503⟩,(R u57 Z1245 57),(R u60 Z2233 60),(R u64 (R u60 Z3057 60) 64)⟩,⟨(R u95 (R u71 Z745 71) 95),(R u95 Z1485 95),Z2411,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z917,Z1814,Z2689⟩,⟨⟨(R u71 Z368 71),Z4028,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,(R u57 Z2067 57),(R u57 Z2920 57)⟩,⟨⟨Z541,Z4105,Z541,Z541⟩,Z1288,Z2260,(R u121 Z3144 121)⟩,⟨Z795,(R u95 Z1580 95),(R Z2486 u128 128),Z3753⟩⟩,⟨⟨⟨Z179,(R Z3974 u14 14),Z179,Z179⟩,Z954,Z1869,Z2753⟩,⟨⟨Z443,Z4049,Z443,Z443⟩,(R u71 Z1171 71),(R (R (R Z2140 u46 46) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨Z594,Z4123,Z594,Z594⟩,Z1355,(R u101 Z2317 101),(R u64 Z3267 64)⟩,⟨(R u65 Z843 65),(R u95 Z1600 95),Z2560,Z3902⟩⟩,⟨⟨⟨Z290,Z3992,Z290,Z290⟩,Z1005,(R u101 (R Z1904 u69 69) 101),(R u120 Z2793 120)⟩,⟨⟨Z479,Z4067,Z479,Z479⟩,(R u120 Z1217 120),Z2198,(R Z2998 u124 124)⟩,⟨⟨(R Z651 u69 69),Z4147,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1428,(R u110 Z2373 110),Z3328⟩,⟨Z876,Z1712,(R Z2615 u179 179),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3925,(R u65 Z21 65),(R u65 Z21 65)⟩,Z881,Z1728,Z2638⟩,⟨⟨(R u7 Z306 7),Z3999,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1017,(R u101 Z1934 101),Z2798⟩,⟨⟨Z484,Z4072,Z484,Z484⟩,(R u120 Z1223 120),Z2219,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u110 Z691 110),Z4156,(R u110 Z691 110),(R u110 Z691 110)⟩,(R Z1442 u124 124),(R u110 Z2378 110),Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3945,(R u65 Z64 65),(R u65 Z64 65)⟩,Z906,Z1760,(R u60 Z2662 60)⟩,⟨⟨(R u7 Z340 7),Z4017,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1067,Z2029,(R u120 Z2889 120)⟩,⟨⟨Z519,Z4090,Z519,Z519⟩,(R u57 Z1254 57),Z2238,(R u57 Z3112 57)⟩,⟨Z758,Z1502,Z2429,Z3601⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3963 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z926,(R Z1842 u164 164),(R u37 Z2708 37)⟩,⟨⟨(R u1 Z389 1),Z4035,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1127 u94 94),(R u121 Z2093 121),(R u57 Z2925 57)⟩,⟨⟨Z548,Z4112,Z548,Z548⟩,(R (R Z1313 u58 58) u154 154),(R Z2273 u124 124),(R u64 Z3162 64)⟩,⟨Z800,(R u95 Z1585 95),(R u57 Z2503 57),Z3823⟩⟩,⟨⟨⟨Z185,Z3981,Z185,Z185⟩,Z969,(R u37 Z1880 37),Z2772⟩,⟨⟨Z456,Z4054,Z456,Z456⟩,Z1183,Z2152,(R u121 Z2941 121)⟩,⟨⟨Z599,Z4132,Z599,Z599⟩,(R (R (R Z1366 u28 28) u31 31) u155 155),(R u110 Z2359 110),(R u64 (R u60 Z3277 60) 64)⟩,⟨(R u65 Z854 65),(R u95 Z1637 95),(R (R Z2567 u58 58) u178 178),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,Z885,Z1735,Z2643⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4003,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1021,(R u101 Z1938 101),Z2817⟩,⟨⟨Z488,Z4078,Z488,Z488⟩,(R u120 Z1227 120),Z2223,(R u57 Z3015 57)⟩,⟨⟨(R u7 Z707 7),Z4167,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1446 u124 124),Z2383,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3949,(R u65 Z68 65),(R u65 Z68 65)⟩,Z910,Z1765,Z2676⟩,⟨⟨(R u71 Z361 71),Z4021,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1075 u69 69),(R u120 Z2053 120),(R u120 Z2904 120)⟩,⟨⟨Z525,Z4094,Z525,Z525⟩,(R u121 Z1271 121),(R u60 Z2243 60),(R u57 Z3124 57)⟩,⟨(R Z782 u14 14),Z1509,Z2435,Z3645⟩⟩,⟨⟨⟨Z157,(R Z3967 u14 14),Z157,Z157⟩,Z943,Z1848,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z422 65),Z4040,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1148 7),(R u121 Z2106 121),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4116,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R Z1335 u94 94),(R (R Z2299 u46 46) u173 173),(R (R Z3206 u94 94) u128 128)⟩,⟨Z804,(R u95 Z1590 95),(R u121 Z2525 121),Z3866⟩⟩,⟨⟨⟨Z189,Z3985,Z189,Z189⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1891 101),(R u120 Z2783 120)⟩,⟨⟨Z469,Z4058,Z469,Z469⟩,Z1199,(R u110 Z2162 110),(R u121 Z2945 121)⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,(R u95 Z1384 95),(R u110 Z2366 110),Z3319⟩,⟨Z865,(R u37 (R u1 Z1672 1) 37),Z2588,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3937,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z895,Z1751,Z2647⟩,⟨⟨(R u71 Z322 71),Z4007,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1028,(R u37 (R u7 Z1971 7) 37),(R u120 Z2834 120)⟩,⟨⟨Z497,Z4082,Z497,Z497⟩,(R u57 Z1239 57),(R u60 Z2229 60),(R u121 Z3039 121)⟩,⟨(R u71 Z736 71),(R (R Z1469 u31 31) u157 157),Z2401,Z3446⟩⟩,⟨⟨⟨Z87,Z3953,Z87,Z87⟩,Z914,Z1791,Z2683⟩,⟨⟨(R u71 Z365 71),Z4025,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1094,(R u120 Z2057 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z535,Z4102,Z535,Z535⟩,(R u121 Z1279 121),Z2254,(R u121 Z3138 121)⟩,⟨Z790,Z1518,(R u110 Z2472 110),Z3668⟩⟩,⟨⟨⟨Z162,(R Z3971 u14 14),Z162,Z162⟩,Z948,Z1866,(R u101 Z2745 101)⟩,⟨⟨(R u65 Z431 65),Z4044,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1165 71),Z2126,(R u121 Z2933 121)⟩,⟨⟨Z583,Z4120,Z583,Z583⟩,(R Z1339 u94 94),(R u110 (R u101 Z2311 101) 110),(R u95 Z3257 95)⟩,⟨(R u1 Z823 1),(R u95 Z1595 95),Z2541,(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z285,Z3989,Z285,Z285⟩,Z997,(R u101 Z1898 101),(R u120 Z2790 120)⟩,⟨⟨Z476,Z4064,Z476,Z476⟩,(R u120 Z1212 120),(R Z2193 u171 171),(R u121 Z2980 121)⟩,⟨⟨Z644,Z4142,Z644,Z644⟩,Z1423,(R u110 Z2370 110),Z3323⟩,⟨Z871,(R u101 (R u65 Z1698 65) 101),Z2592,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3941,(R u1 Z43 1),(R u1 Z43 1)⟩,Z902,Z1755,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z331 71),Z4011,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1053,(R u101 (R u71 Z1997 71) 101),Z2843⟩,⟨⟨Z509,Z4086,Z509,Z509⟩,(R u57 Z1248 57),Z2234,(R u64 (R u60 Z3058 60) 64)⟩,⟨(R u71 Z746 71),(R u95 Z1487 95),Z2414,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3959,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z919,Z1817,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z369 71),Z4029,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1123 u94 94),(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨Z544,Z4106,Z544,Z544⟩,Z1305,Z2262,(R u121 Z3149 121)⟩,⟨Z796,(R u95 Z1581 95),Z2488,Z3756⟩⟩,⟨⟨⟨Z181,(R Z3975 u14 14),Z181,Z181⟩,Z956,Z1870,Z2758⟩,⟨⟨Z444,Z4050,Z444,Z444⟩,(R u95 (R u71 Z1172 71) 95),(R (R Z2141 u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z595,Z4128,Z595,Z595⟩,(R (R (R Z1362 u28 28) u31 31) u155 155),(R u101 Z2320 101),(R u64 Z3268 64)⟩,⟨(R u65 Z845 65),(R u95 Z1604 95),(R (R Z2562 u58 58) u178 178),Z3903⟩⟩,⟨⟨⟨Z293,Z3993,Z293,Z293⟩,Z1006,(R u37 Z1906 37),(R u120 Z2794 120)⟩,⟨⟨Z480,Z4068,Z480,Z480⟩,Z1219,Z2201,Z2999⟩,⟨⟨(R u110 Z682 110),Z4148,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1431,(R u110 Z2374 110),Z3351⟩,⟨Z877,Z1723,(R Z2616 u179 179),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3926,(R u65 Z22 65),(R u65 Z22 65)⟩,Z882,Z1729,Z2639⟩,⟨⟨(R u7 Z314 7),Z4000,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1018,(R u101 Z1935 101),Z2799⟩,⟨⟨Z485,Z4073,Z485,Z485⟩,(R u120 Z1224 120),Z2220,(R u57 Z3012 57)⟩,⟨⟨(R u110 Z696 110),Z4157,(R u110 Z696 110),(R u110 Z696 110)⟩,(R Z1443 u124 124),(R u110 Z2380 110),Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3946,(R u65 Z65 65),(R u65 Z65 65)⟩,Z907,Z1761,Z2663⟩,⟨⟨(R u7 Z341 7),Z4018,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1070 u69 69),(R Z2035 u56 56),(R u120 Z2895 120)⟩,⟨⟨Z520,Z4091,Z520,Z520⟩,(R u121 Z1265 121),(R u60 Z2239 60),(R u57 Z3117 57)⟩,⟨Z764,Z1504,Z2430,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3964 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,(R Z1843 u164 164),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z402 1),Z4037,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1128 u94 94),(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨Z551,Z4113,Z551,Z551⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2274 u124 124),(R u64 Z3173 64)⟩,⟨Z801,(R u95 Z1586 95),(R u121 Z2516 121),Z3824⟩⟩,⟨⟨⟨Z186,Z3982,Z186,Z186⟩,Z970,(R u37 (R Z1888 u5 5) 37),(R Z2777 u56 56)⟩,⟨⟨Z460,Z4055,Z460,Z460⟩,Z1187,(R u110 Z2154 110),(R u121 Z2942 121)⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4133,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,(R u95 Z1372 95),(R u110 Z2361 110),(R u64 Z3280 64)⟩,⟨(R u65 Z856 65),(R u95 Z1638 95),Z2570,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,Z1737,Z2644⟩,⟨⟨(R u71 Z319 71),Z4004,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1022,(R u110 (R u101 Z1939 101) 110),(R Z2829 u56 56)⟩,⟨⟨Z490,Z4079,Z490,Z490⟩,(R u120 Z1228 120),Z2225,(R u121 Z3036 121)⟩,⟨(R u7 Z716 7),Z1447,Z2385,Z3424⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3950,(R u65 Z69 65),(R u65 Z69 65)⟩,Z911,Z1773,Z2677⟩,⟨⟨(R u71 Z362 71),Z4022,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1076,(R u120 Z2054 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z526,Z4099,Z526,Z526⟩,(R u121 Z1274 121),Z2250,(R u121 Z3132 121)⟩,⟨Z785,Z1511,(R u110 Z2462 110),Z3651⟩⟩,⟨⟨⟨Z158,(R Z3968 u14 14),Z158,Z158⟩,Z944,Z1849,(R u101 Z2734 101)⟩,⟨⟨(R u65 Z424 65),Z4041,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),(R u121 Z2109 121),(R u121 Z2930 121)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4117,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R Z1336 u94 94),(R u110 (R u101 Z2304 101) 110),Z3211⟩,⟨Z806,(R u95 Z1591 95),(R u121 Z2529 121),Z3868⟩⟩,⟨⟨⟨Z190,Z3986,Z190,Z190⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1892 101),Z2784⟩,⟨⟨Z470,Z4059,Z470,Z470⟩,(R Z1206 u56 56),Z2167,(R u121 Z2977 121)⟩,⟨⟨Z631,Z4139,Z631,Z631⟩,Z1391,(R u110 Z2367 110),Z3320⟩,⟨Z866,(R u37 (R u1 Z1677 1) 37),Z2589,Z3914⟩⟩⟩,⟨⟨⟨⟨Z35,Z3938,Z35,Z35⟩,Z897,Z1752,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z327 71),Z4008,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1032,(R u37 (R u7 Z1973 7) 37),(R u120 Z2837 120)⟩,⟨⟨Z499,Z4083,Z499,Z499⟩,(R u57 Z1242 57),(R u60 Z2231 60),(R u121 Z3040 121)⟩,⟨(R u95 (R u71 Z739 71) 95),(R (R Z1470 u31 31) u157 157),Z2406,Z3469⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,Z915,Z1799,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z366 71),Z4026,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1105,Z2059,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z538,Z4103,Z538,Z538⟩,(R u121 Z1280 121),Z2256,(R u121 Z3142 121)⟩,⟨Z791,(R Z1521 u14 14),(R u110 Z2474 110),Z3689⟩⟩,⟨⟨⟨Z164,(R Z3972 u14 14),Z164,Z164⟩,Z950,Z1867,(R u101 Z2746 101)⟩,⟨⟨Z436,Z4045,Z436,Z436⟩,(R u71 Z1167 71),Z2132,(R u121 Z2934 121)⟩,⟨⟨Z586,Z4121,Z586,Z586⟩,(R Z1340 u94 94),(R u101 Z2313 101),(R Z3258 u128 128)⟩,⟨(R Z833 u145 145),(R u95 Z1597 95),Z2547,Z3900⟩⟩,⟨⟨⟨Z287,Z3990,Z287,Z287⟩,Z1000,(R u101 Z1899 101),(R u120 Z2791 120)⟩,⟨⟨Z477,Z4065,Z477,Z477⟩,Z1213,(R Z2194 u171 171),(R u121 Z2981 121)⟩,⟨⟨(R Z647 u69 69),Z4145,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1425,(R u110 Z2371 110),Z3325⟩,⟨Z873,(R u101 (R u65 Z1703 65) 101),Z2593,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3942,(R u1 Z44 1),(R u1 Z44 1)⟩,Z903,Z1757,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z332 71),Z4012,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1054,(R u101 (R u71 Z1999 71) 101),Z2858⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,(R u57 Z1250 57),(R u60 Z2235 60),(R u57 Z3106 57)⟩,⟨(R u95 (R u71 Z748 71) 95),(R u95 Z1489 95),Z2415,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3960 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z921,Z1818,(R Z2697 u124 124)⟩,⟨⟨(R u71 Z370 71),Z4032,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1124 u94 94),(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨Z545,Z4107,Z545,Z545⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2264,(R u121 Z3150 121)⟩,⟨Z797,(R u95 Z1582 95),(R u57 Z2490 57),Z3757⟩⟩,⟨⟨⟨Z182,(R Z3978 u14 14),Z182,Z182⟩,Z958,(R u37 Z1873 37),Z2760⟩,⟨⟨Z450,Z4051,Z450,Z450⟩,(R u71 Z1174 71),(R (R (R Z2143 u46 46) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨Z596,Z4129,Z596,Z596⟩,(R (R (R Z1363 u28 28) u31 31) u155 155),(R u101 Z2322 101),(R u64 (R u60 Z3270 60) 64)⟩,⟨(R u65 Z847 65),(R u95 Z1605 95),(R (R Z2563 u58 58) u178 178),Z3904⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3994,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1011,(R u37 Z1911 37),(R u120 Z2795 120)⟩,⟨⟨Z481,Z4069,Z481,Z481⟩,Z1220,Z2214,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u110 Z685 110),Z4151,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1432,(R u110 Z2375 110),Z3352⟩,⟨Z878,Z1724,(R Z2618 u179 179),Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
