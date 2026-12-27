import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2462139 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15034081376) (lf 286725) (lf 286725)) (lf 11879702695) (lf 8265136760400524181660) (lf 3522861)) (node (lf 927837191354318982) (lf 8523341855) (lf 127558852591782) (lf 3539297)) (node (lf 981886983952621714) (lf 5436448837) (lf 202317522337872) (lf 15033171975)) (node (lf 11476967587) (lf 103367511432038939215052822) (lf 3227907) (lf 13892943916))) (node (node (node (lf 872488965) (lf 125358687682646) (lf 872488965) (lf 872488965)) (lf 3422871575) (lf 9371954918371161129118) (lf 3440961)) (node (lf 10403111059) (lf 811075) (lf 7449976939) (lf 3441009)) (node (lf 8117414157133615939732) (lf 663631) (lf 8523800679) (lf 1597464)) (node (lf 1368103) (lf 48933972287513) (lf 3178765) (lf 123157785346106))) (node (node (lf 1630343) (lf 35738222026781) (lf 9445746397716005191840) (lf 3195211)) (node (lf 14295408773) (lf 954875284410613892) (lf 7315497005) (lf 3473789)) (node (lf 14966579351) (lf 101553310987325458780586000) (lf 2089179) (lf 13087506460)) (node (lf 1333122667058069512) (lf 1810525) (lf 3326231) (lf 17046683712))) (node (node (lf 112711552966797) (lf 16980091053) (lf 107598678076773038304034852) (lf 3539287)) (node (lf 48930482233367) (lf 99135754527527676485877768) (lf 8523735147) (lf 11543085063)) (node (lf 87046200935750735069642768) (lf 102762974726246480931749908) (lf 1153060608667254972) (lf 589864)) (node (lf 11068532865973856010252) (lf 139103322218715) (lf 3277089) (lf 16913031292)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436734566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 69825498701915) (lf 3473719)) (node (lf 5435957257) (lf 139650795946142) (lf 57731273498697) (lf 3457381)) (node (lf 33537319477269) (lf 5167947789) (lf 958547) (lf 15435874311)) (node (lf 55528088969251) (lf 118761685827734) (lf 3293443) (lf 125355869110316))) (node (node (node (lf 4630814725) (lf 125359358771296) (lf 4630814725) (lf 4630814725)) (lf 1396180759832051734) (lf 53332690051105) (lf 3547567)) (node (lf 46730922074131) (lf 46734412161093) (lf 16040960235) (lf 3539313)) (node (lf 2214846487) (lf 1712335) (lf 974951) (lf 14227767320)) (node (lf 6912548903) (lf 15101272279) (lf 3244303) (lf 139650460008506))) (node (node (lf 22541666230281) (lf 68723570860061) (lf 6913040483) (lf 3342667)) (node (lf 2080579607) (lf 56630687899719) (lf 68726792233005) (lf 3383707)) (node (lf 35736342749209) (lf 5704933395) (lf 1144052859522465978) (lf 116558702215196)) (node (lf 58827831877675) (lf 68725718605853) (lf 3473689) (lf 1695939))) (node (node (lf 385041) (lf 1564735) (lf 129757943210148) (lf 3211615)) (node (lf 10330573015638421454868) (lf 12175328519692063703106) (lf 8523735087) (lf 524295)) (node (lf 88521290514576) (lf 119311307415701) (lf 1720444884563640382) (lf 14362001448)) (node (lf 6936768500368374268044) (lf 139103053766813) (lf 3309863) (lf 1695816)))) (node (node (node (node (lf 1597573) (lf 17047347326) (lf 1597573) (lf 1597573)) (lf 417811) (lf 69825364451359) (lf 3391803)) (node (lf 11879587985) (lf 1441187619047702560) (lf 57731273269289) (lf 3424615)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 974899) (lf 17046683655)) (node (lf 10773348923200854310916) (lf 53332287348821) (lf 3416479) (lf 12482773050))) (node (node (node (lf 13221666949) (lf 126459138850916) (lf 13221666949) (lf 13221666949)) (lf 1531963) (lf 12986944728738600517712) (lf 3227975)) (node (lf 46731190509573) (lf 55530236715013) (lf 8389501035) (lf 3252619)) (node (lf 6375596059) (lf 1712209) (lf 2105561) (lf 15435874328)) (node (lf 95668720124038) (lf 6241869851) (lf 3408145) (lf 647232))) (node (node (lf 79791760533807327459983364) (lf 68723570745373) (lf 6913024035) (lf 3424597)) (node (lf 5838725143) (lf 963883583311200390) (lf 139104127590605) (lf 3506559)) (node (lf 35736342732825) (lf 46734814781461) (lf 1711436585662906428) (lf 126454307012636)) (node (lf 102815948431523) (lf 53332555702301) (lf 3244315) (lf 14362894422))) (node (node (lf 1302673) (lf 4362592287) (lf 61029808136231) (lf 3318163)) (node (lf 1269787) (lf 1925325) (lf 140203773452463) (lf 589831)) (node (lf 1335331) (lf 118761551593620) (lf 17249067231) (lf 16912449576)) (node (lf 8707709976289488437388) (lf 139103322218701) (lf 3457321) (lf 15301640264)))) (node (node (node (node (lf 1597587) (lf 126458065109076) (lf 1597587) (lf 1597587)) (lf 1548437) (lf 105785658223678075989245982) (lf 3277117)) (node (lf 1812127763) (lf 1597507) (lf 7047028777) (lf 3285391)) (node (lf 88521223397525) (lf 15906611405) (lf 13651122103079349665842) (lf 11543085080)) (node (lf 11611185285) (lf 53332287348761) (lf 3522821) (lf 12482895930))) (node (node (node (lf 319495) (lf 139653412798566) (lf 319495) (lf 319495)) (lf 11584834533905444192282) (lf 12986944727638820388896) (lf 3424585)) (node (lf 14295408787) (lf 97926090784102505085681668) (lf 7315693645) (lf 3375485)) (node (lf 14966595743) (lf 6510223433) (lf 2072811) (lf 94568469331996)) (node (lf 1333088032240467976) (lf 1810651) (lf 3490067) (lf 15033172032))) (node (node (lf 9887797112474236461060) (lf 12685107357) (lf 107598678076773038304280644) (lf 3408215)) (node (lf 117658348609670) (lf 48933703852041) (lf 1135037413930598604) (lf 10469212167)) (node (lf 35736342700049) (lf 102762974726248130400632900) (lf 17249050861) (lf 12482723880)) (node (lf 1417261) (lf 68725718491165) (lf 3391773) (lf 15302418532))) (node (node (lf 1433735) (lf 8523341883) (lf 108203214782563847118569510) (lf 3440993)) (node (lf 10404368998033204142098) (lf 1925315) (lf 1657385143260479568) (lf 14227767303)) (node (lf 2886000675) (lf 52232641372183) (lf 17249050849) (lf 11543273516)) (node (lf 4228243495) (lf 121510330736797) (lf 3309867) (lf 14227767375))))) (node (node (node (node (node (lf 286739) (lf 15301640271) (lf 286739) (lf 286739)) (lf 12819243183) (lf 9298167940976811278492) (lf 3359031)) (node (lf 1187857) (lf 105015844126878) (lf 130857387475110) (lf 3375461)) (node (lf 1286173) (lf 6241787981) (lf 202317388120144) (lf 15033491552)) (node (lf 93469629776035) (lf 122060287959238) (lf 3252619) (lf 116559775957036))) (node (node (node (lf 2483101701) (lf 126458199326806) (lf 2483101701) (lf 2483101701)) (lf 4228177943) (lf 9371950412022486253726) (lf 3473729)) (node (lf 84672462880915) (lf 1614019) (lf 7315742763) (lf 3457393)) (node (lf 8117414157133615939724) (lf 647239) (lf 8523800663) (lf 589848)) (node (lf 2751782947) (lf 53332287234073) (lf 3195149) (lf 125356808634426))) (node (node (lf 22541666164741) (lf 68723839311931) (lf 9445746397716005126304) (lf 3244363)) (node (lf 1237015) (lf 1026932878448541828) (lf 68726792429645) (lf 3506557)) (node (lf 8191210140627843104918) (lf 114912791199888) (lf 2089147) (lf 10469572636)) (node (lf 1400875) (lf 53332555817045) (lf 3375385) (lf 589891))) (node (node (lf 918828891648401540) (lf 16980091037) (lf 130307766132933) (lf 3490139)) (node (lf 18143619751945) (lf 99135754527527676485861384) (lf 7449960495) (lf 11543830572)) (node (lf 87046201075363972919820304) (lf 102762974726248130400518164) (lf 2089087) (lf 647208)) (node (lf 97318390292621) (lf 123709890977949) (lf 3391779) (lf 17046683715)))) (node (node (node (node (lf 1106053) (lf 16912449615) (lf 1106053) (lf 1106053)) (lf 11879694480) (lf 69825498701911) (lf 3506487)) (node (lf 5436088337) (lf 35738356260897) (lf 57731273498665) (lf 3506533)) (node (lf 51129505521685) (lf 7315628109) (lf 958515) (lf 15436144742)) (node (lf 24741763391493) (lf 999917878962077846) (lf 3326211) (lf 126455380754476))) (node (node (node (lf 78582687194285503361908741) (lf 126458870415456) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1396180759026647062) (lf 53332690018337) (lf 3178821)) (node (lf 15944596496389) (lf 55530505183301) (lf 1941739) (lf 3359091)) (node (lf 4228128799) (lf 1695943) (lf 974935) (lf 14362001432)) (node (lf 6912598055) (lf 15101272277) (lf 3260687) (lf 548928))) (node (node (lf 40133852274697) (lf 35738221912093) (lf 7181475939) (lf 3178833)) (node (lf 47830836387863) (lf 98530627489893313900199942) (lf 139104127639781) (lf 3408255)) (node (lf 53328528793625) (lf 6107619411) (lf 2072701) (lf 117658213859356)) (node (lf 10994736874783114616866) (lf 53332555767885) (lf 3490073) (lf 14227767363))) (node (node (lf 647185) (lf 4362592315) (lf 127558718357668) (lf 3244383)) (node (lf 10330573011789929414664) (lf 1695949) (lf 69826438324271) (lf 1105984)) (node (lf 123156108132508) (lf 121510330671253) (lf 1720444884563509310) (lf 15033172008)) (node (lf 8707709976289488486564) (lf 123709890928845) (lf 3375401) (lf 14227767368)))) (node (node (node (node (lf 1204359) (lf 117661971955796) (lf 1204359) (lf 1204359)) (lf 3959840803) (lf 69825364418591) (lf 3522875)) (node (lf 14027071633) (lf 1441187619047702560) (lf 7047258185) (lf 3457383)) (node (lf 85837127663781805736280076) (lf 14832738501) (lf 811091) (lf 17046757502)) (node (lf 11611185315) (lf 48934106603593) (lf 3449251) (lf 12482797626))) (node (node (node (lf 13221798021) (lf 138553766936676) (lf 13221798021) (lf 13221798021)) (lf 11584834534455804051498) (lf 12986944728738600517664) (lf 3342663)) (node (lf 10182728842672787832836) (lf 55531042086981) (lf 68726792478821) (lf 3449251)) (node (lf 6375596055) (lf 53331750395977) (lf 1908953) (lf 16912449560)) (node (lf 126455515504774) (lf 6376087579) (lf 3457297) (lf 1695808))) (node (node (lf 1155085) (lf 11658900734477227884572) (lf 1876069) (lf 3473749)) (node (lf 84023517438318590189256710) (lf 1035941177349128326) (lf 139104127590573) (lf 3539327)) (node (lf 53328528777241) (lf 51133264076821) (lf 1711436585126035516) (lf 138548935098396)) (node (lf 129204227498147) (lf 68725987057693) (lf 3277083) (lf 15033172035))) (node (node (lf 1433745) (lf 8523358271) (lf 108203214782563847118798918) (lf 3342687)) (node (lf 32437673631771) (lf 1794255) (lf 1144045712696787118) (lf 1105992)) (node (lf 2617548835) (lf 120960574849172) (lf 1153061708313116862) (lf 17046683688)) (node (lf 1433647) (lf 123709890863261) (lf 3506473) (lf 15435874376)))) (node (node (node (node (lf 1597603) (lf 138552693194836) (lf 1597603) (lf 1597603)) (lf 1351829) (lf 123710025195735) (lf 3350935)) (node (lf 82814444134824463330082835) (lf 565315) (lf 15638257893) (lf 3309935)) (node (lf 88521223348365) (lf 14832738445) (lf 8389566565) (lf 12482723864)) (node (lf 15369347237) (lf 48934106505241) (lf 3547567) (lf 13893058618))) (node (node (node (lf 581639) (lf 139654889193596) (lf 581639) (lf 581639)) (lf 855787295844155546) (lf 141302345490653) (lf 3457353)) (node (lf 10537312389) (lf 97926681079912863791333380) (lf 7315693613) (lf 3391869)) (node (lf 10671579287) (lf 53331750363153) (lf 2072795) (lf 102265050841116)) (node (lf 1333122667058085924) (lf 1827035) (lf 3277077) (lf 15301640256))) (node (node (lf 9887797121271134814221) (lf 16980091067) (lf 107598678076773038304280612) (lf 3424599)) (node (lf 18143619768341) (lf 99135754527527676485877828) (lf 1067481769849749676) (lf 10470088732)) (node (lf 53328528744465) (lf 102762089264516544363790356) (lf 17249050845) (lf 524328)) (node (lf 59926403915789) (lf 105180088500219139439820828) (lf 3522845) (lf 15435874371))) (node (node (lf 1433759) (lf 69823216705583) (lf 131407277777095) (lf 3473761)) (node (lf 10404369013426501156891) (lf 1925339) (lf 202317522370664) (lf 14228185172)) (node (lf 6644129827) (lf 103367511432038939215151174) (lf 141304291885280) (lf 13087637548)) (node (lf 7449468967) (lf 139103053717661) (lf 3326251) (lf 14228774996))))) (node (node (node (node (node (lf 548883) (lf 15302516836) (lf 548883) (lf 548883)) (lf 12819226795) (lf 1826911) (lf 3408183)) (node (lf 1140957193) (lf 139650796044462) (lf 1908841) (lf 3391845)) (node (lf 18143888236565) (lf 5436448781) (lf 974965) (lf 15301640199)) (node (lf 1351717) (lf 999917878962077846) (lf 3260675) (lf 117659287601196))) (node (node (node (lf 2483134469) (lf 138552827412566) (lf 2483134469) (lf 2483134469)) (lf 1396149972701069334) (lf 1843297) (lf 3506497)) (node (lf 1220629) (lf 1630403) (lf 7449960491) (lf 3482023)) (node (lf 8117414155484147122316) (lf 778319) (lf 1040503) (lf 647192)) (node (lf 56627600613411) (lf 123709622509781) (lf 3162383) (lf 126456320278586))) (node (node (lf 40133852209157) (lf 33539064438813) (lf 9445746397715736690848) (lf 3260747)) (node (lf 1677910035) (lf 1026937276495052932) (lf 68726792429613) (lf 3539325)) (node (lf 1318945) (lf 5839167571) (lf 1925307) (lf 10469629980)) (node (lf 32438747504683) (lf 68725718605909) (lf 3408153) (lf 1597512))) (node (node (lf 139271) (lf 139100905906333) (lf 128108474179749) (lf 3277149)) (node (lf 48930482233353) (lf 745549) (lf 8523735143) (lf 12482723847)) (node (lf 123705863954589) (lf 121510599237829) (lf 69826438225983) (lf 1695784)) (node (lf 130303739125901) (lf 139103053766869) (lf 3309861) (lf 17047249022)))) (node (node (node (node (lf 1204357) (lf 16913129596) (lf 1204357) (lf 1204357)) (lf 483379) (lf 53332690001951) (lf 3522871)) (node (lf 10035389081661512712200) (lf 1441187619047702560) (lf 7047274569) (lf 3539301)) (node (lf 51129237020685) (lf 14027432133) (lf 974947) (lf 16912449543)) (node (lf 55528357437477) (lf 122060220711062) (lf 3350935) (lf 138550008840236))) (node (node (node (lf 11074117765) (lf 138553498501216) (lf 11074117765) (lf 11074117765)) (lf 1396180759831953430) (lf 53332689952801) (lf 3227973)) (node (lf 46731190542357) (lf 55531042054213) (lf 1941613) (lf 3391859)) (node (lf 6375612447) (lf 1827023) (lf 17248887001) (lf 15033171992)) (node (lf 88859811084653856798556166) (lf 6376104027) (lf 3293455) (lf 1597504))) (node (node (lf 40134926016521) (lf 68723839311917) (lf 6778806307) (lf 3244369)) (node (lf 5838675991) (lf 98531217785703672605851654) (lf 130307900350637) (lf 3441023)) (node (lf 53330676293663) (lf 1744981) (lf 1711436585663037532) (lf 123155772080156)) (node (lf 96218878664867) (lf 68725987057749) (lf 3522841) (lf 14228676692))) (node (node (lf 9961593105864873607174) (lf 69823350956091) (lf 129757741613220) (lf 3277151)) (node (lf 10330573015638421454856) (lf 1679555) (lf 110621361574202983892762670) (lf 1105987)) (node (lf 123156108132496) (lf 120960776315076) (lf 1720444884026638398) (lf 15301640232)) (node (lf 8707709976289488486540) (lf 139103322218709) (lf 3408169) (lf 14362001480)))) (node (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (lf 3959840787) (lf 105784551419033653416149022) (lf 3195197)) (node (lf 1204243) (lf 175926223028256) (lf 7047258153) (lf 3539303)) (node (lf 85837127663780156267462668) (lf 15906480325) (lf 811059) (lf 10469212184)) (node (lf 125905692565667) (lf 48934106603545) (lf 3482023) (lf 13087752250))) (node (node (node (lf 73735) (lf 139653278580836) (lf 73735) (lf 73735)) (lf 11584834534455804051482) (lf 12986944728738600452128) (lf 3375433)) (node (lf 10537312403) (lf 46734412128261) (lf 68726792478765) (lf 3187075)) (node (lf 10805829787) (lf 5436448841) (lf 17181769944) (lf 17046683672)) (node (lf 22542605918217) (lf 12765570287955625000986) (lf 3490065) (lf 14227767360))) (node (node (lf 24740957921293) (lf 11658900736126696652828) (lf 55531981545509) (lf 3539285)) (node (lf 86871553228934) (lf 57729796874309) (lf 130307497500845) (lf 196615)) (node (lf 35736342732817) (lf 51132995510293) (lf 14020088509751603462204) (lf 139648446742556)) (node (lf 1053944579064430763) (lf 68725718556749) (lf 3326235) (lf 15033983072))) (node (node (lf 1695889) (lf 4228341807) (lf 108203214782563847118798886) (lf 3375457)) (node (lf 32437539397651) (lf 1925327) (lf 7449976937) (lf 1695751)) (node (lf 2885984291) (lf 990910679573102740) (lf 17249067261) (lf 102266124582956)) (node (lf 3154468903) (lf 139103322218653) (lf 3522857) (lf 16912449608)))) (node (node (node (node (lf 873787397950718084) (lf 139652204838996) (lf 873787397950718084) (lf 873787397950718084)) (lf 12617810068) (lf 140202833862871) (lf 3375425)) (node (lf 10134659219) (lf 581699) (lf 15638249700) (lf 3375473)) (node (lf 121506572181645) (lf 15906480269) (lf 8389566549) (lf 524312)) (node (lf 15369281669) (lf 53332287332425) (lf 3383707) (lf 116560715481146))) (node (node (lf 1237127) (lf 1548349) (lf 9445746397716005191888) (lf 3490121)) (node (lf 117108525670533) (lf 125908377247941) (lf 8389501005) (lf 3416479)) (node (lf 14966579355) (lf 5436416017) (lf 2072763) (lf 10469507100)) (node (lf 10920940888539839889416) (lf 14967070875) (lf 3211543) (lf 15435874368))) (node (node (lf 95118293082253) (lf 103916399599773) (lf 107598382910851810972958756) (lf 3473751)) (node (lf 13745439023113) (lf 99135754491495030974873608) (lf 1135037413930401964) (lf 327687)) (node (lf 53330676293657) (lf 102762974726248130400632852) (lf 16980353213) (lf 548904)) (node (lf 11068532865973856059428) (lf 105181121531399715726917660) (lf 3178785) (lf 15436636262))) (node (node (lf 1695903) (lf 69823216705567) (lf 130857454854342) (lf 3490145)) (node (lf 102814874558611) (lf 1053962173398220994) (lf 1657385143260479568) (lf 14362001415)) (node (lf 87650737709102135901454371) (lf 103367511432038939215151126) (lf 3187075) (lf 11543314476)) (node (lf 7449600047) (lf 139103053652125) (lf 3391789) (lf 14362992726))))) (node (node (node (node (node (lf 548899) (lf 15435874383) (lf 548899) (lf 548899)) (lf 12819226791) (lf 53332690034775) (lf 3424567)) (node (lf 5435957261) (lf 139650796044446) (lf 7047274597) (lf 3424613)) (node (lf 18143888187405) (lf 6241755205) (lf 958563) (lf 15301927012)) (node (lf 24741763391523) (lf 122060287959190) (lf 3285391) (lf 123156845821996))) (node (node (node (lf 2483200005) (lf 139652339056726) (lf 2483200005) (lf 2483200005)) (lf 1396180759832051750) (lf 53332690051153) (lf 3522881)) (node (lf 15944596496403) (lf 1613893) (lf 7181459499) (lf 3506545)) (node (lf 8117414157133615890572) (lf 909391) (lf 7986798679) (lf 1695768)) (node (lf 3154452519) (lf 14564384981) (lf 3211535) (lf 138550948364346))) (node (node (lf 40134925950981) (lf 68723570860077) (lf 9445746396616225063072) (lf 3293515)) (node (lf 47830433718291) (lf 1630279) (lf 59930162339885) (lf 3359103)) (node (lf 18144022470681) (lf 6107603027) (lf 1794235) (lf 13892812828)) (node (lf 32438613270563) (lf 51133398294557) (lf 3424537) (lf 1695811))) (node (node (lf 253969) (lf 1135011022429847708) (lf 129757943210180) (lf 3162463)) (node (lf 10330320810210796666888) (lf 745539) (lf 7449927727) (lf 12483354682)) (node (lf 123705863938193) (lf 121510599237781) (lf 1720444884563640414) (lf 14227767336)) (node (lf 130304007577765) (lf 121510733455517) (lf 3260711) (lf 647240)))) (node (node (node (node (lf 1335429) (lf 17046683727) (lf 1335429) (lf 1335429)) (lf 417827) (lf 69825498701855) (lf 3359035)) (node (lf 10805715085) (lf 175926223028284) (lf 7047274537) (lf 3359079)) (node (lf 51131384569877) (lf 14832771277) (lf 974931) (lf 16912539772)) (node (lf 55528088969221) (lf 1777753) (lf 3391749) (lf 139649520484396))) (node (node (node (lf 13221601413) (lf 139653010145376) (lf 13221601413) (lf 13221601413)) (lf 11437512784544167936022) (lf 53332555735073) (lf 3211591)) (node (lf 46730922074117) (lf 46734143692805) (lf 7315742821) (lf 3539315)) (node (lf 2080595991) (lf 1958095) (lf 2105577) (lf 15301640216)) (node (lf 127005338427555) (lf 6241869907) (lf 3326223) (lf 589888))) (node (node (lf 40134926082057) (lf 68723839311901) (lf 7181492323) (lf 3391829)) (node (lf 5838659603) (lf 98531217821735768159698950) (lf 139104127639725) (lf 3473791)) (node (lf 18143888220177) (lf 51132995624981) (lf 1711436585663037500) (lf 125354795368476)) (node (lf 102816082665643) (lf 53332555767837) (lf 3195163) (lf 14362001475))) (node (node (lf 1187975) (lf 4362592303) (lf 1892455) (lf 3293535)) (node (lf 10330573015638421438472) (lf 1794253) (lf 140203773485287) (lf 1597575)) (node (lf 123156108116112) (lf 120960776315028) (lf 17249067247) (lf 15435874344)) (node (lf 8707709974640019669132) (lf 123709890928797) (lf 3424553) (lf 15033172040)))) (node (node (node (node (lf 1335443) (lf 125358553464916) (lf 1335443) (lf 1335443)) (lf 1548453) (lf 105785658228184424664121374) (lf 3244349)) (node (lf 1812111379) (lf 175926223011872) (lf 57731139051561) (lf 3211631)) (node (lf 85837127663781805736230924) (lf 13758931085) (lf 679987) (lf 327704)) (node (lf 15369281699) (lf 53332287348809) (lf 3490053) (lf 12482838586))) (node (node (node (lf 188423) (lf 138553901154406) (lf 188423) (lf 188423)) (lf 11584825526706189451290) (lf 12986944728738332016672) (lf 3408201)) (node (lf 117108525670547) (lf 55531042021381) (lf 8389501029) (lf 3219847)) (node (lf 10805829783) (lf 6510223437) (lf 2089213) (lf 10469310492)) (node (lf 57727112241189) (lf 14967087323) (lf 3358995) (lf 14362001472))) (node (node (lf 24740957888517) (lf 12685107373) (lf 59930162274341) (lf 3359063)) (node (lf 117657878806662) (lf 44535120437257) (lf 139104127393965) (lf 1105944)) (node (lf 53330676293661) (lf 64327672045589) (lf 14020088509751603462204) (lf 11543085096)) (node (lf 1053944579064422562) (lf 68725718556701) (lf 3375389) (lf 15301640259))) (node (node (lf 1302663) (lf 4228341791) (lf 108203214755541699262988326) (lf 3408225)) (node (lf 50031738724379) (lf 1794243) (lf 7449976913) (lf 1695879)) (node (lf 3422855203) (lf 1761367) (lf 17249067233) (lf 11543248940)) (node (lf 7449468971) (lf 139103053717709) (lf 3195179) (lf 17046683720)))) (node (node (node (node (lf 1089541) (lf 123159664394326) (lf 1089541) (lf 1089541)) (lf 4228276263) (lf 140202699612375) (lf 3408193)) (node (lf 10403094675) (lf 680003) (lf 1925227) (lf 3408241)) (node (lf 6936696433977169445004) (lf 1695823) (lf 7852564565) (lf 548888)) (node (lf 1026915284114751620) (lf 53332287332377) (lf 3227913) (lf 117660227125306))) (node (node (lf 1368199) (lf 35738222026797) (lf 8302034753247350751392) (lf 3539273)) (node (lf 14295474325) (lf 125908377182341) (lf 8389500973) (lf 3441021)) (node (lf 12819095703) (lf 6510223377) (lf 2089195) (lf 10469531676)) (node (lf 1333122667058085896) (lf 1794203) (lf 3277079) (lf 16912449600))) (node (node (lf 95118293049477) (lf 12684992669) (lf 107598678058756990325784612) (lf 3490135)) (node (lf 18143619768329) (lf 99135754527523827993837576) (lf 1957999) (lf 1105960)) (node (lf 53330676293649) (lf 102762974708232082422267924) (lf 139104127525053) (lf 1597480)) (node (lf 11068532865973856059404) (lf 123709890978005) (lf 3244321) (lf 16912449603))) (node (node (lf 1695919) (lf 8523341871) (lf 130857454854310) (lf 3514795)) (node (lf 120407060603027) (lf 1679437) (lf 202317522370640) (lf 14362402902)) (node (lf 11208532131) (lf 103367511405016791359471638) (lf 3195139) (lf 11543371820)) (node (lf 11879702699) (lf 9298167940976811344076) (lf 3440941) (lf 15033172047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4619b83d10871 0x6ae0d584e708e9 0x139e1f483fd05f9 0xd6e1ad850906c5) (w 0x6a423a8515044d 0x59c0b2808086c7 0x14fc2a082fc907b 0x21063018228907f)) (q (w 0xba42c086b10c85 0x29410e48438012 0x1c40398282908b 0xf841f882fc908f) (w 0x212e35e864e9093 0xbf2426c0c30451 0x189a427c3e507ee 0x160c2c048518b36))) (q (q (w 0x169a2c1c0090b03 0x24036857f0d6e 0x15c07a80f310a7 0x1882088c1170222) (w 0x5c0cf48558d66 0x1b24301419f801a 0x89c42cc61d10af 0x216e29481a9051a)) (q (w 0x1aea42ec6c90d1d 0x218630f885f8d7a 0x574431c2910aa2 0x7b40c081d690cb) (w 0x574148418183e2 0x219e0cd846883af 0x16be036858d0b5d 0xf042a648698c66)))) (q (q (q (w 0x11d428a822a90d7 0x2fc10e486d8a52 0x1aae355851890df 0x1712438c3d70aa1) (w 0x1b2430e48738d7a 0x21de0ae829490eb 0x141c28281a908e9 0x21ee15e846690f3)) (q (w 0x196e36686b30cb5 0x15662ac887b05f9 0x1b34303c6b30c0d 0x3342b5822910fb) (w 0xe1c3f6487f84e6 0x15ac06180cd080a 0x11fc3f948818452 0x15a40d081a909be))) (q (q (w 0x141430186c7044e 0x14ec2ac48838a16 0x166c36945598a72 0x65c0ce801c910b) (w 0x22260a88296910f 0x352445c40b0865 0x220a050c13b0142 0x9cc0ae829510ea)) (q (w 0x1fbc3d787230ec2 0x15d42bc852f0fee 0x141413988808277 0x220636386030a16) (w 0x223634886b30d99 0x21fe285850510fd 0x8d2447c6c90d8d 0x166c306489181e2))))) (q (q (q (q (w 0x1a4635986908c1b 0x189e31388850ad5 0x15a4363c8750d8d 0x2216447869c90eb) (w 0x1d0a449c85f0d3d 0x8f4127821d017e 0x225e30e828e912b 0x9cc44188998b3a)) (q (w 0x1ebc44a87610a5e 0x4ec3fa851d0fd6 0x1fb42b883869107 0x141411480c3019a) (w 0x167430185310a16 0x1fac44a82970c3a 0x15dc3f7815d0a3a 0x1ebc39188830fee))) (q (q (w 0x1e5a2b8c13b0fea 0x1fdc2b8826b0a86 0xa5a2b8c7af1106 0x1aec0ae85910c3e) (w 0xdcc1e085530e46 0x1f1437988870172 0x15dc3f7851d0fd6 0x1df425f87af049a)) (q (w 0x146c3f885710336 0x20fa441c13b0fea 0x1fc43f48883057a 0x14743f587c50a36) (w 0x19da441c13b0fea 0x1aee35d88878d7a 0x93444082731131 0x66c3be85310f5e)))) (q (q (q (w 0x1fd428d87f10ae2 0x1c8c44187f70276 0x15c633f867c8277 0x218414b467d8c4a) (w 0x220e1f6836e9103 0xc542b048958756 0x22761f7836e9137 0x180a44fc2a706e1)) (q (w 0x1adc32048999132 0x228603682e90b4e 0x180e30186c90b85 0x213a451c6c90d39) (w 0x215c2f548a58a72 0x22a61898560914f 0x216a455c88f0ce9 0x1b1c14948ad84d6))) (q (q (w 0x22c624d8534915f 0x1414459c875051d 0x179e34c85e6916b 0x22de40a85771039) (w 0x22e63ca86e70039 0x17fc343c6b30d0d 0x1bec3fd80808bff 0x1f363e6801c9177)) (q (w 0x17de2de86b70bed 0x17f2443c8870c9d 0x1adc2e745fd8d7a 0xd7a45ec5bd0b9f) (w 0x22942b048bf868a 0x7842ff8460914b 0x1af434245ff898a 0x176e2cd85da9183)))))) (q (q (q (q (q (w 0x194a461c69f0a05 0x1b02462c6890d4a 0x13142a748c78d4a 0x232e135828c9193) (w 0x11a22ecc6bd0bb1 0x872466c19b09a6 0x234613088cf8326 0x1a3a1c5c41d0715)) (q (w 0xf3421c468f9146 0x14e429d82fc9147 0x2356205856a91a7 0x20ea2c6c58d0c91) (w 0xdba46bc53d0a86 0x9e43e043fb87f6 0x236e0d0818291b3 0x2376416824d0f0d))) (q (q (w 0xba246fc23f0f4d 0x9e411446418c82 0x1acc32848e18a4a 0x15aa471c6bf0ca3) (w 0x22416d48e58a22 0xef421048e785be 0x1c40b748e9827a 0x123c1b1416b82d6)) (q (w 0x5be292827309ca 0x15fa475c33f0a05 0x215c35c48ed8d6e 0x23c6139828e91df) (w 0xbf2479c41b0705 0xdb429c853b057a 0x23de15e836c91eb 0x4e447cc0910101)))) (q (q (q (w 0x58402783408273 0x16942be85dd0c96 0x6ec0e081f900da 0x5dc0c8408b8116) (w 0x646364865682ef 0x7e61f683ab06e9 0x153a2bec3e506e5 0x22ca32bc15d1102)) (q (w 0x6a40dd48fb8a22 0x146c46448fd8916 0xdc01c822a9193 0x2406430828e91ff) (w 0x241613589038a9e 0x20e411381a90ee5 0x6a411349079162 0x14e442449098a52))) (q (q (w 0xce417048498ac2 0x21542e3490b8932 0x172a487c28d121b 0x9d411345cb8cfe) (w 0x1840f84911834e 0xba42c386449227 0xa3a322c6650b0f 0x15e44174915847e)) (q (w 0x24660c581c0922f 0x49a48dc2bd08d9 0x13c077491d814a 0x247a490c3a1123f) (w 0xab41ad491f82a6 0x249615688be9247 0xd7a491c39d1245 0x3a2493c45f0a26))))) (q (q (q (q (w 0x1182494c39f02ba 0x1162495c2ad0926 0x23042f6492d8892 0x6340e08461125f) (w 0x24c625684d70f1e 0x3bc439c8730c9d 0x20bc1e0815d1246 0x20443f288490ac2)) (q (w 0x243c07748498742 0x8f4131875502a2 0x212602783a11092 0x1d5427382630ac1) (w 0x13c4988849015a 0x14e439a877304d6 0x2044469853d0f52 0x1214156851f0fca))) (q (q (w 0x1722499c5370f82 0x3bc49ac5f10d4a 0x57449bc04f0382 0x24ce29789329273) (w 0x147c3278685124d 0x1a160a882908c9f 0x1a12321c64305d1 0xce421c46858482)) (q (w 0x1cd402781c09277 0x193c2c885ed0ee6 0x18e22c8c537055a 0xb8c14a864f90aa) (w 0x20bc49ec33902ba 0x9ac02788490af2 0x1e3c26b87350f82 0x234c29e87a9031a)))) (q (q (q (w 0x14dc15687e51022 0x164629b87730b22 0xa54424c8550bdd 0x57449fc1c110ab) (w 0x8742bc8185105e 0x1d5427382630ac2 0x9ac02780ad1262 0x2943b987350f82)) (q (w 0x234c29e87a90a72 0xab428f87e51022 0x245c29a44e78a6e 0x139c2c8838f073a) (w 0x1dca273c9330a6e 0x139e29b84e7092e 0x11a423382171151 0x229c0df459189a2))) (q (q (w 0x14a402789071153 0x1f04106826b0352 0x1dcc24285330e6a 0x2422483c49b1072) (w 0x83413581a91152 0x24c633e84389153 0x14f43d489070b21 0x20d43f2881111a6)) (q (w 0x247a2c8c53709ce 0xc5c2364907815a 0x25060cd821c9267 0x7024a1c6b30bdd) (w 0x13c14789459092 0x1e3c11f873504d6 0x251e24c81850336 0x1dca4a4c52f08d1))))))) (q (q (q (q (q (q (w 0x1ea43e08949128e 0x139c41a84d10a7a 0x14dc3f2881111a6 0xc3c2b044e78b22) (w 0x1ad42d2430f8622 0x22b22c8c06d0c96 0x16542f8464b841a 0x14dc27387f68b2b)) (q (w 0x17c603081ee89cf 0x251e31086071211 0x167429580cd1081 0x210609e81008b3b) (w 0x1d524a5c1510f81 0xc541b9894b017e 0x207442788d3114a 0x204429c87e509ce))) (q (q (w 0x252c3aa494d8a6e 0x1cd429b894d04c6 0xa9c16f494b8a6e 0x20d4268887a929b) (w 0x12143fb8773092e 0x20743f2881111a6 0xdca43dc53709ce 0x229429c884f0432)) (q (w 0x1f9440884e7103a 0x1884465494f8a6e 0x6340e085ef0b26 0x13c13087c10f1e) (w 0x253c15e87f7106a 0x14f43d488a5047a 0x20743f2881111a6 0x14dc39a894b09ce)))) (q (q (q (w 0x24dc3fb459390f6 0xdcc0c6838f014a 0xc5441a878f06da 0x234c2c984d109ae) (w 0x1f94273881d109e 0x1cd44a588110a72 0x1b22c9c87b0a6e 0x164c3b945a78b4e)) (q (w 0x166c2e645938a6e 0x156429688f48b37 0x1f94273881d109e 0x164c29b88110a72) (w 0x156635985c68a5b 0x171e1d1890d123d 0x1dcc13587f70522 0x9042bc882f02a6))) (q (q (w 0x14f43d485930f82 0x207405f87550e6a 0x153a2e6c0a509ce 0x247a2f7c51b096e) (w 0xe8c49d484f8746 0x1a26463868890f7 0x1162452c1530871 0x14ac11446898d12)) (q (w 0x224c28148c7819a 0xd7247ac54f11a7 0x145c1ae491f91c6 0x13c19c82e29297) (w 0x24b6156892c929f 0x214a482c2431209 0x231a4a8c0c9018a 0x834146895390b2))))) (q (q (q (q (w 0xf341ae495584d6 0x114442149578a3a 0x231422c444f889e 0xe4c156845186be) (w 0x19e421c4959868a 0x23f4497845a92b7 0xa5a47ec4490916 0x8724aec0ed121a)) (q (w 0x142c2a8495f84ae 0x192632482e892c3 0xe1a4b1c3d30aa1 0x14ac41349658752) (w 0x25a6294883892cf 0x18b22cfc6b10b3d 0x101c1bd462d8d62 0x7440c1434b8696))) (q (q (w 0x25ae2028386880f 0x1e5441f496d8186 0x1b9c04047958a86 0x25be19c8502907f) (w 0xd724b8c34506fd 0xd141ae49738a1e 0x144c1a8845e92eb 0x1ea4205879e86a3)) (q (w 0x1a642d549778f42 0x25e60d082268b57 0x25ee19683290889 0x20fa1a8c35106b1) (w 0x247c2a8483f8f36 0xc6418d81ec923f 0x3e400181ca92fb 0xba42c685fa8007)))) (q (q (q (w 0x1ec142458d8396 0x16042e84285850e 0x60a143c0f90012 0x1b24355458183a6) (w 0x183e364860e8bf7 0x7aa309c6290c25 0xab416f46ab83a6 0x260621f880092ff)) (q (w 0x224c1c0a50241 0x3c4091457f8afe 0x2447685bc930b 0x16ac03645bd81a6) (w 0x23b6066837c8b57 0x10742204987868a 0x262e1c687fc9313 0x13944c6c44908e9))) (q (q (w 0xcb41948980931f 0x28601e80a09303 0x1732474c32d11d1 0xf406b45cd8a6e) (w 0xb4e15282d281af 0x108a168c2a505a1 0xcbc2794423865a 0xb1615182c489e7)) (q (w 0x1082161c2a30585 0xfc0d84421865a 0xfe01f81b28363 0x35206cc03d01b1) (w 0xca41a140d5807a 0xb0615182c08367 0x34a09cc32d0271 0xc841a040d3806e)))))) (q (q (q (q (q (w 0xb2e01d82ca8683 0xb3a166c03b0599 0xd402842cf8076 0xae614d82b880a3) (w 0x10521a1c325082d 0xc9420c4415864a 0x106619384ec882f 0x6b215dc29b0575)) (q (w 0x83447041ad8072 0x6ae29481aa89db 0x261a470c51f1255 0x8fc456492b872a) (w 0x256628f8958915b 0x113a483c39d120d 0x146c2ff444f8542 0x249e28f89268bff))) (q (q (w 0x254249bc499126d 0x126449c4951806e 0x44612281109273 0x22045c3210115) (w 0x1614004458b8b16 0x262c480088b0b 0xaa2c4c58f0055 0x1664015458f8b2e)) (q (w 0x165e2d4806c8057 0x1b22ccc5a500d9 0x16d4046406d8b5a 0x16a62d9808c8b4b) (w 0x26a046c5b10119 0x16dc04d45ad8b72 0x5f62f1817c8137 0xed2174c64705d1)))) (q (q (q (w 0x1ab428c43b58cc6 0x146635785188b63 0x18ea04dc6c90135 0x1a9434945b38d4a) (w 0x16de35286a28b6b 0x18f22d4c6a50b51 0x19fc32f45b98cfe 0x163e33f858e8bc7)) (q (w 0x16b22d2c67f0b49 0x19fc1da45ad8cfe 0x184635e8610876b 0x5f22c4c6bd0b11) (w 0x1af42d8417d8d7a 0x18e635986388b63 0x17d2300c6290c01 0x18a401545f58c52))) (q (q (w 0x18a635a86668057 0x168a2ccc6b50b31 0x1adc30a45a38d6e 0x15fe35b857e8c2b) (w 0x18c231dc6b70c81 0x1a642c246318d62 0x18f6338866e8b0b 0x1b2004c6710011)) (q (w 0x19c4174406d8ce2 0x170630d85c085d3 0x162a2eac61b0ba9 0xa8c00e458b8c36) (w 0xbb6176801c8547 0x7217cc2f90039 0xa9400e42998532 0xbde17b801c854b))))) (q (q (q (q (w 0x7230dc7c90039 0x1dec00e46418f8a 0x197e3af801c8c8f 0x72331c7e50039) (w 0x1d0400e46678fb2 0x19c63ee801c8cdf 0x7233fc7d10039 0x1c8400e46938f5a)) (q (w 0x1a8e3f0801c8d33 0xbf200ec7d50039 0x4417e40198032 0x6e00d82fc8023) (w 0xb2a17ec6ef05f9 0xa7416642cb853a 0xb3e14e82ce859b 0xb32165c3230595))) (q (q (w 0xc8c16742cd8646 0x186e37b861a859f 0xb42169c32b05a5 0x1bb414c42d18656) (w 0xa9602082a48533 0x190217ec6f705f9 0x1b8c32346418de6 0x197e36f865e8c8f)) (q (w 0x199a331c7130cc5 0x1b6c33746678e0e 0x19c638586708cdf 0x1f3233fc6ff0cfd) (w 0x1bac34946a58df6 0x1a6636b86988d27 0x72351c70f0d45 0x14ac495401d8e06)))) (q (q (q (w 0x1abe10688ac8d5b 0x22a358c3a31271 0x64349408b8256 0x74430d80808d67) (w 0xa8c1b946b5839e 0x1af600c86a48d6f 0xdca364c4b70ed9 0xdca36dc319062a)) (q (w 0x1b6c4be81ed062e 0xfe42a2801883db 0x151400d46eb8772 0x13be277847c8ddb) (w 0x1bbe02a833d0b49 0x83437dc1c50465 0x1bbc05589508e43 0x1f2c02780ef01da))) (q (q (w 0x149411347418ff2 0x68c0c381b88ebf 0x1fac02787410ef7 0x183c2ac89430e42) (w 0x54430e86210c4a 0x1ed4122826b0d0a 0x1e0c3a487670e52 0x1f160c681c08f5b)) (q (w 0x14d44588485102e 0x13c1d188150af2 0x216c4a188190fd6 0x9ac34281510c42) (w 0x1ed43e4c245041a 0x1d243b387290f5a 0xcec2d247ad8f06 0x1dec4a847cd80aa)))))))) (q (q (q (q (q (q (q (w 0x213c07680ab0f9a 0xea43f58815009e 0x15644a188130e42 0x188431289550c1e) (w 0x9ac34281510c3a 0xe3c12287f90f96 0x1e0c3d687b50f9b 0x1ca43b3881b0e92)) (q (w 0x12ec28147ad8f3a 0xcc4242872f0fa3 0x15e422385351162 0xf3c0ab893a8fab) (w 0x1cc43ea872d0fb3 0x215c2db85711212 0xa3c30e86230c4a 0x1c6c391820d04d6))) (q (q (w 0x14340be47dd8e32 0x68c0c381c7044e 0x1e5c390820d12a2 0x1243e187e70efa) (w 0x3a40778043009e 0x188442b860f0ab2 0x5f6148861d0c3e 0x13c14b890d01dd)) (q (w 0x5f60be826b0f2e 0x1cca3f0c0ad02a2 0x25423f2c7e10fba 0x8ca37dc20d0df6) (w 0x11402586fb038e 0x183c2ac80e901de 0x2b40a8861d0c42 0x1c5c106826b0d0a)))) (q (q (q (w 0x1d643b1875d0ec2 0x1dd2022c7e50eae 0x1143f2c2410496 0x216e18a82c0808b) (w 0x126c456c46b08d2 0x6140c6874f1257 0x24243a884990382 0x187431088571286)) (q (w 0x8fc135804f051e 0x1c5439b8743041a 0x11602287390e76 0x1f9439c823f0e75) (w 0x12143e887f09273 0x111c29a88b10662 0x1fd43f787f30af2 0x16dc1cf83a10d5e))) (q (q (w 0x1f460a882970c46 0x1c8a4bec3a10f2e 0x1f543968987873a 0x215c2db89090e62) (w 0x9ac147861d0c46 0x25f4399871b041a 0x1c641d0877c92fb 0xe843b0497d92fa)) (q (w 0x1d0a4c8c97d0e2e 0x1144c887150742 0xb3a022c7ad1272 0x16a2434c32310d2) (w 0x16cc170886900aa 0x264610687211212 0x26444c9c223037d 0x13c2ca80370192))))) (q (q (q (q (w 0x265627684e69323 0x121422383311322 0x17242e1860f10ae 0x2646056804f01de) (w 0x265e0d181870379 0x26443dc83cf1275 0x2b407785590cf2 0x26463d7804f0a6a)) (q (w 0x1bee3d587b10df5 0x15c157818b0055 0x18fc2fa89970df6 0x1c84484886905c2) (w 0x83405688570c1e 0x6fa015c037009e 0xc8c1578951034e 0x265c17082e3053a))) (q (q (w 0x1bee02785eb0c6a 0x140c4ccc9430d41 0xac13c84e69337 0xae19884850df6) (w 0x265237dc4ad0a05 0x3ac2e1899590ae 0x53c3dc84470056 0x13c4c88153028e)) (q (w 0xae05685350f5e 0xce44adc55912b5 0xf3c0a9884f1323 0x2b42bc87af0f72) (w 0x26560668994933b 0x3ac4cfc04f0f5d 0x265606689950b86 0x1efc056899d0056)))) (q (q (q (w 0x13b2015c7910e7a 0x1eea4d0c0eb0c06 0x68c4a849a38976 0x269e122873c934b) (w 0x1ee2015c02b0f22 0xe843d749a98af2 0x1c743bb875b0056 0x3e2015c7ad008a)) (q (w 0xecc14340458ba2 0x8d42b581c7050f 0x26ae10685250466 0x10e421b83c3082d) (w 0x25442c1833b0cd6 0x26ac20bc77b0192 0x3b405480af0192 0xea43a6815d02fa))) (q (q (w 0x15c446387210e96 0x183c44785591286 0x1874310862510ae 0x834135804f051e) (w 0x1b643a2873f0e86 0x24e41c787e10e76 0x1dee0ae89548cd7 0x1c824b9c50512e5)) (q (w 0xb544cb811104ea 0x45c1ad843900aa 0x176442585950cf2 0x17142e485590c1e) (w 0x1ebc027884f0b86 0x2b437487ab0f62 0xea43dc8153079e 0xe3c4ca838f0f6e)))))) (q (q (q (q (q (w 0x1e4439e87bf015a 0x105202ac791134e 0x69c4d241118cda 0x1eb4335805484eb) (w 0x1bbe02686ee85ab 0xabc023818b0b11 0x1bba02bc0b100ae 0x15c2c1859702aa)) (q (w 0x89c06880cf0346 0xea4395852b0452 0xe3c39187d90e5a 0x187c39286d50e3e) (w 0x183c39086250ae2 0x914147861d10ae 0x1c7402bc26b041a 0x1eb416a871b0e2a))) (q (q (w 0x24e43f040b18056 0x1ddc068c739071e 0xac3d680b10e32 0x10e416b835a8163) (w 0xea43b0876b079e 0x15c446380ef0ed2 0x189442b884b0ab2 0x1a1430e861f0c42)) (q (w 0x8341c7826b02a2 0x1d6c0aac717015a 0xac05887590e6e 0x6c35e402b8f5a) (w 0x14e429d84d70163 0xe8c48542458ac2 0x1fac16382d5809e 0x15ac0618405070a)))) (q (q (q (w 0x205440e852509da 0x204c12285790aea 0x215c4478639118e 0x984342861d0c42) (w 0x206c3a4820d04d6 0xe222c4c79d0e52 0x64061867f054a 0x164c26b84ed0036)) (q (w 0x9842b085390a76 0x10ca377c7f50d7b 0xf3c49487ad92da 0x2b43f687ef073e) (w 0x9d43af47d982a2 0x26563e987ff105e 0xa6c13a8973044d 0xf3c21c835b0642))) (q (q (w 0x3a40218049132a 0x1f624b9c0ad01de 0x231c31285710af2 0x2484106861d10ae) (w 0x9ac34286210ab2 0x1fd43ecc0ad02a2 0x156446389210dde 0x1a1430e862110ae)) (q (w 0x9ac10680ad02a2 0x6c00c866e932b 0x14e429d84d7132f 0x13c48549a58ac2) (w 0x10141c28743058e 0x13b42b5874b0186 0x215c4478639118e 0x149414a861d0c42))))) (q (q (q (q (w 0x1d343aa815d073e 0x9844d285790aea 0x83413589950ea6 0x6c00c88b8932b) (w 0x14e429d84d7134f 0x213c3cb49ad8ac2 0x9cc14a86210ab2 0x15e42ba87a10f52)) (q (w 0x2b40a88261135a 0x213e4ca873b0f4e 0x265600d80190d31 0x158429c853b09ae) (w 0x102c2fb80d2935f 0x3d407984a50396 0x15a42b581a70346 0x13b411382350466))) (q (q (w 0x187442b860f111e 0x1cb439a852511e2 0x9044d785790aea 0x1c54106826b04c2) (w 0x76442787330e36 0x3dc2c640f38b12 0x15a40fb84a50346 0x14941198227046a)) (q (w 0x15c440a881d07a2 0x15d442b860f111e 0x91430e86250af2 0x98412081510d0a) (w 0x206c3a4820d04d6 0x7643ce87cb0ff2 0x6c00c864083ef 0x158429c853b09ae)))) (q (q (q (w 0x156413080ad1242 0x9ac0a886850c42 0x91413089a4848b 0x15642b88972848b) (w 0x188431288571096 0x544342861d0c3e 0x9122c4c26b041a 0x14c44d642458a62)) (q (w 0x1fd2122c24504c2 0x17de31085591242 0x9040a8826b0522 0x9143a987a7015a) (w 0x26ba0fbc38f03ee 0x7dc39982610a62 0x9d411340f381e6 0x9e4292820d09da))) (q (q (w 0x242445381ba83ef 0xe7c4c88906848b 0x1f82427c153079e 0x241e33587d18fa2) (w 0x13b42b5896d1025 0x149442b888f118e 0x9ac14785930c3a 0x1e743c1820d047e)) (q (w 0x111c47481229323 0x22c426d8311063a 0x15841c4838705a6 0xa3c26f8874934b) (w 0xb44411823f0906 0x30c0d089a50f0a 0x231c48484ed044e 0x21d610682730a4a))))))) (q (q (q (q (q (q (w 0x48c458831d09b5 0xe1c1c180a105a6 0x21dc40f49b18ac2 0x102c48a87869367) (w 0x101422089b11366 0x181c30e86cd0ad6 0x9cc292887510ae 0x48405a80d490eb)) (q (w 0x26944d880a10282 0xc7448e49a584c6 0x22c43d184db12b2 0x8b428a81a90f4a) (w 0x3342b084ad118e 0x26c60c28844923b 0x16542e581c101d6 0x33448e86090c16))) (q (q (w 0x13c1d089a50f3e 0x9cc24288750f2e 0x14e42c985350a4a 0x21d64c882630a6e) (w 0x29430788910241 0xe8c147817d0c3a 0x20543f5823f02ba 0x2246135820d0f06)) (q (w 0xa3c11a86110c3d 0x1ac43c3491d847e 0x14c0f049918efa 0x3c430f81230bfa) (w 0x269611f891d051e 0x1264470892f0381 0x24544c8492f809e 0x21441768183030a)))) (q (q (q (w 0x29405a81d500c6 0x48c03d80710da6 0x23a4210856b0242 0x14e429d8387080a) (w 0x260c0be41d584c6 0x8fc48e815d01e2 0x1fb43c2881f0742 0x89c06181a103aa)) (q (w 0x83413184ed118e 0x1e1a0eac52504d6 0x1bea474c91510ee 0x75427346fb8932) (w 0x187442b82631122 0x10520eac26b11d2 0x1240ac85a9067e 0x174c2e785ab0cd2))) (q (q (w 0xecc09180f900a6 0xc9c081891d01e2 0xb8c1aa84389307 0x13c24c83391242) (w 0x15c43cb8991873e 0x188431285590c72 0x57413989b3852a 0x1e744dac7a10f52)) (q (w 0x21d42bc857503aa 0x1cbc0c689a483ab 0x21d62b088b1095a 0x26407c88bd01a5) (w 0x2474099840b0812 0x1cd429284ed0ad6 0x1cb443a8575117b 0x16dc48487310faa))))) (q (q (q (q (w 0x18743118857111e 0x8341358263051e 0x40c38c871b047e 0x231c1c486fe8fab) (w 0x9ac147861d10ae 0x1b8c373823f041a 0x1f540ea803d0082 0x15a44c1856a83ab)) (q (w 0x245430e8623111e 0x18e42b889908dc7 0x188431285590fab 0x1e1c0ae88e90efa) (w 0x1b8c3c187850752 0x89c06280c9034e 0x83446384ed11fe 0x191a371c52504d6))) (q (q (w 0x23a243ac0190036 0x101443a83110886 0x187436689150ad6 0x149437188570c0e) (w 0x158429c853b0b26 0x3244c146e384d6 0x23fc2b4856b018a 0x834463852509da)) (q (w 0x260e135823f0e42 0x5744dbc9910fed 0x26424dcc81d105e 0x22443c389bb82ba) (w 0x15c44dc89830efa 0x183c44785590c72 0x1884311862510ae 0x15e42ba88e90c3a)))) (q (q (q (w 0x754131826b0dc6 0x4bc0c589aa83ab 0x247427689a50132 0x40c2b08593095a) (w 0x183c42b823f041a 0x9ac48a861d111e 0x15d445e872c8dc7 0x215c44786e30af2)) (q (w 0x1b5448a82630c3a 0x9ac0ea87190e3e 0x1e5a0eac103041a 0x4f422187a10d62) (w 0x63405280b50202 0xc743d181270246 0x14ec4d384d10622 0x1ac613185610a72))) (q (q (w 0x1b8e3d0815d1365 0x139a358c6b10af2 0x1e7438d86b104e6 0x4020eac1d50eea) (w 0x98c0938123016a 0x1d403e82f300c6 0xae01581d505d6 0x24e440a87d10e99)) (q (w 0x1fac3e4874083ab 0x1cfc4d546b18e92 0x1ac41cf87e08e83 0x18842ac862503aa) (w 0x187430789390e42 0x7560a8826b122a 0x19ac3e646b18882 0x32420287410d62)))))) (q (q (q (q (q (w 0x23fc2b581c7018a 0x24e4292823309da 0x223c3078857041a 0x1ac613589150c3a) (w 0x164a3e4c9910e85 0x1f343a446b18d62 0x25f40be47cd8cd6 0x544068817d815a)) (q (w 0x24e435887390f06 0x15c4be87dc8d63 0x1ac438c87290e2a 0x1ac649c802b003e) (w 0x31406481d50e81 0x8cc27688ff038e 0x223c30789390a4a 0x15e4474861d10ae))) (q (q (w 0x20720e3c26b041a 0x15d40e387550fb2 0x3444be41c78f9a 0x71c39c87830b12) (w 0x3462ba85791272 0xf440d181c91085 0x3d407b82270466 0x247442b860f0ae2)) (q (w 0x55c292861d0c4a 0x1cd402b891512fa 0x1b5439287150e5a 0x34438c87290e3e) (w 0x9ac35885790aea 0x24e4015801f041a 0x544335817c80af 0x1cec3ba879d0e36)))) (q (q (q (w 0x87202bc93900ae 0x98c05d8127005a 0x1622015c02b00ae 0xa0c1cf802d8ae6) (w 0x1fec3a3897b1002 0xcbc196807d00fe 0x14ec26b801080af 0x984068c5610a72)) (q (w 0xac02b817d81e6 0x110c141802c80af 0x1f403f87fb0e8e 0x5f4197832d0652) (w 0xb60158057071e 0x15e3fd87d90e8d 0x5f600485f90395 0x31403481a3094a))) (q (q (w 0x7dc11382330ad2 0x215c307888f09da 0x90434285250c3a 0x1f2c3fc8749103a) (w 0x1a6135820d0df2 0x156431c85710f91 0x57414a86210c4a 0x7c03487d90e9a)) (q (w 0x9ac0ec805701e6 0xb429885750af2 0x102c2de402d8056 0x15ac09980990346) (w 0x223c2768227046a 0x23c430e88570c1e 0x15d439687350a4a 0x90400f80d10af2))))) (q (q (q (q (w 0x1c9c38a826101e6 0x9ac016871f0daa 0x252a016c02b041a 0x15642b889730a16) (w 0x188431288571096 0x9cc14a861d0c3e 0x1e843d483cf073e 0x98406885790aea)) (q (w 0x1c6c0a880ad01e6 0xb439d879b0f3a 0x231c35e402d8056 0x110c00e4057841a) (w 0x15ac198815d080a 0x18743668503052a 0x182442b86070b6e 0x6400d805700d3))) (q (q (w 0xa5202bc52504d6 0xe0c0ae87fd12a6 0x15c196832b1302 0x9ac1068535090a) (w 0x108403d84f280af 0x6841d4838d0906 0x89c061867f0ce2 0x83427688c71212)) (q (w 0x125403482a50a4a 0x9ac00c801b0cce 0x30c4c540698a4a 0x187442b84ed118e) (w 0x110c400815d052a 0x83419683290656 0x1a402b40f384d6 0x135c26980f301a2)))) (q (q (q (w 0x14e429d8593095a 0xe1202bc5610a6e 0x15ac4858405058e 0x13c1d1888f0c72) (w 0xa543f5861d0c42 0x1a640a881302ba 0x3ce2bc8387103d 0x22820e3c49712fd)) (q (w 0x26443f641d5866e 0x1014079815d070e 0x156431c85710ad6 0x18743108625111e) (w 0xd6c1d6841481e7 0x18dc447884b0ad6 0xabc33682df0c6a 0x36c0fb85ab10d2))) (q (q (w 0xe8424c838d82b2 0x1ffc3f78295009e 0x23fc48488c70fa6 0x89c0d384ed0192) (w 0x21dc106826b0a4a 0x13b4061806901e6 0x83446385790a4a 0x15c44db406984d6)) (q (w 0x188431285590c72 0x2074417815d052a 0x15d42bc826b00d2 0x3ce43b881480d3) (w 0x38c24a82bb06b5 0x6e40dd804f01ca 0x72c00081a302ea 0xb941d683b30472))))))))) (q (q (q (q (q (q (q (q (w 0xcd41714001841a 0xb3402784990552 0xe541a280cd06fe 0x18cc00084150c92) (w 0x16bc31585f90cda 0x5642cc806d0b56 0x139427082950292 0x9ac38087d309d2)) (q (w 0x3a20bac3270a4a 0xaee07c8097018a 0x15a42b5887702e9 0x20ba0bac26b0a4a) (w 0x1b34079817510ee 0x16542d985e30c3a 0x215c30386111096 0x9ac30286090c16))) (q (q (w 0x15d42bc81d900d2 0x2ec09340698a62 0x1a402b40f380be 0x3444d7405784ca) (w 0x102c1c3872a80d3 0x15e4396856b080a 0x140a0bac5750e6a 0x126419c81cb0946)) (q (w 0x34c04c87230472 0x11c15782e285cb 0xdec16684990672 0x33c1c8840b0b06) (w 0x16fc31982e5068a 0x16ac2d785970bf2 0xa540af814d00da 0x184c2dc85e30b6e)))) (q (q (q (w 0x1b4c36886cf10a2 0x30c0d381a302ea 0x76448484ed044e 0x1b5438f826b041a) (w 0x14942bc872d0e4a 0x1c8a067c5750e6a 0x484052835b0552 0x5d4050838682eb)) (q (w 0x10a42d786490e56 0x101420584090856 0x57c0a684e909c2 0x1b3414a85690ad6) (w 0x215c303884b0c3a 0x9ac13280cf0c0a 0x1cb439286d50e3e 0x15d439a85250af2))) (q (q (w 0x99439380690a62 0x26d202bc0570e52 0x26b2034c5790aea 0x1c6c03480a181a2) (w 0x99402b879b0f3a 0x1cca015c02b005a 0x9ac42b861d10ee 0x126415482e2805b)) (q (w 0x3341bf82cd009e 0x10543248395068a 0x17e433686330002 0x1b42d585af0c56) (w 0xa540a481590b32 0xcc427484e509c2 0x1014016882d087e 0x1c3429285690ad6))))) (q (q (q (q (w 0x9ac399880b0fbe 0x1654302884b0c22 0x182c2f186090b66 0x181c36688570c3a) (w 0x15dc43b882c8003 0x215c30e80011076 0x1722000c26b0e66 0x10942bd40578b66)) (q (w 0xe32067c56300d3 0x13c064852504d6 0x25ac2b541758742 0x5d414a861d111e) (w 0x69c3fa80cf0932 0x149427682270186 0x209440587df0e1a 0x9ac1068909118e))) (q (q (w 0xb964c887f4819f 0x18942ac86390ae2 0xe360ae82950c42 0x20ec2bb8391905a) (w 0x9ac3998001019e 0x1a12000c53103b2 0x1d4c0a880ad0bee 0x20b42028440819f)) (q (w 0x9ac292802d0ad6 0x2092214c6070d9a 0x1104202841d0d5a 0x10a441d8877105a) (w 0x182c42b85e30c3a 0xa52214c26b0e66 0x69c0ba842b8c4e 0x231c29284ed044e)))) (q (q (q (w 0x5d6135820d1212 0x10140ba841d1075 0xab449e882d0882 0x14d445884851066) (w 0x1bbc41b804f0742 0x10a44638909104a 0x203440587df0e1a 0x4135820d0e66)) (q (w 0x17403081b282eb 0x10140528443024e 0x334356804f01d6 0x20b41d488250fea) (w 0x182c2e585e3005a 0xe3c12f87331036 0x126c0cd846a805b 0x10a615382ad1066))) (q (q (w 0x162602784991279 0xea43fa882d0852 0x231c4848825106e 0x1ccc0ba838f005a) (w 0x206c000826b041a 0x206c067825f01e6 0x7da000c26b0e66 0xb92016c9ab00ce)) (q (w 0x18e42ac881b02ba 0x245431285710c42 0x175433940cf84d6 0x3241d980f9082a) (w 0x13b448e856b018a 0x20b42bb883b0a4a 0x215c463888f019e 0x9ac10689150c3a)))))) (q (q (q (q (q (w 0x1fd425d88e0819f 0x33c4588833031a 0x20dc30f88c11036 0x245430e88571212) (w 0x40c399826b041a 0x2bc0168416819f 0x57407680ef018a 0xea43fa882d009e)) (q (w 0x206c08180cf071e 0x223c40587df0e1a 0x15c431089430ab2 0x183c11f87210c4a) (w 0x187442b88c7104a 0x1ccc135820d122a 0xb44838752805b 0x1e9c000878d047e))) (q (q (w 0x6015881b0e66 0x15a2015c79b0141 0x69c274822710fa 0x18542d3402d8a4a) (w 0x54c0a5815b04aa 0xcfc1e584388143 0x102427085ab0b0e 0x1b342b58569081e)) (q (w 0x33e30586070ae2 0x3ce07780571215 0x160c02180af0f5e 0x89c16780c50346) (w 0x33c463890909da 0x1ba430b86190c62 0x14941cf87b10f56 0x9520bac20d005a)))) (q (q (q (w 0x1ba40508175133a 0xb44d4839f0f62 0x28610685750f82 0x15a41d984a50005) (w 0x1b3411a82330ad6 0xe30286070c22 0x8d42b583b301f1 0x242c31a860f111e)) (q (w 0xb3c06280df0f5e 0xc463890909da 0x16bc2e985f90c66 0x52c0ad85ab00da) (w 0x14943d886e902a6 0xaea001c20d005a 0x8d42b581310766 0x18442e586cd0ba6))) (q (q (w 0x18143058607019e 0x33e292839f041a 0x7dc43480af01e5 0x13c27680c9073e) (w 0x8d4029898481e7 0x170c2e4860f0b52 0x8d4308808c82eb 0x48409380f100a6)) (q (w 0x3cc0ba8921014a 0x24243d7804f0672 0x1ba439e80cf118e 0x83401687b10f56) (w 0x1f040508003133a 0xe4d48575073e 0x1ecc068801b0d65 0x14ec2b084d7099e))))) (q (q (q (q (w 0x1ed2046c26100a7 0x764130808d0006 0xc2ba88d88007 0x12643d74003811a) (w 0x19242608503011b 0x15a4204842d09c2 0x181c2db86cd0ad6 0x2863d887ab0c12)) (q (w 0x704067c5f50c7d 0x62c3d784991216 0x13b40fb886901be 0x16bc05088c71212) (w 0x1eac374814b02b6 0x83401685250f62 0x15c44c887ae8143 0x182430585b30b96))) (q (q (w 0x2bc270884282eb 0x24842b483c30796 0x19ec2e486cf0872 0x140a12ac339073e) (w 0x16dc2d481c103b6 0xce407982550b2a 0x68c3d7804f0932 0x24242768227018a)) (q (w 0x284079c175118e 0xe7c3e08525005a 0x1ba43d587b10eee 0x8344d485750f6a) (w 0x64008869282eb 0x2842c941db8036 0x83401680f28143 0x14943d887ab0dd2)))) (q (q (q (w 0x1ddc3da839f0142 0x2863da84e702ea 0x98c3d786fb0ac1 0x110422180550662) (w 0x16dc366856b080a 0x1ddc29286090c0e 0x140c442856a80ab 0x11044d18331080a)) (q (w 0xea424c88b1088e 0x24243db87af0f7a 0x1ddc3da8055118e 0x1ee40ba820d0a4a) (w 0xc3da84e70142 0x1562ba87c08007 0xe00182790b26 0x21d2050c34906b9))) (q (q (w 0x31404d40f38022 0x10c0de409b8692 0x4001871c82eb 0x13c24c81c08007) (w 0x1240ad80ee84ab 0x102420788a08577 0x72c07c823885cb 0x1b42d585f90ba6)) (q (w 0x72e1d0879680db 0x1e4220bc011134d 0x1b32001c0010006 0xab449344298c72) (w 0x112423b442d892e 0x16a631c86a08983 0x14a40d4848b0981 0xd0c31485dc8983))))))) (q (q (q (q (q (q (w 0xeb4024812d02c6 0xd7407580e90d5a 0x182c42585cb0bc6 0x3341a283950c0a) (w 0x400187be82c7 0x148427285688003 0x16f629188d48007 0x11f415382c705b5)) (q (w 0x140425684df08ce 0x16fe2d985b70a06 0x9b414786c70005 0x12b426f84fa8bbb) (w 0xf0c1e586488bef 0x159c32d837a8bf3 0x120410484f286f7 0x15644dd44f388fa))) (q (q (w 0x18942b886210c72 0x185e24d84688c2b 0x18a6410818d0f09 0x1f52315c5710d4d) (w 0x1aa435086a70b36 0x170a335c3390a02 0xe7c494837d0322 0x185414a4673868a)) (q (w 0x5443a646b182ba 0x63422d46b382ba 0x1bbe13685bc8d7b 0x1bee01b803501d5) (w 0x10b2390c011132d 0x23843d7442d8742 0x76e3d981da8e83 0x2c23e4c26d0d09)))) (q (q (q (w 0x221427d40b18022 0x1ec038820a8f9b 0x9f613e856a80f7 0x1f4627084af09f5) (w 0x1f56257844b08b5 0x1f6627285210acd 0xa5a3eec49912dd 0xa30ac15d0c2a)) (q (w 0x6432f47e184da 0x174a43ac0110036 0xecc07c81ad0bce 0x31406481fb02f2) (w 0x8d43f0856b0ad2 0x223c27682270466 0xa4430e88570c1e 0x179e292826b041a))) (q (q (w 0x1494066840b0ce5 0x129404382e48ce7 0x45c1e8843903f6 0x89c119856b0ad2) (w 0x183c44785d90ae2 0x187430f862510ae 0x90405683cf0d0a 0x5741cf826b041a)) (q (w 0x180c49440878a4a 0x134c4a4411789da 0x137c23f43d18336 0xb6c214856a8bb3) (w 0xe241c382c7080a 0x1d8419c82ad0926 0x19cc08b87690186 0x1c5c292839f04d6))))) (q (q (q (q (w 0x3fc29c8018822f 0x2344030805f0cbe 0x98c3b28121024e 0x3fc052811681ff) (w 0x14c43ab83d10eda 0x21c39b85e7047e 0x1d6c3b5877302ba 0x1b743b185790aea)) (q (w 0x21d207fc7170eba 0x4f421141178eca 0x111c22181230752 0x14ec08b830f063a) (w 0x1cdc13185610a72 0x4f60ae81510ed6 0x135c3ab823f0bcd 0x158429c853b022e))) (q (q (w 0x1daa187c73704c6 0x15ac2028441010e 0x554342861d111e 0x158c292813d061e) (w 0x1c5c3ae86dd0ec6 0x1d6c273826b01fe 0x43ac87670ee2 0x1184159863a8003)) (q (w 0x13a42b440878faa 0x9f209ec27b01ff 0xa842fd4155881e 0xc942b3427b853e) (w 0x4b42b542b3864e 0x4cc13e412b8256 0xd1c1d6835c84fb 0xf460ac8294861f)))) (q (q (q (w 0x108e2bf86690829 0x10a614f829b06bd 0xf762c3866507b9 0x19961ae830706bd) (w 0xa40e046738c76 0x98c39c40298086 0xc041ad487584c2 0xc9c28048918606)) (q (w 0x98c39e48bd8642 0xdc01a80ec91ab 0x23fe1e1843291d3 0x245213dc20d04f5) (w 0x138c321490784da 0x138e2bf85830b4e 0x247605a80bb0d31 0x8e0dd8023037d))) (q (q (w 0xc3c1ae866507b9 0x64c489801a861f 0x9040ab829087bb 0x6840c281ba9253) (w 0x14e429d8994927b 0x564077494b8e4e 0x2ec45c49538092 0x62422d496b816a)) (q (w 0xa0413f85a692e7 0x14e029877692fb 0x25fe29c853b03b5 0x14e439380111295) (w 0x2c24c0c53b1297 0x260e29d80b18ff6 0x6c00880190d45 0x16441a04985901a)))))) (q (q (q (q (q (w 0xd24054835e8b23 0x12bc22b86490b16 0x12e431d44af8972 0x8a2043c7d5010e) (w 0x24f423f427784ee 0x7040b981be9317 0x10c0c781c082e7 0x265e20e8572932b)) (q (w 0x267611382750451 0x268e0c381a30375 0x24624d2c0f90469 0x268c2c189198086) (w 0x45e29d81169347 0x200c3eb87051141 0x1b843bc88a0934f 0x10a445049a98efe))) (q (q (w 0x11344b946fb8df6 0xa7c14d835892e7 0xf5425e854c853f 0x17ec0bd82389357) (w 0x2d405d801c8473 0x4bc11a45fb8e9a 0xf6e32283da825f 0x19160a580c901d9)) (q (w 0x22824d6c159052d 0x22824d7c7010fa6 0xd624d9c7110fc6 0x83448449b5868e) (w 0xadc0c78926936f 0x22824dcc8c11096 0x160a4ddc6d90e7e 0x9da4dec643089a)))) (q (q (q (w 0x244213bc20d0192 0x112c22c4911841a 0x27061248870937f 0x85610a83490b61) (w 0x16c605d80b50d49 0x15aa4e1c2cf05c1 0x2d433849c5882a 0x1ffc4d749c78ea2)) (q (w 0x1afc328835a935f 0x272e12186569393 0x24244e6c87d0005 0x21924e7c20d04f2) (w 0x255a432c51d079a 0x18e435f4957873e 0xf3419c854d05c6 0x21f446349d18a3a))) (q (q (w 0x274e13c820d0b7a 0x125402782ad13a1 0x228a4e8c39f096e 0x228e1cf833f02b6) (w 0x194a4bac39512e9 0x16a417046538b66 0x27561908323117a 0xe7c1e689c90a99)) (q (w 0x2d410e49c98a3a 0xe5445f49d784be 0x1d4405d89c6917f 0x185c42d846a938f) (w 0x13c40d8800f02fe 0x182a278c48108fa 0x12fc47a485b8bc6 0x15dc1d4898893b3))))) (q (q (q (q (w 0x277624d84f093b7 0x277e05681511241 0x128c07c85d50c91 0x8d404c8233046a) (w 0x116428983588947 0x278e156849713c3 0x21ce1af887301d5 0x6c24f2c3a90a69)) (q (w 0x120423e81b18412 0x1af626286bc8413 0x272a4f3c1850371 0x159a4e5c51b096e) (w 0x1e5a4f4c5230816 0x18543cb49eb93a2 0x27ae4f5879c93db 0x24824f7c5590cf1))) (q (q (w 0x1e5c422833912b6 0x1dd44f587a30336 0x5744f6823d049a 0x21163ce839f079a) (w 0x1ea413985250ad5 0x223c356879f083a 0x6fa4adc4050322 0x1e9402789eb8352)) (q (w 0x12dc3d1849b0f2e 0x256c2f5869d0a06 0x14cc22084470662 0x138a4f6c4850a5e) (w 0xcf406380cb034a 0x11dc23982af0552 0x1a5416f82e112e2 0xe84027863f0cc2)))) (q (q (q (w 0x224c27d40cb8592 0x27b43d041a58a9e 0x1c6c3c8879d108a 0x1a5644085568553) (w 0x15fa422c41d0705 0x23f24f6c20f0422 0xdba4f8c18d0976 0xb0a4f9c3710626)) (q (w 0x27d61b6836f0062 0x3524fbc5b50c11 0x1eb407449f9826e 0x1efa3d6c5cb0ae2) (w 0x62425749fb93be 0x11bc24e44af88b2 0x27fe2e589fa93fb 0xf1c289818f095d))) (q (q (w 0x2b41ad835f085a 0x10b615683a10a3e 0x10b432a859b13f5 0x1c343fa89ff0d16) (w 0x10b6242880b0fbe 0x126c41b848513d5 0x10b441987f5009e 0x113c065442d8be6)) (q (w 0x25c41e382af018e 0xb244ba88bf0cca 0xe840568527068a 0x212c2e181910b36) (w 0x27fc21640c78b8a 0x1ab2065c7710fea 0x3ba1e3c8c710b6 0x2314230442d8ab2)))))))) (q (q (q (q (q (q (q (w 0x147c15684971246 0x12be1d38382889f 0xa4c332c8610a9d 0x16dc311485b897e) (w 0x25d61498503118b 0x14143cf897711d9 0xfdc20b49eb8a12 0x14ec15e841693f7)) (q (w 0x27fe3cd853906e6 0xfdc500c539082d 0x1e6c4ff83e51407 0x25164a2829693ff) (w 0x1e5c0ae804f0922 0x188414b4a058e36 0x1e5c0a882551286 0x6141d5889d0e76))) (q (q (w 0x10cc4b689ea940f 0xe8c027879501da 0xdbc15e83c10f2e 0x27ae3d0879b06e2) (w 0x281416882090f49 0x15c44f58533074e 0x188431281910ab2 0x1e840ae82970c3a)) (q (w 0x1e4438d824d140e 0x1d643ba89ff0f4e 0x1b9c0c2819b032e 0x6a424087a493d7) (w 0x215c11589ff8342 0x1d6402780ed0b86 0xe3c28585050a66 0x1b9c168879702ba)))) (q (q (q (w 0x1c6c1d3879f019a 0x281e1b88a058f22 0x8a413987950f51 0x1e6c07685c310ae) (w 0x22c2504c50b0a0a 0x15743ca8a0b8af6 0x3343cf838905a6 0x1e6c1b78a090186)) (q (w 0xaf410e879102ba 0x281c3cb804f0746 0x1e84502871b0eb2 0x6fa2aec6e713d6) (w 0x1e940d488891092 0x13342348617090a 0xf7c133873b082e 0x1e6c1b78895113a))) (q (q (w 0xaf411e87910756 0x1d6410e8797009e 0x1e564f5855d0e36 0x11b413384cd082d) (w 0xdd41f783df07d6 0xeac10e879503f2 0x99e3cd89eb0aba 0x1e6c26584d1082d)) (q (w 0x1e5600680d48abb 0x164c4bb887f0f21 0x146c3d388950a6e 0x1e7c38d82670f46) (w 0x25dc43f4849874e 0x1e9c2ba87910f52 0x1c6c13387a30a36 0x225442483a70f3e))))) (q (q (q (q (w 0x99c3d1851b0f4e 0x19ee2d9867a9093 0x5741d182e30872 0x1d643c8871b009e) (w 0xe8c2c4487f8672 0xf04249887e8b13 0x1e843cb884906de 0x1e8c28d87a7112a)) (q (w 0xdca424c2a704ce 0x1e9c3cd857d1406 0x212413387a30a36 0x10e4315850284cf) (w 0x18ae3e689e88afb 0x21260e0893501d9 0x1e5a43fc497009e 0xfc42b04895809e))) (q (q (w 0x14ec29c855d082e 0x188414649778f36 0x277c0a8890e93d7 0x1c6c3ac890f84e6) (w 0x1e4411e84e70f2e 0x25dc501c2630e76 0x14743d38a058af2 0x99c3ce851f0f46)) (q (w 0x19ac27284e6940f 0xa52335c48f02ba 0x1e9a504c90910b2 0x99c3ce851d09ce) (w 0x1e4450386e2941b 0x2832133c2670f3a 0x1c6c3c8826704e6 0x54c07442678eb2)))) (q (q (q (w 0x1e6c1f289fa8dc7 0x157448d841693f7 0x281e3cd853b0a72 0x106c42b884d12c9) (w 0x9cc47885490c3a 0x1cec234824f0956 0x146c3d180bf032e 0x15dc3d387a90f22)) (q (w 0x1e843cf89e50af2 0xe841d1839b0f3a 0x1e5c133850b0a0a 0x172c44a80ea941b) (w 0x1e941688480912b 0x1b9c11581a10352 0x3343ac850b0a0a 0x22543054a0f8f3e))) (q (q (w 0x99c05280cd141e 0x22563cf8a0d0eb2 0x1e8c3d285bf0b91 0xce433584991242) (w 0x1e743cb815d0a3e 0x14d44f283a70f42 0x283e3ac8267014a 0x140414a8565086d)) (q (w 0x15642db86210cf2 0xce424c80ef0b92 0x1e5c2b2c15d009e 0x15e42ba87a10f52) (w 0x29444a8791141e 0x2256506875904ce 0x1e5c310804f0859 0x1e4412781511112)))))) (q (q (q (q (q (w 0x14743ce80bf0e76 0x99c05288950f4e 0x10b638d8a0d0eb2 0x22562b0853913f5) (w 0x1e5a506c21904cd 0x23c42e64a0f926e 0x99c12a89430c42 0x1cec3f287970eb2)) (q (w 0x634133871b017e 0x1f963c887590eea 0x225401584cf13f5 0x1e8c0cb8a0693f7) (w 0x1f9650689fb0fca 0xce41ce81570af9 0x19ac3c8457d879e 0x28344bb87a10e36))) (q (q (w 0x1e8c24d87a50f2e 0x1d643f2879d0a3e 0x19ae216852f085a 0x30c3f2c3890f3d) (w 0x3bc073838f0736 0x54444486210ab2 0x1cec0528791049e 0x99c38d804f017e)) (q (w 0x1e5c3ac851d0f3a 0x146c3d1849b05a6 0x10b4373866b0f4e 0x2e406088b8885b) (w 0x1e5a335c42d04ce 0x25ac39d87a1109e 0x19ac3ce8267085a 0x139a45cc71b0eb2)))) (q (q (q (w 0x1e5c11e8791121e 0x1e8c45c857912ee 0x1e7428e851f0f4e 0x1c6c4b5866b0e76) (w 0x99e1338759085a 0x185c0df81a90f49 0x24dc2e481850b2a 0x1264056815113be)) (q (w 0x1cea216c3a1009e 0x15e44bb842d04c6 0x23c2216c7910f2e 0x1c6a335c273128e) (w 0x119429a442d885a 0xeac1f68a0706da 0x10b43ac44658af2 0x105a216c4650f3a))) (q (q (w 0x158429d853907e2 0x277c3ac44658f36 0x2b445f86550b36 0xab413382630e76) (w 0x5440e58a0e9173 0x1cec38d818d015a 0x72e13187590eea 0x10b43d1879104c2)) (q (w 0xdba216c57908ca 0x243e1d583ed0432 0x15e4232842d0f3a 0x11962fa8254885b) (w 0x14e41b68315082d 0x10b4299879b0a76 0x277c38d493787da 0x1d624b5c7590b36))))) (q (q (q (q (w 0x1a34503c461031a 0x1dd43cb82ad12d6 0xf8439d8417099e 0x99c3cd83f107ea) (w 0x121421684ad0f22 0x25ae49b879d0f46 0x1dd42428267140d 0x28361398294940f)) (q (w 0x230450382ad0f2d 0x111c0a28a0d0c3e 0x139c29c84170622 0x15e43cd802b0a76) (w 0x14cc21684ad0f22 0x25ac49b879d0f46 0x1e8c0e5879092d7 0x9844b589370f3a))) (q (q (w 0x31c4ef41cb92d6 0x1e64131873b0e36 0x31e13386e50f26 0x1e7c063836d0f39) (w 0xb4c3cb875911e6 0x126c231855f0f4a 0x14cc0e589770aba 0x10b43c885790dce)) (q (w 0x37438d41cb890a 0x6442dc837f05be 0x256422c86830d16 0xd141338449055a) (w 0x12241c982c90a4e 0x1e44063875881bb 0x3743d1848d12ee 0x12b40e589e50f3e)))) (q (q (q (w 0x31e3cb842d0af2 0x1204104817f0439 0x1d640278873014a 0xe3c3cf834504ce) (w 0x14d416887970e36 0xab42bc89e50dce 0x33450287a31172 0x1c6c4f2879f0f22)) (q (w 0x15e406387a50f2e 0xeac29a40c78396 0x72c063879d01bb 0x180c07540c78af2) (w 0xff450041cb8456 0x118e3cd842d87d2 0x15842aec53b0ab9 0x10b42b0446388c6))) (q (q (w 0x1b344f4442d8f36 0x242a348c4730d22 0x13c28081bf08e2 0x1e5c3d283390746) (w 0xe7421c44718936 0xb9419f87971173 0x15a42b584e109d2 0x1874312888f0ae2)) (q (w 0x14940ab82ff052a 0x139c39d840104e6 0x158421683c10a76 0x1e8437287930f32) (w 0x10061a68791018e 0xf040c6802b0ee9 0x23043d189e311c2 0x1cec34f84631096))))))) (q (q (w 0x12642be839d0a06 0x31c3d082670672 0x1e5c20084ad0f22 0x17d412a871a8057) (w 0x1e5c19c85030d52 0x10063ba8495031a 0x12b4200855d0f45 0xac3ce89fb112a)) (w 0x15c0c70f42 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,990908478737612924),(1,210015244574782),(4,14942159955973048942596),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,1008895386771816544),(17,1333122667058085893),(20,10920940903933203914757),(21,9445872479811590897705),(22,571991240892342313),(31,15436464295),(34,14610226646838981910546),(40,9740205143287027277828),(41,9445872497403911209004),(42,141304223744064),(43,2695449),(52,141304291885153),(54,1924893726166234152310163292778313248894778260014661500934),(61,1450143),(67,65305546117986417163236324783140913188),(69,402911604345648235855822924093086857658374),(70,7046955049),(77,124824727046897269609758739),(80,102762974726248130400124947),(88,1053962173800874068),(99,139103321931834),(101,9298208420038216753177),(103,2695465),(104,77380587498742744551366789),(105,10256777031044749778962),(106,10604437650),(107,14362534034),(108,14362591383),(110,140753059455189),(121,8634058124478226202668),(127,1720444884563247151),(136,14757827656764711682078),(139,139103926059048),(149,1720444884563009567),(151,94902964506261946789781527),(156,1004400035360940166),(157,17247936584),(158,1720444884563222575),(170,14093884494344469569567),(177,423332202143578285781845620160614044475412),(181,15033704604),(183,13209264942486424920105),(185,1333122667058061320),(186,89464347758918368374235141),(187,10773348927049614794756),(190,2150098839976533167854894152990724),(192,584378427639960483573290868876),(200,3383639),(207,125355869642899),(210,4612208496464551018556),(213,1612345848116297775),(214,10847144907794660253730),(216,16040386722),(217,14027423888),(227,812119194395164532798566768648),(229,292180447484226824620203999240),(234,17614238560735380225211550519596810246),(235,11806353092076257116185),(237,128657491853376),(246,64382863906322723049390228),(251,6287861437478485036451390524882948),(252,1139534415078654100),(260,127558852591778),(266,126034870648897925466775571),(284,68627764251200739708836011750348578842),(290,31435871618510210149433380),(298,1333105624627839001),(307,12483207226),(314,193138594917351632440735694852),(315,1396180759630569497),(317,1860051525075230779),(318,14093884494341919203351),(322,17047216314),(323,1926992330709070757955680296026116),(332,89070240825411),(335,12544308438262711230531),(337,887298196832829572),(338,109412279795844),(340,576946557049323257460460830761),(345,210015244697679),(348,11953868503918762827780),(349,84628386437713650757304337),(352,116561924366468),(353,125358017388676),(354,125358554259588),(357,179226167279687),(358,179227241021511),(359,179227241136199),(360,14362927238),(361,15436669062),(362,12101501001654193168409),(370,21103644608692609047026881621257224198),(372,14942340130748496445506),(374,923326993851793540),(379,986377388634980484),(380,1058434982672908420),(382,128657491853447),(391,31058292597392628380069232249604641961585353654292),(416,12396644407632368042000),(417,12913288357932669026334),(421,103367511445551387431854150),(424,484618585038254266976980523600410250084373),(429,12544200349672429617172),(433,886458764233279465124794974249),(445,314472437348872304350456332358),(453,9408852906269715513494),(454,623959260079290904059842994201),(456,623989484220905449769526435865),(474,15827729804191410569242),(483,3468379745758382276633),(488,1441187619047415825),(493,2150173130585465956269840052797468),(494,4787228088294237852349361030455453),(509,1139529467276009620),(512,56221396778485904312844329),(515,842268249215500451),(522,12913153249393756520478),(523,8634058124478226317370),(524,13503584176538450182190),(528,1144037465621479582),(529,15952663001186538795149480332208685060),(532,12544308436063486500884),(533,4686004471159664918560),(551,2190750330402161762012256058769428),(552,19275996696640531701773557191911440404),(562,1950098773577596953),(568,500950148459618791725943741086155332198425),(593,28683185145746903294831835018555285862466996895767),(599,122060220833990),(608,1612345298226036777),(625,151100326310065394000640701755082638671876),(627,16979574869),(630,170432825614358),(631,1148547113166889158),(632,9408884439714383954118),(633,1144042963783704774),(652,15938518368219334066226),(662,16980418686),(684,3449113),(690,314466089676568000064422879252),(696,3514721),(703,14499438098204019703812),(704,1058441031329284259),(705,14647012050793696116740),(706,14794586003383372529668),(707,14794766178158820032578),(708,29319144656570032031342617),(709,15089733908562725355524),(710,2150158270771006118235230364327970),(711,129659803073003585993244677),(712,1947311891813782304172406491709446),(713,17181941886),(714,3481897),(715,14610172612439680614406),(716,14351918195407746891782),(717,3547417),(718,1860034479020982297),(719,3252489),(721,3219725),(722,15827666720806311919624),(723,14462598659850004201478),(724,3023177),(725,14794640053176776130566),(726,129660319644891343849947155),(727,15089787958356128956422),(728,954852191981707348),(729,3481929),(730,3481959),(731,3481969),(732,3514697),(734,1720444883154165822),(735,1052319159613538025705380118601),(736,3350807),(739,97019876021209605655961620),(741,3514649),(742,16979763326),(743,3219739),(746,3350811),(748,127558852329583),(749,3547421),(750,572013781887451195),(753,3514711),(755,314456417236930350764007850009),(759,208915598712892),(760,71334187369105191335133341),(762,3547433),(763,202326180470888),(764,123314344747336099095494722),(765,1008895386972848156),(766,3416365),(767,309516445619203629735683063820),(768,3547437),(769,2547993),(771,3449143),(774,3547447),(775,3383611),(776,3416379),(777,3547451),(778,29319587400945799063216153),(779,129757876101284),(781,113810326306948),(787,1445725307293909054),(788,8412679162495584509989),(789,4685968450061844881495),(790,3252549),(792,3252551),(796,3449161),(797,14499618272979467206722),(798,3318111),(800,89070240825416),(801,14610298737421724516418),(802,10330613578821796044808),(803,774708206148550700),(804,15053020595190753755202),(805,3800322046149255307296),(807,2695489),(808,3449173),(809,2793801),(811,37783211994024352758071321),(813,3137879),(815,89070240825384),(817,1144003375592931454),(818,1445724207648178236),(819,1026909785281298532),(821,4685936901222000115753),(823,729668911339962396),(824,1035916984536039526),(825,534980375342558108005023515616144156803092),(829,2892105),(830,2892097),(831,963859390498111574),(834,11806208975238712238105),(835,3449189),(836,115154464449364470646194244),(839,3023207),(840,2576158206762330919680455196991558),(841,89070240825408),(842,37783211994021603979001888),(844,89070240825368),(849,1134996176338190460),(850,954852191243370580),(853,71335294173751263376998563),(854,1540282755446382617),(855,3800322045598559969312),(856,29319587400945799197433881),(857,1008892082800304153),(858,463041867043928677747883294852),(859,66498779121444518171295876),(861,3121505),(862,881451091183166767883662762025),(867,3137857),(868,125352715067432),(877,130306423758996),(881,84628386437707053687554068),(885,8154420260562500034707),(886,981897982156169379),(887,14093884482798926438459),(893,254443782598804386995916655380211666936254822057410576),(912,8634058124478226071580),(928,13134568224771998744612),(943,1396185707634376742),(957,3579060199205389164569),(970,10604437637),(982,8701688575046879783168291394232340),(994,10920940921525658525704),(996,11806488200064876650521),(998,210563859578984),(1000,1657394489042206821),(1002,13134604256868827963428),(1004,210015244574814),(1006,1657384043010400297),(1008,1720444883556638779),(1010,7969885254833394073658),(1054,8301962670360853979270),(1055,837765198806908986),(1056,1004422576154566802),(1057,2150158270771006118228631549427716),(1058,1148541614534877382),(1059,12819316881),(1060,257518126052185780245493891080),(1061,3416405),(1062,1396198905532104754),(1063,3579051196402905620505),(1064,3547457),(1065,1582191371073917402547305542893572),(1066,163281839308832),(1067,3383607),(1068,2629943),(1069,37783211800350326991986720),(1070,3383655),(1071,3416445),(1072,3121473),(1073,37783211921949166332772384),(1074,37782510914149167978217497),(1075,129757943210157),(1076,30830781559934586322026502),(1077,1711489362825216108),(1078,108210298332288151586127894),(1079,117110606168221),(1080,14020088509750059696157),(1081,2352977417163207235203741757112328),(1082,139100904849436),(1083,1441205211435089945),(1084,13208395738412560998441),(1085,12986944727637813362713),(1086,3137847),(1087,250090486997087639511140343830),(1088,209461327659040),(1089,1139534415280119956),(1090,3137905),(1091,2892117),(1092,1441187618913230873),(1093,106390158035981836896362528),(1094,3137895),(1095,3383679),(1096,12544182333624384331796),(1097,3121521),(1099,226503757905980),(1100,170978420703292),(1101,9445872497405053149372),(1102,1013428677709635732),(1103,118761551200325),(1104,2150158270771006118235229424582662),(1105,12987070831176964055057),(1106,106389051208817216625811481),(1107,2548009),(1108,3837386673831293558792),(1109,3137889),(1110,1044961021859758212),(1111,1724914395572043808),(1112,140752992379096),(1113,4686004479955757940796),(1114,4685999976356130570300),(1115,1157541660923265108),(1116,106389051208815567358730272),(1117,954858789118541908),(1118,24696913999),(1119,102762974703728481855021076),(1120,3416421),(1121,228705667186768),(1122,3023169),(1123,1396163717401821209),(1124,1711436584656011309),(1125,1441187618913476640),(1126,139103792046253),(1127,103365704179860),(1128,139099832082580),(1129,209464213700688),(1130,139100905013276),(1131,12550389884),(1132,139642272211003),(1133,93469495549991),(1134,9298167914030587977789),(1135,9297996750854388424749),(1136,13134568224771998818340),(1137,3121493),(1138,1720444882952634419),(1139,99135754527523827993837585),(1140,1261056276323049479),(1141,1657384043480358929),(1142,103367511432038939215151129),(1143,3121463),(1144,175930383802428),(1146,4612208495364770758716),(1147,1031445275444158669),(1148,7600855791170697281670),(1149,4685968426419526008883),(1150,4280131070491999150116),(1151,106389051217826065685323808),(1152,209461327675452),(1153,4612208495362153365564),(1154,563013732344012859),(1155,1441221704109482029),(1156,1396172513494843433),(1157,99135496273106796059893768),(1158,2629913),(1159,139103322153149),(1160,1396180759630700585),(1161,71334187369106840803901597),(1162,1441187619047694381),(1163,1157564759190519904),(1164,10920940890739064381445),(1165,1062975420436684964),(1166,89070979162136),(1167,309520072064711166035361234964),(1168,84627943648301887787311124),(1169,102762421346446116274118676),(1170,841834289289466078668469641236),(1171,7221379649562506678158901750562836),(1172,11806353092076257107997),(1173,1040457422232387716),(1174,881448370804924730888380129353),(1175,32644723754743980299157529),(1176,11843246595068828188704),(1177,1062975419899478157),(1178,2433305),(1180,837764099160416317),(1181,12986944727638820331552),(1182,1333157309996400681),(1183,31434469665955660085592072),(1184,125906699264148),(1185,3449129),(1186,31434469656948460830851080),(1187,1445712109395918889),(1188,141303083737252),(1189,139102852317208),(1190,99139185693987378546917384),(1191,812120101421584147895967621145),(1192,193138595101796555179694358532),(1193,84628054292737532555853841),(1194,3210026235790549581849),(1195,102763306790157805840179220),(1197,1022606482755163003096511496217),(1198,26598766378484995591421960),(1199,102815948374164),(1200,1711436584052031539),(1201,14020088509750865002525),(1202,123709958054038),(1203,139652339056759),(1204,139653412798583),(1206,118761684983831),(1207,1657384043480358985),(1208,103367511405016791560798230),(1209,107598678076773038303813667),(1210,32644834412686027782586400),(1212,1396207701625126962),(1213,1153045214162182304),(1214,14462819353826145992710),(1215,16980213824),(1216,16980213784),(1217,1139539362813935700),(1218,1135035763589218428),(1219,53332287332376),(1220,77380661308244735987212448),(1221,89469292346623762891604009),(1222,108203214782563847118823462),(1223,108203546859985970909716518),(1224,7140220353779545622910211413245977),(1225,10920940900634669015048),(1226,10920940921525389959173),(1227,9445881514501254865086),(1228,3023145),(1229,163284725334096),(1230,51509978354137316664296981290180280324),(1231,35187123757065),(1232,38386641665447572564770824),(1233,8052849504587476586312412143173638),(1234,52177918696914125417981485187881730066),(1235,564532698138107373520033136656),(1236,425883413369146834369548369936),(1237,1711436585662849101),(1238,1441187618913198097),(1239,554629177676250378731163729936),(1240,12616769557),(1241,5152044032257279188555372718964752),(1242,102762974726249779869425732),(1243,1396172513494917161),(1244,1032473428561955796012945801221),(1245,3164318368661698062457567396986896),(1246,17614319712659435622169271163013873668),(1247,107598678076774687773073476),(1248,14020088509750059687965),(1249,6653437518339196809129379519602696),(1250,7748747065010186504901199152005150),(1251,1035916984737120284),(1252,37782916796572980635443220),(1253,4612140935320428830745),(1254,170982581788734),(1255,69825901060137),(1256,37782658542155949037395993),(1257,572010484828954649),(1258,468422745060352008),(1259,95118762942611),(1260,4612208493164136726573),(1261,1148541614803312800),(1262,1148544913942151366),(1263,84627943648315082530856985),(1264,59157542118928731860879056489618776132),(1265,59157542118928731750158057451490451497),(1266,140753059455191),(1267,1333156202162733064),(1269,1891547581784752160),(1270,1769950940862922756),(1271,2892057),(1272,522474188402171945),(1273,118761551667348),(1274,1026941675816788172),(1275,2941239),(1276,10805764242),(1278,15638233191),(1279,8560181065185925341223),(1281,1139514622056505402),(1284,3800322047248162955296),(1285,9372081023559512359128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462139,get4 s2462139 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462139 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5a216c15d0e35 0xa5c31185b70fba 0x31c3d084ad085a 0x11c2216c23d0f22) (w 0x250c31c85b7090a 0xaf4310862308ce 0x164c20b88f10e36 0x1e843cd853b0a72)) (q (w 0x10b411e8791018e 0x12ec200442d8056 0x10b43d182610eea 0x100601580c70f42) (w 0xaa216c3391171 0xae200879d1406 0x100619c84990a01 0x1d62231c67d0529))) (q (q (w 0xcc160402b8056 0x1576363887688e3 0xe64463851706f9 0xcfc0ea437d819a) (w 0x15f61f2836e83ab 0xb9443482ab05b5 0x168402c48958816 0x11c423348b98b32)) (q (w 0x19f421b44718c2e 0x15b4442840091e7 0x50404e80d4926f 0xdc24acc3890706) (w 0xa9c2b2896b814a 0x1ac42c483a30f3a 0x1e5c13987590e36 0xac2ba87a90a62)))) (q (q (q (w 0xae06387a10f22 0x11a2063c339086d 0xdd22b2c2c109a2 0x1e741d580bf07de) (w 0x8724bbc2a7055a 0x93414749e9830a 0x280630b87a293f7 0x1e9a32dc65b0701)) (q (w 0x228401584a10a9a 0x109c199833b08e6 0xe041708513081a 0x217c2d9834b06fe) (w 0x17142e4819110ba 0x1e640ae80ed0b86 0x149c13386e50f26 0x13c24882c9072e))) (q (q (w 0xd2e32d856a8667 0x10c21c0c487131d 0x23d2206c54d0d76 0xb8a213c4b70926) (w 0x243407644738ca6 0x138445044a18522 0x614500452789d2 0x194e258854e8b67)) (q (w 0x1e7c1e683a90f41 0x1e9c13388bf06b6 0x155a32dc38f0056 0x12dc281455791a6) (w 0x263e1e0836e91a7 0x9cc33584e511f5 0x280642f85ec8cd7 0x872501c0a501cd))))) (q (q (q (q (w 0x14cc3ba819b12b2 0xac3d3823d049a 0x1e842bb8996940b 0x1c6c502829702ba) (w 0x1e84299838a932f 0x9a411688770186 0x137c164879f132e 0x1274294847508ee)) (q (w 0x188423786e705a6 0x21740b787a91286 0x13c0df85eb10ae 0x1c6c24281a90f2e) (w 0x10741d483848717 0x265c26f84010f42 0x9a406180cd0f3e 0xe2c28a89090456))) (q (q (w 0x1884350816f0f52 0x17ac4a1885710ba 0x1274169804f037e 0x121438d86e70f2e) (w 0x5be0d4852908de 0x11141f7895b0f39 0x14bc299873b088e 0x93c0a287a10662)) (q (w 0xa3c14a88770a06 0x17ac4a186210d42 0x1e8c25b84850e36 0x1e9401587a70936) (w 0x2fc44e438b82de 0x2a41a4887288eb 0x15fc23a879d0742 0x14cc39d85a712ee)))) (q (q (q (w 0x9d412781490f42 0xf44147829510ee 0x99c37287930f32 0x26540b9802b0f4e) (w 0x6fc0d3849b0f46 0x1e5c02784850716 0x127638d816f0f4a 0x3b41e081450551)) (q (w 0x99c1a683a113c6 0x1e9c25b871b009e 0x93c2a742a98056 0x1e741d584750e76) (w 0xcf43d082750552 0x15642db85030672 0x188c42588c110be 0x265424e861f0c42))) (q (q (w 0x1e4c3cc838b037e 0x1e5c027848504ce 0x126c3d184b70e36 0x5bc3d2802b0f4e) (w 0x140c19e88a08553 0x188c42f85b70ca6 0x22241e483d90c3e 0xe2e0a8824f0d2a)) (q (w 0x3b21e4c3ab08e9 0xf662cd85f51326 0x57419c85030d52 0xb8a24ec04f0746) (w 0x22822d4c5030b52 0x1a344f189bf078a 0x3aa44ec2ad0caa 0x2654111857f0152)))))) (q (q (q (q (q (w 0x166c2fa81bf02e6 0xcd419e85a7113a 0x1e741d082ad0b52 0x1cec24e87a10792) (w 0xaa413782710716 0x1e5c3d1804f096e 0x12140b787a50936 0x99c37287930f32)) (q (w 0x5be38d802b0f4e 0xaa605480af0afd 0x56411185a701d6 0x17d41ec81bf02e6) (w 0xe2e138826f0b36 0xd741d883d701f5 0x13c207dc3490136 0xa43d182df058e))) (q (q (w 0x95407d857f031e 0x3ac2e185c90b2a 0x88c10f87a50552 0x1e9c13381a90346) (w 0x1ea4138834d0056 0xe2c32a863f04e6 0x1e4c372871b009e 0x1f92014c5cf0f32)) (q (w 0x196c45f80c3058e 0x2bc15780eb05be 0x14d207dc71b04ce 0x87e3d083a90aee) (w 0x3340ae82678f3e 0x1c6c02780eb1242 0x1e7c4c8821e86bb 0x87e38d80cd01b6)))) (q (q (q (w 0x8ac0ae852b04cd 0x27b41ae821f01da 0x17cc42b85cb01f6 0x5bc01481bf0bd6) (w 0x195431f82730f52 0x1c6c027838b0d02 0xa63cc87930dca 0x15dc2b9841d0f3d)) (q (w 0x12c426f84190592 0x140c28082e10f42 0x1a5c2d3833d1146 0x18fc34086a90052) (w 0x9cc13887a90716 0x1e4c3cc826904de 0x13c01587a70dca 0x229c11640298e36))) (q (q (w 0x99e4ff821f837e 0x1e7c168852b019a 0x1b9c2bb85350752 0x99a1aec71b009e) (w 0x15a2133c0cd05a2 0x13c62ec838b8f9a 0x1e8c3ba819b0c2d 0x13c425684b7097e)) (q (w 0x1e9c0d081a90f4a 0x2542278c5250056 0x3ec1e8820f09d2 0x16e431082270ad2) (w 0x215c447884b0b96 0x17ac2f685f31286 0x149427881bf043e 0x1ac43d0835d0f52))))) (q (q (q (q (w 0x5bc3c987990052 0x1e82014c71b009e 0x15ac43b840512ca 0x33444786210f3e) (w 0x87c2f589430186 0x253207dc71b037e 0x10ec368836d0b72 0xb1c202857b0ad6)) (q (w 0xe9c1c483870a6a 0x1c6c06180cd0f3e 0x26c21aec02b0f52 0xa3c0758255047a) (w 0x13c428859b0bea 0x13c62ec856887a3 0xd740d083d10da6 0x1ea407d81a90f4a))) (q (q (w 0x1c6c02780290f3a 0x99c3cf435d82de 0x1c6c0b7804f0dce 0x156405280ee84cf) (w 0x21dc153862106e2 0x15dc3d0815d0b12 0x99c1e8c3a70a6a 0x1c6c027816f06ba)) (q (w 0x1ea2133c0290f3a 0x14ac292879f07a2 0x1c6c027816f04ce 0x1dd2133c0290f3a) (w 0x12dc25f87a310ce 0x15dc3d0849d095a 0x5bc01587a70a6a 0x99c13987a90e36)))) (q (q (q (w 0x21242d987a486bb 0x33419984ad096e 0x1e843cf815d093a 0x9bc1ae83ab074e) (w 0x1e9c014879d04ce 0xa638d804f0056 0x5bc30e888f09e1 0x1cea133c2730a4a)) (q (w 0x99c147824f08ea 0x3ec0d081a90f4a 0x15dc3d4852504e6 0x1e743cf87a113ca) (w 0xe3c1d0839b0746 0x5bc01587a70052 0xa624c871b009e 0xae25981891085))) (q (q (w 0x5041b783b70841 0xe9c257838912b2 0x15ac455843281f7 0x99e28b837e82df) (w 0x16f4076859b0da5 0x27b42d3433382ba 0xf464f3821c86bb 0x11da014c0290f2d)) (q (w 0x18342da822b0a2a 0x108629486610cba 0x144c11589f708ed 0xb24210837f0a2e) (w 0xdfe29480cd0736 0x352210c18508d5 0x27bc076449d8282 0x69c0d1885289e3))))))) (q (q (q (q (q (q (w 0x16d630188c68b67 0xa5a014c0290f21 0xe9c1b745cf82ba 0xa601487588cb7) (w 0x1976084810f0871 0x10c2225c44b1379 0x144c22c44318672 0x97c437469786be)) (q (w 0x242446387308dcb 0x1d6618e89328dcf 0x81e10282070305 0x1e4e29e85471309) (w 0x1e5e02783a301dd 0x27d23ccc13511f1 0xdea3cfc3a507da 0xe5c20586910a26))) (q (q (w 0x1c821bdc2c90a46 0x230449346918e8e 0x124c280869f1096 0x23bc2a84721855a) (w 0x1d1e10682431212 0x1e5a3d1c3a51105 0x9e411747cd82ba 0x21f42de422f841a)) (q (w 0x148c0668279045e 0x1f9628e89c0845f 0x116a1c0c5210701 0x15aa429c449090e) (w 0x14944be85a7081e 0xdb405c82a290fb 0x15d43c7488386de 0x147448f489d8f1a)))) (q (q (q (w 0x199c05a874e9147 0x121c272862a917f 0x18ae25f854e890f 0x154a477c68f09f5) (w 0x54c1e984390d76 0x23e6124873c8d77 0xdc41b783130585 0x24ce07e80a2923f)) (q (w 0x2782496c51f1259 0x155435f86510d0e 0xe8c19c86ba8aab 0x57419c89748d77) (w 0x256e11e854e929b 0x22fe3a780bb117d 0x25d612e80fd0249 0xcee19d815f0871))) (q (q (w 0xdea4bbc2a708d5 0x21aa1bdc48d09ca 0x11cc1ac486b90be 0xb4602082d088e7) (w 0x13cc17884a908e1 0x56c44a447188fa 0x13e421c84e109d2 0x103c31c85b70ae2)) (q (w 0x103435f86c10d86 0xce41d184b70a9a 0x133c2b0440d8926 0x188414a489584ca) (w 0x6c00c866292fb 0x12441bf49919022 0x265e0a889549327 0x26f61ef83eb0035))))) (q (q (q (q (w 0x264a4dfc4ad0aa5 0x27063fb89938352 0x1b8a3a3c26b0e8d 0x3b2371c0cd0732) (w 0x17d40dd405780ae 0x9ac2da80e893c3 0x183428c45b5841a 0x10c1ae49e7918e)) (q (w 0x27d6075895306bb 0x26421aec04906b9 0x198a4c8c8110022 0x49c090805f01fa) (w 0x65435549f784ba 0xb4e02082d28d57 0x105a3c9c5450f25 0x1e0407944178f36))) (q (q (w 0x16c605f85b081e7 0x24b2434c03b10d1 0x133435544898912 0x26e108809a8d57) (w 0x1af2496c51d1355 0x9244b146bd8a36 0x26ee3a289ba9357 0xb924d9c80f1365)) (q (w 0x97c1ee42e5864a 0x278e28f89e287bb 0xdf21b1c52906c5 0xe42d9437d8a56) (w 0x27fe28d854e8b67 0x752213c51b084d 0xc9c29341d58642 0xb162b282c48a4f)))) (q (q (q (w 0x1a5a2b2c51d0a99 0xd41ae46978a3e 0x21e28f808686bb 0x138a2aac51d0aa9) (w 0xc9418744e3864e 0x14fc2a08416861f 0x2a404d44178a86 0x216e126885a8137)) (q (w 0x1762187c429061d 0x26c422f45d98342 0x147c32a868d06be 0x5043ca891e86bf) (w 0x6fa0a0c38312b2 0x180c116479590aa 0x125c3e2485581da 0x26c62a180288f8b))) (q (q (w 0x5242d94a0584d6 0x254407580ed0152 0x6fc17181a7067a 0x13c2e185eb0c6a) (w 0x4fc2b94a078742 0xe1c1c180d508f6 0x215c4638825083a 0x275c40d82ad140e)) (q (w 0x1fd440587df08ea 0x1dc43df84850e66 0x15dc29a849b1066 0x14fc4f98984941b) (w 0x30c0738541014a 0x20942ac841d070e 0x1a1440d89550c42 0x1d4c0a880cb0482)))))) (q (q (q (q (q (w 0x20cc0c78189141a 0x61445488370936 0x1dc40278535090a 0x9ac10687330fea) (w 0x281a065c7bf0aee 0x20cc0d18995055a 0x215c4ee821f0b2a 0x231c41b84990c12)) (q (w 0x202c3ef804f1326 0x14ac40d82d10fea 0x9ac3b88825019a 0x1efc4eec20d0e66) (w 0x32e06583a90756 0x26c2503c5b3043d 0x87a4eec34d13ba 0x14a40d483850186))) (q (q (w 0x1e32506c83705a6 0x1e9c12a87c50196 0xb7c31f85430bea 0x20cc1568845058e) (w 0x13c5028a0d0936 0x10741d484850ee2 0x1fd44ee83a113ca 0x27aa065c7bf0aee)) (q (w 0x26c441d49dd9286 0x27ae358827304d6 0x2544317833d1385 0x3b405782a9019a) (w 0x68c2ac863901de 0x1e5431081a9034e 0x126402783a1052a 0x2bc06d8a068f2b)))) (q (q (q (w 0x138418749c38152 0x142c28b88e50ad2 0x215c447884b044e 0x14940df85eb0bda) (w 0x63c4958832861f 0x8a2503c185003e 0x9d44f680eb0c06 0x3ac06682ce8c07)) (q (w 0x17cc31f85cb05be 0x20dc50382550bea 0x6a43fa8499009e 0x169c3198603055e) (w 0x270c18781a70b5e 0x1e540a4815902a2 0x32c41d82730a4a 0xd34405870d0fbe))) (q (q (w 0x20b424c804f0742 0x1fd2065c7f513d6 0x180e4a1830f84aa 0xf5c1a283931145) (w 0x189e31381d69147 0x15924e1c2731069 0x124076456590be 0x28605480a093d7)) (q (w 0x1d7a4dcc0af1371 0xdec3b9475f84f2 0x1f042bb87b8940f 0x283e282854e941b) (w 0x16e423084f705b9 0x7042f685f31182 0x11e0c780470562 0x1fc2508c4b708c1))))) (q (q (q (q (w 0xa22509c4950932 0x281c3b74207840e 0x281e3b587610ed2 0x1b9250ac4d50035) (w 0x3341a54a178326 0x1dbc38b840b0592 0xd2e3b587610ed2 0x286626b84cf0035)) (q (w 0x286e2a380610dd9 0x1db250ac4cd1429 0x109a50eca130926 0x135448d44278672) (w 0x28540f7491b832a 0x64c0f74195832a 0x20a4358876c943f 0x288639787f1102e))) (q (q (w 0x9740e88a1b143d 0x14542868226943f 0x206c06587328a1b 0x2864065c7710f7e) (w 0x288e2a38a17143e 0x17ca512c19303d1 0x6fc20283c5076a 0xe2c02789650a4e)) (q (w 0x208450987f11442 0x1c143eb80c9019a 0xed63978525102e 0x15a41e2812b0a4d) (w 0x1874366854d052a 0x181442b860710be 0x145c1da4a218a3a 0x3545108227045a)))) (q (q (q (w 0x8ec29282ff01e2 0x81c41a89c30dda 0x1ec10580830a86 0x60c25681a10402) (w 0x205c0c981e903de 0x65400b87d70e0a 0x9742a381d11436 0x10aa103ca23142e)) (q (w 0x8a1dac1290266 0xf144f6854d1402 0x13a41da85270b4e 0x10ae01b838b064e) (w 0xe841af85f5037d 0x1cd43fb82ad009e 0x3344e489c486bf 0x19b4341871f111e))) (q (q (w 0xa6c17385ab08b2 0xed4215832709d2 0x145c01b835f0716 0x125428d8227045a) (w 0xb9e28680a5096e 0xb9c287852506bd 0x1faa173c50d092a 0x3344a88869008e)) (q (w 0x8b42748729076a 0x20743fc85250716 0x146c23782e70f96 0x2072023c4b7092a) (w 0x13a416c82d70d2e 0x17842cf85ab00a2 0x37c09481610bbe 0xd242d64051806a)))))))) (q (q (q (q (q (q (q (w 0x1cd40a484e30422 0x2943f1881d078a 0xe3c21487ca8253 0xeb44d7843f0a4e) (w 0x13a42b5812b080a 0x14409487d10a4a 0x13ec14a842f006a 0x6fc01188bd0a06)) (q (w 0x16dc30e86cd0a9a 0x212c460885f0b2a 0x182430588570c0e 0x146c08180470c0a) (w 0x11e05284b7092a 0xe840df893501d5 0x230434b4051809e 0xab40df85ed1096))) (q (q (w 0x11a094c04f0742 0x2440c181270342 0x2894041817103ce 0xbfc18c831101e2) (w 0x1c414486ed0476 0x285c511820700e6 0x9742a381d11436 0x60c100820a808f)) (q (w 0x64c095c1e900e3 0x286c0e8825d008e 0x8b42888224808f 0x63c15b8a1082c3) (w 0x11a0f3c4950a36 0x151c37640478a86 0x8b6100803e844b 0xa263db89930f5d)))) (q (q (q (w 0x64c0f4822d0305 0x7a612e81d11436 0x8b628e851b102d 0x286c0ca82070f75) (w 0xb6612e854703a2 0xadc021858f0be5 0x1fda173c18f0046 0x16c173895100a2)) (q (w 0x203c40e85a70b46 0x150c39a87e30e22 0x11c139826f04e2 0x7640b88103092a) (w 0x60c0d08a1705fe 0x4ac4af80a50106 0x287c12e81d10326 0x286c11281e905b2))) (q (q (w 0x125409487ae808f 0x11c3da871d00a3 0x60c4af81a1014a 0x74450b84ad0326) (w 0x1142023c2d9143e 0x1d8450e82ad0742 0x288428682270a2e 0x150c3b9852504e6)) (q (w 0x29409587170106 0x60c4af84ad0342 0x1db43b3819303de 0x11c3ad875d0dba) (w 0x288c11282ff045a 0x74450d8195142e 0x2322023c25d0a8e 0x16e12689fb10c2))))) (q (q (q (q (w 0x248a041c3a905a1 0xfa400d4129910e 0x314115422587fa 0x199447842d98422) (w 0xd7e2b9881085cf 0x11f21dac26b082d 0xa0a214c32b065e 0xcbc2b9807f00fa)) (q (w 0xd7a215c543065a 0x1d7a1afc26904e6 0x6a40b04451841a 0x14460af85ae8a1b) (w 0x145e0f580bb0d69 0x24a22c7c19b12bd 0xbac1da459f84d6 0x168e1398626876b))) (q (q (w 0x10a2215c42b1021 0x231428045df8936 0x19960a280008bc3 0xd64336c8e30a99) (w 0x1a5e28e82ad096e 0x3b40d3841306b9 0x15640b088c70d5a 0x18841ca88570322)) (q (w 0xfbc14a87fb0c3a 0xcb4222843d028a 0x9cc3e3831f0652 0x264c4044329819a) (w 0xca429987e90852 0xca6393842b0f66 0xca43fe83a90705 0x1ac2194c32b065a)))) (q (q (q (w 0x1fec3f4872706be 0xcac196832f095e 0x6441be432f8f66 0xd7e43b861d10ae) (w 0x102c13984138e4e 0xcbc3fe87b30856 0x1fea194c3291002 0x25ec1d587e90f2a)) (q (w 0x1d4393816902a2 0x1f1c37a831f00fa 0xbcc17a83290d22 0x1ecc215827305d6) (w 0x1ff42058412863f 0x9cc18f8801065e 0x21e218fc7b30856 0x12fc0d284fb0d1e))) (q (q (w 0x27fa194c4e5091e 0xed4147861f10be 0x146c25b82e71022 0x257c4eb8516865f) (w 0x10a440488fd030a 0xcbc12786910a5e 0x12dc28d89050052 0xbd4175880509b2)) (q (w 0x82c37b82f300fa 0xc7c2a5807500fe 0x1ad40c144138f66 0x275c2c780bb0c36) (w 0x93c12186910052 0x1f403a82f505d6 0x1d60cd86f705e6 0x8440bb80090bc9)))))) (q (q (q (q (q (w 0x24240dd8023041e 0x187431088571286 0x19ac40883b5051e 0xfc24781a900ea) (w 0x104c22985df1012 0x1ecc3e386f500fe 0x14bc214400983b2 0x14f4014403f863e)) (q (w 0x202403ec9cf00eb 0x20342ba8811007e 0x1c9a004c31f0012 0x140c354885110ee) (w 0x12ec13987e90672 0x1e043d98805092a 0x20442bc88010012 0x204203fc31f0aea))) (q (q (w 0x202418f857500fa 0x216a03ec07f0bbe 0x154c281850b085e 0x215c42f85b71212) (w 0x200430e861f0c46 0x20441da8577051e 0x93425f848f0652 0x2403e880d0f02)) (q (w 0x201203fc7b3063e 0x1fc40485df065e 0x1e0403e880d049a 0x1d1a004c7b30012) (w 0xbac12f869107a6 0x243d982f305ea 0x1fa203ec03f1012 0x1f43c089d90672)))) (q (q (q (w 0x20242478009047a 0x1774408407d807e 0xc7c03e88010aee 0x2024004823d0f66) (w 0x1c9a03ec79b007e 0x12bc3fe823d132e 0x14743fd832b065a 0x1a443d9879b00fa)) (q (w 0xbcc17a800904be 0x574357407d85d6 0x177440885771002 0x1e6c03e87810e4e) (w 0x2411e87b3063e 0x204203ec03f1012 0xf4c27288010aee 0x217c2db855309f6))) (q (q (w 0x1c9a03fc61f0c46 0x1e0425f807f1112 0x1f412c82570d22 0xc7c17982f505d6) (w 0x123c004823d0f66 0xa03ec03f1012 0x55c136807f915e 0x1a4440088110f36)) (q (w 0x98c2bc857504b6 0xfc404807d101a 0xbac3d98009047a 0x2618f82f305ea) (w 0xfe08781090865 0x8aa03ec24f1111 0x17c092410f8b66 0x12f42a941778176))))) (q (q (q (q (w 0x26004876485d7 0x206a179c5e10529 0x261217ac8250cb6 0x206c3a983f907ce) (w 0xca632d8820863f 0xcae41683a91049 0x185a196c49508b5 0x126c3b6432f895a)) (q (w 0x104e1d087ee876b 0xdba214c66d12ad 0x31a215c36d0062 0xdd2074c0e912da) (w 0x14ac412442f854e 0x145e29587b688b7 0x20f22efc5290f79 0x2404045e18012))) (q (q (w 0x6e004801a8103 0x3422f2c0090dd5 0x2400c40d18012 0x4600480108033) (w 0x1e621eec00907b9 0x24511461b8012 0x65600481948cdb 0x2852347c0091379)) (q (w 0x2450c46af8012 0x81e00482068d63 0x11a0f4c00903d1 0x2411240478012) (w 0x89628289628013 0x17342ad836f1039 0x12741c146b589ce 0x5060a08388893b)))) (q (q (q (w 0xa4236ec52b1045 0x253a375c15d11e6 0x6fa376c2a70746 0xe6c41146f591b6) (w 0x14a436e46f78fe6 0x1c9e1fb81da8dbb 0x206a3a3c53f0031 0x20b23afc81d0aea)) (q (w 0x20ea3b2c5750aee 0x20a23b2c765122e 0x1d223c0c8350aee 0x10a23cac81507ea) (w 0x14a43b74429879a 0x6400d82a28f33 0x1e6e15f82bd05fa 0x64008801b0039))) (q (q (w 0x6400d867e8f67 0xa941c147c78022 0xe9434780110032 0x23c0b6468f87d6) (w 0x23e0908125026e 0x1fa61fc83e70031 0x1fee2a0879b08d5 0xdc23fec53f0f35)) (q (w 0xf7c347480192b2 0x201629287348d1f 0x1f02404c52512cd 0x14944b4480d8a4a) (w 0x20f633e82969023 0x16dc0dd85d90801 0x199a42dc4990b2a 0x21e600880190036))))))) (q (q (q (q (q (q (w 0x221e41d85231049 0x2602457c5251075 0x11b246dc56109ae 0x150400d48e3899a) (w 0xc423548f38a7e 0x1fdc29187ec922f 0x20742918812926b 0xfee05f83fa929f)) (q (w 0x1bba097c12f0945 0x11c2251c9290d8e 0x53421944718936 0x212c1a889228d8f) (w 0x1bf21a8c2ad1182 0x1bf601b803b12e2 0x1e124b3c5711275 0x209433f824d0332))) (q (q (w 0x258e127896292d3 0x25c60cb819d0d25 0x23fa219c28b0865 0x122c35e48ff8812) (w 0x137c2b646bd8892 0x26be205882292f7 0x1c9a4dec1c30305 0x4416043e587ca)) (q (w 0x249628f89248e4f 0x271648f803306e1 0x24aa4b8c9710439 0x824240800f02fe) (w 0x276611e828e801f 0x120423e817f0361 0x16142dd80b28363 0xd640c4818f0692)))) (q (q (q (w 0xab442583511246 0x161649685268167 0xb0a007c49b001d 0xe40b0402f805e) (w 0x25e423f45bb806e 0x5360a6851092f3 0x1474288c24f10c5 0x27fe00787ba90c7)) (q (w 0x10e2231c463018d 0x66410e40898112 0x28560d484509403 0x3a4c6c1a91319) (w 0x2640be4a1985a2 0xe7424b80b282fb 0x273444683629437 0xd8e272848f0006))) (q (q (w 0x89c0b0821101a5 0xb9432481a70b82 0x102419284b30986 0x278a069c40b081e) (w 0x153435f86510d0e 0x181433b833b01a6 0xf34139839d1436 0x18e447340d38a3a)) (q (w 0x15a219dc2950c42 0x61442944b38a4e 0x15c401f89228b83 0x1b2c368884b0166) (w 0xe7428e83cd0ad6 0x13cc2658616807f 0x1dd2059c49b0362 0x1e9a429c78d0486))))) (q (q (q (q (w 0x1442446c9fb120e 0x15aa288c15707a6 0x223c11488e792da 0x93c148492390ae) (w 0xc5426d49cd82ae 0x102c1cb843089b7 0x117428384608863 0x141e4b0890888bb)) (q (w 0x484030854707fd 0x9cc1b143ff823e 0x146c25b82e686c7 0x55c125829093c7) (w 0xc9c192856c9437 0x24ec33e82928adb 0x57e0af82948527 0x25ba33ec40f0d8d))) (q (q (w 0x23c2363c4930976 0x14742a886c510a2 0x10cc2b54a1f879a 0x185c39844338812) (w 0x288e20785269443 0x28961e583370871 0x190a513c04301dd 0xf5c43144eb89d6)) (q (w 0x28a63a686b310c7 0x288e2b48a230ad5 0x28ae1fe83e903b5 0x76a516c0c50b15) (w 0x8fc03a4a2f89ae 0x188c42d87229463 0x1cc424d8a31051e 0x8740cd871906c6)))) (q (q (q (w 0x55c149872290b7 0x216c11e82630e2a 0x230a149c7170e5a 0x1c8c28f833906a2) (w 0x1002461c72f092a 0xa3c33e84330a4e 0x19dc34f86cb02be 0x125428f83510c3e)) (q (w 0x230c25c872302bf 0x1c5c39786d50e3e 0xb12149c72d0526 0x1cc424d846b0062) (w 0x157c51042c586c6 0xb1610d82c486a3 0x1c8c22784b902bd 0x1b5438f82c50e5e))) (q (q (w 0x1c5c14980a50e5a 0xa4e1b1873082bf 0x57e396898702bd 0x149c4a1804d0381) (w 0xa54179840f0c42 0x14f4000814508c6 0x1b5438f854b0672 0x1cbc39184950e5a)) (q (w 0xf0c1e583c110b6 0x57c1e7871504c6 0x1cc2026c72d04e6 0x10ce0cb83631256) (w 0x102c17282cf0675 0x190c0a6863108c6 0x13a427284e10bf2 0xf2c19c82ad0e42)))))) (q (q (q (q (q (w 0x1cbc39184950786 0x29448e80bb0866 0x1b5438f8725009a 0x9cc0af83cf0e2a) (w 0x1cb438b89870e5a 0x5362ad8000809b 0x2672010c0211171 0xa6c511415f93da)) (q (w 0xe7c474835b1122 0x1884447884b0ab2 0x10e447f861d0c3e 0x142c03642e5873e) (w 0x13845118007053e 0x102419284e9144a 0x2a42b4816f081e 0x15c447482e5015a))) (q (q (w 0x183c447884b0ab2 0x187430f86210c4a 0xa40ae8295073e 0x24c414a416f8a7a) (w 0xe7c0ae829f867e 0x15c404480ee8677 0x22631086250ab2 0x197a0b7c33b02dd)) (q (w 0x1d5c02380b50176 0x834036433b8e6e 0x12cc2708005000e 0x5542b4813d11d2) (w 0x183c44785590ada 0xe7c43b861d0c42 0x2ec14c400782ba 0x1d219fc73f016a)))) (q (q (q (w 0xf0c1e583cf000e 0x1d82219c04d02de 0x113e07782bb0096 0x175410980f90471) (w 0x9ec2fc86430b06 0x2bc054834f06ae 0x183c1e183cb079e 0x15a4270844f0427)) (q (w 0x1874310888f0ab2 0x1940ae839f052a 0x25f2032c06700d6 0x57415d80678ab2) (w 0x10cc032807480d7 0x1d6139804d02de 0x10b444787c30965 0x23a430e829f0cfa))) (q (q (w 0x289447f86210ab2 0x57414a86250ae2 0x57c43e416f873e 0x57417242398ada) (w 0x782172c6250ae2 0xa7c21c88b909ee 0x17f430e80af0426 0x18842ac88e90c3e)) (q (w 0xa443128571144a 0x84e1cf815d047e 0x142e9850b1349 0x138429385ab0df6) (w 0x1403585e6800b 0x4f451284e10426 0x15b430f884b0c1e 0x1874447856902aa))))) (q (q (q (q (w 0x23fc310855911d2 0x8fc14886250ae2 0x14f4014815d073e 0x84e04482e4800b) (w 0x2b41e7834f9436 0x9cc0ae839f000a 0xd3a002c04d00ea 0xf3c056815d073e)) (q (w 0x17e4057808880eb 0x174c2ea85830b56 0x5e40e480f90ba2 0x314119823503f6) (w 0x23fc10684ed08a2 0x223c2b881550ad2 0x187431288570c1e 0x8f40ae839f0522))) (q (q (w 0x21d412d802904da 0x98c36c873f0e8a 0xe7c10986848113 0xf3c056826d02ba) (w 0x72612a87ee81f3 0xa540fdc6211286 0x58445381b88427 0x2a407180db0b66)) (q (w 0x69c1ae40db815e 0xd3e0dd81c1133a 0x72636985f50391 0xfa41fe85390f65) (w 0x186412982310002 0x152c2b484e90b56 0xd5e3a687010ffe 0x7241ab81fb051d)))) (q (q (q (w 0x84c0a281590292 0x26e40af41c98ed6 0x7ee2f585ed10ae 0x16bc1d982b50c91) (w 0x7dc11a856b06b6 0x223c425849f1222 0x187c3d988570c1e 0xf041f483fd0c3a)) (q (w 0x411f8915041a 0x52406d853d0f42 0x152c109814502b2 0x1d3438087d30ffe) (w 0x1340e484130ed6 0x84a0e4c273000a 0x1fba109c76b02a2 0xad631085591242))) (q (q (w 0xa341abc151015a 0x105431e85e887fb 0x84a0d6c0f7035a 0x13400281c904e6) (w 0x1361268864800b 0x1a8a0e4c0471239 0x125c01f42138176 0x163c397872301a6)) (q (w 0x1c640148047123a 0x1c7c50f824d0486 0x147428887150daa 0x9cc002803f8e66) (w 0x160c27540d38e2e 0x8e4108820f0ad2 0x8e64478857133a 0x1564209c0af144d))))))))) (q (q (q (q (q (q (q (q (w 0xe7c30e86210472 0x1a0442888768473 0x34c1c68770882b 0xf340b74433800a) (w 0x34e139834d01a6 0xd3406982730865 0x1ac172887681a7 0xfa219c39f02df)) (q (w 0xfe2a5871704e6 0x874052816f0675 0x13411e82430052 0x614139851110ca) (w 0xfc1cf83cd0a3a 0x84c3a9403f81a6 0x6dc4d18044809b 0x11443c68235018a))) (q (q (w 0x1d4c12f820d09da 0x250c30788570fbe 0x187444781550c42 0x116044823d03ae) (w 0x1a044c1290859 0x1e03283c30796 0x1c8a032c8ab018d 0xd34162872f0112)) (q (w 0x55c38b803f0e66 0x61410e80a5079e 0x24ac397408981a6 0x2ec3368719031a) (w 0x6141a6821d123a 0x1c541b1873101a6 0x4a638b803f0112 0x1c8c163839d05c1)))) (q (q (q (w 0x1384204848303aa 0x6840db81b509be 0x11440aa85690ad6 0x188442b888f0c72) (w 0x1cc438f86d50c3a 0x556106802d06c6 0x2435881d303dd 0x4004c11d07d2)) (q (w 0xa5448a81450e32 0x6141a6891d02aa 0x4a410e80290e66 0x34c0c280890e2a) (w 0x22638b803f04e6 0x448483510e5d 0x5ac1068857031a 0x98c014861d0e32))) (q (q (w 0x22412d89d904c2 0x6141a687330e2e 0x226139803f01a6 0x10cc1e5823910ed) (w 0x61410e80a500d6 0x105447f880b01a6 0x5741cf87df0e1a 0x14f401f808904e6)) (q (w 0x11440da80ee80d7 0x187431088570ab2 0x9cc06980a510ee 0x1ac014839f02ba) (w 0x34c0c2821d0112 0x1e3403a875280d7 0x1d612d825704b2 0x1d401480f90089))))) (q (q (q (q (w 0x15642b888e911fe 0x8f40eb86210c4a 0x9cc01f80d300d6 0x116044839f02ba) (w 0xe7c14f82e50529 0x14f43b8406b82ba 0x1a094c045007e 0x2942f3806b047e)) (q (w 0xa407c815d04e6 0x87402280890252 0x1cda003c0d3030a 0x1d4131802901f2) (w 0x2240228771000e 0x1532003c273007e 0xa5430f885f096e 0x17ec2c788290a3a))) (q (q (w 0x20b451480470206 0x1cb4139834d000a 0x5140038787000e 0x66400e80fd07fe) (w 0x40c02385fb043a 0x9cc4168a290f0e 0xd3400380050e5a 0x3f404780a2807f)) (q (w 0x1141e0803e808b 0x17ec10e8199003a 0x28a40818787008e 0x1cb41398005105a) (w 0x11a201fc34d000e 0x217c315406b832e 0x27ec12680758c3e 0x20b428e803f0113)))) (q (q (q (w 0x1c139834d000a 0x12941d9806c807f 0x15ac2b489ad0132 0x244413b8233046a) (w 0x183c447885109da 0x90c35c86c510ae 0x90c14740d3841a 0x4a609784ec81f3)) (q (w 0x3e430e88570c1e 0x15442a783d5078a 0x215c0d1845081f3 0x3e4069c6b901a6) (w 0x1c043ff80f9841a 0x28a4081851d0fa6 0xa4121872d04e6 0xd34002882d007e))) (q (q (w 0x8340944155800e 0x153c1ea83c50253 0x215c307885f0aa2 0x554446861d0c3e) (w 0x40c01f80290486 0x14416851d1452 0x9cc39687d30ffe 0x3e2002c34d000e)) (q (w 0x1ffc02380290486 0x14743c387d30e02 0x1cb41398a290206 0x7fc30d403f800e) (w 0x5dc09381ef03e2 0x15442a783c1095a 0x17c014824301a6 0xfc2fd801d12be)))))) (q (q (q (q (q (w 0x1474514810313ae 0x1cb438087030ffe 0x1e1c002818504e6 0xd5c14a403f800e) (w 0x9cc396874d0d66 0x19b42fd40d3800e 0xfc3c380d30206 0xd5c34240d3800e)) (q (w 0xad414a40f98e9a 0x17ec0048001028a 0x1cb401480f90206 0xd34002818504e6) (w 0x1c01f882d0f0e 0x61410e80d3014a 0x28b4324403f800a 0x154441583ad0a1a))) (q (q (w 0x223c42f86170ad6 0x12b425a84c910ae 0x27ec173861d0c3e 0x1c043ff851d049a) (w 0x9cc003872d0fa6 0x11442ec856881a7 0x1eca07cc857111e 0x185c26584d10a76)) (q (w 0x34c41683631056 0x20a40c3818b030a 0x1c002803f031a 0x97c514882c800b) (w 0x2854415403f84c2 0x5642d340d38c2e 0x12b410b80d282ab 0xa442b885f12b6)))) (q (q (q (w 0x96430e861f1052 0x147451489fb00b6 0x9cc002803f0f0e 0xff201fc0070e5a) (w 0x20b4131874d0d66 0x9cc002823d007e 0x20a2002c0070e5a 0x143b5403f855a)) (q (w 0x64c32f4005800e 0x1542003c7570332 0x93c43840d3878a 0x934315416b8a3a) (w 0x9b4120807e82df 0x5ae430816a80ff 0x218a0bbc24f1112 0x12c4ae418782a2))) (q (q (w 0x271c2c7404b82b2 0xa20c5c75103d2 0xf140c581298252 0x183c42f878b0aa2) (w 0x187c25e84bf10ae 0x23c417388310c3a 0x1f6c403851d13c6 0x151400c418b84e6)) (q (w 0x6de1f183f3036b 0x25d403085470369 0x19c40ffc1b703ab 0x7a44e3895f0332) (w 0x90c3c5802903d3 0x5dc3a8818b049a 0x62e00283630e62 0x84e15988851179))))) (q (q (q (q (w 0x85e024804f0b21 0x257c36485c10ed9 0x90c014833b1282 0x5bc3ab825f11e2) (w 0x1cdc42888c110be 0xc0c386d30d96 0x1dbc28e871704e6 0x13c0df418b8316)) (q (w 0x1dc41b188368473 0x262c30b418b8316 0x13d4397829f8936 0x153c26f84ad096e) (w 0x223c42f89430ad2 0xa3c30e861f0c42 0x6640ff8698856b 0xa4023891d12be))) (q (q (w 0x90c12787190e2a 0x9cc15ac2b5049a 0x1c5c28e818b000a 0x38c4488216858b) (w 0x11c2172c03501ca 0x2542c140838106 0x70433381a30086 0x257c0c281990376)) (q (w 0x1f5c3828047117e 0x1e2432181290e9e 0x12dc1e2829f0fae 0x154426f84f5095a) (w 0x5bc49686530a9e 0x223c42f89430ad2 0x187c31088570c1e 0x5dc28e828f0c3a)))) (q (q (q (w 0x5640af85a68087 0x17d414a89950292 0x1ae4362885710a2 0x31410882288253) (w 0x23040f389730b06 0x147430e861f10ae 0x5642d74351892a 0x19241a882950292)) (q (w 0x24b42a683c50c86 0x14743bc86e10252 0xa8422c4357892a 0xe4094829b8536) (w 0x140c0a482e5037e 0x194434385b7052a 0x1afc36088510bea 0x125400284250d8a))) (q (q (w 0x13841a88642879f 0xf3c2a683c5125a 0x125428e838b09d2 0x215c460829b0b76) (w 0x125428e861d0c3e 0x66407e82988537 0x11c19f895f0242 0xd401c821e8533)) (q (w 0x26ec14c8585006e 0xa540a2814902b2 0x15341e083c50536 0x13a41ab83cf125a) (w 0x147424a838b09c2 0x7fc333403782ee 0x11c45f895f0332 0xda14cc74f0f12))))))) (q (q (q (q (q (q (w 0x5dc0028299096e 0x85c0998160806f 0x24b40df8503006a 0x217c4a185b70ad6) (w 0x18843118857111e 0xe2c274861d0c3e 0x6fc1728502842f 0x1b042fa86510b6e)) (q (w 0xa9214dc6c50d7e 0x66c2c789d70176 0xf144d489bb040e 0x56414d892d0a9a) (w 0x68410b82950292 0x1384274847d08fe 0x14212838b09be 0x81e22981770a3a))) (q (q (w 0x135410bc0310581 0x66c2c7861708d6 0x126c1a6877d0537 0xa6c24c877c85cb) (w 0x81e1a6849b040e 0x1884172894304a9 0xc6c2a280f28537 0xa540a2811f0242)) (q (w 0x1ce42a380fd0536 0x66c019821b0c8e 0x119c30b806b030a 0xdc24d8207095a) (w 0x8f412682430052 0x5dc0c582730086 0x12b44334033858a 0x200c0b784ff0efe)))) (q (q (q (w 0x121424a885f0b6e 0xacc10986cb0d9e 0x14740198321064e 0x1d5c19d895e8067) (w 0x14743648902806f 0x185c0cd87568087 0x10c17384ad097e 0x1a021c2730a3a)) (q (w 0xa419d803703fe 0x10c12682430eae 0x1413981870e6e 0xce0c582c50066) (w 0x63c19e833509c5 0x1632021c8e10a06 0x26402184b90976 0x15ac0d1827d0766))) (q (q (w 0x13b411982350ad2 0x16dc3e884511222 0x215c307888f1182 0xa3c30e861f0c46) (w 0x17dc23f4043841a 0xcc399406b8c2e 0x15644ef87f48133 0x14544ce41778c42)) (q (w 0x215c156833d08b2 0x147c30f88c10c3a 0x140c3fa8187892a 0x188c2db880b0fbe) (w 0x18844a18495132a 0xcf447d899c83ff 0x13c15682e309ee 0x18e430e88570742))))) (q (q (q (q (w 0x18844a18495132a 0x2d40264207851e 0x1044321404d8ea6 0x26742d9858311ca) (w 0x1a8c0d18049012a 0x6140cc81bb0382 0x1e34336804d043a 0x9640ff84b90976)) (q (w 0x215c40587df0e1a 0x250c4ca861d111e 0x16dc24a87d10c42 0x7fe0bb87530c46) (w 0x15ac0d180c5050d 0x9dc22884ed046a 0x5dc0ff8029041a 0x1f7c3868495132a))) (q (q (w 0x1874447860f10ae 0x5de14786211286 0xb1c0c2897705bd 0xe8424c804f04aa) (w 0x20cc24d87f508e2 0x18844a1863902ee 0x264139834d051e 0xcc2b1818b0ee2)) (q (w 0x1e34336804c82ef 0x1d4c0c2818d043a 0x84e4ca834e809b 0x118428a82b71339) (w 0x9f624a851f065a 0x15a430c84e90b55 0x230413e84bb04a6 0x84c2f585ed111e)))) (q (q (q (w 0x1f7c3868231009a 0x84e24a823d1016 0x169c07081fb1329 0xa448884ed03ee) (w 0x202c3ef870d0426 0xec404340e1892a 0x169c1a480a10b5a 0x3940d385b313ea)) (q (w 0x36c0e081bb01be 0x172c0ac81490a3e 0xd82043c495132a 0x15fc1a4821508aa) (w 0x4f41e085a70552 0x62402680290002 0x16543668995010e 0x182c303884b1182))) (q (q (w 0x56407086050c12 0xd340a281510292 0x9cc40587df0e1a 0x147c0bb823d0132) (w 0x1360198771092a 0x101419583871049 0x13b42b588c70186 0x215c4478029041a)) (q (w 0x13414a861d03fe 0x1dc404c8273084a 0x24aa026c033000a 0x126c235821d0062) (w 0xc6c3c940319066 0x1a8c07e811f0242 0xc410d819d032e 0x185a043c7531066)))))) (q (q (q (q (q (w 0xfcc0cd8985099a 0x2234000878d07c6 0x5140a88753010e 0xc3a043c833052a) (w 0x250c0188771030a 0x8f402680870c42 0x141a6827302ee 0xc604c80330316)) (q (w 0xce3a881e90f15 0x1364ba80610369 0x6644af4087836e 0xcec04380068133) (w 0x151c39b8757006e 0x1c641fa88da810f 0x8f4120823f0e2a 0x9cc29e871b0086))) (q (q (w 0x1c7c39287230e5e 0x284c00285790daa 0xea445840438062 0x10c14980a19432) (w 0x140188579069a 0x20e04188b08087 0xb7c14e8207030d 0x18844dc863905c6)) (q (w 0xe8414789d50c3e 0x36e1568273009e 0x37e4ef890d0f91 0x3861f884d70ac1) (w 0x38429c853b0d21 0x7da072c23d1272 0x63c19e885704f6 0xa5449785a90c3a)))) (q (q (q (w 0x42b08145095a 0xa412080e507ea 0x152c1a689d50a7a 0xe8400280310af2) (w 0xab428f8273009e 0x208206dc0db047a 0x30c066840512ca 0x223c01484ed0ad6)) (q (w 0x23c430e853d10ae 0x21e208fc273000a 0xfd407088950a76 0x90411f874f0f12) (w 0x47c11e853d0052 0x14018857901b6 0x108a06dca130086 0x8d40d180c50766))) (q (q (w 0x1144276856b118e 0x14f4014820d04ee 0x183c4478943132a 0x23c430e862110ae) (w 0x14018842504e6 0x1bc43e18a130086 0x64320411f8fe2 0x158444a853b0d62)) (q (w 0x1df41fa80e101a2 0xa4120823f0e86 0x36c08f823d0a7a 0x34600280310af2) (w 0x37c06dc5dd0ea1 0x47e131825b0052 0x11b429c853b0e4d 0x5de269819b01c2))))) (q (q (q (q (w 0x4400d85dd0ce1 0x158429d84d10032 0x37c06d83f50a72 0x20c08f853d0052) (w 0x36e1a685630af2 0x158429d84d101e5 0x24e411f83f50a72 0x8f40bb853d0052)) (q (w 0x19ac3f940df8af2 0xd3406f808301b6 0x34406dc5790ac6 0x10e02180050062) (w 0xfd433240d18e2e 0x3ce2a587370bce 0x4f42b581790359 0x231c11982350fc2))) (q (q (w 0x183c447827708a2 0x3cc342861d10ae 0x344212834d041a 0x10c29e802904da) (w 0x45a068c0050062 0x1d5c1fa80e1112a 0x8f4120823f0e6e 0x15e429e802901a2)) (q (w 0x1602180050062 0x2492018c2e7106d 0x5240aa40438726 0x3ce1b1876881a3) (w 0xda08bc2430bb9 0x24040b7411f8336 0xbe18b802e82ab 0x8920b7c6b50b25)))) (q (q (q (w 0x146c5084177849e 0x62e1208996830f 0x128a0d6c48b1319 0x99400441b584da) (w 0x7a602389f68013 0x820fbc2a10895 0x9fc0164021810a 0x21629589e6805b)) (q (w 0x10320fdc3990665 0x14941a541ff8a36 0x5be29b816e840f 0x820d6c5290359) (w 0x223c07f4021806a 0x3fe2928004806b 0x84e10e89171159 0x34210ac1cd0305))) (q (q (w 0x130c22c42258552 0xec01c84768463 0x30405c86988077 0x8a409989a684a7) (w 0x142c1d68303067a 0x12fc04485530a06 0x16dc30f885f10ae 0x15a4270856b0c46)) (q (w 0x1494478861d111e 0x70416b85028113 0x23044a185b708ba 0x63430f86210c46) (w 0xad4149425b8976 0x9961398563100a 0x9ee38b872f0a36 0x9f642b84df12f1)))))))) (q (q (q (q (q (q (w 0x187428588b50936 0x201447882650526 0x93c132c2730ac6 0xa1e38b80bf0e2a) (w 0x93438d858f0e31 0xa1c132829b8486 0x112132c71704f6 0x140c34c869f10d6)) (q (w 0x1c8c4af83390332 0x125425b82430e36 0x2fc28d872d13c6 0x11213dca1704be) (w 0x9ec38a42878bca 0x146c02d85110e32 0x1cc213dc72d04e6 0x217c4848553065e))) (q (q (w 0x142c30e861f10ae 0x93c1e98511139a 0x1c5c05f821b0e2a 0x16f439542b384e6) (w 0x22c415ac88f074e 0x23c4149857b0c3a 0x1cb42a582730ac6 0x9ec39782b30536)) (q (w 0x99638b82650e5a 0x15844c0831506d9 0xeac2bc83ed121e 0x187213dc2650e66) (w 0x25b439542b3856a 0x1c6c0da84ed0ad6 0x223c15982730a7a 0x201414a861d10ae)))) (q (q (q (w 0x1c540ab82730ac6 0x1cb41328733017e 0x137c23e41b584f6 0x1c8c168840b126e) (w 0x9cc29983a70e56 0x252a149c7170526 0xa4c2be836f07ee 0x1ccc0da827b0e5a)) (q (w 0x10f20dac72904ca 0x154c28183c10662 0x6d607f81b484cb 0xb9c25684f5053d) (w 0x11fc0d082270a16 0x223c4a1856909be 0x23c430e862110ae 0xdb213dc2730936))) (q (q (w 0x15142a382938f36 0x5e40fa858c853f 0x7d613d882282f3 0x11f40d884a90c2d) (w 0x3fc4a742b389e6 0x9cc2b542b58ac6 0xaac12783db075a 0x1f540c3854f0a9a)) (q (w 0x17b444788c110be 0x146c25b82550bd6 0x206c40b8767143a 0x143fc87cb0fd6) (w 0x16c2162c4250a4a 0x1d244af82e5808e 0x278c482824f0f3a 0x146c0c684b70f06))))) (q (q (q (q (w 0x61440d88170ece 0x6d416280ff0607 0xcae4cd8254858b 0x205419c8a1d096e) (w 0x206c40b87670606 0x7ea181c0ff0fd6 0xc0a0fdc273019a 0x207a162c1b5058a)) (q (w 0x502181c3a30736 0x7ec3e94141874e 0x102c2d1432d8f9e 0x158c404876b0ed2) (w 0xcd64e2886e8667 0xdb421580b70545 0xd3e23a874a8697 0x120a1a8c4750e85))) (q (q (w 0xe2c10f84df0342 0x264c0198273096e 0x3341a8804f092e 0x93c12683ab069e) (w 0xd3e2b1880905a2 0x1b9405f828712d1 0x8f43c2874b008e 0x1d3402781fa86a3)) (q (w 0xa1c00e43578e86 0x2fc46e80470332 0xd7a1d6c23d10de 0xd5c1d6840b04e6) (w 0x93c126834f06a2 0x64c0e881ee869f 0xbc161866f062a 0x196c1b6842b0172)))) (q (q (q (w 0x13a4094854d0782 0x1ce43a284b70716 0x9cc29286d90e7e 0xe9c28d84751426) (w 0xb5432788768253 0x3b411081be86a3 0x188449185591286 0x149413988770c3a)) (q (w 0xd7e215888286af 0x13c24b83a306ad 0xe9c3a186b30e9a 0xd5c05f833486af) (w 0x6d41a783a70252 0x93c126823d058a 0x4a64f182430052 0x28c1d585e5011d))) (q (q (w 0xdc00380fd138a 0x93411e87370676 0x90c0148129049e 0x1282003c2c513c6) (w 0xde0a889c3019a 0x1e2410f81a70111 0x5140938a1304be 0xbc4e180cd0942)) (q (w 0x1d3c05f83ef06ea 0x148c2b183ab006e 0x6d402788210736 0x7ec41440378fe2) (w 0x13c4108037011f 0x23a01bc7f1036a 0x93412780290532 0x6d402780370486)))))) (q (q (q (q (w 0x231a01bc8210fe2 0xdc3b6408f84ce 0x280c4af4037858a 0x6fc3c480290442) (w 0x250c0c28089041a 0x251401a89230ab2 0x93c444861d0c42 0x11d43a78a1302a2)) (q (w 0x1fc40da804f074e 0xd4441440358a4a 0x270c0a082c7006a 0xdc3f881b50ac6) (w 0x1e003876d058a 0x215c4a1899502bd 0x12c30e862101a2 0x87c0d3828f0942))) (q (q (w 0x3b201ac04f092e 0xbc1ba403780ce 0x1d4c05f83ef024e 0x8f401b814502a2) (w 0x202c41983ab006a 0x158c443870d0fbe 0x334139804f0736 0x20b2025c7f5104a)) (q (w 0xb14027804b03f6 0x1c3fa81b5104a 0x13b2025c0070ee2 0x19e447885711ce) (w 0x30405c84070d45 0x684033802912be 0x1e3412a81bf030a 0x1874310825b1286)))) (w 0x11d43a98151052a 0x6d40278273074e 0x44c7f5092e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,990908478737612924),(1,210015244574782),(2,69826907906113),(3,1135032458946781249),(4,76472712330718781350584469),(7,127008962674886),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(16,23576857594766550171230217),(17,1333122667058085893),(20,1523770),(21,1393944954803470532306562123364968728857985028),(22,69822344192041),(23,15302434957),(24,623991297720454971386178838588),(25,8486515686633734766620),(26,10779700882740289428129394063013876332858108461062),(27,26598766387492194846162952),(29,13208400238713586335751),(31,8412724156710349512773),(33,12544240881519320178708),(34,67707963312591210806411411),(35,102815948365981),(37,1135032464785268801),(38,66498963701488990584733843),(40,267425576998822154214186360852),(41,9445872497403911209004),(42,141304223744064),(43,12138353934861957513224),(45,563005483121098797),(50,14130642861308324159520),(51,124829560836994051607085115),(52,141304291885153),(53,111229735734253504450297960),(54,1924893726166234152310163292778313248894778260014661500934),(56,797230603540127888),(58,1445724207647785005),(61,1450143),(62,1441220604597608473),(63,4685936901221932859421),(64,95668115996806),(65,9445877007053605314772),(66,35062464722520944857727001),(67,1013412723448676380),(68,41875245941764268500954813694531346473),(69,402911604345648235855822924093086857658374),(70,7046955049),(71,6937351642939786918200585580912662),(76,102815948243077),(77,1860033377093230611),(80,1153048513569628372),(88,1053962173800874068),(89,1144053409077043398),(99,12986944728738331959328),(101,16913170556),(103,2695465),(104,118477608307068424572575750),(105,14020088509750462554172),(106,10604437650),(107,14362534034),(108,14362591383),(109,626466879183182193674789658649),(110,140753059455189),(111,9335083949320986697789),(112,9445872500153832145069),(114,633901772974077914509910450204),(116,58491711424080401188639488158441086996),(121,963840146158567489),(124,124830151204862004350664763),(125,1144037465084567750),(127,8523522113),(135,421969742677092894486811320950697526165508),(136,14757827656764711682078),(139,572025879065534523),(143,8449451054000001843228),(149,56825896861039182262435980),(151,3501365374236682531107401735663487043758161943),(156,1004400035360940166),(157,17247936584),(158,1720444884563222575),(160,125358755717318),(166,9482765981153150369916),(170,4612208471722452025389),(176,170428463366166),(177,423332202143578285781845620160614044475412),(181,1445724205567451165),(183,16980312190),(185,1333122667058061320),(186,89464347758918368374235141),(187,14020088511400132485149),(188,262470492037476332792252293159),(190,17613609697087759711067297850243203076),(192,584378427639960483573290868876),(195,13134644787616005259300),(197,391848905668796441),(200,3383639),(202,69219046800125506727731340),(207,125355869642899),(210,4612208496464551018556),(213,1612345848116297775),(214,1612349146651205673),(216,127558852591781),(217,14027423888),(218,8523358232),(219,1013431424743874707),(227,812119194395164532798566768648),(228,842268248611397656),(229,292180447484226824620203999240),(234,8117409660680814100627),(235,11806353092076257116185),(237,128657491853376),(243,13134644785965663854597),(244,628940037776913478527738871934),(246,64382863906322723049390228),(250,38053492129472951583582764639195725865),(251,250093812170447533423001124868),(252,1139534415078654100),(255,172884213652326751530160130504031968894982),(259,69521499733026344576466984),(260,127558852591778),(265,1044961021859954852),(266,788225053687054499),(267,116561924366485),(271,35667148880644611676225544),(274,14124629646591547907388547224081440774),(278,125358553669749),(279,4685909891718796591129),(280,881451091183166767883663024196),(284,10920940906132227276825),(290,31435871618510210149433380),(297,117108861214744),(298,1333105624627839001),(301,11843278125213015187497),(306,63145794360410958160442086564496736316),(314,193138594917351632440735694852),(315,1396180759630569497),(317,571997513839054634074843349033),(318,124830151204857056078577714),(322,17047216314),(323,67707705058174178872688787),(324,963826949401419801),(329,8634107671771648557269),(333,8449275387227664785432),(335,1031445275444158651),(337,887298196832829572),(338,109412279795844),(340,118780098020886115820675078),(345,1144041864204951750),(346,963886877013631041),(348,11953868503918762827780),(349,84628386437713650757304337),(352,116561924366468),(353,125358017388676),(354,1135032464651051073),(357,179226167279687),(358,179227241021511),(359,179227241136199),(360,1753287),(361,1884359),(362,12101501001654193168409),(364,1396180758221234195),(370,842268248611397716),(371,4686036008454570123324),(372,14942340130748496445506),(373,1711436584052170812),(374,923326993851793540),(377,4058752114562175582240),(378,9298149886439818182740),(379,986377388634980484),(380,1058434982672908420),(382,128657491853447),(385,1008923970248450073),(391,10921607466914624602137),(399,9298212976966775767068),(404,8412706206637498335318),(405,32644834412690424419614745),(406,67707741676876772149501960),(407,127008962281581),(409,67707741676875672302452761),(415,89070441619484),(416,12396644407632368042000),(417,12913288357932669026334),(421,66498890031600238744215686),(424,29319144665577231286083609),(429,12544200349672429617172),(430,193138595286318047908881178633),(431,990910679572824198),(433,69825901109289),(445,572013784035156041),(446,103374594995277341099802649),(447,3837386685926860963865),(448,1612358492500041766),(453,4686004479958643966014),(454,623959260079290904059842994201),(456,623989484220905449769526435865),(474,128108607602728),(483,3468379745758382276633),(484,15101239453),(488,10921319249732612440072),(492,1072087509339360004712725422088),(494,71335257415371104779002013),(498,1139539363417989184),(509,139102718173341),(512,1657385142522028073),(521,84628054382809525573066757),(523,17114431546),(524,13503584176538450182190),(528,127558718357541),(531,563005485268672572),(532,309520072655047508790712934420),(533,120960776315013),(535,990910679572709445),(536,12987079838376689066057),(552,170432825614374),(557,138552827412599),(558,13134568226422339960868),(561,29319919509897518627930144),(562,1950098773577596953),(568,1144041314314780870),(569,19275915537287626663686616996913905672),(570,123709555384477),(579,4685959440113609744471),(580,13134568225872584286281),(590,972895730300805266),(599,122060220833990),(608,1612345298226036777),(621,1067481769849692332),(627,16979574869),(630,170432825614358),(631,1148547113166889158),(632,13023797650400015990792),(633,1144042963783704774),(643,940928126220059082455077322793),(646,1396172513494769686),(651,14362271808),(652,15938518368219334066226),(659,314470320990737138909272211462),(662,16980418686),(682,2535568626940742411795582427889724),(683,37783211994028202860871740),(684,3449113),(686,1724931987959431193),(690,1878069771338743893),(694,210015244378174),(696,3514721),(703,14499438098204019703812),(704,1058441031329284259),(707,14794766178158820032578),(708,29319144656570032031342617),(709,15089733908562725355524),(711,125906632155284),(713,17181941886),(714,3481897),(715,14610172612439680614406),(716,14351918195407746891782),(717,3547417),(718,1860034479020982297),(719,1441205211435065373),(722,15827666720806311919624),(723,14462598659850004201478),(724,32644834448723071877021704),(728,89070979162196),(729,193138594917351635189179219972),(730,217903743449146006120916238356),(731,3481969),(732,3514697),(734,1720444883154165822),(735,1052319159613538025705380118601),(739,97019876021209605655961620),(741,3514649),(742,16979763326),(743,1441205211435073561),(749,3547421),(750,572013781887451195),(751,15436013632),(752,1013405584475791494),(753,3514711),(759,208915598712892),(760,71334187369105191335133341),(762,3547433),(766,3416365),(767,309516445619203629735683063820),(768,3547437),(769,15533293485342012506137),(774,3547447),(775,3383611),(776,3416379),(777,3547451),(778,29319587400945799063216153),(779,129757876101284),(787,314472436869256945787946369049),(788,8412679162495584509989),(790,3252549),(792,3252551),(796,3449161),(797,14499618272979467206722),(800,89070240825416),(801,14610298737421724516418),(802,10330613578821796044808),(804,15053020595190753755202),(805,3800322046149255307296),(808,3449173),(809,1711436585663029308),(811,37783211994024352758071321),(813,120960709206164),(814,106389051190798418794749973),(817,1144003375592931454),(819,1026909785281298532),(821,572013781887451177),(823,729668911339962396),(824,1035916984536039526),(825,534980375342558108005023515616144156803092),(829,2892105),(831,963859390498111574),(834,11806208975238712238105),(835,3449189),(836,115154464449364470646194244),(839,8634089658472852021461),(841,89070240825408),(842,37783211994021603979001888),(843,37782658519639600973627465),(844,89070240825368),(849,1134996176338190460),(850,954852191243370580),(853,8671001142324062691491),(854,1540282755446382617),(855,1067479020399337635),(856,1139541012483776675),(857,1008892082800304153),(859,66498779121444518171295876),(861,37782916796566383028838425),(862,13134644787066249257001),(867,1657380194719703085),(877,130306423758996),(878,15436791927),(881,10330613578271906013204),(882,117109599535261),(883,11438017201447134183465),(885,240188780625111997797395562521),(886,99139185693992326349004825),(887,14093884482798926438459),(890,89466783283147576241889288),(891,1035945568885219353),(893,254443782598804386995916655380211666936254822057410576),(894,12618536781614682906631),(928,13134568224771998744612),(931,140202363945107),(940,125907840041101),(943,1157541660923494484),(946,141295700901984),(957,3579060199205389164569),(960,1157550457016320096),(970,9335047913369357680668),(971,84628386370159656816549908),(972,15436013608),(973,1053968221517553861),(975,9335079445721561866444),(977,1139534415213011092),(982,8701688575046879783168291394232340),(985,1053965472738410592),(994,10920927395333613625352),(995,1053962173935091798),(996,11806488200064876650521),(998,84628386370172851560062996),(1000,1657394489042206821),(1002,13134604256868827963428),(1004,210015244574814),(1006,1657384043010400297),(1010,1711436583582261277),(1012,1053963823135039635),(1021,9408893447463394517156),(1022,1148543813692334277),(1024,972895731307823300),(1028,17047404663),(1030,17046626368),(1032,17047535735),(1054,194068164870176),(1055,837765198806908986),(1056,1004422576154566802),(1057,2150158270771006118228631549427716),(1058,1148541614534877382),(1059,12819316881),(1060,257518126052185780245493891080),(1061,3416405),(1062,1396198905532104754),(1063,3579051196402905620505),(1064,3547457),(1065,9297996777242667491372),(1066,292180447926948686237725278216),(1067,3383607),(1068,2629943),(1070,3383655),(1071,3416445),(1072,3121473),(1074,37782510914149167978217497),(1076,3763523139640452431888),(1078,108210298332288151586127894),(1079,117110606168221),(1081,2352977417163207235203741757112328),(1082,139100904849436),(1083,1441205211435089945),(1084,1053967671761666148),(1085,12986944727637813362713),(1087,250090486997087639511140343830),(1088,209461327659040),(1091,1144052858179518583),(1092,1441187618913230873),(1093,106390158035981836896362528),(1095,3383679),(1097,3121521),(1098,9445872505652396794013),(1099,226503757905980),(1100,170978420703292),(1101,9445872497405053149372),(1102,1157519670690938924),(1103,118761551200325),(1104,2150158270771006118235229424582662),(1105,37782141979272091699224596),(1106,106389051208817216625811481),(1108,3837386673831293558792),(1111,139654889177207),(1112,140752992379096),(1113,4686004479955757940796),(1114,4685999976356130570300),(1115,1157541660923265108),(1116,1582216129874555527191914881269764),(1117,954858789118541908),(1118,24696913999),(1120,3416421),(1122,3023169),(1123,1396163717401821209),(1124,1711436584656011309),(1125,1441187618913476640),(1126,139103792046253),(1127,103365704179860),(1128,139099832082580),(1129,1657393389329227856),(1130,139100905013276),(1131,12550389884),(1132,139642272211003),(1135,9297996750854388424749),(1136,13134568224771998818340),(1137,1058471819668201636),(1141,1657384043480358929),(1142,103367511432038939215151129),(1143,197369720045672),(1144,175930383802428),(1145,17114431651),(1146,4612208495364770758716),(1147,1031445275444158669),(1148,702630265642000443),(1150,4280131070491999150116),(1152,209461327675452),(1154,563013732344012859),(1155,1441221704109482029),(1156,1396172513494843433),(1157,99135496273106796059893768),(1158,2629913),(1160,1396180759630700585),(1161,71334187369106840803901597),(1162,1441187619047694381),(1164,10920940890739064381445),(1165,1031441426414936227),(1167,1026939476591673476),(1168,84627943648301887787311124),(1171,7221379649562506678158901750562836),(1172,11806353092076257107997),(1173,1040457422232387716),(1174,208915598581837),(1175,32644723754743980299157529),(1177,842259452048605331),(1178,139652338999368),(1180,837764099160416317),(1181,12986944727638820331552),(1182,1333157309996400681),(1183,31434469665955660085592072),(1184,125906699264148),(1185,3449129),(1186,31434469656948460830851080),(1187,1445712109395918889),(1188,141303083737252),(1190,267426484135949268547493396505),(1192,193138595101796555179694358532),(1193,84628054292737532555853841),(1194,3210026235790549581849),(1195,102763306790157805840179220),(1196,118761685827733),(1198,26598766378484995591421960),(1199,102815948374164),(1200,1711436584052031539),(1201,14020088509750865043485),(1202,123709958054038),(1203,15827743314990091280416),(1205,118761551593493),(1207,1657384043480358985),(1208,1031427678694162496),(1209,107598678076773038303813667),(1210,66497819940297229112336524),(1213,1720506457818644542),(1215,16980213824),(1217,1139539362813935700),(1218,1135035763589218428),(1220,77380661308244735987212448),(1223,118761551200349),(1224,1144042962843959422),(1225,463918595274252313),(1226,10920940921525389959173),(1228,3023145),(1230,51509978354137316664296981290180280324),(1231,35187123757065),(1232,38386641665447572564770824),(1233,8052849504587476586312412143173638),(1236,425883413369146834369548369936),(1237,14020088509750864994333),(1238,1441187618913198097),(1239,8486466114052485292127),(1240,2089018),(1241,628911625031406149845175746576),(1242,102762974726249779869425732),(1243,1396172513494917161),(1244,1032473428561955796012945842181),(1245,386269332112014665571836854288),(1246,91270472294443),(1247,1711498158918041660),(1248,9371513499628188540953),(1250,1026939476591812756),(1252,37782916796572980635443220),(1253,4612140935320428830745),(1254,11806479210458210877469),(1255,69825901060137),(1256,37782658542155949037395993),(1257,572010484828954649),(1258,468422745060352008),(1259,95118762942611),(1260,175934544551998),(1261,1148541614803312800),(1262,1337604827618181152),(1263,84627943648315082530856985),(1264,1950115816007843876),(1266,140753059455191),(1268,12617678885),(1269,84628054184646193696653329),(1270,1769950940862922756),(1271,2892057),(1272,522474188402171945),(1273,118761551667348),(1276,10805764242),(1277,1441220604597878829),(1278,15638233191),(1279,1040448075443503168),(1280,103365704056965),(1282,17113292863),(1283,1144040764223438888),(1284,3800322047248162955296),(1285,9372081023559512359128),(1286,141295700672576),(1287,1711436585864364092),(1289,15301681193),(1291,117109599527069),(1292,127008962691284),(1294,15301681225),(1298,12986944725439595782176),(1301,1139539363417530432),(1303,9335119983066211524672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462139 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20cc04483511059 0x9cc2b188af0fea 0x12c0038141058e 0x1c3b881b5058a) (w 0x12e153836c800f 0xdba044c0bd024d 0x9ec40c40bd8696 0x163a094c5250cd6)) (q (w 0x1e0c3a480470b62 0x3fc094824d049e 0x57e07f87668283 0x4a43b341418282) (w 0x504014824301fe 0xcf44ce4129800e 0x250c2db89190a06 0x1874310862310ae))) (q (q (w 0x126413988f10a16 0x1fcc40387db0062 0x158c40884bf06c6 0x250c0e886f48063) (w 0x30405c86210ce2 0x12640cd858f11e2 0xd8c3f9878b009e 0x47c3ab40318062)) (q (w 0x139413988b2823f 0x158c40880310ede 0x11ac1b5829e8063 0x9ea0a0c19b0b1e) (w 0x9f445a41fb8a4a 0x23c4173861d0a16 0x1d5c25f82730a4a 0xc424d814103f6)))) (q (q (q (w 0x264c3c240318756 0x215c0c8808e8443 0x50423a8738811f 0x47a0a0c3ab0936) (w 0x93c0a0803306c6 0x1c0da8031049a 0x68403540318252 0x7d2019c1bf030a)) (q (w 0x13b446380c30712 0x834478861d10ae 0x158c1698811022e 0x1ae121826d0756) (w 0x13c24c803304a9 0x149407c40338936 0x90c0fd806a81f3 0x45e30e868480d7))) (q (q (w 0x126c07c861d11e1 0x9b403585dd0ede 0x6d401880290486 0x23a018c129000e) (w 0x10ec347406b819a 0x1e6a047c545053e 0x506254811f8a8e 0x1fbc40f89931055)) (q (w 0x3ce07988228323 0x178c1be41f5874e 0x16f436986d10c1a 0x6440fa81fb8816) (w 0x11aa0fac273074e 0x11f40d884690282 0x7d410341418936 0xb440a0838f04e6))))) (q (q (q (q (w 0x26dc41141f5874e 0x189c30e840b10ae 0x90c136819103ae 0x872133c5631012) (w 0xda4369885113b2 0x6c426f846b0ad2 0xccc133849b08fa 0xa413682431012)) (q (w 0x158c1d382d103ea 0xc40948007036a 0xc0c1cc87ec83eb 0x3ca13dc3030fde) (w 0x9cc103819103f6 0x3ce2b18a0b04f6 0x1e6c1b8821b08d5 0xb4c24d85450a8e))) (q (q (w 0x3ce2b180f301f6 0x158c1998a0b04cd 0x187448341fb8486 0x81e136878701f2) (w 0x99e0eb80f90c39 0x7ec07d8a0b05a5 0x158c0fa80f30052 0xc40948007036a)) (q (w 0x20dc24d82b28063 0x1fd416888251326 0x19c08b40f38ee2 0x23c23a80290ea6) (w 0x3cc1b188371162 0x158c3b888af04e6 0x206c1d58007036a 0x1fd2047c03101fe)))) (q (q (q (w 0x2152079c8251326 0x12040d08273019a 0x57407988370936 0xb443fa804f0746) (w 0x158c443882d104a 0x6d4018808f000e 0x3ec1638350800f 0x14139881b0253)) (q (w 0x20b43fa8563115e 0x6d43b880070ee2 0x21ba003c031011e 0x2a42c5403184b2) (w 0x23e1d089210826 0x20540ae840b08c5 0x5744d7846283eb 0x158c503819106c6))) (q (q (w 0x96c3c141fb84f6 0x514058829509ae 0x42b085390a76 0x62c3a4879504c6) (w 0x1d9c40b88131426 0x14f42a582b5000a 0x1f12136c579084a 0x143f5427d93ba)) (q (w 0x204a14cc563126a 0x7d615a800503ea 0x9b614c826d04f6 0x7e418680930365) (w 0x10140528441087a 0x223c2ac856b01de 0x15e414a861d0c42 0xd20fcc3ed0756)))))) (q (q (q (q (q (w 0x1b6439f80e5019a 0x7e40a8874b0e9e 0x158c404857913aa 0x1f1a01aca13009e) (w 0x14e429d826101c2 0x1d2c0a8893f0c52 0x13c2bc80350736 0x215c27640359426)) (q (w 0x1f24066861d01cb 0x1d42159c7690e6e 0xaca15ac74b1326 0x9b41e4853d006a) (w 0x1d2c0868438806b 0x33419e85a5103e 0x6fc013832d04ea 0x250c2b8856d01de))) (q (q (w 0x1884312888f0ab2 0x24fc14a80370c3a 0xdba013c04f0d66 0x98c10e410d8a62) (w 0x8344634263817e 0x5742f5881f10ae 0x98c0c2893f0382 0x9b40278a13004e)) (q (w 0x192013c03504f6 0x1dac20586ef02ba 0xd413d80270ed2 0xf240c58742804f) (w 0x1fbc2ae86ee806b 0x9c01ac7ed006a 0x6d429e802904da 0x7ea013c273000e)))) (q (q (q (w 0x19616885630166 0x11f433a888f12f5 0x158c50380c70936 0x1dac205876105a2) (w 0x177440c41fb8ed2 0xb442b1847101be 0x1fc37b81f881bf 0x202402782b502a2)) (q (w 0xd8c3f9407f8ac6 0x37c1e480b300fe 0x1fe06d82d10ac6 0x37e13d81f50531) (w 0x37c01a807f00c9 0x14ec149403580fe 0xf2415940658a72 0x1da429180050ece))) (q (q (w 0x1dac0ae81fa800b 0x143b487610736 0x9c29e8029006a 0x161398007036a) (w 0x5f2013c0ff0fd5 0x8d44ca81730fa2 0x250c2db84ed0466 0x188c12d88570c1e)) (q (w 0x13c478861d0c42 0x260a016c20d005a 0x1e543c1889501c2 0x8f4120823f0e92) (w 0x205c37c87cb005a 0x15e42128a13004e 0x86444d403581fe 0x1e8c3cf83ed06da))))) (q (q (q (q (w 0xea42bc803500ff 0x1c0da853d0052 0x149a01ac00504e6 0x16dc207840911d6) (w 0x118c17982ab08ae 0xce42c48623127e 0x205443b815d0746 0x3fc40b86f90f96)) (q (w 0x37e5098027009e 0x1f4c3a682410059 0x250c0df80391052 0x13c35982950c42) (w 0xe9c1fd85630252 0xe62928066805b 0x1d0c49480e18c3a 0xe9c1fd802d0fde))) (q (q (w 0x14f40148a1301be 0x141398007006a 0x8fc13e402d836a 0x15e403f815e806b) (w 0x12c16d407f8752 0xe0c49d82c70782 0x189420286390ae2 0xce434286eb0c42)) (q (w 0x1dac1d1815d143a 0xfec39b82410ec2 0x1d9c29e8029074e 0x9cc002807f01fe) (w 0xb601681b5000e 0x20c06d83631031 0x2062025c5630af2 0xbcc16384e508e2)))) (q (q (q (w 0x126419c835102ba 0x158c01380ff102a 0x1c016804b04e6 0xfb40324027836a) (w 0x99a032c3a70097 0x126c46682071272 0x14f401480fb05a6 0x9cc2b183fb00ca)) (q (w 0x1c01383a7036a 0x1a12013c005005a 0x14f439b802901c2 0xe9c13981b507f6) (w 0x1c01380ff0ece 0x13c01a4005800a 0x96412b8738800f 0xb61cc888a804f))) (q (q (w 0x1c6a01ac3c51369 0x90c38a87190392 0x1ccc14d824f049a 0x1fe0a2892080cb) (w 0x20e429824d11bd 0x75206dc0b51265 0xac22c40df816a 0xae01a81f708be)) (q (w 0xbaa070c1f708bd 0x1474069412987aa 0x57e2a1877281a7 0x25740bec22307a1) (w 0x18844a18049004e 0x14052815f135a 0x6d41a98550836b 0x14744d6861f10be))))))) (q (q (q (q (q (q (w 0x7262a189b2836b 0x34c28e80050ca6 0x7d62a1871083ab 0x220409481b503a9) (w 0x24344d641b584e2 0x4a437d41d592a6 0x217c2ac80d30ca6 0xa5c30f86211096)) (q (w 0x140af81d50a3a 0x5f407341d5836a 0x12431085591286 0x4a40e4417d935a) (w 0x187c42f80d30ca6 0x9c28e817d052e 0x5f6002815f036a 0x14d424a82130f01))) (q (q (w 0x6fc0dc8485030a 0x15644a180e70446 0xd344d680490c42 0xe7c1c7815f004e) (w 0x11c19f41b9800a 0x4a44d488a11376 0x187c42f80d30ca6 0x14740be81b9052e)) (q (w 0x140ea81f5036a 0xa5a0bec26f04e2 0xa5a0bec17d02d6 0x1d60be851d00ea) (w 0x1620bec00502bd 0x960ef81dd004a 0x26c4d184990fed 0x940e1823b01e2)))) (q (q (q (w 0x1ae436286010bea 0x96417f84bf0a9e 0x151c3f187551322 0x165c2d085430a8a) (w 0x9bc28e81f50b32 0x5240a88269000a 0x960be807502b2 0x48c04f80bb0cc5)) (q (w 0x11c1f9806103d2 0x20bc3c787551322 0x9c2a185450a8e 0x5440ae8025004f) (w 0x960028075028a 0x3f410e819905d9 0x11c0e7823b0232 0x1e3c3aa89910bc2))) (q (q (w 0x151c0138713105e 0x9a400285430a8a 0x94126824f047a 0x16605d8a00804f) (w 0x150c0af887f0fed 0x61441a80758186 0x2d44eb80db1282 0x1d5402380590cc6)) (q (w 0x9c1cf85430f1e 0x8f4145824f049a 0x203a012c005004a 0x9601280050a86) (w 0x96012826b0051 0x1af40c689e10d19 0xea442240278916 0x14dc2a187a68137))))) (q (q (q (q (w 0x36e012826b013f 0x20ea078c00509cd 0x36c012811989ce 0x36e4328025800a) (w 0x19ca0afc025112d 0x5ec1a186690552 0x4c61d98131094e 0x8a20bdc025051d)) (q (w 0x153c09783b50f32 0x217c06981290bde 0x215c307817b0c3e 0xa43b1820d02be) (w 0x15dc3ae854313ca 0x1daa097c51d004a 0x1da4097817b81b6 0x5f642f854e825f))) (q (q (w 0x14740128155010d 0x8342ce815e810f 0x5ec01280870052 0x8d437e8130810f) (w 0x184442585e30466 0x181430583250542 0x83411483c7010a 0xe541a28377019a)) (q (w 0x21e043812e810b 0x4be2bb80a105a5 0xbca02bc05705bd 0x242434d81f30832) (w 0xba40a285e10662 0x1f5c4ed843d041a 0x15442f788bd0782 0x16dc329812901a6)))) (q (q (q (w 0x187c311885710be 0x94002828f0c3a 0x121420e83a90a3a 0x26c097804113ca) (w 0x150c014834d0aee 0x2844114131810e 0x8342f789091042 0x187c42b885f1362)) (q (w 0x15dc098828f0c3a 0x2860438025069a 0x8c108820f1085 0x2424329812901a6) (w 0x188442b885f1286 0x123c0d4861d0c3e 0x1ffc380882b051e 0xb7a011c51d0fa6))) (q (q (w 0x13c24c8033007e 0x18c416787ef0742 0x194c09480d30c86 0x217c4a186390b6e) (w 0x11bc30f86210c46 0x1f4c3ff8023051e 0x28428e802501b6 0x12dc4824023810e)) (q (w 0x150c3a780290067 0x1d3201fc09b025e 0x8c3a5803f01b6 0x212011c51d069a) (w 0x36c4d8852b0a3a 0x8e0118005004a 0x37a01fc18510fd 0x5144ed4085836e)))))) (q (q (q (q (q (w 0x261406183f300ae 0x13c156853f12ca 0x20cc3fa85410742 0x26c24282c7025e) (w 0x15dc1a689e5083a 0x69c11240578ee2 0x126410f817301d6 0x1fd4043c025009e)) (q (w 0x182430585950b96 0xe540668955118e 0x83402b882508b6 0x943b885430f4e) (w 0x2863ef880b0e1a 0x20b41c680230ee1 0x8c3a980250142 0x14ac035402381e2))) (q (q (w 0x2860b5829080d7 0x36e146890d13bd 0x28206fc0a10ee1 0x286012802302a2) (w 0x37c05080db0fe9 0x3c40118151004a 0x187c42f85ee8047 0x69c068808e8143)) (q (w 0x5cc31d8649011f 0x4a432980d3037e 0x188442f85591286 0x139c41d828f0c3e) (w 0x203c3888025009e 0x1fdc01180050fc6 0x46206dc0050046 0x12143b980db0a3a)))) (q (q (q (w 0x36e011800513ca 0x13c0b9808f037d 0x1f8c40787110932 0x19243fb808f800a) (w 0x4a432980d30c76 0x188442f85591286 0x14743b9828f0c3e 0x203c01280db0eca)) (q (w 0x109401180050fc6 0x23c28682cc81b7 0xe5401280cd00d6 0x18ec324862f10ae) (w 0x250c06981290ca6 0x187c310885f0ab2 0x9428e828f0c3a 0x36c41387e3101e))) (q (q (w 0x1ae01180050ee6 0x1403580f11075 0x18543fb406b8046 0x8c035882f0ee6) (w 0x90c4d84023800a 0x217c2a6406b8046 0x9402b8390811f 0x21c07640578ee2)) (q (w 0x16542e587f5009e 0x33446386090c16 0x15c412845b072a 0x90410687530ee2) (w 0x8c01285430052 0x1ac38687df1016 0xd54070402581e2 0x1cea02bc3cb0786))))) (q (q (q (q (w 0x202035c24f0486 0x28a043c18100ba 0x20d40ae839f00ea 0x2142c78185105e) (w 0x198c05a89d701fa 0x9343c7804700b2 0x14011823d1076 0x1d600284e7004a)) (q (w 0x1d43aa824f11ad 0x1d600280250046 0x1d43d482430231 0x8e00280250046) (w 0x8c3b383c90ed5 0x1d61d28844804b 0x196c1b883e70ff9 0x21605f8769074e))) (q (q (w 0x153c1e0851b0651 0x13143b640a38aa6 0x83446380850146 0x1d9c05f85430052) (w 0x187430f885710be 0x28140ae824d0522 0x943ab87710046 0x21842a940258a6e)) (q (w 0x3a2069c4bf0b9e 0xc6426e40db8746 0xa449c895481bf 0x99420e87690a86) (w 0x15dc06e83ab090a 0x16dc2a983d30ed6 0x222430f862310be 0x5440118767097e)))) (q (q (q (w 0x9439b87570496 0x9429b8770804b 0x24e0498168804b 0x38612583d301a5) (w 0x2732074c4b70d75 0x46613589ab10c2 0x2412094c79b08d9 0xe944c4412f8a36)) (q (w 0x55625b88168263 0x11a20afc0230ecd 0x974143416b899a 0x12f4258817882e7) (w 0xf4c0bb8553044e 0x26c45882d282ef 0x3dc0bb409b8aee 0x1cdc119823501ef))) (q (q (w 0x21442b860f10be 0x574148861d0c3e 0x940ec809b0ed6 0x1dc4121875d0ec6) (w 0x8340af83a706ee 0x962a1802904d6 0x1cdc0ae84750ed5 0x1b1442886850522)) (q (w 0x9ac012876d0bde 0x1dc42a180290486 0x45a012c15f074e 0x1da410688c710ae) (w 0x150c014826b004a 0x2141e48736810b 0x215c30e81d70ed6 0x57c106826b118e)))))))) (q (q (q (q (q (q (q (w 0x1dc42a180290486 0x14dc012c0250ed2 0x10f409b8092810b 0xe9420e83870262) (w 0x24c29f868e8127 0x24e1d2841d08ea 0x1efc3bb82470f21 0x9ac4db40838106)) (q (w 0x1ddc0c6875a8137 0x143bb41178f76 0x57e05c895e8263 0x11f205bc0b702e5) (w 0xed423e4173890a 0x5cc1718459009e 0x137c29383070616 0x142428983af0ace))) (q (q (w 0x1a3431f86e90f56 0x52c0ad88ed0da6 0xce41bd80c70f7a 0x19843d782d10862) (w 0x102c29183770d02 0x6a443640c78732 0x217442b84e5091e 0x5ce1d3836c8297)) (q (w 0x1ac20bbc3a705a1 0x1eda0bcc5610a76 0x8c39a417b9326 0xb520c0c005103a) (w 0x9e40dac0670c6a 0x14f416380290f5e 0x1ee440680fb074e 0x11b20dbc71d0f82)))) (q (q (q (w 0xf9426883730436 0x14020dcc53912fe 0x26f20e4c33909ca 0x183411382330342) (w 0x15420e7c20d0c26 0x3ba0eac51d10be 0xe7c21c87af05ae 0x19dc1eb85c5015a)) (q (w 0x18b432641df82a6 0xd6c0ea81de83d3 0x756056839f07ae 0x75432886bf0aa1) (w 0x154a0eac3d70a3a 0x15320efc4bf04a2 0x257c08b41f38d12 0x151408f41f5830a))) (q (q (w 0x16405b8692823f 0xd7205bc257142e 0x14340d6822b03fa 0x3943c841f98352) (w 0x1464306822a81cb 0x7f6248823883f7 0x43e1068277021d 0x952103c4cf145d)) (q (w 0x1cf412c821d030a 0x3ac07680a502a6 0x274c2cd85f50f22 0xe8c02780cd018e) (w 0x27443df40c78f82 0x66c2a28a2b0f76 0x1a4c4eb80b5008a 0x213c39e804700b2))))) (q (q (q (q (w 0x17ba022c257084a 0x19e43df80ef0cba 0x18e429e859b10be 0x54c3dd863f0c6e) (w 0xb4c39e88b105aa 0x3ec05b83a7058e 0x109402780450f6a 0x6d2022c3a30672)) (q (w 0x109407d83a7058e 0x119431f40b784f2 0xb1c15689fe81df 0x1ed407782d505c6) (w 0x1e444e787bd016e 0xce40278499008a 0x1edc3e0880d0746 0x27fc3de41b5818e))) (q (q (w 0xb1c27284bb01f6 0x1a8416a84010a06 0x9542f989430b72 0x109424c81b50eee) (w 0x31c3db87c10672 0x7244cc81fc836b 0x2682107c4990352 0x15fc1548791018a)) (q (w 0x45c0c78189008a 0xb3c007862f0f76 0x3ec3da820f0f7a 0x13c37487ab058e) (w 0x1edc3e083a3084a 0x210a107c1b5018e 0x1b40ad8413144a 0x68c2708409109e)))) (q (q (q (w 0x15a42b587b5018a 0x2dc276891108a2 0x1143c8820d04f2 0x1ba43d887ab03b2) (w 0x31c3db87c1101a 0x18d4447860f10ae 0x166c32286390cf2 0x13c10782d50c7e)) (q (w 0xcbc3de40458746 0x11408b81c90a06 0x83c16a86390d42 0x12643e081b5030a) (w 0x234c3dd40458672 0x14dc3df83390932 0x7ea022c6a7008a 0x11b2036c4490352))) (q (q (w 0xdc41b6821b0632 0x14fc2a0879b03b6 0x135426681da818b 0x22c40db857a818f) (w 0x15ec022415b874e 0x242c2dc815b0a7a 0x2dc07d8791058e 0xe8c3e0804f0a4a)) (q (w 0x1163dc87af0e3a 0x1eda033c27900cd 0x1ef4169837b01f6 0x2de3d787c10f72) (w 0x1d6c059804505a1 0x11602580c5016e 0x131c0f0830908b9 0x64151836c8097)))))) (q (q (q (q (q (w 0x2ce17e801b0022 0x77a04ec09d13f1 0xef442040b787a6 0x12dc2498458818b) (w 0x217c46440fb8a36 0x6d6357846c82b7 0x1cc202fc05f0111 0x2fc044c8190046)) (q (w 0x72634380fa836f 0x5320efc4b70aa9 0x53c4f5414d8a96 0x7ee25f8502829f) (w 0x1ef2107c2bf0ce1 0x14dc41c40898112 0x15fa108c7bd000a 0x8d448c80eb012e))) (q (q (w 0x172c0d181a70b4e 0x5240ac86110b2a 0x1814304860b043e 0x1bdc46380cd12aa) (w 0x1d402788230dba 0x37424282d30fe6 0x201c3ed87090aee 0x90c044826b041a)) (q (w 0x1cc43d28211106e 0x1ef400288390ede 0xf040db865a80eb 0x208c07080d30ea2) (w 0x1d4415815d12aa 0x84441b82430112 0x1d63de87310f4a 0x285c4eb820f06e1)))) (q (q (q (w 0x66c04487bd036e 0x25c07b8750812f 0x208c1d385ef1062 0x217c3738233046a) (w 0x187430f88570c1e 0x83440387db03ae 0x20dc121808904d6 0x1cc43b787a50422)) (q (w 0x1d603a878b0f7a 0x231a049c5770125 0x20ac04988231132 0x9ac106873100ea) (w 0x90c04480051072 0x1e9410888370f7a 0x142a1883880eb 0x24ea03ac0750f7a))) (q (q (w 0x1b0c2a64089907a 0x25e0cd88e28127 0x9ac069c543107d 0x1dc037815d006e) (w 0x2c009866300f2 0xe6c0668005002a 0x12dc48280d2806f 0x14dc383870f0a36)) (q (w 0xdc38185771162 0xe2437f89930e16 0x143318041007a 0x1a4c36b86f3009e) (w 0x1dc00a80130016 0x1bfa01ec06f00f2 0xeac1d3801d006e 0x22ec00a800b0026))))) (q (q (q (q (w 0x1bc03c80770046 0x1bcc36b804f007a 0x54009800b0d26 0xf3434b400b8dbe) (w 0xc641b64013873a 0x11bc1694015862a 0xf623e8074806f 0x1d2020c48100e9)) (q (w 0x120c03a406f88fe 0x1e624d807480ef 0x1d2069c47b00e9 0x22c403a40dd835e) (w 0x3de2df807481c3 0x1d20d1c4ef00e9 0x82403a41af8c2e 0x8262798074836f))) (q (q (w 0x177a107c92b00e9 0x3c03a421188de 0x87e2388074801f 0x1d2112ca1900e9) (w 0x3e403a41b18362 0x1d60a0807481f3 0x6420a0c46f0569 0x9ac504419188de)) (q (w 0x144c0f94235841a 0x124c15684b70026 0xe22009c3cd0a3a 0xbb420b41f3893a) (w 0x7ca11cc00b0cc6 0x16d411c41f3874e 0x2942d8866f02a2 0x19fc06682a306e2)))) (q (q (q (w 0x8c352800503e6 0x234a11cc00b054a 0x126419c86670b6e 0x3b40db80790b92) (w 0x19040ae804f1326 0x9411c83ab003a 0x19fc066854b0cc6 0x8c352800503e6)) (q (w 0xe6c320401d854a 0xa940f9867f003a 0x1a8a00ec0230d4a 0x14331801d0a6e) (w 0x11aa11cc699003b 0x2c040423b80f2 0x4e600581388103 0xbe212dc00b05d9))) (q (q (w 0x2c17b425d8016 0x99600582a284c7 0xd7a133c00b0d6d 0x2c05e426d8016) (w 0x2e0058086817b 0x21e43d867b05a9 0x20b2137c33d10d1 0x1ee400287650b26)) (q (w 0x107c3fe837084e7 0x64401b84af12b2 0x15bc01e427b8ed6 0x15043fe427d80f2) (w 0xa2e10d846b050f 0xaf42a0853f0f65 0x9ec03c828b06e2 0x20bc00287b884f7))))))) (q (q (q (q (q (q (w 0x6443b5427b84f6 0x1fea0c8c27b074e 0x140d7882f0952 0x1e401e87b90362) (w 0x9ec0c883a705a2 0x9ee48289b08323 0x14417828b896e 0x20a4139851b0f72)) (q (w 0x28414841918322 0x205401187b88143 0x13941c541918322 0x1cb2139c48f097e) (w 0x7a41a041918322 0x165a0f4c3010572 0xa464d181bf0092 0xab41b0851301f5))) (q (q (w 0xa5625681ae8527 0x73a04cc0c10131 0x1e6c0dc41cf84f2 0x3e20dcc53b0a72) (w 0x5dc29a40f984f2 0xa6600287b082ef 0xe3c44f429b901e 0xc8c19082e105ba)) (q (w 0xa8e2bb81908543 0x642152c5790321 0xea40c842a98756 0xace1f681908557) (w 0x6420b3c1670321 0xfc40c842b587de 0xb161f981908573 0x642166c3eb0321)))) (q (q (q (w 0xe940c842cf883a 0xb5e1ef819085a7 0x64216dc3e10321 0x106c0c842e187c6) (w 0x5960b2819085cf 0x642174c4470321 0x11040c842eb887a 0xbce221819085db)) (q (w 0x64217bc43f0321 0x10942014191888a 0x5b6212816c85f3 0x9ca17ec24d0b9d) (w 0x12dc04942738a42 0x1b6294806c8127 0xaa0fcc52903f1 0x8c392402b8a36))) (q (q (w 0x203a17fc7f90f62 0x1d8a14cc2990a6e 0x22f2180c7e70932 0x6a423c885d0d3a) (w 0xaa407085290ec6 0xc0618083270646 0x1f9c05f804f0541 0x1ec43b1807d0e8a)) (q (w 0x1a8442886390e4a 0x121425b84f90d52 0xc0440182a90a6a 0xa6440583270642) (w 0xa64151829a8533 0x13c24c89d48533 0xa6439283a30ec6 0x1dda14cc2ff0fce))))) (q (q (q (q (w 0x225a14dc7190046 0x23ca119c2330c1e 0x1439a825f1226 0x2ec05a86990326) (w 0x17403842a18046 0x70c119407183c6 0x78e121820d04d6 0x1c6c0f1807103dd)) (q (w 0x1cca038c023008e 0x97c03881e38a6e 0x1a640c980050e6a 0xa8405d80b50046) (w 0x8ce0e6808080e3 0x1c6c28e84ad1209 0x2ec05a8699008e 0x1cd40f180710046))) (q (q (w 0x1c614d8023000a 0x8ce03d80910465 0x5344bf83dd0be2 0x240bc85390a76) (w 0x1a4c023819304be 0x82a0a6c0b50176 0x74c10081ef00ba 0x8cc09142018b02)) (q (w 0x82e00d87590be2 0xa8612f86ab07b9 0x1ec10081010415 0x11c0c9825f0542) (w 0x82c17782c08417 0xb02105c19308da 0x1eec236820b0626 0x64c0a687bf096e)))) (q (q (q (w 0x12b405a80bb0d26 0xd34160846c829b 0x5361a6814c8417 0x5e415289d30b99) (w 0x64c38e825f0012 0x2ec34980470f22 0x8cc0f74179816a 0x255a119c11b03e2)) (q (w 0x158c30281631096 0xd141348285118e 0x852134c791041a 0xeec0a1808101ba) (w 0xefc091805d04d2 0x136403683b90466 0x29406b820d019a 0x64c38e825f0206))) (q (q (w 0xddc17d82ef0eb6 0x5e43df851f068a 0x1a4c02387910f76 0x4aa036c0b50176) (w 0x5940b38081039a 0x59628e84288257 0x37208dc11b0255 0x8ac0408163139e)) (q (w 0x9a410680cd0286 0x60c0d0851701ae 0xeec091805d03ca 0x594170811b077e) (w 0x14ec10587bf0a3a 0x2941bb834500da 0x64c38e825f0206 0x2ec34980470f22)))))) (q (q (q (q (q (w 0xbbc0a6875b016a 0xbdc02e81b280db 0x97c1df82ab0246 0x1edc17382e105de) (w 0x242a5800080bb 0xabc3d74001808e 0x244415d85a70afe 0x159430285c504ee)) (q (w 0x59428783491392 0xe7c00087bf079a 0x1ba4052834d00ba 0x64c0b887ab0e3a) (w 0x2ec34980470f22 0x1b40a6875b016a 0x14cc3d640098532 0x136415386c308d6))) (q (q (w 0xf3411989c90a9a 0x51405287bf0a3a 0xbbc38e853b073e 0x1edc004811b05f6) (w 0x1a4c0c9825f00da 0x260a680b50176 0x1a4c0c9825f0235 0x1eba02ec0b50176)) (q (w 0x31c3df87bb0026 0x97c02e8233040e 0x2d405d86930326 0x684028405d8012) (w 0x74c0ca81830f76 0x29408e82c503b6 0x40409140518eb6 0x14c417b406d80f6)))) (q (q (q (w 0xc4409180c505e6 0x11c255801b063a 0xf74030806c80f7 0x1b6023825f0036) (w 0x1b40e9820103d5 0x174004805100f6 0x1a4c0c9871d029a 0x14612f80b50176)) (q (w 0x169c3dd81e70afd 0x244415d81b50d0e 0x171415386bf04ee 0x153428783490c0a) (w 0xf340b285651392 0x1efc28e8051073e 0x534004805d0002 0x1c7437480a5069a))) (q (q (w 0x1e440c981710f56 0x2d405d8693008e 0xa6c03882990eb6 0x2600882388003) (w 0x76c023c0190036 0x14b400281b880a3 0x13444e781ae80bb 0x14ec29c81db0eb6)) (q (w 0x14f4014852d000a 0x4407f869280db 0x134405880190036 0x174296853b0a72) (w 0x9e40d482448037 0xa644a84071841a 0x20614c827480f7 0x2672058c2990b0d))))) (q (q (q (q (w 0xa6445c40b58532 0x31614c85b28177 0x7da06bc29903fd 0xa6401040dd8532) (w 0x34614c80d08043 0xaa07fc2991085 0xa6402b402b8532 0x40614c810e80af)) (q (w 0xa42087c29903f1 0x1743da411b8532 0x1c208ec52d000a 0x126429e8029030a) (w 0x14b4002806d0f5e 0xa9c07782de80e3 0x1e410f8467058e 0x1c7402783a100e2))) (q (q (w 0x14dc08e87af0932 0x1400d818500ba 0x143ad806d0a5a 0x143ad401b8a5a) (w 0x95406782d480bb 0xb3416b899080db 0xb6c15c805080e3 0x33e15582d080a3)) (q (w 0x1faa077c1a903f9 0x204c15382ab0b12 0x8d44aa80e10476 0x206c0cd824304d6) (w 0x143b381590b26 0x48e2a1879c823b 0x476002881d023a 0x2074095c0050f69)))) (q (q (q (w 0x150c002881c8287 0x83a0b1c7b5029b 0x215c05a8909003e 0xa3c482861d0a0a) (w 0x1ed4121811d04d6 0x1e74106819b0f96 0x241200fc72902c6 0x58c3ce801f045a)) (q (w 0x1ed429b881b0ece 0x251c147401f8286 0x8341358767016b 0x1ed4121819b035e) (w 0x206c0b1879d02aa 0x12b4095881d0a6e 0x9ac05a401f803e 0x1e7208ec243041a))) (q (q (w 0x2ea095c14d04d6 0x1c0ac81510292 0x11740e282b10256 0x23040ee81e10096) (w 0x1fac12a85ed0bfa 0x1e7411f84bb0df2 0x7c3c1818d029a 0x1ca43b38817092a)) (q (w 0x91c2a740078f6a 0x26c42c89148097 0x1e0c091809b84d6 0x143b3881d003e) (w 0x33c007401f8f6a 0x28143118876801f 0x1fac24c833901ee 0x1e43948767103a))))))))) (q (q (q (q (q (q (q (q (w 0x7c070800f071e 0x7e3da8007000a 0x2ee202833105d5 0xe0a07bc2cf0709) (w 0x6fa091c2cf0556 0x9c43e040498092 0x1ba064c0c902c2 0x285c05e406f80f2)) (q (w 0x57439a40bd8552 0x1d5415a80bc8257 0x4ac39a818102a2 0x4ae0c78174817b) (w 0x38c0a380c50379 0x38e08a81130156 0x1cd2089c0a512bd 0x63435485f504aa))) (q (q (w 0xf6443b41158d8e 0x124c354814790a2 0x51a0a4c3a3009e 0x209a0a3c3a3009e) (w 0xf040b9887f06f2 0x21ec21b82a708ae 0x18fc34082d505c6 0xe8c0a48503028e)) (q (w 0xce42498735009e 0x60408a878f017a 0x20ea02ac77300aa 0x1d9208ac2a902de) (w 0x44202ac83b00aa 0x8a427081330162 0x96a058c56b0ad2 0x2ca088c0b90182)))) (q (q (q (w 0x974131825b05f2 0x51e43a87528267 0x882098c1311139 0x3843be80370246) (w 0x1e0c15487570f12 0x1e3c15187190536 0x164a0a6c777000a 0x1ddc002878f0546)) (q (w 0x1413d878e82ab 0x53425b87770a36 0x8920a6c1550f1a 0xddc4c980e10552) (w 0x4c4002859282ab 0x25ba098c7770a96 0x4c43c684b70292 0x1d5c24c814d02ba))) (q (q (w 0x1e423341498e32 0x6c425481ae82b3 0x1df20b0c03d0412 0x1f4312857110f6) (w 0x574098878d07a6 0x58e38c8777029a 0x7406189330105 0x65c0ce8849128a)) (q (w 0x25320b2c0bf030a 0x47413581af095a 0x59401887750106 0x1df41d18499009e) (w 0x5340ae81310f1a 0x58c39c87770eae 0x4c638c829b0f06 0x4c43c481490ef9))))) (q (q (q (q (w 0x8c401541318eee 0xdb2015c5130692 0x5262b0853909b6 0x22920a6c2d306dd) (w 0x12ec195416387a6 0x5be169806682cb 0xd641a4834701fd 0x17d416c811a82e3)) (q (w 0xa0434e86a910ae 0x12fc13984fb04fe 0x139424781a90a52 0x5d647781ac8237) (w 0x1a520bcc9010aa5 0x141a0cac3d302ae 0x187430f885710be 0xe4c1a28696833b))) (q (q (w 0x124095807a835b 0x9bc17140498446 0x13c24983a1038e 0x3344b580ea80f7) (w 0x12dc4b7412b8736 0x6d619882f28367 0x2bc05483d501b9 0x10c1ac803501f6)) (q (w 0xab41a2884b1182 0x54c2788162806b 0x1bc49e81ae8087 0x3ee015835881bb) (w 0x212c46089b90055 0xab423982e30c6e 0xae02784970742 0x212c46089b901f5)))) (q (q (q (w 0x3ee24b83a1055a 0x153428981c90d7d 0x6e615684b70d2e 0x20020dec07902c1) (w 0x27417b41c5874e 0x74e28d81188393 0x25543a588251042 0x259c36141dd82ba)) (q (w 0x1c8c28d81570aa2 0x1c74399872f0e2a 0x7ae0ee873283cb 0x7de39781d30e29) (w 0x66c10d8531123d 0x1bb43d741f98332 0x1c7405f853106e2 0x92407487ae83ff))) (q (q (w 0x125438e81ff0e7a 0x146c2a686bf0c72 0x7fe3df84b70782 0x264c3db87fd0389) (w 0x6bc38e87af006e 0xb243db4201818e 0x1ebc01b8087095e 0x1eba103c71d035e)) (q (w 0x54c10384ad0d76 0xedc1f3873d0492 0xf040ff87bb0402 0x1a438e87bf03f2) (w 0x1a42a180290eb6 0x1a4012871680d3 0x806042871683ff 0x1fc4103c26b0b11)))))) (q (q (q (q (q (w 0x272c10387f48417 0x90c213420f8416 0x83c39987230e5e 0xdc41538265057e) (w 0x2fc50b89d70a62 0x7e403485430052 0x7dc399420f83fe 0xa540bc41f78052)) (q (w 0x1ccc0bcc26b023a 0xa41e081f700ca 0x7fc0fc80690a86 0x21ec09d41f7841e) (w 0x189442f85710aa2 0xf0412185cf0c3e 0x21ec3fa413b82ba 0x90444486250ae2))) (q (q (w 0x5741e081f98ea6 0xf0409d81f883ff 0x217c4df413b82ba 0x167c0ce861f035e) (w 0x7da0cec24304d6 0x150c014820f0276 0xc6c0f7406980d2 0x7442a382f90632)) (q (w 0x2640af83670266 0x222099c25712be 0x1a7a09dc3a302ba 0x125439181b3011e) (w 0x154a047c51b096e 0x6ce25f81fb1126 0x66c2a181790051 0xce424c81b30262)))) (q (q (q (w 0x1ccc03287230782 0x1cba032c0050e6a 0x1ccc1e08065011e 0x12dc24340658e2e) (w 0x125c19c8164811f 0x12540ba4165831a 0x1224154800682eb 0x25bc4fe82a30a6a)) (q (w 0x250c16588c10d42 0x162c02486330bda 0x114c47e818f0312 0x6ac01d885705b2) (w 0x11242948477053a 0x12dc0d4885d092a 0x26c2003c0cd0a36 0x1c4848049841a))) (q (q (w 0x124115400790ae 0x6a442b8529000e 0x29406880e6800f 0x257c4f687c10b96) (w 0x6fc0c2818f0be6 0x8ac106802911fa 0x209c06480cd021e 0xe0401d8857000e)) (q (w 0x217423b829d0356 0x125422485290352 0x146c4f88131096e 0xee011872e800f) (w 0x12639780230f75 0x1a409840c9902e 0x34624c872280d3 0x43e41a80050f75))))) (q (q (q (q (w 0x56a007c00f01c1 0x224391417984a2 0xf4c12781570113 0x146c34a41898e3a) (w 0x6ce12781ab896e 0x10141c1803701b9 0x1004395843509be 0x1c8c1cb83390932)) (q (w 0x16dc31089430312 0x12b431285710c46 0x187c42f83d30aa6 0x1c741278157052e) (w 0x3741c7808881bb 0xf4c38e8157049e 0x25c09840898e2e 0x3760cd8130812f))) (q (q (w 0x1c7400285370e69 0x66e13081308313 0xe1a0fbc26b11b1 0x1ed43db82d3059e) (w 0x285c4eb826683f3 0x4c202fc05f017e 0x664098420f84be 0x64e0c981308333)) (q (w 0x4c210ac2570261 0x135409841f183e2 0x1860308130843f 0x18a0f7c1ef0261) (w 0x744098406383b2 0x7360e6813083a3 0x4c2110c8d10261 0x7b4098422392be)))) (q (q (q (w 0x8964ba813083db 0x4c2114c6e50261 0x285c098422d9236 0x8ce35781308463) (w 0x4c211ac9410261 0x164098423f8b1e 0x5ae0b5813080b3 0x45a005c00b0261)) (q (w 0x233c098411783b2 0x57e0af8130848b 0x4c2041c1d90105 0x7640cf40c7818e) (w 0x37e0ec80de833f 0x4c204cc0990261 0x44c098404d809a 0x91e17281308227))) (q (q (w 0x52205ec0bd0261 0x4cc098414983b2 0x17e02f81308267 0x5d2098c0dd1291) (w 0x1394098810f096e 0x1ebc257817a8263 0x540ed83bb006e 0x1c743ad81310956)) (q (w 0x722098c2a9000a 0x18d416e83870662 0xdbc07c82c705a2 0x58401483bb0772) (w 0x47c3cd804f0932 0x8ec3d7816b054e 0x1d6c38e807901ba 0x7ba0b0c0050552))))))) (q (q (q (q (q (q (w 0xc5418b821503a2 0xdb413680b30a92 0x5d617782c28167 0x5d405982f10585) (w 0xdbc1b6842b0436 0xa429780f882eb 0x15340ed86b90a8a 0x5d41e082d7059a)) (q (w 0x58408784b70a36 0x143da82a90262 0x9ac42683868263 0x1ea41dd8a0f041a) (w 0x47c3cd84ad05a2 0x8ec0d7816b0412 0x3741548a0d00f2 0x47c08e87a882f7))) (q (q (w 0x1c20e4ca0d0ee6 0x5ec0e4836d012e 0x215c42f85ef106a 0x1f4154861d0c3e) (w 0x283439a881d049e 0xdba038c1310eaa 0xad405f80978552 0x726119846882f7)) (q (w 0x1f020e8c24311f1 0x263c0c041d982de 0x6bc06784ad0aa6 0x17bc08780dd037a) (w 0x474465861f10be 0x2f441d87730486 0x50a067c2a5000a 0x154c28e83c106de)))) (q (q (q (w 0x3e425686b90a9e 0x1ae2119c7c1035e 0x43c2f7825781f2 0x33c3df87c10466) (w 0x8ce298852f054a 0x273c119823d0439 0x8ce06787c10eb6 0x2c212bc9cf04ad)) (q (w 0x2c642b888f118e 0x1f544b981e701fd 0x24b41e280b10d06 0x15340e8817b0f6a) (w 0x25429782570bde 0x1a4c25b851b092a 0x3740cc8193021e 0x1c743ad8233030a))) (q (q (w 0x1efc40686e90f56 0x8343e08279054a 0xab403d40b1819e 0x76408787b50eb6) (w 0x68426f806f0f5e 0x15a409e80030f6e 0x18e44638277044e 0x1ae435f8857111e)) (q (w 0x8343e085250e3a 0x439e407b83ee 0xc0b040cf8fca 0x17bc08781cf0da6) (w 0x30410d81d10d26 0x33c0a1817b0172 0x2c429281f700f6 0xe15287bf0f82))))) (q (q (q (q (w 0xc03dc34d0301 0x20740bd80708163 0x1441d80b100e3 0x20ea001c2a50006) (w 0x1ec00282a500e2 0x1a1c14987ae80e3 0x12dc2a686bf0ca2 0x1ee1eb80a50a3a)) (q (w 0x43c2348547018d 0x410d873d00f6 0x1cf42a3804c80f7 0x1d02026c3c107ae) (w 0x1342a686bf0d0e 0x43c0cc84b70d26 0x8fc11181f5048a 0x85428e852f00f6))) (q (q (w 0x1c43df80030052 0x1f043df8131054a 0x5d2001c2a500e2 0x12dc28d854d0782) (w 0x1c62a582a908a6 0xdfc08f81c50f6d 0x6a43d780370052 0x1d6c38e80e1139e)) (q (w 0x76a03dc535090a 0x151416b80b1859a 0x4ac3db40c782e6 0x31e02782a9018e) (w 0x31c16182cd02e9 0x1ebc2a5871d0132 0x43c03886c50b36 0x1d6c00182a900f6)))) (q (q (q (w 0x231c3db40c78f82 0xa40b7820d03ee 0x1c435c8857018e 0x1f04001807b021e) (w 0x1c6154880d0e3a 0x1efc0cd82b300a5 0x142038c00300e2 0x1460cd80530a72)) (q (w 0x14743d783a10371 0x8fc4e7802880f7 0x1c7403d810f01c2 0x43a063c7c10eb6) (w 0x1edc3d781ad02aa 0x25643db40cf8556 0x6a401b87af06fe 0x121407fc10f01c2))) (q (q (w 0x33c29a807b018e 0x1efc3ad871d0782 0x1c43da800300a2 0x1ec07f80c6819f) (w 0x12143da875b0e3a 0x7dc01c407b8a6a 0x13422e80290d06 0x16410e8693030a)) (q (w 0x83c00082450f82 0xab425b83d70e7a 0x121411a810f0f5e 0x1cf410780010a6a) (w 0x2ec171403987ae 0xab432c86370d5a 0x1edc0aa810f006a 0x1ebc1d0804f0072)))))) (q (q (q (q (q (w 0x14743ad86e90e3a 0x14d424280cf0f6a 0x1443df807100f6 0x5140da40398006) (w 0x1ab407682e3080a 0xab432c85c50c6e 0x13c24c810f006a 0x1edc3d780cd02aa)) (q (w 0x33c01c838f0556 0x1c7403887b50a3a 0x1443df875b0dd2 0xcf404040398006) (w 0x44c0df850301ce 0x63c2ac89430b6e 0x18843118029030a 0x12dc03e8905128a))) (q (q (w 0x93c02780050fc6 0x2564111404d8a36 0x22a406e88270052 0x121401b89fd1326) (w 0x1cd43b987f7009e 0x13408a4051800a 0x1fdc02880e1021e 0x5ec29a8755090a)) (q (w 0x6043b987350552 0xc01c8005017a 0x37414580488007 0x1ccc28e871d0006) (w 0x1474145871c8073 0x26c2026c7330006 0x1cbc0708051823a 0x1c7400182a3009a)))) (q (q (q (w 0x3a026c7330e2e 0x1c7400182a300a2 0x88a028c7330e2e 0xf5c01487150002) (w 0x12425b81ad120a 0xaac395872300a2 0x1ccc28e8039009a 0x6fa01cc34d0e3a)) (q (w 0xb8c096833d018a 0x2a405786ad01da 0x19642e285ed0c6e 0xd14066803510e6) (w 0xab402783a10a3a 0x16e416381c6806b 0x614470868b0246 0x1d6c0018001043a))) (q (q (w 0x171403f8190809b 0x2b401580fb0662 0xaac026873d07ae 0x12dc01a87b7059e) (w 0x284c02483a1009e 0xc151800f0f5e 0x1d6c37487ab069a 0x48a015c51d0046)) (q (w 0x48a01ac4c1058e 0xac026c003006e 0x1efc3ad802b0512 0x1a015c0390046) (w 0xb34479400786ee 0x30405c869306da 0x121422c82a706e2 0xc15182a90a6a))))) (q (q (q (q (w 0xe622484b70a36 0x217400380350f6d 0x1c7400180390d06 0x5543db40078eb6) (w 0x1c3dd804d0f5e 0x1d6c38e80030546 0x7d40808028800f 0x29405580a701c6)) (q (w 0x42c0848105020e 0x17d4076814f01d6 0x1eac38e859b0bb6 0x227c0c340358eb6) (w 0xe634687bb13d2 0x13f407a833d0201 0x1dc0e184df046e 0x92411581a10306))) (q (q (w 0x63c2a18029041a 0x1a4c2e485950382 0x86c06080b901d6 0xd43548039014a) (w 0x14d424288570c1e 0x13c0bd873d0f56 0x3843dd84b70eb6 0xe6c066852b0552)) (q (w 0xddc16887af0e3a 0xd600182a3000e 0x29405389e901c5 0x42c0848105020e) (w 0x17ac076814f01d6 0xe6c01a85c30bae 0x1eac29a8485019a 0x13c154817b0e7a)))) (q (q (q (w 0x1d6c00182a30f5e 0x5a417640358e3a 0x150c423813f059a 0x150429f857303b6) (w 0x1edc09182cf01a6 0x1efc003803503f2 0x7c154853502f6 0x1e00182a30056)) (q (w 0x80c05c81ed0031 0x4fc14180d5040a 0x15042b9853f070e 0x9ac0504035859e) (w 0x1cac3a5882102a2 0x48c06980348073 0x5ec014806b0072 0xaa407080070a6a))) (q (q (w 0xc151802b003e 0xa01ac0030a86 0x4743b440518a86 0xd40288029009a) (w 0x4741004035800e 0x14610d89c4809b 0x1ae003804d0005 0x217c46385ef0e5d)) (q (w 0xa3c30e861f10ae 0x1de106826b00e3 0xaa4121806b01c2 0x1c151802b003e) (w 0xc4d880350006 0xbac0e68138800f 0xc340f781f105d2 0xdb410d822d005e)))))))) (q (q (q (q (q (q (w 0xb3400a89f30222 0x1504003853f130a 0xa8c015801f0552 0xa8c2b185930006) (w 0xcc02440078006 0x8c399851d001e 0x80405a82a3003e 0x854014826b041a)) (q (w 0xc003823d0336 0x1edc45187ae802b 0x66c3df823d0556 0x1c107873d015a) (w 0x1c7400182a3003e 0x30c07b402b802a 0x13c4c981cb0f6e 0x6a401b87af0742))) (q (q (w 0xab40ef40338422 0x3c3d787bb0742 0x12143ad820d0066 0xf5c056802b0a6a) (w 0x5438e87bf0e7a 0x8f400182a3003e 0x854014820f0336 0x2c41b74015800e)) (q (w 0xae15485410a7e 0x8540148219009a 0xce0018015000e 0xcc39981510c95) (w 0xa410c802b0402 0x1c11e819b042a 0x51a019c003002a 0xac1008033023a)))) (q (q (q (w 0x83c10a80290432 0xce0018015000e 0x51c3a784b7025d 0xb3443c4035841e) (w 0x217c0a685ef0a7e 0xa3c038861f0072 0x247a01cc26b041a 0xbd4166853f0022)) (q (w 0xd401c87330316 0x1504015803301c2 0x541a682a90432 0x8540cd820f0052) (w 0xc1518007047a 0x1ccc0ff865a8007 0xc0cd821903d6 0x384028821c800f))) (q (q (w 0x1fd42e3859e8023 0x2942c987530e66 0x38400180070022 0x3840288229000a) (w 0x29406d87f4800f 0x209417a85590ae2 0x173c4aa86210c4a 0x15d4034873302ba)) (q (w 0x1e1a68003000e 0x46399877b1049 0x164c00840158aea 0xc00383a7002a) (w 0x1e29b8771000a 0x14dc1a6853f063d 0x4604f80070482 0x172c076804f0fe9))))) (q (q (q (q (w 0xe6406688c70c16 0x21405f801105ea 0x1d4c106826b02ba 0x1c12085370e66) (w 0x1e1a68003013e 0xa415f80350439 0x3040cc809906e6 0x81c4aa87ec8023)) (q (w 0x26c4001815d0486 0x7405c8373054e 0x9413683a70022 0x1c2008c0070a96) (w 0x83c106826b046a 0x1c12187150e56 0x196c00885430052 0x2552008c01104a6))) (q (q (w 0x272c10540158486 0x1d2c0b982a7050e 0x942a18029002a 0x44118871502ba) (w 0x4600180070a96 0xa1c08c851b0415 0x152c0128173054e 0x152c0ce81dc8057)) (q (w 0xce1e9824f0206 0xd603c816b0ff5 0x152c012802b0065 0x940e9872e804b) (w 0xc0c98025806a 0x772015c011000e 0x79412781030a96 0x374136838f074e)))) (q (q (q (w 0x93c081854b004a 0x1c001801107a6 0x4ec3f840118056 0x4600889b0804b) (w 0xf0412781ab0049 0xc008806502ba 0x26c2012c0070a96 0x44032802b9396)) (q (w 0xce003854b0006 0xf9c1fc853f10f1 0x4401280330e9e 0x8ec1b280e0804b) (w 0x44034802501ba 0x1e00180070a96 0x7aa008c11d0051 0xa400887530482))) (q (q (w 0x9601b81f28023 0xce3a181410e29 0x1c5a01ac0f30e65 0xe6014801103ba) (w 0x8e2026c3d30339 0xbe411880590e8e 0xbe410785370006 0x150429b80030632)) (q (w 0x23cc00c800880a3 0x2fc00840098a7e 0x5cc36d85430402 0x144004821f062a) (w 0x150429b80070006 0xc01280108013 0x8b405f8543000e 0x30411c820111e6)))))) (q (q (w 0x24400540118172 0x49409a816d00e6 0xe41fc8061024e 0x27cc1d380350486) (w 0x66410082390032 0x4411a8245043a 0x150429b80070006 0x150c014853f0012)) (q (w 0xbe418983708017 0x1a008c65b074e 0x4411e85430072 0x14dc2a0800b041e) (w 0x37409440078006 0x4410c80068023 0x242a0853f0016 0xf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,86321662697516),(1,786476),(2,1040449),(3,140202027261996),(7,1153047412916142176),(9,563005485268770889),(10,4612077867333056725017),(13,2072805),(14,729663412841750553),(15,17181605972),(16,2804112281281264459785),(17,5704785945),(19,4612149944717364502566),(20,1523770),(21,9408402483077139931161),(22,106390158035981836828803097),(23,15302434957),(24,117110539059357),(25,963856089076801564),(27,1630311),(29,125351037149249),(30,130857454583910),(31,408550741588076502391187513366),(32,127556637737062),(33,309514329519457984369934909448),(34,1139536614303375424),(35,128657491853377),(36,15301640277),(37,14020088509751603191853),(38,567026108563431269029292351517),(41,9445872497403911209004),(42,9482770437469616513097),(43,3969690553638714943402758307590014266570227716),(45,563005483121098797),(46,1040424),(47,66498779238546905515663404),(49,918813498284212269),(51,15237983500609625440315),(54,3578997151558109790233),(55,130857252995174),(58,1031441425945288806),(59,8412278295398095224891),(60,15638241382),(62,1441220604597608473),(65,138550947848237),(67,29319845655365578500866073),(68,1031393040654376984),(69,402911604345648235855822924093086857658374),(70,7046955049),(71,4686036001307275042903),(73,1927609367776763996),(75,120960574455904),(76,117110538805292),(77,463906499706855465),(78,10805764245),(81,940903346487586619658137681980),(89,5152356031837602116092870226378796),(91,1711436584387452957),(94,1143983578947092513),(100,15302557796),(101,16913170556),(104,7046766616),(107,21104029986856292911396497556418797574),(108,14362591383),(110,15369281580),(111,1135037413930541101),(112,140752858054758),(114,1860088909208748054),(116,37782658542149351095115801),(119,1333122119449780249),(120,16979238977),(124,1860114197976498235),(134,141302009864340),(135,17047519332),(138,1144031411797196896),(139,125348620902437),(140,4612208489314839388189),(141,314474552710676088487424499718),(142,563006582632701993),(143,125908377182395),(153,623988580810520605512071651372),(161,17047388244),(164,633901773084911534334780342317),(165,1860056472004927510),(166,990910129816895584),(172,129757741613158),(173,1878069770868719661),(175,959369535974170668),(177,106390084249003342497554457),(178,3726679192188379013145),(179,88521223315552),(184,3791284592382594393244929773927636009186541572),(187,140753059356871),(188,1878069770868596765),(190,1878069771875745852),(192,17047388225),(196,2072600),(197,391848905668796441),(201,11074297900),(202,37783211994024352758071325),(204,11074052140),(205,16980090924),(206,4645077881351629077488452625571869),(207,125355399733293),(209,1148547113166618726),(210,4612208496464551018556),(215,129757741351014),(216,127556637728870),(217,4612140932571649540125),(219,127556637704294),(222,139653346279526),(226,118211795796164),(228,8560320694373674410028),(234,37782510914148618087931929),(235,11806353092076257116185),(237,128657491853376),(241,17113776152),(244,29017319088586640263872516),(251,17046167611),(253,1657393389329055789),(254,10920936402532599906329),(256,17113292840),(260,1144042963783434342),(263,12684861484),(265,1044961021859954852),(266,12685107244),(267,116561924366485),(272,139099160870956),(273,102815344263212),(274,66497819868234687204917292),(276,117108995498028),(279,4685909891718796591129),(280,117108928389164),(282,125906699059244),(285,125907236061286),(290,103365032968236),(291,842259451980972076),(297,117108861214744),(298,1333105624627839001),(310,120960776315042),(318,1157565307336310886),(335,1031445275444158651),(337,17249067104),(338,17249050720),(340,14564368480),(341,14564384864),(345,139103053717600),(346,121510330343520),(358,121510330736736),(359,140202699579488),(360,1753287),(361,119311441764448),(362,12101501001654193168409),(377,9445732885816805687392),(382,11806479210458210738201),(391,10921607466914624602137),(405,32644834412690424419614745),(445,572013784035156041),(453,4686004479958643966014),(492,1072087509339360004712725422088),(512,1657385142522028073),(528,127558718357541),(535,990910679572709445),(558,13134568226422339960868),(562,1950098773577596953),(580,13134568225872584286281),(683,37783211994028202860871740),(684,3449113),(696,3514721),(713,17181941886),(717,3547417),(724,32644834448723071877021704),(728,89070979162196),(731,3481969),(762,3547433),(767,309516445619203629735683063820),(768,3547437),(769,15533293485342012506137),(796,3449161),(811,37783211994024352758071321),(813,120960709206164),(841,89070240825408),(861,37782916796566383028838425),(881,10330613578271906013204),(943,1157541660923494484),(946,141295700901984),(971,84628386370159656816549908),(994,10920927395333613625352),(998,84628386370172851560062996),(1002,13134604256868827963428),(1004,210015244574814),(1006,1657384043010400297),(1012,1053963823135039635),(1021,9408893447463394517156),(1030,17046626368),(1063,3579051196402905620505),(1064,3547457),(1067,3383607),(1071,3416445),(1085,12986944727637813362713),(1092,1441187618913230873),(1095,3383679),(1108,3837386673831293558792),(1115,1157541660923265108),(1120,3416421),(1122,3023169),(1124,1711436584656011309),(1130,139100905013276),(1146,4612208495364770758716),(1147,1031445275444158669),(1156,1396172513494843433),(1164,10920940890739064381445),(1167,1026939476591673476),(1171,7221379649562506678158901750562836),(1175,32644723754743980299157529),(1185,3449129),(1196,118761685827733),(1200,1711436584052031539),(1201,14020088509750865043485),(1207,1657384043480358985),(1208,1031427678694162496),(1215,16980213824),(1225,463918595274252313),(1228,3023145),(1231,35187123757065),(1238,1441187618913198097),(1240,2089018),(1248,9371513499628188540953),(1250,1026939476591812756),(1253,4612140935320428830745),(1255,69825901060137),(1257,572010484828954649),(1271,2892057),(1273,118761551667348),(1277,1441220604597878829),(1286,141295700672576),(1289,15301681193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2462139 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x432004c0dd0339 0x1543fb400b817e 0x6c2c9810f0023 0x6600380050a96) (w 0x29410e82351389 0x18842ac87f70f9a 0x1cd400181f703ae 0x6441d82430ee6)) (q (w 0x247a012c005000e 0x3740c9801d0172 0x26400380050e6a 0x4cc2a280b2806b) (w 0x9401480350062 0x9600380190006 0xd601283b904d9 0x4640ce851b021d))) (q (q (w 0x1d541e985470052 0x9401a81930462 0x1dcc00180191076 0x1d52012c007000a) (w 0x171442f823112c6 0x13c1c780cd01da 0xa403a810f0a36 0xb4405e8003002a)) (q (w 0x1cd43b987f71326 0x20ec01283a7104e 0xd600280070032 0xd400e803f02bd) (w 0xa404c8075021e 0x1fdc00a80cd1326 0xe3c1d3882705a2 0x1dcc05e8735004a)))) (q (q (q (w 0x1400380191076 0x146c0048834804b 0xf4c00287730232 0x83c01487550006) (w 0x6441d8025042a 0x21ea003c005000e 0xe9c3d780670cea 0x1f0440689d30f6e)) (q (w 0x54c3df83d30052 0x21c3d740098e3a 0x24114873c8033 0x822004c0070006) (w 0xb443d7837b0a8a 0x1f041d385330f6e 0xb44f786e2804b 0xb1c00c402d82a6))) (q (q (w 0x9401687b712b2 0x1c743df815307a6 0x1d6c39e80a50f82 0xc00480310446) (w 0xe9c4e24009800e 0x35c3d740198436 0x9637487ab011e 0xbc11289d30051)) (q (w 0xf041e983730e7a 0x1a4c00c87b7004a 0x1c743df821b021e 0x37400380030f82) (w 0x2600481930332 0x2400383f712fd 0x3e42e187968033 0x14f401487af139e))))) (q (q (q (q (w 0x1f0402e8221014a 0x2c39e81530a5e 0x240cd801900a6 0x9b400180070e3a) (w 0x66c00c80530a62 0x1e5a004c009000e 0x1d6c3d7887b13de 0x1cf40a983d30017)) (q (w 0x29405f871d0f7e 0x2429b80070006 0x49c06e802e8033 0x166c076814500be) (w 0x10c39e82e30c7e 0x33419c8499009e 0x1d6c3db87af0732 0x1c001871d0f7e))) (q (q (w 0xa9c004865b0a6e 0x271200cc01906e6 0x6410e836501ba 0xb629b8008804b) (w 0x1cf2004c53f0011 0x15c419c81630fd2 0x24c349838f0f5e 0x1eec0cc83710a36)) (q (w 0x1efc0048235043a 0x1c001871d005a 0x9412280190782 0x1cf40a9800a8013) (w 0x2405280bf0e3a 0x1c00180190782 0x13c1ec89088013 0x217c24689610eb6)))) (q (q (q (w 0x19dc06e81af10ae 0x1eec25686750d02 0xe8c07486bb10f6 0x1cf40a983d30f5e) (w 0x66c10787bf0e3a 0xc0038009047a 0x1efc0ea873c800f 0x2611e819b041e)) (q (w 0x1c7400387b5043a 0x267c0e0400b8006 0xadc05789268033 0x15c2268170804b) (w 0x1174493845f0972 0x1eba016c51f0faa 0x1eac012802d055a 0x1ed40c2839f0dd2))) (q (q (w 0x17d400c4025892a 0x614012868d0033 0xc38e8095092a 0x1c3da80dd0092) (w 0x9400c8654804b 0x6640248693092a 0x1d6c005818501ba 0x1c743da8009048a)) (q (w 0x1cca004c0070006 0x6ca005c02301e2 0x4c391401982ae 0x2e001800b0046) (w 0x22009c0230e2d 0xac394400b8016 0x207400f875f0006 0x240058005000e)))))) (q (q (q (q (q (w 0x9600387668017 0xae39980890e29 0x4e00480130049 0x8c40d804d0e91) (w 0x83c11a40258056 0x240038003004a 0x6c11180290026 0x2c00380c901ba)) (q (w 0x1d7c1e981b28013 0x2e0a987b5000a 0x4e39e884f0f5d 0x50c3ad871d0002) (w 0x1c00480030302 0x4009875a804b 0x2400180230027 0x205c0ce89b0805b))) (q (q (w 0x15d440d800b07a6 0x15040e4400b8f6a 0x91c01489cb102e 0x1ed400587490b62) (w 0x15d4016881b0ece 0x2410d852f004a 0x1cba005c003000e 0xf3438a802b0032)) (q (w 0x1ca438e87330002 0xc01285750016 0x62005c009000e 0xac01d4019879a) (w 0x8c00480010032 0xc003800b003e 0x8c38a40198a96 0x64003800b003e)))) (q (q (q (w 0x2c00f80090002 0x78c0c04001800e 0x1c005801f0046 0x4c00440018002) (w 0x1c74003800b003e 0x1faa000c0010006 0x206a001c7230046 0x27ea003c7330046)) (q (w 0x12c362885104d6 0x2e4e087728013 0x712009c11b0001 0x1439e4019823e) (w 0xdc00c40258eaa 0x1d3c39d87370066 0x14dc3a98027023a 0x439e80230e92))) (q (q (w 0x9438a87370352 0xb1c16a8742804f 0xbf4310827d0c72 0x15d439e87530002) (w 0x9438a87370546 0x68c3fd402b804e 0xb603c81770362 0xb43a480230e79)) (q (w 0x9c01287150056 0xae126815a804f 0x9542f685370ea6 0x1d0c000818d0e7a) (w 0x9c3a780250e2a 0x12dc32b40258e6e 0x4013c24d0a36 0x217c262854c805b))))) (q (q (q (q (w 0x30400e8252805f 0x23144b7401d8172 0x6c41d84bf05fa 0x43b987f70932) (w 0x20ec00885928063 0x1f040188835004e 0x152c08a40118002 0x7a418285fe804f)) (q (w 0x95448c81fb0116 0x26b4147829700fa 0x93430f85ed0d3e 0x604013883b0056) (w 0x63400887110046 0x1f043b984950002 0xb4400581bc804f 0xad40a6800b904e))) (q (q (w 0x137c037402b817e 0x6fc27d80318342 0x188431189430b6e 0x3843b28889097e) (w 0x13c24c824b0552 0x22a400c80288067 0x1fdc02784990016 0x1fdc01980370ee6)) (q (w 0xac01280010ee6 0x20d43e081810f82 0x2e39a8011004e 0x92008c4bf0fb9) (w 0xf342a94019856a 0x14100800a804f 0x2fc012402b8eb6 0x1ebc00887be8067)))) (q (q (q (w 0xe00187ae806b 0x4dc04e814d01b1 0xee16688f68073 0x43a01fc24f0049) (w 0xb3c00540438a6e 0x214417e87288093 0x1d9c3f580110d52 0x443af801e8023)) (q (w 0x7a008c001000a 0x460028011116e 0x154a00fc2590049 0xfe1e082b5007e) (w 0x752008c0110f69 0x93c0ca404d8046 0x14e00d814880a3 0x2a02ac5370015))) (q (q (w 0x14fc00540578a86 0x1762a0800a80b3 0x2a02fc5750015 0x3f4012400b8546) (w 0x1960b3802480c3 0x92033c1210049 0x24bc3d74025824a 0x1bc26f81a480d3)) (q (w 0x2340df81a10352 0x1241c1406b809e 0x5f42f6406f8556 0x1ac3d740718a3a) (w 0x84a038c0710a3a 0x9540358185047a 0xd3403c802b0f5e 0x1c7436285f50a3a))))))) (q (q (q (q (q (q (w 0x1f62035c001097e 0x10041558385080a 0x223c0a586a10186 0x7f43db85eb1286) (w 0x139401b81a91326 0x1ce3ad87af0e3a 0x1a342fa80ef0e39 0x43dd84bb0912)) (q (w 0x1c203dc02b0f5e 0x1cc38e80570106 0x43df84bf00f6 0x1c72039c07b0036) (w 0x1edc3ad87af1326 0x1ce039875a80f7 0x1eba026c2510099 0x1b63ad871d00da))) (q (q (w 0x18c18e831702b1 0x184033802500ca 0x15343c882510782 0x12fc035804b0a9e) (w 0x3c15287bf0a3a 0x1e40d882c700da 0x41a6800d033e 0x1a2006c18500e6)) (q (w 0x25c43dd80258976 0x43ad81850e3a 0x45c012400d801a 0x1d6c38e80258f76) (w 0x3410e404b8002 0x8ec18a8216801b 0x1cc1a6807908d2 0x43ad8025001a)))) (q (q (q (w 0x36006821b0e3a 0x1efc3ad84bf00e1 0x41a6800f054a 0x3411e80730e3a) (w 0x6c3df40258096 0x12c38e8001009a 0x16dc01a404b804a 0x8f425f80270d82)) (q (w 0x12c46a87bf004a 0x363ad8001001a 0x17ac29e80cd01c9 0x13c00080550f8a) (w 0x196a012c71d0eb6 0x59415980530432 0x1d6c01287b7074e 0x1c74000800d0022))) (q (q (w 0x1d6a012c7af0f76 0x1ebc3dd800102ca 0x9638e8025054a 0x14f40d0822f0f21) (w 0xb441bd80790082 0xe9c15487af0f6e 0x4438e8025008a 0x1ea012c055001a)) (q (w 0x9e0068011074e 0xf41b984a901bd 0xe9c168807902b2 0x5c0db40458002) (w 0x3400883a705a2 0x11200bc02700f2 0x340088025057e 0x1740ed4045804e))))) (q (q (q (q (w 0x1e4415e84a913a6 0x5fc03a823b08d2 0xf4154871d0f6e 0xb4401380790082) (w 0xf60068011074e 0xafc022821b0475 0x9e013800d0022 0xf401380170d25)) (q (w 0x63423286a8802f 0x1c743d78001006a 0x1eec00680110552 0x5e3ad8025002e) (w 0x11741e08033085d 0x17b4460802f02f2 0x9e28d87c5031a 0x15140ed83b9053d))) (q (q (w 0xbe0068011002e 0x17ac1c58031037d 0xbc3c880f904f2 0x1e450685250076) (w 0x4401387bb01c2 0x1efc25f8017001a 0x267c3d78001004a 0x13c013402f8e3a)) (q (w 0x5c00680110f5e 0x943df84bf0e3a 0x108412a400d8002 0x1aa42d485f5054e) (w 0xd402783390746 0x1efc25f871d0f5e 0x1eec03c8001004a 0x36046802f001a)))) (q (q (q (w 0x264c009806f0f6d 0x1efc38e87ab0dd2 0x4e01b87af004a 0x4c0df89990069) (w 0x123c00080250352 0x1c7400687af009e 0x1241c3400d8eb6 0xcc064401385a6)) (q (w 0x217c00a80a2802f 0x5c0ae82fd0c3e 0x12fc126872f0192 0x1dc41040158002) (w 0x5c00a8019029a 0x56000824d0192 0x960648019012d 0x18844a182550fe1))) (q (q (w 0x8740c2802505fa 0x5c00a8029003e 0x56000876d0e5e 0x5600a80431065) (w 0x62c00bc0570051 0x7e00280150e5e 0x17c00580b71065 0xcc401c82f2804b)) (q (w 0x7ec009803f0092 0x20ca009c4bf016e 0x14d4242801300aa 0x9400f8821074e) (w 0x187c311885f0b6e 0x1cbc0648151052e 0x400280150496 0x5619c832a8027)))))) (q (q (q (q (w 0x82009c0130f75 0x7e0e081bb034e 0x22010c1890e65 0x4c00b84c50a36) (w 0xc3a004c00d0002 0xa9c22e868d0bea 0x284c25d803306ea 0x1c01080190552)) (q (w 0x63400680550012 0x1e01580130002 0x6602e8059008d 0x63414686030c41) (w 0x544009826b00aa 0x15c014824b0042 0x3400380090002 0x93446440078056))) (q (q (w 0x9c400f81e08013 0x16c19b86010bea 0x125447a80510d8a 0x634262824d0012) (w 0x1c009851b0002 0x2638b8733001a 0x34003802d0025 0x543fa401f8012)) (q (w 0x40c684950976 0x7c00480070026 0x32003c0550056 0x1e0038005800a) (w 0x1a004c01d0d25 0x65c0034013857a 0x7611d8006802b 0x1a00fc079000d)))) (q (q (q (w 0x3c003401b8036 0x30405c8008800f 0x7400980188013 0x62007c00d000a) (w 0x240bb853113e6 0x1400780150362 0xaa004c01f001a 0x12fc19c855701a2)) (q (w 0x8c126851d079a 0x3400880cb0006 0x2a001c0090002 0x240018007000a) (w 0x26c00b40038036 0x14006802b0002 0x6 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h24 h27 h56 h64 h90 h92 h100 h124 h125
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462139 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4119,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1161 71),Z2377,Z3534⟩,⟨(R u71 (R Z333 u69 69) 71),(R u27 Z1572 27),(R (R Z2644 u113 113) u123 123),Z3764⟩,⟨(R Z651 u69 69),(R u37 Z1906 37),(R (R u56 (R Z2884 u24 24) 56) u64 64),Z3925⟩,⟨(R u65 Z843 65),Z2195,Z3321,Z4007⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4141,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z1355 27),Z2432,Z3616⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37),Z3828⟩,⟨Z701,(R u37 (R u7 Z1962 7) 37),(R u57 Z3010 57),(R Z3947 u76 76)⟩,⟨Z917,Z2238,Z3372,Z4058⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1503,Z2484,Z3663⟩,⟨(R u90 Z486 90),(R Z1760 u100 100),(R u56 Z2769 56),Z3877⟩,⟨(R u71 Z749 71),Z2033,(R u125 (R u121 Z3143 121) 125),Z3967⟩,⟨(R (R Z996 u24 24) u28 28),Z2329,Z3430,(R Z4078 u96 96)⟩⟩,⟨⟨Z293,(R u90 Z1544 90),Z2567,Z3724⟩,⟨Z553,Z1843,(R u56 Z2808 56),Z3901⟩,⟨Z780,Z2142,(R Z3210 u122 122),(R (R Z3987 u84 84) u100 100)⟩,⟨(R Z1102 u24 24),Z2358,Z3472,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4123,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1174 71),Z2385,Z3577⟩,⟨(R u7 Z341 7),(R (R Z1604 u91 91) u96 96),Z2650,Z3780⟩,⟨Z664,(R u37 Z1912 37),(R u57 Z2917 57),Z3929⟩,⟨Z868,(R (R Z2220 u105 105) u123 123),Z3325,Z4011⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u27 Z1364 27) u28 28),Z2439,Z3620⟩,⟨Z444,Z1723,(R u101 Z2729 101),Z3832⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z1988 71) 101),(R u57 (R u27 Z3014 27) 57),(R Z3951 u76 76)⟩,⟨(R u27 Z926 27),(R u124 Z2255 124),Z3385,Z4064⟩⟩,⟨⟨Z158,Z1510,(R u57 Z2490 57),Z3670⟩,⟨(R u27 Z499 27),Z1773,Z2773,Z3881⟩,⟨Z764,(R u57 Z2074 57),(R u125 Z3155 125),Z3971⟩,⟨Z1032,Z2339,Z3436,Z4084⟩⟩,⟨⟨(R u7 Z305 7),Z1553,(R (R Z2589 u113 113) u122 122),Z3752⟩,⟨(R Z569 u28 28),(R u37 (R Z1888 u5 5) 37),(R u56 Z2815 56),(R Z3909 u96 96)⟩,⟨(R (R Z805 u76 76) u96 96),Z2158,(R (R Z3233 u61 61) u64 64),(R Z3991 u84 84)⟩,⟨Z1123,Z2365,Z3505,(R Z4104 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4131,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2398,Z3591⟩,⟨(R u71 Z368 71),(R (R Z1629 u28 28) u64 64),Z2657,Z3787⟩,⟨Z675,(R u101 Z1934 101),(R u57 Z2922 57),Z3937⟩,⟨(R Z889 u26 26),Z2224,Z3331,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4153,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1447,(R Z2456 u64 64),Z3645⟩,⟨Z458,Z1728,(R u56 Z2755 56),Z3854⟩,⟨(R u7 Z720 7),Z2011,(R u124 (R u92 Z3097 92) 124),(R Z3955 u76 76)⟩,⟨(R (R Z964 u84 84) u91 91),(R u37 Z2285 37),Z3393,(R Z4068 u96 96)⟩⟩,⟨⟨Z163,Z1520,(R u57 Z2503 57),Z3710⟩,⟨(R u27 Z512 27),(R Z1813 u100 100),Z2796,Z3885⟩,⟨Z770,Z2126,(R (R Z3181 u61 61) u64 64),Z3975⟩,⟨Z1054,Z2344,Z3445,Z4088⟩⟩,⟨⟨(R u71 Z320 71),(R u27 Z1559 27),Z2613,Z3756⟩,⟨Z599,(R u101 Z1892 101),Z2850,(R Z3915 u100 100)⟩,⟨Z811,(R (R Z2167 u105 105) u122 122),(R u125 Z3240 125),(R Z3997 u84 84)⟩,⟨Z1128,Z2369,Z3512,(R Z4108 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4135,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R u90 Z1326 90) 92),Z2408,Z3602⟩,⟨(R u1 Z398 1),Z1659,(R u56 Z2666 56),Z3823⟩,⟨Z679,(R u101 Z1939 101),(R (R u57 Z2929 57) u61 61),(R Z3941 u76 76)⟩,⟨(R u90 Z907 90),Z2230,Z3338,Z4054⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4161,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1473 u61 61),(R Z2461 u64 64),Z3654⟩,⟨(R u90 Z476 90),Z1734,(R u56 Z2765 56),Z3873⟩,⟨(R u71 Z740 71),(R u56 Z2028 56),(R u125 (R u121 Z3136 121) 125),Z3961⟩,⟨(R (R Z991 u24 24) u28 28),(R u125 (R u101 Z2310 101) 125),Z3408,(R Z4072 u96 96)⟩⟩,⟨⟨(R Z269 u5 5),(R u90 Z1532 90),Z2562,Z3718⟩,⟨(R (R Z544 u76 76) u91 91),Z1836,(R Z2800 u120 120),Z3897⟩,⟨Z775,Z2138,(R u125 Z3186 125),(R Z3983 u84 84)⟩,⟨Z1076,Z2349,Z3452,Z4092⟩⟩,⟨⟨(R u71 Z328 71),(R u27 Z1566 27),Z2619,Z3760⟩,⟨(R Z621 u5 5),(R u101 Z1899 101),(R (R u56 Z2880 56) u64 64),Z3921⟩,⟨(R u1 Z823 1),Z2188,(R u124 Z3302 124),Z4003⟩,⟨(R u7 Z1146 7),Z2373,Z3524,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4120,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1163 71),Z2379,Z3572⟩,⟨Z334,(R (R Z1600 u91 91) u96 96),(R (R Z2646 u113 113) u123 123),Z3775⟩,⟨Z652,(R u37 Z1907 37),(R (R u56 (R Z2885 u24 24) 56) u64 64),Z3926⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2217 u105 105) u123 123),Z3322,Z4008⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z1358 27),Z2434,Z3617⟩,⟨(R (R Z436 u89 89) u105 105),(R u101 (R u65 Z1692 65) 101),(R u37 Z2710 37),Z3829⟩,⟨Z702,(R u37 (R u7 Z1971 7) 37),(R u57 Z3011 57),(R (R Z3948 u76 76) u100 100)⟩,⟨(R u27 Z919 27),Z2241,Z3373,Z4059⟩⟩,⟨⟨Z155,Z1504,Z2485,Z3665⟩,⟨Z493,(R Z1761 u100 100),Z2770,Z3878⟩,⟨Z754,(R (R Z2060 u100 100) u120 120),(R u125 (R u121 Z3144 121) 125),(R Z3968 u100 100)⟩,⟨Z1023,Z2330,Z3432,(R Z4079 u100 100)⟩⟩,⟨⟨(R Z296 u69 69),(R u90 Z1545 90),Z2579,Z3739⟩,⟨Z557,Z1844,(R u56 Z2810 56),Z3902⟩,⟨Z782,Z2143,Z3211,(R Z3988 u84 84)⟩,⟨Z1105,Z2359,Z3479,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),Z2388,Z3578⟩,⟨(R u7 Z343 7),Z1609,Z2651,Z3782⟩,⟨Z665,(R u37 Z1913 37),(R u57 Z2918 57),Z3930⟩,⟨Z876,(R Z2221 u123 123),Z3327,Z4012⟩⟩,⟨⟨⟨Z61,Z4148,Z61,Z61⟩,(R (R u27 Z1365 27) u28 28),Z2442,Z3632⟩,⟨Z451,Z1724,(R u125 (R u101 Z2734 101) 125),Z3833⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1997 71) 101),(R u57 (R u27 Z3015 27) 57),(R Z3952 u76 76)⟩,⟨(R u27 Z935 27),(R u124 Z2261 124),Z3386,(R Z4065 u96 96)⟩⟩,⟨⟨Z159,Z1514,(R u57 Z2493 57),Z3689⟩,⟨Z500,Z1787,Z2784,Z3882⟩,⟨Z765,(R u57 Z2076 57),Z3158,Z3972⟩,⟨(R Z1046 u5 5),Z2340,Z3437,Z4085⟩⟩,⟨⟨(R u7 Z306 7),(R u27 Z1554 27),(R (R Z2591 u113 113) u122 122),Z3753⟩,⟨(R Z570 u28 28),(R u101 Z1889 101),Z2821,(R Z3910 u96 96)⟩,⟨(R (R Z807 u76 76) u96 96),Z2161,(R (R Z3234 u61 61) u64 64),(R Z3992 u84 84)⟩,⟨Z1124,Z2366,Z3508,(R Z4105 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1253 57),Z2401,Z3596⟩,⟨(R u71 Z369 71),(R (R Z1630 u24 24) u64 64),(R u56 Z2659 56),Z3789⟩,⟨Z676,(R u101 Z1936 101),(R u57 Z2926 57),Z3938⟩,⟨(R u90 Z895 90),Z2225,Z3333,Z4051⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1469 u61 61),(R Z2458 u64 64),Z3651⟩,⟨(R Z461 u26 26),Z1729,Z2758,Z3861⟩,⟨(R u7 Z723 7),Z2022,(R u124 (R u92 Z3098 92) 124),(R Z3958 u76 76)⟩,⟨(R (R Z968 u84 84) u91 91),(R u37 Z2291 37),Z3395,(R Z4069 u96 96)⟩⟩,⟨⟨Z247,(R Z1525 u26 26),Z2541,Z3712⟩,⟨Z515,(R Z1814 u100 100),Z2797,Z3886⟩,⟨Z771,Z2130,(R (R Z3182 u61 61) u64 64),Z3978⟩,⟨Z1056,Z2345,Z3446,Z4089⟩⟩,⟨⟨(R u71 Z321 71),(R u27 Z1560 27),Z2615,Z3757⟩,⟨Z602,(R u101 Z1895 101),(R Z2856 u120 120),(R Z3916 u100 100)⟩,⟨(R u1 Z814 1),(R (R Z2168 u105 105) u122 122),(R Z3262 u123 123),(R Z3998 u84 84)⟩,⟨Z1129,Z2370,Z3514,(R Z4109 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4138,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 (R u90 Z1328 90) 92),Z2409,Z3613⟩,⟨Z410,(R u37 (R u1 Z1666 1) 37),(R u124 Z2675 124),Z3824⟩,⟨Z689,(R u101 Z1940 101),(R u57 Z2951 57),(R Z3944 u76 76)⟩,⟨(R u90 Z908 90),Z2232,Z3339,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4167,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1494 u89 89),Z2464,Z3656⟩,⟨(R u90 Z483 90),Z1735,(R u56 Z2766 56),Z3874⟩,⟨(R u71 Z742 71),Z2029,(R u125 (R u121 Z3137 121) 125),Z3964⟩,⟨(R (R Z992 u24 24) u28 28),(R u125 (R u101 Z2316 101) 125),Z3417,(R Z4073 u96 96)⟩⟩,⟨⟨(R Z271 u5 5),(R u90 Z1533 90),Z2563,Z3719⟩,⟨Z547,Z1839,(R Z2802 u120 120),Z3898⟩,⟨Z776,Z2139,(R u125 Z3187 125),(R (R Z3984 u84 84) u96 96)⟩,⟨Z1095,Z2351,Z3458,Z4093⟩⟩,⟨⟨(R u71 Z330 71),Z1568,Z2626,Z3761⟩,⟨(R Z623 u5 5),(R u101 Z1901 101),(R (R u56 (R Z2881 u24 24) 56) u64 64),Z3922⟩,⟨(R u1 Z830 1),Z2191,(R (R Z3314 u96 96) u120 120),Z4004⟩,⟨(R u7 Z1148 7),Z2374,Z3525,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4121,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1169 71),Z2382,Z3574⟩,⟨(R u7 Z335 7),(R (R Z1601 u91 91) u96 96),Z2647,Z3776⟩,⟨Z653,(R u37 Z1909 37),(R u57 Z2914 57),Z3927⟩,⟨Z864,(R Z2218 u105 105),Z3323,Z4009⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4145,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R u27 Z1362 27) u28 28),Z2435,Z3618⟩,⟨Z440,(R u101 (R u65 Z1698 65) 101),(R u37 Z2716 37),Z3830⟩,⟨Z703,(R u37 (R u7 Z1973 7) 37),(R u57 (R u27 Z3012 27) 57),(R Z3949 u76 76)⟩,⟨Z921,Z2250,Z3382,Z4060⟩⟩,⟨⟨Z156,Z1508,Z2486,Z3666⟩,⟨(R u27 Z496 27),(R Z1762 u100 100),Z2771,Z3879⟩,⟨Z758,(R u57 Z2067 57),(R u125 (R u121 Z3149 121) 125),Z3969⟩,⟨Z1025,Z2335,Z3433,(R Z4080 u100 100)⟩⟩,⟨⟨(R u7 Z303 7),Z1546,Z2583,Z3746⟩,⟨Z564,(R u37 Z1875 37),(R u56 Z2811 56),Z3907⟩,⟨Z788,Z2154,Z3231,(R Z3989 u84 84)⟩,⟨Z1112,Z2361,Z3495,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4129,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2389,Z3579⟩,⟨(R Z360 u24 24),(R (R Z1627 u24 24) u28 28),(R u56 Z2653 56),Z3783⟩,⟨Z670,(R u101 Z1932 101),(R u57 Z2920 57),Z3935⟩,⟨Z877,(R (R Z2222 u105 105) u123 123),Z3328,Z4015⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4151,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u27 Z1366 27) u28 28),Z2444,Z3635⟩,⟨Z453,Z1726,Z2753,Z3835⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1999 71) 101),(R u124 Z3095 124),(R Z3953 u76 76)⟩,⟨Z940,(R u37 Z2278 37),Z3388,(R Z4066 u96 96)⟩⟩,⟨⟨Z160,Z1515,(R u57 Z2497 57),Z3691⟩,⟨(R u27 Z503 27),Z1788,Z2786,Z3883⟩,⟨Z768,Z2117,(R (R Z3179 u61 61) u64 64),Z3973⟩,⟨Z1050,Z2341,Z3439,Z4086⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1557,(R (R Z2592 u113 113) u122 122),Z3754⟩,⟨(R Z571 u28 28),(R u101 Z1890 101),Z2832,Z3913⟩,⟨(R (R Z809 u76 76) u96 96),(R (R Z2164 u105 105) u122 122),(R (R Z3235 u61 61) u64 64),(R Z3993 u84 84)⟩,⟨Z1126,Z2367,Z3509,(R Z4106 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4133,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1254 57),Z2404,Z3599⟩,⟨Z387,(R (R (R Z1631 u24 24) u28 28) u64 64),(R u56 Z2660 56),Z3792⟩,⟨Z677,(R u101 Z1937 101),(R u57 Z2927 57),(R Z3939 u76 76)⟩,⟨Z897,Z2227,Z3335,Z4052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4157,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1470 u61 61),(R Z2459 u64 64),Z3652⟩,⟨(R u90 Z472 90),Z1730,Z2762,Z3866⟩,⟨(R u71 Z733 71),(R u56 Z2023 56),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z3959 u76 76)⟩,⟨Z973,(R Z2299 u61 61),Z3397,(R Z4070 u96 96)⟩⟩,⟨⟨Z261,(R Z1526 u26 26),Z2551,Z3715⟩,⟨(R (R Z540 u76 76) u91 91),Z1830,Z2798,(R Z3895 u76 76)⟩,⟨Z772,Z2135,(R Z3183 u61 61),Z3979⟩,⟨(R Z1073 u69 69),Z2346,Z3449,Z4090⟩⟩,⟨⟨(R u71 Z322 71),(R u27 Z1564 27),Z2616,Z3758⟩,⟨Z605,(R u101 Z1896 101),(R u56 Z2860 56),Z3918⟩,⟨(R u1 Z817 1),(R Z2169 u122 122),(R u124 Z3291 124),Z4001⟩,⟨(R u7 Z1141 7),Z2371,Z3515,(R Z4112 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4139,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2414,Z3614⟩,⟨(R u65 Z415 65),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2696 u84 84) u100 100) u120 120),Z3826⟩,⟨Z696,(R u101 Z1941 101),(R u57 Z2952 57),(R (R Z3945 u76 76) u96 96)⟩,⟨(R u90 Z910 90),Z2234,Z3341,Z4056⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1500,Z2482,Z3658⟩,⟨Z484,Z1755,(R u56 Z2767 56),Z3875⟩,⟨(R u71 Z746 71),(R u56 Z2030 56),(R u125 (R u121 Z3138 121) 125),(R Z3965 u96 96)⟩,⟨(R Z994 u28 28),(R u101 Z2317 101),Z3424,(R Z4074 u96 96)⟩⟩,⟨⟨Z287,Z1534,Z2564,Z3721⟩,⟨Z548,Z1841,(R Z2803 u120 120),(R Z3899 u84 84)⟩,⟨Z777,Z2140,(R u125 Z3194 125),(R Z3985 u84 84)⟩,⟨(R Z1098 u24 24),Z2353,Z3469,Z4094⟩⟩,⟨⟨(R u71 Z331 71),Z1569,(R (R Z2641 u113 113) u123 123),Z3762⟩,⟨Z631,(R u101 (R Z1904 u69 69) 101),(R u56 (R Z2882 u24 24) 56),Z3923⟩,⟨Z833,Z2193,Z3318,(R Z4005 u100 100)⟩,⟨(R u7 Z1149 7),Z2375,Z3528,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4122,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1172 71),Z2383,Z3575⟩,⟨(R u7 Z338 7),(R (R Z1602 u91 91) u96 96),(R u56 Z2648 56),Z3778⟩,⟨Z663,(R u37 Z1910 37),(R u57 Z2916 57),Z3928⟩,⟨Z865,(R (R Z2219 u105 105) u123 123),Z3324,Z4010⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4146,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u27 Z1363 27) u28 28),Z2437,Z3619⟩,⟨Z441,Z1712,(R u37 Z2719 37),Z3831⟩,⟨Z704,(R u37 (R u7 Z1974 7) 37),(R u57 Z3013 57),(R Z3950 u76 76)⟩,⟨(R u27 Z922 27),(R u124 Z2252 124),Z3384,Z4063⟩⟩,⟨⟨Z157,Z1509,Z2487,Z3668⟩,⟨Z497,Z1765,Z2772,Z3880⟩,⟨Z759,(R u57 Z2070 57),(R u125 (R u121 Z3150 121) 125),Z3970⟩,⟨Z1028,Z2336,Z3434,Z4082⟩⟩,⟨⟨(R u7 Z304 7),(R Z1550 u96 96),(R (R Z2588 u113 113) u122 122),Z3750⟩,⟨(R Z567 u28 28),(R u37 Z1882 37),(R u56 Z2813 56),Z3908⟩,⟨Z799,Z2156,(R (R Z3232 u61 61) u64 64),(R Z3990 u84 84)⟩,⟨Z1115,Z2362,Z3503,(R Z4103 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 (R u27 Z1250 27) 57),Z2392,Z3589⟩,⟨(R u71 Z362 71),(R (R (R Z1628 u24 24) u28 28) u64 64),(R u56 Z2654 56),Z3784⟩,⟨Z671,(R u101 Z1933 101),(R u57 Z2921 57),Z3936⟩,⟨Z880,Z2223,Z3330,Z4016⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u27 Z1367 27),Z2450,Z3644⟩,⟨Z455,Z1727,(R u56 Z2754 56),Z3841⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z2000 71) 101),(R u124 (R u92 Z3096 92) 124),(R Z3954 u76 76)⟩,⟨Z956,(R u37 Z2281 37),Z3390,(R (R Z4067 u96 96) u100 100)⟩⟩,⟨⟨Z161,Z1516,(R u57 Z2499 57),Z3708⟩,⟨(R u27 Z509 27),Z1791,Z2788,Z3884⟩,⟨Z769,Z2124,(R (R Z3180 u61 61) u64 64),Z3974⟩,⟨Z1051,Z2342,Z3443,Z4087⟩⟩,⟨⟨(R u71 Z319 71),(R u27 Z1558 27),Z2594,Z3755⟩,⟨(R Z572 u28 28),(R u101 Z1891 101),Z2843,Z3914⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z2166 u105 105) u122 122),(R u125 Z3239 125),(R Z3994 u84 84)⟩,⟨Z1127,Z2368,Z3510,(R Z4107 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4134,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u90 Z1325 90) 92),Z2406,Z3601⟩,⟨(R u1 Z392 1),(R (R (R Z1632 u24 24) u28 28) u64 64),Z2663,Z3820⟩,⟨Z678,(R u101 Z1938 101),(R u57 Z2928 57),(R (R Z3940 u76 76) u84 84)⟩,⟨(R u90 Z899 90),Z2228,Z3336,(R Z4053 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4160,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1472 u61 61),(R Z2460 u64 64),Z3653⟩,⟨Z473,Z1732,(R u56 Z2764 56),Z3868⟩,⟨(R u71 Z736 71),(R u56 Z2025 56),(R u125 (R u121 Z3132 121) 125),(R Z3960 u84 84)⟩,⟨Z974,(R u101 Z2304 101),Z3401,(R Z4071 u96 96)⟩⟩,⟨⟨Z264,(R u90 Z1531 90),Z2560,Z3716⟩,⟨(R (R Z543 u76 76) u91 91),Z1831,Z2799,(R Z3896 u76 76)⟩,⟨Z774,Z2136,(R Z3184 u64 64),(R Z3980 u84 84)⟩,⟨(R Z1075 u69 69),Z2348,Z3451,Z4091⟩⟩,⟨⟨(R u71 Z327 71),(R u27 Z1565 27),Z2618,Z3759⟩,⟨Z609,(R u101 Z1898 101),(R u56 Z2862 56),Z3920⟩,⟨(R u1 Z819 1),Z2170,(R u124 Z3296 124),(R Z4002 u96 96)⟩,⟨(R u7 Z1145 7),Z2372,Z3519,(R Z4113 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4140,Z35,Z35⟩,(R u27 Z1352 27),Z2420,Z3615⟩,⟨(R u65 Z418 65),(R u37 (R u1 Z1677 1) 37),Z2700,Z3827⟩,⟨Z699,Z1958,(R u57 Z2954 57),(R Z3946 u76 76)⟩,⟨(R Z913 u84 84),Z2236,Z3353,Z4057⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1502,Z2483,Z3660⟩,⟨(R u90 Z485 90),Z1758,(R u56 Z2768 56),Z3876⟩,⟨(R u71 Z748 71),(R u56 Z2031 56),(R u125 (R u121 Z3142 121) 125),Z3966⟩,⟨(R (R Z995 u24 24) u28 28),(R u125 (R u101 Z2322 101) 125),Z3427,(R Z4077 u96 96)⟩⟩,⟨⟨Z290,(R u90 Z1543 90),Z2565,Z3722⟩,⟨Z551,Z1842,Z2806,(R Z3900 u84 84)⟩,⟨Z778,Z2141,Z3204,(R Z3986 u84 84)⟩,⟨(R Z1100 u24 24),Z2356,Z3471,Z4099⟩⟩,⟨⟨(R u71 Z332 71),(R u27 Z1571 27),(R (R Z2642 u113 113) u123 123),Z3763⟩,⟨Z632,Z1905,(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3924⟩,⟨(R u65 Z840 65),Z2194,Z3319,Z4006⟩,⟨(R u71 Z1158 71),Z2376,Z3530,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
