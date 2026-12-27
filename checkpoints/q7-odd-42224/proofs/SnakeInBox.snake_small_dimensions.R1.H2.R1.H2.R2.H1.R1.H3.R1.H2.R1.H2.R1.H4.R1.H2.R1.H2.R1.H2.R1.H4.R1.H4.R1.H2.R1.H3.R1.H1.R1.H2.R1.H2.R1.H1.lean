import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2292555 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13422362631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 46734412128261) (lf 140203907735727)) (node (node (lf 112711552868493) (lf 13892911144) (lf 112711552868493) (lf 112711552868493)) (lf 59926672416805) (lf 909391) (lf 1711436585126035516)) (node (node (lf 118207768879251) (lf 13422362691) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607919) (lf 68725987057749) (lf 3227943)) (node (node (lf 4228112407) (lf 15435874404) (lf 4228112407) (lf 4228112407)) (lf 35738221912093) (lf 13208400238163494748198) (lf 3490145))) (node (node (node (lf 4630814725) (lf 1015815) (lf 4630814725) (lf 4630814725)) (lf 100617059360931) (lf 4899528773) (lf 141303419363565)) (node (node (lf 1433759) (lf 11543412780) (lf 1433759) (lf 1433759)) (lf 130304812884133) (lf 123709085556881) (lf 141304358904001)) (node (node (lf 84122707067016) (lf 1015875) (lf 84122707067016) (lf 84122707067016)) (lf 3959840803) (lf 69825498701855) (lf 3359031)) (node (lf 53330676293661) (lf 35738356244535) (lf 1925227) (lf 3260783))) (node (node (node (lf 1122439) (lf 117657945423896) (lf 1122439) (lf 1122439)) (lf 10920724719606218145800) (lf 12175328519692063703106) (lf 1007735)) (node (node (lf 10805715081) (lf 117659958689846) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 52232641372183) (lf 3482023)) (node (node (lf 102815008776339) (lf 14362001487) (lf 102815008776339) (lf 102815008776339)) (lf 12282282134) (lf 6510338129) (lf 3473729)) (node (lf 123705863938193) (lf 96114251522628260181950494) (lf 68727060930661) (lf 3449251))) (node (node (node (lf 110511187435657) (lf 10469670940) (lf 110511187435657) (lf 110511187435657)) (lf 10994520702001000833058) (lf 7315628109) (lf 7986798679)) (node (node (lf 86321931657363) (lf 131953878499386) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 794649) (lf 3227927)) (node (node (lf 88521223397517) (lf 819284) (lf 88521223397517) (lf 88521223397517)) (lf 94905178124558541550665770) (lf 1153045214564941984) (lf 3490125)) (node (lf 93469629776035) (lf 140750441906352) (lf 62129856929895) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 688135) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 112163609419970) (lf 9372026984762365821102)) (node (node (lf 918828891648401540) (lf 11275108392) (lf 918828891648401540) (lf 918828891648401540)) (lf 90673421184014633310388236) (lf 1958095) (lf 14093884496544902529118)) (node (node (lf 118209782145171) (lf 688195) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766673) (lf 68725718556701) (lf 3457321)) (node (node (lf 10805829783) (lf 131956831289446) (lf 10805829783) (lf 10805829783)) (lf 11658630518499585654812) (lf 130857454854342) (lf 3424613))) (node (node (node (lf 10000375941) (lf 85772107743256) (lf 10000375941) (lf 10000375941)) (lf 8486285992611741450374) (lf 128107132035271) (lf 132507191877809)) (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 132505178546321) (lf 141304291786944)) (node (node (lf 17044376608787) (lf 13422420040) (lf 17044376608787) (lf 17044376608787)) (lf 1548437) (lf 123710025195735) (lf 3359035)) (node (lf 87046200935750735069642768) (lf 35738356211759) (lf 7449960491) (lf 3375473))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (lf 97318121824393) (lf 1794255) (lf 1007699)) (node (node (lf 7674638256168252833928) (lf 131953610063926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 14899929238) (lf 3293449)) (node (node (lf 981886983952621714) (lf 819279) (lf 981886983952621714) (lf 981886983952621714)) (lf 12282282134) (lf 53332555735073) (lf 3227973)) (node (lf 123708011454617) (lf 35738356228145) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 7379454313395251101828) (lf 126454307012636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 96218878664867) (lf 14027432077) (lf 8389615723)) (node (node (lf 10537345173) (lf 13087801408) (lf 10537345173) (lf 10537345173)) (lf 35737416572945) (lf 6241869907) (lf 3162395)) (node (node (lf 121506572181645) (lf 17046683732) (lf 121506572181645) (lf 121506572181645)) (lf 12617998506) (lf 6913040483) (lf 3260753)) (node (lf 55528357437477) (lf 1153027620096835744) (lf 62129856897071) (lf 10469212167)))) (node (node (node (node (lf 1597587) (lf 15033171975) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 56630687899719) (lf 62129856946225)) (node (node (lf 647185) (lf 139649252048936) (lf 647185) (lf 647185)) (lf 97318390292621) (lf 62127843418129) (lf 14093884494345342271550)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 132504104607913) (lf 123709890977949) (lf 3309867)) (node (node (lf 14966579351) (lf 139654083887216) (lf 14966579351) (lf 14966579351)) (lf 106115557187741) (lf 130857387475110) (lf 3424615))) (node (node (node (lf 13221666949) (lf 102264782405656) (lf 13221666949) (lf 13221666949)) (lf 31338833174565) (lf 8560226109437932765320) (lf 141303419347121)) (node (node (lf 2214731785) (lf 102266795671606) (lf 2214731785) (lf 2214731785)) (lf 3288719403) (lf 5704933395) (lf 3195139)) (node (node (lf 32437673615379) (lf 123158724870216) (lf 32437673615379) (lf 32437673615379)) (lf 34638441930791) (lf 140202833862815) (lf 3277117)) (node (lf 123705863954589) (lf 69823350956063) (lf 16040943787) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 94568469331996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1044931881915957412) (lf 1925339) (lf 13651140118577370775602)) (node (node (lf 82814444134824463330082835) (lf 13087752250) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 712789) (lf 3162383)) (node (node (lf 51131384602653) (lf 16107044943) (lf 51131384602653) (lf 51131384602653)) (lf 3825655849) (lf 123710025212065) (lf 3342663)) (node (lf 2617548835) (lf 11806208975238779568160) (lf 68726792233005) (lf 3441021))) (node (node (node (lf 24740957888517) (lf 94569274638376) (lf 24740957888517) (lf 24740957888517)) (lf 129205167038635) (lf 15906611405) (lf 8523833435)) (node (node (lf 1237015) (lf 12885590080) (lf 1237015) (lf 1237015)) (lf 91880723694654925561987088) (lf 14967087323) (lf 3326235)) (node (node (lf 8117414155484147122316) (lf 131955757547606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12550750362) (lf 59930162274341) (lf 3178845)) (node (lf 95119098552483) (lf 811075) (lf 69826438291503) (lf 11543085063)))) (node (node (node (node (lf 2483101701) (lf 15435874311) (lf 2483101701) (lf 2483101701)) (lf 127004935774371) (lf 8486430125394151096454) (lf 13577312605488510795824)) (node (node (lf 9961593105864873607174) (lf 11543273516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125925) (lf 101553310987325458780586000) (lf 17181958366)) (node (node (lf 88520954929289) (lf 15435874371) (lf 88520954929289) (lf 88520954929289)) (lf 8855301943827497287824) (lf 121510666272924) (lf 3457325)) (node (lf 35736342749209) (lf 12953559213) (lf 132506789159081) (lf 3441003))) (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (lf 89462576903014139050622984) (lf 647245) (lf 8892402629997261095088)) (node (node (lf 5436088337) (lf 109963377180726) (lf 5436088337) (lf 5436088337)) (lf 4228243499) (lf 5704818709) (lf 3293443)) (node (node (lf 120407194837147) (lf 13422788680) (lf 120407194837147) (lf 120407194837147)) (lf 93696104730989123407855638) (lf 8265145767599913156766) (lf 3350935)) (node (lf 88521223381137) (lf 69823216705583) (lf 68727060930667) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 10469531676) (lf 92919001325701) (lf 92919001325701)) (lf 1400875) (lf 6241787981) (lf 974903)) (node (node (lf 84672462880915) (lf 117660227125306) (lf 84672462880915) (lf 84672462880915)) (lf 62125695688745) (lf 794709) (lf 3293455)) (node (node (lf 85837127663781805736280076) (lf 17046683727) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4362543129) (lf 123709890896033) (lf 3260747)) (node (lf 87650737709102135901454371) (lf 106115557105825) (lf 132507057627309) (lf 3359103))) (node (node (node (lf 86321394720901) (lf 11274838056) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064422562) (lf 1695823) (lf 1711436586065690716)) (node (node (lf 47832446984211) (lf 126456722931776) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783085) (lf 1810525) (lf 3391779)) (node (node (lf 2214846487) (lf 126458870415456) (lf 2214846487) (lf 2214846487)) (lf 68723839311931) (lf 1603340847750348836) (lf 3244383)) (node (lf 95119098552453) (lf 55530505183301) (lf 132507192090855) (lf 12483354682))))) (node (node (node (node (node (lf 1106053) (lf 13422878792) (lf 1106053) (lf 1106053)) (lf 30239321546787) (lf 55531042021381) (lf 140203773485287)) (node (node (lf 95118293049477) (lf 11274977320) (lf 95118293049477) (lf 95118293049477)) (lf 59927477723173) (lf 1712335) (lf 2089087)) (node (node (lf 100615985504407) (lf 13423370312) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 68725987057741) (lf 3326247)) (node (node (lf 6375596055) (lf 16107044964) (lf 6375596055) (lf 6375596055)) (lf 68723839311917) (lf 13208400242012120989734) (lf 3514795))) (node (node (node (lf 10000343173) (lf 1106044) (lf 10000343173) (lf 10000343173)) (lf 127005875298467) (lf 5436416069) (lf 132507192107217)) (node (node (lf 1695903) (lf 117659287601196) (lf 1695903) (lf 1695903)) (lf 6936768500368374268044) (lf 132505178579089) (lf 141304358772929)) (node (node (lf 87971199107208) (lf 1597564) (lf 87971199107208) (lf 87971199107208)) (lf 3959840787) (lf 69825364451415) (lf 3424567)) (node (lf 35736342700049) (lf 35738356244527) (lf 7449976939) (lf 3285391))) (node (node (node (lf 1237127) (lf 123155503644696) (lf 1237127) (lf 1237127)) (lf 10920724719606218129416) (lf 1695949) (lf 974947)) (node (node (lf 11879456905) (lf 123157516910646) (lf 11879456905) (lf 11879456905)) (lf 11879702699) (lf 122609976533143) (lf 3547567)) (node (node (lf 120409073868947) (lf 14362992726) (lf 120409073868947) (lf 120409073868947)) (lf 1499302) (lf 6510338081) (lf 3522881)) (node (lf 123708011454621) (lf 1581121) (lf 62129722662989) (lf 3473785))) (node (node (node (lf 110512261177481) (lf 117658213859356) (lf 110512261177481) (lf 110512261177481)) (lf 10994736874783114616866) (lf 100344827939109294114897932) (lf 7986798647)) (node (node (lf 10268876947) (lf 12483264570) (lf 10268876947) (lf 10268876947)) (lf 35737416605713) (lf 598041) (lf 3277079)) (node (node (lf 121506840682651) (lf 15435874388) (lf 121506840682651) (lf 121506840682651)) (lf 94905178124558541550665754) (lf 9445746397716005126304) (lf 3178833)) (node (lf 1351717) (lf 140750441906336) (lf 69826572574827) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 1106004) (lf 1204359) (lf 1204359)) (lf 56628540137507) (lf 109964384813188) (lf 9372022478413690945710)) (node (node (lf 918828892453707908) (lf 126455112319016) (lf 918828892453707908) (lf 918828892453707908)) (lf 90673421238059478307602444) (lf 1712209) (lf 14093884496544902529086)) (node (node (lf 118209782210711) (lf 1597524) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607917) (lf 68725718491165) (lf 3522857)) (node (node (lf 14966595743) (lf 15436054630) (lf 14966595743) (lf 14966595743)) (lf 11658900734477227884572) (lf 130857454854310) (lf 3457381))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (lf 8486322024707295297670) (lf 114912455614601) (lf 141303419347177)) (node (node (lf 1140957193) (lf 131952938975276) (lf 1140957193) (lf 1140957193)) (lf 8707709974640019669132) (lf 132506252353681) (lf 141304291655872)) (node (node (lf 32437673631771) (lf 13893173320) (lf 32437673631771) (lf 32437673631771)) (lf 12617810068) (lf 140202833862875) (lf 3440955)) (node (lf 87046201075363972919787536) (lf 35738356211743) (lf 109412288176133265261609002) (lf 3408241))) (node (node (node (lf 22541129293829) (lf 10201563160) (lf 22541129293829) (lf 22541129293829)) (lf 97318121808009) (lf 1925327) (lf 1007667)) (node (node (lf 1204243) (lf 12214829110) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 14430027926) (lf 3326217)) (node (node (lf 1286173) (lf 1695844) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 12986944728738600452128) (lf 3293509)) (node (lf 123708011454609) (lf 35738356228129) (lf 68726792429645) (lf 3375485))) (node (node (node (lf 1155085) (lf 131951865233436) (lf 1155085) (lf 1155085)) (lf 102816082665643) (lf 14832738501) (lf 8389615707)) (node (node (lf 10268876933) (lf 109964048269376) (lf 10268876933) (lf 10268876933)) (lf 62126769446953) (lf 6241869851) (lf 3195163)) (node (node (lf 6936696433977169445004) (lf 123159664394326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12617998490) (lf 7181475939) (lf 3342673)) (node (lf 55528088969221) (lf 565315) (lf 69826572574767) (lf 10470088732)))) (node (node (node (node (lf 1597603) (lf 15033491552) (lf 1597603) (lf 1597603)) (lf 88859811120685952352403462) (lf 98530627489893313900199942) (lf 1657386792662171728)) (node (node (lf 385055) (lf 100067101294636) (lf 385055) (lf 385055)) (lf 130304007577771) (lf 62128917192777) (lf 141304358887647)) (node (node (lf 2214797321) (lf 15033983072) (lf 2214797321) (lf 2214797321)) (lf 132503030800529) (lf 123709890863261) (lf 3326251)) (node (node (lf 1318945) (lf 17046683772) (lf 1318945) (lf 1318945)) (lf 12685107373) (lf 132506789404873) (lf 3457383))) (node (node (node (lf 13221798021) (lf 105563317338136) (lf 13221798021) (lf 13221798021)) (lf 22542605918217) (lf 1044945627757707400) (lf 141303419314385)) (node (node (lf 3288473609) (lf 105565330604086) (lf 3288473609) (lf 3288473609)) (lf 3288719399) (lf 5704933445) (lf 3227907)) (node (node (lf 10404368998033204142098) (lf 13422592072) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 140202699612375) (lf 3309885)) (node (lf 106113677910169) (lf 34638576148527) (lf 130857723322538) (lf 3359091))) (node (node (node (lf 84122371432581) (lf 100066027552796) (lf 84122371432581) (lf 84122371432581)) (lf 1044928033423917192) (lf 1053962173398220994) (lf 1040503)) (node (node (lf 10134659219) (lf 109963645616186) (lf 10134659219) (lf 10134659219)) (lf 35737416622125) (lf 794711) (lf 3211535)) (node (node (lf 51131384569877) (lf 16107823216) (lf 51131384569877) (lf 51131384569877)) (lf 3825655833) (lf 141302345490641) (lf 3162443)) (node (lf 2885984291) (lf 11806208975238779502624) (lf 110016382146554406048989228) (lf 3473789))) (node (node (node (lf 42334217805837) (lf 100066832859176) (lf 42334217805837) (lf 42334217805837)) (lf 102816082649251) (lf 14832738445) (lf 8523833403)) (node (node (lf 30238247673875) (lf 117660629778496) (lf 30238247673875) (lf 30238247673875)) (lf 91882494582086001678942224) (lf 14832853147) (lf 3522845)) (node (node (lf 8117414157133615890572) (lf 14362312790) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1548349) (lf 1603340847750594628) (lf 3244381)) (node (lf 11342749859) (lf 1614019) (lf 110620845065368920025317422) (lf 11543830572)))) (node (node (node (node (lf 4630585349) (lf 15436144742) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 8486466157489704943750) (lf 1657386792661942320)) (node (node (lf 1302673) (lf 13087637548) (lf 1302673) (lf 1302673)) (lf 103915460059277) (lf 123709085556937) (lf 140754603065566)) (node (node (lf 720660063086346376) (lf 15436636262) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959873587) (lf 123160135041180) (lf 3522861)) (node (lf 53330676293663) (lf 12953559197) (lf 131957033582792) (lf 3309933))) (node (node (node (lf 188423) (lf 10201194520) (lf 188423) (lf 188423)) (lf 10920724719606218145828) (lf 745551) (lf 9445818464107209818288)) (node (node (lf 5436219409) (lf 12214460470) (lf 5436219409) (lf 5436219409)) (lf 7449468971) (lf 12544200348022960848916) (lf 3326211)) (node (node (lf 102814874558611) (lf 139651399532616) (lf 102814874558611) (lf 102814874558611)) (lf 93696104703966975552176150) (lf 9371954918371161129118) (lf 3375425)) (node (lf 106113677893785) (lf 69823216705567) (lf 68726792478821) (lf 3375481))) (node (node (node (lf 110511187370117) (lf 13087506460) (lf 110511187370117) (lf 110511187370117)) (lf 32438747504683) (lf 7315529805) (lf 8523800679)) (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (lf 62126769446959) (lf 696393) (lf 3326223)) (node (node (lf 85837127663780156267462668) (lf 17047347326) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 3825541145) (lf 141302345474209) (lf 3293515)) (node (lf 11208532131) (lf 141300197728433) (lf 131957302051020) (lf 3383707))) (node (node (node (lf 95117487743109) (lf 13087604776) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 663631) (lf 1711436586065690684)) (node (node (lf 84023517438318590189256710) (lf 131954281152576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030849709) (lf 68725987057755) (lf 3227941)) (node (node (lf 4228128799) (lf 131956428636256) (lf 4228128799) (lf 4228128799)) (lf 33539064438813) (lf 1892455) (lf 3277151)) (node (lf 11342749829) (lf 55531042054213) (lf 140203907735787) (lf 12885426183))))) (node (node (node (node (node (lf 1204357) (lf 1695751) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 97926090784102505085681668) (lf 140203773452463)) (node (node (lf 112711552966797) (lf 117659019165736) (lf 112711552966797) (lf 112711552966797)) (lf 90671650296583557193433100) (lf 1695943) (lf 69827243663455)) (node (node (lf 118208171548823) (lf 1695811) (lf 118208171548823) (lf 118208171548823)) (lf 97318390276241) (lf 68725987057693) (lf 3408169)) (node (node (lf 6375858207) (lf 1015908) (lf 6375858207) (lf 6375858207)) (lf 68723839311901) (lf 131407277777063) (lf 3375461))) (node (node (node (lf 11074084997) (lf 17046683655) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 44535120437257) (lf 132507192107185)) (node (node (lf 1695919) (lf 123156845821996) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 132506252353737) (lf 141303419248833)) (node (node (lf 87971199090824) (lf 17046683715) (lf 87971199090824) (lf 87971199090824)) (lf 12684927125) (lf 69825364418591) (lf 3473719)) (node (lf 53330676293657) (lf 35738356244511) (lf 7315742763) (lf 3309935))) (node (node (node (lf 1368199) (lf 10201366552) (lf 1368199) (lf 1368199)) (lf 92919941079177) (lf 1794253) (lf 974899)) (node (node (lf 11879587985) (lf 12214632502) (lf 11879587985) (lf 11879587985)) (lf 11879702695) (lf 14899929286) (lf 3211529)) (node (node (lf 981871590655615122) (lf 15033172047) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499286) (lf 6510321745) (lf 3547567)) (node (lf 106113677861009) (lf 35738356260921) (lf 62129722662957) (lf 3539321))) (node (node (node (lf 110512261243017) (lf 123155772080156) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318609451) (lf 14832771277) (lf 25233899576)) (node (node (lf 10537312403) (lf 139650460008506) (lf 10537312403) (lf 10537312403)) (lf 62126769446957) (lf 1794139) (lf 3326231)) (node (node (lf 86322065875085) (lf 16107044948) (lf 86322065875085) (lf 86322065875085)) (lf 94905178124558541550600218) (lf 1153045214564843680) (lf 3211601)) (node (lf 55528088969251) (lf 1153027620096835744) (lf 62129856929839) (lf 10200743943)))) (node (node (node (node (lf 1335431) (lf 14362001415) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 112163408068740) (lf 1974385)) (node (node (lf 253969) (lf 131952670539816) (lf 253969) (lf 253969)) (lf 97318390292645) (lf 62127843418185) (lf 14093884496544902398014)) (node (node (lf 7895918115861830975622) (lf 14362001475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132503030833297) (lf 105180088500219139439820828) (lf 3195179)) (node (node (lf 10671579287) (lf 139653412798566) (lf 10671579287) (lf 10671579287)) (lf 12953559227) (lf 1071984270166769830) (lf 3539301))) (node (node (node (lf 13221601413) (lf 94568200896536) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 1044949476249747652) (lf 132507057856721)) (node (node (lf 2214731789) (lf 11543740460) (lf 2214731789) (lf 2214731789)) (lf 8707709976289488437388) (lf 5839167571) (lf 141303352131776)) (node (node (lf 32437539397651) (lf 13422461000) (lf 32437539397651) (lf 32437539397651)) (lf 1499191) (lf 140202833862871) (lf 3522875)) (node (lf 88521357631641) (lf 69823350956087) (lf 16040960235) (lf 3441009))) (node (node (node (lf 22541666164741) (lf 139648178307096) (lf 22541666164741) (lf 22541666164741)) (lf 128104447385737) (lf 1794243) (lf 811091)) (node (node (lf 1812127763) (lf 139650191573046) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 122060220711062) (lf 3178765)) (node (node (lf 51129505521691) (lf 15435874383) (lf 51129505521691) (lf 51129505521691)) (lf 4362543159) (lf 123710025212113) (lf 3211591)) (node (lf 8265006124671624773776) (lf 35738222010417) (lf 68726792429613) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 10469998620) (lf 24740957921293) (lf 24740957921293)) (lf 102815948431523) (lf 15906480325) (lf 8389615675)) (node (node (lf 10537312389) (lf 12885549120) (lf 10537312389) (lf 10537312389)) (lf 62125695639569) (lf 6376087579) (lf 3244315)) (node (node (lf 8117414157133615939732) (lf 14362116182) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366643761306) (lf 6778806307) (lf 3391829)) (node (lf 55528357404677) (lf 581699) (lf 69826438324327) (lf 11274616839)))) (node (node (node (node (lf 873787397950718084) (lf 819207) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218610196643) (lf 127008023060679) (lf 1657386792662171696)) (node (node (lf 647199) (lf 102266124582956) (lf 647199) (lf 647199)) (lf 103915460059301) (lf 62127843385361) (lf 140754603065566)) (node (node (lf 84626873552489231146975240) (lf 819267) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 132504104607889) (lf 123160135155916) (lf 3391789)) (node (lf 35736342749213) (lf 12685107357) (lf 132506789404841) (lf 3359083))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 31339370061863) (lf 1044949476249747592) (lf 9445818464107210014928)) (node (node (lf 5435957257) (lf 12214362166) (lf 5435957257) (lf 5435957257)) (lf 7449485359) (lf 51132995625029) (lf 3252619)) (node (node (lf 10404369013426501148690) (lf 126457259802696) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 93694038668630720082395158) (lf 140202699612319) (lf 3326269)) (node (lf 123705863954585) (lf 34638576148511) (lf 1941613) (lf 3391859))) (node (node (node (lf 92918464454789) (lf 102265050841116) (lf 92918464454789) (lf 92918464454789)) (lf 1044931881915957384) (lf 1679437) (lf 974951)) (node (node (lf 10403094675) (lf 13893058618) (lf 10403094675) (lf 10403094675)) (lf 62125695688749) (lf 712777) (lf 3244303)) (node (node (lf 85835946946058649289785356) (lf 1015887) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35737953443865) (lf 123710025113761) (lf 3195211)) (node (lf 2886000675) (lf 11806208975238511067168) (lf 110016824881924623630434348) (lf 3506557))) (node (node (node (lf 9887797112474236461060) (lf 102265856147496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167022243) (lf 15906480269) (lf 68727731888189)) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (lf 91882494649641645491191824) (lf 14967070875) (lf 3178785)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 35738222026797) (lf 1603340847750594596) (lf 3277149)) (node (lf 11611185315) (lf 1630403) (lf 110621361578709332567638062) (lf 12214255623)))) (node (node (node (node (lf 1409392645) (lf 16107044871) (lf 1409392645) (lf 1409392645)) (lf 127005338443943) (lf 1646665) (lf 1657386792527724592)) (node (node (lf 1433745) (lf 109962706092076) (lf 1433745) (lf 1433745)) (lf 130303739125901) (lf 132505178579145) (lf 17114710238)) (node (node (lf 720660063086346376) (lf 16107044931) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691405347) (lf 1826911) (lf 3178801)) (node (lf 35736342732825) (lf 106115557073053) (lf 128108541313192) (lf 3211631))) (node (node (node (lf 319495) (lf 13892780056) (lf 319495) (lf 319495)) (lf 10920688686960707141640) (lf 876623) (lf 9445818464106941382832)) (node (node (lf 11879456909) (lf 13893025846) (lf 11879456909) (lf 11879456909)) (lf 4228243495) (lf 1761367) (lf 3350935)) (node (node (lf 120407060603027) (lf 688207) (lf 120407060603027) (lf 120407060603027)) (lf 93696104730989123407757334) (lf 1843297) (lf 3408193)) (node (lf 123705863938201) (lf 69823216672815) (lf 59930565189677) (lf 3408249))) (node (node (node (lf 110512261111941) (lf 109961632350236) (lf 110512261111941) (lf 110512261111941)) (lf 32438613270563) (lf 5436448781) (lf 8523800663)) (node (node (lf 46731190509587) (lf 12483067962) (lf 46731190509587) (lf 46731190509587)) (lf 35737416605737) (lf 696345) (lf 3424531)) (node (node (lf 85837127663781805736230924) (lf 14362001492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1531963) (lf 1153045214564942032) (lf 3342667)) (node (lf 11476967587) (lf 141300197630113) (lf 130307833036972) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 109962437656616) (lf 95118293082253) (lf 95118293082253)) (lf 59926672416811) (lf 647239) (lf 1711436586065559612)) (node (node (lf 87421443301523) (lf 12885917760) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783081) (lf 68725718605909) (lf 3309861)) (node (node (lf 6375612447) (lf 15033401440) (lf 6375612447) (lf 6375612447)) (lf 68723570860077) (lf 13208400242012121219142) (lf 3318163)) (node (lf 11611185285) (lf 55530236715013) (lf 140203907735783) (lf 12886007872))))) (node (node (node (node (node (lf 1335429) (lf 1695879) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 97926681079912863791333380) (lf 8855513644349823500462)) (node (node (lf 918820095555379332) (lf 123156577386536) (lf 918820095555379332) (lf 918820095555379332)) (lf 90673421238059478307651620) (lf 1827023) (lf 69826438225983)) (node (node (lf 118209782161559) (lf 1695939) (lf 118209782161559) (lf 118209782161559)) (lf 132503030833321) (lf 68725718556749) (lf 3424553)) (node (node (lf 10805829787) (lf 17046683748) (lf 10805829787) (lf 10805829787)) (lf 68723570745373) (lf 128108608413863) (lf 3391845))) (node (node (node (lf 13221568645) (lf 17046757502) (lf 13221568645) (lf 13221568645)) (lf 6715398561535624495238) (lf 5436416009) (lf 141303419363561)) (node (node (lf 927837191354318982) (lf 11543543852) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707655931444491223180) (lf 123709085524113) (lf 141304291786976)) (node (node (lf 1269787) (lf 17047249022) (lf 1269787) (lf 1269787)) (lf 1548453) (lf 105784551419033653416149022) (lf 3522871)) (node (lf 53330676293649) (lf 69823350956091) (lf 7449960547) (lf 3342703))) (node (node (node (lf 1630343) (lf 126454038577176) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 1925325) (lf 1007715)) (node (node (lf 14027202705) (lf 126456051843126) (lf 14027202705) (lf 14027202705)) (lf 16040468655) (lf 122060220711062) (lf 3227913)) (node (node (lf 981886983952629915) (lf 15034081376) (lf 981886983952629915) (lf 981886983952629915)) (lf 12282282134) (lf 6510321697) (lf 3195205)) (node (lf 123705863905425) (lf 35738356260913) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 7379382255801213173892) (lf 10469802012) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994736881380318601250) (lf 15906513101) (lf 8523849851)) (node (node (lf 86321931657349) (lf 12885450816) (lf 86321931657349) (lf 86321931657349)) (lf 62125695672337) (lf 6376104027) (lf 3522841)) (node (node (lf 121506572230805) (lf 1015892) (lf 121506572230805) (lf 121506572230805)) (lf 94905178124557991190806554) (lf 1153045214430625952) (lf 3244369)) (node (lf 55528357404707) (lf 140750441808032) (lf 69826572574823) (lf 10201653272)))) (node (node (node (node (lf 1335443) (lf 14362402902) (lf 1335443) (lf 1335443)) (lf 88858040197222780681601030) (lf 1630279) (lf 62129856946257)) (node (node (lf 385041) (lf 11275305000) (lf 385041) (lf 385041)) (lf 103915728511147) (lf 62128917192781) (lf 14093884496544365527102)) (node (node (lf 7896026205551422750854) (lf 14362894422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751733905) (lf 105181121517887267174711324) (lf 3260715)) (node (node (lf 14966579355) (lf 16107143280) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 127558852591782) (lf 3359079))) (node (node (node (lf 11074183301) (lf 100065759117336) (lf 11074183301) (lf 11074183301)) (lf 26940786663461) (lf 936859236700815496) (lf 132507057856689)) (node (node (lf 5435957261) (lf 139649520484396) (lf 5435957261) (lf 5435957261)) (lf 1433647) (lf 6107603027) (lf 3187075)) (node (node (lf 50031738724379) (lf 117661166649416) (lf 50031738724379) (lf 50031738724379)) (lf 31339772796967) (lf 123710025162911) (lf 3244349)) (node (lf 106113677910173) (lf 69823350956079) (lf 15906726059) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 92369446043676) (lf 22541666230281) (lf 22541666230281)) (lf 792726454291169416) (lf 1925315) (lf 811059)) (node (node (lf 5570224147) (lf 105565599039546) (lf 5570224147) (lf 5570224147)) (lf 1071953480082866342) (lf 6510272597) (lf 3326221)) (node (node (lf 33537319477269) (lf 15436734566) (lf 33537319477269) (lf 33537319477269)) (lf 31339772715033) (lf 141302345490653) (lf 3227975)) (node (lf 1335331) (lf 11806208975238779568176) (lf 59930162339885) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 139648446742556) (lf 42333143965709) (lf 42333143965709)) (lf 129204227498147) (lf 13758931085) (lf 8523833451)) (node (node (lf 702645114753925252) (lf 13893107776) (lf 702645114753925252) (lf 702645114753925252)) (lf 62126769446929) (lf 6107586587) (lf 3277083)) (node (node (lf 8117414157133615939724) (lf 126458199326806) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103366643761306) (lf 7181492323) (lf 3424597)) (node (lf 10773096719422698307588) (lf 680003) (lf 69826438324271) (lf 11275395112)))) (node (node (node (node (lf 872488965) (lf 1106020) (lf 872488965) (lf 872488965)) (lf 100616656707747) (lf 7896134315035445444742) (lf 13577312605488510795824)) (node (node (lf 647215) (lf 105564659515436) (lf 647215) (lf 647215)) (lf 95119232770189) (lf 62128917192721) (lf 17181958382)) (node (node (lf 84122774184073) (lf 1597540) (lf 84122774184073) (lf 84122774184073)) (lf 8855234388183685070992) (lf 123160135155868) (lf 3440941)) (node (lf 53328528793629) (lf 103916399599773) (lf 128108608430249) (lf 3391851))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 31339370061861) (lf 1044949476249731208) (lf 9445818464107210014896)) (node (node (lf 3288604689) (lf 13087719478) (lf 3288604689) (lf 3288604689)) (lf 3154468903) (lf 6241820741) (lf 3285391)) (node (node (lf 102815008792731) (lf 131954818023496) (lf 102815008792731) (lf 102815008792731)) (lf 93696104730989123407855654) (lf 140202699579551) (lf 3277119)) (node (lf 123708011454623) (lf 69823216705591) (lf 62129722712165) (lf 3424627))) (node (node (node (lf 110510650499205) (lf 105563585773596) (lf 110510650499205) (lf 110510650499205)) (lf 1044931881915941000) (lf 5436448837) (lf 974935)) (node (node (lf 10403111059) (lf 12482936890) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 712729) (lf 3260687)) (node (node (lf 85837127663781805736280084) (lf 1695868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4362543145) (lf 141302345490593) (lf 3244363)) (node (lf 3422904355) (lf 11806208974138999439392) (lf 132507057873069) (lf 3539325))) (node (node (node (lf 9887797121270329483268) (lf 105564391079976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053937981860438178) (lf 8707854109071898083468) (lf 68726792364093)) (node (node (lf 47832447000599) (lf 12885721152) (lf 47832447000599) (lf 47832447000599)) (lf 97318524526761) (lf 122060556427418) (lf 3277089)) (node (node (lf 2214846491) (lf 15033204832) (lf 2214846491) (lf 2214846491)) (lf 35738222026781) (lf 1603336999258325028) (lf 3211615)) (node (lf 11611218085) (lf 1613893) (lf 110621361574202983892762670) (lf 12214919222)))) (node (node (node (node (lf 4630618117) (lf 16107233392) (lf 4630618117) (lf 4630618117)) (lf 127005875314855) (lf 44535120453701) (lf 132507192107241)) (node (node (lf 1695889) (lf 13892943916) (lf 1695889) (lf 1695889)) (lf 97318390243469) (lf 132506252353741) (lf 141304358904033)) (node (node (lf 87971199107220) (lf 16107724912) (lf 87971199107220) (lf 87971199107220)) (lf 3691405331) (lf 69825498701911) (lf 3309873)) (node (lf 35736342732817) (lf 12684992669) (lf 131957033337000) (lf 3244399))) (node (node (node (lf 581639) (lf 10201235480) (lf 581639) (lf 581639)) (lf 10920724715757726105608) (lf 876635) (lf 9445818463007429755056)) (node (node (lf 14026940557) (lf 12214501430) (lf 14026940557) (lf 14026940557)) (lf 7449468967) (lf 5839052823) (lf 3416479)) (node (node (lf 120409073885339) (lf 1695828) (lf 120409073885339) (lf 120409073885339)) (lf 93696104730988573316399126) (lf 6510338141) (lf 3440961)) (node (lf 106113677893777) (lf 69823216672799) (lf 68726792478765) (lf 3424633))) (node (node (node (lf 92919001391241) (lf 13892812828) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 6241755205) (lf 8523800631)) (node (node (lf 46731190509573) (lf 126456320278586) (lf 46731190509573) (lf 46731190509573)) (lf 26941055115281) (lf 794697) (lf 3211543)) (node (node (lf 88521223397525) (lf 15033172052) (lf 88521223397525) (lf 88521223397525)) (lf 34638710399019) (lf 1013431976714698912) (lf 3457357)) (node (lf 11476983971) (lf 106115489988768) (lf 1957999) (lf 3441023))) (node (node (node (lf 112710479126669) (lf 11274936360) (lf 112710479126669) (lf 112710479126669)) (lf 33538393350181) (lf 778319) (lf 14020088513050138345532)) (node (node (lf 100615582834835) (lf 139650862661696) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 68725718605853) (lf 3211559)) (node (node (lf 6375596059) (lf 139653010145376) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 13208400242012121219110) (lf 3342687)) (node (lf 774711505958748292) (lf 55531042086981) (lf 132507192058031) (lf 1597447))))))
set_option maxRecDepth 524288 in
private def p2292555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cce333867c9663110c2248518965f012408e46d78f461b5a596c4c10b012b263298ac89657136426e8842965311c428a4b2789b213444b54b2589e60daa591c6570cb223024e8c4a913a12c8603e816a961f176431d4b0396062c3a206c3f308192c7e1c783e4963b164c2fe863c9637052c28c4b198bf6175c31d4b17882a131258ac10109912c4e1008250948b0d141a1810314892c1e2078b06962303fc08d4b0f8c7a18fc23885ad08a52c360dd81c90a2d2c2e27884c4961311ac232842c93db177c4f64b0787ee10b2582c4d112d9279643d89e5109d2c0e1f983f50859288e1878a229603017c06449af888e26ba57fc489090618f257ec5cd0b92260a57dc4510a29181610e86050b15146e024823e8a2f146c222851695f316c413b4af784da078257ac13b02d92bce333868c95e301f45784a6f94c629bc578c1b902e51d263dc874895df019412a46c78f721b1a576c66d15d7141433e4ae995c625fa3aec75d08812b9e4268ae589ba25a2571c4d912d12b162b48a9d158a15d2570c21b06852b7e1bc89ac95bb0e6c1954adb8c96193c33f8ad98f1615d256bc065086503d607a80f313712b561fd8ac295a719ec568c9f90c392b3e18482f9014d0bc6178871d8e3a0262517c5730f1728bc3c546e78b8219ea361c6c30dcd1b4e3698098947b15a42be4709947a1c22360c6c10e112b3604c87630f8e1b42565c21f06851c1e3e087069593196446647578eae1102563c19d07a12b1650e8704958715a42b94ac1820e132a55fc3fb0af12ab606b8aac957b06ec0b94abb820e0d1255cc2d107bd046608c824e956f166431f4ab5842e0d0a3bac375079d1d663ba86b788821adc3ac4ab384021602558c08505590ece10283b3066d2abe16481df04f12ab60c68148955719fc3238574955309c415549dd836a2772553c107068d2a963318209066d2a8e17285c91545292633683b70cbe292433d4aa38cda0e8433d8aa1938e0f3a54fc5750c8e19ea54ec209047506960d289fb0cf52a6e06a84f302891cde0e2830f07cd0f0604c83c10dae1e8c39b4a99934e19ea54bc0c5014d2a5608284c8952714a42624a918206029a547c3ad079d27864f0872885ff0bfc0534a8d8bfa2a1e20a858894ff2a1c53f8864950f2a1c33244c3898610ba545c4d110c12a2618a8301014d2a1e540886f0cae196443188530a5a2a0c4148a85820e1322541c4dd10c12a0632986648ea7031416380a68d5f1abc3a9844094ff13644304a7d820e28ea106c5690ae903e619c833701f2083410589b894f7125c30e4a798836165c20b4a778cce19ea4cfc65f075a179c4cf4a75816602c41ea46918b46169c2b9468f8d2219043474a738ce60d82538c6450c961a32537c07d14c529b630082ff0c7929ae0dd81bd11e929a616682c704a91dbe3e0876e94cf197c1db833894cb192c33e4a6394c227640534a6184d60da252fc5e70c25297620a84cc94b71d542204a5987260daa52bc4d9125929561ba88e294a725f41c188a494a314b434c4a4f876e23fa526c51f0d19292e0c3836a84e7085413981e094931a34523c9f70f95280612a81db04ad1e3e500878e948b086c0534a4384da0a92520c1f7060e095a51fc6550cae211c20a8840947b1b043e14a3b882a132a51cc7c3136e28b251bc6670b9a19ea51ac6bf145928ce3a183d6946319b433e49a58516269433d4a2f8f621f4a516c5690aed28ae00a83f307ea10ca514c21b0681289e10b8340944b120c24284348de71b0c37949a58fa61c663d887188f0f26943c34a2385fa029a510c4d91141287e3d58a1d8f9e1e1a50dc4d912c1273626c88828e871d0c4e68664943310542c746eb8f921baa38ac7cf0e29285e50b8303060e23ea50bc897062222aa35fc7870d7e1ef43324a15860607dc127470d8f921c32485c90b0029284e25284349423202c49f80a691a312942b347898f821e223fcc8d10ff20052507c5cd12cd283647b81c912ed1c3e3d1870e941707240914a0989a22582503c8770392221a502c3110c79280e0c7814494031f6c3d449ff876e1a324fec09908821b4c3e4875493f7271c1eb47818f061e024fcc7cd0f55279e4fb87a88fb3279c3ec47278d861c9a4fbc7db0fb11e463c889f58f821f7a4f9c7c10f7d27c64df87ba93df06741eb49ed8a3a1a22391c7c10e4527ae10f858e93d308242bf49e78fb61cea4f2c5130a22114a4f1c4d7125d1ece328867d0f6627863ed87ca93bf142433e49dd838e029a4edc7b30ca1276609b836a93af198c2bf864f0675275627c867893a701f415646db8ea21af604c86bd0db5274603e80c8939f077c11549cd8d861f124e5c2ad0552077413c49c987a2271e39e87cd8f9e1f324e2c7210f75270e331856903d208242ba89c18afe1e144dfc7db0f1d1c863ed8720937b001400781fe93771efc3e0873e9373000404c86b10f921b4a35ac0010d671ad435949b78f621e2a4dac6c30e8526ce07883388edb1f3c3b649b18002110435987b90ead26be2288518935b19b433d49ab8cf626a633289a78f9a26963e787bc8e3b1b443e3871c9347165410f82549343077413b844f889e00524cfc209069615fc3278336933b08342f4857e9337266c26984df125d266e4b584d51261266626984e11081265e4ae84d312bd26563fb834d0ff9) (ReplayFast.packedGroup 6 0x1fae49f87ea979f2cac5ba8b5e979b190c3324bcb85c20bac44b4bc9877e0ef43694bc783ca15d25e2c37703420f425e1c1f51562004a00cc23b0032090245ac0e501da1ed23bac3a70ee90fbe1f7831b11692f0623d84810c352efe168823a977b06641d283d087470b5c1d183ce97771ddc2934ba58ce6060c5d24bb982f605f43464bb7890211fc34443ef87de0fc44ed4bb58ce60ee42f5868a976716dc2bc83ff0e8d2eb64408bac976307f41954baf874e1a325d6c009002600443c94bab874e2e623ecc7d907a12ea62f3865b0d1116de2db856b0ae92e9e2f185b70c292e961dd868c9747279c30a47eb80121faa5d0c5df0d2d2e264778b88960700245814b9f875e0ec435c4b9d83d215d25cdc8bd0026002400887b0943f287c30a4a4d8ce629325ccc67317252e5e33983a7079e1f645c94b958916158a526c65d14992e4e32d85e70d152e463318209171f15a42c04b2780122c9a026c04d047d2e3616f806d05152e060048b8097170b841214b898026004400487ae970f171455f4b858b5202643d285f29707103c2634b818022004c3c1477585ba1dd25a0c9f70d152c9e00980110ff12c0e00980110f311fae00987ea94f31a2c2ef859094c71dec29349b984b626e252dc2e10c39278e04d8316939f197c19b49998a0a06840ab4927831a035c087492385b616e44fe491f8cce1eec3e287bd13ee26d43e68af307a20f3c33e817d09ce149c05b86bd0efd246e1c783df159e245e081834492270c0c1ef490f8bb60ab2485cb4d0021241e4a384e1107922de45b8946920724ac26f894691d326644b584d7108522de26989429137226c4f1883891371354271884090f721ec42184e3126121ee27084df1071216e261855e906f018425480c8853b0a7414c8034903f015406447ff871e0be418487fe900722242e0888c8fff029c09b836c8fe71a0433d84ff0a1619a43ab4143828611323f7c93f04da09c400487eb80221f023edc26b04da114c05347cf872e2c923e4c6a116811f1e1cb8a62802b207c00a47b990261ee23dbc8230f6d1ed63f387b48f631fdc3d847af8ffa1eba3e0c80b12151e8e40787a28f43206c3d047998fd61e623cbc8170f2d1e5641387948f271fbc3c947838fe61e0a3bec8030ef91ce62428a78806f00dc39c43f5808e0fd23b4c045139d106e242841a882f121420b4419890a1062229c8070ed1104e23e83ed0825004e00984528013002422940118022114a00ac91f00291ee648980148f6f248c00a47b5906e00523d8c8b700291ebe47480148f47243c00a47a1923600523ccc85b00291e5e48b80148f2b249c00a479390f600523c1c89b00291df648180148ed3241c00a47398ffe0052226c44d00290fd61fa801487e70fcc00a46618e72198239ac7390e691c4e39c87128e071ce438146f18e721bc2372c7390dc91b3e39c86ce8d971ce436544418efa110204cc77d013100063be80008e971df43a546c98efa1b223b0c7a30f411d7e3d187688e031ee438046fb8f721bea370c7b90dc11d3e3dc874e8e8f1f2452d46b18f921ac23a2c7c90e8d1aee3e386ba8dd31f1c374470b8e8a1c2a38dc7450e3519463e0865081a31f0406846dd8f9e1b7236ac7cf0da907663e781d88da31e0c36844638f62118a3adc7b10f5d1be63d887928db31f6c36c46518f6e194236ec7b50ca116ae3cc85aa8db31e542d546d58f2e16aa231c75f08c51b463b0846288831d6c22041d98df20762068c6dd01a1026636c80988d771b4404c46b98daa0262000c6b90001198635d800081f3198407c4a6f872e29ba57fcaff160503d601d80f48eab12043aa4aa387062a8a57cc6550cc92676331899c93cb22044f24a7987ea29e2533c31b14cd084e01e8212841f00f41074211807a08422fac4810be9101e1f584068be712042f945f7890217da293c47f0a4d10161f5840480a300e40284413807e104a24cc47b093103ee01d80fa8ea712243a94069808201a2033c04100cd0436021810c821f010c08749cf8592273a114c0450451181e2448606844f0114113422b808a08aa4cbcb27132d14ee243853a88130fcc204440b87e6102a304c4890c1114e6243853888370fd420d441787ea105a305c4890c1510661fa841895370b2c57c416782ce2a6a4fac487090627d25bfc6a107cd2df62f38b7b8ad215fa5bcc4cd12852dde3518b758a5a158256bc41515ad1b5e36b8098859f087416746b18d6200025b9c055049d27d62af89468f7f1efc4fa868a96e3184c30e85e305da27f25b7c26f05491cb63a2872c8e531f6c3944b6d88ce03225b5c6290d35276e3ed89da85f70c3417d80a696d316c413c49d184da0da2376c06113a11ace09980010d661bb23aac4410be61d543e4879c96cf12942af4b6593ee1eea5b1c05f16020494239802901152d8628e84c496bf134426e884096bb042c1a24b5b89e21a625acc47108e60aa25abc107098d2d56021804506812d4e556811e96a301940924b4f872e2d3613883689697199c54089a70cf12d2623284710c752d1e061803496830e445a083e4968b05141b54b438a4a148c4fe4b41872227645444b3f8d4217f431b46f58dea026259ec4db09b224c237ac6d10f8e1bd259dc6030d2d2ce6082852f098d2cde24384830ac9282e021804114152cd610485e70b05)) (q (ReplayFast.packedGroup 6 0x2b4a62dc7cd14ed28f632d85e7147931661a6866498af10bc1fb857298ab0e0c1e74c5388d61032366cb930c8e15f235dc6bb0d9a01d2626c66f1899314612080490245313e5e38260989b19c44fe4c4b81e2131a624c5c50c291e3e3c7857c988f22c433688ca988b19443e84c438756066e0cd83d098830b942e483d3138e19ea61fc2cd0d2d0c4e1648312987b04ec1b5431383be09da17fc31305fd1b6e1fb842e840f15fc2be82070db6104a61dc4a5086d30e6325868a95230d0c1a28225152106962de81a4986f07a417085c515892c3e18e831f0d61128e18684a3161d30d633c86690cd61d724fdc9fb0d0130ce1cd885498631a244f38612985f29dc616c9f90c2930ae33383ad0cbe1a32614c30b073a0f92613cc1d0b9a30964db87d30cf5308e33d89f90c2530861858c1f87320fa260ec5cd1739306e16682268de30d841b185a502661bc43ae4c198b920b845694c0d87320f8a5e7c8a5073a21925d7c85301da1ec25b2c109147527be17589ee947f137442243db926210544b5413182620f6a4e9c30913a52846508889486bf2ff41af4a118b9a23720d2c56b173904c65ec866d026206943f3883f107a284426d8b2b16be2f3c2b385611072213428e852f094e029c51f882f06860b141f34a3f8ca60d441db8a3f16ca1a32508c83f0cda20cc1ab8379147e1eec3de89f70f9a19f42808843179e1584426851d0ca62eba468c3a5181a0f420d2c13117b213740d28a1111a1305e386879d0be52dde29385f30ec21dea508c35b0cda138c27084d7125a257c4ae85670ac22ddc253851d0a5e25a4508865315021eec4fb868915e6177c2f383b712c622fc20a82250b21069626e813117b223c40d288d192ca138c4684c1581da03943e04c13864215b436e41a586f20d6c33682eb12c217040d28ad312be122c2b34c11864612c436e42bf857e0ad411d4c0f8cda0dfc4ef4c0d82ee0d8a30dc5f70c35302e15a8754980715ac2b943b386360eca2f2c2d90bc92f8e11d885b84020d0a405c7570ada1ad2098c13107b720c426e88d686bf0b5c4fe819907620f4216bc2d7075e0f3a098cbd9101620fc5f1866d02620d7c4248c0b18060d7c4248a3f06a220bc41e87e70cf61f4c3ad8c0d07b60e6441682e115a6185424584db16562d7c41c86a316ba21341a283430bce04244238223044a1ed40538057019200b442d4c0d8cf61f4c3ad835f109220f43f384db16562d7c41c86a3109a0f7c1a283430eb20b44162810915a6185418b848b0bce030c423885b04460fcc01880330655302e1b98131147e0d44417837d105a1f9c41e875916bd30261118342976b15cc11bc4b70cf104c633687bd0f9a04c433d867d0a02210c3528c03109104c6098837306fa20b442282370b8221241b3c30b07bd08de1b9837f108a20a43e1875b0f7a1f3450e866d0cf2140442186a510920d4441784db16be12dc41c85730af215a40f18237108e0cac30a8415116a177c1118590826304c4424835f8d4a2caa098c7bd0f9a19b46048c0306be0df41b9866d0f7a1f3450e86790a02210c351884d06ce04c2389c31b17fd04c641d88350cda1ef43e68beb0cf213f43ae87bb13ee194c5da8747105a20f43f287e7026219843898175159e0f7a389c7c30eb61f14385883b0fca20d45b886d3017602d412181eb108904c633687bd0f9a2fac33c84fd0eba1c4c3dd89f70ca62ed413187470eee1c0c28087c30eb61f143858729026213445b886d30a4e02ec05a8af30d1209041db85e704250d9e5e3884482630c8c1dd813106cd0d7e3de87cd0f7627dc33685b90cf2140442186a3109a194c1af884497c720cc1ab8be3147f199426d8b2b16be194c41c884d147e14b42624be390660de41ab883b0fca20d433687bb0f8a1ef44fb89b50f9a0e8c33d867d0a02118427e88431816212434f884d0ca60e9c5f183d1079e168c5dc82e913f9302e41983790cda1ef43e68c098cf6300e2e0884490172f6440584dd12ca300c3528c0789c2257a602c31b1549300e1ad8c030f7a1f343e289b50f7627dc49e8909101219b4478837907462ef45fe867b0cfa1af42308c050eba13ec273895f0d3e25a432983a715e5301647883790cda300c3de87cd0cf616ec4b04c038cca1384329895f0d3e25a2600c3b70d152ffe1db83668ba7174c3cdc4410f352ff61748bfb83460f5a5fcc86b073e22aa5fbc865073e22925fac98312ee1a7c4c34be38ca60e9c345480b86b62f643368be309ba23c44058bf50f7a1f345f0867a97eb2a0427089690d46257a5f9c2d10c292fc6271892c962f178c345480b86fa22841b988f106b619b4270895f0d4625a43298a810f7627dc27184d7125a2574405868d1732147458b89629017202c49f83b7117e1d661ef8b5d159d1b563ac850c86bf15ac2f186d506be1a2a5f7c39b073221425f6cadd053e0f7a5f5c5070b8e19e25f4c0b90c392f9e32c8ac90d46230a5f2c47b0902184a5e3c56d178d2f8e306866d07860bac1bc86ad0d52137426b895d0a5a157c2458ad317c317044b04bdf9292245440a89fc937726ec1e74bdd89ba212a5edc4130b012f664258bd789ba259a5eac08508ed17962f28614976716dc5d985c30e8d2f4e19186b4959b185430e82bf159a12625e8c9570026002400887b691a3138449688d112bd) (ReplayFast.packedGroup 6 0x199435f87bd129e28742c9857912560fec49f4d4192a628943158d310b6a255c657895b0ca6348c6a0866506b634ea6a0cd370906121c3de87cd0cf213e42ae4d3f9a42251c69ec69f195d34ee59b883c916f2d5c45b4b3783922cda69cc13b08a534de24384890cce1a744ad4d3192a634b44408d31060e1224241863d1a6b1664699c92b09b624fa698c9530c5628920b2c16506dd34be17189fc8d7f1afc1064d2d8896110c2ee4d2b86b20f3a694c4c51285349e33384490896120c243844314ee19e41c384f91606070c2b14d25863e03cc19d4bb592b6196c333894b0ad219943de8a1d0f9a2ed449f4d239a42251a512c93f09b628944954d2189b224fa68fccaf12b5347618d89cf138b27143324d1b86ae2a6654c8af89a3333cc0068007014e04dc64049c7870631544e38a369a2f0d344394a1f943e083268ac4dd1065344e26e882a9a2303a4195464589fa26c219ec1eb08062eba19ac33d0c8a0cd2687c70b04813436136822303ea0782685c64f0c860cda5b0c9bf13ee28f45d4840f16c1182616386089a0717045a54cf3872e274257bc21915ed324e6498a8099e3078c2ba44298852162c20d4bcd910e0bac4bd4baf8b8215e257dc6410cf5273e1db89ce957f111c57d442b8f1227cc5e6857484eb22fc26c88c3038610ac13a887309ba136c41788b901d22d42215c4d91186070c35183e284eb08b44658cfb119223142e0814b119a136446181c304ea078c0f4832b112603a40728baf1a062d2c27c89d1026109d667d88c91196231467888cd045a17040e18275085620bc098835b152713e45a5442b8386232c67d88c511922afc0b684db09a2047c09288b911822ab42948a930856157a55fc8cd0cce170427c86790fa21e2465c8abf118e22e426888c107c610542a784c484eb070c67d88c9119623146788add119a199c2e084dd105e342c27c8cf30cf21f443c48abf1172049402d82749a17070c0b98af500561ec4684c1dd06d133c60748cf0943f179c50f4d078c7a119c31b4d058b9a07a44d24d0386b603a44174cfb99f61a940e183e29a0304dc0b54cff81060ab267ec789041933ee4618cf989b222fa67bc68d05821a2267ac0990f4909d661e836904ea1ec2679c5110a262e6a678c4dd105d33be41784dd117d33b613582a2837f04fc1b54079837e01e40b94af581c60e540de8af499d7261c1d688c49663172c281868093eb2cc44fa46f58dea06a2655c1f503fa1eda654ca7115492bde0f88af6988317642eb8bd08bf309c42eb85f90b652f9609f84f686bf00f41af45418cb615025b8c3831881248e1778922959b2f945b8435f97822b321aac35506bd2fb61cc8bec87f30fac1fc4c618902318263dc66318f52d0e23f8b4297870e7c5e14aed86fe2bb262cc65918b132162ec8c8497fb0d545fe4999870a26625b9c30516e528966548a249917197c6554c798d4231e24e9c39d13a52e062c98c8a916b03a445a4b27913e2e022c3c8d5164d011602285868e73011c39c441b808e106a20cc047083133a61cb817302da020c09d879499c3256c0048ce08453077c1144ce78e1608ea672c27106dd338e3c5867e99c3256c00980110f2927be1aa89ee852b01ec0028033004a0a54146829906d6032423b81630289337e05c80b70c312dce0fc8b729433087c2cb8a1885ab171416a861499bb170433c4cdb8b92261220bc047082d2e665ae80a6948f291c5cc4cd98f9a1a02266c10909990ff61cb813b02e10fe61fc83fd1361335e2da86368f1f1e3c3094cd58f161a02612c5c1184a32e202ac30500aa334e0fc825699a3087c1a34ccf8b9229da666c65b0bce170430a87a9068626fc1008b7a93db105454389ed0989332e32d83af0be21a2a664c46d0c7d331e33385c118e133160f981fb0f29330e1db8a4c998317046174cbf870628da218c43108da103265ec5df0b1932ee47882e5114131d62e08c75197317041064cb78cbe2f2436985210d190cc61988b92996717043338cb2996b196c5be4cb38cf232b632d8cac99630e7c1954caf8912121c34a4cad8bce1f2c4df8b7a99570c6c1db833e9953110c2418485004e10b2653c06504ad297e03182568a831f4c3ad87cb13ee179c52f85410d1132961118346994701a40914ca1823e008c09145878b0e10625a0c6670cb6179c53b8c2f0f960f245a04027804e1032061c2510186094a64fc66715d52c0e42f8b02952f061c54b4c9d91ca0dfc4374c9b890a121c2664c9986f60d8a5b7c5d716dd325e33485bb0cf53256100824e901715ac405434982060d2256ccad9146d31b627f8c6c9927269c53b4c918e12090a3c3c7870ae9323e0818122991b04940c48120990706fc6414c8b8bf22a1a644c31104a1321e2fc858a990b0c1c5584c83835e029a640c16d02d611cc04440b3816602d430e4c7f87c60f84634875298d731ac33d4c7d8bfa1a5a09cc13909ed31ee55282090c9e15fa63cc6010d2d31de18386368b7f19a42df867a98eb1e2c53b4c738e4226fc19d858101e2103c2654ba397461a2a638cb930bce2e8a637c4fb18db19ac33e41a785d2069c1eb4c6b8c8e15ca634c18906892b46568868098cf15cc632c6470cf1318e1d783b113f916e62dc8c6292470b6c49189fd18c719a433d4c618bd6178c4fe4c5f804e00cc1294c5d8b82))) (q (q (ReplayFast.packedGroup 6 0xac3e340a78056029a224c08505462d64017817288870b4412b43198a222f92126c6430b8a2e720b2c98b115a17e44c7414785ca0dd4052c34d07420f3a034c701173d00ae4ab893f0056256c05288ef1a461a8c526402b8056183434181470d4e14f40b28d31107a02944778069144a27d40748bb5049a04920b2c0a511de00ac3068683028e1a9c0e48d44828f0294477893f1a8a136459b89468003000437e81ee814b059405288bd129600ac2e08905100a11e432c834d18b226ac3e287bd0f86192c32386690cd626d450e87cd0eb615cc0a3868108be0ea41d5892313fa2fa41eb41658056183422584430bb601a41b9837907060e1446a889f10be07dc0b2832a80d301a444041718e5226d43e68363079e234433e84eb1245051e01585c1014a22f4482880508f20d3462c87bb0f8a1ef439089b5143a1f3419c83cf07a231ac340817905de0b6c22f89fc814b02944a540d980ce093a052c0a506b20362052c147014a253a0a3c02b0b8234dc54c40a580d222042428489043e1642051c5c70d01027e076808302e101a64ab8d37028e00ac116860d090a029404f8487129617044a188ef063201a44d586571a5101a603480a312ae1124225844306e60e141bc83831606161c44f836f1a821f6a4a1c9570056252c2e0893f028e347c4ad8a8119262d2c26c87bd09f2251c3e689cf0146255c11684490896110c1b588d506fe2c0c0e1813101d205b20a3c351117a0d6c06cc83d1a7e250a034c0a300d20d6c1a8883d117a038c07f80d880d3051c03486650f7a032c4a5893f0f9a28740158957120a201423c85c1178e0cf433c86610c8e30d41ff8572828f051c4ab802b00d219943de8a1d0196241440284790cee252c5e3893f09fa141c19e86b50eae12dc601414792ae00ac56e895700d2051c05184490896110c4d5866d06d6161a481c2eb079d13362e3850b0d01051e1b98069001e00ac4ab8485090e051c46a866d12060e6444f85c913560d4445e84cd1287250c268893e9207255c007814711aa19b41b98069005623bc1ab8add135501a624284870cb222f432b8068828f028c052844b072609dc1b840a38892112c22181470b0e028c481838d11dd240e1ab80a306e62de2051c4490146240c0a280d71a42349c4a54d2186a23482693c9570056170448184490886112c5818d1f127e256c2848b4a95bb17044a549038896112422181470b0e35141168add06ae240c4774d1f890e122434e4add8896112422181470b0e04ec6a28957045a00ac30680a5013e2de448188ef06320e0c68f490381d200ac30680a5013e06ec1ef8add12060c5a68fc89f1a821f6c1b44b798056255c24384890d3a252c4ad890f8b82324a0a3cd450056255c22480a306ba051c0a48aad121e2de433287c5136a347c47782eb06f20f3c1d08d21868a22f268fc1bb01c2047a5bcc0e106ae23bc0dd811e921f1214243865716f1201e2e4867a8fb700ac30688070146027c22584430fb6020c4874bc583760f7a5dac0e915b9254e0ef8226916f0e0c613402b80562892241c9f30cc9114e07f8346805700ac4ab435587422f12034c4cd128500ae45b89531a42251c034802b117a0d3462c87bb0f8a1ef44fb89b50f9a114c1c1889f1a42251c2258449088622dc4a98069005622f41a68c590f7627dc3e289b50f7a1f3422983790b0e120c581839f06a9114e482880508f2349c4ad8667075a2a3c346868b14ee2ccc1e885a3056a11842738452890724144028479070a31b4693895b0cce0eb4547868b14ee2ccc1e885a3056a1184229cbb9016e27f2015cd21128e22dc224844b088600ac1b9838306f20e1444f858716060d565da8953090612240b2832b03fa07d4229813b06de0a3414b863b02d6156c0b84165900e028c04f80e501da1f6c22981f502ca0aaa015c953128e01a40158d35110101a63298d1f0d3e256a015c3571a6e112422584430cca26ac3de87cd0cfa24fc28484fd160634cc4a989470f8a26d469b87bd0f9a19f427c8d2712b611841168905100a11e404f8487073e34b41aa883d037a03a45b38173065600ac0fa80691622114a696c5bb1295349e69e895299ff082419a4903851a07d40fe8d3906d922de5da89530906122447788b711021664188863b0d4a240a657c1f919fd326e0fc80290559273e1b98399146e227a483c1f7065522de4778bb512a6120c2448d2d116e22f448389470d4a18ec18589cf113d293626e8d3a939f1964657895b12ae19943de87cd1a4d241e483895692570c6c4e749078a7a241c4a988ef1a5a22dc45e844b0892110c52685871256028c2698943071a326c08083df03762d12495c30b113e252c2e6892a949b22f4526895b0d4232ba526c6590cca1eec4fb8721090a121c1db8a67149a03c45bc48b791de22dc6a2cd31107935060fa81fd08a534c626e893e9a4f34c469348b792a622dc3528b369a7f12142438b569a5b254c1a8835b117a20f469686a5116f121424388b69a5b34b44ab4d33913e34c62e6894a9a5b34dc1ad883d176a254c24184890c760c2c44f894b1a5a309c2b4894f0b262cdc4814d2d8892112c2218373070e2c0c620c1bb07c52ed66968d311a8223bc1ab8953144a16d42248c411a66253c69f8bb49a67164c6994d1f8ca6347a6a1c27b0bb924ae32c835103d2) (ReplayFast.packedGroup 6 0xd0c1ab821710e936766cc83571b37366c0fb81f303f61e0a6cdc87103fa07d43c9444d9b322d5419580e901d60d141a1836b06d2040c0ef844d0289366607f834487930e9c1d683c9106220bc416835716aa20ac0fb832b068a0d0c5708ab514b22114069821f031a1ed442380a709b6015466688390b3221226c7c6830786363a084c1090991365e1958cf3116936561448d9384b20da26c8c0a90895363e2908b2a9b1b0b2c4e54d8b83f607cc00a4d89909e21c467980e501da1e4a35dc0170d75361e339866f0ce20e2c39a875c9b0b0b2c3054d8383e607ec3da4d81857a15fa365c6cb0ed534be2df8d2e9ad314246b44d7f8962276a658c20119651c763a4840485e71c741794b2d88be2cb25f1c4e1165620fa574c3c717c5288e0748cb08a431484574461b81c603ac3ca45438f3a186a290c54311ea35144618a230a4135f620080df097503e658780f8944725f44af84d1167a01945978a2310ca14245998d7b8fa234464f98c5894470d341d688131022251451182af123e3162597c97d070a2cbc0748864965f0dcc4838a528d9b179c4df89f70d9928ee0fd87b68a8714846a284d9117e23c41d68967069a28ec43085430fb30dcc1c18b2f1141150e1a68667075a150c33e853f0a8e1f645794a2381d2288c64680a68a871f2c3eb89f7136a150c5794b2f83ee34424cfc48108fe1a3a342c1f903e21ec21a5c34b075a1a144cf45218a42257c47a88871a8a230c4be899706960eb433287bb13ee2bcc28e8111128a2444408801912f235b459e46df85ba07a459783d480330d2c1d68af90f761f1436f870b003135e60d0838507a128ee0d085051ad10cd651d8415066935de4568379112935762f38d5c98f73184626868a97631a3c346867118c11e4625684b101f51c9602d80348e4703ac5d846858d0a1c8c3258aa48e47179c5c986850f2231ea37cc105098d1a1639187df0e4a1be410486851725267e1d685e70d1e1f8c3f087270df2267a672c13b19ca0042290c5211a9535d6104858313ae312e2078c4a9ae708245bd4d7185660ad461ccc39066d290e0fa8a428f37038c07587b08a43265c29089cc8aef07ac2bb45219a8a358c25e879b075a044426c852112ce19943dd89f715e614746b68d6f89be24b26b6c9f70e4235b2290c52112c535b620a8a5d066b03c419a4cf983fa1e5a53cc19305d20f52290c52115f10cd619a83390402192c53c479b9a8a33e22eac6bf145a0ffc3cd85d49ad70ba40cf83d49ad30e144e48b32807700ec01e83349acf191c3c34d6583fa1f026b1c35706a222ca60dc2dd18a92cb623085788b13163c2c481db18351b8e05c86f48dbf26fc3908209195233fc6858b2c803326fc39083ad04122a946548cff18f60c7418f81830be203ec36f86e300321ac22bbc4030aed32a639089f7195114861d685209ac30eb41d388b094732be41fd8a389abf0fec51645218f8a1c2c3dd89f7137e1c841048aa519fe31ec6858581063e29c401d84810be20fb429080fb0dbe1b8c58780198dae0ba400c4d5d937e27dc2bf86471751356e07180ff0241355e2cc8d569ab3213c43488510ad2309a6abc4a9086935561758ccc972f0bac5cb4d5384b207826a8c4d912c5353e1c988ac9a4f04dc6934d4d872a08a263bc2d7186a0f4463b83d69a9713644784d498ad230726a3c4d312b9351655d89969a830e046414b2f8486064c59745438a860f4266cc7bd0b82336269fc79d0be934f60f8824f05ee0c140534d3b8436093a69cc1f303f61ee269bc3d1079e02dc16986f481c3039c07087b89a6b07cc0fd87ae9a6707cc0fd87c09a6307cc0fd87a29513017c0dc811a835b06b454446858c8e1a142bf448796aa03a42434d2d85f60ab2114c36906860b2411445b384e216ca694c3cf07a20ba437a4d27835a05aa691c0b10de928960208a249643002c09d8b21014d348607180eb0f5d347e284895e9a3307f43dc4cf7870a31b42df8c830eba06540cf86bc99070d5c16e83d698ff13644ae4c7785d22e7a61ac195033e1ae2616c0830f812fc667b87550d112fa65aa844a978707f43ca465d92d219744ae4b37966e1a625ccc8ad073a21b203fc07f02e52a5e0048013152d2de616083c096b31444289894a963b12a458e4b378a6e029a299c5330d392c0e0e281b3014d2bae030812295bb17044534acf8b2a31da34ac5330d292a5e00887b49523047c092810500be029a546c3a905b60f3a544c1b9014d268e004801100261e5a376c2ff13450c3618681b90dd929be31a80c70c6d29365aa8488948b170443347ff96aa1ffa511c0611445289603080a6944706e409249f5985a19ea4eec65b0cbe231a4e7c5a31815256e26e8bf092af164439c858a929f16542fe858c9297002400880130f45251e17089909287004400480130f7124fe008801300121e8248dc5931519242e009877c920b1a6434b85370c02029a477c6410dcd235663f8696917b17f42c5489f8c822baa015c02b1a3122060158a2290bf00ac54b483d80562e62402c02b19051ffe0158a9085ff00ac17f47db80562f0a3acc02b0eb100260158008802300ac00847c98056242a3e3c02b159d1bf601587fe802700ac00945c78056246a2c3c02b0f9112260158a4485f700ac17d4487805629ba242c02b151111e601589dc8897)) (q (ReplayFast.packedGroup 6 0x19943e287bd136a1f344ef8b530cce316c33287bd0f9a2fac5a089df0f861d6c50e87c50e1626d43dd89f705d6279c34183c30d52363c29e87a90d161a341ea85df0bd614740c98bb916fa170440a89810dea29d412082010b22162c2cf8415085215925becb4b0c3a13e45ca47a986f20bac3418b7d174e1ea25bec84511ba33ac574c373089a078c57447a9875e0eb417586670b822d2c6e68bc70c3a13f43ae87030426090401c80b50f512d4e5a0866713562a3c59983cf0b82231427c83a7108a219c453848711b91bfe1bc8b96869713741a543c78a0e172c33c434b96a60f1c447834b131d0f1e62d8b7d078e223440e8951123a006446443c78cce179c37f8c4b078e370e345848389061f7a625c5c10bce185424187ac96fb222440a8915129200644624b5398b62d4c4c2898f109619943dd89bf16fa08042688aa712e52d4e6258b529aab03a408f4c4b8af62aec6254b5396a631d6268897096a713445a94c4b9b8620aa5a9c8851aaa25b209ec13d16a51bfe2f38cc105d601a216dc7210d9a312c19c41d18ae6300c2b68d0b0e8e1bfc10840698bce17043338a7718ea2e7c61187cb05de0b6c23d89bf13ee2df4345803d03a20eb403446cb80a21b2c24c490b802200244854dd3881606c4001803305f62ac20bec17d0de93746041801497d30e5c5f444ed89da1d526e7c611079d07560ea82109b9b0fac1f88572989f199c3e587d713ee26d43458af3079e0f442f5817d05de1bd25e0c13b1b8a05b23d4c3af07621b4c38683a705d6318c6308ba70ad61ea43d586d9143a313a11cc2010471279e5db89e717813716288851319c90d2e1a588ca841f0b5c1e8817d1a5101a6034820e9b87212c42488471aaa211262dc35900b92c1e2cc82ff14be086c1284a5f8b320bfc52f80a680bb01cc02e8b071b760d3468b8c5b1b8a363c26d8dc300ca284c20a8dc189a237026dec1bd01d204923eec667197e1f7262dcdbf118a345c26d8dc30b2e17041e685df09a22a1c6e04ba38cce2d043eec9df112631c442943cd8cce1a2c5d187dd079a316a6dcc0dd09752c1e02e80731b7236f45838dcb869a231a6e4c41b14252c1e5838dbe9b8b0d3446444798b32019423c8252960f136c6e18d8f160e0d346e2447984ae0b1417f84791b8f04140914dc580ca232446285990ad2290461d889307ee32fc2e68a2e9b870d3445c4b07960e36fa6e0c34d118136fe1a688ca960f199c5c987dd0f9a2c1c4ef8b41198d36f602e8dbb869a20ba6dcc05d1a2f0f0c6b18d169b63017c0924c4985ca31224abc21f12ad2fa65788be893d7023c0d4405d80ba27ac6d88acb1b6936de268892e9b6b2aec6d9c4d112dd36c602e83571b5b2aec6d3c4d1110927ae02e89eb143d333e0f18d9b1b16171410643d38b6a0832171c381033e0b8c1e949eb80ba01cc4f58ccf09b6199c2bd8d8f1b4e277c6d580651ab636b45098abb083536be07587989b5b260c4358d8b197e03a45fc832a9b5724cc42e8cbf18e222726d3c57b0f9627dc579851d09a2369c0328a851b53106c4b88a138b32284a6d3c41916ae24ba667c07300ba333c3338d8f1b4e277c65f835710e2213c0de80e91446047c07f8d9a9b4f15a43e589bf13ee2bcc28e835709a22214559c10716ae0d1c2078ab2999f0d5c44449eb8cce2e4c3ee87cd13be2d044f58cc7160f17045834cc790ce229c638c1f714452d061c18cce93bf0e144ef49eb8c1a27ac583c66716820f3463849eb86ae200a02ec84b06ae20ac02e884709b620e42cb89eb082a2d7a02ec3571056363c663884916aa21145af84db1072166425283430402085c10d805d148220b41c185cd160d017602e80630f6a029c2978108960f15a453b87cb0fa226fc3c48581160e15ca663c66700e62e4c3ee87cd108a331c2e083cd14ed369627e867c973f179c6604b4588a22d12039c3ad00e62e7c4654d9d83e61eda5cfc073144f212c50fcabb079713444b943c983d2171450f4073879201cc1e583ad06ae21cc1e28d8f118a28dc2e687cb0fa227dc3c48a27118e199c26d84d1117223042cb89ec944f0f141d6856915aa15cc5a088b907ee2324032859918751bae51b85cd0f160832258c875072a213a244c84f03f61e62203c56917390f2e1ab80731b1e0f2c1a2810716aa13442448884879703ac07184d1068a041c4428ab50f450636028823c80e70f1433383a710620f240c683951052142433e87d10f121dbc3eb86f30f9626fc1d6882f06ae20ac0398343108a087c2e688470ad212e42b9407386ae20ac1d6882f10761f941e283cb07620ebc1d3815d02ae01c4039806d173e1b4c3a4874f0dd612c425d84d109b6101c20983430402087c5c78846896313bc2588134831b0e9c41883ad105e09ec1e2818d03c60d5c4158845146e17343e88789041a2b2c423418d86560d5c1a2834306d60da441580d3031a085c18988b508a205121e4c3a70792212c5138d9d1b47353c4714a27875a232a1e4c3ad074e0f243cd8a271ac20e4c4494a27874e363c6d1889506ae21d46d280e3144d36965aa84898912017c0e38124944f2d5407587f9042e289c08181171a79368e1c98da19576367e26888a28f3720c41c9882c87930eb41d383c3079236746b18d61112621cc0fb89d10f360caa6cecd991b3a0cac22680eb0ff2) (ReplayFast.packedGroup 6 0x215445b8895144607f40fa876f9b321fe201fc6ef045a15ec01f8d4d10cd00fe116857b04520e543b7886c807b00fc01e85808edf0e4c1ca8d588ddf194c62d8af90f8a26d43d386730cce238c4108955130a31dc36386ef0edd1e9e3298c5b15f21ef43e68a1d0f8a26d43dd89f71a5e2edc4ef89211042261463b85690d8e15dc377876f11c60e9c608868b0d6a17b460981e5095e17523b7c8ad1a9e1c0e2268d9919551bbe57c87bd143a15a42bb87c50e1626d40f482dd1a82357c121819f00a1169e42585a7105621143778373070a0de41c18b7d10611bbe415866710761f943298c5b0cca2a643de891f0b9a1f341d3879b13be2e8c41845a78af6194c62d822d15f2169c1b98379045220c22d3c6670f7a1f344ef8829143a20ec3f28d8f0a7a316c33e820f0a0e13f442283a710622d5441a883b0fca352464b882d1b22318a09ac7030f4d03e607c813482b7035c08f413586f20c6c3338c5b1a5e35a44ef8195033e1f2c3eb87210e5227dc4da892b14e61a2c54782b3170903e63338c5b070a35a428489df032a067c3e587d70fa21c844fb8ca9136a1dbc5528cff0d16332c63b831f0bda1b8407c80fa803f199c6c7853d18b634bc1c28d690a12277c0ca819f0f961f5c3e889f7136a1bcc3b7868b0d1a2a3c15a86d701321b4c3bd86ef0f4a17cc21f85a70a4e12b43d9831f161e04d406f84bb003e056a07cc6d3095a03e46be8b429aaf25cc083884a9a7b05cc04187b09a5f18340e8c65303a1348e512842e8b872aec1a185c3110934760bc86f499d736bc195417982f22ee43258338987327dc39085eb040a30e2672c99f1032237c339868d02fb0f441e780b702f9313e1698ce4852b111414a4aa18cc6313a1e4c2e1079110ae2e0842a8d770e0c550403980721aea674c6631ae52b5e2cb8ad699cb0e0c6974c7b933e31ea07cc03b01f10a5604d8294999f197c6b64c4f86a235d2625c22d199d30d632f8d1c8eb32d543ac4aa1870a2a82371c47b0dc5202e32d8d5c8d7702ac35d43f187e2202a590c39716412fe66798ce8826308b40984bc1872e2f025f1c00d1a791afe32a86be97631a841f14b3980c6355a521c3931485289e1cb8ce4913f0e1444f409f873e027a13ac39b04e9254e29e8be28f270e6448342c98592254a326c05f049d163632684ba898300e401e87ed05d60902085c0430216029a177c2ef05b7067c1eb41d189ba053e0a781d1131e1e4c4258c5b1b1e163451388cb05b6262c26086cd90da136c5f4893889830e041bb8bb111c50b6e2f386650f761c844fb86cd0d161a3c325851d0672130416d8972944f0744513458d90961e4c41189551042316c6c78a271196134426d8973127201946de886d17f2262c2cb8415086a2ce425380a714d208742c64bf98cca1eec3e286cd136a104c1e88a8d0e9e30d25d8c8ad03ee353c57b832b16a703ac07187b68f271e4c42541d183a22d4c5a0491f8cce1eec4fb868b0f8a26d462d8d8f0a7a13441e782b5123d2d4e6c781d10cce2d4c4ef886b029e36f40328b9589b624da5a9cc5b13512d0626e884893cf2324221cabb18e90d2e0c9848b0ac9074626e814f0d060f0c3548c5b16a6279c1a5844303a22a843dfc6670cca2fe43df4aa186f22ec2221c38305ca2a845a041d198b6199c6c789e70cca1eec4fb868b17f217ac579851d0f7a1f345f58b4117262edc50e87c5136a1c841168cc70b8237345a584f909fa312c5ca81d107f636ac03285611b7a064c428886907aa07dc2cb844298970d745dd4bf98cca1f144da8dcf13550d2e6c7853d18b62d4c4f386670fca20d441d8bf910620de46278b3317d60d2a5fcc14f13ce20a41ca8c5b0cca1ef43e68b4116f92d4e0a783a7075a0ebc1d889e716a52fa60328dbc96a7316c33287bd0f9a2d045ca8bbb18b619943de87cd166613f453b85c116a52eee1b98ba310622ec642a8c711aed2e8e1168b7d172f11346cc8d9a96fb20a441681f71b2d2d4e3de87cd0b72199c5f58b7d16a52e565d1882e96fb0bbc5ef4b538f7a1f343e289b518b62d4a4f3c6670ce3316c4d489de8b87087c4b7434b89fa1d0c1e783d11246120c5dc414f89ba0d2c447898f0d060f0c354884b0f26261462d86650f8a26d417583cf0f861d6c3de8a1d12aa248441089e70c9219c40a78b7d0b8617146c34b7d8c8e2e7430e857308ae361a0a7cc5b0cca1f0c3ad82eb174e1f144da83d5079e1ef43b687bb13ee363c29e814f02a235ac0ca84bb09a20ffc3a38bbb1761279e62d86650f8a26d417583d5079e0dcc425870b0f7627dc4aa8d8f0a7a1a2c3468bb90bd6279c436842901d2090c554c1e30655287e26d893893cf14740c98955104214f40a58d6b09a21af43bf85270ac2159427287a988ca14623c9c3ad0b3f287c465434b869613742cf888c841f1eec3e289f7136a083c346459f9092254440e866718b6363c29e89830cca1eec3e287bd13ee26d438587cd13be32fc43588ab17f2167c346820f06f22384679879309f214442898dc50cf200542da81fd01062aa4004479399e603a40de8af51ba205ca2cfc0e9074e0eb447088c915d22ccc27c8be88697137462d8d8f069620ac333880313562d2c1b9838306f20e1427c887110ea213c57a8d89037a33cc0b980830f2510a601c8d2286970bac333834b18b6)))) (q (q (q (ReplayFast.packedGroup 6 0x194c00c83ed1721169e01d899f0ca60b5c1e881791a5108e619a865300ba19943dd89f7133e1ef43e687f51196214c333865b047206f4345889306e60de42ef88b101d233cc5e087b1010605cc27c85110a2619e45cd85b50b650cd6329805d0cca1eec4fb899f0f7a1f34390844b1242208446580191316136c49c84d1066a25ca243cccf0795112e33389de85031134140884b0ca601743f2883b089620a4333882b1a5e21242d387bb0f7a247c4fb87cd06f20e0c2438af30d1620c4416851d0bbe0c1c26d8839094a166431c85b50bae19e454b84f917c9169e329805d0cc9121e1b98383105a07dc642444b8ca60e142d342818ca6017433287bd0f9a20ec3f2844d0a7a212c333865b13be083c416882906e60de44188cf3116a0cac0fe8c3d0f6900fe2cc863c807b2b541408d5e806f00f440b89851292205401f844b0ca6053c02e8073089a00dc24385d511121aec48f403d807e112c03984870079170e15a817c807b194c0a7805d089a19943dd87bd13ee1f3401b803d0b86238c436888f131619cc55d8be9043e165434584171979170e65f8db50e061dd43778d9b037a2d0a243c03f0896194c0a7805d089a00dc01e84870fa227cc5aa85d4890f00dc33884870b8519c6338888e807f00dc01e803f1ae5170e565898a8473194c48f4073875a170c45f83a711ae259c4b087a7089a08e427c80730ca619943e287bd0e161f3465f8b3306e62ba45cb45c3889a08e403983ad0b86232c6b084f9075a2acc1b98383070a2c9444988530a261dba559c6670ca626a433e476f969a2e6a2e1cd750f4d121e3b78db4889b194c34183c30a42363c41f4239875a194c11c844d108a2584462814f1566222401bc03d006d11363d383a715ea11341b98383070a2e8c2e1848697470eb469e45c386e60e9c5dd8ba2889b2bd433380730f4e0eb41d386530b86235c45f89ab0b9a11322e1c667075a194c6ba8d611b0e224c1c986650f7a1f344ef85c29b1301945204d878cce194c1e247a7907e0eb4417844b807a112a11cc2391266136c4b04239875a08e41b98af507060e143d3882f1a7b35842e188928f4f2bd41c2838306e60e9c5dd87a7107e121e46b88a1090e21823d3c3a70ca6053c3d38ba3807a00dc5cb88748f4f20c4416882919e61e9c45a8085174617646e9817295eb0eb44b388cb007a00dc6b9423980e60eb411c88b909b622fa2e1c853037a03a457a8cf31a7908e62e183a7047220fc6b2c8d7089b22841c98d99089a07d46b2423989a235f455d803d047135f626d88388b870eb43298d6d0b8635d46ac88ca9aeb00f455d84d1047135ce4c58acb111d08e61d382391ae5170e3298d59109508e642089730472170a6b9c831157623626b6c6531abb259c6acc667078b17344d54073875a194c1ab8073078a20fc4418961117e259c55d8acb12ba258c03489651a9f2acc6a6c4d51259343628385d299f3199c3734ce5909e0e7c4384cab872a0e4c42849cf94ee2ccc23084e7139d32a62d18c778ade15f2631ccab11592f562e58c629747127c2ec8bd495b3173456c4b8599e630525bec2e905b500ce01983f29567019455d8acb1b9129f6288851300111e9e1cb8b4f037e2a5a32dc2dd138d01a632d80688de3118437847758e06194c62d8d8f16aa17541958acb06e6199c32987bb13ee2edc3f684b1074e247a3b7cacb0ce11c0e07486ef9596213a2eaca7f09a2136c07481bd023e2aec07f8103110a24bc6988b06806f112c01b898b09a2136c4b98a7d127100de329844b007e199c6c7853d18b608e401b8949102a23741d38379041e199201bc6670ca619943de87cd197e1bbc3818a2303ea07f43b78d990cce1eec4fb8bb7006e17543fc476f874e1dba381c6670f7627dc5db87e90e062152377c7bb13ee2edc6bb88950fe21e9a1d8c7c5136a1eec4fb88df074e0de41d18ce4847300fc3298d8f0a7a316c3ba894910ce03a40de83950656078c37788a704721f1433242398e1626d41c182dd1836320c16b83b1085208e41a14775807e194c6c78c5b0cca1ef43e68cbf0eea2aec3298c5b0cca1ef43e68cbf1566363c59081bd072a0cac6cf8cf3178207f426887a2964313444314ab381d2038c07588511a1a1e623bac8a910d2288c67980e9037a07f45e087a08897211c425844b159620aa225cb550ca6363c62d803f108a20a4333883b0fca14f432986650f7a1f3465f882d089620c4381c3a70bab0de4107444b873e33cc45a832b03fa27642258a610f6a0704590403f8cce00fa2d3c91f0cc900f62d3803d0ca634bc2ea8d8e8ce30d74258884f111203a40de8cbf065621c45e08d9a8bab15ec26884db1576221449780651b5108a60fd8d9c807f194c338403d8af608b401e8373007e19cc333822911c500fe3298c5b15f21eec4fb87bd143a00fc1b987c5136a26fc1168d8f1a5e2edc3818b7d124221b4471898501d20e9c3ba856906561a2c34681e30bda14742ea8ab30a4625ca5bec3790706215444a80e9037a288c0fe81f50ff22d0e07f811e8e070dcc2bd82288ddf33cc5e08cf8807f0dcc1c283770702238c38188ac807b08b42bd86ef007a19cc333886d1a9a238a01ec6ef0ca6316c57c87bb13ee363c29e8bb7007e00f440a88dd0f4f0e9c107403d8f7627dc5db89bf0ad200f410783a711c6) (ReplayFast.packedGroup 6 0x17be3e889f315962be44b1438b89ba22841e184e112be1a7c4b28cbb09ae25742e483830a5a1a7426e8909101224f42ef8c590f8a1ef43e189b50f9a1d6c54683d70cf61a0430c819908b20e2a2e7c4e10b9d1756688873e8b9f13744af8a510b87135c4ae45b381ee25ca2d3c5d7001101ee0fc807a8b43087c4a7458b88b21b522b7c2e51892336c30a453581da03943ca4525939601f405341398a6a04e218cc52b0631148e2fe85950b1513de4ec80a6895b0da4165869c890f0dc41b48395028911e62e089fa889b12a455b444b82f2191c2b4856f0cfa343433d4133864604ca21fc9c90cf50ff63d68c4887db16c4165860687ab07a411d43cd90da144c4be407b80f60a9a1c5c66b0cd20e2a16bc94105ad0ec66a481e919ce1e321c5c9fd12462fea1a5c4f514050cd62ec80688627173443342e38b9a25da16bc90d101a27f2140c507041d0976367876a847316c4189420f8ba21a020bec179192e27f428385cb0d01028e28380a282f319ac6d24165976e199c4aa40f986420974539409995e6147427b409386e60da2039c3fd010a289a034c003010607f4696403d8a3a2fc201dcd770706295201bc4d109b624ba00fc019007a220c00f8861107e259c3ec8019007a220c00f8861107e00dc63888a0806f00644b3803d1106007c4b08809127a20fc039844d0a7a194c51b80370f961f5c4fb89b515e600ec0be80931a6d00f600c896106ae194c332844d107e007c43081bd101224f4039853d12ce199c32d820f11420de446b80e919e62f043e081fd1445007e00c883f00e6113400f803c80bb194c17289bb0cc900f6441896112ce0e1401e83851142017403489651106194c0a78665013222fc55d80f8829f16646c440f99a9a2572034c6530f7d01761c2888300ba00ec4b2405d91060d3445f8abb0ca601a42e08963079a177c4ab403d92c200dc6b6803b869a22fc55d8d4f12b900de4b38653146e1f2c4fb8af30a3a1f4c3ad85cd0cce1a0c1e186a912ca2dc4172834b0c39007e00c89611212202449e807312ce0d5c32986650f8a26d46b587bd0f9a199c1c289ab192e0f4416b8c6d0b9606544fe4019889a00f400f80191112219c42284db17d224ca00cc03d0ca620544a48037118a245400c8981089a211400f8867037a34bc4c1805d00e62614074803b114e0e7c171837911ba33cc2fc8bc10f2e020c0b985110a26268a01dc53d0ca60e0c01d8664803f00f401b88c5108a194c02e8073089a053c4a48915102a2614329801901f2007a0a7c889130a34bc4c188171ad2064c26884db12da24cc0328479024607ec0f981010f2d00ee3dd872113ee00ec4cf86530f761f1439089f7136a0f440bc8d3681331eec3e2872113ee26d404c403d847201cc01b81650502194c02e844d029e00f419a86cd111d0cd619a83790706199c1b98653029e017433287bb13ee2bcc345851d0bbe0ec426d85d5071601942cc8be9148221421d8c5df0ca6017433287bd0f9a28743dd89bf06f20e0c2b484db071636ac2cc8065142630ec20783f70b0228b410081e304a50e2e438887d10ea213c25281bd0abe16cc4f243358ca6017429e82e3111e19943e289b50ca601741e8886d104225543dd872113ee05e469b8c7111590b8e329805d0a7a199433386530f761f1439089f7136a00ec4cf8af30d16170c1e7403d9a5e194c33287bb0f8a1ef439089f7136a1f34225888f007a22b404c837306ee238c0fb832b01d6038c4e887b68133267c01d8653079e0f440cf81951ae20bca01ec6530cca1ef43e6844b12421eec4fb899f0e4200ec50e87c5136a34bc1c082e3079e0f4416981950dae0264369877b0f4a0cd401e868a866b191c62683ff0b9e15ca01ec92113ee14f4329868d0a3a00f42f9843f0ad61a442938403095a2c3c4ed403d85a2208c01e8939079616640328479162a280451d423980e600dc0b282810ca6017433288cb10e61ef43e687dc82cb0a04226865300ba19943dd89f7133e1f1438589b5137e1c84697814f066a08e401d83ed076221b40de80e909b624e41c5868b0d1e192c339851d0672238c5b380f10a22144c36f816517a10e2e329814f0762136c49c805d0cca1eec4df89f7133e1c8401d83ed0a7a1f144da85a70e1634bc1ea84870d1a29c43378673066e0e2c10287310ec217ca243c98b0ca61eec02e851d090d0f5601d899f0ca607a416e82bf04860f5453a8d1c8763194c02e86650f7626fc4fb899f0e4200ec1f6853d0f8a26d42d383730cb62bcc1bc851d09b617541d88919199e134448643b18a7a194c02e86650f761c844fb87c5136a169c1b989bf133e00ec1f6865b06f2136c2ea86670d16177c579851d0f7a1f341e385a10762333c291886311b206f42fc8b5916cd148e29e865300ba19943dd872113ee1f144da85a706e626fc4cf803b07da196c1bc84db0baa2bcc28e86670d161ef43e683c7143a12b429285230b7615ac2f786790aee1b7427c8b0f16ce29e436943b18a7a194c43483b1037a03a46798bc116ce1e842888513001216ce2eb85b28b4314743dd865300ba14f442888a9037a333c5b388a30a22144c29185a1164d175642e88d3113a24d40de80e919e62f042fc877d010629f40b945238f7627dc4cf87c5136a194c02e8d2f0a46149435b8c0b0eaa1bdc4f583d487db)) (q (ReplayFast.packedGroup 6 0x15ca006caed0f31002e39783888007010441187f70cb2011c00680030086002c3e084d109b2137440788130fce199426387bb0a3a14b44fb882715e60eb450587fc80831fdc1968041001a000c021800b06a626543f3812303921f0426c87b88fef2d543fb4279802609e23c5c78b0dcd04d609a85f6911717044d548698d2e1a640078a9b06d1003e007834b06d519863368660908f19ac3ab48198a0228c23d0c22106851d8e0dd8b5082bf057c3b744f7873a298427b439187220f8c3b188048de320143b7826b02c20aa218cc319131512461698cf6863335444bc83191312124447c896309ba007c4c6869f09a229444b743198632258a2a1c42919050c6624888f90a86222c17583188a87124447c8a71118e19646e5894d123220642a189230cc9150e26e88471aa225e453c886886331bc424888f91a5e263426e88471aa225e453888c70cb2372c4a68919103219943e287bd0f8626d43e6875b124621a453a81bd072a150c1c188a919e630f43d08319010605cc2898b4d127d150e69784dd12062a341eb85b9014605e41d587470dc6150a491c7bd0f9a1f144da83851245237e4f587bc8de3124447c8a71118e237c378898a900f172452d47a9877a30e23bfc67313fd19861be880689232dc4248458b86a21992248c96f092226342c5839b1aa225e4351852d16b2211c0e48b750aca2d6c3d444918b160e64454898b130226241c688df14e2231c1cd886906e627746a8894d123220641db85c90cda0c6c53b8a4913c21f2c3eb87d5025604b4097872913ee1c6c2938a7301f20ee43bb877b0efe097c33087470dae01c428582e709221b44010828a9303162c1c688df131629c4463831b073222a41cd886906e618344c088471aa225e40e4865916e225bc4ec898d076e28ec3e58b66947719b439489f714e605fc1dc8c9915e61a2c12f812f16ed27662968a3a930327644c04a3b8d4a15945b583e693b329c446383530b160e3446f898b073222a41b989358cb219b41e2481b8a12340a2c5c96314aa258c2c581c910351d8e18083e08b17162c4c047338cb20d4c4d5458b92c60f8c1ef898b14e2231c2c585090cb21ccc44583510cca1ef43e68c0f11be0da41b587630d4a206e26c89788ec7206c4c483ed0b8222d45a588a9131a1f1c0c7869c8e67206c44084db09a2137449a896f108e1abe0328dc68b170f8c1ef898b10d2258c40d84d912f21a943518989131a199c2c5888b0606220445486af06fa276446f46af8b8229c4463865913560d4c26d884717d224d22c5c9890b82258c26c886905a20f0c53888c7129a246440c83511502162c5a587bd0f8613e428384fd143a1d6c19e8bc7174e18744d884410d5e032c39987631622237c098837d14762ed2588c22d06ba0da41c482c304f607a45c3831701521262538ca7116212dc62688962823703fc071806514522c0c08d4b67981e258a538cabb14e12d6626e8962962336cc4b14af5870617346354ae981c62c4200cc4dd003128ee51d88a89557085c544c64d149929f607f8a8914991bc61a68659129a2464332814d8cda0de41d0831b069a19643dd87c50f7a1c8439489b50f9a0ce41b188d107a226ac33e80cd09d605343784a7997d2136c49a4a7581d229c64b18a5589ba211a51dc1fd03ea1e824f0c36313c219ea516c203182e098a487c1830671162e48789888a930e5c3b7816e885319943e1875b0f7a1f342e485b913561a0430e866b0a92162a15ec70b136a0f3c11d824302f60af42144a138f9a28740f4867094230e140f48d410e7a28743e68670940717042b949eb943a1f3455549e5934e1a02237c0650b2e094a206c5bf050205e43ab402d805a11bc20649cf85b20bb436b44cb8202132a4e5c505116926ee4dd8d48937319cc1b18a73025604b44dc49c99942328a4ddc5cd19c5060619d8337030203ea491ca8d099a0b6c1d5877485b716e463684cd13fa248c16d424185da09024cfc6731801255e33689da851f0dac1478370929f0e5442b4921988a19fa48fc2ed05b227f245ac5c9070e1a0240bc6690b7619e2406c7490ecd1f761b483ed0d2d1f6660a88608f7f0e9c1bc86118cce194c3dd87c50f7a27dc4da87cd15e61a2c1e78a770c22273a2e9c67b0cfa118465485d287770c6c3968727066e0d841008d5282ff0eec1b1817f0d191e9e2f08c768eeb31b41e783d1032a248a3b7c397100a09ac1b64761873e01a4041809f030e05ca1dcc3b906c20aec345424d8f1227cc12686648e072bec33246ef888a11442ee40fd81fa038c08d43d585c20f5236fc9bf10b632d214dc37105360daa366c21717c51aee32986650f7a1f343e289b50cce0e145be8c6d17aa26aa347c8f711fa225c46785cd135919c62e68a9e8cb723dc44b81e910ed1866461834d11e9181e1d08c048bf3359c4d545f5807623f444b837d119d17be33e86810cda2842158c2b110ee0d6c41942b186b20d5c415417186f219b433287bb0f8a05c43de427d8cda1eec3e287bd0e5226d43e6836111a20f3c33d82b104fa0bca0edc1db0685173e0e38b030a411236246849518f5121e2408cf50be90b4e1d482d318a90e2e26e89670b9e301c26e838b117e1a7c2e184dd0a5a22844b285c907062d540848ae1107a026c2f7867b0cda235c34e8acb156a181c54d8451090d) (ReplayFast.packedGroup 6 0x196446388c28ec721ec226c97d114a21944ca88db101a19943de87cd0ec50f4e22683d312c50f164cd83c511ea1a840078a538606270e1cc83e09337257c4cd800f1656053c59e499b801e0f1447a830307321a9c1f04995878a23d4007838f06060f7c1e288f5001e0e3c530895f12d7276459548a580f231c400743c592fa22944bd83c51086003c6388b2f12be2194406850912ee255e66c8664914b0f14421800f029e29c2411c05f1499203632a86570cb225ac461810713011fce2cc8ca68ec7303c4af471d84023222381c6a118f22b5c43446ed8cce26aa2c3c1f30432165464445238432148a2a1c457080a203424c449186b619943e289b505c20e0c26e8542878b13744af42e38cca26ac3de8647143a1f342b985750d0213343f980210a121c72056c5c906b6284c12687bd0fa21c0a007c00f00f32cac4af400f92ee25f4056895f01d2219428480eb01c61ee403c8d451186196445285cd14e21a043e889f30cca0d444438d39001e077610c8318801f0f144be80ad01d221944af8079114a173428481dd0d021f446a288c313e6316447a86590f1203ac07187b90ad215cc259800f11b60c6c3368650801f0e340078369041f0fb434e41dd94e225f445285cd015a257c07488650a1203ac07187b900f20f146a288c3041e221c0ee88f509a21a844b5891b1742270a107c8c30cb2083c03285990fa228044f983110c321992056c8a512fa25dc2e680ad00f225f424883c30b0e083c53a812514d60b8a2c3c0ad0922351446187d10f121f2c32c897d14ea04840928c8d13b222042c38569041a15cc0f1832b071a257c46d84b30636255a2c3c21d14ea095412785971a7204044cd4521838a36c2248c0791a8a230c47a8d7b12fa083c33d84910f7a3162248c97d0cda236c3238a1d09220e54171449199e20caa171cd1f10c90a161c683e0841f1a044be40ad9a8a230c44383510cb21994056886500f225f445287bd0f9a0b8c4be8d1f0d0107766a288c3110e0d4403c88a512fa2514488881118b21f143de89b50f9a1244285820e815b3514461888706a201e408888a512fa2514408814b03ba23d416e8521072a31643e289b50e36306c64182d307561bd41b480ad04b20a140f489768a43229416e8d45118601e446d82c38baa02920eecd4511860d4403c83c50cb222944be81bb07362ed45d881e312f61724170866513561f14336871b11b6364c1434079878a22944be837306fa0e1c52988db10ca23d45358bb501d2161c1b48c3d07be0b0c0ee82771a72265418b8abf00f10f166a288c30cb214843768865078a257c074876309b624c2376c8a512fa0e1c1e28d4511861964290897f0cce257c4bb85cd146e1f2c3e889f70f1229d44cb8b3d07b608345b081e312f60c442cc825687b7165c41143c592fe35144618659114a25f4443835107b60f141c38864878b25f433388a5078a25da1edc997097a3514461888706a21964290897d12fe22945da81e312be25dc2e684db15221afc49883db12f6164c2c443478dda0d1a57bc1c50ffd1bb608389968b4316843768065082d2b5e4028586959f1bf43e38291026e1522565c2c7062d06ce1f081b309092a4654087bd143a07a42e2857907fe0b8412687ad0c3a07a454084db0f8a1ef43858a1d048615e4059840309321d9c36384dd00a1132e20a84ca950f0ddc0524a7986ae051c126873e94eb0194538cb3d12bd297e02f812294bb27640914a5582860daa528c3a5032a0f42141c1030f8d09fe141827f0c2928ee1a4888094630da413580a69457040c0534a1987c60b140c480c5014d282e1f183e103661f1a4ffc30f1601057e0538a4b07bd000e001815e89ef000c27b439180060e424f6c003166d1bc600186f08237000c08d4549800615222e7c0030b9d1dbe001876e835b000c0d64033800600ca292c0030a4927ae0018a5e93bb000c58349d980062c0a4dcc00315211bb600186ec91ab000c46a490580062412440c0031101217e001885e907b000c41e48058006201217fc00305fd050e00181428f8f000c3e343f380060fca4d0c0031455113e001844e8dfb000c37e45c78006171a2c3c0030b0d0bee00182fa8ea7000c3a9448580061212053c003014d265600189a0931b0dec4dc429597c225920b1c003072e11942388083026e058c3e38449055a09ac14a80a6931722cc4298cfb1191262626e87c08fbb180434d457b8af636121f6c57b07d911be2bd87dc863311bc18c45238a460c6245ec8bd063116862d083189303334418c497995960c622c4c589063125be65283188fff1ffc18c4963963a0c624a6cacf06311bb63768318927f2cec18c491b92360c6248ccad7063123e66048318918f286418c48a994ba0c62413caf70631208e4f6831890272a1c18c480f97020c623fecc8706311fde63e83188fcf2d9418c43db87b60c623b4cb3f06310b3e16783188c0b181418c4225844a0c6210ec21d0631086610c83188447088c18c4415882a0c622ffc5ff063116162c283188c07180c18c421f843e0c622cac5950631165e2cb83188b3b15ec2ce45938b260c62305c57b0ed108ae2bd822a8b23164418c458f8b1e0c622fec5fd0631106e2bd841a8b3715ec30544c78af6166a20cc57b0831011e1c6836a80871cc41c4400b8d6a002a020c6bf0042))) (q (q (ReplayFast.packedGroup 6 0x10e404b809501222f7c49e84d9096a163c4a8843d0122025c04a84390876134416b852d02ca23b426d89290f72137441d847b0f5a0d9c4f9841518b22d5c45d44b582ca23b425a895882cb24f426c84db12521ee421e8091012e025421c843b09ee16244ac895102ca1f843ad847b17bd1ee632a843d0122025c04a84390876195c16b84150cb222ec49e877516ae1c7a23dc955090211ec2e08612861b15a41864775887a10ec21c8097012a024432986570eea25623d4c21904a50d9e4aa848108fa11ec2e083668f1f07ec075832a8eff129431f47758a5a0b5a38fc4dd1075062e2ae85670316072c37fc0a7090a17fc31e46fd8392159a364c3850ee90b8e2e082e28d1f19b44f043b98ce60ee20bfc67302fd17d62fa868e8d5b197c3d446ab86ee29421a3c599068d1a9e0e289fe8d4b197c4cf46a38cbe1dfa34fc6a10fb9173e04e85ce8c8b194c62d453d8a7a1a9a2f8c53d0d55073629e81cc8a2b14f428a45658a7a1ab229dc53d0a7514e629e85388a2f14f428b400f8aca003a2afc55f001d158e2b1800e8ac31584007455d8aba003a2b3c567001d071e0e3800e8397072c00741b18362003a0dac1b5001d06de0db800e8a5314a400745118a22003a2adc55b001d07260e4800e8ab3156400744a18942003a255c4ab001d15562aa800e894f129c00744a5894a003a2a8c551001d15362a6800e8a5f14bc00745578aae003a2a9c553001d14c6298800e8a5714ac007452d8a5a003a2a7c54f001d127e24f800e8a27144c007449b8936003a2c7c69f001d06f60de800e8383070400745898d4a003a27bc6a3001d070e0e1800e896b006449e447f882a163a1e2c47f090211ec3338c3086cf15a43c7434786222bba186c47d090215f2149ccbb12c9057e1c78a0a81c30de41d386ff0c222a0203cc3790149003e4af84dd108625f403c88db001e057c27c850910ca33cc1cb80e115e230f43dc80831a4e28c20afc97d02be0a4c35683c512f623d45e6834712fe0c3443289770b820d9c3d5844d974218521b3c97d02be25ec2e0895f09ba210c007807911b633cc07083c5110e25144888811143a1f3433c86470aea15cc0f183f707f60ffc498858901961ee40418724861b0f140af897b052623d45e6897d068e01e4226894510220c341c28ad113f61a0405c81950fae1f443e989b513e61d6c1e78c5916f21852149c07911b6057c4bd895f078a221c007897d128a2444408838f13a20a4c4328509096a1ee452a80cb0f9211544bb84f70b121ef41b389968b13170450e87cd178e0cf440b86790d6a211a27bc07911b6003c1c789d1096a1ee41b581410f8e0da4135895f12d62c7a25ac95f00f2236c007838f0e462caa1b3c95f089a19945f38abb16550a4e03c88db001e12d414989d309ed0a4e03c88db001e0e3c4e88c3d0f72020c25a854904d609c40d7829306ce1f3c5944549871e1bf415141af871e06bc40287c719d912d603c88db001e0e3c4e88c3d1a31112e14686fc86cf003c041838f02e615240118137027e029c5b68942868f257c0af897b0d061a9c03c88db001e34bc47a838f14162caa186c5c112ed0bd61c7828387c606bc11fc7c707c101e61e2888702be25ec4be866d12be113400789451222204411f88f507320a0c46186590cca1ef450e87cd17d6303c43280790e46288c0f181f512ee16dc3dc85c1067a032c5e386450cf10a0e11f895f068a2cac47a800f05060d1a11fc95f09ba112c4218d451185057e4af800f02be219403c830d06ce23d411f88db0896230c17a87fe889725f44a28911029a316211fc15f10ca003c13d8bf7047d0d9e03c815f10ca06ec007827b179e0d9a186c07902be21944af800f04f62fdc186830b17890c361e288870caa18344be844d001e09ec4a28911102223d433287bd143a1f3411f88db0cda0de433e844b02f2141c6088977192e15dc4d881e5182612d451a42f5861a2cf211fc00f19e630f452c81bf169e1ee409b83351285081e1048c3482bf25f4007820706e60e1447a815f101a25fa0afc00f12fa081c1c288f506160dfc46d837312be1424306844d078a221c13d86670b122be43dd87c50f7a26fc3858a1d0f9a19e42da8a43165604441a3872312ee230c3dc85690aee082467480e30be20cac53081e302be357c54e823f01520bd402886c90e3d22963a68bda8b13257c595800f12fa081c1c288f506160dfc46d895f0a12199c2268a810f7a1f3433c85b514860dcc39187b901c62cf4103837312fa0e1447a832b001e0c2c1a383c50b26162420a8996840f25f44af8509089a081c559897e90f71f444f98a80840f257c4be850909ba210c59e841d0c1a11341e28887001e25144088683132e134443d87bb0f8a1ef439089bf136a1f34607867d14ca236c32086470cd20e4c40688f516fa246c55d88c3154a0eac1d48487040d21ee2268af91235203618587638d420f82226c3c5110e003c1ad835706a2210c47a88c3068e245c3e3434791ea003c1cc8347089a0cac0fa81fd1b321ee2226c00f073203ac07187b90442113230cc30505ee029a08cc9d90436046451443c580f20f140078a751a8a186418183990f26285407580e30f720854226c9d907bd0f16452886512fa265446d837f0cda251448883c512f61d8c20e89770b822a64171844d11d2) (ReplayFast.packedGroup 6 0xad435b413388c21f8c39685470a1a14943b885a50dd20d941b08177026524d61b98c3c9263235c0748373010a05cc0dd88f106f2259a2fcc659069a17e462c47a98cb219941a88353110620fc2cb888100ca323407580e30f8234cc3d442cf91ae0c6c1db86a30d4a29cc28e85df04b22c541678d330bce1fcc4b24929917e24d446b41878952127413d89670b32329c31b81e30bba16bc0c382cf0ad22b64407c69712d1061e2da818711ae19b433d87cb0fa227dc3c4820d101e1fdc4bc895d12d2330c45f41878b5e029c1c6836d030e0f92491c4a5086917b620c835112ce17b449184288bdb25842b4822d0b3a24b41a882090caa20243dd87bd0e4226fc50e8ce9183a177c450830b0c6e16d446d8bc70ae6139434a89690cce17b41fc831f13b6033c19d4923925a137c0b2491f87ce259c48dc1c9037621fc430491183860f9247ac589001d23b60e185110ac523a6185858911aa307a46dc5d90bae1faa46ac30b0b1206dc05386010d3e14ac2aa8b190c7617643f548d18956003c2b3852d0a56257428c84d709aa020441f88371259230e32c88bb829a1992443c58f11e20c2c4e1487f93522bb2432c34d11e20e643b1477f8b321dfa42fc52d0d3111b64118256853b071c007428f85fe18f2060c6190d3a063c147409f871e0f82039ccf3072e30540df884700e61f040fe809f010604dc432885f055a0a8c236826b053a0304053485f94c2217a432cb4f0fd5169e1b988f1070a0de443088d719e630540df884700e61f0404f8187066a169c034484799e605b40b9813b1859116622f8459165a15cc30e822f1a15120e33384831725210e1ac801e8d770d5c1c28c970d751b4e28985110da51c6638c8707109a20ee4b484d1157625d240cc74112751ee61b9866d13751d0626d89688e3323341a8871595921992013c4a50b26105437f842d0ace10d458480268dff16240e581b70dfd1c1e26e835b08532a044b4425d83960c541f240ab880a1d241dd40758b1e0bec298869a80730e0c1eb817b0b921ef43e187cd0eb62bec30a842905820b6a00bc2dd06ea0d5c01c873d0e7e1d0438a87070eb60a2c121861d0156005c22e84d509a601d412e849880730b741ba835707460f3c1d287b90d821c643ad82430516187422e80388f73195c3e186648da733cc513898903fa1ee2248c4911032235a248c9670a26144427c814b0da612444504819872a259c1ab883f01d2144c28884f902960cac0f189610922228416e83830b9a27ec34082bd0fad1b4e4b3883f0cda0e0c16e880906ae19f43eb87d1136a27cc62a8c83074601e457c83a5117e1b4c05487fe892320fc27c849111ae19b41bc83570cfa1f444f9866518b2195c408c8bf0fb72aec4ae449199e6289c3e081fd09211ee61cf8cf3182a0caa248ca23107d0246048849085c70244171475d8122248a15ec09105790536048814c8853024421447578122273a206c09108191d1e048891e8ba702442e946f58122263213ec09104f90b6e04882da8d93024436446bb81221aea0b8c09102e11b5e04889b082fb02440be46d58122313a179c09105e500e6048803887e302441f846d381221bd2178c09105e10fe604883f88d7b024465b46b981222f2235bc09113f9149604886d4890302445d944418122110223ec0910d6d10fe0488746887b02443ae443b81221af221cc0910dad0f0604886d2877702443ab433381221ae207ac09101e90c3604883c0856702844f141b383660f8a155c64f0666160213cc4a7085d09be0fa839f16de1f6a0b4c0e91a2a04e607482d709ba212c09c85b501d2137407680e50f6a33cc418814b06f219b40b4882b04de346c47c4169812219b41bc84dd0fca19ec3e587d70e421ca44da8ab5105e19641a683a1063601e426c8337087e234405b82b30de904e607484dd01da03943da8cf3106204e4168884b06f219b40b483071092211437387d7136a01e455a882e82d3137407480ed01ca1ed44258cf3106209bc26e80e910560d5c09c82d101da03943da8cf3106207d41cf837904f20f5c0c9813102d20aac0ef834284f3137467988310cda0de439e873f0f9a27cc33e881915f213e4111813103c203140d88269014d09be415835703ea20bc32c83a110960de433683bb0f8a316209cc0e909ba03b407287b519e607d400f884d073e0a941568ab104d209bc0b482790272149216bc4dd1059059629684c4812f0f8418782fd13d9024649e84d9012102560db80a6812324f404884d11281024649e809109b624a2048c43d087610e404b809501221ee445d816511da0d345ef82d70caa1c7c18641658f7222ec23e816510fd11f616b8655090211f41a882090b061c7e4df87bb0cc905960b2893d0e3e1f8603281c902460f9c3eec10511011ee649e8abb0e3d1dd6570883c896b129c0e5800e878b0e6446a436786ae199216bc93d087a10ec21c8097012a024426884db05ae24a420a84c5087a024404b8095087210ec49e84d105ae13644a4836712a225542e087750a5a0f144ac436782ca24f421e843b0872025c04a809109a2136426d82d7125210542c984a506ce10d4013846b08da15742b386350c7e14bc3a9447b8a5a15721b3c593127a10f421d8439012e025404884d109b20d9c16b442d882a10b21b3c415094a10b20b2c43d0876)) (q (ReplayFast.packedGroup 6 0x4cc68d8a9911060d642cc883f003e24b44b484d509be29344ae852d05390aa64b28967011a01a446b82f500ea0aa431d82cb893a35bc24f42a9888e01a446b89670cda02341548085010221841bf82cb078a0a9409986550af620344788d1b1356220c4328359117e293441f413392ce16542fe813311050f1603488d712ce0dfc33681e303ee258444183c50bfa04ce0998968878b166c1068d1b0f1223c43e888e90a0a19fa165c601059617fc4b482a514ee078c3e88cfd12c10bd64b2844712ce023403488d700ea18dc31f846905533634154407592ca19b448483070616220c478837906ae346c4d588c30ca6195c45f896912ba17f455d895300e90236046896681c319b41bc890906ae0384175896905372e844fa42838cb20dcc1cc89ab069a23c2046c28311e20e640468a0b107d0236046828311e201a446b866d053621841bf8733078a22fa14dc283013223c2046c961011a259414188f100d2235c14d837f0132218214dc96900d2235c3368cf919261f2c3e889f3053620fc17a88bf088b0d44205ca5311050bd61cc83e3039207142a087fe853725a41a9870709ae256c45f888312ba1b7c463428380d2235c3368379050625a4329801f06b226aa141c06911ae0de4336867b0fa227cc141847108ce316445f829b12ba2aec4a9847a8537195c26b84d306ce20fc2b38883038e2932141c08d019e1fac2d68696819f111422885da811b023445f88db09ca01a446b866d019e25a41e288f106f20a0c430839f056a0a344418907182a2a64291428380d2235c1bf88db09ca023445f80cf12d219b4141888306ae0a3668d89ab0bfa195c34a895c850701a446b837f11b619b40fb830705060d6441f846d029e187c496869509aa2572141c283107e11b454c8594850713840afc52b0d31033e03488d7019e0dfc53b87d7136a04cc4418a5311e2007c1ac83a70da504ce32986ed06ae0d6c478883f073206ca067c06911ae218404c88f106f2007c1ac83a7026502661cf8282811b236c272860d12c201a446b866d10122424046888306a2196446188f1013225a421482070dda30d43dd87bd06fe0814101872113ee28743e6886114ce1a9433c8ba509f2033c3aa8503165a070c0f18bb50261033e394831b0ad616a434889db0aea2ffc01080cf0d650266484806911ae0d4446188f107322032046c08d12d202644a9814f1add026603488d7060e242443288c3110d023646d808d013220fc00f88f10392308204cc8db011a19641a980990cc9027e20a8b0a813301a446b83b703ee236c33687bb0f7a1c844fb87cd1256102c33c8a77040213e42d3837f1912218431688ec811b01a446b808d10c231c44a9408d876e196418d814b06fe2bb428b868f0f96049c4fb809880d301a4478808d0616027a046c08d051a2182046c96500d223c40af883f12ce0a54046428d80d20bd4478408d80d223c414d88bf06a6151c4b4865312ce01a4478828d101224243328b4b0f761f0c27c850b0a0a13fc3ad808d14a6220c14d88bf077e1ab4566848b0ab90a6e1c9823f87c60f8463487c6811b151c4b4865312ce19943dd89f7169613fc282850b0cce01a4478839310122424579868b0bc611f43bd808d18c205d411f408d811a135c29340698a8e25a40348967003e0a541ac8b4b192613e41c280db80e62182034c9670a8e25a41c988091212199c4b0801f06b22a043e287bd136a1bcc3e680db110605544308cf300e62e1427c8b330cf224d42da87c100d2020c5258d0082ab0d6435d86d281b70e4c0fb83070dd221841c2819d0cba0ab4035829b024e241c06d81548dd3199c1c9807309f22ccc33c89350b6a32bc67987c08da70e14563465d8b6a259c1c28a768a8f0a3434c453f8e860f4229dc4e1107d1436478865306cd12863298af288171474295852912d2197457943a985f618ea146c28d14b10a5e0db81cb014d0a3614b828d0dd10a5e0c784f50a76259c14b851d07260ea4053840b11e225a41c9890712c2194c00f88091212220c1ab86650f761ef44fb87cd15e61aec43086d300e5102e3e381cb07c90ea61c98a60852f059c06a807302890a3614b828d0d2d0a662e08298852f07d40fe87c10276218406b81f71106078c4b0829711e213dc35089670a0a259414a829906a20d1445f429988561f4433c86410c8e1e1c3324297831e0e4c1b4826b014e0a6414b81f503fa1f0427a87c9027607dc4b388610a1a0e14054845511062584404890906ae102c270883f1b3222fc1d48c5888172584484858f0a5a12844b2895d08ee195c205841d05c5143628b854e851b0e4c1b584f506d209c43f5818f04d6029c04089d10d26259c28688f10dd207f414687c10a7e035c43083850a8d1ba61c9836b09ea0da413887eb031e09ac053808113a21ba40a287c100e6305429f846b168d1ba61c9836b01aa0caa2d2c75d18b1151e2ef896103c607dc4418345117e31642fc87bb052a26fc67487f68a7f0e4c0398c3d08e21f040fe82ac875314141c287c50f7a26d43e68d79188631b440b83a90d6d14361c987c706d22c7c13589d906cb029c4a981ca856b0d5c1ac8177910631c441f41338cce194c478890910f629dc33e846102661cec4fb8af30d16168c29f8524826711843338653101224241e883cf016e04cc3458bb90b46) (ReplayFast.packedGroup 6 0x3bc0a388bf04ba01d63e8807484bb27cc1268665110619544bc40ef80d222841ac805d12d21cfc126838b110501761ba83a700b9005e00b8960811b01a4450808d01de20fa0efc6570fb502361ba8359033a0f5c046873c81df01a4450837512c21714088801f01dd025e4b2896100d222842e289530222025c4788293003e0dd4077c96912ce19b414d401786ea171443080ef110607a400b8a79102103be07489670656078c69985f914fa22fa04bc95312ca025c4b089670ca619cc34180691142171433087d109be150426989f3125a257407788bf0f520f82077c7ff020e173c575409792a625944b08069114217144b48c4110c20dec4b3866d012e134c40840978506134c441809712b903663de808d8f9a01d6330896680d3259c03a806907320a5418583e080d323c406c808d00ea01a446b829501c21fdc4418357121225a43df842881c307dc10f8595060e094206cc0750b6a038444181f704ba023414a8307055a241c64d81df125a03640888c710519036606c80ef01a60d1206cc1f7182a01f410b80d881c3077c32a806911ae0de4046866d00ea16d41b382950f8a1ef44da87cd0cfa13e423080e110c225842dd826f182a1d843e08d9912b620fa070c07500d2235c1bc866d0caa0d9c3de87cd0cfa11841ab87c5136a0e8c404890901c1077e12e865500d2235c1bc866d00ea202448481df11060d9c1ab87c50f7a26d43e683a30cfa118414f886101c31aac5be80e105390a7e03488d7011a195412e81df110601d41bc866d06ce1ef43e6867d08c20a5414f84f90f8a26d42da89610b7609bc60a87610f82366427c88d706f20d5c1d18809121220fc0988bbd17fa064c35b83d107ae13ec1d382d1038206c44b4863b0c02029a137c8d706ae0e8c404890903ea288c41f8131177a2ff40c986b707ae1394168826e853f0de433683670f7a1f3433e83570f8a26d41d18809121212940d384fb03360a7615a86b683370e940cd41df811a01d42da806903ee0a54183859913ba0a9431b82510142077c5b4425d8caa01a446b839f10c209744b2829d053e0aa443f84a485530a7c14e825d12ca0e7c430865500d2235c1bc866d00ea16d440489090552220c1b387c50f7a26d43e686ab07462df4070867d0876118421e82b5992e2582154c307156d0a7e14e825d12ca0e7c4308655011a01d42da806911ae09ec496866510fe1eec3e287bd137e27dc4da87cd053e0aa444183070c7625842ef856910b615fa154c3790cda19f423084f901c21aac404890907462df421c86b70ef6325c2d185d308222574293868908f625a214fc07500d2235c1bc866d0caa0a7449686650f7a1f3433e846109f20e7c43080e10f8a26d435587bb13ee26fc43f825d12ca023413d8809121212ac14f888307462df421c86b70ef6325c2d185d3082225742938689120a25a214fc4ab15c20d140538c690322158214ec25d12ca0e7c046835706b2220c14f883e851b0a7441f425d97c201d2046c06911ae22fc046839911e20d3448488c282e31294496408d917e01d4046829481c30dfc636408d80d2235c484808d00f623c2046c30b088a023432c806911ae294c48f888301c2081c4b440e192a60972046c06911ae242403d88f1088a02341db896900ea1fdc14a408d80d2235c32c890900f623c403a829500d2235c33680750b6a0c2c046859312b620fc48d8c20811b18dc3b485df1b8625a203dc659069a22ea03ac08d00d2235c4b3866d02e223c41bc867b0f961f444fb89f300ea259462c88bf00f62a644bc80e1110501ee4b28c59117e01a446b835706b2220c41f81f712f22eac4b48a4d060a017c5558d5b0f8201ec1f6869680eb05c4478807511060a3415a8359069a20fc45f829f829e24b414ec29d003e25a214ec307149a137c0e388d0851b01d4441806911ae259c336817111e20de433d808d10f625a454c85fd129901d603488d712ce19b40b888f106f219ec3e889f300ea346c1ab850d12d20a3449f87ea84bb0c2c1f2825d11a905c6205806911ae259c33681710f7a1f3433d837f10c219e427c8399053a0fa40e181bb0a750a761cc82f9100a04c45da829f02ed05c61cc89c306061f1c4418133117e31a41f141338cb2162a03ac96700d2235c336808d088e01d4099848b08d205c4430837f15a60b4414e89c311e10a7646b866d0cf61f444f982d105d6316444188bf03ee25e41538a99155e0d641278823107d05c6099848b00ea259c22a806911ae19b404c88f106f20ad40b88a9915a622fc175823f92f2220a0bbc0e9157904ce046807508aa259c03488d70266218411f88bf0cb205c4478829d06a20d4c0bb429d810a0e7c46b866d135619943de8a1d0f9a19e427c847712620fdc14e8ab105f20c0c402813111050a760f18baf12c105c632c831b1012242415a83a102e108fe099886112ce01a446b866d013223c41bc82b5192626ac4b4865712ba2aec4a9851308f504ce4b3806911ae19b41bf813311e20e645298883050608fc45f42838cb20d444d5413380d2235c4b3866d00ea0dfc33d87d113e61f5c4da8c59117e04cc441897915320d6441f8abb149a257404083051602134c0e3413398b222fc1b389ef0cae1f6c41f407592ca0aa4165806911ae259c3368373073223c44b2808d050601d445f863f0c76))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c208dc35306b608fc45f40d986ae0d641a68883107e007c45f8969008f245c4c081070b41001e003883f008e0d6c03488a112c207a41b84097836e14bc0074095894a14b425a869f012a003a023c007107e005c44180d9012e046c478804706a622fc5bf8ae118d20d92023c11b11e2025c00b8047125a220c2cc89610ad2195433287bb137e061c31f863d0b6a177c35f857f03c61c720c3c007008e24b400b89530949046e06c8883000e097441f409781b2220c003883f002e01a4188809711e10366003883f11061384003883f023622fc1a9896912c2195403488a101b223c407783731ab9046e4b48047125a25842b4801700d2228408d80d911e20c4407783e7061a06dc0f189dc81b3001c41f89610caa01a4450835901b2199208dc53b000f011c4968017000e12a408d8317149a220a08dc11b062e220a08dc8bf002e011c496800712c2046c4b4818711e20d3414986290d2d0a4e03285990fe6280412a81e304561afc3008cd6830f046c4b48047125a019400b8599000e0a4c4b0806911420c441a38a010ec608ac1b98601030d046e00b8047125a166408889610ad201a4450801f11e20c444b38ca7050a078c46b837d15b1001e0888047125a005c0038969003e23c41bd88830b3201941888347194e280431e8d3314d2046c115437b8222007c47889610ad2005c03488a103d20c340d94371941e1afa186c37315b2259a003c30d0142001c4418371122e22fa1b8c96100d222841a8820906e223c44ec896707620b441f3437186a207a416e8af90e122a72003c30d0142011c49689610ad2195400b859900ca0dc418888f106f6094c1008917117e08ac62c80070f7626fc2bf85810bbe103c218863486f7019469980e319190dc6032859901421fcc50082551a663664115430d808e24b44b085690caa005c18b88830b32019417f830d0c7a095412b80a70bbe08040f189c107a50c5e03488a112c20a4c4b381e90b9a1afc1a882f5855222fa149c111008e24b400b896100d22284252829311e2007c4b482f5032606d40e381bd014e218418688831422259a186c59914d90bd6088829311e2007c4b48017008e24b425289610ad201a44508567001e13e429889670706173434087d10f1227cc6a4857518b2220c0f189dd117d0a4e4b380691142258400b8047125a12940e48567001e13c402e888303d213e42b48293090a14c41f1896906e62b62149c06911420a141f487b911ad01762cc831115fd011e00b841d09aa257402e88bf052623c42f688830622011c26f82cf83920f9a162c37d13590a4e26a895d083a106427184df003e05944b440c588ca003a02ec4d512ba2aec023c4e3107d005e4b080691142259400b88d700ba22fc0628883058a011c4b4814711e20a4c1d6834d138e259a0a3c3e107c6292c440404792ca22fc16280c5110601a445085c5028e23c4023869907c2063c440414792ca22fc03488a105ca051a162c80912120e541c6896710c223c414ec34d0b49051e62c87c30eb61132062c0691142202403ac07506a230dc17081e90cb21714099824d011a1f143de87ad0e16287430e861504860afc0d285790926123c00d80ad8bee10143a587a480eb0d4417081e90b8a051c540824d0f761f143de87ad0fbe1ab43858a1d0c3a090c5ce85790926123c24b801b0c8e10143a286bc80bb01a402e807507c20f8c63480c511020c5c162834280eb25944b0806911421714478829300ea220c1ab824d0fa21eb430a85df0d2e02b44b4407591e201a402e801711ae2584450807512d2007c1ac8a8101b31ef43e680ad997e259a03ac46f12f10176196801711ae25944b08069114220241b98395071a259c43088f105260174441896512f22e7c4b48697068a1a641f6837101ae0d2a02ec5c5015a284c5088357003e1cf43d58195033e306c30a82c10619005e4b2896100d2228400b805d01b223c41ab824d00e9036606c88bf05c207a41b985c5073621844b3866d0cc2341460c87d100da01c43c4857908460aa42a140d98b8a0a7202ec01706ba259403488a11106017417a88bf01b23164478895309be134c4b3892d12ba19843e5872913ee019445f83730652049409083d913b204041678d3312d230fc12742f580ba0aa64a9829f89a61f6a02ec883002e0dcc4b2896100d222842e2805d12ce19b433087cb13ee0a7c45f897905520b441f382b5836e072c57080a6855327d45cf85df101d0a7e3368733107e07241f382d111022b4c245800f0a3a14c4351896880bb220c00b837312ca258403488a111e20a4c165805d12d20a7c41f82a9074222fc4bc8a4d0caa0ad433242cb869a0d6445f883f149a0d1455a81c700be03fc3e080eb02490ad62b48655015217143dd87bd0f8626fc50e875b041a15cc30e81e303da150c20f841d171e131c10080c285530f3c39f89f318b2199445f86550cae087c553895c853f220c12ec069012f0d641c5401792ca258404b825d002d0a761468966853704b409786d6811b0234332428d86fa09be336828284bb01a445080ef110607a412e89670cc210ac3e8425d86b60f8c0e4883e828f2a04046c24d0f8a1ef43d6870b143a0232077c3e107c606dc440408d8b8a07a417082430af21874059801b084a150a00bc96112ca01a445088f10526023400b883f06b2) (ReplayFast.packedGroup 6 0x12942ae437b8b2e0dea206c58f0fed0fce6d082d6845f08bc30a43d380e201b418d83d286eb0dd41b184eb09de24821bac72b0e5219443e584e90cfd0d2627b8348869716241a4c29707cd0c866568cf885ef291c33041198b32046213ac3070fe5094e1908000848b22f42fe8593082e164210bc4a704e904660328922817f2aec01788f3017e04641c18972823300bc47980bf023223641b9822d172d04661bb837510c631c445140bf956a0d0c10b8a4d013602fc0d6803312da087c2b4820102320fdc486841d13ba25744b885c50ae61e143c489bf0fa225cc2068afb0e9e2f6a0d6ca4d00be356a08ccd99114602fc411803307e6046412783490c3104664518823017e00c4122811910c606b409241199146094c08c8971043e052c17b8393041f0da41b5834b041d0bde10f80bf07ee25b446c8973048f15a42e0866d0f1615ca08cc3070fe6085a05fc119017e25c42cc8217925e136c4ae40bf82321ce43068979098e019452682f7042e091c6ad842f0f4602fc075803485ef114c306811912f2131c0328739149a34c412780c7085d046617b8a4d02321044526805f1ab61e8a08cca4d00be0462208c05f125e03ac26f83d9838e049217bc2f7043e0c642298d3085ef019420d843284a700bc479836512e9091617b8d3a8233085c0f98252822f0164669402f822e07cc08b802f0232041c07f802500ca1062017c41109b2045c0e48125005e0d24440824484eb12ac263402f822e086c13a8979020e106c10b80ff0066091c21983d9005e10663d184d50ef9104608b8d991a6509d65148a5c848b0c941ef4119822e09141a04117823209d408b812287a703e437a411787a6046408b824907cd102e032812284eb0f4c10d811702061cdc053411984ea046208bc97907a6086c4ec84190836102c08b841112e910660838a5f0ee9104627b8ac118fd045e20584d5022e24ec52b84f6822f0f4c10d83d908160d1408b81031102029c07f8979042e1fcc20884d309ed104625e841b08321e52205c40b09aa0f4c10d84110206029c1ec811701fe102c10b897901d612f420d83f30efa10bc26984a688230f4c10d89d91046048a205c68307a6086c4ec82170822102c0918ca11b32017c3ba87a288230f4c10d83d913b2085c4bc84110246323c07f8107014e106c49787a316721066018842f0a7a129a208c06500be1dd4497440b92f210741e9821b07b2276410b80ff0206041c08b8881014e1e8c12b8029103e18cc26343d993b21484515811e87a728ec54443c589e214e2006c00d0ff10ec60e381b5014d0e460e384a7001d0dee10c847e86db12942b343658222007a167c6e710cd0ae6252863481b30364478429185220e344a742919866233a13ac2fd13b109962c482ce84830c442c483e08407137441441e586ba04c20ecc66715e61a2c19c85e3030611f453141d784ea214a0d7c5f70c2d05061b58141014d05863e68817143a02142e5844107761b5c388816103ae080c13282b9066d058e06f84030b1a15da0b0c6b507e2079418e820303b1021640b8bc70cf2191c2b9857707fe1b5a001ccf30006111c2288271144e1e5404181fd0a91000e1c78163159e05840018085037e3382042ccf3010a05bc09d81370f2a00bc2248023055a09ac23380c9014d05860b18cf317f21dbc0b0813b178606ba0b1c16308e21f3c670416382c61dbc679838f06f609041b6829106c9058e09f816319c10dee1c7844b0de20f7a0b1ccf30276058c3ca424199e60ab40418c3d0f2901360f5804c809f013c1204371837a159a1b2c53502d504860908968868f1734340412182420c5e26e884c84df1624610423f8916183c62b412193261d0449d8987047e25a43a0893b00ca136400b886f0a120484607868111ca0dcc1c2838711fe22bc3c989d10c3504864b484d112ea1d0449d84d900ca09bc4c387cb0fa226fc3c489f30cca0484071861b198a2aec4668c5911fe072409181051102329c1278597040208542b48581014e15cc20784a70db5005e0748016861b16642528436847f17342e088af029e2642090c0650242041c466834d047e23fa149c595043e1ff2137c6550cae2b2410f8aa712e9097621f8d3e847f25a426d893b00ca049426c81c8840f1d6c4db85790a861872025c2ed0096090a01cc6650f8a26d401c8c5482e30704053411b8cda0df460c40d9871a235a066c4f90ac501a61a88206802f06f40924007800e033403488a1002e259c47880d902361fdc4b4411b8706361c4b040cd92ce258403488a1019a046c4b486531ab201a4450801702e2259a08dc11b000e005c2fe883f12a6170c108c52d0d35061e1008590823703344b3800712c2005c03488a102e2046c1888979050a24a208dc0691142005c4b38171019a25842e68883023622fc32c8d5912d2061c13788d6830f0e343814171870e0df4430839111ad046e0668967000e005c4b0806911421ffc0d98315038a0dcc5bf8d8712d103360038017023620fc066888306a222fc3ff8315038a0f9a066c0691142258400b800712ce046c1168595062225e414288bf11ae03344b485fd0ed2341c49f85dc819b19b41be831b0cb2173430683b7146e1a3c3e587210e5227dc1dc80f906c21a8c352817f04be177c2f9863d0f3e1b8438082111916033407d84d50a3e)) (q (ReplayFast.packedGroup 6 0x12bc29a86dc895f12bc3c886e5087914d62b488f68a1b177c10884bf89a223ca237c7bd0f9a303c3dd831b06a21c84552820912561f14385852309de21ba225c4bf0a3a11bc274865902661eec4df89f70896191c3448986897f143425f83510cb214d2237c50d08de12fc1a886590a5a14d638f8aa08a470e8452740d38246034c09243998732002a25fc4e912da196410483510cca1eec4df85830a1a12fc4eb4521839209be137800a8a3f162461444f592e613444b3446f89b211bc4df84f48a1b0d4432c89c489eb33a44b044ef87362ed45e281e3177d050e0a1814489d7126421d876a89d333a44df846e81df13dc07744e5803e20ca0c6c213031912d62e28a5a87a30b94519427d882a131205bc4a50b261bfa052c31b07420d341bc85d507a2029405b827d18b1030e10f85970185128e251800a8423163c10844ad8b26204a085c10b1072136c41f410b8caa12b41a18653109a195c42084b512a6089420a88a902161a7402b84a70b0a10d225ac653109a195c42089530a5912b632a865710821f9c47c87b487fb09341fe43af8f7627dc3338ccb075e184223dc38714250f36252847a835710e437b81aa871f14441e6434f89e2003a16cc38f07be10b44ec417d894a1bf20afc4f702bd03d63e6817c809f210426e895c809b08241a7804d009e17045e380f505b217a430a44a98cc631ca250c8b513f212721e6c3cd17a112762e48614892f072427b83e6892b12942c7855c89271ef43e687c5136a1eec4fb83830cb20eb433386ed09422a3c59983d11772174427386d488f70ec4007447785ca17241c187c50f7a1f0c4da87cd0eb60b4c62a83d70b7e028c0bc83ab0d3a1adc2ef8cde88df1eec099446186360edc53944598a0219e21a4c53106910c2e185800a889b0e3c00541ef89f215820e9c1d303dd01de03b86cf087910b61c78a6087771ac435c40858cf219ac04242c5894a164c2164285858a0a1443084d907750fce5a883bc87770eec1dec4db10b90eee0e4840b05ee0414545886285ef22041ef42c590da19b443385c106e62fbc16288530e6620a443084d909b613440e4885d10c601945a8840b01c603ac08287e10f32220427b8a010242165c1db82f6858b00bc142ca831051063e2e682c482e30b046c04169836205c202ec2e714f500ae24a861c80170eec4508d9f00162284015889709b2137441681c900ba0dcc1f1400b9442002a049c51d01e222a2005c4bd0056225c1f988930cb21fc427b8589115a22bc455866702d2063c20a859710e2229c1a88a810b821eec3e18b4b13ee1d6c14285df00161a8c44a859107e60b24049805c85af0b241b4400b8fe20fcc4498659097a199c2e0835116962a043dd89f70f861d6c14287bd143a1c8402e802b1132139c343845911420764284833d063e002a142c6890d1618540c284e70eae1dec21b418f87e6224c2f3818f06a22a0410487bb10161c844df844c831f179c01583f3112619643f888a70b82063c54084830f860efc1de875b05e1063e438805d06e600ac44b83f311260d4c230882d10a207240328123020204146cd88811142093c2848cb082d305a401588970b1222ac27b88af07e6224c0c7840f050a21c416b8353105a07240328b510816038c0828d9b08db220412b42d795021eec4df8a3d114d0a1632c835115021eec4df8b34831f05a4262802b112e162445584f7115e22b433383f3112614742a98ba9086a1f7c4f98a8102660d4c4388065105905a60158897115a01741b9846110a20dfc44a847f102608e41b44095843a2bba02ec8a10056225c26d84d9113a1374268882d1146072402e88af09ee025429684b50fc20f9c565869a80bb00ac44b88a109b2137441681c909a2228c26d889d07e6224c0b488ab0b12129404b8567001e1214294828515fe017444a859300d221c20b4c02b112e228445684d909ba20b40e484d11146136c44e83f3112605a41a8887100ca2d4420580e301d604146cd87831102093c10082190642229a0b4c8ad15ba324c456407f8392049203cc4f5031e14e2015c02b115e0064450402b9442228401588a7115a0fcc449834d0cb21344451885f0b1e22ac01dc6650b821ef44d58a1d0f9a191c34084b70ae500ae01d88950786228426e801f115e1344451837309b214b425682d700f206f40b481bf0d3a0da42d88a9b164e00ac289807e80f301e43f883f3112622b444c8851053a22ac45084d9003222bc234c58f10bd01e645184d1114100ee1f988930baa0fcc44983a1069a0d7401d83d10326228400c84d909b60b5c26888af113a228c2968079115611262c7844880f301e41f9889307420c6c1a6865905d631641e888710f76064c39089b3081501e61f9889300f222b2233c3511185118645081c307e6224c32c84dd105a03a45da8b5103c6005c5e2887100920b4422ac351192219921ddc3bb1139113628e8aa086671c0419943f987f2280a1ddc4db11410c76334866b0775002e1f9889311321fc418d831d001503f6440824b01f90bc630a82f10c25112e32c89e8889312940074445863e35fa21bc6890d160efc293443389ee217a212c58907c610941f0443194320f82214c189014d10960db8484883f099448b848488331364570834a882f16243bf42f181760bc21a4c88106910fce1f988a08823) (ReplayFast.packedGroup 6 0x26243da400b87de002a16cc2d90015045e08b800a84eb09d400540c18182002a001c003001501ce039800a87530ea400545ed91b6002a1c5c8470015026604c800a81c30384005427b84f60e2a159c27b056517a6391800a8bbb186400545d994a6002a2ebcb4f00151756413800a8ba709ec434442d885a002a2e7c27b0ddd171e13d89bc8b6709ec2f745b18d9a002a2d4c27b0be9169e13d865a8b4b241c00545a398e2002a19ac335001508e613d8238829f053c00545a18d0a002a2c6ccf3001516163c9800a8b072fe4005457193a2002a2a9cb730015152652c800a80ab01540054547981a002a2a0c759001514ee5f6800a8a7309ec5e545238fde002a28fc913001514363e3800a89df171c00544af963e002a17dc2fb0015118e13d8b6288872d34005443394c2002a1cfca4100150e5e50a800a80fb01f4005426984d2002a17cc2f90015022e13d808a84e309c400540838106002a136c26d00150c0e181800a83ff09ec0ff408984f6022213bc27b04ed0a9e153800a8103020400542a5854a002a156c2ad00150e4e2eb800a864b176400542a18542002a184c393001507e60fc800a83e307c400541f583ea002a0fec1fd00150c16182800a860f0c1c00541f783ee002a155c3090015098e1cb800a84170e7c00540df86860d141c6843080df259400a888d0a1a21244c784d909b6134449b8971157623241a880df00de23ec0e4820b08662644540826311c20e340c383df0c1216c41b44263802a22341a88a810f761c8407d8a6710d603c46aa41878f8a1c2c20a81c9071a0f7c16881870475082e0e48015111a0d44104843313222a0403487c511c21c2c1c68ab9047501be286884912ca136426d893709a225c455d88c90cb20054446835100dd03be5528cff01e22e0c15540df89a225c426d8937131e037c43580ef002a223407dcc0f134e04ca077c1e3002a223447080ef11f60e344c1832b03d2038c07580fb001503be06f886b131e0e142848659002a22341a886650f761ef439087cd02f219f434086490eda142400a888d123a20744c18afd03d615c46dc816081bf196400a888d06a2078c5da88fb00df07444c8852d098a260c20784150cca27c45c840158a3e259426c806f11f6259400c899101de24dc06f801481df136c4b240159b16082c2cb83190c0a08641d8801501d62d4206fc06f11f614e44c88965000a038c077832b01be2e52077c06f11f636644648983131e13bc435838503c607dc0058afd0bf1037e105859700ca18141d88b5101a60c940ee801480df263c037820b09de21ac1c6802f01be23244b286590a1212bc07781c91322199c33c87cb13ee136c49b840b07b603da0a3c38d028d082e105850d10921954277886b123a20744c7898312ca15a4284826311920d3447d80df0886264433386790f961f444df87890ae6136c259840309a2276c1978b0f1149110e105826311920d3447d806f071a259426c80ee84c71434424844312c9082e4c7850d1092098c105800a84c713bc435838704c619544b285090873279433242638a1a21241058afd0015082e037839303ee1c8c19580e301f7274400a40df80de16d41e1838d15fa002c50b83ef0e46290c00a40b99486002a037c51f095e148c03789650172038c0758d8b002a086418c8b94817307244b28b51172901be4b284d90a8e238429d854113220edc339831b0cb22594277886b123a20744c7837f0a12303c3e587d70fa61c8439489f70de611841b1817f07721a9434684dd0b5204b409785270ef21ddc3bd86e10e1a10fc21c80fb00de322c10586b504c6037c20085d102ba02e4231454789a225922a0c96509b2259463a84330a450d2627b83488a77259429188c9005e2d021a4cae106921a62291c8fb0a46238229cc01912c9148e4c7896509ba212429189e68a6b134405f4523923a01ea277c4ef0a3f2124286c4dd12c913be07484af037a049402f8059023e263c63884ef0656320406b8d8a89df24741cd839511f6238403d8a4d119112be26c896488df040408f426b84d6002a1f7c0e30f250ed6127825100ca131a151c2a300150e7645980bf10ed0cee2f3844a84bb19bc58b40f7924e0daa06dc0db001501361a886590cca013407b825d06760d4426c886104121f1438584ee867701341a887bb0e42181c6a5425d809a1364026865906a221fc4b340f792a6013618d83510f761c8432c8209067624ac303844b0bbe013412e899301ee1a6c29685b31095097602683510f761c84104892b132601341a887bb0e42181c47e831b06a21eec39082090cb20cec07887c50e16072424b82d118a103de27b88fc809b0d443dd87210412181c02680f711e213dc00340f7925625a2026c659065a19b43dd83ef06360d443908aa504120cec49583b30c0e1f0c3ad87bd0f9a28743e2870b0896177c60783b504ba1984005831701ee20cc02688f684bb1f34607825d00160e74291886f1322070c28f439d8bbe03dc28688fa81ef13dc34d852d0a621f1c07b839d122103de41480f710c509761be82810b7e05e412e43b58f7a1f3460783510f8a1c2c22585df041211bc1da81c909ee13bc34d8c0d092e14c400584850cc221aa1dac65906a2112c18d87bb0e42181c1968aa5076a19b41f7846f02221ef43e682090676143447d85e117d6))) (q (q (ReplayFast.packedGroup 6 0x6cc2c48607037627641a18d9908660884006409993261c640a187bd0f9a18342e08099000203dc47284d909ba030442640998732264c38c87bd0f9a0264001853d11ca070c336867909f204c40bb80e90a75050e3e1875b0f7a28743e2870b124a07a42e681a5039e11ec50985790a02141c27e800106e60fec0e1843f084a0d0c1ef876513220804168861d047a02cc24c41358b8a07a43e287bd0e1628741ea82bf034a2f1c09a821281fb1704284808481ef0dfc4d6400180022182077c2cd049d02ee1c18346816f117c20280ab0e921dcc28783830b7d028e63781a70d6d000600080a3016e215c1ab834d109e25e442940b789ba20a405b88550146000405d885306a2213c07b80fd01de07cc18c83bc81fb03dc05b885509ba20a405180010176214c1a8884f028e0e34071832b09b621742cb806504aa0f7407e40f7816e215426e88290146000405d885306a2213c10e821913b203bc07183f281df028c00080b710aa137441480bb10a60d441c6848919d502ee1c68343068a1ffc6cc82250446040c1b481c5168a09dc27740b7814602dc0778853069a0d4405d885681df125c10140bb850a213a051c0b70c1a000405180ef03a2215c5f780bb10aa03dc0a18853040607240bdc7ff05560f7a0a1c86d016e29fc3de87cd01de199c43385c10cf213f405d885501ee2fac32987bb13ee1c8442c8a8b06360edc0ec40bb814602dc30680ef03a229fc3e1875b0f7a1f3450e886d10b20d74433866717d6170467c84d90cf20e2427e87310ebe11f460185e3174e0fec30980bb093103be26c886f014603bc42b84dd105205ec42a8143061229fc00085e910ce061c42781f70baa0dd20c3c0b710da170442987c30eb60bac30a85df0d3a21b420f8b2082f703bc42b8a7f0f7a1f3443680b70cda0de416740ef814603bc42a80f7040613dc0e4854681ef21b405b8a7f0f7a1f343368a4508b103be0518bef06d209ac26c84f7052e1a6407784ae8147137453f87c30eb61ef43e687c5136a02dc436800110b220a407b886f0146061c42b40a38b920e0c1728179014616e462a83d709b211f4220817b0dee1e940d4808f0bee337a0c3c86d016e1f343308855071a174c26c84f681ef21b405b8a7f0f7a1f3433088550b921f0c3ad8a1d0f8a1c2c30687e903a2199c53b885705222fac26c8679039213f443384db10ba03dc2bc857508060fc4065818716a2049442780491715061e05b885914fe1ef450e84810eee18340e888570ca621b433387bb13ee0004075879911f2214c545843710c6177c1bd8187109d03de05b8867039200040f4827f109e177c4bc85970816204c07b44198b2e01941bd84cb134103be298850c816f02dc07743758f32038c19540b7816e213c43580011516218c26e882909b207242c382690f32038c237426981d6016409240b7816e0d6c1a88829092e214a05bc86701de21ac26c826910da13e453f87bd016e0c2c509817d86e6109205bc5890002136c42e80b702fa0f941c6813084d321ac07784d914fe1ef443681cf04230e6421241cf8f9a287460e85cd18c903be42b886b0002006443785fd09b213441088862818307242774001800221b2020c3070efd000626c8b21077a09a442b84dd10520dd432a88590fd22aec429834d14fe1eec3de8a1d0f9a2b7c42a80c106e60e0c20c841f01de213c6638b150bd215a435f80410f3211140e78000883f0d3453f87bb13ee14742968c2b10dd03be22585df069a29fc3dd89bf0e42195407783ad0d3a21ba20cc66710de14b458a85e90ae21e62060c26910ae0dd426e8829097a2aec429834d14fe1ef43e68adf10aa1eec4df841d0caa21643f480190d0219ec43784f90a0e191c18e852d092a1d3c58a886b082611dc2c0857d040208242ef884f1b3603041da437584d2215c268886309b2219c2e0801910d611a44374143995615246cc85710bd2245c0a1434987121cd421e426984d2219a189c58902f909a643683490cce09a432a84d90ad20c4c10183c310b21fa426884db10c6217455d885308320dcc1488a7715b20edc18d87cb03da079c1ba868f0e5227dc222817f0d6510660e4841910d60f24427840b0fba0f7a20cc589094a0fa404b84848627080c1a48bef09b20724137886b09a2218c55d88530676147c427426990da09a4189839884d321b41348a4510d509a610185b510da219c2e685e906161064071879903ea0a9413489d909b209ba20cc5e906921614195884f03ea1e646cc885300d20b6442a434990de136420c886b09ee21b420f885306860d141a480df0862213c42a8373073219b42e48a9906b620a424bcabb1641107e101841910d613dc43683c30392151c2e4841f109e0a3414883e2883f106443584f7028e0a1442a4419884a0e6424b8853083e106431a882906b6213a24bc3c3084a0a44026884f0622125c101463594fe1ef450e886d0832213c6a4886688330c4420c46338706284a30ccaf709dd185e38c88908c230e0c641460f871a06ca304c83909ba24b2303cb7f0b12181c3048121112118264c983df0e321ef43e683730cfa14141cd886e8c0f18244c9866d0c0e2392304c6670ce6238c303c38d07bd181600a888c8bdf004c2f740318062314a2fac3090732233a2f9ca3f12c117be008800907dd11e6175847887df) (ReplayFast.packedGroup 6 0x83a039c51300e5068e2c68073041630f4592836b0f82145409b833481b7001c00f800309c2163a00fc0db12ce007c4b0835901c3194c1c18d5881b70f0c4b38683000e1aa430685f101b603820ccc1191259055622b845b0af1038646b83a70ce6194c1bc884310f619f427c801f0222038409881930a7d038600f83c3000e1a0c354860d11ae0de41d3865312122024332853f0f8a0ebc0d18199136a0bcc69540db80de001c2c780030ca6259c33380e10b6a007c1ac89a90cf619e41c284f901b5038603780070b1e000c00f806f000e163c001865306b21994037811102aa00044b38359000e163c00187c5136a1b4c1d688bf12b601bc4b380070b1e000c33387bd0f9a12944b0801f02220d640aa8001070a19ec070867c82ab01cc28885130bae17ba070c30900061ef43e687c5136a242440484f90cee01cc000819d02aa0f5c44182d10b3207dc07084430c7215ec15242ab8b1e000a142cc450cf5098e46b826307150a06296800282f3286c4b0878f0502038c3cb81f309a2136c4b6893302f20614032846c85030f0c506827f92c209de5a8825f89b624ca0bbc3110b1205da0bcc59700ca00bc1e1817901c603ac074879712c207cc26c8a0d02460414440824f042a182c05384a7019200b4261855f135e118c23985db07320a920bcc065143601fa058c4cf12c1024632b865912da2aec462400d943626141c1817905ba0d4432c8815122a097c39f87d10f5a320c1e782d30b7e0eac0588807001a024437140b18d060d4440a8983081a112c1048af9090e1f140588d0e84bf19644f9836682f30d440018653102a245454087c509261c2c47b81790b920b8437683870002097c4b0417980060d4454087c506a226140378003122a2054540849311ee1c9c4b0817911ba0e3426c842484bf1364135825f108909b621f82df18161ae4345417986a2000c54087bd0f9a1eec4fb865906fa1a9403483b30cc205e42df82810ea909ae26e896084bf0d445da80e903c6090c024807e848b09b41b7410792de088c083824482e705cc000406180c20f6212ac6a30126322a013c589004d0886294800e84270b5c23f420381fe1e5a0b8c1710001076649b893901f6234c1c6842483a313742e141cf86860d141128428838b2aec47941c3876226e20d4c8f7003225820d3c1e91471061e100851a830b14bc54a417783920fa2008c56b0b7a15d2004c013001200442f78bad07ea04620b8c14b071d058616e853911f503e607c888282bf0fdc2e68ac2827b1f3463685bf143a173405d86710cf6142c0f68647015615ca07cc0f90032000c2688885027a000467284b1111e137441580dd09b2136c29681bd157621f44398aa30892181209ec4d101f20064001888f110a137441587ed10f213642968abb0d3221cc2c7829d0c0903e626e84d9105621dc447838d10ea0e6c000839906e6281c09e800301f2050e6d68872825b136c43e40f98a122ccc3e589f70e521f54329866d0fda21e418d83b708c21a8c0bf83d306c603e412f851d025e04b40a1858909a2149c3bc8777001e1ad421f848b0802174436841438636142459987cb0e5219b41db8363025a04bc4fb86a301f2194c0bf87d10f121fb443c860509a2149c3bc877711121ad40f6848082831214132413d873613dc26888850a5a003c2b0846502be146209cc7a1014d037668b83c305622aec06e412189b6220a06ec88509a2220a065c4dd110502660de8000810b05c40c282f0801b1cfc3e88a8d099a0b6c1d586c8800720644b4800d0002261c04280031326048444881e90b9a1c641c3850911bd003604288ff024222440068085130e25a4090889100061c640f487c50e1623341a888ff09b20c5c0e1839b02422244074807f00920f8c1218589128d000e47f8399024222444c980dd119a2b241a8896915ce000c0fa8bb50002142404c857111c9026609088910e321ef43e6809880070e6406e88cd01962b9c2f4861b0f2a04e40008003037604f40b64139932603744668ae712d20484448835115921c643de87cd0a1204e4472809990fe19b40e4826f013104e61cc8ae70bd21e5430d842d13b20504030812481fb070c00040dd82422244006c00d12d1032e27c81211122264c20e89250cb20d4406e8001027226441718c9d12d2000409088910e321ef43e68a1d0732249441280fd01960da426e826d109a17a43ca413995ca2134586851704dd037609088910e321ef43e6800311ca19b404c8ae5109a06ec571826e813333744c84085824222444c38925104a0f0c1ab896909ba213441d88cd0132050c3de87c3143a1f343ad80dd13220bac0b080010272264c35485c100f61874472858d02ee13e414c8c67010a078c1fb80cb0f2a020c39241778916137442684d906e105864c3809901ba2644090889112d2050c26e884d107623341ab8925104a1d744c940dd92d2050c3de87cd143a1db43dd89bf0e42048426e884d10762b24466889106ae107449288251326230c4728ae302ee00041c2850913be31b434081630c9205842e584d101ba0c744ba84bb0e9e0fdc2098b91058905de26e884d027206f42c185130a22175c67041438242185a04cc987024222444b484dd109a20ec1ab87150f7a18cc4c9400d930e264c38c87bd0f9a050c1cc809913220c2c572884d0bd2)) (q (ReplayFast.packedGroup 6 0xaac0d1410d859e001415484710a9e13c42a685ef052616b40db863d05fe064429783410836092421a810c836f0aa416780050b32043644d895b09ca0a02002c241059e001415440678b2a087c1284005862216241f3834b039606dc10d834113ba093c03380050eea0432150c1690345090615482f104820a842388d4305520bc4120831788e2114417acb1b03bd0bce42586eb10890bc616782a908e202e40fb8d430b5a0b5c15582df83460b6e1408b5e85af191468a42cf855200bc29a80b8858b2c6c04c42a985520b1416742b7856e003a162c4710a420b1415342d389a22a1447942cf81760aa443b82cb857e358a162c5cf16350afe05c82b9957612fa15bc4f116350a6e14d82b085530aa415884250b9e0e62154c47116360ac4153c1df08490a6e1ad80f9084909ee1a883531055098e0af8159035905be03e816e848f105414084c48457164c15c421d995615c2073c2d11929016e02d80e70249083e03184a702d701f4064403f85fe00fa0a5c3930751022e0a5808a810f052c043414582960512000c16b000105be0b7800082db05b4000420b841600020d8c1b1000107060e0800083f3144c00041f18a22000203ec07d0001020e041800081cf039c00040ed81da00020dcc1b9000106ee0dd800083bf0e6c00040e581ca0002074c0e9000104fe09f8000826f04dc000413b827600020eac6830a79073634186a8837f1a0c2cd40038d3a000a0dec699000506b634b800283471a6c00141a18a62000a0cec4f70005066e3018002833314dc00141698c02000a0b2c5fb0005057e2fe800282bb1a4c00141598d42000a0abc2e1094100a618d8028827b19542bf40ab87d602aa09ac379048d049e26c82a8822f0c4420b41078176130206cc01d01b103761cc85e881b70adc0ea40b786b202da05dc35701b9006600c801c8173007447840178ca623c41b988b3002e21dc6b18d590bea082c07d8000802f23c41b980170176345200bc8f10172005c47540bb8a122ccc26d87cb0fa223ac4fb878909a223cc26c86530cce02ec47d888b01b6165c1bd89190832348462f821d0385036e3338331064102ee0328119029e0c340af8414802f000426e883300ca136400b40b989b623c205bc3531165028e46084d511710276447887900f621d203bc5690b8a0b941e88ad50ae618740ca807387fe13aa02cc169000101562958002808f055c0ae8071053501161a18431068900e624f8cc880530e8419b401f872a000200ec01d12c2007c001802900de00e444181e912ce0e0c2e685f9000e22fc154858e8073258400e8909007222fc1a68055008a137c57c80470f790156014806f003e000c2fe80070b1e351c2568d6e80730074014803900dd011e4b387cd143a0e0c2e68af5153e02ec637813d004202da022c02900de007c001858f000d00e600f8003008a02fc01c8046808b007c001883f06b209ea01cc4bd09ae134c26a841b033220fa014c01d078618340148883000e1594165896705ca007c0018909101209ec01c883f0cae196405f88be805300744b085c5003e20241ab807507fa07a435f81350cca190432188b712cd00764b08909078601cc41f80291106007403780550002259c00380e90aca06f4248826300f60de402288be80ab0074037802911062584039883f121220244b3829d070a22fc6b2804586ae19b40ef888a803b00a4441835712c2007c00180450002001c2c7896700aa26d400e809d05e901563e287d7113e199200ec505070a06841ab8909136a1bcc5be8549024e26640ac801d00aa1f444f98c5905e901566368c97166201da022c073107e007c0018055008a007c001890911ae259c03d88bf01d2082c2f481070ffe1f040dc8b4280ab00a4441835712c2007c001890910122be43e287bd136a1f34003858f12ce011446b8adf06f2172c2dd83a30336028a022c0070346163a014c96100e620fc0ce8055078601bc00f800301b606b445f8c590f8a26d43dd89bf069a15a432a802903e209d449685a30002027426a895d04e6007c00181f1060e01142ef857f0402093c128805f0c4e27b2022c01f0006016402f8044813b007c00188d7000e0d542c74059860e07c412b88bf003e000c00080070b1e18ac1aa80b911ad011605385370d3900a603783070f8201640fc8117049e09d4022860b045624b404e80a1059a13544ae81650a6617b415380830052073409241ad817e2ad43e081f904ea353202ac073107e067406d83c30c1a06fc45f8ab50f82001c0758565149a0184263805481b72424404820f00de06b406d88be841f195410781ad117d083e00f8003069a19943e289b5000e07dc2d180e30b1e00041958355059d0676039883f033a22fc48482bf00b2083c00f8003033a22fc32c834d058a01bc00381f70b46038c2c780010656259c43f82cf8612235a162c19d037e22fa15fc19d117e06fc0378595073d083e3e085d511ae01ec4b341bf9212202406d419d843e2934229809b00be154c2d887c081b7168c000829d12cd01ce4b3835912c2007c00183c3000e036c14a856500e6235c33683791532256c0e8841502c901ce00383c30aca0c241b4819d037e01cc291419d80de0d6400f8003121220240008385053a067445f820f11060bac4f78a330e7a1f34477420f86120dac2d2897901aa) (ReplayFast.packedGroup 6 0x3447b826b108a056430788dd009a098a0dcc3e50aaa18ea0d4c5df0896057a09cc1a1037904de2c98212810f0dac09b80a680a711d4043401d87c20f8c17c8296801b0f0c0d4801d09b213444b68281001a2fd40de400d902a24540068985037223141a6875d00a5003600685f2806b07ec0f98796801b007400682c509b2026413b400d801a24cc26d801c801b25841e182c5111200d4006891709b2018409c8099040508e600f800306d208e41a1425f88a62ba41128a2484070d1402d8202834f016c0ed81fe829705940a54035803a17cc09f801d006a260c2f981a71112053c12f41a7878606a400e8035034e23741848433118a260c1b4827109b20aac166844b0bbe068c0d0805505410b36155815f035900d601a88dd034e06e62f9801d027f2aec58240358be60c2401a88c50bd215c46cc8796806b261448a8815069a014c3ae821d0069014e1e181a9003a136c57c84d909a20b344994035878617cc0d483090866183400e82c5198e222415b80a700fa06e401a81730896177c00181ad0aca153a01ac30900fa05cc000813f02761e5c0fe8053006a11ac268851508120b36123896c858b03a42f941818302104a15bccab026e0daa154c07d014d0a864d184a3014d0a6e0e488f483031d343a88b0f0dca0602045c1c900ca102c1bd810511020ed410a80a7094e1a9c045802d08e6130c2af42938cae196405f88ca84a3068437c422789b202e2110c3730702086e074832a834f261448a807b118906461cc8c630655025604a89d882472e6404185710f6e045e09d836a821b004c08b822680cf223c091806706a2025e4658abb09e9019e4478067012e0432091c09710960a6c033888f021b24e40d38966812f259c018c031088e114458d8013094a043447e8589024618ec24280970795043600c810c8247059400c82a711f900c6018810d85561374268884b12e60a0415083cc806312940338013003223f42c4811709ba134442589730392088455d809717a200c424285df1691019e4b3806702be006447e84db1272009c1e540678026019c00c88fd0b1208ac113406792ce004c155822b143d004e009800500ce029600c88fc80cf02942388005021a019c425410d800a2f5a052c227000b004c00285b51525004e00982ab03220aac10d8471014a252c0918392814b029425282ab021a18f40df824b890a06840d14241870610e2086c10d037d0036462800d11ed06fe26880b8821b18bc1558471021a06fa052c24108e224b415584d100be24bc0c8861f0b5a189431180a484830aac4ad84d509b620fc4ae80b903920a0400786230345089e49c81b789b6259a0c8c2810345048e2388d430b5a0aac0d6410d8b121544150829680cf12942c481c9056e0a9a02fc95b1af9004e2d684711a860844033801300be188c31285ad0c42187c2388007003202960b483b109b6003c2788aff1215019e009805f0b5a18842388b8909e20b4c003405f8b5a188400284710b6a13e42f781f1000e34545ec84dd070a042c21c40138c4a16b4310861f08e21834009805f045a019c16681b70bde13cc0038cef1a2a2f6426e87e5014a20c43cd836a80bf004c31080050b6a13e402f81b7000e33bc2f98d150bbe137400c882b09d2057a02fc5df0bfe017c0b440138c4a16b430f85df000a11c42da84f900260b342ff816900ce017e5a58030802718942d6861f08e20ec4009805f00cf0904128405f8a42188c2d686210bbe11c400784f117362eb45c4844b06ca057a018c88f0896232a009c3b10c4616b431084710062089c1a7801280630ec431186210c3e11c41cf805f014e04340188191023d00c63118621001d001623882a9000a00c430f86210b5a1894311824104a20b346a181b7016e0ec4033810d856e03a2033c0310c3e189415484710b5a090412882cd000a18843118d43036e02dc1d8832b056e082a018c031055211c4091824100ce162431882ab0fe6092a033c4710062048c0338d430a41019e09182a908e200c4120810d0fe6001412581a309e2019a086c471055200c408642419a8607da10dc4f10345048e0188005055211c405b85891a861762018c005055211c42288031016e16241888b1b014703f40ef83e8806311c422882c508e20aa422880050062028c315862d0246003c05c824b050200da0bbcdbf11f9028e154845108e2028c091c2f502ed028e15480050062028c12582aa814700142388241055200c422881230a9a086c2278b15017212fc1a680a2849702e4124c019043f136c475421b83e6086c19581a3003206a400b88fc84372c6c07441238552086c12085af0c7a0bfc0078191023e048c07182490496078422740318b320a3c05b821f00610a3e2cc84a50b122812018c06516a200c4186424188a20014154847104820a3c13480b6851f0b1405b4241848218bc315845108e20a3c58d80fc851f0c5c1f44241855209042c483110c7a15641f34241800a0aa412080b7816e36ec4194241816e09041558269043706d410d424189ca09a410fc1b50ab6086e2ac828e837f0bd41f441b7852e09ba033cb9b069a2e22002c2a908e20904002829300ce04366a18306800b0aa408682cf000a0904238821f1a860c1c0db861f0c42094410d81bf037906de05c81b705af006468a421f8b5a06dc16b80b8836f)))) (q (q (q (ReplayFast.packedGroup 6 0xa0408381e90b8a1afc13e8a1e820f003407a828100de01cc17581071576053446587c5136a2a1c6d188e306d2000c1f6827c820f00340398a1e81eb01bc03983ca805b02e401680f481ff01542ae40f581aa0f2a016c00d0172023c00483850a1201cc03780f5094a01fc07d86550ad22be421c87bb0b6a17344df82fb0752177c0b483b10afa2894053840f085e00b441b40fb894a057c2c9822b0c7a16d400282d113f6064c1b640f589b61344497828101ea2aec45c40f58352068a039c3850a12136c17585c108f210e43408ad1033e065432086430fae1f444fa89b50e161e2448181070ae60b04039408f811e358c15f82b0816b129403f83cd02d20ea2047c0f511f90146362879d00a2023c05a81ae81eb027400680090172142405082ab11f60a642e084db0b4e23ac26888f301fe122c25380f50b82142447387fb026603ec3de87c3119e17d450e87cd0eb610cc6338679102e187405383ff0cd605d43a340ff91e603d447988eb0a12239c09980fb0f761ef446785f5137e28743e6843318ce19e41fb83ff063a1d3c2098b91082a094469140a18172035425f407f814201fa07acabb1165035614081bc8013002406a80bb10ed035605c800901760ac4009c2b91ac5002600480130047032c41540138012003401180ff00260324425401385ba07a400986330e7a1c1430881130485032626e80b88047002400680ff0172137441a87e517b20474424814b0416008c0c981b10382029c15784331062119c1bc8cef0216199429f8a330f7a0e9417480f48047082c098821d056e058417d807d095605bc064817301aa008c1f7414b89ba047442482ab03e207e42f7816505bd047626e8bd90b82082c08e87bd0f9a2b7c418816100fa07040a5821d02de05cc06a80ed07dd052e26e8bd90b8204743de87cd15be20c410581f103f2110c2f7411d86ce31640858cee81ff002404ecd1501710026004888f0012026404e80b90556287c25280310acd027608e8009013223f44c780e9017200342e281e90222287c20e809d01fd0476004888f0012026405c811d0556287c2528567001e05c40d0814a823b002447e806f01d2082c0a687c5155203a404c811c829b31642cf412d91962aec4b9411d85d61c2c1218049024903fe17585790aea0ffc201864306ce1f143e1870b0eb6090c30e80b30d95027617581110f1a287438587bd0486316426880491196355c08e40098172003408880ff0012004c07c80e90132136c43e8aa9001a03e407483830b9a17e443981a70655004e1c181e905ba084c3c687d70ce1002605c80ff013200340a6812d0012200c04e4009855612940078567034201540fc8013001205941d4409d813203a41058aa9041603a435f809d10e6245c195825f1b3502761058c59013a1ef450e87cd02c215d403e864713aa05ca096c12d029b03fc04c8247055605342528567001e004c0d082fb075205a4512816b014d0536074820b1552003413585b5029a136c138c8b9157636da0a6c1a9026609c426d8901029a234a138c2ab059a05842ce8a6e84d71afc1664247801a03fc04c806f01d2082c554824682c3082c0b04247841617041758299085613e43e887ad02e62b7c30e807d0916157c0d08281014e10cc26888d882c310cc15b80a681ff21dc07f85a7017202640b082ab09b623ac252800f050212fa0b0c00d0b9a026447d8161053210ac27c87d10e2e03a433085a9052205cc0358d9481ff21dc04c80e9041602e412388fb0556087c25280ff0ace003c4598013034206a41d442478132082c05c80e9001a170426d80ff116604cc3de87cd048e0a0c340866d09f2233c0b98433056e0aa2123c5c101d2082c07f88b302661ef450e8bc7067a1eec32c88e70ff609ac27e85070cea091c2b484e9088a178436b424791d6091c25f40ff868a17a419580ff03ea1eba135c7cd143a319c33c881707fe19ac3368348842726d415e83d68317113415a851e82f300142ae413f894a164c1158005031501fe0d083cc809b0f9c09c8880801b00344c2403586e60e641c685b2801b258426c826b108a258400687bd006a04fc462400d842609ac422807f12c2142407580e30f2e01344c1800d11ee1f3460788b511ba02461cc8570806b09ac4228961009a003447b809109b624cc2c5888902f20e64109826b108a01fc4b0804d09a225b407580e30f2e003447b8035011501fe00688f704d621140e4804d00fe0e641c68afd11ba09c4462828d04fe2222138c26b04ee211203fc26b108a0a8403f8049009a09ac422800d11ee05e4444832b03c607241a881330f8a1c2c55c824280ff09ac422800d00fe23da109c00d11ee077c135884503920f7c026826b108a003447b81df02f2222407482d10426012413886c10f8604cc150c8c504ef04fc4b042718656078c121823d06a208041a188c4842703a403f410583be02c60e483e2809b09ac422800d11ee084c00688f7009a286c2c4404d801a23dc1358845060227641888315090a01341f1837303be02c40828a0912d904162978105079a2722058c88904d6211464f87d113e602c44b68abb02662312101c15903be06ec1f1404d801a23dc10188c5009a2224188826b108a084e50d82648407003447b826b108a2aec1a2896d0206134c0a041fb82b2068c0d08140809b) (ReplayFast.packedGroup 6 0x7240ce86fd0ac2126c02a8bd0807300140ce80391056072401dc0f907c500e60068009000a067401c803b107e07a41a88509053221240d482de807700140e4800d03d20d440ce80070a12136c1f3829903b201bc03f8484807300340048005006e20d407e81e906a2173432c819d107e136c0ef83e505a22b1401c88490352092a01cc1e90b9a199414c842b0f8a1ef427e87ad0e1628742408243034a0cf40284037800a06740824009800a0024018884a8053066c0d64009800a00340148399001200c4418837f0cda20ac32c819d06a2222c42481a90616068c0dc805507260c9454b4031873206740584029800a06745f7801c803f0e64022400987320674219829707ca04e42864005800a02e426e8009001a00a400f884b09b618240188281006e04245708b5d1b06029c4ee80a9094e030c00a803905ca15a426e810b1096136c1c185cd0fca20d402c82390abe20c427c818f0cda04d456887d1184a0ffc20184b30932079c3288bd30ecd00de26e884b0706173441780b7006e005415584a501f6003c2ae82d1032613e44fd40378cb20e0c01d4031809e007e01480b9000a00240068037097a0a0405f8b15003e0a4c41081771196136c49c8031002a31643e287bd0f8608a44da8a1d0eb600b41108053151a0bbc03b4031855600c4208401f801200dc047800d000a136c00480370706173414084bd017e007c01c802c803f22e440089010bf201ec14e81e311a603a400f40398a1222d43e9875b007215ba01bc3cb000a0024006853500c60054155803f006d018e068809901d22d4401b401f803e0caa01fc4a500fe046401f841b02bd00a600280b900120034073802900e6018c00a81f716ba2b844f5805e819f03ec02f40638052001405c84dd001a002407380730c1a07dc5ae8ae10bba029c031820b00b201f42d282ad054603b407280cf0b5e1ed454b821d03f205240b7406389ba212c08585c1070a1424340805f0f961f4403180c3137e1e2412785690ae608041fb8581081e09e2039c0b900e6023e07a801480e7137441787e5106a212c14e807b00be03bc4184029801a002400280e7097a02e405f8073052605dc4658c590f761c8405081f709b624e4032810700520a0458a83090bd2023a083c281162a00141b983770bd203fe471808f8ae21eda039c0e7097a02fc1408b150172035415580150b8202841c285090d021f444f98c590b42136c45c80730caa014a039c4bd017e0a0458a80a1070a170428486810fa227cc62c87891b9a1fd426d88b90b421f4c3ad822d00a615a41068573080612cc03988b1188e0a14191825280e7019425e80bf05022c542d08073011e0c241d881c30bd206142af8167048a1ec207dc4a502f21dfa073c0e7009f06fc02740ef82c20704182820e81cf02e429a80ef079500a647182c301ce00a2077c0a109b6034400a814f1b6d03462848385164637044ab40a183ee0276105821a810319340534005800a0272039c2810916184c01cc5df0005001647e8039017200241168005001a0284155801509b601cc268839c80e723ac03285cd045a01cc47387fb005a14241c384d10d0223cc3e587d10fa60a0458a89bf0f121d6c69a80530ad232e42b981e703da0fdc1ff84b30972023c1d886af0101023e00182c701dd020603283b1014e102c054827901e2103c3d3858104020cbc127828505a219ac1af86d702520342029c0650b2e106420a881304ae09a412887528083087c05c4039817200e4004822d00e6001415588fd002a136c33288eb0f7a1f340168509116900e605c88fd001208b4039800511ce003402084db070e23ac171806511f61664252807f061a00fc17f803902ca350c3bf404189b600b4475400591fa002404781f700a623ec1558081016e02d447584a50082277400281a1068a06242b140b589b602e2040c05311f6002450b80b903ee1fcc10f40738cae19641ce4053801a002405c8073045a183426d85c109a223ac47984dd106602fc1ce8659016a019414081f7001a095c12780530b2e085c30581c7160201842af80811636033c19482a4819723cc11680bf073a0e4432c8053016b17740da86ae80a701940fb850904ae093c2cb860b0ad2014c1b985f50d0219b418d87d10f661e24259857280a717a415280530545023e05c8d150172002404782ab002a136c475800d0b8207dc039850911ce08b426888f3073a196433282e30f761ef41b987cd0bd219e40c284190c96191c2ee83b5040212a2047c0b90012023c47d84db11d61294020800507260c9407f8b88811f02e40398009001a136c68a88eb11ce08b426888f3073a0a0432c839105c60dcc1bf88cf030a10cc0534073801202e40fb820b04363452016c09901d22d42004c02d111e003403985cd005a21dc00480b90196142441580bb0482195c32c8885157621ca039c02d004600b4447802d10ee002405c800d0fda21e403982ab0c0a0a74047887280e701cc0a1408f870a02ec43c84db05c6195c55d888480e714241c280bb0fda21e432c829d09b6181443e84a500fe03ec17d84390b6a02d431d828100aa05940b4841b175a0ec4691846b06d900b605c802d16be023c05c84dd005a00340048073109203d615580d480e71374425835700e500b60478357001a02e40478009005a0aac037807301ea)) (q (ReplayFast.packedGroup 6 0x308c2b981ed05ce150a027c5570989011e333868b0083177c40940278006197c333800f001a1b9c3e589f70ad230945cf8b93088a079c0f682e70775007e39089f704a900460ef80fd01d2016c1958d0903fd003e0378011004e162400f800e807b162418880a2804f02e426e800f802200f42c4800f004e20e426d8006804f004401e8589000e004401e8041004e003c5af4041801a0104007882b03d2000c01e801102fa0bca007c041002200f42c483c30c1e0a9c0078007001a013c0018387146e1f443c487d70e361bcc3e589f70e52194c2e680110a12136c400890111a621f40f48b8d034a2f1c2bc8adb07fe12e40bf83b90356011a007c00d009e000c0088041007a16241538387146e1f2c4fb81c90ca6199c2528313001e13e428e86890bbe109409f89bb01f10106008803d0b12001c008803d0082003402780030b120c440518387146e1f2c4fb86530cce136c41c828f0bbe1a2428e80ce808300f4008831104c900f6027800309ca0154022804101720044252805500a2000c00c88e710ee004c006804f0006194c33385cd00222a045a587bb0f7a13e428484fd0a0e27dc50e8099034a00f42af405580aa01440018011023202e400c8415097d0146027800d0b9a014402285a710ee0b2c35f4051801a15a40288055817209240014051801a013c2e68011000600b40328387061a28dc1fb8a2e809f01bc4b384dd12ce000c008801911fa212c006805100ce013a028c10d009f0c4c50f4011802201ba022c003001a02ec07040118022136402c84e1008a0e1c0018c9f009b1f444f9883f1106134c0998810808b138405c800d070e000c64f87d10f12137c2e68311001a20fc4968599194e134c0f1820d00a100fe07580e30efa10643d1401189c2016426c8227007e00dc0ef83c3107e242440488830376004414f898a802300340f480030cce1734329828302660d441be87bb0f8a1ef435f8b4b13ee1c6c3858a1d09f213ec2818011178e05cc220826d00d61c4411d8289040a099a01fc1df006e0cac41f8d330376134c237895c806f03a441f403593ee1c84351809314cd002e1968136800b0294001c00509c200d4001800d00ba001401b800b12a60e6401f806f01ba14141cc84d909a6204432c8351053221fc0f1832b01c6235c2b887c0807f05640d9400b800a254c01a80030732001426c80dd1ade220c032830300160e5c1ef87c1042a276201bc03f006e00144a9800509b200d40018399001a017406e80e9013a06ec02681e303ea047c1a8829909f205b406b87c0807f001401a803f00dd00de002800309b220fc050888280070014006803700c601b402e800305c217140f483870a0a272c26f8ad102ae1f5c3e8848f0e361e24143828b0b6e15e415d807109b202b2001c063001a0014036805d00aa0d6c0278037001a0014031806d00ba015401a835103ae0d140ef80450c1a08b40dd80e915761ffc1ef8003017a05740b98001047201ca001c3df00060acc03c83c502d901ce2798aac80db01bc01a803704c5018e00289cd000a254c01a8037000a134c26c8d6f00a3018c032859700a20492031c0eb0832257202ec00500b313644b34031863600c419f405583d2093414c87ad0a8a201a029c883005e22fa028cc8d1102025201bc005006e254a027c4d9107d00de00284df006d00e60ef821a806f00dc52b8004806f00d4002800d0072171401b81e9080e1afc3c484d306a21f4402689cb0259013609381d6806f00dc4e68004807300d4002800d0072013401f898f0b9a0e1c2828cd51a91013601a80050c0a00fe0ac803b89b2001a01cc035040601ba01bc00509a6003401a8037045a00e4302803f03c600bc26c85c50ad2259c40488bf12ba14144e587cb0fa21f4c3ea89bf0f121d6c3c0899d00ba00ea01fc4d90b8a08343c487d11396259a01dc22d0c0a00d40328005001a00ec01f8201076a22041ee8dc6807f195420e8569027a16042ef840f0826000c11f87510a3a10ec0cb854a807700d40068569035a06f42ef8199027a220410083b4807300d40ac831107c20c9c3f9403780ca06ec0748124806b089c0024029829e087a00ac1e318c62ba40c38452801315a41048b91088a0602002c005001200540ce80291096135c06a8972805306740e4804c802b0024002819d006a0054188834b04ca05a401481a30502226a01ac009000a06742ec8035037a07240ce828116be001a01ac009000a06741f383e305a222040d081a30bbe12743d587cd03de00d2018c36106c6096c06d812b066500a60b4828e80130024002819d003f137400340098012007c04b884a803f007c0048005033a0034014882b105e00c4424804501be0dcc418866d006e0a5c0b481ac806f06741f384850342068c0af8629019a26ea018c1e90b9a0674170804501be0d0c0ef83731062080423d866d0cc2046c38289f5134a1f4c11e85df00e201b421381a305b6081a014c005033a072401d8005003e00240068037005200c41a28103028201ba018c8c904ca05040fd81a10c520a6a014c5cd033a0b8423d87ab0c2a177c0d6401f801200140ce8029003e20ba014c031000900260028039111e212c004898f035207ea004c005033a00e44478351001a002461b8029109600dc0e48967143e134401f8973013e2c6c14080c4807f) (ReplayFast.packedGroup 6 0x7ac01c80f31a4a08cc08a4029804a220c009800f073200a441f81c90a3d00a601289670026001c2c4829512ca00a40018883001a003c1a988bf0316235c07b803b0f9500a6001802512ce199c009800f11060c0c329800d000e0e642c4896511160dfc46b842d052e0f7a012c013001e0094108806e804b00cc28480030cce003401a8013001e0e6401485c1006e19e401287cb16be1b7c01fc5410396073a01ac013001e0e6401480330a1200fc26e882b006a003c18180030cce0e64329800d0b82134433c88410f9627dc02083df052e072c2168831076e1dd441740418cce2e4c2cb8046807f00a402f403b8dbe25e201ac4250c0900ce5ee80298026000c006800f039214841cc806f005200d4333850909a2170401b867906a21f443c4803b006605ec460403b800600346598231197100d6014803506a2167a01ac013001e03741cc80030ca61484037802909b624e433287bb0796000c0078abb11960cec265803501fd00a600981c909a200a44428033801e0e640e481850a1a0f7a014c00f0732147a00bc00f0732072428f888e802702e4001801900ce00cc00980670172000c00c800f10ee005c0148604802f019c05c800d00060064007860d11fa0734333850909b6170426888eb0cf202fc47980cb0f96005c28e89f70bd22ea420c403380ce000c00c80b9006621dc00781f711fa136c4758275006e1812019c0b900060064019803711f900e6001800d0dae1ac412e8ba705da1ae201bc00310360032019c00d045a019c088800300321fec47380b90ca6003c03788fd1502199c28487bb0f7a1db450e87cd02c6303c46785f509b6134447588f3157622cc0058009937e1c840044031801a000c54087bd143a1f1438587bb0d5a27dc39085c10ca62ebc2db8575087e02ac327804b07821ae44878054805b003c048402b801a000c2f386bf045e32d2013c2ed005500961ad8351105d007e00680030ca619943e1875b0f7627dc4df85c10cce003c2b485e7090602145d4401b8c0a003c26c8883029e35ba008c1c51165003e008800f0c1a000c329800d00760094035883f16be136c0168003001e1834006803b003e03f40ef802500220f2441c87e5082a006c41787e70686088c11283df0f6a20f40768057018e0cac019842e804b000c007860d001a017401d801103d2199c0888025070e00b43738c190fa2108c3c48bae804b000c007860d001a00ec00f81c900220b840f4822d0ca6077c07480270656047c09285c7004a07fc0ed8927021e00040b6809b08e60222016c00d001e000c00883c905c207a402e86670b8a0e1c23d82831a0a30646138c2f0e0a117405780710ada17ac24c87670d8e1c040c64027839203a455d812503ae012422a401f8006003c306805d0076004411680450ff602e405a801b09ba134445981c509c9004600881210006003c306805d0076004403184e309b6135441f895d0392009c1c380630022138c26d84d512ba000c007860d001a017401d883f0392009c02988090cce1b9c016801f01b2061417b402d8fa21e243e589bf00ba003c001800d0ad228f42108a02804f20fc01b8039023e04046994023863e0fe200fc00d00060174333800f0dce1f4c3ad805b0b8a1f443c48dcd0f9627dc39487210022194c52483b706361474347817f099204bc24680f118ba0b9c01840118022018c0118003001e183400685c500ba00ec333801f107e00b44bc88bf004e1cca016c01f0006003c306805d00760144013c373070e0df407e802711ad007e001800f0c1a00ec02f805d003e0dcc1c3837d01fa1374418802787be0c3c17e8086803f000c02e8667001e194c00686e70f9613745af89f7003e165c4bc8415008e20bc1db8831071a051c02785970082016200fc00300ba199c006800f09ba1f9441a86e70f96009c36f882e8023018c02e800f0c1a000c01d802d10fa220c00f838706fa004443a401f81f21fb443c80630392000c02e8667001e003437387cb09a2221455d8873004e132c20a803f00b2177c2c882010592061400f84c510ea14a40a2836e80b30034001805d001e2ae4660403f80c62aec439805d001a003c2e28003002221d4262851d149100b60318003001e183402e803b039200b4496803f06e60e1c1be821b0f1e234c0f981170ef900fe01781c9005a22e4480880100060174333800f001a1b9c01387cb09a21ca4497803f03e608640f0825908c2234c13981851102020201fc92f04d200fc237877c805b01740168065070e034c13480590b2e26840f981dc80b30034001805d0cce003c37387d10f1218341908b9f18960162031c0b500c6019e00180c909c9018e031822700060174333800f0ca6003405c801911ce1fec475802d070e134437388f3073a1f2c01389f707b5018e02e804510ed01760db805c80b7003c001805b0019017600780030ca6003402e806300ce212c035c35b09ba0232033c06300ba208400d809680c7259c49c888f000a01740078bdd0c1a0724016806504d22d440698b530452022c1e5405d801e000c306803b83aa00ea02dc5eb05a9006e00782e1001a07a42e2807506a204cc26e824d0f8a1ef43d6870b143a12d4121857902aa02cc00d86ca80b3080416883b480ab197c35c8af280a3000c333800f001a1b9c3e887890b8a179c2b48c25173e))) (q (q (ReplayFast.packedGroup 5 0x8b4009800f0416008c26d84d111d623cc008800b0ad215dc0044023803a00040018019001a00142dd85c10cce194c00b86650f7a1f341e387bb13ee1ca439088e7119e134400883b300d2000c35286a309da003c001892b0d4a28b4389401d8006000416b4005800a000601280170002003c0098bef06a2075c00e858900de00341ad80230b82000c333809d03c6009c3c287cb046e15e2013c0170002003c0098bef06a2075c00e858900de0d6c01184db01d226fc01387ff00c209c2013c003001a32d411a8ccc804b005c000800f00262fbc1a881d701fa15045af4023909603a46cc8190803f004c1534001801e004c07e8001002b09bc03740018002000c333800d002e2a043de87cd078e1f0c3ad8a1d13e6004c07e8653003217044458b4b1b9a2f1c27c84fd002a007c0f2402197de03a40b9807d0ffd007e0018013001a000454087bd0b8228745a5800f013a078c25b8bae802b003c021800f00060034387847d0ad6178c2d585e504c1000600980fd002e003c5ee801517de048c07480010276064200ac01301fa000c54087c50e161eec390800f11c603a404e80151196299c078811e802f004c0018019001e005c43b80a105ad005e009800f002e1814290803d1a25005e00980fd001e082c00b80a101d2086c6cd811f0202369a00bc017001e004c07e801f09ba20ac2c280e501da2ad43da401f801e082c0eb851f04f5005e00b800d0b82003c00980fd0416000c5a584f9003e03a410d816d02b6366a00fc0030032005c01084dd10561f9400f89788043000c00c8017001a004c2e08b4b0006199c329800d1116003c2e08a810f7613f428387bd143a00841c4835d0046075a010c00d1b9a003c001872f0e621bec23e856b0b6e300c2f186d90042074a011c003001e136c26e882b0fca20c441c830303ee007c61a85971625005e00b8bdc802700a401280130006194c0078007073216244b38965052a008c1ad8351107e22fc0e480c111ae03dc3e587d1137e1e240bd8003001a179c65c823116f5008e00180250026001c4b386670b120a544b2800f0732003401489091012194c332888b16961eec3de87c306fe142c27f8721137e27dc50e875b11ae00ac5e380330392037430c88bf0d5a008c01881e30656038c01687c08047000c0138023077e0f7c6308bf28047000c0068af304ba31ec0c183390c9e008a019c0250026001c4b3858912ca000c3338653001a222c14a80290cca1ef450e8bc70f861d6c3dd89bf00562d2c0a884ff0a16054c00783991212202441f81d1006600fc45f40338006194c00686650f8a1b0c27187c30eb61eec4fb87210062) (ReplayFast.packedGroup 3 0x3c001896715021eec3de87c3137e27dc50e875b0a42005404e829503c62d2c01585b709f22cb40108525117e139c351400b8026000405c80fd0006003c005800992ce007c14a8b4b09f208743ec8008801700140098001017203f40018967026213e40038b4b0b120a52004c0b917de05cc0b6808302761f02002c001110602e40078303002603f45f783de8003004c0018019001e005c000801d000a358c04e81f503fa36643d7400580060014009801d001a194c33287bd143a00245a5800b096e15e2005c00f03c60272004c001000a00342e0806f0006194c00b86650f7a28743dd8667003a044400c87fb11ce)) (q (ReplayFast.packedGroup 2 0x6c1a8887f05b2235a005c9530001002600280b9001213840004009800a20fc00080030376003c5f78005000e075418583de800b1364000c00f0026000405c800500120d6c1a8883f117e037404e81f51b321f02004c013000202e407e800f0006002c00488d68017002c00680050026000405c80fd1212) (q (ReplayFast.packedGroup 1 0x22fc00280b9005e044400789670002235c277842d13b100060048001000a013457640038016001405c800f000e000c00086530012259c0ea860d0616) (ReplayFast.packedGroup 0 0x2800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292555 : (runProg 6 (evenMask 217) (s2292555,get4 s2292555 0) p2292555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  intro h44 h52 h60 h64 h90 h92 h95 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292555 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3915,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,Z1730,Z2841⟩,⟨⟨Z289,Z3989,Z289,Z289⟩,Z1089,(R u37 (R u7 Z1974 7) 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z523,Z4079,Z523,Z523⟩,Z1217,Z2341,Z3501⟩,⟨⟨(R u7 Z722 7),(R Z4153 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1514,(R Z2618 u52 52),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3935 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,(R u44 Z1820 44),Z2887⟩,⟨⟨(R u71 Z330 71),(R Z4008 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1120,Z2052,Z3299⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4099 u126 126),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R u57 Z1253 57),Z2392,Z3572⟩,⟨Z774,Z1554,Z2700,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3952,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z995 u52 52),(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z365 71),Z4042,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),Z2188,Z3335⟩,⟨⟨Z637,Z4116,Z637,Z637⟩,(R (R (R Z1388 u89 89) u92 92) u95 95),(R u44 Z2440 44),Z3617⟩,⟨Z799,Z1579,Z2764,Z3861⟩⟩,⟨⟨⟨Z185,(R Z3971 u106 106),Z185,Z185⟩,(R Z1044 u5 5),(R u37 Z1913 37),(R u57 Z3013 57)⟩,⟨⟨Z467,Z4061,Z467,Z467⟩,Z1195,(R u60 (R u44 Z2242 44) 60),Z3425⟩,⟨⟨Z680,(R (R Z4134 u106 106) u114 114),Z680,Z680⟩,Z1469,(R Z2484 u108 108),Z3677⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z1654 u92 92) u95 95),Z2807,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3921 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,(R (R Z1759 u106 106) u114 114),Z2856⟩,⟨⟨(R Z296 u69 69),(R Z3993 u114 114),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1099,(R u101 (R u71 Z2000 71) 101),(R Z3232 u64 64)⟩,⟨⟨Z535,(R Z4085 u106 106),Z535,Z535⟩,Z1222,Z2348,Z3512⟩,⟨⟨(R u71 Z736 71),Z4158,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1521 u26 26),(R (R Z2641 u113 113) u123 123),Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3939,(R u65 Z66 65),(R u65 Z66 65)⟩,Z966,Z1850,Z2895⟩,⟨⟨Z334,Z4012,Z334,Z334⟩,Z1126,Z2056,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z600,Z4103,Z600,Z600⟩,(R u122 (R u90 Z1333 90) 122),Z2409,Z3589⟩,⟨Z780,Z1558,(R u37 Z2716 37),Z3826⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,Z1002,(R u101 Z1895 101),(R u57 Z2924 57)⟩,⟨⟨Z386,Z4046,Z386,Z386⟩,(R u71 Z1167 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3357⟩,⟨⟨(R Z651 u69 69),(R Z4120 u114 114),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2450,Z3635⟩,⟨Z803,Z1611,Z2768,Z3868⟩⟩,⟨⟨⟨Z190,Z3975,Z190,Z190⟩,Z1050,(R u101 Z1935 101),(R u57 Z3110 57)⟩,⟨⟨(R u90 Z478 90),Z4066,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1199,(R u37 Z2281 37),Z3441⟩,⟨⟨Z696,(R Z4139 u106 106),Z696,Z696⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),(R u57 Z2490 57),Z3692⟩,⟨Z877,(R Z1658 u92 92),Z2813,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3925,(R u65 Z32 65),(R u65 Z32 65)⟩,Z940,Z1773,Z2863⟩,⟨⟨(R u7 Z306 7),Z3998,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1105,Z2027,(R Z3236 u64 64)⟩,⟨⟨Z546,Z4089,Z546,Z546⟩,Z1226,Z2359,Z3524⟩,⟨⟨(R u71 Z749 71),Z4164,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1529,(R (R Z2646 u113 113) u123 123),Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3944,(R u65 Z70 65),(R u65 Z70 65)⟩,Z972,Z1867,Z2900⟩,⟨⟨(R u7 Z339 7),Z4034,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1132 7),(R u57 Z2074 57),Z3319⟩,⟨⟨Z611,Z4107,Z611,Z611⟩,Z1346,Z2418,Z3602⟩,⟨Z788,Z1563,(R u101 Z2742 101),Z3830⟩⟩,⟨⟨⟨Z163,Z3961,Z163,Z163⟩,(R Z1018 u92 92),(R u101 Z1901 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z410,Z4052,Z410,Z410⟩,Z1182,(R u60 (R u44 Z2226 44) 60),Z3382⟩,⟨⟨Z668,Z4124,Z668,Z668⟩,(R u60 Z1403 60),Z2465,Z3651⟩,⟨(R u1 Z814 1),(R Z1629 u64 64),Z2773,Z3876⟩⟩,⟨⟨⟨Z264,Z3980,Z264,Z264⟩,Z1058,(R u101 Z1939 101),(R u57 Z3117 57)⟩,⟨⟨Z493,(R Z4070 u106 106),Z493,Z493⟩,Z1203,(R u101 Z2304 101),Z3449⟩,⟨⟨Z703,Z4143,Z703,Z703⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2560,Z3742⟩,⟨Z891,(R u37 (R u1 Z1678 1) 37),Z2824,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3929,(R u1 Z38 1),(R u1 Z38 1)⟩,Z947,Z1814,(R Z2883 u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4003,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1109,Z2033,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨⟨Z577,Z4093,Z577,Z577⟩,Z1233,(R (R Z2380 u106 106) u126 126),Z3531⟩,⟨Z764,(R u90 Z1537 90),Z2692,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3948,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z991,(R u37 Z1873 37),Z2908⟩,⟨⟨(R u7 Z343 7),Z4038,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1143 7),(R u44 Z2132 44),Z3325⟩,⟨⟨Z629,(R Z4112 u126 126),Z629,Z629⟩,Z1364,Z2430,Z3613⟩,⟨Z795,Z1568,Z2755,Z3854⟩⟩,⟨⟨⟨Z181,Z3966,Z181,Z181⟩,Z1023,(R u37 Z1907 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4057,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1189,(R u60 (R u44 Z2235 44) 60),Z3388⟩,⟨⟨Z676,Z4130,Z676,Z676⟩,(R u60 Z1413 60),Z2476,Z3666⟩,⟨Z833,Z1646,Z2795,Z3880⟩⟩,⟨⟨⟨Z284,Z3985,Z284,Z284⟩,(R Z1075 u69 69),Z1958,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z509,Z4074,Z509,Z509⟩,Z1210,Z2329,Z3479⟩,⟨⟨(R u7 Z710 7),Z4148,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1504,(R (R Z2567 u52 52) u58 58),Z3753⟩,⟨Z902,Z1724,Z2833,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3916,(R u65 Z19 65),(R u65 Z19 65)⟩,Z919,Z1732,Z2843⟩,⟨⟨Z290,(R Z3990 u106 106),Z290,Z290⟩,Z1094,(R u101 (R u71 Z1988 71) 101),Z3211⟩,⟨⟨Z525,Z4080,Z525,Z525⟩,Z1219,Z2343,Z3506⟩,⟨⟨(R u7 Z723 7),(R Z4154 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1515,(R Z2619 u52 52),Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3936 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,Z958,(R u44 Z1829 44),Z2888⟩,⟨⟨(R u71 Z331 71),Z4009,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1123,Z2053,Z3300⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4100 u126 126),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R u57 Z1254 57),Z2394,Z3575⟩,⟨Z775,Z1555,(R u37 Z2703 37),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3953,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z996 u52 52),(R u101 Z1889 101),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z366 71),Z4043,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1158 71),Z2214,Z3339⟩,⟨⟨Z644,Z4117,Z644,Z644⟩,(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),(R u44 Z2442 44),Z3619⟩,⟨Z800,Z1606,Z2765,Z3862⟩⟩,⟨⟨⟨Z186,Z3972,Z186,Z186⟩,(R Z1046 u5 5),Z1931,(R u57 Z3014 57)⟩,⟨⟨(R u90 Z469 90),(R Z4063 u126 126),(R u90 Z469 90),(R u90 Z469 90)⟩,Z1196,(R u60 (R u44 Z2243 44) 60),Z3427⟩,⟨⟨Z682,(R Z4135 u106 106),Z682,Z682⟩,Z1470,Z2485,Z3689⟩,⟨Z864,(R (R Z1655 u92 92) u95 95),Z2808,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3922 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z932,(R (R Z1762 u106 106) u114 114),Z2858⟩,⟨⟨(R Z298 u69 69),Z3994,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1102,Z2011,(R Z3233 u64 64)⟩,⟨⟨Z538,(R Z4086 u106 106),Z538,Z538⟩,Z1223,Z2349,Z3515⟩,⟨⟨(R u71 Z740 71),(R Z4160 u126 126),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1525 u26 26),(R (R Z2642 u113 113) u123 123),Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3940,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,Z1851,Z2896⟩,⟨⟨(R u7 Z335 7),Z4013,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1127,Z2057,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z602,Z4104,Z602,Z602⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2411,Z3593⟩,⟨Z783,Z1559,Z2722,Z3827⟩⟩,⟨⟨⟨Z153,(R Z3958 u126 126),Z153,Z153⟩,Z1008,(R u101 Z1896 101),(R u57 Z2925 57)⟩,⟨⟨Z387,(R Z4048 u126 126),Z387,Z387⟩,(R u71 Z1171 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3359⟩,⟨⟨Z652,(R Z4121 u114 114),Z652,Z652⟩,Z1399,(R Z2459 u64 64),Z3639⟩,⟨Z804,Z1612,Z2770,Z3873⟩⟩,⟨⟨⟨Z247,Z3976,Z247,Z247⟩,Z1051,(R u101 Z1936 101),(R u57 Z3111 57)⟩,⟨⟨(R u90 Z480 90),Z4067,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1200,(R u37 Z2285 37),Z3443⟩,⟨⟨Z699,Z4140,Z699,Z699⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),(R u57 Z2493 57),Z3696⟩,⟨Z880,(R u37 (R u1 Z1666 1) 37),Z2815,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3926,(R u65 Z33 65),(R u65 Z33 65)⟩,Z943,Z1787,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z314 7),Z4000,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1106,Z2028,Z3245⟩,⟨⟨(R u44 Z564 44),Z4090,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1227,Z2370,Z3525⟩,⟨⟨Z758,(R Z4167 u126 126),Z758,Z758⟩,(R u90 Z1531 90),Z2679,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3945,(R u65 Z71 65),(R u65 Z71 65)⟩,Z973,(R Z1868 u108 108),Z2902⟩,⟨⟨(R u7 Z340 7),Z4035,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1135 7),(R u44 Z2119 44),Z3321⟩,⟨⟨(R Z621 u5 5),(R Z4108 u114 114),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1355,Z2420,Z3603⟩,⟨Z790,Z1564,(R (R Z2748 u113 113) u125 125),Z3833⟩⟩,⟨⟨⟨Z178,Z3963,Z178,Z178⟩,(R Z1020 u92 92),(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u65 Z415 65),Z4053,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1184,(R u60 (R u44 Z2229 44) 60),Z3384⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,(R u60 Z1404 60),Z2469,Z3661⟩,⟨(R u1 Z817 1),(R Z1630 u64 64),Z2776,Z3877⟩⟩,⟨⟨⟨Z267,Z3982,Z267,Z267⟩,Z1060,(R u101 Z1940 101),(R u57 Z3118 57)⟩,⟨⟨Z496,Z4071,Z496,Z496⟩,Z1205,(R u101 Z2311 101),Z3458⟩,⟨⟨Z704,(R Z4145 u126 126),Z704,Z704⟩,Z1500,(R (R Z2562 u52 52) u58 58),Z3745⟩,⟨(R u90 Z892 90),(R u101 (R u65 Z1692 65) 101),Z2829,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,Z948,Z1817,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z320 71),Z4004,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1110,Z2048,(R (R Z3262 u95 95) u123 123)⟩,⟨⟨(R Z593 u92 92),Z4094,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1248 57),(R (R Z2381 u106 106) u126 126),Z3534⟩,⟨Z768,(R u90 Z1538 90),(R (R Z2694 u114 114) u124 124),Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3949,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z992 u52 52),(R u37 Z1879 37),Z2909⟩,⟨⟨(R u7 Z344 7),Z4039,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1145 7),(R Z2142 u58 58),Z3327⟩,⟨⟨Z631,Z4113,Z631,Z631⟩,Z1365,Z2432,Z3614⟩,⟨Z796,Z1569,Z2758,Z3858⟩⟩,⟨⟨⟨Z182,Z3967,Z182,Z182⟩,Z1025,(R u37 Z1908 37),(R u57 Z3010 57)⟩,⟨⟨Z440,Z4058,Z440,Z440⟩,Z1191,(R u60 (R u44 Z2237 44) 60),Z3390⟩,⟨⟨Z677,Z4131,Z677,Z677⟩,(R u60 Z1414 60),Z2477,Z3668⟩,⟨(R u65 Z840 65),Z1647,(R (R Z2800 u114 114) u126 126),Z3881⟩⟩,⟨⟨⟨Z285,Z3986,Z285,Z285⟩,Z1076,(R u37 (R u7 Z1962 7) 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z515,Z4075,Z515,Z515⟩,Z1212,Z2332,Z3491⟩,⟨⟨(R u7 Z713 7),Z4149,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1508,Z2594,Z3754⟩,⟨(R u90 Z904 90),Z1726,Z2834,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3918,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,Z1734,Z2850⟩,⟨⟨Z293,Z3991,Z293,Z293⟩,Z1097,(R u101 (R u71 Z1997 71) 101),Z3225⟩,⟨⟨Z526,Z4082,Z526,Z526⟩,Z1220,Z2345,Z3509⟩,⟨⟨(R u7 Z725 7),(R (R Z4156 u114 114) u126 126),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1516,Z2627,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3937,(R u65 Z64 65),(R u65 Z64 65)⟩,Z961,Z1831,Z2889⟩,⟨⟨(R u71 Z332 71),Z4010,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1124,Z2054,Z3310⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4101,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R u90 Z1331 90),Z2401,Z3577⟩,⟨Z777,Z1556,(R u37 Z2710 37),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3954 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R u101 Z1891 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z368 71),(R Z4044 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1161 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3352⟩,⟨⟨(R Z647 u69 69),Z4118,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),(R u44 Z2446 44),Z3620⟩,⟨Z801,Z1607,Z2766,Z3864⟩⟩,⟨⟨⟨Z187,Z3973,Z187,Z187⟩,(R Z1047 u5 5),(R u101 Z1933 101),(R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64)⟩,⟨⟨(R u90 Z472 90),Z4064,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1197,Z2276,Z3430⟩,⟨⟨Z683,(R Z4136 u106 106),Z683,Z683⟩,Z1471,(R Z2486 u108 108),Z3690⟩,⟨Z868,(R Z1656 u95 95),Z2810,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,(R (R Z1763 u106 106) u114 114),Z2859⟩,⟨⟨(R u7 Z304 7),Z3995,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1103,Z2023,(R Z3234 u64 64)⟩,⟨⟨Z541,Z4087,Z541,Z541⟩,Z1224,Z2351,Z3519⟩,⟨⟨(R u71 Z742 71),Z4161,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u90 Z1527 90),(R Z2643 u113 113),Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,(R Z1865 u108 108),Z2897⟩,⟨⟨(R u7 Z336 7),(R Z4015 u126 126),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1128,(R u57 Z2067 57),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z605,(R Z4105 u106 106),Z605,Z605⟩,Z1341,Z2414,Z3596⟩,⟨Z785,Z1560,(R u101 Z2729 101),Z3828⟩⟩,⟨⟨⟨Z155,Z3959,Z155,Z155⟩,Z1012,(R u101 Z1898 101),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z398 1),Z4049,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1174 71),(R (R Z2222 u105 105) u123 123),Z3372⟩,⟨⟨Z656,Z4122,Z656,Z656⟩,(R u60 Z1401 60),Z2463,Z3644⟩,⟨Z808,Z1617,Z2771,Z3874⟩⟩,⟨⟨⟨Z261,(R Z3978 u126 126),Z261,Z261⟩,Z1054,(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨⟨(R u90 Z483 90),Z4068,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1201,(R u37 Z2291 37),Z3445⟩,⟨⟨Z701,(R Z4141 u114 114),Z701,Z701⟩,(R (R Z1497 u95 95) u125 125),(R u57 Z2497 57),Z3708⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),Z2817,Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3927 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z944,Z1799,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4001,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1107,Z2030,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z567,(R Z4091 u114 114),Z567,Z567⟩,Z1228,(R (R Z2376 u106 106) u126 126),Z3528⟩,⟨Z761,(R u90 Z1532 90),Z2680,Z3801⟩⟩,⟨⟨⟨Z87,Z3946,Z87,Z87⟩,Z975,(R Z1869 u108 108),Z2906⟩,⟨⟨(R u7 Z341 7),Z4036,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1139 7),Z2122,Z3322⟩,⟨⟨(R Z625 u5 5),Z4109,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1362,Z2424,Z3604⟩,⟨Z791,Z1565,Z2753,Z3835⟩⟩,⟨⟨⟨Z179,Z3964,Z179,Z179⟩,(R Z1021 u92 92),Z1905,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u65 Z418 65),Z4055,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1186,(R u60 (R u44 Z2231 44) 60),Z3385⟩,⟨⟨Z673,(R Z4128 u126 126),Z673,Z673⟩,Z1411,Z2470,Z3663⟩,⟨(R u1 Z823 1),(R Z1631 u64 64),Z2777,Z3878⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3983,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1067,(R u101 Z1941 101),Z3168⟩,⟨⟨Z499,Z4072,Z499,Z499⟩,Z1206,(R u101 Z2317 101),Z3469⟩,⟨⟨Z705,Z4146,Z705,Z705⟩,Z1502,(R (R Z2563 u52 52) u58 58),Z3746⟩,⟨(R u90 Z895 90),(R u101 (R u65 Z1698 65) 101),Z2830,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3931,(R u1 Z40 1),(R u1 Z40 1)⟩,Z950,Z1818,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4005,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1112,Z2049,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨(R Z594 u108 108),Z4095,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u57 Z1250 57),Z2382,Z3545⟩,⟨Z770,Z1540,(R (R Z2697 u114 114) u124 124),Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3950,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z993 u52 52),(R u37 Z1880 37),Z2910⟩,⟨⟨(R u71 Z363 71),Z4040,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1146 7),Z2170,Z3328⟩,⟨⟨Z632,(R Z4114 u106 106),Z632,Z632⟩,Z1366,Z2435,Z3615⟩,⟨Z797,Z1571,Z2760,Z3859⟩⟩,⟨⟨⟨Z183,Z3968,Z183,Z183⟩,Z1028,(R u37 Z1909 37),(R u57 Z3011 57)⟩,⟨⟨Z447,(R Z4059 u114 114),Z447,Z447⟩,Z1193,(R u60 (R u44 Z2239 44) 60),Z3405⟩,⟨⟨Z678,(R Z4132 u106 106),Z678,Z678⟩,Z1447,(R Z2482 u108 108),Z3670⟩,⟨(R u65 Z843 65),Z1652,(R (R Z2804 u114 114) u126 126),Z3882⟩⟩,⟨⟨⟨Z287,Z3987,Z287,Z287⟩,Z1080,(R u37 (R u7 Z1971 7) 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z520,(R Z4077 u126 126),Z520,Z520⟩,Z1213,Z2335,Z3495⟩,⟨⟨(R u7 Z714 7),(R Z4151 u126 126),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1509,(R Z2615 u52 52),Z3756⟩,⟨(R u90 Z907 90),Z1728,Z2837,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3920,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,Z1735,Z2855⟩,⟨⟨(R Z295 u69 69),Z3992,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1098,(R u101 (R u71 Z1999 71) 101),Z3231⟩,⟨⟨Z529,Z4084,Z529,Z529⟩,Z1221,Z2346,Z3510⟩,⟨⟨(R u71 Z733 71),(R Z4157 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1520,Z2630,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3938,(R u65 Z65 65),(R u65 Z65 65)⟩,Z964,(R u44 Z1836 44),Z2890⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4011 u114 114),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1125,Z2055,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z599,Z4102,Z599,Z599⟩,(R u122 (R u90 Z1332 90) 122),Z2404,Z3579⟩,⟨Z778,Z1557,(R u37 Z2712 37),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3955,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,(R u101 Z1892 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z370 71),Z4045,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1165 71),(R (R Z2218 u105 105) u108 108),Z3353⟩,⟨⟨(R Z649 u69 69),Z4119,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u44 Z2448 44),Z3633⟩,⟨Z802,Z1608,Z2767,Z3866⟩⟩,⟨⟨⟨Z189,(R Z3974 u114 114),Z189,Z189⟩,(R Z1049 u5 5),(R u101 Z1934 101),(R u57 Z3106 57)⟩,⟨⟨Z477,Z4065,Z477,Z477⟩,Z1198,(R u37 Z2278 37),Z3439⟩,⟨⟨Z685,(R (R Z4138 u106 106) u126 126),Z685,Z685⟩,Z1473,(R Z2487 u108 108),Z3691⟩,⟨Z871,(R (R Z1657 u92 92) u95 95),Z2811,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3924,(R u65 Z31 65),(R u65 Z31 65)⟩,Z938,Z1765,Z2862⟩,⟨⟨(R u7 Z305 7),(R Z3997 u126 126),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1104,Z2025,(R Z3235 u64 64)⟩,⟨⟨Z545,Z4088,Z545,Z545⟩,Z1225,Z2354,Z3522⟩,⟨⟨(R u71 Z746 71),(R Z4163 u126 126),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1528,(R (R Z2644 u113 113) u123 123),Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,(R u65 Z69 65),(R u65 Z69 65)⟩,Z971,(R Z1866 u108 108),Z2898⟩,⟨⟨(R u7 Z338 7),Z4016,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1129,(R u57 Z2070 57),Z3318⟩,⟨⟨Z609,Z4106,Z609,Z609⟩,Z1343,Z2415,Z3601⟩,⟨Z787,Z1562,(R u101 Z2736 101),Z3829⟩⟩,⟨⟨⟨Z158,Z3960,Z158,Z158⟩,(R Z1017 u92 92),(R u101 Z1899 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z402 1),Z4050,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1177 u95 95),(R u44 Z2224 44),Z3380⟩,⟨⟨Z664,Z4123,Z664,Z664⟩,Z1402,Z2464,Z3645⟩,⟨Z811,(R Z1628 u64 64),Z2772,Z3875⟩⟩,⟨⟨⟨Z262,Z3979,Z262,Z262⟩,Z1056,(R u101 Z1938 101),(R u57 Z3116 57)⟩,⟨⟨(R Z488 u106 106),Z4069,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1202,(R u37 Z2294 37),Z3446⟩,⟨⟨Z702,Z4142,Z702,Z702⟩,(R (R Z1498 u89 89) u125 125),(R u57 Z2499 57),Z3710⟩,⟨(R Z885 u26 26),(R u37 (R u1 Z1677 1) 37),Z2821,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3928 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,Z945,Z1813,(R Z2882 u52 52)⟩,⟨⟨(R u7 Z316 7),Z4002,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1108,Z2031,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨⟨Z574,(R Z4092 u114 114),Z574,Z574⟩,Z1231,(R (R Z2378 u106 106) u126 126),Z3530⟩,⟨Z762,Z1534,Z2683,Z3803⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,Z981,(R Z1870 u108 108),Z2907⟩,⟨⟨(R u7 Z342 7),Z4037,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1141 7),(R u44 Z2128 44),Z3324⟩,⟨⟨Z628,Z4110,Z628,Z628⟩,Z1363,Z2427,Z3610⟩,⟨Z794,Z1566,Z2754,Z3837⟩⟩,⟨⟨⟨Z180,Z3965,Z180,Z180⟩,(R Z1022 u92 92),(R u37 Z1906 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u65 Z424 65),(R Z4056 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1187,(R u60 (R u44 Z2233 44) 60),Z3386⟩,⟨⟨Z675,(R Z4129 u126 126),Z675,Z675⟩,(R u60 Z1412 60),Z2471,Z3665⟩,⟨(R u1 Z828 1),(R Z1632 u64 64),Z2783,Z3879⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3984,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1072 u69 69),Z1957,Z3178⟩,⟨⟨Z503,(R Z4073 u114 114),Z503,Z503⟩,Z1209,(R (R Z2325 u105 105) u125 125),Z3472⟩,⟨⟨(R u7 Z707 7),(R Z4147 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1503,(R (R Z2565 u52 52) u58 58),Z3752⟩,⟨(R u90 Z901 90),Z1712,Z2832,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3932,(R u1 Z42 1),(R u1 Z42 1)⟩,Z952,Z1819,Z2886⟩,⟨⟨(R u71 Z322 71),Z4007,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1114,Z2051,Z3298⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4096,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R u57 Z1251 57),Z2388,Z3550⟩,⟨Z772,(R u90 Z1543 90),(R (R Z2699 u114 114) u124 124),Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3951 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z994 u52 52),(R u37 Z1885 37),Z2911⟩,⟨⟨(R u71 Z364 71),(R Z4041 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1148 7),(R u44 Z2179 44),Z3331⟩,⟨⟨Z635,(R Z4115 u106 106),Z635,Z635⟩,Z1367,(R u44 Z2436 44),Z3616⟩,⟨Z798,Z1572,Z2762,Z3860⟩⟩,⟨⟨⟨Z184,Z3970,Z184,Z184⟩,Z1032,(R u37 Z1910 37),(R u57 Z3012 57)⟩,⟨⟨Z458,Z4060,Z458,Z458⟩,Z1194,(R u60 (R u44 Z2240 44) 60),Z3424⟩,⟨⟨Z679,(R Z4133 u106 106),Z679,Z679⟩,Z1449,(R Z2483 u108 108),Z3675⟩,⟨(R u65 Z849 65),(R (R Z1653 u92 92) u95 95),Z2806,Z3883⟩⟩,⟨⟨⟨Z288,Z3988,Z288,Z288⟩,Z1087,(R u37 (R u7 Z1973 7) 37),(R Z3183 u58 58)⟩,⟨⟨Z522,Z4078,Z522,Z522⟩,Z1215,Z2339,Z3500⟩,⟨⟨(R u7 Z720 7),Z4152,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1510,(R Z2616 u52 52),Z3757⟩,⟨(R Z913 u114 114),Z1729,Z2839,Z3912⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292555 ok2292555)
