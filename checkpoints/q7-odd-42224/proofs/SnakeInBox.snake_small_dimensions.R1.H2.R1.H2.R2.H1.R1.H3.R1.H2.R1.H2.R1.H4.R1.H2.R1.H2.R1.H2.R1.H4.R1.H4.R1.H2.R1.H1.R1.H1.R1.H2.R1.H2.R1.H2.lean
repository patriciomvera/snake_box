import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1695796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 647239) (lf 140204511576254)) (node (node (lf 5435957257) (lf 15435874376) (lf 5435957257) (lf 5435957257)) (lf 106114751733905) (lf 140202699612319) (lf 3178801)) (node (lf 120407060603027) (lf 68723570860085) (lf 16175145189) (lf 3408241)) (node (lf 29139809902627) (lf 96718788228421268288241696) (lf 9372026984762365821102) (lf 1695768))) (node (node (node (lf 10000343173) (lf 125356540198966) (lf 10000343173) (lf 10000343173)) (lf 6936768500368374268044) (lf 114912791199888) (lf 3285391)) (node (node (lf 14161191059) (lf 17047347326) (lf 14161191059) (lf 14161191059)) (lf 1396149973103861798) (lf 15772442787) (lf 3277119)) (node (lf 8117414157133615890572) (lf 139100906021037) (lf 59930565189677) (lf 3383707)) (node (lf 125905692565637) (lf 1630403) (lf 8892402629997261095088) (lf 10469572636))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 188022797295686) (lf 3195157)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 1062975421309026468) (lf 3490121)) (node (lf 14966841503) (lf 69823350956063) (lf 132507057823949) (lf 12214919222)) (node (lf 96218610196643) (lf 44535120453641) (lf 17114833147) (lf 11274879016))) (node (node (node (lf 95118293082253) (lf 1597526) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446953) (lf 68725987057693) (lf 3277089)) (node (lf 84626873552489231146975240) (lf 138001528610971) (lf 1908841) (lf 3408225)) (node (lf 106113677893777) (lf 105015911309471) (lf 69826572574823) (lf 16107044871)) (node (lf 89464347826477860678565896) (lf 1925339) (lf 139105000063196) (lf 11543314476)))) (node (node (node (node (lf 1597573) (lf 15435874356) (lf 1597573) (lf 1597573)) (lf 1053944579064422562) (lf 1695943) (lf 70927023841345)) (node (node (lf 11879456905) (lf 704591) (lf 11879456905) (lf 11879456905)) (lf 8855234388183685070992) (lf 70925010214945) (lf 3473717)) (node (lf 1286173) (lf 35738221977629) (lf 1925227) (lf 3506545)) (node (lf 24741763391493) (lf 106115691421881) (lf 70926084202545) (lf 15435874328))) (node (node (node (lf 13221666949) (lf 139650191573046) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 1810643) (lf 3449251)) (node (node (lf 14161240211) (lf 16107044950) (lf 14161240211) (lf 14161240211)) (lf 101717107957927) (lf 6778560549) (lf 3440961)) (node (lf 4228112407) (lf 139101174472861) (lf 68727060930637) (lf 3539327)) (node (lf 1026915284114751620) (lf 55530505183301) (lf 2056419) (lf 10469769244))) (node (node (node (lf 22541666230281) (lf 12885606464) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622125) (lf 1794139) (lf 3408153)) (node (node (lf 47830836387863) (lf 139654083887216) (lf 47830836387863) (lf 47830836387863)) (lf 31339638497305) (lf 61029808136231) (lf 3260747)) (node (lf 53328528793625) (lf 69823216705567) (lf 132507057627309) (lf 1105987)) (node (lf 127005338443943) (lf 12101532526851584983048) (lf 17114816747) (lf 11275075624))) (node (node (node (lf 9961593105864873607174) (lf 15302418532) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318524526761) (lf 139103053766813) (lf 3375401)) (node (lf 10330428900450345598984) (lf 9224227824150620029098) (lf 62129454243913) (lf 3514795)) (node (lf 2886000675) (lf 140200551833775) (lf 69826438324271) (lf 17046757502)) (node (lf 8560118005452542083208) (lf 5167947789) (lf 139104060407996) (lf 125355869110316)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 90673421238057828838834188) (lf 53331750395977) (lf 70926889525345)) (node (node (lf 14027202705) (lf 15301640271) (lf 14027202705) (lf 14027202705)) (lf 12282388627) (lf 106390194929471084095471648) (lf 3408183)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 15906726059) (lf 3187075)) (node (lf 55528088969221) (lf 869299194305118368) (lf 111225344864161882050265136) (lf 92369446043676))) (node (node (node (lf 73735) (lf 13893058618) (lf 73735) (lf 73735)) (lf 91277957943850287122169894) (lf 14832787605) (lf 3178761)) (node (node (lf 29138736029715) (lf 15435874400) (lf 29138736029715) (lf 29138736029715)) (lf 828762948696850582) (lf 130307497681061) (lf 3547567)) (node (lf 10805829783) (lf 1135012671898615964) (lf 59930162339885) (lf 10469212167)) (node (lf 56627600613411) (lf 13758931077) (lf 1859763) (lf 138548935098396))) (node (node (node (lf 79791760605864921497911300) (lf 131954281152576) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446959) (lf 14832853147) (lf 3522841)) (node (lf 84023517546408279781031942) (lf 12416639145) (lf 13208364209916567142438) (lf 3490135)) (node (lf 53328528777233) (lf 106115691405471) (lf 139104127393965) (lf 1105999)) (node (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 16846119099) (lf 138549740404776))) (node (node (node (lf 1302663) (lf 16912449603) (lf 1302663) (lf 1302663)) (lf 132503030849705) (lf 139103053652125) (lf 3506473)) (node (lf 32437539397651) (lf 9224227823600260169882) (lf 62129454227497) (lf 3424615)) (node (lf 12013838499) (lf 9371810785588483047582) (lf 132507192090855) (lf 426008)) (node (lf 32438747504683) (lf 14832738501) (lf 1720445434923434078) (lf 139649520484396)))) (node (node (node (node (lf 1409359877) (lf 12214460470) (lf 1409359877) (lf 1409359877)) (lf 103915460059301) (lf 62127843385361) (lf 14167680482238421401696)) (node (node (lf 1234000593027235859) (lf 16107823216) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 33538661720085) (lf 15772459235) (lf 3522871)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 1941613) (lf 3416479)) (node (lf 125905692565667) (lf 1597507) (lf 132507192107241) (lf 102265050841116))) (node (node (node (lf 1122439) (lf 126456320278586) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 1613973) (lf 3260687)) (node (node (lf 10182836931262867980292) (lf 126459138850916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 35737953558581) (lf 130307497435301) (lf 3375433)) (node (lf 12819095707) (lf 35738356211759) (lf 139104127639781) (lf 11543830572)) (node (lf 30239724199971) (lf 56630687899719) (lf 1024053) (lf 100066832859176))) (node (node (node (lf 24740957921293) (lf 1597512) (lf 24740957921293) (lf 24740957921293)) (lf 35737416605713) (lf 68725987057755) (lf 3391773)) (node (lf 18143619768341) (lf 1414164371881812010) (lf 1071984270166999206) (lf 3244383)) (node (lf 53330676293657) (lf 140200686117047) (lf 1957999) (lf 786439)) (node (lf 89464347826477860678582308) (lf 1794255) (lf 139105067180253) (lf 102266124582956))) (node (node (node (lf 927837191354318982) (lf 1695816) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 69825498701911) (lf 3391789)) (node (lf 87421711769747) (lf 35738222026781) (lf 15638257893) (lf 3285391)) (node (lf 15235113123) (lf 35738356260897) (lf 140203773485287) (lf 548888)) (node (lf 10994736874783114616866) (lf 14832738445) (lf 1720444884026638398) (lf 548916))))) (node (node (node (node (node (lf 1106053) (lf 704564) (lf 1106053) (lf 1106053)) (lf 837765199746654370) (lf 778319) (lf 140203706269886)) (node (node (lf 10805715085) (lf 16107044936) (lf 10805715085) (lf 10805715085)) (lf 132504104607913) (lf 122610177917086) (lf 3375413)) (node (lf 120409073885339) (lf 33539064438813) (lf 15638241449) (lf 3441009)) (node (lf 55528088969251) (lf 96718788228421268288176160) (lf 9372022478413690945710) (lf 704536))) (node (node (node (lf 11074084997) (lf 126456051843126) (lf 11074084997) (lf 11074084997)) (lf 8707655931444491223180) (lf 1794259) (lf 3293443)) (node (node (lf 10403111059) (lf 786518) (lf 10403111059) (lf 10403111059)) (lf 1396149973103861782) (lf 8634112179769926238370) (lf 3350935)) (node (lf 1302559) (lf 139100906021021) (lf 68727060930661) (lf 3408255)) (node (lf 774711505958748292) (lf 1728707) (lf 1085498367919390896) (lf 10469629980))) (node (node (node (lf 22541666164741) (lf 12885491776) (lf 22541666164741) (lf 22541666164741)) (lf 16040452263) (lf 188022797295638) (lf 3227925)) (node (node (lf 30238247673875) (lf 138553901154406) (lf 30238247673875) (lf 30238247673875)) (lf 31339772715033) (lf 1062977070777794724) (lf 3539273)) (node (lf 1318945) (lf 34638576148527) (lf 132507057823917) (lf 12483354682)) (node (lf 100616656707747) (lf 57729796874249) (lf 16980599019) (lf 11274936360))) (node (node (node (lf 112711552868493) (lf 786499) (lf 112711552868493) (lf 112711552868493)) (lf 62125695639569) (lf 12839492372788972978204) (lf 3359011)) (node (lf 10330320810210796666888) (lf 102816351084699) (lf 62129454243941) (lf 3440993)) (node (lf 88521290514576) (lf 140200551866551) (lf 62129856897071) (lf 16107233392)) (node (lf 128104984289447) (lf 1053962173398220994) (lf 139105000063164) (lf 13892943916)))) (node (node (node (node (lf 1204359) (lf 16107044916) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 1827023) (lf 70927023743073)) (node (node (lf 14026940553) (lf 1695830) (lf 14026940553) (lf 14026940553)) (lf 8855301943827497287824) (lf 12987084341976450695248) (lf 3506485)) (node (lf 15944730714125) (lf 68723839311925) (lf 7449976939) (lf 3539313)) (node (lf 55528357437477) (lf 106115691389089) (lf 62129722695729) (lf 16107044888))) (node (node (node (lf 13221798021) (lf 105565599039546) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 1728709) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 16912449622) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015777091751) (lf 13134568226422339960868) (lf 3473729)) (node (lf 6375596055) (lf 139100905906333) (lf 68727060930605) (lf 3342721)) (node (lf 1026915284316102788) (lf 55530236715013) (lf 2056403) (lf 125354795368476))) (node (node (node (lf 40133852274697) (lf 12885688384) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688749) (lf 6376087579) (lf 3424537)) (node (node (lf 47832447000599) (lf 139654889193596) (lf 47832447000599) (lf 47832447000599)) (lf 35737953443865) (lf 1612349146718330950) (lf 3359063)) (node (lf 53330676293663) (lf 96114251522628260181950494) (lf 139104127590605) (lf 1597575)) (node (lf 127005875314855) (lf 12101532530700077023240) (lf 17114816731) (lf 125355600674856))) (node (node (node (lf 1187975) (lf 15436636262) (lf 1187975) (lf 1187975)) (lf 106114751783085) (lf 16980353229) (lf 3408169)) (node (lf 10330428900450345582600) (lf 9224227824150620029082) (lf 62129454243881) (lf 3539297)) (node (lf 1306066984232058915) (lf 140200551833759) (lf 69826438291503) (lf 10469212184)) (node (lf 8560118009301034123400) (lf 14027432133) (lf 2089087) (lf 126455380754476)))) (node (node (node (node (lf 1597603) (lf 105565330604086) (lf 1597603) (lf 1597603)) (lf 90673421238059478307602444) (lf 62128917192781) (lf 70926889525313)) (node (node (lf 7674638256168252833928) (lf 15302516836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824099) (lf 12987084341976450596896) (lf 3424567)) (node (lf 85837127663781805736230924) (lf 33538661785629) (lf 16846282987) (lf 3219847)) (node (lf 55528894341157) (lf 869299194305052832) (lf 111225898279995991998988336) (lf 94568469331996))) (node (node (node (lf 188423) (lf 12482953274) (lf 188423) (lf 188423)) (lf 11879702699) (lf 14161584277) (lf 3162383)) (node (node (lf 15944596496389) (lf 16107044960) (lf 15944596496389) (lf 15944596496389)) (lf 855785096552431766) (lf 125909316706469) (lf 3227973)) (node (lf 12819112095) (lf 1564735) (lf 132507057873125) (lf 10470088732)) (node (lf 30239724216359) (lf 15369543813) (lf 1728691) (lf 139648446742556))) (node (node (node (lf 92918464454789) (lf 138551351017536) (lf 92918464454789) (lf 92918464454789)) (lf 35737416605737) (lf 14967070875) (lf 3195163)) (node (lf 100615985488019) (lf 12953526441) (lf 128108608643239) (lf 3539287)) (node (lf 53330676293661) (lf 140200686117051) (lf 9298240007368016167116) (lf 1695879)) (node (lf 8486285992611741450374) (lf 1679555) (lf 2072701) (lf 139649252048936))) (node (node (node (lf 1433735) (lf 16913031292) (lf 1433735) (lf 1433735)) (lf 132504104607919) (lf 1826911) (lf 3522857)) (node (lf 50031738724379) (lf 1548349) (lf 57731139051561) (lf 3457383)) (node (lf 15235063971) (lf 9371806279240076607646) (lf 140203907735787) (lf 12214255640)) (node (lf 32438613270563) (lf 15906480325) (lf 1720445434923434046) (lf 12214255668)))) (node (node (node (node (lf 2483101701) (lf 13893025846) (lf 2483101701) (lf 2483101701)) (lf 130303739125925) (lf 62128917192721) (lf 3195139)) (node (node (lf 10134659219) (lf 16912449615) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608667668) (lf 15369789603) (lf 3359035)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 62129722712165) (lf 3506557)) (node (lf 95119098552453) (lf 565315) (lf 132507057856689) (lf 105563585773596))) (node (node (node (lf 1237127) (lf 131953878499386) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 14832672917) (lf 3293455)) (node (node (lf 10537312403) (lf 131956697071716) (lf 10537312403) (lf 10537312403)) (lf 31339772813353) (lf 1062977070778040516) (lf 3408201)) (node (lf 14966579355) (lf 35738356211743) (lf 130307900350637) (lf 425991)) (node (lf 56628540137507) (lf 98531217821735768159698950) (lf 827445) (lf 102265856147496))) (node (node (node (lf 42334217707533) (lf 647235) (lf 42334217707533) (lf 42334217707533)) (lf 62126769446957) (lf 53332555816989) (lf 3522845)) (node (lf 18143619768329) (lf 1414164371881811994) (lf 1044962122311188646) (lf 3318163)) (node (lf 53330676293649) (lf 140200686117039) (lf 62129856929895) (lf 1106016)) (node (lf 89464347790445215167578120) (lf 1925327) (lf 139105067180221) (lf 105564659515436))) (node (node (node (lf 1187857) (lf 704584) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 53332690001951) (lf 3457325)) (node (lf 102815008792731) (lf 68723839311931) (lf 128108608659625) (lf 3309935)) (node (lf 8338730055520019054755) (lf 70922862583841) (lf 140203773485231) (lf 1597464)) (node (lf 102816082665643) (lf 15906480269) (lf 140204578824415) (lf 1597492))))) (node (node (node (node (node (lf 1204357) (lf 786484) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 909391) (lf 1148555359906676926)) (node (node (lf 14026940557) (lf 16912449608) (lf 14026940557) (lf 14026940557)) (lf 132503030800529) (lf 53332690051153) (lf 3391797)) (node (lf 981871590655615122) (lf 68723570860077) (lf 16175145129) (lf 3457393)) (node (lf 29140078338083) (lf 96718788228421268019740704) (lf 1974385) (lf 786456))) (node (node (node (lf 13221601413) (lf 131953610063926) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488486540) (lf 1728659) (lf 3326211)) (node (node (lf 12013723795) (lf 15301640278) (lf 12013723795) (lf 12013723795)) (lf 1396146674501730326) (lf 1876069) (lf 3375425)) (node (lf 4228128799) (lf 106115557073053) (lf 62129722662989) (lf 3441023)) (node (lf 1026915284316102818) (lf 1859779) (lf 1085498367650955440) (lf 13892812828))) (node (node (node (lf 40133852209157) (lf 12885549120) (lf 40133852209157) (lf 40133852209157)) (lf 16040583343) (lf 188022327394326) (lf 3211543)) (node (node (lf 47830433718291) (lf 139653412798566) (lf 47830433718291) (lf 47830433718291)) (lf 35737953542185) (lf 1892455) (lf 3195211)) (node (lf 53328528793629) (lf 34638576148511) (lf 139104396091597) (lf 12886007872)) (node (lf 127004935774371) (lf 12101532530700077023300) (lf 16980599003) (lf 13892911144))) (node (node (node (lf 95118293049477) (lf 1597536) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446929) (lf 16980353243) (lf 3260711)) (node (lf 10330428900450345598996) (lf 138001260044443) (lf 57731273498697) (lf 3473761)) (node (lf 105563922088080) (lf 140200551866543) (lf 69826572574767) (lf 16912449543)) (node (lf 8560118009301034123428) (lf 1679437) (lf 139104999932092) (lf 11543429164)))) (node (node (node (node (lf 1335431) (lf 16912449588) (lf 1335431) (lf 1335431)) (lf 59926672416805) (lf 1958095) (lf 70927023743041)) (node (node (lf 11879587985) (lf 786511) (lf 11879587985) (lf 11879587985)) (lf 12550856883) (lf 12986944728738600452128) (lf 3522869)) (node (lf 33537319477269) (lf 35738221912093) (lf 7449960491) (lf 3252619)) (node (lf 29139809902597) (lf 106115557171377) (lf 111225898279995991999184976) (lf 16912449560))) (node (node (node (lf 7231862348606289805445) (lf 13087752250) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 1728661) (lf 3547567)) (node (node (lf 1220629) (lf 17046683734) (lf 1220629) (lf 1220629)) (lf 855785096552530086) (lf 130307766132963) (lf 3506497)) (node (lf 86441664369572614550798358) (lf 864795044787617948) (lf 62129722466349) (lf 196615)) (node (lf 1368103) (lf 11953940561512599404548) (lf 2056371) (lf 126454307012636))) (node (node (node (lf 40134926016521) (lf 125357211287616) (lf 40134926016521) (lf 40134926016521)) (lf 35737416622121) (lf 14967087323) (lf 3473689)) (node (lf 47832446984211) (lf 106115288719529) (lf 1612349146718330918) (lf 3424599)) (node (lf 35736342732825) (lf 106115691405495) (lf 139104127590573) (lf 1105992)) (node (lf 127005875298467) (lf 12101532530700077006856) (lf 17114816699) (lf 126455112319016))) (node (node (node (lf 1302673) (lf 16107044931) (lf 1302673) (lf 1302673)) (lf 132503030849709) (lf 14832738461) (lf 3424553)) (node (lf 1269787) (lf 9224227824150619963546) (lf 57731273269289) (lf 3391845)) (node (lf 11208532131) (lf 7084410014100092207262) (lf 110620845065368920025317422) (lf 11274616856)) (node (lf 8560118009301034107016) (lf 14832771277) (lf 70927023595583) (lf 131952938975276)))) (node (node (node (node (lf 873787397950718084) (lf 13087719478) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390292645) (lf 62128917192777) (lf 70926889394241)) (node (node (lf 1543675923) (lf 15436734566) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 12987084341976316379168) (lf 3473719)) (node (lf 88521223397525) (lf 68723570810925) (lf 16040943787) (lf 3375485)) (node (lf 95119098552483) (lf 869299194036617376) (lf 111225898279995991730552880) (lf 10469408796))) (node (node (node (lf 319495) (lf 12483035194) (lf 319495) (lf 319495)) (lf 11879702695) (lf 1810629) (lf 3211535)) (node (node (lf 29139004497941) (lf 16912449632) (lf 29139004497941) (lf 29139004497941)) (lf 855784546461073558) (lf 130307766132933) (lf 3342661)) (node (lf 14966595743) (lf 35738356244535) (lf 139104396091627) (lf 11275395112)) (node (lf 56628003282983) (lf 1026932878448541828) (lf 137454121795762) (lf 94569274638376))) (node (node (node (lf 79174032212100) (lf 139650862661696) (lf 79174032212100) (lf 79174032212100)) (lf 26941055115281) (lf 9224371956933029675162) (lf 3244315)) (node (lf 86871553228934) (lf 105565532897448) (lf 131407277777063) (lf 3277149)) (node (lf 35736342700049) (lf 106115691372719) (lf 8855504637150434525356) (lf 704519)) (node (lf 8486322024707295297670) (lf 1794253) (lf 68726792364093) (lf 11543150636))) (node (node (node (lf 1433759) (lf 17047249022) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 53332690034775) (lf 3309867)) (node (lf 50031738707987) (lf 35738222026805) (lf 62129453998121) (lf 3506535)) (node (lf 11476983971) (lf 1581121) (lf 140203907735783) (lf 12482723864)) (node (lf 58826892337187) (lf 13758931085) (lf 1720445434923302974) (lf 12482723892)))) (node (node (node (node (lf 2483200005) (lf 12214517814) (lf 2483200005) (lf 2483200005)) (lf 130304007577765) (lf 132505178579089) (lf 3227907)) (node (node (lf 10403094675) (lf 16913129596) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 15772475619) (lf 3391803)) (node (lf 8117414157133615939724) (lf 139101174472891) (lf 68727060930667) (lf 3539325)) (node (lf 125905692598437) (lf 581699) (lf 1085498367919587536) (lf 10469531676))) (node (node (node (lf 1368199) (lf 138550948364346) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 120960373522580) (lf 3326223)) (node (node (lf 10537312389) (lf 138553766936676) (lf 10537312389) (lf 10537312389)) (lf 31339772813337) (lf 1062977070778040484) (lf 3424585)) (node (lf 12819095703) (lf 69823350956087) (lf 139104127639725) (lf 1105972)) (node (lf 56628540203047) (lf 113263053914246) (lf 1908921) (lf 105564391079976))) (node (node (node (lf 86321394720901) (lf 1597519) (lf 86321394720901) (lf 86321394720901)) (lf 62125695672337) (lf 68725987057741) (lf 3440927)) (node (lf 31337759301641) (lf 105016045559979) (lf 1071984270166769830) (lf 3342687)) (node (lf 87045020344130017658339344) (lf 140200686117023) (lf 69826572574827) (lf 15301927012)) (node (lf 89464347826474012186542088) (lf 1794243) (lf 139105067049149) (lf 11543273516))) (node (node (node (lf 3288473613) (lf 786504) (lf 3288473613) (lf 3288473613)) (lf 132504104607917) (lf 69825498701855) (lf 3522861)) (node (lf 120407194837147) (lf 33539064504365) (lf 16175145191) (lf 3342703)) (node (lf 1351717) (lf 96716463925156082222497824) (lf 140203773452463) (lf 589848)) (node (lf 102815948431523) (lf 8707854109071898083468) (lf 140204511707358) (lf 589876))))) (node (node (node (node (node (lf 1335429) (lf 15301640244) (lf 1335429) (lf 1335429)) (lf 1053944579064430763) (lf 1712335) (lf 70927023841377)) (node (node (lf 10805715081) (lf 17046683720) (lf 10805715081) (lf 10805715081)) (lf 132504104607889) (lf 70925010329681) (lf 3424565)) (node (lf 981886983952621714) (lf 35738221977645) (lf 1080992019110461608) (lf 3482023)) (node (lf 29140078370853) (lf 96718788228420168508112928) (lf 62129856946225) (lf 15301640216))) (node (node (node (lf 11074183301) (lf 138550679928886) (lf 11074183301) (lf 11074183301)) (lf 8707709974640019669132) (lf 14698569875) (lf 3350935)) (node (node (lf 12013756563) (lf 15435874390) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835849238) (lf 59930162274341) (lf 3408193)) (node (lf 2080595991) (lf 139101174472877) (lf 62129722662957) (lf 3506559)) (node (lf 1026913085091496068) (lf 1613893) (lf 1085497268139327664) (lf 10469687324))) (node (node (node (lf 40134925950981) (lf 13893107776) (lf 40134925950981) (lf 40134925950981)) (lf 1450033) (lf 1540282755446259734) (lf 3375385)) (node (node (lf 30238650343447) (lf 138554572243056) (lf 30238650343447) (lf 30238650343447)) (lf 35737953542169) (lf 61029942616103) (lf 3244363)) (node (lf 35736342749209) (lf 69823216705591) (lf 139104396091565) (lf 1597447)) (node (lf 100617059377319) (lf 12101424440460528091144) (lf 16980598971) (lf 11274993704))) (node (node (node (lf 112711552966797) (lf 15301640259) (lf 112711552966797) (lf 112711552966797)) (lf 91882494582086001678942224) (lf 14832853149) (lf 3326247)) (node (lf 10330428896601853558792) (lf 7010609527555859234970) (lf 57731273498665) (lf 3490145)) (node (lf 2617548835) (lf 140200551866527) (lf 69826438324327) (lf 16912539772)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 1139548160517701820) (lf 11543511084)))) (node (node (node (node (lf 1335443) (lf 17046683700) (lf 1335443) (lf 1335443)) (lf 90673421238059478307651620) (lf 1712209) (lf 70927023611969)) (node (node (lf 14027071633) (lf 1695840) (lf 14027071633) (lf 14027071633)) (lf 12282388643) (lf 12987084341976450695200) (lf 3359031)) (node (lf 51131384569877) (lf 68723839311917) (lf 16040960235) (lf 3449251)) (node (lf 55528894308389) (lf 869299194305118384) (lf 111225898279995991999184944) (lf 17046683672))) (node (node (node (lf 1105927) (lf 12482838586) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 14832787653) (lf 3383707)) (node (node (lf 15944596496403) (lf 15301640288) (lf 15944596496403) (lf 15944596496403)) (lf 855785096552530070) (lf 130307497681093) (lf 3522881)) (node (lf 10805829787) (lf 1135012671898730668) (lf 68726792429613) (lf 1105944)) (node (lf 30239321546787) (lf 15369609413) (lf 1859795) (lf 131951865233436))) (node (node (node (lf 40134926082057) (lf 126456722931776) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688745) (lf 16846135515) (lf 3490073)) (node (lf 47832447049751) (lf 12953526455) (lf 1612345848116068390) (lf 3473751)) (node (lf 53328528777241) (lf 106115691405487) (lf 130307497500845) (lf 647175)) (node (lf 127005875364007) (lf 647245) (lf 16846250171) (lf 131952670539816))) (node (node (node (lf 1433745) (lf 16107724912) (lf 1433745) (lf 1433745)) (lf 106114751783081) (lf 16980353181) (lf 3457321)) (node (lf 32437673631771) (lf 9224218816401005428890) (lf 62129454227529) (lf 3359079)) (node (lf 11476967587) (lf 9371810785588751483038) (lf 110621361578709332567638062) (lf 11543085080)) (node (lf 1400875) (lf 15906513101) (lf 69826438225983) (lf 138550008840236)))) (node (node (node (node (lf 1089541) (lf 12214403126) (lf 1089541) (lf 1089541)) (lf 130304007577771) (lf 53331750363153) (lf 70926084087873)) (node (node (lf 1812127763) (lf 16107044943) (lf 1812127763) (lf 1812127763)) (lf 837769598262853778) (lf 15504023779) (lf 3506487)) (node (lf 121506840682651) (lf 68723570810909) (lf 9224444023324234498218) (lf 3391869)) (node (lf 125905424130211) (lf 869298094524989600) (lf 111225898279994892218925104) (lf 100066027552796))) (node (node (node (lf 581639) (lf 125356808634426) (lf 581639) (lf 581639)) (lf 12819243183) (lf 1810581) (lf 3244303)) (node (node (lf 29138736029701) (lf 17046683744) (lf 29138736029701) (lf 29138736029701)) (lf 1515577) (lf 130307766132901) (lf 3342663)) (node (lf 10671579287) (lf 69823350956091) (lf 132507057873069) (lf 11543085063)) (node (lf 56628540153895) (lf 1630279) (lf 1024101) (lf 11274715176))) (node (node (node (lf 92368171745412) (lf 589891) (lf 92368171745412) (lf 92368171745412)) (lf 62125695672361) (lf 1810525) (lf 3277083)) (node (lf 100066162565254) (lf 1531963) (lf 1071984270166999238) (lf 3211615)) (node (lf 53328528744465) (lf 106115691372703) (lf 9298240007368015970476) (lf 1106006)) (node (lf 1384489) (lf 1925325) (lf 14020102025498287898684) (lf 100067101294636))) (node (node (node (lf 1695903) (lf 647240) (lf 1695903) (lf 1695903)) (lf 97318390276241) (lf 69825498701915) (lf 3375405)) (node (lf 10404368998033204142098) (lf 35738222026797) (lf 132506789404901) (lf 3539303)) (node (lf 12013854883) (lf 35738356260913) (lf 140203907735727) (lf 12885426200)) (node (lf 58827831877675) (lf 15906611405) (lf 14093889002892771967038) (lf 12885426228)))) (node (node (node (node (lf 4630814725) (lf 12214599734) (lf 4630814725) (lf 4630814725)) (lf 130303739076749) (lf 131955422773452) (lf 3252619)) (node (node (lf 12013707411) (lf 17046683727) (lf 12013707411) (lf 12013707411)) (lf 34638307581975) (lf 15504007331) (lf 3522875)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 62129722712109) (lf 3359103)) (node (lf 125905424130181) (lf 1614019) (lf 1085498367919587504) (lf 13087506460))) (node (node (node (lf 1630343) (lf 139650460008506) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 52232641372183) (lf 3522835)) (node (node (lf 85771907383428) (lf 139653278580836) (lf 85771907383428) (lf 85771907383428)) (lf 35737953558569) (lf 1044961022799544484) (lf 3457353)) (node (lf 14966579351) (lf 69823350956079) (lf 139104396091621) (lf 12214255623)) (node (lf 88859811084653856798556166) (lf 1035941177349128326) (lf 1900728) (lf 13087604776))) (node (node (node (lf 95117487743109) (lf 704579) (lf 95117487743109) (lf 95117487743109)) (lf 35737416572945) (lf 53332555702301) (lf 3522847)) (node (lf 31338296188937) (lf 105015911211163) (lf 1071983720075411622) (lf 3375457)) (node (lf 106113677910173) (lf 105015911309487) (lf 62129856929839) (lf 15436144742)) (node (lf 89464347826477860678582280) (lf 1925315) (lf 139104127525053) (lf 13087637548))) (node (node (node (lf 2214731785) (lf 15301640264) (lf 2214731785) (lf 2214731785)) (lf 132503030833297) (lf 105785658223678075989245982) (lf 3457327)) (node (lf 102814874558611) (lf 33539064504349) (lf 15638257833) (lf 3375473)) (node (lf 24741763391523) (lf 96718788228421268288241712) (lf 8855513644349823500462) (lf 647192)) (node (lf 129205167038635) (lf 663631) (lf 140204511707326) (lf 647220))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21524fcc95313ef23cc1c049f5831e13c40f049f38a86130a4f8c5b9119527be07489bb070d27b62dc880e93d3119422a49e3882e0f2a4e0c2c1066a0df44bfc8f312a5256606380c311d519be4ac866e925f070c497495381960a8a471c3b9099d1a0613d826b00f1194634080688c97053c24a462f8e1e192a04ec5c1013a22da316c62d0ca102762e0880f0b8202743e9862f0a06235231ac63500d102762e0878f013a22842e1887511c625fc2e3883f0b56254c2a583f3117e10f40568887009e203c4e089e692a7170443a88a112fe254c1d7896492a7170443a88a112a60bcc3c7809d0b86238c2d585a9087a02b444388ad009e278c2de89e9117e24942608501118a05f446483b9101e26e416489eb8536236c35d49e9809e0bcc40789e7831e0b244f2c29b0c6203aa4f1c5a90976259645f868f8b76203a317c5c1115a16fc15b878f013a22842e1887511c625fc2e3883f0b560b441698829101e215419a80cb13820a8c347862f0c8e1a94072838112ca02b430b8247087a23241f983eb0b4d25f61dc84ca91ab16ec45f409d8b821e3c2e085c30b8a171c43a88a112fe238c4be88b70286228443a814f02b21ecc42a88d506520e441fd811d0272048404e810692fb17044be87d305a6278a4bec5c112fa20a416785c113c71e3c42a8159116d25f60eb85c1053a1e3c2e088a10b8621d44be85db13c627943d949e391aa0b524bec1430b8222842e1887511c625fc2e385c50b56254c4be83fb0aa20fcc21e89e50f6602ec08e82d5020e01b403a813913c527960a788b693c70a241c948dd8c5e032c46e462b80ce089a119c62b0cdd081e119820693c3072c15649df91da0782336c70f0cd9277627b84bc93b707841c288ed91da19b24ecc41502b20f341c289d791da1af24eac4150929274e17c814d070127460ac82610596013c0f080eb139f19bc383864c939b15444e248d591aa272e19485e89393053c4e3c04f01d5271619385e8938713ec25e49c1914221d417982ff05fa1ecc3f888d50aa217a2364c3af0981188617b837e87a30f4431086c8937f019c11449bd847605d4104464f8dd2193a4ddc8ed0c9526e627a8415079526de0db82a0920b0c941c7839706ba24124dac033006a0a9247ac30711e926ce0db84ed03b90fc64be85e307e225fa4d6c5010b7d1b2e23289ac8d431c8436541ab851a0d3417541a5834a001c0d5434b80d20d2c31c86f90d4126c609a89af811a01e24d6c4230879067e0cf83b3097d26ae2b8849d09ad09c61388078898f131c2f949a98a66269e24c84ba934b16a42ff49698b8225a24d1c28704e601e24d0c08d047201e24cfc56108f217da4cec1bd037623aa4cdc7130c3526662878581048a08fc174497d8bd2179429a854512f9265e1a382a2931f263c03c899581f60d84175498f83f6263a4c9c5610b19264607f894a8d8b1b141e8498f86be0ba24c6c94d070d259617a896486cb0d941b380789317213429f8850931307f417743518b8e1734465434f869e0d424c3c4790be92616097897185d60bbc099897093070c8c2f2498186c60aba4bfc5c312fb17141f1497b88de0ca42f24979860e0bd43ec497786b60d7403c493b83d605b40f646ef92761bba4bac30b0f1925ce183830b0fdd25c611e807892df125c25d46598e3219624b6c2790a8e169a4b5c36b055d25a62ba85fe92cf17042f04965866a0df24b1c5cd05e107060ca82690382079a4b0c3590bfd0d461a8807892bf071c4aec3550565256e11b813300f1256631586888cb718b432d467b8e0e19ea4abc26f00f11bb638c86ec92ab151c2f146298c521b8a4a9c5e30bd2170c4714951833a079a329c6450e26194a33cc7190cf1253e2a685e2929b0a6c46d86a692971094055482d905a1d0c00a4949850607aa4a3c5c10bf9199637c8664928b1c7c1bf494392321b7a4a0c8f10cd124fe09d8104927b11cc34cc699088618b4369493b8e421bfa49cc3470be924de07289358d1e1c8432349338ac6156c498c06907a218d438986c4925f0ab4158813d01a924b62d7892b885612fa494c46f0bc9249e2e085e2924b13e42df48f5867a23d41bf4923891e248635686e78dd21b9a38bc7170e321b8248fc58f0be2243e48c86fe8e3f17cc342c6850e3d1abe23c86af121e17d248ec62d0d31246e28184bc92331c8438f491785960e12378c6f10e1e1c9248ac62f0d96110a489c479091d24460a68386921f18b4394490d88de179a485c7250d271c3c34949098e4a1c4638786cc8d1b108c2da46858e421a92319c62d0d1918c634287190c91014603480510c661c44318463d80c208a2313c0690c4e18f2483c461091d24160b0807892071404480c543097923fe16387fc82df08a4112816f041123f635388fb8e321c5a47cc4270b6923de39086ee91eb0a84479c6a511e31c8434748ef8a0a16fa476c70f0d5123ae00080690c361c4c31a461f8002187630f861c91d316ec43f48e790fe16ec3fe48e58c5a1aba471c46508d60f8a470c35906c60cb246fc06d00de0db2363c00107a2187438686c68d0f18a434348dd8d1e0a8a46dc7190d091a0631987110d010f7e1ef801491b306dc26648d78196111246ac46908e20f8a469c0cf08f6110a22fc41308be1252468c45b08ea123a467c25b06fd233615c82c10ee1) (q (ReplayFast.packedGroup 6 0x2afc2fa85f30186031c1168169089603dc0df86650cad2b06004801300221afa55fc33714f52af609f80d495770d242fa491f89d6158448f406380c605ba55cc04101d52ade2e185390bcd2ad619b89d2956711cc2214ab1859e0e5c1c883570d012abe0d680c1056929a616785be908f211c5344a5980122962515c18714552ab633781e095570cac0fc4aa9830e0952553c3b70ab2135a552c6a5123217da551c9790fb22a860c3898c953f0cfc1a08622953b152c29c8a6a95370cdc4c34a6b900229aa54cc50f0afd026e04d80d4952f05640a687a89037206c009800900221c1a54ac44315271a843234a918dce1c22547c24103a52a3624b84f909792a2e4c3881c9513135c26d82430b012a1e2f88a8592121102541c2390afd2a0628c85590b1d29fe19b837f0d0a29ea53ec417082229ca53dc5610be529e634e870294ef14042cf4a5b8012296a53ac3270a8e17a2539c47708fa24c212ac04f09ea07820b5c1f302d5016612a8059042529c63f187ed0a8a29860048a6094df00443624a6d900217a42f285350a8a1714535c013002200243794a6980260044004870494cf19cc3614a5d8542242c2f949d9809e098427a89d88ceb18ec32641f99062299452e4001800219d40fc4a658bca17a42e185c50aa20022531c4fd0b7d298600880130d791886129862094bf004c008870c94bb17942f485c30b8a154452dc013002220b252cc01300221b4252bc04f13712956239860094a705644e04a5181ce24d44cb4a4f8d2e28d6331844493d3095c2cb49d18b2e263e336870292c706dc15248f584b6165a43ac9bb01d521ce036828890df062c0f0486b8af2135a434c31f00c20882432c2510a3a24c231ec31f0c791b7631386dc877f15e424e851687330e641df88ea90c30ecc0158553045121760fe86550025216614a8a350021210624c85b4902b0a341b1896287f30a5414983dc87eb1fec1fc822507ea10f23fdc3f707e610f21b0c0fb06c20b9a3dfc28d06c61734174427b80a6024a135c31904d609ec3df47df852a252a3dfc34f00f21e7e07d82e68ef70a4c17747538b6610f23a5c791031e1eaa3a3c39f0879069e11282210a6e150c0098009034d1cce42381ff0012211c0fe81ff00221c12390c2b911e91c6618f898e80ef01c403b40158ec60052389c75b0e411c3e3b387188e1b1cbc38947078e821c3a382c7450e191bce39e87068dd31d5c38246db8ebe1bca368c7330dd11b163ae86da8d831da436846bf8e6a1b1235ec7390d811a8e3a686be8adf17142b743e38ea60f8a1dfc7510d7900be01786a2874300fc1d043998e920e621dec40907790eee20483be873b10041ce83ba87c71d2c1f1401380260f8a004c00907c5004600883e2802b21bc00a472190ca005238cc87300291c4e3bd80148e1f205400a470d90820052383c7fb00291c1643080148de721ac00a46e98f3e005236dc86900291b4643a80148d8b1efc00a46c18fbe005235fc85900291af642e80148d471d1c00a43dd87ba00521d0c3a100290e661cc801487470e8c00a43d387a600521cfc39f00290e961d280148c4b1a8c31246678d46199a034c6db00d1000636d80008c871c3432146b18e261b1230dc7130c3519063898640825b1ac409640998d620262339c6b10ce519f6358867c8d3b1c3c35e467f8e321a72331c6e90da1197e37486c084631c1c118465d8e0e1c1231fc7070de518ee38386be82d71c840b542318cfe08c20b5c66302d504b632f812c8c6f197409640998c7e0262034c63b00d1188e31b80688003188c00046258c4a00024ccc4f513a125660198958931f0a344c743f1873e0fc24c2c40d133101de03b898480a300c4028499f8c16267a2b7c42313d106fe01a81be8adb10142b7447f880a15b21d6c40308fd0e6e1cd83ac877700dc1dd40d180660342526c2d311dd268620689a09363102c4d8405580720152210c4070841107e203841e81ab00ec06a40d78076035a0e9c03d03a515fe206857e83a300f40e841d5807a07521dac39f07691606206858089470e9425144838816120a1dec3a10779160e2068582877f0e841df40578072015a508c23f1421292e1ac83948c7318e4034499b8002266c32246058ab21812524c0cb1065186e30d8000948f06dc2ac84cc948b11cc302469f8d621a7a34dc7210d35256e046895a94870fbc0494a4184fe09b403c4a3f83fa0ba232ac5cf05d1187607b80010c3a195251ec5ad0c01113e227844d0c010fe61fb83f90449284e4188a1294770a3451cc31f146928de1468a358b9e07fc1744a338eda063c3c34a31831e22ea517c1770b6928b60ce84c286e701bc0368372934b15e42ff46f98ab2165231cc6f90c710bb62ba89a514110b9e17685ad05cd28ae0c787e8945320d441f84791065289e18c8353072528961d384c2944715642f94a2181820aca50fc35706aa01e250ec193030e1f2a289c6030c0210342d68513055a072c2bf4a1b86d20dac03c452f8a5e14ac45d4a19882a165a50bc49709ad285624b8a0894271d0c03c4a118a2a0812507c19503fa0882506c4750881282e30385f48d671c343594a098aea135a503c49f0b69281627483b9078a280e22086a10d711b3624786298c521b32500c5450bc1257e166895e93ff254c49a80e893fb23dc33449fb8616) (ReplayFast.packedGroup 6 0x1d0e1ad857e8cdf132c37a8663088117be30589928bbb0b4c2568afd143e057c4ab838e895b0584140839688730a9449a80e68867032c02780e6885b19bc12a40298fea16e42dd883d106e10e401485a9095a126459485e080531fd42dd88370b7220f421689450f7627ac2ee817d030e2d043ec854d098200a4219882d013e16d22eec7f50b7620dc21c85b9107a177441d89eb0bde1f642a68437145117be3fa85bb106e10e441785b9107a25143dd87750592177441d89eb015a095c12a866b11b60a6c1798aa288731fd42dd88370b7220f42ee883b085a25143dd89eb08722cbc2a684230b8a1f640c382570bde16d404f882d0766009c25f45ef8b7620dc4a287bb0eea0b242ee883b092e20e44198835105e0ee421dc04f04aa299c4dc44398fea16ec41b85b9107a177441d8775085a25143dd89eb015a10ec21c817d034617bc24c8b29138a20d44178999105517be4f5842d0b7620dc21d882d013e02842dc883d106212ec2da83af0b8a170c52d45dd905e1dd44a287bb009e10b44f580ad0fea16e42dd82c9107a20dc280853f0e860bcc21d882d01761e6421c817d03460a6c193868b1056193c0a680ea88731fd42dd883713d610e4261443b8766009c261442d885a2d12218c2cb0bdd10b6408883b085a27ac3fa85bb106e126c5518aab145210c421d85dd098205c42da4a29905e13e441c85e1013a17042b08833106a28a41dc860b150d2aae3fa85bb106e20bc003800f128a1eec4f580ad0a9a1f640c38775017e20d44cc832910552a8e3a184b70a722d0459485e4902310b42808b348e87178c2f485c3165110b63ba8b450e8610b22f7c15904c2013c20a84f501d61934317865d0d521b8c2ca83850bde124a3a1c2b70b7d10b63a1842d102120fe2218a9301c910b65a1883b085a20fc003800f128a1eec4f580ad14d21fd405f882b08de09843068aab106a0564551442d851e27ac3fa85bb085a20dc24d8b3c8e8720cc4a287bb13d602b406587430d2e193c073804f105d1d0e41980cb128a1eec3a182a5035a06dc41c849f077a136a5a1cb43107a27ac21c87f50b7620dc24d853f09752d1641e8b438b721fd25a0c8310b8a170c59786c914b525164a285031669251659a89eb015a16fc15b82d105a61dd4408882b128a125c41c8833106a20bc06583b902b22cfe0728b3195261112594c83108ca2ca24a2c5bf0fea16e441e82d310560b4440882b713d620c40cf8b31033a065c3ec8979105a028404f80bb065a2cf441f894507e220ea59ec5c10b692cc64f58439097d251612d833d0c1a1c8459889449677053c07243f18a7e178c1f885a909752ce633186f4966f13cc02789cf83c2273c07449eb93d62cd641b85bb0fe92cce5488596960b18ec3724a058596098412a49eb8e861fd42dc883d13d60e9c1d9882f1666108c23285c50eea20cc1de8b3510722814575883a940b20cc1dc8835082a13a450283c508e628a435c88f7160a17f259ac7f50b7220f42e28743092e13e426d85b5035a05dc58982971022029c15e80cb127b115449e82a4966727ac41883af14b61fd42dc883d0b862cbc21a85e0966306b42ac856109b220e24f5c7f50b7220f441886cb106a2cbc59884c1097605f427c85010a0620e441d87bb105e2ccc235846f14b61e642e185e30eea20cc17982c9009e02d41dc89eb13712cce21e85ab0bc12cc636588310b5e1264594843c965f20c429c854b14b5293e1dc8a4e91db23b40ef4b2d892e136a4efc9df070d2cae04e8aea965311ac52d4b2785e20ba418d8104964b0cec0a5c14b07012c2617d8b0887070e0c591c597164319743554b1f85ea203257bcaf710552c7612082430bfd006e05b898d070e006c43a428584760a1251fc293147d2c6e14a80ff05d50a160ba820484e30a141384aed8c1e2bb258cc2bd10192c5e0db89b709a218fc34a4b15808602cc0754201840205ea589c28f05220e7a588c0c9018a23aa587c5f1121e1632586c62f0dc52c2e32e859696130c2c3fa4b0789da0ee41e5840f0b3a2c162ac84ca960709f41928392960311e42f84aa78d4224642208aa70be12bfe26d84d704860742527ca4f054924ce3ca83250fa924461ff8401159a29e41e5458f84c2244220dc5970b1e106c209893292170d1c4c3890b12a52bf61678a1f07210d161a283430c452bee2b985c90bf92be614f81de95ef0bec18087f684bf097c0aa83868293052406380e8936b0d64157473f936a1cfa57ac6a108892bce55780e895e3010c0c881e082cf07840b381de955f2abc0ef4aef913a004c00480110e1d2bb60ac838094bf0cdc13082f506fd1e062e285c30f02002452f4aeb8a7e1782574c5c30b8a211a573c5c30b8a29be5708a6e95cb211c2a2885095c7151c2a8801495c314fc2a580159132004c0048011002929be45d88930a8a004c0048a6e95bf202c29f88069597151c5654add8fda14fc3f44adb8f5e14fc3d54ad98b8617145354ad784ae09843ed4a5f8f02170c2e28a5e95ab0be4569c15307012b4619b8620959f00cc01880e8959b0ffc20285949597153445d4ac987460e942da4ac787fe100c2494ac58a9a179a561c14702560392560c4791005266e4cd80d09577101420185f08f8b11f455d46658f8a2b0232bc33507021a94478869b1232265c15082d905b6))) (q (ReplayFast.packedGroup 6 0x238a5dbc41707992ebe3a2874105821cba09ec2b1027a0ab2466cbaf11992c6630385f08503167c2d283ef011e108206ecb1901ba2fbc15b8bc105022eda5e0c2b711dd2c6606e8bef01bf0adc4778bc481bb2fbc15b8b6301be2f6c2db80dc91ff17341b185fe8ddf1844309884a81bf037415b858517de0a0406f451390120af441140df8b6e037a182c817057a1ff206fc2b716c60c1206ec58517de0adc5b180dd01be0a04182c821057a201a06fc2b716c603745ed8bee81bb144c3778bef17820adc48b8bef11fe2f741dc80dd08e61104182841508e61b3c350863b0dbe2d4c06f8b490c2e26c62dd87f681bb2fbc15b88ff122e2f741dc85c10b7e13842fe855909961bd432f8663088a03745a9841506091bbe2898bc317dd0e0e30b8159082a0e0a289c2b70b0a2fbc14086ef06ba2c6415b891716c617045dd8bc70a2626c25e3c32716ce0af43fe82bd1012170415b85bf09c216145df83b917721bd426585590bfa120c1ea83e108ca15542f04bb98772198c46b4b678b761fca377c2b70b0a0a045f786ef04de0e3c5dc832916cd2ee658c8bee8ddf17ac377809d16311bbe2c282b7122e144c2df84e10c0217fc23985590afe0f8437788851186209c455895f8772032c59c84ca8ddf2eec15b85bf09c2245c4d88327178e120c5df806d1772091c4af82bd102e208c37787d692bf1ff440487d50ddf10541dc85270dde1642289c741057a1cf2140c3590502102e01d803d05650a061ac895f0a26102c14085be92bf01d44af8be1176b0a4406a4b6780de01d41378bb485032d9c14081e300f204fc1594b6786b216fc1ca8a3d16ce0d641ca8a3d0a26245c4b0857f07c2120a38bc4150c221c5a5f7c2b717d92fae377858c9363170448b88ef1362249c2f28397071e0fdc5f54bed96c62f5a5f5c13306a60d645f58b7b17152fae1f0850f090617f25f4c5bb0ee12f9e2ff85fd0283050424148cd919a1dca5f2cbd10f191f7e07f87de97bf067c1d98bdf093211b4233800897872f0c4064717829e118424a87170bad2f8e41382c110a52f860e38369055923fe47f8842925f0a3c4974bdf833e02f42d7843c860b2014163884a826f04dc40682fd0fdd04de18083050fa9028e051813697bb2024163884e97b7201c163884c97b316e43c64bd78ee22f562dd878697a70cfc2b585f297a316e43b84bcf9092096c3f24bcd8b72209a5e5c5b9179316dc4034bc7900a0af440f4b199632209a466c8cd0eed24ee49d81d4978b2144163880a97870b1c4294bc190920b1c4014bb185222ec25dfc81d057a200a5d8ca1f17612ece42a82c7101d2ebe5d78bb2977b1bcc163870497632ec403c4bbb881a102c2fe4bb980f225dc1ca81350c012ebe1638bae976f209415e880a97672ecc4094bb582c60e525d9c7f7057a1dda5d8c0d3055d2ebe46687f2975b183c4c34bab82b20b2c4e34137826e03525d4c0b7008a03aa5d3c5b90fa12e962dd87ca97472e843de82c70ed92e8616282c90eed079630a8617118d02260f2808903d12e7e45a8b9d8b7220125cdc807173316dc4064b97862e0c244294a59858e0e023d2c7a514b102a6146849709f2136c54484d7039a173c28785150b6a2a3425d82f1015200ac1d14b9584c20b141bf466f877211e43374a7f8c1a29fa4d7c12f135d2e4e2e385d115dd090611e824102f52e462a68926971f0c0c16d4b8b80262e2a5c6c1b716e12e2e008800907c60a5c5644b8988b611dc247448b882a122a086c10d021e12525c3c45b08ee122a5c2c57d06b617fa5c1c4f712dd2e0623885450bcd2df60b08b7c96ff15c424e84d896fb057c03c49a186b20e441c78a3d13412dee226844f0e8617f250ac4f7142902062ba85fd028217fa03fc08100fe124a07ec0fd08a92de60ac8615070d26c6140826f05060b4c4bb83911362180430185c9122e15fa5bbc67516a52dd63428aec90cb0994294886491d70ee422341b3836606bc4754b738d42111a5b8c0cb149d2dbe27e8a098aea0bb450484dd093e09040e84b6d8bea250c2474af985862be253cc59714f20f3257cc62d0ce62be40744a5d89b6135c0d6855914b92dae23d847512612da616888ee92d716b409f896a96cf16b42e485cb055e0ab424180d50c06003c26a81d30a0a15fa51ec131026a28f25a6c16102be287c5a64b6585a22d8e28185be96c30b4448b4b5f867e0d044984b5d8d4211025adc4eb0ac616525acc91914152d5e1c089bb01d117be20a84e90bdd241e0a7890696ab13fc26e4419809a10645a98a790b292a9e24b8aa696a713a41dc83ca96a315844be49098bea24242234a3d947a0aba5a7c28f039a0ad259ccb39088d2d36340838e9697179c2d484bc969310542494937926e0a8a5a3c6eb0dc623945a08386921f17dc487882e968b246453d4b43835a096c3904b418cda18bc075829903c12cd64908492954715345514b2f870a2c842c94b29867a0a8257ec3c51557132c47b86b8954706745464a5b893a16d2514c8f7099508e628084bb07d6169c2ce82390b0527ae05a89c893272bb448a86a492af0edc223494589b605b457f491789fe16fa479c6ef0b2920d647982a2906717f42ff84730666124c418c92107091ad631286b4905f105427a85948fb3171423285e483f307e43ec481182b2245a377c6ef0995) (q (ReplayFast.packedGroup 6 0x340038989063e0a4c033806100260d3c1b284a10ef6173c09c871906e20904122821f0a2d06560fe800d000e262418f8293032a283c4348067002612843bd8241071501560fe800d000e262418f835f032a283c434806700aa004c0e0877b071704e403c435f98ca07f4006800713120c7c1c587bf06c20d7c03c806110d2069c0b6819902e60ef426d8c6d98d22f2c45a88851196231c635cbdb118531a645585b71149319e2dc880898bf212c428884310aa2f6c427438b800e015c0fe800d13120c7c2df82d507160d3c0308225034e317c0494c65801a001c4c4831f0b8e11bc2f38c638aa214f40094c279796309a630c30b0705317e1f7841e834f08942a481a692131f243e087c70fa21ee43e6876d08f20ee430380cb121131762a78012988f1f243e087c7188e1f32545ca8b103d316e3e585b70fa113c662d84f1117213ac45d44f189ce13c44604c5b8f961f3c27187cc98b32e9c3db4c579796307c4064c5598aa13c427a887e98ab22ec279888298a71fdc628c5b910a5313e4cc85b9101e1dc440587fd08621eda4ccc7d10f1a22144cc88c6989b02d40a6898c98971704624c5e307ee1792623c7cf17b61f4a622c3470541310e232846b103518c6318829a98830cac2a685c50bcd262618f81030ba20fe44c443eb8a02130c2d383eb084130fe2d283ef0b3d30f661b88268df70194114422f8bea08bc2f8415782ae0124074406980d21bea61dc5a90c0130e61698283072d30de2dc87f28ef7173c3bd4c3583f60882619c5d102060baa32ac5110ca930c62f18b8108d214d440d4c2f8a6a178a616c5b7104d30ae45f833d10412d665768b590d4930a6230815308f22db25c2c18d0302187a0e8c4dd09ae16a424f8961170a0742299c5410a662bba613c8c702c2214c3c688b504c2079440886a90cda28144424c2591e20a82611c333066a18042e6802890df13cc4374c2181d224d41534c1f8b7622f260cc5770b3d2ec62a4853715dd2e36081811e8ae307fc29b85710a2d2e0e2d784ba96f7027432bc4650bc10b0616086568833098c20c42398a8208e2012c3b100492dae0258c189683172c5b549d98596276252fc2c514bd08062508200959b182c53d441b959a106a32bc60d0cad299e2768a6693270b245a0441989ea1062430c47913250096012886094fb100c53e4b6b87c22dea5a6c325169924de15e89369623100c5b541b3806a06ca487c60b121d10c630b8430873300cc588401b858e006a017c02f0731276630b89d894e7100c5394b5b80162ec252fc60d14bd2176149885c925f0034497424f849e2d6a5a8c4e316a128f61b58a3c84bf0b2c12f4b1f85862e324eec49713b92bde5848af684030a4c1004a9b8c1e2a6a55fc60d157d2b8e17d8b1e94e32b74538407780da01da570c53f17052b7629e8ae2959714e45704a6195962b721dfc5c9077d21ae24e886a8fc71f8c5304b938b9e2e4a1ddc03f0775163e45080090b1d30760ba81d2983713ac13081d894cf26cc53383ca9833105c0ab83cb0ceb19d40744c1783fe0bba60ac53d0bc5304e30885d69807032c59d43c5882a13a41e249f793ee0a8259fc3b9167d163e450801300221b0210dcc030ff9086643f821597b6229208bc6a90709017e165858e8047017c002802b0046086410a821b05d6024c1fe8117020930461dc8af4981f072c1824c07869a0a341564bf5817a02ec379430589f62cb2031c2b717ea018c1828c07174a16fc27c87cd181b2f6c3e34c0b8a72178a603c2b7122e0c145fa82b70b7e140c6038c098b7622e2603cbdb180b16ec45241ab869a171c0d54bfd8b7222aa1dec03f07792c2e2dc88c28113022402a81e8860b0c145fa806316161eda5fcc28d038e0d7c1564b0b90062f6c5b0880889a7156450b4063856e018c2df44a9817a1bca144c6e71691018e03182c917ea0adc144435588f22d22144cc03039f20244928bca80c70b2416587f717ea13d40eb8415060a182c2c282b7101a300c4048925100e12a42d685c315b2171c5858063055a06b40e783550aa2176c1c78391011a0a221aac04f18021e540a7846b1006271423c87d50926062c375867303b5018e400873d06660d541ab8a1f09a6146429387d5064e1a040314b0b90021cf4123825717f21f541aa8a1f064e154403144a985920adc165830517ea1fdc4068c031012249440384f5009e2ff42ac8b0b09520ccc26982570faa0c9c2f285e307ee2fee29e8a7988ca29aa269c4150c16165c37f8919130e200a254c925100e2c2c27a84150c162fe453c8bf90c1624944038b0b0b2e1c2c339873d10060ef423c84d30b62137c0d684a903b52c2e28c852717f5134e15682af09a603042da8429088617843678519161506ae18e828d0356028c1574bfd85920b2c3fb8bf50c162ff437f89191602200a601cbdb100530061948bff88e217a25fcc24704ae2fe41c74bfd89ea10542c6882f0a32095c5fdc5e317f30c9c3ea4bf597ea2fde3e082c90ff92fd615b8bf50ff9177619485dc97eb16fc28188e88a27072c5aa4305860a0adc28985be977f16ec410451397e213fc2898bdb177d2fce1c7839104de2df25f8cbef0fe60b0c3db4bef857a0b243dc4bdb89d215843374bc78b721fda497c00f125d2f1620b849297870c7c07f811e8c5318a422348e389ca) (ReplayFast.packedGroup 6 0x318606080e898bb173462e4c5f80261a8a62ec28d0b692b961d7843c8f770bd43dd4ab190a214d457249a193422582520cab11481316e2cc8960989f02744944c2d8c2e2752094c12901d130ae24b819d097d11562e0854b167a00440538454980f096c5f9c1590c2e0e1a5efc46b108d2eee42582cf103d263e4c781de972f10d426184bb02e616c424c801107c600245644b3582b22cd41c04b8b85da15d415584dc96fb063c5024b5b8ab22cba4c4c5c1065624a2248c457092110be2d7842f098124060ce849712010f661ec8988969b0f6463141a787b2069a02ac3d900a926be1ec89ae8bbb0f642ee4b4787b22e2a594c3d916b52b4e1ec8bde95630f645a64a6587b22df2520c3d915610fc61ec83f084e30f64138400987b20022008c3d9002128fe1ec8a648d030f64340426b87b209aa009c3d90025287e1ec8a1e94370f6450d436587b20d924bbc3d912ed28de1ec8a4093470f644d1490587b224124b8c3d912e11c661ec8718869f0f641a7407987b201e2278c5c10b9a285a1cec4f10739114608c812108a2041a518c97310a60c543ed4a1780522bdc17a8852941f2e5c3d8830b0f3527ee4fd88ca93331e6c17f802890b30f6451b885900122b224c1c08b012207aa2b8c49d0b9e15c2329c03d09b503de04b80f70ca60342476ca610fde150c46348cf94c2178a450c82708de1e5a1f3c48f07ce124a44cc7b108da119c57747a588de119423587a4911f0cdc4474895851a0ac2447c2f50701222e23c8698881b10341c2487985a62d8a400c31d0bc51ade18388ce82b7056c132838689e3189435b448b87721102204c15904c20b2427a804f168e2d221ecc3d910010f6e305847909150f66447888b07b60f6443c8bdb08110f6e4508bbb0b820f6a206cb210b29102644a84f109f210221ecc80107b213c2203c1ad11d90f6644c840d080e0f64280859c9257061c14d491b86122b4a44ec25316f11bee0cd86fa90bb0aec4db44098812103450b46ef85722ca21edc5b911390f661ec83db10ba1bbc537485d90ba2272449c253030e083a42ec5b910011bbe2dd88008aaf16ec42644f18b76224a256c49b12350d462e38982843322e410c88ae8387070c100c3230ddd070e4068c1f113a015440684ad0636214c0e183510526126c0cb8503125616d20e1c7ef04b6161430685bb117a126c0cb8503097a12fc1f98557040206b40e18721104d12b640684ad0936307a256c80d113a01543f782930b0a217445e81970a0612f425f83f30aae19541008333035a070c41384ad10a6096c15c82a111e21a9427888b4895b227400682d3063612b41a78bf29237065c48d4989948215241124985963e220a4adc8b9031e202242ec5bb10191efe1678c068ef71f3c518880a87fb11b41fe46ef8b8e24a2364c5b7109910ce45c85bb10110fd62dc88c686bf2e943db42e1918e08de2dc880a838316e460f4195901609843db405583fa00340038989063e015442e82e700ce03ec0ca8a41141e069a0cac31f001a001c4c4805510ba28fc2d483f5052607f417380a30b5603ec0ca823700ce17346328c5303820b841af43f58332153c364435f89420d7c5e588ca86bf0d7c615833d18590d7e0f2835f0d4a24644c38c6885c32d3c15a816d044e26146364237856e0abc46641c198ca015418f8a3f03fa0b9c2d5800d000e262442e80fb032a314c033824707ea283c1128221015a26140be821d0382266210ec7c904c222ca0e0c1c104c216dc45d41c18b6e1f2a0cac68107ea04541c9405598ca07f418f800d03820154123895b046e09ac3bd813900f209dc5208195044e05f40cc821d109621443bb88430fee214c42687bd0a4613bc1648255082a1bbc4e8421d863e07040fe8195044e05cc0cc817d00aa00344ad877b0272290411b807904ee0b84135824706663194149821d06c6233421984b709e307941af44338d5219b45e587d1110a231c502878c843f3014401421d8b6a128462780ad085204820cac055001a07044ad877b0272290411b807904ee0b840fe826b048e0ccc6328293000e262418f8519043a261421987bf043e13c428381950b7e317c1558c5b02f6080405685af0ff6004a10fc293093e073410f4c5b8942079462e835f1746316c4054c5d8d5218bc5e587d1110a2eac3c64c5b9746203c0318770894322d42db88ae886700340038989130a146402a81c112b61dec09c8a41046e01e413b81fd04d6091c1998c65094202b42198c5b096d10ce42584331091316e46681e506be1aa4355862f0cba316c4738415184e165a62dc7cf0f162eac441443388661e2c405882510a2032c0ac893688671614219861103ca214a219c8cd11ce105461385970e1623943168c5b06be1ddc219881286bf0d7c1c24c278b0a315427787ca8ef707f4006800713120c7c08e877b08da004a4c2c53b18b91286006805512b60704149800713120c7c090811908da0b8400984a1085216d2434c80b0a2f16ec45d44b7915e0e2e2dd880486bf05641bf89750ee1065645188ab0f0622a443d880318c2212202ac1c10666319414981fd001a001c4c4831f00aa065402b82250442069c25b817d02da05cc283835f002611b41c583ef0126309c62c438b869e0d9410f82e1023a04cc0b2421f930a087a1afc50f043f0ef426f41c183fa)))) (q (q (ReplayFast.packedGroup 6 0x340616582c70f6d2b260048013159105a60b48c44997f02b465f4cff86460c843c9402387aa008a4fbc2b913ed30a63038c2895430b145504c4d858e313217cc37505f1339e2e0897a804701b401144558a721152204c6170811305e18f8c1690b30c8c42c4aa1860e2a82626c3091899194619186508453000c1144ad58c2a339a46cc33715a9139e27388d899770b1465d49758c2e25d20adc61702b502ae14880aa8ad30cac2b44995851a265217cc10905f103e618f80f898fb17042f24c2b8b8e31f2480c4f7120113ee27d8c2a988311a462049878c0e261a5c8c327172123b625288ec9003171c4004bb18a8e2ec2299c53f0a6532be1ba8cae99fb183435b4b51867a1fca53dc54718391bc653d86f116a133ee2a587e298bf00440048c5e950f0cac2f4423987ae08e2540c401080a100c54344d9963e200a0dfca8d150213620b4c2d902d206fa60bc0550242046c03280ff0de52abe02781de81c3055412f80490d5218bc3368aaf01c10a2e0fd828a81f3305c2e7801081a7055402589ee8157034c07c80aa98ff01d4102488b91e224644458c44884f03fc63f8bc30156019c2d58427182d33ce061861c99c31b9c5634cc78ee2018c165880b17821eda114c1a104512d2e2388b4a822f18bc08b41f98bca171c0fc4c3184a621ba516c5030a9a28b2558c19d1561160e11f858295b32b6467046d58daa1e0423885450bd130be2e8810307f20baa5ffc551108d2d2e2a585e69563140c2a68b4a9447140c67940df8eee018c06f8ba28c7b0bcc31e85c70b8a170c3cc8ab117fe211a31ec2f310a217944aa85e30fb6288c55843e78a02150c25e85a90e3209fc31e4139819604e21e8c6ad0dce1a9448c83e707a2123a5c0c309060e28ee66387a890b3171c42c8c31104921662e3828d0ca231f43f68103170230bc3f146518b8e15a402a828d147631f4081885884cf19441334b7388e211a464c46d5970217942f184690da92c9624c84bc8dab14d464c456988e211f62a885e688c71ca42fa43d1964a118c36a83d10bea17cc23e85690c712c9623b85f48ddf2c94067847b16e61a920e2c4ff093e0712263c33d11e2246426386ee991f12646474cf999a21e9a67bc82319eb209440e8bdb102d0bbe30782b9067a0bba47ac4ef0a4e105447a4cf3893214e425e4cbf864632fa0e2c1c509b530d61348c3499e3198c2454cef852a16d2676c5570fed33ae2dc87b68d5f16e43f742ef8d5e246a082c2e9020a0bba674c6a512322a2a673c15306220e0256ac60f15a9288e23483130f35222e0d68a2309b104e644582a2820b04e40824aa584c21584552838491f30a5447c4ce399c61f54405895515b32b645364ce5917625543f44ce386561f52670cb810bca178c234853514d5305e14a80ff182e0042618cc310bc9322e2328c8a99bf06dc471483184c220c45a44cdd8a020fc21b8c13306e12b662388ad8998f331c3f34cbf820632fa66dc5a914b922562a68c1c84e3141413881ea86df00ec01e807100e6102c44a836e99b32a144044ccf999e1faa66bc5bb115d13464fe84d09673238c1dc8b3899ab0c843ea4cd38b761eaa668c7ad0f5e2f6c3d04a7f84c229fa667c7e50fc22f6c3f64bdf88ca2f7a666c1ef02f532f61628307030e253465e45f78ab217da661c7f51536200a17cc2f91985332e183892a9993171c2da4cbb860e32ea5c4c27700f12a1610d880a9417200c18487a68433086445d41519232282c5d688aa829711e41dc8a8508f20ee4220815308f2183c36986a111ca1b7c1c0814b171205441f3833f1262159c580474787461d1a641c40b19060aca663c32b12aa151c2e185c50bd211c463a4c95935a22ca114c543146e08a2547c28d112a2a3c1574c1d8b8e325211dc23b183933163d683b90f41224e183889299871e643fa4cc186121e4a65fc469023511462288139023132f6183825306fd32ee1298386978b0cac627415182a22f121a0c3211589052e1a0814a997324645d6885e94b71194235842914b616d41f18009002600441d24cb791562a6c41e4cb592322a6a4b9c973101a0c3c3ea4cb38f6e0c2c3e84cb192f21fd417b87d49037206c3794caf9612285c40647bb8f761eda656c333130d2b5656a8cab8d0a2a6a550c253154132a6233846d14d5296e2e18a5a839b127c0e64ca790920b2c3e34ca588d63262651c327129d049e179894f0bc6179429c87d7024e0c4c3cb4c998012004c64c4ca18b92172c0094c9f8a96004a42cc3e310b126962e489a4993b173458d4c9b876606842604c9980221c3264bc0090022004c3624c958642178a649c4f9165932462e085fe81231674048859e93430ef450a46058c0a164a0e6c1cd09b526662398602924324841c3497584c220ba26fc9750eed12762bc849d09bd1e664cc830905ea1e62416c5c11341206e17a882c824f11a4238881a81ef049c07b4c8f8a721302646c5c91081322e2358c7499130d8c14682b4990f1e9444c4c858a9631da641c1c700f132062e58c6f097d31fe08d811f0262020c0b24c7d86460baa63dc46b18f311942c74c778012004400986e898eb004400480130e2531ce1cf84be98e300240d14c6f87660ebc1f1801100260e7a636c0110026002436d4c6988d6152c4b34c65893616d2631c3af0a9e130a4c0c28d1301) (q (ReplayFast.packedGroup 6 0x23bc4f08cd910090dee6138261009e2a5c1c389df0d52063c3a5862f115e02d45d5410f821e101c307887d021e101c1bd860d0c1e0dbc2e3833d0666201428587c910b2013c3d480b513ca063c515832119c9142e08784070c1e20141bd836f143a08043e4804f13ca02d43d4410f86de0cf4199837706f2043c3fe881706120a143d0410f884e043c285856b10b1142e18482f30b8e282c3d487930f2211e44aa84090f5d043e21382f30b8e1fcc3db88070faa0a34142804f09e6255417587951016028c15a81ad03be19c432786e701d6043c6168804884f0c1c18687f3050a1e52203c36f0b8e0cf41998427080e1f043fe887f102e1f840c78285064225543d0888304c23132203c50b080d15ae142881f0f72207423c84088a17171c66b85bb0f9622943f484790642102467242858ca20a12203c5c70fe61edc40387d519aa0a3402784f30ca22554175879510160654051805f080e0ad2213c33d084e133e5b38820884f082c19984270f821ff41298a2b050a31343d0442784160dbc1998285084e20140ac83e6884f16ec50e87cb0f56094c62643e78f6e201c279804f03990a1614685c708de0c8c61585e705d2028c32a828505690dbe1638cc71009085e2e78840839b062c36641518296315c0e68885116a085c0a88029066e183c0ac88ab196e11e4394872711ca1b9c5a488c717820dba0a8c8b506ea22ac0a8882717c6109a0a8c8b5115611e41de88850ece0dd41688c0f051a194c4618bc1101a11fc0a886a515da28c41f38a0e88ff0ee423c860f02b20ccc15682af035a030422386d30d9e1a84316863f0dbe03a424983c3099d085e0e687d102960b2c0e688b518ae085c0148cb7066e1ca4472836f95c62bb210bc5eb116a22ac23c83bd110a013c165860f02b20dbc46184f9092e136c0d68217104e0cf40658c20842f125c27c88b5051a11fc285896f042e14ca285c3af08562e4c2da447f918e02a4199883086df22ac23c8885009e0b2c30781590eca21c444d83b909da2f6c58f86d50cde231c413840f0822105c2ac85670ad61404146880d08fe054432386690d4a2eac0748ba915da0a641b7447f859605641998b5f0892283429986d30b4218b4339824715e5073662b814b039a0dd45b288cd173a16e43f98803084f0cf409c43e7833a0f9a0f6c14d016a21841c0817d03d90bee2a084ba842f174434641cd98ae052c0e68029066e0bec10b87b685f70b2c17d83370b722e745608b58839b16e41de81cd06c22d44213890886c313e424b84d7128a2bfc25e84bf125a0a4c1b04427839a2d4455c842710062eb4394891d12a61fca213c87d1146207c58f88b086c3143c2da823b8ba231ba0e6c5b90399085e3e4847f0f8d073614683bd0c120dd410b84f9092e073426b84db0ab200f41b0850b100a05643ca8d010ffa1edc40185f308f21ca45ac8b6d106218b4179897308ae202c5d58543015a109c11d450b8c120534188894d0e3e0e021b0c28d0c120d8440281590f2a340439d87ff0ffa1edc401804f08f22c0439487270c5a1b9c5d580e9092602b404a80c1082e2a7c32180b9002e264437943618c12201440184791602250c48342178c120d842858d01100a1cf43fe8cd90f6e200c4048159009e13b423c8b5905e6085c4b9450b86c22a5c3ca8609062225341c086a50d4e1aa435688fb0c5e1b9c56788050c1224642f985f50622118465c89870bae1254453887b0a162f4c53e494d86ea0b2c6538c290f910d864ee8609100a056439d87f90ffa1edc4018809009e13b423c83b90cde0d8436a85670822253255dc1c515121c1c2e78aba9687067448140a9892e13e40544ad195a21f3427a888095a313a427587c09577109467741bf84c2125c27c804f09ea28140ef817d035a06fa55cc375119907b635481ed0c5e2ae2329c8b5110a231c5b08c6a842f015423c83b90cde1b543298559081e085a553c0bd02412a3e2a485a693bb182455d888d0e4e0564670494d882e2d7a01bc03700620f2a487c33f058e0e6459f447f86160b1c23f4861858e053405a894d0701045e08b80e88d9b094c4ef445984c2295c4eb881086c3283422c86cc842f16f42ce85a5146e085c1b046d589262c141e54653898a2d74547864718c113de40187f3100a0cf4065886088ff11e45ac436f83ba06c41cc4341835a3092177c5c7068108ee24b84f713ba12ec0e6802b073d052e0a5876d0ee217ac1ba87850f060ef43078bd10f1a08ec4668773067a0bbc3b5846f0b761e1c281836f0f162bac2d4878119b608e21b7c23b0ee61e1430783bd08fe1e24551830516861dba11dc78505a223bc3c5847f122e1e220a5c771058a075c1ba87850f061df4307823b05aa16f42dc878d0296236454d876b0e52239452f8ad10f161dbc19586d4829711e430782c50efe1de43968775051a171c100876b02a60c240a5878914b61794190876f197616ec3528aa70f0d02a632980a884771dc45ea8bd10f1a075c1de823b06de26b43c5436f8f0a1e0c23c877d077a098423f890f0f12156424b84f909ad08ee2f5837506660cdc19e87750ee60a342e3836f055a0abc05182f10476298c0544d05884e340e236846701f1199e5ed878288ff1e0c5ed877c806b00dc01a84ce82d323c434d8919188a0b642f9822d0a1a05a423f86670df9) (ReplayFast.packedGroup 6 0x32e4317873f05b62a2c3e285f51752112c4fb8169132e06ec67944319006201448587f285830dbc0eb8337037e106417a83e70212335c0ac8aed058233a2213c36f077a0b444778337037e106417a842715da1a9448c8abf153617cc45385590a25109e168887d114622bc3788917116110663fe880502b2330c4a181268433171c10c8b6904020f9c1c240e18c1e228c40f80e10f510f9e1b784cf043e032c09c80970f510e161b7879509ee0c3417989550fa908661b7821916c20bdc1c288a9071722cc09c882485ef0bdc40b438596c20cdc1b7821f096e056423c8b490dbe246446e8a8a85ef21ec09c887c843308641c585bb19b103860658097829a02d449b401f815205440a580e105ee00a400f87c7012e337417987c915361ca44728aed056e26b204bc01f0f9e18343e481590709007e1de85eb0596007c66e82f3080e0f9c3078aed012e1a9465a887a880f140457089ab086a31bc2e28aea87cf14fc28080f70bc2322c14cc435134d03de2d485c30b8a08e463a409799ba0bcc1658097067e013c29f850101ee1a9435488f712321a7458385f309a622c207bc2cb156a188451d4097809e0b2c42f87551006228c0ac8aed16ae1a94354869b123218bc16d85f50f8a2eac5d4844b012e02d430e80f7035e27da00fc2cb066e06fc00f87fd10f621f46558a5e837f202c45488b305ea0cfa00fc2cb05320bd452f801f14fe1a9435486ab123219b432e8bad037e22c217bc5c705ee1f1c68087c902b2183c09c87b9051a0e14575846b08ca10a44208664870b1f1c3e484790f820ef42f587cf188e2d2427c849709ae0f9c36f42f7877a0e143fe887b10fa183c23c840711063374100889505e61e8417b87e0880f183c0ac82cb04c22a9440888810d4a13e424b84d707cf24642fb43858596171c027838519ba2bac100889505e6115c54b83d10c1e20143d483e70fcd0f4654b83810d521ab431786e701d60f4405a87a712261ea21e8c803122620121c2c337070a202c45488b302b211e41e881870fda0bbc22b8b6c87a3225c3b0886d0b8e12942e983d10fda0c8446743d182b20b2c1838cbb166a218420b83d0870b0cdc16585c705320e140a18159152e11bc1918b4b05de2adc3f38c75197e32f21c2c337003e098427a804f0596171c4ed8117070a05f40c380cb0d521aac317866d0cba03ac0df80b5073a0a342b5854d05de10bc42087a4873b33dc40f401f84c213d402782cb10be1d544518159082a11644ec843113b6103400f80b1030215841ce43e7816a0e0e0c389e485ef061c43040e1815205440a580e100520bdc473433f96ea2a6a17bc33f05ee0dee30784b685ef161417b8159096d0bde68082f7111e1a9448c85bb114a2a6c45742f79a02200c40288d906ee0bdc1f3437994060f2a1bbcce30f290cfe68080e1066e21a419f87c70f921eec1aac41508f22cd219fc337043e013c14c826114be1a9435489190cda2a6c4fa88ae821f1e9c3cb8b1f0f59038610080e10f821ff443f887d0f42063c307828481c3043c1008a971a02038430787c9100a22bc3d48b81009e063c19ec0b513c903860878201152e34040708ba50402171c19e85e30bca255429a8a2b050a1e9219ec04f05e60c841c08a2b0d52218433687ab186233fa070c5c701c231242f185e50a6a29e2087c201066e043c3e087fd10fe1e840c78284866f183c30688b2821f043c3bd880b0f5e0a161848860821f171c087835f184e3404142846f0bce146414c833702b2335a19bc04f04c20e144ed86a9031e264c1c188ae8533200c402847902b220c2142c04f04c2309c6808a97070a276c35486ad0c5e1b9c075812705320dea093c80306aa2012087cd0105e60c8c54b80e106f62e92070c2f31a020f9c66a40a982a2052c1998337067a00a41b7810f0152171c2038b65103a207c0ac860f08f203841008aeb024e1e5c22b8c43016a123c51186eb02fa05ce319829a81c30ef428185eb19ee125c0cf8aba8153052c0a883370052043c19e833306ea0ddc05487b9102e207416a881f08f210244d6882481530ccc19e810f06ee0dbc2e3828d050a02a4280853f15d622542358465086a10a426184bb042e05cc63840a9952e0a341de83330bd602a462380e1110622a446087af1166013c23c83b9016a03ac5ae864681c317ac6238a97067e0ccc306826115a20de443b885710f61e8418480b5189a017c00d80e103021aa41cc862f01c90de6130860d009e24441bc8cf9016a10c21bcc2610c1a2a5c45188630f5222c418480b5189a158420c801b0302243a1bbc5c70fe60a34402837715d611ac2328429042e29aa1bbc3bd0bd602a466c418584b6064c626410f821e0cf4199840711d20cf4087836f030a183c306847f103d061608785c7067a0ccc203818505e60ddc1bc842706121684237828510b2179c410881d103e105428c84ef08f22ccc24945a18f262554285418586660cf40878407030a0a145df418586660cf4087840706de0cfc0c28bbf08ff2da419e8825115211fc4594185952e171c2c2850b030a16845df447f85a20a345b0847f11811686168828d16c20abc05182eb064215ae66787e6830b096c1c3801b0d5218bc0c2450b8f4e1e5c3d48b6119a1061605a8c4d01d603940c981850096219c44883991149101e3f982d1051a))) (q (ReplayFast.packedGroup 6 0x1f3c12d87c10f92056430b80e1180d0dbe2e0841919620b445b28b69122e16fc270836f0fda1fac3f0846f0bc21f9c3f285190c2e10541dc8beb0ab20b0664885fd06660b021b7c5bf09c2245c2e0846f0bc21464434825b096e185c603836f0d5619742cb841511d1040625087ef06ea001c3da848105a2140c569892f0d7a10941488be1191a109405d80ab001601e4102810108da119c3f144a198b2001c16884a116ca23bc29788c70a4e22f2250c00705a223bc25081e512e6245c22a44b98ffa202c40384ad980e2c8447a44a1800e2d94250445586de0fd412d8c070d5619742dc8019910a0064461436f8ffa202c404832f882a096c60384e916450406212843d18de040440a832f0105006620a84e90b2d001e00c85c1000e1f5c3ea846f040225e42f08029066a0dbc206c5bb0fd10dbe2e988ed0fce1f94015c1590c2e27e2003c0190bd6174c084802b000e22843f98bbf042f17042f0851901fe209412d881f17e6205c0ac861701c31aac20a865d081900ae1798c4e800f00642378201005203840158ba519ae0564003821f1382096c28b4007866a335c0ac85c108de178410083750a0a0dbc29a8b47084603f460280cb12a627040fd8697048e02b432786cb01d20ed4020800680571704237820101c20cd42f083750f6e20140ac88030196254c4e08697048e096c327880b01ca03a4282836f0a6a02b40208b470d96108c1da80fd000f0014003802b052e079c59e8b1d09460db44b440e18b82178463480ff0a722d1c10b80e102b211543e7825b13821f1a22ac15918d217042f08539168e108c07f83350a32140c25680cb12a627040fd8697048e02b432786630d9603a425784b900821a340f38177052e2acc22a44ad90f622a420a825b0c2e2d6c41940e1866a228c06589530d221a5c33f866305b603842214217894a2b7c12d880514a6200a0e1c519165d03fe2e08aea803330f400c847f0fdd00665cf897300321f4440680ff183e25cc0ac88ab0196254c225869703ca198c44283bd142a230c1dc88d681ff0ccc19a802905ee307c2818ad301fe070c14984ad0936231c346853281ff1c3c21280bb052a03fc4a5821705e231fc06b4485866a0bdc1998c230bfe22142398575088e0ee44614019803218540ac83810d4a23c42dc89531005096646e880280330cd401485cd0666185426180cb0b7200641e1880b180e14ac12d86a50d56175c350865d04b10f0e0658335005217341998159184617fc3fe84730ab215d422188090da61a844af862d0dbe03a41e184928033032c19d833900320f062398c2284b3110c23984850c09006630a81590e2a1c7438d86a111ca18b4373844716f203940748ac70926096400c83c100a1130e2dc8802890316dc3f4447f8b721f5222cc4730ab2257a225c835070105be0b7806100f103f624080fc822b04543db43f387de33043ea43ef861a0c1c3ca4083823e020c08d427b95ba29c429a87ec83f7032c49b411580aa1cf458d82e918660bac37981fb03fe29ac07d806500f209dc37d83ef07e609ec08a80528863140c4a8405380a6066c016437f96420dfa213cb1f0ff910760b381df036a0e6220cc32306ab0d8c1468354881b164c2ac883287cf2b2c537853511750b06239861705810f4633a83c886f72d24025837a873b0bac07d82e903f601e46198bb1146e107401189be8717295441f43858b2a124c2ac8a4486f71b741d6436f8a8a11c44b343558bfe17942278c490bc6143c0bf423f8a2a08fc2bf417f87c605fa19fc5990bc10cde586848e82ff0044564416b82fe06c40b542f78b82173441e42ef883a09fc547421980de0b445f08bb5190506fe06e8d0082d330cc004415185962272093c453127d03e62e2801081ef2f0c03380f881db002c001870c81c303b4239856e8153319c46140978fd6015407c86da806303bc5c7401f803e02a40a8814b077a05a41b780310052038466e840716d20bcc27b809710f6228c3078126812f337417985eb067e207c07b80cb15d6025c23787a8824f222442f875511462074453815915da27dc35286a9037606f44788919098e18bc34e89970be617d45d48567099229f44ac804b07950386018836f077a0cdc0df841905ea049c17b80e106aa0862160c4151669086640f895311e21a4c352872519fa2afc3f38aa31161038617a88a3103a03840ac89f7035a0c12093c2f5066e0ef414e8c0f01c20dec2b58a2d086a2ac41958a970a16223c46c82c10d49038645188a715da1a1455f4031877a171c5b2812719ba101c575820105e6115c2358465070a038454b836f05ee29641e886a50d5a00c437382191226237440f421990be228c40e88a718ee123c24a89f70a1206f453e412796ca0dbc093821907160cdc28183bd0bd60bbc24b819f14ba2aea177c219066e0e741bd813901961f9c04b819d05de288c3d24219866e0ef41ba88a9103a0f9c3f28219179e0c140d6872087cf28b40ce82ef075e288c2328c76824f0dbc19b82f71006202c40287f302b2237436f812686f733f435286ad12321b9c160815908f2267c5a4888085832d14458421986ea21ec45188a9114e2f3c0ac841509d215842064169803e075c054815102960864014842705820dec2c2836f05ee10c417a83e70212335c0ac8aed0d4a1aa4478869b1232) (q (ReplayFast.packedGroup 6 0x14e2158b8280831b4c220402b98b2001c1ba804100560b440298a17125e16e445a88ab110a056403e8b610f62230c05a8b3f0182070416888b511de231c30b8767033a140c63180d715de02241578333143609dc0f640898b620a440cf83dc80fb1d9c0e08503011202ec03e40a385a213fc0e589e10b62136a044c2d1033a140c6318ad300fa035c044892d052202ac0088101137a071c2da846700f210f413b8061095e088a029c02b05a223bc00385cd051a0d8c5fc898113c2028c40a81ff0afe17fa015c04106ea014c0148a1701a62f3419a85b9118e22d401588aa80a7010400385cd00a60ef40698bcd016603840e040d3800e034c0e0804081a709e4282819d1686150c480849b0b4e0fac045806f03aa10c2059c0b303ca034a059c7a90166228a070c503033a035c27d849709b631bc346803d07660fe2069ca9706ea283c07080b5016e02c43ce87310f461e9c3d78cc50f421eb406586ef16e2034c4ce40e18b7222ac44288c300ef032c59f40538b9a0104003837500aa0c7c072811501c2000c0cd8065186a044c029800903fe088413b83650f3e01e2029c31f0336019461a8003076211b40298753024201dc03c4115863e0a5468240d384ca034a089c4671719009618f8065005a00940ff822081cb02f405d80e18b721c3a06bc53b164901f60ce8ad3074a31ca020c041101a2d945e54041808200a44068caf0225010603e80ad000e17343f9880d1006035c3ca804106660384402404190061fcc402804101c325fc56a404188c2200c30a814d000e0ce43fe83bd01c2202c282860105da11cc404848f0772010436f40e18622118430a814d0ff21cec38b8c2d0a3214a4291851d0dd6201c472819d151a0e1c0ad88090b0e162c588895e81af1cf42e68055063e03841b3836501ae09dc03080e50442066c3ef86f281cb0c7c0ff82df1952020a03ec80d00fa0ccc3f98803100a032c0ac80e511ba191a03ec07d00522c24089c7f3100a200c19a81590c2a27e203ec007041617343f9873b0ffe1fe440180e10f2a053418888050c2a300c23086470c9218bc350865911f61aa437188d30226175c56a838711a201f419c886504cd038639e8055063e2c6c070812d022a1d1c60b819b00ca30d408f82e3135e0882096c73d00aa0c7c58d8ca907be07fc0cd806505ce088461a80fb1711038602a831f163612a2028c3350895006e1d5804507a10066359839a800f006c003801900a21f443db8ba50f6a1e4418685c106ea038463484650cca14e42f188e1065a32443008515090604ec40a405199d6006600d800705a22d845b48b650b7e138400c85c1025a0fcc02887930fca1fac3f487e70fc21f5430b83b9082a02d40c2855917d62bf426584a702e61bda0c2c5c10581014654b825b00a212dc30b8c0709721aac0c2865d00fe21fa028c7ab0f5201443d0412d96ca2da44344019800e006c5b28b6916c206e420c80190fde1fa43f387e10622148c38b401996ca2da400c88b5115e184c0c2880480330c3412d81e5180e1aac32e812d117a149c00c412d861a04b20dcc01b000e2d8446388b30f5e1fb4188852f0c2a1152096c4610849042e63782fa8037001c00d87b90f2205343e383ad0f6d01fe30b84150df220ca020c0cb0d4223741e084468037001c1c0804100360fcc03f87d70fe6096c40f8617189a06140be88211446310c10b407f829a01fc3f283ad0fa901fe0a685eb0b82096c03f80b30c2e301c11886ad0ffa1b9c20a8c2d169220cc22b84730ab2178461181c2816705341d6880480ff200c3aa888910be02d445181b910f5014630b84ac8037010400387a30f261e5c3d4825b02b2185c3d380cb07e61e5460389ef0896006c35683390676308c3738473169201fc02840418702001c0fa80410faa1f5c11887e48083010441287f30a0a117c5df404188b212041868485077a116c0a685eb0b82087c06582310e761ffc3fc87fd100e096432386770d4a300c07480b3015e010402584a106fa091c124810b101215d426e85fd035a11cc34c82a6821702bc05980cb09ca0ee45b881ad0376079c312861f02fa1bf4311847b088e257c369856d025a1484286810b042112863fc87ff0e760ccc19c833b184625a431a84731012186c0dd8b3884b31ff406586a104b20ccc611896908e623ac40444858a0a1206405847f846222a222dc50308b6117c4058231816a032c0a6823088bf31a42e085eb0a7e03fc5bd8b9688b731a42f588a90a7e03fc5bd8435134e31da22cc14d100a02d466b88b3114621f44d080cb167e22c21d6c0b506f7032c118c1fb01ca308c3238473122907d63d785050f2a334c29f80ff05321e920dcc30d180e1aa43178c030d5a1b9c3558617029a30b422f845b0c2e2d2412d80eb01ca2b0c1bd804501860eb419c86d90dae187c35881b903ea157c1184381800e0e045cf841908b21fbc413830d180e1aa4317880d016a300c45544598622118423f84258a56301c47e8c12883310643d843c399a61e521c0c007173e05641c088270f62231c40680b5115607ec0658c03152612121c0cb9f084a30dc11b83110c2a056426185b907860e0412c86a4884b001c20cc5b90f290dbe2ff84590c0104062d48c80800f001c08085c1083232c41b787b50f6e11bc5d280e18b82178428c85eb1656) (ReplayFast.packedGroup 6 0xcc6237853f13950c3645c888105f2213c18687cd06230b4c4d6430d8a021e240a782f9109e202417d81870b721fac461832707e10bee027833c85f3007c46288090b7622e412c8b0a812f1fac18f875f00ca0184033809706ca30ba0b1c06f00ea058a178c5e90a960bbe2e285c318d900c61a4803085cb054c184838685bb019455342c18ba2173c63642af803e00ac46242a781ba00aa151c14f06790a8624b89c2851313f42ba81d0850311e4678869684ff30fc14085a5072a0dcc2104279864e2552132c5bb0de5098e2dd875c84931d742dd873c847b08343ed41df8a62084c1f484aa83b300ac4564197865211bc49485e9031f16ac2e285c3087a1fec00483b48263098c0ef4115830e0762050c3330545027e3fb81310f7a065c15b809f022a16ec42688430eee21241de80a0822b21440c7884d0a02092408a8497109d08e62ba88fe813f04c43de8197056e027c428874505e618f411c823d141e09942de8115109e15c413c884700ce0bbc38c846d023e0b9407d83d884f31d142e881030e32119c041426582620b540cb413190861fdc62887f70aae21240cb87770fee099442a8851056e0b44409884b08f2032c1de8407109e0ee422386d30c5a24744cb882b0b8e08040988aea832f2144477819684d702d460140ef88f603bc22387110c6d065e42881970a0233b2133c4ed11c627f40ee419784ce213c3de8851022a065c3fb426794c62142132c8510aae0966280845e84a303745d1421f82b61ef2106c53d17fd05ce24b842b0b69045608a87f6824313b455741159092210c428811502fa063c42681870fb6087c1d3854309da0ee46318777009e0f2435c88f7099615642cf859d04fe108208ac7770aae1314421811510920eec050cc51009e02840b94115909218f450b8239141e0bcc04f885100aa210c3bb8b1f022a204c38280650226083423682ef0242047c07d8164849305f40c389030fb504c60988c030f3508f631e8a168477032c57a42398c7a28c2118c6a1019623742f68446830b061c0c2421f8a0227ca10bc3330271084624d8902841b1d1442387330b9e14dc112827f0e31080e40988cd121507d62e7823a81bf2e8c06f80dd10a907b6381807f82b201fa0f3c1cb0bc9079634f891d05420b640d68ccc83ab08342ca41cb88ca32920e3c55b09950176002835312ee017422841c383fe09ac11241b982a60c341c3419797822e8a0c2c04f13c905e62d485ab0b862ba45ef854b087a009c26041738dee1b0c2528851131614045838407109d0286421863301420a6c428813115d603fc1de85a915d2101c11c40a18ce618b40ad854d02e61e6c05a80a082e711bc543415b8fb62b5c5544131816a11bc3cd412985ba08f41014027813e26c442680270f7a04a417987f7015a05f43bb8ba30536210c34586890c9e08cc098879b01432724425409f90a226c44268bc710a6056c04f85c30b8a31bc570409f82b616a42e085c30b8a08e44234027804e065c6764027804e1c1405d8129013e214c198819d0d91027e04f819d19d9027e09480270e0a02ec0d4832d086e171c04f80a10bc212c42da415b8a7e10dc2f041298fee04a46284131804e05f405d87770e0a09540cc8ad6825333b409485e50bc631242328539108d04b62f485e50b8a2d32094c5c30b8a211c235854b0bd1041e1ea83e10aa9036e2e385e4814711e43698843077a110c08384790dd6182c4218b49029e1e6c5ed884f07b6115c20a83bd0e521b0c06080cb01b6204c05183330be9028e0518b4f0f7a13d41e683a7087a02f405d8704820f2f6c42784790dd6182c1ed84570e521b4c2c285eb0b5e16cc2d584430182032c409846306660abc2de84d7151215642878b190bc2214a072c5c70b8a041a070c13101a902ce0c781e0815704940944069880a01a42b64051801e05e409382f0805701443db8ba500a21f1c003802b0bd62f143c8814d01661f2417980ab0f9e1534634896716f6115c33287c1185a061436f85590af223dc3e68ad112f9034e0fd87c68167170462585e30bca14f42328664815717ac2a3896716f611ac332807d8ae62bec0a08c9080a300ac2f5800706ea2f1403e80ab00a20b445b28b610b7e2a5c27080b30f32301466b8cd3016a034c22b85bb117221fc1dc8185185a156451486de81a7259c2dd8b6505a2161445c887f167e06140608a9900de01d41b48c8281671704190835480a3001c015807d015617ac5e285c106ea02cc014879901a6259c5bd846b168e014406bc19d1445034e03e802b000e17ac5e280ab06ea02cc3cc80290a9a0146602805104622efa028ca970f521e5c30b80cb00a102ce2f58bc50b820c8460e8c4b0bca14f454b846518861e941d68c76815717ac5e280ab00521cec3fc879505f2053405982d116ca2d842df8807101220143fe84e110060ee430b8185082a15645f588f30996149428d825104ca1bd45888288816717ac5e287950fe6200c19a895311e21a944e98617100902ae2e08321183a312c5fd85e480fb00ac003807d01562d945b48516815717ac5e285c1011202ac412847f0f5d02ae2e085eb0a8e141413c896716f6167c2358573168d02261908c1d0bca119456e407d80fa2da4405407d800e00ac10585eb0fe60ddc40584850a8e09e44b6896716f6167c1f6857314d5))))) (q (q (q (ReplayFast.packedGroup 6 0x70e01d8b1f0e6a0b4c15a403f807600f40338b1f0e6a140c01c403d807e00f4649406b807601ac039807101da1d5c397800d0006002c38983d707aa0a7401f803d032e15142a487350ece089410282c30ebe2dbc27e876909b6007c3038139121616a42d8874506662c9c50940ed801a000c00581c301da07a6382872f03530034001800b003e1b0401d829d157200aa076c0ed0e9900e601e803905a607ac13a81e9001a000c5b181a881db0f5403884830eae070c39a82d3001a000c005871301da0f5c0398271122e15fc2fe85c10ece0ad65b182af8b6e1d72138c76300e600fc01e87690b022f6c5aa875e822f00ec065801f001a000c00586c100e601c40358617082a056407481170c9a18bc19983350cba1b8c50985cd070909b62e0824988d617820e1c72f0e9a092401d8757163e1d7c27c83af12dd065e00680030016065c0e18705003e1da2131c4e1007e00f427684f30ebe2cb43ae40ed81da098c3a68769003e1d140cb8735044a019a131c03f007a13f426d8497049103b63a6800d007e00ec14e81c316de019c0768734844b00ec00680ed81da2c7c3ab41c380760034001800b03ae1cf40cb8705057200ac39741978a0a00f401c82d31291052601d87490ea2013c0a4403b8e820034001800b007609c401d873d0e820034001800b059e1c4c3ab874d0386065c3b141c3859e08920cbc73d17b61d7c2dd89250eb900ee006800300161c1400f81c3001a000c00586c10e0a065c16b87410e7a206c01d82b705a21c4c131800d01da1cd42e082590ec61d3413084f500fe2c845f9403b8eb6000c006800b0e7a1c1401d87410e6a2d94131403b855e1d8c3a0803b007a0acc19981c30b7e13840cb82d70006003400585c110361cf413682c5172a0984355865d0e9a01fc39742af844a1cf2138c6c106b20b3c205426d8eb600340e18003001609b438286170c1e1d8c3608259049109b63a0803d00760b3c39e82b306b21da43058763044b26b413141c38ece16e439e41978e8201cc038806b007a0034001803b0016284c1468c890ed20ad41a6801f0e09055e3c587cf1152261441241278b9a17fc300815714220ba41738295024d055e0078293024e0baa054c26d1831019e458815700cd025e2e083590c01019e3c4809700ce230440480a90c2e1844305884f1186231404e8b41032e0bcc4938c4b18da058c28787eb19220bf41a98838832f019c46080a90c2e213c3058097118a2d0430888c3013a065c404846b18da058c3f581c3053605f40c381930f9a288c45c41c38152019c460860b0c22230c04e8617109e025c462846f0f5a053c0cb845710121a2c3738881082a12342398601114e0d641608822832f202405a819682c70c9c60a40a9812e319c461846b08ca31b405487ad029e202405a816308ae019c46085bb117222044ea86eb0c6618b414d89c702fa288c3e6419788de1eb20b1c80901521eb418982ff0fd620e44048c671186225460440a998ce230c23780978152055c3c4809700ce230440488a703861f34157884f032e1eb405a814f02c6182c462809d04e2259a0b1c8090f12025c0ab81c3055e213c0cb87ad016a04cc41c8881114e08940b1843284e31e2440488c50582208c4b083591532086603a82188387220411281570f12019c46084f50386213c00f827104c2231404e86ab0cba01fa0e1c8810f12013c1128157012e20240cb87ad0546256c0c382ef05e1065e0e181968603185c4908c2c85f30cac48642f18fd60c9c56242e584c20b92177c5ab15ca0bba13fc2cf1481089640482f30bca036c2f482ef1072154417e87ea812f025c41c827f00ce230411286170c22182c42788c3118a027467389670f12055c3d6814f0f1202b440488a70582208c1678961153201d4121809b12b90b0606581fb06660e2a13fc80905e60bfc18082fd0f5a230c3f580bd017604b436d4225914e22044048225181109c603388c1055e08a61308bf2844b019c4608097107202b43c481630f5a055c63388c30386213c1578261044a2fca0e1c32905e217920abc78900ce23040ab880882c71e24404822916161e240a7810900ce23041388b490dbe1bac48c862d02c6018c49c89c910462d943e6416380ce23041388b490dca19743c484151012231404e89670a3214e40b185ff03860ccc0fd882282c715642bf8a830b1a058c1ad8ad105a60e52138c06708e611e4462809d12ce18042fe85390e8508a603388c1109e2f74157805f044b26ec5d541c3918a02744b0415780c60b2446280dd0f99025e4048b0b0f12025c3f580ad00ce23044048133109e2f7430b815915420aba099c5c7063a179204bc20b05ae319c461832103f101be141850505a630e41c7806f026625dc1a78079048a09fa033c067101101be037806d010e24ec13840678b760be442788b900ce055c0e180970f99070e40482bb104606ce2808a68812f0c44427406785f2213c4048067118614fc0d988010f5a0bfc41c406785e60be442788090ebe0c5c18a83010f5a1fac41c8055012e070c030806500ce0d3c36d82c11635070e3af884f0a8609f40e182250b0629da04bc7eb00aa09f45138353193a025c0af82290db506ce29f8c0106520bbc2f14157861a1eb445c82f90672213a0a4c14902ae039c15280b7016206ca19cc8091616) (q (ReplayFast.packedGroup 6 0x64c42641e5817a16ac5c9846d076210f20aac367069d04b61a381e4824f01cc1388a690709020e13b8269007d01160418045023504560ff853b044d001e5ce8006820b0abc3468104800f001c40240f983ae0a9a059c26f0745022629c896680b7095c08a4007916a001c00f884b0112322c05987e719ae1e1443c87c901f221f409385a90b8a31d4637854b180212ec3d4805b04e1049e027818712f62bac3d488b3016a095c27a8aad007503e6164878481670c9c0968a3f138a1794389855101f102262e18089024e1782044c87d003e212c2e181630fce25ec3d483130f0a02d402d808901d61f2402780b3115e14e41388147886a0d22059c19305361a2411984f30166077412b81ad116601c419e40eb85a60c5a044c2b705920c5c3e4405b803e335c05a884b10f21f2416481870076013c2768689046626cc0f08bbb04ae3252003c8b5116e02743c2808900520f9c00389890f5202d417f887d01d6212c0158a9700b6075c02785bb0c0222bc1998259043a21d41be40eb864e058c6458c7c80b711cc4c487a9016a2a5c2dd88af0a9a259c645805b04e20ef4177405b90fa013c43e88a301d62a4c2454007916e22d41f3808900521e143f383e31096001c0a38473030e094c17e875910c6223443e85bb115e096463488b304aa0f7c334866b0f521a8433c88db08de0a6c4b380b70162146429c8213112631d445181f103e607dc22484430d8e016c1cc4147916e22d41f38785013a1f9c1f1884b000e075c2fe8601048a051c05a87a908de259c1de85bb115e09641df806b04e201cc16a82ab03d5051e45a809d116e180419987e707ce1e14044802907c6212c003818704a60bf43ac888d197a0a6c3448687046619ec354837d02aa2a5c0a3846f12ce146444981f10c4e1cac30c825510f90f8e1f183e78f0a0b2406e87c887c7335c3c28ce70f5202d412c88b310f21f240c38257007610b443e41278a72335a044c8b704020f8c0448353063a049a044c8b707c61f9c10087a90f0a212c128808907be001a1f1c321183a31f429e8c8a87bf0b1c05a818700761a241198a0510f9022645b8785058e00ac10087a9016a0274459808904b21f9c43e88af04a600ec02784f30d1208cc05943dd836e26dc4a08c1a87b727545828a5687b3075c15b82d310a21e2c00f802b119109fe3c5827f0a0621a21ebc4cb19e21bd2170c04b13c509fe45480cb14d220920fec27f05c1041600781fd00aa041213fc83b04fe202c1f083d38b760f9a13fc85105c204cc23584650029000e001827e80df000c037405d800601721cec003073905be001816e874b000c41643a3800626ba1cfc0030bb90e0e0018a6486f7000c589436580061a0213dc003073d08ee00183d283d3000c50f41c38006286a0d4c00306c9065e0018976817f000c51b40798006268a033c003120901160018970807f000c03c403d80e609c425f403b862624aa01cc32908de25ec57385e880670ec41fe402f8066266a006c0b51675002e001802f032e1c3c1d183a5073e0f741ef801f0d82170401586f3001600e43838c5d1036003464587a502b21a8c5f3804f13d60bec2ac89e70c9a05f40c386c50cba13044ba827a8073000c0cb870f0de6002c017801f0d8217041e983dd07be0a745a382010dd22a5c1bd402f86ea2ef2006c0030ba61bcc63e82f3001a1c145de802b00161d1c05f86a30e262624027815907061af2006c00318fa0ca405f87468017000c1ef80ad016a321c3a34003807a003400580030e26019c3518039005e2f6c374402f83d200340058003007a075c38681a90e0a1c4c3518067082a00e4270803b0d82037401f86e901962dc41dc81c306de2dac0de81bb04761c3c19983530c8e1ae4673802916a61b44022814f180603bc057802e807f00fc2e485cb07c507a601e81e905a616fa0f4c03d03ae0034001800b03d100e601e81d7001a000c0058263007207a201ec00b0006003401e86a284cb16ec362403d801a002c001870d001a002c00186e90d7e00ec58f82650079065e2dc86f280cf065c3b1403d8eba00f4033406f898a01ba11fc4c5047d08e611c80668783298c03342a18542019a0b9c17300cd0a261448066877f131454c410f898a043a1b0c36100cd0eee2038066876b222c03343af9356019a0e2c1c500cd0eb62628cf88717296c0334385928a019a1c0c9a500cd0dde24e806686e7268403343679716019a0e8c1d100cd0c16182806686ab2974033434f9412019a176c2ed00cd0d365448066869325bc033433d96fe019a19dc96900cd0ce65708066862f245c033431596c2019a040c08100cd0c4657f8066861b2a3403342f1877e019a177c86b00cd0bae50380668393072403342e989aa019a160c57d00cd0ad62bc8066855f127c0334275898a141a138c4f900cd098e27f806683a713140e94225898a15fa102c4dd00cd07ae26d80668293135c03341178aea019a076c4c5094501ce24b806680e313f4033406b924a019a01fc74d0e5e0034001800b0e2603b41eb83d500e601c43ab848300d61d8c08b81eb0aa200fc39a82d3122e09c42bf8946807f1ce43b18117007e1d7401d80cb0586013c12b886f0cd219c439e88f10c9e052208bc03b053a0034001800b0e0a2ebc0d48261009e098c08b41eb8ece1cbc3ab803f055d) (ReplayFast.packedGroup 6 0x21744d98131024208ac08642a78f6a0a843c980070ede0b3c0d9806b0fda1f8420a804f0faa0834326863b16a61f92150c0270652178c2f284690a7233ea121c3590c02180c2d685c9044a090c156428b803e03e43f8427786b2258430181f78b96120a08dc3e10449045645f8bdb1175022e1d687b280671134241402d863e0ecc032802d02260454004854f006618ac4df808b0515036e06d811a821b2e1411e40db81f601e2068c1ad053e255c10240ab863a1e2c40080db0a6a072a04ac2cb009e098420a84ef0e161c0c38488e50c5a19cc34e86e710220e1c5d580e915e2295c24980ab15f2043421f80948173184450c4095812a03443228641017105e604e81790bc505d642a809d02c631ec2f24131809204c2094c0270a720bc41c083770bc605d4094406983ee01a2079c0f101e609da081c2b3051e074a001c325000501162e88103008904460578110848b061c16482570875071605a8244833f185c50c415b8c2e001a053c2b7004e1fdc04f82a10a32152c29c854d108e2f7c00385bd0eee212442183bd082a056c3de82d11026032c05384e917b621540cf869712a60ccc1b7419f877228d2053c8490eee032c3fb809f10860ef4003841502b61ef40138423038a01cc182819f0d1a06b438280a71279056e56b84f502b6013c338866d0cbe1c0c5a9859100e615640a442a1804e16f42f0829917bd01be037841c84ef01bc363426f80de0e62135c06f068909a6037893084c701bc31c424b80de18d211ec06f0c45068e037895882db01bc1a5400f82da074a002c005001e068a118cc45054a29243ba40df80ea21ca013c027013a007c2808271000e037c11e8a84804f009c2e185c518de08c2013c5c30b8a31bc04e85ab0b52140c25d84bf0bb210f454e801f004e08f62e185c518de21e41188263013a14042818271000e08f41258c0d0f9d098e2e185c518de02742e385a904c609a4260817d0a0200a42818271000e220c17f877d17ee182c2b080b505361a0c48c8b0110f509a62e185c50a96317a131c5c30b8a31bc2d587a5087a1e8405e80bb06521a8c64f85e884970b2400385c70052170c2e28c6f013a16a4252804f0496098c3d283ad00720ca45ed8c850bd1098e02782c905fe0834151864d02fa061c32e84c10fda14642f7424b8b8e00a42e185c518de16a42a689c509821e94003817d05fe0a8a122c2c904ae061c216803a847b02742e285c318de08c4280878b0efa199c00342318b8a170c2d484bb097e152c2a68229802631c2113c391072e0d5c1b241458ac6092c2ca406f80de1ffa077c14501dd087e16482fa82b70b240ad421d857e0f7210cc2c505c9042e1ea810a84270b2c11441f384b207ca106c2c913d506be15e826a82a30c3c0a8419d86d208620c9c2cf1495051e15e8952816f067415040a38b520724040803e80df01bc05187c30efe051c05b884505aa007c44f8877009e08340d786c30ce6084c0388192842701bc3bf80b7108a21dc00f889f0146051c16a87c308060ef41b380070812225a106c87709c213d41de8367112d06be20083ff0795064e138889716fa224205bc147059e22243bf80a30f8621dc02788190592216c1e7874f080610041ff80cb088e1b4c367862d123a18ec07382a5078e0f2c05880b7035e13cc35a839a828f01bc0358192814701bc13185bf0efe075c15b82d3108a007c015889e80df064c037877f05920af43e18b65103101be2dc806f0146222443b820d0efd028e44f87c30efe00ac4228879032501be44d8147000e10042f5860b0146225c3bf8877111208343e18b6900de206419480cb04621e8c323800c841b100c20083ff009e13b41bc4147828e001a0c9c5bb1121051e0a381930dbd051e0a3889a83271a842018401088222220a3cac7028e1e8c0a7877e828f2b1c0a3884502b21dfa0a3c329189e2a0444440a38326028c00f88cb077a051c46483bb11a9051e04e85850b7622fc1388073069a14e40a385e0840701cc1a641f98822117424a41938146007c003878f1766221c2dd88bf032607644f841f1830e1b320ecc01f02b202740f887b303e623240ec87f10a9a2dec2f0845708d60c042c7826101ae1f4a0f9cb2b0a0211ac23284351352163a0ecc0b502b2007c30b8c0715421aa43e981d90c5e2d94135882883e302745e2846f0fe22cac2f088c90a32185c197419385e60c244fd8c4f0f6505e662485e50a7a31e2051cc510146037c2ab411d868e0ed206fc5c50b8631bc0bc40a3800e215408e802903261ddc04f860b1092080c42480df013e1ddc42180a312522f6c339832b062a087a0c9c0df013e21543bb879b016a053c0c988431092204c5ed80a3062a18b44e387bc823b001c06f88550eee0474146881304021e6c05a8193813e2124051862d1805047610081f903e60b5c3cd811d0fb608f419081f0823b1ddc05a811d000e037c04f8855108621245ed80a30c66332414d8073032507e604f8855000e210c42485e117b60e2a0f9c00710aa037c3bb8423109208040f984290bc107ce3cd80b508f2053c41f80cb1026027c11e884301462f6c319831500761ef208ec11d05fa0c4c01482010f35047617987db03e604746208556823b11bc11e85e881cb039401f808d023907ce3ed82f30f361e6417f8c1d041a07c623281f88327))) (q (ReplayFast.packedGroup 6 0xd6c0338795029e27fa050c60303ee17fa025c019101613bc2528005048e007440183b900961a5c37a84cb0ab2162405087b704ea337c53487f28143200c00e801910160b4c06e807f0fe6032c062814301420e52062c0cb018a11cc0508602818b18a45a440b986ba180c04ac135072901fe0c98a3d04ed012e40183b9003a0064405865f14ae1edc1698bb90fe606741218193147a09dc08d8482800b007400c880b082a00143db887901d6201c2718095003a21e440380eb0032202c27184150ff21cec37f87030d4223dc34e880316a60ee4471804b078a071c265822d07522c4424540058032202c20a804f000a1c0c03f869d16a6200a002c005100e006440584f5003a105404ac0b9012a203205cc523017102562f585c1048216442ac82a107aa0f842328b7b0aaa0c9c63e407f800a201c00c880b09ea0074385867300fe025440680c508ca11ac15082b514d5031602781d712ce31f419380c3020e062c43781db056e2fc40d68359012e0acc09f8482812b00145e4407f8b822e6a002c04f0032202c27a81d7082a007400287030d3a295c1e683b7074e01fc048c127007901fe00c880b000a1c0c34e8a5700d30ee44014005803a00644058803077a00144068611105e15640078b1f0fe60b3c4b0827712d6090a002c3bd1006013c00c880b09ea075c20a801d0b8200142c8855912c21fcc58f800f80e609c40a44005972231a42e083bd1006006440584150bd614644b38b7b100210d42148a6b0542323424c8c8f025215ec0b884bb000a003c1dc8b530b7a0a5c35c835914422bd200ec01910161fe439d87f701f206fc3db8195000e200c1de86170ffa13d40278415003a201c037806916a6203434e85c103d901be27a807304e205240f58559035a263c4ba406982b2105402784f507722d4c36a83db0d861a7423d847511ca1c0c20d85d50425007603f85c1173100663fe8019135a201c3b88007179601a200cc771039a1fdc40185bd056e025401582d502da001c09081590ffa13b41dc804f003a00640c4401d809e056430a82e101921b0c2e688e515ee097a00cc7f70c2a05640158095024213b41dc804f041e01bc2b985590ff2054439d8019003a11cc04885a7081e2aac1e540918fee091c05f836b0c0230ec2e685cb15ee29ac4ef810b0322201a00ec04f077213b40ac80410daa18b4339840f1756169c00e824703c101be2ce8091081e070c4cc86d48033013c1dc84ed02b2185406281b109961bdc37a86730cbe1b9c0ee806f079207e40c18018818b09bc06281b509a1083e3fc81510a862f2a0c4cb3101d10316062861f00dd032603d84170386295436a406f819208f4126806e82a3013c1dc84ed02b218542e980c312e6054412986a913de277c336869d03120b8403741cd859e1fcc3b88a4d0f6e200c213812082db20340b6800700d21ff20b6c259100d01a604a80690f6d025652680f90fed01a640685c100d21fdc0b6809508d628020b6c1d7024217042f58b7b10062c7c3f98c5b14d101a60eb8121009e13cc2c2880d0b8217ac39d8159037e073404a846516f629b428c854710060bcc0618b1f0772094c618818b0cd219ac338866d139e099c47b86790cbe1aa406481b50996083c170837d00d205b204ac14114d501fe3db84f3037e056440581950c2e025403f41cd803e203c625846b05e6259c2a285511016030c30b81cc857f0c6406142ab8c2e259c63e851905e60dfc0cf42a7803e1a3a0d3c0bf034d099660e80c284ab1edc3b884d90ff9090628c85270bc608ee19380c2846b0b341d2880f16c62352103c84d117a00e43d540cf8c3e033c11e41a588ee17c20a0c57302822bea0c7c18f01ca210c2378329034623a20c7c0e5031d037e07280df031f001c4218329031d037e07281a503ae037c5d041a58efa210c3e082bd073e205a08ac5c31815037e15b83bd065225ec2df85c50b8611bc2f480df0a8a1e04164866481bf0ca408a80bb017a25ec2e1846f034617a42aa827501be08ea072c0c301ca001c19487770fee027c2dd884d014e01ac42483b9048a2d8c3de40e5800e0a9c072818f95b2313c08a80bb17ea0ef454280de82f7274412a40e5854e039408ac46f034617a40c7897a81cb0a9c673800708de02ec0d185e912f6170c2e28265002615141de80df0b76045445240df88de25ec2f485c30b8a004c2a283fb0b5a16a40d1813319ce03ac1a681a50b7a090410380df02f608d40724241872e0e3c120838284cb02ec05e8264854f1fdc2ab846f03450a862fe85ff06ba120a145c4610c9504ee229813b090505060a085fe8457032c15241a3804e17920aac28f18c904360398149069a0e14287830c81871f5435787e10faa1dbc06187db05161ed400f809d0fe2001c08687ed03e61032090c3c100e20ef40aa410d809e0b2c0ac8ad709ea01fc385870311ca264c10940c38faa030c20640c7868e04e2061c8790faa0a9c15087930f6a1f5c061876f016a001c3ee87e1009e0834323864d11e208cc31d80c700e604343f684f5082a26e41e683b7074e0e1425f410d804e2bac21a8338818f013c16184a509da06dc42e89b308720484115817d030206340d18131176e298451240c38ede02d416180070fba1cdc27082710a021f840db87ed009e083421c86470c9a031c06188f10466) (q (ReplayFast.packedGroup 6 0x220c270878b07722dc40a78b6b037a06ec00d80e10c3e03c405780990da6235a070c26b01de08f206bc0150f5e0d1c3c588a91016051c49a81af000d00561ba880b0b72231c0c7897b002a171456e405780ae030a04bc027194500561948c010bc6170c2e2801480b308840614031804e2f5a001c1030eda035c07082cf14d20f04035878b0f0e03d43be80970222170c2e387810eea0f943c78a6909c20dd4003872d0ef2072c00187830ed611e401889cd018500c630584150a4e0c0c0748b0f0dfe1c2c384855d0aca1a6c33e86e7006201640734111800e035c07082cf07821e2c53480970f1e182c3be8415020601ac07a878709c20dd43b6872d0ef20904001876b0f0606ac23c8775161e15742b281110186095c18180e90dfe1c2c38087090d3619f437686e7006201640ef80e682230c9c0b181e6812f170404b835912c20ba415682b305222af2070c0d70eee007c3c780e10f161dc41b98bd481c31ddc3b880e1003e02743c780d702061db4003877d021a1dac2dd846f0f0e0224039827118d232641de868d055207aa086c41509ea098430b815304321aac356865d0dce25d40cf85590a3217f42f084730921038606b806b17a9035e070877701ae06cc5eb410b8b82025c4b0801900660cfa070c01f0f1e038406bc1030f162fa43c3802702161ddc06b877d02061db4275800704c2185c06d82f3082a009c3c18771058a0434199836b172a0aac01986ab0bfa19742ac882e821b0ee4648855911e5042e3be878b000e1e0c5ed878f003a2582081c2d117d903d6519877081d3149c4f440e7882a098c53982690cc22d245c3815c81c707a41c740e184b22f5a06fcac50185036e0d181150395035e00f878e81ab150c06140d196e60d42064c2d70eee0ae400f83350f1e09643c5800702b61df406883bd0186032435b84e90d4a0d0418240d18a9a28b406b8b7b18dd032600f878f04b21e2c061825b055611bc0e5832d022903163d080b990f602d40a782bd08f2032c41f40a584b6301c0dc876a8143232400f809e812722fc00f884c81230664061407f8efa13d43c5407b8f4213d43d740798026002400883a080d306bc05a863080cf16ec00b4061921600a202ec5b9002d015e013894e809700ac3b640178ffa0014407801f0fee012c405801701d61edc1e08771009e01c453487f3056e001c1de83af100611e4065805704162a5407380e9015a050c0a78795031e32a440686070272242c19980290636036c1c940578096202c002880f003e1fdc00b807114d21fcc1e087711006032c00384790ffa03ac3db804f056e030c02b80e90c8e23c43508919132e254c0148a7b054a203406885591631015e061804b1016005c4018007000a203c00f87f707821dc40388a690fe60adc0a1814f0f2a085c5814017800e200c3fe8005101e11e424587fd0096202c002880f003e1fdc3b8805d0a0a1edc58f87f3059e0ee40278057100e13943fc873b0da61b3c32d86730c7618fc17083c911c6132c1d583a9035a06c411685670f7e1fd400b824704fa0a1c03c82730b36030c0f48b29024604f42db886f0566038412582690b5a203406f83910c3617843ca82f301ea115c0a78110802f0014407801f0fee1ff43b8804b1016017428287b7163e1fcc02b88070d9e18fc47183b909ca132c2ac82cf002e013c31d83cb081e0f241d387110e4a1b4c31685a300c2038c05685b7101a14d42a286cb14d501860a18489195a0e5202ec771000e200c025880b000a203c00f87f714d21fcc02b88070ffa139423c8b1f0196257c3db8b390ab20b4c14181ad0b4a30fc4c1842080af0014407804b1016007c3fb8a4d0ee2200c002880f003e1fdc025880b03662fc43db80070fe61ff458f83bd07760d8440687f50c0e242a025c04b000d005e06087f9035a06c40da82b105660a4414781e90de601ec00b826e80971dc4002880f00c61ff43058415003e1fdc3fc8803043611e402587f3059e01ac2df80eb100e13843db804f00ae20340018795029e124c36f86eb123218b4339822f0bea03a458a833301820acc0d6813103ba060c13740038006063a02bc005101e007c3fb821b00961fcc16781ce8097200c002880f00c6182c065890b005200144078585053a007c3fb8803077a086c23c80eb0042201c54a87fd000a203c00f87f701d61edc02780e9029e1e541008b98804309c4086400f8ab2003a002c771000e00143fe401d859e0d6412185fb0032120c1f08225163a257415680a501a900661ac8075027e040c4da4005803a006440580050096201c43c87b704ae030c034879500061fcc12a8067003a01a43ca8005048e0064405804b100e21e43db82571266030c00187f304aa0b0415a83830726289c0cb835d02de01842a7841f0126015c010805c80d30064405804b100e007400288790f6e095c0618b91101a184402784f5082a053c14584610dc60f6c34e83b7079a0e9c03488790121012e0028247003a00644058415094a13bc02580eb0f6e095c061807f0ab20b0415a80a10f2a02e440685c1064e17946258a7881731844291828b15221632050cce7064a32a41c1839305ba289c0cb835d00ae05bc0308a430aa501fe02580678032202c002801d01d61edc12b80c3009e091c40183bd03a216f403f80b90fe62fc406580a10666) (ReplayFast.packedGroup 6 0x5c1678007056e014c038805110f6004c04b81ba80e3012c029801105a60ef42808041002e0b3c003800500e60c440048013018a221a029c011077a010400b82cf000e0adc00285850f1e014c1dd8bd880a71e0c3be81b7050208c405581ba8097012c1e14051819606bc49a8962809700441678041002e001c0258773102e16e40098827024603dc621404b8082005c003800500ce1e1c45f88a510fe02d42dc804f0026030c02588bc8083004400b82d3059e001c00287d30eda1ee4020850100ba1f4429f83f110020ca40148791068e053c05a80d280970624014404180220b4c1af403990521f4c58f888680670174018c1630fa1004602e800700ce00444d688bc8023019c47780330b0a004404f80390082048c018853f15b61e1c01fc03f10fd00c62f080270062005c103801310fd010603388ef00661614008809f08d611944d68787040e21fc64b85c3028e00fe00b8013830e004a019c9ad0f95004e0a78313043d00460028375135a0a9c049400981220542002c009002600cc1de8005022e01c417681210292081446f80a2800b0014019801100a22f62019c011000a2f645b485850012027c00282510096004c0148011006616e42c28009013e2da40908253030e001c0ac8ae3110a013c27689df03c219a433888ab0d42197c1dc83cb090e122a019cb690b0a002404f800504a2012c09080130022001c019850101aa16e444288ab009e00fc5d586470c9a23dc31d8b06807f050428080d500a602a405680b50f62226421e8c6f0766172c07e837b0b6a055405f803f096608242d3808501dd00ce00280110381004e008801303820012009c0070b0a002404f80130b9a01f41b1860108e608e45b48011135a140415b802b000a00cc12981870b722214455804f09da0ee40f08673008100ce1b182390b9a056430088ff0aee0354029815503a63224060813f0066026c21e83a70b722214455804f09da0ee41e840518b0a002404f8011157203e4028407d80221614004809f002603e455c812100a3012c0d3816280272f94008c5eb03e600145ea85850012027c0098029040217ac0f9807d08460f84028800505e606242e0800702b203e409081bf143a00ac0408363051a317400886008103065c10f88e880fb1614004809f00fa02042a2800a80a31614004809f0b8231f42f18c4b08ca14d4005401380a22da42c28009013e000c0df804b000a050404085850012027c0708253024217ac0f988e909da061c02781e10ce616ec45283b90b82004c19981a10c0102062f58b7b04da002a009c0e111d216ec276804f114a0ee4009405185ae17042c28009013e17ac0f983bd000a2334028811700e20cec0408121040a07241b6405180a200ac5ea40518b7606c2009c2f5030e094c0f086690cd619b435088db0d52332c1be80d90889004602880ec8013001400985c100120042009c009002629343e0401382de004c08b8009059e205c0db80050ab217ac43d817f0d2a18fc273810b03e600420bfc2b704561df20b7c1b30009004e00285ff001206cc1c481a319ba00462dc8884801300142dd81b3059e0b4c0d6810b0a0206f40dc80090a82169c1f681ce801316ec085850103660b4c0e58573002616a42e58ca103860024008827b01aa12ea009c1cb0ae616ec085850103660b4c0e3817f0012004400985b104f612ec25f816f01a9071e0d982cf05a616ec08581b9037a071c0e6844f039f259c0dd41cd859e0b4c0dc838919ba06ea0e3c1bd03660b3c16985bb0216071c0dc41cb83660b3c16981ad0b76042c0dc81bd0a02167c0e3c53f0375070e2d485cb19420024008816f04f612fa0dec5bb021606cc16985eb03e62e9a0d6c1b305a60b3c2dd838d037206b466e8ba7037716e40b141ad835a1f2a0dcc3bd051106ce2dd89ad0215068e08585bb0009042e52687cb03462f2c45e833b021606c643f81ad90421e1c58f88a482170cec167810b14d1068e0d18a4d0f95069e2dc800483470d6441081d70f0e22940908b1f10fd05061f08140834311cc02041418b92050200ec62d04190066121801d003209da0cec611046d066e00a87ce8017004c0054131831e04c20ccc3b70d7226e2005c0110012002a0b1c82702c61e320cbc7a1032b043c3b5400b80161c320b1c8ab163e221207bc5c302c5030e16180cb14a1011602280f6812f025c0614193834e030a083c20b020d039610580e4831f082c0c74137841604da0bac1750185064623e80c28317326c061417982f2030a07bc0f7018500b601680c2831329ec0614105820a030a0c1c2f90185020e04180c282e3089c061416f841608a205bc0b7018505b651c80c282c7058c06140a98152030a0aec2dd0185054610880c2828f09e4061413d873a030a012c025018504e668180c2826b15a40614131978a030a02ac055018504a64a780c28047008c061412786ca030a091ca75018502fe05f80c2823707fc06141118a7a030a081c53b0185019603280c281eb0cac06140ef8446030a074c54f0185039e2a880c281c3151c06140dd8a9a030a06bc321018502be0cd80c281330684061401b864a030a00ac01510a2028407c878a802b0054014880b06ea07f440083f4802b00544128b6510d10056454827f07b221b43b080150f5e035c4648879000e16fc07580dd1176)))) (q (q (ReplayFast.packedGroup 6 0x1054064877501a20294355865d001e067a005c01f0032052c008800b18d2022464c400b82960044634876d01b6002c28185df0531007e16281d70032052c00880050f16000c03f87730082012a00cc007003e0064022401f8032056400f8011005a0094163802b00a232ec354866d030e28144744019805a007c008801908de0b1c015802504a6061c011815900a2263405681d706ea259c63480890016108c36584af076612d459e85bf06f60b52028c02d003211bc0ac82c7003e0044015802504a6008c30b820112ce00a402880ff1596108c4418185115202b44e086cb104a12bc1d9837b1679014600c802d08de007c00889670c2e007c008802d004a0144002810680a30f4c0164019858e007c008802b005a009400480b50032004c30b8034808b001428b4035800a220a016c5b90382008c163801f002200ac4558005118e098444283bd000e1054027806f0426275c5a940258b820006000801f16f600942dd815b14c1009606e8025058e007c008802b0002119401183750b76020c53080f50012017c354862f000e083443f4025800211942f080dd17a90006000800b01ce0922000c02d004a002401181110052007c008800702a6000430b85e100e20b1c01581d7000a220c10f817d0ef60c34647842f09320204646837b02ad0006004801f0022001c0008bd500061dcc002878b06ea03243b6810d0ef900060028111000e000402284570bc1000600f8011058e00ac088850900460a1448d8181031a1a9435486ab0d3623dc317865d05b20b6c10681ef01e2220c17884eb006a215c00080f30826093a022c01f00220b1c015815300460ccc3008473008a220c4918212808b0cdc106402d81ae00b4005811104c900b62358190804b00940c140238046014a012c13500a1008e011830900120c2c17a830705e60bdc2f1811101ce002c2348c7c80470c24004830706ea285c02a830b05e6024c022870f00ca079401188990236009403a806d01f62654173811903520dc2012c30b06ea0c1c1848009142e015404982f3008a1c3c0118899023601940308113032600b460f4023860e0c240048375142e015418582f301260114387806502ba047c097809b010e023c046802300c20162011c0550126011438781e500ca044c08d82e305be2bbc0488023004901661848009060e0dd450b805506160bcc04980450e1e057404d808d00ca047c097811300b2064c05088c68137015404980450e1e019408f815d025e026a016c09900590286185830900120c1c1ba8a1700aa024c17980450e1e02bc6598099117a05f40ae81431156137c003888504c20b1c204843b087e2cda04dc37502c9011614a8044812702f405d870e812304f40b68168801f164c274800e811702d40728008810b02d401d408398fa024a040c103031501f60028c5480f711a40044071800a1e2a030c083015e0162029c01f0021011609c8044805f30343e04021910a2f6c4554011901e00bc00882bd0f1d004640785b9119616ec45f80270022178440785b9119611bc0048c7b000e014c2dd88bf005e10d43c788ad191e05f40344011901e16e446585bb117e001c002802f053a14e4443878f077a004401085030405014e40785bb117e16e446582f30072014c0ba83090011008640788790042215417981d8804b02f401240518222002a00dc01b001100e61838313031e0022017c965005e1f4c5b28828805f00bc0038039000a067446488cb0c2e215411d81788073001c02880090072001446486110262232a01cc375000a056c050402f805e00e4030878f101e0c1c00288c9058a221c02784f503e20564003406192ca203c00489f100a703d4013846f01bd00e6017880f001227c442a8329189d00be01789ed119600e442a823b00a31e3c00288c9101e07144434039805e0bcc00288c9101e0b1413080390f1e05340038301110d00e640788cb11aa115c00288c904c2203c01385e10f1e03740c38c4c805f203c4f889650043009c2f2811518f500660a98aa08023001445683bd00720082004c0050012001c04580108013001c3d080090f2200443b58019032e1e6c165802e8023005c008806b19a500663b5801100121e440028019021d01060db818700b60874334833311ee291c648401180820b3c00882b7000e00be3b5879b002e0a7403387ab00a200243c880050f5e084c354869d0cda18bc0ac861704c21e743d0807b009e10245d589b913de059c5d480b1025610fc0174051802e0bcc50783ef09e204a2020c3c300820044004804b84e201cc1de8311070a0bbc0f5803d020205dc0b940418f4200240ca8790802300243c887b3003e1e6c16781970f66007c3cd82cf002e334c0048005077a0082004c3c310f21e6c00f87b301f21daa002c5850012027c00f8005002e16e42dd88cb03e6024a004c05d002e012c0848375001216142dd820680130044167801700960cc45e6804b0662005c00289f10012005c025833117f9002600882d3077a012c198850100820b3c00382b708f201740b1807306c20c440f58149070a00a400481770ab204dc1a3812d0e5217e2025c04100220b4c1678007056e001402583bd00a21dac3cb87b3032e1e9c1dd87b106c2181c0304051809600440208017059e001c0288773102e16e40098097104d014602580110082) (q (ReplayFast.packedGroup 5 0x1c039805d104e006444287d1068e0102012c05301d6020403982bf00560c441d0802500f1014e029808f00790226040807301060224030c3bd07090076013806100b2179a004c8830336004c4054001803a005c0008008811f0264004408d812e0022044c0b70011021e08a8008804f009c004408590f20022039c0730011020e1868008810309c4004403d807a002203fc1f5001101f6496800880eb31bc004406996ca0022033cacb00110196081800880bf12fc004405581d20022029c3b30011012e25e800880830d5408e804f033100fe06680ce803701040294019800a231a008c041002100260338008801f006c16780648013201c0e08009109a201c00c8786801300fc02a800505a6003c18b8069020e001c45280090bb6012c410887f17b601ac036848300ea0efa025c8070012001c3c38059029e02d401f82d3114a0c5c15e80cb167e21fa004c03f05a622940038317001e0024410823517b621fa004c8a5000e1e1c40382bd001220dc02580c70139012e003878700aa001403481070bca312422b80610096325a004c0070f0e00fc16988a500aa0014034810706ea201c00485c700be0fdc05a814f192e07ec288833307220e3c05982e680a70144029403f800e1f2c03480550f0e146403e807f007e016203ec07d0f9501fe3e580051176095c40387870592287401f80610bca0274305807e80d308ec034401180a20042034c05501ee039c3ec8c9680ab1e1c02a85c30bc2115c2f18059000e012e43f814f100e02d400288bb01ee170c1f081c5082a1f2c1698317114a2f6c2df804b167e0af4410806b08e6304436f848c8097229406080cb1042012c03582b30906078c04a4055900e01a464b805508d617a42f0823b013a001445d878710fe07143e582d3062e085400340698b8a195a032c17100d2019409380e280ff21fc038c41502f501b6025805280bf018402f85e480d7012c0084057855e28ba02ac05900aa17a2004c13300110076629800980da1ef43bb8843009e027c3fb8557014e001c0358849082a0ee45a982450d86015c00e800880df01842f2406d80da16fc0538cec80db140c676400981ea0022034c15f001101960b0800880c311bc004405f8646002202cc3290011015623880088023180400840538bfe0042028c3530021012e1ac8010808b172c00840418b9a0042016c2bd00d100ae1498104802b00540ab40258ba223e2011c2c90109007e002819c801f001400a400b800a0fd2000c00100322f62000c019029600442e080010032052c0088007000a008c1ba801f0336096c30b800b07c22dec28c877d0eda09440018773077a) (ReplayFast.packedGroup 4 0x5c3be887b08f216e40108069005e095c48f8b010a321ca4011801c80130114002878b0016002401e4045803e005c04680470017002c00b4041803e005c0028cf5002a1584305805300ae01341898bdb082a13a43c1885f00c602d401b88db008a010414d4057803e001400a80170b72008402ac02700b201ba029c01f000a005400b85b9011a0082026c0b90ef9011e2dc8020807f007c1dc818709d20aec0db8a6700a6016c5278047009a19a40b5803e80a7007c1a18563162d012e03b801e806f007c274860b0d761b843808723003e15840d284150bde00dc2ca81450a5a147c12e8acd04d229cc0928b48808b007c37f870b11ee246431684cd0be60a7c006404183aa17ba01ec02700b217942f1807b00cd008e3198022805706d41374025827608fc173401f8002007c013808100e6021401283bd070a0c440f5807d00ad007e00b8001004a007c5ec4025810229a200fc001010201cc00f83bd01d60e140a4831103d6012c02f807d0a1e05dc03a804505d5007e0008017004a00ac0758bef0b7200040758519000e007c00b80190fa2061c12b888509ea01c2015c08100e6020c03080eb000100960408001000e007c039808900aa0194075802b004a01fc2e8803d00f20e1200fc01f0c160062015c029002e00040758bef0102))) (q (ReplayFast.packedGroup 3 0xf5a002c01f001e01740058085002e001400a8031011a006c3bc872d0efa1e0c3b98415007e00a418e80108037061c18981c5102e00b443d400f8016021400b87c10f8e1ee43b68bf1029e02d4025400b800e007c02e800b0036003c00e801700aa1e3445583b90489002e0058884803702143e8802700b217940438c4900f61992007c01f001e023404280328023007c004800500a2006c0128010803b005c2dc803d0031002600480068017009c02c85e5010e312403d8c5e8013007c00b837500820114004800b17b61e0c42f8063006e236c2dc8021011600e4034829b030e00ba005c01f0012182c2b080450082) (q (ReplayFast.packedGroup 2 0x4c001400f803e00643c688ab082a013c5bb820c801b007c002800914d21384167805d0016021400b80350efa215c442887b17ee02d404681ab007200ec0c380290d061a2c34482a302d6193c119804300920034015805a801300240028a6909c2017404287d10f821f1c013806b00da11cc2ac801f0772) (ReplayFast.packedGroup 0 0x1000e0024002805d0016005c006800f011a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h58 h90 h106 h108 h123 h124 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u107 := (R u124 (R u108 (R u106 Z2252 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2261 106) 108) 124)
  have u100 := (R u124 (R u108 (R u106 Z2263 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2265 106) 108) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4024 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1067,(R u37 (R u7 Z1971 7) 37),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u7 Z341 7),(R Z4109 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1225,Z2424,Z3545⟩,⟨Z632,Z1507,(R u124 Z2684 124),Z3827⟩,⟨Z866,Z1629,Z2856,(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1123,(R (R Z2059 u100 100) u112 112),Z3324⟩,⟨⟨(R u65 Z422 65),Z4131,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1363 u25 25) u59 59),(R u121 Z2532 121),Z3610⟩,⟨Z704,Z1535,Z2760,Z3881⟩,⟨Z909,(R u101 (R u65 Z1698 65) 101),Z2908,(R Z3968 u100 100)⟩⟩,⟨⟨⟨Z141,Z4066,Z141,Z141⟩,(R u71 Z1172 71),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3413⟩,⟨⟨Z493,Z4158,Z493,Z493⟩,Z1400,(R Z2592 u122 122),Z3658⟩,⟨(R u71 Z751 71),Z1563,Z2791,Z3906⟩,⟨Z944,Z1825,(R u121 Z3132 121),(R Z3987 u100 100)⟩⟩,⟨⟨⟨Z287,(R Z4088 u107 107),Z287,Z287⟩,Z1200,Z2345,Z3472⟩,⟨Z567,Z1489,Z2647,Z3759⟩,⟨Z798,Z1591,Z2811,Z3931⟩,⟨Z996,(R u101 Z1901 101),(R (R Z3205 u122 122) u128 128),(R Z4005 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4029 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1997 71) 101),Z3268⟩,⟨⟨(R u71 Z366 71),(R Z4116 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1231,Z2455,Z3568⟩,⟨Z652,Z1512,Z2700,Z3831⟩,⟨Z876,Z1633,Z2868,(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4049,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,(R u108 (R u106 Z2144 106) 108),Z3333⟩,⟨⟨(R u65 Z431 65),(R Z4143 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1369,(R u58 Z2561 58),Z3616⟩,⟨(R u7 Z722 7),Z1542,Z2767,Z3886⟩,⟨(R Z915 u90 90),Z1724,(R u121 Z2939 121),(R Z3973 u112 112)⟩⟩,⟨⟨⟨Z158,(R Z4071 u107 107),Z158,Z158⟩,Z1184,Z2276,Z3433⟩,⟨⟨Z500,Z4164,Z500,Z500⟩,Z1408,Z2613,Z3666⟩,⟨Z765,Z1569,Z2795,Z3913⟩,⟨Z950,(R Z1842 u44 44),(R u121 Z3142 121),(R Z3992 u112 112)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4092,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1209,Z2365,Z3508⟩,⟨(R Z571 u44 44),Z1495,Z2653,Z3763⟩,⟨(R u1 Z823 1),Z1597,Z2821,Z3938⟩,⟨Z1020,(R u37 Z1912 37),(R (R Z3210 u122 122) u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1101,Z2022,Z3278⟩,⟨⟨(R u71 Z370 71),Z4120,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1277 121),Z2459,Z3574⟩,⟨Z675,Z1516,(R u101 Z2736 101),Z3866⟩,⟨Z880,(R Z1655 u128 128),Z2882,Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1151,(R u106 Z2150 106),Z3351⟩,⟨⟨Z443,(R Z4148 u112 112),Z443,Z443⟩,(R Z1391 u123 123),Z2574,Z3620⟩,⟨(R u71 Z736 71),(R Z1552 u90 90),Z2772,Z3897⟩,⟨Z921,(R u106 Z1756 106),(R u121 Z2943 121),Z3978⟩⟩,⟨⟨⟨Z164,Z4075,Z164,Z164⟩,Z1191,(R u101 Z2311 101),Z3439⟩,⟨Z519,(R u124 Z1429 124),(R Z2619 u59 59),Z3722⟩,⟨Z773,Z1582,Z2799,Z3919⟩,⟨Z964,(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121),Z3997⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4099,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1215,Z2375,Z3514⟩,⟨Z605,Z1499,Z2660,Z3787⟩,⟨(R u65 Z845 65),Z1604,Z2833,(R (R Z3942 u76 76) u90 90)⟩,⟨Z1025,(R u101 Z1936 101),(R (R Z3232 u59 59) u61 61),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1107,Z2030,(R Z3285 u60 60)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4125,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1305,(R u121 Z2519 121),Z3579⟩,⟨Z699,Z1528,Z2753,Z3875⟩,⟨Z897,Z1659,Z2886,Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4060,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),(R u108 (R u106 Z2158 106) 108),Z3386⟩,⟨⟨(R Z465 u42 42),Z4153,(R Z465 u42 42),(R Z465 u42 42)⟩,Z1395,Z2586,Z3652⟩,⟨(R u71 Z745 71),Z1558,Z2784,Z3902⟩,⟨Z928,Z1773,(R u58 (R u57 Z2953 57) 58),Z3982⟩⟩,⟨⟨⟨Z261,(R Z4080 u100 100),Z261,Z261⟩,Z1196,Z2332,Z3452⟩,⟨Z547,(R (R Z1469 u25 25) u61 61),(R Z2642 u123 123),Z3753⟩,⟨Z777,Z1586,Z2806,(R Z3925 u112 112)⟩,⟨Z992,(R u101 Z1895 101),Z3192,Z4001⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4104 u100 100),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1221,Z2388,Z3528⟩,⟨Z626,Z1503,(R u124 Z2675 124),Z3823⟩,⟨(R u65 Z856 65),Z1609,Z2843,(R Z3946 u76 76)⟩,⟨(R Z1046 u5 5),(R u101 Z1940 101),(R (R Z3237 u59 59) u61 61),(R Z4020 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4026 u90 90) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1070 u69 69),(R u37 (R u7 Z1973 7) 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u71 Z362 71),(R Z4110 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1226,(R (R Z2430 u107 107) u112 112),Z3563⟩,⟨Z635,Z1508,(R u124 Z2688 124),Z3828⟩,⟨Z868,Z1630,Z2858,(R (R Z3952 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1125,(R u121 (R u106 Z2096 106) 121),Z3325⟩,⟨⟨(R u65 Z424 65),(R (R Z4140 u107 107) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1364 u25 25) u59 59),Z2537,Z3613⟩,⟨Z705,Z1536,Z2764,Z3882⟩,⟨(R Z911 u90 90),(R u101 (R u65 Z1703 65) 101),(R Z2909 u128 128),Z3969⟩⟩,⟨⟨⟨Z155,(R Z4067 u100 100),Z155,Z155⟩,(R u71 Z1174 71),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3415⟩,⟨⟨Z496,Z4160,Z496,Z496⟩,Z1402,(R Z2593 u122 122),Z3660⟩,⟨Z758,Z1564,Z2792,Z3908⟩,⟨Z945,Z1837,(R u121 Z3136 121),Z3988⟩⟩,⟨⟨⟨Z289,(R Z4089 u112 112),Z289,Z289⟩,Z1201,(R Z2354 u42 42),Z3477⟩,⟨(R Z568 u44 44),Z1490,Z2648,Z3760⟩,⟨(R (R Z806 u76 76) u112 112),Z1592,Z2813,Z3932⟩,⟨Z1003,(R u101 (R Z1904 u69 69) 101),(R (R Z3206 u122 122) u128 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u101 (R u71 Z1999 71) 101),Z3272⟩,⟨⟨(R u71 Z367 71),(R Z4117 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1233,(R Z2456 u44 44),Z3569⟩,⟨Z657,Z1513,(R u37 Z2703 37),Z3832⟩,⟨Z877,Z1638,Z2872,(R Z3956 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4050,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1137 7),(R u108 (R u106 Z2145 106) 108),Z3335⟩,⟨⟨Z436,(R Z4145 u107 107),Z436,Z436⟩,Z1372,(R Z2564 u49 49),Z3617⟩,⟨(R u7 Z723 7),Z1546,Z2768,Z3892⟩,⟨(R Z916 u90 90),Z1728,(R u121 Z2940 121),Z3974⟩⟩,⟨⟨⟨Z159,(R Z4072 u112 112),Z159,Z159⟩,Z1186,(R u37 Z2291 37),Z3434⟩,⟨⟨Z503,Z4167,Z503,Z503⟩,Z1411,(R (R Z2615 u49 49) u59 59),Z3716⟩,⟨Z768,Z1579,Z2796,Z3914⟩,⟨Z952,(R Z1843 u44 44),(R u121 Z3143 121),Z3993⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4094,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1210,(R u106 Z2372 106),Z3509⟩,⟨(R Z572 u44 44),Z1496,Z2654,Z3764⟩,⟨(R (R Z833 u25 25) u49 49),Z1598,Z2824,(R Z3939 u76 76)⟩,⟨Z1021,(R u101 Z1932 101),Z3211,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4035,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1102,Z2025,Z3279⟩,⟨⟨Z386,Z4121,Z386,Z386⟩,(R u121 Z1279 121),(R Z2460 u44 44),Z3575⟩,⟨Z678,Z1517,(R u101 Z2740 101),Z3868⟩,⟨Z882,(R Z1656 u128 128),Z2883,Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4057 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1158 71),(R u106 Z2152 106),Z3382⟩,⟨⟨Z451,(R Z4149 u112 112),Z451,Z451⟩,(R Z1392 u123 123),Z2577,Z3635⟩,⟨(R u71 Z739 71),Z1553,Z2780,Z3898⟩,⟨Z922,(R u106 Z1758 106),(R u121 Z2944 121),Z3979⟩⟩,⟨⟨⟨Z179,Z4077,Z179,Z179⟩,Z1193,(R u101 Z2317 101),Z3443⟩,⟨Z531,(R u124 Z1438 124),Z2624,Z3724⟩,⟨Z774,Z1583,Z2800,Z3920⟩,⟨Z966,(R u101 Z1890 101),Z3158,Z3998⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4100,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1217,Z2382,Z3515⟩,⟨Z609,Z1500,Z2663,Z3789⟩,⟨(R u65 Z847 65),Z1605,Z2834,(R Z3943 u76 76)⟩,⟨Z1028,(R u101 Z1937 101),(R (R Z3233 u59 59) u61 61),(R Z4017 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1109,Z2031,Z3319⟩,⟨⟨(R u65 Z415 65),Z4128,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1309 u25 25),(R u121 Z2523 121),Z3589⟩,⟨Z701,Z1529,Z2754,Z3878⟩,⟨Z902,(R u37 (R u1 Z1666 1) 37),Z2898,Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4061,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),(R u106 Z2161 106),Z3388⟩,⟨⟨(R u106 Z473 106),Z4154,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1396,(R Z2588 u122 122),Z3653⟩,⟨(R u71 Z746 71),Z1559,Z2786,(R Z3903 u90 90)⟩,⟨Z932,Z1791,(R u58 (R u57 Z2955 57) 58),Z3983⟩⟩,⟨⟨⟨Z263,Z4081,Z263,Z263⟩,Z1197,Z2333,Z3458⟩,⟨Z551,(R (R Z1470 u25 25) u61 61),(R Z2644 u123 123),Z3756⟩,⟨Z778,Z1588,Z2807,(R Z3926 u112 112)⟩,⟨Z993,(R u101 Z1896 101),Z3193,Z4002⟩⟩,⟨⟨⟨Z334,(R (R Z4106 u100 100) u107 107),Z334,Z334⟩,Z1222,Z2389,Z3531⟩,⟨Z628,Z1504,Z2677,Z3824⟩,⟨Z859,Z1616,Z2847,(R Z3947 u76 76)⟩,⟨Z1051,(R u101 Z1941 101),Z3251,(R Z4021 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4027 u90 90) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1974 7) 37),(R Z3263 u123 123)⟩,⟨⟨(R u71 Z364 71),(R Z4112 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1227,Z2437,Z3564⟩,⟨(R Z647 u69 69),Z1509,(R u124 Z2691 124),Z3829⟩,⟨Z869,Z1631,Z2859,(R (R Z3953 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4046,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1126,(R u121 (R u106 Z2100 106) 121),Z3327⟩,⟨⟨(R u65 Z427 65),(R Z4141 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1365 u25 25) u59 59),Z2541,Z3614⟩,⟨(R u7 Z713 7),Z1540,Z2765,Z3883⟩,⟨(R Z912 u90 90),(R u101 (R u65 Z1704 65) 101),(R Z2910 u128 128),Z3970⟩⟩,⟨⟨⟨Z156,Z4068,Z156,Z156⟩,(R u71 Z1175 71),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3424⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,Z1405,Z2594,Z3663⟩,⟨Z762,Z1565,Z2793,Z3910⟩,⟨Z947,(R Z1839 u44 44),(R u121 Z3137 121),Z3989⟩⟩,⟨⟨⟨Z290,(R Z4090 u112 112),Z290,Z290⟩,Z1202,(R u106 Z2361 106),Z3503⟩,⟨(R Z569 u44 44),Z1493,Z2650,Z3761⟩,⟨(R (R Z809 u76 76) u112 112),Z1594,Z2815,Z3935⟩,⟨Z1018,Z1905,(R (R Z3207 u122 122) u128 128),(R Z4009 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1089,(R u101 (R u71 Z2000 71) 101),Z3273⟩,⟨⟨(R u71 Z368 71),(R Z4118 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1274 121),(R Z2457 u44 44),Z3570⟩,⟨Z664,Z1514,(R u37 Z2716 37),Z3854⟩,⟨Z878,Z1643,Z2880,(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z87,Z4052,Z87,Z87⟩,(R u7 Z1148 7),(R u108 (R u106 Z2147 106) 108),Z3339⟩,⟨⟨Z440,(R Z4146 u107 107),Z440,Z440⟩,(R Z1389 u123 123),Z2568,Z3618⟩,⟨Z728,(R Z1547 u90 90),Z2769,(R Z3895 u76 76)⟩,⟨Z917,(R Z1737 u42 42),(R u121 Z2941 121),Z3975⟩⟩,⟨⟨⟨Z160,Z4073,Z160,Z160⟩,Z1187,(R u101 Z2304 101),Z3436⟩,⟨Z509,Z1425,(R (R Z2616 u49 49) u59 59),Z3719⟩,⟨Z770,Z1580,Z2797,(R Z3916 u100 100)⟩,⟨Z958,(R Z1844 u44 44),(R u121 Z3144 121),Z3994⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4095,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1212,(R u106 Z2373 106),Z3510⟩,⟨Z599,Z1497,Z2657,Z3776⟩,⟨(R u65 Z840 65),Z1600,Z2829,(R Z3940 u76 76)⟩,⟨Z1022,(R u101 Z1933 101),Z3221,Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1103,Z2028,Z3280⟩,⟨⟨(R u1 Z389 1),Z4123,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1280 121),(R Z2461 u44 44),Z3577⟩,⟨Z679,Z1518,(R u101 Z2742 101),Z3873⟩,⟨Z891,(R Z1657 u128 128),Z2884,(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4058 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1161 71),(R u108 (R u106 Z2154 106) 108),Z3384⟩,⟨⟨Z452,(R Z4151 u112 112),Z452,Z452⟩,(R Z1393 u123 123),Z2579,Z3641⟩,⟨(R u71 Z740 71),Z1554,Z2781,Z3900⟩,⟨Z924,(R Z1761 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3980⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4078,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1194,Z2325,Z3445⟩,⟨(R (R Z541 u76 76) u107 107),(R (R Z1441 u76 76) u90 90),Z2627,Z3746⟩,⟨Z775,Z1584,Z2802,(R Z3923 u107 107)⟩,⟨Z969,(R u101 Z1891 101),Z3178,(R Z3999 u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4102,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1219,Z2383,Z3524⟩,⟨Z618,Z1501,Z2666,Z3791⟩,⟨(R u65 Z849 65),Z1606,Z2837,(R Z3944 u76 76)⟩,⟨Z1030,(R u101 Z1938 101),(R (R Z3234 u59 59) u61 61),(R Z4018 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4042 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1115,Z2053,Z3321⟩,⟨⟨(R u65 Z418 65),Z4129,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1341,(R u121 Z2525 121),Z3591⟩,⟨Z702,Z1530,Z2755,Z3879⟩,⟨Z903,(R u37 (R u1 Z1672 1) 37),(R Z2906 u128 128),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4063,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1169 71),(R (R u106 Z2168 106) u122 122),Z3390⟩,⟨⟨(R u106 Z484 106),Z4156,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1397,(R Z2589 u122 122),Z3654⟩,⟨(R u71 Z748 71),Z1560,Z2788,(R Z3904 u90 90)⟩,⟨Z935,(R (R Z1813 u100 100) u107 107),(R u124 (R u108 Z3098 108) 124),Z3984⟩⟩,⟨⟨⟨Z284,Z4083,Z284,Z284⟩,Z1198,Z2343,Z3463⟩,⟨Z554,Z1475,(R Z2645 u123 123),Z3757⟩,⟨Z779,Z1589,Z2808,Z3928⟩,⟨Z994,(R u101 Z1898 101),Z3194,Z4003⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z4107 u100 100) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1223,Z2392,Z3534⟩,⟨Z629,Z1505,(R u124 Z2678 124),Z3825⟩,⟨Z864,Z1627,Z2850,(R (R Z3948 u76 76) u100 100)⟩,⟨Z1054,Z1957,(R (R Z3258 u123 123) u128 128),(R (R Z4022 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4028 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1988 71) 101),Z3267⟩,⟨⟨(R u71 Z365 71),(R Z4113 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1228,Z2443,Z3566⟩,⟨(R Z651 u69 69),Z1511,(R Z2696 u100 100),Z3830⟩,⟨Z875,Z1632,Z2863,(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1127,(R u121 Z2109 121),Z3328⟩,⟨⟨(R u65 Z430 65),(R Z4142 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1366 u59 59),Z2560,Z3615⟩,⟨(R u7 Z716 7),Z1541,Z2766,Z3885⟩,⟨(R Z914 u90 90),Z1712,(R Z2911 u128 128),(R Z3972 u107 107)⟩⟩,⟨⟨⟨Z157,Z4069,Z157,Z157⟩,Z1182,(R (R Z2195 u44 44) u59 59),Z3432⟩,⟨⟨Z499,Z4163,Z499,Z499⟩,Z1406,Z2601,Z3665⟩,⟨Z764,Z1566,Z2794,Z3912⟩,⟨Z948,(R Z1840 u44 44),(R u121 Z3138 121),(R Z3991 u107 107)⟩⟩,⟨⟨⟨Z293,Z4091,Z293,Z293⟩,Z1205,(R u106 Z2362 106),Z3506⟩,⟨(R Z570 u44 44),Z1494,Z2651,Z3762⟩,⟨(R u1 Z814 1),Z1595,Z2817,Z3936⟩,⟨Z1019,(R u37 Z1907 37),(R Z3209 u122 122),(R Z4010 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4033 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1098,Z2011,Z3274⟩,⟨⟨(R u71 Z369 71),(R Z4119 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1276 121),(R Z2458 u44 44),Z3572⟩,⟨Z671,Z1515,(R u101 Z2729 101),Z3861⟩,⟨Z879,(R Z1654 u128 128),Z2881,(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4053 u100 100),Z88,Z88⟩,(R u7 Z1149 7),(R u106 Z2148 106),Z3341⟩,⟨⟨Z441,(R Z4147 u112 112),Z441,Z441⟩,(R Z1390 u123 123),Z2573,Z3619⟩,⟨(R u71 Z733 71),(R Z1548 u90 90),Z2771,(R Z3896 u76 76)⟩,⟨Z919,(R u106 Z1755 106),(R u121 Z2942 121),Z3976⟩⟩,⟨⟨⟨Z161,Z4074,Z161,Z161⟩,Z1189,(R u101 Z2310 101),Z3437⟩,⟨Z512,(R u124 Z1427 124),(R (R Z2618 u49 49) u59 59),Z3721⟩,⟨Z771,Z1581,Z2798,Z3917⟩,⟨Z961,(R u37 Z1873 37),(R u121 Z3149 121),Z3995⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4096,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1213,(R u106 Z2374 106),Z3512⟩,⟨Z602,Z1498,Z2659,Z3784⟩,⟨(R u65 Z843 65),Z1603,Z2830,(R Z3941 u76 76)⟩,⟨Z1023,(R u101 Z1934 101),Z3231,Z4015⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4038 u100 100),Z35,Z35⟩,Z1106,Z2029,Z3284⟩,⟨⟨(R u1 Z398 1),Z4124,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1282 u90 90),(R u121 Z2516 121),Z3578⟩,⟨Z682,Z1519,Z2748,Z3874⟩,⟨Z894,(R Z1658 u128 128),Z2885,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4059,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1163 71),(R u108 (R u106 Z2156 106) 108),Z3385⟩,⟨⟨Z454,(R Z4152 u112 112),Z454,Z454⟩,Z1394,Z2580,Z3651⟩,⟨(R u71 Z742 71),Z1557,Z2783,Z3901⟩,⟨Z926,Z1765,(R u58 (R u57 Z2951 57) 58),(R Z3981 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4079 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1195,Z2329,Z3446⟩,⟨(R (R Z544 u76 76) u107 107),Z1447,(R Z2641 u123 123),Z3752⟩,⟨Z776,Z1585,Z2803,(R Z3924 u107 107)⟩,⟨Z970,(R u101 Z1892 101),(R Z3182 u61 61),Z4000⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4103 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1220,Z2385,Z3527⟩,⟨(R Z621 u5 5),Z1502,Z2674,Z3792⟩,⟨(R u65 Z851 65),Z1608,Z2841,(R Z3945 u76 76)⟩,⟨Z1032,(R u101 Z1939 101),(R Z3236 u59 59),(R Z4019 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4043 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1121,(R (R Z2058 u100 100) u112 112),Z3322⟩,⟨⟨(R u65 Z421 65),Z4130,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1358,(R u121 Z2529 121),Z3596⟩,⟨Z703,Z1534,Z2757,Z3880⟩,⟨Z906,(R u101 (R u65 Z1692 65) 101),(R Z2907 u128 128),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4064,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),Z2188,Z3410⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4157,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1399,(R Z2591 u122 122),Z3656⟩,⟨(R u71 Z749 71),Z1562,Z2790,Z3905⟩,⟨Z940,(R Z1814 u100 100),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z3986⟩⟩,⟨⟨⟨Z285,(R Z4087 u107 107),Z285,Z285⟩,Z1199,Z2344,Z3467⟩,⟨Z563,Z1487,(R Z2646 u123 123),Z3758⟩,⟨Z787,Z1590,Z2810,Z3930⟩,⟨Z995,(R u101 Z1899 101),Z3204,Z4004⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4108 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1224,Z2408,Z3540⟩,⟨Z631,Z1506,(R u124 Z2682 124),Z3826⟩,⟨Z865,Z1628,Z2855,(R Z3949 u76 76)⟩,⟨Z1058,(R u37 (R u7 Z1962 7) 37),(R (R Z3259 u123 123) u128 128),(R Z4023 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
