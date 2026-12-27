import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2482640 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 116559507521576) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 132506252353737) (lf 141303419347121)) (node (node (lf 46732801187861) (lf 2064508) (lf 46732801187861) (lf 46732801187861)) (lf 106114751733905) (lf 123709890928845) (lf 68727732019293)) (node (lf 10537312397) (lf 833265998702641304) (lf 130307497435301) (lf 3195173)) (node (lf 95119098552483) (lf 9371806279240076607646) (lf 1941613) (lf 3359091))) (node (node (node (lf 92918464454789) (lf 126455380754476) (lf 92918464454789) (lf 92918464454789)) (lf 8707655931444491223180) (lf 121510330785989) (lf 2007251)) (node (node (lf 7822230220957683957892) (lf 126458870415456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550856883) (lf 192420978090014) (lf 14093884496544365527102)) (node (lf 14966595743) (lf 12953493677) (lf 128108608413863) (lf 3375413)) (node (lf 6641602578041397330052) (lf 9445602264933327044768) (lf 139104396091597) (lf 3416479))) (node (node (node (lf 918820095555379332) (lf 109963377180726) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 122059885166742) (lf 16443547861)) (node (lf 88520954929301) (lf 12416622741) (lf 6510338081) (lf 141304358904033)) (node (lf 87046200935750735069642768) (lf 35738356244527) (lf 7047274569) (lf 3375425)) (node (lf 127005338427555) (lf 114912455614661) (lf 69826438291503) (lf 105563317338136))) (node (node (node (lf 11879456905) (lf 138550948364346) (lf 11879456905) (lf 11879456905)) (lf 35737416572945) (lf 16846135515) (lf 974953)) (node (lf 102814874558611) (lf 9076653869361651925158) (lf 15504023779) (lf 3383707)) (node (lf 8265006124671624773776) (lf 140200686117051) (lf 132506789388489) (lf 3375461)) (node (lf 92919941079177) (lf 15906513101) (lf 1974385) (lf 1277980)))) (node (node (node (node (lf 9463472261) (lf 131952670539816) (lf 9463472261) (lf 9463472261)) (lf 129204361715875) (lf 1008921229187940496) (lf 9445818464107210014896)) (node (node (lf 117108525670547) (lf 125357748158536) (lf 117108525670547) (lf 117108525670547)) (lf 7084346957107568115856) (lf 123709890863261) (lf 1711436586065690716)) (node (lf 1302559) (lf 12819325099) (lf 9003056068993060733092) (lf 3309863)) (node (lf 125905692565667) (lf 175926223028256) (lf 68726792429613) (lf 3252619))) (node (node (node (lf 110512261111941) (lf 102266661453876) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 134704470204565) (lf 2023635)) (node (node (lf 100615582834835) (lf 131956697071716) (lf 100615582834835) (lf 100615582834835)) (lf 12550824083) (lf 123710025195679) (lf 141304358887615)) (node (lf 12819095703) (lf 16980123821) (lf 9076870068535266394278) (lf 3506485)) (node (lf 56628003282983) (lf 125908377215173) (lf 139104127590573) (lf 3359103))) (node (node (node (lf 1302673) (lf 126456051843126) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 1108007568218308758) (lf 1040503)) (node (lf 101715631349911) (lf 1499191) (lf 141302345490653) (lf 141304224686273)) (node (lf 123705863954585) (lf 35738356211743) (lf 7047258185) (lf 3522881)) (node (lf 1035923583082487970) (lf 1044949476249747652) (lf 140203907735787) (lf 123155503644696))) (node (node (node (lf 14027202705) (lf 116561118134336) (lf 14027202705) (lf 14027202705)) (lf 97318524526761) (lf 14967070875) (lf 8389615675)) (node (lf 981871590655615122) (lf 9076653868811560468630) (lf 15504007331) (lf 3244303)) (node (lf 11476983971) (lf 140200686117039) (lf 1080992019110461640) (lf 3539301)) (node (lf 128105521160359) (lf 15906611405) (lf 62129722695729) (lf 125354795368476)))) (node (node (node (node (lf 10000375941) (lf 100067101294636) (lf 10000375941) (lf 10000375941)) (lf 1053944579064430763) (lf 14698586323) (lf 9445818463007429755056)) (node (node (lf 117108525703317) (lf 139651399532616) (lf 117108525703317) (lf 117108525703317)) (lf 3691421747) (lf 139103053652125) (lf 16980599005)) (node (lf 6375612447) (lf 12953542813) (lf 61029942616103) (lf 3522857)) (node (lf 125905692598437) (lf 12953575609) (lf 139104396091627) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 116560312827956) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 1098995421161226388) (lf 2056371)) (node (node (lf 12282175639) (lf 138553901154406) (lf 12282175639) (lf 12282175639)) (lf 169328347856916) (lf 17114587355) (lf 9445881521099734106302)) (node (lf 1318945) (lf 16980025501) (lf 9076870067985174806694) (lf 3424567)) (node (lf 1324114369164197927) (lf 125908377182341) (lf 8855504637150434525356) (lf 3473791))) (node (node (node (lf 1187857) (lf 105565599039546) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 5704851481) (lf 8523800631)) (node (lf 6789122479188201341064) (lf 11437512780695877238806) (lf 123709890896033) (lf 1157564758318907584)) (node (lf 123705863938201) (lf 69823216705591) (lf 62129453998121) (lf 3424597)) (node (lf 26940786663461) (lf 1044949476249747592) (lf 140203907735727) (lf 138548666662936))) (node (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 68725987057693) (lf 16980599003)) (node (lf 18143888236565) (lf 106115288719529) (lf 59930430971941) (lf 3162391)) (node (lf 15235113123) (lf 140200551866551) (lf 15906726115) (lf 3309933)) (node (lf 6789194545579406164104) (lf 1712209) (lf 13577312605488242360368) (lf 139648446742556)))) (node (node (node (node (lf 13221798021) (lf 109962706092076) (lf 13221798021) (lf 13221798021)) (lf 11879686315) (lf 14698569875) (lf 203417839386674)) (node (node (lf 117108525670533) (lf 131955623329876) (lf 117108525670533) (lf 117108525670533)) (lf 12282405043) (lf 9298167940976811278492) (lf 2089087)) (node (lf 6375858207) (lf 16980074677) (lf 13208400242012188368934) (lf 3244337)) (node (lf 99517413499013) (lf 141300197744825) (lf 139104127639725) (lf 3187075))) (node (node (node (lf 147336437301261) (lf 138550545711156) (lf 147336437301261) (lf 147336437301261)) (lf 12819243183) (lf 16577716423) (lf 9224480056518695862450)) (node (node (lf 1253401) (lf 139654889193596) (lf 1253401) (lf 1253401)) (lf 12416622771) (lf 1144037465621479582) (lf 9408965512754617893054)) (node (lf 35736342732817) (lf 1135009372759752860) (lf 57731273498665) (lf 3391803)) (node (lf 100617059377319) (lf 15503794375) (lf 1957999) (lf 94568200896536))) (node (node (node (lf 5436088337) (lf 123157785346106) (lf 5436088337) (lf 5436088337)) (lf 62125695672361) (lf 598041) (lf 17114783927)) (node (lf 828750302635278472) (lf 105015642841239) (lf 1153045214564941984) (lf 3449251)) (node (lf 123705863905425) (lf 96114251522628260181950494) (lf 128108608659625) (lf 3318163)) (node (lf 10920940892388331929636) (lf 1925339) (lf 140203773452463) (lf 98966515908636))) (node (node (node (lf 7748434236364146507923) (lf 1835104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833321) (lf 123709890977949) (lf 17114816699)) (node (lf 10537361557) (lf 106115288703129) (lf 195720049893412) (lf 3522845)) (node (lf 55528357437477) (lf 140200551833759) (lf 16846282987) (lf 3408241)) (node (lf 8560118009301034123400) (lf 114912724066449) (lf 132507192107217) (lf 102265856147496))))) (node (node (node (node (node (lf 1335429) (lf 123156577386536) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 123709085524113) (lf 132507057660081)) (node (node (lf 86321931657363) (lf 2080894) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 139103322218709) (lf 1711436586065690716)) (node (lf 14832345237) (lf 1531963) (lf 9003074085041039229124) (lf 3309861)) (node (lf 99517145063587) (lf 1581121) (lf 68727060930661) (lf 3391859))) (node (node (node (lf 110510650499205) (lf 131952938975276) (lf 110510650499205) (lf 110510650499205)) (lf 3288719403) (lf 121510330785941) (lf 2007219)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 12282388643) (lf 192422991355934) (lf 14093884494345342271550)) (node (lf 10671579287) (lf 12953493661) (lf 127008828350631) (lf 3391797)) (node (lf 8412526040113556504708) (lf 117111747322053) (lf 139104396091565) (lf 3441021))) (node (node (node (lf 918828892453707908) (lf 116560447045686) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 135254830104726) (lf 16443547829)) (node (lf 84122774184073) (lf 16443187381) (lf 6510321697) (lf 141304358904001)) (node (lf 88521357631641) (lf 35738356244511) (lf 7047274537) (lf 3408193)) (node (lf 127005875298467) (lf 128106595147973) (lf 1648379043718676526) (lf 1245208))) (node (node (node (lf 14026940553) (lf 139650460008506) (lf 14026940553) (lf 14026940553)) (lf 62126769446953) (lf 14832853147) (lf 25233899624)) (node (lf 102815008776339) (lf 9076653869361651925142) (lf 15772459235) (lf 3178765)) (node (lf 11208532131) (lf 106115691372719) (lf 132506789388457) (lf 3391845)) (node (lf 128104447402149) (lf 14832738501) (lf 62129856946281) (lf 109961632350236)))) (node (node (node (node (lf 10000343173) (lf 138549740404776) (lf 10000343173) (lf 10000343173)) (lf 129205167022243) (lf 1080978823225868432) (lf 8892402629997261095088)) (node (node (lf 117110136283283) (lf 126457259802696) (lf 117110136283283) (lf 117110136283283)) (lf 8855234388183685070992) (lf 139103322218653) (lf 208915598770268)) (node (lf 2214846491) (lf 9224227823600260169882) (lf 9003074083391570215076) (lf 3326247)) (node (lf 125906229436579) (lf 1441187619047604256) (lf 1639378441600868396) (lf 3375481))) (node (node (node (lf 92919001391241) (lf 105565196386356) (lf 92919001391241) (lf 92919001391241)) (lf 3154468903) (lf 1098999269653364932) (lf 2023603)) (node (node (lf 10268893331) (lf 138553766936676) (lf 10268893331) (lf 10268893331)) (lf 6863008549520194945170) (lf 17114603743) (lf 140204578693311)) (node (lf 14966579351) (lf 16980123805) (lf 8781695141208057757862) (lf 3522869)) (node (lf 56628540153895) (lf 117111478853765) (lf 130307497500845) (lf 3383707))) (node (node (node (lf 1433745) (lf 131953610063926) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 794709) (lf 974951)) (node (lf 88520954912905) (lf 11437260579116744491030) (lf 123710025212065) (lf 141304224555201)) (node (lf 123708011454623) (lf 69823350956087) (lf 7047258153) (lf 3547567)) (node (lf 1035927981531660455) (lf 936859236700815496) (lf 132507192090799) (lf 125354526933016))) (node (node (node (lf 7674638256168252833928) (lf 125357211287616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 9224371956933029675162) (lf 8523833403)) (node (lf 981886983952629915) (lf 106115288719541) (lf 15772442787) (lf 3260687)) (node (lf 12013854883) (lf 140200686117023) (lf 1049465172316979368) (lf 3359079)) (node (lf 101716705222821) (lf 14832738445) (lf 13577312605488510992464) (lf 126454307012636)))) (node (node (node (node (lf 13221601413) (lf 102266124582956) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 14295916691) (lf 1007735)) (node (node (lf 99516071190661) (lf 123159530176596) (lf 99516071190661) (lf 99516071190661)) (lf 3959857203) (lf 9298167940976811344076) (lf 16980549853)) (node (lf 6375596059) (lf 16980123835) (lf 1612353545167503463) (lf 3195179)) (node (lf 99517145063557) (lf 12953575601) (lf 132507057873069) (lf 3473785))) (node (node (node (lf 756688309946753156) (lf 125356405981236) (lf 756688309946753156) (lf 756688309946753156)) (lf 7449600047) (lf 9003002017000365523092) (lf 1859795)) (node (node (lf 12282159251) (lf 139653412798566) (lf 12282159251) (lf 12282159251)) (lf 1387137825643986964) (lf 14967070879) (lf 9445881521099733975230)) (node (lf 35736342749213) (lf 16979959965) (lf 1908841) (lf 3473719)) (node (lf 96218610196643) (lf 954875284611965060) (lf 9298240007368015970476) (lf 3539327))) (node (node (node (lf 3288473613) (lf 1523770) (lf 3288473613) (lf 3288473613)) (lf 62126769446959) (lf 696345) (lf 7986798647)) (node (lf 720660063086346376) (lf 11437512784544503480342) (lf 141302345474209) (lf 3318163)) (node (lf 123705863938193) (lf 69823216705583) (lf 7047028777) (lf 3490133)) (node (lf 57727112241189) (lf 1044949476249731208) (lf 140203773485287) (lf 139648178307096))) (node (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 68725718556701) (lf 16980598971)) (node (lf 51129505521685) (lf 106115288719513) (lf 195720318353509) (lf 3227927)) (node (lf 8338730055520019054755) (lf 140200551866543) (lf 16846266603) (lf 3285391)) (node (lf 8560118009301034123428) (lf 62128917192777) (lf 13577312604388730732592) (lf 94569274638376)))) (node (node (node (node (lf 1122313) (lf 116559775957036) (lf 1122313) (lf 1122313)) (lf 11611234445) (lf 1744981) (lf 2023669)) (node (node (lf 117110136348821) (lf 138552693194836) (lf 117110136348821) (lf 117110136348821)) (lf 12550840499) (lf 9298154428528259072156) (lf 14093884496544902529118)) (node (lf 10805829787) (lf 12550774941) (lf 1612353545167495206) (lf 3260721)) (node (lf 125906229502117) (lf 12953526449) (lf 139104396091621) (lf 3219847))) (node (node (node (lf 95117487743109) (lf 102266795671606) (lf 95117487743109) (lf 95117487743109)) (lf 16040468655) (lf 14966907031) (lf 16980549861)) (node (lf 1677910037) (lf 12148170917) (lf 1843297) (lf 141304359002353)) (node (lf 53330676293661) (lf 1135012671294636188) (lf 7584161895) (lf 3522875)) (node (lf 127005338443943) (lf 15436677319) (lf 69826572574823) (lf 98966247473176))) (node (node (node (lf 5436219409) (lf 125356808634426) (lf 5436219409) (lf 5436219409)) (lf 35737416605713) (lf 1549291054011318296) (lf 2023655)) (node (lf 828750302635262088) (lf 100617327796375) (lf 9445746397716005126304) (lf 3482023)) (node (lf 123708011454617) (lf 106115691405495) (lf 132506789404873) (lf 3342687)) (node (lf 10920940892388331929608) (lf 15705260236) (lf 1080995317913796782) (lf 100066027552796))) (node (node (node (lf 1220629) (lf 1867876) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 139103053766869) (lf 16846250171)) (node (lf 14832345243) (lf 101716973658265) (lf 195720318328868) (lf 3178785)) (node (lf 55528894308389) (lf 7084410014100092207262) (lf 16040943787) (lf 3441009)) (node (lf 8560118009301034107016) (lf 132506252353741) (lf 132507192107185) (lf 105564391079976))))) (node (node (node (node (node (lf 1335443) (lf 125355600674856) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 132505178546321) (lf 132506789224625)) (node (node (lf 99516071190675) (lf 116561655005256) (lf 99516071190675) (lf 99516071190675)) (lf 132503030800529) (lf 123709890928797) (lf 208915598884972)) (node (lf 14832345229) (lf 11585104751532957909034) (lf 9003074085041039229092) (lf 3211559)) (node (lf 125905424130211) (lf 1441187619047604256) (lf 62129722662957) (lf 3424627))) (node (node (node (lf 92919001325701) (lf 138550008840236) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 117112149942421) (lf 2056439)) (node (node (lf 152834129723415) (lf 139653010145376) (lf 152834129723415) (lf 152834129723415)) (lf 12282388627) (lf 15101321435) (lf 141304358985951)) (node (lf 12819095707) (lf 16980123829) (lf 131407143297191) (lf 3424565)) (node (lf 1368103) (lf 125907840344261) (lf 132507057627309) (lf 3473789))) (node (node (node (lf 385055) (lf 123157516910646) (lf 385055) (lf 385055)) (lf 16040452263) (lf 135254024700054) (lf 16443416757)) (node (lf 101715094462613) (lf 12148056213) (lf 12986944728738600452128) (lf 141304358772929)) (node (lf 123705863954589) (lf 69823350956091) (lf 7584161893) (lf 3440961)) (node (lf 127005875364007) (lf 110514274869385) (lf 1648386740367253550) (lf 109961363914776))) (node (node (node (lf 11879587985) (lf 1572928) (lf 11879587985) (lf 11879587985)) (lf 62126769446929) (lf 14967070931) (lf 2056315)) (node (lf 120407194820755) (lf 9076626847213796245654) (lf 15369789603) (lf 3162383)) (node (lf 11476967587) (lf 106115691372703) (lf 128108474212521) (lf 3424613)) (node (lf 97318121824393) (lf 15906480325) (lf 62129856946225) (lf 116558702215196)))) (node (node (node (node (lf 11074084997) (lf 139649252048936) (lf 11074084997) (lf 11074084997)) (lf 837765199746654370) (lf 1080987069898653840) (lf 9445818464107209818288)) (node (node (lf 86321931657349) (lf 131954818023496) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827497320592) (lf 139103053717709) (lf 17249050875)) (node (lf 2214846487) (lf 12953542837) (lf 9003074085041038983332) (lf 3408169)) (node (lf 99517413531813) (lf 1441187619047604256) (lf 1639378441399468076) (lf 3408249))) (node (node (node (lf 110511187435657) (lf 1474612) (lf 110511187435657) (lf 110511187435657)) (lf 7449468971) (lf 990909030104334484) (lf 2056419)) (node (node (lf 100615985504407) (lf 139653278580836) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 15101321375) (lf 140203773386943)) (node (lf 14966841503) (lf 12148121757) (lf 9076843046387410583718) (lf 3359031)) (node (lf 56628540203047) (lf 125907571875973) (lf 139104127393965) (lf 3408255))) (node (node (node (lf 1433759) (lf 138550679928886) (lf 1433759) (lf 1433759)) (lf 35737416622125) (lf 6510256153) (lf 974903)) (node (lf 101715631349909) (lf 11437512784544503578662) (lf 141302345490593) (lf 141303419248833)) (node (lf 88521223381137) (lf 69823350956079) (lf 7584161865) (lf 3490121)) (node (lf 1035927981531652258) (lf 8560226109437932765320) (lf 140203907735783) (lf 126454038577176))) (node (node (node (lf 10134659219) (lf 126456722931776) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 1810525) (lf 17114833147)) (node (lf 981886983952621714) (lf 101717107974313) (lf 1053968771944571042) (lf 3293455)) (node (lf 15235080355) (lf 105015911309487) (lf 1080992019110232232) (lf 3457383)) (node (lf 97318121808009) (lf 15906480269) (lf 13577312605488510992432) (lf 131951865233436)))) (node (node (node (node (lf 11074183301) (lf 105564659515436) (lf 11074183301) (lf 11074183301)) (lf 59926672416811) (lf 1794259) (lf 974899)) (node (node (lf 117108257235077) (lf 125358553464916) (lf 117108257235077) (lf 117108257235077)) (lf 3959873587) (lf 8265136760400524181660) (lf 16980484317)) (node (lf 4228112407) (lf 12550840493) (lf 13208400242012188368934) (lf 3522861)) (node (lf 125906229469349) (lf 12953575585) (lf 139104127639781) (lf 3506553))) (node (node (node (lf 900803498022609028) (lf 126455917625396) (lf 900803498022609028) (lf 900803498022609028)) (lf 11879702699) (lf 1098999269653250196) (lf 1859763)) (node (node (lf 12282224791) (lf 138554572243056) (lf 12282224791) (lf 12282224791)) (lf 1387137825643986964) (lf 140202699612319) (lf 9445881521099197104318)) (node (lf 53330676293663) (lf 864793395117523100) (lf 62129454243941) (lf 3522871)) (node (lf 100616656707747) (lf 1026932878649892996) (lf 9298226494919463764140) (lf 85772107743256))) (node (node (node (lf 2214731785) (lf 109963645616186) (lf 2214731785) (lf 2214731785)) (lf 35737416605737) (lf 794697) (lf 17114783975)) (node (lf 828750302635278484) (lf 101717107859607) (lf 1153045214564942032) (lf 3350935)) (node (lf 123708011454621) (lf 69823216705567) (lf 132506789404901) (lf 3227993)) (node (lf 57727649128487) (lf 1794253) (lf 131407411994799) (lf 92369446043676))) (node (node (node (lf 12013723795) (lf 1638472) (lf 12013723795) (lf 12013723795)) (lf 106114751766697) (lf 123709890978005) (lf 17114816747)) (node (lf 10478164982626875817996) (lf 101717107875993) (lf 1603340847951945764) (lf 3293463)) (node (lf 1351717) (lf 140200551866527) (lf 15906726059) (lf 3309935)) (node (lf 8560081976655523119240) (lf 123709085556937) (lf 132507192107241) (lf 98967321215016)))) (node (node (node (node (lf 40134926082057) (lf 123156845821996) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 6241820693) (lf 2056437)) (node (node (lf 117110136283269) (lf 139652204838996) (lf 117110136283269) (lf 117110136283269)) (lf 12148170915) (lf 9298167940976408625308) (lf 14093884496544902529086)) (node (lf 10805829783) (lf 16980074669) (lf 131407277777095) (lf 3309873)) (node (lf 125905692565637) (lf 12953526433) (lf 132507057823949) (lf 3375485))) (node (node (node (lf 95118293082253) (lf 105565330604086) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 16577519767) (lf 16980549845)) (node (lf 2214797335) (lf 12148170901) (lf 6510338141) (lf 141304359002337)) (node (lf 53330676293657) (lf 1564735) (lf 62129454243913) (lf 3277119)) (node (lf 127005875314855) (lf 1646665) (lf 62129856897071) (lf 100065759117336))) (node (node (node (lf 10805715085) (lf 126456320278586) (lf 10805715085) (lf 10805715085)) (lf 62126769446957) (lf 14967087323) (lf 16577781943)) (node (lf 1269787) (lf 105015642742935) (lf 1153045214564843680) (lf 3514795)) (node (lf 123708011454609) (lf 106115691405487) (lf 132506789404841) (lf 3490145)) (node (lf 10920940892388331913224) (lf 14027432133) (lf 1144046262788374702) (lf 102265050841116))) (node (node (node (lf 29139004497941) (lf 1884262) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 121510733455517) (lf 16846119099)) (node (lf 10805813397) (lf 106115288604825) (lf 1603340847951945764) (lf 3277089)) (node (lf 55528894341157) (lf 9371810785588751483038) (lf 15772442795) (lf 3457393)) (node (lf 1400875) (lf 123709085556881) (lf 132507191877809) (lf 1376296))))) (node (node (node (node (node (lf 10872832132) (lf 126455112319016) (lf 10872832132) (lf 10872832132)) (lf 129205167038635) (lf 132506252353681) (lf 9445818464107210014928)) (node (node (lf 117108257235091) (lf 123158724870216) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607889) (lf 139103322218701) (lf 208915598884956)) (node (lf 8117288054694580748428) (lf 11585104751532957909018) (lf 8707908163813707907236) (lf 3227943)) (node (lf 99517413499043) (lf 175926223028272) (lf 68727060930605) (lf 3539315))) (node (node (node (lf 110511187370117) (lf 100067638165556) (lf 110511187370117) (lf 110511187370117)) (lf 4228259887) (lf 121510330671253) (lf 2023651)) (node (node (lf 87421443301523) (lf 126459138850916) (lf 87421443301523) (lf 87421443301523)) (lf 12550824099) (lf 140202833862875) (lf 141304358887647)) (node (lf 14966579355) (lf 12953428125) (lf 9076870068535266394310) (lf 3473717)) (node (lf 30239724216359) (lf 112713432342661) (lf 139104127590605) (lf 3539325))) (node (node (node (lf 148437157003280) (lf 125356540198966) (lf 148437157003280) (lf 148437157003280)) (lf 16040583343) (lf 135254830006422) (lf 2023543)) (node (lf 88520954929289) (lf 9002839869819446395028) (lf 123710025212113) (lf 141304224686305)) (node (lf 106113677910169) (lf 35738356211759) (lf 62129454227497) (lf 3473729)) (node (lf 819750800968704162) (lf 128106595131529) (lf 132507192090855) (lf 116558433779736))) (node (node (node (lf 14027071633) (lf 109964048269376) (lf 14027071633) (lf 14027071633)) (lf 91882494582086001678942224) (lf 16846151899) (lf 8523849851)) (node (lf 837756402579759250) (lf 9076653869361651826838) (lf 15772475619) (lf 3211535)) (node (lf 12013838499) (lf 140200686117047) (lf 132506789159081) (lf 3457381)) (node (lf 101716168335497) (lf 13758931085) (lf 62129856913457) (lf 123155772080156)))) (node (node (node (node (lf 13221568645) (lf 98967589650476) (lf 13221568645) (lf 13221568645)) (lf 1053937981860438178) (lf 1745107) (lf 9445818464106941382832)) (node (node (lf 99516339658901) (lf 138551887888456) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 139103053717661) (lf 16980599021)) (node (lf 4228128799) (lf 12953542829) (lf 1892455) (lf 3457321)) (node (lf 95119098552453) (lf 175926222913568) (lf 132507057873125) (lf 3424633))) (node (node (node (lf 110512261177481) (lf 109963242962996) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 1098999269653364884) (lf 2056403)) (node (node (lf 10671562903) (lf 131956831289446) (lf 10671562903) (lf 10671562903)) (lf 169328347856932) (lf 140202833862815) (lf 9445881521099734106334)) (node (lf 8191210140627843104918) (lf 16980025517) (lf 9076870068535266164902) (lf 3408183)) (node (lf 1324114368627277863) (lf 125908377247941) (lf 9298240007368016167084) (lf 3441023))) (node (node (node (lf 11678236816) (lf 139650191573046) (lf 11678236816) (lf 11678236816)) (lf 62125695688749) (lf 696393) (lf 8523800679)) (node (lf 101715094446217) (lf 11437512784544503578646) (lf 141302345474257) (lf 1157564759124213952)) (node (lf 106113677893785) (lf 69823350956063) (lf 7584161833) (lf 3391829)) (node (lf 1384489) (lf 1044945627757707400) (lf 132507192058031) (lf 131951596797976))) (node (node (node (lf 10403094675) (lf 131954281152576) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 68725987057749) (lf 16980599019)) (node (lf 1286173) (lf 101717107974297) (lf 1876069) (lf 3326223)) (node (lf 12013887651) (lf 105015911309471) (lf 16040960235) (lf 3195245)) (node (lf 128104984289417) (lf 8707854109071898083468) (lf 13577312605488510795824) (lf 138548935098396)))) (node (node (node (node (lf 13221666949) (lf 1409068) (lf 13221666949) (lf 13221666949)) (lf 11068262641749675245580) (lf 1728659) (lf 1007667)) (node (node (lf 117110136316053) (lf 126458065109076) (lf 117110136316053) (lf 117110136316053)) (lf 1378133375436881971) (lf 9298167940976811344028) (lf 9445872513900345131228)) (node (lf 6375596055) (lf 12550840477) (lf 1612353544764842022) (lf 3178801)) (node (lf 125905424130181) (lf 17248559295) (lf 130307900350637) (lf 3539321))) (node (node (node (lf 900812294115631236) (lf 131953475846196) (lf 900812294115631236) (lf 900812294115631236)) (lf 11879702695) (lf 14967005383) (lf 1728691)) (node (node (lf 819742003801809042) (lf 139654083887216) (lf 819742003801809042) (lf 819742003801809042)) (lf 169328347742228) (lf 17114587295) (lf 9445881518900173848766)) (node (lf 35736342732825) (lf 1135012671697289372) (lf 7047274597) (lf 3359035)) (node (lf 127004935774371) (lf 1026937276964839556) (lf 9298240007367613317292) (lf 92369177608216))) (node (node (node (lf 3288604689) (lf 116560715481146) (lf 3288604689) (lf 3288604689)) (lf 26941055115281) (lf 794649) (lf 2089207)) (node (lf 828746454143238280) (lf 105015642841255) (lf 1013431976714698912) (lf 3416479)) (node (lf 106113677861009) (lf 96111964126363120197550110) (lf 128108608659657) (lf 3293535)) (node (lf 10920688686960707141640) (lf 1925325) (lf 140203773485231) (lf 94568469331996))) (node (node (node (lf 12013756563) (lf 1736788) (lf 12013756563) (lf 12013756563)) (lf 97318390276241) (lf 139103322218715) (lf 17114816731)) (node (lf 10805813403) (lf 106115288703145) (lf 1603340847951945764) (lf 3326235)) (node (lf 29140078370853) (lf 140200551833775) (lf 16040943843) (lf 3342703)) (node (lf 8560118005452542083208) (lf 132505178579145) (lf 141303419363565) (lf 100066832859176)))) (node (node (node (node (lf 84122371432581) (lf 125355869110316) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 186923151433748) (lf 2007267)) (node (node (lf 6641530511650192507012) (lf 125359358771296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170899) (lf 1826911) (lf 14093884496544902398014)) (node (lf 12819112095) (lf 16980074653) (lf 131407277777063) (lf 3277107)) (node (lf 125906229436549) (lf 12953460897) (lf 132507057823917) (lf 3391869))) (node (node (node (lf 774704907479523460) (lf 1490998) (lf 774704907479523460) (lf 774704907479523460)) (lf 12819226795) (lf 135254830104774) (lf 16980549813)) (node (lf 2214797333) (lf 12416622757) (lf 53332690051105) (lf 141304359002305)) (node (lf 53330676293649) (lf 35738356244535) (lf 62129454243881) (lf 3350935)) (node (lf 100617059360931) (lf 1477237857751474184) (lf 69826572574767) (lf 102264782405656))) (node (node (node (lf 10805715081) (lf 131953878499386) (lf 10805715081) (lf 10805715081)) (lf 62125695672337) (lf 14832853203) (lf 2023607)) (node (lf 155035032076315) (lf 7010591510958326464662) (lf 1153045214430625952) (lf 3547567)) (node (lf 7084274890716363292816) (lf 106115691405471) (lf 128108608430249) (lf 3514795)) (node (lf 97318121824421) (lf 14832771277) (lf 1144045712696983726) (lf 105563585773596))) (node (node (node (lf 46732801155093) (lf 1966192) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833297) (lf 139103053766813) (lf 2072701)) (node (lf 14832378013) (lf 864792845495992488) (lf 134706081079493) (lf 3293473)) (node (lf 1315106069726691365) (lf 9371810785588483047582) (lf 9224444023324234498218) (lf 3482023)) (node (lf 163831125229611) (lf 132505178579089) (lf 132507057856689) (lf 109962437656616))))))
set_option maxRecDepth 524288 in
private def p2482640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29dc53887e6940319b45004a7794ee198a1e5c0110026034c21d83ca95070e8c2154a818db61d9c27a4a7f850e09cc0274a7d8b2229ee2d083da94ef29d43f886470c9619343f587db095629dc3da80b10886111c20783b90fca29e622787e294ef116422987e30fca0ee44a44a758c92198a539c0650476013a538ca7108ae1ed2538c6630c8e192c326844b08aa1fac3ed87e50fc6103c537c0b107721112536c293055d29ae36386c10fde199c3f84a698cce1a12533c7910f4529961dc89fb0c6614b2531c5bb0a7e2322351c12708d212e2350c6a30c261a82530c66b0609297e30a86170d3d297630b8a5b89f223d41574a598ba209c43074753848a08ec0fc47518dba0ad430b86870e53107c3d187910ea11b7639486dd0ea6107a52bc65106a20b3a52ac2910fed294e30b868694a312b40274a4f850607ea526c24303f1292e1d4850294930ee42244a4789ca1412522c195058d290e1b98375009d290625586570d6525661518958947f024451ec48f0c7a0d7e207842e86bb0d741af4a3b8a66198a4e2c9c501b109a6134804e842f1b843d4869e83ff07fc10b4a398c6610ba51bc66f0ce20f6a4fbc56513ed28d62458151135528ce4fe89de938b1fbc3f38401029228344e189c5009d28c64ba879c945f0da41b5804e945b07e40b181fa94570d6c1714a29836a0b92513c1b9009d289613c819103f5271613889c494470aa41538006944306140fb4a1f8956111a50cc64d1431287646a8662943713842814a198cc623544f04a178b52141250ac64b0772201a509c38f136e0ada508c5810c15283e2cd8504941b09e42d186109417063413c81fa941319641bc82e2940f0f941f18696940b06f40fb4a038cda1a5a500c5cd0d6127fe32a86b29387013c13881f903f609144e149fd8ece198c36d879293f70ee432d844493f3199c2c4868493ef0ea432089cf030a27d6003808713e7104c21849cf8c82273a483c9070a2d27c629d89ef8e920e3a4e1c4010c1614041e9428d8c8606544b582c7010a03644ca8237051a190c0ca896b1386001c284850502d20e942cd858f066e013c1ed811f0cfa0c2a4f6c6690d0d27ae29286b893d31dfc3d249e78c820ea428449e5836607d24f1c1b505460b924f0c2910565277e29b84f893bb0d9c32c86b093b70acc4ecc8f509f1275e0d9804e86bf0d7c02749d5837227464e8836305cf18ac17342398472274e08f804e93a30d8c16f48d984de06e40fc46f98db61c9a36fc6df0df11d8e46c8762939f0ea44e08508939b09bc02749cb8ef227263d08762938f061400349c583f607e40b181a28deb104421746d38da61bd24e1c6330c6a1394003808500f12706320863309ca26a421849bf8b3e09f420086cd0c2126f61dc83d09247195c22147498e92248c33149bb877214b240ac81504ea09e44374815902a0a0c41149b9832215940fa49b791a61d0a4dac08701ad1c4e3cd8712936714dc33149b188020f424d7c82f032a22224d6c53b0cc526ae20084de9353021c00349a7882601e24d2c7910ec9268e435815b113d26860ad80d8933f1ffc4448563111926763fd815b1005266e04b80d693330be417d87fa932f18fc322889a932b159417d819503ed264e141860e932316544aa46f18f321bc2481c33f1205263e31a8508931b0d4434f498b87b212624c4c8ff059d261e241842e930b243c1c7498392020e1a3aec75f0eb92606207844492ff0d2c1c4497d921a1de24bdc08b000d25e614f800692a7254c3d4495b8e92256c34f47358dbe1cd24bbc961058d25d63d587a892e71e443c749718826001a4b7c4e10ab214a24b6c3b112d70a7c4b4c29d000d259e0918073016d259622184410cb60eea4b1c137071d25860c5819f000d257e045809d000d257624f869a92b71b7c3d94959854a001a4abc40f08851cc63d787910e6125562d383da92a71eac3a04951891211e41ed494f82ee20624a6c2b112971b7c3954949881e10fa4a3c5810d0925160438413085d250e217842b010e005c00349418c86025c0498085000e139449ec509127a141249fc4730d0d24f61f283b29277056402749398a86222a49bc685126b1e043ce46d5808e1b543774933828e055c027493182ee0aba497c03d00d524b60be82ae925700ac3e2492982d20732493c78b0f031b843c08618924b052c0ae804e92471b7c3cb49218b3e066c282491f8b3e141248ec17b055d246e36c87a292330a4c158491788ea245624083da9227243c1c449118d0e243e3a1890d8f421e7a485c8fd0f15242620c8638920f1d84482c7ab0ed5240e329825503560e14480c2cd11ff1d0447ec7ab0e5923ee3c787910e8923e615788f789ea23d639388f38efe1d9a478c291056123be36f874891db11ec24683da91d7028c167474f8f421d3a474c477090e0f6a473c04900960dea472c78d0dae1d8c27948e387b2126a36cc6d90e492386334868491bf1a1446ec66311b71e7c46cc7a10f19235e23b83da91ab1e34469c7a10e451c5e02382670dca1e6438b48d18cea19dc1ed48cf82a6051402748cd8a6e152c44581bd0ffd232e0c18193000d23260d58514918f021400341ad835a16f428a48c5909214ec42548c3875210aa460c8c1114e14ec45448c18a8a14dc45748bf908e151442548bd84ba0e1a45dc183000d) (ReplayFast.packedGroup 6 0x112c43c450d8f461e443b284fa8a0f143430f8506969f00ac0274b4d8a9e198a24ec5610a05125e24e83d5092d2a4e0148a9296972d141584b498146110a5a3c28307412d163928a670d0d2d0e051849f08852d0632f8638967f15ec1074b3d8c76065c2824b3b840605ca59cc61b0c3e06ec2e78528966f0a1459ac02f03f12cce16e81f89663199c34f4b2f844a0b32596c1bd165700c40fc4b298caa17342934b278c4a186c592c5a10d2d275617889d4964711142238b21882a12e258fc669163b11c43434b0b9616110a58dc8ff07112c662b7860e962f05ec2a381dc962b06941744b1392b20b8a588c29105a12c3e17181e705d12c3623d846a961718dc17149d385ca0b8c12189d296130d940274b07867a0ba221ac645058e18dc218442d885a188421a4b058c4a0b82581c031029e036c5168b01811a020c0034aff8c2e1a2457ec76709e92bee01883ce95f30ee44e1852709ce0f6a387c291055d1be637c870e95ef1a144be85f295eb09ec135804e93d313cc3b3c9e90ecd2bce2c1868495e3022c4b046e78dce011a577c3dd0c211b6e36d876709f12bb647a82b495d718bc30e84df07ba10aa574c66d1105049e09380ec95cf1b6c3874ae5815601e2571c1bd05c12b863b184f495bf15542824add81660b9256dc64d109d2b6609b838895af02c42224ad581620b8a569c33d05c122ce32588b295a318b430e85650a092b3e05882f505c52b362ac850495970a0c3084ac9818e07c2563c0a9000d29de51b866f0c5e187453b4011874e00441f74ac5836a0b82561c3af0a152b060d28516957f18ec31684e311d21a5a55ec3ad0a112aee1498930819313842ac80c895732a240cb8ab783ee141428483e5001e0eca4e3c197138d24ee0a4893a956b02c41728ab381aa0364558c00b12b12abe05882e4955b138432d83b90aae14b2555c65303560b32552c25d0b0e2a92554c8d505612a9e2ac81f2954b19a419f8685121e0e1a551c1ab03b12a862578a7e953f1f9c54ec8d5055d2a6e1f4857507b52a66037846301d12a5e0ab828105fa0e821acc04706b21bac3b9873c952b236c3424a93832e07da548c12100ca013a547c19d151b062400349cf8c5e273a543c3af085529c627083a90aae14224e7c42b0cde19c44e2c3af07b51f9e5388533139e1f9c4e287e30aa615342a485410faa1fb43f487eb09c22a1c22784590fca1ed4320865b15122a340038185036e14142fb8528951b103c04380ab085e13242214a898c82065c1d88508950f29c44e287e30a821fac2a487e909c215343f685530faa273c3f38533150e0fec203844f08b21f943da840f0cb62a3429481bb15112a362e385cf07b6245c02784a502921362545c5cd0caa234425586ae950f29c44e287e30a821fac2a487e90a9a1fb42a987d5139e1f9c299844f08b21f943da840f0cb62a1c14282711513013c25680af08852a1e30786110b8e167448b83db094a1352535c5cd0caa183c53f836b095e1ada4ebc92509b5271653889cf00e11b862c8860680e31f9c29980710772196c37087ed08020f241e889c3138a0f6c2e384e70a4d27161d183a50fca1fa4229854b0f6a00c43ea49c3894a25fe20a843e8dc3196c1dc85330a8a153c3f487d509c214b40db81bb0cc21f9422987b500620f441e78403075a013c00384ad082e10fa330c40f129219041d4842b098e0f2227fc0ad009d13360988388887b0d2c1c3428d882210aa038c7eb0fce14ec3f684010a6e1fa42a187d50cc214cc54387e508a61ed401883d3074a0eb403886210c66105420b83db000e163c064c1850a0901c629987e7080200c41e983ad074a0f44543828d00e2186c31d864309fe1fbc3ec80c9093e12ac25684a508761fc4266849b0cce137c06c80d30d9a0bd403d87df0fb60d2c148869f05621ea43d587208193100422180a3016202bc3ed82910192137426b86c10d9a29ac23687f10fbe0d2c34382cf11fa1e72064c03102b203244e1428d8c4e1394271800707b602ac252844280e314cc3f3840100620f4c1d683a507a20a3421e800701561b8425684a508720f6c2c78505099a036406981eb00e2182c2bc8638899b13340ac86110ea309c402746e18062100429984d509ae110c36086cd14d604c40a481590cbe1fc43ef89c30fb60bec1a587d905220e243a086e10e5a1ea416686d78a221a7221ec1850a0a163c1ed84a509aa135c300814902b2275c0fa428d8fce100401883d3075a0e941e88a870fca11b43a885810b36167c28087ef093611742308463138a001c146843d0c7205ac0fa81f70c02032426e428d880200c41e983ad150e1f944e280070886197c32b87db0fe2199c341879f0dae1d0c4bf82fb145a2684142828c92ff0284069813102b625fc3ef49c58156110c315865f00f21f6c03d80850fb20a4436e82b08ea311b43f3840100620f4c1d683a5150e1f942828175030a065400387d9015627143f7849b08ba118c3a8844300f618ac03c49c580621f9c200867f0d8e184414281eb13892a1e2078641075210ac48b89f78b1e138c28149cf94e211543f1844b08ae1f943da840f139e1fac2a185370faa1fa44fb864107522a1604a8430939f103c29983b90cb627ec0558a83000e13a429681b702c61f544e7854b0fd12a0e01383ab079d29de4768a8294e3)) (q (ReplayFast.packedGroup 6 0x117c22e843e8aef06f455687ca8233161c345879f0f421de43ce87ab0f52112c2c388a51142199c08c425f8c9222ca127c46d0b0e1a2c3cf87a10ef21e743d587a903d2114c25d824f04be21cc3338577023221b22bbc45303d2093c12f846d0b0e1a2c3cf87a10f1a21cc3248b4d0ff600c42af83578cb60ee44e186b707a22be41ed84c7080617545b28446849f12ec23685870d161e7c3d0878d0ef21e743d587a90e5a1f4c3338649169a1edc08c87cd0cb6157c1dc85770d6e028c1ab8af8823319242dd853b0d361a742f585ed0232016c12786ef808e1bbc39f875b094115de32d855f0772270c35b8af907b615dc29681a5037a2c443de46b787c60f7c1e445ef8cb60ee4270852706af111c2dc895c84bf056c23685870d161e9c3a5872b0f3e1e843bc879d0f561ea40f482ad0d6e00c417e80db00f623c417e8031134202c40ad80db0b0e19fc42786670c92234434d869d0232097c2f685ef0a6623141f889bc84bf084c12f824f008e040c37583390ee60c0c39e835691a316e42dd88490cb6157c1dc8af907c60f3a464c65f0162035406c800b005a2564171872386ca0d8c02746b782b611b42c3868b0f4e1d2c39586b711ee197c17980b101b20354013807b12b2246415b82e302ee0d6c3fc46b788da161c345879f0f421e343268b4d0ff907a6229846d0eca12ec0f48a9916aa1adc47b87230f6e267422789a30ffd1c8e148864d0d8a24c439187a10f1a2d343e7815b089e223455183df0806234451788c893471b1432b84ab09ba0f7c20188d116c1232614889310e421eac3b58aa3098e1ad435985b90caa22bc2a188c891ef1fdc5b3884a8d6f1d945aa86c5153207a42298a1f08021adc47b82910f7a056c55146b788021b1425d817715161edc4ce856115421374307861108ba1ada47bc76516aa114c0f48a99143e29542008b5f0d8a12ec15682af0e421c8c3d587a10e5a1c34535856111ee1f2c4d18aa389561372464c64d119129ae36284011546183c2e88b6d0f6e0c043de87cd124a29ac1d04aa38802092c55087b70f7a2a8c3e64a6b867a2aaa52ac55b14d5287e5af846d143e29545458b69108e16245bacaff11f12da6387844f111223de2c488f6951705f40bb880494d717343628b6914d52956362855514d60fec5454a1f8d8a287c52a4b73889e1ffc4208b71852224c252ac3bb0cae12ac21f862f0d5d287e2e48a550e421eac3968b6f089e2104445864d052206ac1dd82d10146195c50f4b6f889e1ffa52acb6f01020adc158817714a92dbe5b7817715761c3c41d83110fb52dbe4a887d496bf14cc5b78b5f0b9a2db449cc9390aa615044034b6d8b92056c3628b6c96df14cc36287b70aa6150c3e287cd080229aa5b6c40115421374308845d16d70fa41ed493992721ffa5afc6c516be2da620384c7145e1ad25afc5330d8a183c1438a7f145e12bc35a4aa182b61b1455084dc96ab2a640f4876508a61f043fd883d16be05dc326870f0e461e843c68b4d16aa21ba5acc45d07b52d56360844f10ce100432b84ab0d661374357824712752a660f4876508da2d6454c87fb16aa1b044378b678b0e153c345879f0f4e1e843a5878d0e56198c30a893096ab07a43b28b5915321fec2368b6706e221443348b5496cf1d945ac8a9916be196425586b296bf07a43fd846d0cca19e45aa88509533084c20d867f055a2a64109867f055a2d7a54cc36705e61b140ad83a10cb21acc35884c7095e08ec5ae806101b60364081806d0672238c54c80a105420c2c001820e96b319640f4876508a611b43e087b70d8a0d9c25586b30cca19e43df8b55968a2aea0f4c76508a6084c33f82ad03d219645aa8b590f820d9c1788b6716be1aca5b3c4cb095e0e844e6c28113992d6617a8b5902b60d9c54b83a1050609bc5b384c716b92d9e32c86b50d6618c42bc82e1037a176a1bcc37706f2013a5b1c40309b92d6617a8659089e219c01884ab0162036422181590c6e274a5aac6c509a61f0417a844f10ce00c454dc0b101b107a63b2845308da07a454d86c5099e2d643e04a9b95360f7c3b284c703d2114c2278b6307be131c268821308da19fc156865716aa21bc41e886711a2161c148803108061acc357868b048e1e9c027874b015e1cac069807b05612d5626882fd16aa00ac54b80db06c2040c19c4b5585fa0f7c2688b55081609bc01889a116cb02bc0274b638f821f1446884030cae2d8651786b2953707a43b2845308da2a6c3e087cf0f7a161c148868b0f3e1e9c3d0874b0f1a1cac25582b109ba02040aa87e6953707a43b2821308da2d640ad8a9b050209bc5ae49ff93fe176a5aec4dd095e013a5acc86f107a161c326868b0f3e1e843c68663089e14cc29d886710da00c44de4a9b8cfe0ab454d4b5191b627b20f4c76508a607a45a84a9b82b60bf41d08361067204145aa8a59805601aa0f4cb590d8212ac0f4836916b507a636081e902ba137235bc3e90b920f6a0f4c2830d821adc265845d095e0e8402785d114b218340f48a9b04911ade3608b5d0d6b1adc31286b496bb17445ae4b5f8cf22344244833896bb1b045adc92509b92d6614186c1080e10042688b5516af113c3e24b5585fa28bc1d04b518eca114c3e08b5108022d4e227886696a31b0422788670ace12ac52c893b09b9238e1eb88e28ecb) (ReplayFast.packedGroup 6 0x1c9254cc66714ea236c34149ff864e21924dfc0d9005a1c8a4d1c3df07d218324d0c59f0a0d01c60828071102d24d60b688eb82d618e245bc44f10a9203622784530f8901c6038880d114b113c420480d901a01c4236864d0522113c18788550cd224d44f648a395c2198a406c07116a5046608c80468fe3063c00347018b7214c2223c5490ffd046637287990df501fe2cf81910a0d01c60828865114a01c440b846d064e1cb422987bd05221efc22987b501021ea454c86650d8a0d845204071902e19fc20d886f00e2268c55040718cfe106c437807f08da046413a8447023209ec19387010cfe106c471846d00fe21bc13a826b0fe201c440647f18d8a19e45ae84c713fe1ad2038c29111461fc433387a9009e12ec25680708f5302045a540718fce1f54038878b015e1eac220876b0f51213e2dc85f08f1f02bc2568440823319fc20d886f00fe11b408c8327061e213c223c78f1346111a396c9ed0f3e1e9c3d0874b0f1a1cac3f3848981022462223c29109121cb4223484f8cfe21bc15682fd00620e8406d89a10d8a01b424480a10f3e063c3d081fb0f1a28ea406c84b109e1fdc3338b4d11b61a1a3f8c7f1101a02045548b4c91471fb445b80810cce2d2a3d4c3b90fd606ac2dd85188f1f212c41d8aa30fed1cb63ce879f0f561e8439687a90f1a198c5a685330a8a14ec3fc880d100e20143348a57014617ba223c85f11460d4445b4441888218a422341198cfe106c156803b02321c06517835d09121e7c3d387a10e961e3439587e701020ac448c82911075122623689ed137d08ae33386868233122403f82ad0cfe106c01d833d08da2b6c08c883b145e19a44f6884f0f3a1e7c3d587a10f521e3434e86630b7214cc462865b15f1046619e807f08da106c33f829111461e3c3ce879f0f4e1eac3d0874b0e5a1cdc3c6872b059a198c5a685330a8a14ec08c8669060a0abc11581af02fe1c143cd870082331fe442e803102311e3e148833d13da28bc43186670d06160c42d88eb0ff22d343c5878f0f562ab439681a5059923ae17e85651605228e148846d0cfe217c475866913da22dc3ce879f0f4e1eac3d0874b0e5a1ea43c6872b059e1a7c45180a3093e2d1632d83b9088d2b6e156867f00760d721f5c0a301a900ee4378403005a01ac1f5803d0076117426e83991342036c03680a0914b04144528816956b006c06948a58cfe106c45288648dd71dcc3754aa396a22d32550c64915b529ae22584530f91299e0ba81f4933b05ec40f407f902e01fc33f841b11491e3e3c5878f0f561e4439687a313da20ec3fc885d12a30a44555492f94ce27b2450c405125d01fe20d8401133a205c4a888a108da106c33f82ad060229ac0aa807f1533114c3e987bd0cce0a445a54a6b84fa1b341d084dd025a0c9c187845d0702126c1238a558b4a1832450c27d08021b34236867f017221bc45084dd08ba234429986630f1e1e443d189ed061e26fe343866710c50fae03583eb007a126a4a8c6cd04fa10042b386110b2626fc018895108021b34308858108da1a2c22987a70f7a1d2c148872b056126fe366840104fa159c30789bf14aa063c46881f508ba09145ad4a558802159c30883e9083629524a8c95100ff020403f87b494ab0edc1e94a51944618e2493c9270cc5287e2ad85cd0c1d2676366899c937b03bc24d499d9346132c0ae8925145e174435a48eb8836114c3e7886f13452296193849689270ee421f4357867a23aa159c2b30df207620f4c0ab088504661ab8492820b114c0f48119020a2192231c0b1088504162368463114a199c34387a70e961cac0828b73083619fc22787c50ffe21bc179817701620adc03d80d4820b11b433386870f4e1d2c395879f0f421e343ce87ab0e5a1924109841b0cfe0ab4141844f08961f14443886f05fa1b341d08105067a2104148870f0cc60b340ba8533034a07ca452c463089e22423a9c2e305c202b451341058506056c1ad836306ca0ce40278105080e2962231c67f083622843a984629143191c324864d04be1f4c427855b10de124c1dc80b106ae0bcc55a8447005a0714528475388da1e3c3cb87910e961e8c3958a530d0e1a2c33385890fa622b42b08931101a0bf4018828303f605d41574463842611b445087d30cce1a1c3d3874b0e56267423187b702ee198c15b88a5010205543da446388021b3423686670d0e1e9c3a5872b0f3a1eac3d4867f055a159c141860f11a216e423c846108c61a743da833d01021d4c17882b105221ef23a9c3a1124a0ce41208753061600a4511499d9142112c3e448f783720b82450c41b0cfe21bc33185330896229424988a10a8623dc17e8802914b14cc452495d8cce2d1247bc4971006159c1418b02914b1b3420084dd08ba2294468c60f0c2222ce1f4856f07b52296139828714a121be0a7815b092d04660f4845308da046443787cf116e199c32486870f3e1e9c3d0874b0f1a1cac227888d114a228e457844b1146056c331854310120bf401880d901b602c403d88f11189229620d844b1146198c32d83b9138619fc29983570d6e00c424d880915760c4442f411982321cf2439c53b0a9a222a39ec44f10e9093e4ac82e4823311b40f4824f0cfe106c08c85870d161e7c3d0878d089622943248493169a157c40144938cb60ee435b84930bab))) (q (q (ReplayFast.packedGroup 6 0x315e051849f12c9315631b842e941f158c5074c53920a145a628c349026a0e22107c23d041d313e3288081189d083e0b4820e8ea30a143a84c4f86962ac2626c29106960b3a4e5c9cb09e528ae1508a2a989706945694c49823a02da623c40107a5311650e82b08e671db43994c43885610bc620c017076930fe26c84df095e218a61ec475094e13623bfc77f07c62ce261dc07d056130e630b869c986f0bcc39182e105c6071427f4c3585320bbc1724c338cbe02c44c04a55841605ca1ffc27f07fe2952618c641075230b42844c2f89562522616c61f0c6610c24c2c9850d1530ae19187dc985329a44be85ec984f16e42894c2598361624611c8f30f4a1a12610c68512fa17aa60fc58302f63076342891b055d306e2c48b80983309140e34c1783362682490c4e512413056059841713f5258e131896298271674608c58f07b5303e20c829f0c7130363108502981716e434d4c0989c224821a1c85b155a2152085c34302160e22603c669127d042e0858306980b223455688ae9807193441f425184a20d341c34c018ab62ffe32e84e9038614a25fec0b5009d2fee1a28b308d9b1b3443c4bf986a21a725fbc8790d9a21fa5fac45911092fce27085570a092fc6229887697df0d9c5204bed91f60e1a5f5c4150c71292632d8a4897d313942854be796d221da5f2c97509b22f8e24f869e827b04f41c44be184c60e1a5efc17917bb153c27a4bdb8c76166c34b4bd992aa29ec4544bd786621f825eac64d104d2f4e0ec8b15867a2c525e8c293060d2f3e09d8388979b0d145c246cb8d9621e25e5c781052a20fa2d1c5a3102d2f2635f8882973f196c2ab8b9e868309441a08386977319ac08b8bb8978f043c088869e8b7f19ac1a985bf0d392f162d48816978716e42944701834a1c025e0c3450d3d2efe1a28ba292a7254c1c44bbd89ca001a5ddc49f0b76193c34d4bb986aa1a7a24ec3a509392ede1d285570a052ed64db82ae97670d1456c4bb192320d145d6499d82ee26725d7c3dd07b52eb64db838897532ea42224a1382ee284a5d5c56f0bb5272e4e585ec975302d425c843e974f01b40034ba5848607225d1c66b17312e86293852d048a17725cfc3b909c22ab429382450bba071c2b781630a092e7611d85da973719ac1a2838712a62e6632785bb0d392e5e32981ab0a72145a5cac125025a11aa00ec01d0aa207725c9ca7b10452e46337867112a92e3e2d6859907b51d6e398869c8def1bdc3ad4b8d808e1dd42e14b8b888610541ed4b898772149c5c3c633087d2e1612a8386970725d434e4b8182f213d25bfc2590be52df62c084f4851701241454b778ca20b325b6c6550ba6149a59fc89f0a96200a59cc61d0c5e10ba067c1f5019e07ca59bc1a505a2028c0f3c0d303ce035251cc61f14712b9613b826895630a443af82b11207234c39748c3908211643de47d38fa6116444848878f421f2422c88868f43115c3cdc4550f891e6632084e30c711e46016840500d51e2632088c28f0f021c572478587d20f9421947838c82142a071c2a90826029c07180788eff187431784308edf1f540bd87e88ebf0a44167452f85220b32295c52b0c4e14ba3acc29512051cfe3388ab08e171cfc38546f78e7e1bda023c759008d1bfe3ac86fe8eaf1d643ab47558f121d52383c7890e0d1bce3c486f28e971e6c3b746e58f321b92388c74b0e211c563a587148e3f1e4438f46ed8f421bb239cc7a10e711d363af874c8efb1dfc3be476d8efe1db230cc7870c311c7e3c286188ddb1e0c30c42978e3e0a5a023c6ed008d1b9637280468dd31ba402345ef8aae17ba3a9c2f50ea50f2e00483ca95d712045754a658cb62992586c64b135926ce32589b2835b194c0d64b038ace2cda558c41116192aa629b84f494af0a5452b4a258ac6289246cc2f111b126560188994919b152446649218c862482538c55d167127fe3208a70925308f449449bf84822cfa395c865007627fc5bb872a8e5b26fc39648638806013a42cc3670d860e823cfc54110a91cb632f80b101b2035455882e28e57113c225872b08e61cb4554885510b22db45bd88630cce19243d48687051e0a443cf883b0f42197c17980b10f1a0b8c06c8b0300561c8a5bdc6c516f312ac26c472b8fce1f743cb872d0e961074395891896ef0c3c4324b738cb60ee42934afb87722bea375c6eb008d1ea623987a896db1b344d54b6988a61f0a5b3c02103e12d9639c87a10f592d862a5854f11511cee3a5873a96bf1e0439047ab8e421cde3d587368473019411c4b5589ca05ca589c0b305c527ae4f582e8842f127c10b4b0984fe09b402748a1814e106403c486f805a22823b9c20502e51c6e2d5859707b51bf620084d684f725d43c541058e361dcc37e403b820a00ec40b407187be234201dc07108da27fc432803b16a909ae32f80b505c500ee20d867f007609ac437827b16120bcc02780ad01b20354005865f16252d76230845d0d652d6e48d82b6807700ec2368b55861e2aa63968aa8961718c4170403b8cfe106c24b886f05e600ec1d084c90cbe02c45854b038e5a198c42f854f0ff100ee156841b0cfe125c236835b0e4600ec5814b5180562a6a581c72d116d2be62e8860c8ed71eac3b5851295c302c42204adb8a9e29d2554c4530f7d2a8e227888c925f00c406d4725925e) (ReplayFast.packedGroup 6 0x361e0b481c69b0b25d45984d8392e6198a6c0c29905de0b1a6bfc177056d35f632f8ad49af7189c0b94d79867e2f3a6bbcb870a61352e14a8d4a9923195c6484d758cbe25226b9c09712d9355629b8d5496ef0a441a58b769a87350c3934d718d320dfa54aca951941260e0d289829a2b342c68a804e9adf2d844044d6d9066152c3fa42d3936e23c2165c2d30c2a0b2a6b5c8e5194d35a624f8d6789ae21e26b2c03b10d1358e32e81c318f603141704d61900200ec3fa4d5f9002152c44a444d8f86113443b4b4396861a7a6aec23b0bb9356e47d8a749ab3136c43c4d33836e34ca54ecca705222a72664ccc914e9355e3a483869aab198c3b18aa89aa7098c45a4d51906e098c3fa4ac3831216ac5614d4f906e2e6441a4d4d98a61e2a6a5c35116ed3526469890d14a60ac24c5c3d71315351e2a789a509e9351630783e10c11350e4798aa88eeb011c3ba4d418a66182269fc58f0a0934f615480069a7712ac0f4c41703d134e61a5883e9a6f342c1708173047e0df2662c6550a56149c31684e913ba33140e34d3585e60b8a08cc119028134ce15384e903022cea36dc53902f61b6a698c7350ed131363288c4c978706945e14d2f840e164c2e3857e981b18cc6064d2d8c8230b42814cf394960ea46164cbf95d22ea631e847b0d2d2e9e30f8ba694df18ec5d44a558cbe29ba4c3c40f130d16de2758a548b5f16bc1eb85b698f3157465f49bb85e226ea5d3c633174d25ee322897a9753000c63c496d8c8225b255cc65f17512a4e5498ab891b30bc446c4ca78c9a198a61dc557194d09de1498c3a831f09dc0c74ce78aca33ca4c3c63d130d33963618ce6994719646724bb78cae328a56bc65f15ad2b7e2708ade941f18ec5074a55854e29525c9c4e1176d12762ce849c8f0f105c3c34b8f971e2e4a173c65f05cd32be2ad8cae996b166c65a4b6d89ce2db2071c08701c534ae3128627047e091c2bf4d2982d2072237cc1d90df20aba693c61b0c4e24f2692c0931a47064c1634d2180be00da68fc3a908612c6e58d852e8d131d9c3444d1d8b021a2a68cc91b0d1533d606a843101ae017c1d48036964304b45904cdf8c4e186c2824b678502337a0c7c18f16cd26ee2af865d037a0ee44dd852d050209bc68c49bb837a157c67a89ba952715945494cf58c6a189c0de855f19e9346e2b28502811302240034d119a2220e268cc63504d5236646c81b904de346400681f29a33012c01a88d884d71c8c135804e9a2f018401a81f69a2b0a840dc836d05c1344e2748006974f10ac2178017174d3446194880e9a1f18dc21f4021850200840fd4ba38006002c643801703f6142411b84e1039928c65188ba29a1b13a40db8528931f002c007898f058d342e172812905c1342600b83b295db16140be8aed19c5341e20988cb0c6e0b1a682c42f08da340e2798d018ece1a2a67fc431085e0f8c1da4ce583720ddc1704c238b06308c6724cfd83e600340fc4ac585462b1267dc57b061533e60de82e499ef161c5344cf585c207e401787228d5306f429482e105ca04a435445c18c9e0d342e0869c99e700a4678c19703f533be1f283b699db21a412e881a99d721b412e882099d30ee41e7497b92f610ba673c3690ba21ac2672c58319c714d427a4ce1806207ea66fc02f03f533762538cdb8cee1aca634cc69000d336615181c305c9335e01b80d899ab035400580d899a7000c0e44cd1801e0eda030c1f300c207da667c08100fa1f1a56ec66716390b9e1528adc85bf0b9c16f4ccd847e090c0b94beb8cee195c5f5406f883201bc2354ccb815226d2662c655198930de32e8c369993236c5344cc794a60aba662c5d906d21ac2502c2f5140930be1dc8c2e998702540034cc185ea02b406c411d81b6047406b4cbf85ea06f40fc80db01ae04743a84cbd8cc61e3465dc9c909f132e60de865d05ea0b8265bc2e50c6e248a500c6bb0caa2802506c6c7141932d62aa8cb389c232c631d8502981315546044caf8b8e139c5b94cad85060bdc0f94cab8b8e139c2944ca98a9e32a40de87f8995315342a28342994f13845568c1916e532961dc8c32994712ac36086ae949719045254ca18c96150c3314c9f8356145a64ec76b0f15326e4e48c1a993309e43044c979026162442d4c95825602da644c2b119121a1a649c3dd07653246255843f088218bc20b80b702521aca398c69d0e620b4a4e5c5831395074614888ef12961cd40e883868eb719442968527034a16e43ad852e991f02442164c8d8c5210c20e8c2cd03a20aba645c261027e0e3a644c07b08da10ba52ec17b09fb13f452e8c22990f002c00a81f68d531aa4123837c990b110c1728243025a0df2641c5bb0a253206319862715ad31fe534834b122531f604b843498f70a8c32e81c305d131e627285090a0a169c1d94c77888a10fc0958c7580da02da639c3c501a531c61f183b698c3024c00346e5888211145918637025a09aa371cc610a0500e637286e3007131be04b842e98db103c2154c6b89ce18e2634c0950862003c06b4c6788f610ba632c3ab15090e1619e838498c71844303823b0bbd318600c83b28aa30fcc2a885f098bf26dc1584c5d8b0a17b248ec2911239240e0bd84f885670a440d582b285a3240c168401d8df2007262dc3b1002a141a62cc3e30a0d25b6163896d0869)) (q (ReplayFast.packedGroup 6 0x14a45ff84e7122e2e9a48ac6150a8a30fc2c1894c913b19dc48a8d9c910f0ff40de84910c8e221c44e8a9f89562a7c5c3c45317e92a7e2af83b9170e14b244ec49101720ab44c348878c922ba4324889d0c92124405c8647090618f42078a9f1a5e13a40038c150fa5124644384909b7b192c43e4dad8b2a142a67ec1bd19fa2562443c64b10fa193441f8dbf07fa02e432388870d4706f42078c150772157c21f852d16da12c427480070d460f6a60fc55909c22a2460f48f591ea13ea60fc9590c7122b645688a90a922232456c54d0a8a2222330cdc1079113364e2850888a3105c31c43fd87fa1ff213bc27710a50ff626683830c8e373422883fd1b7e1b14330864b0c9a00ec45683671092210c255847513b7245433a85d30d5d22b61c1803b0c961b1430986150c8e33742558a410d6a19d448a8895112e173460f88988cc313346e68dbf0d8a19841b488ac8cc302e42668dcd1b7e19845f349d788a6225a456c92516f11986362864719ba12ac52086b50cea0f6c31784ab0d8a2bac4ed85d91249136e33a8dac87fb11446e684cd07061984362864d115a19d433b89d70d560d9c1b5836907b6013c4928aeb07fa210c01d84da93af198445686770cea1874318864d0c9611446e684cd0706191c4eb803b122a0f6c44b88430d8a12ac35a85d9124a376426e49d7899a373433088ad0cee19d430e86310c9a192c32384531b3a1b1425586b5112e210c1ed85d91bb2275a6cec9c518d932464e2842a915b13346e6866108a6193405c864719220d9c421840f115932463628a4093b710fc26a83f5077522b625589230d8a29041b3836b06d202dc492807516f630f43cc89148cc33734324889d0c92097c05c86470fa6155c1dc86608927071402744519b9a133432388ad0d8a192c3268451109a22c41b384ab1482337435a862f0cea17641ed892515d6124c6de44518c9a1b1405c82ad0cda12ac4c38a4106ce0dac1b4884308a224940278b63108122e61dc8c90915b13346e68d9d0c9222e4456817b0a962274241863d081e276a6cec0b9055a36742298dd69bb30ff41f083dd009e286c05a851f05d1375e6eb861d0c5e19b433a867711360f6c4e284810855375e362864d1bae2fbc4264dd78d8a19344c38a4106ce210a6cec6490c8e2a8412f88b909c22ba431d8a9f113b114c44e4a9f8906103c31c8d9d18d91dbe3b78a9e9b97154c2a588889b730ee42ab84e1082a105c00383db075a2e4c1f08509001a0f3260ecc1d110d36be36185cd13b936b62e989dc998b160456f4c5f89ca18e2617c3af0b56141a50fc6c3077217342ad8cc490db0a1c20288d0899b133443684531001233e2e68bb690db13346e68dbf0956191c4a48a1508b21ffa266c64b1b9a36fc323845308b213344368869185e219a266c45908a619343258dcd1b7e233c50f88851116210420784ab18be223436085cd176e1ad430e833d06f236b420387430999317e20786471b36317c44487e309c219042428c6d1b960ebc31c8beb1b5d287e6df8dcd119e114c326864b0c26185432384ab1b723764360840109aa137423681310d0e1e9c3d188ef129625cc1c782b1049601f450f87e7090a225a6dcc6471b36317c6dc88971bae229a6dcc4ab07722d144a4843f1386210c44a8417016a155c5568b6d038a070c011c3db009e008c00348cf88b2114c05c82ad119e22144c3888e919f114c32580b9055a191c6dc8c5f1bb6233c44b89878d7a261a6ecc899185e22ba6dccdb90c96191c6ec8ddb913630bc4584dd98c96191c33684ab0d5e37644c3c63d130d376644b85cd1131261e255840f0906261c4918d2f09b201b407e809e9b731af436088b4919f1af43368a41095612ec1dc894919220ddc3f28db9119d375e6d287ea9bab01b404f4dc38b9a156c303449188ae114c449447f8fca0ee4248847f1b85374e19e8a009653156c5944dd18a662ca45b04dcf875610b26e6c45710f1372e32088410fc60a8c1528007076202642194dc9854218e25a5c43108da01ec5a54c1d8c2618542ab84e113fe292c0ba85811839371e2a9854f111937162d083f70c0d370e5b683da9b830e8c1ed4dbf8c92220a266c4cd09b936f66de888e987f184c57948cf919e30fa6dec451113536ee0bd8a5b8c2a296a6dcc89309161f926d3c7ff1b4e22226dbc07708d536d60b181c69b6717342944db1865220426d7c67507b5253668287a700f625326d6c6130c2a234c644c90d19112676545899d0fe536ae31984210a15325664a843e9b5305ec43d4da784c605ec5da491f8322138448f4b1d8c262c726d2c4851b47103c3c44ce988220f6a553c4e10b3e292a351c029074e33a21fcc6a30885008e01183a707f20f4a4e3c9c7154d345e2ac8d169a5f10ac00b842e988310ac2178a071881345e27089c71526345a233c4670c71276e30a89db085d25764ae82ae9573139c33d8d2e93b701ec4ed42d595720ee44c082d50a592f7e2c28bde9b43156c20083c89b3f2ab416a8b4498bf185403e8c5f12c53676217801712b12ed630a8bb5071d366e3098615183d36661d4842c9b2f0d141c44d9585420b9255cc4e90c660ee44fd8949157211745d34d93867e0e1a567c65f05422b3a6c8c13f04ca0e3a2f4c5e9070d363e2a28ca69b1b192c46f4d8b8b0e1a126c4c46d0455) (q (ReplayFast.packedGroup 6 0x36fc33686c517dd05ae601816b004636fc323836705e602c469a89d1092302c4559416b82d6008c0e78dbf04be1f243e884910f96366c3e78a1f0f35124612f8c1d0921154600b850882d7008c0e78dbf0c9a18542a886a5108a05ac423817b055e1c9c47984551082287c4258bdf1b6105ae6df81cf0c9a05ac4d446a59b7e008c35f866d0c8e0d9c05882f313ba34d416f86370a4a2b5a2a8cdbf0cda008c35f864d04be18543de87c91b5e277419487cf0b721ee42a7817704b224c43938ae711e61df40ec8bdf0aa206943e58aad0f89135e2258842892329ac3e3447f8aa621d2011cdbf0c9a369423f8023107a12ac0588923168a103c433844f10d1008e23f8da51b7e193430986150c8e1aac255802309222134423817b1b360abc42586d90b9a1b0446787a3176a19d434383db08da0fec26a44919b7e12ac0588923168a18dc317840f119e36a445c40238c9a3694355847f107e13843238dbf1a7612ac05886a50046248c22086370c4218bc46788b902ea135c49d89eb067a12444748be110fd23a630986150e86234c48682b1083a113c343888e8923371c1568613113622641318be11222124226bc5d906ee1ae2248c8e90c26135c1f8849115ee034c2c080a1002e142a474c61302a2135c1f8849115ee034c2c0808d1926142a45cc6150c8e0abc43b87270db22b9c3a28dc7089e22341318bd317c11aae23f8da51b7e191c33686bd09561abc2e985d9127623a45bc46a782f623e223fc6ab08fe22e4435447f88fe1aac0e7844b0d4d11fe3558da50c9a11fc48a88b9108d245643c891508aa372c6dd8888922b36fc1dc8c331902225444d8d9b1652226223fc6ab1b4a073c6df864d0c2a11fc4238843108a05ec51f82af0ede245436c813b04c61d141c48dd3109511fe0e7847f0d4f2cfc6dd889e88ff073c30a847f0d4e1dbc09d895508aa36fc30a8889111a05ec50082af067a2eb24aac1cf08aa369a353c0ef12a911fe0588dbf0c2a0ee452a8b45186632046e88621082a22540bd82af0e4e23cc27a85810d4e280c23f80ef122a125413183df1b86226223fc615112a05ec157872711e6073c6df876f066611fc40d855b17be2262353cdbf0c8e1aec35388990a62069454f495588aa221451f87e28ecb1154433416b8c7613841dc8c3b0aae2ab45b6816b02c62fac4aa8bf28d571d94355402381620ee452a8c150aae2ab45a28b6d082a07140e184b70045224e52a8c150aae2ab420a81c31322001c1d68c0c829b053406946ab9b4a36fc32686470d5620f435288688d57369432686ab1086224c4c3862114aa2d3a4c3c64d108636fc4c38b4f88aa22124c3c3b914aa155c5568b6d038636e2355cda50c9a191c6df86a5108a1904355884d130e26a622a88408d5719343238dbf0d4a2114320866d147e1f6c355884b0b9a1aec2cd8b4e8d5719341318455122a21040ba89fe8d4b103c542864109c202c422189590c7219d435286ab16ba31ec4d44a858c822a126ebc5970f05369612f87c293a30bcc49981c513a122e62a58dba849f22e41274d9d85ea06f416f4a8587622a12651c0ad14112d763208431085e2d744e24c99850e1842647c3b1033a1e0a643c431183f003c67f4bf5805a036a5dbc55d19312ed633b84b10d5d2d3e2708555196a2dcc3038609140e01a6034840896970cf41c44a178c76064450b4b15874a1422585c0d501b602bc5a74b07868e094c1c34aa1875a105c003491188da244254fc61502f6098c2a386f8952718c431782e30d56110a437c48f191d09fe13f814d10dd2886034860893af070c296475386f21d4a4ddc1b51441261e3098615081e1e241d48b4a803f007c06d4917805a013a48ac13b176922e601282f5037a0b7c1728cfd190e08e406848878ab22a4a42cc02519aa035c11c801503e11f4e2dc8525160e1a82351c387162a075a248c61307e2018c57b840b0b020f7428543fd921a08aa12fc64707fa1244351864b0c9a097c36287d3109212ac1b382f10d661ad4318867510b11f4e326864707fa1a8c12f84910d8a02e425588871172230a12fc6a307fa192405c8aa104be26ec3e94859994609ac2ed892505022162443c1bd06ce0bc458586b28d471a8c32589d70d46192c32688490922097c25583fd0c8e103c4a48443077602d444386c10ace10043a884d508ea2342443c6a30922097c32582ad0172261c4588887114e22bc4608916910f1a8c325864d1092124412f84ab07fa02e4156864713ae103c320894908860eec05983a91b4a15943c48431090211d404f83db09c62a22351c6a3110e19342298842913b19b435e86ae910f1a8c55080b90922191c32684ab12920ee446146a39b7e1a8c1fe81bd0c8e0ff454f84908d4736fc1fe8647122a22743208dbf110e0ff432386a3176e1734456894d183e245c6ce4bb78c8e0ff46df889d0d46124430e8bb717ea367622c888c97eb221c6df889d0c3a124432384ab0d720cf45fa86151b3a30fc3d388ef12960e2405f82b09b3b22746df83fd0c82191c3518c1f88b222225fac64707fa1a8c4a64917987e160c4f4489d9b7e221c44e49158d461164433489d87fa124432384ab0d46103c491894d122e174c2e68915081e227460f49178922103c1fe81bd0c8e25bc48b855d122b116444489151119253622c888e922f) (ReplayFast.packedGroup 6 0x1e5c3f088ef179d148e19e83451ac621721fcca9f09d213943f588a70a46152c3cb866285ab1ff442282d4878b067c0c5897108610b56401845508960fe40a180b1078a224c331854f12b6103c652882f1b960b54542895892b714cc32f88851abe22644fd83b9195e18840c78db8912702c432f84550896224c51e840f194a1f9c22188550276127c335834512b60e22449c8930cc5200e40188458532207a401c79711de0fe442287e10f1625d41fc865f0162284c2258877081e110c24f880310522fec41c4a1f88aa21d2401c40f0f2e23bc4a5878b12ea287c236842f0c82200c5694a1f8f1a24341158880942728fc55943f985420fe440fc2ef097d10a618a882487f3050c40f8a1307f220d4225883108aa329441743f98542112c33183c5143e21dc16ac65d0a660fe425f8429081e0b546e38dcb0b3e19045428a8d15bd287e32e85530a660a8425f8893081e0b5454f84e11b95224e6af88931109284e5098a158f1a243450f4a138a461e5a4aac455105d148e477813b08960e2419e887d10ee197415080b105d226042078523153d207e40f82a102860f1432e8955097e198c22585330aa620c416a882e92ab050c40f83c50fce198c225831f05420c6c214c4bf0162154c299865d12aa103c16a888f1032372c21486410f4e362421749558162197440d889b1abe221421486670f6617ba1e2c6630a96112c45388970c820f1240fc81f0fc11f9620d840f0c7a097c3f2842e903f20b40a1831f0f1a24344e487970542197c058887d08522554225822b08da284c4c0840f077210bc320831b103e26746e584f894270c6c40d495586362092214c71111de28520a1c879028621920b6c65f01621b9425f80d715ce0eea0a1c16d1566050c21480950cbe02c42078959190a0b8a214cab30286143c1e28623097d05b65598aeb0286143c59080910542197c0588981081e365417189550776110c0b681bf067a0dbc24f84b9009e245c33e80d90c72019c21483d3142628ea590caeb1566025404381430542197c058840f1b2a001c0b68a9e95ef14e460d4aeb82860a8425f4ae7804e2562559c44b10ed12fe32f80b100bf035c06a805f13a5050e0a18864878b02c41e242178ac233ca0a1c44b05de050c25f80c5156620c441480910cd60d143ec8bcf0cbe103c3a0821708852ace03d8ab30ff220045d8809102761f52559c07b19421e5c4a586db9232214a25fc14308960bbc28784bf0fea20c441483450cbe02c420783c5088618f424f8ca1107209ec59844bf8286112c55987fd10ee02c4650878d121a1e5c4a588ef0f1625d43c9850f078a1904569822b097e1b6c42d4ad390c222ac55ac17b14d92ace058844b0a1e21dc31e83c58cbe260420783bb088610bc218845d078a12e409080d282870bbc41681430ff92a7e339863d0c7128a63208d1e8287112c650878d121a050c5008a2919421e5c4a5807b056e2a4e0bb814c94b70c743eb4a01812221da0a1c0b119421e344868143140228a63f08a1f95ba2202509c79711de1e2c4ba8b31071204ec3f74a018a8632843cb88ef0e22284c0a647e591da1f920a6c31d102d050e2a18ca10f162414150850f0cbe050c0a68a00942709540bb88b91426077250ac25502ee22e43518a1382622ad2502c78b0f2e25d4477869f098313041c4414d86de0db402789170299280656082e893d7150c28b47278e4e365a4eec5bb0ed5050e058865f07762b5c59184410c6e013402481431642034c1748cd3006d276e0c08ae503e1275e1c4838700ae093408c49d199ce001a4dbca2705bd261e0d28c5292ff2e9461a4955854236545d282e2924b08f46944923870e0e241308118922b09545c28177117209441a7891183ba23e602a811891e7166c2b0850491d30d1442948d78b522fa2467c65d037a30d4054829905de18fc46582c6917309541c7489f810a318244ec7970f1a23bc486822b101621845e68824910f0bd40de865d0062157c50281f902ea092c1578387051e2b4a374c13302721ba2422c13b1b2e214a40ec3e30f71200e42984bf868a365c25f8b308f97001c3e4c65d19b11ee665a859b0766006456f479b8a5a14ac2738d5c8e4f26dc53646bf84aa284a323c65d038a0db417446158c8a0b1c0c98cfe87f30a9420b80b307f201e2172c2ed037a0a6427481831a6d097e3378c6a831f13a44eb4023804636f20b5c9b501ae02544ac8a29000d008e60180231b7e191c30a81bd0956369405882f5196d03860708078804719340b586471b7e097c3de80230fee063c42084551089063e1dc80310abe2bec5b683d107ba0f6c258897e82d736946df8647016205ac30a82f5037a0b9c17286350c4618dc1518a550d4a1aac39382f50d7e06f46df8007113e0de452d818f02fa2072393c5331b6622b235fc44b169d1aae0588c688d4b188c31a81bd110e256230ac0230ff905ae6d280b100463674401816b09b711543ff416b816236740118a151866112c400402389b618540118dbf02d61b141c1864d04be191c3de884d0956056c5bd803b108630f44ed44db804636fc0b586c50c8e0d9c66e84db05e602c45498a4089b71b1426d836707b612ac52086b50bb224945758be68c2b008c6df816b0d8a193412f86470c2a1ef4255815b113a137426c85d307be235a30ac02302d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6c40e8cb497df138c2824beb87520f144ff406980d2220a5f1c09513812cfe31a82c6967b1c843ce88f1147f107411546d7869623f44ba86d716ed28561c4805704522f1c08c4181830206dc0fa46f3870e0894379406980d221e24d4c29f010a0b1a4c1c193004a07ec0fb824b1305254e59e83b29177138c6d646f38de61ba2290c92d123627e2260c63d0822319a034c06910c912f63228d068287252c6444069828601a441f834b1102199c25e40c7812e22ec209861480d31304559806905f6025c31e840f147e10bc23d8953142a26a4591862b053a2cfc2218007018e064c6328be303e20eec29081fa96470bec45d4a15824212e230ac2c7032a18524a9c2fb012e036c06a8025142a02ac4b444c1905a2acc51f840f16460d2c22a87e1179e1d043a1874511fa25d446989730e1e23c4653817500f614cc43a8701186221f44d9887a897b130434384bd0986254c5984be381b60474032816089831e743d3897511de13045984bd385221ea25bdc5370a252d261488780968706540cb8185105203840034a6786961e2c3cb88fd11de252c5bb83870e1e06941258a66940b064466f49a985f6021420b80ab01ae00c44b2498b865e209a379c6f3014901a603488789007200c650497991fa25d45a1875e80d301a4432489d98ae1a7a401c90b12a1148e44086670f01136e27482a7153d097e24787e083a70064003406983a62acc0a1840f04be01a43fb880b0fea0d2c04b8645085e11b426d8805045628143ce8455136623f44ba87ff0e02201a034c25f0d9e2acc0e98143081e148c1a58b7b00d203bc3b788391162025c322865b085e10c44c583e307b6117421f83b908aa223a3b7c13b08e2244a034c82d00d21fbc50287e680d3025c2078645085e10c41f18b7b08fa01a43b786631b96152c5b083db195e229a3b7c097081e1914217846d062e0cb444e470193f60ee43804069812e103c322842f08fa10c41f1846d16f627141d4876f08aa198c44585331b8e163c2e3860700d218223b7c34b0f2e1e34477890d0ede0c5c115889d070e30246a9476f96f628144584523881e213441380970c8a10bc23688030456211c3d1854b1b05097e3fe8143156618f420781d30ede0d2c5bd852304be26a43318dcb0a9635b445380970cb627ec1dc842f015e252423d84b884bf1dbc1a58b7b0a4618f42078a85135211543318b49012e10bc218847b075227144c8888b1b8e196c56f825f031625e25a4c83516ba20ba4d4c13b0f2e23bc1c447e588f62712291ca3f0fb21f9c3f580970f16196c3f288fd12ea0a6c5a485230fb91dbe51f840f104e1f6c09d876f108e152c331879711de22e419788108edf18f404b876e8eb71e342a58cba83a7050c559840f03a626a43fb880b0696199c5e984db100a28144d98663100e1154299865b0ffe0ee44fd8a830eb602ac6894a058cce0d2c5024bd380f6024447887d50db21e8c56e44db8c8210c41d484da935320fc4d488809637152c33149a986962f4c0e887a7097a08aa401c6410edf10c41d489a883a72acc2078143147e074c3fb87d506960a4409d838908aa1d043a187450ffe23f44698973189a1c3c1588663014605d403d853313f630c440389b31009074e0a1883f06961dbc09d8b1b03a20e243cb874311a61c3c0e986628edf050c5598a3f107e0a443b78ab3081e2a140a1863d147e20fc148834b055a0bfc401813b07121d043a188fd11a6313415880a300f633d2401c34b10061f9a5efc0af08810aa6154890897a70d2c0e887b316612e3e2c88b8e976b06ac6a54bad844a08a461c82cc974b0204169838896f325d447e8b7896930a3c31b8b49059d2de61dc8b450e03028c5bc452f8a5e1c043504b9f84620b325aec63b16b92dee5488ca096f3196c16582cf034a185c52f869d093e16e46bb4b5d8772196c2ab84e1173e2bac4794b3f8c56343a070c08301c10e36130813907192ca604088f09227244c1154b23828620fa590c0130769038615480ab01c12bae296852702c6306202cc05902312b9e0bc84f89523150c5484ad386960d1441d4a918f16241464f40e1882e0382546ccff003210c251ec17d09f11fc60c087f0947705f415b41438286220a046c08d01a5235e31d88d693b70a6417a8a1513b622ea50ac031004a025c32282c7030606544b88cfe9177025c32282c71a4a22ea4edc0850152035a0b6c1b513b5050e43c8143142a05b21fcc58311bd05b60a182f50cbe02c40b683f913c60eec0188ab3136a330a50ac1bd0cba0bd405882e71b3a278c42c800694271d440fc46e58ace1b92500c17d13bd256e225889491270bd401880b101b20b8c16f863712b206e42218a9119cd2116054808301ad1f4e3ea8c250fad1f2e18e880e8dcb10141e845238cd62f8a1fcc0b10dc9050e43c814310c90b5605887d3097d050e3fe82d502860fe417780850126025c3e585228fa71f2444f47cb81621f2a1fcc2d502860fe4449844b08aa198c299854f108a024404a87e712b21f4a449ca15089628043f047d3827621f404380950cbe02c44c0840f000e110c24f8bff1ac61f4c19e8952908b225c058895a8a47112c44b43f985aa01ec0a1865f01622acc0488095010e103c4ac80070886127c1fc852310061f9c5e787410e8625d4469869f14be19ac15888289007) (ReplayFast.packedGroup 6 0x78c17a85e10bc605fc0d8873107060e1c125825d0db614cc29d854d152624540c885a903f61aa4439c03110e51b6e53a87971296233c04086da919f29d43c589750f1a272412e85e10bc6233c19788290cd61a746a785b90bca19740de896f09e620ca467c6990706204c4078bbf053218fc4108b5105ca231c46741e38bc21f0c0bf81b103c60e1c3a0874512ea25cc3318ca9089e153c29d85450cd61ffc4038d531009078e2f085e304c6078c3fc872111a619ac4ba878d1aee1a720f1c5e104c609743fc87f3065e12246a8411187120e1c02b811083bf078c0ef46a98cba1aa267dc5831a8d031e32280c699d70a8468a47538cb21d4a57dc55f15f5235e0c488d695871904561498385f6260a4bcc02312f12de63288b7883bf06f40ef46158c8a185236bc0230dad1aa62ac86a89127197c4494c418c7a31021c5c2ef0715277632789dc97d719045f540c785f6031a172c65d05c91aae20786aa9747065c5d14ab180462ac23dcc63b0f712fee3258d5496c705645b146e5805e1b92479c63b11e52d4617d8d24965b18846d5491f8aaa247a553c555154d2b0e2728ac28ebf008c3af4b2180462d3258bc65f17f5291e3218a469177073c49c47cd8c7622ea323c2a10c8d063e32e818e8f970f9c590474b847a361a2bbc1b10e9505fe0bf81b10bc61f2c2bb853b0a8a1f32549c2f50a66230459688ac922b092c17a8ceb165a206245fc4e1142d1f3617a87310f9a0dbc1b6804f12762d422bbc53b0a8a15da3e5c7030a9e14ec2a2854d100e20143ff83190fea02043e5831d0fe51f2e45e87410e8625d446982b10162185c2f747038a9e1eda0bfc5e303621d2c331878b0f2e1e344ba88ef129627241c3825d0f6a020415886170d3a17944a58081056e23bc1c48133070e094c132825d039e011c38184f302fd1ed618c87ca8e97198c3cb88ef070e098c3fe470584ba355a0d8c5e3068a0d2c45f81b110760c7c3ed41b191d206c445f85e3067a2b3c3da41b191d21cc42f188bf0b1a198c3cb87110f261df4477834f069a0d2c0d88a928b1b153c2c641b18cfe12ec0d8858d863e1f520d8c263071e245402c88f90be217cc58b81db0b7606c4382874b0b191ed618f87b4952722fc2f18319118b0c7c3ec48bf952634e2342c7310cc614cc2a688bf118a1a144204a93868a2a4c4294ca98cc614ec654885c952736b43e1833d159e03bc19e85e319f61e5c040894b056e2a4c3fe4cfb8542178c33987310d32198c299854f0a7615142a688070cbe20143ff8d7d14aa13846cf83b9182a2dcc20a84ad174203a467d4dad91d2178c18c882c9a770994431c139071d1a160188aad07720f440dd878f10c5178e2f188808bd306bc6a545e390fe199c2f18453069617a469d883f068a0cf43428a690b06358c6d687bf10ba216c17a86a515c536b619e8d63054236a63e18cb910f9358e2dd853b1a0f327433146858f4e1e8c477894b12e6198c29d85450a9a1f342bb885d110e21520c6c18d102d17a622986671ac6178e6838da90d0a178c2f44da98f3a1e9c4ba88ef0d3a179c1c34da78fb2369618d880e9b2b0c5c18a87d69a0f199c331878b12ea1a74331879711de341c46f4d778bce198a6b1cd3b0e620cf41a2834b1ac635dc29d85451b2a20ec6cdc7db062e209a6cac44f0f9a15dc41487dd10aa0bd4634c03118d135de331878d121a33dc6ca8d770cc5365641487dd1b070cb44094d778f1a243467b8817062a20b26b1cd3b06960d1419e8667127e1e743d1897512e6198c29d85451ac621746548ad29ac7113c3e68849108e1ef441388410c862ab42f7829b05f602ac69281b7000d1f365678577889e1f342bb87c49a77220443f8d3b1ac61ff22f1c7410e8a25d44b9869d0bc6198a6b1cbe11abb1d144b98b4c9a7734ec3fe4d53816217ba69dc3450cce2d342a78cc90f1a161c486893f1a6f1f8440b831b10a533d63c5879712ea23bc67a869e955f197c55749098cfa001c51189088b5316a455f8a169a531c6c2824619865e20620e8c29103a2186268fc32d0fd5344e2c08a688223044408c4d0f8f3a1e9c4ba88ef19ea2cc2683c5e5070d075e0d281d699eb09441c48111124533ce1a7811883bf06e40ef860f0c2216442ef4cef836a07ca66ec195076d31a60a8808f01b52e2632d8b88876f1b1c63441938062159c20086c7188e33640c98cef076e0f5c6314cd98ace00c40fb81fb046e334e3a8893b015e0362661c02b01b532de12e8c5c993f21644ac4b0196020352649c0d9037224ea644c6250c36189c36385630b3632145038952990b18ec36385630b362afc2814c818632214a4cfc31910a9096e09c825a87170a6432f80b1097e278c44f425b84b60e2a4a0c4ef133e250263dc32d103126c62b389b098d71fcc19687d498d3166c55f8a0e98cf00540034c57804a036a614c5870b7630a2626cacf101530f63fc83170fa914e629c8b8098730cf46be4ae38cba2b8a61ac53709e510a62148861183b0cbc4094429863210a239cc315102108563338739121a298410a8684978723f44ba8d4b17861a72523c18b148d306e42682ed101529ae00983b28e630e0c34c806914d5089611282290e61300e2cf861097f7105c0598442942316e450844fb89f621ea28ac22f0a291aa627086a50d51244e2398912903b)) (q (ReplayFast.packedGroup 6 0x18c019800d001630c256ac63309d2231a563c5bb196d2a7e3f0831b102d136e26d8a9e954322140bf888c953f34f454f4a5b8b3a140a50bc67d0c71262e09b807d176124563288bc28113022421749118636208244ec97511fa19ac44e8a56918f34bc4bd40899a5e02223b7c34b0edd229e3148c4290e7138c69f4863875215944f38be31861204e2b3875114591fae0a48cc08fd302546e747d38d8e2f6a3bbc3b10eed098613088628f5f0bd41b7836d0ea224ec027802b166603623bbc095085914f62dd853d0a251c9e270855515be140c0c781d28e3f0bd466c40278ac2009c1d68c468e1710444e2842d012a001c56183da8e0318bc33d867d19211b56335834b00461c3c393872102622f92354c7cb020d007e04a801e8d0b082c2db857f048a072a2f3c031004a33fa042c3830d32021414c87fd04a631e401282e5158d170e1c18699010a0c0c61e865d037a31e40158cea810b1974047808501261f54003855d037a0b940c1806119d50d0633382990c9224fc3ce87a30cbe25d44b986630a6621f425f8299010a024c56a833d0d3a16e45ff800683af075c44042d58126067c16341d78f8619242f182990e6212ec33382d50b86190c2f386d50f2e0d04342865d1812023c35482c702ea075a36ac2990fce023c25f45e78c860a6418a83170fd61f9c3eb865d0f2e1e340eb890d02ea331453445c38c92178c3e182d50cce1cc425d85c30daa216c1a28cf50bcd1b5633386490a96198c3c6890d13f21aa419686858cce1a143ee46a98d0a204a1a0c79711de1e2c4ba885d068a0d0435445c385aa1b542e145e78cc6154c2f341d78e2223bc12a8b851172094419e834f11f2075c17046d585aa0a64324854b0cc61e3448689f90da612fc14c808f010a024c3eb800709d2070c0c38b3a8da7347c41042d58cce0a64324893f0f4e1e8c22788ef12e6198c299854b0bce190c16a8c090336305c490888b058e0eb446342d585320b5436988208bcf0a644538889016212fc60a87c918c115f63e1857d07161ff22dfc5410a6e22222becca10a8616fc2be85e70c8619243cb88ef0e221cc425d86d519ea094414c834f068a1f74047832d058e204c0ba8255122222e236ac299062a0c5c3eb86d398722e122dfc57d0b7e179e33586670fde0c5c43045bf8afa192465085430e6212ec2df85e710b61a161a28cf48bcf33d41a288610fba30946c145bf8afa16fc2e1c3170fd116fe2a181cf062e1fbc18a83170fa515f63248ca10f1615f430b85228afb32843c6890d127e220212dc2310e82096c1c483870266093436a80470eee1c242be87b30e6a17a22bec5c30d3908c647e89751a961a7411885e90b861c2c3bb457781621f420bfc45302fd13b6429866b179512261768ae284a70bb432e8cf882e315f40b884ec82ff19240bf41b1854235f20bfc5e10362262c2f3817f0e821d1447e897512e6198c3428d8f089e14ec12987af16ee0694369834386862172129c6d30e0105fe2f3848902fe1cc425d85e10362178c2df88bd04a50996297811884a70ccc1c38389102620441328253052a19ac08c857714b516fe3f387dd0f1619ac4ba869f0b7e04422f3c5e10bc60c7c24487e08a5f04345e38617059d12262f081b1091224544c585e70e821d1447e897512e6363c2278d630da6216c42a885d0e02196c2708b79077220a424f852e8da7295c2df85e917721b4a380c7bf0ff2216c42a885d0e0226522f3c98b122a12242f081b10bc60e1c1c48b0704ba179c3fc8813183a21cc38f88288bcf04cc4c589150bc206c43358a170f16198c29d85e70d3a1ecc39a8a570bd21b4e38486d30149285e47e89750dd21c1c5df85e8931717840d882630a9e2fb453a4915891205fc2f081b10bc61a1441d878b0f2e19ac4ba88ef0d3a0e1c12e85e710221c7c4c544898bc206c42f184890e821d0c3a288fd12ea234c4b98663089e153c29d85450d0a0c6459487af8f7620cc41787f5106a2ab4380c70115f606dc55046858cc6153c0bf85e10d0912260bf85e103621224040838707122f8409989150f661ebc4a5897311e21a163de86850fed245612982650e6212ec2f081b10e3e179c37786a08e3f02040bf8a750f2e16364a588f1107d078e18c882682ff17840d887c302fe16340f187410e8a25d44b9891512e632a433582930e3d24562f085e30fce32a4198866b177e113c34f849f119d22fe2ac88be90e714cc29d854510ba22fc42d41e38bc206c445e87c303c60bd42f18383070e092c5b285330a76153454989150322285c0fd84e110e52d962f081b10e6212ec0bf858d070e094c45e85e30cc61e2c4ba8a5b06662d92354c6a910b92d9635487dc94b7204c354c66b02221a7a2c6c17f0bc2178c2c6874512e60c7c3f3458d8bc2178c0bf81b1117a0c7c52d44898bc2178c0d888bd0f69078e2f081b103c612243a0874512ea25cc6548a750cd62efc22785330a9e1a7c34e88070ffe127c2dc8b888913078c0bf8731097617840d88489070e0e245f0826504a61fe408c81110cd60a4c34f857796ca042a244c17f0bc206c42f183870bc2098c6a883310fa9078e0bf85e10bc616342bb417f8f8617840d8817f03c61aa43a087430e8a25d4469897314ea32a429d854d0cd61a7c24f838b0912233e41a882f0db702c45a246a98f86) (ReplayFast.packedGroup 6 0x192425d824f0cc61f9c2a48151008a1d043a1897511a6243459889f90456127c236841d0dfa23c416740458c92093c33185370cce05fc1c3838900ae099408287b30e6a043402282250282029437886fa821b015c13387190e3a1c1c37f81af0282043416542cf98f620ba082c0570d3a2f1c114810484cb0e1c1c480570c9227e4126879d11fa25d4132424f8cce19243c5879712ea23bc598869d06820e1a0d3c1a70a6e15241c584bb070e0e2409c8133059e19243338085049e1e741148b8287171d0c4868085059f202c4588b8b111d093e32480850f3a25d43778b3083bf19241c38389027204cc5d68716834f19240ef4117803220fa023c6490e62152c331878b049e011c3f0831f09d9011e398824f0cfe19242a586630f1625d43c689c90f2e23bc48288fd02fe2e141c6883f172e0e2c34e86a10c2e0b3c1668117034e011c3b8858b09e513e630c882e871719242a586630f2e23bc1c6817f04a20e240998b8c849f093c41f86490a96198c3c5897511fa12ec3cb88ef0c9209441c4852f1245093e324854b03bf198c3c6890d11020216333893e803321ec3e180850c9205fc39c87310d32077c3c587970f1a25d4477894b13922b9c00c838b09f205fc323824f05c9191e1c384bb02fa0934157811114bd13e62a484f906661f8227cc4f902fa205a1c5c17f0346113c0be824f10e90b963f183331031068e04082b680330b943cb88ef07161fd417a844f105e10042b380310e3e28343f58c47102600640d1438b8d8e0e1c1c4824b0262113c1c589ab080211dc46885670ff90e2e1c587fe8afb0e1c12a824e85cb1e5c477878b12ea05fc5c282e5049e124e227882e85cb1e5c4778b8504ff0cbc40b424f88021b1c1c38389049604c44d584dd08ee127c35085b9171e18320efc6630a6614dc2a585490cbe09fc0ef8807031e1ffa0efc6c70a660bd4127840100621c7c3f581df142509fe2998d6f118222b454981bd07721e6a129c5670c1d0216042887a831f32bc52a8c15077210546d0818f000e0e9c1ed408584a61f0c32485e30e721cc425d82e5010a09fc3c587970f1a25d447789c9070e126c32388610cd6285434e43418452044213fc6490cc61f9c29985370a96152432f83411016143413f43418a660bd412780310e3e1fac62388451026074a127c2f50a9214dc29988cd111602c4127427f900e1fcc3ff827f01620ee4532878f0925021632485e3105a0bbc0eb857d05de021443e42e584a61f0c32485e30e721cc425d82e506821e2c3cb878d12ea23bc4a589c90936191c3f7880b070e092c3d785370a9222c4443888e8f5f202c0a882ad0c92178c626836d06de013c2038a59007a28f441246478c9205fc333850d0b871a741c383890452015c5e3810584ce04140a0449b8a96240a1a0c6630a6614dc2a58549068206c617a81b08683201c3ff83b90802191c57042e585ca20b20d8c7af03610b9612987c305de15f40eb86490bc60bbc2e142538f8619242f187390e6203bc12988ab0cce244c49f8131089e1e743d387a3111225d447789730cbe02c4200869d0d3e0e1c33185b9093e092c29986fd0886182c20a83e90935094e467899d0c92094c41c88290cce231460342538c92178c34c838305320bbc0eb857d068222c4405825309120b9405680a906fa001c5388b50919f233c4cec7291101233e32487b51072199c49f88c5889e1e743d1897512e61a7c331849f0a6e233a3dac2a10c92178c17781d70afa0d0440588b10aba1ebc244473990ee0d2c41f834510a621ec398833d068a1ce43e18c810e7a1ed44628ae7159e267451a87d50a962efa51ac6c714692efe3248cbc95cf05fc43f47b58c9205fc19e87b5010221fc2008acf133a0adc469878d0cc614cc29b854b100e1b6e32386da933b0c744ce47b5867a0d146408acf0fea35b43da86490cc61e344e48ae69773113c55049df87fa1e3244bc345067a0a6417781d70afa2f0a39cc7390e61170e2e1887c8e63192434c838300d21cc43e347398e7221ea323c0b1095a0ee4323891707a1075e177857d03ad1ce639c89df0f8621dc1a586490bc6225c4138ad3109a2efc408872917630c6c3ed4897912e22041a28853067a2b3c5d88a9f0e53199c49f847301021ca25d8c6670c92369c6b688dd127d225e1a2833d1102192433385890a1a237c4148acf1ad91ce65d8866713be1f0c1a58345067a192439c885710860a6c44b88df0b122f8a44bc5371abe122444b4739869619242f18bb915a62efc39c4c1d8062282a5dfc6670c92162446f85370a9621243fb8b8b80620ee44d8450d8b1227e40be850c93bf21ec1a58c1710ee2efc5c583450f86214c4408649067a3074331878d121a2724333893f1b4e0a8460e89df1b52240c3fe49df93be05ec56787fc97170d2c1a2833d171628f42a48855108230761508c1c947b1924331878d139224344fc8a3d1071307629b854b0a92222c65c87fe97630d2c19e87d11136213417782990afa075c5d84bbf86962efc60bc841089e210a5f1c31510352f0e42e84890ff12efe19e8b790f852ee619e8b78976322c4244880a971719243e887c50cce16242a488de96f30a641778d7c958f14d45634b65894a2e2a59dc3a90c8215940ca8509186213944af4b339b8210aa006c31b1021002e1d483cf0792))) (q (q (ReplayFast.packedGroup 6 0x4643f381af0db6003208cc6670c921cc425d8cf48223192425d87d50fe6054418d87f905260414115879d0f4e1cdc4ba88ef14c22cc41c3822302210416324846d083a1bf448c849f1b0a1c8207cc0e10c92178c00c856100821f0c398834b023206c408280850f4625cc07c88110fee209c6048ca1109106c61a28ad3112e20a208cc729020b0d2c1a2833d01c21f0c39880190c92178c020810510a60d2c2b081190fce06bc0c7800c823304643c541af8fce32844884119920a25d41a5833d0cce04640c9cbb11021046632482a10162197c2f782e9034a27ac43e41058fee04143fc40e18c92178c02087c30e6203840c981190ff9064e33384bb0c92021448981330f3a1e9c09c897511de2cc434e838704521bba08ccb850e821d0c3a28975121a25cc598822b0fce127c23681510df903861a28853069619242f180190ac21cc43e180410232038404287a312e603e43fb88271942190c42484e10cb60ee4657849d13860f6a07cc6490bc61ed43fa8ca1031e20d2070c34b1b360cf43e18731003219242f180270ac2199c02082a1020a075c3ec818f02a20384058865f106a001c1748a9509ca058c2c080f88233010408c808501021e9c4a582b702ee1ff208cc34b107e0d341a7833d0c92178c00c80410f861cc425d82a1020a05dc058865f0232234c4868a3f056d04660bb82550e861c3445c88f90d45041615080270ac21f540a880b10cbe063c07082e9000e13940b180f90b3a163c5b283da81f30a8432f80b105d2249428285070c3a18841858ad701f231ca07dcaad10f9010644080410e79011617a80b113c62c02020c045041619242f180190ac61f0c277873109760ef420080310212010407d810502320bec0ca8cd88233158c4078829032209e414a81f50282069439a82cc820b199c0e7817f0c92299c59e866311fa1b5c5bb8231034a0d0a07dc6670c9220ec4088279008e050441388ef0e760a4c1c38389021629843d4805704460462020c7310c921f0c00c85e30416158c01889b10cce01140e7817f0d320e0c02083b901f60414042879d03261e9a082c1cf02fe1cc425d8d95020a36943f340fb8cce19245338bd3167a198c3f386d71221010601889b10ac6311c1d28109004e20442cf819104f2096c1dc81f5048624a41bf82210636012402040459102082c32485e30032158c0e787c302fe13bc07d81af089e0114420885504ce0a5441789af1306190c17d8941167e24f2022c7310976082c32485e30f8603ec0d88267006226c416584bb0c9204343f38663008a20a4112829503be1ecc3d688ef042a0e1a0efc6670c922cc434e85c10a22240408841b1907e06be3e180190e621cf4084c2f50ac6009c01887eb13761d4400381f90152324a07dc6490bc600642b181cf0f8605fc27787310362113c0d787310c92178c10584bb01f60b2c39884bb0f8600642b181b103be099c18180270d320e0c08687e702a203845a18007054e1394666837f021212b44eb86fd0e8611b41fe41df8e621f0c00c8563036220fa07dc7310f8619242f180190ac606c422781cf02fe13bc07d81af9082099c41789af0c860bec14d8941058d03ee39884bb04161f0c32485e30032199c01889b103be0ee413380fb035e0b2e042891302661e743d3813912ea23bc5988387049a1bba0d7c10d0fcd03ee2b18031188e0e9401384010606054402280e1168620d400380fb0dfa129425681af07b61d443d8858f0b6e182c3b681a50b72146a133c6670c920a443c08b3c84cb00944ac425b84f206442cf8563080200c4568860b136226e41228525127607342ef8929000a0a9c18d83d911c60c2c37e84ad01d1082e1a58345067a1f0c00c844f03be20ec449885483bf2b3c41f40fb854e11e41ed867b041603ec18541af8ac6127c25284ad0d360f6c3a885b90b1e182a0a0c6670f4e1ecc5348a110d39045e2788a68820b19243c5879712ea23bc2e140a58c921514382404785f6159c60e4019803221da022c2fb18d1006643d80a5008a045c39c8019008e1f0c32487310976050457381050cc61f9c2a48a3505c90416324817f0f161e5c47e897511de0e1c1c48057020a14bc30b8b2f0231069e3f983330fa905060528045022e1ce400c80470f86192439884bb15ce1b1c0a0810d0cc61f9c29985370a9205442458a351116136426f84a5095a101c1fd865b009e06ec65583da8283192425d87d5021a28d42238662821b19243c5879711fa25d447783890a5e275a052c045022e1ce400c80470f8619240bf873115ce05040d386630a6614dc2a4810d014a2ca427c8401006228341e883b910410436403810d0ffd069e3c58797032723f44ba88ef03bd05065738045022e1ce400c80470f861cc43fe844f028206bc200856700620f440c981a70e86234c112817d034508961dc8834834f100436381a68327159c200803107a21a6417d83b9032506be32481af133e20bc1488081174a313c47881330e421b6447e87450de60b320d7c17f0c9219ac12d41418d8e192429b86630f2e23bc1c38389049604c443a84010ace05020d3c3870712092c0988141935611dc468410d88021b1c32d8caf07721e3c4e183d107b6245c2d085cf0c0d029639086d911fa25d43a281de808b045c39c8019008e1f0c32487310bc6069c32485e31102) (ReplayFast.packedGroup 6 0x14ec6c646a396422354351471f91de08bc1c7471d8cd2362a38cc19d0a151c3632f84628db7098c36d470780620bf40fd411780461e2c08b86628e0b0094678425b836a096a37fc64100f6025415b89c10db2140c3d18d1c8dfb1aec50146fb8b0e2dfa37cc66b131912863ab84a08de7193446f46f193aa24cc06846ef93d227e2212c58909e50876208842504391b8e1778299000a02a44bf82e28db704ec1c746d788360036229800c8dab1c6c5f4421d8c8218cc10e422f8e2223bc1c381d903ba043c11788f88da7236c34546a38a9e008c0bb8587055e185c46f46a189c22b320b5c03105ea197c058816a8d13008c20a843f138612c4034412788d2049a010c197004119e62ae8cfd15c5191e20b80ab088918661b38b788bdf11c420e45e38c8a0ec40cf8b3f0f05170e2e18af68b8b335466b45c38b121a222d8c3c7086116a6149858b804631122bec0c100da31222bdc20f055d14be47286628a3726441a6c3a90046292c285853302ea0d3228cc63309d62cca27cc5bd03521462278c66b17f112260bb81d888ff08fc2bf44478cd21e0218bc3170fbd10e62078d04886f0a6425f441d8b0e1a2a1fec4050c1d0f9e32d840f0c720a7446341178e421e7408b82ae876f043c47c435582ee0a440d586f882270d5418381130d3d0e362f685f30b7a01621a9c29905da2912184c53714650c16184823f041908b61a98305045a1a721c5c411181a1274608437f80460d3e2a28662869b198c46a82b686870f541ec85b086830f541ec85b48437086c185431d8ac6300a18dc58909e90c0e2a58c2485d30a641768d2285cb1a1c3458669192d0b4e4b089fe859f06542b181fa859b05644998068817f0a6417582e0817b1dd42e240bb817602f405f8ab0817708c41c480bb05a509361a3824d070d0b2e2ce86108593165c5f74269854a2c4a030c06104d207ca15fc33f163e243c5e74289938a296a133c9ed1236246212dc18503e509461f485b2849f05f43874231871223fc3af421d8e36142a10ac5831309077e14a81de841f0a44149883a841726445ec8591115107ae08f837a83bf2aac3998b9683af16742b0860683ab08e430641b184ba21fa0d7ca4110f1069e50385a71965063e148883e823316145c04111867e2132086cb090c19042614c848910f904163348bca81f319e444140e1862e1f82042c643127901462bd820e808b113c447402787ce29aa006c17f10fe009c0288649001a11fc331400d801a011419780f900a21e5c4778b85102d01160228019001a166c39886c7010a038441640f9810a23a2070c6490102214c1a2866b12321c8436c88d312ea1d143c6869d070e198c2dc824b1a8102163988019001a1b1c0138051008a18ec3248673063a207445d83190cc61e5c4a58085105902363718504810b068c227894e804f01440e7800d0f8605fc00c8731070621fc31d859b0d8e10042b08027157e184430388f3043a08ec1448159005a2d8c4d583d10d2210dc21d843901a6036431c82c512b20bfa028c17f10fe014402280ef001a00643988383010a1ff43638cdd0ac616a419a40858ce61f4c2438b6f0b361b1c55f80e080a31f0c3988019001a011457380ef0c760e0c2cd86c70802158455f86070c22141411d821d00a20cd466e82bf058a0a2449d8bf480a305d4363867306321a5c23680510fea00c40f58cd280a3020436e81a2808b01445dc8051001a011422782e4808b014453c804504aa003439886c700321f0c324815109160c7c3e9866511d20e1c5f2874080a3011400c800d0f8605fc398869900a21fb4046879711de0214082408d82a20ef40e78ca1115e30145ae83b9182a070c0e280b10f1e001c48b808c810b1fb45e6831f10bd014602281cf001a1f0c0bf80190e6212ec1c1859b0d8e100451a8561157e181c30887e711e6087411d878b0f2e1f5c144897511de22e4028857d04a233ca022c00d0f860064398844f010a2a843ff87e3063e1b1c66e83b7191205442458855105e05d402286d51081021600687c302fe00643988085034e03e43f681058666208a07cc5650d8e28d42d487d6810b1cc40bf87c3001a02143f38a3510fd0386642856312a502163cb88ef001a1f0c0bf80190e6212ec0708387021a092c07c80850fda20242b2803105ea26ec42289d081c30d141a580f9010a038442f40f9909628d43ed40e1810a0c7c3f64085946a04243ea400d801a2202020cb09102d003639e8667008219242f180190e6210042b080e101f20034042879d0f4e1e8c4ba88ef12e62cc434e8387093e16e4125860b0b3e1fcc6508b891041003639886490f86178c07c80e1003215842008667008212ec0828111001a063c164824f0cc6328408c81af16621a7424f85b917121b4a0d7c2c90f661eb44778735121a0e1c53481d50b02352c5238c3b10b9046641a822502322ab20c7c7c3031e20443ed832d104d063e0eb882c801b00643e186490bc601042b080e1020a044439880f9080212ec00682c9049e06bc55683b9023330ec3c783d10382245a088cc6b0fe9041639886490f86178c07c80e1008212ec088826703620414687822a820b1cc43e180190ac204643f38ca102a2041441d818f10b906c632487310f86178c07c804101c20444133800d8e6219243e185e301f2038400c85610802)) (q (ReplayFast.packedGroup 6 0x3443b481b9062215c421827b11310f8e5c387c2865f0f8c31d862d146e169c4e78ae90ce60cbc192881b10ae20044348a0f0d4222644228b9a903718ec192862d146e169c28583a5139e2ba40068b528d3f2e1c3e343e38c762ba44e78a370b4e18b428583dd074a0f8c32486730cca0cbc34683251592215c442886910360d145e684550e8225d434f849f09a92b261928abf801a219204fc0ef013d273e31d866f11da273a00ec25902ee00746bf492b87f628fa233c4a91acd119623284669243158c490428185022d9c49581fa9573100c0ae84dc955b0ee41e44aa7832a26a2550c4ad009e245c20183d0952b187c4628a938cb60ee43ef85d51b81198620084a507721f7c3304a7982b60352538c401012e0be40ad80d509be04ac23a8a7f11a129ae22e84650855299e2078c4294cb0fec24084d494bf101c5174a4b8aae13845254a5d877210fa033c4d900ce13524a7c94f14ee164434b4a5b880218421e7c3d1175e0f3a52cc4ab0d5d295626a84df02420574524c04f14fe173c3074a3f82b6137a44ec651113908b6335822c822719ac08949d587061caa144c3d5051126ee17e89d489f314fc27c453d8c9e14f2487c567147d21f617e89ba90f3055c48744f18ca213c237cc6510df1075e1fb81d68d9f1b0c43e42cd80960b3203fc56300fd01a63648068897712ec36741618976058224cc4bb0931125625d84948da312ec368440989761022206c4bb081912e625d84b8892f12ec24b44dd89ba21e226cc4d910f1135626a887889bf137c43c415982b221e20aec15d10f105160a288788293052443c414b829621e2252c4a510f111e623c887888ef11dc43c44d389a621e223ac47510f1056e0ad8878899f133c43c44d189a221e2203c40710f1100e20188788803100443c44cb899621e2263c4c710f112b62568878895f12bc43c44a9895221e2253c4a710f112ae25588788993132443c43fb87f621e2240c48110f1121e243887887eb0fd443c46c18d8221e2242c48510f105460a8887882a7054c43c448b891621e2241c48310f11b1e36388788d7b1af443c46c58d8a21e20aac15510f1291e1f48c588dc3171c3704a458046152c331878d139205ec52240698d761b1c03445f184c617c2522cb7d0d2d1f4e31d85a70fa5290632d83b90a5928fe141899c908b33b444c47eb8a4e1fac2b78844919f0d444674a3d89c60d32034c02300d237343e14a3b88ae1f0a51ac3c1086128ce3258308943b0ea44e04a1b8c36323250ac5830a8e29724eac93303722b244ea4a138cb60ee463b4a0d848a0732503c56719c127fe14c82ed058d27ee14c82eb058d27ae2b089e693af060c0db855d1959274614e818305ee0b1a4e3c391058d14c62dc85309387159455e49bb82ae330a4dcc2371b6926c601581fa935f16240be853709f919e60de82f105062c0c3918678935b0f8c1ef83d290c70ea43208863030a065c4fa49ab99ca013a4cfc5890ebd267617e8b2a931b008c4d6498389c218e24bfc0ad0b890b4e169808b115d25be1dc864685ab0bbc14c82d492a71734357494f8c7a23b459949418cde139c2e3857e9277157436482830b22171c30449398d922c92494c4e90cba0a8c31c492582d60eec6194923804614dc50e8a3a89130964244491f815a0b7a13dc5bb004613c413d89ac845f23bc1c78177045d24561f886fa922706ec0274911812e0d7a487c28114b116be10985ae9203103c47fc65b0c7123e60be8bfa91e708dc0e348e992b202c41798cd48327064c41d4445992a111243ec5d106d21ad2287c50f17391b8e28786e282e3143c0b846a18d4221f21f3c3e710f919e633c887c85a70b4c43e48e38a1e2eaa0d3c1a710f9136e26d887c919f245443e48c595aa21f2460cb8910f91a1628786848e4f1c9c43e48bf9a1a21f245dcae310f922c645f887c915f2fac43e4181830221f240ec81d10f922a628788ba912f2bac43e47b98f7221f2449cca510f91f263e4887c911725bc43e46a58d4a21f2443cbb710f9217648f887c9093367443e4845943621f241acafb10f920965a2887c9047271c43e4821954e21f240ccd1710f9204655c887c901f292443e48099a6621f2403ca5510f91fce604887c8fdf143c63147ed96e621f23f5cba110f91f9e61d887c8fbf32bc43e47db995621f23eccadf10f91f5e65a887c8fab30dc43e47d3972621f23dacbf310f91ec6600887c8f5f2ffc43e47a996da21f23cdca7110f91e3e28789388193032443e477593fe21f23b8c9fb10f907060e0887c838b071443e41bb837621f2292c52510f906de0db887c8387070c43e43b9877221f22e7c5cf10f9147e28f887c8bb3176443e45d38ba621f22e3c5c710f913a6274887c837b06f443e451d8a3a21f232ac65510f9196e32d887c8abb157443e45598ab221f22afc55f10f915ae287856a8cbb197443e45578aae21f22adc55b10f91db628789288397143c0e541c98a1e07222edc50f0bb5073628781cc8a6314c443e452b8a5621f2294c52910f914b6296887c8a4f149c43e45cd8b9a21f2273c4e710f91386270887c8bbf143c2ef45698a1e15a21ddc50f077515562aa887c8adb143c2b6475f852224b40be8d428eaf163c30347398506158c30847358336138c6eb45f18a8a17c2399c2910b151cc633488de8e53) (q (ReplayFast.packedGroup 6 0x78632f80b105ea35f431b81e112b2110c66a84ad02b226da0f0c0b110920bd416f81a503c2192c29b8d4d0cc5078650f80b11092249417a8d7d0c4618d44ac89c312b504964e1800681e31e5c4a588ef0f161cdc6cb812501e22462092c66b068a2f4206ec64505d101e613282f50a6614ec2a08537111a219c444821100f2037400381970e0a0a143a880ad01ae025416d8017110a0794283844b1122304c30084a906f2336a06ec5410a76223429b888905ea14cc03c8a2504ca219c00082a50152037444281e5112228243a9875101ae020c22586c102b20fb206ec5410a6e222405485330a76223403c82f5136901e6108826510ce0bd4012802b000e2a9c15280a9105e1d4c448807902ea078416f833d03ca021c4d380dd024a013c1b68855052619ac18387ab14d901e601580250422001c15287531122099443381e501520a9401582f5010e269c03c8b0f136e189c07284cc80f300ac17a8079024a289c0f941e5801a221203cc0a9054a009417a875103ca342c09286291a4e021c03c421185ea0a8c0da818516aa096c11a875104f202b468582df0c360dbc439821084cb099405888f684cb099417a89bb0162197c17386f113c6319a5d5c40709bd26ee13281b9175606d40548c6713752eae0dc893305ea03621b3c36711052e965758696923f0d9448f4aed85262bb25d0c15b01b51bc617a86f091ef099417a81e100561c8c16f42db8c36189c16d455180620362132c551037224cc13282f50162036401588f6937724cc17a887d09fe03522a8c26505ea2aba16dc5511a4d099617a8265174207c44dd82db01b12e8613289cd028e3302521c565186102264b8808893fb05640a4804e920727f448141af8cae06bc35780671486136219ac21306692e7607e815e94870de4521824703d52e660ac840309b92e5e27481b7148120965208825034a2e4e0518b109723100426f4b8f890625125c6c4010c0d0c5e5c6830d062d2e366158850971726643e082f70f6d270e0cb89c2941b28b45064b898d922ada5c1c6cd02b60e825b9c58916e50fb6203802b00d618441f6804297030fec1d94b7f894a0f6a5bec59f110d114614f845096ef24cc06d4b7382fa13f2588c0231621111631b829f08891496292860a96df15944f348f78cbe1c8c47b826a96db159c20083d2859b2a6c05882cd13a52d9e2ae81bd0fb52d960ca864305f6000c012870505aa07dc13881cc954f190c17d8aa696c718f4241869682a7054c02743dd8a060f743034b5d88da35624a9c4a712a526c64d8804e96b3052c25684dc96a30c4c42b4b458532328a5a1c5670506234259fc4d907be137259ec4870d2d2cce32681188e13161447245e9858a07ea250c5e909421c2208cc5450232198a597c6690de504663c689c9023102961a280a49657190c0cd87b486fb173c2e6837c964b196c1dc85d48ec7052c0ae804e8c27160c67d87a30d06184c1a7876317b92c4e25284d4956f233c5ed40bb869602ea4cac4e1032a190c2ac8995156d2c262c48bfa960710041e84b01880e137257dc04b08112bbe46e8b1e94b7159c52d48f591ea1c3a575c477090e0f6a408c8cf0c761b1c40e416589c2171c43989f70b1e19ec2bf8811000a05940e94aa196b21372220c46701f702c407d83b908820714550497f809225fa396c0b105e6056c3964ae7805a1c8c6be4ae3812e0be406a4adf8cd2170a556c0970c8a0be454680db183e10d2233c55b08021f7c32d83b9155a03ec3f383d1074a07041ed89170baa05242334ad588022922568c4010ab60ee45248aad09be0f4435b8cd094931b340ae814b1491133632088730999002e1dc800a959f104423a8788959b0ea46d189f714311986207865b077210fc2ad8660803b01f400e4ac98532197431c47578b8e1d5a52ec4751821254e32a8952918b196c2078a5c87cf23141f34a198902283e23a83da93c3098c1c749cf99761d0a493c4a707b5233e13d8a0f10c9206e02585df0c19124e24988308fbb234c348c78d19411a36331832f89da1e2a13dc325065e09ea0b1c16303910cbe337867107b620b4574832b0d221a341978175139e19cc15a88d30f1a2b6c3ee881b15460cac33989cf065e05d415a88d30f1a1a343488ae915b61f7440d8b87089e112c49587c49037221444c84590f8e115449547e387f6137a3eecca10fa50ad615782b705261f7213dc27b0ff900160008005034109ee1928a37172218b431d827b074a346a13dc68d056a09ec41642b5972218b42b1828315de32c213dc32b065e05d44e78ae90ce61994312862d056a206c44287e310822154446808113c2286413d87210a66233a40dc81b0a9a21fa40dc649089e215c421881b0ab2198c467878a856b0cbc0cb8185000e273c15a888d089e22623d9c1bd05cd0ad6574832b065e05d44e7866d0ce219bc33986650c4a18bc318892705e209a419e836506c603ac2ee82b5037a222a15acb990f66252c15a807b016601e2434c54d0ffd0cbe197882d0ce219bc1ed862d0c76169c28285330a160e944e7867310d2162c493c293116f22dc42b486990d2273c339892705260cac3ee49278c5a18ec2d385050a662ba43248665124d1f7642b80810fb90a2e026828a90d3273c338866f0c5a18ec50783db10d2169c28583a516a5283e4e78ae9108b) (ReplayFast.packedGroup 6 0x29fc3028a3709b9307628b87fd035620fa60ac7d108a6226a604c7c508a622120e6c1cd03f1081627582050afd21ce2b18872980b109c00b8c709807103c49484f512be05d44ff4199862a0c8442841878332061c4b8421584c60852502c18703a5205e1f283e90855066e0cd8816937f281440b4213842626fa1a1c2130685142e109850a96fb2df440b410d821a205a600cc8f102d0a2e109828a9243248440b4ae595ca205a002c2130009087610e88168303060440b48099012205a3f9c7f3102d20864108816910f221c40b425184260942182c21306090d06109834085cb084c172416d82da205a10dc21b102d1dce3b98816863b0c7440b406180c2205a164c2c9102d01fe03f881680a3084c0284047808e205a385c70b102d2ffe6948816916322c440b47f18fe2205a46bc8d7102d2fe6617881690bb217440b471b8e36205a561cac3102d2a3e547881695eb2bd440b472b8e56205a505ca0b102d00f601e88168403080440b42198432205a136c26d102d010e1098042840f081c40b4205840a205a2d9c2130b6516662cc88168b2f165c40b45b5842616d2101c203102d0cce199881684eb09d440b41a18426068201fc213007d0836109820c8443088440b45ab8b56205a2d6c5ad102d0cde10983368673084c19c45938b26205a2d2c5a5102d087e10f8816830f061c40b41998332205a0cec19d102d09e613c8816864f0c9c40b432d865a205a19dc21306752fd660388db194d0d1e34e8aab068e0d2405e4a598cae29625f9c40b09b91b4e3698662862b0c5440b4aad897a2ab25f7c19512d92fae12385da8ee713ac3b949d593aa205a1efc19505360b1a104c4dd09b20f7c20541b389d606cc104817297cb0bf402681471615250e20789428ad307c40f980310ad12f8e1dc865b0abe1bc44b78a83000d2f6e03d87329523191404b840f0862056c17c8ae312da02ac0c581d28e6b150c3268a910cc5066e0cd80970752287439a87250f052a463268a9084af096412b80bc97b30f7c1ed4bd181b201b406d46ed8cd21bb2190c321102d2f1e20085610c212876320863318ca287236ac6d5102d10d617c809712c210d25e1c88f1b46226a40ec4830c7a103c40e469d8a861934683453191fa25d46a5869d034a14c25dfc25918b92ee64b882a50c712ede12e854513dd1a9625284d885cf0b9c352428d8c7a0a325d8c4010ab6292258ac5630119088e11187169403190c0ca8b148b3b28044d943dd8b3a0f721ffc3ff102d2ebe36084ab0d692eb62ad87ec973f066c40b4b978c8a240255ec19f0aae2af25c0c735102d2dee53a89dd93ba1e2a2cfc59f102d2dde4828b6b8c962dea56ac40115a906be25581ae968b299c1af83fb0182359a502c56314092cd60ad840f15592cae24083da962711b426c47e58802292458887d788ba13723d9c7d70c762adc3f287b29623100451f47db8cb61f6a587cb2b102d06260c488168e4b28a46cc841116d51c4e2c38d190e1d1b9e3928a6c83ff13a400340398dce1c4c01c81fe888f008c22346538ca6314a4bec259185106460c88816839b28b40e646fb8b0e1bec4be868a9607153c20e897d15c3161c2f646a58d4a22ea56ac9fd09b926864198549105d253e14a835114c120762008b13129d0fd61fa83da9033268440b47b3919e207238cc719102d06f63d981bd10311fae27087ea953726445b14a6388a61eea13ec27d102d24e62468938861f0c3c40b4a378092051c09585c4937f26fc106823d0a510ca61948816944328dc5b14a018f1a272450045158f6e30cc40041e5907e07943e1423383c620ea0a9c2330a2905160a28152914710045c0486f88a225a2354ca210811035e06a8d2101ad18d62a2858502fa008c451448f8c7a18bc33786711b8210ca1bcc1850c69049e048863d091e0de40a88b8f024e1aa44374a31837607c24eec53b13b9289e3268adb0f162414531499d83762672512c5d506bd00b617c8097005a2dda504c6450756027421848158bc220542b3860893771b242418ad5172126de207865b12f126d61a785830a8a23924d3ca65141e13521a3c347173d06b648281ac92cf025c216495b812e0bec497436f85f600c41b740ed800203b2492c4530031246642c8b22921706ac650890b162123de27282a70c71142e27085090a1615542d9489192ce259242cc62318a921260348ab68f57100426e4627919e189a3a9c933122e2a6a173c1bd0abe0b9a3a4c6cd14b51b3e36186cf0ec63562133c3a9081e368c218846d00f6099a378c55f172d18d62728b6e8c4f18ec4c143ed88f619c42088c40851b11ec146437982a2121426c436f8aca07ea1b6c6cd0ec60e82183cd2f1baa10ba174ca310e39048e091846a85cf0bc41b28723139a2cd216ec4e70afd096e2b3825a85b711dc6ac421185ba090c02789170421017e177829900bd0b5e056804d05de0a6405c82d7060e0b9c16d82e9058d0c1e322864300310b9e16b82e705d3025c42242e7823e02b417780d485b70b7c17181630cb90b5e1778b4511050a163a4838884b700c458141e185ea078455781bd124a2acc0f241e183c202c417a82d7193d07960f0865f01620bd40f28959155e06e40de823513a6013c2a8812d07762b8211ac02b0423056406c41e583c2197c05882f519aa21640ac82d713a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188420a8c130e4d08b631486330cd614c2089cd4b022608b427886f90a2212821e5c4a5112211aa1d6c6670c922f041498975022d0df63208481150d0cc632283e6860f0d4444e42d988b221d205bc12905b201d405b42c187ea1352100c9dd161906be2a283f883470eb438c41518c821e2430c8633082627ea093c07b00fa047e37d835e81ef155c32d83b90f521faa066c2010afd02ee2e7860880cb02ec0328be6819720c4478884280cb1b1c03280190183056c61b40bb8c7a1b1c0328477156e0f5440e8a6680330064416886500ca1b1c06083d51442168c208863d08ee2adc05d87c3128a0fb437a8d2f000e2e4403d80cd019604c40a486bf10261ff205dc1511106219407b80bb107d03de03284a5082a197c07b84630f8503de08f806508ee1294338841508d61b1c07b84d8823f02e40328477094a19c420a846b0d8e047c26c40198d8e019400c8477094a19c420a846b066230dc05c811f8236019c0af40198c7e019423b87c312220194363847702a2220c55b801881fb249443b40c18d8e019423b8ab70795019636381af14fa19bc2418a2116c60fec06086cf00ca03f426a8b3902422e7207ec6cf018206bc53e86c70cde2d8c3398483060e19b409389fd167209b404b833481831b1c53e866f09062d8c3178a21164e0fec31e80fd0c22183428e80c101fa1b1c0d78a7d0cde28841fd86110906183428e851f16c619cc59381a30c7a1b3c08f82c1130215f41af42c185c20b041af411f823e0df2367c6c714fa19bc24187e3144119be0d7866d079503f607e866d8d8e06bc0a88883156e120c311cabf10ed1816573887681fb03f42c886c7035e0f5c51083ca81fb03f40d786c707b6168418383cb82a2220c0fe8c4110ed0c1e53b8b6281fb06bc36383bb07960f6c57585a1164e188c43b863d16c618bc30280c186be26043f180fd01820c1a302c1af02a20f2c1ed85a10d8e188c43b863d07f61fbc2b58aeb066224443024623835e054461e88828c0b0fec2d0815115d61b1c3f184d502421d4440d815e87971b1c1eb8591144221dc363859107ae28840a88ae7110509ee4fe8b0a83fb21ac4928894835f06bc36385e103fa09ec29b878f04ee082c2008bc7056b2d6453f427b835e07f415a85330d8e0f2c31d827b034e204431183da879707f40d782b50d8e0f2c4028ad11b950f2e0fe81af056a1b1c2a5854915a21ffa15ac5330d8e120c55b82771376372c3ff8549100909de29b8543100907f60d786c70bc207f42418ab7056a150429b820b04ee222215ac6c7050606bc299893b14f60ad20feca7d03fa24ec14181af0a661b1c15ac61107f60f6a0fec283035e14cc36385e10a8214dc10582770c2222241fd866d07b506be0d781fd0b2219bc6188be683fb06bc19583290626054444185910cde30c419283d702b60f2c4a0893b03fa188c3dc8605080e1b3c60b82b509251b3e47487d4856b2a2c15a87210e6e253c429460592761b1c2c886230b8e1b84306839b0c09188e36386228797056c0d7832b06520c4c2c8866f18620f5c0a888830d8e1b3c2008b5909ba29fc30685cb009e1e441e580428d9f1f8419283bb0d9e21dc4528325089e20bc42a808106a223c439088fd12a22c42367c65f05e602c432380d519aa028223fc5cb08fd19b62c883d709c618ec58a46238802156c37042778506296a0d7ca7d02a2220c32486c707b6121c1fd832b06261f840d787c3070a09dc39089050fc61d8c1cf860d0b72144c2e74385864a20b20d7c6c7090e24aa0d1c6230c621a5a0a8c151070a1684493866d035e1b1c3678a5f034519b60a88aea870b06bc33681510d8e0e142038a2f15d61bf40d1861b095e26aa1c2c1af02a21b1c1c2876315d6137a1c2c27315f106be0a8866d0d8e2bac0d741a38cda1acc35a861b0bf2280a0a8c5c90d8e19b452c400d8802106c00688830d82202c12a817702a21f840d186d90e8a12ac56a84dd0ba204c41c28bae82a310040a884ab18853156426869d10151486290803b1129314e4158d6510e119460118651104d313e022889a97ab008c5ea40198032219204dc09b0fc131363ff845515231ffc22c87b715222cd261ac5891869035e05480d69893103c514461987522b3c36a42cd8532186432f82cc988f29fc5c14c458386001a621c6c109b925de321897692a7254c4414b11889e21d4225815b1622100426e845d16861ff2620cc4111050f3e01885670fbe196c1dc8689079d31062778c3d88362b9e4928864859b2b9c1664c3b82a21f8261cc46d08e210b4048c0910fc1022604487e0864f0c9c3f04c3788ee1a9241ac3ad106927960c289e49853196c61446fb890a1f8227fc9fd01b6035401584fe87e70fcc37d43478c9a0d1a55ac3330fc105560aa87e0860b2ad4429416f82de0c12618c6cb16c527ee600800693e70a7462f44358752190404b89f308690f1632083c513f500b6025802c985f1af45b14c2b8b3e1f623b8c40f0ee130a6378896f000d30960498c56983f09e452d421185320bbc0f082d716f208445574bdd8d9a2c4257dc24713f91d9e2c18af30ece2f72566cafb0c151b560c486d485970fec16548d98506158c17888d906d928de3668475094a299c26c861b0ec625241dd879a938315843208acc9033167c40c85031a5a00544e0460582b6) (ReplayFast.packedGroup 6 0x14a450d807b107e25bc1928225129e1cca11ec49508f61a4c34a8329062625bc2ad86c91b82109c21085c70a361b8411e8a35041a05a4295449592de01942ad832b0cb60ee42ea86b70929262e1f6887687930f2466883d091d713a447548c78ee2231c462497d8626214a3d9c065119e1ecc2cd8555034e171c303497b889e21da4b7c87508aa01924b6c55d15950ff62ad83fc92c70064416494f8a662902061c0ad018605b24a3c6570956255a4a0c49f0146203a3e0c55b1719002e3e082d908a6155c00588769277024437d842e927312ac26c492b840a147c3b9492781220d7a04cc09912e124962c08587032214121f3c3e70de9248e1b886b0923f024437d842c902f103c40b8a669223103c3b888c5142604ac46cc4c10971231e09584b8913b174c25586ae910705d40be806115ca06ec4d8403d807a01aa3f0c40300d50ba61a882e88da31abc5f586b284a71d4412946c58b260432361c59307b508fe2e886b083ab187430d861f0b9215fc358823f009e101c0ea84de867710045c8856709aa048407b875116323702077c0ef06750cd60778334866f03bc19b416181de058224ac0ef09291266077849882bf03bc0af433981de0ce2050c0ef0141125e0778496808703bc021403f81de00fa074c0ef01d103ae07780ea81cf03bc0734107820e1f82196c32d0fc1122e24587e088f311e43f0403d807a1f8207fc0ff0fc1026604c87e0820304043f0410382061f820a7c14f0fc10c7e18f87e086230c443f0432b86561f82041c0830fc1023e04787e08d331a6436844bb8d3212ea1c0c699070112e634c84b88bbf1a642ef45dd8d32177235cc6b911051abe35788828d671acc44146b18d62220a35ac6b5110512be25788828d771b1444145d38ba6220a25ac4b51105175e2eb888286e70dcc441437586ea220a1b5c36b11050da61b4888286ef0ddc44144b18962220a25bc4b7110517662ec888286c30d8444145d18ba2220a2e4c5c9110517362e688828d5b1ab4441437186e2220a342c6c3110519de35d88828cab195444146758cee220a337c6751105195e32b88828cb31964441434d8c820d32133c64104cd08be00c822e8a630a9429844eb89d61a1206bc00101ad0e5e1cb866e871718cc1c548198c82206244ac26511b114fe29f897c84af096458142298452095a0dec1e10379119e2a78b2e82cb15540b243d587aa119a385c4130e15185625e86149123233c54d44ff85ea13fa166c2ef059922262a587fc903b151c5df481b83122ffa3a9c2f30ea518ae2b18b6481f7155c07d44458c56111233dc2fb1329069e31d81a68a33187c28c43338c8a0cca154c67d05510b7633d82dc8c33190430c48138c8627ca408c63d1271201617d8c2485cf0bc417343df8c860f7a3f7c4e1157901e603c878e86df06541b7474985061d222f1c09d0bc50c7613c831c8fd7191446347018c821c022bec97112f513be271857c841713bc10547e58c8a24423eac59f137d1e16179891e81bb027406e477f8c7a2e3a339c65d16cd18a632d896e85ab190c16a451b8b2225021a9c64306a509a632f8268894f054443844858aca280222ccb390efe283a199c95f0f090c2612e8bed1b1d0546032887e828b18a430d8c6e81af021c06b4127828a1f8207bc4a71105006600c845310ee115c16c8151024e03da0a8cacf0c82120c3c48d990c6601ec28d40f788ae114c43b801908b20b644e0887f02a2097456783a90c82008c5e1848509021f841ed813713e203da00cc33310f60c241c1863510fe115c00c40b58cbe02d42568442866719cc3f0887b06661f52339c87b026e114c43b80230ce627bc22b82d90a8a14dc3f2467380fa114c43b845705b219cc12e89230fcb198443f467388ae0c241c1867310fe006600c88808ce701f42a285a910a61f542298877017219cc1bf414191de05023ecc84710b6103c32f8dc882a31904567871b02a2121424087e107b601f451e47d5861222021bfc7c30faa168c43f85810fb21514472837e8fb31f0c3ea8bc510f51f56199814d0fc2115c61788831316214a35ec6bd11050a2632083d705111ee62aa84e30b8e14a23d4c3e50b651d5e325854304aa27ba3a5c76d044108be12a822e8e871e5c3d38b1d0cc51c9e051807b15611c664b189ef0e86243461f42dd840e0b72360c6c11105049e184845310ee21ec22b812710fe190416c8acf0752158420789f706fa0f6a093c45708a621dc184887b0c82178416c8acf0752103c6d1812706fa11b41ed8d4901ee1e3458644478526111a184c45708a60c2416c44f38046199c3c081168613008c43b89b510fe198420089af0a6e0c24331817b0f161e343fe8905139209e42b38513142213ca255c4ab11051bf650486cf93a2001a354c6311609181e35486068d8f104423a842e8d7f24344f6466f8e460e4c20386108cdb101464c463f89ca062c4f3432386461f822bec597180114c62328b168a3b26e45668db48a231d2c2bf420b8416304c45a44f1812e0be44b644a1928e1f6223ec08108e6352211ec273047a182c1e0852a888310045d886cd077211041e884df00662c9443644638d9a10043ab84e10c8612743f283da830f28140c3843087f30a8450b43f580ca223a1f6c44b00c90f9e23e87e087170ea4310838a87ab19741dc896f100e)) (q (ReplayFast.packedGroup 6 0x14e43b088fd081e03146a5884c81cb22ac430884d06a2077a062c299168100d60198a0913820fa425f8035001e160403284cb064216d402185730ae215d45048645079a10043668b5914fe0e8430780c5058a022c15e80070c7205cc666865f0395031629986cd08022d6453f83a1061a2704322806508620f1c1e1806b0e4611141638175199222ac430884d09ee01166988bb4806b1004366806505f2056c19184dd01d6117453f89bd11a2103c32280970b622e82019c00f0b02019401980c50ffa22a401a847510ee332402240358066031419187fd001e0fa423680650bc226f401a820b1669031619082f907d201941418323018a26f452e8422818b01941ec83410922158c24a4033801e12fc2c0846d00ca203443b80c50a362a4401985bf153103162fa80359152160454c40338c861b3417b82830ac60654167898f0069003e1f480650066003c1ec80e4801f0314007855500ca0fa410640c580661b3425f83e900ca10042ad860f04fa03142ad84bf09c21fb2007c00f05f200cc1f140b7970e2d5a007c6cd006612fc1f48065001e183c13e80b7018b0d0407240b78d9a003c52480330b1e0fa403284b30781003e366803307d2019430184c709a20c8c19083a1137a0d041ec846108be190c270800f057623fa007c4e10c86142c49e800f002e036c16380b712c900ce2fd857300660a7c2b88b968067196c019409d8b023322019c4f50bf615c42b9858f0c8a11d436684bf07d217dc294809d08022ec41e684dd018a21b400188eb084205a45388032813b1914366840f11d6001c04e8c87151a031417b8a4e818b23cc06245f78bf615cc2c786cd0b020194299855b113a2cd466485f5929a1f42295c2f9170513d62fd85710ae60a645cb44bf8ade286443b84bf09ea0be417583830b7214ac2298b8b0d3a1ef2295c5f90ade17dc2fa83e914922a8228dc065110113d625f856f0b720fa403284f505de0bec507851b10e2315442285cc8a3713d42fb851b097e17e42b783e90b0214ac66488450a86266228dc5f90ade17dc1f4851a8cdb17e42b785f707d21604236868b0f4e23bc550865702622d2c35944bf897e13d22fdc3e9141d12fe2b783e9097e283c43b44bf87d215bc2fc85f7097e056c55044bf87d215bc1e0841b07d215bc03284bf0b6a17ec2fc85f7137a117422f866d0a561b5c386883c8cdb17e42b785f70b720fa4336868f0a37173c28d468f8d3a1b5c3fd466d87d217e42b785f70a5517ee2fd856f0bea01942488494897f0c8425f84f50cda025c322821f1b0119b6432859f09ea17e42b785f707d203f4295c5d10a3727f455044f58ade0fa427a44bf8ade0fa425f84f587b613a623a8be6897f167c2fd856f0bea16e41f4858108da019425f82450b9e1744274827715323152274c49103e512fe4fe85f90ade17dc1f48aa089671f5c4de44958c8607ec50389a9004a35cc24a4497848e177c0e6802b089112565de8084892306542da818c891f025c32284bd151a31f2211c06502b6108a224c36b06d2013a211c323137a025c55643d181fa2d4a1e6c56708021b344c943c9806224bc6028b6c878311e41ed43a78d820e7e091895307b5040e3608102806b183c0fd840700690e6e16c87c286c71b3426e435b8ba21ad2095c1230d5d040e32c86ae81d7056c26e845d02562b8c4de401f8d9a056c0328723080e137422e88e9097e040c4de842302b61c8c1b2835b003e03ac396849115ae2abc3c383bb18890b0e32184e115910ae62a584f4847b1c8c1b18393080e177c30741c78cb20d9c35941698802156c1e940c58c1e1824062800902d2117422f81c709a2101c11e83a106420b0c15c8983068108f61ae8243070204a422141c7838e002424b8322838f05a422f83d90c1e1824004864508ea23ac0e3804b08120b4c106c5b5064105a6307800902d2071c12180e50c8a0c8c24c84d107420ae41ed84e7120105a6307800909d20a740b48401172e070639e887682d3126419140c58b9a1a1406289a314fe0dac25b86b4818b0314091c6750cde0f6a062c5cd0d0a195400486b10d5e0da422e8db5038e0314072c9bd0645031614e864511d6108c4e340bb8b9a12c435740098d9225bc2ad80091b8a02ec3ef83da8177002405d896f0ab61b240628a7f07fa183c027898b01ca14ac0e08771174e2eb2062c6710176031420a803e818b1054062896e81cb0f0414640c58966203a004c96f077200242e7896f080a013c1fb85c707b612cc05d85cf12de0024202804f07ee171c1ed86710bf21b2434b8621007e186c224403f8256048a008c3db01ca2282004c5c7064a0cac4b780090b42004401f83db09820a341d5809f00da1dc201fc011001217ec34785a10b9e171c05d832b065225bc36487e91266010c1ed84c10f2210440278b95074203143b8401192de156c05d8b890012168401f40098b8e02ec5c4832b065225bc2ad86c90cda0044004803f87720f22004c6c912de156c194832b0176171c336896d002218441cf839b0b9e013c1928b27077200241e880330c8e02bc05080d480130e9c1f780090799004631e86970ce2123c6e083db07de004401f40bb92de156c364869502d209cc05d4169892a0ca41898169041a146c4764169847a25bc24a847b091a156c27483db0b8e146c3d881690a56) (ReplayFast.packedGroup 6 0x3564007860c86ef12ac35a43638b721a742e642e38b9a183c6a2840708b508664fe8b01009d06d632c837105c5060e1bb82e080a301441704061831a191414c82ed13fe257c0da818300c208646bd8d0a80af0d8c43280a500ae21ea1b1c36310d6008c33185490fbe219a1b1c02301fa029433186670a6621ec2a487df0fb6233432d840f10820a441a58979022d015e3c6890d14d216044e487970b8e27e416e849b0bc2015c42941ef82b60d8a0f6c6bb02b600ac22483a10506273413781ef03da12bc35a88e30bb6337c248c66f0d650e4e2248393080a183222fc3670cb21ac222ec4e3031230045dc8a8e88b719542248123060911162578bde887b103c50485190af9109e36084ab0d6a16e45b585cc884726d443f4421806616ba20bc4ab0d650f6631b845310ee258c14f829d07b2001a088c11110c10f6650482d8850b193414243c38c9a26d21e0c5cd0d610d16143868507410c162e686850d6108c6011830511aa2c6a111c3670d760e82092c621082e049209ec8351851042e4ce8932814b02944404057852619ac1a288ef12961cec6cb8387021624b453080570445029609e80a5105a287c324806510fe22b4331887b0c6a05341e040a5827a08c4032887f014a0f0c1e3814c87870294032887f1066053432485450e12198a052c06510fe0f0c1e38833014a20a21e3c63510f50f0e43d806510fe19242a28663105a0f0655a82bd81e2214a118c13d04620a564b187c2846303f409e829510f620b418f813b081e08c41e0883e846319241a58231057a0a121e0c8070b3a053215ec53701461dc214ac13d10f603f43248383052a0af433189b31ada231c1dc865b0d110af632480fd052a0af41a2863d0f2e23bc5e7835a87130244217435d9366224a1adc25f124d0af641487f902f61d6c58d429583c20a5431e892715a6192409d838909da1d0214acad30c92097c09d82850a6e2f8a119c96b01562c8a09ec88117ae08cc09e8881052a0d6c13f8649057a2e121adc0fd06b6120c16c87e50f850d6e13f81b10e8203f416c84550f8621543ff89db081e0c1c42042bb9766214a0d8cbcf070e01940d8429586322202119c881068a320209ec881057608cc1ad888105760d7411980fd052a14dc4d9879711de34e43248285027a04c44ad87c2852b08cc32480fd108e0d2c1e08a3b02760bec01883191336216c0518389052a26221e0c64504be0e7604d835e86bb08cc07e835d17c624421aec23306b703f44ed8a3a846703f4119806510fe29dc241831904fe216c12e8b9b066108ce324806510fe151433187930efa1e344e4879711de29dc32282ad04fe0294563825d0b0a10f46018232859f151443f42bb85762202162cb25118d0aee324827f05762f5c3fe813b11720af63a28973163621ea15dc27f00ca192418c87fd16c20aec6ad8bcc8577216c08c885e823f191404d811e84ef146c45a4183830633ba0fec4271a11007e0ad86cd0066099405888e9155e25fc2e281fd1afa090c53f8407003e0d9c1cb860d07ae177c2aa41fd82b61b34019897f14fe311c00f8397134615ac28f8aae82d700cc30484cf0c1500ce0328881001f08342c0846d0cce1a0c3d1897314ea003c01988750a9221ea019c3e905763042007c0330df608342c0846d0cce1a0c3d1897314ea1e9c477879d12ea0aec1f489c1001e198429b827707b621ac2b985710b8205ac3e18019026e20b45d98c7f0c8a1f620b5c9c1077a106c05c816b08b6211c3aa86e918fd063e286887a801f00cc4e08401041a160423686670d061e8c4b98a750a66269415d86cd001e23445a18d6d04fa2a2c27d4033841a160423686670d061e8c4b98a750a660aec1f48065137a07f436681550066100446884dd095a29fa019c3e9041a0aec2c0846d0cce1a0c3d1897314ea07f41c1803307b6163c2c985bf1342148401d818f0ce6357a0fec877089e07f443383db0b1e03f20fecc1103fa0f6c29b87de857708342c0846d00ca11d442282bb0d9a180443b887118a62da43338683089e1e8c4338973164a29d429b854303fa0dbc3fd42bb88ea0aec15e8876857713a41068475108a1174032889b10e20aec0ad87aa857b13a415d845d080213740ad8ad5009a11d4106858108da019433386830f4625cc53a884518a62c9425f854304a61fea15dc4e908f211d422f845d041a0aec333844f12ca02c44208bd3105e00cc4228866857711d40328c4e84930ce4021835d080e21e2106c0650d82077c12485d105761174230847515aa08343368c14841b1b0412481df0576117423a8065097e10041068c52857722cc124c6c107d2048c0b9420d806a1372105c65906ee1ac201ac76306d200d20efc87512f61b041f4847507b615cc0e5c56f02e712ac32b86ae82d305e458440e58956195c4a440458cb2248a01ac6cd09960d6c3b1400f897e0f34007858108da01944e080450a6600d41758173095603940b4417388021b341ce84dc82d32a6440540eb8cd2214a072c30d19920392022c4010d9a0ad43074035897e0f3420086cd008a13743fe84ab0df6103c01a4045938211d425f83cd001e0fa4265876302ba1b0c2ff8533061a160403285b50ae615c42ba80eb08921c8c66488ab1016218442680450a7103ae18686450d9a019412486b5034a1ff466488ab10c2))) (q (q (ReplayFast.packedGroup 6 0x12ac072868914ca0eec1cf414987b603dc0a4873e82532194007887b10ee114c0dc8ae90d7a01943e1887f03c618d432b84ab03c21acc19e83090251078e007887708a61f0c0f0800f0372019443f887b10ee114c3e186bd15d2195c212848b090e091c6c7812983c6209c0f582fb0251091e35e84ab15d205cc32b86b3048e16e43c589050a6a2e641a1804f0252111417d8b6b044914d60a681ea890f15140408733107d0d3e07b8d5883732f9c1a78877001e21ec0f081b9109a146c43f85450e12363a0dcc00f0956113c0dc887f0d8221d421e827115a906e643d844f001e154417d8657095607a443a8487119614d40dc4551905a18d44d7844f10fe0f3c43a453588e621ec2c4853513d21072243cc3b011e24ba214c5cd0aba183a1a7cbe710f6003c44081e110ee0d3c360887f0a8a160c21484731a050d3e2558877069e21fc13c843d0e7905660ac8b00887b10042fd8a5a869f21dc22785830956195c0f481e1085211cc34587a312e6363c3f88841069e2c345ea81b985f606e2214c32d07df2f544da437b8a8a160c369437391ca0d3a0c1c659030507ae03286bd15d2195c255842502e61acc243824703d6239c5f943438956195c07c817306e61aca0dcc4ab0062157c61483b9118207ec402844514e504a632b84ab02e61acc12381eb06f604a42a8414989061dfc0a441838372060a18cc2930dd9041601189b4807b1734443400f8ffa00f443d8865001e041414a83ef0f8604dc18c8577085216d443d87c3026e10a432285a515d201942418b630686103c40b843d018915de43d854b020a0fbc3e18865001e00f431886bd0d8215dc45a463190f6152c08283ef0f862194007803d052a09fc2d2857784c604dc4f782d90a33192c28c431990f6152c01e8865020a0fbc3e18137001e0a542bb8429063216d635e86c111690c6643d87c3026e10a42da8ae900ca120c18c884b10be1d6419845b58f8604dc21485a5807e22d22bbc7c3026e0c5413f884d02220a12214c5850a8e09540bc838f15021d1a1f7c865020a00f41f784290d8221fa214c865001e041401e83ef007e21fa1f7c87b0f86098c2a581370e310b5e20089a701ee2cac02e41878d8e0f6c6e084810859041643d8865001e04140c382d702a221940078105030e21ec13b82d785ae0fbc24187e487df16d442642d784c6363c599879711de364c214410d82f6276448e4105801e219401e887b030e0414360887f012e0b5a082c645012e1b1c33f810d107e152c3268ca70f161e3464d8315020a214a086c0970c8a196402f810d1b0202a409042d78b0619142a58438830f003c43d81870b6a20fa0c3c54b0c62198c3cb894b123a20b2086c09705320bbc16b865900be02a419b80e900a1003e43b84530f8621ec43b803d001e1af4360887f030e2202007c67110ee2194007810d0423054444041318956195c07c81730d6616e42e6837118a9043643d82630cae12ac0868ae90d5e1acc19e8247070e27f43a3877d0aed04362558263021a0e1c227874512e60844447410d8cae0cf45bc86b301f20442007c87b10ee219401e84730a96061c43f873d080216fc007864b19421b4c3c585810b122414613810c801f10042e6855b0f82183c2c0800f049626140988b90830f11cc2a585831a05057e46a8b4c80a3196407c804506e2014418541218c8a061a02ecb91080204840af80f700ba0ffc2e483db1b8216941f7403f8956251c2078a650d120f6c33a8475007e1364033815e8d1319bc2e4817287ff1b141ff46838b9212bc26386c48ce718bc0b945bf809a16fa212c6bd15d212ac0b984d915f61aca01ec865007a1f0c2298877023e258a01ec87b007a19cc212880b00ca21fc5eb86350fe9109601e851b084a30ec35e848b1271109643d8673007a30ec43888b50c6a20e4047887b0b0a05e421282b88ce700f42f8cab5110115de25584dd02e60fc42dc85f08423363c108884c884b098c2a580b90ed22724388878d03ba363c00d884d0aee034a1dac5d9009d041e32a866f113903b63c689c9084900f643d80b910ca00f444487fd02f2095438f8769063500f643d803d10ee0cb43188423123e024437d8c3b0d822e443f184d90f960ed425780f7153e03b408346318b6a2f5201ec7fd187618c4360873d0802137c26e8033095e010408685d1122e00f402743ff87fe0f6a338c87b105a19b62a58023120519ae3c689c90935011607c80448c630cb443f887b0c07285441643758d822e421b9c24706ea013a11fc0f906e608fa1fec6850ab60ff46a2845a87930f245ee45ff86ce1aec178876303721aa425581c68bf7003c26a433b983e00c4007833b16d917e62ec89fc8bef0bcc6238339015a28aa2fac4010ab61f040078a548b830954011866313de1e5c3c6894b121a35fc0798cc684db09b402085bf895e2b522dac0b1128d16c60118663045e1e5a287c6590d7605541b382f107420a0c4e684af0d661ad4318866f0a1e22ea171c2830aba1aec17145af964223ec5f045758046357436d414989b20524073457195b62354498456b8ae215bc3f645218956209228fc3610d6114661dc80e48a1b1124359450b87261ac227dca0d0c1113d63388ba889d303dc0e344d186420c3417240af895a02bc56a85c4899f1ab46ac44b38d0a1ad42578c46892b) (ReplayFast.packedGroup 6 0xb444040af84f61c9c11a406f8cae105a016c02d001e21ec095806f05e217fc1118283038a21fa037c12b005a003c35d806f10fe0a0c08c80af06d90466007802d00de21fc09586bb02320bf417b82e30d760e0c4168939006600ec3a483bb05b203943e3406f825600b400786bb10f601bc0da81af02b2071c3b184ab0d6a16e42ec86570d6619945798b770f39071e43d8545025600b400786bb0742092c4e68339095e1ad42dc8ae10ef2243458984d082b30c840ac41c58d76151412589cd095e1ad42dc89ca836b0c341f7406f8b06151435d806f049609d44e684af0d6a0c442dc8ae10ef20c8c4e4890d11c20c6c0be882880df0554193806f074104ae255800f0892057435d8b010956003c224815d0d7621ec43f85450b06195c0338b3f09ba11b41f8868b0f4a1df42f585b9025506be17b815990a62f5433481ae80df151417b8b73105901461c8800e806b19d423a84110d8e01bc073846a805b22043fe887b006a00b400786bb00e6014425586b5038e19d433781590ba21d8c49c8bd909b9014643d800f00e6014435d84ab0d6a07143b181b50f560b620dac00f10f60566028887e82530c3441640738d7602b4224405182f2162435d8cfb17f61e8c3bd865511c220742dc80510d6203e442940518b1205e467d87a311c20d8442940358ffa00b409484ab001e1aec02881c70cde19d435d845305b20b045ec84dd006a056444c40518172003c35d805109561ad40e2876300e606d20e2c5b90ba2176434e884a83730c8441641b587420c841804051801e1aec1b58449036a212c028840701ee1ab41ff41b5889205741b58af50d7612ac43f8363080e1252094c87b001e0c8430140ad8956014655c82d8805b2204094802d001e1aec43d80510f6e1ef432c8367015a1f3c0da87bb05d60c3405f83230f7e19a40dc8763006a174410581c5037e18bc2e184730fd61f1a0dcc6bb074229fc25786b50b9a17f45ae85c2836b1edc05687cf06ce05e42a585890d762dd4236893902331d8c057c5d106ed02b60bc854b0b121a8c3dd830d0f7e2bf438e40518ffa003c094802d10f6046405781b50372072432c82f300a20a6469a80ad188e21fa0e4c82710960be42958c47096612bc2fe81ee837305e42a5815b0b121aec5ba846d127106d62a585890d76096464d87790bda061e2dc8376815f0464094800f02b600b435d81b50372061c17983a1064620dc623834504e602ba0dcc87b02f2152c2c484fc836b21ec0948179001e1a8c1888323105219a43b341878646209a08cc02d0232003a0b8c0ad0f0a07241518d3482330d9c41f402d91021ff443d81290c9a003c35d81b9005a05c408c87cf06c60dda0b8c187001e056c35d84ab02e1061e007815b10f605e435d81b510ee0be4239844f0742184c43a887f0b7e29fa016c1b910f604a42c4800f0d760d841b5844902ba00b43df84670f9e0d8c53f84070c1a108426f402d90f619342a5800f0892061c0ea8119023e00b441b41d58a960cf422481790b121aec43b8473089e326c3098aff10ea1cbc5cc8aab0d5a17d443f41b98252003c43d81790a96162419184f70ed2252c5b8882c836b21ec00786bb036a21dc227882f037220dc1b185bf080229fc5c884210c1906e60bc854b0c2633ec236877b122a28fa0dac54b030f162414886a6825304a444041498caa19bc2e986b08253003c190800f0d7621ec0a481290fea1edc082815b10fe047c0c181870d6a13642e48a0e830f003c35d8183095e03dc1ed866f0d06164c2e481d50d622e44453418389021f8a08fc6bb023e11220b8c6b509b216e424084750d3a05b62e983da82b31874317866f07b63704240842a8293003c1c1887b025220043fa87b700760414227887f17ba1ffa094c00f10f60c3c093c2311059047e255815881d303dc1ed407384fa21fa028c6bb02b60bcc1b383a10cb217dc19c828b01f20a84515805109d202a4074402d805a2cd201fc0970cde1162007c87b001e2194094803f15d20194241887f00e6047c09387c312c604dc5db864b0661049e032887f0c6a120c3bf882d012e246208fcae904fe0374084c37f1059037657486bd16c616b42cc814d029101ce032887f156a2f5c02ec635105900fe0948865001e073c0dc801907b2017401f8839109a191460d865901ba103c08f8127066e03e41b881b50c7204245628171000e01cc185412787b2060c2078645031a27fc4a380b517fa257c0b6802f05b100fe09381b9025221ec05c818710fe1b0401f418785b214644da412782521bec09386450739049e432896303710176440864d10ca06e443d8129001e01742c48127026e2edc43f82d9030e14dc6b5418788021b042e687c104a6108425784d4824f04a4432801910f6003c41686450c9a0f6437d809b05b2061c0f2842d0826232c1d58007136a06cc43f812706e9017632680b905b208e44da887f04f21b0421e82d70d06017211cc01903d70cb441641e58c8a1bec04d842e837306e43e141e383c221320dcc1e30372079400741e38252003c32282fb012e12f42f3842f01b628644fe84d3099619bc2eb86b50d5e08e41218d2b03e2108410f41b9825221ec0dc882d0c6a093c148887f0e4223f4482864d128e0d5c21341b99102193443d81b90d82108a0dcc129001e21ec1e1887f0676)) (q (ReplayFast.packedGroup 6 0x20b443d802d001e049c0b0854b08962dcc31a889b116a173422a888f08ae156c09587d082c3049c016803d001e21ec31a887f02e205845b9417188aa1734405888f05060ff20b4c0f90a3d05862e686850a6615240b0862d024605a46a282830ffd05a62e68bac82c3173432a830506d629fc1fe8874824f00b401e800910f618d443f41159002099442140cb805a00f400786850aba173414184291a8a0ff443e8408805b00b451d800e80e7333c065402d801e00b450f406b84e60e82029c5e7151a07ea016c87b00a61614039802c80a7014c01e800f10f601ac0168325022a22d42c484711a022bda08ac64b061a0454166884d024e20ea08ac68506c604542c083930d6a195c25884b70d6229fc337860d07ee0f6a08ac1ab0a6e045429c402d805a1ff2093c47115bd01ae191803c80a700b443d806b10f6014c08ec17914650456329876080a700f4016805310fe1a1408e86590229047601e887f0d0a1fd443d800f0fee267c3af880b08961604574887709ea204432b83db0b92142a08ac1050ba208fc22f8ae90671041617983670cb224cc1a28171009d03b608a822880a700b443d805300d7161403587f500e705e45fd405390fe00f4016814f0d0a01cc32c836705e6014a039c87b00e603b43fa8169107103b629b883f133e202c0d586530e422472039c32b0079014e1d08a7f04e605c2016c87b001e00f402980ed10fe01cc07a810502ea0bf40168645012e12f44d486fc82132b042b441058896161401882fd19c626943d185ef132e226c4cd8097097a02ac37e40f5864a00f2039c87b01da01cc43f40ed90f600f401882fd04ca0a0c3428567121e281c0e681a502ea174430485810a6e192c4838aa880a700c417e8265029e014c43f8073011e036a05dc091125d01ce035882c80a70a0c342856700a60e82035c58511f100f6432800f143e003c22b87c300e600f4007803105f6112c43b8097133612f4504823280bb00c417d8567012e19144ad89db023a0d7c4d6875102c212640fc804b080a1b941a081cd0a49014e52681cc807b014c01e8073001e21ec035887f00ba041414a406b9566151431a825d08ae01aa02ec29500e621fc43d8053007a20b406f817d0cee2ba43878a9d0db214dc3a281c7067a06c2029c05317ae003c43d8053007a0174559825f0c7a2ba433b86970b0216842c883db105a23e432a80ba80bb017443f4053807a01cc007887b01ea21fc432805311020a5409381af17ce042429b80ed1365042604d85cd021106be1f1809b08aa1f1442083d905da1852093c5890c9a112c43b86450136115443a840f06be10c42368a930a6e1b4a084c645081e2eb454a843080a701cc43d800f007a03d443f810505f6023c22588770c8a12f40298a1f001d0416416810503c620b4082859d02fa2a742a483cf111d041606f858902fa23d207ac00f1476003c01e887b00e618d441680f501ff023c17d84bd0c8a014c50f40f5910221dc2a2858508de340a029c95b01fe10ba01ec073001e21ec0298ae910ca03d443f827f0b4619dc01e8ab5156626cc0a6879710a623bc6bc845701be06ba07ac86500a601cc00780f504fe037c5748109156503d6432800f00a621ec07a813b029a214c19f8545050903d655a8053801e115c440886500e6003c43d81051566014c3e185490a6e016a06fc1e1107d016e5f1887480a72acc3e1887f08aa073c09381b500a620b40c68645012e011c6c0884080a704ec3a188ef071e2f3c11386df08e2329c15f8c510f2a1d7438b805b00a6131407a80df0dee128a0dac743129611c401186630f1a243452982af02ea1e2c482887f04f221d4018856703ea069428b83ce824f06d413c832d105a008c331878b03aa1a040e48875107e0bd409341d5865a20b401186630f1a24344f68d36836b1f0c0ea81eb08e206d436941d5804614ba0e4c02316910416007807310f61f0c0828ab308aa07ac238837b036b192c32681e117c62102093c0310ace281c6658c39145a074a039c7fd001e115c007887b10ca049c0bc80730276152c4e788b880e701cc5eb8865024e0954007887b036a04ec2a58ab313de008c035c06b0f75071e32a83c0836b21ec093807315d2003c559863d04be06d443f8677148a1a5c3dd8a7d038b02441f341b5956618d449387ba824f01cc13f807310f60534093406b827627bc22a864b00d62f520d7c37f0f7505662e982dc80e701cc22b800e80e701cc3fe412b87721fb43148a8303fd01ce039888081b30764625838680e71f0c3388073053200b404b881e80e71f0c3388865005a025c322800f10f6152c039831501b211c409d80ad042a1e8c43f89731942115465388410fca103c549843081b321ec322809700e60cb2056c9ed10a5028e22a885480e7152c2c4843880d7224c4174051809e245c035402d9566003e007802d00a22ba435d807300dd0146007802d0d762ba4037800f10f600b402880a3070a0da435d87c30626214c0ad832900ca21fc57480c1095609ec0b98b3f00f604ac1ed40a3805a2ba400786bb00de00b400780510d760cf41b38449072a02b41928ae90d761f0c0608657095605cc5cc84dd167e10942dc80630906036406d8c1707b6028c03d85d315621a743fa412b95da174a028c02d001e1aec574805100dd0466167887a805b) (q (ReplayFast.packedGroup 6 0x27543fa817b13410486065803d001e192402986630f1a24341878c0710a5032e01e805310f6344406585450a6e152408c8061001205ec40540cb80a600f409080cb01021cca090c2650652202a065c329109900f6007860500230044029800f10f619242a5803d0cc61e344e4832d02f900f6007803d002221ec2a580cb02420606324866311b63622090c00f10f6152c32481210cc61e344e4817d893620b2090c00f10f619240298645012e251409083151b020cbc58d40cb8022003c3e1864910f62c6c3cb88ef0f1a272424d882d00a60c5415d80cb10c900f6065803c8283014c096c30f0461032e0298321019620b208bc0530659032e43d8011001e152c3358a7480c30fd44464051810e02a453c4011801e004443d854500a2160c6644051807a004443d805100a6015e194888080a3160c2a2800f0c920dca008c0110ff9011e02983268023084443f8053001e21ec13c812d0c9201840a080cb0802159c0188b6d07460eac43281170302001c043804700ae0f6c23a86f510b22ce43cd801113fa35c46b38051093e11a41d6821b10a5011e03080cb10fe014c023882c822f14dc519866302ea1e2c4c381f481970504030805310fe09e4108817d022e191404b818d05f6123c06584bd085e1f2c50581f1006608843b6855c822f003c333887b031e20b441f834b052226dc08b418f801e192443d85370776198c3c5878d12ea24346c4818f093e34e4598418f881e25244b2861b168905060f080618422003c096864900a621fc13c87c3073610042b3806110ca0a5418a832d15a6050456c406190fe0e6c2b387c300a605f400c8061105905f6096886482f320b400c8864825b21fc1088179025a05ee17e815b079104b636682fd00a60c3c132817b041e003c13c815b07420c84328800f0d9a060c3338053025905ee02981b8825b28dc1ed85930f021e74115846d09b2299c096861f0c3a11fc1c0417990fe1b340298279001e0844333864907361d241e6843d0b0216e424f869b0f5a2434534417190e209fc41541618482177a063c3bd089e3134400405390f6003c063866700a62bcc2c285e1023227a2063c881018e0c9401e410b85160e82063c82d078e014a049c7ed0ad6290412285dc80a7014c43f405d8d9a055437d8b9080a7014c16c805d012621dc0b086608127114c029c7c300ba024c02980c70e7a2cd443b40c790f6042c007805d018e024c36689f90f3a25d40ad86490cce10045ee84dd08da127c34d85b90bea170c3fe40c78f86024c029830d04ca003c324887b021627e4276879c812721ec08587c30126042c33f805d00a60bec0bc817110ee191404b80c7097a0a6c19b893a82f3058402e83b904b5058643d853702c105c6007841b07a1058643d810b0b121bbc007412b85ee0c3414186cd08022ec41e687490cf20e8425f85cf1ab204b41c040cb812e12f42f340639756171202ec87f00a6018c225810b00ba21ec049c00f0cce0c0c3fe405d88ae017443d800f15ba1e8c4d284550b12024c09589d712be0bdc25e8645001e058406587c482c3191432d88c707722892095c87b001e2b743d189a51869024e141887b0f8e22142b3870702ea2aa4049405d90f6003c56e87a3134a162443b84570f8601743fe81790571017633f805d066e0a6c063411d80960e02085c03d00a603fe192888081eb0ee407a40638896018c0298877001e192443d89f90f4625cc08580ff1475042e58d87fc81eb25d447e83510df2295c116894080c7014c191803c80a720b40318211105a014c07a887b02fa003c56e87a712961c3c3d189730cce11541818457107e1f0c22581e110ee04261ae87fe81eb003c052887b02fa192443f88651102002429b86630f2e252c536897c817702c406a4053905a014c031c18f001d014e029887f007a042c08e887a80a721fc28d8a3b10fe146c031887f01ea053c004880b05060bf42ae844b1136024405d840f16161e6c02940f5801e02943fd83cf0ec9018e2ce887a807b003c0528864805b195c33a84b10d65003e016800f064200f2007c00f08ae03d4016803d001e21ec031882d0a96008c0bd86630f2e1e344a5890d064e11c4663406382e205843e1802d007a018c187885280c703d443d800f007a00b409587f500c621fc08c826517aa09d43348b1f089611543ce8831105e24145f18c2302ea0422031c26504ea0e0c3428455105e00c42b3890f140e018c0e68245043e2052095c471035e21fc09587fc835f008c1bd412b804611c41878853025614dc577412b8d0a09d409586e682e300b4193803c82c31f0c01e82fd0ff904ae17e85cd0aba3514441804908b5049e32a84e70ba614a207ac881005a0ca401e40638b9a09f41fe402d801e21ec031802d01ea04ac2a3858502f22bf42f740f581ea2202016c87f001e058443d858900c6152c0bc8127005a195401e86850b9a05a4191847115fa0b920b0c87f005a00f4085c0091101018e3fe80f5025600b4093800f00c61e842af844d118a1bc41dc840f09621fac35b849880c704ac43d80f5001e018c43f81190b0a22042388d0281972a342f38be501b62734518893281270bdc06580931851032e2af892f126609bc0854063824e00f417b802d0d0a17342ae82831a8a183c22d80630bd2032a095c03d0646049a07ac0f5024f) (ReplayFast.packedGroup 6 0x6144b8849b074e21fc331854d09290e9e19c82890d821a241d3449b886a089c43f846d08390b8e0ba870f11a61e3401182e3008e126c0b38662893705d4387872108df23f419c831d0a410b8e469878d0db21e8c19c817d0682087c171818510fe11bc4b8868b0cc611b42a68227092b0b643e2448f82ce2a72243c33905ee0a2436081270246254a242c31d070a049e0c8833902fa0b3c0ec826b0cde174c288812688ff1e842078a1307fd11660be835e853f0ce40be809112761bec36386370c5e25c414f8113059e24aa162c2c504a508a61a0833902fa0cec105856f03de16ca0b3c22910fd044e0be820b058209aa008c02302fa0a4422c81750e1e257439086d911a611b447e873712ea1e8c3c6847f14ea21d415c894508aa154c0038113030a059c00887f888b30bdc333833902fa0c6c1bf84590f4e252c43a88f108aa01ec363447f9a260e7a211c67d074908a66e38868813b05f410582290a660272199c3f3000d0b0e13583db03f208a20f6c17d073e0c6c18e8423075a0f644b882c3066615cc2d9400f83da003a237c925001d11a63d9800e88c72ef40074085810a003a092c125001d04f609e800e85870b0c007445d88ba003a005c00b001d1166250800e888313c400742898512003a1bec37d001d10f6448800e887313bc00744359382003a1c5c38b001d10a6220800e8347068c00744278f72003a212c463001d108e31f800e88431ce4007441b90e6003a20bcc2b001d10264bb800e880b206400742cb8596003a1e2c3c5001d0ffe624800e87f310d400743f78c32003a1fac895001d0fce409800e87df2794007419d833a003a1f3cbef001d06460c8800e87bf2874007419b8336003a1eecbc5001d0f665cf800e87ab22c400743d18faa003a1e7cbc7001d0f36600800e87932fe400743c7890a003a1e1c3df001d0f0640d800e8313062400743bd8e4a003a1d8cb81001d0ebe514800e875b1fbc00743ab90ba003a1d4c849001d0e9647b800e86f30de4007436f86de003a1d1c627001d0e7e525800e84cf099c007439d919e003a1cac3dd001d0e4e315800e871f2df40074385959e003a07dc0fb001d0e065b7800e86ff1334007437b9486003a1bbcaa7001d0dd6587800e82cb0594007437387aa003a1b8c67b001d0db64e1800e86c72484007435d8e0a003a1abc863001d0d4e4fb800e85a70b4c00742d585aa003a1a8c9eb001d0d36523800e868b1f4c007434395e2003a1a0c559001d0cfe445800e86771a84007433989c2003a064c0c9001d087610e800e834f069c00743318f6a003a197c7f3001d0c762ab800e86371dd4007430b8fce003a184cd99001d0c0e410800e85ef155400742f596aa003a176c6d5001d0b9e658800e85cb1bfc00742dd8bc6003a16bc353001d0b3e38d800e859b0c7400742c9869a003a010c021001d075e0eb800e858f2fa400742c18592003a03fc07f001d0aee59d800e811b023400742b98eee003a14fc70b001d0a76380800e853725840074217842e003a14ac93d001d0a2e3e6800e850b235c0074273950a003a137cb2d001d09ae4e2800e84a7368c007424f9ae6003a123cac3001d090e606800e8483339c007423f9746003a11cca6f001d08d662d800e8467127400742319322003a116c799001d08a63c1800e844f1e24007421f9512003a10dc58f001d08562cb800e84231654007420b8a12003a0c2c185001d065e0cb800e833f067c007418b8316003a0ffc561001d07e62d5800e83e3169c00741ef875e003a0f5c501001d07961d8800e83b3140c00741d58a0a003a0e6c507001d0726272800e838f138c00741bf8b3e003a0dec563001d06e62cd800e832b065400741b58c86003a0d8c63b001d06be1d2800e831f0ea4007418d8aca003a0bec641001d05ee35d867509d105a623689ec82af003c320841107f1050600782e705e206f2096c00f012e22ba08bc00f00b618dc14f829d150a001a086c00f012e1384320855915120bec0ca8aa712d20b1a084c00f064210d4191847102121fdc420884b1b8e0fca084c00f08e20c8421a864d061a1ff46e38aef0da6161c42f40fd801e025c27086410ab22a2455386ce81bf003c32a84e10c8215542cf85cd18560a2428e852881ab19542e6868502d20ce2065c00f05fa02440a78be501aa2c2c4e680ab0376208a052c00f09c2292c2ab88210125016e00784e10c82155414481231201014e00782d305b1012e00784e10c820a6c07c8900808f003c2708555051219542e6868508b6048c29486af009636d425884cc8023003c27086410e022402007c05310f60044432800f064220b406587c304ca04b43fe400f80222194007864910f6014c41f8321105a0a4402387fd00b614dc331878b09da0c4c29140478a960432008c011001e192443d8047014a03f422b87c315ba11543d1897301be078458d810881bf20fc00780a5008e1dbc00840d784ca0bcc44980b101ae1f243554047801e21ec0238865014a050408b882d0cda13cc3fe829101bd050651d80108243111c3c540cb88ae004202dc011019621dc22b845500b61f0a065c44b002102fe0ab89d2807b197c14c872304d606fc05f4011807a011c008887716d200f40298321019504660a888388197032c416887b028200f2065c03d019604840ad80530232))))) (q (q (q (ReplayFast.packedGroup 6 0x1afa01ac00502fa247c49d81e50069012644080110056011c002805b014a20b402080d70241011e32a817d0672173417b8289037e105c3d78123079a11740ec8006808319540be83390542055c07c8639048e10e41e681f907b5006600c802a806b18dc123402b802200ac01a80410092012c4408011006a011c020802b009221fc0028357041e008c065883f00921954002870f015605d44fe822901ab06ec19f40cb8db2234c3d1878d0e3a198c2a6885481570ce41a0821f000a012432a870f056205d403d8229067e22fc00380ab03cd02d601186a30b0e1cc43fc4047808200ac00882ad016a011c025c87f02522202020c02b00220014416883f1102043408b87fd10fe161c233804b10a500d60158011006a220402082ad01960354084887f08aa20fc4338aa510a9042632a800502fa0ce42e682f7051214a4091840f120223ac10982ab010e07a421884b106fe0f6c0f5857e8197010415680b510fe1a8c3fe804781f219540be83390682087c0238229030a062205ac0f90caa001419c85cd05ee011c08980b4808f0ce40be821f117e049a020c005105a04b450f4035910200ac0088655008200d41568023041e011c06580d502ce198c3cb878d1296243443f89310e3a1fe206ac005031e0e7c18d8c390b0205d4345891b0af5032e00280b906ae0bf41a0887f019617bc23887a712961154420871311e205d403d822905022f94489833e8197032c002407580460b443874047800a011c06a80ca806b0044002882d022e00d2020c02b0022195407c8361060a00d40a0800502fa0ce41ab834110fe0c442f784710f4e252c22a88410e2623c40ba807b0416044c1af81ef093100d6002882d021a0422015c8810082008c008802b006a01d402481670cc61e34486811b041e162c03d845902d2214a08dc0050caa0ce408982cf0672001432a811302fa0f340ac826b05da25c41be83da822705f420882a90846037e139800680930bdc1d34035800a19540be833906ae0d0410f8191075605ec1e48113053e104433a80f708ea00d423580490236102c6b3402b80820ab4008802b01be035c0ce81a10243059c42980230242198a0d0c00502fa0ce41a081910226115441f886710aa0afc0e2419d8056037c43f865502f6219454f85750ff906264b88a5082f705f419c8341043e064440489090225037e0be83ab0606037a0b2c78b025f111c42940eb81ee11d426c402b8056008c1c7807502ce198c3c5830f041e03ac3c041279a7a240203bc3390a5a30642934075800a0c7418d8127031206742088007010e0eba015c655000a05f419c82fd0682087c0c88275022607ec0f984110cea00ac0dd81b70c7211240278933000e01dc03a84b5025d0106002882d107e22040868315065e19343fe885310fe19a45e5878b16990046008804100a7014c44040b582fa0ce417b828902c9014e02980a5055a02d40a0c87f02531a8c3fe40b585ee0ce414480a50cba00140be80b1081e110c139895908ca0dfc1ed81a10386109a052c1e10009014e002882d05de025c21b404191020014008805b105a014c324865d02fa0ce40528041016a07840b388651992160433183cd0f1a24344ac8d89048e18e414e82bd127502d61cf8385059d0106002865d02fa0bdc0df84170162103c05a8189088601044a184c9098e1842052c66700a60014008805b0c9205f419c84bb014a035c0f081671992160433183cd0f1a24344ac868715ba091c236838881af20b4002818f063a0c6c61c8175031206744b882e5075d02960df8303091d016e0be809707b23602029c011003305f406b8004802320fc44086490cce0044432834b00321ff402981d11059014e41f834b0c92001409688750aa629d43c5879709da23bc5c2831480332204333800502fa043441682910a4624dc39085810e1e05d419d40119102192441f800500321ff4029878b14ea2b6c2a9887f10ea0044169882c80a720fc2768523052204a200cc8810c9220fc00280fd06ae20b443a82910022148c43f878b0a9a29d2002c2e3014a00143e18053147600644328bc9073a2d8c2748230800b029417187c300b620b400c88650282115c00241418f860b8c052805b105a006443282d9073e115c0fc821502f60f6a02dc29900b607b2002c17d055a0b8c0a080a502f60d9c35d8149090e0b6418d8435000a0f6c128830907c2005404f815509bd121e1cf82d8848f10444b88247038606243b983da814b1f0c05282d908ae121a052c7c305c605f44408053003221940a087fd14760b6421a80a5093b1a8c43f405380a61f0a0f6c1ed05b111fe1ce817d08fe091c15181c303121dcc674892888ff0ce41ee83cd0cba25c400382a50745076632e817d067211fc0ec416582ca0f6a247c65d02fa0ce417b8289082e181c0ec81890b8e074c23fc53104d50b8e171888108fe123a24dc67708d10e3e34285cd071e011a247c39b090f0e7c1c28345090b08441ed42e38f8620fc23f849d090a121c171805380a620b2243c49b0f85121624e847f107e1f0c24d817507b206442428487091e20b224ec7c3107e1934333849b02ea014c416829116be1c3a24dc31b05b106f60de887e85c705d438788d30f1a008c171849b10ca006465387b70e06154c43f86610f89126e469878d0db21e8c19c8341043e) (ReplayFast.packedGroup 6 0x252c6bf402f800a124a00ec00510ee2f5400e8081005e1fdc0af8d7e805f0c7419c8b290e4223f4290401d800a21dc0738a6280331af403b8341000a010c0d883390032023410888770086113c60483db13fa30da005c0230006002401786bd008620b4005844f08a61f14083804080170ca4195800b0d7a010c032839d000a200444c8885003a1f0c060816d02e5010e1ce81b103e22cf2020c0c107b500be01180030012002c35e81b1063a0d1401a844906d20574201802f1b6a0cc41188477069d00be01a86bd0caa0ce4083852907b61ab416d400b86560ca435e8655073a06c40028339068201dc0d38763006a0dac22489cd005e002c046821107b611dc07b83910042001c20c8db7074500be1b68043005e1f8201ac6bd0caa0e74359814901d1006637880ca80130014011800300ca0024034401180ca01a2005c1850471002601180030012002c032816717aa0c4c346400b80ca06c402940098046000c19586cb000a0e740d883390682069c004815b05fa002c046821102b61b2c57586a507b5002e002833906da00c44978bd10141002600180050f862e1c19587c308a600145ea8843106201cc39080f516a1000e4408005006a008c00180dd10fe002c43b804108e600442c3800902ce1b4c32688a48023002c011803500060104002887701ba004418a88a502ce2fd44294011806a000c0058655036a0ce418e8011078219d400c4041806a038441f80350046000c06e887f00160cb42c387fd08ce214a008c37503f206d418e833907b20b041d68655000e0f6c33a8c0e8017000c01a81b50046001419c8341032a01dc105800b05f60dc41bb81b7000e005c13d400b800a008c01a800310ee01040da83410672065410583e500160f6c2b580b68017001443b86550cea10541f980cb016d000e440804b006a06d40118005108a000c43b800b089e035c433818b0021002e00288450015000e0028023006a012c078887708e608ac3d1897308a6192453a844f0a66000c3fe8b4d10fe109443a40038046001438180b7000621fa078c035000a0c8c31140d7889e0c2c433401186620dcc008404b806a008c002884510ee113c06b804b10ea004402040d796d204f4433404b825621d201ac82d0096220441f8035165211cc04086dc80070c7400140d185fa1b3414182cb17060d7412440938cce2f4c452404b800a008c06880d7105a024c43b80f108a61f0c61d80fd009617343608b91041a1f02078c0f101fb037443f816717aa198c3cb879511de1d343fe883f000a21dc43284530b5e2784583834910ea0edc02c83be81e303c443f8bd50ffa20fc5a6846f0f15024e41680d701a2001401183270126037462780f30ffa1a8c55140939102024c0a040f390021a8c44c40dd85ee0372078c5cd0d8206fc3e040e7863a0ce411284ab0fda11145cc83b481af001431180d1105a035c06fc83f17aa0a443fe89310a461c8206bc023105a00d4440815513a9000e18580030851034606880d681bb037430e83390b9a1b041ca812281bb1734360817281af00140e040d58b0e1cf444288570a9a1cc2068c13d0091032e32a833909560ee4092843e80330c741dc84150031002618e81b506720c2c3f680090316174c3d4820a81932e4c06840ab8522112c40088990a9e24c446a8ca6814b06bc0e640938b9a1a141fe81d7050e116a03bc6550bb20352034c87710fe05fc432405380220022024c00517cd01060da8195067500d600288768057086c1ed4023800a2aca008c339063a024a004c65b06720c741dc889706610016008839d001200140be8339081e240415182a501bd006619c802a8013006432a8011073a00140be8339081e09cc0048451066500260028011006a0ce4207827302fa0e7448080090046288c19a403582fa0d6a00cc00900320014008848300460e740be833912021f944938943054e0cd200cc011073a00140be83390cb6103c480827310de006419c817d00220e74480828f058a008c4aa803500821ff200cc01100320014162800900460e740be810d068220b401a8699034e01241ed82110d2e0cd412f404982fa11ec19a8926805714b44758076801300440048bc9073a00140be8339120200ac02481f104220f6c23d84b1005a2514493873f06d6039a024c02300220e740be83390d2e32fc24683db0ba605240b7857e801300440028009008f120c365815b0d4a10f2020c57110fd00261628041002200240b3802b0c92008c1ce817d0672103c480828f064a2554331878b0f2e252c49887f7060e1fe2020c02b002201240f882110682001407e8009073a05f419c865b120201041ed82ab098206140234049868205f419c833b01920b9c0e98041800a021c32d8040808f22fc0db85dd0476033a020c1e917ca2362015c31300210066002840f04e60062011c01108fe004455a83dd073e0014011802b0936037413f83d5156a0f741cf8bd510fe059c331879711de1ff436d88648057004413f83d507ba0e7c328802b008201940b3868c8083008c015801104fe0f541ee839f12aa1ff4429803510fe2b6c43280f1156900d603484688057053400840238652004200cc3390cb6136a008c02b00a6006401580a50022001402d8041008e012401a882d10ca21fc440802310a61ff42a782630cc616a44f7878d01e6)) (q (ReplayFast.packedGroup 6 0x44132800b0652112c00588010626017a008c01110fd006600e800b005a0ca401785e1006a006405584d6806b002c0178313105a112c001803105fa063429d884310ae1ccc586807b0f161e5c47e894b14da05d438381f7139a06940a380c8805f00bc43f800b062600d4225805f100100d600181ff001606e436482fd00620a0c27d890e805f0ca4005402d803a002c0c7835707be0a34016807b003208c4164402d8006002c008887f031e0a341ab842d0626123400c83db161a0a2c3cb8175129615ea015c1b107ba0a140d189f4803b28ec3e1801d17e1008e00586cb073a12ac0378ab90891007600586cb00860e741c284851861006e10080028023063c00581ff073a1b240dc881105ce13d400e400b9102008c01a83f90056006c35d815b002212ac32b84d9167e002c4de4023804600d4015801100361aec43b8473005e0c8422984ab15721124016806f0d6a18b433785b907b6095c1e387b6806b006c0158023002200d443b800308e61aec586878d121a11f44f6882906c203e40374035805600be00d86bb09562ae4224802d00de19bc1ed803510fd00ae017802b000614ec4ef8a74805f00ac333801b10fe100436681ff04561e744ba802f00660ad41e7402f80061b3432784d509be127c0a58a7f1816183a015c023002211cc43b40298c2e1ca2011c01b086a103c1ff80290046282404584630116063c14d809c8047094c236887f004620b2014c40f06fa0e1435d84ab0cae2ae41ed84490921008e001822b0f4625cc4c64021831e008200dc01b110100860ff8404803700840088ab307f2103c139801b05e6008c32f80b112b202fa00dc00307fe021c03d840f04e60d5c238801b005232843c68d49003100a632b840f02fa1fd400382670ff203e41d2401b800601ec238801b13be328200dc01b0fe900864408011004200a422681b5031e103c12983ff1412022c23180c508c212644af83e906860b1a014c44d0042000c2078a0907fe022c231802908ae1ef439a87b6805306541c04021889a00ac00883ff00f60084416800308e2115c3db8d490d2100861ff8253031e0634178802f013e08d4014824100420fa41e98283081900be0be8269162e0d941b38a6b097100ae226802b07fe01ec416800308ae1ef43db85430e6500ae02483ff00f6094c0c7817d002211c40c6802b00a608fc43f8657013e01b44ab8a6b093200bc1a6841d105a05d45ad4049800600442388301005621fc029804d00921072026c0030cae06341ff825302fa00440c8802f07020b0424c862d0962255c3688c75073201342ed86b880a70ffc03d8011003620b2024c7a312e62c32015c18d07fe01ec1298011050620b400d86570d0a00ac01684b106d631d44ab402b80e2126200dcadd0b1a1e9a008c3231102006c008815507060c9c024802b0d7620b401d8938805701a4015849d000620dc513872d107d00ae5ee84010d9a07fc23c82b50055012603481cf00e60124029407381221bec1844049809201a2035c735000501a6193806910fe0c440018b0d0f1a243438e885280d30e0c21a8bdd08021b3423c8b431ac10046191801080bb289c41f404b8df6026c18440119102006c00881cf009620b4351805d0f9e114c079817d031e1bec636405d96d2012621a831100bd00ae1e782cb0055004600d8383105a01a4193801100761ff4001864b02aa143c333804910fe14ec2c385bb184229a41f8879d12ea35a434d401180060c9c008880100ba21fc29d8311016901a60258b690006004440087f700ba063c37d887f085a14ec5ed40118006192c0aa806910fe14ec2c388df0da60c4430b866908da162c42b807b002101a63a484010d9a00cc26f404b97ce05f40c786fb07ee10b404c842a8093000c178818d0e921b34141821b047a0e8200dc32300350106001836705e60994082868500d5008e17988c88037008c2258003029e012444d883906ae0244020880b116a150c58687970e220c9c0bb8259091207740d5801b109a0bcc06d4049829e0c9c024804b05e60c4402f80910175017e001883110ae1f7455d404183fe0102025c003009232843cb894b039e012c43f86a30031014e0798830809707fc41f8b71008220c2024c0030c960c44024887f0b0e14ec02588df06ae19a442b404983fe01240ff814f05fa00c4141835d145a001c04180da8097000c29d85870c9620040c78c390da50126400804182fa063c048821706a60ef201ac62d0c3a08ca011c44b004621da017c191031a07e405240238646220422b882d04ce0c443df401d838e0f6a00cc003104e1cd43fa401186f2063c0be837b0866065c4b840059b02017c054829a8007000c024800510ee2acc07d873c80171aec33a80f717321432004c0d10621000e0118005000621dc00486bd0086004422987c300160f6a008c6bd020d002e35e8655073a11dc07b84d90bf21aba004c00300120014011832500210026011800300ca002435e8043001600bc01a88e700820064205833500461af4021839d03620014245869704220f6c5f380f71876356200cc02300060024002801900821af4021806510fe0e740d8801d09161a5c10883db17ce03dc61d84d880831af41ce81b107ba041c5d2402f80320014032887f10ee1af45ea814d063e00740b3802f0102198c39987970fee) (q (ReplayFast.packedGroup 6 0x662e4866f02050046008801b10fd00465f387c3147610d416c400f80122192005c7c302f2002601780090022008c4bd400980060064004800f05320bac005801d05aa09940ad8023003e0d9c32c822300820b8437182370ada118c0b18084803f000c0078009003a0c8413287fd003e14fc43f401f803a003c004801905d6099400f40238032002400782eb012e110402883c50316074a00ec019009a000c004800f0642008c333800b0776113c43b801d005a33da00ec87f000600740048023001e0a64175844f10ee006400583bb1aea197c20784ad094a26041be8a7f07b602cc10d822d05ba15e4003860d080e00f200ec0030cce0024007832100160eec00e8cf707c600b63ce802d1ae9007600c8bf6802300240058325111d003e41f80030e6a007400180110d76002401782f90ffa0654127800b07760c8c192815b001d0076017800905f21ff40ca800b0896093c5a74011802203fc00440118006004402e801c8023006400e81cf005e002c00482f900222104425830d089e210c04b844114f22e840cf829b014e00dc08e8c468023000c00e802f0022002c00488a905f2199c653878d121a1bcc115858108da11cc43b844105ba062c2be401d8012007417c87fd032a093c005803b006a210201dc00300120c3401d800b00860ba445b401d803a002c46180030a76199c02185870de5010e1908008803b21fc0048043018e000c00c86cd001206d400583bb032a06f420d828305960f6c1f184a5082a252450c801c8087002c24a403b8006002417c87fd06ee06540da800b10fe06f41c98463052a025c1f3401186460022007c4ab0cae136459f85d51379002600c8009001e000c1b386bb00160eec021400f80060064029815b00121aec00583bb001e00ec2f080110ada03942558657087e2cfc31986210c5e10541ed81cb0119010e2558657087e18bc037401180320024029800f00861aec17e804f08920da419e803b0bc2056c005804900be0044426405f85fa02ba027c2fd00be00ea021c0190012014c007803b0bc220e4021832b0d760bf40ad800b08920da400840438d760e7403740118006010c1ce83bb01ca12ac32b8b0b00ce1b44323801103fa0a2a01dc0030d76002c1dd803b009e015c42680651095015e001869d0b7212ac32b8673087d013e43f80651015003e001801900a600240058057009e1784007856d025220fc001898d0f2e252c0ad86bb0522008c2278877055e05f4075817505820f241ed400f800614ec325800b0776003c031836101ca0352007c00305fa003c0e7815b00160eec4ea806901ca0452034c73300f6036a027c04f0006002c1dd80e5182d013e00180570076013c005878f0ffa000c1488b7106aa06ac34e81770e4201d447e80ed12a1013e027811f10fd013e001800b0d760eec034806d109609f402784ab109617442228218809f06fc35a860d01ee12bc027406d8006061c34e404f880e0fec027812307b6071c06640698076056c35d800b10fe1ffc0df844f100205f4075818307b617243378439040a1ad40038683128900ee0ad86bb037a0bf443f803b168d018e17e805f8bc2002c0ad86bb152e0e844e684af0411015e001800b07760394249405380120064026c00b008d01261958880808f000c1dd80e507c500ee14186bb0016112420384210c1e077c2674009800600640048543005e00ec5bd800b00c2046402b8049116a113c0238898809301940e7804d00922132026c0030c96150c331879712962dc201dc02f00120064001803b0b76150c325882d193a2c8201dc0030a86073c01d882d14ea1e5c4a58b7110fe20fc024c2f3003f1b340ad800b0162007c031403b8006150c4168a750f160c3c09740098036002201ac44f022900be005839a805b25d45dd401d8c4a0f2a004c82d003200b401a800310fe019400583bb001200743c7880b0ffe00bc2278800805f199c0be8c33081e01343fb401d80ca06f4068400982b621fc366806500160e0c004880b005e200401d80df09be0bcc05884070b8900260ad86cd00ca002c0de828304ca0bf4004835d059600741d9851b0006002c43a8541089e215c4218a7519921e2c2c08243060d00d643f882d006a1ff400c81bd0092000c00c80650016014c44787d1109a150403e873280a7002c049869f0016103c02940498d9a002c02483f480a7000c16c87c50a82199c0be88c3009b29d4148879702861e3201ac01910fe1ff40aa86cd037a007401a4049800608f410d8396806b002c1f1402d803220b401a800302b602e443f86cd00ca192c00583bb070600b43c7880b0e561454187868c805b000c13e81bf00160eec0de83d10322099417e860906ba191c01683a103e6125c003817d081e15e449a4035800621fc13e80190d9a002c1dd82d90f8a1edc22781bd07a206443e382cb02fa252420d8b7e805f05f437d8926803b05f420786fb1a5e136400e84a5039206141bf402d8006002c17e887f037a0a0c0c8807f037e07cc013874a8047002c43a401d82fa022200cc00b143d0056159800280230054050400b8022008c001800b0022192c6b1815080230044192800a80230074005839d0032099417980110bc200b45e4832906ce117c01782f301621d4c12282de805f051c085402d80360042015c3df031e00aa008c01d0032) (ReplayFast.packedGroup 6 0xc00e817d0032025c363801b039e008403280238efe120c118829b061228e42b681d48043003c01080230006002c00d82550a86006404b864b02fa198c3cb875711de1c441c3802d005e0bbc14c8d810cb205d406c402f80160cf400e8019007e212c360806e805b000c12a85430c96198c3cb88ef070e043c388869d035609340ed80550179008e005801900b6006c035883e8043006c007801d004209dc005800319421e5c4778bcd04aa150c0e7801d02fa006404b86c703020e1c4b38145128a0ae459c8007069633241358005053620ec2c084ea8043000c0058019062a006c650878b0c96016c276401b801600bc00cc00b0006192c007801900f6024400d85430042098c41685a90e662d344f7878b0f2e04cc09c890511de2f840a98c8306b1008600580030036003c00e887f086a01941dd882d0042008c01a8c331099008e005801d10fe006403d8095010e006c032882d0006150c3258ca10b161e2c3cb828f120a252c15b8175110204bc28b8023000d0086001882d0036150c5ed801880371ff40058003001e20b400c807b003a006c032887f161a1e5c04888ef1a7614ec325878b120a1ccc2d4835710ea008412e88bd13de054c087853d06b100860058003003201ec00e801b00ca21fc29d882d0b1605340f0820e8037002c0018019004214ec4168bdb0036078c405401b8016000c00c807b00422c343cb894b0f1a20b415b81750a76162c30b85e1010e0254231817d00363524394821d08da160411381d50ada07840018021003220b429d8bdb107d008641687fd1102002c00181bd0032021c04a846300f6192c0be80210a82198c2c587970c2e252c6c682b70b0205d40ea4021803a21fc21a8874803300740be802d0042006401b88810006003c131864b169a1e5c47783870a8627bc087801d0df634ec236878d121a1e2c48281810d0e145c0d5801e806f000c004800f0042192c00c8b4d0f2e17842a181cf003a00a441680ef045d006622c8881000600dc00e86fb10fe00cc23680210a8605f4363800f0c96198c0c080350f161e5c3c686c111fa23bc4a5890d04c2331c0b48a530d0e05d4332826f068e10c413581c70b921a0c2bf8019040e20ea01bc003003a120437d846d10fe00842a1817d0d8e003c325811907b6198c0c0878b0f2e1e3436085c911fa23bc486826102d2294c1a38829008a209a01ac00302ee150c2e085b0804300740be8021005b120c1af402180421ff2014c00b000600740be86c70612251415c8a390ada0f04003402180160084014845903c6002c001801d06ae0eec29d864b0cc61e34486802c805322040058003004214ec32586630f2e252c416870f02ea1e2c1ab83bb0f1a243400e8029005b362407240298006002c47e8291003a05f4363864b128a0ae42168859000e09ac0d989fd166e16dc09740218ffa000c005801d10fe10d40be86c7037a00840ba8185032e20b44b8842f086211b4019800704d600a443a8541005a213427f82710b9605aa016c0030c96198c3cb878d129624346634029837a21fc148870f11a61e3444080030016007421a864b12ba198c37386c10b921e7c30480e30ea1008e10181a505e9008643f81bd003a05f4363841b06fe09ac616401d8016000c00e802304fe00d4010853b001e04ec01488b908aa1d0401683bb186621040d58652805b002c011801d012e0c241d7869508260a6c137402b85f60f9a010c003003a008c13f8035001e04ec3ab800b005e0076001864b0052150c010802d003a096401d800e803b00b40108029003a003c01b84550aea20bc015800a806f15d441c402d8006008401485430c96003c131882d161a27bc3cb8135027e252c38a8711006e05dc55d8489035200e2010c0030052003c010802d02761d5a010c00b10fe008450f4037803a17c2014c0290ff900d600580910046097c1848a1e805b21fc011825f075220b2011c881003b000c016864b006a14ec0118037003a098c01dc13b13dd0076001802d006a00dc238853b0c9600742c386d2803b002c016819b003900de004803b10c9008e01a8023006e002c01e802d006a066c18a80030a76192c57780a2807b00d4016802300770cb401bc00304ba161c29d864b0da6130c4f7402388aa008a01ac00b0006192c01680350a86003c331878b0f2e1e3447e88ef121a00dc238813b15de08ac52988b91916016c18a8347107500de001864b0a86198c3cb88ef0f162414156867f065a2e1445c8c8b026a144c28b8153035602f43758bcd052e148a01ac00b005a00be04b87fd0006002c43f837707260bec4b48408805b002c001802f0c9614ec016809108e2003c09d8b0d13de1b4c3c585e50ed500b6001802f0a76192c0168ca10f161e5c48288ef001e20b42d78d9113c204d428984470a2e13e42dd81ab06b100be01780030016115443f864b012211c403d882d1a921e34331853310ea002c04a808708c6063c1a8817505c900be43f8a1f075e07fc1c5402d88aa00a41ff87fe8053002c22a835710e9008e004800b0ff60d5c433401d80121d92008c0b900172f9c3e18003001e008c008813700161d5c16c82bb0ff9004651d8011001600740234023801628ec008804b008d007e001866902a60d6200ec3d9031e0e141fb83b112be30b4161401b800614ec2c380290b15)))) (q (q (ReplayFast.packedGroup 5 0x213a006c001005200dc331882d0f1a003400c8880801300240b840638012129a005c0c30015006623e801880bf002419b405d811e002a001c7570005016e6c0800a80b32b540054057835a000a02ac36f0015014e0a9800280a3227c005404f80160e4c001404d86ee002a025cb290031012616a800a808f002c3718002808b2c34001401180220e34001404396f2002a020c01100b100fe0bf8018807b24fc00c4005800a0a5201dcca1000500e62de8002806f192c001403585f6002a019c44f003100ae20f8018805314ec001402788e60062011c081003100760048850802f00243fd40158a86000a009c00910e1003654f8881000620b4000853b0c9605943314001803200041f6887e80030014005801910fe003c5598001001a001400a8001800a0064005800f156621fc000802b105900060028013001e2acc010887f00021b0400b87fd003a20fa00bc00500fe228c1664013803221fc1f680050016006443f800f1566004c0068005002600560078ab310fe20b4422802280270014001800f1566004c03d8017105a009c014884d1016150c12a81770029005e0028003001e2acc009887f002e00cc42286c1004a0eec3c78035109a015c40540358006006403d864b0cc61ccc2c5878d052611f40c94033800a21fc0098017001e2acc41387f50042007200bc1bd0016000c00281bf032209e403f80cf002e1db405081010441004e00c887f07da004a018c3ed00310036017800d105900be0f0800a802700140058019002621fc416800f156600ae013800d805200342278060805300d43fe4027800a211443f802900161b042df80270ea200cc1e740298e7a0062013c6c1080212ac26a4013803221fc1f6887f0026006c0078021105a008e011802580161b040df826d079d008e440800b0032000c03c864b0cc61e2c3c6847d153e04ba010c0051089004e00c887f07da000c00c864b0026006c01087fd0a860074413884d0cc61e3423e831903250086002801b108a002400c800300160bfc41584a70ff620f43338bd3121630ec1f5401d800621fc360806d067a200c416401380160024002887f037e06f40c8827900fe006c009800711460b3430586c1003a00c412d83ef13fa034c21d884518a6359a00ec0050006009c1d9822107ae0582009c00b0006064401280130e9607d200dc0051565006643b80058016000c00e817d0032025c363801b0bc2008401188810016000c01480190042006c29d80970c9605f433185870da61e2c2368905028a001460e40298006002c00c80210036178404b801d02fa066c1ec80290ada0b0450c40218016025c015401b8016) (ReplayFast.packedGroup 4 0x6618a80008017005c014800d0002004c0058198802f005c43f801900360084012803300c10066004887f0032005c00680010042002c00d8033004a0c5442a4019802a1ff200bc0170036018a00bc00100120c5400e8017002a0034005c027006e008a004c00104fe00340008035062a006443f8009007e00e416b865900a2002c4f14039805200dc331879711de00bc4308001109a364c12580550066223a017c029006e198c3c6890d004e02b2004c001003221fc0148315001a0ab401b8009003a009c011c8dd13d900660268363009e001a006c32d000300dc0008029001e00fc331878b0f2e2414477894b003209740068d3b070e27bc087882d0046012c017400d801e000400c825d003600fc00686bd073a06c401480370cc61e4c3be879711de122c34b8581070e27bc015c5ed0be6043c01c804080330034007801b000200fc35e839d036200a401b86630f1a1d3c1ee8ab50d2e11b44168023005500360078001005200dc3318797129623bc3c58905007e20b4006825d117a27bc08780190046012c69d802f8b52014c1ac4019801a20b40078001005200dc3318797003608bc3fe80010052003c00d80370cc61e2c3c9877d001a1e5c47788bd04ba27bc087833d04ba00fc01780110b0e213408884ab0cae015c07c86b90082)) (q (ReplayFast.packedGroup 3 0x6d40ca803513fe0f0c088800b8b0e0042002c003001200040098587008a1e34486871d0009001e013841c800b0c5c013868a800721fc018800510fe0024003800f0042000c00d86c10262017a001c00b001e001c0048021006e0054001803b026604e43c587970f1a2414477890d005a2e1400f803c800f001400081b500ba003c006804900b6062c0108659008e001a006c00f001200840058003005a20fa005c7fd000b21fc00081b5009a06540de841b009e118c00281d500aa0f1c300801b04e21d441ed84a900b10026000827f002e00240068001001601143cb88ef003200bc405826300d60e1c426833d0085) (q (ReplayFast.packedGroup 2 0x23bc1c3833d00dd000600388810012000c002825d005201143cb80010f261df44778587070e006c01588b880030004003c009000601143c6890d000e2202000c003000a01143c9877d0f2e23bc004825d005200dc4f78387021e006c000800b10150006087800100ba000c00280450f261df4004825d0052) (ReplayFast.packedGroup 0 0x4800300020e74007803f04ba011400d87970d7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482640 : (runProg 6 (evenMask 217) (s2482640,get4 s2482640 0) p2482640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  intro h28 h33 h44 h58 h64 h94 h107 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2482640 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3990,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1053,Z2054,Z2900⟩,⟨⟨Z459,(R u33 Z4099 33),Z459,Z459⟩,Z1225,Z2366,Z3166⟩,⟨(R u94 Z695 94),(R Z1444 u124 124),Z2586,Z3489⟩,⟨Z891,Z1605,Z2753,Z3833⟩⟩,⟨⟨⟨Z179,Z4012,Z179,Z179⟩,Z1125,Z2148,(R u121 Z2933 121)⟩,⟨⟨Z491,Z4148,Z491,Z491⟩,(R u121 Z1274 121),(R (R (R Z2404 u39 39) u43 43) u45 45),(R Z3235 u64 64)⟩,⟨(R u71 Z740 71),(R u94 Z1537 94),Z2630,Z3563⟩,⟨Z911,Z1657,Z2793,Z3875⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4038,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),(R (R u107 Z2218 107) u108 108),(R u121 Z2980 121)⟩,⟨Z573,(R u94 Z1326 94),(R u44 Z2442 44),Z3298⟩,⟨Z780,Z1555,(R u60 Z2655 60),Z3614⟩,⟨Z956,Z1845,Z2824,Z3945⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4063,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1199,(R u101 Z2310 101),(R u60 (R u44 Z3060 44) 60)⟩,⟨Z631,Z1389,(R u121 Z2516 121),Z3341⟩,⟨Z808,Z1583,Z2685,Z3775⟩,⟨Z999,(R u101 Z1934 101),Z2859,(R u33 Z3966 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3995,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1062,(R Z2059 u103 103),Z2907⟩,⟨⟨Z473,Z4108,Z473,Z473⟩,Z1229,Z2370,(R (R Z3183 u30 30) u58 58)⟩,⟨Z705,(R u94 Z1475 94),Z2591,Z3505⟩,⟨Z897,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2771,Z3854⟩⟩,⟨⟨⟨Z183,Z4018,Z183,Z183⟩,(R u7 Z1139 7),Z2163,(R u121 Z2937 121)⟩,⟨⟨Z522,Z4154,Z522,Z522⟩,(R u121 Z1280 121),Z2412,Z3246⟩,⟨(R u71 Z748 71),(R u94 Z1541 94),Z2642,Z3569⟩,⟨Z924,Z1752,Z2797,Z3880⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4045,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1177,(R u107 Z2222 107),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z578,Z1341,Z2464,Z3305⟩,⟨Z791,Z1559,(R u60 Z2661 60),Z3619⟩,⟨(R Z966 u67 67),(R Z1865 u108 108),Z2834,Z3953⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4070,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1209,(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨(R Z647 u69 69),Z1393,(R u121 Z2529 121),Z3385⟩,⟨(R u65 Z849 65),Z1588,(R Z2694 u124 124),Z3783⟩,⟨Z1005,(R u101 Z1939 101),Z2872,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4000,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1073 u69 69),(R u121 Z2096 121),Z2911⟩,⟨⟨Z479,Z4113,Z479,Z479⟩,(R u57 Z1239 57),Z2375,(R u94 Z3194 94)⟩,⟨(R u7 Z714 7),(R u94 Z1529 94),Z2601,Z3515⟩,⟨Z903,(R u94 Z1633 94),Z2781,Z3861⟩⟩,⟨⟨⟨Z187,Z4025,Z187,Z187⟩,(R u7 Z1148 7),(R Z2167 u108 108),(R u121 Z2941 121)⟩,⟨⟨(R u107 Z529 107),Z4160,(R u107 Z529 107),(R u107 Z529 107)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u107 Z2420 107),Z3259⟩,⟨Z758,(R u94 Z1545 94),Z2646,Z3575⟩,⟨(R (R Z943 u3 3) u17 17),Z1758,Z2802,Z3884⟩⟩,⟨⟨⟨Z334,Z4050,Z334,Z334⟩,Z1187,(R u44 Z2238 44),(R u57 Z3012 57)⟩,⟨Z593,(R Z1365 u28 28),Z2476,(R Z3315 u124 124)⟩,⟨Z797,Z1566,Z2666,Z3710⟩,⟨Z971,(R Z1869 u108 108),Z2841,Z3958⟩⟩,⟨⟨⟨(R u65 Z421 65),Z4077,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1215,Z2345,(R u121 Z3137 121)⟩,⟨Z653,Z1425,Z2554,Z3422⟩,⟨(R u65 Z856 65),Z1592,(R u101 Z2732 101),Z3816⟩,⟨Z1017,Z2011,(R Z2884 u64 64),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4005,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u94 Z1104 94),(R u121 Z2109 121),(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58)⟩,⟨⟨Z484,Z4136,Z484,Z484⟩,(R u121 Z1265 121),Z2379,Z3211⟩,⟨(R u7 Z725 7),(R u94 Z1533 94),(R Z2619 u35 35),Z3547⟩,⟨Z907,Z1639,Z2788,Z3866⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u38 38),Z4032,(R (R (R Z269 u2 2) u5 5) u38 38),(R (R (R Z269 u2 2) u5 5) u38 38)⟩,(R u71 Z1163 71),(R u107 Z2213 107),(R u121 Z2945 121)⟩,⟨⟨Z546,Z4167,Z546,Z546⟩,(R u94 Z1315 94),(R Z2432 u103 103),Z3263⟩,⟨Z772,(R u94 Z1551 94),Z2651,Z3591⟩,⟨Z948,(R u107 Z1799 107),Z2806,Z3941⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4058,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1195,(R u60 (R u44 Z2243 44) 60),(R u121 Z3038 121)⟩,⟨(R Z597 u108 108),Z1379,(R Z2484 u108 108),Z3333⟩,⟨Z802,Z1579,Z2677,Z3756⟩,⟨(R Z992 u28 28),(R u101 Z1901 101),Z2850,Z3962⟩⟩,⟨⟨⟨Z436,(R u33 Z4089 33),Z436,Z436⟩,Z1221,Z2359,(R u121 Z3144 121)⟩,⟨(R u94 Z684 94),Z1432,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3458⟩,⟨Z877,Z1598,(R u101 Z2740 101),Z3827⟩,⟨Z1021,Z2050,Z2888,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1054,Z2055,Z2901⟩,⟨⟨Z467,(R u33 Z4101 33),Z467,Z467⟩,Z1226,Z2367,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u94 Z697 94),Z1447,Z2588,Z3495⟩,⟨Z892,Z1606,Z2764,Z3835⟩⟩,⟨⟨⟨Z180,Z4013,Z180,Z180⟩,(R u7 Z1132 7),Z2150,(R u121 Z2934 121)⟩,⟨⟨Z493,Z4149,Z493,Z493⟩,(R u121 Z1276 121),(R (R (R Z2408 u39 39) u43 43) u45 45),(R Z3236 u64 64)⟩,⟨(R u71 Z742 71),(R u94 Z1538 94),Z2636,Z3564⟩,⟨Z915,Z1749,Z2794,Z3876⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4041,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1172 71),(R (R u107 Z2219 107) u108 108),(R u121 Z2981 121)⟩,⟨Z574,(R u94 Z1327 94),(R u44 Z2448 44),Z3299⟩,⟨Z785,Z1556,(R u60 Z2656 60),Z3615⟩,⟨Z958,Z1847,(R (R Z2829 u39 39) u53 53),(R u33 Z3946 33)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4064,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1200,(R u101 Z2311 101),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨Z637,Z1390,(R u121 Z2519 121),Z3372⟩,⟨(R u65 Z840 65),Z1584,Z2686,Z3776⟩,⟨Z1000,(R u101 Z1936 101),Z2860,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3997,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1067,(R Z2060 u103 103),Z2908⟩,⟨⟨Z476,Z4109,Z476,Z476⟩,Z1231,Z2371,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u7 Z707 7),Z1499,Z2592,Z3506⟩,⟨Z899,(R (R Z1630 u30 30) u64 64),(R (R Z2777 u38 38) u53 53),Z3858⟩⟩,⟨⟨⟨Z184,Z4019,Z184,Z184⟩,(R u7 Z1141 7),(R Z2164 u108 108),(R u121 Z2938 121)⟩,⟨⟨(R u107 Z523 107),Z4156,(R u107 Z523 107),(R u107 Z523 107)⟩,Z1282,(R u107 Z2414 107),Z3253⟩,⟨(R u71 Z749 71),(R u94 Z1542 94),Z2643,Z3570⟩,⟨Z926,Z1753,Z2798,Z3881⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4046,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1182,(R u60 (R u44 Z2235 44) 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z583,(R Z1362 u28 28),Z2465,Z3306⟩,⟨Z794,Z1560,(R u60 Z2662 60),Z3620⟩,⟨(R Z968 u67 67),(R Z1866 u108 108),Z2836,Z3954⟩⟩,⟨⟨⟨Z386,Z4073,Z386,Z386⟩,Z1210,Z2325,(R u57 Z3118 57)⟩,⟨(R Z649 u69 69),Z1421,(R u121 Z2532 121),Z3386⟩,⟨(R u65 Z851 65),Z1589,(R Z2697 u124 124),Z3784⟩,⟨Z1007,(R u101 Z1940 101),(R Z2880 u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4001,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u121 Z2100 121),(R u57 Z2919 57)⟩,⟨⟨Z480,Z4133,Z480,Z480⟩,(R u57 Z1242 57),Z2376,(R u94 Z3203 94)⟩,⟨(R u7 Z720 7),(R u94 Z1530 94),(R (R Z2615 u35 35) u49 49),Z3519⟩,⟨Z904,(R u94 Z1634 94),Z2783,Z3862⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4028,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u7 Z1149 7),Z2168,(R u121 Z2942 121)⟩,⟨⟨(R u107 Z535 107),Z4161,(R u107 Z535 107),(R u107 Z535 107)⟩,(R (R Z1312 u28 28) u58 58),(R u107 Z2421 107),Z3260⟩,⟨Z761,(R u94 Z1546 94),Z2647,Z3577⟩,⟨Z944,(R Z1760 u97 97),Z2803,Z3886⟩⟩,⟨⟨⟨(R u7 Z337 7),(R u33 Z4051 33),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1191,(R u60 (R u44 Z2239 44) 60),(R u57 Z3014 57)⟩,⟨(R Z594 u108 108),(R Z1366 u28 28),Z2477,Z3326⟩,⟨Z799,Z1568,(R u60 Z2667 60),Z3713⟩,⟨Z974,(R Z1870 u108 108),Z2843,Z3959⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4078,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1217,Z2348,(R u121 Z3138 121)⟩,⟨Z665,Z1426,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3425⟩,⟨Z859,Z1594,(R u101 Z2734 101),Z3823⟩,⟨Z1018,Z2028,(R Z2885 u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨Z141,Z4008,Z141,Z141⟩,(R u94 Z1110 94),Z2117,(R u121 Z2930 121)⟩,⟨⟨Z485,Z4138,Z485,Z485⟩,(R u121 Z1268 121),Z2380,(R Z3232 u64 64)⟩,⟨(R u71 Z733 71),(R u94 Z1534 94),(R (R Z2620 u35 35) u49 49),Z3548⟩,⟨Z908,(R u94 Z1643 94),Z2790,Z3868⟩⟩,⟨⟨⟨Z285,Z4034,Z285,Z285⟩,(R u71 Z1165 71),(R u107 Z2214 107),(R u121 Z2977 121)⟩,⟨(R u44 Z550 44),(R u94 Z1319 94),Z2435,Z3292⟩,⟨Z774,(R u94 Z1552 94),(R u60 Z2652 60),Z3596⟩,⟨Z950,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2811,Z3942⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4059,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1196,(R u44 (R Z2245 u43 43) 44),(R u121 (R u107 Z3039 107) 121)⟩,⟨(R Z598 u108 108),Z1381,Z2485,Z3335⟩,⟨Z803,Z1580,Z2679,Z3757⟩,⟨(R Z995 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2855 u103 103),Z3963⟩⟩,⟨⟨⟨Z440,(R u33 Z4091 33),Z440,Z440⟩,Z1222,Z2361,(R u121 Z3149 121)⟩,⟨(R u94 Z688 94),Z1434,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3469⟩,⟨Z879,Z1600,(R u101 Z2742 101),Z3828⟩,⟨Z1022,Z2051,Z2889,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3993,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1056,Z2056,Z2904⟩,⟨⟨Z469,Z4105,Z469,Z469⟩,Z1227,Z2368,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u94 Z698 94),(R Z1469 u30 30),Z2589,Z3500⟩,⟨Z894,(R (R Z1627 u28 28) u30 30),Z2766,Z3837⟩⟩,⟨⟨⟨Z181,Z4015,Z181,Z181⟩,(R u7 Z1135 7),Z2152,(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u43 43),Z4152,(R (R (R Z515 u3 3) u9 9) u43 43),(R (R (R Z515 u3 3) u9 9) u43 43)⟩,(R u121 Z1277 121),(R u107 Z2409 107),Z3240⟩,⟨(R u71 Z745 71),(R u94 Z1539 94),Z2639,Z3566⟩,⟨Z917,Z1750,Z2795,Z3877⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4043,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1174 71),(R (R u107 Z2220 107) u108 108),(R u121 Z2982 121)⟩,⟨Z575,(R u94 Z1331 94),(R Z2459 u64 64),Z3300⟩,⟨Z788,Z1557,(R u60 Z2658 60),Z3616⟩,⟨Z961,Z1848,(R (R Z2830 u39 39) u53 53),Z3948⟩⟩,⟨⟨⟨(R u71 Z368 71),(R u33 Z4065 33),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1202,(R u101 Z2313 101),Z3105⟩,⟨Z638,Z1391,(R u121 Z2523 121),Z3382⟩,⟨(R u65 Z843 65),Z1585,Z2689,Z3778⟩,⟨Z1002,(R u101 Z1937 101),Z2863,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3998,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1070 u69 69),(R Z2061 u103 103),Z2909⟩,⟨⟨Z477,Z4110,Z477,Z477⟩,Z1232,Z2372,(R u94 Z3188 94)⟩,⟨(R u7 Z710 7),(R u94 Z1527 94),Z2593,Z3509⟩,⟨Z901,(R (R Z1631 u28 28) u64 64),(R (R Z2778 u38 38) u53 53),Z3859⟩⟩,⟨⟨⟨Z185,(R u33 Z4020 33),Z185,Z185⟩,(R u7 Z1145 7),(R Z2165 u108 108),(R u121 Z2939 121)⟩,⟨⟨Z525,Z4157,Z525,Z525⟩,Z1288,(R u107 Z2415 107),Z3257⟩,⟨(R u71 Z751 71),(R u94 Z1543 94),Z2644,Z3572⟩,⟨Z935,Z1754,Z2799,Z3882⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4048,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1184,(R u44 Z2236 44),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z584,(R Z1363 u28 28),Z2471,Z3310⟩,⟨Z795,Z1562,(R u60 Z2664 60),Z3658⟩,⟨(R Z969 u67 67),Z1867,Z2837,Z3955⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4074,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1212,Z2329,(R u121 Z3132 121)⟩,⟨(R Z651 u69 69),Z1422,(R Z2537 u97 97),Z3388⟩,⟨(R u65 Z853 65),Z1590,(R Z2698 u124 124),Z3789⟩,⟨Z1008,(R u101 Z1941 101),(R Z2881 u64 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4002,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1080,(R u121 (R u107 Z2102 107) 121),(R u57 Z2922 57)⟩,⟨⟨Z481,Z4134,Z481,Z481⟩,(R u57 Z1248 57),Z2377,(R u94 Z3204 94)⟩,⟨(R u7 Z722 7),(R u94 Z1531 94),(R Z2616 u49 49),Z3534⟩,⟨Z905,(R u94 Z1635 94),Z2784,Z3863⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4029,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u71 Z1158 71),(R Z2169 u108 108),(R u121 Z2943 121)⟩,⟨⟨(R u107 Z538 107),Z4163,(R u107 Z538 107),(R u107 Z538 107)⟩,(R (R Z1313 u30 30) u58 58),Z2424,Z3261⟩,⟨Z768,(R u94 Z1547 94),Z2648,Z3579⟩,⟨Z945,(R Z1761 u97 97),Z2804,Z3939⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4053,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1193,(R u60 (R u44 Z2240 44) 60),(R u121 Z3036 121)⟩,⟨(R Z595 u108 108),Z1375,(R Z2482 u108 108),Z3328⟩,⟨Z800,Z1569,Z2674,Z3727⟩,⟨Z977,(R u101 Z1891 101),Z2845,Z3960⟩⟩,⟨⟨⟨(R u65 Z427 65),(R u33 Z4079 33),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1219,Z2356,(R u121 Z3142 121)⟩,⟨(R Z676 u30 30),Z1428,(R (R Z2563 u49 49) u58 58),Z3428⟩,⟨Z864,Z1595,(R u101 Z2736 101),Z3824⟩,⟨Z1019,Z2048,Z2886,Z3981⟩⟩⟩,⟨⟨⟨⟨Z161,Z4010,Z161,Z161⟩,(R u94 Z1113 94),(R u44 Z2130 44),(R u121 Z2931 121)⟩,⟨⟨Z486,Z4139,Z486,Z486⟩,(R u121 Z1270 121),Z2381,(R Z3233 u64 64)⟩,⟨(R u71 Z736 71),(R u94 Z1535 94),Z2626,Z3550⟩,⟨Z909,(R u94 Z1644 94),Z2791,Z3873⟩⟩,⟨⟨⟨Z287,Z4035,Z287,Z287⟩,(R u71 Z1167 71),(R u107 Z2216 107),(R u121 Z2978 121)⟩,⟨(R u44 Z553 44),(R u94 Z1320 94),(R u44 Z2436 44),Z3293⟩,⟨Z777,Z1553,Z2653,Z3610⟩,⟨Z952,Z1818,Z2813,Z3943⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4060,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1197,(R u101 Z2304 101),(R u121 Z3040 121)⟩,⟨Z599,Z1384,(R Z2486 u108 108),Z3337⟩,⟨Z804,Z1581,Z2680,Z3762⟩,⟨(R Z996 u28 28),(R u101 Z1932 101),(R Z2856 u103 103),Z3964⟩⟩,⟨⟨⟨Z452,(R u33 Z4093 33),Z452,Z452⟩,Z1223,Z2362,(R u121 Z3150 121)⟩,⟨(R u94 Z690 94),Z1437,(R (R Z2567 u34 34) u58 58),Z3472⟩,⟨Z882,Z1603,(R u101 Z2745 101),Z3829⟩,⟨Z1023,Z2052,Z2895,(R u33 Z3985 33)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3994,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1058,Z2057,Z2906⟩,⟨⟨Z470,Z4107,Z470,Z470⟩,Z1228,Z2369,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z700,(R Z1470 u30 30),Z2590,Z3501⟩,⟨Z895,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2768,Z3841⟩⟩,⟨⟨⟨Z182,Z4017,Z182,Z182⟩,(R u7 Z1137 7),Z2161,(R u121 Z2936 121)⟩,⟨⟨Z520,Z4153,Z520,Z520⟩,(R u121 Z1279 121),Z2411,Z3245⟩,⟨(R u71 Z746 71),(R u94 Z1540 94),Z2641,Z3568⟩,⟨Z922,Z1751,Z2796,Z3879⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4044,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1175 71),(R (R u107 Z2221 107) u108 108),Z2999⟩,⟨Z577,Z1338,Z2463,Z3304⟩,⟨Z790,Z1558,Z2660,Z3617⟩,⟨(R Z964 u67 67),Z1860,Z2833,Z3951⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4067,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1205,(R u101 Z2316 101),(R u57 Z3106 57)⟩,⟨(R Z646 u69 69),Z1392,(R u121 Z2525 121),Z3384⟩,⟨(R u65 Z845 65),Z1586,Z2692,Z3780⟩,⟨Z1004,(R u101 Z1938 101),Z2866,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3999,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1072 u69 69),(R u121 (R u107 Z2093 107) 121),Z2910⟩,⟨⟨Z478,Z4112,Z478,Z478⟩,Z1235,Z2374,(R u94 Z3193 94)⟩,⟨(R u7 Z713 7),(R u94 Z1528 94),Z2594,Z3512⟩,⟨Z902,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2780,Z3860⟩⟩,⟨⟨⟨Z186,Z4022,Z186,Z186⟩,(R u7 Z1146 7),(R Z2166 u108 108),(R u121 Z2940 121)⟩,⟨⟨(R u107 Z526 107),Z4158,(R u107 Z526 107),(R u107 Z526 107)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2418,Z3258⟩,⟨Z754,(R u94 Z1544 94),Z2645,Z3574⟩,⟨(R (R Z940 u3 3) u17 17),Z1755,Z2801,Z3883⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4049,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1186,(R u60 (R u44 Z2237 44) 60),(R u57 Z3010 57)⟩,⟨Z586,(R Z1364 u28 28),Z2475,(R Z3313 u124 124)⟩,⟨Z796,Z1563,(R u60 Z2665 60),Z3708⟩,⟨Z970,(R Z1868 u108 108),Z2839,Z3956⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4075,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1213,Z2341,(R u121 Z3136 121)⟩,⟨Z652,Z1423,Z2541,Z3390⟩,⟨(R u65 Z854 65),Z1591,(R u101 Z2729 101),Z3811⟩,⟨Z1015,Z1957,(R Z2883 u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R u33 Z4003 33),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1097 u30 30),(R u121 (R u107 Z2106 107) 121),(R u57 Z2925 57)⟩,⟨⟨Z482,Z4135,Z482,Z482⟩,(R (R Z1256 u9 9) u17 17),Z2378,Z3205⟩,⟨(R u7 Z723 7),(R u94 Z1532 94),(R (R Z2618 u35 35) u49 49),Z3545⟩,⟨Z906,(R u94 Z1636 94),Z2786,Z3864⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4030,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u71 Z1161 71),(R u107 Z2207 107),(R u121 Z2944 121)⟩,⟨⟨(R Z540 u67 67),Z4164,(R Z540 u67 67),(R Z540 u67 67)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u107 Z2427 107),Z3262⟩,⟨Z770,(R u94 Z1550 94),(R u60 Z2649 60),Z3589⟩,⟨Z947,(R Z1763 u97 97),Z2805,Z3940⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4056,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1194,(R u60 (R u44 Z2242 44) 60),(R u121 (R u107 Z3037 107) 121)⟩,⟨(R Z596 u108 108),Z1378,(R Z2483 u108 108),Z3331⟩,⟨Z801,Z1574,Z2676,Z3755⟩,⟨(R Z991 u28 28),(R u101 Z1892 101),Z2847,Z3961⟩⟩,⟨⟨⟨(R u65 Z430 65),(R u33 Z4085 33),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1220,Z2358,(R u121 Z3143 121)⟩,⟨(R u94 Z681 94),Z1431,(R (R Z2564 u34 34) u49 49),Z3449⟩,⟨Z875,Z1597,(R u101 Z2738 101),Z3825⟩,⟨Z1020,Z2049,Z2887,Z3982⟩⟩⟩,⟨⟨⟨⟨Z178,Z4011,Z178,Z178⟩,(R u94 Z1120 94),(R (R (R Z2142 u34 34) u41 41) u58 58),(R u121 Z2932 121)⟩,⟨⟨Z487,Z4147,Z487,Z487⟩,(R u121 Z1271 121),Z2382,(R Z3234 u64 64)⟩,⟨(R u71 Z739 71),(R u94 Z1536 94),Z2627,Z3559⟩,⟨Z910,(R u94 Z1646 94),Z2792,Z3874⟩⟩,⟨⟨⟨(R Z294 u69 69),(R u33 Z4036 33),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u71 Z1169 71),(R (R u107 Z2217 107) u108 108),(R u121 Z2979 121)⟩,⟨(R u44 Z559 44),(R u94 Z1325 94),Z2439,Z3294⟩,⟨Z778,Z1554,Z2654,Z3613⟩,⟨Z954,(R (R Z1841 u34 34) u35 35),Z2815,Z3944⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4061,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1198,(R u101 Z2307 101),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R (R (R Z625 u5 5) u9 9) u45 45),Z1388,(R Z2487 u108 108),Z3339⟩,⟨Z805,Z1582,Z2683,Z3763⟩,⟨Z997,(R u101 Z1933 101),(R Z2858 u103 103),Z3965⟩⟩,⟨⟨⟨Z456,(R u33 Z4095 33),Z456,Z456⟩,Z1224,Z2365,Z3158⟩,⟨(R u94 Z694 94),(R Z1442 u124 124),Z2584,Z3473⟩,⟨(R (R Z887 u2 2) u17 17),Z1604,Z2748,Z3830⟩,⟨(R (R (R Z1049 u5 5) u17 17) u53 53),Z2053,Z2898,Z3987⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482640 ok2482640)
