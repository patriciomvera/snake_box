import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2482532 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85772107743256) (lf 155653) (lf 155653)) (lf 57177826205734) (lf 53331750395977) (lf 15772442795)) (node (node (lf 647215) (lf 117660629778496) (lf 647215) (lf 647215)) (lf 483379) (lf 119311441666201) (lf 1859795)) (node (node (lf 18143619768341) (lf 139653278580836) (lf 18143619768341) (lf 18143619768341)) (lf 1581121) (lf 9298167940976811278492) (lf 141304291885280)) (node (lf 1318945) (lf 468418346611163204) (lf 15638241477) (lf 3162443))) (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (lf 102266259726498) (lf 5704933395) (lf 8389501029)) (node (node (lf 3288473609) (lf 15301640259) (lf 3288473609) (lf 3288473609)) (lf 1531963) (lf 4501428942933745877018) (lf 17114833147)) (node (lf 10404224882845128286226) (lf 1597507) (lf 140202833862871) (lf 3211529)) (node (lf 53330676293649) (lf 745549) (lf 131407143526599) (lf 3244383))) (node (node (node (lf 1368199) (lf 105564391079976) (lf 1368199) (lf 1368199)) (lf 3154468903) (lf 46734747664404) (lf 61030076833839)) (node (node (lf 5570207763) (lf 139651399532616) (lf 5570207763) (lf 5570207763)) (lf 4362575901) (lf 68725718605853) (lf 68726725247036)) (node (lf 51129505521677) (lf 55531042086981) (lf 141302345474265) (lf 3277079)) (node (lf 8265006124671624741008) (lf 1679437) (lf 57731273269289) (lf 10200743943))) (node (node (node (lf 110512261243017) (lf 109963645616186) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 122610110882003) (lf 495455339618631728)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 4228341791) (lf 123709890977949) (lf 69827176415294)) (node (lf 2080595991) (lf 8412670172895966150788) (lf 7181459491) (lf 3195197)) (node (lf 1876101) (lf 15906480325) (lf 128108407095464) (lf 1105999)))) (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (lf 1384615) (lf 53331750363153) (lf 7315742821)) (node (node (lf 1433745) (lf 138551351017536) (lf 1433745) (lf 1433745)) (lf 3959840787) (lf 123709622395033) (lf 16577781975)) (node (lf 17593863946260) (lf 35738221944865) (lf 69825498701915) (lf 3162371)) (node (lf 35736342749209) (lf 128106595147973) (lf 61029942616135) (lf 3293515))) (node (node (node (lf 306255770582843397) (lf 13087506460) (lf 306255770582843397) (lf 306255770582843397)) (lf 7315267627) (lf 14430150867) (lf 139104127590605)) (node (node (lf 5436219409) (lf 16912449603) (lf 5436219409) (lf 5436219409)) (lf 105015911211163) (lf 14832853147) (lf 17114816747)) (node (lf 120407060603027) (lf 811075) (lf 9371954918371161129118) (lf 3244301)) (node (lf 88521357631641) (lf 876635) (lf 9076843046387410583718) (lf 3195235))) (node (node (node (lf 22541666164741) (lf 11274936360) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 120960776315090) (lf 140203773485287)) (node (node (lf 14161207443) (lf 14362992726) (lf 14161207443) (lf 14161207443)) (lf 11658900736126696767516) (lf 68725987057741) (lf 1153060609606910172)) (node (lf 3394471143134332141588) (lf 97926681079912863791333380) (lf 9445746397716005191888) (lf 3326235)) (node (lf 441380254091886627) (lf 5436448781) (lf 7047258185) (lf 11274616839))) (node (node (node (lf 5167620109) (lf 117660227125306) (lf 5167620109) (lf 5167620109)) (lf 3288670225) (lf 118211661586583) (lf 1007715)) (node (node (lf 2080579607) (lf 139652204838996) (lf 2080579607) (lf 2080579607)) (lf 8523341871) (lf 123709890928845) (lf 141304358887615)) (node (lf 6375596055) (lf 98531217785703672605851654) (lf 15369789603) (lf 3277119)) (node (lf 2751782947) (lf 15906480269) (lf 8255283307) (lf 14362001415)))) (node (node (node (node (lf 1204359) (lf 13892780056) (lf 1204359) (lf 1204359)) (lf 3959808043) (lf 123709085556937) (lf 8389501035)) (node (node (lf 1695903) (lf 1695811) (lf 1695903) (lf 1695903)) (lf 4161159206) (lf 1008925627905540248) (lf 8389615723)) (node (lf 14563877015) (lf 35738154827808) (lf 69825498701855) (lf 3227907)) (node (lf 35736342732825) (lf 128107668971721) (lf 56631493189671) (lf 3244369))) (node (node (node (lf 1613957) (lf 116558702215196) (lf 1613957) (lf 1613957)) (lf 59377654825002) (lf 14430134419) (lf 1957999)) (node (node (lf 11879456909) (lf 13422420040) (lf 11879456909) (lf 11879456909)) (lf 137451504222362) (lf 16846119067) (lf 16846119099)) (node (lf 981871590655615122) (lf 1859779) (lf 53332690051105) (lf 3260687)) (node (lf 88521223381137) (lf 1794253) (lf 7047274597) (lf 3211631))) (node (node (node (lf 40133852274697) (lf 123156577386536) (lf 40133852274697) (lf 40133852274697)) (lf 12819226795) (lf 1761367) (lf 7449976937)) (node (node (lf 46730922074131) (lf 15302516836) (lf 46730922074131) (lf 46730922074131)) (lf 35738356244511) (lf 51132995575837) (lf 140754468831452)) (node (lf 120957017759898) (lf 125908377215173) (lf 9445746397715736690848) (lf 3326241)) (node (lf 11476983971) (lf 6241755149) (lf 860201) (lf 12885426183))) (node (node (node (lf 112710479093893) (lf 138550948364346) (lf 112710479093893) (lf 112710479093893)) (lf 401425) (lf 9076770979996205891734) (lf 811059)) (node (node (lf 5838725143) (lf 138552827412566) (lf 5838725143) (lf 5838725143)) (lf 106115691405471) (lf 123709890863261) (lf 9445881521099733975230)) (node (lf 10805829783) (lf 8486430125394151096454) (lf 1876069) (lf 3195205)) (node (lf 6912548903) (lf 647239) (lf 7449960491) (lf 15301640199)))) (node (node (node (node (lf 1597603) (lf 125354526933016) (lf 1597603) (lf 1597603)) (lf 10994736881380318601250) (lf 1008921229322190992) (lf 8389501005)) (node (node (lf 1140957193) (lf 14362001475) (lf 1140957193) (lf 1140957193)) (lf 1581225) (lf 6241869907) (lf 8523833435)) (node (lf 32437673631771) (lf 12953460897) (lf 105784551419033653416149022) (lf 3293443)) (node (lf 53330676293661) (lf 8560262138234951729288) (lf 468430992672604198) (lf 3178845))) (node (node (node (lf 319495) (lf 126454307012636) (lf 319495) (lf 319495)) (lf 59377654824972) (lf 46734814781461) (lf 8523735143)) (node (node (lf 1204243) (lf 123158724870216) (lf 1204243) (lf 1204243)) (lf 68723839311931) (lf 68725987057755) (lf 68727664902236)) (node (lf 33537319477275) (lf 42336097181701) (lf 53332622934048) (lf 3227925)) (node (lf 123708011454621) (lf 1794243) (lf 7047274569) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 139649252048936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1450033) (lf 51682885648454) (lf 7449747505)) (node (node (lf 46730922074117) (lf 16913129596) (lf 46730922074117) (lf 46730922074117)) (lf 8523358271) (lf 105181121531399715726917660) (lf 69827243532351)) (node (lf 2214846491) (lf 125908377182341) (lf 7181475939) (lf 3326247)) (node (lf 1876131) (lf 14832771277) (lf 128108608659625) (lf 1597575))) (node (node (node (lf 385041) (lf 109964048269376) (lf 385041) (lf 385041)) (lf 4362477585) (lf 119311441764553) (lf 2023651)) (node (node (lf 711652314142883974) (lf 138553498501216) (lf 711652314142883974) (lf 711652314142883974)) (lf 140200551866543) (lf 139103053717661) (lf 141304359002337)) (node (lf 14966579355) (lf 40136939708425) (lf 57181383442500) (lf 3227975)) (node (lf 127004935774371) (lf 1695943) (lf 15906726115) (lf 16912449543))))) (node (node (node (node (node (lf 286725) (lf 92369177608216) (lf 286725) (lf 286725)) (lf 57177356419080) (lf 5436448841) (lf 16846250155)) (node (node (lf 9961593105864873607174) (lf 123158187999296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 417827) (lf 123709622493385) (lf 137455464104146)) (node (node (lf 13745439023113) (lf 138553901154406) (lf 13745439023113) (lf 13745439023113)) (lf 35738356260913) (lf 9298154428528259072156) (lf 141304291885248)) (node (lf 18144022470681) (lf 468414498119122952) (lf 15906676933) (lf 3195211))) (node (node (node (lf 4630585349) (lf 102265050841116) (lf 4630585349) (lf 4630585349)) (lf 128654538793122) (lf 6107619411) (lf 7315693645)) (node (node (lf 5435957257) (lf 15302418532) (lf 5435957257) (lf 5435957257)) (lf 4501284810151336230954) (lf 14967087323) (lf 16980599019)) (node (lf 10404368998033204142098) (lf 565315) (lf 140202833862815) (lf 3227913)) (node (lf 87045020344130017658339344) (lf 876621) (lf 9076870068535266394310) (lf 3277151))) (node (node (node (lf 1630343) (lf 11274838056) (lf 1630343) (lf 1630343)) (lf 7449468971) (lf 414377900465750036) (lf 69826438324271)) (node (node (lf 1812127763) (lf 14227767375) (lf 1812127763) (lf 1812127763)) (lf 8389140541) (lf 53332555767885) (lf 141304224768221)) (node (lf 51131384602653) (lf 46734412128261) (lf 141302345474257) (lf 3195163)) (node (lf 1335331) (lf 5436448837) (lf 860261) (lf 10201653272))) (node (node (node (lf 1155085) (lf 12482895930) (lf 1155085) (lf 1155085)) (lf 3288719401) (lf 119311441748167) (lf 60480387940400)) (node (node (lf 17044108140563) (lf 125358553464916) (lf 17044108140563) (lf 17044108140563)) (lf 8523341883) (lf 139103053766869) (lf 69826371108926)) (node (lf 4228112411) (lf 1630279) (lf 106993846205060452603936802) (lf 3244349)) (node (lf 125355601182852) (lf 13758931085) (lf 1925227) (lf 1695879)))) (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (lf 1908905) (lf 5436416017) (lf 8389501035)) (node (node (lf 1302663) (lf 139650862661696) (lf 1302663) (lf 1302663)) (lf 4228276263) (lf 1008925627905638600) (lf 139654554501334)) (node (lf 13745371906056) (lf 35738289143856) (lf 53332690034719) (lf 3187075)) (node (lf 53328528793625) (lf 128107668906183) (lf 57731273252903) (lf 3342667))) (node (node (node (lf 1122437) (lf 109961632350236) (lf 1122437) (lf 1122437)) (lf 7315365931) (lf 14698586323) (lf 138554371817700)) (node (node (lf 2951695242168969035784) (lf 16913031292) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 104466155389082) (lf 14967070931) (lf 17114816731)) (node (lf 120409073885339) (lf 1614019) (lf 9371950412022486253726) (lf 3162383)) (node (lf 106113677910173) (lf 12175328519692063703106) (lf 9076870068535266164902) (lf 3228003))) (node (node (node (lf 40133852209157) (lf 13892911144) (lf 40133852209157) (lf 40133852209157)) (lf 11879702699) (lf 118761551708356) (lf 140203773452463)) (node (node (lf 14161240211) (lf 15033172047) (lf 14161240211) (lf 14161240211)) (lf 1564735) (lf 53332555702301) (lf 140754468946156)) (node (lf 121506840682651) (lf 97926681115943859833552900) (lf 8302034753247350751392) (lf 3178785)) (node (lf 1368227) (lf 6241755205) (lf 7047258153) (lf 11275395112))) (node (node (node (lf 9887797112474236461060) (lf 123157785346106) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 401449) (lf 9076798002144061571270) (lf 1007699)) (node (node (lf 5838675991) (lf 123159664394326) (lf 5838675991) (lf 5838675991)) (lf 8523341855) (lf 139103322218709) (lf 141304358756543)) (node (lf 6375858207) (lf 98531217821735768159698950) (lf 15772475619) (lf 3326271)) (node (lf 56627600613411) (lf 8707854109071898083468) (lf 7315742763) (lf 14362402902)))) (node (node (node (node (lf 1335431) (lf 116558433779736) (lf 1335431) (lf 1335431)) (lf 3959775267) (lf 123709085556881) (lf 8389501029)) (node (node (lf 1695919) (lf 1597519) (lf 1695919) (lf 1695919)) (lf 4161159190) (lf 1008925627771322520) (lf 8389615707)) (node (lf 14563942553) (lf 12953575601) (lf 69825364451415) (lf 3252619)) (node (lf 53328528777241) (lf 8560262142083443769540) (lf 61029808136231) (lf 3342673))) (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 59376849469452) (lf 14698569875) (lf 7449960551)) (node (node (lf 14026940557) (lf 13893173320) (lf 14026940557) (lf 14026940557)) (lf 1126004372998013082) (lf 9224371956933029675162) (lf 2072701)) (node (lf 981886983952621714) (lf 1613893) (lf 53332689952801) (lf 3293455)) (node (lf 123705863938201) (lf 1925325) (lf 7047274597) (lf 3244399))) (node (node (node (lf 40134926016521) (lf 125355600674856) (lf 40134926016521) (lf 40134926016521)) (lf 16040452267) (lf 52232641470535) (lf 7449976913)) (node (node (lf 46731190509587) (lf 15435874383) (lf 46731190509587) (lf 46731190509587)) (lf 69823350956091) (lf 68725718556701) (lf 2089087)) (node (lf 120956816408716) (lf 117111478853765) (lf 9445746396616225063072) (lf 3211559)) (node (lf 15235113123) (lf 7315496973) (lf 7047028777) (lf 12886007872))) (node (node (node (lf 112159850864772) (lf 139650460008506) (lf 112159850864772) (lf 112159850864772)) (lf 35737416572945) (lf 9076798002144061472918) (lf 679987)) (node (node (lf 84023517438318590189256710) (lf 139652339056726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 140200686117051) (lf 139103322218653) (lf 9445881521099197104318)) (node (lf 12819112095) (lf 8486466157489704943750) (lf 59930162520133) (lf 3227973)) (node (lf 6912532515) (lf 778319) (lf 7181459499) (lf 15301927012)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082649251) (lf 1728595) (lf 1024109)) (node (node (lf 2214731789) (lf 14362894422) (lf 2214731789) (lf 2214731789)) (lf 1581209) (lf 6241869851) (lf 8523833403)) (node (lf 32437539397651) (lf 17248559281) (lf 105785658228184424664121374) (lf 3326211)) (node (lf 35736342700049) (lf 8560262142083443753096) (lf 495453140528185382) (lf 3277149))) (node (node (node (lf 581639) (lf 138548935098396) (lf 581639) (lf 581639)) (lf 3288719399) (lf 51132995510293) (lf 7449927727)) (node (node (lf 1543675923) (lf 125357748158536) (lf 1543675923) (lf 1543675923)) (lf 4094124061) (lf 53332555816989) (lf 68727664902204)) (node (lf 51129505521691) (lf 55531042054213) (lf 53332622835744) (lf 3277077)) (node (lf 123708011454609) (lf 1925315) (lf 7047274537) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 105565599039546) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719401) (lf 51682885648406) (lf 7315529777)) (node (node (lf 46731190509573) (lf 17046683727) (lf 46731190509573) (lf 46731190509573)) (lf 69823350956079) (lf 105181121517887267174711324) (lf 69826438225983)) (node (lf 2214846487) (lf 7822338331541218279556) (lf 6778806307) (lf 3195179)) (node (lf 1384581) (lf 15906513101) (lf 128108608430249) (lf 13422362631))) (node (node (node (lf 647185) (lf 12885549120) (lf 647185) (lf 647185)) (lf 105564995961000) (lf 119311441764505) (lf 2023635)) (node (node (lf 963857191877664902) (lf 139653010145376) (lf 963857191877664902) (lf 963857191877664902)) (lf 140200551866527) (lf 139103053652125) (lf 141304359002305)) (node (lf 12819095703) (lf 57729796874311) (lf 59380608049220) (lf 3260743)) (node (lf 783718705347707014) (lf 1827023) (lf 15906726059) (lf 16912539772))))) (node (node (node (node (node (lf 286739) (lf 102264782405656) (lf 286739) (lf 286739)) (lf 468400752277372936) (lf 6510223437) (lf 9224444023324234498218)) (node (node (lf 1187975) (lf 125357211287616) (lf 1187975) (lf 1187975)) (lf 417811) (lf 123709622493337) (lf 17114783975)) (node (node (lf 18143619768329) (lf 139653412798566) (lf 18143619768329) (lf 18143619768329)) (lf 35738356260897) (lf 1826911) (lf 141304291655872)) (node (lf 35736342749213) (lf 468418346611163144) (lf 1062977070778040516) (lf 3244363))) (node (node (node (lf 1409392645) (lf 105563585773596) (lf 1409392645) (lf 1409392645)) (lf 128655344099490) (lf 5839151123) (lf 8389501005)) (node (node (lf 3288604689) (lf 15435874371) (lf 3288604689) (lf 3288604689)) (lf 4501284810151336230938) (lf 14832853203) (lf 16980599003)) (node (lf 102815008792731) (lf 581699) (lf 140202699612375) (lf 3326217)) (node (lf 87046200935750735069642768) (lf 745551) (lf 9076870068535266394278) (lf 3318163))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 50583239688212) (lf 69826438291503)) (node (node (lf 3025491222364862709779) (lf 14228774996) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 68723839311901) (lf 68725987057749) (lf 139105067180253)) (node (lf 51131384569877) (lf 55531042021381) (lf 141302345474209) (lf 3244315)) (node (lf 2886000675) (lf 6241787981) (lf 7047258185) (lf 10469212167))) (node (node (node (lf 1946296333) (lf 13893058618) (lf 1946296333) (lf 1946296333)) (lf 4362477615) (lf 122610110881991) (lf 60480119504944)) (node (node (lf 1677910035) (lf 126458065109076) (lf 1677910035) (lf 1677910035)) (lf 69823216705583) (lf 121510733455517) (lf 141304358953151)) (node (lf 6375596059) (lf 56630687899719) (lf 15504023779) (lf 3326269)) (node (lf 1368103) (lf 15906611405) (lf 7449976939) (lf 14227767303)))) (node (node (node (node (lf 1335429) (lf 109961363914776) (lf 1335429) (lf 1335429)) (lf 15637749897) (lf 6510223377) (lf 893035)) (node (node (lf 1433735) (lf 13422362691) (lf 1433735) (lf 1433735)) (lf 4228276247) (lf 1008925627905638552) (lf 2056315)) (node (lf 17593863946248) (lf 35738289143840) (lf 69825498701911) (lf 3195139)) (node (lf 53330676293663) (lf 128106595147913) (lf 61029808365639) (lf 3178833))) (node (node (node (lf 1155205) (lf 10469629980) (lf 1155205) (lf 1155205)) (lf 7315365937) (lf 14295916691) (lf 130307833233612)) (node (node (lf 9731940489) (lf 17046683715) (lf 9731940489) (lf 9731940489)) (lf 137451705688234) (lf 14967070875) (lf 17114816699)) (node (lf 102815008776339) (lf 1630403) (lf 1843297) (lf 3211535)) (node (lf 123705863954589) (lf 1695949) (lf 9076870067985174806694) (lf 3342691))) (node (node (node (lf 40134925950981) (lf 116559507521576) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 120960574963908) (lf 1076488969238724782)) (node (node (lf 115459056910483) (lf 15034081376) (lf 115459056910483) (lf 115459056910483)) (lf 4362592315) (lf 68725987057693) (lf 140754468946140)) (node (lf 121506572230797) (lf 117111747322053) (lf 9445746397716005191840) (lf 3211553)) (node (lf 1400995) (lf 7315497029) (lf 57731139051561) (lf 12482723847))) (node (node (node (lf 86321394720901) (lf 125356808634426) (lf 86321394720901) (lf 86321394720901)) (lf 4362477585) (lf 8191327264458147414166) (lf 1007667)) (node (node (lf 2080563219) (lf 125358687682646) (lf 2080563219) (lf 2080563219)) (lf 96114251527134608856825886) (lf 123709890928797) (lf 9445881521099734106334)) (node (lf 3468267126628559306774) (lf 127008023060679) (lf 15504007331) (lf 3350935)) (node (lf 3154452519) (lf 1695823) (lf 7449960547) (lf 15033171975)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 7181131819) (lf 123709085524113) (lf 7315693645)) (node (node (lf 927837191354318982) (lf 14227767363) (lf 927837191354318982) (lf 927837191354318982)) (lf 3355754518) (lf 1794139) (lf 8389615675)) (node (lf 972865490711134344) (lf 12953575585) (lf 69825364451359) (lf 3260675)) (node (lf 35736342732817) (lf 7969930299079227113608) (lf 495453140528414790) (lf 3227987))) (node (node (node (lf 73735) (lf 123155772080156) (lf 73735) (lf 73735)) (lf 486421748326416396) (lf 8043744303020015894674) (lf 8523735147)) (node (node (lf 14027071633) (lf 116561655005256) (lf 14027071633) (lf 14027071633)) (lf 4362575931) (lf 1810525) (lf 68727732019261)) (node (lf 1286173) (lf 46734412161093) (lf 53332555735073) (lf 3326223)) (node (lf 106113677893777) (lf 1794255) (lf 57731273498665) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 126455112319016) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 47834326425623) (lf 7449976881)) (node (node (lf 15944596496389) (lf 15436734566) (lf 15944596496389) (lf 15944596496389)) (lf 4362592303) (lf 68725718491165) (lf 69827243663455)) (node (lf 120957017759884) (lf 125907571875973) (lf 1859683) (lf 3227943)) (node (lf 1384611) (lf 3984911095072614285324) (lf 7047028777) (lf 1597447))) (node (node (node (lf 112160656171140) (lf 12885450816) (lf 112160656171140) (lf 112160656171140)) (lf 4362477609) (lf 9076798001593970114710) (lf 67076786634802)) (node (node (lf 87421443301523) (lf 125359358771296) (lf 87421443301523) (lf 87421443301523)) (lf 140200686117039) (lf 139103053717709) (lf 9445881518900173848766)) (node (lf 10671579287) (lf 1646665) (lf 486445941139456068) (lf 3293509)) (node (lf 6912598055) (lf 909391) (lf 4501501009324950700074) (lf 15435874311)))) (node (node (node (node (lf 1089541) (lf 138548666662936) (lf 1089541) (lf 1089541)) (lf 129205167055019) (lf 5839167571) (lf 893005)) (node (node (lf 5435957261) (lf 15033172035) (lf 5435957261) (lf 5435957261)) (lf 1384601) (lf 8255168603) (lf 8255266875)) (node (lf 50031738724379) (lf 17248559265) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 53328528744465) (lf 647245) (lf 128108608643271) (lf 3162463))) (node (node (node (lf 1122439) (lf 139648446742556) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 50583239802948) (lf 8523735087)) (node (node (lf 1812111379) (lf 126457259802696) (lf 1812111379) (lf 1812111379)) (lf 8389107771) (lf 68725718605909) (lf 68727664771132)) (node (lf 18143888187405) (lf 46734143692805) (lf 53332488618016) (lf 3211543)) (node (lf 7084274890716363292816) (lf 1925339) (lf 7047274569) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 12482797626) (lf 110510650499205) (lf 110510650499205)) (lf 4362477615) (lf 47834259308566) (lf 60480388137040)) (node (node (lf 10182728842672787832836) (lf 17047347326) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 69823350956063) (lf 123709890978005) (lf 69827176546398)) (node (lf 4228128799) (lf 8412634141899923931268) (lf 7181492323) (lf 3244331)) (node (lf 1876137) (lf 14027432077) (lf 128108474212521) (lf 13422878792))) (node (node (node (lf 385055) (lf 13893107776) (lf 385055) (lf 385055)) (lf 97318457376912) (lf 123709622509769) (lf 2056419)) (node (node (lf 963857191810515078) (lf 126459138850916) (lf 963857191810515078) (lf 963857191810515078)) (lf 864796144299262110) (lf 9298167940976811344076) (lf 141304358772929)) (node (lf 14966579351) (lf 44535120453641) (lf 130307766132933) (lf 3293511)) (node (lf 1384489) (lf 1958095) (lf 16040943843) (lf 17046683655))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105563317338136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57177826205704) (lf 6510223433) (lf 1941613)) (node (node (lf 1302673) (lf 126456722931776) (lf 1302673) (lf 1302673)) (lf 3959840803) (lf 119311307448473) (lf 17114783959)) (node (node (lf 18143619751945) (lf 139654889193596) (lf 18143619751945) (lf 18143619751945)) (lf 35738356162593) (lf 53332690034775) (lf 141304157438144)) (node (lf 53328528793629) (lf 468418346611146760) (lf 1892455) (lf 3260747))) (node (node (node (lf 4630683653) (lf 10469531676) (lf 4630683653) (lf 4630683653)) (lf 4094042155) (lf 102157552558725185994768402) (lf 139104127639781)) (node (node (lf 5436088337) (lf 15436636262) (lf 5436088337) (lf 5436088337)) (lf 4501284809600976371738) (lf 16846135515) (lf 16980598971)) (node (lf 102814874558611) (lf 680003) (lf 8265145767599913156766) (lf 3178765)) (node (lf 87046201075363972919820304) (lf 876623) (lf 8781695141208057757862) (lf 3342687))) (node (node (node (lf 22541129293829) (lf 109962437656616) (lf 22541129293829) (lf 22541129293829)) (lf 7449468967) (lf 990910679573217476) (lf 110621361574202983892762670)) (node (node (lf 10403111059) (lf 14362001487) (lf 10403111059) (lf 10403111059)) (lf 8389107741) (lf 53332555767837) (lf 141304224653533)) (node (lf 3394345040695296950284) (lf 97926090784102505085681668) (lf 141302345441441) (lf 3277083)) (node (lf 6644097059) (lf 7315529805) (lf 7047258153) (lf 10470088732))) (node (node (node (lf 1946263557) (lf 116560715481146) (lf 1946263557) (lf 1946263557)) (lf 4362477609) (lf 122609976631495) (lf 59380607877168)) (node (node (lf 47830433718291) (lf 138552693194836) (lf 47830433718291) (lf 47830433718291)) (lf 69823216705567) (lf 139103053766813) (lf 141304358887647)) (node (lf 4228112407) (lf 98530627489893313900199942) (lf 15772459235) (lf 3244351)) (node (lf 25841275035683) (lf 14832738445) (lf 7315742819) (lf 14228185172)))) (node (node (node (node (lf 1597573) (lf 10201194520) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 101553310987325458780586000) (lf 7315742821)) (node (node (lf 1433759) (lf 13423370312) (lf 1433759) (lf 1433759)) (lf 4228177943) (lf 977398781112287384) (lf 8523849851)) (node (lf 17593863929864) (lf 35738289045536) (lf 53332690001951) (lf 3219847)) (node (lf 18143888220177) (lf 128107668906181) (lf 61029808365607) (lf 3211601))) (node (node (node (lf 13221601413) (lf 13892812828) (lf 13221601413) (lf 13221601413)) (lf 32988570402828) (lf 14698602707) (lf 138554371768524)) (node (node (lf 10805715085) (lf 17047249022) (lf 10805715085) (lf 10805715085)) (lf 137451705688218) (lf 14698569883) (lf 16846250171)) (node (lf 120409073868947) (lf 1728707) (lf 53332690051153) (lf 3244303)) (node (lf 123708011454623) (lf 1679555) (lf 1908841) (lf 3162479))) (node (node (node (lf 22541666230281) (lf 117659019165736) (lf 22541666230281) (lf 22541666230281)) (lf 11745452199) (lf 120960776315076) (lf 1144045712696787118)) (node (node (lf 15944596496403) (lf 15301640271) (lf 15944596496403) (lf 15944596496403)) (lf 35738356244527) (lf 68725718556749) (lf 139105000063196)) (node (lf 87971467575436) (lf 125907840344261) (lf 9445746397716005126304) (lf 3277089)) (node (lf 1859747) (lf 7315628109) (lf 860233) (lf 12483354682))) (node (node (node (lf 112710479126669) (lf 126456320278586) (lf 112710479126669) (lf 112710479126669)) (lf 532529) (lf 9076798002144061571222) (lf 811091)) (node (node (lf 5838659603) (lf 126458199326806) (lf 5838659603) (lf 5838659603)) (lf 106115691405487) (lf 139103322218701) (lf 9445881521099734106302)) (node (lf 10805829787) (lf 7896134315035445444742) (lf 15772442787) (lf 3178821)) (node (lf 56628003282983) (lf 663631) (lf 8255299691) (lf 15033491552)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 58827831861283) (lf 941365585509941392) (lf 893029)) (node (node (lf 1187857) (lf 14228676692) (lf 1187857) (lf 1187857)) (lf 4161060886) (lf 6376104027) (lf 8523833451)) (node (lf 1269787) (lf 17248559295) (lf 69825364418591) (lf 3285391)) (node (lf 53328528777233) (lf 8560226109437932765320) (lf 495453140528414758) (lf 3277139))) (node (node (node (lf 188423) (lf 125354795368476) (lf 188423) (lf 188423)) (lf 59377654775820) (lf 1744981) (lf 7449960495)) (node (node (lf 7674638256168252833928) (lf 117661166649416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738222026781) (lf 53332555817045) (lf 68727731888189)) (node (lf 18143888236565) (lf 55530505183301) (lf 53332622934096) (lf 3195157)) (node (lf 123705863938193) (lf 1925327) (lf 860263) (lf 3309935))) (node (node (node (lf 79790579942186610048679940) (lf 138549740404776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040583343) (lf 52232641372183) (lf 7449944113)) (node (node (lf 46731190542357) (lf 16912449615) (lf 46731190542357) (lf 46731190542357)) (lf 4362592287) (lf 105180088500219139439820828) (lf 69827243663423)) (node (lf 1302559) (lf 125908377247941) (lf 6913040483) (lf 3309863)) (node (lf 15369314467) (lf 14027432133) (lf 128108608659657) (lf 1105987))) (node (node (node (lf 253969) (lf 13087801408) (lf 253969) (lf 253969)) (lf 3288670225) (lf 123709622509781) (lf 2056439)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 140200686117023) (lf 121510330736797) (lf 9408965512754617893054)) (node (lf 12819095707) (lf 44535120453701) (lf 59380608049250) (lf 3211591)) (node (lf 88859811084653856798556166) (lf 1712335) (lf 16040960235) (lf 15436144742)))) (node (node (node (node (lf 872488965) (lf 139648178307096) (lf 872488965) (lf 872488965)) (lf 129205167022243) (lf 6107603027) (lf 68726792429645)) (node (node (lf 2214731785) (lf 15033983072) (lf 2214731785) (lf 2214731785)) (lf 12886278296) (lf 6376087579) (lf 8255135803)) (node (lf 50031738707987) (lf 1153027620231053472) (lf 140202833862875) (lf 3178761)) (node (lf 53330676293657) (lf 630851) (lf 128108608413863) (lf 3211615))) (node (node (node (lf 1237127) (lf 102265856147496) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 50583239802900) (lf 69826438324327)) (node (node (lf 3422724115) (lf 138551887888456) (lf 3422724115) (lf 3422724115)) (lf 68723570860061) (lf 51133398294557) (lf 563017030879117372)) (node (lf 33537319477269) (lf 55530236715013) (lf 123709890961617) (lf 3227927)) (node (lf 8265006124671624773776) (lf 1053962173398220994) (lf 7047274537) (lf 3219847))) (node (node (node (lf 110512261111941) (lf 13087752250) (lf 110512261111941) (lf 110512261111941)) (lf 401455) (lf 51682885550102) (lf 60480388137008)) (node (node (lf 10182981046450943836164) (lf 117661971955796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4228341807) (lf 139103322218715) (lf 69827176546366)) (node (lf 6375612447) (lf 8412670170696942895236) (lf 6913024035) (lf 3309867)) (node (lf 15369314437) (lf 14832738501) (lf 128108541542568) (lf 1695751))) (node (node (node (lf 647199) (lf 116561118134336) (lf 647199) (lf 647199)) (lf 105564995911824) (lf 123709622509721) (lf 2056403)) (node (node (lf 1253401) (lf 138553766936676) (lf 1253401) (lf 1253401)) (lf 1144019871287591070) (lf 8265136760400524181660) (lf 141304224555201)) (node (lf 14966841503) (lf 44535120437257) (lf 15906709733) (lf 3342663)) (node (lf 26940786663433) (lf 1712209) (lf 16040943787) (lf 17046757502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23f2484c26f0615 0x111a485c5c30b6e 0x141c29c490d86a2 0x132c29e490f8976) (w 0x19cc1494911880a 0x143c16b891388b6 0x18ec2cb491581e2 0x3ac22e491783ea)) (q (w 0x246e33882909233 0x247e0f8891d8b2e 0x88c1ddc3bb0035 0x6b404a4921839a) (w 0x1a5435d41ad836e 0x1c443dd87849247 0xbf2492c0070756 0xefa493c0870112))) (q (q (w 0x11d2494c4e309ea 0x1c4c388492b885e 0x1cb2389c0070e23 0x1c041870d0f7e) (w 0x2c00a81e2925b 0x10ce2198682925f 0x2da498c19f0619 0x8a41854933808a)) (q (w 0x14e249ac2a30d76 0x1c7439a4937899a 0x1cd63bf871d8106 0x24e62cb86710529) (w 0x1c7a49dc125055d 0x20c02d872b0f7a 0x24fe26986bc927b 0x11aa4a0c42d0891)))) (q (q (q (w 0x7c42cb49438852 0x251e27c86ce928b 0x1b724a4c42908dd 0x143429c494b8a0a) (w 0x253e31c865e929b 0x25460ba80c701f1 0x254e2b285d90b49 0x14e24aac6a70d05)) (q (w 0x11c24abc4c70332 0x1a8436549598852 0x257627c86cc92b7 0x14024afc4ed0891) (w 0x1efc3c14501877a 0x20c1d5872d12c3 0x259631d863312c7 0x4c24b3c2e30dc1))) (q (q (w 0x15bc341496982f2 0x25ae14e88408adf 0x1be4441496d8536 0x217c3e7801a92df) (w 0x25c621680cc90bf 0x25ce3f388c50129 0x1d6a44bc8970035 0x170c2bd475b8f7e)) (q (w 0x1d0e3df874292eb 0x131c22249778e7a 0x25ee343846e92f3 0x11024bec1cd03c5) (w 0x1a8c494497f883a 0x11224c0c6cb0da2 0xbcc37849838856 0x261e17982ae930b))))) (q (q (q (q (w 0x2524c4c61b0ccd 0xcb41cc42f185e2 0x15e24c5c01b0656 0x15ea4c6c5570b66) (w 0x19dc157498f8c2e 0x264e216844a9323 0x1a3c4cac6210d75 0xdb43448470932f)) (q (w 0x1dee3da877a9333 0x266e30384b50d91 0x16124cec2c10621 0x94404a499f8aca) (w 0x268e262853c9343 0x269617a82f70129 0x269e35186a5077d 0x8624d4c6810891))) (q (q (w 0x26ae11782390bd6 0x1b024d6c4870229 0x5cc4d049af8c42 0x1b824d0c2af0562) (w 0xbbc17849b18a1a 0x1a9c356890685e3 0x26d60d981149367 0x26de27c84290891)) (q (w 0xb2c16c89b3055d 0x26e633f846e9367 0x26ee29086870de1 0xbec04a49bd8df2) (w 0x17cc15349bf85f2 0x270616188f88be7 0x11d24e1c7830755 0x1bec4ad49c586da)))) (q (q (q (w 0x271e31c865c92b7 0x1af24e4c3510b09 0x106c23749cb8cda 0x26d624489b4939b) (w 0x1b824e7c2e30525 0x1a6c15149d18cda 0xe0c051838093a7 0x275e20e845a93ab)) (q (w 0x27660bc84ad0a51 0x276e2f285ed0ae9 0x2776050809f061d 0xb6431c85bb123d) (w 0x278612982ac93bf 0x278e2fb864f04ae 0x1bda4f2c68f0d75 0x199a4f3c2af095a))) (q (q (w 0x27ae13c89e9881a 0x1b8a4f6c5570aed 0xeaa4f7c6390a1a 0x1b32385c70b0f02) (w 0x159c2c2478189d6 0x27ce16c830a93e3 0x11324fac2c30d75 0x1ed43b449f78856)) (q (w 0x12a409847698e62 0xf942fd83be93f3 0x27de27189f693f7 0x27f60f885c10405) (w 0x16d44ffc1f10401 0x15dc33486ba9403 0xdc01c82949407 0x248e30d8922940b)))))) (q (q (q (q (q (w 0x16a2503c1f10521 0x1594344836d0bae 0x174c20383849413 0x2836166830a9417) (w 0x1afc507c6690aed 0x284602a810a8d7f 0x4ca509c6170465 0xb7c1484a1582ea)) (q (w 0x1cb40418a1783da 0x3a4003870d0e1e 0x1e1a50cc28101ca 0x1e6c38bc3ab0e2e) (w 0x286e15a830a8f0f 0xfa40aa4a1d84de 0x288602a810e943f 0x1112511c26f0621))) (q (q (w 0x19bc2204a258676 0x185c2bb4a278af2 0x2892515c5571453 0x31c50a4a2d898e) (w 0x28be0cf8108942b 0x802518c045040d 0x17142bd4a3383ca 0x42251bc33b146b)) (q (w 0x6441864a398a62 0x1e163c283aa9477 0x263a51dc2b71475 0x101c29e4a3d8676) (w 0x29062e48a3c947f 0x81a521c2670621 0x286a522c0550baa 0x29261338a47859a)))) (q (q (q (w 0x292e35086a710e6 0x2162526c2cd1439 0x29044808a4b03ba 0xa6c40f4a4b8d42) (w 0x2164135820700aa 0x292c44585cf03ba 0x292e3508a411202 0x2414527c26b13fd)) (q (w 0xd3c2c285af0bae 0x23744d3867d0c52 0x1a8452588c1115e 0x294620e843e9497) (w 0xf6e1ed83d90da1 0x47c33a85590755 0x1c0688421018a 0x1cb4387870d0f06))) (q (q (w 0x286414982e10106 0x7b40f4804f0092 0x236c14d881f0502 0x81c10088ad0ffa) (w 0xf0435388730d1a 0x240445788dd134e 0x172c13586a11496 0x1c3e3508a4b1202)) (q (w 0x28aa3c1c04f1431 0xa6442c4a2b8b66 0x21ca387c6a10e1e 0x1c3c44586a7149a) (w 0x664188470f8d42 0x294e0f282909497 0x295614082cd0521 0x20c3c687bd0e55))))) (q (q (q (q (w 0x29661338a4a94af 0x260452dc3e10899 0x23a449489a70cfe 0x237435188af0e1e) (w 0x19fc22649818d42 0x297e2ab859494bb 0x20a530c26f1495 0xd5c226472d8e5a)) (q (w 0x23a449489a70cfe 0x237435188af0e1e 0x3ac08449298d42 0xb3451d49a78326) (w 0x29960c9853c94c7 0x11d2533c0eb0525 0x101c1c34a698a0a 0x24b2536c05514d7))) (q (q (w 0x10fa537c0e901ca 0x131421f4a718cd6 0x15742af892494e7 0x29de030839894eb) (w 0x1af253cc6810b59 0xe1253dc6950572 0x11e42244a7d8812 0x13e42244a7f8852)) (q (w 0x2a0e23c89b69503 0xaca542c6070d9d 0x1e2c1d542b38446 0x2a1e160883c8f17) (w 0x1a54544c4cd0d79 0x113c21484909517 0x10bc2944a8d889a 0x27ea547c47108e6)))) (q (q (q (w 0xcbc36686cb094a 0x15b434149fb8cfe 0x1eec3914a918d0a 0x2a4e072810a8e47) (w 0x1dca54ac0eb0215 0x1c2400347738f76 0x1a3c37047098f7a 0x108c2838458952f)) (q (w 0x2a6e09381509533 0x25254ec5ff0445 0x1a3c35e47cf8f9e 0x2a862038666953f) (w 0x1172551c3bd09f9 0x19ac21e4aa5883a 0x1bca554c6bd154f 0x1f72379c6f50cee))) (q (q (w 0x22f237ac7cb0baa 0x2152555c8470b7e 0x2aae55585d50b7a 0x1bcc556c2cb140d) (w 0xff41fd884b11aa 0x252e318894a955f 0x10e633784390af1 0x10f2558c2cb0559)) (q (w 0x26e43784ab3883a 0x26e6343852108fa 0xd8255ac2cb063d 0xbc443943618656) (w 0x2ade1658a970ffe 0x21ac439850d10d1 0x129c25482ae9573 0x103413b86649577))))))) (q (q (q (q (q (q (w 0x10661ec8418957b 0x1cc222bc4570b31 0x1da404147318f6a 0x98c13b876985da) (w 0x2b060228114957f 0x2b0e344836d08e5 0x11b6236867b08e5 0x11ce1ff86310cc9)) (q (w 0xe52562c6490ddd 0x1ef43a5420d841a 0x20c0d18ac78e56 0x2b2e2e488469593) (w 0x1a24566c6310b59 0x1a242d64acf8aca 0xddc22c4ad18aca 0x2b1c0414ad38a6e))) (q (q (w 0x2b5621c843c958f 0x2b5e28b851312c5 0xaba56cc2f30de5 0x17ec1564adb8262) (w 0x1a3c35c4add8d5e 0x1f3e43287ce95bf 0x1bc2570c5cb1109 0x88a253c4a70946)) (q (w 0x10542a54ae38766 0x1c388874495cb 0xccc21e47118246 0x1c6c3b687ac8e8b) (w 0x1ae23d6c0070ac6 0x141437b4ae7898a 0x18d413b896295d3 0x80a575c65d0cce)))) (q (q (q (w 0xcec1c14aed83e2 0x1c36386800695df 0x14641d589610f3d 0x2bc6075829492c3) (w 0x20a579c6310ded 0x179436e47318e62 0x29de1b68a7695eb 0x107457bc0eb08b5)) (q (w 0x1a241b685a295f3 0x2bf6290854c95f7 0x165a57fca710d79 0x11cc2a74b018aae) (w 0x269437e85230de6 0x254601f895088e7 0x2a724ecc3fb13b1 0xcb41b84a9d84a6))) (q (q (w 0xdbe196836e86e3 0x149a1b9c32d06e5 0xfec295452787f6 0x193e1fe864e8a57) (w 0xd721afc32b06bd 0xcbc21a435d8656 0x14a61fd8528886b 0x19320fdc04103f5)) (q (w 0xfc07d464d87fa 0x3e601f80f881f7 0x105a07ec03f01f9 0xcac1ad441787ee) (w 0x10661fb841886b7 0x103a079c03701e5 0xec1b3440f87de 0xda601d836886cf))))) (q (q (q (q (w 0x15a1b5c03b06d5 0xd402c4057806a 0x16e01a805a80b3 0xd2a1a3c323068d) (w 0xfcc28d434b8646 0x14661f985188a37 0x191a28ec3f30a39 0xc8c1a4464787ea)) (q (w 0x158e19485628693 0x7da213c327084d 0xa044e741f78072 0x27b62d989ec939f) (w 0x248a49ec0351279 0x1ac44f349238586 0x278e1fe89e293cf 0x29d2530c2c114c1))) (q (q (w 0xdc5374a758652 0x2afe13a8abe94df 0x1a38dc71b000d 0x1c6400347158e2a) (w 0x1c663978082800f 0x20a395c72b0105 0x1e241d540838e66 0x1cbe3cb84268757)) (q (w 0x158a213c795084d 0x1eac2b147338f52 0x1e263de879c8ac7 0x1caa3cac7bd0f5d) (w 0x1efc39b472b8f7a 0x1d863df87608e6f 0x1c323b8c7bf0ee1 0x1efc4e1470d8f7e)))) (q (q (q (w 0x1cce3df87328f2f 0x1ce23bcc7bb0ef1 0x1eec39f47398f76 0x1d563dd87548e7f) (w 0x158a213c7bb084d 0x1ed438a45638f76 0x1df63d2877c8e2b 0x1a3bac7a50ee9)) (q (w 0x1e9404140078f4a 0xeae3d283aa8107 0x1d22392c76d0e49 0x1db43a847498eda) (w 0x1d663b687588ea3 0x1daa3b2c76d0ec9 0x1db438d476b8eda 0xcc6198801a8e37))) (q (q (w 0x6a195c32b0035 0xcbc00d43af875e 0xc86190801a865f 0x6a196c32d0035) (w 0x1f5400d43b98772 0x1e76449801a8edb 0x6a3d2c88f0035 0x22bc00d47a9908a)) (q (w 0x1ebe451801a8f57 0x6a3dac8290035 0x226c00d47bb914e 0x1efe43b801a8f7b) (w 0x6a3eac80b0035 0x227c00d480b9156 0x5e00b83be8037 0xefa007c00f077d)))))) (q (q (q (q (q (w 0x1f641df40198032 0xd9e1928366877f 0xdaa1b4c32506d1 0xfc41b3436b864a) (w 0xda61f8836886cf 0xdc21b5c3f106d5 0xfe41b7437187f2 0xdce1fc837286df)) (q (w 0xcb2190c7d70641 0xcc3b6432d8086 0x1e763f0879c8edb 0x1e921dfc7e3077d) (w 0x1f2c3d447a58fba 0x1eae3ff87aa8f53 0x1ed23d7c7f30f5d 0x1fdc3dd47b58f8e))) (q (q (w 0x1ef63f587bc8f77 0x1efa3e3c7e7112d 0x1f0c3ea47bf8fa6 0x1f663fd880a8fab) (w 0x286200dc7ef0035 0xcac22647e3806e 0x202e00b87c68fcf 0x16aa414c12f0771)) (q (w 0x112a2d3c5a70cf2 0x1a443c246798cfe 0x1b0435d84c109aa 0x3d409680cc908b) (w 0x156c33a40f5885a 0x21de2ac8674825b 0xab2447c6ad130d 0x20a415748938d5a)))) (q (q (q (w 0xf9452d48298d62 0x226e1f1844c912f 0xdc244fc5670d05 0x228e236846f0d12) (w 0x152a259c6b10965 0x24b2453c5530dd6 0x1812455c3210f3a 0x1e9a457c6490ad6)) (q (w 0x182c4b149c38e3a 0x1fb44964a1984ca 0x112252dc89d1196 0x31c07e4b038cfe) (w 0x210c49640c782ea 0x172c42841759092 0x19242d14b0591ea 0x21c13e4b078d0a))) (q (q (w 0x2c2e30b86669613 0x2c3616082b51045 0xdaa587c26f0ccd 0x80a588c3f10e6a) (w 0x96c1024b1383d2 0x2c5e5378b1583da 0x111258cc26b0ccd 0x7a45374b1b867a)) (q (w 0x2c7e108892c963b 0x1b84109849f0e21 0xa0434d89d3054a 0x2c863d18518893f) (w 0x2c72591c5050a71 0x1340144b1d83da 0xa606d8067067a 0x282a405c0191015))))) (q (q (q (q (w 0x5c3da4b2580aa 0x5c42f4b278032 0x5c3ea4b298032 0x2c741484b2b8032) (w 0xb8c14089cf165b 0x2cc61338a1a965f 0x28841c3843b0a79 0x2cce02a85d3080e)) (q (w 0x3ca59ac68108d5 0x25de061812312ee 0x168a59bc40512c5 0x4a400b4b398d02) (w 0x11c43738b389677 0x2be443446e788da 0x2cfe0f68290967b 0x6400b800f0f7d))) (q (q (w 0x2d0e210843e9683 0x81a5a2c26b040d 0x19411c4b4784ee 0x3940624b4984d2) (w 0x13c5374b4b8842 0x11d25a6c10f0212 0x6740874b4f94f2 0x14444b14b51809e)) (q (w 0x3c5944b538a12 0x2d560e786829653 0x1c645abc77906d1 0x2d6e31c86de96b3) (w 0x168c19983630701 0x199430386310b0a 0x1e5a5aec5650cce 0x18c432f4b5f8c6a)))) (q (q (q (w 0x12dc261878a96c3 0x2d9619d857896c7 0x9545b3c1cb03f5 0x15945048b698b46) (w 0x9543274b6b86da 0x2d6a5b6c5a30b52 0x1a6c4d84b6f8d36 0x35c263843e96e3)) (q (w 0x67c0c8883496e7 0x1a6c16989b096eb 0xb6c16e871896ef 0x2dee1ff839696f3) (w 0x2df601b80350215 0x2dca593c00f164d 0x16b446a4b7f883a 0x2d0643e8b409703))) (q (q (w 0x1b34303894f1301 0x12fc21f494f8da2 0x2e161698a3a9707 0x1b3a405c00f1015) (w 0x16925c3c6a30c4e 0x15dc100855503ca 0x2e2e2aa85769713 0x2e361a785d70b09)) (q (w 0x197a5c7c2e70dc1 0x1b8a5c8c6350c12 0x10fa5c9c6650a66 0x15da5cac41f096e) (w 0x2e663048b978ab2 0x1ea25cdc6390db9 0x2e760078019002e 0x2b325cfc6150f09)))))))) (q (q (q (q (q (q (q (w 0x18c42d24acd83ca 0x2e764258b9c9743 0x15ec5d1c3410f2d 0x2e8c5134ba59732) (w 0xd143864ba39732 0x18f436f4ba78882 0x2eae34d82e51753 0x199c32f840516bd)) (q (w 0x183430e879696bf 0x19d25d6c26b16be 0x2e3a5d7c55b0872 0x2eba5d8c69b0a22) (w 0x10340554baf850e 0x19d2055c04f04ee 0x1b725d9c3270652 0x1e5a5dac3f507e6))) (q (q (w 0x2b1c0d34bb78aba 0x5740af86e0834f 0x11041e583489773 0x1dbc3868421087e) (w 0x2e3a5ddc72b0e5a 0x12825c7c69b02d2 0x2ef620f84b70a12 0x2e8a055c19d0155)) (q (w 0x2ebc3864ba3972a 0x2ebe5d180d101b2 0x2efe20f8497087d 0x1a6c5dc8b8f0211) (w 0xdac5db86749783 0xe1421080e7066a 0x1545088407070e 0x1c645dd870d0ef2)))) (q (q (q (w 0x2e545d98b7d0e5a 0xb3c1854bb78ba2 0x2bd43cb4bc384c2 0x14d4298832315d6) (w 0x2ed421f84410986 0x175c5b54af5972a 0xc9c5d64bc58d12 0x2eac39685d115ea)) (q (w 0x2df45e0869b176a 0x1245974af5972a 0xc8c2204bc7821e 0x2bd45e34bc9864e) (w 0x2f2434d8bb515eb 0x2f2e5df8518978f 0x1a6c1718a670dc2 0x2d160248b44979b))) (q (q (w 0x2efc2504bcf8e1a 0x2f4620f811d097e 0x2f325e9c143087d 0x1cc43d182811782) (w 0x1a6c5da8b7d1756 0x1b725e3cbc71782 0x130c29887970bda 0x2f245da843f0cea)) (q (w 0x17441034bcd972a 0x13c08780a517ab 0x13625e3cbc717af 0x10744bf843f0796) (w 0x1cc43cc87a30a32 0x13624bfcbbf0e56 0x11025ecc7170f36 0x2eda5edc43f0796))))) (q (q (q (q (w 0x1600280010512 0x179c5dbc26b0cbd 0x19d45ed87970bda 0x14da5eecb951792) (w 0x7225efc4050986 0x2f24386821703d2 0x9ac102421796fa 0x48c10a82a7051e)) (q (w 0x124085810f0326 0x14745ef8797042e 0x2e545ee866f083a 0x85e5e485d10e86) (w 0x1410b8287179d 0x1cb42e88bc91746 0x165be87310f46 0x1a7410bcbdb0f2d))) (q (q (w 0x2f2439680050cd6 0x21ea002cb7d172a 0x8025d1c8db0df6 0x2f761318bcf848e) (w 0x197c20385730691 0x1c2c3b78bdd0cca 0x179c32f457384c6 0x19d42b9c5730bda)) (q (w 0x179e13180010512 0x81a5f0c1e70401 0x98c2b94be38092 0x101c30483488ae7) (w 0x1dbc31b86650cbe 0xa1c38987090f0a 0x179c5f185730cea 0x2e545e4844117b6)))) (q (q (q (w 0x1c6a2b9c26316fa 0x8122f3cbc917c2 0x179c3c54be183da 0x197a2f3cb951792) (w 0x179a5f2c6370c1a 0x14745f08bdf0092 0x2e542b9841d0842 0x1e7c13185d116fa)) (q (w 0x179e2e88bdc8ae7 0x179c5f0c6170cbd 0x98c2208be30692 0x2f6c385876f0ba2) (w 0x19922f3cb951792 0x1542038205048e 0x19ac2f34be784c6 0x15ce2e88be70ae6))) (q (q (w 0x130c33383cd0889 0x15cc3cb85e7880a 0x1744002826317ca 0x2f9e5ca8bc91746) (w 0x67c13a82cd061d 0x19cc1668b2c97d3 0xfbc1f9853a965b 0x2fb6167830e97d7)) (q (w 0xd225f3cbe917cd 0x1dbc5f7c287025a 0x2fc63c5870b0e36 0xd222f9c5f30ce9) (w 0xa1c384876f1732 0x2f242208bf10be6 0x2fc6109871a8be7 0xa9c5f882150f15)))))) (q (q (q (q (q (w 0x17ce5e485f30ce6 0x1c2c3b78a290691 0x19a4335869d0882 0x17ce5e485d10be6) (w 0x17ca5f9c275061d 0x58402485390986 0x43c0b3816901c6 0x1fc0c58a210212)) (q (w 0x17ce5ca8b7d17ce 0x1a0a5f3c2450401 0x2faa5fac32f0662 0x2e8e5d18bf7833e) (w 0x1e34303840f0ccd 0x2fcc167872b0d9e 0x17445be82751442 0x1cc431b871697f3))) (q (q (w 0x191a26cc4d90f36 0x2a1432f4bfb8f6e 0x2c2a26cc27509b2 0x1e343b78349081e) (w 0xb3c3958a4517fb 0x1104598827517c6 0x2ff45968a1097ff 0x17445f18b7d0e56)) (q (w 0x1d240914b2d84ea 0x18dc121878b054e 0xb3c36786070cbe 0x108426c8445165a) (w 0x2ffc339866b083e 0x2f243878bf90322 0x13662e88b7d04ea 0x2cb61e283c30889)))) (q (q (q (w 0x1b3c3038bf98cce 0x174413a870f09b2 0xb440c48bf289b3 0xfbc1fa866497fb) (w 0x9d45fe84d917ff 0x25bc44544d98ba2 0x1bec37f88fa92df 0x300426c896e9803)) (q (w 0x66c08744d98be6 0x2d44600896f0be7 0x13665e384d9009e 0x1c645e3c50b0a71) (w 0x7143c58713096e 0x91c11985f117e2 0x21d40aa80630402 0x300e30387d1104a))) (q (q (w 0x90c5f887b90c8d 0x18b411985e313da 0x1eaa121c6070ae2 0x2e1c01681d91676) (w 0x240259dc6fb11ba 0x18c1f48b3b0486 0x22b441e815502a2 0x101460186fb0ffa)) (q (w 0x1b3c30386670cbe 0x81a121c5d10e1e 0x3441218b3b820e 0x2fa42e88ba301b2) (w 0x9ac333840d01ae 0x1c3c2e886cf0c0e 0xdc01a810c8487 0x2fc618087049747))))) (q (q (q (q (w 0x14e2601c6d30a5a 0xa045d94c05896e 0x2ecc5da8b2e9767 0x13c5a34c078d36) (w 0x90c2e88c071813 0x7ac323424381b2 0x103c1cf83a30e1a 0x1cac041878d0f6e)) (q (w 0xfbc12380350e5a 0x197c52282070402 0xe7e36786070cce 0x301e41a86f91079) (w 0xfa4016809700e5 0x301c0aa86cf073e 0x17444b7827517fa 0x2fca1cfc70f1802))) (q (q (w 0xb4c13a8c079676 0x2e3400b4c0b8ba2 0x4a45c386070aca 0x303e43a8b2e981b) (w 0x303c37f889d165d 0x302e34d8bb51816 0x302a607c2d31661 0x90c1cf85d11812)) (q (w 0x136406b80d101b2 0x1cb431b87848487 0x292a1cfc70d0e26 0xad411c44d9856e) (w 0x1b3c0aa860700c6 0x9d426c8801100e 0x1bec37c8807102e 0x2f6226cc81f0e1e)))) (q (q (q (w 0x2efc21f8bd997b6 0x304660784d89817 0x304e15b81990619 0x199c5af840d0e59) (w 0x11bc1b6849296bf 0x1a940a88a1508ea 0x1bfc30386cf0cfe 0x205440d86890a0a)) (q (w 0x130c0d1853c942b 0x19643958b530e96 0x18d450a8b5f04ee 0x1b8436f8b6f16e2) (w 0x1f04404880105c6 0x2ec45d5869b101e 0x201c37f88170ba2 0x28560cb853c8e97))) (q (q (w 0x1b7c31a865316a6 0x2d7c1e682e30dc2 0x1a6c40787c11012 0x131c1358bb11756) (w 0x17445ca874b12f2 0x136440386ff102e 0x1cf406d870c982b 0x2ec28480f30e96)) (q (w 0xa440f486e116e2 0x202414082e3139e 0x205c5d8869b0f82 0x2caa39ec8070dfe) (w 0x1d2e40886a30d4a 0x304426c873d1829 0x2c7410042438486 0x1366084810f0092))))))) (q (q (q (q (q (q (w 0x17c4389875d0431 0x8040318233038a 0x34406c882302aa 0x197c12484d901ae) (w 0x1f34367860713d6 0x2fcc387886310ba 0x20142e88275033e 0x136643986f910d6)) (q (w 0x1e4c39eca45081d 0x2cae16e82750e3a 0x2caa608c04f0be5 0xb6c13a8667165a) (w 0x185c52283489657 0x1e5c20f844117c6 0x21744bf86dd0c6a 0x1f34431872d0ba2))) (q (q (w 0x1a8c59483c10d1a 0x219430386cf0d4a 0x305e0c8899c982b 0x2de43b98b2b182a) (w 0x218c3e682db05ba 0x2cae13a85d11822 0x25fc3cb86990dc1 0x2cb431a863d0e5a)) (q (w 0x25fa60ac6670cbe 0x1a3437086df0c7a 0x64460a86070d9e 0x14b45958bf30312) (w 0x1f342e882750e0a 0x1b4c180886310ba 0x30344374b2b9822 0x7ac0f1885f0466)))) (q (q (q (w 0x1cb438681c3038a 0x218412282dd009e 0x29141008c07040e 0x1f3443285d104ea) (w 0xb4411886310ba 0x208c0aa815100c6 0x2cac06b80d101b2 0x42216ec80509b2)) (q (w 0x2cae0c584d982ce 0x21743e68bad0e59 0x21ac37d887310c6 0x9ac5f3885b0dfe) (w 0x2e545a885d11656 0x2cae42d86ff10d6 0x2ca431a83c116a5 0x1a8c35286df0dc2))) (q (q (w 0x2d7c30386cf0d1a 0x218c42e87cd10ca 0x197c3468a8497cf 0x15dc1a44c0d8dbe) (w 0x1e1402484410ee6 0x43c334866b0ca6 0x1b8429d8bdf1666 0x18f45f385110316)) (q (w 0x218c42e8c0d0c6a 0x9ac5ca8b510ba2 0x21ac37d88731656 0x201416e885b0dfe) (w 0xa5408182049657 0x9ac599c1e90506 0xbac174872c97cf 0x14440c5816c9823))))) (q (q (q (q (w 0x30566088a6f0e5a 0x305431e82631819 0x2ac5f3870d1822 0x5540a88063022e) (w 0x35c06880d91046 0x21cc43585d11656 0xb7442d86fb0dfe 0x1f3442e8863100a)) (q (w 0x1c3c36642438486 0x2cae0cf831085bb 0x2e545d64c0d84ea 0x2ed45eb872d1792) (w 0x2eac5be8bc10d36 0x2f440d34bad8ba2 0x103c31a8a210f2e 0x1a6c333865f165a))) (q (q (w 0x1c743c9872d1792 0x107410b4c1996fa 0x1b7c5df85190c6a 0x85e5e48bb50dc2) (w 0x1b44303826b1831 0x1cb45d6821705a6 0x2eac5eb871d0f4e 0x1a6c5da8bc116fa)) (q (w 0x13c1034bad8ba2 0x2cbc0818b469837 0x1a6c5da8bb3139e 0xb745d680d90ba2) (w 0x96c5e786de975b 0xb9634d82e5179f 0x3076027818f021d 0x307e35186a51681)))) (q (q (q (w 0x21a42a98ab908b1 0x16b41b1836d0716 0x21840f2866f1712 0x8042bb886f0c62) (w 0x17444a7865f148a 0x181c314886d04d6 0x1a9459486d107b6 0x19f433b86a10d46)) (q (w 0x90c5d688650d9a 0x2d4c2a78816929f 0xf6c05186e10a0a 0x18b4333820705c6) (w 0x203c3e0880904d6 0x1a8c36886070d36 0x1d2a55cc2e50d9a 0x1a943518811001e))) (q (q (w 0x9ac5c88ab88e97 0x1d2c1e086291032 0x201416e86d10d9a 0x90e121894f0ba2) (w 0x1be443f8be911c1 0x2314405494f8df6 0x2ae63b987189017 0x2f8c202840d068e)) (q (w 0x2ec41358667148a 0xb942bd86ff11c2 0x230c3f28c0f10fe 0xb96303894f11d2) (w 0x23845d58bb116bd 0x1254607887f0dfe 0x2e1c314880b04d6 0x1f9430382e511c6)))))) (q (q (q (q (q (w 0x253c47488c3112a 0x1240278b2e85cb 0x2eb64618895040e 0x2e6413b8b5312cd) (w 0x230c44a87e5175a 0x23a25d6cbab0d36 0x29b445a4be9981e 0x2392610c333069e)) (q (w 0x1c642eb871303d6 0x12402788b50172 0x8041038a450f8e 0x30842c281e103b2) (w 0x2eb44718bab1762 0x2fa443f86ff11c2 0x22543f2886704d6 0xf0433e88e91186))) (q (q (w 0x1b3c35186a51016 0x1744433894f05ca 0x253e4c086cc85cb 0x13c1a382e71571) (w 0x29142bd86e10092 0x153c2828bab040e 0x18a44718bad11c2 0x202c13583c107b6)) (q (w 0x1f9436686a30d4a 0x1a6c36886071186 0x1b8255cc813129e 0x174455c4bad8a0a) (w 0x90c433881305ca 0x3c00b87d88487 0x1812172c8d90032 0x295c2074ab98c62)))) (q (q (q (w 0x197c333824714af 0x19d4144871297d3 0x1edc323858f03d6 0x7ae12380830e32) (w 0x414144811f0189 0x79c1878c070e26 0x1e443c6872b059e 0x13c0f58665081e)) (q (w 0x291410082070092 0x1a7c1d483a104ea 0x79e3d88646823f 0x38e06880e30211) (w 0x2e645d286150f2d 0xa26170829283d7 0x12167c0e90502 0x1e5c2b9400596a2))) (q (q (w 0x27b45cc864685c3 0x183410a82308ae7 0x18745fc4ba584d6 0x1e2c20f811e97f3) (w 0x303c38e8c0d17f2 0x66c5e18bfd174a 0x47e15a826b0622 0x1fe415a83111676)) (q (w 0x9ac40e88d71152 0x1cb45d78be8974b 0x91c02786690682 0x80410385770af6) (w 0x9ac30b865f148a 0xb865f282e0975f 0x1bf447c8005172a 0x22a446b88890da6))))) (q (q (q (q (w 0xd225f2c26b17f2 0x11040d38be31442 0x18343c5841f17a2 0x1cac38e8c190ede) (w 0x1a6c5d58bd70a5a 0x2fe45f289070e02 0x22a446b8baf04d6 0x7b414a4be58ff2)) (q (w 0x306c14087190fc6 0x3643f1cb330e26 0x22a43fc8be501a2 0x2e94167826b11ae) (w 0x90c40e88e710e2 0x2f960cf8bec974b 0x2fb634d82810549 0x2ff61688189061d))) (q (q (w 0x2e92603c1890619 0x2f6c3c54ba58ba2 0x1a76335869d0d3e 0x235c45487f9023d) (w 0x288a08fc81d10e2 0x81c0838c0d856a 0x21c408f8275103a 0x30661e9806a823f)) (q (w 0x239a610c19b0e31 0x1208fc243023e 0x179c46b88a905c2 0x1fe45d74005972a) (w 0x1e5a170c8d71152 0xd243068441083e 0x43c20780490cce 0x123a2f3cbf91442)))) (q (q (q (w 0x153c2a983750a42 0x183433383ff081e 0x179c0d38bd10f2e 0x1c743b9878d0d3a) (w 0x2fe438c872d0e56 0x23c429086f28bcf 0x25418f80eb049a 0x13c23989a50216)) (q (w 0x9363fd88d9012e 0xa041268a170bcd 0x235c45487f911ce 0xb8447c8889103a) (w 0x241c002881d11ce 0x1613588e7103a 0x4240ae82810525 0x1640e800501d2))) (q (q (w 0x235c45487f90fc5 0xa22126c0d901a2 0xa04135824d01d2 0x1640e88e7000a) (w 0x235c5eb88a915e9 0x9341718216849b 0x1cc43d1872d0d36 0x235c3fc8bab17ae)) (q (w 0x22a460d8b2e842f 0x85c13580d911ae 0x23c423e88be842f 0x141428b80550a9a) (w 0x2ee437088f9021a 0x85c1738b8f1762 0x207447380050d36 0xa4458e8292800b))))))))) (q (q (q (q (q (q (q (q (w 0x9360f48200842f 0xa261268be30e25 0x90c438811f0009 0x2f92002c5d1174a) (w 0x9bc5fe411f84ca 0xb8654289ea8487 0x7dc3cb86330b29 0xa441b3866f0986)) (q (w 0xb340758441088a 0x24f400180230502 0x1d543bc872d172a 0x158433a42e78e32) (w 0x10740738175050e 0x14ec261851d0f2e 0xb9c0258407147e 0x1cc438e87a30d3a))) (q (q (w 0x210c3e488490e5a 0x67c0878a2f172a 0x21441708243023e 0x47e42c870f0df2) (w 0x14b44bf89dd0be5 0x2f045c287050dc2 0x1b4c34d8bab05a6 0x215c3e48849023e)) (q (w 0x84c0ba411f8602 0xc44117819b0422 0x18c13782b517fa 0x34406c882102aa) (w 0x200c3e4811f01ae 0xa445b781f6823f 0x24f4001828105c6 0x2eac38c8755021e)))) (q (q (q (w 0x84634489c482eb 0x213c20d88550a0a 0x2f345b786e101c2 0xa0417189cf01d6) (w 0x1f24424872d02ea 0x211c5d88bab0d36 0x19fc33b89c482eb 0x181c31c86cf10aa)) (q (w 0x3844278b5f0cca 0x424282850d0142 0x10340ce853b021e 0x1f24424884702ea) (w 0x2e545d88bab1086 0x90e17186de82eb 0x14ec2618b530c6a 0x101c34d8843147e))) (q (q (w 0xb865d587c91092 0x2dbc0828b110709 0xb8417189cf01d6 0x101c5d88bab0f92) (w 0x674028810e85c3 0x5d642b817505c2 0xa9c115822716bd 0x2ef414082e3093e)) (q (w 0x3644108151022e 0x2ec40ba80d701a2 0x2164428869b1756 0x47c42086fb0dfe) (w 0x215c42187c91092 0x287208fc84d1006 0xb74426417585a6 0x2ec41388b5e844f))))) (q (q (q (q (w 0x153c428850916a6 0x1b8436f85050c6a 0x2e741e083db05c6 0x1b4435186a50c0e) (w 0x210c3e488490d9a 0x215c1138bab0d36 0x67c606411f823e 0x216437c8851044f)) (q (w 0x1b7c32b8a1a8457 0x215c115869b05a6 0xb863448b6a8457 0xb8442782e31361) (w 0x214c42a88590d36 0x173c2e185b7108e 0x210437d86ff10a2 0x8ae2d788570456))) (q (q (w 0x2e1c35286291739 0x170c42986cd0da2 0x47c40188570456 0x258a002c005107e) (w 0x47e46788a10fe2 0x8ae5be8bc912c5 0x15da170c61b0d75 0xfd432e42e78ab6)) (q (w 0x1e3420743db87de 0x127e39e866688e7 0x158619383230879 0x179e14a81030405) (w 0x17ce1f783f30a6d 0x9dc34ec0a70ccd 0x1e3630c86b88e7b 0x58415247e3899e)))) (q (q (q (w 0x286e15e82e0938b 0x1e1c26b4a1d8d2a 0x1e1e31a86de89af 0x432510c0550705) (w 0x1257ac18b01d2 0x66c1884b6b943a 0x258a5d2c273170b 0x1b7a5d7c7fd115a)) (q (w 0x107c21e4bc18c86 0xa9e17182a6979b 0x216a5ebc345144d 0x9244b14be58586) (w 0x1a4c267818917f3 0x1b04188830b0d22 0x197c5f28ba50d76 0x218c42e87cd04ea))) (q (q (w 0x219c002885b100a 0x186c0024ba596d6 0x13c24f4ba5974a 0x19d224fc2070f1e) (w 0x127a5f2c421050a 0x9ac32f86350f2e 0x133c43586fd10e6 0x218c42e84c5097a)) (q (w 0x1e142028b18893f 0x3644358be70e26 0x21cc21f86fd01a2 0x2b7c33586910d26) (w 0x21743e6849f0d72 0x42224fc61b10c6 0x2ea44b14be781d2 0x8125fec7971822)))))) (q (q (q (q (q (w 0x127c5d24c0d851e 0x2dac4028867000a 0x1a5415e86ba893f 0x1f144138962974b) (w 0x1e142ad87129847 0x309e3378598984b 0x15d250bc281142d 0x96455a4c298ab2)) (q (w 0x30ae3238664956b 0x24fa0acc1590549 0x4b249fc695057e 0x1cf4087412d850e) (w 0x5641864c2d809e 0x5a429c415985a2 0x148459e4c2f82b6 0x3446164b3d8a0a))) (q (q (w 0x1e5c3c28c110512 0x2cf44398635152e 0xffc435854f0a0a 0x199c32f84c5097a) (w 0x1f8c30d826b0d72 0x219c431885d0f9a 0xf0c3c24c2d900a 0x34413586670512)) (q (w 0x1a4c35a843f087a 0x30b433586b70d22 0x21743e6849f000a 0x2dac402886710c6) (w 0x1bcc55686468d6b 0x1974333863104c6 0x2cf43db854f07fe 0x1314267886b0756)))) (q (q (q (w 0x19b4348869310e6 0x217435d89e50d82 0x1ad4433861b10c6 0x2dac402849f000a) (w 0x1ad626286bc893f 0x127a35bc2bd153d 0xe442a6449f8ba2 0xb8c5034aad8a9e)) (q (w 0xb8c5b84b3d8502 0x1034202896496d7 0x19d24b2c6670cbe 0x6744d14c2d8bda) (w 0x1d243c549a3881a 0xa8c15285eb0246 0x1d2615280c30247 0x30c62ba866f0879))) (q (q (w 0x15da619c25503f5 0xcd44b14c358c42 0x1b7261bc445172a 0x14844a14c398a1a) (w 0x30f607582969877 0x30fe14182850e19 0x2492620c26b1401 0x1b7a621c423084a)) (q (w 0x3540874c458cda 0xf7c5814c478092 0x1cd41b346798cf2 0x1cd62cb859503de) (w 0xd9c624c7790f09 0x313634d88709897 0xaba627c1d10445 0x93c6274c51824e))))) (q (q (q (q (w 0x314e3bb8366989f 0x315616b818d0619 0x315e22685830d9d 0x316607085051145) (w 0x291262dc5650b51 0x75442f4c5d84ea 0x99c5004c5f83b6 0x2bc60f88af098c3)) (q (w 0x1932631c66b1871 0x67c1874c6585ea 0x1a9427186cc98cf 0x101c2e9866498d3) (w 0xd6e018835a98d7 0x116a636c673042d 0x31be0758a670ce6 0x112a59bc40d166d))) (q (q (w 0x1a6436e4c7186a6 0x31d6271844898e7 0x165263bc56b0d05 0x3842364c798cde) (w 0x31f619b838098f7 0x2d4a63fc69912c5 0x18e45ad86e30d2e 0x2e7e3048b9e9903)) (q (w 0xb6e16d8265061d 0x1b8a641c41d08b1 0x1de438e8b790c7a 0x1a5c63f4b798efe) (w 0x1cac393806a98ff 0xd6e1ad858480d7 0x2d7c59b83cf0a6d 0x18f431a869912c6)))) (q (q (q (w 0x1b8c4d8818d0342 0x101c29d4727861e 0x321e161830a990b 0x297a644c6690d71) (w 0x24da2d8c5b10c72 0x16e44e34a5f8326 0x18d44b14c8b880e 0x1a4435d4c8d8c7a)) (q (w 0x99450c8963191f 0x323e3058c8e9923 0x15d2649c3330899 0x141c4b14c958cd2) (w 0x6841884c978a1e 0x6844b14c9984e6 0xc2c1888c5505aa 0x327634986bc9937))) (q (q (w 0xf0c4b14c9f8972 0x328e61f82949943 0x42a606cc0d0219 0x3643864ca581a2) (w 0x32a60858ca781a2 0x32ae07583651549 0x1cb2656c67308b9 0x131429c4caf987e)) (q (w 0x1b9e1b686e69963 0x1bc2659c6130691 0x19fc21880f902f6 0x32d6290846b08da) (w 0x324a07cc17d01f1 0x7a44964cb7896a 0x1e7c28d492d83da 0x32ee1b2845e9973))))))) (q (q (q (q (q (q (w 0x1b0434986191431 0x13246484a198d7a 0x286616b8a190972 0x14ea613cc2708b1) (w 0x1aea65ec0a3013e 0x8c1a54c95992a 0x129c63286ec997f 0x28c3334c658946)) (q (w 0x30cc57d4cc18142 0x1ca661c5651412 0x33160a8814f07ce 0x21b2663c1ab0129) (w 0x174441f4cc98b86 0x331a664ccc903ba 0x181c2bb4cc7836a 0x12ec28485369997))) (q (q (w 0x181c25a86d0999b 0x13062608c9c999f 0x14da612c5591849 0x142429c4c9d880e) (w 0x19c42bb4cd18976 0x1104337857499a7 0x335e53886b899ab 0xcb401f86871255)) (q (w 0xa92495c3b90f7a 0x1ac41724cd98576 0xdb42d54cdb8d4e 0x1b822d5c6890bb6) (w 0x19a436e4cdd85b2 0x337e1b2850d0b2a 0x2a22593c82f164d 0x134c5284ce18d1e)))) (q (q (q (w 0x147c35586f099c7 0x339e243844e99cb 0xe2e2d2838b0b59 0x110e19383230885) (w 0x33a61fe83fb0dd9 0x304439685110dc1 0x33b630989ec99d7 0x88a677c5fb0445)) (q (w 0xb8c5b74cf184a2 0x33d6137888699e7 0x220267bc26f10fd 0xf841b04cf984de) (w 0x33ee161899686c3 0x23d267ec6a7055d 0x10fa67fc1dd13da 0x1bda680c0d709a6))) (q (q (w 0xef427f4d03953a 0x7540ed87aa9a0b 0x2bec4a5846a9a0f 0x186c4f2494b86da) (w 0x11241ef835c9a13 0x12d43604d0b8896 0x7540ed832e9a1b 0x1bb40bf85269a1f)) (q (w 0xecc6824d118dde 0x344e34786dc9a0b 0x116268ac9d908e9 0x345e28689b10cd6) (w 0xcfe19b833f1249 0x14f268cc4090a75 0x113268dc4090342 0x35c5164d1d86ba))))) (q (q (q (q (w 0x16e431c8cde945b 0x347e27d86d099bf 0x1ae21b7c04306dd 0x348e3478d218c26) (w 0x316a692c6270d95 0x17744f84c5b8bb2 0x97c32f49f186a2 0x14246254d278c2e)) (q (w 0x31e422e4c4b8a1a 0x29c052866298f3 0x16e41b28c789a53 0x20a467882b09a57) (w 0x4bc00a800b077a 0x20a60e68222825f 0x14a2678c2ef0562 0x23aa0bfc17f0956))) (q (q (w 0xf5c20b44ab8852 0x6400b87aa87af 0x13a400c4d2d91ba 0x19ac35d4d2f89ba) (w 0x34ce1a8844a9a63 0x32be0278049195d 0x16ec69ac2750401 0x23740078d2c9a6f)) (q (w 0x34e609387aa9a5b 0xdca1b8c04306e1 0x1abc66d43738086 0x2ca64328b2899b7) (w 0x22ba583c56b160d 0x30044b748af8d52 0x2c4601d8b1092df 0x2ef25c6c5651719)))) (q (q (q (w 0x1ac40974bbd8d32 0x2d2e1428b4a825f 0x2a2a600c5d71985 0x20b46114a8b857e) (w 0x2ebe46d8bae9847 0x1b9a621c3271885 0xfcc62546e78d0a 0x2d4e1f98b529897)) (q (w 0x2f42455c76d1155 0xfcc56b469f8d3e 0x2f461938c6c95af 0x325a496c0391259) (w 0xfbc59b4c6d87e6 0x32361fa8c8c966f 0xcfa632c3bd18c9 0xd4657433f8646))) (q (q (w 0x263e2e9898e992f 0x302a1cfc3f5073d 0x2ffc4b24c0b87e6 0x252e344894a92cb) (w 0x2fa24bfc3f312fd 0x110c61b4be997fe 0x28661818a188887 0x2ff2575c3db15d5)) (q (w 0x2f245dd4bfd976a 0x30de13c8c909777 0x9fa393c50d0e4d 0x18ba13dc27b0112) (w 0x2a7a13fc62b0766 0xff42d3462b898a 0x10c2d3462f87f2 0x1aac5944c918082)))))) (q (q (q (q (q (w 0x4ba657c6ad0d52 0x3445a5412f8022 0x312e1928c4a9697 0x302a632c6ab18c9) (w 0xe45f44c0b9792 0x330e340858497d3 0x54a259c12b0965 0x7945d04d3b8256)) (q (w 0x17362e682069743 0x69269ec9d1140d 0x1540864ac7958e 0x350626486c09a7f) (w 0x2a7a6a1c2d91201 0x12e459b4d458586 0x351e29c853b0c6a 0x2b7a6a4c1b31535))) (q (q (w 0x1a1c2934d4b896a 0x4ac1574d4d8de6 0x8741564d4f8d62 0x354e3578d5185de) (w 0x6746aac04f0219 0x1b8412486dc9aaf 0x356e19d8cd49ab3 0xdc423a4d5d8b92)) (q (w 0x358662585949abf 0x30d26b1c33b131d 0x13cc16e4c899912 0x224e179889285bb) (w 0x127a6b2c0b90e35 0x194c29b4d67863a 0x35a634c85090dba 0x14f429b819d16a5)))) (q (q (q (w 0x2d4a6b5c6530c7a 0x2d0a6b6c27704c6 0x3645eb4b4381a2 0x14061d985009adf) (w 0xa42551c3b31545 0x2bc0394d7185c6 0x29f26b9c15102a6 0xf943664a7d80a6)) (q (w 0x13dc2234d758d96 0x184c2bd4d77869a 0x171c2e988ba9af3 0x35f60758d3e9af7) (w 0x35fe6bd85c510a5 0x21426c0c68f1361 0x1a9c4ae4d8384ea 0x361e25a81549b0b))) (q (q (w 0x29f26c4c0bb1259 0x28c405b4d8b86d6 0x11ce38584729b1b 0x199c10383ff1265) (w 0x2e4e5c9830e9267 0x191a6c7c41d1231 0x172c4714d9183da 0xdb421a4d93909a)) (q (w 0x1abc2fb86830b5a 0x171c1a28d789b2b 0x3666203865c9b2f 0xbcc6cdc6fb0de5) (w 0x6e4279854e9b3b 0x1a245a74d9f8dfe 0x36863428ce8969f 0x368e14280e50529))))) (q (q (q (q (w 0x2b661fd83fd15b1 0xb2c1668caf0ded 0x369e13689629b4b 0x21926d4c67d0561) (w 0x2abe56c8aaf0502 0x6044648d7d1021 0x15242a78477090a 0x32d256cc3f707f6)) (q (w 0x13ac56c4cb58d0e 0x35f6070847495b3 0x1e5a6d5c33b0af5 0x3845a7463f8c7e) (w 0xa4414988d503ca 0xfe41fd83fd140e 0x36be22a85989b5b 0xba41758c970405))) (q (q (w 0x22441f68295052e 0x35c61408d709b63 0x19dc2d64db390ca 0x36d61fc83fd0cfa) (w 0xff40f281f11701 0x2e0633b867d07f2 0x1c726dbc1f1052d 0xb2c1854db98342)) (q (w 0x36f659a85ac9b77 0x7940f888d50d12 0x11fc23680e1052e 0x36fe1fc83fb07fa) (w 0xab26e0c2230559 0x370e04983b71052 0x273a6e2c2cd1825 0x26c443288c91afa)))) (q (q (q (w 0x19fc33b868d0d4e 0x36926bec3f907f6 0x36961fd83ad07fa 0x371e26682c7153d) (w 0x1bcc67486ad05f9 0x24c04883fb07fa 0x33a624b86bc8123 0x37266d68a671191)) (q (w 0xcba0e8c1d103f5 0x372e0ec81e1085a 0x1b3a6e6c72300b1 0x19ac5cd4dcf8d4e) (w 0xc2c09f8a509ba3 0x13ac59388c5061e 0x232436684b509e6 0x24437986870596))) (q (q (w 0xfec1d683fd0df2 0x9d418083b5076e 0x15e446840918d42 0x16b449685650046) (w 0xc3c4ee8685031a 0x7940f8828b11aa 0x19c41428201040e 0x22441fc83ed07fa)) (q (w 0x23426e9c2750ba2 0x16b42aa85651452 0xa4446a81e50d0a 0x17441fc83fd140e) (w 0x236404888cd1ba6 0x1a144ff88d48123 0x9d42e880911b4a 0x20446df88c88123)))))))) (q (q (q (q (q (q (q (w 0x2c9c09f819114a2 0xedc1d684b509e6 0x7f414f4da5876a 0x17826e9c3011b7f) (w 0x2e0431786cf0afe 0x17440fe820103ca 0x152c6e9848904ea 0x23541fb83fb1b4a)) (q (w 0xc3c0c089f313be 0xa7a317c2d904ea 0x2314275854b090a 0xfec18781810c5e) (w 0x9d418081fd07ee 0xa04148462f85b2 0x25746c28b8110ca 0x36960cc8bf293bf))) (q (q (w 0xedc1d689df164e 0x2d4a4efc8cd076a 0x274461f843d0686 0x1cb46d684b50ce6) (w 0x18f431a88c90d9a 0x6345c987271afa 0x277c4628bf30342 0x174444887df07da)) (q (w 0x1c1446682d904ea 0x236404888dd0c5e 0x1a9c6e140918602 0x277e09f8bd28c5f) (w 0x25825e9c055040d 0x258634b8699078e 0x8026bec1930a71 0x1c7c02c4dd584d6)))) (q (q (q (w 0x81c3848407081a 0x2a126ebc24d0cce 0x2b644594dd9896a 0xfec27585490906) (w 0x24443e86ff07ee 0x36cc38748b391b2 0x2b6646c86a71702 0x37246d9c29b1021)) (q (w 0x24443e828105c6 0x19cc1658dac9bb7 0x294421f88c91b86 0x2c9c14d881101ae) (w 0xedc1fd83f71b3e 0x1b3425a83ad076a 0x1bfc45988c515b2 0x367e46c809110fa))) (q (q (w 0x2192557cda1155d 0x2abc46e8d9f1bb6 0x1bfc45988c515b2 0x2364048887d03fa) (w 0xb8c6cd88dc9167 0x23161fd83fd0596 0x237437d8b811b41 0x36b446a88c916e2)) (q (w 0xa044628a070522 0x24443e88b3119a 0x9ac5af48c591b2 0x1b7c28885090c7a) (w 0xfb46e4866d13a2 0x174446688910fbe 0xff41fd8d9d11ba 0xa6c40886cb0c0e))))) (q (q (q (q (w 0xeb44628b290d4e 0x236445983b7076a 0x18ba557c09110fa 0x2ca446c8aaf0596) (w 0xedc1da83ad118a 0xa2c1468db08c5f 0x2ca46ce88dd0ba2 0xedc1da83ad118a)) (q (w 0x21f446c83fd07f6 0xff45a74aaf8122 0x19921fcc3f907f6 0x14242ae8b3704d6) (w 0x235431c8b9b0b2e 0x36c407588c907f2 0x22cc46688910fbe 0x237417482eb0ba2))) (q (q (w 0x21f41fe83fb1b3a 0x7f415681d10122 0xabc07f89510126 0x2ca446c86a70596) (w 0xedc1da83ad118a 0xe1c013892c95b3 0x109420380551422 0x143422d845f06d2)) (q (w 0xfe438c88c90ef2 0x7c414788d51aae 0x233444887df07da 0xba417585d11166) (w 0xff41fd8d9d11ba 0xab40e8809110fa 0x3fc4a8809303fa 0x236435382cb055e)))) (q (q (q (w 0xed41d688c51652 0xfe446a4d9b876e 0x19a436b88c90b2e 0x366c14a8ad901d6) (w 0x174407f8951155e 0xff41fd8d9d11ba 0x744157809110fa 0x236435382cb055a)) (q (w 0xed41d688c51652 0x36cc04981fd076e 0xaba557c09110fa 0xc5c1574ad999e2) (w 0xfe65b383f89b37 0x23544648d9b12a2 0x37243368b5b1362 0x18bc557829b1022))) (q (q (w 0x2ca46ce86a711ba 0x21f445988cd118a 0xeb41fe88d90122 0xed404983b707f6) (w 0x24c1fc409183fa 0x1a3c5ad88d503fa 0x195410343f98122 0x325c2a784b515be)) (q (w 0x23246c08517119a 0xfec18b831507f2 0x372444883ed07ee 0x174436f863d152e) (w 0x237416580910d1e 0xfde408895105e6 0x21f413a8c870121 0x20a21fbc2cb07ee)))))) (q (q (q (q (q (w 0x335a049c093076e 0x23521fcc0d709a6 0x197c0f286391b6a 0x1744135861b0402) (w 0x32bc46e83fb8122 0xa841d683f71b86 0xff6496829487ef 0x18be4328a1d0121)) (q (w 0xae450643f787ee 0x24414d887d04ea 0x2e0415648b387ee 0x2ca42e880930402) (w 0xedc1da83ad1166 0x9ac18543b584d6 0xfdc14d887d1167 0x321a1dac3b50596))) (q (q (w 0xb0c43e48c584ea 0xfdc04883b50536 0xfde3098ae6876b 0x135630c84d50d81) (w 0x24c1fd8cf10555 0xedc317888f11ba 0x1a4c4b14093876a 0xb5416b83c5014e)) (q (w 0x199c1888c8f0d76 0x186c1618c870d82 0x174444887df07da 0x24c43e82750122) (w 0x24e30c86c08123 0x9e413283cb12c5 0xc3464a86c102b6 0xfb42e182930616)))) (q (q (q (w 0xed630988910fbe 0x30da1fdc6951329 0xc2c0ac86bd0936 0x244425462f854a) (w 0xc42425c1dd0123 0xb5c61b89630d3a 0xed436083cb05aa 0x19a434886930aea)) (q (w 0xfb42e186bb0cda 0x234430988910fbe 0x2ff21dac2c31096 0x186c56f43ed8c16) (w 0xfda3efc4b50d3b 0xa64048484b8d1e 0xed61da887d1123 0xd72464c71b0efd))) (q (q (w 0x103450a48d18062 0x237613c831091ab 0x28c3324a158342 0x2e060cf8a22955f) (w 0x23340cf829d1021 0xc3c160882f09e6 0x2446e182cb0616 0xed446c83ad19b6)) (q (w 0x2192408c87d04de 0x21f4408882f949a 0x77431648119122 0x1b3c04883ad076e) (w 0xed446c83ad19b6 0x224443e8811105e 0x138c27a8b268123 0x139417243ad89f2))))) (q (q (q (q (w 0xed6473883b09ee 0xede29c83c50a75 0xcaa408c351089d 0xccc1cc482f86aa) (w 0x21f62e3857690cb 0x1384448c42f0965 0x236623c890c919b 0x2db264ac2530c9d)) (q (w 0x2a4266dc565170e 0x2440d64a918d5a 0x2560488094835b 0x2682178c09105e1) (w 0x2444fd49a18122 0x2a3e0488a8e93f7 0x269255bc091156d 0x2444df49a58122))) (q (q (w 0x660488018937f 0x3a00bc091002d 0x244663400f8122 0x2460488d2e998f) (w 0x2fd246cc42911b1 0x2c0c4744cf1824e 0x1472361c70f0d86 0x11aa697c53d092e)) (q (w 0x13d45a040f981f2 0x36760b3810c9b37 0x20f26cfc4e71015 0x20c26d0c8fb09e6) (w 0x25726d6c8e109e6 0x10c2384db19302 0x2c441c14db3807e 0x370e00c87a49b6b)))) (q (q (q (w 0x1a0a6e4c353089d 0x1bec4ae45698ad2 0x6400787ba9bb7 0x641954ddd802e) (w 0xd5c1df8ddf802e 0x6400d4de186b2 0x1a0a6f1c017001e 0x643de4de58852)) (q (w 0x250a6f3c00f002e 0x2440078017065a 0x1a0a048c4e908ee 0x138c69644e98862) (w 0x11e46bb4de989ea 0x18a46f34d778852 0xd444e489f70c4e 0xeb41da4deb8aca))) (q (q (w 0x170c45d4ded886e 0x13d46f14def8b9e 0x36662e78d989be3 0x37ce324856b0b59) (w 0x19246fac56b0715 0xdb459a85a89bef 0x24259ac47d0bb6 0x173c1c0409189ba)) (q (w 0x37ee3528de09bf3 0x198a6fec27518d5 0x7402c466395e6 0x37fe27c844e95e7) (w 0x1e32380070f6d 0x3c00b80190f5d 0x380e0d880949c03 0x381616a82650615))))))) (q (q (q (q (q (q (w 0x26da703c0170fa9 0x3dc4174e0988f6 0x2824373839903f2 0x1764240836d00c2) (w 0x20be3568c508dcf 0xe12562c6a91589 0x12d43a24e0b9622 0x38363038b188e8b)) (q (w 0x383e35486ab0031 0x381e00780191c0d 0x384627d806f02a9 0x332709c4f51c0d) (w 0x278c3654e15824e 0x2e1c6fd4e178d4e 0x1a8c63b4dfb98ae 0x1d264e287489c33))) (q (q (w 0x14e24e2c6a70d95 0xcf421e4e1b831a 0x189c38286ca9c3b 0xcec56a8a249c3f) (w 0x2b563828e16944b 0x3c27d807102a9 0x23fa710c6a50d46 0xf8c1ae4e23944a)) (q (w 0x1a947108a5d1bc2 0x297627c81550d46 0x2dde4198b771045 0x1a641b483c31891) (w 0x345c55985370d2e 0x1fa2624c50d1362 0x388601b803b154a 0x345e1928d171131)))) (q (q (q (w 0x320a5acc3f116b1 0x12dc3cb4e258a1a 0x1d5a713c539076e 0x65438c477d8efa) (w 0x2b545684e29830a 0x34660cb8d1895ab 0x21aa715c6950d69 0x33ec47a4e2d981e)) (q (w 0x38c660788709c5f 0x2a2634782c51511 0x1e2c0c281950e39 0xb142608c8f1486) (w 0x38d66e388889c67 0x38de0ec81e10f7d 0x1c9a71cc4e702a1 0x1b3271dc2750ba2))) (q (q (w 0xec22f4e3d8e0a 0xb0452c4e3f806e 0x390627d8d2c94b3 0x1162721c09f158d) (w 0xc9419388990a1a 0x391e65e82069c8b 0x2b22724c3050a71 0x14dc5dc8e4b814e)) (q (w 0x22ca726cd590a72 0xb0c4784e4f8596 0x394e298830c9ca3 0x39560f081d90035) (w 0x106c3358bad08e9 0x395e31c86e2975b 0x1f9a0d4c1a91c05 0x76c3de47e7865e))))) (q (q (q (q (w 0x76c3e34e0383aa 0x76c3df4e5983aa 0x76c00d4e5b83aa 0x2ec22e4e5d83aa) (w 0x14246024e5f884a 0x398625a8e3c980b 0x2b0610381811581 0x14ea731c3ad1061)) (q (w 0xb045214e658152 0x39a6161862a9ccf 0x39ae2ab85b51869 0x1efa736c2691c8d) (w 0x7840ec83511326 0x39be3538e3c9327 0x11220bfc17f055d 0x10dc2148e191cc6))) (q (q (w 0x37ae2eb8dea9cc7 0x2b4e20e8ad31565 0x812257c4af0869 0x59c22d4e71997a) (w 0x366e2718d9a9ce7 0x116a73ac5670c09 0x19a45cd4dd19ba2 0x131c51f4e778b2e)) (q (w 0x39ee018844a9cf3 0x18e46fe4e7d9a16 0x38562188e149cff 0x76415a87a9107e) (w 0x34540664e8183c2 0x7c469a4e838862 0x3a1e7408e858b82 0x802744c33b1319)))) (q (q (q (w 0x3cc3a0873104e6 0xfd432285111d17 0x247c14289d1006e 0x3a360f88a071b6e) (w 0x3a244294e8f8b82 0x3a1c73f8e91909a 0xb647478e909cff 0x38dc74488849d0f)) (q (w 0x7c46b8885b1c2a 0x39fc744c84110fe 0x7840ec87a89cff 0x2e72748ce831d1f) (w 0x38f427d84e71c3e 0x18ac42b8e910cee 0x3fc7438e85109a 0x122c1b88e7f1d12))) (q (q (w 0x3a3273fc11106ea 0x3a1642382d91556 0x3a1e2df82d91d19 0x3fc7428481109e) (w 0x21e424088809d0b 0x21ba73fce7f1d0a 0x7643dd82b51c2a 0x36aa742c8b303c2)) (q (w 0x19fc744c6cf0c0e 0x54448189d908ea 0x2eb421e84b5098a 0x1b3c4814e8d8676) (w 0x289430384b5098a 0x23f474686771b56 0xdc445e8aab1d0a 0x23bc472848105b2)))))) (q (q (q (q (q (w 0x44c73f8855110e 0x21c17f4aab8222 0x1b8a73fc25100e6 0x19b41488e250b26) (w 0x143442682d919ba 0x2aac16c89ee9d0b 0x314433f80cc9d1b 0x1b5c2cb4e91824e)) (q (w 0x22142ab85978cea 0x216c1468e911c6e 0x34f46b889d70596 0x21fc0f885bf083a) (w 0x14340888e8d1082 0xb6471d4e8d9556 0x234c42a88871d27 0x2aac74687f5114a))) (q (q (w 0x2f74139872c9557 0x14c436f8797061e 0x289433485590986 0x1444284833b0af2) (w 0x7942318ad09d1b 0x1a3414886310d06 0x159466e89d10dc6 0x2b5442f4e958d12)) (q (w 0x1a0c0f2843108c6 0x19b4346869b0522 0xcba74bc6890aca 0x3a0c23a8ad10082) (w 0x1c143684e998d12 0x1a9400b84fb0c52 0x118c19686831c32 0x3a5c36f86311d32)))) (q (q (q (w 0x1f6274bc6890aca 0x1a3434786830862 0xb0c52688709d37 0x3a641968e151d3b) (w 0x3a5c74d86df0c62 0x1a242b28e950a0a 0x13ec73f4e998222 0x39fe71e814f0562)) (q (w 0x23c474886a7024e 0x1ef415a82c310d2 0x44c0f081d91d32 0x3a6e4598e998222) (w 0xa4c0c681a11b11 0x17cc4e885390522 0x3a7e2f085a89b13 0x118c133820103ca))) (q (q (w 0x13ec007856b1c32 0x22fa750cd7b0d12 0x12a475082c31c46 0xb40aa814f096a) (w 0x118c2d64e239af6 0x1b8c34686310d06 0x10fa750c68919ba 0x30fc21082930176)) (q (w 0x22ea751c5610e1a 0x1340108023144e 0xfcc298872d1d46 0x68401c81ed1d42) (w 0xc3c1008207031a 0x70c2b681cb04ce 0x388e7118d7b03c6 0x3a845a9853318f9))))) (q (q (q (q (w 0x13ec588880b0ad6 0x239c0c681e503da 0x2e6468d830f0402 0x12d425482670586) (w 0x161c0168155029e 0x31f2752c8950fca 0x14cc0f689631622 0x80402985090a22)) (q (w 0x17345cc8ea1061e 0x78c2b681cb04ce 0x230c44a87e50b0e 0x22d44718ea511c6) (w 0x22fa711cd7b1c46 0x2a5c33488ff16ca 0x28925b2cd7b19ba 0x3a8619d83810a5e))) (q (q (w 0x388e08984811c45 0x1c8c02c802117ad 0x6340d081ed0e32 0x172c1878201040e) (w 0x3a961a2857897af 0x231c753c26717ad 0x237c47683750fd2 0x22cc07f8e230916)) (q (w 0x2182711caab1d36 0x2cc44334e9b9662 0x21846b1886c9d53 0x18c41c54eab9662) (w 0x388e16c8e229d5b 0x31243bb84c30f2d 0xfc41b486970d32 0x114468b8e251362)))) (q (q (q (w 0x22543f28e3a9893 0x161c1ba8c491186 0x18c40f285a69d5f 0x36266c4843e9d63) (w 0xa4414980ef1259 0x1cec06e8a509d67 0xa4c0f480ef0e2a 0xd1421e4eb58522)) (q (w 0x1ca75ac41d1d6a 0x3ade0aa86cf07d2 0x11442458eaf1555 0x3a5a711c2d91c46) (w 0x141442b81e103b2 0x44474c8e950c56 0x213c42682d91556 0x361c5124e959c46))) (q (q (w 0x7da6c3c84d005a 0x246c3ac86df048e 0x70c3078b630cd2 0x78c2bd8a250af2) (w 0xcec16c88431092 0x1d540fb460f90a6 0x246c3c286df048e 0x12dc33485590ab6)) (q (w 0x15ec5128579079e 0x361c30747598676 0x161c42688530b92 0x211c55581131d2a) (w 0x183e711884f0902 0x114462483750915 0x388c42682d90c1e 0x2222307caab0b0e)))))))))) (q (q (w 0x3a5c14082a5057a 0x119442d81170d1a 0x3a0c70a80cd0d06 0x38dc00580150862) (w 0x2212232c5650d12 0x119643f84651ac6 0x13143038dcf1111 0x22145128dab096a)) (w 0xb8c42d8e151c6e 0x21e42ea887f08ca 0x232c1110902 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66498742336053757865033852),(3,20937592543552548705730212672303054852),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(20,382846103252606981),(43,9740061028098951421956),(44,9740205143287027277828),(45,9740205152083120300036),(53,1582216129874555527191914881269764),(65,14942214005766452543494),(72,74357571995958167096451285),(73,68725651382332),(74,95668115996806),(85,436871705521168396),(99,14362566807),(113,382823562593116179),(121,10256777031044749778962),(122,959369535638675603),(124,609131789255712101704511185042),(125,117658348617879),(126,117658348609682),(143,564532698138107373520033136656),(145,11145165497776068276387617025959889626595806380050),(150,549494685379813411),(151,14698373267),(172,4501298320950218342431),(186,8523358267),(191,76776013926494733608640666),(211,1947304459941199242945950717706246),(212,783714856385847430),(214,1013405584475791494),(232,95668988608679),(243,14462814868371346866222),(245,118780799154817694094180418),(251,10847144907794660253730),(253,95668787273890),(262,70427898922851228653748393),(264,8523395679382683590806),(267,193138595692164431928665178116),(275,53330676506649),(277,17614096571487847502423012084151386128),(289,69827176546363),(294,57177826205731),(317,12886352040),(319,16913375460),(324,982955825699088331681887830022),(339,4686022466315714117658),(345,75566497657927564705153178),(359,3959676953),(365,69823350824992),(366,9445872500150610411605),(368,8389607484),(370,1135035763589218428),(371,59380608049187),(376,869299743993495686),(400,89070240825411),(405,887298196832829572),(406,109412279795844),(407,950348591616016516),(408,1022406185653944452),(415,2150185509078721673959301611405318),(419,11953868503918762827780),(420,11953940561512800755716),(421,11953940565911115702276),(429,71335183677961896250147016),(430,1026932878649892996),(431,1026937276696404100),(432,1067478470241067140),(435,179226167279687),(436,179227241021511),(437,179227241136199),(439,14362935495),(440,15436677319),(441,15436792007),(453,74357719596934553291792550),(463,18444864046566870888793636277804122116),(469,14942340130748496445506),(470,1139539363417989148),(471,923326993851793540),(474,9298212976966775767068),(475,53332622811168),(476,986377388634980484),(477,1058434982672908420),(479,128657491853447),(491,114912388489360),(493,7248609359),(502,21104030036376312076124459334054838278),(507,563017030409396309),(508,563009332753702937),(509,68726255222843),(510,1582191372283101476581165808877572),(519,12396644407632368042000),(523,114912656949392),(524,123160135082128),(531,14647120165776485146642),(537,1126035161941237907),(538,981902380739747986),(540,468429892288667669),(545,144295842330118957532808900163662967341062),(555,31435871780664538833403927),(562,23203914533627574545245882597066098495296218071081),(566,999917878962077846),(569,2150173129678439523142843855552528),(591,66498742336053757865033769),(595,9445881518899032973502),(597,1008923428680106070),(599,963886882651070610),(601,8191345281055680061597),(608,68725584134173),(618,68724644610077),(619,2150173130585465956269840052797468),(620,283744370790965268),(628,1126035161941205139),(640,1135036313747824796),(652,12913153249393756520478),(653,12913288357932669026334),(654,12913288357382577635358),(659,1008928926708973726),(660,1144037465621479582),(661,1144036915530088606),(688,6174711875),(689,14647192232167689969698),(692,1126035162142490787),(695,1126035162545143971),(697,110621361574204083538796590),(715,314468205850267247214774861862),(723,1071984270166769830),(725,8781690628810659405990),(728,69825901404230),(742,454903697760395272),(755,3837147969855493971989),(761,6510313551),(775,345764107577363285126937545641704565776449),(789,572025878663045180),(791,170161455769621087619225137270353478172678),(799,973059258368722765155406544962),(803,13503584176538450182190),(806,131407344877742),(807,139654017663150),(817,631424986976067842365201186864),(828,138003206545613),(846,8523849820),(847,409874299294556180),(858,563017030140862524),(859,69827377725499),(863,4612172464368527310908),(865,9482770507297128644734),(883,5213210687382430502809668093681798),(889,1153061708313116862),(890,109962438172777),(900,14351864145614343290884),(901,14352044320389790793794),(902,14499438098204019703812),(903,139105066270805),(904,1825580282690812405835944039596036),(905,14647012050793696116740),(906,14794586003383372529668),(907,14794766178158820032578),(908,14610172612439680614406),(909,15089733908562725355524),(910,15089787958356128956422),(913,3252489),(914,3350793),(915,21103604043870983892001767923449724934),(917,14351918195407746891782),(918,14462598659850004201478),(919,14757800630218742456338),(920,14794640053176776130566),(921,14499618279578013556770),(922,149741523498488979248837703033949887004678),(923,3219733),(924,3252501),(926,486445937112391697),(927,3252503),(929,3219739),(930,121509256011858),(932,1360493835177742709519972781489244339184042007),(933,1139548708125474840),(936,3350817),(938,3252519),(940,172880724428837816125735503593466799570984),(941,3219755),(944,3219773),(946,3350845),(948,2555776748051376657561661292544006),(949,3350847),(950,89070240825351),(952,3219781),(953,3252549),(954,3318085),(956,3252551),(957,3285319),(958,2679079),(960,1153060609606820053),(961,12961311744026088150877221391377154052),(962,14610298737421724516418),(963,69827176521790),(964,3187039),(965,15053020595190753755202),(966,68727664771149),(970,3187055),(971,14499618272979467206722),(974,89070240825423),(978,900808995714924616),(980,756693807639068712),(981,1144003375592931454),(982,2150187987981889525463080228667396),(983,1026909785281298532),(986,729668911339962396),(989,1035916984536039526),(990,963859390498111574),(991,864780198695960640),(995,954852191243370580),(999,837765198806908986),(1002,729666712316706840),(1004,1134996176338190460),(1007,14832099453),(1009,68727664713805),(1011,8117526748223073468548),(1029,1053962173800874068),(1032,1031445275444158665),(1044,15704899755),(1047,1148522371134759059),(1058,119688268314298360822988829),(1061,572025878931578965),(1071,837758600931737658),(1074,8560262138234951237701),(1083,549497985189953586),(1086,59380406698025),(1095,140200686084250),(1096,8191345281056015605917),(1097,140200686084266),(1099,130306423800013),(1101,990909030104408205),(1103,1126035162545299666),(1105,67103352950441143751065734),(1107,77077323026176458423263392),(1109,3286111874179291240596150509764612),(1111,1148547663124029610),(1113,35738289143849),(1122,68723839320105),(1124,12064467880474358890500),(1126,8302034752697527656605),(1128,125358017413317),(1130,53332488200209),(1132,1031445275377049801),(1134,35738154696721),(1156,4362584124),(1157,15436906601),(1158,8449599696438547857609),(1159,436899197472735261),(1160,53331481591837),(1161,51682885484566),(1162,53332152950815),(1163,57181517660207),(1164,47834259308569),(1165,6644285478),(1166,495453140528119846),(1167,495453140528119849),(1168,783720353205633156),(1169,8389140539),(1170,2150158270771006118228631549427716),(1171,105565935583377),(1172,139105067114622),(1173,77077212341178725563400278),(1174,193138594917351635189179219972),(1175,15302197395),(1176,436884902144081945),(1177,435803256211424786635689426985),(1178,37783433161279211506720818),(1179,563003286043754525),(1180,495453140527923222),(1181,1126004372997922973),(1182,193140408490553001469529890820),(1183,68725181472797),(1184,120960776315027),(1185,9076798002144061595846),(1186,495453140528414761),(1187,1139548160517644445),(1188,9076798002144061595798),(1189,4706091024657616154098538686439546),(1190,572010485164728352),(1191,140754468700286),(1192,10403119255),(1193,9076870067985375895718),(1194,1139545960823275707),(1195,436900846606229533),(1196,9076770979996407218326),(1197,140204713017537),(1198,1153060609606721693),(1199,1013428677710069917),(1200,21103989439366734926962461730285305886),(1201,2150158270771006118235229424582662),(1202,2190757759855970693670736626958342),(1203,69827176415291),(1204,1004422574141300882),(1205,105563384447016),(1206,10268180520),(1207,1157564200911634496),(1208,117108324352147),(1209,954858789118541908),(1210,7248584772),(1211,27204003916433218269806615),(1212,436895897662758932),(1213,9408839395470833500310),(1214,125355802558596),(1215,20604981281222445425494349635869868038),(1216,140754468954238),(1217,120960977666261),(1218,77380661420849020725108923),(1219,1148555356886491290),(1220,68726456713264),(1221,574469467638996418572978274436),(1222,6913040452),(1223,55530236706857),(1224,135802438246554),(1225,8449581680389965480000),(1226,68727664844860),(1227,69827377799228),(1228,8523368657784919367830),(1229,1153060609605869661),(1230,35737349390365),(1231,1062977070912282820),(1232,9224214298506116071558),(1233,563003285439717393),(1234,1148524020670529670),(1235,436896994557108244),(1236,124809335472341),(1237,90067187431813888415645708),(1238,7859218286896569565320),(1239,68726255484988),(1240,572024229395619902),(1241,842257801035653183),(1242,8301940143016331362440),(1243,1139529467410686109),(1244,77380661308241986201305238),(1245,9445881521098324631742),(1246,9408979025751650787518),(1247,1148522920890466438),(1248,1135030257842659389),(1249,12949965645805820968966),(1250,140754468831419),(1251,572016533284118608),(1252,8707908163813708046537),(1253,68725651243059),(1254,9076798002144061079635),(1255,8523309078),(1256,69825297104947),(1257,4685752250888431747114),(1258,468414498119122961),(1259,51682885672982),(1260,139653010940059),(1261,499958389490360388),(1262,35738288791561),(1263,382851052397142045),(1264,1126031311234359471),(1265,1144051760346538171),(1266,69827377856572),(1267,9408947493956786569403),(1268,486445940870610961),(1269,486445940870750225),(1270,7248601189),(1271,572013784035156030),(1272,8707921674611717644457),(1273,69823350931504),(1274,68727664902209),(1275,139102919499972),(1276,995382389537726610),(1277,140754468626603),(1278,56629748113416),(1279,57181517250601),(1280,56631627218985),(1281,563009334029361212),(1282,409607),(1283,56629009989673),(1284,1040457422434017446),(1285,436889300727308296),(1286,35738154917936),(1287,67627213717605),(1288,328785314464317460),(1289,55528558772236),(1290,53330676514833),(1291,3959808041),(1292,2535541384400568912238349092257798),(1293,8389607483),(1294,1024059),(1295,1067474071724490909),(1296,3837251568591855493145),(1297,4362567712),(1298,468429892758446153),(1299,468429892288544788),(1300,6980149346),(1301,843877),(1302,3726679198787327729689),(1303,436884899660742676),(1304,75323526217769),(1305,91816200634409),(1306,59380406493252),(1307,59380406591561),(1308,3579096243393221804052),(1309,292768064599203865),(1310,57181383336009),(1311,53332488560672),(1312,6778691657),(1313,35738154770464),(1314,40135395975193),(1315,4362559536),(1316,4362559529),(1317,436884902009765917),(1318,532539),(1319,6980165673),(1320,50583374045204),(1321,11207688242),(1322,4362559526),(1323,1947311891813782304172406491709446),(1324,53330676359197),(1325,554626153516774707917492453380),(1326,9335183021914914554013),(1327,563003286043729945),(1328,6510092317),(1329,35738087563289),(1330,436899746758762521),(1331,47832916967449),(1332,9076766473646993752159),(1333,468427692459982856),(1334,3837359656632179826713),(1335,193138595101796555179694358532),(1336,67626139820052),(1337,563003285440184340),(1338,255045572327589054522597621764),(1339,574474001664461016664517189785),(1340,9076870067984168173734),(1341,68725651284027),(1342,3837359656632314044433),(1343,120960709206217),(1344,1139529467276443805),(1345,1139528917520556189),(1346,139104999932013),(1347,1144000075715321917),(1348,572025878662881309),(1349,68725986779165),(1350,8265132254051312369816),(1351,628947897159993720095179522198),(1352,1148544912666878115),(1353,13745237680136),(1354,47830433693704),(1355,69827377741886),(1356,53332421566534),(1357,990894733097410707),(1358,16040419490),(1359,69827377725500),(1360,486445940870815792),(1361,1135036313747824852),(1362,47834460635158),(1363,67626139820100),(1364,563000536661000252),(1365,345765104640349376485311361597860127694945),(1366,77379849651506592546889888),(1367,495453136836763657),(1368,137451504222271),(1369,50583374045252),(1370,1153027618216861745),(1371,76773910849008106535108666),(1372,9224435015574619504751),(1373,121510733267131),(1374,495453140125294609),(1375,311984466277949303550063656966),(1376,65287639638473652488708129),(1377,8523395679932774949014),(1378,9445881518899972595902),(1379,1947304454500553425822304321011718),(1380,1582186419313723367543556622385158),(1381,900812291498090536),(1382,9076838540037124382759),(1383,8523427204579269591151),(1384,8781690636508180562086),(1385,3579091739247999885385),(1386,42208120887798320255441485148424986790),(1387,2576128491667288936085706539925510),(1388,1126028562656616602),(1389,75565907362117204925710482),(1390,130307900031163),(1391,69827377856604),(1392,1026926275203694633),(1393,112711620190370),(1394,68010268698602296885641361),(1395,563017030879158357),(1396,9408965512754617630815),(1397,172881389083373287971844189165302283747334),(1398,57181517193224),(1399,3837377677628094857224),(1400,463918593730748441),(1401,9740479889253112872969),(1402,53328394526728),(1403,51682885648409),(1404,51682885672985),(1405,8781695141208057897161),(1406,77380661308244735987212448),(1407,563000536660934676),(1408,495453140528439334),(1409,138003475005653),(1410,1026943871617933408),(1411,1148547113166889158),(1412,97318457376927),(1413,57181383295024),(1414,102265050898493),(1415,59380607877185),(1416,3763523139640452431888),(1417,57177356394504),(1418,57177759096840),(1419,17281546136573469107855005553361223684),(1420,59380607877161),(1421,414377899861377029),(1422,193138594917351632440735694852),(1423,12961311744026692613809543955792052228),(1424,14757827656764711682078),(1425,122602056810528),(1426,436889300727308313),(1427,1053962173263609884),(1428,1053962173263855674),(1429,436884902009765913),(1430,46734680629268),(1431,314460346467205027742626217988),(1432,35738289135657),(1433,3837138962656037904405),(1434,609136323096524590582773129382),(1435,262472608100405034160608231430),(1436,9076870068535266271430),(1437,3837138962655903686677),(1438,69825901060137),(1439,34088216289321),(1440,1053962173263904832),(1441,50583239335955),(1442,57177356312581),(1443,57177356247048),(1444,486421747856547857),(1445,46730989215763),(1446,1582191371074175674986433171587076),(1447,71939609662749817773015190),(1448,436871705521192977),(1449,2576128492272046993798200480104454),(1450,137455463973027),(1451,218259903807559),(1452,30830265051100522454581254),(1453,69827176489022),(1454,609136625549371887290956718128),(1455,172881389083390622154782520503118493630470),(1456,131398888128560),(1457,123314344747336099095494722),(1458,5111731781229111957351340865732649),(1459,11678318759),(1460,74357498236005667501834407),(1461,69825498636347),(1462,76775866397583089350754502),(1463,69825901084731),(1464,572010484828979259),(1465,436895898602283033),(1466,1008892082800304153),(1467,64684394240809448168235036),(1468,809651172555750666624796065798),(1469,8560194582591139020881),(1470,1677885447),(1471,436896998315237401),(1472,53330676514841),(1473,409874300838060052),(1474,292766964349345809),(1475,139103993372892),(1476,4990062092083231185158362884341801),(1477,124801818361957),(1478,1062976521022054601),(1479,69822948040727),(1480,572015983528288304),(1481,38387453524888384321339440),(1482,53332421550100),(1483,59380809400421),(1484,7181500517),(1485,69827176489054),(1486,1053962173263708200),(1487,14610312254268725903426),(1488,9076843046387409870887),(1489,2147688455),(1490,8389492795),(1491,7971237063815741353522026153918470),(1492,69827176153135),(1493,8523309103),(1494,74356870898046587466571838),(1495,628911625031406149845175746576),(1496,69825498406943),(1497,8187830331),(1498,8523825231),(1499,60480388137001),(1500,69827175915551),(1501,136127071398036826470888273034426607255556),(1502,572010485097603098),(1503,52232909922324),(1504,572024230066503727),(1505,292766965087723561),(1506,1040457422434017448),(1507,436899747496984607),(1508,5704802324),(1509,105784551419031454325391380),(1510,50583642480708),(1511,4686022491055531089961),(1512,25088088728324772628398084),(1513,468414496642506777),(1514,3221561352),(1515,137490194849705988063745914463916193415174),(1516,168797668211071234014984479319514989953044),(1517,46734747738132),(1518,61029875048489),(1519,53332622876749),(1520,60480119676976),(1521,468400752277266437),(1522,67076786659347),(1523,17594266624020),(1524,2190757757739575665019350268755984),(1525,6510207008),(1526,571991241563529242),(1527,6571802793738510381642197017845764),(1528,141304291655745),(1529,35738288988192),(1530,9224480011433349791876),(1531,53331616079897),(1532,18445188599786478742658567536663199750),(1533,14905536726140376105006),(1534,2576168109073202752659174725910534),(1535,6979969072),(1536,8523427204579470934178),(1537,141295767789633),(1538,572010485097603104),(1539,292768064666329113),(1540,57177356312593),(1541,307041169819196846699693965332),(1542,31434395815928970195705864),(1543,69823350923305),(1544,14462819353826145992710),(1545,436884902144073757),(1546,4371118938472869612743619052082851554646867972),(1547,35737349365785),(1548,9887945731261939687428),(1549,468400752277266449),(1550,184663529318678545),(1551,1139548708125802560),(1552,980472087565787576298069237766),(1553,386269332112014665571836854288),(1554,2048768509300306193827614299308036),(1555,3837386689776091447334),(1556,486447590608248900),(1557,906210193831394396113295769646),(1558,549500184615862322),(1559,53332488216599),(1560,3984965149814021595204),(1561,131402915176610),(1562,68726456885346),(1563,20771013044145257318815126102156230662),(1564,572024230268117079),(1565,77078097811945552831226054),(1566,47832916869145),(1567,1769950940862922756),(1568,6913040425),(1569,262469585527588075253608267780),(1570,69826370846771),(1571,184665178854596613),(1572,38387158345452511361040446),(1573,38387305919409498479984711),(1574,1135009369202589819),(1575,15704875175),(1576,1126004372997906579),(1577,215510050996295),(1578,53330676514847),(1579,9335178527112722817234),(1580,65289927305007552445276183),(1581,9076838541686392299686),(1582,40136536825881),(1583,102265923977274),(1584,56631627358249),(1585,572017632325853267),(1586,77380661402825826055708865),(1587,436884902143983641),(1588,140754468692181),(1589,495449290224042025),(1590,2150175607069896720337866078683142),(1591,51682885484569),(1592,972894631594893445),(1593,69826371108955),(1594,1139531116745236690),(1595,1126035162545316050),(1596,4058752127208035762198),(1597,999917878962077719),(1598,3837377674879584247878),(1599,2576170576490284032236265043787782),(1600,21103583761458660083450233115375697926),(1601,51682885673030),(1602,53332622778400),(1603,68723839320112),(1604,563009334029361244),(1605,572016533216960585),(1606,314470320990737138909272211462),(1607,8389484604),(1608,130857454854279),(1609,120960574963781),(1610,139654017663147),(1611,193138595286318047908881178633),(1612,436884902009708561),(1613,17614238560734473457059873700251566086),(1614,53332622934089),(1615,68725987041340),(1616,17614096561584326929975633642000613382),(1617,14499438100403311394820),(1618,382819713698390024),(1619,118780098020886115820675078),(1620,973046562987099060803037364230),(1621,463918596079820825),(1622,47833453846550),(1623,140204578537530),(1624,563003286044188704),(1625,97927603565737536196747268),(1626,77380661308242536896708760),(1627,117112081981509),(1628,14462814860124271362078),(1629,463922444504735766),(1630,53332622319625),(1631,11953940565911115702281),(1632,59380607361033),(1633,1062977070777917636),(1634,720662262378004612),(1635,869290396399935622),(1636,12483108922),(1637,130299108040802),(1638,572010485097562141),(1639,140754467790941),(1640,572010485097168925),(1641,59380608049203),(1642,3984965149813551693844),(1643,563009333223923732),(1644,4501284809600976265242),(1645,628950013591906851331667361990),(1646,69827176415297),(1647,572013784035156041),(1648,572025878662840349),(1649,562997787881611284),(1650,9445881518899301408958),(1651,990909029500354713),(1652,563017030006693948),(1653,970583378695953346030236467206),(1654,8389451877),(1655,130303806234786),(1656,619044375480408390172878618756),(1657,8523669563),(1658,126456722931761),(1659,116561118134321),(1660,117660629778481),(1661,69827377799233),(1662,139100973129882),(1663,1008899232512139360),(1664,562996688168656921),(1665,77078245480477031539237026),(1666,1058469072567173276),(1667,139649319321726),(1668,8523849788),(1669,8412688192243150422148),(1670,121504424362044),(1671,116009819324550),(1672,633902378359595186578265948374),(1673,69827377872990),(1674,628947897159989213746773057686),(1675,963840145755758654),(1676,436900845800628241),(1677,436899746289295377),(1678,68916889244808478203641988),(1679,1153060608667132061),(1680,68727664844892),(1681,69827377799260),(1682,1153060609606901989),(1683,60480119676975),(1684,60480387555345),(1685,495452589698654230),(1686,1144042962843959422),(1687,866596112242180292797012377630),(1688,68726725173308),(1689,1031443076219551945),(1690,57178967056422),(1691,56629211242534),(1692,76773689357481981665902718),(1693,990912327095394444),(1694,572013783833624617),(1695,328785314934104086),(1696,563009333559402556),(1697,1144039656389091391),(1698,69827377725505),(1699,21104030009138004581916154997170749446),(1700,8302025727902194278547),(1701,121504558719084),(1702,633902378248878685642005397662),(1703,120409275457693),(1704,1126029112412430511),(1705,129205569806511),(1706,184665178586136593),(1707,436871705521209361),(1708,69827176415279),(1709,3984965149813551734804),(1710,486444290798067732),(1711,74357424408490929508909206),(1712,21103725760616665366375855197088481352),(1713,55531042054185),(1714,15090098717725802151940),(1715,636367678935053050149547999273),(1716,572017082570080347),(1717,21103746050454513495280406079224356870),(1718,2576128492272046993798200681635846),(1719,468429892288192517),(1720,8523309094),(1721,990904078744895620),(1722,140754468946125),(1723,968391031631978653),(1724,68726456885316),(1725,125357748199465),(1726,436900847075696665),(1727,1026930677478400073),(1728,572025878663061566),(1729,1008898681950707761),(1730,1153060607123480733),(1732,172879561192059940947538019169839234752516),(1733,807168341448950607077274099729),(1734,515036254982392440547541647401),(1735,47834460635161),(1736,110621361574202983892459559),(1737,1026937274548166740),(1738,334877232196516829649340327827948380143762),(1739,563005484463104005),(1740,60480388079689),(1741,9335106465120168443968),(1742,283744370790965256),(1743,76473192162263870943240276),(1744,9372085521654668328988),(1745,2550341651),(1746,436884902143926301),(1747,17614096554156082120668578286475132934),(1748,124807120502938),(1749,486445941139349577),(1750,9335047913369357680668),(1751,31435871780660140518457367),(1752,1153060607123234942),(1753,1108004270019068039),(1754,2109623164542386594285947847835656),(1755,56629009915926),(1756,1012664271464551554390421651462),(1757,105007723020336),(1758,609138438938069845619039060134),(1759,12886147113),(1760,9224425983633735925922),(1761,70730204146716229030150216),(1762,53330676506653),(1763,69827377766429),(1764,990910679573143685),(1765,125908377297030),(1766,14647039066893768007684),(1767,139104060407995),(1768,572013783833829398),(1769,10201079849),(1770,6979657766),(1771,17946687553875460726384992395917836292),(1772,139104999022685),(1773,9408979025750845300893),(1774,1053968771273293926),(1775,8634058123378244501636),(1776,1053968221517553861),(1777,1053965472738410592),(1778,1126035161941205205),(1779,1053962173935091798),(1780,9372085528807870210174),(1781,76473081517829325820862550),(1782,1053963823134769180),(1783,15302459497),(1784,76473192175779618567659616),(1785,9408947492308324499622),(1786,74357719614951700580343974),(1787,77078097856989795576258726),(1788,43985364631620),(1789,9335083946572275925189),(1790,495449290224181289),(1791,1139529467276329117),(1792,1053967671761666148),(1793,117659086766166),(1794,4362567727),(1795,1053962173263577112),(1796,1139528917520195737),(1797,2109623164542644871220977918410760),(1798,130299107868713),(1799,140204578537635),(1800,1139523416405287057),(1801,76473192162267170082062360),(1802,968376734759174291),(1803,1153061159564075195),(1804,1139545961427427538),(1805,436900847075991583),(1806,414377900465790981),(1807,76776124724059364455612608),(1808,14361993223),(1810,572010484829167686),(1811,973052910991620419142946406432),(1812,119686534126683053747314694),(1813,563003285440004155),(1814,8264979084378001383465),(1815,8412724173755464286273),(1816,9297996752507615322153),(1817,2535494342074613157971241952583686),(1818,9298023774103567597597),(1819,125906967478336),(1820,1139531112986681498),(1821,2576106206328398073581628278775814),(1822,9372085537604164616384),(1823,6308945927),(1824,76776124651994073097543806),(1825,1947304454500553425822304320954374),(1826,117656267792451),(1827,3837359668175709741073),(1828,3579091739246523310141),(1829,1643068315886424186586741948481542),(1830,21103969127245965758816601282386788358),(1831,105007723020329),(1832,1135024759613431869),(1833,3579096243395906486332),(1834,125909114962016),(1835,69825901346878),(1836,116559575138388),(1837,105564458860608),(1838,123156644905056),(1839,47833453600787),(1840,9372085537604164386909),(1841,626472017339677376578321612828),(1842,436900844190040081),(1843,35736879628317),(1844,572025878663045185),(1845,68726389776425),(1846,468427693869047825),(1847,9372085523310244790459),(1848,31435650401695414199042065),(1849,423386199232077855),(1850,9224444023324234522794),(1851,4685968447862754492454),(1852,436895897998327837),(1853,118761551708293),(1854,1026939476592181448),(1855,345768926698197232929273480398384718364804),(1856,567041523954321608597580521512),(1858,524937356227361969798564552744),(1859,38387195238940107681898520),(1860,76473782453511249480818761),(1861,1159755820419104635621332376426052761833062406),(1862,11601829022554560558192525291532183561423452184582),(1863,125905356865576),(1864,855786744074911891),(1865,314466089639697030466507186182),(1869,7379535338601292742697),(1870,138550947881021),(1871,609136323207223061177001377958),(1872,31435797989184644233896006),(1873,118780356360886934441082884),(1874,468429893161099269),(1875,16783471050989500496062733698738618374),(1876,7822257202967391748137),(1877,68916151253379611076575273),(1878,74357461319994574344863855),(1880,1044962120431427623),(1881,1764762774113387491315339862605828),(1882,137489364122790771045679221822815897583622),(1883,76473782453542039564976260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482532,get4 s2482532 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482532 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5c34c8bdf0f2d 0x39926c3c50d1362 0x38dc5704e23814a 0x32f47118e91040a) (w 0xba4147885b16b2 0x1ddc6c382cb05c6 0x275c71280f106d2 0x122c44083750a1a)) (q (w 0x1f44420887f08ca 0x161c307887b10ea 0x3a2a232c1111556 0x247c14281690c8a) (w 0x7c45038d3d1b6e 0x19fc68a460f85b2 0x2b1c187491f82a2 0x1b2a555c16903fe))) (q (q (w 0x2b3a570c6a70afe 0x1a6c6b886df03ca 0x2b3e2f08ae110d6 0x5a4139804d14b5) (w 0x80c5ee8283050a 0x79414882970402 0x18c423a86810b5a 0x1a3c54b86df0a0a)) (q (w 0x175416c8acf11f2 0x2b3e34488511172 0x2b864aa8b3110d5 0x3456428888305b2) (w 0x34546c189c10615 0x1c1456784630b3a 0x183c47b868905b2 0x220c22888b90baa)))) (q (q (q (w 0x122c46587ed10a2 0x16a46c18a328b3b 0x1b32567c8510aca 0xcec21e84b5123e) (w 0x220c3828acf11ea 0x214445c85d511c2 0x2ce423a491f8d12 0x2a5c36f85050c62)) (q (w 0x2eb448f88f90d1e 0x15542bc491f8d12 0x2aac66e4acf92aa 0x1a6c50b89cf1ae2) (w 0xe0c4ea8acf10d6 0xb643f688cb0676 0x159457049d58baa 0xb6447089d511ea))) (q (q (w 0x6a4eac8b91106 0x21ac70a81cb03c2 0x15942d281e51ae2 0x1b7c3188e2f0d12) (w 0x118c4ea88f90d1e 0xb642ce891f06c6 0x183c47b8689026a 0x220c22888b90baa)) (q (w 0x122c46587ed10a2 0x36dc48d84568b3b 0x115e0f885bf1a7a 0x8046f181e51be9) (w 0x385c3668d7509ce 0x1554756491f8d4e 0x35c433a86df03ca 0x247c43582810d36))))) (q (q (q (q (w 0x181c6698eb4923f 0x19dc36686cb096a 0x4d43f6889d123e 0xb6422b88f7083a) (w 0x2aae0538ac693ab 0x16a2570ce1f1bc5 0x360c48f4b3996d2 0x214444182d90e0a)) (q (w 0x17941a08ad6923f 0x15e413982610dbe 0x246c100866d19a6 0x38e2130c2d90522) (w 0x107448f4b698256 0x220c16c845711ee 0x139c570491f90a2 0x2742570ce3d09f6))) (q (q (w 0x98616c829104c2 0x2acc5d6c3cf0af5 0x1c144ea4d158682 0x19dc57088f504ea) (w 0x23ac4288883123e 0x23e248fc0ff0902 0xb6448f89d5918a 0x4442ce88511106)) (q (w 0x3fc23288e10226 0x119623288510ba2 0x3a8c39f800101e5 0x346c617872d0e32) (w 0x1c5439d80dc8003 0x31fc29986e08b3b 0xe040ff8401061e 0x346c6178b110706)))) (q (q (q (w 0x232646483688e7f 0x337248fc9ef1891 0x3dc70a49ef8d1e 0x361e07089129b07) (w 0x37d629c8e4b0a6d 0xd7270ace6f1111 0x1c144ae402f805e 0x2976243811314ba)) (q (w 0x1a9470bcde10899 0x38e65c38e2f8cfe 0x23c252eca5d08c9 0xb6423d8e4b918a) (w 0x360446b8e3a9ccb 0x143416c8d171c7e 0x27ba732c47b1cca 0x27be42788570a1a))) (q (q (w 0x119423d8a5d1cca 0x39b45cc89629ccb 0x4447488e37110a 0xbac26484b910b6) (w 0x356472682cb05c6 0x2974444868f1b02 0x220443c850d0baa 0x21ec43a87d11082)) (q (w 0x11ec09a80ff1cca 0x2752232c465090e 0x214444182d914ba 0x1c146ba446588ca) (w 0x255421789d589fe 0x20dc3538e3d0aca 0xb645988d631046 0x20ac41c86891062)))))) (q (q (q (q (q (w 0x1754307848114bb 0x3fc3e2882d1056 0xe414b4e658902 0x36947324e6d806e) (w 0x36944194e6585b2 0x399623282d91cca 0x39be0cc82d917e5 0x122c1ba891f1062)) (q (w 0x119416c8e6508a2 0x399616c88c4923f 0x119448f8e6f1076 0x36e60c68db8923f) (w 0xb64737c2c10619 0x2084745c1991d07 0x21e248fc465123e 0x323274ac87f1cf2))) (q (q (w 0x31ac3338e978c3a 0x3a663e8887504d6 0x21e42ea8c9d0a12 0x65c0c38c9d0a66) (w 0x209426388791d2a 0x61c7594e9590fe 0x274421f8027032e 0x143420e8ab30a72)) (q (w 0x21ec74a84811102 0x21fc41284c710ea 0x20942638c9c9d47 0x39e44124ead90fe) (w 0x14cc74c4e7990fe 0x3ab42848e79032e 0x3a8c17588250baa 0x2ef431f86dc8a67)))) (q (q (q (w 0x4dc63f8c1116b2 0x14dc21f83c3032e 0x10745598e250a72 0x21e424088810a1a) (w 0x3a8c17582e90a66 0x131c3e8887510f6 0x247c420887f104a 0xb04185453388ca)) (q (w 0x654187463f84ce 0x18fc41a491f84e6 0x220c42882d908ca 0x3a4c41945338a66) (w 0x20843e2882d104e 0x11ec2328a591c4b 0x8ec63f4e798a66 0x24541878d19076e))) (q (q (w 0x66466e866d0522 0x213c423850d05b2 0x39e442488430f92 0x121c23d84651c4a) (w 0x132c63f4e258a66 0x32740788291048e 0x244c4d889d10dc6 0x327273cc50d1a32)) (q (w 0x38f42868e93896a 0x216c71a88810d4e 0x220443c8e7905c6 0x21ec43a87d1104a) (w 0x11ec24384651c4a 0x138c6f845338a66 0x389616c863e9be3 0x14cc42888351106))))) (q (q (q (q (w 0x1a34730446588ca 0x39e66dc8bf28a67 0x2b0c4cc89d902fd 0x14143188dbc82ff) (w 0x79433689d10dbe 0x36f634482970526 0xa42566cacd0521 0x14cc64e4e99848e)) (q (w 0x7843dd453399ba 0x11b407b8ea383b2 0xdc445e85330a0a 0x3ab607f84511d0e) (w 0xcb4197804115a9 0x360c4aa81d903c2 0x387256ac5650d12 0x1cb41498c3f0ce6))) (q (q (w 0x38767368d1b0002 0xc3c13981ff1c15 0x38720ffc5310a5e 0x7b40f481ff0ac2) (w 0x14cc1f985111a6a 0x3a6c74382d90baa 0xb6407f8ead15aa 0x360c751427388a2)) (q (w 0x14cc598886e8a67 0xb642328273178a 0x9ce07f84511d0e 0x2f740f48e610001) (w 0x1b8c148829307ea 0x616c8e6d13a2 0x80429881ed1c39 0xfcc133824d061e)))) (q (q (q (w 0x14ce2888d7b05b2 0x14cc1928ea11141 0x114407f86a70002 0xb6475540019af6) (w 0x7a40ff8e1c8a67 0x14ca705c3f303da 0x3fc75340018002 0x39b400088bb1162)) (q (w 0x3a9c47e400185b2 0xfd4070817f0a67 0x3a1c4e886e30526 0xdd416c8e6d08a2) (w 0x3a6e0708dbc9c3b 0xfcc299836d02fe 0x114474386a71c3a 0xdd416c8e6d01fe))) (q (q (w 0xdb453c89989c3b 0x21bc0f280e10d12 0x1a6c14882930c62 0xb6466e89d10dc6) (w 0xb64736853294f3 0x2b0a299c4511d0e 0x14cc750c36d1d36 0x387453c850507e6)) (q (w 0x1194139800106ea 0x3fc2288e8705b2 0x78446287d88003 0x3372139cd8303b2) (w 0x14ce16c8a97189a 0x21bc315c2b90c55 0x15847054c4d9206 0x34d4705c1ed03fe))))))) (q (q (q (q (q (q (w 0x144474382d90baa 0x22fc31588609a6b 0x3fc13985331a6a 0x3a82315c45105b2) (w 0x18ac53c8c4d0a0a 0x114474382d904e6 0x5fc5b2462b81fe 0x240c346829301c2)) (q (w 0xb6454b8cdd13a2 0x1cc253cc4511d0e 0x1d041b18a7d17ba 0x38436f80f308da) (w 0xa4414b866d050a 0xb6473684511c16 0x3ce28883f30a0a 0x3cc45f884b1175))) (q (q (w 0x3ce2288e871af6 0x3a84481884b11f9 0xb6453c850501e6 0x18ac07f84511d0e) (w 0x141475080f28e83 0x18ac3a08533189a 0x119407f8e870002 0x3aa2000c45105b2)) (q (w 0x3a1c47240f395aa 0x22d474986ce8a67 0x3842bb817f0c0e 0x274437082930cd2) (w 0x31fc43b462b8d4e 0x7fc39f833716a6 0x144416c829103da 0x15e42f2833e8e7f)))) (q (q (q (w 0xa0c1428cd30dbe 0x1cfa3a0c66d0ce2 0x38468d846f0836 0xa4414981ed03fe) (w 0x141422882d90e82 0x3a8445a85110a12 0x1f9416c862b0a0a 0x1a242c388c3112a)) (q (w 0x106c53e873e83ff 0x11b423788b506c6 0x1b8407085051586 0x219c140869b139e) (w 0x3cc6c988e303fe 0x22543f282d908ca 0x14cc34485871186 0x239a079c0ff08a2))) (q (q (w 0x600080f31cca 0x38423683630b31 0x16d40f88db701e7 0x36e43c541ff8aae) (w 0x14dc29c843d0786 0xa4471e8247096a 0x1a3433586970d32 0xb6437089d10dc6)) (q (w 0x20fc08b8bec88df 0x3dc6c180cd1d02 0x14ce74782d90862 0x18ae42385c90eb1) (w 0x38431c885502fe 0x1a3434d8293107e 0xb6437089d10dc6 0x358239fc8431092))))) (q (q (q (q (w 0xc3a36ac6970daa 0x1d660d0874184da 0xcec1a086d516b5 0x1b562ab85b3131a) (w 0x1b5442a8ea10c55 0x14cc429873f0a0a 0x210c42482d908ca 0x11ba000c001109a)) (q (w 0xb6473686e307ea 0x49c73f8c5088df 0xc3c43481810d4e 0x7843de82671662) (w 0x345c237850d03b2 0xfd471d453385b2 0x39e45b1462b8dc6 0x23b42e58ea51b12))) (q (q (w 0xa441fa81ed0c56 0x1b8c334866b0d2e 0x39b468b86e113a2 0x3a3475346d585b2) (w 0xfcc16c8e6d1a2e 0x1b5428688ed0b96 0x14ce00080ff0a66 0x22544618e3b11bd)) (q (w 0x416c85330fca 0x2a5c31588f08a67 0x18ae16c8e6d1a2e 0xb64315850d1c95) (w 0x14ce00085330c57 0x31243468e6115a5 0x143474289ef19ba 0x4299884d109e)))) (q (q (q (w 0x2f1452e400185b2 0x20842288e871072 0x20aa299c00101fe 0x3840bf86d59ac6) (w 0x1a3434d82931046 0x20e416c8cdd13a2 0x141475086d48e7f 0x20e429988370e7e)) (q (w 0xb6407f84511d0e 0x119400088211062 0x20cc286846e8a67 0x441888270a66) (w 0x11bc462883a88df 0x616c80011042 0x2237cc450521 0x30bc6fa40019d16))) (q (q (w 0xa4c0f68e3d096a 0x2744444868d0522 0x1f4443d8a970dc2 0x216c59e88868a67) (w 0x3dc6c188a31332 0x38dc39fc7d30862 0x212e282850d1102 0x14ce41280ff0a66)) (q (w 0x5fc43bcd6310f1 0x34f4443868d1102 0x216c4e8829301c2 0x5fe43f86e10d36) (w 0x3c438d8b631be9 0x7b40f4817f01de 0x1a5c14882931d4a 0x21ec37089d10cd2)))))) (q (q (q (q (q (w 0x172c43f87d110ea 0x221c750887682ff 0x1414286888103fe 0x3fc299888502fe) (w 0x131470a417f90fe 0x212c6fa41ff896a 0x1f4443d80ff03fe 0xba4175882510fe)) (q (w 0x21040bf82e310b6 0x2c02299c00108ca 0x1c144fd484b83e2 0x222243bc6a7055a) (w 0xdb4235887707ee 0x21e442588870d12 0x1b6c36c8881144a 0x7fc6fa85050a1a))) (q (q (w 0x216c29988850b96 0xb2c17182eb05d2 0x21ec23280ff02fe 0x443f88410fa2) (w 0x10f40f68ca082ff 0x1a641488197030e 0x14e429b866b0d2e 0x7fe26386e113a2)) (q (w 0x16fc6db891b01e5 0x3a8474a40f383e2 0x143444080f3110e 0x21d443d81ff0a0a) (w 0x7fe43f81350fa2 0xabc71e84a913a9 0xb2c09a8e350d4e 0x7fe0ff82e310b6)))) (q (q (q (w 0x166c49c836318f5 0x5fa1fbc1f10b7e 0x1194000884103fe 0x5fe3068b368003) (w 0x32320ffc1770261 0x14ce37186e10d32 0x1b666468c7f0dbd 0x2a7a43bc6391ced)) (q (w 0x33724eac449096a 0x1a3c16c8a9f1ca6 0xb6422b8e8694bb 0x20e43448e6294f3) (w 0x3fc53c863f136e 0x2b4e000846505b2 0x39ba56ac08905fd 0x26dc4108b018332))) (q (q (w 0x42328ad305b2 0x275616189d495a7 0xb6413988c51c61 0x23f467d890284e7) (w 0x26641b68e9a9663 0xb6473e8b3116cb 0x9cc07f8a790852 0x20ec1618a5c84e7)) (q (w 0x28fc45f427384e6 0xb94251846b06da 0x112c25a850107be 0x2a2448186890892) (w 0x29e413981350332 0x4232842901fe 0x275442b427395a6 0x11942148ad304e6))))) (q (q (q (q (w 0x36945bb42738002 0x27563828d848a03 0x20cc41688271c75 0x38f24eac9d50c7e) (w 0x297654084f90cfe 0x119473689d50a02 0x140616c82730002 0x1b8c29d8247166d)) (q (w 0x1a5c34c8291122a 0x143416c8cdd0cda 0x213c52e88210332 0x119428088430f92) (w 0x27ba280c2730002 0x9ce13985010c56 0x7fe15681ff0561 0x38dc4438ea11cf9))) (q (q (w 0x2a5c282873f01e6 0x87449040f38852 0x360c35782ad0062 0x3cc16582e310b6) (w 0x112c27b84e51682 0x21043e984290892 0xc44be40f39112 0x113c62882ad1c6e)) (q (w 0xb8c25a885b1606 0x14346c08e4d0596 0x222434780f31102 0x119407f813514ba) (w 0x9cc3e8887b0002 0x3dc29488a281e7 0x1f4c4c98e3701ea 0x263444340f58852)))) (q (q (q (w 0x22146858b650a03 0x112c199803101ea 0x10a422484e30852 0x221c56188a28c57) (w 0x1b8450380e10a0a 0x216c34d8281139e 0x18ae21487d30c56 0x25f239fcc590dc1)) (q (w 0x216c156803101ea 0x1a8c31582cb05c6 0x112c27184f51682 0x210423284290892) (w 0x2b3207ac00104e6 0x2744371888706c6 0x106c340845708b2 0x2cdc29b462b8cf6))) (q (q (w 0x1a6414884b503da 0x274422480f10d2e 0x21d431589131362 0x452315c50d0fa2) (w 0xcbc098802b02de 0x169a4bec42b085a 0xd442c0868b06de 0x18040f181d112aa)) (q (w 0xc45a085ff043a 0x112422584e309ea 0xab406381cd12fa 0xb8c42d86a719fa) (w 0x3d4440862b0596 0x21043e9800108ca 0x2092000c0f304e6 0x108c25040f59c6a)))))))) (q (q (q (q (q (q (q (w 0x3cc00080f48c57 0x143464e400184e6 0x3d6199857a81e7 0x9ce2e08365184d) (w 0xb642df84570c1d 0x18fc570883488af 0x1706441885105b2 0x11a607084691b79)) (q (w 0x183e1338ac1061d 0xaba234c2d908d2 0x32407e80c702f6 0xb64607860f10d6) (w 0x170458284690cfe 0x220c22b88f708ca 0x3fc46587ed10a2 0x2b8207ec0010cfe))) (q (q (w 0x303c41a886b0d4e 0x214416c88830c7e 0x316466e44699106 0x21aa2e0c69b139e) (w 0x22e419d85c1159e 0xb643f78b650d12 0x2b5c6c345c19106 0x7b402289dd022a)) (q (w 0x98468a82070302 0x22741338b99061e 0x170447582d90fda 0x3f423488f5160a) (w 0x238422b88f708ca 0x232c3f688511106 0x214207ec00101fe 0x3f4130c8f91cca)))) (q (q (q (w 0x21aa07ec0011106 0x18fc60788351b0a 0x214416c88830e0a 0x984000888301fa) (w 0xa74000c0011106 0xfd41f986e281fb 0x115e054853c84c3 0x386a232c1a1061e)) (q (w 0x101c58744698a22 0x31fa2e0c5c50c2e 0x10ac63a460f848e 0x25f63bb83688fdf) (w 0x30aa4c9c0531259 0x25f455249d58f62 0x27be0f88d3692fb 0x34b416084e71079))) (q (q (w 0x2ac45eb4a078c4e 0x1ff42fd82b510e6 0x21ca52ec70f11b6 0x66415b8bf31366) (w 0x34b427384a9107a 0x101c503890114ba 0x1b2c6ba86070cce 0x9d42e887050d9a)) (q (w 0x23ec38786b301fe 0x3a22503c0fd1116 0x172c3878a25096a 0x281c4744a5d81fa) (w 0x387c6964a0781fa 0x1c3c71e84e709f6 0x1c7c5794a7991d2 0x314439581cd0f56))))) (q (q (q (q (w 0x21cc16582d5055a 0x99c506830b040e 0x29742e588db0ffa 0x1c3c07f8a791202) (w 0x23a45038c551932 0x281e07e88fb1116 0x281c52eca591079 0x281e07e888b11f6)) (q (w 0x112a53cc7051b61 0x2972540c3511b96 0x23ec42c8a0714f2 0x281e14e80fd1116) (w 0x31546478da71935 0x1ac43578e1694bb 0x97452e4a798cfe 0x1a4434986251936))) (q (q (w 0x22b43fe86bd0d82 0x241c16188fb11b6 0x297607e888b140e 0x216464782671935) (w 0x236c45687fd053a 0x297426484b90586 0x23ec4458a07120e 0x392437040fd81fa)) (q (w 0x2eb2503c6990a12 0x14243704a5d8796 0x1a5c6054a898d32 0x1c8402d4ac18cd6) (w 0x15642fa4acd8e1a 0x156663f8963191a 0x14f22fac5111919 0x1112567c4c3080a)))) (q (q (q (w 0x2aec27f4ad38682 0x2e4a570c6cd1aea 0x1240874af384ca 0x2d9665e810c9663) (w 0x1b825bbcc8f1b4d 0x1b322fac6df0bea 0x1c943c94bad8d4e 0x2f5e31486ce8e4b)) (q (w 0x2cda5f6c6191919 0x199c1238635140e 0x9d41008b930616 0x200a503c4690ba2) (w 0x35a474b4c2783ba 0x174413a8a071726 0x11a43e08809184e 0x32345794b9388ca))) (q (q (w 0xd04299850916a6 0x170c21c8b99087a 0x1f044048b931032 0x2bea234c46508d2) (w 0x20342b288030bb6 0xf3419a8819140e 0x2054318881b0682 0x107436f8b5b0bea)) (q (w 0x2e5421f84450cd6 0x1f04404846508d2 0x12a456e8e0688cb 0x33f436586cd1aea) (w 0xb2c16988050d4e 0x1a343ac85f488d3 0x12d426184b70d9a 0x2024382846908ca)))))) (q (q (q (q (q (w 0x119607e88170f82 0x11a60ea81db0fa9 0x17322fac4e71121 0x9bc18745cd84ce) (w 0x1194503c19f1123 0x2e4e35382ac95e7 0x1aa579c2d915e5 0x30fc10b401f803e)) (q (w 0x309c3368cea984f 0x29c2615c261042e 0x2f540838bd997b2 0x1b8433586970d32) (w 0x312616c889097ab 0xa0c36f824714b5 0x40414982970cda 0x1b8a626c0d901a2))) (q (q (w 0x2b041488bdb0c1e 0x302a307c66d0cd6 0x91c32182910ce6 0x183c36f86e112fe) (w 0x66c0c48c4d0c1f 0x232c35982d91892 0x2bcc23287ed113a 0x190c0c88e828c87)) (q (w 0x7b464b446588ca 0x2bce27d8bd68c87 0x319a5ebce691039 0x83c1564c0b84ce) (w 0x281c5eb4c498466 0x2f5e07e846505b2 0x2f5a598c0d91661 0x1b7a5ebc6d30602)))) (q (q (q (w 0x23e25d0cd711742 0x66c396446588ca 0x9740c48b76989b 0x133c25e8c87061a) (w 0x1fb446582c3153e 0xc0407e8817113a 0x119416c8bd70da6 0x11965eb83010da6)) (q (w 0x2f5e2ab85b50aed 0xab262cc1dd1d1d 0x215c3d486a7039a 0xef43578ada98eb) (w 0x31ee25e86bc95b7 0x328619283290b29 0x1f62685c2c31a11 0x9bc5f04d1783aa))) (q (q (w 0xd401c82049a37 0x13c02a8a569a6b 0x34de3d3851894af 0x358619183290ae9) (w 0x85a6bdc1c503ed 0x6246104d878ce2 0x36262798bac9843 0x189c26f82c1164d)) (q (w 0x364e36586cd1aea 0x369600b800f1b85 0x364e3538d891b25 0x18b42fd892f03fd) (w 0x164392840e9b4f 0x31360c48c4c8e4b 0x246c3cb875303ed 0x36f62ba8c290ab6))))) (q (q (q (q (w 0x1ae26e1c2c113e5 0x390a30fc4cf0c3e 0xf642814dcb806a 0x14642a68551092a) (w 0x1c7447887a708fe 0x4fc0a1891f14a2 0x1fe42968437026a 0x4fe282818111ae)) (q (w 0x81a0a1c4b51565 0x18f409f85039b96 0x14b436f86e11772 0xc2c40e88d708ca) (w 0x4fe2e88275061e 0x81c0f6815b1b95 0x19b416082910526 0xb64185830f027e))) (q (q (w 0xc0438184650a5a 0x174413a88d70da6 0x2f5209fcd0b10ae 0x1744103810712fe) (w 0x6240c884650a5a 0xb6413a830f0336 0x215c3fc88a911ae 0x1b8c59d8ac0923f)) (q (w 0x64448f863d0dbe 0x174409f82d9061e 0x14b4685885704ea 0x19ac5ec413f88ca) (w 0x1d0248fc6970d32 0xa7440e47418336 0x2cee09f8d0b1583 0x4220a1c3330285)))) (q (q (q (w 0x2bba5eac19101ae 0x2c444bf88ff020e 0x1fe4318863d12a6 0x1992577c5cf1206) (w 0x2bbc36f865f12c2 0x141459a88bf0b9e 0x240c46b88a90a5a 0x100c1c2496191e2)) (q (w 0x254c08388bf1bde 0x18c45ed836b0b56 0x1b8c2998b790cd6 0x119447889610dc2) (w 0x1d0446b88a90ff2 0x254e18781891206 0x3a406c8bdb18fd 0x7d40f9829314de))) (q (q (w 0x2d6c48e866d0cd6 0x2f9a48ec6390b6e 0x14b4307c60f0312 0x29c24b0c74108ca) (w 0x2f2c370853309a2 0x3ac07487310f46 0x64406b8bd505b6 0xb6e3a084650a5a)) (q (w 0x7da299cc3f0525 0x30fc4a9875304ca 0xa5c14981e50506 0xb6c4b080d903fa) (w 0x247448188f10d12 0x1fe445488d70e82 0x1d4c08088908ea7 0x235c16c82db12c2))))))) (q (q (q (q (q (q (w 0x1cb23a9c7f91152 0x30fc28b86df0c7a 0x3ac53389130cda 0xb6c4b080d90ea6) (w 0x1fe409f82d90e82 0x342c59d88d71152 0x6560ca8310827f 0xf1c20742db84f2)) (q (w 0x8123a9c65f0cca 0x1f2413a891d8ba2 0x24224a9c0350072 0x7424b0c2c105b2) (w 0xf8c01741d1849e 0x93e1ba8d7e805f 0x2b12577c6851be5 0x1b0c4c04ac58d0a))) (q (q (w 0x2cd62758df08d87 0x31c259dc6851bed 0xec5ac4b79890e 0x29de2408a7696b3) (w 0x127a2dac5b51095 0xca4612449f83fa 0x7e04c801e9097 0x2cfa555c3ef1555)) (q (w 0x7f46b34b3f85d2 0x295e01a8a5697b3 0x247a5f3cbeb1c4d 0xef46ca491f8d1e) (w 0x31c631a8d6a984b 0x2dda36cc2610db1 0x1a843614b778586 0x359e3508dda8d87)))) (q (q (q (w 0x7a53bc5db14ed 0xfbc52b401f806a 0x30962b58c2494af 0x8d25bbc25d16ed) (w 0xe8c30e80690432 0x5844e8829280d3 0x7b4237416182ca 0xd0c22241658c7a)) (q (w 0x49456a8eb68687 0x1a9c0aa8151005a 0x2ee4336829295ab 0xc3c2818d6b82b6) (w 0x9d42e8816504c2 0x2584232852d05b2 0x35fe55586668a07 0x77440c4d959ad6))) (q (q (w 0x18f46ca4ddb8b86 0x1b3c3038ddb0cbe 0x1a9c296826f061e 0x140c40187c105b2) (w 0x2584400846509e6 0xa744104d95827e 0x36544b085031bb7 0x5540168c749bdf)) (q (w 0x6cc3598ad51a92 0x37bc180829d09e6 0x1b4c232813f0a06 0xa7441f4ad59b2a) (w 0x9bc18582b5100a 0x140e56a850305b2 0x2b56007801917e9 0x802257c0cb095d))))) (q (q (q (q (w 0x13c5ac4c758ba2 0x3526552810d00aa 0x299a6cac0ff1ba5 0x305c2814c45988a) (w 0x12d45284dd384de 0x305e1378c169bdf 0x14b409f86b30c1d 0x140c3a0826108ca)) (q (w 0x37c6180829e8c1f 0x37d62818df381fe 0x140c5be8bc90c1d 0x19b45d48c4c8c1f) (w 0x9840808293187e 0x183c28180d91122 0x15e2307cdd305b2 0xc8c19488a10b86))) (q (q (w 0x2ea4736860e9753 0x183e16c8df503ba 0x2eca5d4c2c11445 0x345a5d9c85d0d36) (w 0xf3c0914d1783b6 0x264e02689928247 0x113a6e9c0310655 0x3ac414b4df586b2)) (q (w 0x299a6fbc0eb188a 0xbc2274cad995a 0x1a6c39f89ce9c17 0xec01a83848e7f) (w 0x32b60758cac8077 0x16e62dc85bb108d 0x113270ac6b11bc1 0x1abc44f4e17805e)))) (q (q (q (w 0x1894308878a913f 0x38761e784d69c37 0x1132713c4b91c35 0x17ec1584e3189ee) (w 0x38ee31c8d1a9c6b 0xa5a721c50d18dd 0xf0c52b4e498b26 0x3f423288129c97)) (q (w 0x3512726c6d30602 0x243ea4d45896a 0x12f45e64e538022 0x7b46b58dca979b) (w 0x99c100830f040e 0x393429682610b96 0x183c471896105b2 0x398614e884c9c9b))) (q (q (w 0x393630788131c9a 0x398e09d8137087d 0x39a614e82c310ad 0x274a71ac6af1c69) (w 0x15e2109c2870426 0x1a3c46b42879096 0x1a4c63d4bb5976a 0x24e267809298f7)) (q (w 0x158434883cd0e2d 0x31ec35e86c11552 0xd0e06c83429cdf 0x313a0e3c1c70529) (w 0x74c3414e778bfe 0x1bbc1568435153a 0x39e63568d4f18a2 0x39fe44c87e912c5)))))) (q (q (q (q (q (w 0x288c183861b0461 0x3a0616582ad041e 0xb0c740868d05c1 0x25a625689689d03) (w 0x24c1378b8512c5 0x1acc74e8c7b191e 0xb5c42e88630f9a 0x2e12740ce8105aa)) (q (w 0x3a025c2c963186e 0x323c5c24e819246 0x1141ca88609d07 0x434199837706c6) (w 0x10740758ab31232 0x10dc07f848d10d2 0x186c32f4e8587fe 0x19fc4dc8d5e9d0f))) (q (q (w 0x39fa4dcc5210cee 0x71c33a4d5f918e 0x2e120e3cca7187e 0x275a5c2c6930d22) (w 0x13620b3c16702d6 0x1ab443844d982ba 0x137c6f34e7f8d42 0x1fb40cf8ba29d13)) (q (w 0x3a3e5fb88ca9d1b 0x3a22749c82f1a2d 0x1b2c36682ad0bf6 0x3a2647886f91aea) (w 0xab474ac1cd1539 0x3a2434385210dee 0x3a5e7408e7f0596 0x2dd44178e5d053d)))) (q (q (q (w 0xc0407f8a23033e 0x21aa74bce970596 0x21c443489bd1702 0x3a0473f82cb1d2e) (w 0x20ec27888f89d2f 0x3a5e1668e969d37 0x2b52750c5c70401 0x129c27f4ea7802e)) (q (w 0x3aa64de86871aea 0xb72755c41f087d 0x345c14f4ead8df2 0x2f5441d8eaf905e) (w 0x3ac165830101fe 0x3ac674082cd10e2 0x2372759c365117d 0x3ac474b48dd8336))) (q (q (w 0x3a9e1df8ea69d63 0x1bc475ac50515f1 0x3ae6307870f0596 0x3aee2ff82530c99) (w 0x141441186f3055a 0xb340758af917aa 0xb2c16e8eb90d0a 0x208a5eac60f0e1e)) (q (w 0x10dc570886b16e6 0x3af6307870f083a 0x17dc32689e11651 0x139c4eb85050de6) (w 0x3af43668d750d96 0x3ae434282cd01d6 0x183c38782cb17aa 0x2f560e9822293c3))))) (q (q (q (q (w 0x71a75ccb751445 0x25fc28d80d9093a 0x36624bfc0eb083a 0x71c49e85e90bde) (w 0x290c0868c6d01b2 0x25fc0cf8acf145e 0x1cb438e83250f4e 0x3ac7478af9154a)) (q (w 0x1074740860f05aa 0x23742288e2102ce 0x278437c8eb9026a 0x1b2c2fb8ea68bd3) (w 0x1b34253897f9aea 0x170c68d44a78dde 0x3a5c2f48eb093c3 0xb3475788708bd3))) (q (q (w 0x3a04165830101fe 0x36664968200945f 0x28bc74bc2c11075 0x1472517c5e91d02) (w 0x1ab474e4eaf9386 0x20cc15b88689d63 0x1be44de82dd1d12 0x397442842b78e1e)) (q (w 0x22844b288fc937b 0x35845cb8be69d13 0x119c2d6890b1d12 0x141429c84b712aa) (w 0x76c1984b978e5a 0xcc60e98223011a 0x2e5c04b81c102a9 0x2bcc1f48c4f0662)))) (q (q (q (w 0x1b3c3038add1d4e 0x1bdc2828539096a 0x4946a7882f01fe 0x3fc14f82ad19fa) (w 0x20bc4de82ad1d2a 0x3a5437b8d950a4e 0xb5416b8e8d1d1e 0xab418283030602)) (q (w 0x33f409285e91a9e 0x28bc165860f0e1e 0x17a451782b7172f 0x2f9e30782cb1d02) (w 0x2e2e30b8b8b0d05 0x77462f886d0862 0x1c3c18080ff053e 0x376429e4c4f8c1e))) (q (q (w 0x313a62fc40d13d6 0x28bc5f388691992 0x3654701884e97cf 0x2f9c3438869105e) (w 0x287c3674be78596 0x17a415a8be6989f 0x159473b85a297cf 0x20ac41b836d1412)) (q (w 0x173c2e182c11072 0x1c3c15685af0b6e 0x376634382cb0c1e 0x26628e80991385) (w 0x20dc30b85731a35 0x1ee4144882103ba 0x2d2c62f871d0e32 0x209c41a82d505ae))))))))) (q (q (q (q (q (q (q (q (w 0x45c307870f0582 0xc0c5ff83051746 0xadc5f38cfd1bb2 0x28bc30782cb1d02) (w 0x2644ab45738bd2 0x131c0878147172a 0x20cc16a82d701ae 0x15cc3f488c711d6)) (q (w 0x2f9c1828cfd022e 0x28bc3078e81056e 0x3aba04cc2cb0bd2 0xb5c5ca895718be) (w 0x1f3466480d705aa 0x264435882310c6 0x28bc15b870f060a 0x183c1658e810bd2))) (q (q (w 0x2dca04cc2cd17ce 0xb0441a41478836 0x15ce3188ae8856f 0x1b324abc6650a76) (w 0x36544de49c39d52 0x2ba63078ead105e 0x2ba45f3c2b510d5 0x2ba63078ead0596)) (q (w 0x33244ab852f1d09 0xc0c1658b9715f2 0x3ab4228870f060a 0x2642f4860f145e) (w 0x28bc57485e9056a 0x284c3d74b978bd2 0xa7c0ee81d503b6 0xb54075810d003e)))) (q (q (q (w 0xab4107830101fe 0x20bc307870f0596 0x2fac0b381350606 0x28bc1658ae9159e) (w 0x37662f483050132 0x1c7c06c8b3300b5 0x1cac084810d194e 0xb540758cab0e5a)) (q (w 0x2174664886f18be 0x38840b383031bb2 0xc145748beb08a2 0x28bc04c860f0e1e) (w 0xb345cb86850bd2 0x208c56e8b2695d3 0x12d426f8a5101ae 0x1be436686cb1aea))) (q (q (w 0xade307870f056e 0xade15b82a11619 0xa7c0ee8a13106d 0xb54075810d003e) (w 0xab4107830101fe 0x284e307870f0596 0x208a599c6010445 0x2fac0b383031426)) (q (w 0xadc20e8b73159e 0x2ba415a82cb060a 0x26651780990bd2 0x137c0b3cadd1a59) (w 0xb2c3668d750d96 0x21cc74089070e1e 0xade3078099059a 0x4ac6ba81670d95))))) (q (q (q (q (w 0x10dc15b8cfd15c2 0x3a04483870f0596 0x183c04c82cd10e6 0x64406b814882cf) (w 0x3144683829e8293 0x12d40a4883d056f 0x21cc67e8dcf022e 0xb2c18080ff059a)) (q (w 0x183c74089070e1e 0x368436741498132 0x17a629687048607 0x2a1a181c2c10605) (w 0x3fc1668873056e 0x241c38782cb0602 0xade04c860f1d02 0xc0c2968bf102cd))) (q (q (w 0x3a04483870f0292 0x8c20a4c60f0132 0x21cc156820f04de 0x1c3c30382cb059a) (w 0x183c74089070292 0xad443940998132 0x26615b80988293 0x329c5d341679212)) (q (w 0xc0e1418924856f 0x146a509c09700b5 0x266c2224a2f8f46 0x11162e4833b1ab6) (w 0x15da0b9c17305f9 0x2b4a17ec5c71b0e 0x11f4572499b8986 0x2b8606b8ce295a7)))) (q (q (q (w 0x31344df8a130219 0xa040fa872110e2 0xa5c6db85331956 0x235c3fc809914ce) (w 0x284e07587fb1152 0x3ea572cb570f09 0x49c62880cd05f6 0x2d5e16187fa95d3)) (q (w 0x153c5cbc0b302a9 0x14845ab81ad137e 0x229a5d3c9bb05f2 0x26fc17c81ad172e) (w 0x141457c8e50914f 0x229c24784150a9e 0x2d5c17c81ad137e 0x59c21b80ff1cf2))) (q (q (w 0x343a453c167174e 0x17f4341843116ae 0x13c475385210dda 0x3ad43764b9789c2) (w 0xeec09382b10bfe 0x2d5c72881db03aa 0x2e5c27084f11d4e 0xfaa453c167114e)) (q (w 0x118c62d827f06be 0x104c0378a910a96 0x254753864d001a 0x4942ff8a9d035a) (w 0xabc37b82531cee 0x3629088cd055a 0x5440ed81d519e1 0x3413fc2f9035a)))))) (q (q (q (q (q (w 0xab412986f6801b 0x24ec04a425385f2 0x94c0d68ad3137e 0xcc2006c521001a) (w 0x353c21a86830c02 0x284a0d6cc51055a 0xb0c47f8903068a 0x3413f81ac84a7)) (q (w 0x360b3843716ae 0x10c421e82531ca1 0x18042d286830836 0x49c62882b10dd2) (w 0x754104820b0776 0x138475381dd03b6 0x2d5c00684b509e2 0x345a006c167114e))) (q (q (w 0x1a1c57481ad8586 0x59c07f800d0cf6 0x2bc0a8400d9be6 0x2a8c111425382a6) (w 0xac417c89bf04a6 0x7540d6812718a2 0xa7c0b38b57086e 0x36006830101fe)) (q (w 0x1e3a13fc2c30fb1 0xd142078291187e 0x13841df433197d2 0x2cb4198435f89e2) (w 0xcc63338d5d19aa 0x130c25b843b050d 0x59c0068e9c850f 0xfae1618166801b)))) (q (q (q (w 0x3ac40b3800d1d2e 0x264448400d82ce 0x23dc30e8cfe8827 0x107c2f18e1912c6) (w 0x13ec21f8de30836 0x1fb4465889d096a 0xcc62e183308f1f 0x23d45798b871bc5)) (q (w 0x1fb444e8a850662 0x38640fa88f6914f 0x19cc34382910f1e 0x10fc6f188eb0836) (w 0x229c25a84fb14a2 0x3fc14f478f96d2 0x170c30b8cd2914f 0x40414981dd11ea))) (q (q (w 0x3ab40c088a70f1e 0x66c0cf83090e1e 0x26418084130312 0x1e3e307800d02ce) (w 0xcc40808cd30525 0x209c36586070b86 0x1be46c988370f8a 0x66c0cf830916ea)) (q (w 0x1e3c20981910312 0x3438781670132 0x67c5f341018c1e 0x340b38ead0826) (w 0x40458681010c1e 0x49c683400d82ce 0x60414f810182a2 0x3fc279826f061e))))) (q (q (q (q (w 0xfac48380990602 0x23ea184c00d0c1e 0x183c04c8309140e 0x59c3078a87001a) (w 0x59c3078149001a 0x11dc61d400d801a 0x2e141e882388133 0x52630d86c10d76)) (q (w 0x59e17c82230561 0x6f2184c3c509ad 0x29a46424331816a 0x104e23b8afc87d7) (w 0x34ea3c7c42b1d4d 0x286449848a789ca 0xb0c0cf831104da 0x242416a8148919b))) (q (q (w 0x33dc0a4ca230312 0x22543f288c30602 0x24ee00688e70586 0x522509c3c51709) (w 0x168432641498586 0x1bb434182f90bfa 0x148434386ad1376 0x15240b883308b43)) (q (w 0x1484214897b0826 0x95c04a433188ee 0x26ec376892702f6 0x168419880910d52) (w 0x1a1c6d9809912be 0x11dc290842912f6 0x26618080ff0123 0x169c31089ed0fed)))) (q (q (q (w 0x2a7419687af0fce 0xab4417820b0412 0x13b40ee81d503b6 0x28bc22d42098d5a) (w 0x20cc41680eb0e62 0x108c674845a8663 0x20cc61180eb0d26 0x189469883308827)) (q (w 0x1f1464784130742 0xb5412e8c868663 0x1a4c28d845a8827 0x125c22d45a18cd6) (w 0x1af435d8e1b0846 0x1cc438e87a30b42 0x1e7470180eb0b43 0x54473681270642))) (q (q (w 0x82416581d503b6 0x826276852d0da6 0x1a5414082cd1269 0xa041668a668bfb) (w 0x5261378148924f 0x24d642e87cd10c6 0x24d420982090661 0x60429686d30bfa)) (q (w 0x288c0cd81890322 0x24ec04c82c30337 0xc94193845c8133 0xfc41f9845e8413) (w 0x1e4420743318b42 0xb3474988708b43 0x3acc0fb49358596 0x30842a687550906))))))) (q (q (q (q (q (q (w 0x244c12e82830a0a 0xc2c6568a67052e 0x64441d84ed126a 0x1fe446b8a230302) (w 0x268212ec8f101d6 0x49c0a8893584a6 0x1ab441d84ed035a 0x24412e8e9d0582)) (q (w 0x1fec49d830101fe 0xb0c51140918132 0x2dd44178e5c8133 0x9761658099033e) (w 0x21aa4bdc2c31211 0xb3404c825d033e 0xcc204cc09112f6 0x22743f688eb01d6))) (q (q (w 0xc9c48c889884bb 0x2fac5d188cd064a 0xb5c6034331833e 0x2374198825c92f7) (w 0x1a0a12ec97b0826 0x3ec11186870c02 0x25c415882fb05f2 0x6b42168127105e)) (q (w 0xb04356883b03aa 0x26447c8b811d3a 0x24649d80ff0122 0x26616583070cc5) (w 0x1b0404c84131425 0x186c3568c870d76 0x208c41387c504de 0x6440c485fd105a)))) (q (q (q (w 0x10a4343895f1446 0xc0438384770a42 0x246161893b0122 0x1b4c161819b04b9) (w 0x257a048c0911276 0x240a04cc42908ee 0x77447f86851456 0x39fc2aa86828313)) (q (w 0x170c30b8a4d0aee 0x239c21681dd11fe 0x215c0c48d17001a 0x100c20586d88313) (w 0x12c19c83868337 0xcc60ae8d9c84bb 0xce61b285bd0b31 0x166615c86950c5d))) (q (q (w 0x1af42f5849b1c39 0x1a5435d82a3054a 0x1aa463b42a38572 0x140628088848bd7) (w 0x216c44282bd07f5 0x128c22645fd9112 0x198e7078b548c5f 0x16ce3dd85b30f5d)) (q (w 0x3a7444482bd10b5 0x5540b78132905b 0x23763108a0282df 0x764197493b8b96) (w 0x2e1c3c78c5692f7 0x7844bd478f95e6 0x284e524886c92f7 0x1b3a50cc6851671))))) (q (q (q (q (w 0x1a1474f4a2f8d42 0x7f40488188950f 0x20641fd88048313 0x59a1fdc1fd0122) (w 0x59e3568c51024e 0x206c34285eb07f6 0x10b4161862113da 0x7f404887d51032)) (q (w 0xfee0f1829d03c6 0x78c1fd81891581 0x2ebc04888428313 0x2fac312816b1d06) (w 0x13043608c8f14be 0x133454f86b31746 0x9b40cf8e67047a 0x16a136c2c51656))) (q (q (w 0x24641be836903e2 0x30fc06f8295084a 0x42408682090042 0x9b4006851d01d6) (w 0x1c8c3bc872d0a7a 0x1cc43d187190e72 0x14e40b58beb1746 0x2fc33a4209833e)) (q (w 0x43401080df0182 0x8f463f40bf8212 0x24e211ec6dd0dc6 0x9b631c85bb03e2) (w 0x2d621bec26b1d41 0xfee22d845901e2 0x275c22c80ef1191 0xda422e4739883a)))) (q (q (q (w 0x1e14492877901de 0x2a4620e87390a26 0x2b4e1d883bd0c59 0x8941118251055d) (w 0x882112c67d0ace 0x87c156422184a2 0x2bf62e18d7895d3 0x21f24cec1991339)) (q (w 0x30da586c43f0cde 0x1304185830d030a 0x2e5e2718e12970b 0x2e9e1cb83ff0cc9) (w 0x197c333863b1555 0x2f9e3078812975f 0x37925f5c50d08bd 0x1abc3414bf18d12))) (q (q (w 0xab475d86ee980f 0x1dcc3c84c3b8d5a 0x186c16386c098bf 0x6000888a98ef) (w 0x338e13b826312c5 0x325a674c6af1c29 0x36dc2da82950492 0x1b5c33a45b583e2)) (q (w 0x2c6e06c8b1a99e3 0x33fe14082cf07f9 0xda40278ca90eed 0x7c40f6816b16b2) (w 0x2be414a8a6703d2 0x32a6075841d08ba 0x19d2231c46306dd 0x1a6c1214d318d2a)))))) (q (q (q (q (q (w 0x34ee171873e8487 0x14c6adc2770409 0x18ec0f7859a9abb 0xcac19784469b0f) (w 0xefc00c800f002e 0xd4c1a68dde888f 0x258c61b81949b27 0x65664784c109aa)) (q (w 0x13540ca82d71709 0x8341c94c379c0a 0xe4e37d8bac841b 0x9601280bb0e25) (w 0x274c08c811b163d 0xe1208cc69b054a 0x1cb4200870d009a 0x31da58fca7d12c6))) (q (q (w 0x3dc2384d9d899a 0x15bc1954db78862 0x11ec22583891b6e 0x364c707842916f2) (w 0x250c6db85250f7e 0xe245bc87d30d0e 0x10a423d844b069a 0xe24691888a8713)) (q (w 0x10a42258351110a 0x24d21c4c4b508f6 0x2c1c07e456f824e 0x39ac443493586da) (w 0xd441c48885126a 0x2d0422588890a5a 0x11ec22484f709ca 0x250c2828c9c8713)))) (q (q (q (w 0x7f41b880010d0e 0x643c847b0a5a 0x1a2429685eb01f9 0x13945a083890002) (w 0x11ec22484b509ee 0xdc634285ea8003 0x143c48d840117f1 0x29f454c83810b36)) (q (w 0x21e41b282730672 0x16fc0f8850106a2 0x2d042f18371110e 0x112c27b84e50666) (w 0x1f4443d88750892 0x3bc58f43899102 0x157448d82950492 0x166c28786710abe))) (q (q (w 0xd9413983391532 0x2212139c5d503e2 0xccc2aa85650af2 0x1394355844d0d06) (w 0x44c0aa43398d0a 0x140627b844d07c6 0x1aa432487071a21 0xce42afc6851682)) (q (w 0x175413988870a02 0x3f41c4848710f2 0x21ec43a80011102 0x78a000c52d0fa2) (w 0x55454380710396 0x1a0408984f71c6e 0xdbc215855f085a 0x72e296842901fa))))) (q (q (q (q (w 0xccc1ab8d791109 0x157c27b81cb089e 0x21e42ea8273110e 0x7f43e8887b10ea) (w 0x220429680fd0856 0x72e44480010852 0xce627b834d19cd 0x14b407e842b0abd)) (q (w 0x72c19c80010852 0x39ac71b88848397 0x222421681cb110e 0x60fe829f0002) (w 0x72e2bd8cb715bd 0x13c29e80a9040d 0x37343d94357833a 0xecc5518d728713))) (q (q (w 0x38dc0f08167024e 0x22220b3c82d01fa 0x172c64445018c36 0x21fc26285010abf) (w 0x1b0249ac8890002 0x24d444281d902ce 0x21fc26285011b7e 0x6444852d0002)) (q (w 0x116c22c80e71191 0x184c2e2857482cf 0x5741228dca8a03 0x17161858201040e) (w 0x232635e8e270d75 0x2c5a49acb5908bd 0x107c5c14a879626 0x18f42018c8d034e)))) (q (q (q (w 0x197c33380a702b6 0x56e006810f0216 0x199c34985350611 0x186c64786bb0d82) (w 0xd644fb800e8613 0x4a46b94359970e 0x1ac43578ddc8253 0x126c09d81229547)) (q (w 0xc3435d86bd0186 0xa0414982a502b2 0x48e34a82b9059a 0x2fca09dca611071) (w 0xe5c24541598596 0x1bfc3c0449b86e6 0x29962638a648f03 0x8ca589c63d1a4d))) (q (q (w 0x134c63b4b178432 0x2de634386ee963f 0x72417382290499 0x2d3458e855b0506) (w 0x289c1a28c1d0212 0x27920e4c0d70b96 0xba45e04229858e 0x1e24395870b0a3a)) (q (w 0x8c1e183490ede 0x29941bf80a301d2 0x25e45ca8a710a72 0x131c06b810f0212) (w 0x21bc17989048693 0x33523c4c6950d1e 0x35c58649798c42 0x1a943518ddc944f)))))))) (q (q (q (q (q (q (w 0x9ac5f182fc94e3 0x2c3611d8b1085fb 0xafe26982bf153d 0x24144ddc6fd1375) (w 0x2e0e346868f0f12 0x26ee17986ad1375 0x2f0621484770891 0x2fe607481830211)) (q (w 0x12d42698bc111c9 0x7b46514bc198ee 0x328e1b48b590eee 0x1174339842507f9) (w 0x284408580491946 0xff60758c1d17f2 0x1cb465182631489 0xa543398c3f08ba))) (q (q (w 0x234c45287f5125a 0x206c075829910aa 0x63c6aa4cb78536 0x177c4328afc99cf) (w 0x22f42418a8111fa 0x60c086804500aa 0x33c06a8ce7196e 0x3ac57088e507fa)) (q (w 0x1fd45e0837311de 0x206c46988a50fee 0x60e14c88550536 0x103c1d183c9162d) (w 0x199c3ae8791148a 0x186c1358289049a 0x174429688a50fea 0x206c167807700fa)))) (q (q (q (w 0x219614c88550536 0x42426c815f1225 0x5ac22d4b1781d2 0x219414280c114ce) (w 0xa6c40d80e9162e 0x145431a830290cb 0x1b7c14980e31662 0x24141758bb9152e)) (q (w 0x2e0c4dd88e50fc6 0x21bc43288ef0132 0x22943fa82cf01d2 0x215414d881b11a6) (w 0xc0e0c188390532 0x199c1c28cb31799 0x29c3b7836b0a32 0x1c243bb879f04ee))) (q (q (w 0x36465381a7152e 0x26ec085810d120a 0xa040f6886f192e 0xa4c14b8283050a) (w 0xc0446988a50fea 0x69a28ac8ef0a5a 0x325c102810d014a 0x21bc4dd890505d2)) (q (w 0x22943fa828b0502 0x296296830111a6 0x329c30586db03cd 0x29c08586670cca) (w 0x14660d38277009e 0x2cc402780d11259 0x2622384c109021a 0x69c432c277014e))))) (q (q (q (q (w 0xa5412287091313 0x23943f18515014a 0x1fd447780991706 0x206c18088d3114a) (w 0x21542e8852d0536 0xc0c0c188390532 0x9140f48518814b 0x1c2613182008a2b)) (q (w 0x145414a82830a32 0x17446ea451595f2 0x262228cc29910aa 0x234c3fa8519048a) (w 0x21542e8852d0602 0x146618181830532 0x846518e5f196d 0x4240868055009e))) (q (q (w 0xa6c40d88a50fea 0x69a4c4c29910aa 0x7b464b8b47968e 0x262428c8a67052e) (w 0x234c45287f5014a 0x14b414d881b0602 0x60c14c88550ba2 0x174443240a58606)) (q (w 0x69a28cc29910aa 0x1fd40828519162a 0x21542e8830111a6 0x146614d881b0532) (w 0x21bc0b289bb1209 0x85c61382810e5a 0x302446988a50fea 0xc0c28c8b310ba2)))) (q (q (q (w 0x239414c88550a5a 0x29407588ef0132 0x60c41c829b1036 0x14844dc86f090cb) (w 0x29ba4c4c6870dfa 0x9343338c0d0146 0x2414174861b04d6 0x2cc443282cb1312)) (q (w 0x23bc04c88e50a32 0xc0c05280e101d6 0xa6c40d88d3114a 0xa6442a85d10a5a) (w 0x2d2a052c1831072 0x285c38c87130236 0x369c3138ddc8307 0x2eb44e28d7509be))) (q (q (w 0x240c37f82990d4e 0x3772181c135014a 0x13bc26f8a711a4a 0x1b443148a708a33) (w 0x240c37f85190d9a 0x2d2417e4865814a 0x185c15d85d105c6 0x239425a8a269313)) (q (w 0x26244c087810d9a 0x2294181886f0c2e 0x23f414d881b11a6 0x29448186ff10ca) (w 0x29c2181c29910aa 0x13cc36686d1143e 0x1bfc18188390372 0xbf2052c0a51206)))))) (q (q (q (q (w 0x242c1358667081a 0x2294303862911fa 0x285c0e4430391a6 0x20e447281930692) (w 0xc0c3688d1f09ea 0x29c443782e31c86 0x22943fa86a71302 0x215414d881b11a6)) (q (w 0x72605288f70532 0x2d3453780cf19fd 0x285c2e582e71692 0x60a181c2bb188e) (w 0x93429e88e5081a 0x37742e8826b09c6 0x234c45287f50c4e 0x64c62382cf096a))) (q (q (w 0x60c18188fc8307 0x64c30388d3114a 0x23945bf83488307 0x23f43138ddd09c6) (w 0x64c46988a50fea 0x15c4682862c8607 0x1b2c6ba88390606 0xa6c40d81c90d9a)) (q (w 0x369a432c0a511ee 0x60c437886509c6 0x215441c83030ae2 0x1b343658d750532) (w 0x206c05288f70392 0x33ac32341838536 0x7b41ab82b70f66 0xa24334866f0cbe)))) (q (q (q (w 0x15dc135837d05ce 0x178c31388fd1216 0x139c4728ddd1686 0x12d4303818312ba) (w 0x72436686cb1aea 0x215446988a50fea 0x206c05288f70532 0x353c43741838536)) (q (w 0x261a0e4c6950f12 0x18c11942b78256 0xbcc75d86f28607 0xfb2432c5051126) (w 0x24121f6c68f081a 0x297c43788651b8e 0x60c48188391516 0xa6c40d80a511ee))) (w 0x130f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9298023790596242014249),(2,66498742336053757865033852),(3,20937592543552548705730212672303054852),(6,5704785945),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(15,23576857594766550171230217),(18,119988322720104708374110214),(20,382846103252606981),(23,125357748953229),(29,57179973951495),(43,9740061028098951421956),(44,9740205143287027277828),(45,9740205152083120300036),(52,737835537449984749466391167005),(53,1582216129874555527191914881269764),(65,14942214005766452543494),(72,77078318920622820366286873),(73,68725181620284),(74,95668115996806),(76,123709488275613),(82,126458938269798),(85,436871705521168396),(95,683379777538968316343981645846),(99,14362566807),(113,382823562593116179),(121,572010485164728393),(122,108309143945317),(124,609131789255712101704511185042),(125,117658348617879),(126,139653010686105),(128,76774906955187434586087550),(140,1416203499172562525479739253125877114704281604),(143,564532698138107373520033136656),(145,562992838804512827),(148,8117553792911320178820),(150,549494685379813411),(151,14698373267),(157,1035913683048079425),(159,138546988621889),(161,121509256028245),(163,950312853393612825),(164,4612037335486568800262),(172,105007722864672),(173,11601873628128179666149168101562801586019300868102),(176,69823149367323),(178,69823149498409),(179,16949563708186773108130061673681698820),(183,66498963696976594730107020),(185,864796144299262113),(186,8523358267),(191,269900248336117315810002976774),(193,1153060608264380518),(196,631425590774854315239724318785),(202,2535494339052261692928522721665030),(205,2576088873354274881393448492187654),(211,1947304459941199242945950717706246),(212,783714856385847430),(214,1135000024628338749),(227,65300799957380229853090809848243732484),(228,69521315171026510464114790),(229,64383048099015840966180965),(232,11476992167),(243,14462814868371346866222),(245,118780799154817694094180418),(251,10847144907794660253730),(253,95668787273890),(255,9224353924389289558162),(260,20937876475001057692959566288476381200),(262,7969930299079227113641),(264,8523395679382683590806),(265,571991241563529251),(267,193138595692164431928665178116),(272,105015844102306),(274,1031449120714539162),(275,53330676506649),(276,69827377856541),(277,17614096571487847502423012084151386128),(286,21103725730898245409430911948840632326),(289,8523726907),(294,57177826205731),(295,125355600715849),(297,120956816408721),(302,3837283097637873197061),(304,8523472958),(310,69825900912662),(313,255044967753998781119707029510),(317,12886352040),(319,9297888676562455765053),(323,17282012708762353449429908762405158916),(324,982955825699088331681887830022),(337,20771134753458764163172041499223670812),(339,4686022466315714117658),(345,75566497657927564705153178),(347,9408965497908190732445),(351,572025877857525789),(359,3959676953),(365,35738154672145),(366,9445872500150610411605),(368,8389607484),(370,1135035763589218428),(371,59380608049187),(376,869299743993495686),(382,2190757759250806699500030526693392),(385,77522817908778),(388,2535558717374950363343860764254236),(400,89070240825411),(405,887298196832829572),(406,109412279795844),(407,950348591616016516),(408,34636696854536),(412,959379434061930649),(415,2150185509078721673959301611405318),(417,414377900129853445),(419,11953868503918762827780),(420,16617317553994381932070259957719834630),(421,11953940565911115702276),(427,3837359667075728220177),(428,9335083946572275875973),(429,71335183677961896250147016),(430,1026932878649892996),(431,1053966022695166087),(432,1067478470241067140),(435,179226167279687),(436,179227241021511),(437,179227241136199),(439,14362935495),(440,140203505017042),(441,15436792007),(446,6778331174),(452,13540234422471194910724),(453,74357719596934553291792550),(457,1148557007965921467),(463,18444864046566870888793636277804122116),(469,14942340130748496445506),(470,1139539363417989148),(471,923326993851793540),(474,9298212976966775767068),(475,53332622811168),(476,986377388634980484),(477,1058434982672908420),(479,128657491853447),(491,114912388489360),(493,7248609359),(501,609131486839735687722622853152),(502,21104030004186244277268251797264515078),(507,8191327264451435749417),(508,563009332753702937),(509,30831076779917153740898320),(510,2069021204715794676776979965050886),(519,12396644407632368042000),(521,8389140527),(523,114912656949392),(524,123160135082128),(531,14647120165776485146642),(537,1126035161941237907),(538,981902380739747986),(540,468429892288667669),(545,144295842330118957532808900163662967341062),(546,77380587633793002098991124),(547,8634067138275356352716),(555,436899744678412305),(561,119311173222599),(562,123153825833025),(564,92918934290456),(566,999917878962077846),(567,69826370846758),(569,2150173129678439523142843855552528),(589,4706088548173111562516322074525832),(591,8117522257818525302825),(595,9445881522749270048958),(597,1008923428680106070),(599,117661972979867),(601,8191345281055680061597),(608,68725584134173),(618,68724644610077),(619,2150173130585465956269840052797468),(620,34636696854548),(628,1126035161941205139),(640,563005485335781444),(641,69824693149720),(650,51427240590261554885362081918946524397677684430053586214657900550),(652,77380587543791387692212326),(653,12913288357932669026334),(654,12913288357382577635358),(659,1008928926708973726),(660,1144037465621479582),(661,1144036915530088606),(665,14499438113597450928132),(684,1416244338872533471694243988161708111012429830),(687,563009333827960873),(688,6174711875),(689,14647192232167689969698),(692,1126035162142490787),(695,75565981135568407163461766),(697,9408965512751395758175),(715,314468205850267247214774861862),(716,2535494342074613157980039253737478),(718,163418362088262686699541282820),(720,14610253696477514235920),(723,1071984270166769830),(725,8781690628810659405990),(728,69825901404230),(729,8486529183691675041897),(730,2089338276640546337849174147645449),(732,109962437927015),(736,55531847360577),(738,17281911249664150295023735497583460376),(742,454903698901245960),(755,3837147969855493971989),(756,141304291393633),(757,1148553160682168530),(761,6510313551),(762,9335052420825262547101),(766,1135032463309357120),(775,8523522113),(783,563017030409297997),(789,4501428942933745917978),(791,1004423127722770628),(799,35738288988189),(801,193138595286295528811232698377),(803,13503584176538450182190),(806,131407344877742),(807,139654017663150),(817,1148553159004225699),(828,138003206545613),(846,8523849820),(847,409874299294556180),(858,563017030140862524),(859,69827377725499),(863,4612172464368527310908),(865,139105067008126),(874,7379400246556732235804),(876,2576088871842859334434934413721606),(883,5213210687382430502809668093681798),(889,1153061708313116862),(890,109962438172777),(900,57177759096870),(901,14352044320389790793794),(902,14499438098204019703812),(903,139105066270805),(904,1825580282690812405835944039596036),(905,14647012050793696116740),(906,14794586003383372529668),(907,14794766178158820032578),(908,14610172612439680614406),(909,15089733908562725355524),(910,15089787958356128956422),(913,3252489),(914,237708971094869580593655521284),(915,21103604043870983892001767923449724934),(917,14351918195407746891782),(918,14462598659850004201478),(919,14757800630218742456338),(920,14794640053176776130566),(921,14499618279578013556770),(922,149741523498488979248837703033949887004678),(923,3219733),(924,2069038538597128882140475176304644),(926,486445937112391697),(927,534855084482621869633850294331),(928,35738288857105),(929,3219739),(930,121509256011858),(932,1360493835177742709519972781489244339184042007),(933,1139548708125474840),(936,3350817),(937,101553827599752209413570576),(938,3252519),(940,53330676531217),(941,3219755),(944,3219773),(946,3350845),(948,2555776748051376657561661292544006),(949,3350847),(950,89070240825351),(952,3219781),(953,3252549),(954,3318085),(956,3252551),(957,3285319),(958,2679079),(960,1139548159779446977),(961,12961311744026088150877221391377154052),(962,14610298737421724516418),(963,69827176521790),(964,8486371573646226317414),(965,15053020595190753755202),(966,68727664771149),(967,76473782570673567256191133),(970,3187055),(971,14499618272979467206722),(974,89070240825423),(978,900808995714924616),(980,756693807639068712),(981,1144003375592931454),(982,2150187987981889525463080228667396),(983,1026909785281298532),(986,729668911339962396),(989,1035916984536039526),(990,963859390498111574),(991,864780198695960640),(995,954852191243370580),(999,837765198806908986),(1002,729666712316706840),(1004,1134996176338190460),(1007,14832099453),(1009,68727664713805),(1011,8117526748223073468548),(1015,139102919524565),(1029,1053962173800874068),(1032,1031445275444158665),(1044,15704899755),(1046,138551351525437),(1047,1148522371134759059),(1058,119688268314298360822988829),(1061,250093812170447533423001124868),(1071,837758600931737658),(1074,9445881510101060640863),(1083,572014334193680422),(1086,59380406698025),(1095,140200686084250),(1096,4362584096),(1097,140200686084266),(1099,130306423800013),(1101,990909030104408205),(1103,1108014716319056059),(1105,67103352950441143751065734),(1107,986405428933140620),(1109,3286111874179291240596150509764612),(1111,1148547663124029610),(1113,35738289143849),(1122,68723839320105),(1124,123315045836203089296113724),(1126,37782510882624520543477766),(1128,125358017413317),(1130,53332488200209),(1132,1031445275377049801),(1134,68726456885308),(1156,4362584124),(1157,15436906601),(1158,8449599696438547857609),(1159,436899197472735261),(1160,53331481591837),(1161,51682885484566),(1162,53332152950815),(1163,57181517660207),(1164,47834259308569),(1165,6644285478),(1166,26391030841352),(1167,314473947989597450677443067924),(1168,783720353205633156),(1169,8389140539),(1170,2150158270771006118228631549427716),(1171,47833118367769),(1172,139105067114622),(1173,77077212341178725563400278),(1174,193138594917351635189179219972),(1175,15302197395),(1176,436884902144081945),(1177,435803256211424786635689426985),(1178,252568180981036273154440478736),(1179,563003286043754525),(1180,495453140527923222),(1181,68726255222825),(1182,193140408490553001469529890820),(1183,68725181472797),(1184,120960776315027),(1185,9076798002144061595846),(1186,495453140528414761),(1187,1139548160517644445),(1188,9076798002144061595798),(1189,4706091024657616154098538686439546),(1190,572010485164728352),(1191,140754468700286),(1192,10403119255),(1193,11274821639),(1194,1139545960823275707),(1195,5172633493306766785719395443671072),(1196,9076770979996407218326),(1197,140204713017537),(1198,1153060609606721693),(1199,1013428677710069917),(1200,8523358237),(1201,2150158270771006118235229424582662),(1202,2190757759855970693670736626958342),(1203,69827176415291),(1204,122606016749714),(1205,105563384447016),(1206,10268180520),(1207,1157564200911634496),(1208,117108324352147),(1209,954858789118541908),(1210,7248584772),(1211,27204003916433218269806615),(1212,4612154448319676448788),(1213,125908242546822),(1214,14462706768784740909078),(1215,9445872513900479373530),(1216,140754468954238),(1217,120960977666261),(1218,77380661420849020725108923),(1219,1153047961397330022),(1220,314467298233421204723480109081),(1221,574469467638996418572978274436),(1222,6913040452),(1223,55530236706857),(1224,135802438246554),(1225,193140711459882176623574925321),(1226,68727664844860),(1227,69827377799228),(1228,8523368657784919367830),(1229,454916894383251476),(1230,53330676416541),(1231,1062977070912282820),(1232,9224214298506116071558),(1233,563003285439717393),(1234,1148524020670529670),(1235,436896994557108244),(1236,124809335472341),(1237,90067187431813888415645708),(1238,7859218286896569565320),(1239,68726255484988),(1240,572024229395619902),(1241,842257801035653183),(1242,8301940143016331362440),(1243,1139529467410686109),(1245,1148541614467588283),(1246,123155100991528),(1247,1148522920890466438),(1248,1135030257842659389),(1249,633902378470293652773843484828),(1250,140754468831419),(1251,572016533284118608),(1252,8707908163813708046537),(1253,68725651243059),(1254,9076798002144061079635),(1255,8523309078),(1256,69825297104947),(1257,4685752250888431747114),(1258,970583075874234170408050229294),(1259,51682885672982),(1260,139653010940059),(1261,499958389490360388),(1262,35738288791561),(1263,382851052397142045),(1264,7382802497),(1265,1144051760346538171),(1266,69827377856572),(1267,9408947493956786569403),(1268,486445940870610961),(1269,486445940870750225),(1270,7248601189),(1271,6912745513),(1272,8707921674611717644457),(1273,69823350931504),(1274,68727664902209),(1275,139102919499972),(1276,995382389537726610),(1277,140754468626603),(1278,56629748113416),(1279,57181517250601),(1280,56631627218985),(1281,563009334029361212),(1282,409607),(1283,53330676531225),(1284,1040457422434017446),(1285,436889300727308296),(1286,35738154917936),(1287,67627213717605),(1288,328785314464317460),(1289,1026922976333275177),(1290,53330676514833),(1291,3959808041),(1292,9408884439714182512808),(1293,8389607483),(1294,1024059),(1296,3837251568591855493145),(1297,4362567712),(1298,468429892758446153),(1300,6980149346),(1301,843877),(1302,3726679198787327729689),(1303,140204713017564),(1304,75323526217769),(1305,91816200634409),(1306,59380406493252),(1307,59380406591561),(1308,3579096243393221804052),(1309,292768064599203865),(1310,57181383336009),(1311,53332488560672),(1312,6778691657),(1313,35738154770464),(1314,40135395975193),(1315,4362559536),(1316,4362559529),(1317,436884902009765917),(1318,532539),(1319,6980165673),(1320,50583374045204),(1321,11207688242),(1322,4362559526),(1323,237708971094752496350132379657),(1324,53330676359197),(1325,554626153516774707917492453380),(1326,57181383401549),(1327,563003286043729945),(1328,6510092317),(1329,35738087563289),(1330,436895898468065305),(1331,47832916967449),(1332,9076766473646993752159),(1333,468427692459982856),(1334,3837359656632179826713),(1335,193138595101796555179694358532),(1337,563003285440184340),(1338,255045572327589054522597621764),(1339,8523364146487770816665),(1340,1130529415317070011),(1341,68725651284027),(1342,3837359656632314044433),(1343,120960709206217),(1344,1031443076219478150),(1345,1139528917520556189),(1346,139104999932013),(1347,2109563737374691012671460104798212),(1348,69825498669118),(1349,68725986779165),(1350,8265132254051312369816),(1351,628947897159993720095179522198),(1352,1416241616779690773762605192223672119733567492),(1353,13745237680136),(1354,47830433693704),(1355,69827377741886),(1356,53332421566534),(1357,990894733097410707),(1358,16040419490),(1359,69827377725500),(1360,486445940870815792),(1361,1130529963998928998),(1362,47834460635158),(1363,67626139820100),(1364,563000536661000252),(1365,237708969987889299084955287558),(1366,77379849651506592546889888),(1367,495453136836763657),(1368,137451504222271),(1369,50583374045252),(1370,1153027618216861745),(1371,76773910849008106535108666),(1372,9224435015574619504751),(1373,121510733267131),(1374,495453140125294609),(1375,311984466277949303550063656966),(1376,138549807513624),(1377,8523395679932774949014),(1378,1153061708111863998),(1379,1947304454500553425822304321011718),(1380,1582186419313723367543556622385158),(1381,900812291498090536),(1382,1460496911638618596537382763282436),(1383,53332018831392),(1384,8781690636508180562086),(1385,15906668763),(1386,75566940577960761782059142),(1387,2576128491667288936085706539925510),(1388,1126028562656616602),(1389,8670825501387631329426),(1390,130307900031163),(1391,69827377856604),(1392,562997787881611289),(1393,112711620190370),(1394,262474119257666047147497807938),(1395,563017030879158357),(1396,1126029112211103907),(1397,172881389083373287971844189165302283747334),(1398,57181517193224),(1399,1148547113099509926),(1400,463918593730748441),(1401,1139548160047816861),(1402,53328394526728),(1403,51682885648409),(1404,51682885672985),(1405,8781695141208057897161),(1406,8389435460),(1407,563000536660934676),(1408,53330676531229),(1409,138003475005653),(1410,1026943871617933408),(1411,1148547113166889158),(1412,97318457376927),(1413,57181383295024),(1414,30830781559936236193562640),(1415,59380607877185),(1416,3763523139640452431888),(1417,69825968513071),(1419,47830836387860),(1420,59380607877161),(1421,414377899861417989),(1422,193138594917351632440735694852),(1423,8389304349),(1424,14757827656764711682078),(1425,122602056810528),(1426,436889300727308313),(1427,1053962173263609884),(1428,1053962173263855674),(1429,436884902009765913),(1430,46734680629268),(1431,314460346467205027742626217988),(1432,382828510462550021),(1433,124806248095906),(1434,1139539363417989216),(1435,262472608100405034160608231430),(1436,9076843046387410583720),(1437,9408897950512460669094),(1438,69825901060137),(1439,69822344192041),(1440,1053962173263904832),(1441,50583239335955),(1442,57177356312581),(1443,141573416957246239105257211336973577420806),(1444,486421747856547857),(1445,46730989215763),(1446,1582191371074175674986433171587076),(1447,71939609662749817773015190),(1448,436871705521192977),(1449,2576128492272046993798200480104454),(1450,137455463973027),(1451,138547525328957),(1452,3763460089245669244944),(1453,69827176489022),(1454,609136625549371887290956718128),(1455,172881389083390622154782520503118493630470),(1456,131398888128560),(1457,123314344747336099095494722),(1458,3579091706258489786385),(1459,11678318759),(1460,1139531114798645405),(1461,69825498636347),(1462,76775866397583089350754502),(1463,69825901084731),(1464,572010484828979259),(1465,436895898602283033),(1466,1008892082800304153),(1467,2535524053240387856300673834663942),(1468,9445881521099197046974),(1469,8560194582591139020881),(1470,1677885447),(1471,436896998315237401),(1472,53330676514841),(1474,2535494342074613157980039320674310),(1475,139103993372892),(1476,4990062092083231185158362884341801),(1477,1126035160866553957),(1478,1062976521022054601),(1479,69822948040727),(1480,572015983528288304),(1481,139100973129898),(1482,53332421550100),(1483,9335106465120168116248),(1484,7181500517),(1485,69827176489054),(1486,1053962173263708200),(1487,14610312254268725903426),(1488,609136625549358389139276808251),(1489,2147688455),(1490,8389492795),(1491,574464934056645516159343198256),(1492,4362338333),(1493,8523309103),(1494,140754468700347),(1495,17946687568739808141420639915704778758),(1496,69825498406943),(1497,12483289155),(1498,16912474191),(1499,60480388137001),(1500,69827175915551),(1501,136127071398036826470888273034426607255556),(1502,572010485097603098),(1503,52232909922324),(1505,292766965087723561),(1506,1040457422434017448),(1507,436899747496984607),(1508,5704802324),(1509,105784551419031454325391380),(1511,4686022491055531089961),(1512,25088088728324772628398084),(1513,468414496642506777),(1514,128658095587499),(1515,59380540940329),(1516,77681601432501593035702313),(1517,46734747738132),(1518,61029875048489),(1519,53332622876749),(1520,60480119676976),(1521,468400752277266437),(1522,67076786659347),(1523,954846692409614360),(1524,2190757757739575665019350268755984),(1525,572010484829044758),(1526,2576175538225296778784306335186950),(1527,6571802793738510381642197017845764),(1528,1126026915603996885),(1529,35738288988192),(1530,9224480011433349791876),(1531,53331616079897),(1532,17044376592404),(1533,14905536726140376105006),(1534,2576168109073202752659174725910534),(1535,6979969072),(1536,8523427204579470934178),(1537,141295767789633),(1538,572010485097603104),(1539,1108014716117729467),(1540,57177356312593),(1541,436884902143926297),(1542,31434395815928970195705864),(1543,69823350923305),(1544,14462819353826145992710),(1545,436884902144073757),(1546,4371118938472869612743619052082851554646867972),(1547,4362313753),(1548,9887945731261939687428),(1549,468400752277266449),(1550,184663529318678545),(1551,1139548708125802560),(1552,119686534126683053747281926),(1553,386269332112014665571836854288),(1554,4990059617109847447536478299930770),(1556,486447590608248900),(1557,21103461990243918927538399115187634180),(1558,549500184615862322),(1559,53332488216599),(1560,3984965149814021595204),(1561,131402915176610),(1562,68726456885346),(1563,37781809852305973960744966),(1564,572024230268117079),(1565,9445881518899636715707),(1566,47832916869145),(1567,1769950940862922756),(1568,6913040425),(1569,262469585527588075253608267780),(1570,572017631654559769),(1571,184665178854596613),(1572,9224227823595561549836),(1573,38387305919409498479984711),(1574,118477608307068424572575750),(1575,9335178522163913425053),(1576,1126004372997906579),(1577,215510050996295),(1578,53330676514847),(1579,9335178527112722817234),(1580,15369125928),(1581,9076838541686392299686),(1582,40136536825881),(1583,2761029),(1584,56631627358249),(1585,572017632325853267),(1586,77380661402825826055708865),(1587,436884902143983641),(1588,140754468692181),(1589,495449290224042025),(1590,2150175607069896720337866078683142),(1591,51682885484569),(1592,2576140875299291165484224771989510),(1593,69826371108955),(1594,3221561382),(1595,8389361693),(1596,4058752127208035762198),(1597,68725584339004),(1598,3837377674879584247878),(1599,2576170576490284032236265043787782),(1600,21103583761458660083450233115375697926),(1601,51682885673030),(1602,53332622778400),(1603,68723839320112),(1604,563009334029361244),(1605,572016533216960585),(1606,314470320990737138909272211462),(1607,8389484604),(1608,130857454854279),(1609,120960574963781),(1610,139654017663147),(1611,193138595286318047908881178633),(1612,436884902009708561),(1613,17614238560734473457059873700251566086),(1614,53332622934089),(1615,68725987041340),(1616,60480119693379),(1617,16949117455556574667109838766431322116),(1618,382819713698390024),(1619,118780098020886115820675078),(1620,215427259165951390382534369286),(1621,463918596079820825),(1622,47833453936665),(1623,140204578537530),(1624,563003286044188704),(1626,77380661308242536896708760),(1628,14462814860124271362078),(1629,463922444504735766),(1630,53332622319625),(1631,11953940565911115702281),(1632,59380607361033),(1633,1062977070777917636),(1634,720662262378004612),(1635,869290396399935622),(1636,12483108922),(1637,130299108040802),(1638,572010485097562141),(1639,140754467790941),(1640,572010485097168925),(1641,59380608049203),(1642,3984965149813551693844),(1643,563009333223923732),(1644,4501284809600976265242),(1645,628950013591906851331667361990),(1646,69827176415297),(1647,572013784035156041),(1648,572025878662840349),(1649,2150158270771006118236879430336518),(1650,9445881518899301408958),(1651,184663529318694929),(1652,1130529414847176891),(1653,970583378695953346030236467206),(1654,8389451877),(1655,130303806234786),(1656,4685972948162437439538),(1657,8523669563),(1658,126456722931761),(1659,116561118134321),(1660,117660629778481),(1661,69827377799233),(1662,139100973129882),(1663,1582191375003184548196083315113988),(1664,562996688168656921),(1665,77078245480477031539237026),(1667,139649319321726),(1668,8523849788),(1669,8523849793),(1670,121504424362044),(1671,116009819324550),(1672,633902378359595186578265948374),(1673,69827377872990),(1674,468429892422901837),(1675,138549807693948),(1676,436900845800628241),(1677,60480119676993),(1678,68916889244808478203641988),(1679,1153060608667132061),(1680,68727664844892),(1681,69827377799260),(1682,1153060609606901989),(1683,60480119676975),(1684,60480387555345),(1685,495452589698654230),(1686,1144042962843959422),(1687,866596112242180292797012377630),(1688,563003834994483250),(1689,1031443076219551945),(1690,57177826205703),(1691,15052975561944064507934),(1692,76773689357481981665902718),(1693,65289927305007552445538363),(1694,572013783833624617),(1695,328785314934104086),(1696,563009333559402556),(1697,1144039656389091391),(1698,121504558719041),(1699,21104030009138004581916154997170749446),(1700,2069021206830676991341282241749014),(1701,121504558719084),(1702,633902378248878685642005397662),(1703,120409275457693),(1704,1126029112412430511),(1705,129205569806511),(1707,436871705521209361),(1708,69827176415279),(1709,468396903785177096),(1710,468414496172720145),(1711,529870376669163829950157144080),(1712,59380608049219),(1713,55531042054185),(1714,15090098717725802151940),(1715,1148557007496159389),(1716,572017082570080347),(1717,69823149383711),(1718,2576128492272046993798200681635846),(1719,468429892288192517),(1720,8523309094),(1721,990904078744895620),(1722,140754468946125),(1723,968391031631978653),(1724,68726456885316),(1725,10847144907794861588519),(1726,436900847075696665),(1727,17946687551394140407802964222182359046),(1728,572025878663061566),(1729,968376734759198867),(1730,1153060607123480733),(1731,468430990793367593),(1732,1153060607928787101),(1733,807168341448950607077274099729),(1734,515036254982392440547541647401),(1735,47834460635161),(1736,110621361574202983892459559),(1737,8634058128326315778182),(1738,4362412057),(1739,563005484463104005),(1740,2109563737374949339149934501429252),(1741,9335106465120168443968),(1742,8389402653),(1743,76473192162263870943240276),(1744,9372085521654668328988),(1745,2550341651),(1746,1053962173263970376),(1747,619041656910199498721222525084),(1748,124807120502938),(1749,486445941139349577),(1750,9335047913369357680668),(1751,31435871780660140518457367),(1752,1153060607123234942),(1753,1108004270019068039),(1754,2109623164542386594285947847835656),(1755,9076770979995400216723),(1756,123616244075262640916799494),(1757,105007723020336),(1758,1204381815134998452524159677858376845160202280),(1760,9224425983633735925922),(1761,69823350833181),(1762,53330676506653),(1763,69827377766429),(1764,990910679573143685),(1766,14647039066893768007684),(1767,139104060407995),(1768,572013783833829398),(1769,108312768168070),(1770,6979657766),(1771,17946687553875460726384992395917836292),(1773,85772174950428),(1774,1053968771273293926),(1776,1053968221517553861),(1777,1053965472738410592),(1779,1053962173935091798),(1780,9372085528807870210174),(1781,76473081517829325820862550),(1782,1053963823134769180),(1783,121501874036756),(1784,11275534401),(1786,1031445275444158597),(1787,70126220825193096992505881),(1788,43985364631620),(1789,9335083946572275925189),(1790,495449290224181289),(1791,1139529467276329117),(1792,1053967671761666148),(1794,4362567727),(1795,1053962173263577112),(1796,1139528917520195737),(1797,8412706208291128672397),(1798,130299107868713),(1800,1139523416405287057),(1803,8412706206641659904141),(1804,1139545961427427538),(1805,15053106174029839581250),(1807,76776124724059364455612608),(1808,14361993223),(1809,53332622581777),(1810,69823350775837),(1812,119686534126683053747314694),(1813,563003285440004155),(1814,8264979084378001383465),(1815,9335183033461733294293),(1816,959382183109755037),(1817,2535494342074613157971241952583686),(1818,130307900006554),(1819,125906967478336),(1820,1139548709803753685),(1821,572014334193737793),(1822,9372085537604164616384),(1823,6308945927),(1824,76776124651994073097543806),(1825,572010484828979225),(1826,117656267792451),(1827,3837359668175709741073),(1828,499956188252192790),(1829,237708970836498079318198657033),(1830,1026937271796375576),(1831,105007723020329),(1833,89070643503128),(1834,125909114962016),(1835,69825901346878),(1836,116559575138388),(1837,105564458860608),(1838,123156644905056),(1840,116558500888616),(1841,382851050518061083),(1842,69827377504297),(1843,35736879628317),(1844,1134991223099465768),(1846,507911),(1847,14794851747651721478204),(1848,31435650401695414199042065),(1849,423386199232077855),(1850,9224444023324234522794),(1852,633902378211877104504580563101),(1853,118761551708293),(1854,1026939476592181448),(1859,68726859563056),(1861,69825498456093),(1864,855786744074911891),(1868,61027056500783),(1869,9298154421375527026716),(1873,126459206320230),(1874,468429893161099269),(1875,1126035162478100684),(1877,50583642480660),(1883,76473782453542039564976260),(1885,16040902827)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2482532 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268c36f87971821 0x23946b48c710c16 0x1fd425a84f715be 0x1a3c1e088d3114a) (w 0x287e30d8ae69373 0xab2513c0a511ee 0x9f4226824b0cfe 0x23940aa806f07c6)) (q (w 0xc4c18c8299144e 0x14240558c8c94e3 0x55454b86df00c6 0x29c443782cf05c6) (w 0x215445287f50632 0x26e434783c10532 0xa6c40d80a511ee 0x32346718c1a94e3))) (q (q (w 0x1b7c28885090c6a 0x351a58ac68f152e 0xccc5364b838db6 0x10a46bb844d117a) (w 0x6045c18c3911de 0xb2c17482eb063e 0x26e42e8868f162a 0xf04482898714e2)) (q (w 0x29447b81831206 0xa6c40d829910aa 0x26e63fa88a511a6 0x26e4513ca2711c9) (w 0x60c48189050d1e 0x3aec0928d4c9373 0x224c179888f1876 0x29c650e886e94db)))) (q (q (q (w 0x2940c1890314da 0x261e4dc89870762 0x240a152c2bd0549 0x24124dcc18314e2) (w 0x186c05881551a96 0xab4125827d14da 0xa6418c83131a9e 0x2a8c0c18903014a)) (q (w 0x2b7a058c9871372 0x14445f68bfd0992 0x25c54b86df0a12 0x1e2417982f1120a) (w 0x3544663831f0596 0x22943fb87f50bc6 0x29447b81831206 0x2c44c389b91546))) (q (q (w 0x12cc2728a268163 0x360428288ef085e 0x353c48282cb152e 0x2c46ee81c9056e) (w 0x60c48189b91546 0x2c64c380a511ee 0x72647b8dc71071 0x297c0e488651209)) (q (w 0x206c41c8a8b10de 0x60c48180b111ee 0x1c02058c29b014a 0x1b4c05880a50d66) (w 0x72634d89668307 0x1eec04a802b016d 0x20e46288125029a 0x14e429b819307fe))))) (q (q (q (q (w 0x354410f86cf096a 0x21bc67e82ad15ba 0xc6c18b87f70392 0x60c48186a3063a) (w 0xa6c40d80a511ee 0xba40b2421f8162 0x199430e8c7082cb 0x1b3c25a826b16be)) (q (w 0x1a8c18b88d315ba 0x206c2e88165166e 0x1fd414c88550536 0x2c40c189030a12) (w 0x87c28885e3114a 0x2cba125c0a511ee 0x2baa189c19d168a 0x2e1c30388fd14ba))) (q (q (w 0xc4c29e84b50d9e 0x59459b824b10de 0x174410f85090a22 0x1fd40c189030d46) (w 0xa6442a88d3114a 0xa6c40d80a511ee 0x186c58c41838bc6 0xa6442a85d1043f)) (q (w 0x60c48286fb1206 0x7b4384424b8162 0xc6614c88550ba2 0x1a4c25c850b0941) (w 0x1c7426c81630182 0x1ee429982890f2e 0x191c53787b30f62 0x9ac126865f17c6)))) (q (q (q (w 0x101418c80c18c36 0x240c2e8824b081a 0x178c0c189050df6 0x215446988a50fea) (w 0x206c05288f70532 0x1ae20b1c0b10536 0x3020c1c6930972 0x19b434882170492)) (q (w 0x9ac5f1861b0cbe 0x30610f8405081a 0x1c40e68ea303c5 0x314415b81551bba) (w 0x21bc25a86ad055a 0x20e40608a1b0d72 0x1c043698d9d0c36 0x234c45287f50d66))) (q (q (w 0x17440b1831d062e 0x29447b829910aa 0x306058829b1036 0x86466882c90461) (w 0x33ac3ad87610f2e 0x101429a8635165e 0x2f8c333865f081a 0x22943fa826b049a)) (q (w 0x24140b2830111a6 0x174406089030df6 0xa6c40d80a511ee 0x92e14c88550162) (w 0x934333840d1829 0x2444623879704d6 0x234c45287f50326 0x29447b85d102ca)))))) (q (q (q (q (q (w 0xa6442a829b1036 0x33f408b86990d2e 0x2414125869b10de 0xc5c06089030df6) (w 0x18a447e42b78162 0x20e46a78ddd0aee 0x1a6c367886f056e 0x12d4125868d0cd2)) (q (w 0x21542e88163062e 0x240c37d89050532 0x8d2125c0b10182 0x1ac3b0820f0592) (w 0x304435382ad0326 0x30ac437853905d6 0x101431a8b2f16a6 0x2f8c333865f081a))) (q (q (w 0x234c45287f504d6 0x24140b283170602 0x174406089030df6 0xa6c40d80a511ee) (w 0x92c14c88550162 0x311c3cc84da846b 0x2f64492870b086e 0xc4c29e84b5079e)) (q (w 0x7a428485e50ca6 0x35c40e486df01ca 0x21bc34d82e3139e 0x241446988a50fea) (w 0x206c2e889030df6 0x2fe4304822a8497 0x2dfc06b834916a2 0x13d441c88e50326)))) (q (q (q (w 0x35a46ee83c109f6 0x92c6e784b51576 0x24140b282350c0e 0x1fd406089030df6) (w 0xa6442a88d3114a 0xa6c40d80a511ee 0x2960b180b1062e 0x2944438a4d10dd)) (q (w 0x113c19989748163 0x8c2060c4eb090a 0x232410786931c36 0x3264165871d055a) (w 0x99c4628c550826 0x8d614e881a82c7 0x234c45287f5119a 0xc22125c0a5110e))) (q (q (w 0x10dc1618a43133a 0x174413a88d3114a 0x294443824b10aa 0x24c63d8c9a856f) (w 0xadc47282c3191e 0x234c125885504ea 0x29444387f5114a 0xade1628c368497)) (q (w 0xb5c3cb8aab13a9 0xc44647809318f6 0x183c00688b31c0a 0x174415b83138586) (w 0x92c46988a50fea 0x8d2125c0a5110e 0x8d60528887001a 0x8d442a82750495))))) (q (q (q (q (w 0x290a11ac0a5110e 0xadc161824b8612 0x22943fa82750ba2 0x8d4052888711a6) (w 0xa740a4881a846b 0x221c46988a50fea 0x52611a8855014a 0x299a11ac4131c65)) (q (w 0x30440d831999a6 0x1a2c3c788fd1216 0x183c472809911de 0x373c482860705b2) (w 0x221c6c484f30df2 0x52448186a7014a 0xb0441c40c18162 0x29444380c10943))) (q (q (w 0x7340e78ab88967 0x221c47e81e31a36 0x52448186a7014a 0x73e42a85d10162) (w 0x245452880211259 0x360c16588ef0eb2 0x73c75180b918a2 0x1b1c2e882070402)) (q (w 0x12d435388d3114a 0x99c27d84e71bba 0x524481829d10aa 0x221c006881b0162) (w 0x24cc4df41cf814a 0x9ec485814b029a 0x181c3138e3515ba 0x2c435387f70d96)))) (q (q (q (w 0x240c27d84e71bba 0x221c42a82670292 0xe24323468b814a 0x290468d81ed13d6) (w 0x23f410382010c2e 0x73c00e81e10ba2 0x377413385e30d16 0xa7427d84e710aa)) (q (w 0x52448182c11072 0x3440d8465120a 0x221c25988f711ca 0x44c1cd41cf814a) (w 0xb401885df02aa 0x120424d468b83c2 0xd862ef83610736 0x3a8c579812f1bb9))) (q (q (w 0x22f43458361170e 0x199c02283ff080e 0xa7442a85d1040e 0x1a9c67a82c11072) (w 0x181c47b800d1036 0x240c05881cf1b9e 0x221c25988e50292 0xb0444341cf814a)) (q (w 0xb46b94361814a 0x126e1d888a70256 0x1141998b7b1179 0x15ec2e0866706e6) (w 0x21542ef8429040e 0x33d437281d50cc6 0x23f448587050f76 0x35cc5c38add024e))))))) (q (q (q (q (q (q (w 0x2eb425988f71bba 0x294443849b0c0e 0x73c1b088391b9e 0xdce05881491206) (w 0x343c2efc113053d 0x225c0aa844f085a 0x6a2331c3e907c2 0x1c1414f815505f2)) (q (w 0xdcc56e81db005a 0x20e424d86631bba 0x1fdc5d68dcf06c2 0x2c40a48903014a) (w 0x12821b0c1cf0966 0x221c0e7836109f2 0x73e0a48903014a 0x29444384f90275))) (q (q (w 0x52448184eb11ee 0x221c67a83108277 0x2b721b0c1cf014a 0x198c42a8ddd1c9e) (w 0x20e440d8b69053a 0xd840c08199033e 0x73c05288870fee 0x524481813b1b9e)) (q (w 0x33d418543738162 0x23dc37c890505b2 0x221c09d8bad06e6 0x2c40a48903014a) (w 0xa746d3413b839e 0x35d4365851909be 0x1a9c06086f9175a 0x206c05881491206)))) (q (q (q (w 0x2394006860f120a 0x30605288870276 0x16459b80211729 0x343238dfd0cca) (w 0x2e6447e414984ea 0xb2c4178ea30292 0x9d42e888b3040e 0x66441c829d10aa)) (q (w 0x1c643dc872306c2 0x1fd47028a150e3a 0x206c05888d3114a 0x3154006860f120a) (w 0x23dc0e7813b11ca 0x29605288870182 0x2c6214847b0891 0x197a060c5050391))) (q (q (w 0x4ee5ef8c8d047a 0x61c646823d0cc9 0x1434265853b1a32 0x5262038ccd01e6) (w 0x199a0e7c60b1249 0xaba1b0c40d04ee 0xab21b9c01512d2 0x1bbc3788373153a)) (q (w 0xb5c55543738d5a 0x12ce2e283108943 0x1a1c0528e570ffd 0x2b7411145198d12) (w 0x2340098947055a 0x182e37f8d888b8b 0x44345c60f0f8d 0x78a382c0130012))))) (q (q (q (q (w 0x138c1df470b8f1e 0x256c3668d750c4e 0x2400887ab0df6 0x1fca3acc9290026) (w 0xcc15b47898b86 0x1c2a3ccc7d70fc2 0x290a385c0130012 0x17ec51747bb96ae)) (q (w 0x33f4156814b0446 0x1a8418787cf0596 0x1eec1338a43056a 0x6040df829d0f96) (w 0x3f4046808b010a 0x4c00480110f7e 0xa6c01e803f022a 0x3a40c58108837f))) (q (q (w 0x2be40758a388f77 0x206e37d86cc8feb 0xfc33d867f151e 0x112241cc08b0086) (w 0x25cc298845b0836 0x21407587f50212 0x1fd625a808d0116 0x23400982cb0565)) (q (w 0xef43e785190cee 0x1ffc29489d90392 0x2144ac82b38d0e 0x11b4282808d0116) (w 0x36ca28cc043007e 0x1f4c3fd88390566 0x14643e3800d098a 0x6c046808b010a)))) (q (q (q (w 0x12d400980090022 0x10c01f846d0a0a 0x1fcc309865c8567 0x17fc2d48de10b5e) (w 0x1eac37b8ebb0c62 0xab422d852f0a1a 0x26a422784490836 0x2400884c512e6)) (q (w 0x21402180410026 0x146625a808d0116 0x32f46e88c8516b1 0x14345f582eb05d2) (w 0x14643fd83930ffe 0x4c00480110036 0x149c16587eb096a 0x28743fd48398116))) (q (q (w 0x21563d586f10df6 0x43441c885f139e 0x3ac04281810382 0xb2c00480110fd6) (w 0x394c159808b0a4e 0x1f4a0e0c013037e 0x217c16689cf10aa 0xb2c00980090022)) (q (w 0xb2c28c87fa9073 0x3ac04585271072 0x6fc72982b30fd6 0x4c00480110036) (w 0x21560988cfc8a33 0x3adc432c08b0022 0x149c0e088390a32 0x3ac25a808b010a)))))) (q (q (q (q (q (w 0x6fc72982b30fd6 0x70616580130012 0x143436686fb0f55 0x131457c87d30ff6) (w 0x260c28cc7c7001a 0xacc3f584b50382 0x4400d81bf1ca6 0x1c3a0e0c0130012)) (q (w 0x131457c87fb0a1a 0x240088b030f8e 0x1fea41cc4b50026 0x3426287d30726) (w 0x4c00480110036 0xbcc3e94393896a 0x4c43fd830d19fa 0x260c09a84cd028a))) (q (q (w 0x1cec1c9897301be 0x1f3c08680210e2a 0xa1414085310f56 0x299c6378e430506) (w 0x22c04287d70066 0x1fac07584b5011a 0x4c00480110036 0x19ec22485188727)) (q (w 0x1fd441c83930382 0x6c25a82b30fd6 0x6fc72980090022 0x2afc10041c18026) (w 0x16dc3e5892d19fe 0xcc34280a50532 0x443d587d70fc2 0x224a159c0130012)))) (q (q (q (w 0x21400987cf153a 0x1cb21c9c08d0116 0xcc16f8695038e 0x71e06c87d70fc2) (w 0xb2c15986f70726 0x206c3fd80d101b2 0x4c00480110f56 0x73a159c00d0fa6)) (q (w 0x19b414186b90fc6 0xcc4d182b314ce 0x107407587d70fc2 0x143c28280d101b2) (w 0x1eac40d87fb0a0e 0x240088af90a1a 0x343e98a510026 0x1ae438d8e1a839f))) (q (q (w 0x1f84019866d0506 0x7c43e542b38fae 0xb7e34280a50532 0x9144d181c70ed1) (w 0xcc1598293052a 0x3406880d90fc2 0xe5419d87dc838f 0xefc31384190fe6)) (q (w 0x1fec4ad84fb09ce 0xccc3d581cf038e 0x1f4c286850f0a0e 0x2be420e8ab30f6a) (w 0xf45bf800d14a2 0x4400d80850086 0x394c07581c10012 0x2920e3c013037e))))) (q (q (q (q (w 0xefc3f98aef1456 0x1fbc40d84f50eb2 0x73e36980430082 0xabc09889f91305) (w 0x4d454587cf05e6 0x23404580850022 0x16a41b280a48727 0x78c40885810fba)) (q (w 0x106c33d89190532 0x244d4844f0892 0xd9602180410026 0x24e433686550d71) (w 0x7c42df82950402 0x2bbc05282990f96 0x1af220cc0430082 0x10641df4519857a))) (q (q (w 0x1ed41b284f709ca 0x6c0e787fb0726 0x3ac0e080090022 0x25cc00981bf1ca6) (w 0x214046808b038e 0xefc2f18b36839f 0x1ed422484a909ee 0x64c20d8423055e)) (q (w 0x14dc22d87cf0596 0x390c17582e9129a 0x73c3ff850d16d6 0x4400d87d70066) (w 0x394c07581c10012 0x71c4b98013037e 0x73e042808d0116 0x42408680210e25)))) (q (q (q (w 0x1da4176819d0ece 0xd963eb87e10066 0x21920e7c1cf0fa5 0x8243fd87ef0b8a) (w 0xb2c16682d50f9e 0x826046808b010a 0x14cc187823b0e59 0x141c0518209052e)) (q (w 0x43429c853d0042 0x67c48a894d0212 0x3ac0e38973039e 0x2143eb87e10066) (w 0x4400d808d0116 0x4c0df8e530012 0x128c0a841c78382 0x80a0e7c9d90a52))) (q (q (w 0x1f2c1ca892d0dea 0xa641998027020e 0x106c5a1843d087e 0x1a1c4ac84710f8e) (w 0xf43eb87e1039e 0x62c0ce81810116 0x67c3e9853707fe 0x141429c81930f6a)) (q (w 0x704021803f08da 0x4c00d81bf1ca6 0x71c3f580090022 0x1ffc5b5885e838f) (w 0x2400886a90d5e 0x19e41df41cf8026 0x2be43e789730d62 0x22c042850d16d6)))))))) (q (q (q (q (q (q (q (w 0x11c43f581cf011a 0x10c33f803f0cee 0x1fec28c885e8413 0x8243d586c30d5a) (w 0x394c0e081c70d1a 0x24008801b037e 0x38c43da41bf8026 0x217c1df8a8b069a)) (q (w 0x1a8435686ab0ff6 0x19fc00980090022 0x2942c982948383 0x18c422d838b0ce6) (w 0x1ffc61c850d17d6 0x19dc34681cf0382 0x70607580410cfa 0x32446ab85db0f95))) (q (q (w 0x164c31887f716b2 0x19cc33582951872 0x2fac22d82e905d6 0xdd4075850d1c86) (w 0x149c1c7862e838f 0x1a1404586f71922 0x1c6c0248330839f 0xcc6ab81e90e32)) (q (w 0x1dfc12287d70fc2 0x2e7c2bb42098ef2 0x1f2c62d87f30b86 0xda434287790412) (w 0x1043eb87e10fee 0x24008801b0086 0x2d92104c3750026 0x84566438f833a)))) (q (q (q (w 0x1f5c01984d90662 0x15e40ee87f28663 0xe4a28cc0230727 0x22ac28c810b004e) (w 0x7cc3e5838f0662 0x117c104858b03e2 0x6c0e387ab06ea 0x19bc00980090022)) (q (w 0xa541228423084a 0x8263398a6701d6 0x359c3fd8e1b0d71 0x64c29887d30f6a) (w 0x443d587d7033e 0xcc38e80130012 0x16a198c7e1048a 0x4240868021125a))) (q (q (w 0xcc395871f0662 0x16e12287d70fc2 0x1fcc198c5c30cc9 0x1a140e78c5b0c62) (w 0x73e0df80430082 0x276c2ba83cf1885 0x113419983510fe6 0x106c3f0803318f2)) (q (w 0x11321c9c4b50cde 0x7cc1c985b306a2 0x14f425a81cf014a 0x43401080a10146) (w 0x355c0ce87cb0212 0x824287845300b6 0x108c53382950596 0x106c339866b084a))))) (q (q (q (q (w 0x1eac1ba80eb08a2 0x6c0df81c1038e 0x16e00980090022 0x24e41248c9718b1) (w 0x443eb87e1052a 0x24f40508ba6839f 0x7c43e585190bba 0x73c12285930b22)) (q (w 0x10c01e87e106a2 0x16dc22d850f06ea 0x4400d805b1232 0x1144248848d0012) (w 0x4c72980eb037e 0x24f40508aae839f 0xdd43f082450b26 0x14f40a280be83e7))) (q (q (w 0x28c39d83110212 0x1c541b28c4d0142 0xa0461f82491156 0x24e43368283050a) (w 0x1f2c28c81f3052a 0x73c3f985b50aae 0x1f5c3f080330b6e 0x143c48c81c7086e)) (q (w 0x1244246805b08b6 0x394c07581bf08a2 0x4c00480110036 0x19741e183468143) (w 0x170c5cf85190aea 0x316c2d487f30aaa 0x1043eb87e10bb6 0x328a0a2c3750086)))) (q (q (q (w 0x5143e58d570092 0x1de437b87710c62 0x1fdc1b486850eee 0x1f5c01982cb0142) (w 0x71c3d5843706ea 0x143c28289190382 0x123402d845b0a0e 0x3ac0df84510922)) (q (w 0x24008801b1ca6 0x1f8432140a18026 0x1dc40a241cf8fae 0xda434287770ef2) (w 0xdd412381f50fee 0xda43be81f6828b 0x133440d87fa83e7 0x14f405f87d3096a))) (q (q (w 0x6744ee80a30e76 0x16dc28c88ab0e2a 0x73c3e5814503e6 0x19b43388283050a) (w 0xcc0508a67052e 0x1eac21b83750fae 0x143c48c81c1038e 0x123402d845b0a0e)) (q (w 0x3ac0df84510922 0x24008801b1ca6 0xa643e940a18026 0x7c45ac40bf833e) (w 0x3ac5338295048a 0x1f3c1118892828b 0x1f2c0a282810832 0x1ed46b387fb017e)))))) (q (q (q (q (q (w 0x67c0c985310fa6 0x143c050810d033a 0x21402d891908b6 0x1234075808d0116) (w 0x12440e387ab06ea 0x6c72981bf08a2 0x16e00980090022 0x48456f8bbd1c35)) (q (w 0x64c0cf87d70ed2 0x91439887470e3a 0x62c3f0819d0066 0x38aa050c4c51686) (w 0x28605080bf857a 0x234042829904f9 0x273c3d586fb063e 0x70600980110012))) (q (q (w 0x24b20e3c2990f95 0x1f843eb81c70092 0x36449681c683e7 0x45c5a581f30216) (w 0x1fec0e087cf19fa 0x1f5c23c87c70142 0x6fc046808b010a 0x1f4c0c0805b0fd6)) (q (w 0x6740c582cb033e 0x24008801b1ca6 0x2c92050c7e10026 0xa643e581f11622) (w 0x67c3e9818b033a 0x2400880130036 0x91405081c18fba 0x394c02d8293052a)))) (q (q (q (w 0x28243fb40a18026 0x170c2db81c78fe6 0x28243f941f38082 0x7c458e87f71ade) (w 0x1043eb87e10406 0x172c2df81c68413 0x1f2c10481c78082 0x6fc23c87c70532)) (q (w 0x1f4c0ce805b0fd6 0x24008801b033e 0x4c72980a1020a 0x5541f18a8c8413) (w 0x8ec0e0436589ee 0x1f2c3ee8a450406 0x1f4c02d82990dea 0x24008801b033e))) (q (q (w 0x41410480131ca6 0x2860098e530142 0x29144fe8b0d0405 0x31643f9410580aa) (w 0x442ea85c90383 0x8ee02a8aec8413 0x8241c9c2990f96 0x141423a8689014a)) (q (w 0x10c01f84b50a72 0x6fc23c87dd0852 0x6c729805b0fd6 0x114e00980090022) (w 0x181c31086cf0ff5 0x8ec62c87f313da 0x4433b8689014a 0x26340e044918412))))) (q (q (q (q (w 0x70610480110476 0xfc1f5c49107d5 0x11e43ee84290086 0x394c02d87eb037e) (w 0x4c00480110036 0x1246050845388a6 0x6b458084f90f69 0x1ffc14f82d91262)) (q (w 0x14e428284750d0e 0x394c021803f096a 0x4400487bf0852 0x10c01f83eb0026) (w 0x394c00480110036 0x11e43ee84290026 0x6b602d87eb037e 0x1f2a1f5c0a10922))) (q (q (w 0x1f8406c82991b32 0x124600687d30fae 0x19bc10887350149 0xa6421f87cb0836) (w 0x196c32984910a0f 0x144428281f3081a 0x1ffc29c853d1686 0x181c6e7895b096a)) (q (w 0x1fac3f08033007e 0x124600687d306ea 0x1f84019803f0a0d 0x179a283c3750fd6) (w 0xa643e58519925a 0x1444646850701b2 0x1f5c3f080330a12 0x14145a1800d0fa6)))) (q (q (q (w 0x2612283c7eb03e6 0x160635386870df6 0x1ffc2068acf0a0d 0x14e429e85050b02) (w 0x124c050805b0fd6 0x1f1c00687d3037e 0x4400d8e5307d6 0x1f2a283c0130012)) (q (w 0x18d46b687f70b56 0x14bc32e8667138e 0x14be02087d70066 0x4ec07482eb0525) (w 0x7cc297853b081a 0x373c40d87ff13c6 0x141c25a84c3096e 0x1f8401986a70922))) (q (q (w 0x28402d87eb0fae 0x343e981bf0926 0x6c72983eb0f8e 0x4ee00980090022) (w 0x1eac0f9c70f1035 0x124600980090022 0x1bec495897f0dd9 0x443d5870f0d0e)) (q (w 0x141e3f580130012 0x29406c83c314e9 0xe2c21f843d0cea 0xcc340841b0cf6) (w 0x14be5a180410fc2 0x160610886390149 0x1a6c12186310a5e 0x14f428285070a12))))))) (q (q (q (q (q (q (w 0x1f4c3f5803f0a72 0xfc2c0452f801a 0x19d42c780a48b03 0x1a0420d867b0716) (w 0x72431885050b02 0x12446b8869b0486 0x4ec42f852f096a 0x28402d87eb0082)) (q (w 0x343e981bf0926 0x6c72983eb0f8e 0x4ee00980090022 0x142428883c707d9) (w 0x13143eb803315be 0x85c0b585188717 0xa642d787cb06ae 0x10f406c8333072e))) (q (q (w 0x1a1c23a841b087e 0x14141ff838b0f56 0x1314658853d1686 0x1f8401f813b0ff6) (w 0x1fac021803d0fae 0x6fc24980a100b6 0xfac3e3800d0fa6 0x24008801b1ca6)) (q (w 0x5945a640a18026 0x10fc3e585311662 0x1f4c3eb87e10532 0x2bcc1df413b801a) (w 0x178c3f986a70bea 0x13145b182870ff6 0xe2e3eb87e10066 0xd5c4558c11179d)))) (q (q (q (w 0xa643e581c70716 0x4ec06c8ca70e36 0x2dcc24987d30f6a 0x1f840198437001a) (w 0x1fac72981bf0fae 0xa1414186730cda 0x23405082810f9e 0x6c288808b010a)) (q (w 0x141400980090022 0x190436f413b80b6 0x10044558c11124a 0x37c0c9853d0812) (w 0x4461f87150e76 0x1f8401980130012 0xa14141866d0fae 0xd5e01381c0838f))) (q (q (w 0x12d454683330381 0x2847298357038e 0x4400d85110a12 0x1a2405280130012) (w 0x141401f842908ea 0x25cc23c87dd0086 0x214046808b0276 0x71e02d87eb037e)) (q (w 0x14436f86451155 0x424087828d0096 0x19b400980090022 0x1f4a028c2850506) (w 0x71c028819f0726 0x1f7434480a50b7a 0x25cc214847908ea 0xfc28285110276))))) (q (q (q (q (w 0x24008801b0086 0x1fac0098e53037e 0x21404680a100b6 0x11e44b940518116) (w 0x12c01187dd0882 0x23404580850216 0x8240e08db48277 0x9c4b984790fba)) (q (w 0x22ac09d80d90042 0x1b84175828d071e 0x4400d80511ab2 0x4c72981bf0012) (w 0x19cc336805b0fd6 0x23405082850506 0x1fca028c08b010a 0x1fdc2b282090af2))) (q (q (w 0x321209dc02706ae 0x1c5439d80df0326 0x11d434185050276 0x1f7424984370852) (w 0x10c3eb8033007e 0x19c472981bf0036 0x1fac34382850506 0x1443d586ad00b6)) (q (w 0x1f3c00980090022 0x21404680a10502 0x2ccc34140df8116 0x340a09dc013011a) (w 0x224c179813b08c2 0x11e43e3800d0fa6 0x1a1c72981bf01be 0x1eac356805b0fd6)))) (q (q (q (w 0x4c004801100a2 0x23405082810f9e 0x1fea06fc08b010a 0x29cc3e984b50922) (w 0x25a209dc00d087e 0x32120e0c88f1ace 0x440e087bf033e 0x70628280130012)) (q (w 0x25cc3df819f0359 0x19cc02880df0276 0x24008801b1ca6 0x21404680a10026) (w 0xd941df41ad8116 0x224c22986010302 0x1fec52f87b5035a 0x1a0c28285250382))) (q (q (w 0x10a423c84750fba 0x1ab406f813b12e6 0x1f3c02887ab0d0e 0x1fac05086730502) (w 0x10c01f8e5300b6 0x6c046808b010a 0x6fc00980090022 0xefa02dc29b00a3)) (q (w 0x199a050c4e509ee 0x1b3c303840704ea 0x304c3fd8ded0d42 0x1f5c3f082cd0246) (w 0x4c00880090f7e 0x10c02087f715de 0x1fec5ab816281bf 0x1f8401980a10e16)))))) (q (q (q (q (q (w 0x1ed2050c7cb0fae 0x1f3c35680a114b2 0x1fdc3428aef01be 0xcc3e586f504e6) (w 0x10c02087d70fc2 0x1f74046808b010a 0x6fc23d87eb090e 0x6c3df805101fa)) (q (w 0x16c00980090022 0x292050c051053a 0x139c1df8aef13de 0x78c579807302aa) (w 0x21402180410f96 0x4c00880090f7e 0x14407e829d0d42 0x1ed402881bf0226))) (q (q (w 0x16c00980090022 0x10f4013859c81bf 0x19cc1418285087e 0x39ba091c7d70066) (w 0x2ec06e873b16ae 0x2ee3fd80ff0fc2 0x2ec09dcb5715fd 0x1fea05dc7fb098a)) (q (w 0x2d5c554413b8276 0x2843e387bf098a 0x4400d80df0ff6 0x4ea0b1c0130012) (w 0xa4c0b180bb004e 0x131402880ff0246 0x37c3fd80a10f8e 0x24008801b0f7e)))) (q (q (q (w 0x2c8c23a40bb8026 0x1fac20d83050d0e 0xfc559843d1552 0x2843e384c50086) (w 0x4c00480110036 0x37c5ab87be8247 0x4ee00980110012 0x326c4b1830708ad)) (q (w 0x31ec3608691079a 0xb5c091813b0d6a 0x1efc07e80bb05aa 0x1443eb87e10066) (w 0x1f1c06f87fb098a 0x24008801b0142 0x286028829b0026 0x66414e8e670f95))) (q (q (w 0x6c05080510f7e 0x16c00980110012 0x16e4e7885e80a3 0x1bfc24880a1975a) (w 0x2b8421f87fb096a 0x2400880eb01ae 0x2ee20e80510026 0x2ee05d829b0f85)) (q (w 0x1e2206fc5d10f95 0x3222091c0df03ba 0x13cc3fd813b8c26 0x443da8123096a) (w 0x14405d80130012 0x9b420c87aa82c7 0x7742eb87cb014a 0x3ac3ee81630fe6))))) (q (q (q (q (w 0x12d41af84f30ff6 0x443da829b1ca6 0x14405d80130012 0x144c1598a6682c7) (w 0x57c3e587ff0a2a 0x1fcc08685d915de 0x32ac19d83790fee 0x1f5c3f0803302c6)) (q (w 0x2be429680430082 0x36420e80eb08ba 0x2acc27987fb14a2 0x48c25a835f1686) (w 0x443da829b1ca6 0xc0405d80130012 0x17dc1ad416380a2 0x1fdc3f9856b0b4e))) (q (q (w 0x1041ba8cab0676 0xe620d6c4370086 0x6b43ee83970a7e 0x13c4559833302c6) (w 0x10c01e84b506be 0x1ed414d8e5300a2 0x4c00480110176 0xe5c208807282c7)) (q (w 0x1440428043007a 0x2455983330fba 0x1fec34e87fe835b 0x6b455686ff0dfa) (w 0x14140dc87dd02aa 0x1ed414d8e5315f2 0x4c00480110176 0x2b920d6c05102c6)))) (q (q (q (w 0x1f5c3f086350c72 0xa2c2c88674837f 0x14546a441c19272 0x7043fb85db0f96) (w 0x145c0df8c4505d2 0x1fec3ff84cf0d1e 0xcc55686ff0dfa 0xc0429687d70fc2)) (q (w 0x1f7420e80eb08ba 0x4400987b50372 0x2be424b85050012 0x193c2f18796838f) (w 0x1fdc1b485a70eee 0x1a3c0df8c450382 0x1043eb87e10da6 0x6fe075808d0086))) (q (q (w 0x1bcc05282cb1c91 0x186c32e86311922 0x1eac37e854f07fe 0x2400884cf037e) (w 0x1414075841d0026 0xb720e0caf9092e 0x2400886ff0142 0x71c0df40a18026)) (q (w 0x144c20e845d035a 0x1a3c09187e315f2 0x3ac0b180a10ff6 0x2ec3da829b1ca6) (w 0x14400480110026 0x105c1ee8154837f 0x6fc1ba848f0a96 0x6e42288437010a))))))))) (q (q (q (q (q (q (q (w 0x394c0b18af90a0a 0x4c05d87b50536 0x6fe02880090022 0xe441ba81c10359) (w 0x1bf42a6854f091e 0x2843fd81bf0f56 0x1174282812302c6 0xa6c72980eb15f2)) (q (w 0x4405d87b50372 0x10dc02880130012 0x26d2050c41d08a2 0x2ee3e1803d007e) (w 0x4405d82b70f69 0x1f8401980130012 0x105a05dc00d0fae 0xcc189412387ba))) (q (q (w 0x9d429687d70fc2 0x1f0c028829d0f96 0x4400487bf001a 0xa743e589ef0026) (w 0x243df800d0f86 0x1efc3cc80130022 0x4c00480110142 0x14405d829d0dea)) (q (w 0x2843df800d0f86 0x2ee00980110012 0x2bbc3f989ed0149 0x181c26f83bf0c4e) (w 0x1be436586cd1aea 0x10c02087ab0e1e 0x4c008800900a2 0x3428180bb0ff6)))) (q (q (q (w 0x2400880a10f7e 0x3043ff40a18026 0x10c01f8cb508da 0x1e5c2688b1a8177) (w 0x17c43d0879f0e26 0x274c10980e51796 0xb8c4e782430392 0xa043eb87e10066)) (q (w 0xaec06b869f059e 0x1eac29085068183 0x1fac00980090022 0x11f406087dc82c7) (w 0x14b40098e530176 0x1fec0b186ff0fd6 0x2ee02880a1127e 0x141405d847f08d9))) (q (q (w 0x24fc3fd81630392 0x1fac0288043007e 0xb2c69e40bb8142 0x3063448991014a) (w 0x134c18b8bad0ff5 0x19fc21f82af096a 0x1f2c06084710836 0x11b428289690532)) (q (w 0x4d4021803f0022 0xe0c19e892c8183 0x1f5c3f081050406 0x307450880e500aa) (w 0x2fe414c82090f96 0x35c060847d0fba 0x2ec3e789bb0ffe 0x394c0458085011a))))) (q (q (q (q (w 0x2843f580130536 0x4cc66240bb80a2 0x1eac29089bb1256 0x21400980090022) (w 0x3060dc87eb0116 0x10c020803f169d 0x58c5b780a482c7 0xb8c12185050c62)) (q (w 0x24008885f0392 0x2ac436f41ad8026 0x11d43188a9d0cfe 0x8ec3fb868902c6) (w 0x11b423e87dd0dea 0x1fec3478043007e 0x6b414c87cb0c16 0x1fac14d8e530182))) (q (q (w 0x2ec3da80510142 0x1f4c00480110026 0x2456881e282c7 0x6fe02180410026) (w 0x18c40df8b9b0149 0x1a3c0b185050dba 0x6b430587fb0532 0x4405d87b50182)) (q (w 0x1fac3e980130012 0x1ffa05dc0510142 0x11fc23685210e0a 0x1fac05d800d0f86) (w 0x10c01f84370142 0x33f43e740a180a2 0xbfc347869b0ff6 0x25a4282830119ba)))) (q (q (q (w 0x264021803f08da 0x36cc34387ff0022 0x2844b984770852 0x144042808d0116) (w 0x1f3c55b89908177 0x1f4c3c087fb0392 0x14144b487ff0176 0x36cc23686770d0e)) (q (w 0x4404c842908ee 0x25cc0288043007e 0x214046808b0142 0xabc30182228133) (w 0x2ee04680130556 0x13b40dc889b02a9 0x12c43578131077e 0x22c4b980110cfe))) (q (q (w 0x1ca060c085011a 0x13b40dc815515c6 0x23404280130012 0x6b656d822282c7) (w 0x2ec06082ad02c6 0x1ffc0e487cf156e 0x25cc02880130022 0x214046808b0142)) (q (w 0xbcc0d688928177 0x23404580850f9e 0x1f2a0d6c0110026 0xa6c14c8e5315e2) (w 0x6fe04c87eb0026 0x6b605d8a1d0359 0xbc6728aef1bc1 0x6fc22682df0fee)))))) (q (q (q (q (q (w 0x13b40dc81550906 0x10c02081ad12be 0xb2c20d80bb0dfa 0x116c33982951226) (w 0x25cc14d8e5301d6 0x214046808b0142 0x2643f5801300a2 0x1ed416382e08083)) (q (w 0x10e00480110026 0x146c176876b0f4d 0x299c14a816b048a 0x10c336868f093a) (w 0x394c075852d143a 0x1fac00980510536 0x10e3e980410132 0x2f740e78b470219))) (q (q (w 0x145c5338c45052e 0x1f2c06f87ff0596 0x30414c8893055a 0x1f8401987cf02c6) (w 0x3ac0208151026a 0xa6c72980990fd6 0x1f4c0dc852d0026 0x2844b9804309da)) (q (w 0x144042808d0116 0xb7c37e86f08067 0xa543d586ab0596 0xa044e7813314ce) (w 0x6e40a880330542 0x104282804309da 0x394c07580090022 0x2844b987d30536)))) (q (q (q (w 0x144042808d0116 0xce04c87eb0026 0x1e045d6805b1301 0xcc3fd86ff09d6) (w 0x1f4c14d8e5301d6 0x14400980090022 0x23404580a112e6 0xce04c87eb010a)) (q (w 0xbfc2e28adb1b81 0x13ac3538bad0df2 0x23404580130022 0x265c3f940418602) (w 0x7f404881dd0ffe 0x3fc180829f16ae 0x249c3e780410ff6 0x25cc01980990fd6))) (q (q (w 0x214046808b0142 0x399c3da404180a2 0xa743e580330302 0x6cc00880130012) (w 0x121401e803f022a 0x25cc02880410f86 0x214046808b0142 0x462b280a48013)) (q (w 0x292009c56b0149 0x16a405240338b46 0xfe2d280a4807b 0x292020c5a70149) (w 0x161c32640438b5a 0x16e2eb80a480a3 0x292042c5db0149 0x1a24052408b8bb2))))) (q (q (q (q (w 0x26634280a4811b 0x292050c56d0149 0x192c05240bb8c92 0x37e1b680a48183) (w 0x292099c1f90149 0x266405241638b3e 0x6fe50480a4835b 0x2920e0cad10149)) (q (w 0x2d7405241c7978a 0x7e658380a4839f 0x292104c8af0149 0x2e34052423b9712) (w 0x9ce60080a484db 0x292155c99f0149 0x2bec05242b396da 0xb7e2c38c6485bb))) (q (q (w 0x292170c94b0149 0x336c05242118422 0xc1e56180a4860b 0x292189cc250149) (w 0x29dc05243579bd6 0xd7e57780a486b7 0x2921b2cb3b0149 0x1b9c052436d958a)) (q (w 0xe2e70c80a486f3 0x2921c8cb390149 0x2e8405243939bee 0xefe2f580a4872f) (w 0x2921b8c3710149 0x286405243dd97e2 0xfae2c38eba814b 0x97207cc0f908e1)))) (q (q (q (w 0x2cd4223425d8806 0x1f9a1f6c52d090a 0x1f6400687c71a8a 0xb6449844098012) (w 0x1f1c1dd87e7166a 0x105e0048409001a 0x1f1c1dd82c10759 0x1f1a20cc009001a)) (q (w 0x1064004800d0fce 0xeb2204c409082e 0x343e38b351b8a 0x215220bc0090776) (w 0x7fc490808f05f2 0x1f9c27c84171652 0x1a841d783b90776 0x1eac004800d0f8e))) (q (q (w 0x7c404887a8882f 0x3ac13f89cb052a 0x2b5434380990f7a 0x1f9c25a8caf0fb2) (w 0xebc1dc800d0f8e 0x105c3d580090776 0x9fe25a8a7a8123 0x343e387e70122)) (q (w 0x105a048c0090812 0x24604887d90812 0xee41dd83ed0d15 0x1f5436980fd075e) (w 0xfb600483010122 0x14e2204c47908d5 0x42a20bc5111772 0x106660e8055150e))))))) (q (q (q (q (q (q (w 0x1b0208cc2bb0231 0x244904453898a 0x256004809488af 0x2682178c00905e1) (w 0x244d244618012 0x11d600489be88e3 0xeba23fc0091145 0x2419743af8012)) (q (w 0xeee00483ba865f 0xee2247c0091315 0x2419543b98012 0x12460048bf48657) (w 0xde224ec0091a1d 0x243f343798012 0x141e0048a808963 0x374a28ac0090e7d))) (q (q (w 0x2469d45198012 0x6a600481a88a37 0x25ea292c0091b25 0x242b7452f8012) (w 0x2600486628a63 0xaba29fc0eb139d 0x189c4f8456585e2 0x15b659a84488ad7)) (q (w 0x6b2116c22d0af5 0xb54187456f88f2 0x2dd45d4426584ca 0x49c6b94581906a) (w 0x373c0ed8e5d0012 0x23e427c8a4d10d6 0x220c40b800d11c2 0x220c40b85810532)))) (q (q (q (w 0xe22004c29d0532 0xdfc12386470046 0x8045cc857b0146 0x99c3338d1b040e) (w 0x1b4c07f88510b96 0x246f880fd0c2e 0x21441338a010602 0x10c429745878012)) (q (w 0x162e008809912aa 0xfc021805b06dd 0xac44fd81d10dd2 0x25542c584af055e) (w 0x4404c8a4910d6 0x161c47a800910a2 0x21444f788f90d42 0x160440b458b8012))) (q (q (w 0x2cd44f783708b03 0x76400d842d18ae 0x23e4350858b03c2 0x161c47a800910a2) (w 0x38f470f8b348b17 0x161c47a88f90d4e 0x23ec23288e10602 0x162c47d8e2d0b16)) (q (w 0x36da232c00910a2 0x277c185458781be 0xf74688458b861e 0x205c4c488fb0132) (w 0x17e441a889d1196 0x214447a8c410bee 0x35d42718da710d6 0x1b3459a86270012))))) (q (q (q (q (w 0xa6c47c895d0d96 0x220a2c7c4651106 0x167e232859d8536 0x11741b18a9d0085) (w 0x73447c89550836 0x15ec0ab8e4a8b47 0x185c4fc82070cce 0x113447a84f904d6)) (q (w 0x23e400d851903c2 0xbac28b816c8037 0x9341038a5b020e 0x339c06a80eb04d6) (w 0x2e4628883507fa 0x45c2d1867b0036 0xab415781d1039a 0x3ac0b289cf10d6))) (q (q (w 0x227446583dd11d6 0x21442e8896f0fda 0xc5c2cf88170012 0x1194441858f11f2) (w 0x2cd466586ce8037 0x1554008801311ea 0x214447c85d10036 0x21442e88a4f0012)) (q (w 0x2cf447d401b8012 0x2442886a710d6 0xff647c801b0d42 0xd3417185e1072d) (w 0x19f41fe8e2f089a 0x23ec34686770cfe 0x2cd43528de30d42 0x6c353886b0d46)))) (q (q (q (w 0x2f6200dc00911f2 0x373c36883fd8536 0x6c47c84651106 0x1622c7c00910a2) (w 0x1e44391871301c6 0xd145f4840f1772 0x15ec1738cc10cd2 0x28dc10082070aee)) (q (w 0x174433387ed113a 0x7cc47d45a384d6 0x2384232888311f2 0x168c47a41f38036) (w 0xf042c786070c52 0x2384004885111f2 0x168a2c7c1f30036 0x174430b857b0682))) (q (q (w 0xc5c6a783fc8b47 0x21421fec6a50d9a 0x6c47080090b46 0x1540ad45a583e6) (w 0x17443f6889d1196 0x56c596847282b7 0x227446580d7183a 0x174432f86350cce)) (q (w 0x56c1fe883482b7 0x181c135829b102e 0x378c24a86a50d9e 0x21442d288f5170e) (w 0x23e423288830012 0x163c0f9801b11c2 0x1c3c4b789c282b7 0x238447c846511f6)))))) (q (q (q (q (q (w 0x306411841f38036 0x33fc16482191356 0x81c0f6804f163a 0x1d8c5f1824d0402) (w 0x2d0c38987290eba 0x2274465824d17c6 0x12d42e884650fda 0x167c40b801b11c2)) (q (w 0x4d4004885104d6 0x13ec2738de30bc6 0x7ca1fec15b11f2 0x2f4438682cb1822) (w 0x9345f18b43087e 0x35c52888eb183a 0x205c13583fd106a 0x17440ad84b50b3e))) (q (q (w 0x21443f6889d1196 0x2600d88e10012 0x1a0a00dc2e316b5 0x119c1b7415b8022) (w 0xff610e809483e7 0x395447a8b0511b9 0x24c3a444659cba 0xafc4e789e518f6)) (q (w 0x1a3c14082bd05c6 0x3f614d80fc857f 0x1672170c08505c1 0x11ce00486b31382) (w 0x21ac118820f1125 0x186c13586bb0d2a 0x163e23980fd0012 0x99c2398a0d10d5)))) (q (q (q (w 0x26c107822e8b3f 0xb2c16b8ac7055a 0x1ab44628a430826 0x163c44182670b3e) (w 0x2446587ed026a 0x214423980fd01fe 0x1fb426a823481fb 0x11cc00488cb113a)) (q (w 0x3f441a859d10a2 0x8d6243850681fb 0x34c207ec29d01f9 0x170c50144738502) (w 0xb0c006824a8b1f 0x12aa125c26b0ba2 0x12645f181cb02ce 0xf1447084d7092e))) (q (q (w 0x23ec56f85a31722 0x21ac4418893043e 0xaf416389c113da 0x2c14428893b04d6) (w 0x395472e81cd11ea 0x232c44e87ed06ea 0x186c07e88170d66 0x12660e180150012)) (q (w 0x205c255c26b1489 0x126445c89bd01fa 0x18c40214499802a 0x167e35d80088b3b) (w 0x20d4447812708c9 0x1a3c680886b11f6 0x186c2cf866b0d2a 0x205c00688830012))))) (q (q (q (q (w 0x2c14507446581fa 0x314472a8e5d11ea 0x1a3434788fb05e6 0x7ac0f3459f8012) (w 0x197c25e8bdd1732 0x9ac5eb85a30d72 0x20d42cf88cb113a 0x119415e886b058e)) (q (w 0x3f440b800d1106 0x79e2e180090c36 0x87c02782890b41 0x395405c82070fc6) (w 0x9ac0f38a4511ea 0x167c14c88510ba2 0xaf4163886b106a 0x1fb4006888308ca))) (q (q (w 0x186c07e8817113a 0x55c07d41e78012 0x49c52d81bf12e2 0x79c47080b9125e) (w 0x9345f18a451172 0x8040f881ed03ca 0x9ac2e88207009e 0x119642880fd102e)) (q (w 0xf0c1a38c5f081d 0x119467f886a8b3f 0x2bf447a8e550172 0x87c0278b1d0b3e) (w 0x22745f18201040e 0x29142e881e71196 0x3f440b885104d6 0x343422644658012)))) (q (q (w 0x23d472a8351085a 0x79c470861b1276 0x205c1358a451172 0x20d22d0c00901fa) (w 0x21442d082c708ca 0xa6444144658012 0x2435989c10b43 0x279447d45a388ca)) (w 0x1acc14c88830312 0x238424c80090c36 0x11940ee81db03ce 0x98b46)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9298023790596242014249),(2,66498742336053757865033852),(3,20937592543552548705730212672303054852),(4,15033671776),(6,5704785945),(7,128657491853445),(8,15369789542),(9,15772442726),(11,128657491853459),(12,128657491853475),(13,69827176489019),(15,23576857594766550171230217),(18,119988322720104708374110214),(20,382846103252606981),(23,125357748953229),(25,9076870068534930620518),(29,57179973951495),(30,9076843043636752203878),(31,9076870068534930358374),(32,1071984267951915110),(33,9076870065234516426854),(40,131407344418919),(43,9740061028098951421956),(44,9740205143287027277828),(45,128108474212454),(52,737835537449984749466391167005),(53,1582216129874555527191914881269764),(65,14942214005766452543494),(66,128106594902118),(69,128108473950310),(70,16577650790),(72,729663412841750553),(73,68725181620284),(74,11678236816),(76,17114783846),(80,15235047526),(82,9408884436963524149350),(85,436871705521168396),(88,120960709206169),(93,140203773485158),(95,68725986992187),(96,140203772993638),(99,14362566807),(111,118210990497894),(113,382823562593116179),(121,572010485164728393),(122,108309143945317),(124,74356907868128918665101458),(125,117658348617879),(126,15033639008),(128,76774906955187434586087550),(130,257517522770025224583413702672),(140,172876403707588198608537414690264666128388),(143,564532698138107373520033136656),(145,114912388055181),(148,8117553792911320178820),(150,549494685379813411),(151,14698373267),(153,92919941062758),(157,68726456885340),(159,138546988621889),(161,121509256028245),(162,215423330120072092147719020560),(163,950312853393612825),(164,2576123540511594713382970418503686),(172,105007722864672),(173,1126035162142490726),(176,69823149367323),(177,128106460668006),(178,8523210793),(179,16949563708186773108130061673681698820),(183,66498963696976594730107020),(185,864796144299262113),(186,8523358267),(191,269900248336117315810002976774),(193,68726725288027),(202,2535494339052261692928522721665030),(205,2576088873354274881393448492187654),(211,1947304459941199242945950717706246),(212,95668317429913),(214,7969961829224621981798),(223,1031442525658071142),(224,8781681621611203313766),(227,1031442525658087526),(228,8523595835),(229,64383048099015840966180965),(231,609136625475021959943185571888),(232,11476992167),(245,118780799154817694094180418),(249,122609708105927),(251,10847144907794660253730),(252,1148547113166618726),(253,95668787273890),(255,9224353924389289558162),(260,1148547663123529830),(262,7969930299079227113641),(264,8191322758109136601190),(265,571991241563529251),(267,193138595692164431928665178116),(271,68726456713257),(272,105015844102306),(274,1031449120714539162),(275,53330676506649),(276,69827377856541),(277,17614096571487847502423012084151386128),(278,468429891147636785),(282,125908377215129),(285,4990062092078693268100732313534505),(286,21103725730898245409430911948840632326),(289,8523726907),(293,37781809852305972685668377),(294,57177826205731),(295,125355600715849),(297,120956816408721),(302,468416697343352837),(304,8523472958),(306,4362461216),(310,1062975419899781222),(313,8449577170191053504614),(317,12886352040),(319,121504424009787),(323,17282012708762353449429908762405158916),(324,982955825699088331681887830022),(337,20771134753458764163172041499223670812),(338,4612235491670747398170),(339,4686022466315714117658),(341,1062977070777794662),(345,76775866397583089014980710),(347,4612037335486568833030),(351,4686035991410126635067),(359,3959676953),(365,35738154672145),(366,8781695138458540515430),(367,77380661402820878118953063),(368,4584359425509760142204553722282086),(370,1135035763589218428),(371,59380608049187),(376,106115691405456),(382,2190757759250806699500030526693392),(385,77522817908778),(386,628950013591906850231551574118),(387,8191327264457543041126),(388,2535558717374950363343860764254236),(393,4990059617109146421714383445049446),(396,3984965149813685862425),(400,89070240825411),(405,108312768168068),(406,109412279795844),(407,116009349562500),(408,60479918178352),(412,959379434061930649),(415,2150185509078721673959301611405318),(417,414377900129853445),(419,11953868503918762827780),(420,16617317553994381932070259957719834630),(421,11953940565911115702276),(427,76473007663298486010167382),(428,9335083946572275875973),(429,7933005282983690838118),(430,1026932878649892996),(431,1148547110884655206),(432,486445940870553617),(434,9408897942814805246054),(435,179226167279687),(436,179227241021511),(437,179227241136199),(438,1153061708111528038),(439,14362935495),(440,140203504844902),(441,9445881518896952336540),(444,636378257663263064099157909606),(446,6778331174),(452,13540234422471194910724),(453,1139545961427255398),(455,436900842579345425),(456,9076843043636752220262),(457,70125003020314914723446809),(459,609136625364445089288950366267),(463,18444864046566870888793636277804122116),(469,14942340130748496445506),(470,1139539363417989148),(471,112710814679172),(474,9298212976966775767068),(475,53332622811168),(476,120407396073604),(477,129203489095812),(479,1148553160681996390),(491,114912388489360),(493,7248609359),(494,1126024166086713446),(501,16040419431),(502,9334782164709875376193),(507,8191327264451435749417),(508,563009332753702937),(509,30831076779917153740898320),(510,1058448728246173840),(516,74357129229059453252870342),(519,12396644407632368042000),(521,8389140527),(523,572024229395660831),(524,2109563739491233606261639815004164),(531,14647120165776485146642),(537,1126035161941237907),(538,981902380739747986),(540,468429892288667669),(545,144295842330118957532808900163662967341062),(546,77380587633793002098991124),(547,8634067138275356352716),(553,563009333559468092),(555,95668988428420),(560,1126002721985609872),(561,119311173222599),(562,15033761888),(564,92918934290456),(566,999917878962077846),(567,69826370846758),(568,140200686117008),(569,68726054076475),(570,140200551866512),(575,8191327264458147430550),(583,70125667436400930001584260),(584,1126035157645672580),(589,990912328840470685),(590,14161354898),(591,8117522257818525302825),(592,1947311887884293657978207954206726),(595,9445881522749270048958),(597,4899282969),(599,117661972979867),(600,990909026882699396),(601,2109608306843768346560514587066392),(608,68725584134173),(618,68724644610077),(619,2150173130585465956269840052797468),(620,34636696854548),(628,1126035161941205139),(640,563005485335781444),(641,69824693149720),(643,125908578640073),(650,65289927305007551975243835),(652,13221773458),(653,7969961829224554684475),(654,12913288357382577635358),(658,1053962173867958469),(659,1008928926708973726),(660,1144037465621479582),(661,1144036915530088606),(663,15369658514),(664,9224362931587940327571),(665,14499438113597450928132),(671,69824827318297),(684,1416244338872533471694243988161708111012429830),(687,563009333827960873),(688,6174711875),(689,14647192232167689969698),(690,1126006022265323664),(692,1126035162142490787),(693,9335110973117842399401),(694,9335106462371389522016),(695,7933059333877948137574),(697,9408965512751395758175),(704,1008892088639291457),(707,74356907868123967842836582),(709,3136315823438357200925),(711,68726725320764),(715,314468205850267247214774861862),(716,2535494342074613157980039253737478),(718,9076816006643677257830),(719,29017319088586640263872516),(720,123156644495424),(728,69825901404230),(732,109962437927015),(736,55531847360577),(742,454903698901245960),(751,119309897892001),(756,141304291393633),(761,6510313551),(766,1135032463309357120),(775,8523522113),(783,563017030409297997),(789,4501428942933745917978),(799,35738288988189),(803,13503584176538450182190),(807,139654017663150),(846,8523849820),(858,563017030140862524),(859,69827377725499),(863,4612172464368527310908),(874,7379400246556732235804),(876,2576088871842859334434934413721606),(889,1153061708313116862),(900,57177759096870),(902,14499438098204019703812),(903,139105066270805),(904,1825580282690812405835944039596036),(905,14647012050793696116740),(907,14794766178158820032578),(908,14610172612439680614406),(909,15089733908562725355524),(910,15089787958356128956422),(914,237708971094869580593655521284),(915,21103604043870983892001767923449724934),(917,14351918195407746891782),(918,14462598659850004201478),(919,14757800630218742456338),(920,14794640053176776130566),(921,14499618279578013556770),(922,149741523498488979248837703033949887004678),(923,3219733),(924,2069038538597128882140475176304644),(926,486445937112391697),(928,35738288857105),(929,3219739),(930,121509256011858),(932,1360493835177742709519972781489244339184042007),(933,1139548708125474840),(936,3350817),(937,101553827599752209413570576),(938,3252519),(941,3219755),(944,3219773),(946,3350845),(948,2555776748051376657561661292544006),(949,3350847),(950,89070240825351),(952,3219781),(953,3252549),(954,3318085),(956,3252551),(957,3285319),(961,12961311744026088150877221391377154052),(962,14610298737421724516418),(963,69827176521790),(965,15053020595190753755202),(966,68727664771149),(967,76473782570673567256191133),(970,3187055),(971,14499618272979467206722),(974,89070240825423),(978,900808995714924616),(980,756693807639068712),(981,1144003375592931454),(982,2150187987981889525463080228667396),(983,1026909785281298532),(986,729668911339962396),(989,53328394526740),(991,864780198695960640),(995,954852191243370580),(1002,729666712316706840),(1004,1134996176338190460),(1007,14832099453),(1009,68727664713805),(1015,139102919524565),(1029,1053962173800874068),(1032,1031445275444158665),(1037,1148557009979408577),(1044,15704899755),(1046,138551351525437),(1047,1148522371134759059),(1058,119688268314298360822988829),(1061,250093812170447533423001124868),(1083,572014334193680422),(1086,59380406698025),(1095,140200686084250),(1096,4362584096),(1097,140200686084266),(1099,130306423800013),(1101,990909030104408205),(1103,1108014716319056059),(1113,35738289143849),(1122,68723839320105),(1124,123315045836203089296113724),(1126,37782510882624520543477766),(1128,125358017413317),(1130,53332488200209),(1132,1031445275377049801),(1134,68726456885308),(1156,4362584124),(1158,8449599696438547857609),(1159,436899197472735261),(1160,53331481591837),(1161,51682885484566),(1163,57181517660207),(1164,47834259308569),(1165,6644285478),(1166,26391030841352),(1167,314473947989597450677443067924),(1169,8389140539),(1170,2150158270771006118228631549427716),(1171,47833118367769),(1172,139105067114622),(1174,193138594917351635189179219972),(1175,15302197395),(1176,436884902144081945),(1178,252568180981036273154440478736),(1179,563003286043754525),(1181,68726255222825),(1182,193140408490553001469529890820),(1183,68725181472797),(1184,120960776315027),(1185,9076798002144061595846),(1186,495453140528414761),(1187,1139548160517644445),(1188,9076798002144061595798),(1191,140754468700286),(1192,10403119255),(1193,11274821639),(1194,1139545960823275707),(1195,5172633493306766785719395443671072),(1197,140204713017537),(1198,1153060609606721693),(1200,8523358237),(1201,2150158270771006118235229424582662),(1202,2190757759855970693670736626958342),(1205,105563384447016),(1206,10268180520),(1211,27204003916433218269806615),(1212,4612154448319676448788),(1214,14462706768784740909078),(1215,9445872513900479373530),(1216,140754468954238),(1217,120960977666261),(1222,6913040452),(1223,55530236706857),(1224,135802438246554),(1225,193140711459882176623574925321),(1226,68727664844860),(1229,454916894383251476),(1230,53330676416541),(1235,436896994557108244),(1236,124809335472341),(1237,90067187431813888415645708),(1238,7859218286896569565320),(1239,68726255484988),(1240,572024229395619902),(1241,842257801035653183),(1243,1139529467410686109),(1250,140754468831419),(1251,572016533284118608),(1252,8707908163813708046537),(1253,68725651243059),(1254,9076798002144061079635),(1255,8523309078),(1256,69825297104947),(1257,4685752250888431747114),(1259,51682885672982),(1264,7382802497),(1266,69827377856572),(1267,9408947493956786569403),(1268,486445940870610961),(1269,486445940870750225),(1270,7248601189),(1271,6912745513),(1273,69823350931504),(1274,68727664902209),(1275,139102919499972),(1279,57181517250601),(1280,56631627218985),(1282,409607),(1283,53330676531225),(1285,436889300727308296),(1286,35738154917936),(1287,67627213717605),(1288,328785314464317460),(1289,1026922976333275177),(1291,3959808041),(1294,1024059),(1295,68727664812117),(1296,3837251568591855493145),(1297,4362567712),(1298,468429892758446153),(1300,6980149346),(1301,843877),(1302,3726679198787327729689),(1303,140204713017564),(1304,75323526217769),(1305,91816200634409),(1306,59380406493252),(1307,59380406591561),(1309,292768064599203865),(1310,57181383336009),(1311,53332488560672),(1312,6778691657),(1313,35738154770464),(1314,40135395975193),(1315,4362559536),(1316,4362559529),(1317,436884902009765917),(1318,532539),(1320,50583374045204),(1321,11207688242),(1322,4362559526),(1323,237708971094752496350132379657),(1324,53330676359197),(1326,57181383401549),(1328,6510092317),(1329,35738087563289),(1330,436895898468065305),(1331,47832916967449),(1332,9076766473646993752159),(1333,468427692459982856),(1335,193138595101796555179694358532),(1340,1130529415317070011),(1342,3837359656632314044433),(1343,120960709206217),(1345,1139528917520556189),(1346,139104999932013),(1348,69825498669118),(1349,68725986779165),(1352,1416241616779690773762605192223672119733567492),(1353,13745237680136),(1354,47830433693704),(1355,69827377741886),(1356,53332421566534),(1357,990894733097410707),(1359,69827377725500),(1360,486445940870815792),(1362,47834460635158),(1363,67626139820100),(1364,563000536661000252),(1365,237708969987889299084955287558),(1369,50583374045252),(1370,1153027618216861745),(1373,121510733267131),(1374,495453140125294609),(1376,138549807513624),(1379,1947304454500553425822304321011718),(1380,1582186419313723367543556622385158),(1381,900812291498090536),(1383,53332018831392),(1385,15906668763),(1387,2576128491667288936085706539925510),(1388,1126028562656616602),(1390,130307900031163),(1391,69827377856604),(1395,563017030879158357),(1396,1126029112211103907),(1397,172881389083373287971844189165302283747334),(1401,1139548160047816861),(1402,53328394526728),(1403,51682885648409),(1404,51682885672985),(1408,53330676531229),(1409,138003475005653),(1412,97318457376927),(1413,57181383295024),(1415,59380607877185),(1416,3763523139640452431888),(1417,69825968513071),(1419,47830836387860),(1422,193138594917351632440735694852),(1423,8389304349),(1424,14757827656764711682078),(1426,436889300727308313),(1427,1053962173263609884),(1428,1053962173263855674),(1429,436884902009765913),(1432,382828510462550021),(1435,262472608100405034160608231430),(1438,69825901060137),(1439,69822344192041),(1440,1053962173263904832),(1441,50583239335955),(1442,57177356312581),(1444,486421747856547857),(1445,46730989215763),(1446,1582191371074175674986433171587076),(1448,436871705521192977),(1449,2576128492272046993798200480104454),(1450,137455463973027),(1452,3763460089245669244944),(1453,69827176489022),(1455,172881389083390622154782520503118493630470),(1456,131398888128560),(1457,123314344747336099095494722),(1459,11678318759),(1461,69825498636347),(1464,572010484828979259),(1467,2535524053240387856300673834663942),(1468,9445881521099197046974),(1470,1677885447),(1471,436896998315237401),(1472,53330676514841),(1474,2535494342074613157980039320674310),(1475,139103993372892),(1477,1126035160866553957),(1479,69822948040727),(1481,139100973129898),(1482,53332421550100),(1483,9335106465120168116248),(1484,7181500517),(1485,69827176489054),(1486,1053962173263708200),(1487,14610312254268725903426),(1489,2147688455),(1490,8389492795),(1492,4362338333),(1493,8523309103),(1494,140754468700347),(1495,17946687568739808141420639915704778758),(1496,69825498406943),(1497,12483289155),(1498,16912474191),(1499,60480388137001),(1500,69827175915551),(1501,136127071398036826470888273034426607255556),(1502,572010485097603098),(1503,52232909922324),(1505,292766965087723561),(1507,436899747496984607),(1508,5704802324),(1509,105784551419031454325391380),(1513,468414496642506777),(1514,128658095587499),(1515,59380540940329),(1517,46734747738132),(1518,61029875048489),(1520,60480119676976),(1521,468400752277266437),(1522,67076786659347),(1523,954846692409614360),(1524,2190757757739575665019350268755984),(1525,572010484829044758),(1527,6571802793738510381642197017845764),(1529,35738288988192),(1531,53331616079897),(1532,17044376592404),(1533,14905536726140376105006),(1534,2576168109073202752659174725910534),(1535,6979969072),(1537,141295767789633),(1538,572010485097603104),(1539,1108014716117729467),(1540,57177356312593),(1541,436884902143926297),(1542,31434395815928970195705864),(1543,69823350923305),(1544,14462819353826145992710),(1545,436884902144073757),(1547,4362313753),(1550,184663529318678545),(1551,1139548708125802560),(1552,119686534126683053747281926),(1553,386269332112014665571836854288),(1556,486447590608248900),(1558,549500184615862322),(1559,53332488216599),(1560,3984965149814021595204),(1561,131402915176610),(1562,68726456885346),(1564,572024230268117079),(1566,47832916869145),(1567,1769950940862922756),(1568,6913040425),(1569,262469585527588075253608267780),(1570,572017631654559769),(1571,184665178854596613),(1572,9224227823595561549836),(1573,38387305919409498479984711),(1574,118477608307068424572575750),(1575,9335178522163913425053),(1576,1126004372997906579),(1577,215510050996295),(1578,53330676514847),(1579,9335178527112722817234),(1580,15369125928),(1582,40136536825881),(1584,56631627358249),(1585,572017632325853267),(1587,436884902143983641),(1588,140754468692181),(1589,495449290224042025),(1590,2150175607069896720337866078683142),(1593,69826371108955),(1594,3221561382),(1595,8389361693),(1597,68725584339004),(1598,3837377674879584247878),(1599,2576170576490284032236265043787782),(1600,21103583761458660083450233115375697926),(1601,51682885673030),(1602,53332622778400),(1603,68723839320112),(1605,572016533216960585),(1606,314470320990737138909272211462),(1607,8389484604),(1609,120960574963781),(1610,139654017663147),(1611,193138595286318047908881178633),(1613,17614238560734473457059873700251566086),(1614,53332622934089),(1615,68725987041340),(1616,60480119693379),(1618,382819713698390024),(1619,118780098020886115820675078),(1620,215427259165951390382534369286),(1622,47833453936665),(1628,14462814860124271362078),(1629,463922444504735766),(1630,53332622319625),(1631,11953940565911115702281),(1632,59380607361033),(1633,1062977070777917636),(1634,720662262378004612),(1636,12483108922),(1638,572010485097562141),(1639,140754467790941),(1640,572010485097168925),(1641,59380608049203),(1642,3984965149813551693844),(1643,563009333223923732),(1644,4501284809600976265242),(1647,572013784035156041),(1648,572025878662840349),(1649,2150158270771006118236879430336518),(1652,1130529414847176891),(1653,970583378695953346030236467206),(1654,8389451877),(1655,130303806234786),(1656,4685972948162437439538),(1657,8523669563),(1659,116561118134321),(1660,117660629778481),(1661,69827377799233),(1662,139100973129882),(1663,1582191375003184548196083315113988),(1665,77078245480477031539237026),(1667,139649319321726),(1668,8523849788),(1669,8523849793),(1673,69827377872990),(1674,468429892422901837),(1675,138549807693948),(1676,436900845800628241),(1677,60480119676993),(1678,68916889244808478203641988),(1679,1153060608667132061),(1680,68727664844892),(1681,69827377799260),(1682,1153060609606901989),(1683,60480119676975),(1684,60480387555345),(1685,495452589698654230),(1686,1144042962843959422),(1687,866596112242180292797012377630),(1689,1031443076219551945),(1690,57177826205703),(1691,15052975561944064507934),(1692,76773689357481981665902718),(1695,328785314934104086),(1696,563009333559402556),(1697,1144039656389091391),(1700,2069021206830676991341282241749014),(1703,120409275457693),(1705,129205569806511),(1707,436871705521209361),(1708,69827176415279),(1709,468396903785177096),(1710,468414496172720145),(1711,529870376669163829950157144080),(1712,59380608049219),(1713,55531042054185),(1714,15090098717725802151940),(1715,1148557007496159389),(1716,572017082570080347),(1717,69823149383711),(1719,468429892288192517),(1720,8523309094),(1721,990904078744895620),(1722,140754468946125),(1724,68726456885316),(1725,10847144907794861588519),(1726,436900847075696665),(1727,17946687551394140407802964222182359046),(1728,572025878663061566),(1729,968376734759198867),(1730,1153060607123480733),(1731,468430990793367593),(1733,807168341448950607077274099729),(1734,515036254982392440547541647401),(1735,47834460635161),(1736,110621361574202983892459559),(1738,4362412057),(1739,563005484463104005),(1741,9335106465120168443968),(1742,8389402653),(1743,76473192162263870943240276),(1744,9372085521654668328988),(1745,2550341651),(1746,1053962173263970376),(1747,619041656910199498721222525084),(1748,124807120502938),(1749,486445941139349577),(1750,9335047913369357680668),(1751,31435871780660140518457367),(1752,1153060607123234942),(1756,123616244075262640916799494),(1757,105007723020336),(1758,1204381815134998452524159677858376845160202280),(1761,69823350833181),(1763,69827377766429),(1764,990910679573143685),(1766,14647039066893768007684),(1767,139104060407995),(1768,572013783833829398),(1770,6979657766),(1771,17946687553875460726384992395917836292),(1773,85772174950428),(1776,1053968221517553861),(1779,1053962173935091798),(1780,9372085528807870210174),(1783,121501874036756),(1784,11275534401),(1786,1031445275444158597),(1788,43985364631620),(1789,9335083946572275925189),(1790,495449290224181289),(1791,1139529467276329117),(1792,1053967671761666148),(1794,4362567727),(1795,1053962173263577112),(1796,1139528917520195737),(1797,8412706208291128672397),(1798,130299107868713),(1800,1139523416405287057),(1803,8412706206641659904141),(1805,15053106174029839581250),(1808,14361993223),(1809,53332622581777),(1810,69823350775837),(1812,119686534126683053747314694),(1818,130307900006554),(1819,125906967478336),(1820,1139548709803753685),(1821,572014334193737793),(1823,6308945927),(1824,76776124651994073097543806),(1825,572010484828979225),(1826,117656267792451),(1827,3837359668175709741073),(1830,1026937271796375576),(1836,116559575138388),(1837,105564458860608),(1840,116558500888616),(1841,382851050518061083),(1842,69827377504297),(1843,35736879628317),(1844,1134991223099465768),(1846,507911),(1848,31435650401695414199042065),(1849,423386199232077855),(1850,9224444023324234522794),(1852,633902378211877104504580563101),(1853,118761551708293),(1854,1026939476592181448),(1859,68726859563056),(1861,69825498456093),(1864,855786744074911891),(1868,61027056500783),(1869,9298154421375527026716),(1874,468429893161099269),(1875,1126035162478100684),(1877,50583642480660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2482532 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168400480fd0b01 0x13c38c400988ca 0x54207ec289040a 0xe5a0c4c25308c2) (w 0xb6413041e785c6 0xe5e19d838084c3 0x11961f983f51a25 0x175424cc0550709)) (q (w 0x168626285f28b03 0x168e04680df0079 0x169633f86a30ad9 0x6400b800f0f39) (w 0x16a6314826c8b4f 0x1a3435086dd11b5 0x222d5c3f307ea 0x1bfc00444838906))) (q (q (w 0x6e60dc80088b5b 0x222d9c6fd0011 0x13ac00445b58df2 0x1216242800889d7) (w 0x222a0c5410011 0x6dc00444f389e6 0x6ce0d98008836f 0x22276c4ed0011)) (q (w 0x13bc00444118822 0x13c6278800889df 0x22290c5210011 0x148c004451f8a3e) (w 0x105620a80088a47 0x222a1c5430011 0x11f400444898912 0x151e2a3800888fb)))) (q (q (q (w 0x2223bc4770011 0x151400444dd89ba 0x137e26f80088a8b 0x22270c4e10011) (w 0x6ec00441af835e 0x154e2a980088377 0x222a4c5490011 0x153c004454d8a9a)) (q (w 0x152e2a580088a9f 0x149a004c5510011 0x14b429445278a5a 0x154629687068a53) (w 0x13fa27ec52d09f9 0x14b424644ff8a5a 0x124e2968492891b 0x1c02245c52d0915))) (q (q (w 0x13ac6d6452d8a5a 0x17162438dc88b7b 0x161a2d2c4830b49 0x174c6ae45878902) (w 0x17662dd8d868baf 0x2e022b6c4830ad9 0x13e43c745db8586 0x126e272849a8bbb)) (q (w 0xdca2f3c15d1ad5 0x184c2c745eb9cf2 0xd260c983488b1f 0x47a2fac2c51709) (w 0x17442e1884903ba 0x20403f807b07b6 0xf6e1d383a5073a 0xf6c30385ab0d9d))))) (q (q (q (q (w 0x17ce25a85f28c03 0x1b32300c5ad0c02 0x182e2d2860389d6 0xf6a317c5210dd9) (w 0x180435186cb0c0e 0x35d426f85a687b7 0x18041ed85ab0d9a 0x16ac2f986cc87b7)) (q (w 0x203a1edc60107b6 0x16ae243848317ee 0x13aa2f9c5250895 0x106c22484b50a6e) (w 0xfcc1f883ef08b2 0x18061ed887b0b56 0x37c21481f90be5 0x17cc30088c68be7))) (q (q (w 0xf6c43d85ab0fde 0xfc464145ab91b6 0xfd468d45f387e6 0x16a446786018b86) (w 0x37c21781f90b4e 0x1fc03d85f31abe 0xe9c1d2839d0102 0x21ea320c3db10f6)) (q (w 0x4446783db0c02 0x230c32086a10d06 0x233a2d5c8db0b56 0xcc642482750662) (w 0x21ea300c5f3118d 0x16ae2d583db04c2 0x21ec04c826111b5 0x16c198426187b6)))) (q (q (q (w 0xfbc13085ab010a 0x9861ed887b07ea 0x22c42e7826f17fd 0x1264407433184c2) (w 0x21241f883ef0536 0x174c13088b103ba 0xcc443d81dd1092 0x1fc08f82611162)) (q (w 0x1ec040839d074a 0x185c32e4331874e 0x22c42e483f507de 0xe5a130c33104c2) (w 0xcc61f883ef0b92 0x1b421cbc5f31185 0x9bc332449989de 0x21ec1fa83ef0b6e))) (q (q (w 0x1522130c26107b6 0x102205ac54d016a 0x119446d43db81be 0x16c00889c88813) (w 0x141e241850688cb 0x141c2d5c5cf1161 0x174c2e188ce8ba7 0xfbc30d865c8ba7)) (q (w 0x174c13088d707ea 0x77410f88488ba7 0x235c29084088c83 0x190e36987028813) (w 0xfbc30985c30cb9 0x191613088d707ea 0x22c41c083510b55 0xfc41f7833306a2)))))) (q (q (q (q (q (w 0x10a422c88c68b57 0x14dc25a844d0836 0x174c1f983f107de 0x191446743f38b56) (w 0x230a1f9c3f30b57 0x98446b83f30b42 0x47c2e786408ba7 0x1fc03d83ef0662)) (q (w 0xe9c1d2839d0102 0xfcc461826111ae 0x16c00880a48663 0x2122052c0df06f2) (w 0x2941fb8379853a 0x1224322811f07ea 0x357c290800d101e 0xe941f988c30be6))) (q (q (w 0x1ec040807f073a 0x22c42e98703074e 0x29643d82610662 0x16cc08fcbb511b5) (w 0x29613085d3014a 0x169a1cbc3f3072d 0x11ac661842f069e 0x197423e85210c0e)) (q (w 0xfbc0fc85d10b42 0x16c13088d707ea 0x37c04683f31186 0xe741d283971abe) (w 0xe9c03d808100fe 0x2ed203dc261023e 0x774424407f84c2 0xfbc10f407b80f6)))) (q (q (q (w 0x21242ea826111ae 0x16ac03d88b103ba 0x10540dd800880f7 0x152425a86bc8103) (w 0x169c4318411057a 0x1a3435486ab0d5a 0x1fc46d86870de2 0x29423e826111ae)) (q (w 0x16fc0f8859a80ff 0x1fc238811e869f 0x11f405282610102 0x341bc880e80ff) (w 0x1fc43d83f31186 0x1ec1fa83f1069e 0x1ec19888b080f7 0x230c30082610812))) (q (q (w 0x199203dc5d307e6 0xa5203fc63b04be 0x3ac33a845d0b22 0x10742c540a5883a) (w 0x6400783ec823f 0x5fa130cb41002e 0x2ec432f86650a12 0x18e41358b9b1756)) (q (w 0x2ca45ce876d0642 0x1a8c353868d002e 0x5fe49481dd0d4a 0x5fc198c4f50899) (w 0x15b402d8de10b5e 0xd3e352867f0d46 0x1a8c33f8331001d 0x7641a743798d4a))))) (q (q (q (q (w 0x1a8c3528de106f2 0x1e941988016869f 0x19fc1bc834f03b2 0xd3e35186a51bc2) (w 0xc142b685bb02fd 0x5c5ce832d0f4a 0x18a4362837903b2 0x19fc33e834f0b0a)) (q (w 0x1a946f086a10cee 0x1d2a0bfc1dd0d46 0xfb43df829b0956 0x24a400b8019173a) (w 0x37841bc817f03ba 0x19fc19886a30d4a 0x5fe35186a51bc2 0x2c22002c31d0009))) (q (q (w 0x14c5884331811e 0x2ec42038381070e 0x2edc62c434f9756 0xcb418286390b6e) (w 0x1b1400b8019001e 0x19dc30386290afe 0x24a435086a50d46 0xf7c00286d0860b)) (q (w 0x161428c80170536 0x1a8c353867d0d66 0x774182817f0d4a 0x12ac409437983b2) (w 0x5fc42683978536 0x2cf402d439d83ba 0x21341ce88b5074b 0x5fc49486a710ce)))) (q (q (q (w 0x81a1cec37903ba 0xa4c6b881e90f06 0x9ac5f1828105c6 0xe9e03d87db10c2) (w 0x18743068b5314ad 0x197c33281ef009e 0x9ac10082071a6a 0x2d6c5cd816b0c72)) (q (w 0x1a345d983a700b6 0xe9440643a78b5e 0x1a9c14d83a7100a 0x6c02d43a59252) (w 0x1a341d2883f108e 0xde40ee89290d4e 0x10745ed8ad68037 0x18c412143a59792))) (q (q (w 0x2cf410081e50086 0x16bc0ec81e1065a 0x81c0b48992874f 0xb8c10086e10526) (w 0x1ec25588090502 0x9ac1d380b90536 0x16bc34686770cfa 0xde600d892906f2)) (q (w 0xde414d84ab1009 0x12621bcc01b0d4e 0x1468f43a78b5a 0x101c532882109f6) (w 0x2e7414d8803074e 0x7741ce801b06f2 0x1a9435186a70d66 0x211a002c30502fe))))))) (q (q (q (q (q (q (w 0x1ec49e401b8b9e 0xe7603d8a6e86f3 0x2d321efc07b1089 0x1ec38c43ef80f6) (w 0xfce03d878487e3 0x1caa1fac07b1639 0x1ec04143f780f6 0x102603d872c8107)) (q (w 0x1c72235c07b0e61 0x1ec3c5449980f6 0x152603d879689eb 0xeaa2b6c07b0e2d) (w 0x1ec11543ab80f6 0x7ae03d81ea8457 0x258a26bc07b09ad 0x1ec608458580f6))) (q (q (w 0x164603d8bba8b17 0x69a10bc07b042d 0x1ec5af41a780f6 0x168603d87348b37) (w 0x1da2221c07b0885 0x1ec62145a780f6 0x174e03d87488b57 0x1c9a2f9c07b1935)) (q (w 0x1ec035460180f6 0x18ee03d892c80d7 0x33aa320c07b1901 0x1ec5b1464580f6) (w 0xcfe03d833e8c93 0x2b1a325c07b192d 0x1ec714464d80f6 0x195603d8ac88ca7)))) (q (q (q (w 0x212a32dc07b1b71 0x1ec63f466380f6 0x7e03d801e8cf3 0x1562342c07b16ed) (w 0x1ec48f455980f6 0x1a2e03d8c208d13 0x264a34fc07b1899 0x1ec6de46c380f6)) (q (w 0x1b9e03d89248d8b 0x233237ac07b1c35 0x1ec14346f980f6 0x166603d8598850f) (w 0x6522fac07b0be9 0x1ec08c419580f6 0x8f603d823c8233 0xa8a37ec07b19fd))) (q (q (w 0x1ec67142a380f6 0x1c0603d8b9e8dff 0x12ca382c07b1521 0x1ec18444b380f6) (w 0xbf603d82fc8613 0x10621a4c07b0691 0x1ec15b441980f6 0x52603d8148856f)) (q (w 0xafa383c07b1191 0x1ec12542bf80f6 0x1ee03d80fc8497 0x1a9c3078c0f10cd) (w 0x213207ec92902fe 0x5fc07e81dd0c1e 0x2cf449440fd9252 0x3f400286a710b6))))) (q (q (q (q (w 0x5fc0ee884082ff 0x1b0a0bfc00501fa 0x80410389cf171e 0x1a9c42d80b904d6) (w 0x77442085d510ea 0x5fc1368879075e 0x1a8c352892904c2 0x76407e8005060a)) (q (w 0x27c0d340fd83c2 0xb0c2e884b2813f 0x239c09a817f84ce 0x2132136c4ed09e6) (w 0x239a182c8131b2a 0xc5c47486cb0d3a 0x12d4182887f111e 0x49c6288e3503ba))) (q (q (w 0x1abc0f081d90f8e 0x27bc1b243059016 0x1a0c06481150916 0x13f417f86cb0dca) (w 0x331413680ad010e 0x6a443f81d1029e 0xc1407f829b1b06 0x31441588e3504a2)) (q (w 0x76442687c7024e 0x159c35781e103ba 0x292443340c99016 0x9b627384fb0192) (w 0x8e433383c9003d 0x2f0c18582d1040e 0xb462e88267056a 0x197c18482490329)))) (q (q (q (w 0xb0c188815d0c36 0xd964d483dc860b 0x206a1d7c0fd0d99 0x3d422643c98d42) (w 0x1dcc1f9448b885a 0x23421483da89fb 0x7fc0478cee87b7 0x27dc426408f8262)) (q (w 0x160c333801704d6 0x1b3c5428b870c52 0x64c5328a3f096a 0x1c2e2e7840701fa) (w 0x1c2e38584ab1041 0x5a38ac4ab1081 0x1c2c5c38af30252 0x94c2b2412981fa))) (q (q (w 0x20fc4108a79024e 0x131450e8d9d109a 0x94e25a812910ae 0x20fc42c8127111d) (w 0x1c2e50e861b15be 0x213c17184310a29 0x2164628850d107e 0x189c365895b062e)) (q (w 0x13e427380170926 0x215c07e812915e6 0x14dc0c988210e16 0x7643d48253147e) (w 0x101c1ba80ff03c2 0x215a094c4ab03ba 0x10b42ed844d1bf6 0x24451f884d096a)))))) (q (q (q (q (q (w 0x1c540068c5d033e 0x7740f081d90252 0xa0417182a48123 0x45c093883f0253) (w 0x2bcc00b42538d1e 0x54a152c0fd170e 0x331228acd731136 0x1e8a0b8c08702e2)) (q (w 0x1374486470b8ef6 0x12b429447158856 0x1c660e685188e2f 0x373c09780c909fd) (w 0x1c8e26f880a8e3b 0x1c9e26f84ef04c1 0x626358812b0311 0x1522394c5bd0d99))) (q (q (w 0x1a3c5ad472b8c3a 0x1a1c29086f08e5b 0x1b346ba87228e63 0x1ca2391c6a10b6a) (w 0x119c29347358b6a 0x1bb45b383bf06be 0xbec17c826d0c5a 0x1b2c3668d7512fe)) (q (w 0x213404c86a7094e 0x604181814e84db 0x83c16582a9061e 0xffc29b42a98c2e) (w 0x9ec0158095016e 0x4940a6814b0a0a 0x33f437b8e5908ae 0x87467b82a918a2)))) (q (q (q (w 0x32405d820911c6 0x1b1c27384fb1016 0x20c404c8301096a 0xae47386a70e6a) (w 0xa7445a8b670625 0xc3c0cf88130b82 0x238c16582f90196 0x189c1df8add1c6a)) (q (w 0x1a9c36787350132 0xc04473802b19ee 0xac412888288057 0x219c16188e70d4e) (w 0x28ac01540cb856a 0x331404382ff0057 0x1b2c064802d11c6 0xecc1de8e350d9e))) (q (q (w 0x94418081350196 0xb0c47386a70562 0x1182065c2b510ce 0x239c35380cb015e) (w 0x2be15a88670586 0xc3a015c1350055 0xb2c180818119ee 0x310413640cb829e)) (q (w 0x22418082ff0056 0x239c09a85bd010e 0xef41d980c911c6 0x2bc065414b909a) (w 0x1cd467b8c66815f 0x4d440982c311ce 0x32e35682cb0602 0x1b345c3802b11c5))))) (q (q (q (q (w 0xa74708880b0296 0x6a409582c311ce 0xbfc35680af0196 0xae04480870602) (w 0x22609580af1a9d 0x252057c6130abd 0x21fa065c1af0376 0x1f9444a82f3056e)) (q (w 0x53606f85e08297 0x9c42ac82150b09 0x2ec45d58cd10b36 0x13fa0a7c9110c2e) (w 0x35d40d7c62d077a 0x23a44c083c912b6 0x225450e88e7029e 0x4d447185c30fca))) (q (q (w 0x204c530819310fe 0xbf414c884c829f 0x170c30b88950596 0xa6419885268377) (w 0x6ec18f86f316f2 0x35d4273862d0bee 0x23a44c083c912b6 0x8260ce818111c6)) (q (w 0x3940fb84270259 0x2d6c14882fd0a12 0xb8c0e48b6b139e 0x20c1f887570502) (w 0x674104869b1756 0x185c3f288950316 0x89c43f8a1d11ce 0x170c0a788311026)))) (q (q (q (w 0x4b40fb414f91c6 0x11ac041872f0eae 0x3942cd826b04e2 0x273c5ad82910a12) (w 0xa0417181c916d6 0x2eac5d8869b0c2e 0x8263f288950b86 0x141420681bb0de5)) (q (w 0x18b429c853d0bee 0xf244ad8d75096a 0x53c10488e91302 0x89c43f8a1d11ce) (w 0xa6c0a7c8e31026 0xa74168884c8377 0x399c73042098c2e 0x6ec43f82090332))) (q (q (w 0x21fa0a7c8e3029e 0xdfc2cf41bb949a 0x15ec3338cc10046 0x170c30b826b040e) (w 0x85614c884d0413 0x46e08d811d0dcd 0x238c0a782150375 0xd1c3b88644823b)) (q (w 0x101420680230cd2 0x81c2bb857b080e 0x185c10481650cce 0x1eda0a7c26b0b86) (w 0x8c32383470eea 0x2e642bd8407080a 0x199c32f820717ba 0x9ac2e186170412)))))))) (q (q (q (q (q (q (q (w 0x8560a781bb9882 0x27b404c421d8fca 0x94631886170dde 0xc2c160802b1061) (w 0x944015c2cb08ea 0xa6443f8cf70cbe 0x87442685c30c2e 0xa6443f42518d5a)) (q (w 0x67c353872884db 0x242418788e70582 0x33dc16c8e4d190e 0x944474829910fe) (w 0x474433821d109a 0xd8c021411d91c6 0x13bc364425183ca 0x15341ec80088553))) (q (q (w 0xbf62aa804285a3 0x153a17fc0fd0d95 0x1bd46a04303896a 0xac30088e88663) (w 0x360c74888df0596 0xa7c08881d90f8e 0x2254526886703c2 0x20c418081fd0fca)) (q (w 0xae13585d1133a 0x6fa088ca1d10cd 0xefe2e884931466 0xac43f829b0919) (w 0x143654427823a 0x199c10f860711ce 0xefc24088b5080e 0x1744015887f084e)))) (q (q (q (w 0x2132002c11d04d6 0x474002802b83ba 0xefe0ee811c800b 0x237c12685ab1231) (w 0x16c3bb82dd06d2 0x101431888b50a92 0x60c333865f080e 0x1f9444a881317c6)) (q (w 0x186c2e8826b0022 0xc261848310884f 0x21fc22bc2c3056e 0x119e3f288950536) (w 0xe6a246c0fd1a49 0x199c1ff8a310b06 0xe6e30385d100b6 0x181c1cd8aa11169))) (q (q (w 0x1408e80fd0d96 0xefc42685d104d6 0xe6e1358aa0800b 0x17aa249c61b0ba2) (w 0x23a416e809905e6 0x109c32f86350c62 0x445d288670536 0x16c30d85d104d6)) (q (w 0x144738493116a 0x109e08e83bf109a 0xb0c59584671025 0x1744135842710fe) (w 0xefc426800511ce 0xefe17f811c800b 0x202c213c4df0d99 0x47407e83bf0c4e))))) (q (q (q (q (w 0x119e1d7811c877f 0x1423384ef077d 0x8a630d8228877f 0xefe41883bf11ce) (w 0x47417f86270e45 0x219c0a5837288cf 0xb1c30d86bb0d2a 0xefc47480991062)) (q (w 0x52c23388e68297 0x52e00283bf11d2 0xefe09a80fd0e51 0x219c17987310bd5) (w 0x52c1df88e7143a 0x119e04c811d000a 0x21fc67b82c30611 0x239c09a889508ce))) (q (q (w 0x474002814b077e 0x119e2e8802a8613 0x2bda184c11d0612 0x135c40985050846) (w 0xf1414d81b90a9e 0x199c43f863507fe 0x237c68586b90cbe 0x4d4008889505ba)) (q (w 0x9ac02d84670c36 0x239c34781dd109a 0x474002814b077e 0x774426826b16c2) (w 0xefc47384670c36 0x119e08e80050296 0x21fc253c2c313c9 0xefc473861b072e)))) (q (q (q (w 0xe5e08e80050296 0x23a423388b50056 0x442184c11d0612 0x239c27884e10192) (w 0x186c4fa887e8223 0x444184868d11ce 0x474002814b077e 0x119c1cb88b48ab3)) (q (w 0x213424f86ad11d2 0x15640dc829b03ba 0x52c1df81110612 0x27fa002c11d000a) (w 0xac13580050b6e 0x11c1034005823a 0x167c333404784ee 0x13ac36441118af6))) (q (q (w 0x52e2e18978823b 0x34184c2991115 0x207a1cbc29d103e 0x207a1dfc29d182e) (w 0x20f2233c2cd1476 0x13b441e45599476 0x22b43fe86f9077e 0xe5c474829d103e)) (q (w 0x20f40cf8ba88abf 0x157c4838d8509d6 0xe5c474829d103e 0x207c6d885588abf) (w 0x9fc4834559853a 0x157c43982cd0ab2 0x9fe445839711d2 0xae449884670545)))))) (q (q (q (q (q (w 0xa04166881f115a 0x36c4531883c8547 0x207c47482a3120e 0xefe1df888a8547) (w 0x341c21681270a29 0x23a41df883d03b6 0x9fc1518873072e 0xa641cb829d1116)) (q (w 0x9fc14c85e884ff 0x26dc60b883c8547 0x9fc2f4881f08ee 0xe5c47482991116) (w 0x4421dfc907053a 0x9bc587857b06fe 0x4240868cc10042 0x373c30380eb0b86))) (q (q (w 0xefc4798a4d10e6 0xa7440f82991116 0xe5c47482a309d6 0x7744804111920e) (w 0x249c43941118222 0x6040c8883d0202 0x207c14c888b0222 0x13ac1df88f3053a)) (q (w 0x241c151839711d2 0x9fc18087028203 0x40618481010d66 0x1124226848306b9) (w 0x139c72041118016 0xe74652863a84ff 0x80c131827703d2 0x8aa101caf5040e)))) (q (q (q (w 0x3445ed8b950f76 0x142c37342a38842 0x62c3248539159e 0x7a4151863b0e36) (w 0x17446b78b9903da 0xe5e0278d5a8613 0x80e2e38d6f0405 0xa5c29c816b0c95)) (q (w 0x40c0838287052a 0x266c3dd86fe8207 0x2e641518103172a 0x171c1cb8d6f04c6) (w 0x40e2e382010406 0x80e0f685cb0e11 0x2c82143c6470cc1 0xa4c31a81690ada))) (q (q (w 0x5a63478a970dbe 0x27e084809f0215 0x39c4151c50d1c45 0x195464243bf8a1a) (w 0x3ac14783bf08cf 0xbac3e285d50a1a 0xe1a285c2d905d2 0x101c64e8c8d0796)) (q (w 0x209c36187c50ab3 0x157c15182068abf 0x108c14a8c390d86 0x116c339866b084a) (w 0x175428682eb0a16 0x11c373450b904e 0x14dc1c383cb0cf2 0x91c0f486c3166e))))) (q (q (q (q (w 0x1a5c07880ef0522 0x244c37189d10d32 0x209c2ea850b1362 0x199a285c50d0f8a) (w 0x14dc3bb8549079e 0x1a5c22c8b3706d2 0x26c4151866b0d32 0x1dc28684511c8a)) (q (w 0x157e053853680ef 0x27604d809d0a75 0x1c4c0e282c9045d 0x1d943cd84db067a) (w 0xf2c27a856d07e6 0x65c0d0809b070e 0x2dac03b82a3197a 0x1042d780ef1b02))) (q (q (w 0x14ec0f2863106c6 0x11642c98b370a6e 0x274414882470cd6 0x1b8c34b891301e2) (w 0x1a6473684511c8a 0x7da03bc50d1362 0xe1c36180570006 0x19e438f87570796)) (q (w 0x1dc1fb808307f6 0x10459b85af0a6e 0x79412383630b26 0x1a5c318829108b2) (w 0x3c4077866b0d32 0x244c4d886e313a2 0x14342288e6d1c8a 0xa7440c40039c86)))) (q (q (q (w 0xa74409405790a6 0x3744147887680ef 0x26e001850d0b6e 0x3c6334858d1871) (w 0x11620e2cdaf0b2d 0xcf6286866f01e2 0x116a0e2c1c50529 0x8da146c673051a)) (q (w 0x32341e783d10592 0xb646bd80f30292 0x114472286b305c6 0x162c3b08b590846) (w 0x38fc1c780830eae 0x1042d782e905d6 0x116c3358c390c62 0xa3414a81e50136))) (q (q (w 0x3ac22f83630006 0x1542ac42378a1a 0x18c402085af046e 0xd8c5ac81e51872) (w 0xe3c14a866b0846 0x38fc146845b08be 0x143422880eb1c8a 0x26c00182e905d6)) (q (w 0x14341518e46846f 0xfec1e780f28797 0xba4175866b0cf2 0x38fc2288e450006) (w 0x52423343d18a1a 0x143471f84511c8a 0x14dc26586548293 0x323459b8423876e))))))) (q (q (q (q (q (q (w 0x2a6463184678c6a 0x39140a48b5907f6 0x5262868e3f08a2 0x312226dc55f0a71) (w 0x194432b82cb0d4e 0x33242868003013a 0x119a2acc00305c6 0x15645ac84679532)) (q (w 0xba417582d90b9e 0x114472282370136 0x156628680031c7e 0x2d6433c837b0845) (w 0xedc1e78d2886f7 0x173c1b487770a92 0x1a5c22c837b09b6 0x156461c866b0d32))) (q (q (w 0x14342288e451c7e 0xc17482eb05b2 0x200a1bdc2370136 0x25b440383b78532) (w 0x21b407e86ce879f 0x181c6e786070c2e 0x136c20684b50cce 0xb6428681490546)) (q (w 0xc17482eb05c6 0x26e1bd82370136 0x23e00b8019011d 0x16fc19e828d0389) (w 0x526001850d03e2 0x1794200862b0b09 0x346456f85370272 0x1434266893719c2)))) (q (q (q (w 0x184c02b41398d1e 0x2a6c2cd83cb18b2 0x13245fe82a3033a 0xc17482eb0972) (w 0x207202bc181096a 0xa6c12c885717a6 0x15c444831f0532 0x26c00182d90596)) (q (w 0x38fc2288e450b9e 0x15e2868c850302 0x142c11bc2991041 0xc16c8057104a) (w 0x20140ce8bfc80af 0x21c414d84b90992 0xb8c16c805710b6 0x391404d800305d6))) (q (q (w 0x14346428e3f08a2 0xc36b80f30c6a 0x15e369809b0a5a 0x199432e82a307a1) (w 0x337c2e784071872 0x4e4689405780ae 0x143471f84511c8a 0x3ac0c98d3e8273)) (q (w 0xa6c14c881d10ae 0xbac16c81391112 0x15c04d800305d2 0x16242c981c480af) (w 0xba41758b59067a 0x119c09cc50d051a 0x1144722805705b2 0xba426d85390326))))) (q (q (q (q (w 0xc175850d1c7e 0xcf614d881c838b 0x64c0e28d131112 0xc16c850d0a72) (w 0xe3c49a41c58136 0x207442b80eb0292 0x1334444829b0532 0xbac16c850d038a)) (q (w 0x15c04d800305d2 0x117c14681448293 0x215c40e80eb071e 0x51644482990536) (w 0x3ac1c7813908bd 0x179411941c58a1a 0xda43bb85490be2 0xfca1bdc2950b26))) (q (q (w 0x3c42f683690ef2 0x12e41bd84550cea 0x136c04e82a30992 0x391434780570272) (w 0x344c001828d08a2 0x4412409d8a1a 0x7840ec87d48003 0x13241df8c8c81e3)) (q (w 0x3c440c8d230b96 0xa6c40288011d22 0x38414783cf0002 0x71404e8beb1532) (w 0x11447228e3f1a26 0x15c0a481450596 0xb6417182eb0136 0x2aca02bc50d0006)))) (q (q (q (w 0x27619d8a37199e 0x7a42ad8cf10521 0x5161a287048273 0x342414d82c31049) (w 0x140c41841499076 0x12142758940838b 0x3fc1f681c50547 0x1214275844e838b)) (q (w 0x3fc0f080311c9a 0x393424287ee86f7 0x540e681d903fe 0x208c353837b038a) (w 0x52407f8057181e 0x566ed829b104a 0x32345ac825d0a65 0xe4c2d787410812))) (q (q (w 0x164c12385170a26 0x311414b891306c6 0x1f1441382d9195a 0x52600a880101d6) (w 0x2c9c31382991b4d 0x35d436586cd09be 0x1a9c0a488250b5a 0x3ac4e7882300ae)) (q (w 0x32a20a4c0151002 0x144c26b81c5946e 0x334c52e866f08b6 0x8dc2e58c351732) (w 0x209c02b862115be 0x20940a4883b0f8a 0x7fe00a880101d6 0x352412ec269034d)))))) (q (q (q (q (q (w 0x29465482e9148a 0x1f14413805714ce 0x200457c851701d6 0x69c08640a5802a) (w 0x291402a825b04d2 0xba45ee8c4484b7 0x43412e820684d3 0x15c05282690c96)) (q (w 0x1a3c07587c5104e 0x544008af90a2e 0x20840a4883b0ba2 0x2960ff883703ba) (w 0x15408685e704b5 0x29441885071056 0x7fc41b81dd1042 0x200407587c500ae))) (q (q (w 0x52441d8d0b002a 0x28409985a2802b 0x10b41a9832e8143 0x2620a8008814b) (w 0x43675384fb189d 0x149a099c42d065d 0x84c08c41498946 0x7fe2a48cb88233)) (q (w 0x10a12dcbdb177e 0x189c00b425d86de 0x16d436642698c52 0xdee23b836486a7) (w 0x19c03282810231 0x31ac2b9853680cb 0x5f42944119880e 0x7342938d02871f)))) (q (q (q (w 0x1ab415782ad024a 0x10b438c82ac877f 0xf2e2248b03089e 0x250a1e8c013180d) (w 0xe3e06f81ad071e 0x113a050c0850141 0x120c052c449014a 0xddc32e440189d6)) (q (w 0x155c31c85b10aea 0x115637d8d748847 0xe1a22cc5ad0c05 0xe3a1c3c3cd078e) (w 0x56a1c7c42908f2 0x16fc4a2445f81fa 0x140e2e48a2488cf 0x142e348869307e5))) (q (q (w 0x15d461485570c8d 0x113444b88d08a27 0xcfe19f85008ab3 0x1c5a280c18b178d) (w 0x13cc1a9455f82f2 0x169407e8e1686a7 0x3472645738cfe 0x1aec30c85988b13)) (q (w 0x163634a82cd0502 0x43a2c9c4f30d99 0xd1e1a380270046 0x5b22cbc42d0939) (w 0x166607481610a22 0x245c0fa82d51235 0x103423a895683eb 0x9e604b82790342))))) (q (q (q (q (w 0xc3a1fdcc6d07f5 0x3a622cfc18d05ae 0x17bc61645ab85aa 0x16f62db89648b5f) (w 0x11222e0c4830e29 0xe3a2f5c42908ee 0x5e4293438f811a 0x182a256c4ad02f3)) (q (w 0x1fbc1c745ed8b5a 0x30f414682948bdf 0x13ac35186cc851b 0x64c51f46018b5a) (w 0x18662e989ce8c17 0x62e0c582eb0b31 0x1484398808108e1 0x17fc64a408188fa))) (q (q (w 0x16666ba862c88e3 0x18ae33e80130d96 0x149a328c63b0529 0x195e37686ef05ee) (w 0x1b42330c6af15d1 0x12c2339c4f9112e 0x19cc00c8017001e 0x116433f86a30d4a)) (q (w 0x1b42258c4f90b5a 0x15cc2ac81550a8e 0xdd433f80fd1606 0x151c0aa467389f2) (w 0x1bfe1f083e9089e 0x18b45a0842b18ad 0x25744a384f90dfe 0x165c22646738ce6)))) (q (q (q (w 0x165c0ed835c8b2f 0x2e1c44282091082 0xdd425886730766 0x79c44544b189f2) (w 0x263433e86770d1a 0x49c4a38a2f10b6 0x221421685150ab2 0x77472d81db0416)) (q (w 0x79e19984f906ea 0x14541f1892f02dd 0x1a9c60f80fd0d4a 0x5be01884f90cfe) (w 0x251c1f0858306b9 0xdd40f3803102de 0x17844f6839082df 0x17744a388850c0e))) (q (q (w 0x1a0433d867f08c6 0x5bc226844f0b2e 0x2d020b7c4f906ea 0x21b20f3caf3170e) (w 0xcba105c6a701fa 0x27dc22682a50032 0xa9627c8359170e 0x2c442148c930701)) (q (w 0x18f41358271109e 0x101c645865d0cce 0x185c255885286b3 0x93c02b818b06b2) (w 0x20640a78802849f 0x93e27c824f0f82 0xd6642c81bb1201 0x93e6b38299049e))))))))) (q (q (q (q (q (q (q (q (w 0x251c57985830549 0x12c412782a581fa 0x5be0b7829b02de 0xebc579848d1b3d) (w 0x9ac585424f81fa 0x142d6840706bb 0x118e42685d511c6 0xfcc5a987791b15)) (q (w 0x12d46b480f3193a 0x18e4303861d0d9e 0x31ac33386350c7a 0x16b4474840704d6) (w 0x118c07e824f0df6 0x1f94136884d0baa 0x5be0b7887f112a 0x71c59e80c910cd))) (q (q (w 0x23a42d6805711be 0x139c4268af30df6 0x197c07e86070d9e 0x32642685d104d6) (w 0xb74127c05711bd 0x18c431c805b0022 0x1bec47485ad0192 0x31cc1f940c990fe)) (q (w 0x9b6306861d1896 0x101424c82eb0c81 0x9b44e3865f0152 0x18e41b3877f0ef2) (w 0x22d414c80c88153 0x53c42640c990fe 0x1bec47487e50532 0x1443f80c911c6)))) (q (q (q (w 0x19fc44b40c982de 0x13e44ae826d8da2 0x19fc18e810c88c7 0xec427c844d0cf6) (w 0xec61a684630766 0xd341d88597053d 0xce606484f90672 0x21041d8c0f50b2d)) (q (w 0x220402b81bb0b86 0x251c30384f914fe 0xa9419c8c1f110a 0x15c40a43398192) (w 0x2162258c81f08c7 0x1fa40a745dd8376 0xd6402b88ed109e 0x29fc19c8d670532))) (q (q (w 0xce606484f9054a 0x1a8c35285250899 0x9c44f443598cfe 0x13e42e081e68ce7) (w 0x21020f3c5a50bda 0x221420081d50412 0x32419c85ed03ce 0xa640a7884683cf)) (q (w 0x22ec6b388c10fb6 0x5bc0f38879054a 0x10b429740c98192 0x3364109811a829f) (w 0x146a08dc2bb0d36 0x12dc21e416f88ee 0x6340d0840883cf 0x84e2848c728343))))) (q (q (q (q (w 0xce619184fd0695 0x5ba21ec29b1001 0x344373416f8852 0x144e289865e89fb) (w 0x146e35682f30ddd 0x37f237fc3ff0a9d 0x34433147098c62 0x136c204471581b2)) (q (w 0xb8c4e947179ab2 0x13243c647198502 0x12e46b481828e37 0x34426c809e8973) (w 0x187c26984bd0dce 0x9c06e44d99ade 0x1a1206eca511566 0xc345dc8625092e))) (q (q (w 0x279454b89f3153e 0x1a1616182d90d1e 0x2a8238fc50f1ce5 0x13cc59347238b9e) (w 0x13bc74d472985ca 0xcc42f947298e52 0xb0c64787070d26 0x1a4e00688188663)) (q (w 0x6400780170659 0x17be23c85ee8e0f 0x25f2270c4e10e51 0x1262397c0eb194e) (w 0x1612398c51114fa 0x3aac5a1863b0686 0x7b401c80d717f2 0x10c0a6803e8687)))) (q (q (q (w 0x1cd6009808d0bee 0x30bc0b085e702d9 0x152239dc51105d6 0x2c443bb8053070e) (w 0x32fc1c0438786d6 0x327c30c473f870a 0xb8c1408695174a 0x132435b4619857a)) (q (w 0x312c2ec44c98c32 0x14442d0855d16a6 0x101c20684050a1a 0x314a2aec5bb0c72) (w 0x19e42ca85490e3e 0x7bc334866b0d2e 0x157443b86e30dba 0x101c20684050426))) (q (q (w 0x56a0f7c5bb0c72 0x19722aec0990d42 0x1b3a11fc667047e 0x13ac68e459589d6) (w 0x138c04745a18906 0xdcc56e8bad1322 0x1a9c17986fb08aa 0x17a41d7408f92b6)) (q (w 0xebc2468b9688ab 0x16ee685881c89c7 0xc042f484e317cd 0x122c23444e38da6) (w 0x13ac21b82091006 0x11a630b85c317ce 0xa941378dc31001 0x16ec5f384691032)))))) (q (q (q (q (q (w 0x20042f48d8488d3 0xc0415a82c1100a 0x20742348be70da6 0x17a4234448b9a16) (w 0x20022ddc6d30602 0x11a45f389471d16 0x1866685881d0d4e 0x200456e82cb1601)) (q (w 0x16ec5d68d85172e 0x20742348be70c32 0x138c23445bb9a16 0x11a2271cd0b103a) (w 0x16ec40282d31826 0x2a0c70b81548c33 0xc3440a81810852 0x186440084f916e2))) (q (q (w 0x16ec40282d309c6 0x11a4685881d0916 0x2a9c30f42d397ce 0x13bc703430d8682) (w 0xae42c6448b89be 0xebc246848a8573 0x15dc2ad870489c7 0x11a4403458d93da)) (q (w 0x11a62da85ad103e 0x2acc1a286170b19 0x2e643e08809096a 0x206404e85c31a2a) (w 0x15ea2c6c46909c6 0x181c09689ed028a 0x2eb4368868d100a 0x345404e858d0d9a)))) (q (q (q (w 0x170c3e088091732 0x107423484e31032 0x4b61408674813b 0x2140f2837d1005) (w 0x23406f82dd0086 0x17dc2fc89ed101a 0x1d2c3658617146e 0x138c40c84ef0916)) (q (w 0x37c021414588d2 0x27b40f28631101a 0x181c6b88243146e 0x1b4433e8677100a) (w 0x20540a286cd175a 0x11a42718819013a 0x19fc2ac86d0813b 0x204c30184eb0b4a))) (q (q (w 0x27623484e3013a 0x80406d81e90e71 0x1bb440a850514a2 0x310440680990102) (w 0x1f04404826b146e 0x20618083cf0b86 0x1a1c06dc11f1029 0x1bb429080da823f)) (q (w 0x293440240db823e 0x17dc040880715ba 0x204c1a988010916 0x181c36684b50c06) (w 0x260427188190d96 0x47e234809d103e 0x9bc08f82cb01b5 0x20042fb8081100e))))) (q (q (q (q (w 0x181c25a848b1026 0x1b3430183531032 0x260440f84e30d96 0xbf2040c469013a) (w 0x31f427a409d81be 0x68a06dcb110932 0x16143a78c85199a 0x47e203846b16a6)) (q (w 0x201a0a2c26b17c1 0x7942ce446985a6 0x37c235cd710dbe 0x166a245c2e3167a) (w 0x2ec454486d904e2 0x138e30b85c31756 0xf0404087c11012 0x1a8440f82e30e96))) (q (q (w 0x3f440c86a7100a 0x1f0410a83b68783 0xd042bd4585886e 0xb8c30b85c309c6) (w 0x1f0440485851026 0x79402044e38102 0x18c453e85d706c6 0xe841d48213023e)) (q (w 0x9dc1c38666823f 0x36c1c3c40714fa 0x182457540db880e 0x101c08f80db0746) (w 0x14442f3853a823f 0x7f40b285e1023e 0xc043e08809076e 0x101c2e1809b0ae2)))) (q (q (q (w 0x322a08fc081101a 0x204406811f0c2e 0x16c448b80a8823f 0x1f0440480a98aae) (w 0x26e2e180810136 0x4e40768ea50dcd 0x5b4334866b0d2e 0x179c37086e313a2)) (q (w 0x59436c851102c2 0x4f432a40ed9512 0x266c567873b07aa 0x101430a8a5d0682) (w 0xb2c178809701da 0x11c402140ed82ca 0x157c0e882110d02 0x3b415782ad12a2))) (q (q (w 0x138c40285ef1026 0x12c404680df0782 0x170c04087c11012 0x7f416988070da6) (w 0xb742ff82b281db 0x25442af82110d02 0x37c04682af055a 0x794318846e8273)) (q (w 0x37c046803d05ba 0x38453489d082c3 0x1040f282970522 0x58434080130c9e) (w 0x23436982cb05de 0x201c369813901be 0xf04271880505a6 0x3b42588803010a))))))) (q (q (q (q (q (q (w 0xb4c40386d30102 0x1bda04dc3750136 0x1572076c9e702f2 0x123470384a505be) (w 0x4e61e086cd1aea 0x123470384a502b5 0x5861e086cd1aea 0x18e41218ad91009)) (q (w 0x12a409c881f02c2 0x35d4366848d1c0e 0x138c40f41398782 0x79439a41618df6) (w 0x200c1358c410402 0x138c40f86570532 0x1b2c2fb80810b86 0x5841e08d751c0e))) (q (q (w 0x47a0b6c819100a 0x146c04dc81f0136 0x26a08fc3c112fe 0x20640b6811f0df6) (w 0x26e1e4809a823f 0x255415882ef17a9 0x12941de83c11576 0x4e4569416d8952)) (q (w 0x56a09cc3c10d96 0x206434d82e316b6 0x4e437d8161103e 0xf04252816d100a) (w 0x101c4e3815a8273 0x181c040880d0b9e 0xaca0b0c42f0d9e 0x2d6c008805b01be)))) (q (q (q (w 0xef434d82e302c2 0x58604084b1103e 0x5b6401863908cd 0x25540ee815b0aaa) (w 0x12c42178161100a 0xf2404d881f1032 0x26e1e080810272 0x12c4078c4e901e1)) (q (w 0x256c04083c10ace 0x26c08f8e070c4e 0x5860f087d48273 0x155400881dd02d9) (w 0x256c40f84b101e2 0x26c08f81390c52 0x2eda04dc3c10102 0x12643c940f18c0e))) (q (q (w 0x16fc6ea411f881e 0x16d4002413983e2 0x2aec56e8e0082db 0x5e65d68d750d96) (w 0x14ea14bc29b1109 0x382441b42b39a5e 0xb7e47188ed11fe 0x216c5d6848d0e4d)) (q (w 0xbc634b878685df 0x2f43898bef0241 0x1dc43a18027026e 0x327426d853907e2) (w 0x105c38b8b9503ce 0xe8436e863d177a 0x2f620f85090d32 0x385a090c32b0895))))) (q (q (q (q (w 0x35c528413794fe 0x14612b805083cf 0x225c0ee81db0b41 0x1c32195c4eb0892) (w 0x1cbc3bb8a950092 0x2a94141828506d2 0x2a4a1d0c0eb1952 0x16b42c943b781a2)) (q (w 0xf26343862e8783 0x15da0c4c4e70311 0x107e21f84178cde 0x2202225c2c31275) (w 0x1a4c442446781be 0x10fa238c8e308df 0x239a210c42101a6 0xcc2254c81d001a))) (q (q (w 0xb0c52143318cb6 0x136e06781088963 0x34e456c40e781ce 0x12d453c81e103b2) (w 0x2b9c35c887311d2 0x178c3088691174a 0x15dc43e8aca89c7 0x146e51588368a23)) (q (w 0x4e4410455d83ba 0x20822aec55d0abf 0x20f22c2c13903ba 0x186c229458d8c1e) (w 0x1ca42468da68b27 0x2eb43658d7509be 0xa74400459d9076 0x293441145a1801a)))) (q (q (q (w 0x8dc2e880f08b4b 0x13fc25186ed0c62 0x1bec3508099086e 0x299c21e45b18aba) (w 0xf2416588330502 0x137c39485f706da 0x1bec35086b30b62 0x256c3668d750aba)) (q (w 0x13d21b6c6a10df6 0xd8c398834f066a 0x1f140e381c11056 0x20cc41e855d104e) (w 0x122a0e0c5d103fa 0x36c41582110d02 0x141431881c1106e 0x90c17881e501c2))) (q (q (w 0xa4c0e48b8f1512 0x8dc2e88b3f0522 0xa0400a8833011a 0x157441387c505c6) (w 0x36e1b6883d0d36 0x12346ba84df164d 0x122a0e0c0fd075e 0x20ac00a8833011a)) (q (w 0x137c39480131482 0x1a6c359855d0d9a 0x208441b836d107a 0x36c2d681c10532) (w 0x542458832869f 0x19f433b8a411056 0xdb441e869b069e 0x70414c8821106e)))))) (q (q (q (q (q (w 0x209441180db0b5a 0x101c6fc40db8b4a 0x1ed4218815a8383 0x23435381df03ae) (w 0x168411b882483af 0xbcc1b941df9042 0x1294593434f8df6 0x1a9c5d6848d1aea)) (q (w 0x2c9c219852e86db 0x11d221ec9550d4e 0x14f408c81811b1a 0x101c25a83e707b2) (w 0x16a4314882b1b9e 0xdb42da86a70ba2 0x1574008809912aa 0x13fc5c3411981b6))) (q (q (w 0x16d408c843d077a 0x9ac1a7827b06da 0x7f406d843712aa 0x157404c801103be) (w 0xd3e0418bfa8233 0x195208cc119106d 0x31aa1eccb11164a 0xf6413b83870c6a)) (q (w 0x175405e873b147e 0x1b3a1f3c1650c1e 0x101c1f384b51c1a 0x183c41285ad0baa) (w 0x71c415895506da 0x20f400a8833011a 0x1f1441b80110232 0x36c353855d104e)))) (q (q (q (w 0x209208cc1df03fa 0xdb62d685b50b1a 0xf9e0ef86d50231 0x301401287010ccd) (w 0x9dc2068b511aae 0x7a4184819d0156 0x20f414d88010206 0x172c41387c50df6)) (q (w 0x40e1b681df0232 0x21f40f2863105f9 0x37c30b837d028a 0x34545ee83fa84ef) (w 0x10742e58b99028a 0x26413c82771066 0xdd408188250bd2 0x209c3e2836d07ce))) (q (q (w 0x172c06d86a70aba 0x1672081c1df0232 0x2eb43658d75035e 0x1a9c35984370206) (w 0x15c40ef81fd01b6 0x5441940db8232 0x40e04c808d107a 0x1840508587091d)) (q (w 0xa6c4124061810a 0x4fe06d813f0233 0x69403c86471a51 0xeac0ae874f0f6e) (w 0x321c18884530ada 0x9bc63d8093191e 0x464049c61b0586 0x15744138801027e))))) (q (q (q (q (w 0x1b9a08cc0db1076 0x9ac10f824d080a 0x36414c88210ba2 0x60c66b8b430d22) (w 0x209c3e284c515ce 0x46400688250c36 0xdca06cc0db1076 0x158a09fc2f30b66)) (q (w 0x2f94072816909b2 0x1b9c1f98169850a 0x59431a87e3097a 0x20f43478adf002a) (w 0x9347438be3027e 0x20842e8826b0206 0x157441387c50532 0x3441288230c36))) (q (q (w 0x36c41d8a1d0232 0x5a414440d981b2 0x1f8c1f9800d049a 0x20da06dc4bd0d1e) (w 0x15ba08cc5c303ba 0x1744182413f8852 0xc120b4c8c504ce 0x5a464388210232)) (q (w 0x9bc06c88270f8a 0x6be10a8836834b 0x1f140ea81d91042 0x7840d741df81b2) (w 0x56a0d7c0d90f8a 0x78c099815b8206 0x3644188821035e 0x20dc0818b8a835f)))) (q (q (q (w 0x4640ed81dd0266 0x20ec35381df035e 0x20945268823034a 0x115a08cc0d91062) (w 0x161408c41a584de 0xbb208cc1190a36 0x116c3b5816b048a 0x1a5437a8a67052a)) (q (w 0x1af436089cb0cd6 0x4402d803e835f 0x8040f281f10206 0x18c42e8810384d6) (w 0x174432f87231056 0x774410861b04d6 0x2084255880083bf 0x141c0ee829b1056))) (q (q (w 0x77c06c88310232 0x9160a7868283bf 0x1b8a13bc5ad0239 0x2d4c6118c8502ba) (w 0x1b2c37d883d0426 0x199430e827104be 0x1f142e784070cba 0x20c408c8277104e)) (q (w 0x157c232427981b2 0x189c06c88310ad6 0x20aa176c1df1076 0x181431882ed04f2) (w 0x3f431385670bc6 0xf62176c1df1076 0x14240eb8821070e 0x28fc64e883302be)))))))) (q (q (q (q (q (q (w 0x12d4079863d0c72 0x1f140478b87107a 0x46413b8301104e 0x3f42f1862704f2) (w 0x36441881df1076 0x2f8c4bb42798b9e 0x9ac28480c30e22 0x273c6b882a703d2)) (q (w 0x1a6c11b81c90502 0x20f425a80f31762 0x9e4411895b170e 0x9dc41387c50b9e) (w 0x77c41d80fd0c4e 0x83c06c88310232 0x16dc08140c385da 0x20ac2b584651042))) (q (q (w 0x189c17685ff0186 0x77c41d80d91062 0x2edc31c815a8187 0x181c047883d0ba2) (w 0x1b3c3148b270856 0x20ec07e83ad0232 0x36441880c303be 0x20ac64581d681e7)) (q (w 0x208400a883311b2 0x1b3c41e860701e6 0x3f408c808f08b2 0x36441880c3075a) (w 0x46200ac1df1076 0x17442cd408f846e 0x2eac24a808f04d6 0x18a441e8b271762)))) (q (q (q (w 0xebc36786fb0c0e 0x46441387c508b2 0x20c406183ad01fa 0x208c0ef883b01b2) (w 0xa6408c4015802a 0x23c10a8820811f 0x1f1406c8015106e 0x23e07e8d74802b)) (q (w 0x81c3d983431b99 0x2f74323806706fa 0x290432f8b490472 0x310413585c70376) (w 0x79c14d80808187 0x21cc15d80c281b3 0xecc45680151b4e 0x181c36684b50bc6))) (q (q (w 0x1234480810110b2 0xfea061c9810d96 0x10e4479840d080a 0x7b420f87350cce) (w 0x23a4281820103ca 0x31040618db109e6 0x12d42f188ad0ffa 0x9ac2e386070d9a)) (q (w 0x2604365810110b2 0x852061c48d1202 0x40442c87fd086e 0x191c1a2838881e7) (w 0x185c68d857b1982 0x7b42e58b99001a 0x172c1008a01040e 0x99c07988e906ea))))) (q (q (q (q (w 0x3ce480810110b2 0x9fc27385e90185 0x6e400a410389e6 0x8c18483888233) (w 0x2e642bd840d0c8e 0x7b41ae8145040e 0x185c620826b0402 0x1ff4064870f0782)) (q (w 0x216444585cb115a 0xe7426c415b8202 0x30241018d21042e 0xd14573829b103e) (w 0x2e6444588ad0ffa 0x19a4338857b05ce 0x56c48386210aee 0x40442c85cb06ea))) (q (q (w 0x75e08085dc82b7 0x56e079890102b6 0x188416384d30d7d 0x40442c81df8b96) (w 0x137c061862c8407 0x16b436686cb1aea 0x5410189070e1e 0x2404079888b02b6)) (q (w 0x2edc21080068187 0x7b41a280c3098e 0xdf41268b990af6 0x1ff430b8c4104d6) (w 0x216448085cb115a 0x1e0ad80150202 0x1c061c1d71201 0x4044c78858800f)))) (q (q (q (w 0x1c46080c30676 0x29441a440079202 0x23a426f80c381ae 0x9fc6f48d2d002a) (w 0x1b34047848d096a 0x3f42b888ad0ffa 0x305c00a408f800e 0x222c00688e9054a)) (q (w 0x23e047881e81e7 0x3ce40f80f3000d 0x1b3c31489f71a59 0x1c1a880fd170e) (w 0x1b1c4ff846482b7 0x9ac04785d102b6 0x56e0808859000e 0x12ec33385e50671))) (q (q (w 0x28fc2038c6b14d6 0x24440ad88c100aa 0x9ac00a8be30326 0x1c2b888e9054a) (w 0x207c2e880f30b5a 0x56e047810110b2 0x3cc2d68091000d 0x23ca047c08f103e)) (q (w 0x1ff4048c1c70742 0x216440f8007115a 0x23c460815b0202 0x23e08088590272) (w 0x19c11740f38536 0x10245c9870d041e 0xb6c70282cb05ae 0x368421082c10c7e)))))) (q (q (q (q (w 0x9d445687fd096a 0x4bc0ec87aa80cf 0x2e1c36786291a5a 0x21cc0f0824d00ce) (w 0x3f42e882751492 0x3cc4458859000e 0x3cc08140678202 0x40c52c80148207)) (q (w 0x222c42c800708aa 0x19e033810101e6 0x1214275852f0891 0x19c474808f0546) (w 0x541608a4b000e 0x19c47482a504ce 0x40442c80f31116 0x99c1984067800e))) (q (q (w 0x1ff4047c4b10826 0x21640338907115a 0x9346b240f38202 0x7640f084f50f56) (w 0x60c00a840509c6 0x3674135821f17c6 0x22b43fe85d10c36 0x241c0808859000e)) (q (w 0x40e079888b00ce 0x3cc0adc29b1115 0x3cc081881e81e7 0x1ff41ba809081e7) (w 0x40442c8007115a 0x22b4125888a8123 0x241c40f810110b2 0x244474410380ce)))) (q (q (w 0x2a6c46081f109da 0x7843d58a450402 0x76450e826b10e6 0x3cc00381030372) (w 0x17440338907002a 0x1e0808859103e 0x3cc033817f120d 0x40442c800701fe)) (q (w 0x3642003c00702b6 0xa243d88da303e2 0x13041ef865f0a92 0x186c13584d5191e) (w 0xa6c40f85d1058e 0x19c48388ad0ffa 0x246003810110b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9298023757608678400028),(1,69825498636350),(2,17181605972),(3,17046683676),(4,77379443782593025391337568),(6,5704785945),(7,128657491853445),(8,15369789542),(9,15772442726),(10,1277980),(11,128657491853459),(12,128657491853475),(13,109962437926952),(15,2804112281281264459785),(18,119988322720104708374110214),(20,382846103252606981),(21,125908309147688),(23,125357748953229),(25,9076870068534930620518),(29,57179973951495),(30,9076843043636752203878),(31,9076870068534930358374),(32,1071984267951915110),(33,9076870065234516426854),(35,57177356247045),(40,131407344558183),(43,8523620439),(44,9740205143287027277828),(45,128108474212454),(48,609131789255671553365013200998),(50,314456719542176744760926117894),(51,17047724158),(52,737835537449984749466391167005),(53,188180789725234124029280960516),(59,116559574630424),(61,17281302703093895289123714252430000134),(63,57181517512751),(64,139098422247448),(65,1823983139865886726),(66,128106594902118),(68,66196510885647647783788605),(69,128108473950310),(70,16577650790),(71,4612122903879488970758),(72,17047232638),(73,311998672595297419729609916440),(74,11678236816),(76,17114783846),(77,1139545958608207896),(78,74357719524863211935154275),(79,1947269792179342745701316231856134),(80,968384432145981542),(82,990910679573143714),(84,2576123542325500037214518196584454),(85,436871705521168396),(87,68726255484969),(88,120960709206169),(90,9445732885817342435424),(93,140203773485158),(94,38386973855495975151878150),(95,68725986992187),(96,140203772993638),(97,247617327702785461554025537542),(99,14362566807),(100,139098757693504),(101,106114550341728),(108,76471678966233894788702237),(109,778601280548268842751519077293779383490103751705954033670),(110,83419276146178874316881938),(111,118210990497894),(113,382823562593116179),(115,391830761713639443),(118,5172633493308538168597565043597409),(120,130299510718505),(122,108309143945317),(124,74356907868128918665101458),(125,117658348617879),(126,16980599013),(130,257517522770025224583413702672),(134,76473782570676315900608669),(136,68916889244808478203207776),(140,106113677393948),(141,21103644556690362094476323664372482052),(142,9445872513899808071776),(143,237708971094869592689223008262),(144,7969952822022749962372),(145,114912388055181),(148,572025880340553754),(150,67076786634811),(151,14698373267),(153,117112149655684),(155,8412706207741372940429),(156,843817),(157,68726456885340),(159,968391031363125350),(161,121509256028245),(162,60480119676969),(163,950312853393612825),(164,1004424227301081185),(165,563005484463325204),(166,8597209677274547552358),(167,15369674963),(172,105007722864672),(176,1031413385311436824),(177,128106460668006),(178,8523210793),(179,16949563708186773108130061673681698820),(180,4612064357084333154310),(182,1148557007428255828),(183,7933059328375423500347),(184,716158662750691460),(185,864796144299262113),(186,8523358267),(188,77380587633862828134719588),(193,68726725288027),(196,139102919286941),(197,69825498177561),(202,309504959495715680956828590086),(205,2576088873354274881393448492187654),(208,14462684238689358585862),(210,4612154438972552519686),(211,237703832053155936910962720774),(212,95668317429913),(214,7969961829224621981798),(215,20937876462621052726519995932963184662),(217,88521223381088),(219,88521223315552),(220,106113677893728),(221,69276011233321),(223,1031442525658071142),(224,53331213467716),(226,2190750327379588872977613884432390),(227,1031442525658087526),(228,8523595835),(229,64383048099015840966180965),(231,609136625475021959943185571888),(232,11476992167),(239,563005484463104029),(243,414379000178384921),(245,14499609271828331798594),(247,38387195238937358969937926),(249,122609708105927),(250,57181517389871),(251,10847144907794660253730),(252,1148547113166618726),(253,95668787273890),(255,311992929976338370547667189790),(260,55531780341801),(261,139105066057786),(262,7969930299079227113641),(264,8191322758109136601190),(265,69826371133531),(266,55530974683142),(267,19949563645109044401799172),(270,116555011227689),(271,68726456713257),(272,105015844102306),(274,1031449120714539162),(275,53330676506649),(276,8523849757),(277,2150158272886626212480041504374800),(278,468429891147636785),(282,125908377215129),(285,4990062092078693268100732313534505),(286,2576138394884965890809283632824326),(287,59380607877167),(289,8523726907),(290,1126035162142621909),(293,4611983291739673952281),(294,57177826205731),(295,963886877013450836),(296,9076870065228073197607),(297,50780677399592335007785000),(301,2555846082366163909011790016790548),(302,74357719574409956944035942),(304,9335106463470297022591),(306,4362461216),(308,1139541013222342803),(310,9445872514448490143949),(313,8449577170191053504614),(317,12886352040),(323,7423673908471319598763024400646190),(324,982955825699088331681887830022),(326,423386196278976534),(331,125354594041920),(340,9445872513899808006240),(341,1062977070777794662),(345,105785658232683075817701406),(347,562986241667342342),(348,562986241667588102),(351,572025877857583163),(359,3959676953),(360,9445732883617581105248),(361,83571407069208),(365,35738154672145),(366,8781695138458540515430),(367,68914416980221753228427292),(368,4584359425509760142204553722282086),(370,1135035763589218428),(371,59380608049187),(375,633901773121678872756512882746),(376,8523702334),(383,140754468831461),(385,9445732879216514170973),(387,8191327264457543041126),(390,563005484933226573),(393,4990059617109146421714383445049446),(396,3984965149813685862425),(400,89070240825411),(405,9335119971520802529376),(406,109412279795844),(407,116009349562500),(414,138551418126360),(415,2535563674273780216083619678142470),(419,97926090784102505085403161),(420,247617327481424532669510918150),(421,11953940565911115702276),(423,311994441502579271313374969862),(425,1148557009978892384),(427,76473007663298486010167382),(428,1139548709199716553),(429,7933005282983690838118),(430,57181383295017),(431,1148547110884655206),(432,486445940870553617),(434,9224362947534483267686),(435,179226167279687),(436,179227241021511),(437,179227241136199),(439,14362935495),(440,140203504844902),(444,21762362033678585266511876),(445,9224362946984592326752),(446,6778331174),(453,1139545961427255398),(455,76774833294336121321078881),(456,9076843043636752220262),(457,70125003020314914723446809),(459,468396903785242641),(461,486445940870815785),(462,19948973277232295430979588),(463,18444864046566870888793636277804122116),(466,2576128491667288976607106325151750),(467,1139540461855711328),(469,1824016129241743426),(471,140754468774108),(472,8117526752068813783141),(474,9298212976966775767068),(475,46730922057736),(476,120407396073604),(477,129203489095812),(479,631423777017194530816574857313),(480,1139548157631504480),(484,9445881521099197046880),(485,990910679573053627),(487,4295295000),(488,1108014715043799142),(491,114912388489360),(492,1137470048974108833401286815145516759265705990),(493,999917329072070758),(494,1126024166086713446),(501,16040419431),(502,9334782164709875376193),(503,163421989345381918547571277828),(504,1783450743219552262),(505,1783483732595408962),(506,19948788832309556472315908),(507,1751925545827958790),(508,563009332753702937),(509,144296673199033324092681575876366193262598),(510,1058448728246173840),(512,1139527817203302496),(516,1765436344710070278),(519,12396644407632368042000),(520,114912724066400),(521,8389140527),(522,114912455172192),(523,59380608049235),(524,257513593502721945420435718148),(527,3984965149814021595156),(528,50583239368723),(529,4685959440663499808841),(531,1153060609606770784),(537,1126035161941237907),(538,981902380739747986),(545,17614238565688349123615164721960976390),(546,77380587633793002098991124),(547,8634067138275356352716),(549,68726255263785),(553,563009333559468092),(555,37782769164063150241611782),(556,1139548158973976672),(559,1139545961024602214),(560,1126002721985609872),(561,963853891664617496),(562,1062975420436652134),(563,7416487439517048553536),(564,105563317854232),(565,609134810942697999217453416507),(566,999917878962077846),(567,1026926278358106197),(568,1026937276159164516),(569,68726054076475),(570,140200551866512),(571,119311441764448),(574,119311441666144),(575,8191327264458147430550),(577,119311307448416),(578,119311307055200),(580,119310501748832),(582,140754468823269),(584,1126035157645672580),(585,68725986893865),(588,1841997538375368710),(589,120410818961565),(590,14161354898),(591,8117522257818525302825),(592,1947311887884293657978207954206726),(595,69827377856577),(596,1135023664531472449),(597,4899282969),(598,122609909063777),(599,117661972979867),(601,257520544789376820230125486104),(604,69827377766491),(608,68725584134173),(612,4686035998006391037980),(618,68724644610077),(619,262472305979671137239836409884),(620,6277849672538741065782398750969351220486175663306758926024710),(621,144131132672360467),(622,121510733455456),(623,139103053766752),(624,8634071608333704101916),(628,1126035161941205139),(629,139103053717600),(630,121510330343520),(631,139103053652064),(632,121509793472608),(633,139103053258848),(634,1837526928123854914),(638,17614096571487242670524277350796935172),(639,8154442781860312612961),(640,436899747496976409),(643,125908377215072),(645,1783494180170465346),(648,900812291699417186),(649,906210193905181371857572855854),(650,8117526774612090896516),(652,13221773458),(654,12913288357382577635358),(655,140202699612256),(656,140202699579488),(657,140202699120736),(658,1053962173867958469),(659,1004422578033639521),(660,1144036915529629793),(661,1144036915530088606),(662,141304291885153),(663,15369658514),(664,9224362931587940327571),(665,14499438113597450928132),(671,69824827318297),(672,141302077005920),(673,141302076940384),(674,141302076547168),(675,141301808111712),(676,1769972933713297474),(677,8191345279406278180960),(678,9445732885817342558304),(679,9445732885816805687392),(680,141304157175905),(681,9445723876418527690848),(684,8744783632613942902984),(688,6174711875),(690,1126006022265323664),(692,1126035162142490787),(697,9335183025764077510752),(704,360328107062009881),(708,1026937271796539457),(709,1765480877145587718),(711,8389435452),(712,16617074130405028361817667588107321348),(713,68725986992188),(714,1139548160517644384),(715,120960574849193),(716,9445872513899875352804),(717,21103685190843581805949672556085886982),(719,53330676416543),(721,8560307181928007909478),(723,311980235037580650697946431494),(724,1139536613565079654),(725,61027257827375),(726,141304224292960),(727,61030076661810),(729,141304358510688),(730,141304359002208),(732,109962437927015),(734,267426181904570926632681062406),(736,1031444725486919776),(738,990909029500002437),(742,454903698901245960),(745,166075907614465590813080528909874447482903),(748,56629546836009),(749,68725986828313),(751,119309897892001),(755,8523096095),(756,141304291393633),(757,120960709206112),(758,1139527817203556448),(761,2150175605558333572413412910432262),(762,37781736065329679256756230),(766,1135032463309357120),(768,1139539912636768352),(769,1153060609606721632),(773,436899746289000473),(775,8523522113),(789,1153060608130441318),(797,19948788832312304915841028),(799,35738288988189),(800,2576121064631110260203554825437190),(801,141304157175935),(802,118479416344720865287602182),(803,13503584176538450182190),(804,15053020599040051159106),(805,19949157798725024617799689),(806,237698391407338813264566026246),(807,139654017663150),(808,163423198271183513280208568324),(809,14610114065644726231046),(816,129205368479907),(817,30529029805961730265759748),(825,59380608016401),(834,572025876582506502),(836,38387933104198906747781140),(837,14610114065644726198278),(846,8523849820),(847,14462540113055049785350),(858,563017030140862524),(865,22065331362853739311546377),(866,147019264542846490786566762669879754866728),(883,262470491963644302907209203716),(889,1153061708313116862),(892,4612122903879488839686),(894,163425918354255128197714804740),(895,9445732885813583937617),(899,128657491853511),(900,1076413642154975273),(901,2875719),(902,14499438098204019703812),(905,14647012050793696116740),(906,250093812170479058620862603270),(908,69823015378986),(909,68727664812109),(910,5132034006641240828010318250385492),(913,59380138057776),(914,237708971094869580593655521284),(915,9335106465118758625376),(917,1769974584054595650),(918,69827377815614),(919,2069021206831636334624204998746118),(920,67959357408044335892045904457857572870),(921,14499618279578013556770),(922,71637525808820345906708582),(923,3219733),(925,69825498677279),(926,486445937112391697),(927,802216581217963559589350285382),(930,121509256011858),(936,3350817),(937,101553827599752209413570576),(938,3252519),(941,3219755),(944,3219773),(950,89070240825351),(953,3252549),(956,3252551),(970,3187055),(978,900808995714924616),(980,756693807639068712),(982,2150187987981889525463080228667396),(983,1026909785281298532),(991,864780198695960640),(995,954852191243370580),(1002,729666712316706840),(1004,1134996176338190460),(1007,14832099453),(1009,68727664713805),(1015,139102919524565),(1029,1053962173800874068),(1032,1031445275444158665),(1046,138551351525437),(1047,1148522371134759059),(1086,59380406698025),(1095,140200686084250),(1096,4362584096),(1097,140200686084266),(1101,990909030104408205),(1103,1108014716319056059),(1113,35738289143849),(1130,53332488200209),(1134,68726456885308),(1156,4362584124),(1159,436899197472735261),(1160,53331481591837),(1163,57181517660207),(1164,47834259308569),(1165,6644285478),(1166,26391030841352),(1169,8389140539),(1175,15302197395),(1176,436884902144081945),(1181,68726255222825),(1183,68725181472797),(1187,1139548160517644445),(1188,9076798002144061595798),(1191,140754468700286),(1193,11274821639),(1194,1139545960823275707),(1200,8523358237),(1205,105563384447016),(1206,10268180520),(1216,140754468954238),(1217,120960977666261),(1224,135802438246554),(1226,68727664844860),(1230,53330676416541),(1235,436896994557108244),(1237,90067187431813888415645708),(1238,7859218286896569565320),(1239,68726255484988),(1241,842257801035653183),(1243,1139529467410686109),(1250,140754468831419),(1254,9076798002144061079635),(1255,8523309078),(1259,51682885672982),(1264,7382802497),(1269,486445940870750225),(1270,7248601189),(1271,6912745513),(1273,69823350931504),(1280,56631627218985),(1282,409607),(1283,53330676531225),(1285,436889300727308296),(1286,35738154917936),(1287,67627213717605),(1288,328785314464317460),(1289,1026922976333275177),(1291,3959808041),(1294,1024059),(1295,68727664812117),(1296,3837251568591855493145),(1297,4362567712),(1300,6980149346),(1301,843877),(1302,3726679198787327729689),(1303,140204713017564),(1305,91816200634409),(1306,59380406493252),(1307,59380406591561),(1310,57181383336009),(1311,53332488560672),(1312,6778691657),(1313,35738154770464),(1314,40135395975193),(1315,4362559536),(1316,4362559529),(1317,436884902009765917),(1318,532539),(1320,50583374045204),(1321,11207688242),(1322,4362559526),(1323,237708971094752496350132379657),(1324,53330676359197),(1326,57181383401549),(1328,6510092317),(1331,47832916967449),(1333,468427692459982856),(1342,3837359656632314044433),(1343,120960709206217),(1346,139104999932013),(1348,69825498669118),(1349,68725986779165),(1354,47830433693704),(1355,69827377741886),(1357,990894733097410707),(1360,486445940870815792),(1362,47834460635158),(1363,67626139820100),(1364,563000536661000252),(1365,237708969987889299084955287558),(1370,1153027618216861745),(1374,495453140125294609),(1376,138549807513624),(1381,900812291498090536),(1385,15906668763),(1388,1126028562656616602),(1390,130307900031163),(1391,69827377856604),(1395,563017030879158357),(1401,1139548160047816861),(1402,53328394526728),(1404,51682885672985),(1408,53330676531229),(1409,138003475005653),(1415,59380607877185),(1416,3763523139640452431888),(1417,69825968513071),(1419,47830836387860),(1423,8389304349),(1426,436889300727308313),(1428,1053962173263855674),(1432,382828510462550021),(1435,262472608100405034160608231430),(1440,1053962173263904832),(1441,50583239335955),(1442,57177356312581),(1445,46730989215763),(1448,436871705521192977),(1449,2576128492272046993798200480104454),(1450,137455463973027),(1452,3763460089245669244944),(1453,69827176489022),(1459,11678318759),(1464,572010484828979259),(1470,1677885447),(1471,436896998315237401),(1475,139103993372892),(1479,69822948040727),(1481,139100973129898),(1484,7181500517),(1485,69827176489054),(1486,1053962173263708200),(1489,2147688455),(1490,8389492795),(1494,140754468700347),(1495,17946687568739808141420639915704778758),(1499,60480388137001),(1500,69827175915551),(1508,5704802324),(1509,105784551419031454325391380),(1515,59380540940329),(1518,61029875048489),(1521,468400752277266437),(1524,2190757757739575665019350268755984),(1529,35738288988192),(1532,17044376592404),(1534,2576168109073202752659174725910534),(1537,141295767789633),(1540,57177356312593),(1541,436884902143926297),(1542,31434395815928970195705864),(1547,4362313753),(1550,184663529318678545),(1559,53332488216599),(1560,3984965149814021595204),(1561,131402915176610),(1567,1769950940862922756),(1571,184665178854596613),(1572,9224227823595561549836),(1578,53330676514847),(1579,9335178527112722817234),(1580,15369125928),(1582,40136536825881),(1584,56631627358249),(1587,436884902143983641),(1588,140754468692181),(1589,495449290224042025),(1594,3221561382),(1595,8389361693),(1597,68725584339004),(1602,53332622778400),(1605,572016533216960585),(1606,314470320990737138909272211462),(1607,8389484604),(1609,120960574963781),(1615,68725987041340),(1616,60480119693379),(1620,215427259165951390382534369286),(1629,463922444504735766),(1632,59380607361033),(1641,59380608049203),(1642,3984965149813551693844),(1643,563009333223923732),(1652,1130529414847176891),(1654,8389451877),(1657,8523669563),(1659,116561118134321),(1660,117660629778481),(1661,69827377799233),(1662,139100973129882),(1669,8523849793),(1675,138549807693948),(1677,60480119676993),(1683,60480119676975),(1685,495452589698654230),(1689,1031443076219551945),(1691,15052975561944064507934),(1697,1144039656389091391),(1703,120409275457693),(1705,129205569806511),(1707,436871705521209361),(1712,59380608049219),(1713,55531042054185),(1719,468429892288192517),(1720,8523309094),(1721,990904078744895620),(1722,140754468946125),(1724,68726456885316),(1726,436900847075696665),(1727,17946687551394140407802964222182359046),(1735,47834460635161),(1739,563005484463104005),(1741,9335106465120168443968),(1742,8389402653),(1745,2550341651),(1746,1053962173263970376),(1747,619041656910199498721222525084),(1748,124807120502938),(1749,486445941139349577),(1757,105007723020336),(1763,69827377766429),(1767,139104060407995),(1771,17946687553875460726384992395917836292),(1776,1053968221517553861),(1779,1053962173935091798),(1783,121501874036756),(1784,11275534401),(1786,1031445275444158597),(1790,495449290224181289),(1791,1139529467276329117),(1792,1053967671761666148),(1794,4362567727),(1797,8412706208291128672397),(1808,14361993223),(1810,69823350775837),(1818,130307900006554),(1819,125906967478336),(1820,1139548709803753685),(1821,572014334193737793),(1823,6308945927),(1826,117656267792451),(1837,105564458860608),(1841,382851050518061083),(1842,69827377504297),(1843,35736879628317),(1844,1134991223099465768),(1846,507911),(1850,9224444023324234522794),(1853,118761551708293),(1854,1026939476592181448),(1859,68726859563056),(1875,1126035162478100684),(1877,50583642480660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2482532 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222c45687fd056d 0x1c03389070122 0x19e2768014800f 0x186240808d00c1) (w 0x2af2048c35506b5 0x3ce3d983f10c8e 0x17d2080ccc106f1 0x381426a819505ae)) (q (w 0x56e06382b08207 0x213a0bfc1b30029 0xe34021419580ae 0x75e50e883e8367) (w 0x80e21484791a65 0x1a0c2e185551451 0xefc62c842910a6 0x1ab4179849b105e))) (q (q (w 0x8de42b8a1d107e 0x316442985c31451 0x20bc30d8ae70cd2 0x213405f883f05e6) (w 0x215c6ce8015046e 0x75a05fcdf11082 0x5c407d41d7824e 0x7643d481d7019a)) (q (w 0x33b442940cd83c2 0xb1c0d740cd819a 0x540c984cd121e 0x26442780eb019a) (w 0x37c405f867b0d0e 0x200c42b88430da6 0x2644165872c817f 0x2342648253107e)))) (q (q (q (w 0x371c00a8057109e 0x1322066c84318b2 0x145207dcdc71086 0x287c426417189ee) (w 0x13a4357801702e2 0x10c409781270d1e 0x371c00a8057109e 0x36a20b8c0fb107e)) (q (w 0x20fc0938171044a 0x7846e3801501f6 0x33606681d918b2 0x10a41c78acb0395) (w 0x213424d8057109e 0x2b9c4f68015107e 0x1a3c3108dc701f6 0x1c0668853000e))) (q (q (w 0x210205fc857017e 0x4d427040cd8002 0x5c60b2859a81f7 0x6be26f84ef1681) (w 0x72e420800d1099 0x75e2758485088d 0x8de442858911c5 0x11aa129c4a91111)) (q (w 0x9de33d86810d36 0x474314862703ad 0x75e2728014823b 0x5213cc2c50029) (w 0x139c00a40fb81f6 0xa8e02b88f084ff 0x52152c1d10c09 0x31c08a42a782aa))))) (q (q (q (q (w 0x121426e844885db 0x5645c942fd8856 0x14640ea81cd10a6 0x177c6ff41598302) (w 0xc0429881590b2e 0x121440c415989f2 0x8643ad869f0342 0x2fcc11982010482)) (q (w 0x9062e8826f0fe2 0xbc06389ad053d 0xb2c12089b71bfe 0x178c56e80ad10a6) (w 0x380403981c303aa 0x18c01683e90f5e 0x5640aa81511536 0x82c4a381890c0e))) (q (q (w 0x32418082b510da 0x226a063c8e309f2 0x198415680190cfe 0x55401687af039a) (w 0x4da0acc31d062e 0x1c02b88ed0852 0xb43d781cd1126 0x1540828382805b)) (q (w 0x22ec02b818b1812 0x224c29280070ba2 0xccc28c81cd0cc2 0x23b402b8006820b) (w 0x113433d8429077e 0xb40aa8315020a 0x126c497829b1032 0x23fa016c29910a6)))) (q (q (q (w 0x4e41b84105943a 0x55634e8006826f 0x17fc33d842901d9 0xbcc449888f026e) (w 0x32447f888502aa 0x1abc27684b5086e 0x214c27284f71c02 0x414016886c826f)) (q (w 0x22843598685110a 0x350c633402d8fe2 0xb7c064881904ce 0x4d402b802d11fe) (w 0x27ca016c007086e 0x32413380c9018e 0x1bfa0aac007086e 0x4ac10f852b02b2))) (q (q (w 0x5444368125024e 0x22140dc81050bd6 0xb40aa88ff0d0a 0x174400387f11142) (w 0x324082886d026e 0x3a1a016c43703fa 0x82c36640c98c6a 0x16b42a785050392)) (q (w 0x41600384f30372 0x152405ec4b70179 0x41420684050c8a 0x199c32f83ff0c6a) (w 0x8dc47187f11142 0x137c6d34105800e 0x1cd406c88ec826f 0x369c4368d7103ca)))))) (q (q (q (q (q (w 0x238c09a81fd0272 0x1b3426f84b508b2 0x16b43658d750c5a 0x55614d881881b3) (w 0x1c1e488ed03ce 0x12d431685f701b2 0x16b436686cb1aea 0x8e206cc45911c6)) (q (w 0x181c13582e300ca 0x1a941058e01074e 0x228406c89810d46 0xc1a06cc5ad0fe2) (w 0x22ec29488190902 0x55c07488ed01c2 0x166c0018293080e 0x1a3434c86d70782))) (q (q (w 0x221401681050cda 0x2b4c333865f13e6 0x181c3f888a104d6 0x59409c86d3002a) (w 0xbcc0bc40038ba2 0x7a016c6a10df6 0x26ac103823107a6 0x38140d0875b0432)) (q (w 0x290c2e8826b049a 0xd4c09a87f118aa 0xb444282a10d42 0x40c1258aaa803f) (w 0x104c16b85d1043e 0x1fc44508a430616 0x23c47f82c304ce 0xb63f888a111fe)))) (q (q (q (w 0x7c107860d0461 0xb2c6a180151726 0x2834436830b133a 0x3b200fc02d04ce) (w 0x11841ca82f901be 0xf8408981a90362 0x18c41898e01021a 0x2a845db83ff1176)) (q (w 0xd4c1338607161e 0x23e04c81890ba2 0xd7c01f814d0869 0x3804009838b0176) (w 0x1140478a2f09f6 0x27bc0f28099040e 0x6242e8892f0402 0x10dc2c4846f000e))) (q (q (w 0x54436820b018e 0xc040fe82c1056a 0x1b2a047c02d04ce 0x16d45d68d75026e) (w 0x22ca063c6a706a6 0x7c0fe80c71a86 0x7e509802d011e 0x1b444c080d90005)) (q (w 0x7c44285ad0d9a 0x13cc06c80148007 0xb600f88850006 0x35ca047c521000d) (w 0x1a9c579812709e6 0x389400a400b8016 0xc0436985e90016 0x239c0ba8867000a))))) (q (q (q (q (w 0x7840ec83ec8017 0x15ea005c8e70016 0x12063c3c3078e 0x2c47182091806) (w 0x2246dd8d4e8017 0x36648d85768113 0x1d5406c82e703ed 0x197c71d863d0d16)) (q (w 0x1f942e18617061e 0xb4c16c830119ee 0x366005884d053a 0x364471800b0055) (w 0xc0438180048017 0x2e00586b30da6 0x144a015c21d11c5 0x20c3b787b7068e))) (q (q (w 0x10142cf826507ee 0x67c5878407081a 0x1c3f280050b6a 0x185c13785c30016) (w 0xac426807711c6 0x22543f284568057 0xac03bc8e704de 0xae2015c8e30b86)) (q (w 0x239c43388950fca 0x1c356802b01fa 0x1e5432340838016 0x1cfc12385e50ede) (w 0xd8c2038dfd1542 0x2642b881e50086 0xac008800b000e 0x2a8430e82010baa)))) (q (q (q (w 0x22d438485d504ea 0x173c13781ce81b3 0x364426808b080e 0x2c00380990056) (w 0x5b403b408b916a 0x173c045800b000e 0x10bc2b44077916a 0x13a40fc87c71016)) (q (w 0x78402d809901be 0x2934433408b8022 0xfc0ee81d081b3 0x12bc67e82b10dd2) (w 0x1a0c02d85a90116 0xaa045c0110132 0x5a442640ed83ba 0x239c44a87e501da))) (q (q (w 0x1406c808b01db 0x1c015808300ee 0x16d407640778016 0x20e0058007000a) (w 0x22e14e82271025 0x189c38e81d90f8d 0x22440540d983c2 0x267400a8af301b2)) (q (w 0x1ab4041802b04de 0x142a8800b000e 0x2132015c0830602 0xac43381390116) (w 0x1a015c08300ee 0x1874035407788ea 0x862041c231045e 0x26ac041806b0746))))))) (q (q (q (q (q (q (w 0x1b32035c4090eb6 0x1a041c5ad0d4a 0x147c00340898b6a 0x101c30d88be8117) (w 0xdba06cc6650cbe 0x2a846bf40ed88a2 0x416242844e8207 0xa32086c6271ce9)) (q (w 0x141c12e413781d6 0xae441f414d8022 0x215c0acc7c91086 0x13b413c86c082db) (w 0xac43f4175896a 0x6a6307802a8313 0xaa059c0b30245 0x137c041402b8b12))) (q (q (w 0x436351810c8107 0x92091c1330891 0xa6c0c44025806e 0x6c61018356806f) (w 0x1b7a0dcc1d30449 0x10b408841cf8d1e 0x5162e381448223 0x29aa0fcc5c706b9)) (q (w 0x3f408e420f8b9e 0x87671c8c56823b 0x2eda112c4cf0619 0x189c39a422f8ba2) (w 0x8de19487ac8463 0x192120ce6d0a65 0x2df404f40658576 0x91e5e4825a813f)))) (q (q (q (w 0x69a0b3ce3f02cd 0x1a84003424b87b2 0x97623c894884b7 0x1a132c6ad000d) (w 0x1aa400342798d0e 0xae63558006851b 0x1a04cc099000d 0x1ba400342d78df6)) (q (w 0xc16375800685bf 0x1a183c6e5000d 0x30400342f385e6 0xbd617a80068183) (w 0x1a17bc2f7000d 0xbe400342fb85f6 0x2ee05d800685f3 0x1a184c5b3000d))) (q (q (w 0x1bcc003430d8a46 0xc5637780068627 0x1a198c6f1000d 0x1bdc00343398dda) (w 0xd0e369852a800f 0x14a21a3c6d30c9d 0x1b4c29643518da6 0xd5636985e886a7)) (q (w 0x52093c1270029 0x4ac00a4125824a 0xd5e27d80148257 0x521adc4f70029) (w 0x1bc00a407180e2 0xd7627c801480df 0x520dac1b50029 0x6ac00a406d80da))))) (q (q (q (q (w 0xd7e27880148357 0x521b6c4f30029 0x54400a41b7836e 0x560a9801482a3) (w 0x1d2098c1350261 0x4d40de4075826a 0x4d609a84fe82a7 0x22020decd610d89)) (q (w 0xdc61b180df1b1e 0xcc21b9c27f1681 0xdba028c33900a2 0x2ec19c8043011e) (w 0x12bc15743798026 0xd5c1b943838d06 0xe1e0be835086e7 0xf6c0be87ef06a1))) (q (q (w 0xe2c6cd417d827e 0xe26033844e86a3 0x260a0ebc1d71305 0x5dc098438b89ba) (w 0x7ee17c81fa82ef 0x860138021041d 0xe3628280e10421 0x1c4a1c7c0bd0b35)) (q (w 0x2fa43c88bb901c6 0x283c17380c7081e 0x2904135837d03f2 0x172c6048d6f0c2e) (w 0x23c12e847e81c7 0x976214847704f2 0xc6630985c30631 0xcee19d86131469)))) (q (q (q (w 0xad44984395910a 0x4fc1c383da8743 0x5f623c817c870f 0xbd617b82f50129) (w 0x22fa1d1c13910ad 0xc521d3c8ff146e 0x79c47843ad8132 0x23c13c83388767)) (q (w 0x7e00f8884877f 0x5421e0c2c30d81 0x64456043c3824e 0xf262e188fe878f) (w 0x11241e9c42d1a2d 0xf1c0cf848300ce 0xa7416c8891103a 0xbc15343c78056))) (q (q (w 0xf4c033844d07b3 0xa7440e819f0322 0x9bc16c830f0302 0x39f20c8c02b078e) (w 0x15c478847b0852 0x179c32643c78056 0x804187805303da 0xb64133863f0b9a)) (q (w 0x23fc3fc80ff078e 0xdd41e4819110ae 0x14c62e881c80a7 0x302a029c19110ae) (w 0x10dc10443c785b2 0xac40e83c70793 0xf1e0c8885711fe 0x15c630838711e1)))))) (q (q (q (q (q (w 0x121c133899d03ae 0x14c45f83c70792 0xac47f819110ae 0x213c3f4821480a7) (w 0x646015843711da 0x6440588b0106b9 0x64616c802b00ae 0x54403980ad05d9)) (q (w 0xc2c0c082c1054e 0x2c42e2834d061e 0x644275826f020a 0x2b6015848705b2) (w 0x37c20c8c20910d9 0xd5436640ad815a 0x2b6056805283af 0xac176c1d50801))) (q (q (w 0xf1e16c8a06869b 0xc041e3829d08d1 0x2b602980ad069a 0xd36058805710d1) (w 0xf1e0cf850d1909 0x11341e9c3330459 0xc3c1e388690852 0xd341698931033e)) (q (w 0xac1ae886d0b92 0x156433f81d6833f 0x75e015835d0602 0x2c0c226811307b1) (w 0x11a40eb86cf0cfe 0xd74180819f0742 0x151c15341138056 0x1b445818573033f)))) (q (q (q (w 0x15620ebc35d0b2a 0xbc0cf42d38cfe 0x20fa0cfc44d0892 0x9bc18582b50322) (w 0x180c0cf842d093a 0xd7421b81d705a6 0x22dc05884688323 0x44c4308b710742)) (q (w 0xac1ae83010322 0xbc082829e8227 0xd541878181054e 0x1564216849d04de) (w 0xc040898bad1b9e 0xb644b0802b06ba 0xa9a029c053015a 0x19c23b81191c16))) (q (q (w 0x44e5bf8348815b 0x215c2e181dd11fd 0x49c15741918ba2 0xad614c8856833f) (w 0x10a030c09100c1 0x26405d828d054a 0x83e02a820e8123 0x21c2152c5f70c59)) (q (w 0x23c19842cd859a 0xf3413a85f285a7 0x1ad42298aa90d22 0x214a1a6cc7b098a) (w 0xa7400fc301003e 0x76c0ea87ae8743 0x49c1f18014878f 0x19c436844d0222))))) (q (q (q (q (w 0x22843f886f91246 0xe8440c830108e2 0x89c156886c802b 0x17ec2fc8683060e) (w 0x11341f0832b0c5a 0x96c1ae86cf0d9a 0x4cc00a88ff00a6 0x20640ed81d5078e)) (q (w 0x7c18083a108e2 0xe8460b8818802b 0x6d404a4015802a 0xa4c31285d2803f) (w 0xa045458ba5193e 0xbcc43682bd0d2a 0x5444288a10596 0x275c05383a48223))) (q (q (w 0x2f8c06d83ef01d6 0x4e413580c9043e 0x22843f885d102ca 0x29e347861b0d72) (w 0x36e2b281250129 0x4962db86391d0d 0x6d604f8bb90211 0x13e027864b0ca1)) (q (w 0x3245f184fd014d 0x1a74135824d097a 0x214c45087f10fc6 0x1a3c00a88850532) (w 0x30241758be8814f 0x23b454b81370956 0xb1c26b85eb092e 0x1aec25a80c9078a)))) (q (q (q (w 0x186c34e826b043e 0x221414c88531142 0x29c471868f002a 0x544428309014f) (w 0x1a445a586e68743 0x12d41ad86b911c6 0x22843f88071054e 0x17403680b680e3)) (q (w 0x1c47008d5301b6 0x17600a88850f5e 0x16f404c81b3007d 0x1bc05b804515ea) (w 0x86c0e98e0101b6 0x4ac0e8805d0cc2 0xabc1568117024e 0x101431888bb04ca))) (q (q (w 0x60c5f1886d07fe 0x93410f822f0926 0x186c6ce826b174a 0xc6c18e83a106a6) (w 0x214c35988a10fe2 0x17600a88850532 0xc4c18a82790959 0x62c0b8406d84ca)) (q (w 0x18c40c1806d00df 0x7c409b406d8cbe 0xc5428288ed0132 0x29c1328313077e) (w 0x18c45d2886d00ba 0x214c135861b0cbe 0x1c600a88850532 0x1b4157806f04c9)))))))) (q (q (q (q (q (q (q (w 0x2e9443680710306 0x22843f8861b04d6 0x54442829910a6 0xfac04c405d80ba) (w 0x99418982ad0662 0x1be1ed88ec80db 0xe5c05581e90049 0x32341f98b511aae)) (q (w 0x73c54482f10e36 0x22843f8868f0316 0x174165829910a6 0x1740888015110a) (w 0x24fc0d38b30804b 0x85c070825d11c6 0x1fc41678a170526 0x9414c88531142))) (q (q (w 0x299c47682f5012e 0xb2c179886d0502 0x29c00a888500ba 0xa6442985d1004a) (w 0x22140aa8015110a 0x5414b4025802a 0x23b402b82d680bb 0x22ec1ac8a7f0d9a)) (q (w 0x206401288ff148a 0x221414c88530536 0x214c1358071802a 0x12d426388e30532) (w 0x1ba053c015110a 0x8bc1cf86330a1e 0x22843f886e70c1a 0x17641ed406f8a0a)))) (q (q (q (w 0x243c1f888ed06ce 0x1c343bb806f0a02 0x235445087f10e26 0x14e428288bb1222) (w 0x39426d406f8326 0x9ac623824d00de 0x214c0c9860b0ba2 0x221414d82991032)) (q (w 0x2062037c0a7002a 0x1bc471805d0186 0x1be45087f1014e 0x5e2053c1ef0cc9) (w 0x5444282d705e6 0x9447f820b10da 0x5414c88848157 0x18ec06885908187))) (q (q (w 0x285c1678c09148a 0x3461358201049a 0x238c038c35d00e1 0x22843f8826b01a2) (w 0x214c2e8802511fe 0xa6c40c806f0186 0x21b400e8015110a 0x10243b082c881b7)) (q (w 0x9ac604824d00d6 0xa8405581650316 0x943f8801d01b6 0x1bc06188530ba2) (w 0x54442829b1032 0x23fa00ec0c303c6 0x1ae037802500e2 0x62c165864b0525))))) (q (q (q (q (w 0x34443680ab1726 0x7b41ce806b11c6 0x80440c8c090092 0x9ac14d81cd040e) (w 0x22843f8801d0386 0x54442802511fe 0x7606188530ba2 0x1ae2c8839d1421)) (q (w 0xdb2037c36d0d99 0x2ac366802d0576 0x221400e85ad04b6 0xb601288ff002a) (w 0x30745a2824d00d5 0x238c06b816517f2 0x22843f884eb06da 0x9ac02e88190ba2))) (q (q (w 0x9447f801d005a 0xfa408c82a6805b 0x1a8c105862d0576 0xb400186cd0da2) (w 0x54442801d0b5a 0x214a001c02511fe 0x375a001c0030186 0xbcc18a401584d6)) (q (w 0x17e42fb82dc803b 0xb617982ac804b 0x17612b82fb0129 0x152c03183051891) (w 0x9941ff82a70aa6 0x12d424485fd03f2 0x9ac1ca80af10f2 0xc31086b302fe)))) (q (q (q (w 0x121407a838880e3 0x172c31080710312 0x12ca038c0031082 0xb0c46e40ab84ce) (w 0x1c42e180030187 0xa341bc40718006 0x330439240d18132 0xd041a282070cce)) (q (w 0x36e13a85cb0af6 0x3d60018617074d 0x3fc07a837501b5 0x222410480030c2e) (w 0x1ba06dc00300e2 0x36c07ac25b0112 0x36c07a885681b7 0xb9c0b3407180e2))) (q (q (w 0x207206dc5cb13da 0xfd426c41118102 0x8045ee8b99042e 0x334c6b78c09049a) (w 0x3a1c31080af141e 0x59e10481558b96 0xc43a87d104d6 0x22220b8c071100e)) (q (w 0x180a07ac17101ea 0x8220b8c25b0112 0xc2258111001a 0x215a07ac0f500e2) (w 0x72c2e180c302e2 0x1c407a88411006 0x2bc00140718006 0x3d60c4807109a6)))))) (q (q (q (q (q (w 0x27320bcc0030792 0x60e084843f01c2 0x2d62a680b502a5 0x16403c80a3050d) (w 0x3aaa02cc7210f62 0x7ac38684bf01a6 0x15ec173802300b2 0x28dc5eb82071732)) (q (w 0x3fc051c6170b96 0x54e13588750fa2 0x172c30b8cd30389 0x6bc0bd80b48367) (w 0x11f419880bb08da 0x220404783bf01be 0x2f5c43c80990366 0x1f440a98081146e))) (q (q (w 0x22430b825b10ea 0x2d43018188816b 0x5e4444825b0112 0x26ba05ac00300e2) (w 0x18b20a9c2c509a6 0x96c47841798822 0x50409e831514a2 0x18fc52182390596)) (q (w 0x346c4f686310132 0xc2e582c10c2e 0x994166414184ea 0x22cc13c82cb0662) (w 0x36ec198417b811e 0x23c160817b04b6 0x3d413a814104f2 0x3d60c480b500e2)))) (q (q (q (w 0x1fe413a800d0145 0x3d404481531152 0xc0c480b500e2 0x28c1e480028147) (w 0x2d626f8b9c8147 0x1c40c484d30781 0xc31080a31082 0x1f2442181a481eb)) (q (w 0x28c42085c3086e 0x8e207ac0f50006 0x213c5288a23027a 0x18b425a85f7077e) (w 0x6243658d750d9a 0x22412d80710582 0x215c30b884104de 0x180c00180a301ea))) (q (q (w 0x3d442b825b0112 0x1c542ba40718146 0x28e2e186130296 0x1c207ac2c70b1d) (w 0x174198413d853a 0x23c13c8265077e 0x111406b806e80bb 0xcec444825b0112)) (q (w 0x260db80088283 0x2402e8ba510b5 0x1ae2004c08f08fa 0x19b40db84150606) (w 0xbe417d8a67012a 0x216c282806d0596 0x22043108ba515f2 0x21e444486210012))))) (q (q (q (q (w 0x4f440381890282 0x96c03740098006 0x1dc00340098012 0xffc20a865d0c62) (w 0x176047827904ca 0x155c48b80e90201 0x6041b88109021e 0x11f402e854b041a)) (q (w 0x170c43c81fd011e 0x7fc31b8d2680bb 0x3ac57c8b17013e 0xd1421d805d1102) (w 0x12d425e80a30666 0x170c11285fd0276 0x2404488890c42 0x6240a088750fa2))) (q (q (w 0x4f40018071100e 0x63c48b822a8013 0x60c2f180bb0cc6 0x12d40d78b431d56) (w 0x35c2e18bf90fa2 0x153202ec08f04f2 0x95c02e8bad02e6 0x23c23e83bf0662)) (q (w 0x153a02ec25b04f2 0x6042f186c902f2 0x4242828247096a 0x3ac20e8af914a2) (w 0x50443c805d1102 0xd141a08bf904b6 0x35c2e1861719aa 0x224001813d100e)))) (q (q (q (w 0xc00480f51112 0x67c72d40098312 0x99444083190596 0x201c03885fd0bd6) (w 0x22240048067027a 0x19c4a7805d8006 0x22402e40778012 0x3d4444405d80ee)) (q (w 0x25602e800300ef 0x25412d86030011 0x2404480768013 0x1282004c00300ba) (w 0xadc5118b0f05aa 0x188400685c31212 0x4443e088090586 0x624001813d001a))) (q (q (w 0x170c0d2400d8012 0xc00684370012 0x4f43e08809103a 0x185c2e183b080bb) (w 0x34038800300ce 0x5c4004805d182e 0x1a041c84009801a 0x17841b7802f089a)) (q (w 0x10440188072801b 0x120c2a9844f082a 0xc613282ac805f 0xc34045842d0261) (w 0x9941988683055e 0x2ec18a405d8612 0x22038c099051a 0x2e9440240738536))))))) (q (q (q (q (q (q (w 0xc31082f300e6 0x365c02c40778012 0x12f40f582071732 0x28042e58621015e) (w 0x204c51b831f04b2 0x202408c86210612 0x280404c800c80b3 0x17ac1538259005e)) (q (w 0x1cc02c8067063e 0x24184811900ee 0x77c002400d8006 0xc00483c90612) (w 0xa6c401400d801a 0x442006c009001a 0x59a006c00d00e6 0xc04179885d0f9a))) (q (q (w 0xbe3108ba504d6 0x21743e681550375 0x18c4017831504ca 0x27b404c8ba5028a) (w 0x1884184830104d6 0xbe001800d0012 0x18842e1841708b5 0x1414047884f01d6)) (q (w 0x20fc179806c80b3 0xc2402c8621174a 0x3401780030012 0x38412e88e6805f) (w 0x23c410b82931ade 0x21c404b828114ce 0x22a416582f305ea 0x19bc06d40598b96)))) (q (q (q (w 0x185c5a28a4510fa 0x23c47885cb04d6 0x215c00188a90a0a 0x239a03bc00d005e) (w 0x11f425a80fb0766 0x1044168854f0906 0x291415c88bf05ca 0x30413583310196)) (q (w 0xc4c1d1809900e2 0xc42b830900b2 0x24006802f00ee 0xb4a006c0090532) (w 0x170c001402f84f2 0xdb406b841e80b3 0x1b340028617096a 0x180c02c80730102))) (q (q (w 0x96c00483090006 0x16644e24009801a 0x1b2c6ba82a4801b 0x1ce06083ac80e3) (w 0x1a0a03bc6310289 0x2562aa85570132 0x2541da8c930af1 0x99404c843707a2)) (q (w 0xfec2338042813f 0x7940f6840d0c62 0x1f441be81f9028a 0x21e42e58b9910ea) (w 0x31c04c85550cde 0x7e45158a410aee 0x32e10a86170b96 0x10a04ac0950aed))))) (q (q (q (q (w 0x26416f82f916ce 0x16ac5cc834e81b7 0x99c6698a050b3e 0x185c4f589ed1a36) (w 0x1f4406540e98b96 0x32e004800301d2 0x334c074c5ab069d 0x346c2cf8b9913da)) (q (w 0x185c1378b0f081a 0xc42087c90b86 0x32ea065c0cb0012 0xd0461840f581d6) (w 0x30bc28789d681f7 0x43e14e80ca8203 0x170c0c484c50275 0x4cc04a41318006))) (q (q (w 0x17f413281d503b6 0x185c06588890262 0x25600185c30012 0x27a061c5c30185) (w 0x7540ed813313da 0x2074254822710e2 0x170c08780950186 0xc06580090c2e)) (q (w 0x2e6450280e8812b 0x27844f589ed19a6 0x16413786170b3e 0xe7204fc0030012) (w 0x79431882951a4e 0x2141b8803d0066 0x35bc43c85550ab6 0x21d46698a410aee)))) (q (q (q (w 0x185c33985c30c2e 0xc51580990b86 0x43c40380cb0012 0xd741d8409f813e) (w 0x185c2e1809f0312 0x2560658003012a 0x27e04a8a610011 0x141407081470421)) (q (w 0x2dfc6be81091102 0x28ac06b84c70326 0xd92061c29d100e 0x3a6214847906a2) (w 0x269c2bb80d50cc5 0x2204488890f01ce 0x64c061818901d2 0x1f4412d829d100e))) (q (q (w 0x28ac04c85c30c2e 0x3566ce88888187 0x32c00480030186 0xa061c09f012a) (w 0xccc2cb40e79456 0x18c400382cb037a 0x14ec32e823f0a0a 0x182c25a84bb0996)) (q (w 0x101c30b85c903fa 0x28b40c481930132 0x35412d829d100e 0x27c061887901ce) (w 0x2400180cb012a 0x102204fc29b012b 0x72061c5a70482 0x6ac00f40cb84ca)))))) (q (q (q (q (q (w 0x18c47438259063e 0x99404c801d00e6 0x13140dd401d85e6 0xa04529401f815e) (w 0x52414c883f0462 0x32c19c82cb05ee 0xf94038862d062a 0xb5c12d86cb0d9a)) (q (w 0x39c04c80950012 0x32e14c809480e7 0x384075813f11e1 0x254180896c81ab) (w 0x2403980cb017e 0x149c519823080e7 0x18b418a833905ee 0x1b2c6ba807115a6))) (q (q (w 0x39c04c800904b6 0x9ac00185c703fa 0x21f2065c09500e6 0x79403b88f1013a) (w 0x207466982011952 0x2643fc88a911ce 0xdd413585c70c2e 0x25416b80ca80ef)) (q (w 0x1cc073809f00ee 0x358c45f40778006 0x96c038823a813b 0x39c04c809505ae) (w 0xc13585c70c2e 0x1c603981fd0bc2 0x1dc038809d11cd 0x6ea038c0730006)))) (q (q (q (w 0x1cc0018071086e 0x240018073003e 0x4c05d803e8013 0x281433140138132) (w 0x2fa00fccd30aee 0x15242c540718532 0xe1c09780f880e7 0x10a404680df08f2)) (q (w 0x130c31180fa80ef 0x2762f8811a812b 0x7244e782770719 0x274121409f85c6) (w 0x27614082e30e32 0x27205fc69b0259 0x33ec001409d8576 0x9541a340cb8012))) (q (q (w 0x9616e80250b46 0x3a6268840307a9 0x7ac5fe807d0c89 0x19cc04a8a0f1732) (w 0x1640048d61017a 0x85403ec0030c2e 0x8c39240958006 0x17c19740239982)) (q (w 0x28417083990862 0x17e042847d01be 0x81c2bd80c70045 0x185c10a80e303f2) (w 0x9ac001800900b2 0x16451e80028047 0x5f403e81888143 0x1f4443c88810152))))) (q (q (q (q (w 0x164001888910ea 0x31e004805700a6 0xa6c06340f98532 0x1dc03e884c818f) (w 0x2a406f809f107e 0x211c42187c9109e 0x16400180c701f2 0x247203bc00900ae)) (q (w 0x9ac04a80350072 0x25aa03bc077006b 0x17a03ec00900a6 0x15dc50783330aaa) (w 0x16400186170af6 0x9c45ac40958012 0x1b6c55282e90cbe 0x2be407583930a2e))) (q (q (w 0x2141b880951102 0x210443c861701ce 0x1f403b811100a6 0x1f6001800900b2) (w 0x1dc03e82ed0311 0x14c444884110f2 0x21614c807d8012 0x38d456e817706d9)) (q (w 0x345d689c509d2 0x37c04f883f0d4e 0x18ac0048083011a 0x79c1b6400d8b5a) (w 0x14fc41f8bad096a 0x444073800d109e 0x2404288470536 0x3603e80770b5a)))) (q (q (q (w 0x142f68299108d 0x1f403b85ad001a 0x340428856801b 0x1f4443a8022801b) (w 0x24006805300ee 0xe4071407d8536 0x8241008d61010b 0x34135807d0222)) (q (w 0x164001861700ee 0x2d4c0e4400d8012 0xe044aa833710b6 0x33e45888429011a) (w 0x2840c480570316 0x199c33987d110ea 0x101c32e8635047e 0x34645862b00b2))) (q (q (w 0x22241aa80030c2e 0xa74004846900a6 0x16451e800c80ef 0x185c211407d8006) (w 0x25600480590006 0x27e29f816f1101 0x373c195842d1cb5 0x368a050c4eb10b6)) (q (w 0xfc4386875503ee 0x2c4c00140a98812 0x282063c00900b2 0x1f40c48375013e) (w 0x1dc444829d0222 0x2400680531082 0x144203bc29b00a7 0xe1203ec6170ab6))))))))) (q (q (q (q (q (q (q (q (w 0x62c58880a90096 0x1f4401803b00ae 0x358433980c70532 0xc30b8407012a) (w 0x341ba800900b2 0x2e72025c07700a6 0x1804275860304da 0x16b414c8dab109a)) (q (w 0xc30b804b0106 0xad4029800d00b2 0x101c0fc404b80a6 0x340258a410412) (w 0x15c440400d8006 0x21e456f84b514fe 0x62414e84690bb6 0x185c004868f15ce))) (q (q (w 0x2102025c00d0006 0x165a029c00d0196 0x2b7c4ca84b507a6 0x2b9c0c4804b0e46) (w 0x1a3c02c80030c2e 0x14a025c009001a 0x1a040d64077853a 0x3ac440847d00be)) (q (w 0x39c23481b501c2 0x31c05183330876 0x21e456f8225097a 0x62401583f90fa2) (w 0x3434780030c2e 0x17e00484690096 0x120c25a81d50149 0x17c253887915be)))) (q (q (q (w 0x34001861700ee 0x12e029804b0012 0x240c4802b0729 0xccc6bc402b801a) (w 0xac56f84b50b2e 0xc30b80530096 0xae004800d00b2 0x2b9c025c3530009)) (q (w 0xaa029c68f0d66 0x39400f405f8536 0xfe40158301036a 0x10ec1a280c70d1e) (w 0x1f2426784bd0146 0x24006805915be 0x213440180030c2e 0xc30b80530532))) (q (q (w 0x17c0158009001a 0x1de14c802a803f 0x120c18c82cb0795 0x20fc53f8071109e) (w 0x2b7c4ca84b5057a 0x7c03b88471006 0x1acc001861700be 0xac004800d0d1e)) (q (w 0xa0c142833e803f 0x1b8453384970ce2 0x34347800305e2 0xddc116405f8012) (w 0x116c36d865f0cba 0x1a3c4ca861708ba 0x240018059001a 0x2b7c075805f082e))))) (q (q (q (q (w 0x185c02c800d003e 0x2b442780090006 0x213414d83cf00e2 0x1f244ca82c71b56) (w 0xc0400f837500ee 0x16400186170056 0x24006868f0d66 0xeac25e8036803f)) (q (w 0x18c11982190ebe 0x12d4135817f054e 0x358449d82bd058e 0x2bc52e8b9905ce) (w 0x34029801f018e 0x24001861700b2 0x35843e080228057 0x1640068053003e))) (q (q (w 0xac00480030c2e 0x82404282008047 0x2400f8d6104d6 0x17e001861700b2) (w 0x17c4098dab0045 0x16430b80530056 0x26001800d0012 0x10dc1048035003d)) (q (w 0xe001801f0012 0x33f2004c6890369 0x5c190400d824e 0x8e2b88002803f) (w 0x1c2015c1dd0005 0x141c001403581fe 0x5440938c5880a7 0x186c5d2802b107e)))) (q (q (q (w 0xc01a80670232 0x166179805c806b 0x16435d8695107d 0x367430d82c70056) (w 0x4401a82290132 0x98c48e40358006 0x1e84159405d83da 0xdac5888779033a)) (q (w 0x4413283dc80bf 0x14d45d140638006 0x9ac10f869d0b36 0x12e40b2818b0c36) (w 0x28cc01f40778ba2 0xfe001801100b6 0x1f600182650489 0x18c403e803f10c1))) (q (q (w 0x9ac50e8493045e 0x174403b80990c36 0x69a01fc0030022 0x81460680390e7a) (w 0x1b8401cc2eb14ae 0x18f41e284d7092e 0x186c347869d0192 0x17441358e87043e)) (q (w 0x794282813680ef 0x1f40a6854f10d2 0x18c403b80990612 0x2cc1358a1d1d0e) (w 0x141c2f582a70ba2 0x10dc01f80670232 0xfe00183010022 0x124027842508b9)))))) (q (q (q (q (q (w 0x3ac508810b06d2 0x1b9c06784188093 0x135426087cd10c2 0x28745a28c8f049a) (w 0x141c2e8826b058e 0xc008809900b2 0xd401f8d9d0452 0x3fc015829e806b)) (q (w 0x12ac45f4035806a 0x944102403f8a0e 0x36402a8b250c62 0xc1358011117e) (w 0x355c05c86fc809f 0x13c0f080d50fb2 0x1de00185d1168a 0x13a042c1c70005))) (q (q (w 0x23404288bf0baa 0xfc42b805711e2 0xfe001802b10ae 0x1dc341826510e1) (w 0x440ec81e10266 0x22fa03bc0030132 0x9ac03b8507148a 0xc0158857007e)) (q (w 0x124c4064035806a 0x20540158803010a 0x49c0b0403f80ae 0x4a440240778006) (w 0x7640a8811700ee 0xc34780670232 0xd414d803f0452 0x1de25a8c76807f)))) (q (q (q (w 0x186c5d2807d1009 0xa6c00180990022 0x200a01fc035007e 0x201c3e0802b02d2) (w 0x8a40664095886e 0xd0a04fc29d1a16 0x154c2a683d7010e 0x19c0bf83890162)) (q (w 0x8a4043c2fd090a 0x25404f85070c86 0x27e0018035007e 0xa050c16d1081) (w 0x1f405040a3846a 0x2e9403e885a8143 0xc04c80110c36 0x2944a98168814b))) (q (q (w 0x26400884370142 0xca050c29d0006 0x29605d80910afa 0xe240588de106de) (w 0x26414e801100ce 0xc17e84850146 0x4140528de08153 0x44031836f02ea)) (q (w 0x186c0518099053a 0x282052c00305fa 0xd401f8095013e 0x684544872a807f) (w 0x18d40cc818d0206 0x1fe46fe8bf30c7a 0x21a04ac2750baa 0x190c16c80950c7e))))) (q (q (q (q (w 0xa7442b80a3117e 0x21c2043c889103a 0x222413a8a4700fa 0x215c14d80870132) (w 0xd401f881d053a 0xa01ac0030022 0x18a4001403f8b06 0x21e011834a80fb)) (q (w 0xa04ac1d90005 0x15fc001409f83c2 0x2b631380028143 0xa057c0230e65) (w 0x87400140b1970e 0x31e0d880028167 0xa065cde10005 0x316400140cf9c6e))) (q (q (w 0x37e6fa800281ab 0xa070c89f0005 0x6e400140e399d2 0x39e297800281cb) (w 0xa07cc1bf0005 0x9cc00140fb9022 0x16e02d80028207 0xa082c0230691)) (q (w 0x4400141098556 0x42e2d480028023 0xa087c2ff0005 0x3f400141178b82) (w 0x46e0a7800281fb 0xa094c48d0005 0x117c001412d88ca 0x4de1d780028263)))) (q (q (q (w 0xa09dc2690005 0x80c001413d85de 0x5060118236827f 0xa086c10d0005) (w 0x8c035411d823a 0x8e011811280d7 0x6a001c0610005 0x1acc01a401b8ba2)) (q (w 0xd6c04f801e80c3 0x38c6e3844d012a 0x4407086830d62 0x234194847310ba) (w 0xc9448c88990852 0x217444c8063064e 0xc9c19284731232 0x7e03088090652))) (q (q (w 0x223442185d51441 0x202400f80530056 0x7e03083250646 0x15c40a808d0135) (w 0x15c063405388d2 0x441ee88b680c3 0x31e25580d480c7 0x3f4008808d09d2)) (q (w 0x384255884e81c3 0x18407e805700c6 0x14e01a802b00a6 0x120c08580ad088d) (w 0x186275812d022e 0x2ca031c0fd08b1 0x13ac04a809f0266 0x4c2029c03500a6))))))) (q (q (q (q (q (q (w 0x26404f80950266 0x14e02980350167 0x22640be81c11119 0x22a4191832500ae) (w 0xe4a070c053003e 0x305c16c81d70142 0x18c44c836f10ea 0x384275806106f6)) (q (w 0x202400f88a901fa 0x14c45480b300a6 0x2b4753401f803e 0xa6c00f405380fa) (w 0x18e14e801e80c3 0x21d40318e651085 0x18e01a88a900c2 0x4401e8c330065))) (q (q (w 0x223430d87228067 0x22a443a80a304de 0xf6030801f006a 0x217402c80a510e9) (w 0x22a4054861b174a 0x26400f8011006a 0x4a01ac03d00c6 0x98201ec0d100b6)) (q (w 0x1b2c02cc07d015a 0xd407e835518d2 0x254091406380c2 0x18c275848501be) (w 0x482031c035003e 0x10a473d84e916aa 0x3f400f801108f6 0x2960318099006a)))) (q (q (q (w 0x1b3c058807d1d4d 0x2b404840a981fa 0x10ac09840b38022 0x32c08d844c81a3) (w 0xa74059809901a2 0x29846cd40cb803e 0xdbc05980cb06ba 0x7c05280a3053a)) (q (w 0x1860318061006a 0x1214044838b0239 0xd400f806300c2 0xd607e8052803f) (w 0x96008805b0049 0x1a3c50f801f0095 0x14e01580848097 0x13c030c02b10ad))) (q (q (w 0x14e04680530322 0x3212001c0030109 0x29f439884090bce 0x13d42a4877906d6) (w 0x199c31a861d07e6 0x9ac0b280bd0cca 0xac42b85d5080e 0x14c40e8003117e)) (q (w 0x12c47387f91152 0x1a72001c451003e 0x7c12782a3098a 0x6a444440038006) (w 0x182c0ce824a8097 0x21425a88b5147e 0x21343f280fd0d9e 0x12542cd4053803e))))) (q (q (q (q (w 0x1f4056880b04d6 0x5940c580530c0e 0x93c409884d0ba2 0x15c00f88950fca) (w 0x1b9c30e859a80a7 0x2d1405e85e3049a 0x1f6c6d2816504d6 0x9fc1ab818b108e)) (q (w 0x2d0c06387db0046 0x21425a801b0ac2 0x234274802b0d9e 0xe3a031c0fd0022) (w 0x1f6c446816504d6 0x41c22140a3908e 0x210c3248385147e 0x9ac31a84991622))) (q (q (w 0xec333865d047e 0x6c33980a3080e 0x62c0318607004a 0x14c02b808d0136) (w 0x1ea012c3010056 0x6741358b450c76 0x379c2f18b370a7a 0x12d413f83571686)) (q (w 0xee2e88e21020a 0xec542826b0b35 0x62c2e88165017a 0x118c7108e45032a) (w 0x3f402b8053004a 0xa6c001802b0602 0x125439d859a804b 0x12d413585d102ca)))) (q (q (q (w 0x1f44420860700b2 0x183c36586cd10ea 0xac0c480fd06aa 0xe00f80250006) (w 0x31ac61f82490521 0x68c0f682630e9a 0x282c53e804d0496 0x3cc03c81a2804b)) (q (w 0xdac3bf87790ea2 0xa0c654403b804a 0x17402f404d8e5e 0x101c02a8b2515ea) (w 0xdac385851c80a7 0x14c01d80250752 0x18c407840258baa 0x1c1c00c80328077))) (q (q (w 0x3f409486cd04fe 0xe0a02bc10b00b6 0x18c413282f305ba 0x186c5d2822f10ce) (w 0x26400888e7109a 0x2b9a02fc01f00b6 0x142a031c4c5154e 0x87c00a8289080a)) (q (w 0x1c405c85d104d6 0x281434180e70536 0x18c336868d004e 0x186c35c8cd70ac2) (w 0x3ac40e4015898a 0xd8c4788aa50536 0x5404a83910206 0x264008805b00be)))))) (q (q (q (q (q (w 0x1dcc38d8086804f 0x8406183f10d2a 0x186c54a80eb06c2 0x83c57a805d00a6) (w 0xdc2e8881300aa 0x1f94473884d116a 0x86180801f112a 0x5442b804f0679)) (q (w 0x4401380210036 0x5601580030132 0x3692010c2c70b25 0x9fc00d8b9d0736) (w 0x27c1dc402780ae 0x4d421984a516aa 0x4a46ba8607004e 0xb5c01586cb0d9a))) (q (q (w 0x7c008801501fa 0x42200ac0030132 0x3b401240278286 0x21c442e834c804b) (w 0x88a027c82d107e 0xac417c81fb0026 0x39c21881270706 0x9943418053812a)) (q (w 0x16c5268953009e 0x7c0c480990022 0x13e3e6804e80af 0x13c018809503f5) (w 0xc60f281d114aa 0x10c19c81f30d05 0x364027863104ca 0x1544137801b149a)))) (q (q (q (w 0x26400880570062 0x33400f81890006 0x2222018c02b002a 0x624010885714b2) (w 0xc4015801f002a 0x2d0451980128043 0x254019832d0866 0x4402d810b013e)) (q (w 0x21042e880fd0132 0x2440af80248063 0x12d41b98a3f0a6e 0x101c3338607150a) (w 0x1744135803110f2 0x4443a87d11082 0x54010802b01fa 0x1d1408440258006))) (q (q (w 0x39c219813b0152 0x4402d81310836 0x2cc753403181fa 0x13a4219835706de) (w 0x2a8404f8491150a 0x3f404c8011108e 0x1b2a019c09504de 0xdbc1c1813b01b6)) (q (w 0x27c24884e90866 0x3f404c801f0022 0x884003404f812a 0x14dc5948505021a) (w 0x2a1425a835704fe 0x37f42038aa10c62 0x6c019804f10c2 0x9bc52680950062))))) (q (q (q (q (w 0xac07e8189004a 0x5400180210132 0x2640184007803e 0x216a012c01f0312) (w 0x1c4c1f88a17009e 0x65c014824d0842 0x21e41358a3f030e 0x1f4442080250036)) (q (w 0x7c0c484c710ea 0xc0038a610056 0x3e2001c021002a 0xbcc016838303a2) (w 0x26400f801104ca 0x1a0c00f8052800f 0x5604c801104ca 0x7a41268ab50521))) (q (q (w 0xe454b40218506 0x3241e284d7092e 0x9ac30d869d043e 0xdc409800b112a) (w 0x213400f81650ba2 0x12d41e1400b803e 0x35415f8adf107e 0x9630d81191086)) (q (w 0xcb414d83c3093d 0x27c10081e50082 0x12d47438631012a 0x942e8826b15be) (w 0x464005801f0c36 0x20fc1e180d4804b 0x46434e8a1d096a 0x1e9425587d4805b)))) (q (q (q (w 0x127a018c3c30536 0x25404f80310536 0x16c016869d096a 0x9608c801f004a) (w 0x6a43df87df0785 0x21d415f885b003e 0x27c14f817f0352 0x7c0058025012a)) (q (w 0x2e114802b0006 0x214004804d11e1 0x291460488bf073a 0x9ac0b28b45049a) (w 0x215c45487f90322 0x7c47381110602 0x81c32c823c8013 0x22fc02a85810806))) (q (q (w 0x23c41b58bcb010a 0x12643bf87a70092 0x6440b28c1d17f2 0x1fe4088800901ae) (w 0x215c00f88e71152 0xcd430e80e88013 0x96171809d00ca 0x2c025829b0011)) (q (w 0x26001801f0056 0x201424f804d1bdd 0x388441f886910ba 0x186c0428ba5000e) (w 0x7c184800506ea 0x142c35c40078232 0x12d420183b70e26 0x87c0108055168a)))))))) (q (q (q (q (q (w 0x21743e68805093e 0x287400e8861107e 0x464003801b0c36 0x2c7c00f8309000a) (w 0xa7c00f8309000a 0x1e00180090056 0x216a005c159079d 0x2c2e88ba50156)) (q (w 0x3fc00a882d0c36 0x24a005c29b00b6 0x1a00dc85b10ba 0xc004802b0016) (w 0xd7c04880168017 0x13a421983c306de 0x27c00a84910142 0x5fc04c801104ca))) (q (q (w 0x2e9400d401d812a 0xa6c30d818901fe 0x7400f8009000e 0x2401580070016) (w 0xa6c0c48b1f0006 0x363a003c01f000e 0x2141c888f106c6 0x239c04c801100b6)) (q (w 0xbc1c1400b803e 0x7c008826505e6 0x10a00dc3090132 0xc7c1b1827d0182) (w 0x25c20582f50b02 0x6c43882cf0c76 0x1541db891d03ca 0x4408c800b117e)))) (q (q (q (w 0xc2413588a90132 0xac42b88e7168a 0x22fa00dc01f0322 0x6c06b84190016) (w 0x239c0c888a9168a 0xcf40158857003e 0x5402d801c8017 0xa2c2d78646802b)) (q (w 0x2c3a00dcc750ea6 0x13d4102860d06fe 0x31425f8441051e 0x1c4c61f842101a6) (w 0x1a400d80291cc6 0x12643ad87930f72 0x38140c286530812 0xb04733863f05b6))) (q (q (w 0x994341841b002a 0x94c526824d10e2 0x215c135800b1112 0x1fe445481910056) (w 0x2404c800711ce 0x1e001801f0022 0x262d680fd00dd 0xaa2005c0290049)) (q (w 0x1aa008c0fd00fa 0x2fe460e824d168a 0xa6c04080d702ca 0x64190876d0012) (w 0x9ac2e8800f002e 0x16b40088129173a 0x35c20c40098106 0x2404c8034801f))))) (q (q (q (q (w 0xac04180050d96 0x2600f80fd0b5a 0x565d684df0069 0x2c200bc12f019d) (w 0x5c1308059004e 0x102200cc01f0312 0x2e3c0a080af008e 0x273c05f82f101de)) (q (w 0x107400c885b05c6 0x214135824d1102 0x17443e8805b0216 0x624307884102ca) (w 0x183c00b4019803e 0x56a00bc01f0312 0x2dc0ab80f707fa 0xeec02286c3022a))) (q (q (w 0x1d404a8201040e 0xa40078111013e 0x15142a085430842 0x12d439384ef06da) (w 0x9ac00b80591b9e 0x1acc150813d04f6 0x21042e8887501fa 0x624307801910f2)) (q (w 0x199a007c01f0012 0x125426f819b150a 0x5e13582e301fa 0x164005836d0d9d) (w 0x216c4e78b8f002e 0x59400c8879001e 0x21d43e888410ba2 0x7c0c480fd0c1e)))) (q (q (q (w 0xc00380090056 0x3e00a810e8017 0x22c364803b0671 0x174404480fd09be) (w 0x4c0e8810c802b 0x545a040138176 0x5604480111082 0x2cc01e81630025)) (q (w 0x3f421340138112 0x292459440178112 0x4c00a8017173a 0x2640448011001e) (w 0x1c004802b0016 0x1e09c80038006 0x4ac56c400980e2 0x352005c3bd0d62))) (q (q (w 0x22007c0030272 0x9c408f40098536 0x1f8c32e82e905d6 0x1a3c3968639024a) (w 0x5667980028027 0x5e241806701f5 0xc30d85b70025 0x23c57c884e8027)) (q (w 0xc24179806d0a0a 0x21345d2883f0026 0x186c01588030f92 0xac42b801706ea) (w 0x2614d8009000e 0x139b3a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,9298023757608678400028),(1,102),(2,17181605972),(3,41),(4,138551955562524),(5,120409476784156),(6,1139515171879936028),(7,146),(8,140754468577376),(9,1135017619968991329),(10,1040443),(17,3579051192553809584134),(21,169),(23,9445858983856384753760),(31,1941701),(40,77380476935387288049795175),(48,16912449576),(54,1153043563149746302),(56,1135013219170787368),(57,314468809833462620625018421254),(59,14832082973),(62,16980484301),(63,57181517512751),(65,139102919336032),(68,141304223744096),(74,163),(79,133),(83,2576138397908276703646772390862854),(88,16980467932),(90,76473192162259470480310312),(110,83419276146178874316881938),(114,15235113114),(120,130299510718505),(122,463922444504735769),(125,120960776315081),(126,2072827),(128,436899747228983327),(130,29319624348477689686073350),(141,1745107),(146,69827377815600),(147,102814740275228),(148,17181941995),(151,14698373267),(154,8154442781860312129565),(155,17181941980),(156,843817),(157,139104127500435),(159,14430150857),(202,963862687757639720),(208,14462684238689358585862),(210,4612154438972552519686),(250,57181517389871),(265,69826371133531),(276,8523849757),(306,16845856894),(316,16577650814),(319,139103053766684),(363,141304224292990),(377,106115691405438),(387,141303821623422),(388,141300197212256),(427,139103053651996),(430,139103053717532),(438,139103052759068),(465,138549740404839),(487,4295295000),(561,963853891664617496),(577,119311307448416),(578,119311307055200),(585,68725986893865),(588,1841997538375368710),(628,1126035161941205139),(629,139103053717600),(688,6174711875),(713,68725986992188),(726,141304224292960),(732,109962437927015),(734,267426181904570926632681062406),(773,436899746289000473),(775,8523522113),(800,2576121064631110260203554825437190),(923,3219733),(980,756693807639068712),(1193,11274821639),(1230,53330676416541),(1241,842257801035653183),(1271,6912745513),(1294,1024059),(1317,436884902009765917),(1318,532539),(1391,69827377856604),(1415,59380607877185),(1423,8389304349),(1453,69827176489022),(1471,436896998315237401),(1485,69827176489054),(1486,1053962173263708200),(1489,2147688455),(1495,17946687568739808141420639915704778758),(1588,140754468692181),(1595,8389361693),(1605,572016533216960585),(1616,60480119693379),(1662,139100973129882),(1685,495452589698654230),(1691,15052975561944064507934),(1722,140754468946125),(1742,8389402653),(1808,14361993223),(1844,1134991223099465768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2482532 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x5e01583a30005 0x8a400440138026 0x1dc24180fa8033 0x213200dc0130012) (w 0x7600181390056 0xc240028b1f0011 0x5c00d80190026 0x54005883e8013)) (q (w 0x2c403e80f1173a 0xc31c80fd0d9e 0xc5c006800e8017 0xc09c8015107e) (w 0xd5c09c8b9d0252 0x16dc015800b04fe 0x29a005c0030012 0x18e40c98ca11746))) (q (q (w 0x9ac23180030b6e 0x2c14c813f032a 0x2dfc5d18104801b 0x18e42db8ca10326) (w 0x2e005801d0006 0x4e4007c02b1005 0x2e00680030016 0x31a4006c1391739)) (q (w 0x4a407e8d750532 0x4e001800905ae 0x1b3414c827f0019 0xb5c09480fd1aea) (w 0x4042de40158006 0x8c401881504d6 0x14413c802b1c42 0x5409a84950946)))) (q (q (q (w 0x12d400980050ac2 0x1b346ba81290c0e 0x3f400582d70d96 0x32002c0030012) (w 0x4404181290532 0xc00480050b5a 0x1cc32040058536 0x1fc30e860d04e2)) (q (w 0x84c2038c8b0cca 0x4e442380030c72 0x34da004c0030b72 0x9c40b584970932) (w 0x2d6c5cd8adf04be 0xc30d868f024a 0x3609480b48017 0x4e002802b108d))) (q (q (w 0x1c200cc0030272 0x124c14d801b8d66 0x3ac69540198032 0x18e43e488030016) (w 0x64009802b0006 0x2e00181390536 0xac3e488430011 0x160018139000a)) (q (w 0x20c094802b1739 0x5c2d680098022 0xc0058139000a 0x141407a884e800b) (w 0xbcc132806d005e 0x2e00183090056 0x4c005802b107d 0x287400d8301079e))))) (q (q (q (q (w 0x18400280030272 0x12d430580148017 0x2c07e82d70d9a 0x4e40078013000a) (w 0x24005400f8006 0x4e4002800f0612 0x1132002c29b0006 0xd74367811b007e)) (q (w 0x4e4420400981fa 0x2e00280030056 0x3e0158005053d 0x561e7801381fe) (w 0x1b041888535161d 0xc137861b0b6e 0x1acc00a8e69002f 0xb0c00b4019801e))) (q (q (w 0x367400286b30002 0x27bc00140018032 0x244448061002f 0x9bc4ce80050002) (w 0x69442b40018016 0x210c08d844909d6 0x121421b80150f92 0x3c01585b70002)) (q (w 0x7400181390006 0x2102004c5930003 0x134c0004005800a 0x6e2db80028033) (w 0x200ec1f10005 0x39a4007401f8c1e 0x4c5d78002801f 0xe0fa80028043)))) (q (q (q (w 0x600980dd0001 0xac002801d0401 0x4e00c8c76800b 0x82004c00900c1) (w 0xac4a988570c36 0xc44185815d0012 0x2c137801b001e 0x2400980608013)) (q (w 0x44274009800e 0xdb40d084e90e6e 0xc1c18780e5096a 0x26cc15886cf0d96) (w 0x4bc093813b19fa 0x20fc04f87a90172 0xc526802b12a6 0x6c00a801f04de))) (q (q (w 0x2404a80fd0d66 0x9ac00d80048003 0x600080170002 0xac008800d026d) (w 0x9bc525801f0112 0x2400580010582 0xe 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  intro h22 h27 h28 h44 h56 h58 h60 h64 h74 h89 h90 h94 h122 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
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
  have u18 := (R u82 Z864 82)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482532 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3939,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z992 u18 18) u28 28) u148 148),Z2022,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z316 7),Z4071,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 (R u27 Z1248 27) 57),Z2258,(R u121 Z2942 121)⟩,⟨⟨Z547,Z4157,Z547,Z547⟩,Z1606,Z2379,(R (R Z3311 u120 120) u124 124)⟩,⟨Z758,(R (R Z1839 u44 44) u164 164),(R u82 Z2583 82),Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3960,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1070 u69 69) u86 86),(R u57 Z2074 57),(R u22 Z2771 22)⟩,⟨⟨(R u7 Z340 7),Z4091,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1447,(R Z2299 u173 173),(R u121 Z3132 121)⟩,⟨(R Z620 u5 5),Z1659,Z2414,Z3352⟩,⟨Z778,(R u37 Z1875 37),Z2632,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3984,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1141 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2819⟩,⟨⟨(R u1 Z396 1),Z4113,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u22 Z1514 22),Z2339,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z667,Z1729,Z2473,Z3427⟩,⟨Z809,Z1905,Z2657,Z3895⟩⟩,⟨⟨⟨Z187,Z4053,Z187,Z187⟩,Z1187,Z2197,(R (R u56 Z2882 56) u184 184)⟩,⟨⟨Z493,Z4133,Z493,Z493⟩,(R u27 Z1565 27),Z2359,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z716 7),Z1763,(R u57 Z2506 57),Z3599⟩,⟨(R u90 (R u82 Z910 82) 90),(R u101 Z1937 101),(R (R Z2699 u120 120) u124 124),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3946,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 (R u82 Z998 82) 92),Z2029,(R u56 Z2754 56)⟩,⟨⟨(R u71 Z321 71),Z4077,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1254 57),Z2267,(R u121 Z3039 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1620,Z2385,Z3317⟩,⟨Z764,Z1847,Z2600,Z3668⟩⟩,⟨⟨⟨(R (R Z61 u18 18) u130 130),Z3967,(R (R Z61 u18 18) u130 130),(R (R Z61 u18 18) u130 130)⟩,(R u22 Z1080 22),(R u121 Z2093 121),Z2796⟩,⟨⟨(R u7 Z344 7),Z4099,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1487,(R u101 Z2311 101),(R u121 Z3142 121)⟩,⟨Z632,(R u37 (R u1 Z1678 1) 37),Z2432,Z3375⟩,⟨Z785,(R u37 Z1885 37),Z2644,Z3767⟩⟩,⟨⟨⟨Z155,Z3988,Z155,Z155⟩,(R u7 Z1149 7),(R (R Z2166 u74 74) u122 122),Z2843⟩,⟨⟨(R u65 Z428 65),Z4117,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1523 u26 26),Z2343,(R Z3205 u122 122)⟩,⟨(R Z675 u142 142),Z1735,Z2482,Z3449⟩,⟨(R (R Z833 u18 18) u145 145),(R u37 Z1909 37),(R u60 Z2661 60),Z3899⟩⟩,⟨⟨⟨(R u22 Z267 22),Z4057,(R u22 Z267 22),(R u22 Z267 22)⟩,(R u22 Z1194 22),Z2211,(R u57 Z2923 57)⟩,⟨⟨(R u27 Z499 27),Z4139,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u27 Z1571 27),Z2366,Z3246⟩,⟨(R u7 Z723 7),Z1788,(R u121 Z2523 121),Z3610⟩,⟨(R u27 Z919 27),(R u101 Z1941 101),(R u37 Z2708 37),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u22 Z1025 22),Z2048,(R u22 Z2762 22)⟩,⟨⟨(R u71 Z331 71),Z4082,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2274 u124 124),(R u57 Z3110 57)⟩,⟨(R u92 Z582 92),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2392,Z3321⟩,⟨Z770,Z1861,Z2610,Z3691⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3971,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R (R u22 (R Z1098 u18 18) 22) u150 150),(R u121 Z2106 121),Z2806⟩,⟨⟨(R u71 Z363 71),Z4103,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1498 u89 89) u94 94),(R u101 Z2322 101),(R u121 Z3150 121)⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1704 65) 101),Z2439,Z3386⟩,⟨Z795,(R u101 Z1891 101),(R u56 Z2648 56),Z3820⟩⟩,⟨⟨⟨Z159,Z3992,Z159,Z159⟩,(R u71 Z1169 71),Z2170,(R u56 Z2860 56)⟩,⟨⟨Z444,Z4121,Z444,Z444⟩,Z1556,Z2347,(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R Z701 u74 74) u94 94),Z1752,Z2486,Z3475⟩,⟨(R u65 Z849 65),(R u37 Z1914 37),(R u60 (R u56 Z2665 56) 60),Z3909⟩⟩,⟨⟨⟨Z291,Z4063,Z291,Z291⟩,(R u56 (R u22 Z1198 22) 56),Z2220,(R u57 Z2927 57)⟩,⟨⟨(R u27 Z512 27),Z4145,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1582,Z2370,Z3260⟩,⟨(R u71 Z736 71),Z1814,Z2541,Z3633⟩,⟨(R u27 Z926 27),(R u37 (R u7 Z1971 7) 37),(R u37 Z2716 37),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3954,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1049 u5 5),(R Z2061 u120 120),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z335 7),Z4087,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 (R u90 Z1431 90) 92),(R u37 Z2281 37),(R u57 Z3117 57)⟩,⟨Z602,(R u92 Z1649 92),Z2404,Z3325⟩,⟨Z774,Z1868,(R (R Z2618 u59 59) u179 179),Z3742⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3975,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u22 (R Z1102 u18 18) 22) u150 150),Z2126,(R u56 Z2811 56)⟩,⟨⟨Z387,Z4107,Z387,Z387⟩,Z1504,Z2332,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z655,Z1725,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3415⟩,⟨Z800,(R u101 Z1898 101),(R u56 Z2653 56),Z3825⟩⟩,⟨⟨⟨Z163,Z3998,Z163,Z163⟩,Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u56 Z2869 56)⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,(R u27 Z1560 27),Z2353,Z3227⟩,⟨(R u7 Z707 7),Z1758,(R u57 Z2493 57),Z3506⟩,⟨(R u90 (R u82 Z899 82) 90),(R u101 Z1933 101),Z2677,Z3914⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4067,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u56 Z1202 56),Z2251,(R u121 Z2936 121)⟩,⟨⟨(R Z540 u91 91),Z4151,(R Z540 u91 91),(R Z540 u91 91)⟩,Z1594,Z2374,Z3293⟩,⟨(R u71 Z746 71),Z1822,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3645⟩,⟨Z947,(R u101 (R u71 Z1997 71) 101),(R u101 Z2732 101),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3940,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z994 u18 18) u28 28) u148 148),(R u56 Z2023 56),(R u101 Z2746 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4072,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 (R u27 Z1250 27) 57),Z2260,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z548,Z4160,Z548,Z548⟩,Z1608,Z2380,(R (R Z3312 u120 120) u124 124)⟩,⟨Z759,(R (R Z1842 u44 44) u164 164),(R u82 Z2586 82),Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3964,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1072 u69 69) u86 86),(R u57 Z2076 57),(R u22 Z2772 22)⟩,⟨⟨(R u7 Z341 7),Z4092,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1469 u157 157),(R u101 Z2304 101),(R u121 Z3136 121)⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1666 1) 37),Z2418,Z3353⟩,⟨Z779,(R u37 Z1876 37),Z2641,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3985,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1145 7),(R (R Z2142 u58 58) u170 170),Z2821⟩,⟨⟨(R u1 Z398 1),Z4114,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u22 Z1515 22),Z2340,Z3187⟩,⟨Z668,Z1730,Z2475,Z3443⟩,⟨Z811,(R u37 Z1906 37),(R u60 (R u56 Z2658 56) 60),Z3896⟩⟩,⟨⟨⟨Z247,Z4054,Z247,Z247⟩,(R u56 Z1189 56),Z2198,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨Z494,Z4134,Z494,Z494⟩,(R u27 Z1566 27),Z2361,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z719 7),Z1765,Z2511,Z3601⟩,⟨(R (R u82 Z913 82) u86 86),(R u101 Z1938 101),Z2700,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 (R u82 Z1011 82) 92),(R u56 Z2030 56),(R u56 Z2755 56)⟩,⟨⟨(R u71 Z327 71),Z4078,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u27 Z1352 27),(R Z2270 u124 124),(R (R Z3050 u91 91) u124 124)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2386,Z3318⟩,⟨Z765,Z1852,Z2604,Z3670⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3968,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R u22 Z1085 22),(R u121 Z2096 121),(R (R Z2801 u86 86) u120 120)⟩,⟨⟨(R Z360 u136 136),Z4100,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1494 u89 89) u94 94),(R u101 Z2313 101),(R u121 Z3143 121)⟩,⟨Z635,(R u101 (R u65 Z1692 65) 101),Z2434,Z3382⟩,⟨Z787,(R u37 (R Z1888 u5 5) 37),Z2645,Z3769⟩⟩,⟨⟨⟨Z156,Z3989,Z156,Z156⟩,(R u71 Z1158 71),(R (R Z2167 u74 74) u122 122),Z2850⟩,⟨⟨(R u65 Z431 65),Z4118,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1553,Z2344,(R (R Z3206 u94 94) u122 122)⟩,⟨Z682,Z1737,Z2483,Z3469⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 Z1910 37),(R u60 Z2662 60),Z3900⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4058,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u56 (R u22 Z1195 22) 56),Z2217,(R u57 Z2924 57)⟩,⟨⟨(R u27 Z503 27),Z4140,(R u27 Z503 27),(R u27 Z503 27)⟩,(R u27 Z1572 27),Z2367,Z3247⟩,⟨(R u7 Z725 7),Z1791,(R u121 Z2525 121),Z3612⟩,⟨Z921,Z1957,(R u37 Z2710 37),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1028 22),Z2052,(R u56 Z2764 56)⟩,⟨⟨(R u71 Z332 71),Z4083,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2275 u124 124),(R u57 Z3111 57)⟩,⟨(R u92 Z591 92),(R u92 Z1637 92),Z2394,Z3322⟩,⟨Z771,Z1865,Z2613,Z3696⟩⟩,⟨⟨⟨Z88,Z3972,Z88,Z88⟩,(R (R u22 (R Z1099 u18 18) 22) u150 150),(R u121 Z2109 121),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z364 71),Z4104,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1499 u89 89),Z2325,Z3158⟩,⟨(R Z651 u69 69),Z1712,Z2444,Z3388⟩,⟨Z797,(R u101 Z1892 101),(R u60 Z2649 60),Z3821⟩⟩,⟨⟨⟨Z160,Z3993,Z160,Z160⟩,(R u71 Z1171 71),Z2181,(R u56 Z2862 56)⟩,⟨⟨Z447,Z4122,Z447,Z447⟩,Z1557,Z2348,Z3211⟩,⟨(R (R Z703 u74 74) u94 94),Z1753,Z2487,Z3500⟩,⟨(R u65 Z856 65),(R u37 Z1915 37),(R u56 Z2666 56),Z3910⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z4064,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,Z1199,Z2221,(R u57 Z2928 57)⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,Z1583,Z2371,Z3261⟩,⟨(R u71 Z739 71),Z1817,Z2547,Z3635⟩,⟨(R u27 Z932 27),(R u37 (R u7 Z1973 7) 37),(R u37 Z2719 37),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1060,Z2064,(R u56 (R u22 Z2768 22) 56)⟩,⟨⟨(R u7 Z336 7),Z4088,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u92 (R u90 Z1432 90) 92),(R u37 Z2285 37),(R u57 Z3118 57)⟩,⟨Z605,(R u92 Z1650 92),Z2406,Z3327⟩,⟨Z775,Z1870,(R (R Z2619 u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3978,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),Z2135,(R u56 Z2813 56)⟩,⟨⟨(R u1 Z389 1),Z4108,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u22 Z1508 22),Z2333,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z656,Z1726,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3417⟩,⟨Z804,(R u101 Z1899 101),(R u56 Z2654 56),Z3854⟩⟩,⟨⟨⟨Z164,Z4050,Z164,Z164⟩,(R u22 Z1183 22),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u56 Z2875 56)⟩,⟨⟨Z458,Z4130,Z458,Z458⟩,Z1562,Z2354,Z3231⟩,⟨(R u7 Z710 7),Z1760,(R u57 Z2497 57),Z3519⟩,⟨(R u90 (R u82 Z904 82) 90),(R u101 Z1934 101),Z2683,Z3915⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4068,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1230 u86 86) u120 120),Z2253,(R u121 Z2937 121)⟩,⟨⟨(R Z544 u91 91),Z4152,(R Z544 u91 91),(R Z544 u91 91)⟩,Z1595,Z2375,Z3294⟩,⟨(R u71 Z748 71),Z1824,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3647⟩,⟨(R Z964 u91 91),(R u101 (R u71 Z1999 71) 101),(R u101 Z2736 101),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3944,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z995 u28 28) u148 148),(R u56 Z2025 56),Z2748⟩,⟨⟨(R u71 Z319 71),Z4073,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 (R u27 Z1251 27) 57),Z2262,(R u121 Z3036 121)⟩,⟨⟨Z551,Z4161,Z551,Z551⟩,Z1609,Z2382,(R (R Z3315 u120 120) u124 124)⟩,⟨Z761,(R (R Z1843 u44 44) u164 164),(R Z2588 u122 122),Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3965,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1074 u69 69) u86 86),(R u57 Z2080 57),(R u22 Z2773 22)⟩,⟨⟨(R u7 Z342 7),Z4093,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1470 u157 157),(R u101 Z2307 101),(R u121 Z3137 121)⟩,⟨Z628,(R u37 (R u1 Z1672 1) 37),Z2420,Z3359⟩,⟨Z780,(R u37 Z1879 37),Z2642,Z3756⟩⟩,⟨⟨⟨Z141,Z3986,Z141,Z141⟩,(R u7 Z1146 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2824⟩,⟨⟨(R Z410 u137 137),Z4115,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1516,Z2341,Z3192⟩,⟨Z671,Z1732,Z2477,Z3445⟩,⟨(R u1 Z823 1),(R u37 Z1907 37),(R u56 Z2659 56),Z3897⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4055,(R u22 Z261 22),(R u22 Z261 22)⟩,(R u56 Z1191 56),Z2201,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u27 Z496 27),Z4135,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1568,Z2362,Z3244⟩,⟨(R u7 Z720 7),Z1773,(R u121 Z2516 121),Z3604⟩,⟨Z917,(R u101 Z1939 101),(R u37 Z2703 37),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3948,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1016 92),(R u56 Z2031 56),(R u56 (R u22 Z2757 22) 56)⟩,⟨⟨(R u71 Z328 71),Z4079,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u27 Z1353 27),(R Z2272 u124 124),Z3105⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2388,Z3319⟩,⟨Z768,Z1854,Z2606,Z3689⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3969,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R u22 Z1091 22),(R u121 Z2100 121),(R (R Z2802 u86 86) u120 120)⟩,⟨⟨(R u71 Z361 71),Z4101,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1495 u89 89) u94 94),(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨Z637,(R u101 (R u65 Z1698 65) 101),Z2435,Z3384⟩,⟨Z788,(R u101 Z1889 101),Z2646,Z3774⟩⟩,⟨⟨⟨Z157,Z3990,Z157,Z157⟩,(R u71 Z1165 71),(R (R Z2168 u74 74) u122 122),(R Z2855 u120 120)⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4119,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R u27 Z1554 27),Z2345,(R (R Z3207 u94 94) u122 122)⟩,⟨Z687,Z1749,Z2484,Z3470⟩,⟨(R u82 (R u65 Z843 65) 82),(R u37 Z1911 37),Z2663,Z3907⟩⟩,⟨⟨⟨Z284,Z4059,Z284,Z284⟩,(R u22 Z1196 22),Z2218,(R u57 Z2925 57)⟩,⟨⟨(R u27 Z505 27),Z4141,(R u27 Z505 27),(R u27 Z505 27)⟩,Z1577,Z2368,Z3258⟩,⟨(R Z728 u143 143),Z1799,(R u121 Z2529 121),Z3613⟩,⟨(R u27 Z922 27),Z1958,(R u37 Z2712 37),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z1032 22),Z2055,(R u56 Z2765 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4085,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2276,(R u57 Z3112 57)⟩,⟨(R Z594 u74 74),(R u92 Z1638 92),Z2398,Z3323⟩,⟨Z772,Z1866,(R (R Z2615 u59 59) u179 179),Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3973,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u22 Z1100 22) u150 150),Z2112,(R u56 Z2808 56)⟩,⟨⟨(R u71 Z369 71),Z4105,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u22 Z1502 22),Z2329,Z3167⟩,⟨Z652,Z1723,Z2450,Z3390⟩,⟨Z798,(R u101 Z1895 101),Z2651,Z3823⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,(R u71 Z1174 71),Z2185,(R u56 Z2863 56)⟩,⟨⟨Z451,Z4123,Z451,Z451⟩,(R u27 Z1558 27),Z2349,Z3225⟩,⟨(R (R Z704 u74 74) u94 94),Z1754,Z2488,Z3501⟩,⟨(R u90 (R u82 Z892 82) 90),(R Z1931 u166 166),(R u60 Z2667 60),Z3912⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z4065,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R u56 Z1200 56),Z2222,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z520,Z4147,Z520,Z520⟩,Z1588,Z2372,Z3262⟩,⟨(R u71 Z742 71),Z1818,(R (R Z2562 u58 58) u178 178),Z3639⟩,⟨(R u27 Z935 27),(R u37 (R u7 Z1974 7) 37),(R Z2722 u181 181),Z3929⟩⟩⟩,⟨⟨⟨⟨Z35,Z3958,Z35,Z35⟩,Z1064,(R u57 Z2067 57),(R u56 (R u22 Z2769 22) 56)⟩,⟨⟨(R u7 Z338 7),Z4089,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u92 (R u90 Z1434 90) 92),(R u37 Z2290 37),(R u57 Z3123 57)⟩,⟨Z609,(R u92 Z1651 92),Z2408,Z3328⟩,⟨Z776,(R u37 Z1873 37),Z2623,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3979,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1137 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u56 Z2815 56)⟩,⟨⟨(R u1 Z392 1),Z4109,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u22 Z1509 22),Z2335,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z663,Z1727,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3424⟩,⟨Z805,(R u101 Z1901 101),(R u60 Z2655 60),Z3866⟩⟩,⟨⟨⟨Z180,Z4051,Z180,Z180⟩,(R u22 Z1184 22),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R Z461 u26 26),Z4131,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1563,Z2356,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z713 7),Z1761,(R u57 Z2499 57),Z3521⟩,⟨(R u90 (R u82 Z905 82) 90),(R u101 Z1935 101),Z2689,Z3916⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4069,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1231 u86 86) u120 120),Z2254,(R u121 Z2939 121)⟩,⟨⟨(R Z545 u91 91),Z4153,(R Z545 u91 91),(R Z545 u91 91)⟩,(R Z1600 u91 91),Z2376,Z3300⟩,⟨(R u71 Z749 71),Z1825,Z2579,Z3649⟩,⟨Z970,(R u101 (R u71 Z2000 71) 101),(R u101 Z2738 101),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3945,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z996 u18 18) u28 28) u148 148),(R u56 Z2028 56),Z2753⟩,⟨⟨(R u71 Z320 71),Z4074,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1253 57),Z2264,(R u121 Z3037 121)⟩,⟨⟨Z557,Z4167,Z557,Z557⟩,Z1614,Z2383,(R (R Z3316 u120 120) u124 124)⟩,⟨Z762,(R (R Z1844 u44 44) u164 164),Z2594,Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3966,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u22 Z1078 22),Z2086,Z2784⟩,⟨⟨(R u7 Z343 7),Z4094,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1473 u157 157),(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨Z631,(R u37 (R u1 Z1677 1) 37),Z2430,Z3372⟩,⟨Z782,(R u37 Z1880 37),Z2643,Z3757⟩⟩,⟨⟨⟨Z153,Z3987,Z153,Z153⟩,(R u7 Z1148 7),(R Z2164 u122 122),Z2832⟩,⟨⟨(R u65 Z424 65),Z4116,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u22 Z1520 22),Z2342,Z3198⟩,⟨(R Z674 u142 142),Z1734,Z2480,Z3446⟩,⟨(R u1 Z827 1),(R u37 Z1908 37),(R u56 Z2660 56),Z3898⟩⟩,⟨⟨⟨(R u22 Z264 22),Z4056,(R u22 Z264 22),(R u22 Z264 22)⟩,(R u22 Z1193 22),Z2207,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z497,Z4138,Z497,Z497⟩,Z1569,Z2365,Z3245⟩,⟨(R u7 Z722 7),Z1787,(R u121 Z2519 121),Z3609⟩,⟨Z918,(R u101 Z1940 101),(R u37 Z2706 37),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3949,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1023,Z2033,(R u22 Z2760 22)⟩,⟨⟨(R u71 Z330 71),Z4080,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u27 Z1358 27),(R Z2273 u124 124),(R u57 Z3106 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2389,Z3320⟩,⟨Z769,Z1858,Z2607,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3970,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u22 (R Z1097 u18 18) 22) u150 150),(R u121 Z2102 121),(R (R Z2805 u86 86) u120 120)⟩,⟨⟨(R u71 Z362 71),Z4102,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1496 u89 89) u94 94),(R u101 Z2320 101),(R u121 Z3149 121)⟩,⟨Z644,(R u101 (R u65 Z1703 65) 101),Z2437,Z3385⟩,⟨Z794,(R u101 Z1890 101),Z2647,Z3818⟩⟩,⟨⟨⟨Z158,Z3991,Z158,Z158⟩,(R u71 Z1167 71),(R (R Z2169 u74 74) u122 122),(R Z2856 u120 120)⟩,⟨⟨Z441,Z4120,Z441,Z441⟩,Z1555,Z2346,(R (R Z3209 u94 94) u122 122)⟩,⟨(R (R Z699 u74 74) u94 94),Z1750,Z2485,Z3472⟩,⟨(R u82 (R u65 Z847 65) 82),(R u37 Z1913 37),(R u60 (R u56 Z2664 56) 60),Z3908⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,(R u56 (R u22 Z1197 22) 56),Z2219,(R u57 Z2926 57)⟩,⟨⟨(R u27 Z509 27),Z4142,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1581,Z2369,Z3259⟩,⟨(R u71 Z733 71),Z1813,(R u121 Z2532 121),Z3632⟩,⟨Z924,(R u37 (R u7 Z1962 7) 37),(R u37 Z2714 37),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R Z2060 u120 120),(R u56 (R u22 Z2766 22) 56)⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u37 Z2278 37),(R u57 Z3116 57)⟩,⟨Z599,(R u92 Z1639 92),Z2401,Z3324⟩,⟨Z773,Z1867,(R (R Z2616 u59 59) u179 179),Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3974,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u22 (R Z1101 u18 18) 22) u150 150),Z2117,(R u56 Z2810 56)⟩,⟨⟨Z386,Z4106,Z386,Z386⟩,Z1503,Z2330,Z3168⟩,⟨Z653,Z1724,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3413⟩,⟨Z799,(R u101 Z1896 101),(R u60 (R u56 Z2652 56) 60),Z3824⟩⟩,⟨⟨⟨Z162,Z3997,Z162,Z162⟩,(R u71 Z1175 71),Z2188,(R u56 Z2866 56)⟩,⟨⟨Z453,Z4128,Z453,Z453⟩,(R u27 Z1559 27),Z2351,Z3226⟩,⟨Z705,Z1755,(R u57 Z2490 57),Z3505⟩,⟨(R u82 Z894 82),(R u101 Z1932 101),Z2676,Z3913⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4066,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u56 Z1201 56),Z2250,(R u121 Z2935 121)⟩,⟨⟨Z523,Z4148,Z523,Z523⟩,Z1589,Z2373,Z3263⟩,⟨(R u71 Z745 71),Z1819,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3644⟩,⟨Z940,(R u101 (R u71 Z1988 71) 101),(R u101 Z2729 101),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3959,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1067,(R u57 Z2070 57),Z2770⟩,⟨⟨(R u7 Z339 7),Z4090,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u92 (R Z1445 u91 91) 92) u124 124),(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨Z618,(R Z1656 u94 94),Z2411,Z3351⟩,⟨Z777,(R u37 Z1874 37),Z2630,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3983,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1139 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2817⟩,⟨⟨(R u1 Z395 1),Z4112,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1510,Z2336,(R (R Z3183 u58 58) u190 190)⟩,⟨Z664,Z1728,Z2472,Z3425⟩,⟨Z808,(R u101 (R Z1904 u69 69) 101),(R u60 Z2656 60),Z3868⟩⟩,⟨⟨⟨Z183,Z4052,Z183,Z183⟩,(R u56 (R u22 Z1186 22) 56),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R Z465 u26 26),Z4132,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u27 Z1564 27),Z2358,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z714 7),Z1762,(R u57 Z2503 57),Z3524⟩,⟨(R u82 Z906 82),(R u101 Z1936 101),(R (R Z2695 u120 120) u124 124),Z3918⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4070,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1234 u86 86) u120 120),Z2256,(R u121 Z2940 121)⟩,⟨⟨Z546,Z4156,Z546,Z546⟩,(R Z1604 u91 91),Z2377,Z3306⟩,⟨(R u71 Z751 71),Z1831,(R u82 Z2580 82),Z3651⟩,⟨Z976,Z2011,(R u101 Z2742 101),Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
