import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2478472 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8855301943827497287824) (lf 68726792478821) (lf 3539325)) (node (lf 10805715081) (lf 12953452704) (lf 1007699) (lf 105563585773596)) (node (lf 10805829783) (lf 8855378520966094717072) (lf 3162383) (lf 14227767354)) (node (lf 10920724715757726105608) (lf 69825364418591) (lf 3260747) (lf 117661971955796))) (node (node (lf 73735) (lf 11585104751533025091626) (lf 139104396091597) (lf 1105974)) (node (lf 10268876933) (lf 56630687899719) (lf 8523833403) (lf 105564391079976)) (node (lf 106113677910173) (lf 12618104422856248672326) (lf 3326235) (lf 126456722931776)) (node (lf 59927477723173) (lf 6913040483) (lf 3490135) (lf 16913268860))) (node (node (lf 7379382255801213173892) (lf 35738356244511) (lf 110620845065368920025317422) (lf 15301927012)) (node (lf 13745439023113) (lf 745551) (lf 70927023726687) (lf 105564659515436)) (node (lf 1351717) (lf 1008923978503880856) (lf 3440941) (lf 16107044931)) (node (lf 11879702699) (lf 129757741613220) (lf 3424615) (lf 11879702699))) (node (node (lf 1433745) (lf 140200686117039) (lf 13577380161132323242032) (lf 13087473688)) (node (lf 1286173) (lf 15906611405) (lf 70926889525313) (lf 647222)) (node (lf 30239321546787) (lf 139103322218715) (lf 3408193) (lf 14227767375)) (node (lf 35737416572945) (lf 1974441) (lf 3539313) (lf 35737416572945)))) (node (node (node (lf 1089541) (lf 31339772698647) (lf 62129722662957) (lf 3441023)) (node (lf 1543675923) (lf 811075) (lf 8389566549) (lf 13892812828)) (node (lf 14966579355) (lf 6107619411) (lf 3293455) (lf 15435874362)) (node (lf 1400875) (lf 140202833862871) (lf 3178833) (lf 131955623329876))) (node (node (lf 1122439) (lf 35738222026781) (lf 139104127590573) (lf 12886007872)) (node (lf 954848893111279748) (lf 7896134315035445444742) (lf 114852675792889672658419804) (lf 11274936360)) (node (lf 123705863938201) (lf 122060220711062) (lf 3391779) (lf 13422362691)) (node (lf 97318390243469) (lf 6913024035) (lf 3244383) (lf 138553766936676))) (node (node (lf 42334217805837) (lf 69823350956087) (lf 140203907735727) (lf 16107233392)) (node (lf 31337759285257) (lf 1925325) (lf 115457138711704186634747966) (lf 116559775957036)) (node (lf 24741763391493) (lf 104576584825608357357961242) (lf 3408183) (lf 17046683715)) (node (lf 16040452267) (lf 13208400238163494748198) (lf 3441003) (lf 16040452267))) (node (node (lf 1695919) (lf 1581121) (lf 16175194349) (lf 116558433779736)) (node (lf 990879889489084564) (lf 909391) (lf 3285391) (lf 1835062)) (node (lf 56628540153895) (lf 139103322218709) (lf 3547567) (lf 1835087)) (node (lf 106114751783085) (lf 7449976939) (lf 3506547) (lf 106114751783085)))) (node (node (node (lf 78582687194285503361908741) (lf 11437512784544570728470) (lf 68726792429613) (lf 10200743943)) (node (lf 15944596496403) (lf 55530505183301) (lf 8523800631) (lf 125354795368476)) (node (lf 35736342749213) (lf 12544200348022960848916) (lf 3490067) (lf 12885450816)) (node (lf 10994736874783114616866) (lf 8265145767599913156766) (lf 3424597) (lf 125358687682646))) (node (node (lf 1122313) (lf 68723570860061) (lf 62129856929895) (lf 1105999)) (node (lf 30238650343447) (lf 44535120453701) (lf 114852565098911132447113276) (lf 15033761832)) (node (lf 123708011454617) (lf 1761481) (lf 3408169) (lf 14362001475)) (node (lf 1062944631225090188) (lf 59930162274341) (lf 3375461) (lf 139653412798566))) (node (node (lf 95118293049477) (lf 34638576148511) (lf 9372026984762365821102) (lf 17046757502)) (node (lf 10330428900450345582600) (lf 1679437) (lf 115457101795695841518534718) (lf 126455380754476)) (node (lf 10773096719422698307588) (lf 1810525) (lf 3522871) (lf 116561655005256)) (node (lf 35737416622121) (lf 15504023753) (lf 3244399) (lf 35737416622121))) (node (node (lf 2214731785) (lf 96718788228421268288241696) (lf 974965) (lf 126454038577176)) (node (lf 1302559) (lf 1958095) (lf 3482023) (lf 16912449590)) (node (lf 88859811084653856798556166) (lf 139103053717709) (lf 3375433) (lf 15435874383)) (node (lf 106114751766697) (lf 7449960491) (lf 3187075) (lf 106114751766697)))) (node (node (node (lf 11074117765) (lf 35737953558569) (lf 132507057873069) (lf 11274616839)) (node (lf 46731190542357) (lf 55531042086981) (lf 8523849851) (lf 139648446742556)) (node (lf 35736342732817) (lf 12544308438262509764628) (lf 3473689) (lf 116561118134336)) (node (lf 59926672416811) (lf 15101321377) (lf 3359063) (lf 139652339056726))) (node (node (lf 22541666230281) (lf 68723570745373) (lf 62129856897071) (lf 14362402902)) (node (lf 47832447049751) (lf 1477224663142154248) (lf 2072796) (lf 138549740404776)) (node (lf 2885984291) (lf 1745049) (lf 3522857) (lf 15301640259)) (node (lf 7449468971) (lf 13134604253569890156580) (lf 3506533) (lf 7449468971))) (node (node (lf 647215) (lf 69823216672815) (lf 70926084202545) (lf 10200989720)) (node (lf 32437539397651) (lf 5167947789) (lf 140203706269886) (lf 12885426230)) (node (lf 15369347237) (lf 68725718556749) (lf 3522875) (lf 126457259802696)) (node (lf 26941055115281) (lf 1974501) (lf 3408241) (lf 26941055115281))) (node (node (lf 5436219409) (lf 106115624206496) (lf 1007735) (lf 92369446043676)) (node (lf 2080595991) (lf 12396576851988690042896) (lf 3383707) (lf 1597498)) (node (lf 26940786663461) (lf 9298154428528259072156) (lf 3490121) (lf 16912449615)) (node (lf 106114751733905) (lf 1941613) (lf 3416479) (lf 106114751733905))))) (node (node (node (node (lf 1106053) (lf 1351829) (lf 59930565189677) (lf 3359103)) (node (lf 11879587985) (lf 565315) (lf 811091) (lf 10469531676)) (node (lf 12819112095) (lf 5839167571) (lf 3211535) (lf 14362001466)) (node (lf 10920724719606218145800) (lf 12913148743045081579550) (lf 3293515) (lf 15034122324))) (node (node (lf 188423) (lf 11585104751533025091610) (lf 139104396091565) (lf 475143)) (node (lf 10537312389) (lf 98530627489893313900199942) (lf 8255266875) (lf 11274838056)) (node (lf 123705863954589) (lf 12618104422856248672278) (lf 3522845) (lf 131954281152576)) (node (lf 90673421238059478307651620) (lf 7181475939) (lf 3539287) (lf 17047486590))) (node (node (lf 7379454313395251101828) (lf 69823350956091) (lf 110621361574202983892762670) (lf 15435874311)) (node (lf 31337759301653) (lf 876623) (lf 69827243663455) (lf 13087637548)) (node (lf 24741763391523) (lf 6376104027) (lf 3457325) (lf 16107724912)) (node (lf 12819243183) (lf 1892455) (lf 3457383) (lf 12819243183))) (node (node (lf 1302663) (lf 140200686117023) (lf 13577312605488510795824) (lf 109961363914776)) (node (lf 51129237069845) (lf 663631) (lf 3195139) (lf 1695798)) (node (lf 56627600613411) (lf 123709890977949) (lf 3440961) (lf 14228774996)) (node (lf 62126769446953) (lf 1646761) (lf 3359091) (lf 62126769446953)))) (node (node (node (lf 1409392645) (lf 34638307581975) (lf 68727060930637) (lf 3473791)) (node (lf 1812127763) (lf 1614019) (lf 7852564565) (lf 116558702215196)) (node (lf 12819095703) (lf 5839151123) (lf 3326223) (lf 16107044922)) (node (lf 32438747504683) (lf 140202833862815) (lf 3244369) (lf 138552693194836))) (node (node (lf 1237127) (lf 68723839311931) (lf 139104127393965) (lf 1105987)) (node (lf 1237015) (lf 8486430125394151096454) (lf 114852675792889672658419772) (lf 13892911144)) (node (lf 106113677893777) (lf 1761493) (lf 3309861) (lf 13423370312)) (node (lf 792728653582860428) (lf 1876069) (lf 3277151) (lf 139653278580836))) (node (node (lf 9887797112474236461060) (lf 69823350956079) (lf 140203773485287) (lf 16912449543)) (node (lf 10330428900450345598996) (lf 1925315) (lf 115457138711704186634616894) (lf 117659287601196)) (node (lf 55528357437477) (lf 14967087323) (lf 3424567) (lf 17047249022)) (node (lf 12819226791) (lf 13208400242012120989734) (lf 3309933) (lf 12819226791))) (node (node (lf 927837191354318982) (lf 70922862469153) (lf 16175194321) (lf 117657945423896)) (node (lf 990879889489084556) (lf 1712335) (lf 3293443) (lf 15301640246)) (node (lf 56628540137507) (lf 139103322218701) (lf 3227973) (lf 1835215)) (node (lf 132503030849709) (lf 7315742819) (lf 3539315) (lf 132503030849709)))) (node (node (node (lf 10000343173) (lf 11437512781245968597014) (lf 59930162339885) (lf 10201653272)) (node (lf 46730922074131) (lf 55531042054213) (lf 7986798679) (lf 126454307012636)) (node (lf 35736342749209) (lf 12544308438262509879316) (lf 3375385) (lf 13087801408)) (node (lf 15704899755) (lf 15101321437) (lf 3473749) (lf 126458199326806))) (node (node (lf 22541666164741) (lf 35738221912093) (lf 69826572574827) (lf 14227767303)) (node (lf 47830836387863) (lf 44535120453641) (lf 114852675792886373586534460) (lf 125355600674856)) (node (lf 123708011454609) (lf 1761433) (lf 3424553) (lf 14362894422)) (node (lf 1062946280693858444) (lf 13134604257418382426180) (lf 3391845) (lf 138554572243056))) (node (node (lf 918828891648401540) (lf 69823216705591) (lf 1974385) (lf 85772107743256)) (node (lf 88520954912905) (lf 5436448837) (lf 17114710238) (lf 131952938975276)) (node (lf 11611218085) (lf 68725718605909) (lf 3359035) (lf 117661166649416)) (node (lf 62125695688745) (lf 1974503) (lf 3285391) (lf 62125695688745))) (node (node (lf 3288473609) (lf 96718788228421268288176160) (lf 1007733) (lf 131951596797976)) (node (lf 2214846491) (lf 1712209) (lf 3514795) (lf 17046683702)) (node (lf 95668787273862) (lf 139103053717661) (lf 3408201) (lf 15436734566)) (node (lf 106114751766673) (lf 7181459499) (lf 3219847) (lf 106114751766673)))) (node (node (node (lf 13221666949) (lf 35737953558553) (lf 139104127639781) (lf 11275395112)) (node (lf 46730922074117) (lf 46734412128261) (lf 8389615723) (lf 94569274638376)) (node (lf 35736342700049) (lf 14832803989) (lf 3490073) (lf 117660629778496)) (node (lf 24741897609229) (lf 15101304993) (lf 3408215) (lf 15302656100))) (node (node (lf 40133852274697) (lf 1564735) (lf 69826572574767) (lf 1835015)) (node (lf 86871620378758) (lf 1477224663142137864) (lf 16980476124) (lf 139649252048936)) (node (lf 2886000675) (lf 1843401) (lf 3309867) (lf 15302418532)) (node (lf 4228243495) (lf 107598678076771388835266596) (lf 3539301) (lf 4228243495))) (node (node (lf 9961593105864873607174) (lf 69823216672799) (lf 62129856716849) (lf 10201022488)) (node (lf 50031738724379) (lf 100344827939109294114897932) (lf 70927023841393) (lf 548918)) (node (lf 15369281669) (lf 51132995575837) (lf 3277119) (lf 131954818023496)) (node (lf 62125695672361) (lf 1876169) (lf 3441009) (lf 62125695672361))) (node (node (lf 82209907429036952849055752) (lf 12953567408) (lf 974947) (lf 94568469331996)) (node (lf 6375596059) (lf 12396716465226540220432) (lf 3178765) (lf 13422362682)) (node (lf 22542605918217) (lf 1826911) (lf 3539273) (lf 16913129596)) (node (lf 132504104607913) (lf 62129722712165) (lf 3441021) (lf 132504104607913))))) (node (node (node (node (lf 1597573) (lf 1343636) (lf 68727060930661) (lf 3383707)) (node (lf 14027202705) (lf 581699) (lf 13651140118578578866258) (lf 13087506460)) (node (lf 14966595743) (lf 6107603027) (lf 3244303) (lf 1835066)) (node (lf 10920724719606218129416) (lf 12913288357382577569822) (lf 3342667) (lf 125358553464916))) (node (node (lf 319495) (lf 11585104751532957843482) (lf 132507057627309) (lf 1105978)) (node (lf 14295474325) (lf 98531217785703672605851654) (lf 8255135803) (lf 13087604776)) (node (lf 123708011454623) (lf 12618104419007622332438) (lf 3178785) (lf 138551351017536)) (node (lf 90673421238059478307651596) (lf 6778806307) (lf 3359067) (lf 126459138850916))) (node (node (lf 24740957921293) (lf 35738356211759) (lf 140203907735787) (lf 15436144742)) (node (lf 18143619768329) (lf 12175328519692063703106) (lf 69826438225983) (lf 109962706092076)) (node (lf 55528088969251) (lf 6241869851) (lf 3522861) (lf 16912449603)) (node (lf 16040468655) (lf 13208400242012121219142) (lf 3506535) (lf 16040468655))) (node (node (lf 1433735) (lf 105565935485086) (lf 13577380161132323012656) (lf 10201194520)) (node (lf 85837127663781805736230924) (lf 647239) (lf 3227907) (lf 14227767350)) (node (lf 30239724216359) (lf 139103053766869) (lf 3473729) (lf 14362001487)) (node (lf 62125695639569) (lf 1080990369708572840) (lf 3391859) (lf 62125695639569)))) (node (node (node (lf 2483134469) (lf 11437260579666835849238) (lf 68727060930605) (lf 3506559)) (node (lf 10109185061857406386195) (lf 1630403) (lf 8523800679) (lf 117658213859356)) (node (lf 14966841503) (lf 1744981) (lf 3522833) (lf 16912449594)) (node (lf 32438613270563) (lf 140202699612375) (lf 3375445) (lf 139652204838996))) (node (node (lf 1368199) (lf 33539064438813) (lf 8855504637150434525356) (lf 13422362631)) (node (lf 30238247673875) (lf 8486466157489704943750) (lf 114852675792889672658288700) (lf 116559507521576)) (node (lf 123705863938193) (lf 15101255881) (lf 3227943) (lf 14227767363)) (node (lf 1062946280693907620) (lf 55531981545509) (lf 3318163) (lf 131956831289446))) (node (node (lf 95117487743109) (lf 69823350956063) (lf 140203773452463) (lf 16912539772)) (node (lf 10330428896601853558792) (lf 1925339) (lf 115457138711704186097745982) (lf 15033794604)) (node (lf 55528088969221) (lf 14832853147) (lf 3473719) (lf 13422420040)) (node (lf 16040583343) (lf 130857387475110) (lf 3162479) (lf 16040583343))) (node (node (lf 1187857) (lf 96716463925156082222497824) (lf 16175194289) (lf 15033630744)) (node (lf 990878240020267148) (lf 1695943) (lf 3326211) (lf 15435874358)) (node (lf 56628540203047) (lf 123709890863261) (lf 3211591) (lf 15301640271)) (node (lf 106114751783081) (lf 7315742763) (lf 3252619) (lf 106114751783081)))) (node (node (node (lf 11074084997) (lf 93696104730989123407757334) (lf 110016382146554406048989228) (lf 10469212167)) (node (lf 46731190509587) (lf 46734143692805) (lf 7986798647) (lf 131951865233436)) (node (lf 18143888220177) (lf 12544308434414017740820) (lf 3408153) (lf 109964048269376)) (node (lf 1417261) (lf 123710025212065) (lf 3490133) (lf 131955757547606))) (node (node (lf 40133852209157) (lf 68723839311917) (lf 62129856929839) (lf 14228185172)) (node (lf 47832447000599) (lf 1477224663142154308) (lf 16980476124) (lf 126455112319016)) (node (lf 8264866511433774596240) (lf 1843413) (lf 3457321) (lf 1835075)) (node (lf 1433647) (lf 13134604257418382426148) (lf 3424613) (lf 139654083887216))) (node (node (lf 647185) (lf 69823216705583) (lf 62129856946257) (lf 92369177608216)) (node (lf 720660063086346376) (lf 6241787981) (lf 17114710206) (lf 138550008840236)) (node (lf 11342749829) (lf 51133398294557) (lf 3391803) (lf 15034024008)) (node (lf 62126769446959) (lf 1892553) (lf 3342703) (lf 62126769446959))) (node (node (lf 5435957257) (lf 96718788228421268019740704) (lf 958563) (lf 138548666662936)) (node (lf 4228128799) (lf 62127843418185) (lf 3522821) (lf 12885426234)) (node (lf 126455515504774) (lf 139103053652125) (lf 3424585) (lf 16107044943)) (node (lf 132504104607917) (lf 109412288176133265261609002) (lf 3375485) (lf 132504104607917)))) (node (node (node (lf 13221798021) (lf 31339772715033) (lf 139104127639725) (lf 11543830572)) (node (lf 46731190509573) (lf 55531042021381) (lf 8389615707) (lf 11274731560)) (node (lf 10625473221738958618640) (lf 120960574849172) (lf 3522841) (lf 15033958464)) (node (lf 59926403964965) (lf 15101206689) (lf 3424599) (lf 15436873830))) (node (node (lf 40134926016521) (lf 35738356244535) (lf 69826438324327) (lf 1835143)) (node (lf 1253401) (lf 1646791) (lf 16980476124) (lf 11543167020)) (node (lf 6644129827) (lf 1843353) (lf 3326251) (lf 15435874371)) (node (lf 7449468967) (lf 13134604257418382180388) (lf 3359079) (lf 7449468967))) (node (node (lf 1187975) (lf 96114251527134608856825886) (lf 70926083956785) (lf 105563317338136)) (node (lf 10404368998033204142098) (lf 15906513101) (lf 70927023841345) (lf 1597494)) (node (lf 1026915284316102788) (lf 68725718556701) (lf 3350935) (lf 138551887888456)) (node (lf 62126769446957) (lf 1876137) (lf 3457393) (lf 62126769446957))) (node (node (lf 10805715085) (lf 12953567392) (lf 974931) (lf 10469425180)) (node (lf 6375596055) (lf 132506252353741) (lf 3195149) (lf 647226)) (node (lf 89462576903014139050622984) (lf 69825364451415) (lf 3195211) (lf 17046683727)) (node (lf 132504104607889) (lf 68727060930667) (lf 3473789) (lf 132504104607889))))) (node (node (node (node (lf 13020217476) (lf 34638441930775) (lf 62129722662989) (lf 3408255)) (node (lf 7674638256168252833928) (lf 680003) (lf 8389566565) (lf 109961632350236)) (node (lf 12819095707) (lf 5704933395) (lf 3260687) (lf 15301640250)) (node (lf 792726454291169416) (lf 140202833862875) (lf 3440973) (lf 126458065109076))) (node (node (lf 581639) (lf 35738222026797) (lf 139104127590605) (lf 12885426183)) (node (lf 14295408773) (lf 98531217821735768159698950) (lf 2072701) (lf 109962437656616)) (node (lf 106113677893785) (lf 12618104422856248573974) (lf 3359011) (lf 139650862661696)) (node (lf 90673421238059478307602444) (lf 7181492323) (lf 3211615) (lf 131956697071716))) (node (node (lf 24740957888517) (lf 35738356211743) (lf 140203907735783) (lf 16107044871)) (node (lf 18143619751945) (lf 1679555) (lf 115457138711704186634747998) (lf 13892943916)) (node (lf 55528357404707) (lf 6376087579) (lf 3359031) (lf 16913031292)) (node (lf 12819226795) (lf 13208400242012121219110) (lf 3539303) (lf 12819226795))) (node (node (lf 1433759) (lf 139650795946142) (lf 13577380161132188794928) (lf 13892780056)) (node (lf 720662262378037388) (lf 778319) (lf 3252619) (lf 14362001462)) (node (lf 56628003282983) (lf 139103053766813) (lf 3522881) (lf 14362992726)) (node (lf 62126769446929) (lf 1925227) (lf 3424627) (lf 62126769446929)))) (node (node (node (lf 4630618117) (lf 11437512784544570728486) (lf 68726792429645) (lf 3539327)) (node (lf 1220629) (lf 46734412161093) (lf 8523800663) (lf 15033663516)) (node (lf 1318945) (lf 12544308438262509879364) (lf 3358995) (lf 17046683706)) (node (lf 58827831877675) (lf 140202699579551) (lf 3391829) (lf 15034138710))) (node (node (lf 1630343) (lf 68723570860077) (lf 1957999) (lf 13422878792)) (node (lf 47830433718291) (lf 1646665) (lf 114852675792889672121417788) (lf 117659019165736)) (node (lf 123708011454621) (lf 1843415) (lf 3375401) (lf 14228676692)) (node (lf 1062946280693907596) (lf 64328745918501) (lf 3514795) (lf 138553901154406))) (node (node (lf 95118293082253) (lf 34638576148527) (lf 8855513644349823500462) (lf 17046683655)) (node (lf 10330428900450345598984) (lf 1053962173398220994) (lf 115457138711701987074490430) (lf 125355869110316)) (node (lf 55528357404677) (lf 14967070875) (lf 3506487) (lf 13893173320)) (node (lf 1450033) (lf 1892581) (lf 3211631) (lf 1450033))) (node (node (lf 5435957261) (lf 96718788228421268288241712) (lf 1085498367919390896) (lf 125354526933016)) (node (lf 990879889489035404) (lf 1827023) (lf 3350935) (lf 16107044918)) (node (lf 88858040197222780681601030) (lf 139103322218653) (lf 3227975) (lf 15302516836)) (node (lf 132504104607919) (lf 7449960547) (lf 3449251) (lf 132504104607919)))) (node (node (node (lf 10000375941) (lf 11437512784544503480342) (lf 139104396091627) (lf 10470088732)) (node (lf 15944596496389) (lf 55530236715013) (lf 7986667575) (lf 138548935098396)) (node (lf 35736342732825) (lf 102762974726246480931749908) (lf 3424537) (lf 13893107776)) (node (lf 26941055131685) (lf 15101321425) (lf 3539285) (lf 138552827412566))) (node (node (lf 40134925950981) (lf 68723839311901) (lf 69826572574823) (lf 14362001415)) (node (lf 47832446984211) (lf 1477220814650114056) (lf 2072812) (lf 131952670539816)) (node (lf 2617548835) (lf 1745097) (lf 3506473) (lf 1835203)) (node (lf 3154468903) (lf 13134568224772871192612) (lf 3457381) (lf 139654889193596))) (node (node (lf 647199) (lf 69823216705567) (lf 70926084202577) (lf 94568200896536)) (node (lf 32437673631771) (lf 6241755205) (lf 17114579134) (lf 475190)) (node (lf 11611185285) (lf 68725718605853) (lf 3440955) (lf 125357748158536)) (node (lf 35737416605737) (lf 1892521) (lf 3375473) (lf 35737416605737))) (node (node (lf 5436088337) (lf 96718788228420168508112928) (lf 958547) (lf 139648178307096)) (node (lf 6375612447) (lf 62127843385361) (lf 3547567) (lf 548922)) (node (lf 1384489) (lf 8265136760400524181660) (lf 3457353) (lf 16107823216)) (node (lf 132503030833297) (lf 16040960235) (lf 3391869) (lf 132503030833297)))) (node (node (node (lf 1105927) (lf 35737953443865) (lf 139104396091621) (lf 442375)) (node (lf 10537345173) (lf 97926090784102505085681668) (lf 8389615675) (lf 11274764328)) (node (lf 10625612834976808796176) (lf 1761367) (lf 3277083) (lf 125357211287616)) (node (lf 33538393350181) (lf 1013431976714698912) (lf 3473751) (lf 16107962480))) (node (node (lf 40134926082057) (lf 35738356244527) (lf 69826438291503) (lf 15301640199)) (node (lf 18143619768341) (lf 647245) (lf 2089087) (lf 11543199788)) (node (lf 10699552938607316860963) (lf 1646745) (lf 3391789) (lf 15436636262)) (node (lf 7449600047) (lf 15906676901) (lf 3408231) (lf 7449600047))) (node (node (lf 1302673) (lf 96114251522628260181950494) (lf 13577380161132323242064) (lf 10201096216)) (node (lf 14631026843) (lf 14027432077) (lf 70927023743041) (lf 13422362678)) (node (lf 1368103) (lf 68725718491165) (lf 3375425) (lf 139651399532616)) (node (lf 62125695672337) (lf 1974473) (lf 3482023) (lf 62125695672337))) (node (node (lf 11879456909) (lf 106115624206496) (lf 1007715) (lf 10469457948)) (node (lf 10805829787) (lf 132506252353737) (lf 3326221) (lf 1695802)) (node (lf 10920724719606218145828) (lf 52232909938719) (lf 3244363) (lf 17047347326)) (node (lf 8855234388183685070992) (lf 62129722712109) (lf 3506557) (lf 8855234388183685070992))))))
set_option maxRecDepth 524288 in
private def p2478472 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1202dc5ad00b500062d680008a5b17b4296456f8bda15ba2c1c5f3103d138e2f984e289fb17cc27e44f58be213d22b4c5f10b9901ee2b4807a802315a400845398ad214e22a2c5690a8914362f7850c8aeb17bc2ba45098bf21422282c5f90a0915562fc85548a0316bc28045798b5e16822bbc5af0af114a62ef85dc8a4f177c2e145118bbe15da1a4c605069104fe302813e811b181404644858bd21212287c5eb090914362f384848a13179424243f58b920fd21a4c5a506910b6e2c382da858b160c162413f8a4e04fa282c529027d0236287808c8a031444046407b8a1a01ea02dc50900b513d6280805a89d7141402d401189ea0042000c4eb000113b62768000904f124c413455b83c6156a42ec02310e5178e24585e2909b122c4264541890e15022bec2e90af921462458876907f086442e4833846a20fa415c48b10a105be012816e82e300940b8444185d21102221c2e908850e0e1738382870b0b9c1c2429f85060a7a153c027054d0a9601382a48547009c15142f985c60be217dc2e305f50c06178882a85d70bbc41940438052010a05dc2eb060100ae01580ba889f0bc42274173805a05ca0bac02d02e91146178845087230bbc1c842ad851a0ab2154c28d05510aae14682aa808300a4020489b886e22661d083c6912f0c0c05a83228a0f141c02d480d816a1c0a271c4e300011f6614982b68ab315a42ac45538c0a154a041c083101907de30287d883d707dc0f5806a8afb0b14220857d0be6173a29ec19109df0b14277853c912b0d2c26b489390de12b2448c3f709a5223e1c0837d0fe9149602d85010be21492446c06100be099a445c44b09a9174e24c84ac8ab7074c0f2825d84ba156c02d45078ba6141a444c4990995221e0e7846e901f0c0c189480b83f2202a1bcc2c906f116562ca880f0965221618183249107104420687a68ad717b42b54881856a0c8443fc5990ae1034e3d884950de502063cc84970de50106040801301a6010243ec3c90f9614ba2c2c585058921ee1d0883910aa0ed243cc5b7076921de1818293062a20441d94875843608f413687c98f9221aa272c4810625024602d85050a0217b42f884e50a4a0004048811e90e702c405687c2907b08ac41e425f84de09dc0c180f50236059c0b4825e90030a4c4004871891212c4437c823062521b625587ef08cd21ae05a8497042121a615083c8902707cc0f4806a8b6f204c2db4867890e147620284aa8a2f17bc28b44f789ee1472281c50300b5219615084f987420f12084c10901bd04b627c8497016a04b2431c5630a96210229ac33b0ebd13c6278853490c30f8c35d485f8f8a0612299c5ef0a65217611e816910b721043fd81828f8b1f14299485986a20c4242bc22910ad15fe2bf82c490af045c13847df8a6a177c28c458f8fbe163a42ac5b30a61214e33b833d0f4520061d083b28bc70e841818493062a20042c686050bc5214614983bc909f0e8420483b4909b0ee4241831490970a4c4034849807e0342423c14903091606113826e89d30b142748580849f0594127820e8a3716bc28d48458f8a145a421c4b108fe0ed2420c49502d2083a41fc1dd081a138441ec49f047a12ac3e8826e90770ed423f84aa902f121c40b483982d205fa41bc169030120d612484df04dd1666302859884bf016c12f855b8a0e174c2ad4833820a20c6041806a905f092413747dd8fba154a416c7c70be907be0fe81ef00d520ae04181c500d520a61d083b4904f084410780b702da05ac3e14825893212aa18cc49104920c62039c07300e209d2267c303064501d615b8075056913362678479099904a62508220824f049c094871c904717ec2c8c5ef0b21208624882530421207e2be82c4903b089c386481b8712135a40cc2530e4d13be27785848ff30984131806a8b7b1fe42de48178932104425548158f9a0f222a1c1a70a8612aa409c5df0bf920462db85df0b25203e2d785fe901b070c081806a8a4713dc29145438bfa177c2a1480b83da01aa2d9c5f90b65150620881a70a820ef2404c423096d201e18183148a7f17e429f480583e2054c0c347d38fa616ca401c429096d1cbe397800690030c0c24584848fff18d43b1806a8ffb069c1dd85418a8216d62f785b48df31be431280068f7b1f8c395875109161d5c244875d0e9e12e425b841b0f791fee3e3852e8ff318142eb47f784a6132a2a3c5470c0a144a3fac05b058a140c2f9857c8fe70dcc25c47f18fa209da3f7c5f70bb11f863f685d68c071f8430145c18bde17022a8c4f70aa11fb630286028fd702d43a947e98b8217bc30447e7822e09da3f2c6090a9717bc2a5459d8c1217bc2ce47e3866a1d523f0c6050abd1f7e2fc85148fbb18142fa47db86ba12b23ecc5e30909142e02d84ef0a151f5e092813300d513ce2798594835f064c0d747d58fa209c23e9c5f90ac11f462b085f78bf217da3e7c4950742052c0b483b5078e1f362d887cb8c0a16f23e4c55f0f8f18142a347c58bde158a3e1c00100b6138c2f9850289cf000427384e48f83177c2db47bd8f7a1d522b3c4f70acd1efe2fc858e8f7b0d841b582ce8f77017c03082648f73000416284e50bda15fa1bcc2cd06f104b62a38210824704b4091806a88ef1bec383870105260c3a165c2cb000d0c660b48219041d0c4618884770631) (ReplayFast.packedGroup 6 0x258e244830506a6251c2564961881a21b425582f30bea0e7c2cc837b0641257e194802b021609f2436c40d03b621b24aec49506060a8405a86850425256e2bc854e92b308144abc15902b615724aac79d065e1e4a4a9c693014616ba4a8c67d129f028c2ee494d85c60b9423288b705711f9e0f187e69297087410f86d8922b16442da83bd076605042418205011e0c52276c03f0912101414984ab0bf617f42ba85910b6a14a415b82bb12120ef449d83b3122a009c14282f5029a120c187831506a613b248bc27d050208ec0e789169293094c42087e5117d251e2fd8591061d06fe0f181bf08c125161d188ca928709f414081f30ff103ce12080f304e1250605185c88a130e94284493f860e142249ec49f04621f6a079c0f3044524ee1d183b284a302c4128493989060f2249bc44509a523fe2bf83a509cd09662c1825911fe1fd249ac1d1049609ba499c57f0ade1fd41c082a2837f24b425584b304ee09bc24d849d06b2044c0df87f49227244c10245cb8b661efc14e814d1099105612984c8858b105416285ca92630c14187492f8c8e1d043fa492d83c2046c13b40f981f2088a495c68f1253028c2f3492786b2102c254491585c60ba422f4909874a2452473c8e712121fd2492c76d0e7218fc3fa492388620f12423c033108d248610786dd0421232608d84ea85ff0bcc17f875d007e232248ec033029a061247cc185026e060a128c25104211d2e47c874b080e160a276c0930f710fee20383fb07621614276830701260c52477c76311dd107e20f84b49233247448c42fd85fa0e7a48fc039022a034248dc4230856246a48ec41f084e246e3bb8005000d24663d3876f084200142d2491788ce22ec265425b83b6078c360425984b609642814915828a0ed2489c0a30df1244601c811b01a1243e05185de886b138c2738503086a15fa486c2430b01119617182e908c9242e2c182d786260b5c18a4909850e0a0c18a490782260904138487789c621da482c30506860c4a47ac4a101fa23d208fc525023d131e17482e7098d240e143828903ed2406250825511ff10ec264474b91f20ef414c85828a7714ec3a548fb8d5623ea47ec15704091d1e18a83030e8d23ee00285868e77090c45f453b8a761cea47cc3fb07460ed247bc43307f6118247ac257099523ce3f0846091e3073422848ef800a1722476c24310ad22b61ea83a10e111c5e38b88ac91d70f343b948af915e1c72474c0050b59239e01180210199239605784e691c7092c12684ea91c305e413b48df856e0ee446ec5b30ae5236e2c987c1077123662dd83b891af0f7c3cf48d58542124c2eb85db0b3215d419088bb0571234e40883b491a30cbc38e48cf86761c12466c32f0e09232e0a583b491930a4c15d48c7822e1a3a462c6e3000a1772461c5990a2523063c8814b0d9522fe250881e8b3b131c2ce8320917b071422746038942090c1378603103d22ee1bd82f3073d22e6197866c903f123421b84c88a77207c25c878b0a7619d245bc5750bb522d60b4873787420f22399c293109914ee39287330a761edc326877b050209f43fc81f300fe1cdc077889f81461792399c08f01321a5c44f85e48a771c343d0821d065e0cec3cb875d016a1cca112c0050df1016e02d85070a76147c0c880dd04490ea601f8184827f06341d4813e811b0c1c056808c9167076402281a68d8f1b1c3698421000a1572458c307062522be197871a915b00142e648ab8a7215ea40fc61709721c3440f86d50cea08f42c088a98abe1f1c45448a3881220aa40fc23d0cea1e2c30b88a30d2e045c04c881f10ad228e45185e4915321ac453c797114b0cbc3d048a380a2028c07748a1800214ec0c8489f81de0064102489d81be03aa44bc6cb065e1b3243bc5a7070521ce3e388408b03075c2c0484f84a6124410e88210dba083a40fc55f0ac61f1c28b886b10921e5c198875c8e9712e435c47478d5e1d0e19786b08e7712e437846dd82ca1b7239bc4b90e761a5c39b873f86761e8239dc4b90e191cde04c821d09721d74392803f0f420cbc3cb8497016a1b0c06687b70a261f1c2cc886b042617a411d816906f6136413f87af073e11ac226808503fd1cce01f86c28e5f02d43c7472b8d1a0cbc347471383161f0a36ec16110b91b0e066854710411a9614a83108d0b153c2bc83248cc3076c233465182c2050c0c0461b8296122c42746178432086c32a46138c2619ec113867e8c2708a411986be8c0b017c0ff45f98f0217ce19787828be3052c0c245ef8922083a2f6c1d507fa1fd22f5c6b3080a1ada2f4c497112d001e32480068bcf18f42f345e58c9a17922efc6130bbd177631085dc8b9b18a42e645c98c6a1cba2e1c6390b9116be32285c28b5b185c2d745a58c8216b22d0c6510b49161e30d85a08abb18742c342cf8c5e1572146c02f05190ab617682ac85530bb415442ab85da0aaa153c2e5054d0a9617282a485470b9415142a7850a0a9a152c28505490a8e14282a2800b001416740078e86001a2f3c737000d17963a380068bbf198400345dd8dba001a2e6c713000d172639980068b871cfc00345af8d0a001a2d6c73b000d16963a580068b431a9400345878d86001a2aec72b000d0a361468006858f0b1c003428b8516001a276c55d09d914862ae852089ff157427f42c58b5a)) (q (ReplayFast.packedGroup 6 0x8742a885390302060c0a6814503c2257a151c6d702d212544c7821d03c60a8c37d803f030614bc3e3845f04250ace489826e8547078c36b8169092a263c10e82250e1a262431186f70dfa0abc1ed8707080a0e8443d814d028a276412282b30a9a084c0b48495043a02b405a885d09c600e42b68183054621f24ecc6d702d212544c7821d0566153410a845f8e0a02d422f42b387b61c1c1d082250e1a10140f186d702d212544c7821d09e2149c29481830792119c159870493af207c21b88f293ab207c21b840511e5274e2cc888491bb0ecc46e82b49377089438683e107ba26ec38549d1893a12b24e7c7bf061d26fe21b89be91030a4c4404995843226524e6c5270b25272e1bd8974931f263c32d48cd919a1c0a4e4c4db104922b61f183d70df622b4384424d849609343fa49c787fa271a2f6c1d50bda1fd44e3c49b0955271621d84330fe9270e43f82b6938309c442280ce937f207c3f483ca937b0a8415c44f9891a10dc27c4865891e10dc43249bb880a1c1a4c9c82504921f52159c2b3132526e611a826e931b26341934225844a1c124dbc81f08fe0f12156c2ad06620aaa27dc4f509f6012a4dac303064126ce15a83c513631f2c2b849af89060f124d6c7cb078926ae0eb826c82f70e840bd49a986f6134a4d3c40908c1269605a821d0fbe0614087852f04fa1f1c11d886a8b7b16f41e2417b8b36167c2d985110a4e0ee415b817b0791268e09589a183f20a0223bc2130a8e0332213c30306260c841dac7bf0b35089611286bf084e1c1c1978703066a1c0419d86fb133e22b438483d70d3e052c1da85b9097213cc1a88476933f0fe425b42258dfe12e41b58361044a12da4cec4f30a9d266e1d9898b90220c3a456c2a109260c0c4c483a1052621441d985b10b7216642bb8325056e03044c543b5931220ac1da88ad0df5089620e8224933316ec29c83a8932f0cd4380458f822e0c4c2c780ca88ef0c0c186898908ed26560f1824910c620d24c9c33b0df526461508702931f0cf438248c38646230c065498993121c122cec2a10b3926362bc85c493170cf432d498992f61c0424587070912109c38649878ac609b2213c4b9096e0d84213498587ee12da4c0c03f0fbf06143ef80ce92ff087c0f183a892eb25d426944278dfe106c213822492fb1f140c1485f90be09da4bdc3350e09256e36b849f0de1244e115891290df122404c835d10de24f2139c1dd081a09cc3e884aa910f11f418183070792138c2b682a285ff21ac4ad85e8820302643d081010f66221c35c83e307ae0f743ae87af0f520bfc22ac29309160e8424982a110a2201c2c685930f9614441e284550569221e44387a907b61d741e787af0f420cbc3cb8493054225ec289859912fe22124bdc797110e1ea41ed875d01322602443c1010f661e8404c87790e8a192c245897b0f5e0f543ae829312fa16e4443859709ee0cbc3cb89819302260e10e86f0930300fc066897f816a1bc2443c2930916026418883150e660d54241814d110d25f604c84f3100e0bfa4bdc3ab02ee04043d083c306760f924afc85d0425221e1d9814507f504063d0809907a60f841ef83d90f5e1ae43ae87a9007e0a4c378849502d2087408080cd016a0bfe197879682030e8424585130a2a14643e585b309e214441e383b303060bfc21783f9110d00ae4af8101005525e60b4884107962586293854c928b00cc04b80d08807100c4a2491786120c2c3dc437f864a0c9c18584e70afe0dfc27540b3816602bc3e148d58296076c204887a9177052c44ec8390df321cc297459d892a1674241884112b60c822cec49502d20864179c3c9052b171c0dfc55110810526385865b0e0206fc37a81490e1e0a541fc840d080a1afc3838159040a0f0400d86f8852b126446786fb007e0a5438383cf0e121c14179845f865e1c0a179c48d086e0c0c15088d50b3a22ec22f4295893212241498705122a0cbc2ed86090e06123c48b41498e02196c38581bf0dea233c37d803f0dfa1bdc3118705065e1c0c18189790e0e0f3c384849311aa227435f840d03b60bcc230847f093a10e414a85510a721b5c10e8148913b1bfc312894285e71c141978703060600fc46a82a10926122419787030dfe18944a186bf03b6258411c84670cfe0bcc140827d073e1fe4131838700fe22724bcc03f09120a4c18186ff0c4a1b5c10e80b512da023c04c867f01de0a0413e807f0ff125de3f0845e8bfb1bfc312896f12861afa0dfc701037e1c12276c82504bf1fbc23041bf9226078c10f86fd0dee188c0df870707b60f3c37d8709007e13b423c847f093212741978703052a159c29c825e852b0a8401f857b0b46171c15b82b9110a0f241e28295051e0bdc05780b302c610d2276c03f03c6087c24486fd0dee188c36b8169030614c427885f70aca12b42558927125a09bc1a983fd0b06091c1228502837f244c10f84890dfa1bdc311840506761bec276829308fe0ecc2dd87c10b66159c2fe85d9037d244e11a82370d7e19fc48981570df125d621783c492e725bc20886518f8217f425541d989561fbc22f4149807e12540b488370ca2084c0c1814903b221724b8c1f5050125be20888ca92db0c542c780cc92d70a4c4b4c3b309060c3a4b3c22301161486110822307da0374290858492cb087c04c81171091) (ReplayFast.packedGroup 6 0xe3c3c5806b020207e434b812104fd263624a82a1016a26341e249d985de0b324c2c0650c9a1354227c985089d25a625885fb0b2216d44b44975829209ec4ed828087230f7433783e30cc60f841eb86730ce225d433683a1066a0cbc334866b10a20e44202867492eb023c4c74801891620021c8c2a109260c0c149848b0742214418a83f90b1a12d43e5839312e90b361f083dd029212dc25c828104f60b841cd81030ff2268c166822508590b3617082cd07ee0ddc269832b0721275626a84d3021a0e424e8c2310d0126ee38a821b0dbd24e62028651106112ce49c8324895f12cc23984ae887f1034412424b891a092c21f84c8932f12644ea498f840a05542ef498991fe179a4bdc5c311ff028c47f4961859a0dda49ec487080a13b2048c48701211656244809906ba1654189493b8bba254447fc155040923a61a884b8919f08d440b48938912224a466c71903ba1b22048c405012220c2456c72704361bca44cc71d04361ba243cc26108921352418c487080a20a2283c4050932141a417c4891279141e254848d0a0d0bbe17882ef09a5041603587f904fe041426b451f87be1c8a283c4370bea1f2c44c421784a6085a06ec5070a3e1fd406e84a304450e1e1c384d6905b08ac420882d09591c2e1ae880e8dff1efc2d9884c8dfb123c3c746fb8d1223a2301c4df0c051bde10d883481ff03fc41846f5845a088a34fc84110d619c2312c49b080212aa311c3150bfb120c1d9455b874623fa28cc879102d12ee1ab89d0889b113413084d488330dd421084ba84bb06cc0d5841903250486095812100d509661c484d2844b0f8c1eb81f11286054c102827b008209840ba818683a71374417407780ee1a7c38283dd13761c1c1978703115a265a0a4c1f903da1fe413e82eb09ad047e0978280812316dc4124077931e1b5c10e88cf0e1223341e983d5079e1c2c37d8707007e1c1408f893b0af601dc0a4809108ba27620a4c0b50a5e14dc3e3851b13b9024603b80f1044a1c34467870907a61c2c08f84db0e1e052437a8705131e0f5437d803f079e1c1c36b821d0dfe18940c2814b0d7e250c40981330ff209ea03bc2250e1a233c38483d30e16047c26d870f02921bd4382898f07aa1bec01f83cf0e0e233436b821d0dfe189431186fd00ee144c28c87c709e221ac11d855b030a052c35f894304f604944094077919e1c241e787071312089438683d30e16101449d85bb121217842d1811f09b61c3c0a486f5131e23341ea86fb007e1b5c05a8497043a188c37b86fd019a033c047810f0bfa120c191837b00ee1534278825903ca074c0484259931e233c38483d50df600fc36b821d04b101de05a8497043a21ac109823b0ab6059426c825d085e01dc231493b844a1c34467870907a61c2c08f84db131e23341ea86fb007e1b5c05a821d0c461bf427b85510a72277c066886b011e156c12cc1850282081208fc98f119a233c38483d50df600fc1e9870b0dae02d424b8149043a188c37b86fd12c20bdc12c84f70aa2277c08f4259919e1c241ea86fb07a61c2c4b082f705ea089438683cf0e0e263c46686d7016a262431186f70dfa168c2dd86010c1e27844bd8405092e0ecc49d847f090612a419183430b0609644f1c5a7070927862dd85a302921bd438282250e1a233c38483d30e160f3c3838405131e233436b80b5092e262437f862501e225ec1de83b30296120c35f832310260e0413d82810e1e276e13087d692f7233c38483cf0e0e0f5437d897b0e09258638288cf0e120f4c38583cf0e0e0f5437d898f119a00fc36b821d13b607944b089df0af627624efc0b509ee15444eec0cf01ea21aa4edc705044a1c34467870907a61c2c1e78707080a0f5437d898f007e25ec159496182921c144678709079e1c1c1ea86fb131e233401f86d7016a125c31186f70dfa258428889d9857625ee149899692c308742a68519023f084c06680cf02ca0584048c091012e047a3e1c16502c21f0a467c8cf0dae263c10e81690df623344aec495016a0a844ae83250906084c4b083c892bb12542d18551042505264c786d7043a0894386814909c21c14385897b0e020cec19786fb0e060f4c384816912b926460e5817292d710040a287b892bf125405a82a1110923ce47984c8916f181c43ec5b3076521ee0c187fb04290a8e06682478126026c2714149931e1b5c10e82250e1a262431186f70dfa0a8c38483d5079e0f4c37d87070e1600fc20281e3029209141238705066a1c0414982b305ea0bdc281887b09ee14e40c188f9123a082c2718093019921ee14985970b7625ac49d86dd86a61fd2159c467116e0aea0a4c2a30e120f4c38581e3044a1c341e78707080a263c1ea86fb007e1b5c10e86f70dfa21ec0c1891d056615842b185650f7e16cc28b852908ce0bdc38286dd132e0894386870b080a263c01f86d7043a02f44c4830d12d6033c1a8810f02910ace4c782a30e120f4c38586d703c6087411282b30e1921ee151870907a61c2c0f182250e1a263c36b821d0a66158c15942a3931e1b5c10e849502d20a8c38583df07b21bec383887b10fa1544107487d85461c2c1ef86fb07b21c1c1d086d702d212542e383c90542233243dc3a1131e00fc36b8169092a1bdc37e823b04921c3c22f85c7078e0f2421784d913220e24382445f848a))) (q (q (ReplayFast.packedGroup 6 0x27fc3bb833507ba1d8c3b7840510ca1f344004001800214ac0a8406980d21aaa4ffc9ff0ee5280e3b3832f0ed52806150832093ff01a41eb86aa93fb102c25740ed8146014407649fb83c609ba475c7c304251b8e0e781b285e3103425542ed81420812034c76b065e1d9c19d833d0e9e199c0bb82ed00d20bc437181730e7623aa425c48b1095208e2448293080a0c3c3bfc82309510bbe177877e8eef1ddc1f086e30d561ddc1e983df0ee61d3c3b5833d065e199c39d876693f308d44b749f782d208324fac5b3100120561d082a1102a20024f9c3350ec527c608b887483a7074c3e88824902f08d44dc87d1102d27be24484870f0925464a887b509ba1c8a4f3c73b0eb5254627084db0e4d11460e28450927b10dc49e494f8d62078c3cf48b1880a0ef22f7c333067e07b2170c4b705c212e22e5c2530bdd0b7e04d85ca83fb024c458410d86de12e2074c0e1021a03a410185dd02ae00640aa86e9025e03bc073836301be019c02f810703fe09e2086c951040903a6074812f0dd103a64b880e903fa0a02074c2810dc61884074894f03de09f4083810d01d6005c02982df13cd150e24384110296150a4f3c39f0dd103a631086e301d207bc14040e9929e03a4083827c929f1884371894f0dd20db409789ef03de07d40fe89e704f927be08f86e893db00e406749eb850209f40fe87f893cf041c10280e70032014a4f2c411052625a20fdc1fb0501278625c84b708320d9c20b88c493bb105c25b45258f560924375411d8a4a04724e2c5470421261e2998986932f23fc2f2493390aa20aa443c23b09ad0bce1d0849102d20bca10ac0cf0a8e085222fc169092a00fc22f81be8c73124c31c43fb89c20fea143c287110d17b614289328b1f02642c7459d84321672139c23504e5141e26d8506811b024c04643fb83ce17b21d7c3af07f5221e241888692670b9c499443585d210d2490c21d1241163e244858e820b0bbc0824969891225a248ac48b12291d2e245874a905b0864416464d85061932311c48b0c45264e17489c492f313744c947c3804a1f0a059c023016525ce24a8978911f0b9c447427389c209ca4b7c48712e513b626d84ec927b136c49e4939890e24e2283c4870a0d245e1438916925f1dd4497409189b602424b1c4db132d2506243896e925b12744b149278912249a491c21f1259244610f89108e7708744914625890e189210bc491042d030e05e80c28d8f137c39d42ad855a1b1a052c0a51281246e04f890e855b107448d402f805e0ab2155c02f0555274e43589cf8aa2143a2c7c35d0b1d0f261d0848b06060a8414983c9139b273418a49bb8a7205fa4d7c9cf0ae518e615085b10b72166431c8577064a10c415a82f5122d26763e5873692eb107425b482d893e08f4416492382d22572456c99d10d521f62b1827490d323fc2d047e7843e1f9a31cc2a10b321f2c4d783248c6b0a4c18a42bd857a0ca2154c41b096d07b601782a881870f8406483e3137622b431a83d70c720f740f68899091a0cbc4f088650542030c19a89da8187122c14980c2900f0e84434464d85220a5c3dc45c587420a4c245895f0c9a0ee21c8c29309160ee2166c3350cd9030e2df85c50f7e15e440380c3110903261f0887d019219243bb87b3059a032431a839090fb21f406483e10f3d21f6064839107ba0f8c49183e107ae0cbc32487770eb61e9c19a87ad0f2a1bbc11284870f120e844af86d30526166c208887c92470e4406483e10c6b1c8c10d86ee81930e441ee863503da18d41c889dd0c6a0e444f280c88ffb138438e40c987c60e441eb8635019210144dd89e113b6248c31cc72104361bb231ac0c907ae0e441f189e7080a1ff419a832f13a618d44ba87730ec6248c3b346358c8a18d4491863893a71d3c3178974924720042498455054216c406189d28ffb279c3aa83d70ed61ba43ce863d044a1b3403b87fd0d1e268c4f547fd8472125431d87690e6a1014243849f13da1ff43c7832b0f060a4c1ae89688ffb127c11c83a1092a101424380b5054227bc258835f090a27c43fe892307ea245a3fec297029e011c46e845d0ff927c61d0849502d606340a383c90a0a16fa242c3250af212121fac431031e0fd2491c5c1124614324f7c2a1093e0e8424a8405090e17d42fd87cb03ee16d41e483c510620ecc0b58431029e0a4448b49ed874218ec3b48735080a121c25589390bea17ec0a3814f0f9607dc2da880107661e0c148832b0f1e0a84491c923122d27ae3fc814904f527a6140827b04c204824f3c3dd0c821dbc0a4828104f609843eb879a93870c0c1ae809910e103261ee80c90c821dbc3d482cd07ba03241c881ed8e3e086c37540c987ae0e441f181ed137627744f089e70e421b6424982a1016a1c7419a89db0526115444280c91385279e1eb89dd13c2086c376893b071e1b944f2c3351131278638d821b0dcd2776197889893b71b9410d8718889f135c26981cd089d2586164896093b32004442864d8af216e20f6c39103da276c326877b0ff2268c34b810113b1276e22983dd05de0b3425c84b7005200b41708805085a0fdc26983930c7926a61e28327085e26a21c7c09908a907b61c883e3071e07b413d49d98f16261619a87a0871f114c1eb898505de135c26a837b085e27643ae87af0de20e844c687970656) (ReplayFast.packedGroup 6 0x1ba410688270cda087c31d863d0ed2122426e8499147a038449585e700a201dc115805b0ba612ac1a883f901da03bc0d881b3038203fa019c4bf04d20c3410688270cda087c01987a10912137424c80770456294c48681d7102d294e25f8269061a00cc3d080770456209c336821f041a28f4070849909ba122439a863b0ed21ba4529805b843e17d402d87c702c2172a529c5d309560d641a98a530abe1f1c2a980f981f22082529c22b09ba087c0bb87350c761da41378907126a248c4a787f508020fc61ec879a80b708ac24c84dd043e17d430087c70aa61fb42b38821049e0944094822311121324491808b07e20d1c02d4817902e15843cd85f70956103450b4a43840a227e44f869694770f6437543d1813628ea019ca430066083444c83d111af1c1425083e10f3e137c476855f0fda207c51a43d18d62045c37483d10d9a08cc0eb826d022e02642b185170abe1f1c39a87691222251449043d18d62026408b83e707a2160626f88090f3d0f9e404894e87a309d42b1851710921d541e888d68067290c347820d13121ac410f8032841b092437440338d62290c413820d03ae1ba401984df0f3e227414dc3d30f3900ce37486b103ae1a3c31d87350ed2129c019810f0236044c0be87050a761284113858106a20d9c1ba855f0ac2280c3e385530fda1efc1f3824f109e088c26583110a160d1c14d858494a314bc29887c705be2482019c7350ed209d42af85630f8e14cc0c2803900662482527c3310ea908361e386cc82fb026c04980c7017e1f0c10687fb02f90f4626f83190f3a1cd43b482750abe15842b187c70a660ea43aa83d10f360b7c0c2803912412936061869c94971bbc4f0867c90fb145c43e4a498146001a523c0a30b0d2916102855d82aa054c2ae44e58f7e11ce23984e480e701cc0674a43904e19b24c7c91b131d29061248658947f10ac38b4a3d89ba1a3c46387d586ba1f5251dc03301a1209e41387a29473027c1024a3782b6081251ac3d70f3926de21b87cb0fda26da413c2ef01c501d6242809d0a9215cc05c8075104d0bbe17785e6946727743cf4a3185de1772517c2ef0b8528b620489d6935f121c26e821903c610140e943198432092418c43c792560ef606a820486330f1c18c43b7876e11d41de490d944a243438646bf8daa08ac35f42b5852626bc15a47e5814223f21e3c3c71081133625085cb0fca132a1e3c54b0c1215342938169078e207a18cc249086e13343078551063128ae0b485ca944f128403b4a21829a28824b9c15b0b5d038e19c80e286e30d941b8429582d2201a071ca270dd21ac438e87830d1e0ccc19f878f0eaa25cc071848b0f360a545144973843209244b940e38dd2092419f878306661e3c18187550d62086414a879d079e0f4c3cd894f05261c14250822904de157c2b085530f7e088c18a80e3061d0a5619f875506661e3c10c824902d228ac3cd8295100d28ae10c8a1712921c123eac489046e1f542e94a278672289c38e4a29879e1e72513c33f0eaa0ccc3c786e90d6208641248a2712e7137c3cf83d30f3a167415084c112e5289e19f87550dd21ac410c82490f06027c51382050abe15840a085e70f8e16cc420815702b61e74366879b07a6228c3cf4a27813e081438285e70b02055c3664a2583ae26e2511c15b0bcd288614e83b88daf1b3c14986c4899f092412186d6864f133c19382a10ea1287e3cb84990f2e1abc3c987910d960e844b74a1d83c6180a02fc935008609c402f827694370e844a049b193620ada044c30b01120c924e6c303052627344324a1982aa179a261c0a10bcd0f1e23f84c3078d259e2458966942f0f643cf498b87420a4c4c583b8942b1e7c4a7860292cf0a4c0bd48e386721e0208cc26f04e2078408e407180e20472088c0df020e039a06ac1570bcd017e0f088e28087044408c84ea8047008c01388850c6d005602f810301aa005402140f981f2259a509c78d091e1e02508c75f091e1d4a507c0050bbd28363da848f0f291bf637e87a294171edc2478796848b09140ea826e941300142d2447d8d9a1074501447188fa11ec23883b310220c5a12fc25f0955034e069848d09221bb2040c0810922123c3734a078cee123c33549439286123424787928897112c1e6437186e2280a502c0050b85280e00285e693ff00142d74259888e096223cc47908e2138428e486190c21d7a4f9c79b10021e724f5c8090d8927a63ae88030d89250e3d884930f31232e270879e90271e743fcc4950dd11f3624987808eef0cc419d87f887db1ddc3e642c587da0b12405c68d09261a4a3fcc79d0faf124c3c74777892a1dda3e6c6ed092e1e4a3bdc6ef092a1eb23bbc4930dcd01a6034880a8ee701a44f4476f80d227aa07fc06901fd08960348224829301a40a4412180d204823b5c0691285001603480048ecf01a4409408380d2020a3b1c0690ff107ae03481ea83df01a40f7434d80d21f5a035c06900d5048e034812281bf039c077834d01bd1d3e37884970f2d1aae23d84710812232a344c855077110a63c884290d9515a62b4858882a30f843d640698ed627cc03483d70ee6280c0a8876a8ccf257c2d1855110d5054619e866702a21dec034877707ba0f8c3b7874f071e0434344452b8a5a238a177c15505d9054603482ef0ed60cbc3b383e30e9e)) (q (ReplayFast.packedGroup 6 0xcc04583cf067a19cc32c82a30ce1022e019805b067a022a151c4df0631022e01986730c22197c33286630cb219bc26f8a410cb6022c114810d0ca502fe39d87ae80b700cc02d80bf114e0f9c33a86b906761d74378873b07a61eba05fc05b006602fc19d80330d4e126426e83d30d6a0f6419786b30d5e0a4c46788b1099902fe02d83d300660cec02d83d9017d092e29c81d7108e03e62b384f70a72248c47c850301660a8a05fc0f900b600cc229832f017d07f64d888b4817f02fc3d287570f2205f639d86ea817f244c26e817d0eb21d3436f87290c5a02fa0bec1fd0606126426e848904e600fc149892d02fa190c3b8873d0dda02d41dd896d081e1004049809b0afe156c2738161028a060429c850e82fb13742448293007e0c0c24c873b05421b8436d8967056e22142b8857b0ae61fb42b382df0a12092c0be41fd89ba1e4c3b286e70c6e1cc405f417d924602ca08cc0a30b8503e602d83d900b60f4c02d83df099e00cc197833d04e619c432c866f0cc619ac15082f2818b044c464405b8232016c1f7805b04e6295435c80f9099e1bc43d981e3018a22a413a40c580b61ecc35c848b04e6295407c84cf0de202f40f187790e8a192c186810f0226046c21d85490a9a153c2a587bf0b6613c4304891d018a051403b853b094224041a88503048e138c183893f075a0c5a062c1e3123a046c089848b02fa06140bf80c502ca1f0c281830703fa14041a2874a88771de43a28077109e294448e4435852625fc37f853087df0f3c3d441718abe1f1c17b8920823b0cec3ae40f980b60f9c33a408b8942078c139826f0abe15842b287c70aa61fb42d9852911ee172c12788210442088c26484cb02c223d41a3808b01f2101c204853c81f320ac233814d05ee0bd421a405b8232295407c86b702e2244c1e186ef079e09cc12487d50e821dd4323849909121e9c1dd8883081e100403b805b023a12b42af8353126a248c483892e8777092424c848904e612ac4bc81d30bea17ec089811b03a21f1c3f685b50a16248426485d5053a053422083ef077505c61f38672823b12643e385530fda093c11184c911120d1c2be40f98232295408e80f91226133c1e782730faa19e424c84890bd612ac300856704de0774162413b844204ec0b840f9893229540f1843f14aa047408c84cf122603e211bc93312fd03e624c823703c61224139826f0abe15843e385530bee249c41284ad080a0d4c1e7873901f21baa1f4c3cf0dd504761f488d881ef12642fa86010fda159c264888904de09c421d80f703ce04721f4c4890232295413984cf07ce244c0f1826f0ac217dc41284051219091601f8182837f12644938249091220d41228271095a271c0f381130db902fe1248499091209cc431893504e2248c08980bf10e617d441284ad06b21fd41f484c9037e183a05fc48906a60c1425685f50f8e27dc05f8892887f131c3f0846481f303e403b411994aa046435c87b30f5e0c64378411994aa122424c81190d3a1adc35a8249103e181c2fb843f0fb6133633c82c5841a291c102411994aa12241398a390eea1d043d686ef049205a408c83ab00ee172c41685490f8e0d641a985550bee157c5128913093208841628824823309cc12487ad02321f540b487410eea191c24c84890f4e27e41d080770b9620b402d85490f8e0d641a98555127e157c4898499104a03cc290411982d209243ba8647091209cc03b84cd0b9620b43e3835d0abe244c49a827101ee046251cc499091209cc0f18a570dda28e4338823714b21e9452e86d1046a10340e94a5d82b2296e4a9820494b3244c4d74a3983c612642448913135e20d40e987a50ac210342fb86d10fb6056451c869294af244c51aca1d00ed1f5608b87d493f31e9c1d089f88fcf259442287e6846f08dc3f387d18fa21f6a295c52b02dd23661f386548023011c0a7803500222362139c269146a09ca52ac4dd09be1eca529c489080a0a4c25585fb0b2216d43114a3d84d228d610f821b149927d61b080048c2f0a4c1d085550b6627d4110458186d612d2139c58109be0f9c30b83e10ce5010e20282930fb60d7411b85fb0ca216442da83b309060e9418b809d012a0004273804304e516060198581067a28d22fec5fd062d28d61eb861693eb20040ce83b891630c0c458458187ce16024dfc3e30ea5233e46784110bf616d4400460d934e10244fa85d88b0328d42c080330cb219c41f1866307c219cc197866b05421834250865a8c1b207c4df860d041215e44424a3587ce185e30b8658934f07744d348b189120d744a387da8ca3122414984050ca222c2514c40f111d10fe11a843e8fb7122411b87da942f0c0c500492986a612b2486c3cf0cdd235e1ec866e913310144004857881a205e21b84ec8c7b19e40aa85ac8b0329041f3c33d006508362ae869b02ae161a0e0c2930f3500ce01986b1097e09a441381c104d219b444c81951312184c03b83e10f3e07743018a34838312fc13480330d621b34413866d078e030c26788d681ff046c2814033806603fc0a5879b0382137c50b41c1806603fc0a5879b0dd2285c18c8a2881ff1b3407f87a10b0200cc0a0820501fe1e8436684bf04d21ba410688270cda01dc494821f02ee1a3c1f3822910ae27c42b1878f0a2e259452740ff8d9a12fc13480330282) (ReplayFast.packedGroup 6 0x1ab43c48487080a087c0f186e5107a1c02145c4bf142600cc506401d803a0a2a166c3a1139e2102071c407059a038c19c84bf04d21ab41eb83450f0d009624384dd091a009221fc4df1459038e1668177080e09a421f80e3091e0ccc471443f867a0b3221ac48707420ee42db84ac868b123419e8826859b101c10dc2cd0cd104ee20783b2818b03143e385530a5a04ea038c21b138a01c2019c033097e010c246848f068a0ebe3ce83d70d610d1619786af07ae250a069c24701ed00ce069803301ff124437440d3880e03fc22984bf0086124406983d5068a1b7a11bc14b046d0c5604c829312ca10d428a8145029a1efc2d983150c460c141d740ff8086124425f80d301fe0f5c34e40ff84d2101c021849101fe12fc06986f109be078c2678077045609bc2b085f708f20fa221dc3dd0f49101e021848f080e0cf4199878e880f010c25f88b9140d04ee250813b0b95100614c84070bf9025e10e845e8023025c00843ff891627321fac49310290ace1ff82b287cf125c4e94011852e004215ac48b05690f26245898a83a713740e94381890e20ea013c0270bd90c9e249832686e30a242ad401582160052159c4a307e90a562458a2084e7125c14a416f845227c209bc493079103fe4a58a4c815b124c50b40758926201a039c36906e101c608b80990195016e40f83a1116d008601080708087016c1ee804300ea01cc3d2407587ae016a039c0430066016c13984bf065e0f8c3c88757067a19bc37585250ccd010e02d804300ea0f84039407587ae0f8c3ac40738066016c03a848b0066016c13983d7065e1dc4321873d0f5a1e4c26f83030dda092405a8077094220844e982ff0a92153c3e3854b074a0e043df851b0abe18244258901048e03dc039850280eb0f5c19e86708087010c02d807507c200cc197848b00b609cc05689bf06060e841f186df144e09244e940ad80b609cc01980ff0f2a137c05640ff81fe02d44af85a30aa2208403b40ff89161bbc49d8099139902b63ca84370c1a1b2c1f784b70972170c20e89f480eb0e8424580330086016c13983e3065e02b419e86110cbe199432c866b0cc62024520898f06060a4c15080770cae194c30984a10c2e01d42f140ad806603fc26f80ac81ff00cc02d804307c603fc0b7803300b60a8409b8249015a26dc2d88243896e079e1fc880082df0cf433141379462196207fca2f0cd5010e02183e100b503de08980fe804b10dc2028499104a024449e81d90bea079c0ea82e30f961fb444d84c9004a04dc124852a818f14b40b7404394aa016c1398043018e1ecc3d3807704861f5407b86951492291207bc0f7037f0f5c3d640f78066233c19d875a818f010c02d8a5504e601dc06387a9122603dc1eb87a481ef1db439c863f0d8e183c30385670bee06fc37540c780b62954139848b075a0acc24580770486128402d82730066244c04585f50c0217ec3f685670aea1324137827108b6031c19d80f6818f0a4c52980c705750eb603b84a1086e1b1c30786070c16159c2fb852911da269c04586d505e7054c52142b387ae1eba07bc3d70eb1010e52a803300ee010c056c33d0ce5010e0198043067a19ba021c033067a122c12184a100b605dc13980330cea184432f8665015a244c2fa80f706761fb43318901008502b633a808b9226147202dc0ad07b202b4045805b04e600cc03b86b702e20f3c35a860303ba200c34d40ad811600cc02d810d0cf202b419d86a70d6609cc19786af0526122c08b80990e8e165c27b80cb016a1a720bcc81f0fd22192056c8d9011700cc19d808b0066016c13980ad02c305c41ec83cf02c21d6451a875a82e3200c086861282c30f3c03b880302c2043434a8a1d0d250586121811712ca0eb428b84df0ac626ac36940ad811600cc02d80ad02e201dc0b0822713d505860b089eb00ee05e436f4275800a0b3a0bcc1d713e20cbc3a941718066016c139807702e208a4086840082e301dc0b882f3048605e40868275101219ea13ac03f03ae17c429787c7065e21ac34641718dd6114c5258293013225940b8851508461efc42c84bc82e30a4c04c89650a2a1efc2d9884b109a0cbc46040ad8066016c0b880ad00ee08a40b0c10d0d0d02b63ad81e309be1d5c3168729011609cc36f82490dee157c2b187c70aa61fb4299891d00ee128412885cb1042132c435822302c202b41a3887682e3022c02d8033068a00cc02d81710f4e09d403b8229021a1a4213ac1e3006609cc37b855f0f8e01dc41080b5065e1e420b8c03300b605c413a807704520f9a13ac2930916092401f80bd0066016c2538273061a137c0f1894d00ee1284114840106de14ec25e810f07f209d411b82b30abe053417b87c71206213a200c61305470fbc25c82a3096d0fbe1b5842b097905c6019827302e201dc0bc83e7821a1a520bcc249022e02644b285130a2a145c3e387bf0b66158c2e5873302f209b21d6c965108a23b20b8c293049200fc13984df03c609bc4a685610ac60b7c2ba82bb056e0a140b843458dde137c1d6807704520d121ddc42b11890eb63f38345821a19f218cc3c307c9022e1f3808a862f075c45d42f3896e12e4170841706c22822045c08b07b2016c04588090cae198c139866f09160a4c32c82f307a619c2179c3a103ae052c3448838854710741b086fa8117)))) (q (q (q (ReplayFast.packedGroup 6 0x10d211fc97b0d5d04f61a380fb07e604f41c285a7048e242a0d2c27104de044c0d241eb891200342af85f504de241c0d241af86da0bf20d2c3ad05360fea006c00d004a1c3c11e86f282871c1411e86e8801b003411d84d500ee08f437483870285058e4b286de82870b840a1400d801a1bc4006823d0e1905361828312828712dc1fb88c4827f050c0b1813e81f31d9423240f792ce28ea036c6ef07c21a72027ca1b029626ec2dd400d804a01dc11e86f300ee08f4120823f0476003427084d706f6135437086e90c42187c21e86ef070e0e2c1f083df088e1124222869d0dbe1bb403588c5007e0a84056806d05a2167c0a685110571003603b823b047e090411e86e91036135c26a838706f60e2c217849f0456122451e86e10db6187c373830310de19f40d2869d001a1af402786ef03c6097c20583fd080a1bac19d83cf0dbe1bb401f80ad01ee03e42d1404f8c42112422281eb00d623140278425035d0036115849f034a1a74181886f0c3e1b6c3708a3d0912075c12586ef081a12ac00687f08497187c36d86e1147a0f7c22386df0dda00fc056824b0b4506961f083dd07ae1bbc37583e30dda219c36f85f50b3202b207cc09b01f103de1d782fb0fe90036244849f045612ac2fd85910c02151408d80f709fa0ec40d2845f00190ec624f8489031e063412383b088cf101c34344658e6218dc3fa445f86b20b64187445b8f460cbc3cc400d834a068c006804a887f21a434c443d90361b9a21ac9890d61107e1ee87aa87730f8435743b185f60b5c3fa43af92222114491429b89120a6a1d6c35913f90a6e24e892885170634094428582f20dc41dc896b0765074e35f8235103906fe1b0841e82f30d4c498405f841e08440b6816b10b9010e18b86cc804b00941988025066e017c3c184bf0dfa010a0b8c49910cd017e19d8024806700fc0b8402580660cac01283dd004a0f8402f4161863612e202fc033066a1e7c0128033066a133c03b8755066a0f5c25083ad0f36017c0a98205014e170c0bc85ae80bf12843cd86cd03ba10fc3ce4033804a0f74012805f07c200ca071c8ff0b9100ce3c18033008612340df405f804a133c25f832f07ae0ebc4a180430f021e143c3807709420d1426f8178804b0094195805f02c2038a0b8c227076105863c18043091a0a6a071c02500be0cac0e9405f865e009601280e300be01dc0b086b10d5e123c021816f866a1ab20b0c28507b2087c0b0833505160f3c0b88a1d0f0d017e267802501c601dc0b787e302de10d402f86b1043e00fc3f988c70f361a3c11483b110121b3202fc4350d6210d40b7821f007e017c21e8141129e0614297878f088304b4374443d861a075202fc03f043e0eb4463894f00be1cbc3744435866a05ba203c68d0cfa1cec349416f817a0ebc0b78340875f12fc50880430ea105be25f816f09be0a2c22d80430d5a1e1410f803f10121b2411383b1022e0eba1d8c1d7130e17c2145c28b00861e220b7c4bf02de116c02186ad0f0200fc08686ad043e1a2c08b8229138202d4372416f8516010c35687810f1205bc1d7c10d0d1505be0f1816f0dc90eb626f879e86bf0f84377434587c21e2217dc353060a224a0a6c4f50b120bea012c0250f4200940a682d5866a1e2a0a6c4bf00860cbc5054025804a0f740a64283814e179a0a6c14d004a038c1418076850b1ac41e7824885071ac41e7821f04561e741ec8a1484931d543c786e90e761e720fec3a70789053619a802500ee08ac1ee81fd0d5a1b940a683d90f1107f61ec8406829b26541e787868117157c138405f90fa033a012c0250f420cd40454025804a017c04541458b32280202fc3350f350096489805f0116009419a83ae804b0cd4012879f07c21ac202fc05f01160cd403a89af0dd101d63ce83d30f3d017e071821f090e126426e808b091a0cac02f87290c5a1b7c3a98249016a27dc2a487c70a9617dc2af86090956189449189351452222202fc0e3007e137424c83a1091a0f0c0bb848700ea051402f81fd143e1b9c346814d012e050430084ab0b8601dc1fc80510dc620fa0fec73b02f70cd4374414d807e087c37382490df220da0a2c03f050a0a0c0fe86da80eb0ba41738765131a1b8202fc05f091a126426e81450e76187c03a4145822e123410f84dd0dce09240b482710abe1f1c107405f822e00fc10f84dd028a1b8436d861f00be1b9a0a2c249106e1f141384075854205140a6821f090e045c03a84ab0c4a12ec1d8840f0afe245c0bd84e7015e0c9203ac5f50c021f2c2b388e100e90a462438291081e0b5446e424d86860c24190405f854200fc1d0821f09ba045c42f81d103c2017c1ab835f049a144c2978945019e06040b180b2849b123426e87cb0fda0f1421e888f049a222202fc117007e087c243849909ba10d42e982970bea18043e5856709ee01d402f80cf02c6239207fc15303a9022e04580ff0116010c3c141d5814a08120e9c78300661e7a045c34507c2022a062c48708221462045c34501160cbc145408b94aa05dc0718269008618cc3b0878b0f0a1e2424c8487080a1b944ed8249122601dc1d6808b03a625e42fa81d501890d160718345097e110422dc3d3065e250a220c0e3068a010c3a886ad0dca0cbc3c0873b07a61e1a1a2c345080f00cc02184910ddd0d1652a878b0f0a) (ReplayFast.packedGroup 6 0x1e6a05fc789066a1e7a04bc23b110e13541bd842f131900d635683350d61003605185a0800328f401a800d000201dc1138229027a1a3a021c34b089d00d6006800109720d9c08684b705c201dc113847c801b00d402187b30c961d143bc8001001a1bc40e9807704520bcc35c88a50f2e1d3c05a886b0a9a153c278851b012e1cfc3ae4097807e034c0674071852625b2021c3e1017e00d64898001804a000401a821f0d760f841f187b50ebe21a434c83d701321ec41ee87ab08aa116a01ac001004a1e8c000802500861ed401a86bb00e21edc086869901ee14d2038c001004a010c3da80350d760cbc3cc800d0246157c379800d025900d60008025065e1e6402187b5006a1edc08683dd07c60f5c34c87ab0ebe0e3c3d840358002009402187b50e921df432782690912254401a83d706761ec43af83dd11321eaa021c02500021e8c01280010de60f7c3af83e10d760cbc3cc873b07a61ec201ac00d0b7616d42b385fb0349000651e8043006a000403883d507ae0372038c3d30087000401a80430dd201c43c74043806a1e741988097008600d400080dd8eaa1ac407b879e812f010c01a80010132045c006833107ba025c080844f071a1d543cd879f023a077406e411d896e0b8423e4097835e1e7a021c3e1006a025c1ec88090f3a0034374879b00861ac204bc3e1006a0f7c000879d0eaa0f6404c87350ed21e84374879b0d620d7414980970b2e0c42085c09909121c2a07bc117001a04e206ec40904da1f4c400403581ee000401a83d706760f3c197810b00e21b6c30f86e10dbe1a7437780dd0dd501c600680b5092e01c2085c6370eca1cc43ca87530d5e1e4406ec48b062900d619d80dd01ee0cbc1f68001022e003401a810b023a1b7c34e86ef0273078c0b2411d8606026408b80b511860dec227410b8dce1e543a987930d5e05a40f1803f023900d606e832f07da000404c817707ba00d40b186ed00da1b7c22a86ea806b0fb40008099022e003437387650e621d4c3c98791052612e41a883110b1a00d42cb40f781ba000413483d302160fb40b583df08a6026409c816300da1b7c4b2851501ee1efc49b884b118a06fc3754163801a02d403841398382090206ec0010202003400081170132058c06e84e10dde04e41978794835f138406e416381320f4c1ef83e1065e02fc244835d035e0704181880f0b1e165c05a84f702c5070600686e70f261d4c4b28547108106be229806d0272090206ec35d04e20374272856083130ca415e82aa8217206c1c484d3039a0964132832d02160aac194416b8842160201ac7c709ee00d20b2c26d108a259201ac03501a104e618180b50b1d03763e88270800328f400080dd0d1d03f650184170f3d037600080dc81e7040c13240dd801a037407e84b9096e0b841b38139131203cc358847d001a1d541ea86e9062e1e72079c79f0d6203cc23e41398f3612e41b382e1096e106c50140fd88a6278420c84b9096e0f841b3841711f6001448c82ad062e0f4c2d7400181ba043409e80fd0d2a0034000867902721a44079833b0d0d04f6151867a827319e419d83cf0d0e0cbc20340018cfa1854341817707ba0f5c19783e30d221a4c34686870b8a257422a812d02d6024c04d85b10002102440040fd821a0f8433c832f01f900d601d803500bd03ce204823681bb037434b80f30f4104764be826c81e71bc43a287790c9600344cb86b9017e1ecc0f1870d065e1e5c3a780b510ea21ac2a6854f09e2146c08e80d383c6003401f887b11f203340b280d2817f1ae437888a707be0f4c05f875c81bb04f400680dd063e03cc33e80fd0d2a1f2409140fd87be0f4c23340f381ba03cc09c86e881e7037409e8025001a03cc09c86ef09c2048c2af85610b3217dc07e895b10ce0fa207ec3ad05361b8436d8489138e13a42d58303063e0fb4376833b0dbe0a84056832501fa0e1209cc00d004a01dc011c4970912008a091c4e113f503ce18f83df07a60fb407986df01ee188426984450892048c0d788c506c611ac1cf40f787a61bb4150831f07da0dec07b89b481e7122400680250421037609e818901ba232c3c780dd0dd205dc244800d0e6a1da43cf894f01e609bc1e185610ac617dc2ba89c7075a0a6c2bf856f054e293c01f83cf03820ada079c177129e1e74431826e81bb00341ef8077093e1ba439a87690eaa00fc1e988130f3a03740b481e7108207840e8826b0a9215342a782150aaa13c428d8221106e0f4409c885c81bb003424f86e90c761da439a848910261e7441681e710820d4c1ac81e103a215243e385550bee157c07980dd09561fd41f5893e83cf05a401f800d10b5062609e800d03120cbc373879509c2078c137855f0ac21f1c2fb8077093e219c4208791079e1e4a0c4c00d07be0cbc1e987530dce1e4c01f8077093e20fc42081cf03ae15242a686cb0aaa16cc2788221106e06240a083d9035a079c3c8413d827a122400680250cfa07ac24b821180ee008e24f802283d71cac09ec1eb047d008e181831f016a084417f83e70a92153c17382890aaa1efc2bc82210446008c09e41eb848e12240068077093e092c34e86190d461aa435b84e1025a07aa125c30307ae23fc1ee85af0bba16941d083e6848f114c03683e1001a0f7c1e986a70cce1ad2120c3e10e860ee211fc23f065e)) (q (ReplayFast.packedGroup 6 0xef207ec7a1097212dc170836501f9068650c8204822b179c50c80a681a30a2c03240cd81a2033408a885c833f06840cf846084e324ac102426f8542124c4ec40698b321f2c2594003800601a2136c0030ee509ae001876e820b000c0824225800608920a4c003029104860018120841f000c3b541ef80061d9a0aec0030595047e00182c68107000c041410f80061d8a06bc003060102ae00181ee812f000c175406b800601aa032c22d01ad018e04b878880bb1284129828d0f8e1fb42e58821108221ac0af80ab042e170c194842f06f6134200fc4730961000e001801f0bcd00b610e828104f6043c11d88490a8e083a00fc62100ca018c02e8003065e0cd419d833d0b861ffc16785df016a000418185cd003e161c016803f043a1694149848b12da023c04c85ad040a04bc0ae811f04fa06a4088401f80060cf42ef805d00ca018c19a87ff06760cbc2e1801f07c219220b2c3c31179009e1e18026803b059400e418987860622124c3c3049109a61e1840684b30f0c3bb4257878627ca12ac3c31015092e226801c848f0f0c227402f878600ba11fc3d7003908de1ea801c82eb0f0c0ba4217879a00720ddc3d3003906de1e7801c805b188439d83cf0c8900a619989d4803f00043148621016a18bc01680290c5618c400f83d707ba201400e86410c3a17141498409029e051c31c8800836b00fc41b419b8ce61adc3ca89e70ddd065e10e80228323127c065401d8f3a0cd400e872104aa1e1a09ac40d0cc104c625087f6819708bc178406180c2019c09a408d81b2023203dc11513d900e61ae89e4803b00e43d2807b003a1e7203dc9730195007601c826d049602f400e823b0dda1e1c04c807b0d6a087419d89550eb202d401f80cd0a261f1c34f407b887600e612580bd003a08ec37687710e7a190c1d580390da21e744aa81310f5a102419a878706761d641f2829304d6245434985570132212c428858d0b2e164c1d287c70f8221ac45180c9029e1ec4384822d0252035c0cb819b022a00ec17b807a823b047445141318f3a091c125879d07be1d644aa80390da21bb41498303091602d41f086b5043a052c01f89a512da073c04c811f0d2500e60988787037608dc3d7835d003a00e42458195049608ec37687710e7a19143ce832f036a25541f687b1016a0c0c085858d0b221c243e385530b3217ec11882170bd207dc11084b106fa0e941d181b70322103c27742378f3a0fbc25c84b706c210744ff41b584c20d343b540e5822a0392098c2370197095c1024039893e1c22013c33f07c9007601387a5003a08fc338401d804e09b400e878701321e9413e810f0dda19143ce8955069a0cec24b80b5060609ec3ac83dd038a1ad410e803f11860dec26c87b10d861c22013c27d0c8a009c134827a804f009c368827d0c8a09640f4827a804f1ad400e8787091609f408786ed0c8a052c0988671043a1e741a6812f036a1a4c04c832f12aa09ec1f680b50606073c0e289810fbe032c46180390a2614541bd85990f7e16cc26c888505ae241420180270f6104c6098827c803b09f43228257040a007418e839b0f39029e053820484db1e944b98a5a84d723fc2d7423f92e608fa098c1310f3909a603481250f3909661a6879c84af029c2d742558002092e338833d0f39091e19a8786848316d410a423f840a02842d7423782ae16ba0ddc95311fa16ba07ac2230fba12aa01ac0c90069008629c856704de05fc0c280f503760082114c5f70b66052c0864215890e10141d942118b6617dc4214109869e042206bc4a1044604a406b80d90e2507f619c833d0f0504ee1858309122e193409d41eb8826069c16c83b682cf10e40b383ca83cb00f40f2818283cf10dc276846108ea16f20f0c4a10829074e1ae84a90bfe0264279831083a30e84149848b0d1220da0e0c2a111bd06fe39183e10a3e234438a81630cba06fc39086a10e361cec36c41bf87a61c8a0d7c41d147d069612888ea82f7026c352416f91b6212a0b5c1030221030e061894b0d41059622589911115058e19e871c82c315ac2c541518e761e0207dc257044603ec265413d886207f209cc0250f1a000433b412d84aa08840dc84c8823b2044425410d88220e0207fc71f0d82052c350404386860c8a01ac001006a01b402186ad05c212dc25c841d06ca23ea021c06d006a010c0a981610409010e00080ff08a60f5c17084b70972107402188ee81ff00041a2406d81161ac419a806c817f26742b8408b80da2614036803500020cd41f080ff1196231c489800101ba050c220808a80db00043c586ad00020f843c4891300ee01b43724097880a1e12036c49f09c2000411e811d0f0221ac2a485f710ce0f743c24035817e00d4036810d022e04b419a86e90d9a00040ee809701b904b60968117000209a437288cd012e1e02096c32b023b00042f9410d806a000407b409780ee184c43a406d800201b41f083d707ba1e243bd815107c60cac3d383a10eb61e5404b80b5054221ac2a6854f0a4e15e44d440f78d160cd434740dd8f060cac3c740d38d920cd436640bf8d6200040b74035800200d425c837301c61ab201ac001006a000403b80bf02f61b9205fc0bf0f421b341f080d30f3d02fe00080bf066a1b2205fc00105aa00041f083dd066a02fc4f7883281a720cc24380cf87ba) (ReplayFast.packedGroup 6 0x121c09d40d1845a034202ec49100b9017e24a805e83cf136c0f34243892a0b3207ac49f01e904b6250812c81f7128407d4033843e00ca108c4870421022e51e808a805b12340164035817a00d20f0c49103c104c6248813082e3136c0b84015873e0052099c133002904960928014837b0d8c00a41a586c200520d0c39b002906261cc801483070e5c00a4161873a00520a6c395002905161c5801482870db400a412f86d60052093c36f002904561c98014820b0da400a40fd865e005206ec335002903560978014819f0cec00a40c786062202058c33d0029028617482e505c60e8414989b280eb0b9c17282e3007e0ae42b885990f960c8424182e505d20f12030c59308fe1f0410a404f874204f439b83c50afe06f4063402b83e209ea00fc5f70f7e08e41ae801e80530b4c14f816105f1006614985e2802b00a433680150986081200ac5e7005219b419c878305de1ac400a863b0e6a1da4050815b02ae00643cd86cd0dd2104403b849f045e0ccc3c7833f092e1d54027829313ca01d448a835106ba17ec347802b01dd013e244816905420e84139896707ea04dc14985bf081e02243df85b3052a0a12026c219024500b624c840d03b610dc26d88f28057005424484ab096213841ae81270d1d00a6015879b036e00ac3cd804d00521e0c000871d002a1da437487f902d2013c3cf808d07b601dc3aa802d144609c2016c03f043a12241ae8099046200b423b81cf0162060c29785310a6e1f1c3df85f70a36093c188814d0962247c14783fd11cd013e1f8802b80521e0c000871d009a00ac00a804f017a033c36680dd0d1e0d7406a82050dd2179c0b480170a0e1e7c4b881f500c2097206ac0cf01aa1b3206ec0e1078d033e026802b002a013c50d85b10f8e01dc37480cd843a28aa065c22f00ed013e00a80290f06000438e87a3011a013401584890c761cd43b4804f04761ba43fc821d059a210418183070a921e3c3df85b305be0cc43aa82931002103c142404f802a1ba413d827d043a05a40e7804f0d9a07a404b84d680570054015808d893e01da015c0290f06005403a8405011a09c40a0804d046e1d54149803f105616ec2dc85390aee0aec06586511256179c0158076819711740c2821d0dd102360148783002a08dc3aa829306ba25a41188076809b1ac411f86b1009a033a039c48906ba1dfc085404d87561ac40148783002a0f841f1879f0eaa101414982570b7213cc21a868f06ba0264188402980520454358402980520cdc195824880530cac19b81ed0eaa0c3406e801500521e6c24385e70dd201dc14180b5037608fc3cf86b1080a087403987a3003a013438e87fd129e20f2026c015090e02d410e80730f4600fc1258193009a01ee1028141134901360e781db020a1b340268157035500ae00a822f005501ce00a849f09b620842a485f7019600ae47e86cc805306dc1ee833706560924358401580521c743d0802500e619b400087830fe61a3c3d1802b07b200543668233006a253c46380dd00ee21d43744073805600a438e80250f461e8419983dd036e0f643c786b1067e091c3aa837b0dd2050c2ce402b80521c7401287a10f461e6c01583e110121ac4366814b00e619b4199833907be06ec3c787830eaa1f5c15083030792259c4da835106f612d423484d280e700a438e802b08a6000407e8782805700a438e802500561e843d184b9096e01cc1b283f70656275201ac177006900ae3cd879f002a1b3420480290e3a00943d187a10f06000433683330f1e0cfc181875500561ac411f87d7048e095c1bd81450b6100ae014871d000219b419f875505261e84199878f0606122c3cf80150d9a00bc2dc84f311d20c3a00ac0290e3a00943d087a3032a12e417084b708fa0d941a588950f06091c26981cd000208fc336833f0986081400a826480530a9c1a8802905de0a6c19986b10f361e3c01581bb067e0ce43cf87550f060a4c181848b061e164c3e08289005f052c451402b8f4200a4199878f05361e6c17786b1054e0d4419c8027067e1e0c404875506061b340a583c8805300ac1ed82a7005219b40d0802b07c61ac4198878f0d1e1e0c04c83510e6a1da43cd848b101e16342cb859309ee1f0411b825907420a5403b86e90f8e02d410e808d00f60692015c0290d1e19b40d0878301320a9c1a887a10eaa00ac1ee823f0f360a4c18885930f82090a015c7a10cda06841a087550f060a9c1a880290d1e1cd43b486b1055601dc37484b705c202a41fc837700120d2c066879b036e00bc0158188819b087401f809909160a4c18884710b1a165c2c987c709ee1f04127890901990aae01f82a7005225843c187a1040a1ba40a0821d096e0b842f383bf02ae1e6c21681d10375068615387a1061a0cac18d833700e603740f681a1077a08143aa86e90d621b3403b81410e7628cc05a801d03b608743d183a90ff62082153c4b90f4100a63d0802909710a8e4cc882a80531e8407083c70d9a10d41b9837506ce1e0c5018a33096e0fe420d83f70f36122c37482a311aa1f3c10e84370cda00a43d142a38dd21e841b9878306ea0d9c50184b708361e6c24583f901c20f1c36684351466076c1a88271028208dc3aa8293105616ec2dc853909e60c3c181878f066619b410e83a885130a24366429b8bce130c51b42898986))) (q (q (ReplayFast.packedGroup 6 0x8dc3a883a90a5e1f1c43585f8806700cc38c80290f1600ee13e81a1097100c6380804f00661c643c48785006200ea027c0330e3200a43c5878d097205240d08280807700ec0e7827b047600ac36481df01c61a2c11f84090c661cb407e8781009e16c41db83e30ea20a5c43280d10ab2171a027c7cb10ca013a021c43712ee22fa01dc4a1047e10dc01586c901c61a2c11684090076118c2eb85e10bb21fb42a285b30346069c0f5818f03160114021403b847e00ac3648409007616ec2e383b709f20ac4027c3e30ea100ee01586c901c61a2c11684090c661cb42ac8545034e01bc023803a808708fc24686330e5a03f403187810476223c268403b81a200d611d8062806300cc38c80290f16038c34587890f0a08fc01586c9081218cc396814f097212dc17083e3085a1d441fb80fd00c6068408a878104760a0426982a1039e1e3427c84370b8e1f2c2ac85d701a20bdc23140298f0a00ac3648789081218cc39689ef00621e3426d84990e0208bc05285f50c0217ec3e585450b6a003c356823f074210dc048881709f20ecc0ec814f03be0ac4014400f8fda154c117849909b610240a581db10da25bc2a186ab080624240f583b709da120c0378901001e03ec4c9825900ca022c1ab84c5069100c638080cf0ea200ac364822f00661c6404689ef0f0a1e2420480fd0f0200d40ed86ad047e0e843e682a1006220a449c85b108b226b2018c0fd047e1f3405880c90f0219a404684bf0f1200ac01886c8806b00cc38c80fd0f0202c43348751011a12fc4f787890f0a00ac36486330e5a00d4356823f01921f3402180318282053c0a386e50ea20a841d086330e5a257405a816d02be1214184830b09ce16a4018803b018e0e1417b832710fe26f201dc3a104a2277c2a585bb056604ea018c0310076061c06380f10005010e15083a1045e102441489390b6216ec2dc85b50f8e16643e585450aee17ec15983c5034612c422b8439031a0a4412689bd009e092401d825101f100d63a884bf13de1e243c286330e5a05dc0a58319006a020c1d44035829608bc204852f0a6214cc2cc853f0b6608442ed81a3034e07ac35583b71282100c484818b052e120c01a8463088617442e784e7049202bc021403580de0ac40598256806702c433480250f1a00d435687850f1200ac364814b0e02089c0ee84090c66033c3a8897f0a6214fc2d981a3034e07ac1db818b052e0364019811b022e044c12c40d98e0208f437240a593de064204bc00304fd022e06c80db0505018e13d827d024a000a015c1fd00550136115823d0432218c091402b80560fe404b808b014a01343c5806302b20f0400d80a8809b267c015c04d005603d438c81fd0f12040c3c6820f0243049409981ef021e09ea081c4db096e1e2a07ac02b009a12dc3c584e100db07f43c4402b80da00ac38c80f50d5a087c14240f5804a1e3405880c88057013407a86ad02a600ac0f8807d050103d6045866901070874372406d8e0201b43c680250e3207f43c4808b0cd2020c0f886ad0dca252411b8751007e025c04786c3016a17e204bc1510409020e036878d004a1c64026827b0502054403e406d809a1c0425b878b00da1c640fe820f0f12089435686e501ea27bc04182a704f5020e24f81cf03d2025c041812109b21a2c217823104bd01b602684b70f161b940818789035a01b414241ad8e02078c07a89ef1079040e38086e5047a013425b878b0456127c1f086ad020612ac1ec89ee820717d43e38841037501f60d981ad00fa040c14d404d809a1e2c215841d11de07560d284b882a3055c2e4404d809a1b94096c0f507ba1ab207ac28502a206da026c78513de07f43c4804d0e32022c33485c90012055c0ea86e50d1603d43c68225041e1ab40a88133024a092c03540f58e0208c424f81950c661cb426d817104a612442fa85fb01ea154c3f685b501b20884096881f03c208fc21986ad12122282153c133021d022e3f285c8809b0a9c4f787010456127c0fe878909c212ac3008567094e1b9411e804d0d5a022c14242a7804a1e3214fc125026601aa0a8c0cf01fa05420fec3df0ea20f8435681bb03fa19a4372873b0bf105460a887508537071c0354295819e03f40f6409f834a04bc04f4289883a0eea142c0b10cd1015610e8948809f015402740d180aa0342010c055004104ee02a813a80cb0154032424780aa091a141c0550f71017e02a805e84e301541b8425980aa13ea12bc05506fd02ce02a80b2849f0154274424980aa160a082c0550b0903e602a8502818f015427540a18f8e057c2e58213101a196a033c0670c09027e012871680b3028c02c85cc80eb252436c4059813e000448740578cae0004360405585860b0415f805900ae015403a876d019e1d3405080fd01f10286082877901ba1d8424482e505c6031c149847b092623740dd84050ee901d61ed81b701fa1d343b2849301ba1d8416182c1057e016402b80550492028403a824e849303743b081b7018e1db203ac0750491041607e87650492041424982c305820afc02c805700aa033c06e874d0ec201d4050824f8d520f7449240c785ce0b9417180c6849302c43324105846e1d3416182c1057e016402b805509720d4425b83f9020a1d84124848b05260b9417182b509062372124c1b71249091e24382848277) (ReplayFast.packedGroup 6 0x56611589d0827709f4140888d038604ea023c803008d045e08b80468243048402341578512011a027c04f008d01f603e804680cf0654033415392ea011a07fc19501fd05461078046829f25c40234149832a096a0a3c1950859050e0f88046827706540ff41358362011a098c1b3008d04b621180468253055c02340db83e6011a052c7b300f71e24052807b0e460004094407b8dde122400386b701fa02c406787950ce61d6c18180b5043a00fc06987a7052625b404780990d2a01ec13640a58dde036c3c480b10ce601dc00386b7043a03f43ca80b50f6a20842a487bf02161a5406a80ab04fa070c44680a503fd02b615085990f9602b426083ca800f001c094c0b10ce5001e00383dd0f4d001e003858d0b3204a411f80fd07c61e543ad895f0ddd001e09480070d2a026407e83e30f2a212c3ad412981ba01b2003c8ff000d048e0d58046823f08bc24f8169108215242a685550bee13c411084b1033a06640bf411b847a206208bc4b7097206940d741138f2e10a425b410790f20a7a076c4090cc1026e1d0809a81cf039c083866e81cf12e406e8669019e198c149848b01fa19ac18180ed0ce60d44073830f12ea267c2c980470f8200bc400823f0ca9041e25c82a901cd03b625c89dd01cd026e400809b0b61039e0d2812f141d03861fc840d12ae0f0206dc7b5004a06fa06cc7ab004a1c7a062c303016a1a1443540bd800219ba00ec66b00021e02006c21d001a08dc3a9803f003902860c0818502be073c10b88f104f500763a9808f075612e417084b706a20c6c0138293034a06841888a050502165c20e81cf0a7223040c2400d846e1d4c01f81ed03761e541d5821d017a05dc10282e1096e170c0ab8047085a076c2f8801d07ee14bc3cc80810142085a001c003001a011c03b87bd045e03143ab81b707b21d6c0ed8856818b08bc394862d001e052c062875b074206ea006c4a7004a1c54140827d03de041c00680ed059d000e012871501c21a9c1ee83e10eb6000c03b406f881a04d43f784ae80a3058c32e400d834203740288027050207c40f4817304fa07bc083823b00ee083c4b8819506a203f4040811300de0384162821d014a036400680a3113e136c0ae828d1292114410b40d9840a06a407340a5949223f4003406f86a20de4228806f0f661a5435b8795043a22b4085406f80ee01bc33c86970d32087426d80d880df040403b823100de136c35d81970f3101be03b8231093e122404c882f0bea17ec3e385530fda240c2c885b50446203c06d87990d5e029410e81b700de10043c841138dde1bc401986e70de6256c11880990606136c44940518162196413e828103de02c408981bd0286246c0b58a0f00a20572089c20f050207c4058867512e219cc33b84db01fa01dc32a81e902e60de43298451022603664a480d88227009c140820f12e203841bc84510162044c4c186748227083c14081f104fa02c407e81e902e608ec03b83510912044c24f82310cee136c2e985f50fda207c06cc0cf01b1044e24480fd06a2026410e86e7101e16442fd8117041e044a08bc3510242044e379807709b608c42e9410984721652082c3a70565040e1298128817f02fc3ec40fb8526126426d8405104612a424182410bf5026e24982a10b321f2c4e580ac81270a4c18187bf0b66212c1878179042a026c049835904e103ae0fa8046814f00fc0e8406186060a4c18780611045014e27f81048007023447f85a511fe047c06a8063134608fc07d8281047600a40e781f10006258c02981070bca049c075408d8d22023434b8487080a127c1f180fd047e1a1c34683a104aa03743458801060607dc2d8408d82ee029c01384b702ee0234329823f0d220fe41f180fd0d0e1a3433e80b504dd029e31e80a70b5903ee13e828104c6000a063c4e70172031a07cc22d09421bd4145808a81eb0c141aa830e81e7042407540f182620d0c03740af824e12e2055c0d50501015e13e827b024a02aa023c0af036e037436480fd0d96015c057823f0d36011c06786c5007e1b3c36b848b01e102be05786d5096e1af41fc80dd0d92033c36280fd0d96011c05a873b04de1a6c1ee86ce815f011c07e80cf0d961b1405781b701e61a6c39d86bc81e70f74057c0fd0d96037436480cf0d8a02bc02386cf080a03cc34d86bd016a09bc11f40f3819e1b1406e86c90dae122407e86cb00ae011c01f80f18d7a0c0c10e80b512da023c04c867b01aa0a0403dc1cf00f502be44b86d3015e0f8434d40d38e7606da057c6d30d7a011c0dd83df0e761b1202bc047017a015c06940478162195a007c22f090e05c42fa86010bf615142da800e808b011c02280ae81c710444e140d983da085a064c24913c502ce1d08390815f0a2c03240a58f2a1e6445f87028123134c26b81cd01e502362d6863d05d9020e24c84a10e1901be12882530262078443583830866093c2d5404f83ea09740d581c704f500ce074867c806308740a58a1b10aa06d2015c411095d00a601480dd0f1900a620f817700520a4c43040298052166c05886770de60f8c07e823f0ebe257c3cc40298f7e02c433b843f01320c441a8835d09721eda013c6e5025a07f4019823b00621ab4014878b0f121e1401584b705c21b9421683f7009e19a401385ef1322085a027c02b0d92076c0a5821d113a)) (q (ReplayFast.packedGroup 6 0x19e405883db01fa006202ac055019e1a1a02ac005006201541d582af0631015601886790006052c002869503b608dc34380b10ca600fc02a897f0be21a0410e803280ab00c433c80050d2a000c29885b3005e03da021c235045100c61ee80050d2a023433f401b8296104411c8210802f1bcc35d873b0ebd003600b86b8800b03f401880b1043600c405883e10caa006c503866b000a010c0dd88d70cbe18440068658806301d402180b107b20f840dd803100aa1aca018c04303760f84002806d0932114c02e81bf000603f420888010b62166401c80310d5e19e44af80e8806300c40194039847200e2036c043000a114c058801b0cee0f643d5848701ba01b414983e103761aec1d0803f000603f40a581c10f3101d606e81fc80e308e40714005800a010e1ef86df016206ec00d875f0086114c06e806d07c218b433186a7000601c403b40058086114c05880dd01fa01b403a800500fa039c0dd809907c21abc34e884b076a257a03ec6750f2e1ae43788099109616342cc895f047d01e60738674800b010c03a845301ba01b407e80b100f2039c0dd80990742000c0a5800502d61b9a03cc0fd07be02c403e407588a6037403680fd07be02c403a807900fb005c0dd407988a601740df80430162039c0dd80330006052c002407588a601740df807507c202bc33c40758d2e1ae406a81fa80870f641ef87570376010c058805581fa0152038c14b09420e842458169043a28ac12985490a9a090c16f8527050e0634282405d803604e202dc22f0005006e1ef801a808f198c000875080870f64021401b88a6011c0df80030162016c02e83d90376037400d80fd03fa1044000809b0cd5017602e80b108a6011c0df805f80b219d202ec0b108a6011c0df805901cd016e0588453008e06fc33180598002015e06e802680ab1e440be866e808f041c135404387c21aca020c0070d6d00de36c86e50002196200dc0430f09005e37880170ce9006634382690ca5005e3cb873b0eb90036149816904e60a841fa81370b7e02fc4b3840f01121efc2d98037048d000e00c80dd004e02c400181290bbe00042e640038162037401380190006039c00081168007000c10280b101ba006401380590152005c02b8013003601dc02380cf01fa003424f81590082135c26980550f760de40c9812308da08040b2823e8083009c0c1814504ca01ac26a8087085e073c23680a500821014070804280831224020825f09c2197202bc05709aa07140e4812280af071c0e1812280ab135c26980150f76073423580bb05920b740c98134808f000c00c81890121010e05e871e8083000438d89c30d010066001812102a1003633a8101113d001610e80a68007037401380b1052a033c02d8055008603f402383ab00ae01040018005003219ac3578797043a003401f831903a2170c075812d0282005c0984005808603f402a805b019e0a54058805700061d740a982cf09720694097800480af08140a0812900ee08340ae85df059e170c10e873b007e01740dd852f0141000e02d849901ba009c05880cf008603f4023805700f6136c202805f0032198c0b7868701aa000a02fc48b0cd61d4c14981d302321a3202bc05b0932037401380cf008603f402380eb029e015c055829f02c201dc0e6846f07f2017c3a9868d05260d74118896880bf010c07580ab008e06ec1d0805b09320374013848b0162033c07e8081060600640fb86630d0e1634085405b819e01c202ac0fd01ba033c05886e70dbe006410281290bb9010e09c86d9027206fc0238727013e1c94202848708a6254424c871100a2057c067871500aa1a8411f843700ee078408d860f12c6016c021855100f20a5c02f40558272011c393809f0e4a033c38a815f0922121c0df845312a2189c388805101ba009c07e81630e360d6404980770a92181c078404f87ba1a82023c139008e1c9c06c81b7037e114c04f872512a201dc0df83dd0d42057c03a4047808e256410281290b49011e06780fd00e2010402387910d661d5c05880dd009d011e020807101fa011c0db807707b2037405280b100fa006433186df13d20154353407d8cd6044c35786e700ab136c02a4019804e01c409c8303003206fc028809f00b2114c392868112a221bc03b4019804e023c038804f003201f402082c50cf21acc041869d036e1ae44af83b5021501062ae806302860a0414f80410396061a03ec027011e212c2c6859900fa020c11f895f07fe0d7a041c1530972069409788fa80fb009c245807d037608fc05282c50cf21ae41ae80fa80fb009c42585930f820ffc40080b3014a0fe40a080eb029e01f402b401980e2039c32a8083047e0f7400c866e809f123c013808f009e039c33a865912361224329835d101e16342c887cb0bf6055c33781b702d202b4417807682af009c244827301f606ec052404f804e023c01f820300ee128405a80330bba006c00b804f0dde05b4375816f020212e425b81a502ad05be26d840500e505b602383c10de20fe426d8072816b087405a86c282d7122c149816e80e300a435d875f01ba03f43c680b10f3219dc0b5808f007e0c0c37980d3043a02d43d5848b00e105ae10281290b4104e606e80b10271058e2448727037e136c36c80fd019e1c6c38a806101a6036204fc4b902a6027a0afc0c300a1) (q (ReplayFast.packedGroup 6 0x126426d80dd004e003c0658650801f0004009801100360074067862d0e52003c03b401d803a1bc400880dd004e006c0098025005e16e427980b100f203f400e80650132212c3734025819e1b7c00ec001004a005400d801103b6004c0a580cf081203f4058807901ba0874020802711aa0a8c3ae87290ea6019401d80990476289c01f40118002009400a801b0012004424c84db047e00ac3f68035103d004606e801300360024000823f074202c403c80fd0812010401380390526200405585b10b721e5c31b87310aa613cc03280f50132004404283110dce01dc183835b003900e60138041002600240008025002a08fc1d080b100f203f4067801b0eba18b4394875300ca0c0c01d809904761b7c03b84a100da178c2ab810500710106009848b004d00fe1818001002621ac17f808707ce15241be82a507461efc2b682d7049100e614e829901f100ae009801b000210dc26d8487081216c42eb85f51062067c4e4401b800a006c06e807a8037000400d8005008202c407e80dd00fa1e54013806500ee002c067803f01010076116805d0205006e00287b2803304142e0813c802f09ec14080a9009d002e00286ee8003002c0008019009e04cc140801701b5006613e801d013e053425c40178016001425c8017096e0b841fb81468017002c000801b0031007613e827b024a035a00cc0190141006e00e800b0002026c00d401d8016000400cc019009d006e0c48096801703740058013000a000c0138009016203f4052814b0812033c00d810100f1006e245801b0cc61d4c038810b08fe234a005c0dd000200cc00180010026009c0148005001202c407e80a500a209f40a5840903b601dc11d804f019e01fc00580790eba0874151400b83b610240a5822f0016087415180230ea5002e3358663023a010c047808a8003037400a80270016004c00180b1000201e4208807d047e0f8c0ee84e1008e03f4400801d0b760fd413785670cb2082c10489b88043251c258401b86ba08e401c84810041002e00480dd002a002c0098027000202c403e800100f2000c204823303ae052c245835d0036138403785d9134e00ac30085fb0a8a16d445981a303d6100c017861b03720be42b4844280870c0c010c4110526279423f808c801700240108015043e002c058807880170054010800303ae087c009814b046a02c403e865f01ba138433480cf01fa010c331801d0bb20a4c03080ed125a0d64149811d05ee19442a0800b0936014c0254021801202c400a806500be02c400a800300b2004c03e84e1046a052c0eb80210b76180408640218ace008413b403186b6012414782d705ea164416d401982662682009c0910e3e00643d480050006004c35987a7016219bc06e878501fa1e44375821d0062136c022827b04fa019c0c480d7013d00c6048871f016219bc00986b30dd6087407e879100321ea40028003110603743c2830300620114084802904f9011611d8707045e008a018c0910e3e02c433780fd0f22004c00c87a9000a000c44180dd0f0a126403980510052019c053827c802700c4002800300321ea444187a701221c7c11f80130932136c01a89d68027024438f801300c607e40274031839e004e048871f012616941028013006209ea00cc4b901221c7c0ea812f141212dc1fb8017016219bc06e8027003202641a880fd0f22000c00287390c7e033c0d0875704fa0a0411d8707045a029c033823f0dd6257c2d1859b0ab2148c3df817b0089029e0e180a6802f045400b409382aa1692048c059016219ba045c35100e9020e141808b094a1bd2035c001004d015e05c80c880a300a4140404f81260244035401580ae02b405781bf0e3e000c027823f0d42001400a80ff0812014404182a2815f033c38a40ad836e013e06780ad009e02b438a805101fa1c6c06986d8815b014438a8003037e1c7c45780ab881220042dc857705260a8422a80ab01820ada055c40904dd006609380188147028c00c40a982560062053c4bf04cd005e26980168143135c00b409f89b2005a04dc145002d024e13180168123098400b408d8916266a044c48d03cd01a6249806880c3122c0304087892e031200fc489003d02162458634800f001c0cd4083947a030a040c0050eb501f600286728063061c018823e808b011407280d080eb03bc00c406d892e143201fc03f013202d202ec18d031e0a0a02ac1a5025e281200ac1d702921c8a004c0dd0d5a01740048017002a1ae425b82e10972069408a889111f50056004801700ee0374356800300da0014117849f01fa02c435786550606270c00c826d01aa09f4087807f010a0154047887106a203cc00a4065815e0062004c0090d7212fc00280030972068409d400980ee02c432a80dd0d5a001402080030c321a8c244822f09b606442fa86010aa6148c03a82050d3a023c2c382530012028c145801906ba019402280e480eb001402084db000601dc11784a101ba1ab40a0858702b61acc32880cf0d4d01b6002804107f2103425b86b880d30a84034405d8d42000405886548053035400c401790a601743d5802901fa06dc3cc80cf002d017600180290d7600143da81db02960374067878d0ebe00bc2dd853907520874379405581be04440338278805708d40154031839605d200cc0550d2206dc02a86910062) (ReplayFast.packedGroup 4 0x2c4000801d01ba000c035807d0036195403c8037009a01da001c015000302c400080330016196400180350de2103411c80fd01ba1b9c013895b1385000600e800500f2006c0188009001a03f439d84b900020152002c01d000e125406780110006001400d80fd0012037411c840d03b605a4013848906ba004c32f86110cc619ac15080250606027404a8077093e006425880210bea0a3c2a987cb027e01a40418167040e00ac0074013803a05a424a821d0132007c2a48531042609143f54011800e00a4017800301fa037400b827d004e01dc11d804f00b601fc00885df0026028c1024011803a122410e8023023e170c1a88010800f02c401680070de200d600082e103aa2312003c01d000e00b4017816900f2000c10e81db0062091429787c7019a01da006c01d019e03f40064031819e1d7417081d5000209d2016c01d005e001c067802d00661b7c00180fd047210340ed86e705420222016c02f000e000c00e802d04a601da003c0b1000b0074067800501fa001a017c01b001100ae00e803d05ee079445589bc804b007418182a1081a0d7400f803110e2109c2cd849b093a015c44240018552000200ec1b70001006e1ee80008027056c0004011814601d2007c0b7018d0006001801300360004008814b003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478472 : (runProg 6 (evenMask 217) (s2478472,get4 s2478472 0) p2478472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  intro h48 h89 h90 h92 h94 h123 h124 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2478472 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1233,Z2758,Z3879⟩,⟨(R u71 Z365 71),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u57 Z2924 57),Z3965⟩,⟨(R u71 Z736 71),Z2060,Z3382,(R Z4056 u93 93)⟩,⟨(R Z994 u52 52),Z2401,Z3666,Z4132⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1469 u25 25),Z2793,(R Z3906 u91 91)⟩,⟨(R u90 Z480 90),Z1773,(R u57 Z3118 57),Z3984⟩,⟨Z787,(R Z2191 u44 44),Z3449,Z4074⟩,⟨Z1094,(R u57 Z2490 57),Z3722,(R Z4151 u48 48)⟩⟩,⟨⟨Z189,Z1556,Z2829,Z3928⟩,⟨Z548,(R u37 Z1879 37),Z3219,Z4002⟩,⟨Z864,(R u108 Z2271 108),Z3530,Z4095⟩,⟨(R u71 Z1158 71),(R (R Z2592 u113 113) u122 122),Z3787,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1588,(R Z2881 u52 52),Z3947⟩,⟨Z652,(R u101 Z1939 101),Z3279,(R Z4039 u91 91)⟩,⟨Z919,Z2358,Z3615,Z4114⟩,⟨Z1199,(R u124 (R u116 Z2691 116) 124),Z3832,Z1199⟩⟩⟩,⟨⟨⟨Z35,Z1349,Z2766,Z3883⟩,⟨(R u1 Z389 1),(R u37 (R u1 Z1678 1) 37),(R u57 Z2952 57),Z3970⟩,⟨(R u71 Z746 71),(R u57 Z2076 57),Z3388,(R Z4060 u93 93)⟩,⟨Z1023,Z2414,Z3689,Z4136⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1503,Z2797,Z3910⟩,⟨(R Z488 u73 73),Z1813,Z3179,Z3988⟩,⟨Z797,(R (R Z2222 u105 105) u123 123),Z3479,Z4079⟩,⟨Z1114,(R u57 Z2503 57),Z3753,Z4156⟩⟩,⟨⟨Z267,Z1560,Z2841,Z3932⟩,⟨Z560,(R u101 Z1892 101),Z3233,Z4008⟩,⟨Z876,Z2299,Z3574,Z4101⟩,⟨(R u71 Z1171 71),(R Z2618 u52 52),Z3805,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z332 71),Z1606,(R u116 Z2886 116),Z3951⟩,⟨(R Z701 u94 94),(R u37 (R u7 Z1974 7) 37),Z3324,(R (R Z4043 u48 48) u91 91)⟩,⟨Z926,Z2367,Z3620,(R Z4118 u48 48)⟩,⟨Z1210,(R u37 Z2703 37),Z3840,Z1210⟩⟩⟩,⟨⟨⟨Z61,(R Z1364 u25 25),Z2771,Z3895⟩,⟨Z441,Z1724,(R u57 Z3012 57),Z3974⟩,⟨Z761,(R Z2139 u44 44),Z3408,Z4065⟩,⟨(R Z1046 u5 5),Z2430,Z3710,Z4141⟩⟩,⟨⟨Z141,Z1510,Z2807,Z3919⟩,⟨Z499,Z1819,Z3183,(R Z3992 u48 48)⟩,⟨Z803,(R u124 (R u108 Z2257 108) 124),Z3509,Z4087⟩,⟨(R Z1127 u94 94),Z2560,Z3775,Z4161⟩⟩,⟨⟨Z290,Z1565,Z2856,Z3938⟩,⟨(R Z572 u44 44),Z1905,Z3237,Z4012⟩,⟨(R Z885 u26 26),Z2329,Z3579,Z4105⟩,⟨Z1187,(R u116 Z2676 116),Z3821,Z1187⟩⟩,⟨⟨(R u7 Z339 7),Z1629,(R u57 Z2914 57),Z3955⟩,⟨Z705,(R u101 (R u71 Z2000 71) 101),Z3335,(R Z4048 u91 91)⟩,⟨Z940,Z2372,Z3652,Z4122⟩,⟨Z1219,(R u37 Z2716 37),Z3866,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1399,Z2783,Z3899⟩,⟨Z453,Z1729,(R u57 Z3106 57),Z3979⟩,⟨Z772,(R Z2143 u44 44),Z3436,Z4070⟩,⟨Z1080,(R u108 Z2468 108),Z3716,Z4146⟩⟩,⟨⟨Z158,Z1520,Z2813,Z3924⟩,⟨Z512,(R (R Z1843 u44 44) u52 52),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z3997⟩,⟨(R u1 Z817 1),(R u124 (R u108 Z2265 108) 124),Z3515,Z4091⟩,⟨(R u7 Z1145 7),(R Z2565 u52 52),Z3782,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z316 7),Z1571,Z2868,(R Z3943 u91 91)⟩,⟨Z605,(R u37 Z1912 37),(R (R Z3262 u123 123) u128 128),(R Z4035 u91 91)⟩,⟨(R u90 Z908 90),Z2346,Z3596,Z4109⟩,⟨Z1194,(R u124 (R u116 Z2684 116) 124),Z3827,Z1194⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1653 u92 92) u94 94),(R u57 Z2919 57),Z3960⟩,⟨(R u7 Z716 7),(R Z2033 u48 48),Z3341,(R Z4052 u93 93)⟩,⟨Z971,Z2380,Z3658,Z4128⟩,⟨Z1225,Z2753,Z3875,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u90 (R u89 Z1322 89) 90),Z2760,Z3880⟩,⟨(R u71 Z368 71),(R u37 (R u1 Z1666 1) 37),(R u57 Z2926 57),Z3966⟩,⟨(R u71 Z739 71),(R u57 Z2067 57),Z3384,(R Z4057 u93 93)⟩,⟨(R Z995 u52 52),(R Z2404 u48 48),Z3668,(R Z4133 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1470 u25 25),Z2794,(R Z3907 u93 93)⟩,⟨(R u90 Z483 90),Z1787,(R u57 Z3123 57),Z3985⟩,⟨Z788,(R Z2193 u44 44),Z3458,Z4075⟩,⟨Z1098,(R u57 Z2493 57),Z3724,(R Z4152 u48 48)⟩⟩,⟨⟨Z190,Z1557,Z2832,Z3929⟩,⟨Z549,(R u37 Z1880 37),Z3225,Z4004⟩,⟨Z865,(R u37 Z2278 37),Z3531,Z4096⟩,⟨(R u71 Z1163 71),Z2594,Z3789,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z327 71),Z1589,(R Z2882 u52 52),Z3948⟩,⟨Z659,(R u37 (R u7 Z1962 7) 37),Z3319,(R Z4040 u91 91)⟩,⟨Z921,Z2359,Z3616,Z4115⟩,⟨Z1200,(R u124 (R u116 Z2693 116) 124),Z3833,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1358,Z2767,Z3884⟩,⟨(R u1 Z398 1),(R u101 (R u65 Z1692 65) 101),(R u57 Z2954 57),Z3971⟩,⟨(R u71 Z748 71),(R u57 Z2080 57),Z3390,(R Z4061 u93 93)⟩,⟨Z1025,Z2418,Z3691,Z4138⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1504,Z2799,Z3913⟩,⟨Z493,Z1814,Z3180,Z3989⟩,⟨Z798,(R u124 (R u108 Z2252 108) 124),Z3495,Z4080⟩,⟨(R Z1123 u94 94),Z2541,Z3754,Z4157⟩⟩,⟨⟨(R Z269 u5 5),Z1562,Z2843,Z3935⟩,⟨(R Z569 u44 44),(R u101 Z1899 101),Z3234,Z4009⟩,⟨Z877,(R u101 Z2304 101),Z3575,Z4102⟩,⟨(R u71 Z1172 71),(R Z2619 u52 52),Z3816,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1626,(R u116 Z2891 116),Z3952⟩,⟨(R Z702 u94 94),(R u101 (R u71 Z1988 71) 101),Z3325,(R Z4044 u91 91)⟩,⟨Z932,Z2369,Z3635,(R Z4119 u48 48)⟩,⟨Z1212,(R u37 Z2706 37),Z3841,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1365 u25 25),Z2772,Z3896⟩,⟨Z444,Z1726,(R u57 Z3013 57),Z3975⟩,⟨Z764,(R Z2140 u44 44),Z3432,Z4066⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),(R u108 Z2462 108),Z3712,Z4142⟩⟩,⟨⟨Z155,Z1514,Z2808,Z3921⟩,⟨Z500,Z1825,Z3184,Z3993⟩,⟨Z804,(R u124 (R u108 Z2259 108) 124),Z3510,Z4088⟩,⟨(R Z1128 u94 94),(R Z2562 u52 52),Z3776,Z4163⟩⟩,⟨⟨(R Z296 u69 69),Z1566,Z2859,Z3939⟩,⟨Z583,(R u37 Z1906 37),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4013⟩,⟨(R u90 Z901 90),Z2335,Z3589,Z4106⟩,⟨Z1189,(R u124 (R u116 Z2678 116) 124),Z3823,Z1189⟩⟩,⟨⟨(R u7 Z340 7),Z1630,(R u57 Z2915 57),Z3956⟩,⟨(R u7 Z707 7),Z2011,Z3337,(R Z4049 u91 91)⟩,⟨(R (R Z964 u81 81) u91 91),Z2374,Z3653,Z4123⟩,⟨Z1222,(R u37 Z2719 37),Z3868,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1400,Z2784,Z3900⟩,⟨Z455,Z1730,(R u57 Z3110 57),Z3980⟩,⟨Z775,(R u108 Z2156 108),Z3437,Z4071⟩,⟨Z1082,(R u108 Z2474 108),Z3718,(R Z4147 u48 48)⟩⟩,⟨⟨Z159,Z1553,Z2815,(R Z3925 u48 48)⟩,⟨(R (R Z540 u73 73) u91 91),(R (R Z1844 u44 44) u52 52),(R (R (R Z3209 u94 94) u122 122) u125 125),Z3998⟩,⟨(R u1 Z823 1),(R u124 (R u108 Z2266 108) 124),Z3524,Z4092⟩,⟨(R u7 Z1146 7),Z2566,Z3783,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1572,Z2869,(R Z3944 u93 93)⟩,⟨Z609,Z1931,Z3266,(R Z4036 u91 91)⟩,⟨(R u90 Z910 90),Z2347,Z3610,Z4110⟩,⟨Z1195,(R u124 (R u116 Z2687 116) 124),Z3828,Z1195⟩⟩,⟨⟨Z360,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u57 Z2920 57),Z3961⟩,⟨(R u7 Z720 7),(R Z2035 u48 48),Z3372,(R Z4053 u93 93)⟩,⟨Z973,Z2382,Z3660,Z4129⟩,⟨Z1226,Z2754,Z3876,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z2764,Z3881⟩,⟨(R u71 Z370 71),(R u37 (R u1 Z1672 1) 37),(R u57 (R Z2929 u25 25) 57),Z3967⟩,⟨(R u71 Z740 71),(R u57 Z2070 57),Z3385,(R (R Z4058 u48 48) u93 93)⟩,⟨(R Z996 u52 52),(R Z2406 u48 48),Z3670,Z4134⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1473 u25 25),Z2795,(R Z3908 u93 93)⟩,⟨(R u90 Z485 90),Z1788,(R u57 Z3124 57),Z3986⟩,⟨Z794,(R Z2194 u44 44),Z3469,Z4077⟩,⟨Z1100,(R u57 Z2497 57),Z3733,Z4153⟩⟩,⟨⟨Z261,Z1558,Z2834,Z3930⟩,⟨Z551,(R u37 (R Z1888 u5 5) 37),Z3231,Z4005⟩,⟨Z868,(R u37 Z2285 37),Z3534,Z4099⟩,⟨(R u71 Z1165 71),(R Z2615 u52 52),Z3791,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1600 u91 91) u93 93),(R Z2884 u52 52),Z3949⟩,⟨Z678,(R u37 (R u7 Z1971 7) 37),Z3321,(R Z4041 u91 91)⟩,⟨Z922,Z2361,Z3617,Z4116⟩,⟨Z1201,(R u116 Z2696 116),Z3835,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1362 u25 25),Z2768,Z3885⟩,⟨(R Z410 u25 25),(R u101 (R u65 Z1698 65) 101),(R u57 Z3010 57),Z3972⟩,⟨(R u71 Z751 71),Z2117,Z3399,(R Z4063 u93 93)⟩,⟨Z1028,Z2420,Z3707,Z4139⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1508,Z2802,Z3915⟩,⟨Z496,Z1817,Z3181,Z3990⟩,⟨Z799,(R u108 Z2254 108),Z3501,Z4085⟩,⟨(R Z1124 u94 94),Z2551,Z3756,Z4158⟩⟩,⟨⟨Z285,Z1563,Z2850,Z3936⟩,⟨(R Z570 u44 44),(R u101 Z1901 101),Z3235,(R Z4010 u48 48)⟩,⟨Z880,(R u101 Z2311 101),Z3577,Z4103⟩,⟨(R u71 Z1175 71),(R (R Z2646 u113 113) u123 123),Z3818,(R u71 Z1175 71)⟩⟩,⟨⟨Z334,Z1627,(R u116 Z2892 116),(R Z3953 u48 48)⟩,⟨(R Z703 u94 94),(R u101 (R u71 Z1997 71) 101),Z3327,(R Z4045 u91 91)⟩,⟨Z935,Z2370,Z3644,Z4120⟩,⟨Z1213,(R u37 Z2710 37),Z3854,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1366,Z2776,Z3897⟩,⟨Z447,Z1727,(R u57 Z3014 57),Z3976⟩,⟨Z769,(R Z2141 u44 44),Z3433,Z4067⟩,⟨Z1076,Z2465,Z3713,Z4143⟩⟩,⟨⟨Z156,Z1515,Z2810,Z3922⟩,⟨Z503,(R (R Z1839 u44 44) u52 52),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3994⟩,⟨Z806,(R u124 (R u108 Z2261 108) 124),Z3512,(R Z4089 u48 48)⟩,⟨Z1129,(R Z2563 u52 52),Z3778,Z4164⟩⟩,⟨⟨(R u7 Z306 7),Z1568,Z2862,Z3940⟩,⟨(R Z593 u92 92),(R u37 Z1907 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4015⟩,⟨(R u90 Z904 90),Z2336,Z3591,(R Z4107 u48 48)⟩,⟨Z1191,(R u124 (R u116 Z2681 116) 124),Z3825,Z1191⟩⟩,⟨⟨(R u7 Z341 7),Z1631,(R u57 Z2916 57),Z3958⟩,⟨(R u7 Z713 7),Z2023,Z3338,(R Z4050 u93 93)⟩,⟨(R (R Z969 u81 81) u91 91),Z2375,Z3654,Z4124⟩,⟨Z1223,Z2722,Z3873,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1402,Z2788,Z3902⟩,⟨Z458,Z1732,(R u57 Z3111 57),(R Z3982 u91 91)⟩,⟨(R Z780 u48 48),(R (R Z2168 u105 105) u122 122),Z3439,(R Z4072 u48 48)⟩,⟨Z1083,(R u108 Z2479 108),Z3719,(R Z4148 u48 48)⟩⟩,⟨⟨Z160,Z1554,Z2817,(R Z3926 u48 48)⟩,⟨Z546,(R u116 (R u108 Z1852 108) 116),(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4000 u91 91)⟩,⟨(R u1 Z830 1),(R u124 (R u108 Z2268 108) 124),Z3525,Z4093⟩,⟨(R u7 Z1148 7),(R Z2567 u52 52),Z3784,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z319 71),Z1577,Z2879,Z3945⟩,⟨(R Z621 u5 5),(R u101 Z1934 101),Z3268,(R Z4037 u91 91)⟩,⟨(R Z913 u81 81),Z2348,Z3613,Z4112⟩,⟨Z1197,(R u124 (R u116 Z2688 116) 124),Z3829,Z1197⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z1655 u92 92) u94 94) u128 128),(R u57 Z2921 57),(R Z3963 u91 91)⟩,⟨(R u7 Z723 7),Z2051,Z3373,(R Z4054 u93 93)⟩,⟨Z991,Z2394,Z3663,Z4130⟩,⟨Z1228,Z2755,Z3877,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z1347,Z2765,Z3882⟩,⟨Z386,(R u37 (R u1 Z1677 1) 37),(R u57 Z2951 57),Z3968⟩,⟨(R u71 Z745 71),(R u57 Z2074 57),Z3386,(R Z4059 u93 93)⟩,⟨(R Z1017 u92 92),Z2411,Z3674,Z4135⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1502,Z2796,Z3909⟩,⟨(R u90 Z486 90),Z1791,Z3158,Z3987⟩,⟨Z796,(R Z2195 u44 44),Z3477,Z4078⟩,⟨Z1102,(R u57 Z2499 57),Z3752,Z4154⟩⟩,⟨⟨Z264,Z1559,Z2837,Z3931⟩,⟨Z557,(R u101 Z1890 101),Z3232,Z4007⟩,⟨Z871,(R u37 Z2291 37),Z3572,Z4100⟩,⟨(R u71 Z1169 71),(R Z2616 u52 52),Z3792,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1605 u91 91) u93 93),(R Z2885 u52 52),Z3950⟩,⟨(R Z699 u94 94),(R u37 (R u7 Z1973 7) 37),Z3322,(R Z4042 u91 91)⟩,⟨Z924,Z2365,Z3619,Z4117⟩,⟨Z1202,Z2700,Z3837,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1363 u25 25),Z2770,Z3886⟩,⟨Z440,Z1723,(R u57 Z3011 57),(R Z3973 u48 48)⟩,⟨Z758,(R Z2138 u44 44),Z3401,(R Z4064 u93 93)⟩,⟨Z1032,Z2427,Z3708,(R Z4140 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1509,Z2806,Z3916⟩,⟨Z497,Z1818,Z3182,Z3991⟩,⟨Z800,(R u124 (R u108 Z2255 108) 124),Z3508,Z4086⟩,⟨(R Z1126 u94 94),Z2559,Z3763,Z4160⟩⟩,⟨⟨Z287,Z1564,Z2855,Z3937⟩,⟨(R Z571 u44 44),(R u101 (R Z1904 u69 69) 101),Z3236,Z4011⟩,⟨Z883,(R u101 Z2317 101),Z3578,Z4104⟩,⟨Z1182,(R u124 (R u116 Z2675 116) 124),Z3820,Z1182⟩⟩,⟨⟨(R u7 Z338 7),Z1628,(R Z2909 u128 128),Z3954⟩,⟨(R Z704 u94 94),(R u101 (R u71 Z1999 71) 101),Z3328,(R Z4046 u91 91)⟩,⟨Z938,Z2371,Z3645,Z4121⟩,⟨Z1217,(R u37 Z2712 37),Z3861,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1367 u25 25),Z2781,Z3898⟩,⟨Z451,Z1728,(R u57 Z3015 57),Z3978⟩,⟨Z770,Z2142,Z3434,Z4069⟩,⟨Z1077,(R u108 Z2466 108),Z3715,Z4145⟩⟩,⟨⟨Z157,Z1516,Z2811,Z3923⟩,⟨Z509,(R (R Z1842 u44 44) u52 52),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z3995⟩,⟨(R u1 Z814 1),(R u124 (R u108 Z2263 108) 124),Z3514,(R Z4090 u48 48)⟩,⟨(R u7 Z1141 7),(R Z2564 u52 52),Z3780,Z4167⟩⟩,⟨⟨(R u7 Z315 7),Z1569,Z2867,Z3941⟩,⟨Z602,(R u37 Z1910 37),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4034 u91 91) u93 93)⟩,⟨(R u90 Z907 90),Z2339,Z3593,Z4108⟩,⟨Z1193,(R u124 (R u116 Z2682 116) 124),Z3826,Z1193⟩⟩,⟨⟨(R u7 Z343 7),Z1632,(R u57 Z2917 57),Z3959⟩,⟨(R u7 Z714 7),Z2030,Z3339,(R Z4051 u93 93)⟩,⟨Z970,Z2377,Z3656,Z4125⟩,⟨Z1224,(R u101 Z2729 101),Z3874,Z1224⟩⟩⟩,⟨⟨⟨Z88,Z1411,Z2790,(R Z3905 u91 91)⟩,⟨(R u90 Z478 90),Z1734,(R u57 Z3112 57),(R Z3983 u93 93)⟩,⟨(R Z782 u48 48),Z2170,Z3446,Z4073⟩,⟨Z1087,(R Z2485 u128 128),Z3721,(R Z4149 u48 48)⟩⟩,⟨⟨Z161,Z1555,Z2824,Z3927⟩,⟨Z547,(R u37 Z1873 37),Z3211,(R Z4001 u93 93)⟩,⟨(R Z833 u25 25),(R u124 (R u108 Z2269 108) 124),Z3528,Z4094⟩,⟨(R u7 Z1149 7),(R u116 Z2580 116),Z3786,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1579,(R Z2880 u52 52),Z3946⟩,⟨(R (R (R Z651 u69 69) u73 73) u93 93),(R u101 Z1935 101),Z3273,(R Z4038 u91 91)⟩,⟨Z917,Z2349,Z3614,Z4113⟩,⟨Z1198,(R u124 (R u116 Z2690 116) 124),Z3830,Z1198⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1657 u92 92) u128 128),(R u57 Z2923 57),(R Z3964 u93 93)⟩,⟨(R u71 Z733 71),Z2054,Z3380,(R Z4055 u93 93)⟩,⟨(R Z992 u52 52),Z2395,Z3665,Z4131⟩,⟨Z1231,Z2757,Z3878,Z1231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478472 ok2478472)
