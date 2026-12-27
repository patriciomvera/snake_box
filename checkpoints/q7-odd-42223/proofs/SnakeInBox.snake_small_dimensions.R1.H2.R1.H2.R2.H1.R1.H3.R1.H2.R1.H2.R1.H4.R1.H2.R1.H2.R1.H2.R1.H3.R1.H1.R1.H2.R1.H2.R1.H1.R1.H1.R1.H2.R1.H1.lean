import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2264135 : Store4 := (node (node (node (node (node (lf 155653) (lf 89464347826474012186542088) (lf 7315529805) (lf 3326211)) (node (lf 84672462880915) (lf 35737416622125) (lf 123160135155916) (lf 3522871)) (node (lf 32437673631771) (lf 106115288719529) (lf 860263) (lf 3408231)) (node (lf 53330676293657) (lf 106115691372703) (lf 132507192107185) (lf 1572928))) (node (node (lf 92919001391241) (lf 102816082665643) (lf 132505178579089) (lf 3358995)) (node (lf 30238650343447) (lf 132503030849709) (lf 140202833862875) (lf 3547567)) (node (lf 1286173) (lf 104466222637210) (lf 16040943787) (lf 3391859)) (node (lf 123708011454617) (lf 35738356260921) (lf 811059) (lf 123708011454617))) (node (node (lf 1302673) (lf 90673421184014633310388236) (lf 12618104422856248672278) (lf 3440925)) (node (lf 963870386419859607) (lf 3959873587) (lf 141302345490649) (lf 3375445)) (node (lf 4228128799) (lf 12953559227) (lf 132507057873069) (lf 3383707)) (node (lf 3020201989) (lf 106115691389089) (lf 7315628093) (lf 3020201989))) (node (node (lf 14026940557) (lf 3154468903) (lf 14967070875) (lf 3195179)) (node (lf 10330428900450345582600) (lf 105015642742935) (lf 195720049868836) (lf 3277151)) (node (lf 14966579351) (lf 35738356211743) (lf 13503584176538450182190) (lf 131951865233436)) (node (lf 100617059377319) (lf 1884359) (lf 1153061708313116862) (lf 100617059377319)))) (node (node (node (lf 1327250) (lf 828759099802173576) (lf 15906513101) (lf 3547567)) (node (lf 1946361877) (lf 26941055115281) (lf 1826911) (lf 3391803)) (node (lf 10404368998033204142098) (lf 12953526425) (lf 7047274537) (lf 3359083)) (node (lf 123705863954589) (lf 105015911309487) (lf 1153054011731837104) (lf 131956831289446))) (node (node (lf 24740957921293) (lf 129205167055019) (lf 745555) (lf 3375385)) (node (lf 10256777031044749778962) (lf 106114751766697) (lf 140202699579551) (lf 3375433)) (node (lf 85837127663781805736230924) (lf 1548349) (lf 7584194667) (lf 3252619)) (node (lf 2886000675) (lf 35738356228129) (lf 8523800663) (lf 2886000675))) (node (node (lf 1187857) (lf 97318390292621) (lf 122060287959190) (lf 3309861)) (node (lf 13745439023113) (lf 3959840787) (lf 8302034753247350751392) (lf 3490133)) (node (lf 6375596059) (lf 12685107357) (lf 1957999) (lf 3506559)) (node (lf 56627600613411) (lf 106115557171377) (lf 1711434935858593852) (lf 56627600613411))) (node (node (lf 11879587985) (lf 7449600047) (lf 6510321755) (lf 3375405)) (node (lf 88520954929289) (lf 101167352037526) (lf 65428391796839) (lf 3408225)) (node (lf 35736342749213) (lf 34638576148527) (lf 132507192058031) (lf 102265856147496)) (node (lf 127005338427555) (lf 7047094281) (lf 141304358772929) (lf 127005338427555)))) (node (node (node (lf 2483134469) (lf 101166882300040) (lf 7583965261) (lf 3244301)) (node (lf 10268876947) (lf 62125695672337) (lf 69825364451415) (lf 3326271)) (node (lf 102814874558611) (lf 1531963) (lf 7584161833) (lf 3309935)) (node (lf 88521223381137) (lf 140200551866527) (lf 1007735) (lf 88521223381137))) (node (node (lf 95118293082253) (lf 1417261) (lf 186923151409172) (lf 3490073)) (node (lf 100615985504407) (lf 132504104607917) (lf 1843297) (lf 3490121)) (node (lf 8117288054694580748428) (lf 33539064438813) (lf 925805) (lf 3375485)) (node (lf 11476983971) (lf 96716463925156082222497824) (lf 7986667575) (lf 11476983971))) (node (node (lf 2214731785) (lf 8707709976289488486540) (lf 15034163414) (lf 3309863)) (node (lf 18143619751945) (lf 12617973908) (lf 9445746396616225063072) (lf 3424599)) (node (lf 10805829787) (lf 12684992669) (lf 69826572574823) (lf 100065759117336)) (node (lf 56628540137507) (lf 9445602264933595545760) (lf 14093884496544902529118) (lf 56628540137507))) (node (node (lf 1543675923) (lf 11745452199) (lf 794717) (lf 3522861)) (node (lf 119309428007061) (lf 35737953558569) (lf 108203214782563847118569510) (lf 3539297)) (node (lf 18143888220177) (lf 69823216672815) (lf 1144045712696983726) (lf 100067101294636)) (node (lf 1035923583082487970) (lf 180326886932488) (lf 141304291655872) (lf 1035923583082487970)))) (node (node (node (lf 22541666230281) (lf 58827831877675) (lf 6510223377) (lf 3244303)) (node (lf 1237015) (lf 91882494582086001678942224) (lf 12913288357932669026334) (lf 3440961)) (node (lf 120409073868947) (lf 94905178124558541550600218) (lf 7449960491) (lf 3441009)) (node (lf 123705863938193) (lf 9371810785588751483038) (lf 1007715) (lf 123705863938193))) (node (node (lf 112160656195725) (lf 33538393350181) (lf 1761367) (lf 3277083)) (node (lf 118209782145171) (lf 132503030800529) (lf 123710025212121) (lf 3244363)) (node (lf 8117414157133615890572) (lf 4362575917) (lf 7584194605) (lf 3473789)) (node (lf 3020202019) (lf 11806208975238511067168) (lf 1007675) (lf 3020202019))) (node (node (lf 5436219409) (lf 3288719403) (lf 6107586587) (lf 3424553)) (node (lf 10330320810210796666888) (lf 93696104730989123407855638) (lf 6913024035) (lf 3490139)) (node (lf 10671579287) (lf 35738356244527) (lf 69826438324271) (lf 94568469331996)) (node (lf 10847144912193109418018) (lf 1630279) (lf 140203773386943) (lf 10847144912193109418018))) (node (node (lf 82814444134824463330082835) (lf 16040452263) (lf 761885) (lf 3408183)) (node (lf 7969822186296669536392) (lf 1405154423445192728) (lf 130857387475110) (lf 3457381)) (node (lf 53328528777233) (lf 106115691405487) (lf 13577312605488510795824) (lf 1490998)) (node (lf 31339370061863) (lf 1794253) (lf 3227907) (lf 31339370061863))))) (node (node (node (node (lf 286725) (lf 89464347826477860678582280) (lf 5436448781) (lf 3350935)) (node (lf 1220629) (lf 35737416622121) (lf 123160135155868) (lf 3277113)) (node (lf 32437539397651) (lf 106115288719513) (lf 7047274537) (lf 3424615)) (node (lf 53330676293649) (lf 140200686117047) (lf 141303419363505) (lf 1753174))) (node (node (lf 10201727113) (lf 102815948431523) (lf 132506252353681) (lf 3211543)) (node (lf 47830836387863) (lf 106114751783081) (lf 140202833862871) (lf 3211591)) (node (lf 18143888187405) (lf 855787295844155546) (lf 130857723322538) (lf 3424627)) (node (lf 123708011454609) (lf 35738356260913) (lf 679987) (lf 123708011454609))) (node (node (lf 1433745) (lf 90673421238059478307651596) (lf 12618104419007622332438) (lf 3522845)) (node (lf 963870386419851410) (lf 3691405347) (lf 123709890961617) (lf 3391829)) (node (lf 6375612447) (lf 106115557187757) (lf 132507057627309) (lf 3408255)) (node (lf 10773096719422698307588) (lf 141300197744825) (lf 208915397443676) (lf 10773096719422698307588))) (node (node (lf 10805715081) (lf 4228243499) (lf 122060556427418) (lf 3244331)) (node (lf 88520954929301) (lf 855785096552431766) (lf 195720318304292) (lf 3318163)) (node (lf 14966841503) (lf 69823350956087) (lf 132507192090855) (lf 1277980)) (node (lf 127005338443943) (lf 7047094343) (lf 140203706269886) (lf 127005338443943)))) (node (node (node (lf 872488965) (lf 101166882300070) (lf 15906611405) (lf 3383707)) (node (lf 1677893637) (lf 62125695672361) (lf 69825498701915) (lf 3440955)) (node (lf 10404369013426501148690) (lf 12416524441) (lf 925801) (lf 3457387)) (node (lf 106113677910169) (lf 105015911309471) (lf 9445818464107209818288) (lf 1884262))) (node (node (lf 24740957888517) (lf 129205167022243) (lf 679955) (lf 3408153)) (node (lf 10256777044239291965458) (lf 97318390276241) (lf 1008928926708973726) (lf 3408201)) (node (lf 88521223397525) (lf 35738222026797) (lf 893035) (lf 3449251)) (node (lf 6644097059) (lf 35738356162593) (lf 8523800631) (lf 6644097059))) (node (node (lf 1140957193) (lf 846773498580123788) (lf 118761685827734) (lf 3211559)) (node (lf 31337759301653) (lf 1548473) (lf 9445746397716005191840) (lf 3539285)) (node (lf 4228112407) (lf 103916399599773) (lf 62129856929895) (lf 3539327)) (node (lf 30239724216359) (lf 106115557171361) (lf 208914457788476) (lf 30239724216359))) (node (node (lf 14027071633) (lf 11879702695) (lf 761947) (lf 3391789)) (node (lf 119307280507017) (lf 855785096552431766) (lf 108203214782563847118798918) (lf 3440993)) (node (lf 35736342749209) (lf 34638576148511) (lf 140203907735727) (lf 126455112319016)) (node (lf 127005875298467) (lf 180326886932550) (lf 141303419248833) (lf 127005875298467)))) (node (node (node (lf 1122313) (lf 1400875) (lf 62128917192781) (lf 3326221)) (node (lf 10537312403) (lf 35737416572945) (lf 69825364451359) (lf 3350935)) (node (lf 120409073885339) (lf 94902964506261946789871642) (lf 7449976939) (lf 3342703)) (node (lf 106113677893785) (lf 140200551833775) (lf 974947) (lf 106113677893785))) (node (node (lf 112710479126669) (lf 26941055131685) (lf 22817685524) (lf 3522841)) (node (lf 118208171548823) (lf 132503030833297) (lf 1585320401457348688) (lf 3539273)) (node (lf 8117414157133615939732) (lf 4094124077) (lf 7584194637) (lf 3391869)) (node (lf 11409866915) (lf 11806208975238779568176) (lf 1040507) (lf 11409866915))) (node (node (lf 5435957257) (lf 1062952877763674252) (lf 14564376728) (lf 3326247)) (node (lf 31338296188949) (lf 1499191) (lf 843875) (lf 3490135)) (node (lf 10805829783) (lf 864795044787617948) (lf 62129856897071) (lf 102264782405656)) (node (lf 56628540203047) (lf 9445602264933595480224) (lf 14093884496544902529086) (lf 56628540203047))) (node (node (lf 1812111379) (lf 12819226795) (lf 6510321693) (lf 3178801)) (node (lf 6789122479188201341064) (lf 35737953558553) (lf 108203214782563297027211302) (lf 3375461)) (node (lf 35736342732825) (lf 69823216672799) (lf 1974385) (lf 102266124582956)) (node (lf 1035927981531660455) (lf 876621) (lf 141303352131776) (lf 1035927981531660455)))) (node (node (node (lf 1677860873) (lf 10994520702001000833058) (lf 7583965201) (lf 3260687)) (node (lf 17044108140563) (lf 91882494649641645491191824) (lf 12913288357932668993566) (lf 3473729)) (node (lf 981871590655615122) (lf 94905178124557991190806554) (lf 109412288176133265261609002) (lf 3457393)) (node (lf 123708011454621) (lf 9371810785588483047582) (lf 1007699) (lf 123708011454621))) (node (node (lf 253969) (lf 59926672416781) (lf 52232641372183) (lf 3326235)) (node (lf 118209782210711) (lf 132504104607889) (lf 123710025212113) (lf 3260747)) (node (lf 1302559) (lf 4362575901) (lf 893005) (lf 3506557)) (node (lf 24741763391493) (lf 11806208974138999439392) (lf 8523833451) (lf 24741763391493))) (node (node (lf 9731940489) (lf 3288719399) (lf 104576584825608357357961242) (lf 3457321)) (node (lf 10330428900450345598996) (lf 93696104703966975552176150) (lf 7181459491) (lf 3162463)) (node (lf 12819095707) (lf 35738356244511) (lf 69826438291503) (lf 102265050841116)) (node (lf 96218610196643) (lf 6912925767) (lf 140754603065566) (lf 96218610196643))) (node (node (lf 10134659219) (lf 16040583343) (lf 6241755165) (lf 3424567)) (node (lf 7969822190145161576584) (lf 12953526455) (lf 15503769766) (lf 3506533)) (node (lf 53330676293661) (lf 106115691405471) (lf 13577312604388730732592) (lf 117660227125306)) (node (lf 26940786647049) (lf 1925339) (lf 3252619) (lf 26940786647049))))) (node (node (node (node (lf 141839281831940) (lf 89464347826477860678565896) (lf 7315628109) (lf 3449251)) (node (lf 1677893651) (lf 62126769446959) (lf 121510666272924) (lf 3309881)) (node (lf 50031738724379) (lf 101717107875993) (lf 7584161895) (lf 3457383)) (node (lf 87046200935750735069642768) (lf 140200686117039) (lf 132507057660081) (lf 139652339056726))) (node (node (lf 11275534473) (lf 129205167038635) (lf 123159329734800) (lf 3227927)) (node (lf 47832447000599) (lf 132503030849705) (lf 140202833862815) (lf 3227975)) (node (lf 85837127663781805736280084) (lf 103366643761306) (lf 1941613) (lf 3506547)) (node (lf 1335331) (lf 35738356260897) (lf 13651140118577370775602) (lf 1335331))) (node (node (lf 1433759) (lf 90673421238057828838834188) (lf 122060287959238) (lf 3178785)) (node (lf 1253401) (lf 3691405331) (lf 141302345474265) (lf 3424597)) (node (lf 2080595991) (lf 106115557187741) (lf 131957302051020) (lf 3441023)) (node (lf 1368103) (lf 141300197744817) (lf 208915397443644) (lf 1368103))) (node (node (lf 11879456905) (lf 7449468971) (lf 1810525) (lf 3309867)) (node (lf 84122774184073) (lf 104465954168998) (lf 195720318353444) (lf 3342687)) (node (lf 1318945) (lf 69823350956079) (lf 140203907735787) (lf 139648446742556)) (node (lf 127005875314855) (lf 5436399625) (lf 141304358904033) (lf 127005875314855)))) (node (node (node (lf 2483101701) (lf 101166412513416) (lf 15906480269) (lf 3178765)) (node (lf 1946329093) (lf 35737416605713) (lf 69825498701911) (lf 3195197)) (node (lf 87421711769747) (lf 106115288604825) (lf 7584161833) (lf 3211631)) (node (lf 123705863954585) (lf 140200551866551) (lf 1153054011731607728) (lf 1966192))) (node (node (lf 9887797112474236461060) (lf 1053937981860438178) (lf 6241804309) (lf 3424537)) (node (lf 100615582834835) (lf 132503030833321) (lf 1144037465621479582) (lf 3424585)) (node (lf 121506572230797) (lf 35738222026781) (lf 7315742765) (lf 3187075)) (node (lf 6644129827) (lf 35738222010417) (lf 7986798679) (lf 6644129827))) (node (node (lf 3288473613) (lf 1062952877965025450) (lf 122060220711062) (lf 3227943)) (node (lf 18143619768329) (lf 1515669) (lf 9445746397716005126304) (lf 3359063)) (node (lf 6375596055) (lf 12953559213) (lf 69826572574827) (lf 92369177608216)) (node (lf 56628003282983) (lf 7121298999747529801888) (lf 2089087) (lf 56628003282983))) (node (node (lf 14027202705) (lf 12819243183) (lf 6241869853) (lf 3440941)) (node (lf 119309428007063) (lf 104465886920854) (lf 108203214782563847118798886) (lf 3490145)) (node (lf 53328528793625) (lf 69823216705591) (lf 140203773485287) (lf 131952670539816)) (node (lf 127005875364007) (lf 180326886850568) (lf 141304291786976) (lf 127005875364007)))) (node (node (node (lf 22541666164741) (lf 32438747504683) (lf 53331750395921) (lf 3162383)) (node (lf 10537345173) (lf 62126769446953) (lf 69825364418591) (lf 3375425)) (node (lf 102815008776339) (lf 94905178124558541550665770) (lf 7315742763) (lf 3375473)) (node (lf 123705863938201) (lf 140200551833759) (lf 974931) (lf 123705863938201))) (node (node (lf 112711552868493) (lf 26941055131661) (lf 186923151409172) (lf 3195163)) (node (lf 118209782161559) (lf 106114751733905) (lf 1585320401457348640) (lf 3162443)) (node (lf 8117414157133615939724) (lf 4094124061) (lf 7584194605) (lf 3416479)) (node (lf 24741763391523) (lf 11806208975238779568160) (lf 1007723) (lf 24741763391523))) (node (node (lf 3288604689) (lf 1062952877965025420) (lf 15034163352) (lf 3375401)) (node (lf 31337759285257) (lf 93694038668630720082395158) (lf 876643) (lf 3539287)) (node (lf 12819112095) (lf 1564735) (lf 69826572574767) (lf 1245208)) (node (lf 10846928735012546469922) (lf 9445602264933327044768) (lf 14093884496544902398014) (lf 10846928735012546469922))) (node (node (lf 1812127763) (lf 16040452267) (lf 6510321693) (lf 3309873)) (node (lf 7969714099905612644488) (lf 31339772715033) (lf 15973802182) (lf 3391845)) (node (lf 53328528777241) (lf 96114251522628260181950494) (lf 62129856716849) (lf 1409068)) (node (lf 1384489) (lf 876635) (lf 3187075) (lf 1384489)))) (node (node (node (lf 2751602697) (lf 10994736874783114616866) (lf 62128917192721) (lf 3293455)) (node (lf 30238247673875) (lf 97318524526761) (lf 12913288357382577635358) (lf 3506497)) (node (lf 981886983952629915) (lf 105015911211163) (lf 16040960235) (lf 3482023)) (node (lf 106113677861009) (lf 9371806279240076607646) (lf 1007667) (lf 106113677861009))) (node (node (lf 385041) (lf 59927477723173) (lf 12618104422856248672326) (lf 3375389)) (node (lf 819742003801809042) (lf 8855301943827497320592) (lf 123710025212065) (lf 3293515)) (node (lf 2214846491) (lf 4094009373) (lf 892973) (lf 3539325)) (node (lf 3020234789) (lf 106115691421873) (lf 8523833435) (lf 3020234789))) (node (node (lf 10805715085) (lf 4228259887) (lf 14967087323) (lf 3506473)) (node (lf 10330428896601853558792) (lf 93696104730989123407757334) (lf 195720318353506) (lf 3211615)) (node (lf 14966579355) (lf 69823350956091) (lf 13503521126143666995246) (lf 117658213859356)) (node (lf 100616656707747) (lf 179227241136199) (lf 140754603065534) (lf 100616656707747))) (node (node (lf 10403094675) (lf 1450033) (lf 123709890977949) (lf 3473719)) (node (lf 7969822190145161560200) (lf 12416639145) (lf 130857387475110) (lf 3539301)) (node (lf 35736342700049) (lf 140200686117051) (lf 141303419363565) (lf 1523770)) (node (lf 57727649128457) (lf 15705260236) (lf 3285391) (lf 57727649128457))))) (node (node (node (node (lf 1335443) (lf 97318121824393) (lf 14832771277) (lf 3514795)) (node (lf 1946329107) (lf 35737416605737) (lf 123160135041180) (lf 3359035)) (node (lf 10404224882845128286226) (lf 12953526441) (lf 62129454243881) (lf 3506535)) (node (lf 106113677910173) (lf 140200686117023) (lf 1153054011731837136) (lf 1835104))) (node (node (lf 1155085) (lf 102816082649251) (lf 712787) (lf 3277079)) (node (lf 47832446984211) (lf 132504104607919) (lf 140202699612375) (lf 3342663)) (node (lf 85837127663780156267462668) (lf 104466155389082) (lf 7584194667) (lf 3539315)) (node (lf 2617548835) (lf 35738356228145) (lf 8523800679) (lf 2617548835))) (node (node (lf 11678236816) (lf 90673421238059478307602444) (lf 999917878962077846) (lf 3359011)) (node (lf 18143619768341) (lf 3959840803) (lf 123709890896033) (lf 3473749)) (node (lf 4228112411) (lf 12685107373) (lf 130307833036972) (lf 3473791)) (node (lf 30239321546787) (lf 141300197744801) (lf 208915397312572) (lf 30239321546787))) (node (node (lf 14026940553) (lf 7449468967) (lf 6510321755) (lf 3326251)) (node (lf 101715094462613) (lf 104465954168982) (lf 1892455) (lf 3375457)) (node (lf 18144022470681) (lf 69823350956063) (lf 140203907735783) (lf 94569274638376)) (node (lf 100617059360931) (lf 7047012361) (lf 141304358904001) (lf 100617059360931)))) (node (node (node (lf 1409392645) (lf 828759099802173576) (lf 1712209) (lf 3195149)) (node (lf 86321931657363) (lf 62126769446957) (lf 69825498701855) (lf 3277119)) (node (lf 102815008792731) (lf 864792845495894168) (lf 860201) (lf 3285391)) (node (lf 123708011454623) (lf 140200551866543) (lf 1153054011597390000) (lf 2080894))) (node (node (lf 9887797121270329483268) (lf 1053944579064422562) (lf 22817767506) (lf 3473689)) (node (lf 118207768879251) (lf 106114751766673) (lf 1144036915530088606) (lf 3457353)) (node (lf 6936696433977169445004) (lf 4362575931) (lf 7315742765) (lf 3219847)) (node (lf 87650737709102135901454371) (lf 35738222010401) (lf 7986798647) (lf 87650737709102135901454371))) (node (node (lf 5435957261) (lf 1062946280693907596) (lf 123709622509721) (lf 3260711)) (node (lf 31338296188951) (lf 1548437) (lf 9445746397715736690848) (lf 3408215)) (node (lf 6375858207) (lf 12953559197) (lf 62129856929839) (lf 94568200896536)) (node (lf 56628540153895) (lf 9445602264933595545776) (lf 69826438225983) (lf 56628540153895))) (node (node (lf 7674638256168252833928) (lf 16040468655) (lf 6510321741) (lf 3457325)) (node (lf 88520954912905) (lf 1515577) (lf 108203214755541699262988326) (lf 3514795)) (node (lf 53330676293663) (lf 69823216705583) (lf 1080995317913796782) (lf 1376296)) (node (lf 819750800968704162) (lf 1477237857751449608) (lf 141304291786944) (lf 819750800968704162)))) (node (node (node (lf 1677795333) (lf 32438613270563) (lf 7584096337) (lf 3211535)) (node (lf 85772108734610) (lf 62126769446929) (lf 12913153249393756520478) (lf 3408193)) (node (lf 120409073901723) (lf 94905178124558541550665754) (lf 7449960547) (lf 3408241)) (node (lf 106113677893777) (lf 7084410014100092207262) (lf 974899) (lf 106113677893777))) (node (node (lf 112711552966797) (lf 59926672416811) (lf 22817767444) (lf 3244315)) (node (lf 100615985488019) (lf 132504104607913) (lf 1585320401323032608) (lf 3195211)) (node (lf 8117414155484147122316) (lf 35738221912093) (lf 7584194637) (lf 3441021)) (node (lf 2751766563) (lf 11806208975238779502624) (lf 1007707) (lf 2751766563))) (node (node (lf 5436088337) (lf 1433647) (lf 6376087579) (lf 3408169)) (node (lf 84626873552489231146975240) (lf 93696104730989123407855654) (lf 811043) (lf 3359067)) (node (lf 14966595743) (lf 35738356244535) (lf 69826438324327) (lf 92369446043676)) (node (lf 10847144907794660253730) (lf 9445602263833815416992) (lf 141304358756543) (lf 10847144907794660253730))) (node (node (lf 3422740499) (lf 12819226791) (lf 761933) (lf 3359031)) (node (lf 7969822190145161576596) (lf 35737953443865) (lf 15973802150) (lf 3424613)) (node (lf 35736342732817) (lf 106115691405495) (lf 13577312605488510992432) (lf 102266795671606)) (node (lf 31338833174565) (lf 181426532859980) (lf 3195139) (lf 31338833174565)))) (node (node (node (lf 2751668233) (lf 10994736881380318601250) (lf 132506252353741) (lf 3326223)) (node (lf 47830433718291) (lf 106114751783085) (lf 123710025195735) (lf 3522881)) (node (lf 981886983952621714) (lf 104466222637226) (lf 15906726059) (lf 3359091)) (node (lf 123705863905425) (lf 1581121) (lf 811091) (lf 123705863905425))) (node (node (lf 148437157003280) (lf 90673421238059478307651620) (lf 12617996332616565440534) (lf 3391773)) (node (lf 963857191877664914) (lf 8855301943827497287824) (lf 123710025179345) (lf 3342667)) (node (lf 2214846487) (lf 11658630518499585654812) (lf 7315497005) (lf 3359103)) (node (lf 2751766533) (lf 106115691389105) (lf 8523833403) (lf 2751766533))) (node (node (lf 11879456909) (lf 7449485359) (lf 14832853147) (lf 3522857)) (node (lf 10330428900450345598984) (lf 105015777091751) (lf 1603340847951921188) (lf 3244383)) (node (lf 12819095703) (lf 35738356211759) (lf 13503584177088541540398) (lf 123155772080156)) (node (lf 127004935774371) (lf 1753287) (lf 140754602934462) (lf 127004935774371))) (node (node (lf 10403111059) (lf 26941189365801) (lf 123709890863261) (lf 3506487)) (node (lf 1269787) (lf 12416639129) (lf 7584161895) (lf 3359079)) (node (lf 53328528744465) (lf 106115691372719) (lf 132507192107217) (lf 117660629778496)) (node (lf 89464347826477860678582308) (lf 6241787981) (lf 3293443) (lf 89464347826477860678582308))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4622085a305b1 0x11a3c9c1e5041d 0x19ca0c4c1990312 0xfc14c86150e5a) (w 0x1e5633b82d88ce7 0x180600286030c01 0x1e5e21182b90b19 0xfdc2fc87290d71)) (q (w 0x1cd43614799800a 0x1a7e304869e8f37 0x17e23cec71d0df1 0x17ee00285f98bf6) (w 0x49401781030c22 0x1cbc30b402f8252 0x1846002803f0bee 0x49401581030202))) (q (q (w 0x1cac34c479f8252 0x1e8e3a086768f43 0x1bcc37fc7410dfd 0x73c26f84ed0f4b) (w 0x1e9e2d784d3037a 0x8423d4c0630421 0xc1c1e747ab8042 0x1ebe21184cc8f5b)) (q (w 0x1a5c3d8c7350e65 0xed43dac5c70f67 0x1ee639a86968f6f 0x1eda3ddc7b30769) (w 0x181c36447b78302 0x1ef6292858e8c0f 0x187a3dfc4750969 0x1a9c301c03f0c06)))) (q (q (q (w 0x1a9e01882548c3f 0x1f0621384790861 0x171a3e1c71f0b49 0x1d0439847c588f2) (w 0x16942e3871f0f8f 0x1f2e39a862a8f93 0x1d143e6c72b0da1 0x1f460f284fa8f9f)) (q (w 0x1d1433dc72b0cf5 0x1f560b983ba8fa7 0x2f23ebc48d0969 0x1d123ecc15900fe) (w 0xee23edc7030e56 0x1d0439f47dd85ee 0x1a0630486808e7f 0x1c52381c72b0e05))) (q (q (w 0x1ec438b47df8e7e 0x1ccc39a86e88fc3 0x1bb23f1c4b50e67 0x1f9634e86ed8dde) (w 0x2fa3f3c7b30775 0x1fa617282e902be 0x185c3f5c72f0d6d 0x18a23f6c03f07ee)) (q (w 0x46a33bc6770e82 0x1cfc37347ef82ba 0x193e387864e8fe3 0x1bda3f9c30b0edd) (w 0x1fd633686f78e56 0x18fa3fbc4270b49 0x1cbc33047b98f72 0xaa418382088cc3))))) (q (q (q (q (w 0x19ae39a866a8ff3 0x188c31ac72f0c69 0x1fee21384328c47 0x1392302c6050dd5) (w 0x1fd629e82470fea 0x1bd23fec37d0641 0x1ffe38b86f58e6a 0x19ba400c2a3008d)) (q (w 0x190a337c7390e3a 0xdfc17146438c12 0x200e0aa804685c7 0x1bbc39d426d84da) (w 0xb8e0f082e2900b 0x201e37c871d0d8d 0xba2404c37b008d 0xaa4108480b83ba))) (q (q (w 0x203e38e8738901b 0x19be123866f0b89 0x171a408c59b0b8d 0x1e9427748138b72) (w 0x16cc29e85c48f4b 0x205e0f2820c902b 0x84240cc39505cd 0x1cd431f481b855a)) (q (w 0x1ee63dc81288c7f 0x93240ec273008d 0x784023481f8446 0x208e1bb82e69043) (w 0x11a412c471096d 0x1cc2413c385070e 0x20ae2ea88298e7e 0x11a416c38d05cd)))) (q (q (q (w 0x55440e429d853a 0x5441908325103b 0x20be24685d482a3 0xc92404c3791011) (w 0x128c2ef48318446 0xe3c1c880469067 0x20de1c4831e906b 0xc5a41cc3470641)) (q (w 0xfda41dc2c106ae 0xc1c406483d8d6e 0x20de1108836901b 0x11c087838b0641) (w 0x16742e34837906e 0x16ac1b682d8907f 0x1b1639586c49083 0x1ecc1db48438e6e))) (q (q (w 0x21162dc83570b8e 0x211e2cb859d0ba9 0x13b2424c5bf0629 0x7943c584d30b4e) (w 0x109c220484b838a 0x57423084ac909b 0x144c28b84dc909f 0x214e2d985c490a3)) (q (w 0x184242ac41d0af5 0xb5c05381d303a2 0x1ad41fb40a785b2 0xa9c02345f58bea) (w 0x79427b42a78576 0x215e15280468d6b 0xeca3e3c7c70d0d 0x2c4023485986c6)))))) (q (q (q (q (q (w 0x21762b184f490b7 0xdd430d870f0d1d 0xc341ea468f807e 0xc8242fc19d056a) (w 0x1d04366486186ee 0x6043f385c48d9b 0x73c284820090c7 0x140c0e781fe90cb)) (q (w 0x137c2cc85c490cf 0x21ae3d983b290d3 0x21b62dc83570b8a 0xdb42d5882b0b89) (w 0x14e4436486f8b72 0x73c16b4871851e 0x166426f48738b5e 0x1e8431648758b92))) (q (q (w 0x21e6377863090ef 0x8be13881b1045d 0x21ee0e5836905ad 0x17f61fb85fd0d75) (w 0x812195c32b0765 0x77417246bb8376 0x3a6074820890fb 0x38243fc30505cd)) (q (w 0x220e0ba8881803e 0x10ca442c0b505cd 0x10da443c4e10b3e 0x60406d488988e6) (w 0x223628584e49117 0x1fdc36087410e3d 0x134c21385ad0866 0x1fde26984dc8e3f)))) (q (q (q (w 0x195a447c427085d 0x224e27288918dea 0x18ba361c7cb0d85 0xed2317c65b0e3a) (w 0x1ae41fb465b82e6 0x1f2e196865a8d73 0x12da44ac0b905d1 0x1e8432c4897882e)) (q (w 0x1f9425b47a18772 0x220e04488828fcb 0xb9232cc72b0cb1 0x19ec439489983ca) (w 0x2943ca489b8d32 0xfa305c60b0b62 0x182431946178c2e 0x18b6395862c8c13))) (q (q (w 0x18c2319c5310b89 0x203c37c4631900a 0x11a407c4dd0df3 0x13ba44ec2af053e) (w 0x16c416c489f87b6 0x7743f448a1814a 0x228e3f0857a8fd3 0x1bdc26e48a58b8a)) (q (w 0x22a64218430914f 0x71417448ab8b92 0x21b6197886c915b 0x22be050809d0c21) (w 0x10c2458c59b0861 0x201c26e48b388e2 0x137a45ac4270866 0x16742d085c90df2))))) (q (q (q (q (w 0x22e61a782d0916f 0x22ee45988430b8d 0xba417382771005 0x219c44884de9007) (w 0xeea45ec4d30a06 0xfda45fc0df10ee 0xc1c16846bf8d7e 0x230e23a85c69183)) (q (w 0x3bc01148c58b72 0xc0417140ef80c6 0x12d430286d085c7 0x1b462b384f48c0b) (w 0x110a463c09d01b9 0x16cc2ea48c98132 0x233639b85c29197 0x6ca467c1110265))) (q (q (w 0x88c12548d18446 0x2356290822c91a7 0x120e24383f90905 0x110a243c56709ed) (w 0x166c2174443884e 0x172a46cc5c711af 0x11a364c6c9100a 0x20021cac393072a)) (q (w 0xdfc0234801856a 0x2c4410437f8702 0x10c2402c2e705ca 0x2bc2244821884e) (w 0x23762cf84e091b7 0xf5a46fc59b0b85 0x48424248e1861a 0x238e2a1858a890b)))) (q (q (q (w 0xc82472c031025d 0x102c24048e788be 0x186e387861a91d3 0x1e52387c5b30b8d) (w 0x1cb432247958e82 0x10ba322c03f0c2a 0x14942c548eb91ba 0x23b62e985c30a92)) (q (w 0x23be24a84910fd9 0x162a478c11b0641 0xc7a203c4070816 0x23d61a588f3844a) (w 0x171a47bc0b5088d 0x128c2f148f99152 0x23f605d82e691f7 0x1c3247fc31d0495))) (q (q (w 0xfdc2ae86b70e5e 0x142fc86368d6f 0x88c18f45f98212 0xacc15080468c6f) (w 0x1f0e3a087c28543 0x9b2480c0b905cd 0x1d04343426d80d2 0x240e0e782008d0f)) (q (w 0x1b722fbc5f70009 0x125c3f5c3f70fd6 0x186e30d803e920b 0x241e21380a50881) (w 0x24262a884d309d9 0x242e1c185e707a9 0x210246ac27511a9 0x140c3d348418582))))))) (q (q (q (q (q (q (w 0x21c619c88708f4f 0x2012422c32f1089 0xcc43cf4805860a 0x29e2d680a68f3f) (w 0xfa002c5ff0009 0x185401f45ff8c32 0xfe30e803e8c2b 0x6ba03cc62100f1)) (q (w 0x1af41fb41af8c8e 0x186636c845a87ef 0x146a22dc6d708b5 0x1c2428d461d8e16) (w 0x188639085a48a37 0x1692323c7230b49 0x1c942d246bd8e4e 0x1e63a080788b4b))) (q (q (w 0x116a0d7c741035d 0x1d0428d445b8e82 0x1abe38e86ae8a37 0x1c6a36bc71d0e09) (w 0x1c7430e46d98e3a 0x1ac637786b08c3b 0x1862369c6ef0da5 0x1cd434446198dde)) (q (w 0x188639a86208d13 0x191a356c72b0d59 0x1a8433846478e56 0x197e350865e8ce3) (w 0x1852350c72d0db5 0x1cbc30746158e5a 0x1a36397868c8c1f 0x20f22fbc72f0bed)))) (q (q (q (w 0x1ca435246db8e5e 0x189639486248d4b 0x12326c7290c99 0x1b8c01f40058dc6) (w 0xfde37183f6807f 0x18ea309c6930c25 0x1a4c329463b8d26 0x199e34986668ca7)) (q (w 0x241a348c6930d21 0xd2c41b46938b62 0x46608c80088dc7 0x2024023810f0645) (w 0x1bbe1a1829f055e 0xc8a382c38d063d 0xc9a384c10f0716 0x23cc1fe470b871a))) (q (q (w 0x227405882e68e37 0xddc1a18303079a 0x1c8630186e48e3b 0x163a353c34b0d4d) (w 0x1fb2391c4230bca 0x1342392c2850a52 0x92a393c4230bca 0x30a394c34b0062)) (q (w 0x492061c15900fe 0xb5a395c47502f6 0x6f4102472d8b56 0x187e30f83dc8e5f) (w 0x1cd60e381b50401 0x22ba3a0c28b0af5 0xb5c41bc1cb038e 0x16ac16082f51082))))) (q (q (q (q (w 0x1cfc2e9483d86da 0xcae143832a920f 0x47a486c54909ed 0x243e09c81350126) (w 0x1fb2488c50f07d9 0x1c442ae49138826 0x223248ac519007e 0x24c00449178a6a)) (q (w 0x174a48dc2d11233 0x72c2aa82d70fa6 0x10ac218491d8b56 0x10ac04e8078923f) (w 0x1e9e2a487a680f3 0x6ba100c0150401 0x8120d7c21709b2 0x38226cc01f0a22))) (q (q (w 0x1fb2490c01902fe 0x1122491c48b091e 0x42418d492588aa 0x186c3328639043a) (w 0x134c277431b807e 0x24a63568718924f 0x16bc0e78503124d 0x169c2a885d29257)) (q (w 0x20be2d4882e925b 0x1332497c6ed096d 0x16fc4964931881e 0x1ffe3ff85769267) (w 0x2fa49ac79b086d 0xba40af893780f6 0x6f426f493985ca 0x24d649a862a9277)))) (q (q (q (w 0x220a49ec6f50d55 0x220e0448473126a 0x24fe1b283670bfd 0x25060e2809905d9) (w 0x8644a1c5f50c19 0x91e123823f005a 0x15da3e5c35d0f95 0x10415f47df8fbe)) (q (w 0x16a43c14045808a 0x15342938576928b 0x10a423384308a4f 0x252632681d8928f) (w 0xa9a4a5c3550ba5 0xd74499494d8702 0x75c3278638929f 0x99c0d484570212))) (q (q (w 0x17542e9809d0142 0xb5c4248317129e 0x1e8c343873f1082 0xd5c16083b50d2a) (w 0x174a31cc5bf0b56 0x193e2df836f0aaa 0x6dc26b88dd0f85 0x5040a185d4929f)) (q (w 0x119c245845a92a3 0x53406d445b8852 0xd6c1da495382d6 0xffc21b495582d6) (w 0x119e23384b492af 0x1ae24acc35d0655 0x17dc2fd86170a9e 0x5e60bc84b68a9f)))))) (q (q (q (q (q (w 0x185a4adc1b709bd 0x3824aec37306e2 0x13324afc01902e2 0xa241024961883e) (w 0x25960c083b492c7 0xb9a4b3c4890ba9 0x25ae17d89698706 0x80a4b6c36b05b1)) (q (w 0x146410e49419282 0x8140d3820292df 0x540df820492e3 0x25d64a080de92e7) (w 0xb624bbc17d0bfd 0x7fa41bc2d7106e 0x1aea4bcc1b5038e 0x25e42fd86bb802a))) (q (q (w 0xf5c4a683d092f3 0x135c4ad494d85f6 0x11dc29b85c292b7 0x25f60a2831692f7) (w 0x25fe1a7834d0eb1 0x26061e688fd1139 0x37a4c1c54d0ba5 0xeea0b6c16d0142)) (q (w 0x10ba4c2c29302fa 0x18d408449878852 0xa6e33a829a9313 0x174a1e1c3c305a1) (w 0xb04439498b86da 0x1e6c0df8886931b 0x7ac27b48878dea 0x26463308616931f)))) (q (q (q (w 0xeca4c9c30f05a1 0xeea4cac28306ca 0x266614389978302 0x266e04c83d90899) (w 0x267635c84d70bf5 0x25b24cfc5650bb5 0x21ea4b6c2c10142 0x135426e487b8582)) (q (w 0x268e09f80dc9343 0x1f1209ec13d062d 0x18824d2c5b9066a 0x15724d3c2c709ae) (w 0x4f41da470d8e1a 0xf741f7413d86b6 0x26a626a893a87df 0x10ba431c28710c5))) (q (q (w 0x10da4d5c7370d8a 0x26be39b89ad8d8a 0x17fa4d8c7b10b8d 0x24ca1b4c36b06d2) (w 0xb041b688730fa6 0x1ede23887b686d7 0x167c16880830865 0x1b1437b89b389ba)) (q (w 0x26de3568736936b 0x59e08081670249 0x209620e817f1049 0x1b1a3eac2950fa9) (w 0x26bc2e146af8d5e 0x1b4c33f49b988e2 0x11ac4d585c69377 0x5cc44049bd8852))))) (q (q (q (q (w 0x1afa4dfc2f70112 0x145408489c18c76 0xc5c03a8315062e 0x13742cf842e8a2b) (w 0x3724e2c50f1387 0x24ea4e3c4330d86 0xd341eb49c98a7a 0xa2445749cb8562)) (q (w 0xb6c10181bb139b 0x16bc0e788650e6a 0x2692432c01f0a12 0x273e0448479135e) (w 0x1afc4a781bf0c01 0x168c2ca842b11ba 0x26f4217853b0a56 0x1b14398850f138a))) (q (q (w 0x11c42e387370dee 0x1e7439c85c4929f 0x13ae2a484ea93a3 0x214c4e9c7e10aed) (w 0x219617a886493ab 0x1a4a4ebc7e70b95 0x108447146058c0a 0xb142fb44218566)) (q (w 0x27c30848e38586 0xbfc174409f8146 0x14b629689a88147 0xb9417381ed10b5) (w 0x174a181c30306fe 0x1b5c33e49a98b3a 0x276624484ce8cfb 0x215a4edc7ff09b9)))) (q (q (q (w 0x6c411648578572 0x22844dd869293bb 0x277e08883209377 0x17724eec27113b9) (w 0x17124f0c27704f2 0xa3c29c83b70f66 0x11e445489a493c7 0x191c39b48a98112)) (q (w 0x13ae27585da93cb 0x136617b829509b1 0x36a3f4c2fd0fd1 0x279e0b984310d86) (w 0x27a626e8807085d 0x3724f5c79b0d9d 0xf5a4f6c2db0cee 0x6043ee49ef856a))) (q (q (w 0x27c63cd84308fbb 0x20da4f9c5350aed 0xe5a4fac5a30b2a 0x166c41749e193c2) (w 0x167c27149f78882 0x22842d1844093f3 0x107448949fb814a 0x27f62de87ec9227)) (q (w 0x27f210dc95b0435 0x183401649fd8b76 0x79417446158c2a 0x1b4c3a289f693ff) (w 0x174a33fc67f0cf6 0x244e2ba89130b76 0x11140b0807b0179 0x7ac17640bd8896)))))))) (q (q (q (q (q (q (q (w 0x280619c83b293ef 0x280e42983630f75 0x13c2484c4ff1211 0x1ec44294a058fb6) (w 0x14c428588a4940f 0x27c64f886e89413 0xe62357c6af07e1 0x5d43df4a0b84f6)) (q (w 0xed443b80de941b 0x284629587ec941f 0x22ea3f1c7e30b8d 0x1fb245dc42708e2) (w 0x1712509c5550a9a 0x1c943f68a158b6a 0x14a450a4725850a 0xd941b387ec8a53))) (q (q (w 0x13742cc85c2942b 0x228e45185ca942f 0x228a50cc15305cd 0x12242754a1b88ea) (w 0xa4c0c183ba89d7 0xd540b283cc943b 0x101423486b8943f 0xfaa202c5c70b8a)) (q (w 0x1f7a1f5c4dd127a 0xb6a49ec92d0aa2 0x24a41f84a2191c6 0x11ac3f649298af6) (w 0x21404585f69447 0x276a513c0dd144b 0x1f7c2e94a298a62 0x28ae1ed84428fbf)))) (q (q (q (w 0xb72516c5af014a 0x1e62517c5d30fa6 0x12d2518c52b036e 0x12d23f8c5d50fe2) (w 0x28d60c08a3388e2 0x112a4fac2f513e9 0x184251bc09907b2 0x8a308c1cb038e)) (q (w 0x20444594a398086 0x20463d8879b08e2 0x24f251dc6f910a5 0x1b8424e4a3d89fe) (w 0x14bc2e24a3f8bfa 0x7141064a418b6a 0x291615685889487 0x1722523c16501c1))) (q (q (w 0x1ec43cd842f0b36 0x292e207858c9493 0x21cc0e785a109d9 0x176c0b185dc949b) (w 0x17942ed4a4f8ace 0x61c0234a518946 0xadc183820a94a7 0x294e0cb8a5294ab)) (q (w 0x295e12f825b09d9 0x171240bc305102d 0x2c41754a598b3a 0x267626a899c85d7) (w 0x10cc52dc59f09b9 0x16d429585c494bb 0x298645885c294bf 0x6ca531c07d08c5))))) (q (q (q (q (w 0x1752532c27304ee 0x104420d873f11de 0x15542e28a090e62 0x14c428587df0a9a) (w 0x205a533c5b30b52 0x16cc461481781d6 0x82c032820c9187 0x1cc41d3890694d3)) (q (w 0x169c2a8885313aa 0x7ac17449078b66 0x29b625085de94d7 0x220205fc159017d) (w 0x13b2537c18105ee 0x1bfc538c4d309fe 0xb42539c5510e62 0x169c5394a7586a2))) (q (q (w 0x242253bc5c314e7 0x16cc53b4a798b4e 0x27c425a4a778a62 0x134c27f84de93e3) (w 0x185c24785d489bf 0x137a53dc5ab12ba 0x15ac2ee4a7d8a62 0x2a061bb83ce94ff)) (q (w 0xf32541c9eb1099 0x29f2529c34514a6 0x208251dc5311476 0x1b343cd884d0196) (w 0x11c425a86e70dd2 0x2a1e19c8814950b 0x1f8a544c1811509 0x2a0c4594a8b8752)))) (q (q (q (w 0x109c54280d3019e 0x22423c88f8819f 0x11e436484309507 0x14c44ea46c98112) (w 0x16a424680ce93ab 0x16cc2988a3c819f 0x5ec23989f08b53 0xd942ad85d293e3)) (q (w 0x1f842e14a3d8b4e 0x2a1629884710aee 0xb9437f81c514e1 0x16a42bb83550e2a) (w 0x169c2a8853109fe 0x2fe03f80be8b53 0xb92538c53910a5 0xaf2546c1e10726))) (q (q (w 0x1c2a15ec20b14d2 0x1be42e5470b817e 0x1e6c3d888d8951f 0x11c454787f691b3) (w 0x118e23e8462951f 0x1cdc36286f71385 0x1b4c37d49c38b92 0x11e404488aa9523)) (q (w 0x1b4c2d24a93884e 0x2a5603382108b4b 0x1b4c3fd80cb0885 0x32e38087070f36) (w 0xba6174815f05c9 0x832065c0cb09dd 0x134c06544ef8046 0x1012065c3db0a02)))))) (q (q (q (q (q (w 0x134c44f440594be 0x60c25b46d38a02 0x2e422647078832 0x13be53484ee913f) (w 0x249a54bc4890fe1 0x77c27b49278a02 0x2a6e41489329533 0x218454ec0bf05cd)) (q (w 0x1abe357842e953f 0x2a860f0838905c9 0x2a8e1bf88fd008d 0x1c0e38187451265) (w 0x22552c37705c9 0x1f52553c3e1113e 0x1b9424c47d585ee 0x21dc06d4aa98c06))) (q (q (w 0x2ab637c85c89557 0xc92497c40f125d 0x88418f4aaf844a 0x279e23c89e69563) (w 0x2284559c6810d79 0x2ade0d881f0956b 0x116a0a8c04102a1 0x14043fb445b8b7a)) (q (w 0x1cae19d872a8b7b 0x6ba03cc2c500f1 0xbdc4c241af858e 0x26162db89bc8fef) (w 0x1fa2462c3351189 0x16bc52647e9800e 0x27ee2d889fa937b 0x2a3a3c8c5b10f21)))) (q (q (q (w 0xbd441b4a4d8a02 0x25e617a8978906f 0x26aa392c2970e49 0x11c42d985c7084e) (w 0x1e60428078951f 0x32a4f1c33913c5 0x2244f340cb8b5a 0x18e6179863893cf)) (q (w 0x8942a085630a45 0x158e0e2890c8a47 0x1cba3d0c7a10405 0x211c439472f8a1e) (w 0x2ae6448888c921b 0x22bc351841b07dd 0x37c0458a25014a 0x71c31686ad01c2))) (q (q (w 0x1e8434c81cf0396 0xa5400f82f70772 0x19dc16c43ef8a22 0x61632281848cef) (w 0xb940d982730731 0x109c47c464585d2 0x11a43f647a188f2 0x297c42985c70a76)) (q (w 0x189c0554abb8b66 0x1c40554abd8c36 0xd240ca88ce957f 0x147c18f4ac18122) (w 0x2b1608983209587 0x29863cd87b114c1 0x209a563c53d1385 0x2b261eb83d10576))))) (q (q (q (q (w 0x8a61bc8229063d 0x17462ea82690ba1 0x19be29e81bd0cdd 0xff2012c02500dd) (w 0x1132037c5430a82 0x10242c44acb87c2 0x15443ff44098b1a 0x247e042891e8fff)) (q (w 0x20c2443c08b110d 0x1cb2418c34b0226 0x17943c6472d86da 0x1712566c78f0f0e) (w 0x14c42724acf8b22 0x1db427f876a95a3 0x140c28687888ed7 0x29941cd476b8ed6))) (q (q (w 0x20d4192815b0dc6 0x88c1a580311012 0x13f61ef84fc8edb 0x1e323c4c5b3105d) (w 0xaac14e4ad38a62 0x234256ac8d3053b 0x1db431b4ad783be 0x29424b476d8696)) (q (w 0x1db4377824a95b3 0x24fa56dc34b0446 0x164c16b49499292 0x102c09a45a18b42) (w 0x27dc07382e495bb 0x7ac0d940e783d6 0x18bc06e49f78446 0x18da317c01f0406)))) (q (q (q (w 0x10c0208adf8736 0x2b861a589f715b6 0x92c0d9826b057d 0x88c1a58ae115c7) (w 0x2b8656d8ad70eda 0xb52572c9f70ef1 0x2b4216ac2dd0b2e 0x153a16ec50d037e)) (q (w 0x1c6432b8577110e 0x26d4101813f013a 0xc3c00f862f07de 0xa5428680950eaa) (w 0x11ac09c808305e2 0x14c40d2846508ee 0x1a5a1f7c1c50092 0x2543aa87dd14c2))) (q (q (w 0x1e1c47481390106 0xb5406682028c5f 0x1a5c33c86570772 0x20c04a875514c2) (w 0x13142ed40cd85e2 0x1ec450b44c58972 0xb5433c8a178dea 0x147426280f50132)) (q (w 0x4e4187840b07fa 0xfbc31780cd05a2 0x2b840e28ae505e2 0x6cc571806900ca) (w 0x88c3b6824b04a6 0x2b6c56b834b1062 0xa54286857313ee 0x18dc1aa80cd8a62))))))) (q (q (q (q (q (q (w 0x16a43c543ef8696 0x7cc38282df0f1e 0x88c1a581b314ca 0x43c56a8637052a) (w 0xd2c3b68223064a 0x43c56a876f07de 0xd2c3b68223064a 0x20c41fe85410f1a)) (q (w 0xd2c12586ef0f02 0x1db4129876d0446 0x7ca16fc34b0446 0x1db412581b304d6) (w 0x18da1f7c34b0446 0x43c56e44c58696 0x9b41f78ad504a6 0x88c3b684c511a6))) (q (q (w 0x1e2a1f7c2df0696 0x1e343c785b3127a 0x92c129827d0a4a 0x1c2456a87050ed6) (w 0xd2c3b6822307de 0xa842a18250898b 0x137e3ff84de84a3 0x94426283550c6d)) (q (w 0x1db416f83ef0e12 0x2b7a1f7c34b0446 0x6cc2a1826b008a 0x88c3b6824b04a6) (w 0x2b6c56b82df0696 0x1e02022c3ef13ee 0xc7c3b78355019a 0x88c1f78ad715b6)))) (q (q (q (w 0xe44128878d0696 0x1db416f8045063e 0x2052022c34b0446 0x33619c8a010f66) (w 0x94619c847113ad 0xb7e1748aa1008d 0xfbe162809d05b5 0x131642c87b310a5)) (q (w 0x16f2317c28d0fd9 0x1bbe26983db0f4a 0x12344178a1f0969 0x1c26160872c8e0b) (w 0x185a396c1cf05a9 0x6c40f7476d944a 0x1ffe42185c28f4b 0x1712418c531085e))) (q (q (w 0xffc3f649f78a72 0x25418488b887ff 0x2b5614a83b2943f 0x172a56dc1a705b5) (w 0xf6c21e45378a6e 0x1432481c295bb 0x5e620e8178800b 0x19fa0e1c64d127d)) (q (w 0x188c0554649891a 0x83a03ac0750212 0x22ca033c06700da 0x1e7426e406d8ffe) (w 0x164423888308213 0x52c06f420f8b2a 0x19fe1f084448c47 0x12a456fc56b008d))))) (q (q (q (q (w 0x2b861ca85df0bba 0x2942036c47100d9 0x149426e4ae38ace 0x2b9e1c682ec95cb) (w 0x2ba63c185ad0f15 0x13ba03ac14500e9 0x2404004414583ca 0x2bae4d5870e89df)) (q (w 0x1712576c595085d 0x77410649d393a6 0x2bbe1ca8804841b 0x2bc6023839511f9) (w 0x1b4227dc1eb09f5 0x23c0044af387be 0xd7c14283b295eb 0x2cc010804695ef))) (q (q (w 0x1dd257cc0f701fa 0x62c023406f80de 0x10241fe4afb833a 0x206605888188813) (w 0x20257ec30513fd 0x25143c74aff8222 0xbf40f28644928b 0x14564be85149603)) (q (w 0x2e4040884f113d 0x2c0e37c84e492fb 0xb42582c5b3129d 0x1dbc4a78b078652) (w 0x16cc17f80950f0e 0xbfc5834b098f1e 0x2440044b0b812a 0x16cc19d894e961b)))) (q (q (q (w 0x1e1c3c0878f0ede 0x28a584cb090ec6 0x205e58481e5102e 0xee2584c16f0969) (w 0x2c3e2ff893f0506 0x2c460b481770bfd 0xb4249fc293127d 0x9f45254b138692)) (q (w 0x174c1db84b70a92 0x292e39f869f0dda 0x11a58ac27b09ed 0x612472c11111ca) (w 0xa4c0c2405180a2 0x2ada58bc3b3076a 0xc941cc4b1984e2 0x2adc226884f02c6))) (q (q (w 0x28c17383e104ee 0x253a427c2ff016a 0x1e0c2d9884f0652 0x2c2c3b1484f902e) (w 0x2c6e5478ab78676 0x1e043c3876f109e 0x259c226484f8f1e 0x64407949678b36)) (q (w 0x2c2c5474b1d8042 0x2c8605a8450963f 0x202c586897d0011 0x213c1f08451060a) (w 0x112a40bcb21102e 0x119a225c0b507c2 0x18c40144678916 0x200e05a80f901ee)))))) (q (q (q (q (q (w 0x205c4018b1b0f05 0x139c225484f85fe 0x2544f887628897 0x112c3c1848d084e) (w 0x112e4278083102e 0x213e26985031391 0xeea225c44b0f01 0x265458883b5127e)) (q (w 0x112e2258786927f 0x25458f88030f05 0x29ac586497d85fe 0x27c617f80b51006) (w 0x26417383550f11 0x1b9c366873f0882 0x5ec2398427096a 0x123417f897d0ec6))) (q (q (w 0x205c3c589f10f06 0x112e3c387810896 0x3e604880ad01f1 0xfb2225c44b0f1d) (w 0xd743bb48178d56 0x1cfc486477786c6 0x11c43da490d8f46 0x1df43ba85bf0656)) (q (w 0xcae194834906a2 0x223dac2870199 0x29ae57f897d808a 0x1ed43ba832f0efa) (w 0x3b40788b0505de 0x2c6e1b1877881e3 0x1e043b7844b01e2 0x1b1c2cc810881e3)))) (q (q (q (w 0x2c7e02b81848213 0x1e1a590c2871401 0x14243c540f181e2 0x16cc4bd8a129647) (w 0x2c9e0578afe964b 0x3c404a832b05a1 0x2c4e04a8b128657 0x3c4225832b0eee)) (q (w 0x1de2078c76f0f02 0x2ca63c0832b85e2 0x112c0788b2b8ede 0x170421740f18f0e) (w 0x1eee3dd870e8b83 0x11cc1b1833b02f6 0x2ca43bc8763165b 0x1eea078c0f10896))) (q (q (w 0x3c43b747bb8676 0x2c9a078c7870f02 0x112c3bc4b27811e 0x2cc60df84e0965f) (w 0xcbc3be8b2712f9 0x1ec459085c70eea 0x2c863a587430d3e 0x1df4593c97d0ee9)) (q (w 0x236c582832f0672 0x11c459088cb0912 0x3c42258b290b66 0x3c63b78b2f06c6) (w 0x1e243a1879b085d 0xd8c3c1842708e2 0x3c63b180f1165e 0x2cba3c4c7b31185))))) (q (q (q (q (w 0x3c42258b29165a 0x244c33a829881e3 0xb5a14cc059007e 0x96c12f86759352) (w 0x3c6078876e9227 0x1e024d4c1cf0e11 0xebc4d840f181e2 0x16cc46587f10e86)) (q (w 0xebc1d08a8a875f 0x2abc1fe43af8b66 0x1f4c2ea49b18222 0x111a3e9c5bf0e12) (w 0xb1405440b38166 0x2a2e0ad811a888f 0x1e2619d87890769 0x2a2582c6c1085d))) (q (q (w 0x174a590c4270856 0x1e224feca1313fa 0xcec1da4b2d82f6 0x2a2c1924b2f82f6) (w 0x20fc4394a8b863e 0x3c60788786907f 0xbc414a85310989 0x2cd614c84b69667)) (q (w 0x12da59bcb0d05a1 0x60e0c183b900b2 0x2ce625b825f0531 0x123c5844b3b8772) (w 0x2cf604a87629613 0x2d061858b3f85a2 0x1dd43c18339151d 0x20c36288889687)))) (q (q (q (w 0xcec46182d10e6e 0xe6a5a2cb410616 0x18dc1928a6502b6 0x2d143c04b478446) (w 0x27e42174b4581e2 0x26224fcc6f70d8a 0x262621b8a7b00e6 0x1cda0dcc1b90bed)) (q (w 0x8544c44a7b93f2 0x1df41608849062e 0x1dd43b187070692 0x16cc39b86c50d0e) (w 0x122c39d86ed1612 0x1cc439f83631196 0x262619484710e1e 0xa3c207858d0f19))) (q (q (w 0xedc25b877504fa 0x1cf434f898902f6 0x174c2a4873b0dda 0x1cc439f85b306c6) (w 0x262619484710e1e 0xeda5a4c3510ec5 0x2d240bd8b399672 0x174c24589890462)) (q (w 0x1a7c3bc83631196 0x16cc398873f0e7a 0x1c3c39d86ed1612 0x1e040fa84710652) (w 0x2d14078844b0be2 0x29e47180a681e3 0x1e1a225c08d0869 0x14f450140f181e2))))))))) (q (q (q (q (q (q (q (q (w 0x29d604a8a749313 0x211a078c0f10f1d 0x2cec2e94b45891e 0x2d262478a129677) (w 0x11be2378413096d 0x1a9a00ac01501c1 0x1eea353c6e30566 0x29043174b4b88f2)) (q (w 0x174c5a485d48c5f 0x161e20785869693 0x1cba5a6c0891269 0x10044fc4b4f850e) (w 0x2d46005861493f3 0x1e5241bc8e3106d 0x1f941dc47958b3a 0x246220ec297083a))) (q (q (w 0x2aac1dc47e5808a 0x2cee5848b3a9557 0x1ec4245897b1691 0x1a5c3f8841d0e7e) (w 0x1f742d984710d2a 0x1dbc5a9c181052a 0x37c0fe895a96ab 0x1cf439b86090dee)) (q (w 0x14ec4914b578b86 0x2ac5ab89238a26 0xa4c0c08085144a 0x2d5e238848f0506) (w 0x20bc5ab89231371 0x186c31386170ba6 0xa0c14985d5091e 0x2842313c5b30fba)))) (q (q (q (w 0x170c58484b70802 0x1bb423385b308e2 0x189c3a187490f62 0x1f7414182930302) (w 0x189e197877c8803 0xca43ba80451235 0x1004169830f0c4e 0x161a200c76312ca)) (q (w 0x170c25b85490a4a 0x1e342d984710ba6 0x1a7439f87b10dda 0x60420086950d2e) (w 0x6043b7878916aa 0x16cc19c87b68803 0x17c43aa84010b0f 0x124371440181e2))) (q (q (w 0x173c3768a348e93 0x14342e18a850e76 0x1e2623885b30a62 0x1f7629d89f91199) (w 0x14ac417ca7b0b85 0x119c25b87dd0fda 0x1fb2233c4710b66 0x41c29d852b08b6)) (q (w 0x1e6c3d8891f0b86 0x18d423386e70dd2 0x1d2423885b30c2e 0x1d8c0c0836506ce) (w 0xd8c3bc835d0efa 0x18ac4df41078eea 0x41c044833b1022 0x1f9c38741078ede))))) (q (q (q (q (w 0x60414384710672 0x10043aa81070ede 0x20a42e1410781e2 0x122c20e85311692) (w 0x23b2200c5b30fe2 0x1a5434b873f0f62 0x1ef42e1441d8b66 0x107459d87430f62)) (q (w 0x1f74200878d055a 0x122c0fa84b7081e 0x1dd423885b30fe2 0x14942c48ad288b7) (w 0xee42e1854904fa 0x1cfc34f87b10ba6 0x116c37386f10dd2 0x1d540c085b308e2))) (q (q (w 0x116c2c3875488b7 0x1cac31f862a88b7 0x246407f888b0ec6 0xb9c43e88390132) (w 0xd1c17e82d10106 0x1d543ba877d0ef2 0x119e1ae836306aa 0xb9443e81e5154d)) (q (w 0x2d0c24482fd0b13 0x11c419c87e30ef2 0x8c43aa81810b66 0x116c1aa836308ce) (w 0x41e07885f1020e 0x1a7c3768b390ba5 0x1cc439e873b0e7e 0x191222dc32f0e1e)))) (q (q (q (w 0x3c43aa446783ba 0x2b4c35387628de3 0x2044530833b0a4a 0x1ba459a47bd88e2) (w 0x1d8c19d83b704be 0x1a5c3a185d30fca 0xd1c16880830f7a 0x1fc4247848b0eea)) (q (w 0x1ef623881810b66 0x123c3de845b0ef9 0x16cc23887f10916 0x60417982f70ef2) (w 0x1cea22dc2ef0de2 0x1e34398873d1496 0x11c419c89e30e1e 0x116c37881810b66))) (q (q (w 0x21f4277445b8be2 0x33c3eec78309df 0x1d5417b87790ede 0xbbc22d835506c6) (w 0x52083c0f1020e 0x1f3c42340158116 0x96c12f8a2e88b7 0x17341cf81068f9f)) (q (w 0xe7c2e686f0820f 0x12241aa85888de3 0x185c0e081b88b13 0x12dc12f80590532) (w 0x1bb42e983b7123e 0x1cec39f869f0d8a 0x1c3c398873d0e6e 0x6e60c084710b66)))))) (q (q (q (q (q (w 0xce419787bd0ef9 0x123c24585890372 0xebc3bc876f0f06 0x1bc417982f7019e) (w 0x212a0dcc471020e 0x37c0fd876f07d2 0x1bb404c8997096e 0xb9c37f869f0c12)) (q (w 0x1cf439d85cf05ca 0x1c3c3f187790e62 0xd8c1aa81810b66 0xebe48f85fa8533) (w 0xfa60048b470ee1 0x222a2c4c35d0ef9 0xfa41738099126a 0x20c2c4832100fa))) (q (q (w 0xa64194833905a2 0x17341cf835506c6 0x1f943b1429988e2 0x16263be83e98eea) (w 0x161c194832f05a2 0x1bc414c8b2d0f6e 0x6e62d981070372 0x247c0fd8abd01bd)) (q (w 0x182436287f7132e 0x1c3c39e87370d3e 0x1dbc0c08471151e 0xd8c177877905fa) (w 0x1dda0fdc36706ca 0x1a9a14cc76905fa 0xff42e7c78d0a86 0x1d8c47981130f12)))) (q (q (q (w 0xd5419083550eea 0xd740fa830f0efa 0xca419c833b0746 0x41c0dc86f103f6) (w 0xe8e1cf85cd01e2 0x1d9c3b4c9df12f9 0xd543bc82fd0eae 0xcec1d1829906c6)) (q (w 0xd740fd83290672 0x7ee37881b9020e 0x2c3a14cc9190ec5 0x1cdc34f86c5075e) (w 0x12429285c30e7a 0x1b8c0df81b70d4e 0x16cc3ba87630f1a 0x7d45a9830f0efa))) (q (q (w 0xcbc2c38b2d073e 0x1fc424782ef0f6e 0xe8e23885b30302 0xebe34e892f0839) (w 0x19cc3e780991249 0x1e3415683af0772 0x17341cf85f101e2 0x1e0c3ba848f0912)) (q (w 0x10762d987f1091a 0x10044bd873308dd 0x2912200c4710b66 0x174c2e185490a4a) (w 0x1b9c374873f0f62 0x107415683af0306 0x1de43ba84010f1a 0x161c1d1876f05fa))))) (q (q (q (q (w 0x1bc40c085f103f6 0x173407881b905de 0x11c42d98107073e 0x41e17b875481e3) (w 0x26e042809b1555 0x60e28c84570635 0x1e8c34385151081 0x158c2e941b98d2a)) (q (w 0x7ee3d1873f0e12 0x1e1a18dc17d0c2d 0x8dc2e243a381e2 0x16cc34487b11092) (w 0x21f403d8008846f 0x1d3416883af85ce 0xd541b18751020e 0x2b4173440185de))) (q (q (w 0x11be0d88008883b 0x158e20e82e5063e 0x17c617785878efa 0x1ddc3b88b47166d) (w 0x17341cf84010be2 0xd8c1ae835505de 0x1d4c1a3874e8803 0x1b8e1a387748be3)) (q (w 0xb9c05a888f0ef5 0x11e42e387370d8a 0x1b8c3b983510eb6 0xe841ae835505de) (w 0xd1c3b846e78b66 0x10042f886e70eee 0x42a200c36306ba 0x87a22cc4590856)))) (q (q (q (w 0x14b44ad823f1322 0x14f4014850f037a 0x1cdc33886f70cde 0x1d8c23c85c70e7a) (w 0xe9c1b3836506ba 0x186a014c5b30742 0xbe440286830092 0xd9c1b283630ede)) (q (w 0xd2401483550eaa 0xa61ae877d0802 0x87e26985031275 0xbbc1aa835d0b0d) (w 0xa658d87550052 0xe9e0de853509bd 0x2752200c3fb11e1 0x171a26fc55109fe))) (q (q (w 0x215c105452d88d6 0x17042de458785d2 0x17c62138adc8b83 0x24f2337c4770db5) (w 0x1a0e2d98907075a 0x29c2373c33b0f89 0x14c434146f18672 0x1bdc2de468389fe)) (q (w 0x1d362e287338e6e 0x1e0c3a7c44f11ed 0x134c27081f70da6 0x1bdc46584890ede) (w 0x1cc439b86ff0e7e 0x1dd20fbc4e707c2 0x1d463b186d394ea 0xe8c0fb86e7150e))))))) (q (q (q (q (q (q (w 0x1dba0fbc5b305de 0xa43aa81f70a06 0xfdc248878283ef 0x12242ab853b0e9e) (w 0x1bdc46585d30b7a 0x16cc39887370e7e 0x2d02248c4e707c2 0x1d8c3ba875386a2)) (q (w 0x12443738a870eaf 0xa41d182f90d0a 0x7d42d9875505a6 0x202c58641f783ee) (w 0xbe622780b51006 0x2b42248c33b0f41 0x1b9a342c53113a2 0x1d8a3adc4791356))) (q (q (w 0x124604180950922 0x2a1c29e81bd1605 0x109c3ad87508ecf 0x1e0c22789f08ee3) (w 0x1dbc28787670ee2 0x1dce2d983a30f16 0xb441a48a0b09ed 0x16cc3ad84910ec6)) (q (w 0x1e0c21385cd073e 0x1e2c0f282e505d2 0x1dce1d1877305f2 0x7de3aa81f705de) (w 0x249a3bbc47711dd 0x3f23c4c6ff115a 0xe7c59547a18042 0x2a1c29e87328f7b)))) (q (q (q (w 0x1d6c21387828f8b 0x1d6a3f8c44f0fcf 0x11143c14829884e 0x175424487f11052) (w 0x1d8c37387310e7e 0x16cc3e2877514ea 0x1e2c1f082ef0746 0x281a423c0290eaa)) (q (w 0x174c3ef8743075a 0x296c21a43ad8b66 0x1d6e2d9875a9097 0x1dd4194828f14cd) (w 0x1d8c2488a7505a2 0xbbc22787f10f06 0x2c444f144918b66 0x23404380050bf6))) (q (q (w 0x13742cf84d7086a 0x1cdc34286c50dee 0x14c437384790676 0x103c4ec487d8a16) (w 0xa3c3be8a0910de 0xb443ba83290692 0x1d8c0ca809514ea 0xeb42aa849110fa)) (q (w 0x15cc298850b0bde 0x2ca417783a30b9a 0x221d6c5b3073e 0x12242a488db1532) (w 0x1cc439f88cb0ba6 0x20a43f886e70f06 0x12463de85b30746 0x135413284770d6d))))) (q (q (q (q (w 0x1f0c42485d3085e 0xb04343873f0d8a 0x26143be87310e6e 0x1dd41948349150e) (w 0x2542d98a7505a2 0x113c3f8c783084e 0x1fc2437c2ef0746 0xeb4248876309ce)) (q (w 0x82a3f8c2ef0ef2 0x2be40f182a5854a 0x65404a886f0fe2 0xeb43c684910ec6) (w 0x1ef427382ef0746 0x7dc42387550ef2 0x1bdc52e40298052 0x14c42e287370d8a))) (q (q (w 0xeb6285868483ef 0x2b4c34183a10e99 0x1e2a1d0c5730b66 0xbbc1d08145828a) (w 0x1de417b876f018a 0x1d8a1d0c02905e6 0xd443be8491939e 0xbbc1aa83ae8d07)) (q (w 0x24e40e280ca875f 0x32e06282ef0f06 0x2a0c398873f12cd 0x243b1807b0dce) (w 0x1a162d980291232 0x1a140ee82230c89 0xe7c3a68525049a 0x16cc16783af0b9a)))) (q (q (q (w 0x1dbc3e287750196 0xbcc3bc82ef05ee 0xcec2c440cb8052 0x32e3e280cb065e) (w 0x32c16883470d05 0x1f141f08775055a 0x1e3417b876f05de 0x32e014878b0742)) (q (w 0x43605b810d0101 0xbbc06581e50b0d 0xbcc3bc82f70ede 0xa601483a10f1a) (w 0x1b9a065c1c303a9 0xcec3ea81c38f66 0xb3e0e6876c83ab 0x2d2a1d0c507074d))) (q (q (w 0x18c406d43a782e6 0xed40a18b16875f 0x11fc4d84507932a 0x11ac482458788fa) (w 0x294050855708ee 0x1ec439685d30b8e 0x1a5c3d1873f121a 0x23e22abc5b30d2a)) (q (w 0x1cc43d1872d018e 0x162623584290b8e 0x1e8c4868ad90e59 0x1b5c28489bc8c63) (w 0x174c3a587470d02 0x171c23b87ed0a26 0x1624318873110a6 0x1fdc0b586030dca)))))) (q (q (q (q (q (w 0x12c42ab8995076a 0xd8c2d980290746 0xa5c0b58a228aaf 0x2bdc1da85c70a52) (w 0x16cc4bd836310b2 0x162600f82028a53 0x1cdc36286f71389 0x14c4322c5c30c63)) (q (w 0x146c37a821a8d07 0x149c26a87150e2e 0xd7414a8a151426 0xd941b386170cc2) (w 0x15ec4a88b1e8437 0x1cfc34f86d90772 0x1554398873d0e72 0x16cc2e182950fbe))) (q (q (w 0x4442c3813289ab 0x50c14b81848a37 0x232c1d983b50aaa 0x1cf439f869f0ba6) (w 0x80a330c5b30e62 0x14344ad801f1292 0x1bdc32f836506c6 0x1cf434f87f70e6e)) (q (w 0x14c414a85b30b8a 0x1cf432f85888d0b 0x6406b46d78a1a 0x192c3288a25007e) (w 0x256c17681d90132 0x1b5c30486f7038a 0x35e286873d0e6e 0x187a26ccab909b1)))) (q (q (q (w 0xee41f688ef02d6 0x1cfc34f86ad1196 0x1b5e398873d0e6e 0x1fb42fd816b0135) (w 0x1b5c2e1846b0d72 0x24a40db84110836 0x1534014801f09b2 0xa5428687df0aaa)) (q (w 0x20dc30b409b8b66 0xee44b9816b02fa 0x1cf43d1869f0cbe 0xfc32881d90e62) (w 0x5ac0be801f0406 0x197c37b83b912b6 0xa439e87370d3e 0x26a0ecc50d052a))) (q (q (w 0x26e34b86f505ba 0x764592846b0b85 0xee42aa816b02fa 0x6a40eb41d98fbe) (w 0x115c35b42dd862a 0x21ec18b85d31196 0x16cc3d186870e7e 0x141c46544118582)) (q (w 0x1cc439e873f0d3e 0x11e45a689be89b3 0x157428b84e28ca3 0x20dc2e98713037e) (w 0x1cfc37b86030c2e 0x5ac0be82830f46 0x280c26287310e6e 0xd8c2d980290b8a))))) (q (q (q (q (w 0x138e0b589768507 0x5cc04483af0dcd 0x1d1e18e812e8daf 0xfc43878a5f07fd) (w 0x1cc43fb8955132a 0xffe00f86950d52 0x1aac3cd86f50b81 0x170621383db07da)) (q (w 0x289a3b6c41107fd 0x1fdc4b88617013e 0x1fc634f86090cbe 0x232a35bc2670d6d) (w 0x1acc3a583ed0876 0xc64132896e8877 0x198e2fd85f90cc6 0x28f402a85130eed))) (q (q (w 0x214c38788cb0ba6 0x1ec43a283b3076a 0x1b5436787cd0d3e 0xd8c2d98029145a) (w 0xb5416181d680ab 0x1e8c32688a10a27 0x1f3c14687310bfe 0xd8c2d980cd150e)) (q (w 0x1a542834745814a 0x1f360b289308eef 0x1f2a41bc17d0ce5 0x1cba3e5c9bf10ee) (w 0xd8c06548479126 0x1cfc48485d3034e 0x1cc414b82850dfe 0x16cc4298a3b09be)))) (q (q (q (w 0x12065c5510a62 0x297400b84d7010a 0x1644683f109ba 0xb6218dc16b0635) (w 0x1b6c050864b0a26 0x75a26fc54d1426 0x135c2d086db0c96 0x2672289c4dd1342)) (q (w 0x297426e80850116 0x23243c4464b8a16 0x280a3c4c3db0d9a 0x1d1629e874502d6) (w 0x21641da87cf106d 0x1ada3e7c3630b66 0xb542e98a5f08ee 0x1e8c39f87b111b2))) (q (q (w 0xa43e786950d2e 0x1b0235bc3630b66 0x1f3e21387fb0f12 0x276a41bc6f509b9) (w 0x14c42698551052a 0x1dae273876b0ede 0x21be23b853b0b85 0x1c3a3b5c76b0f19)) (q (w 0x1a0a3fbc7f71446 0xeec1b38b1f08f2 0x155439e869f0766 0x16cc4ea8853114a) (w 0x22341c50d052a 0xd8c26a84651582 0x1d8c58580450ef2 0xcbc19d87750efa)))))))) (q (q (q (q (q (q (q (w 0x1d5428686830672 0xa41d184b115a6 0x1a0e17f856289ab 0x86a26ac4d50edd) (w 0x25ec2e1846b0e92 0xce41d2877501ae 0xd9c342877d0ef2 0xd541ae836306ca)) (q (w 0x16cc0ea8763052a 0x26c0ec40d78a1a 0xa4569850d01ae 0x13543b582950b66) (w 0x141c2ea409b8ede 0x26e04d878c83b3 0x1d8a10dc2fd0ac5 0x109c10d83490eb6))) (q (q (w 0x1de417e82f90f06 0xd541d187550efa 0x86e04d836306ba 0x2cda17cc30b0ee5) (w 0xe96185834715ae 0x2c840eb81ab0f91 0x1df442087090582 0x193417c8779074a)) (q (w 0x1d543ba85ff0c4a 0xecc2aa828f0f16 0x1cfc34f892d0ba6 0x1cf40bb81690f46) (w 0x11e437387bb0e62 0x16cc0fa80290676 0x1d8c1a48b4083af 0x13563a9876285f3)))) (q (q (q (w 0x198426a86f10ee9 0x1d5417c877d065e 0x75c1d184b10052 0x1bc20ebc09b0436) (w 0x86e19c828f10d6 0x1dd217cc30b14e9 0x141e07f84d59072 0x190c1dd8125051e)) (q (w 0x11e4373873d0d3e 0x158e0b980890676 0xd24326c3e905a1 0xce406546618ec6) (w 0x158c44c878b0cc2 0xa43be877905fa 0xd741aa85b303ea 0x32e0eb809b06c6))) (q (q (w 0x158e02285870011 0x1a161dc87cd0af5 0x122434285750009 0x1bdc36c88cb0ba6) (w 0x1cfc34f86ad0d8a 0x1cc439e87370e72 0x86c2d981f50746 0x1bd428940058052)) (q (w 0x1a5434b87a30a27 0x155436d831b0772 0xa449e87df0a9a 0x1d0a2a6c46b0b66) (w 0x16cc49684d3106e 0x1e6c37a864a8aeb 0x7d42e984df0cf2 0x170c235897b0ef2))))) (q (q (q (q (w 0x1a0428944df8b66 0x15d426f874b0e86 0x7d42a68297050a 0x11ac4bd87790052) (w 0xbf400285b30b86 0x4cc3ec8a6a800b 0x78c58a428586a2 0x13fc3c582850312)) (q (w 0x2b4c3b48563000a 0xe8c1f4866105fa 0x3142e6839f0bde 0xe9c3b183510136) (w 0x32c10d877503ae 0x119c48c40058052 0x60a142c2fd05a2 0x232c2e9864f013a))) (q (q (w 0x1cfc42083171092 0xb042d987a30d0e 0x1a5439885288307 0x1c240d4884888cf) (w 0x119c3d186870306 0xb0431c816b02fa 0x1df419782850ef2 0x1dd43b18351000a)) (q (w 0x26c0fa85cd073e 0x75c06583a70436 0xa5c1dc40058052 0x143c6409b82fa) (w 0x5cc04480da800b 0x2ee05d80468197 0x1dba0c1c59f0869 0x9c43d241a98a22)))) (q (q (q (w 0x9c61a688c083af 0x3e2142c347103d 0x16b42f840f985fe 0xee617f841c852f) (w 0x2b2220ec34b0b0d 0xd2c28d44678bce 0x144e28086ee89bf 0x2d4228dc34b11c9)) (q (w 0xdb43e9404b8096 0x15361b8891c8a53 0x2ad22b1c5010b81 0xd2c3b445758b62) (w 0x170619c862e8b0f 0x14a2289c5ad0a25 0xa2c1d045298b56 0x170614085c08743))) (q (q (w 0x1862299c5331095 0x72c33a45ef8852 0x72e39f87a30aaa 0xb042df82dd0e11) (w 0x15562b9800485bb 0x27c4227820f0f0d 0x17343bc89450f16 0x1d542aa85ab0b4e)) (q (w 0x169c56980d6841f 0x83c17b8573000a 0x2405c8afe81af 0x86c3ba83e9008a) (w 0xbdc2e6894501ae 0x83c2c881d50ec6 0x2b3a05cc573000a 0xecc34b87b115a6)))))) (q (q (q (q (q (w 0x2e43be835d065e 0x14107829505ee 0x29a416f40b98ae6 0x2206bc2fd03ca) (w 0xbf444a80d71602 0x1e2c05c876f03ca 0x169c2e6839f128a 0x16ac3bc8573000a)) (q (w 0x192a002c573000a 0x2e6298883108ee 0x35e17986770195 0x22620eac2fd13fd) (w 0x298c1fe420f85fa 0x4d426f8163006e 0x9cc11281890736 0xde08889df064a))) (q (q (w 0x9ce3ba83470d05 0xd5417f88850fcd 0xd8c3bc87550b66 0x1d8c1a4868285bf) (w 0xd543aa877905be 0xb7e1ae877d06c6 0x1d3c37384891055 0x200c04a83e10ec6)) (q (w 0x16cc17f83a3089e 0x1e0c3e287708737 0x16cc17f878b0736 0x1dca1cdc75505be) (w 0x1d5417f839b09ce 0x155629d84dc8737 0x29a2f8c7c50ead 0x29e30b84270896)))) (q (q (q (w 0x111e43984470e59 0x29c22387c50ce5 0x28f442c8b110c4a 0x1e8c39f869f0d8a) (w 0x5dc398873d0e6e 0x2d2c23c86e702d2 0x16cc00280290676 0x18665898762888f)) (q (w 0x18be3aa878b088e 0x109c3e4844b11c5 0x15741fa8517092e 0xfc30b86e10e22) (w 0x175442c825f0c36 0x1cfc34f86c50ba6 0x5dc398873d0e6e 0x2d2c23c86e702d2))) (q (q (w 0x12c401480050676 0x186412fc5b30746 0x112e3aa862f09ce 0xb1431280a70151) (w 0x21cc3968a3d127e 0x1e8c39f869f0d8a 0x5dc398873d0e6e 0x2d2c23c86e702d2)) (q (w 0x29e2d980290676 0x1dd402284df0011 0x1d8c04a81950f6a 0xe8c01480a70153) (w 0x1d543bc844b0fe6 0x137e23e83fc858b 0x1fcc162825f0151 0xe8c01482df0896))))) (q (q (q (q (w 0x2a61cd87790eaa 0x21cc29487a30eed 0x1dba12fc2c1039e 0xb7c223825f0be2) (w 0x1d541d184b10052 0x1df4197839b0ef2 0x96c48a42c58152 0x1c2442485d310b2)) (q (w 0x1e8c343873f0d3e 0x5a40bb87310e7a 0xa40028b4b0dce 0x5a619782c10b66) (w 0x256452084110d29 0x11dc3698177865e 0xa400284d90b8e 0x1d8c19785b30962))) (q (q (w 0x111e1d1875502d2 0x61434b86870279 0xa3414082370e62 0x14f40668a871406) (w 0x5a4223876f0eae 0x12c401482df058a 0xb042d987550746 0x1df4197839b0ef2)) (q (w 0x29c0b4413d8152 0x1a543a181d8814f 0x297c18b84110d12 0x1dd41a8813301fe) (w 0x171c232847702ee 0x97c26c8095032a 0x4f43f980a70ec6 0x2a43be82c1065e)))) (q (q (q (w 0x12c401482df0b66 0x1de43aa80050746 0x194c38940a78736 0x99c28c82dd0aba) (w 0x1cfc38488490ba6 0x2a616087a30d0e 0x1e1c3b78ab7129d 0x2d44f8844f03aa)) (q (w 0x1d544a2878b0ef2 0x29c2c885a70b56 0x2acc43940a78b9a 0x28142e9413d89a6) (w 0xce429e886282d3 0xce44c4417785ee 0x7662d581fa830b 0x62401888ff025d))) (q (q (w 0xe2c1c482a1008e 0x283c34f843a83f7 0x143c17b8237876a 0x26dc2e2425f803e) (w 0x1d8a162c53b07da 0xcec16ec7750b0e 0x107401b42df8672 0x19443b382dc806f)) (q (w 0x1dbc1c4c50f014e 0x1d1c394438b86aa 0x1d8c1f481fa8737 0x141d383890f1a) (w 0xbdc3da8775068e 0x7ee3b7838b014e 0x1dd41a383a70c99 0x29c17b87b50713))))))) (q (q (q (q (q (q (w 0xd8c062839f061e 0x1dbc05381fb0ef2 0x1f14414866083f7 0x1e2c17e830f8b66) (w 0xd543ee8355041e 0x1f443c5438b85fa 0x1e0c1ef82fd061e 0x79453480ba861f)) (q (w 0xe22208c2fd03aa 0x1e2c2d387c50052 0xbf455080a70822 0xff2187c38b061e) (w 0xe261a588f5158a 0x125a1c5c30f03f5 0x1f143a2855d07ea 0x232c2e987110dc2))) (q (q (w 0xa0439f803f0c36 0x334398816b02fa 0xce454381850436 0xd8c05382f30b66) (w 0xdc00440cd8b56 0xe7c1d38763008a 0xd8c05382f30b9a 0x3343ba83470ef2)) (q (w 0xe2c3bc81f50962 0x53424b403783f6 0xed4507869f0876 0x14ac36d86dd0636) (w 0x1d3451e88cb0a76 0x143c17b85b30b4e 0x8da066c985003e 0x1fda0a6c32f06ba)))) (q (q (q (w 0x1bd43d8899510a2 0xfc435986ab0d3e 0x5340b284c9081e 0x122424a846508ee) (w 0x109c46585d315d6 0x17343c1894508a6 0x7c1ae85b3018a 0x143c4c283ff0e7e)) (q (w 0x53605382f7065e 0x297c03b82c70f31 0x1ec4443831710de 0xed4507869700ea) (w 0x17f203bc2f7065e 0x186c1ee8559058a 0x125c36f86e10d4a 0x6162d988cb0ba6))) (q (q (w 0x11940998083138d 0xc5c57580ff00ea 0x5f40c285970b2a 0x10e403b816502d6) (w 0x1a1c39f80cd029a 0x1d8c4c2835107fe 0xcbc25885b30f96 0x1ed43ba801f0a1e)) (q (w 0x1df41ae80a705ee 0xd7412f4075806e 0x17343c18945065e 0xb4c03a4077814e) (w 0x14ec295876c80eb 0xd742ab8283130a 0x2ccc2d5850f05ee 0x1dbc03a8779065e))))) (q (q (q (q (w 0x1d601b877d014e 0x1e2c0f282a50821 0xa42d38945019b 0x143c685cd05de) (w 0x21404586628053 0x174c3fd8815092a 0x1e6c3d889a71196 0x1a5434b86870e7e)) (q (w 0x5a20a6c4270b66 0xf6c339855b04b6 0x142d985010f8a 0x8c02d813082d3) (w 0x7943c980bf1272 0x9f40b4878b03aa 0xed41d9816502fa 0x2bac232814d12aa))) (q (q (w 0x17343c18945084e 0x26140fa835d018a 0x29c4e78763065e 0x254a0b4c2fd0052) (w 0x1b8416884970106 0x297c3ba85fd06a2 0x18b4465881510de 0x1a5c34c873f0f62)) (q (w 0x6162d980a70d2a 0x19cc51e87db14ad 0x16cc26985010f8a 0x28e43c941d5800a) (w 0x9f40ea878b0822 0x25541da83b302fa 0x7d41ae80c5030a 0x273c3b1832f130a)))) (q (q (q (w 0x10e417e8029014e 0x169c066418582d2 0x1e3417e8169030a 0x255435b40cd800a) (w 0x29402a814d0e8a 0x26144e7800506ba 0x1562d582f3065e 0x280c1da853b0371)) (q (w 0xb04197835d0b66 0x1b8424b8528829b 0x297c33985fd04b6 0x2a4398881510de) (w 0xcbc1ae85b303aa 0x2a20b4c5ab000a 0x1a543f6873f147a 0x131442c853b0a56))) (q (q (w 0x5340b5817d02d2 0x1de417985ab00aa 0x144e78985019a 0xcbc1ae85b3014e) (w 0xdc3be807503ea 0x25141d140378962 0x37a02ac0370b9a 0x1cf43048a6f157e)) (q (w 0x28745878abb0c4a 0xd9c00f82f70302 0xa4c4ba407586ca 0x1ec431686591576) (w 0x60403a86970d32 0xb4c00f850f05ee 0x1d61b2836706aa 0x1d8c1c480050b9d)))))) (q (q (q (q (q (w 0x1dd41aa80750676 0x29c2d9876f02ee 0x1e7457240758872 0x164c57686c70d4e) (w 0x1407884710f1a 0x15403a8b2d0ec6 0x5dc3ba850f05ee 0xdc3c385b30ede)) (q (w 0x2d140554005814e 0x14ec23480710a2a 0x214c3878a6f0c4a 0x1cfc3d8862d080a) (w 0x1a5434b86990d0e 0x2cb44b28a0f0872 0x1df41ae832f00ee 0x6042d982d3000a))) (q (q (w 0x7c17b80370f0e 0xe8a002c0a70ede 0x1402ac7790b56 0xbf42774005806e) (w 0x1d6187800480e3 0x16cc05380290f6d 0x1d43be835d065e 0x15400280370f0e)) (q (w 0x250406e4005806e 0x1afa014c6090cbe 0x27ea01bc53f0a5e 0x15632488a108b6) (w 0x1d61a483470eb1 0x18ca03bc7b10c65 0x13409440a98b66 0x2942468054809b)))) (q (q (q (w 0x2ae0ee800880ab 0xb640e981d1115d 0xbfc44240cd85ae 0x1dec1a4875c81bf) (w 0x536235898681e3 0x26742708a3109b9 0x76c0d94169829a 0xb1c10b884882ef)) (q (w 0x6e62db852c830b 0x20ca0e8c4770a6d 0xd5416e41d58bca 0x16dc23585ee83b7) (w 0x11dc29d85ca83f7 0x86e0dc8a5f0fda 0x8de40886e91465 0x96e36b859b13cd))) (q (q (w 0x1e6c3d888b10dcd 0x49212fc3bb0d2e 0xa0e23c863f0a0e 0x49432086c51161) (w 0x224373883901fe 0x3fc41c429388f2 0xa4c39e8643024a 0x76c04484790eea)) (q (w 0x7543af41db86aa 0xd2407887650ec2 0x16bc2af40f18622 0x238c26d86470c3a) (w 0x756045842d144a 0x1e3c149cacd0bb9 0x3445781a511aa 0x36c070804b048a))))) (q (q (w 0x16d40ea82130462 0xc7c35f80370426 0x11ac238835501e2 0x180c389861708ee) (w 0x345548692801b 0x1ce436686090ce2 0x1704398873d0e6e 0x14238846b08ee)) (w 0x76c12e828d051e 0x4b86c2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1040449),(6,96128103875905297567227558600167414448933278785590284109829669053392622919696),(10,10330428905398617710597),(18,62870636630567371377090700),(20,71948319382800753954309799666289639432),(23,3166831054731258442075770483596567635896172548),(27,224307687669805),(31,222654191878160),(34,102815948365981),(37,254546664050825593135888825867859782762521),(38,703177749821777115434740514833),(40,29015916919841163728584713),(42,314472436869225418940884639769),(51,941353488532947089),(54,549498534677331988),(55,132507057733676),(56,118210252169385),(58,103916398542876),(59,229256362598460),(60,1860016884418813971),(77,96718234826099056733003793),(79,26295833830209098598187012),(81,100616455266454),(83,8523358232),(84,208915733028924),(85,100616656707730),(89,8191327264457341788313),(92,107606942281173402030587929),(93,968374536876777616),(94,7969961822626277163157),(95,117658147291287),(97,117659959255191),(101,10330469446041399926806),(102,51509978416033109481407974467386343428),(103,572010484828938265),(107,292173496603562473209509126166),(111,118210252169369),(115,8523251546599267180693),(116,55617081717386495095152791),(119,10805747849),(120,470474343573071094389687369756),(124,972878135094829192),(131,83567246254121),(132,187474987810920),(134,824246153520513171),(140,120409073926299),(158,2474746156627640541825197379305513),(162,828762948092756070),(166,2785371),(168,103366643687583),(179,703177749821822150881258446868),(180,107606942200088264483946500),(182,84628386293606159665537032),(187,96218677321891),(188,12987016787981905403921),(193,186923621253140),(194,94905362591999278646140963),(196,123706736386205),(212,11275214953),(215,124825391170226766032961571),(220,25502113852),(225,176479804071965),(229,8376949638745599293726225085095977),(232,208914793209916),(235,100067035119783),(236,1022608292601829319867101544503),(237,56519680427473260985450521),(251,549501283925983252),(253,235851553136666),(256,732891937394475107832152924165),(262,828762948092846216),(263,127006345191593),(269,1711400846836875280),(271,1603340847884378153),(276,1058452027922145455),(279,128655344099495),(283,436900844928237588),(291,3345258796717459880927393157022775789674954756),(296,32644576090710052696334368),(301,292764764051021846),(303,227800614486940225120233562132),(310,12819243169),(312,106114483298452),(313,855786745819766828),(321,1032499423639791367888086212628),(322,1062952328209211555),(329,9408911438765246775392),(331,188023401332823),(332,10872856604),(333,122105640140007374858846224),(334,97318390276254),(336,132503030833310),(339,132504104607902),(350,72542633555360055442088102),(359,255028041021438563209288261648),(362,11437260579666835849238),(366,104466154356764),(367,104466154528829),(369,869295345141883030),(372,101167352037535),(373,7010591510957521100953),(380,95119098486937),(385,1040437629076840592),(397,1765446791144415257),(405,100059920670761),(436,1783460091014864912),(437,38387564200828335626313769),(447,106115691372688),(458,140200551833744),(461,31739131955413126791707473908874748044),(464,572019281995604009),(466,1040434329870999705),(470,67077793087524),(471,14056671203339675025428),(476,104465886814355),(481,1157531219925631124),(500,102814336778268),(501,486445940937982022),(503,93696104703966974746763283),(507,222658218901580),(512,71031402511887018530930834),(515,9445818464106203160752),(516,9445818464107075682480),(520,1040449723704918185),(528,9445818464105129156753),(545,1540295949585793046),(556,1270060728543592475),(561,1013431976647172250),(563,9408924951217557668000),(567,11476983954),(577,15034196124),(578,121510666272797),(579,140203907670182),(584,10469466137),(618,104466155257900),(623,1053966022695551133),(625,1783461189653897241),(629,7261736540480787026938862326505542),(631,968378385838825641),(637,127006882062499),(638,130857387606182),(649,59380540825638),(653,463042169349179571497212215443),(657,1085496718316232877),(659,13577375657532494512176),(665,107606942240636057716105236),(678,314473646385201228491623096361),(679,2292187135104995111894308496736260),(682,195720049868877),(689,56630687801352),(698,2474696634190365848155684715511833),(707,104466155413661),(708,89464347826477860678582297),(720,11437427216151650689062),(722,12655015938597054988338),(724,6789226047683496304688),(734,23891640423),(736,114851273619632348413141022),(744,14093884496544902397999),(762,213862125879372),(763,216056316706820),(764,27202085455049552476389380),(765,218255339962372),(766,220459195646028),(767,217706389553168),(768,224852409729028),(769,224853215133712),(770,29319919527919613047472153),(771,3514709),(772,3547417),(773,124824800887933254664339481),(775,3219725),(776,16624242828372074685399044),(777,3350797),(778,22971287808256118655918084),(779,215507366297616),(781,220455168622608),(782,128452869835063674763231274),(783,3763523139640452431888),(784,15385134061506068627506),(785,84627131914996503032307720),(787,12482781245),(790,3449113),(792,209464213602345),(793,208915397484604),(794,3219739),(795,855787295844180131),(797,3350811),(799,3416349),(801,3547421),(802,67077457805353),(805,107606942240638256605134873),(807,14093884494345543311407),(812,3449129),(813,96716463925156082222342169),(815,3547433),(816,102816685588508),(819,3350827),(821,3416365),(823,216061149159514),(824,3547437),(825,33851730937318615227285520),(829,3449143),(830,2941239),(831,126458737131735),(832,3547447),(835,3383611),(836,3416379),(838,3219773),(839,38083487868852574695440400),(840,3350847),(841,1540282755446136857),(847,3547457),(848,3187039),(850,3252551),(855,468424944284991496),(856,3514697),(858,130857387352233),(860,217710416576588),(861,732891937394506636878170759173),(862,15938536383717355175986),(863,224307486343244),(865,2793753),(866,3449173),(868,486433843759521817),(870,3383639),(872,140203907670214),(873,101165607100460),(876,3481969),(877,216061149134924),(881,12685107244),(886,3514721),(890,3416421),(891,3449189),(892,3121509),(895,3383655),(897,13245334264205453803579),(898,520009946601979083047069390682692925489239),(899,1585320401322909713),(900,11437553315291949621286),(901,77076917049169904617586839),(902,14462751817976563679278),(903,208915732856892),(909,8043699254927570722989),(910,7121285486199130292377),(911,549495785226911764),(912,192967377928208),(913,9408924974859540627601),(914,940868585332049364775074144286),(915,77077913344507014825640081),(916,6899875012220955107473),(917,10478187518766954528788),(918,93695551328666912121233430),(919,10920724719606486605832),(921,25569362023),(922,732891937394538162075562434568),(927,3383679),(928,111225344855152482161369129),(934,67077457895484),(936,101165337772060),(948,855787295844180125),(964,124828380101253197311172690),(968,846844682090599974905636642838),(970,124826129305711439486836758),(971,9445818464106471301265),(972,3911115109376611991556),(973,3416405),(974,3481957),(975,47189459978138878384724701075998933008),(976,65288783422205408773832849),(977,3383607),(979,8818030112621461872681),(980,828759099802132625),(981,828759099802067089),(982,9445602264933595480233),(983,77380144799411771899379857),(984,3416445),(985,3121473),(987,36875816459364554148085785),(988,97019691495217125602263052),(990,100066832949305),(991,1585320401456857117),(992,186922815430676),(993,15237560108916392214578),(995,3121467),(999,6789226042735022759956),(1002,96718234826097956214775833),(1003,12987079838376689066016),(1006,855785096552456278),(1008,3121521),(1009,4501442454832206544928),(1010,102815948316821),(1012,963870936913961112),(1013,192971404951628),(1014,3911115109377417396240),(1015,1004422574141300882),(1016,39553047817446948699326158381763602274891329503236),(1017,12416393256),(1018,3837193009700528226316),(1020,869289847181066376),(1021,22817726484),(1022,1148524020469555354),(1023,187474920702044),(1024,106114751733918),(1025,7969961814929762885780),(1026,855784545856987280),(1027,2924885),(1028,106115691405456),(1029,828762948092846230),(1030,106114483298440),(1031,209464213700706),(1032,229254684442644),(1033,208913383784507),(1035,228705398472712),(1036,1148519072331456665),(1037,1085468676877262984),(1038,105014837387408),(1040,186923151450132),(1041,869297544769233046),(1042,1585329197751148561),(1043,140200686117008),(1046,1148520721666203798),(1047,67077457805348),(1048,67077793349714),(1049,1153061707440644286),(1050,140200551866512),(1053,94905178138069340432818202),(1054,767561209928672056132652630020),(1055,7708083203345226032112822756237353),(1056,11437553315291949621270),(1057,3121493),(1058,3394493675977620979744),(1059,267426482623203653516100141064),(1060,94905362591999278646181930),(1062,1540295950055694358),(1063,195719982325801),(1065,208915732987964),(1066,111225344855152483302244369),(1067,132503030800542),(1069,824254399589310608),(1070,132506923622598),(1071,9445602264932320223377),(1072,869298094726373530),(1074,6288279868767143998676470635765785),(1075,89464310932993562019962916),(1076,14021128836867210838052),(1078,3984789486336393797680),(1079,25502367821),(1080,4169256927073489313837),(1081,93695551328666912121307177),(1082,114861087431616193333002276),(1084,3514649),(1085,93696104717478324525719593),(1087,855784545856987286),(1088,10330428905398617710612),(1089,436879952932216857),(1091,1878058221969809413),(1092,186923486519316),(1095,22817767511),(1096,2924841),(1097,163284725334052),(1098,968375087236694163),(1099,1585329197751697440),(1101,97020097332607142351749161),(1102,106114751766686),(1103,999917328065290387),(1104,93694961032856553415655449),(1105,34156139369258139599208496),(1107,231454446256226),(1108,45083936399385),(1109,4501491993327924903956),(1111,16624427273292065200537604),(1112,186925231865876),(1113,186923486953492),(1114,486445940938039316),(1115,3984965144864071508004),(1116,106115221397652),(1117,549492486692110356),(1118,32644797411105990808772644),(1119,160950341060645181805954252808),(1120,106115489931412),(1121,1711437683899203613),(1122,208913719320605),(1123,84626873656072022442270728),(1125,1720444884563509310),(1127,66497856896837421186056339),(1128,102815948390563),(1129,6936818041613744103564),(1130,131403183644834),(1131,22818021468),(1132,27985150012),(1133,999917878961709203),(1134,195720049745956),(1135,208914457788499),(1136,77378373745322217379725465),(1137,216057726263300),(1139,995415926924345531),(1140,130307162087642),(1141,1603468391300694052),(1147,8191327264457341984921),(1149,1148548761964437694),(1150,968378385838825631),(1152,968378385838825619),(1153,732891939128536614101445804040),(1157,77077913200372033326022816),(1159,544759510679549847462653173900),(1160,180324604911624),(1161,7748648029807043521338126113316911),(1163,195720653414436),(1167,186923150942227),(1168,84628386293598462681448465),(1173,1612345296145539113),(1174,14093884496544566927422),(1177,14093884491596093177915),(1178,18858344468),(1179,963857191877664917),(1185,147891428212812),(1187,186923487027220),(1189,14094172729670101811310),(1190,9445818439364976763040),(1191,67076719345705),(1192,14093884496544901898271),(1195,186922413170708),(1197,1603340847951454243),(1198,1765480877145907216),(1199,84626873593023827017891857),(1200,77380144799411771899748512),(1201,732891937394493123879929782280),(1204,1148524020201087126),(1205,140200686051478),(1206,93696104717478324525588505),(1208,89464347826477860678557704),(1209,89464347826477860678475781),(1212,8052849504587070771455789512204306),(1213,208915397484621),(1215,106115556016156),(1216,532372554574119449971230351520),(1217,115457101795695841719967806),(1218,745532),(1221,115457101795695841518247991),(1222,93695551328668561455898665),(1223,130857387352227),(1225,7084396501101247135892),(1228,792310943992116007042155880473),(1229,122060219670551),(1230,445905846233350148),(1231,1153061708514549982),(1232,195720318378088),(1233,84626873556996129510555656),(1234,25501851677),(1235,15385134061504994697251),(1236,93696436957031684236566569),(1237,25569230930),(1238,28253585428),(1239,25569230868),(1241,13135613107720948645992),(1242,1896118809564905576),(1244,67077457846292),(1245,28412966773666577981521945),(1246,7261870194180952373618037546737705),(1248,155588009607244),(1249,549498535147175996),(1252,1603338648525578281),(1253,9445818439364708245664),(1254,1115653860228999157785186401443844),(1257,36876406957862187805671472),(1259,32644391623271515160969248),(1262,128654404575399),(1263,855787295844049043),(1264,633902376219525147458331271326),(1265,4501514496481312481312),(1266,14056968488198980911154),(1267,3025558792852417486870),(1268,486445940938080338),(1269,2810197),(1270,2393462999139871937875617673019400),(1271,77378373745326615426236561),(1272,1040450275608289433),(1273,13577312605488242098221),(1274,767547911855336759653988171780),(1275,1711434936193876013),(1278,63473212956937401439810727507025707024),(1280,11806208975238511067181),(1286,1585320401456832537),(1289,38387564236874176417480720),(1291,229255423000668),(1292,855785096552390815),(1293,279807093712985197594852851741),(1294,96717644530287598515855377),(1295,12953297049),(1296,973114566983012863045458378756),(1298,216056316764181),(1300,508967238012518448),(1301,1540295950659674134),(1305,193520556818464),(1306,1585320401457127449),(1307,118761684787223),(1311,38085074455495893823619102),(1312,208914390417453),(1313,101166412267559),(1315,10330901791605359017992),(1316,229255422902332),(1318,59380540907580),(1319,1153061708514517151),(1320,1148550412104376535),(1321,58337681401428164509810845),(1322,132504104542374),(1323,108203214755541699262816303),(1324,208914457526323),(1326,1603468391569227796),(1330,12819226787),(1334,1153061707440677054),(1337,1715941284600668198),(1339,572019281995989030),(1340,1612358493171146790),(1342,195720653889572),(1343,1153061708514181295),(1344,77378373745328265700499632),(1345,549484238542708761),(1348,35666890770368058398023705),(1349,8043627195683057139858),(1350,1148519072331587753),(1351,69825498636348),(1352,2924887),(1353,4501491990577669185561),(1354,941353489002733713),(1355,552159645417589399154955108384),(1357,14056991003448674074683),(1358,7896062248644240433304),(1359,529896674495548691070766735512),(1361,7932969247590541803664),(1362,869297544769233062),(1366,1607852144429072444),(1367,1058449279075852442),(1368,855787295844196525),(1377,1067482317055295675),(1379,549496335318351917),(1381,126458737123478),(1382,141295700803680),(1383,208915196117052),(1385,1966189),(1386,96718234826099057001693225),(1389,767558489734897463723360018454),(1391,1148550412170936464),(1392,9445881516149850955920),(1393,1148550411634614487),(1395,1148520721598955670),(1396,15436791927),(1399,1148518521636069520),(1400,9408807852679108083856),(1401,140203907670230),(1402,89070979195029),(1403,96718234826097957221621807),(1404,534855083523274103454310801556),(1405,106114550341785),(1406,1040432130579177622),(1409,209464213700644),(1410,27649605714),(1411,12349243453),(1414,10872889493),(1420,126455314186407),(1422,55616823408919120069165201),(1425,15435898921),(1427,102814874484780),(1428,105565330546729),(1429,105565331456057),(1431,11806353092076257083421),(1432,1603338648525545477),(1438,10268876828),(1439,103366442295324),(1440,103365435662364),(1447,10920765256401179451400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2264135,get4 s2264135 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2264135 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6940eac8d50525 0xc7c30b82310bee 0x3c419080ff00f2 0x10da078c73106aa) (w 0x1b1407882458116 0xb6a078c78f0e6e 0x1d8a0d5c5930356 0x261424e42a58692)) (q (w 0x1bb451986030dca 0x14fc2e542c58e76 0x3c2169c1b90b82 0x1cdc362888f058a) (w 0x141b0804b05a6 0x76c12e828d051e 0xa940ea831e8097 0x1de417e876e81e3))) (q (q (w 0xeba0eac2a505a2 0x10ca162c1d50106 0x14f404185c50b36 0x20c06d862b0f36) (w 0x1a3c0a581d5058a 0x1ba206dc25d0622 0x36a162ca3511b2 0x76c143828d000a)) (q (w 0x2b9c3bc404b8096 0x1e3c0ea82990362 0xa94190831f017e 0x43e087876281b7) (w 0x3402481b1808e 0x3c411383210c5a 0xa9418f82310f1e 0x22c21a400d86aa)))) (q (q (q (w 0x171c29f859b0f32 0x3c40d2800d13ae 0x1e3c19080ff00f2 0x1a6434a823106aa) (w 0x6e43cd866b0d36 0xeec34b87b11482 0x1415281db0096 0x2362006c36106be)) (q (w 0x1a5c00681d588e2 0x20ca006c04b0776 0x1e3c3c380db159a 0x31400681d505af) (w 0xeec34b8355000a 0x11dc46c400d8096 0x1a4c24c86dd0db6 0x1406280db06c2))) (q (q (w 0x10e43d881b906aa 0xc3e2f1878e81b7 0x180418f81a511aa 0x247c01b808b0912) (w 0x11c412888111466 0x14152800d01b6 0x1a54366823106aa 0x6e434e86ed0f36)) (q (w 0xeec34b87b11482 0x90a006c1db0096 0x184c00a802d0a7a 0xd76419878281b7) (w 0x1e1c3c78363959a 0x1a5c0ea8355000a 0x186a1b2c04b0776 0x126445f86e10032))))) (q (q (q (q (w 0xd7c1b08693014a 0xeec34a86cd000a 0x36e06d86be86cf 0xee01e803b06e9) (w 0x84c35f80db0d22 0xf61888355063e 0x36e23b853f13ad 0xd9c3b183490079)) (q (w 0x1a64316866b000a 0x1a5c3d88a410372 0x76c02580db0776 0x1a5c0ea8365001a) (w 0x1e0a006c04b0776 0x1e3c01ec78711f6 0x185402785790a92 0x84c121823f0022))) (q (q (w 0x1b641af8361063e 0x19ac1aa82a50d36 0xb20eac3bb0d2e 0xee30986910076) (w 0x4418881d50d7e 0xc7c1098243047e 0x1a5c3358355054a 0x12620eac0050776)) (q (w 0x141b086930fd6 0x1afc008803a86c3 0xc7c1098243047e 0xa9401dc31106aa) (w 0x14e412881d506c2 0x6e452080db001a 0x1a5c366866b0f62 0x1402583bb0d2a)))) (q (q (q (w 0x1164364400d83b6 0x51c11d86170c6a 0x1cf432181250252 0x12e12e84790112) (w 0x12c169814b04b5 0xa3400684790622 0x11e4044825f03b6 0xbcc3bc400d801a)) (q (w 0xb9403e846e8097 0xa94190831f05a2 0x14844ee407d85de 0x118456685de81b7) (w 0xc9c0ac807f0236 0x20b4172803d01b6 0x22421b407f8f1e 0x11e42e587370d8a))) (q (q (w 0x8c41aa807f0a72 0x23542ee407f8242 0x1e3c3b78acd0fd2 0x190c09280ff064e) (w 0x208436486cb0a72 0x31403f8439084e 0x11e4044823106aa 0xbdc025807d05de)) (q (w 0x141aa81db001a 0x12744ab87ea80ff 0x167c21486c50c3a 0x1b2439b87390b36) (w 0x36e23c80890b96 0x251c22c863b006d 0x190c362872b1166 0x28fa08dc73d0e6e)))))) (q (q (q (q (q (w 0x14fc297811b0372 0x36e044800501b6 0x22ec2c883e50885 0x364367823701b6) (w 0x204437484b70c56 0x9a413184790112 0x26406c80530d1e 0x1ba40a784b705ce)) (q (w 0x1fc40882370c56 0x12c03e808908f2 0x76c00682ef05e6 0x361888355000a) (w 0x17ec1218011047d 0x1cc439e80790ce2 0x290433785ca80a7 0x1cea03cc0530372))) (q (q (w 0x1e401b81b903f6 0x3c407f8213034a 0xa943c78321063e 0x31c21b407f8462) (w 0x15e42b084e905b6 0xfcc23b84031146 0x90c11f8615034e 0x1e8c33886c50db2)) (q (w 0x1cc439e87370e72 0xc29c803f0e22 0x74436d40038586 0x1e400181b91482) (w 0xc8418f80ff0426 0x126c03f8539054a 0xc6c301861b0dc2 0x6040be816b09c6)))) (q (q (q (w 0x2b6a001c00502e6 0xc6c008805311c6 0x19c4121823f09c6 0x14e398873d0f46) (w 0x29042e584770fd9 0x5f40b580530372 0xc7c07f82130a7a 0x2940b982a50642)) (q (w 0xea41af80030b62 0xe1aa800d0756 0x1a8424d81fb0c95 0x44201802d0c1a) (w 0x1b64121823f0af2 0x1cec33886c50dee 0x14e439e87370e72 0xb2029c26304d2))) (q (q (w 0x1e6121823f0022 0x1e640d288d50079 0x1b1421980850116 0x166c30680790cda) (w 0x29040e885c50bea 0x3fc3c780530372 0x1a3c190831f04c6 0xb5c29c8311054a)) (q (w 0x14e06283550462 0xf8c24c80c7087d 0x183435089850ff6 0x15dc0088403005a) (w 0x1b64121823f0af2 0x1ce436686710d8a 0x14e4398873d0e6e 0x461318269084e))))) (q (q (q (q (w 0x10f42bc83e30aed 0x19a433586cd0e2e 0x184c37080790932 0x98c13486bf0bfa) (w 0x6e452081d1159e 0x14c213868f0022 0x31400182d70a72 0x5cc1888355000a)) (q (w 0xeac0c0817d02d6 0xd8c3c34011801a 0x1fe288857680a7 0x14e39c86d900a6) (w 0x1e4335871700fd 0x29040e886bf0c26 0xd8c29c80530372 0x9a41aa87870f1e))) (q (q (w 0x14e188868f04c6 0x8fa03fc477085d 0x36e39e8671037a 0x1b1422080c70ff5) (w 0x19a433684990d9a 0x11dc36d803b0dba 0x6e45208acf0b96 0x1a3c131842701b6)) (q (w 0xa94029853d0622 0x5cc00280110006 0xeac0c0817d02d6 0x340b982dd001a) (w 0xe1aa82df06aa 0x243a006c4610fdd 0x11c1fe847f0066 0x462b585650312)))) (q (q (q (w 0x144401dc0710edd 0x10e401e85490aee 0xbf414c82d080a7 0x10ca06dc76f0fd2) (w 0x46e10b80f1944a 0x183c08d807f00f1 0x1cf4338817d0636 0xcbc2e287370d8a)) (q (w 0x14143c540798b72 0x15dc0d4807f841e 0xa3c2e287390db2 0xf41b185490a72) (w 0x46e3ba84b10872 0x107c23f845309a1 0x15ac2b2818907fa 0x2b343c685dd14da))) (q (q (w 0x1fc2bb41478962 0x213424485e30a92 0x1dbc04c820f15d2 0xeec17782f705ce) (w 0x1ce4366869f0db2 0x171403c87310e7a 0x109c0a38539051e 0x3143ba811b0f06)) (q (w 0x4842dc832f000a 0x17143f0805280f3 0xd8c2f2829515a6 0x1421c88330076) (w 0x129400840538962 0x1e342ef85dd14da 0x36a008c4b1159a 0x2b4a03fc3510242))))))) (q (q (q (q (q (q (w 0x22c3f840db8ae6 0x171439e801f0052 0x36c28882f7052a 0x14c3c1801100fe) (w 0x14062807906a2 0x1de43be85b9065e 0xa617b89988023 0x1e0c57480991455)) (q (w 0x1e2c17e807105ce 0x2405b804680a7 0x9540f8803105da 0x1dd42fd8351034a) (w 0x287400a80290bfe 0x15ac029876f05ee 0x247c2be85830ace 0x1a7c30486c50be6))) (q (q (w 0x1cdc2ef85e30d9a 0x171c24487310e7a 0x1e1c0c084710fc6 0x16e4197839f0022) (w 0x93a008c7790efa 0x15bc155851d0a42 0x83c17e8a8d15e2 0xf42b987d50ede)) (q (w 0x1e0c25883630236 0x12740278720802b 0x543c38237096e 0x4944108027020a) (w 0x190c36286ed0252 0x1cf439b873b0d3e 0x5cc04489a508f2 0x143bc80110ec6)))) (q (q (q (w 0x463be85b9065e 0x4200ac0891175 0xd5c1ad835906aa 0x4c2001c0030efa) (w 0x1d8c0c4847f0066 0x26405f893713ce 0x1e3a008c047018a 0xe0018029800a)) (q (w 0x177c2ee84a515bd 0x114c393403d8bca 0x62423f87ae80e3 0x162c2a18774816f) (w 0x22a206dc27d050e 0x6ac310411b8b2a 0x13b2098ca2511c6 0xa5a0a3c4f307ce))) (q (q (w 0x6ba0a5c7fb13d6 0x7fa0a7c1b50392 0x15ba0bec50d037a 0x4920d3c52104ea) (w 0x1e1a092c1730112 0x6e439241a99022 0x15941fe41ab83a2 0x6243d7847d016e)) (q (w 0xed446c8696835f 0x25820dac18108e2 0xc0da41b988fe 0x6e423183fc8393) (w 0x9ec1cb818902b6 0x6aa0dcca510aca 0x6ae1da83b302d6 0x1b720eac4530995))))) (q (q (q (q (w 0x6b4078c49901e2 0x11a0d6c4570292 0x15043ba407180e2 0xa1c2c581db87fa) (w 0xd8a06dc27d01b6 0x16e43db8787000a 0x128c0dc41f18006 0x1d8c1cf878303e2)) (q (w 0x1de44388acd0f1a 0x16e43db8787000a 0x3c20dcc0030efa 0xc5c10b84570292) (w 0x19e4344879b062a 0x6e421389bb1142 0x1dd42dc82c10f6e 0x1de41a483510efa))) (q (q (w 0x3c600180050ec6 0x1e8c3d88a591141 0x14e41d986950d2e 0x6b418b4149851e) (w 0x19e4344879b062a 0xb0416c89bb0aea 0x6b62dc8427014a 0x24aa0dcc38d05c9)) (q (w 0x6b20f8c8730cfa 0x5c06641ad8b62 0x129403840178036 0x70c1da401b83aa) (w 0x113404c80d680e3 0x1c8a06bc0030b46 0xf8406b41c38a4a 0x35e3c585af0946)))) (q (q (q (w 0x22ac2ce802b0199 0x1e8c2d780490386 0x11e404484310d82 0x74c2d081468057) (w 0x384094802b0ce6 0x1a7c30486430762 0x1b0436587a30dfe 0x35c4f384310142)) (q (w 0x1e2c42b80490b5e 0x2b8c1c888350a92 0x5cc001883314a2 0x7d423c878d0112) (w 0x109c05289e68057 0xae0158783028f 0x1e8c304801701c1 0x16bc21886c10d96))) (q (q (w 0xc571878b01ae 0x11e43c6808902e6 0x1e0c3bc877d0582 0xec40fe80e0802f) (w 0x1bfc34f8609137a 0x10c436086cb0f46 0x2240b9800301ae 0x270408540d78f16)) (q (w 0x4940e880a1013a 0x1e8c31f87b105b2 0x16442da85b70b72 0x1c434a86970b3a) (w 0xc3bc8479076a 0x2c017407182e6 0xbe1ca803c8017 0x32a01ec6ed112d)))))) (q (q (q (q (q (w 0x19c2c6409d8d86 0x6a2033c56710ae 0x1c43c640a18bca 0x12c1da86970142) (w 0x1c604481730006 0x1df429c838d0505 0x1c423c89a50b96 0x1a5c050878d0f62)) (q (w 0x2240018173076a 0xbdc029876e8143 0x96411a867280a7 0x190c18a812902ce) (w 0x1cc439e85a30d0e 0x2244d285b91152 0xe3410780528197 0x12dc02c80cb0efa))) (q (q (w 0x1a5c36786e9076e 0xe7c2f981a90ae6 0x1dbc04481730006 0x11cc03880a105ee) (w 0x2243e040538f0e 0x11c0d7876280e3 0x17941f0844d02be 0x2944419856b0946)) (q (w 0xac00b40a18bca 0x17942b984390ef2 0x7243c38ae30142 0x1de406b876e802f) (w 0x2944050854908f2 0x7243c3801715c6 0x2643ca86f2802f 0xf8422685bd0e9a)))) (q (q (q (w 0x18ca015c78b0b5e 0x1e8c3d882d90b3a 0x1de2050c6950d2e 0x128c0018ad30056) (w 0x744325402b802e 0x32e3cd86f50f62 0x3443ce86c514b9 0x86c1f687370e72)) (q (w 0x2bdc04d816b0c3e 0x32c34b86ab076a 0x1e34001850b130a 0xac2738ad30ef2) (w 0x7243c380170872 0x2dc26f87ae802f 0x27421b402b8312 0x2241f0844d0132))) (q (q (w 0xac3b1847915c6 0x267c528856b15c2 0x5e00b85e50946 0x26e00181b50f0d) (w 0x1cdc0d54017802e 0xc37e86f70d3e 0x18cc42180b8813b 0x261426e85990b3e)) (q (w 0x2b4c3c6809d0a16 0x1ecc2e54017802e 0x1e1c0c08471076a 0x29fa05bc00315a6) (w 0x20d2065c047106a 0x176c2ef856b0056 0x172206bc5e5133e 0x215c00d84650386))))) (q (q (q (q (w 0x1674062872d0ede 0x129406581990086 0x1b5434087b10bca 0x26ec34986cf014a) (w 0x6b43be80d70912 0x51c3b180050962 0x42e00b87830006 0x42c3c5856709f9)) (q (w 0x1b5434082d5038a 0x1df406b84890d26 0x51c0d680a50ec6 0x1e0c2588003000a) (w 0x73404f40d7802e 0x52a04fc9710406 0x5c3c1878b0912 0x38400581288217))) (q (q (w 0x1f0c3048643058e 0x1b04365853d0a76 0x11e403885b91156 0xe343b1877d02e6) (w 0x42c4cf85df0056 0x1243c184270bca 0x35c3bc802f0086 0x1e2c269801715d2)) (q (w 0xb9c16581388017 0xff4008803308fe 0x15cc00282930aca 0x10c3c184270962) (w 0x1d8c0cc80830082 0x1dba008c02f0112 0x270a019c5030f2e 0x215c00d81c308ca)))) (q (q (q (w 0x10402185e50ede 0x32404f401b8332 0x1a6436686590882 0xb3c101409f8d2a) (w 0x1b54367865f134e 0x5ac06880c7109a 0x6c06d809f0762 0xe343be85b90066)) (q (w 0x122425080110bb2 0x109c2f28003018a 0xbc21180490f06 0x5c57480d70ef2) (w 0x2243b1808b0f16 0x267c01540118016 0x2c04487630022 0x1de401780430bca))) (q (q (w 0x5c579400b81ae 0x16f2005c09b0016 0x2b4c3c6878b013a 0x9f41cd40118016) (w 0x20d41d981990062 0x1df405087e50b0e 0x6b405285b10eea 0x143bc80f10292)) (q (w 0x5c3c184b10006 0xb743be401b8ec6 0x171443485b9037a 0x2b5428686970f62) (w 0x1dd2019c20f0ede 0xecc56a828f00fe 0x16e4319873d0d3e 0x6c019838d0efa)))))))) (q (q (q (q (q (q (q (w 0x109c36487630022 0x1e343c18ad3013a 0x2c00b8003018a 0x7da005c00b016e) (w 0x14c428588b50b32 0x5e2f2835c8023 0x824009893501b1 0x1d8c0b9808908f2)) (q (w 0x267c015809905c2 0x1e0c2518ae31596 0xae42f28a8d002e 0xfb200bc76f005e) (w 0x1f3c3c480d50d52 0xbbc2d683db0a02 0x794033401b884e 0x10400b801b0f16))) (q (q (w 0xbdc3b785e5005e 0xb1200bc04b05de 0x1e1c23885df0912 0x19fa015c00b002e) (w 0x1f8c244802f88aa 0xac1c6877d0b72 0x1e1c2388181018a 0x1dbc5468411002e)) (q (w 0x2c02582ef05ee 0xec2eb802e8057 0x2a3406284110056 0xbdc02582ef0ede) (w 0x2a22015c00b002e 0x177c107848915d2 0xce17b876f0096 0x176c2b3801b0f15)))) (q (q (q (w 0x1df42dc87e30912 0x6040258033071a 0x1e0c00b878708e2 0x172a00dc00b0056) (w 0x1fc3ba853d1356 0x109c00d80530ec6 0x1e1c238802b0f06 0x12c17b80c5002e)) (q (w 0x10b405c40178016 0x1b140fb89851386 0x142c31987370dee 0x1f741c6877d0b72) (w 0x12c17782f70ede 0x2c00b878d15a6 0x274c2a980788037 0x1e2c3be84ff0b72))) (q (q (w 0xa3c3b7820f00fa 0x1b243b1807f0eea 0x10e40258ad3084e 0x1e3406282f70036) (w 0x1fea015c00b002e 0x278c39b80d30d8a 0xe343be85b90c66 0x1d8c03f87750056)) (q (w 0x6c21c84270d92 0x12c17b8003018a 0x2c00b878d15a6 0x172c01e873a8017) (w 0x2c3c3818108e2 0x1e3c00b8ad30f1a 0x237c217400b800a 0xb5433c879b0f62))))) (q (q (q (q (w 0x159c04c84f7038a 0x151422a802f0892 0x1194474840b094e 0x149409781370312) (w 0x1ca412a8225063a 0x20d43bc80310556 0x31416e838d071e 0x1dd43f283290006)) (q (w 0x1d8c197877d0672 0x1da2001c00b0676 0xc4c94017871a 0x1df400b87e5018a) (w 0xce43b18775065e 0xe7c00583290676 0xc7404080088007 0x20d406082ab0e52))) (q (q (w 0x11406282dd0722 0x264c3b187750fca 0x1df43f280170006 0xce419787630eea) (w 0xca41cf80c50676 0xe3403e40038016 0xc025833b0c4e 0xe002878f0016)) (q (w 0xd5c46287b3165d 0x5e0a086228017 0x211a00dc2fb05c9 0x143c14381bd0a7a) (w 0xce1ab898c8057 0x272201dc53d10d1 0xa2c0be403d8a1e 0x19e40387fa80a7)))) (q (q (q (w 0x1e61fc83fb0a8d 0xdbc18a82650ba5 0x1fe115831e80fb 0x20ba04dc8091585) (w 0xde4558409d8a7a 0x16d429585c2813f 0x14e419e85ca816f 0x31e40785c28183)) (q (w 0x213a068c68d067d 0x22c09840d38df2 0x185c340879b1166 0xdc40bf86d50d9e) (w 0x294302869306e6 0x16cc246842700aa 0x1f5a02ac4710b56 0x57419040d58dd6))) (q (q (w 0x32e41a80cb0bbe 0x35e35e868105b5 0x35a06cc5090b11 0x262a06bc4d3039e) (w 0x14f455640db8b7e 0x7c201ec03d01c3 0x67440440f187b6 0x213a085c3d7079e)) (q (w 0x11d406040e181c2 0x12dc02c8204824b 0x21d202cc17f0032 0x1372098c6f50f62) (w 0xea09bc5310a16 0xee3d886f5037a 0x17120a3c341063d 0x2bba0a4c3170f8e)))))) (q (q (q (q (q (w 0x52e18280ad163a 0xba0b5c6f7026d 0x68c4808861001a 0x2ec47e8801079a) (w 0x1b1406a400d85ce 0xf441c08800805f 0x40418b40bb87ae 0x19e033891681ab)) (q (w 0x72a0b9c33313ed 0xa2c35d417d86e2 0x62629c87408303 0x6662db84690b85) (w 0xf5c0d4c2bb1011 0xabc40441ab87a2 0x204a0d7c3d707a2 0x16e40b941b588e2))) (q (q (w 0x70e37c863282e7 0x240a0bfc17f096d 0xd043fe41c9803e 0x426084842e8397) (w 0xf820e6c4711062 0x139c2b841d189ce 0x7562b3878a83a7 0x1e2a0fbc4f50f15)) (q (w 0x13e43c541fb89ee 0x7ce27381f283fb 0x1e2a0f2c1e50f15 0x15a43c5420f8ada) (w 0x7ae0f5878a8437 0x1e2a0efc1df0f15 0x7b43c541e383c6 0x7a60f4878a83db)))) (q (q (q (w 0x1e2a115c6d10f15 0xc0c3c54235931e 0x8ee527878a846f 0x2c62121c5230f15) (w 0x39c3c5424f89ce 0x94657e878a81cf 0x1e2a12cc4fb0f15 0x139c591425b93e2)) (q (w 0x97e35a878a84bb 0x1e2a131c3a50f15 0x7643c5426590ba 0x9a6243878a83b3) (w 0x320d3c4e7034d 0xd043be400d89ce 0x166c2cf80c68507 0x11c42858531039a))) (q (q (w 0x16742d188aa818f 0xa4e45885c8839b 0x12d215cc30707ad 0x7ba162c48f12a2) (w 0x11454542c784d6 0x5da167c0070446 0x1a40234177844e 0x89e1e8826b02a6)) (q (w 0x16b42218a910b79 0x106c30f426b87b6 0xf14175880085a7 0x8e42bb42d7861a) (w 0xdfc1ea4239847a 0xb664048320847b 0x176a16dc1e50415 0x62c15342dd83aa))))) (q (q (q (q (w 0xb7e0de89168317 0x1c2176c479158d 0x2b52179c4790ffe 0x1cdc149430385e2) (w 0x139437d86f70c0e 0x7542ee431b8a1e 0xf3c0ce8826867f 0x6743d0434988ce)) (q (w 0xd760ef826886b3 0x20b21afc1df14a9 0xd343d64361815a 0x167c09b43638552) (w 0x1e7409b4365886a 0x1eaa1b3c6c70b32 0xb8a155caef0556 0x3a657d81e101d2))) (q (q (w 0xac418485e70691 0xd2604882d085c7 0x7621b7c40f0b1d 0x66c3c341d986da) (w 0xdd62f487868337 0x1e1a1bcc5eb0f0d 0x12e43c343898982 0x6560ca87868717)) (q (w 0x1e1a1cdc5e50f0d 0x128c3c343a388fe 0xe9e2508786874b 0x1e1a1d4c4a50f0d) (w 0x12f43c343ab8976 0xed62118786875f 0x1e1a1dbc4c30f0d 0x12fc3c343e1898e)))) (q (q (q (w 0xf9e227878687c7 0x1e1a0d0c1a10f0d 0x127c3c343f388fa 0x63e0c7878687eb) (w 0x1e1a0c6c18d0f0d 0x67c3c341a38346 0xffe2688786833f 0x1e1a201c4cb0f0d)) (q (w 0x13243c34405899a 0x107626787868823 0x12aa20fc4b10905 0x12c425644238962) (w 0x10962588424885b 0x120221ac4b10be5 0x12c422a443b8962 0x11062588450887f))) (q (q (w 0x1e3a223c4b10bd9 0xc0405d444b8b4e 0x36e2d580da8177 0x28621acc30d06b1) (w 0xc34074415582aa 0x5f62d5817c81d3 0x1f20e4c5090391 0x16e40a4407d8b7e)) (q (w 0x4f62d7813c8293 0x15206bc5af01ad 0x16bc0664055819e 0x113e1d288f6819b) (w 0x1112228c7a91215 0x2272222c3a507ce 0x11561e883d70702 0x10b222bc1a306fd))))))) (q (q (q (q (q (q (w 0x16e4070442d88c2 0x116e42b858c88b3 0x1cd40dd827f1399 0x73c00f81c901b2) (w 0x119e1da841c88c7 0x11a60c781a3008d 0x2272237c33b0cb5 0xbec0d783cf02aa)) (q (w 0x15120d7c377068e 0x9321a3c3f907f6 0xfe612a805d103a 0x2b52239c3b50b1d) (w 0xe62178c2f11136 0x7da10dc21b03aa 0x68c05d439987be 0x544400447d86fe))) (q (q (w 0x54618383cf07a2 0x11a23fc0490199 0xb72240c8570f56 0x55415342dd874e) (w 0xbec1a0894d1502 0x2c74086804682ab 0x272a086c0ad011e 0x14f42e5448386f2)) (q (w 0x215c14e82bc890f 0x97c16d82e904de 0x28418141e583ca 0x8060df82008143) (w 0x60e04681831661 0x97e16c8115008d 0x6f442788910391 0xde423e426f85ea)))) (q (q (q (w 0xa741bc83ce853b 0x12ca14ec301056e 0x2bea02bc4b500ae 0x31405342a38546) (w 0xe440c8851a814f 0x23c4ef8835071e 0xa042ff408f8696 0x6340234191851a)) (q (w 0x8411e42bd833e 0x8f6182820901d2 0x3ac16dc8010421 0x3ae182887f0162) (w 0x3ac1bf83c50f55 0xde43c640eb860a 0xc1416b820a878b 0xd6442d80f685af))) (q (q (w 0x20121accafb060a 0x3ac07d802106fe 0xb5c0f08afb060a 0x2c407282da88fb) (w 0x7841ac830508fa 0x3a2072c0eb05ae 0x217c02340e98546 0xbaa075c0b105c2)) (q (w 0xc1411e8801077a 0x8f607280e90176 0x8f40f080e501d5 0xef43d540eb90fe) (w 0x2ec18280eb06fe 0x138205dc0e501d2 0x110c54884d30a02 0x69c2f140e587b6))))) (q (q (q (q (w 0x3ae1f3844e81d3 0x2ec3bf80a70f09 0x84182820c814f 0x83605381a795de) (w 0x2440798441033d 0xc1400480ad01f2 0x8340538aef0042 0x16e40e184dc814f)) (q (w 0x2b627f84d30a62 0x1184216882d0239 0x434040889f02b6 0xc1440183e7016a) (w 0x3e606f80a681e7 0x2d4182880b0011 0x244079410d814e 0xc14086889503c2))) (q (q (w 0x942079c0a701f2 0x29c05a80f303a2 0xc4c2ce8318814f 0x17ec046879e816b) (w 0xbfc40c8028811b 0xbfc1f388028053 0x1e3c18282aa81e7 0x1dbc05d8781000a)) (q (w 0x14d4521851281f3 0xd8405581b8821b 0x1e04002878f060a 0xd4c16840ab8176) (w 0xc140048b0d0296 0x2ec3c080050f1e 0x69c3c740ab8156 0x2ac05d8781000a)))) (q (q (q (w 0x512055c0f90ede 0x2ee3b780ab0602 0x1dbc05d82fd03c9 0x3e600187808177) (w 0x516055811d8eaa 0x52e3b7830105d1 0x1e0c0a582070219 0xaa43ba830111fa)) (q (w 0xadc3c688010702 0x43605d876f028a 0x82a0a5c4890839 0x5143b78301021a) (w 0x6e629e8a92834f 0x2a20e1ca9b02e5 0x11a41ea41e594e6 0x1c2c416420d86ea))) (q (q (w 0x22e40388762847b 0xc0431987370d8a 0x1df43ba85b90666 0x1e0c49b823d04e2) (w 0xc044b480ab0eaa 0x13bc038c1450ede 0xe0c180878d01d2 0x1040a280bb0ede)) (q (w 0x1dbc086830108a2 0x16e400a40e9828a 0xca41a7877d0ec6 0x5643c183cd0396) (w 0x1d540238af102a6 0x78410689690156 0xe0c0868301034e 0x1e3200ac1450ede)))))) (q (q (q (q (q (w 0xfec117807108a2 0x2ac05f84230396 0x69c0f08383041a 0x1dbc1808969021a) (w 0x540748041028a 0xcd414c88c0802b 0x13bc00a40718652 0x1dbc0a283010706)) (q (w 0xd04529800c802b 0x43405d80ab06ee 0x51418081a703c2 0x74444f400d8ede) (w 0x13bc1aa88cb0912 0x1c3c398873f0012 0x774180807108e2 0x51405d844b034e))) (q (q (w 0x1e3c006877d0ede 0xddc54f40bf802a 0x2a3c19480710efa 0xc0405580bf0f06) (w 0x1dbc0d381dd028a 0xa6205fc0150f1e 0xa744608ad305e6 0x1d8a074c78f0b66)) (q (w 0x3a4194834f1506 0x3a63c785b3084e 0x1242086c53d0b79 0x7943c64159869e) (w 0x1df40388159053a 0x1d540748783001a 0x7740e280bb0156 0x69c05f80150f1e)))) (q (q (q (w 0xf32006c1450ede 0x561aa836d0506 0x1c639b86f705bd 0xb4205dc3330152) (w 0xe6c19f40bf92fe 0x5160c782a681d3 0xf3a0a9c153008d 0x5141e74159844e)) (q (w 0x5a20a2c37907a2 0x167c215818f8aaa 0x72e0ea85e2834f 0x776230815d0845) (w 0x1de20ecc5bf03b1 0xa4442a41e1801a 0x1afc0d2860083cb 0x11c40de809c841b))) (q (q (w 0x11c450b42278b66 0x27e1a1809e847b 0xb92128c17b13ad 0x1dc34b4291872a) (w 0x1de17883030b3a 0x17da128c47504a1 0x20fa14ec617037e 0x1a5434b87a30f62)) (q (w 0x10bc1b388308547 0xd0c3ba42ab884e 0x244416983f085af 0x1dd2169c01f0a16) (w 0x11dc4ce42b18562 0x53409b808b010a 0x1e6c37a87fb085e 0x13ac14b4137884e))))) (q (q (q (q (w 0x16b41ed86cd0dfe 0xb6e0d3842e852f 0x1e6c37a8887034d 0x143c35783f10d56) (w 0x221c16d42e9803e 0xb6e287879b0dea 0x170c2cf816b0e6d 0x5ae2d985311062)) (q (w 0xdcc4ae86111441 0x11c42e142eb8b56 0x174402b861685e3 0xb041b6884880af) (w 0x50c09f879085fb 0x16cc29e85c8827f 0xc0614280088287 0x2cba182c8d10011))) (q (q (w 0xa8e19d84750546 0x1ec43cd88d710dd 0xc6621087748627 0x27ca19fc37f079d) (w 0x169421e43438516 0xfe01f829a86a7 0xc2414dc4830ee9 0xd343ba43598342)) (q (w 0xd862dd8982869b 0x1dd2125c24b0ee9 0x1c0c53c42218442 0x98e131877486cf) (w 0x1722126c24d0ee9 0xc341084373935e 0xd5423f88088703 0xa161428774872b)))) (q (q (q (w 0xb521cdc085118d 0x5c2ff42d585d6 0x1cb4144827f0bf6 0x118c06c87350376) (w 0x5e0e7801f0392 0x23aa00cc01912c5 0x366238879b0dea 0x1dd20ddc3510ee9)) (q (w 0xabc3ba41c98696 0xab615687748513 0x1dd212ac2550ee9 0x94c3ba4035806a) (w 0x8b6118822c84a7 0x1dd2154c2a90ee9 0x8c42a342238446 0x8961128774855f))) (q (q (w 0x1dd214fc29f0ee9 0x9243ba42b38566 0xc601887748493 0x1dd2175c7f90ee9) (w 0x20343ba434b9036 0xa86150877486a3 0x1dd21dec8d30ee9 0x22743ba44218e3a)) (q (w 0x10b638d87748847 0x1dd221ec9810ee9 0x18dc3ba44419396 0x9c613887748887) (w 0x1dd2022c0450ee9 0x2abc3ba42f985f2 0x1e611880788897 0x1dd204fc09f0ee9))))))))) (q (q (q (q (q (q (q (q (w 0xd8c3ba42318486 0xb8e17187748487 0x1dd21b1c4550ee9 0xfe43ba42cf859e) (w 0x6be0d7877487f3 0x1dd2047c08f0ee9 0xc143ba43018602 0x11dc1cd8798860b)) (q (w 0x21e40a6895b1342 0x1e6c37a82db110e 0x113e00f86570cba 0x109c26982971609) (w 0xa1402f8252852f 0x11d43dc8b2e88a3 0xd34168445582f6 0xbe017882088c3))) (q (q (w 0x21e21580870861 0x62e1e8818b0215 0xd040c581a90215 0x62e19e81b88217) (w 0x6aa0d4c33d05d9 0xda0d5c8090346 0xfd422940378c06 0x5a20dcc3ff080a)) (q (w 0x1bd43cd88870736 0x14f419e813085db 0x2c3bc4131837a 0x346068895c87eb) (w 0x11457a88cf0011 0x10c619c803a808b 0x7c17a839b002d 0x10041168420802f)))) (q (q (q (w 0x7ac058831f033a 0x208c11b83b903da 0x2c61a08377154a 0x121a0cec1eb04d1) (w 0x6ac0a2422d8672 0x93c18f41ab86f2 0x1d8a11bc377154a 0x66c3b143b9943e)) (q (w 0x10bc0df81a68337 0x1bd43cd847101b2 0x69e21e8a9c81b3 0xc920dfc60b0e61) (w 0x6543b144018186 0xfde1fb86648843 0xa4204ec4710139 0x1d8a148c04703ce))) (q (q (w 0x118e04180951112 0x8540828101006d 0x1cdc18a83170b92 0x1e3a01bc5b90d16) (w 0x143c042158456 0x134c28083ea88fb 0x11fe0d088e087d7 0x120e15e83e715f1)) (q (w 0xb9417381ed02a5 0x121e0ef81b282a7 0xfae3c183db07d5 0x15cc1bc847d1599) (w 0x1e3c1aa80e8891b 0x4141fb448f88fa 0xc5e18a8317043a 0x1160e481950089))))) (q (q (q (q (w 0x656184834107a1 0xbac154822f0495 0x8be1a081aa8393 0x1df2175c33b0ec5) (w 0xd0456143f78666 0x253422b81448923 0xc7a24bc2fb06f2 0x7c3aa449985ae)) (q (w 0x42e184810a8937 0x2e3bc832b0015 0x223a195c32f0369 0xbfc369876308f2) (w 0x253c079449d8d8a 0x171a24fc0ab0f06 0x16e424f849d0e6e 0xca437184790efa))) (q (q (w 0xbfc36982d10ec6 0x4e609c8762893b 0x149414288c50ef9 0xa840ce849f8b7a) (w 0xbfc461878f1032 0x1e3404a8763161a 0x1cdc363879d018e 0x128624e84630d8a)) (q (w 0x1e043be82370161 0xbfc194833b066a 0x2c63b180ab03ea 0xe341bb847d0f1d) (w 0x38c1e6423784e6 0x20644b583830846 0x1282071c34d05fe 0x9ce24e80950162)))) (q (q (q (w 0xb2408281010a9d 0xc5405a81830a66 0x1cdc34386c50dee 0xa5431989d30e62) (w 0x1e3456982130a1a 0x39c0ce81b306aa 0x69404180ab03d6 0x1e0a055c5b908f2)) (q (w 0x1b140e8882101d6 0x2ac4d280830e6e 0x1e3c01482910092 0x11e417f847d0f02) (w 0x25458680b10ec6 0x9cc11b877d093a 0x1b1437b83648157 0x1e3405480e78e6e))) (q (q (w 0x2ac07183590f1e 0x1d8c23c808304e6 0x25624e80950162 0x3a411d89e104d1) (w 0x2c622287828157 0x295c38381010c05 0x1bfc37686bf1076 0x1cec295853b0d0e)) (q (w 0x29344c288450e62 0x11e419d817b036a 0x140426985af0b72 0x111414b878281c7) (w 0x74428080e3091a 0x3a623c80050f1e 0x12a4040815b0395 0x840048047015e)))))) (q (q (q (q (q (w 0x8ac0f183df0696 0x1b8c3be80e904d2 0x1de417c876305a2 0x143c78b0d012a) (w 0x12341cf80aa81d7 0x2c082c0050f1e 0xc641fe415b8efa 0x75424680cb05ba)) (q (w 0x1b8c16841838462 0x2543a8815b033b 0x2c07880b0834b 0x1e3c3bc82c106ae) (w 0x6743be40f1800a 0x1b4c3b180f1033b 0x1dbc59581a503a2 0x2c3404a839f01d6))) (q (q (w 0x3ac230878081d7 0x23c3b140eb961a 0x1d8c005877c811f 0x56a005c1bb0dc6) (w 0xd5c1608b29027a 0x1df42dc87810ef2 0x1de4074835c81e3 0xf6405840e9812a)) (q (w 0x3c40d2c1f1084e 0x1dbc595815b0016 0x1e3c160835701d2 0x1b8c23e87810efa) (w 0x2543bc82d1069a 0x3a607586d30ec6 0x2ac078c1a50279 0xd5c2dc83f5091a)))) (q (q (q (w 0x1e3c3bc877d0582 0x2ae1cf8b29000a 0x92c0c1802708a9 0x29940d982a103e6) (w 0xc9418f811706aa 0x2ac37182231516 0x1c04a81f51652 0xcec1cf80e90106)) (q (w 0x1e3c07586d30ec6 0x1b8c22140ab800a 0x4f61aa83570efa 0x16f409386430df9) (w 0xc94292802701fe 0x1b8c1118285077a 0x38c38f80b0824f 0x49c3be82c10b72))) (q (q (w 0x1dbc156835d03a2 0x1419d878f0156 0x11e404180950ef2 0x3ac369876301d2) (w 0x1e7439b849e8157 0x11e421b86c70d8a 0x27c0f981b28163 0xac4058409f8446)) (q (w 0xcd44a740b186b2 0x1b1423140e38b66 0xa1429282f10e6e 0xd7c3b780e30efa) (w 0xac43c785b30162 0x1e041a6835905c6 0x1d8c07480830156 0x11a055c0eb0da6))))) (q (q (q (q (w 0xc9408b834708a2 0x88c18281e9059e 0xc0a003c0070dc6 0x20c1b240b1827a) (w 0x1bdc362878d05a2 0x11e456985c90e6e 0x1c3be83350b72 0x38e36987630156)) (q (w 0xc543b78213090d 0xd343c0813d0162 0x1cf4343869f01c6 0x2b4c23c85c90e62) (w 0x2543bc82c10f1a 0x1c3be83350b72 0x1e36987630156 0x2ca414a886d0339))) (q (q (w 0x1e043c680950ef2 0xaac3c140b18156 0x2407f8081015e 0x11e416083570292) (w 0xbe413187630efa 0x1e0456980b10ede 0x2ac3c680950ef2 0x2c342308007161a)) (q (w 0xcec04740b1800e 0x23e23e87810f1e 0x1c5868b070161 0xaa41a38284800f) (w 0x1e043be809f059e 0x172a04fc33b066a 0x2b4c23c809f01ce 0x1b4c16887630106)))) (q (q (q (w 0x1c055878d0012 0x1df204fc349012a 0x27c19486e3015a 0x1e055878d000e) (w 0x27e14a8ad310d9 0x1df43f982ef0f1a 0xc243c080950ef2 0x16e44a740ad800e)) (q (w 0x2b43be8105065e 0xc243c087f3012a 0xcac07840ad800e 0x1ec41ab82c10b72) (w 0x2b4019c0330cf2 0xbbc04a87790efa 0x11f43c787810fe6 0x20d2056c0070612))) (q (q (w 0xa1412980b180be 0x932071c2230886 0x2c618f82530162 0x1dc56683a70839) (w 0x1e3203bc78f0546 0x16c403b82690142 0x26407680af0f06 0x1d8c1fe8081011e)) (q (w 0xc403080350012 0xd5441a83f9063a 0x924112878105de 0x1de23e878f0162) (w 0xd601a81190859 0xd402381150011 0x1fcc3bc807709aa 0x75c11080e3161a))))))) (q (q (q (q (q (q (w 0xc2423e878f0162 0xd604a80070616 0x32c0ae85830bc5 0x1d8a03bc2bf008e) (w 0x1162328479008a 0x1ec42e5808f0011 0xe9406180f48103 0x15dc2a485e30712)) (q (w 0x10d402280810e2e 0x2863c6847d0f1e 0xbaa022c4710089 0xd5418e83b3025e) (w 0x152405085dc8187 0x11f43c7878d0aee 0x28602280810e2e 0x135405082b300ed))) (q (q (w 0x25404086970186 0x1e3c3c0830b05de 0x884003830908fa 0x206586804504fa) (w 0x1de41a807709a9 0x143456980690101 0x1dc15980650f1a 0x2c4110803504aa)) (q (w 0xc2c3f980ad01c6 0x1c184847d0f1e 0x1a630881fe806b 0x1de3c68acd08e5) (w 0x1e32040c573013d 0x1df40408033020a 0x1de401a86e30016 0x1e043f982ef012a)))) (q (q (q (w 0x1c184847d0f1e 0x1e344a781048017 0x20419785b90066 0xbbc04a87790622) (w 0x11f43c787810fe6 0x172a019c0070612 0xd602285250c62 0x23c19d8b270ec5)) (q (w 0x2c3c087f3006a 0x1c18480330efa 0x2b3416e806e8017 0x2802019c78f0f1a) (w 0xd614384310d2e 0xccc022c50f158d 0x92a040c4710b72 0x11fa047c34d0552))) (q (q (w 0x1e3a04ac2b706f2 0x27942e2409f874a 0x143c44981fe8143 0x2c6460876e815b) (w 0xbec00d815905cd 0x32e1d3878e8187 0x1e0206ac35b01a9 0x9b41fc404b8096)) (q (w 0x3a61a0815081c7 0xd0a072c5ad01c9 0x14340c440eb8a1a 0x35619680d481db) (w 0x4fa078c4770625 0xcec12840ff8282 0x4561b88912820b 0x113a02bc2c500ad))))) (q (q (q (q (w 0xccc01b411785ea 0x4662f3878e806f 0x1e3a093c38d0f1d 0x7543c7413d8bb2) (w 0x5462b2878e827f 0x1e3a0acc56b0f1d 0xdf43c7415b8706 0x60e254878e82bb)) (q (w 0x1e3a0cec3930f1d 0xe1c3c741a5870a 0x6ee1c8878e836b 0x1e3a0e5c38f0f1d) (w 0xdd43c741d5841e 0x78e1d4878e83af 0x1e3a0f5c5e10f1d 0x177c3c741f18bba))) (q (q (w 0x83e2ed878e83e7 0x74a111c5cd095d 0x17341ce41d38b9a 0x8c62e684468457) (w 0x1d8a088c1110ec5 0x44c3b1412d825a 0x24e04987628227 0x1d8a11bc34f0ec5)) (q (w 0x64c3b1423b868a 0x65e0cb87628327 0x1d8a095c12b0ec5 0x61c3b140318062) (w 0x9261f98762830f 0x1d8a128c3a30ec5 0x4d43b141338266 0x4be0978762826b)))) (q (q (q (w 0x107a01cc1210071 0x48404b42538242 0x4860ac81f0812f 0xf7a0e1c36d0385) (w 0x75410781fd013e 0x7c4d1888083ab 0x9a6093830e84c7 0x4e2136c12703e1)) (q (w 0xc409a42738062 0x8642fb870c850b 0x1f417e818501b6 0x1f61b686870e7e) (w 0x7ac0fb818307bd 0x4fc08c82a7036a 0x60e21d83aa81b7 0x101c2c6820f08ba))) (q (q (w 0x36e08c813f01b6 0x6163b782e90ea9 0x8dc1e9815f0891 0xedc1ef8047090a) (w 0x60c21d83e1076a 0x60e2c681e903ee 0x10ec11b83e107a5 0x60c0f78277090a)) (q (w 0xb341eb41838b1a 0x1094030806b025e 0x117c2c68253046e 0x11241cc40618306) (w 0x202413b822b02be 0xf4c16583d480d7 0xf841da83b700d6 0x36c0c1845d00c2)))))) (q (q (q (q (q (w 0x16cc54940618b1a 0x1072035c7830eaa 0xb641e083b508a6 0xff422e845f11ce) (w 0xd040d583790216 0xc2422940db8816 0xdb416081be82bf 0x1e0c1fb87550286)) (q (w 0x76c23287790efa 0x1aa0c1c40b0492 0x60c292877d066a 0x1ae18482fb05de) (w 0xed4111815f0839 0x2b0c04d846906f6 0xd0406d83fb0452 0x125a035c37900d6))) (q (q (w 0x1e043bc809b846e 0x36e3b782f705ea 0x57e20584850eaa 0x1de424b80790699) (w 0x1dbc17b82f50f02 0x2a0afc15f0eaa 0x60e205848500f2 0x60c0d5c237167d)) (q (w 0x12120c1c15f05de 0x3840ea41bf8816 0x1df407b85b905c2 0x7c410781270716) (w 0x6fc28e8421167a 0x2c19c807907fa 0x60c3c0847d1656 0x102c232848d0ede)))) (q (q (q (w 0x12120afc15f05de 0xd640d5818380f2 0xed401141bf8816 0x32011c58d0422) (w 0xa6a0edc15f03ea 0x58c22d41e988d2 0x58e10781f10756 0x116a0f5c485046d)) (q (w 0x1d520c6c18d07c2 0x6cc004404b8096 0x3dc07d8091040e 0x246177841d02c2) (w 0xe2c07dc47d041d 0x147c2c688570122 0x3ea048c15f031a 0x24624680910756))) (q (q (w 0x102c04881eb0129 0x11a048c15f07f6 0x8a07dc1b5034a 0x12c15b837905de) (w 0x57c0ed80910047 0x66c11b83d68123 0x76c011815e82c3 0x244157800a8047)) (q (w 0x12a011c0230816 0xabc177800b03d2 0x1474105827903b6 0xbbc2c0815f0816) (w 0xd340a240238046 0x24613d815908fa 0x2ac04881e90239 0x2ae1a684968123))))) (q (q (q (q (w 0x2420afc00b0239 0x24628e840b055e 0xa4a0c6c48502c1 0x1c020d2c79b0f62) (w 0x1e0c1ed84f11492 0x73c20e825d07ce 0x56409f85af057a 0x1de422e8249067a)) (q (w 0x1fcc1fe800b08fa 0x1524205852508ca 0xbfc2bf851d0afa 0x27b20edc091023a) (w 0x57404c877d0582 0x114c00f81f3089a 0x10740e785af03a2 0x1d54044815908d2))) (q (q (w 0x19e432b886483d3 0xca41a681a5039a 0x69433c41cd87a6 0xc8c3be83351352) (w 0x9ec13a81cd0796 0x11940f481d304ae 0x160428e80230a4a 0x1de422f845d0afe)) (q (w 0x224183876f05f6 0x2440ed83090eaa 0x3720d2c2490afa 0x18ac35583ed1336) (w 0x1ac00f850f05b6 0x1dbc04481a5027e 0x119422e82490eaa 0x76c18483070046)))) (q (q (q (w 0x147420583fd0122 0x246163806080d7 0xf841fd82af0881 0xadc0b0858d090a) (w 0xde4035840b060e 0x5840c18440834b 0xde4205858507c2 0x1dbc1fb80448307)) (q (w 0x51407d80458b66 0xaec03c8485046e 0x8bc0c1858d0562 0xde4035840b08ca) (w 0x1fc0224079834a 0x1ac23281fb0122 0xf2420582af077e 0x694158807905f6))) (q (q (w 0x1ac1df81f106f2 0x7ea022c07906f2 0xbec0d2840b00c2 0x1ac1bc804500f2) (w 0xb6c00f8816808b 0x3a2030c7550ede 0x9bc1fb876f072a 0x2243bc824900de)) (q (w 0xca41228437092e 0x270c2d187a30c0e 0x16f44f486f30df6 0x11943aa85b309a6) (w 0x1141bc80230a4a 0x6fa03cc0450a02 0x83a03cc0790612 0x1ae22e848d00d6)))))))) (q (q (q (q (q (q (w 0x1ac03cc07908f9 0xc1c15b818c80d7 0x1ac246840b0ede 0x2460ae849080ff) (w 0xfdc2dc803d00fd 0x11426980910efa 0x102c1fe806f08ca 0x75201ec07900d6)) (q (w 0x6f414381ff038a 0x11619c80e10a1e 0x8c02281630edd 0x102c1fe851d091a) (w 0x172439e865f00f2 0xf43c083390b72 0x1494232806b00de 0x4c5a740458efa))) (q (q (w 0x195c07b80f50fe6 0xa9459e8a490802 0xce42328485023a 0xebc1c5809f0f02) (w 0xf4022826d041e 0xff428e851f00f2 0x1494246806b00de 0x83a009c0230816)) (q (w 0x6740f84023813e 0x1174111813c807b 0x116009841d0b16 0x7c2035c221063d) (w 0x1e3203cc13f0232 0x4fc107407f8a16 0xf9c0f180b28123 0x1e607d80788167)))) (q (q (q (w 0x1d603a810f0641 0x1aa070c13f061d 0x6ec03a406b8396 0x3d615282d080eb) (w 0x11a209ec1a313dd 0x5161e783d1053e 0xcfa0b1c197008d 0xd8c0c381970846)) (q (w 0x56e0ad80c28307 0xf4a0c6c1b105b1 0x1d42118047032e 0xfa03ac23700d6) (w 0x3444fa4115822a 0x34649088b3107a 0x67630881150405 0x67430880c905a9))) (q (q (w 0x4c2c540c981a2 0x6d415341a5880a 0x8dc0c983d107ae 0xffa0c9c1190612) (w 0x115c0a24045808a 0x3ec1e9414586c6 0x6fe0ae81f08363 0x20020e6c1e30845)) (q (w 0x72c09041d3821e 0x9ec0dd804683ab 0x504133805083b7 0xeec02982050aee) (w 0xd434b86570e2e 0x14f43c6850d0076 0xd614381bd0672 0x14407f80230f05))))) (q (q (q (q (w 0x22f4247813f0762 0xee2468781018a 0x49c072821b03f9 0xb9404c878307be) (w 0xbfc01480a301e6 0x8fc130803b0ef2 0x1e8c366869f0ce2 0xac27286f30dfa)) (q (w 0x2cf4056850f038a 0xa1c0de83390a7a 0x2c3c0876f006a 0x2cc40c7402b818a) (w 0x1bd43cd859f0856 0xee0018754806b 0x41a015c02b0239 0xac028c7810016))) (q (q (w 0x28e155878c80a7 0x3c2da89430059 0x19c20d83ad0fea 0x6f4051846b08ee) (w 0x1c5c0768339050e 0x1e043c6850d0862 0x19e59e80f30f06 0x11c07e80650089)) (q (w 0x83c01e838b0756 0x9441fe815103e2 0xf624684210492 0x91c00e804f07e1) (w 0xa9400784770efa 0x4e4219842f029a 0x9c33886b10c0e 0x13943fa86fd0df6)))) (q (q (q (w 0x109c29e81bd0a1e 0x3cc3c18067007a 0x108459e8b2b0052 0xce4015828705de) (w 0xac08380530f02 0x2b1a007c76f0f02 0x30200ec53d0212 0x72014c47900e2)) (q (w 0x2c23c801d884e 0x1de4433848e8057 0x20c09180f30762 0x6f419d831b0fea) (w 0xa43c6853d050e 0x2c09886570d2e 0x143c015878308f2 0xa63c0800f0676))) (q (q (w 0x1e0a015c40f0839 0x11e41778007003a 0x23dc0e8825a807b 0x143c01e809f07ce) (w 0xbbc5948007066e 0x1d543c0800f0052 0xe3b787810006 0x27c01181db03e5)) (q (w 0x3e0cf8466800f 0x2672014c1d10165 0xeb405080730382 0xb042dc83570292) (w 0x261423b80f50efa 0x2cf403f801d0022 0x109c2b983390a7a 0x11e415540118b62)))))) (q (q (q (q (q (w 0xc2c3c187790022 0x852008c7810006 0xf607b809904d6 0x1632022c9ab0b91) (w 0xf6c1a9404f827e 0xb042dc804f09a6 0xf8c42b80f50efa 0x13e2d8848903c6)) (q (w 0x14e00e85010121 0x101420783eb0121 0xf4027805308ca 0x14f42108b3d07be) (w 0x102201ec783084e 0x32c09f826510ae 0x14c1ef850103c6 0xf423c8783003a))) (q (q (w 0x1e3456687790616 0x1e0400183390022 0x4600181f5001a 0x764e985991451) (w 0xf62418a650011 0x20c01e404f967a 0x1cdc36286f706ca 0xf602784790182)) (q (w 0xf400e8549061d 0x14f446d828f0a16 0x7604f83e70672 0x56409f8029072d) (w 0x3c01181f3000e 0x27c00e878d159a 0xc2c21c80a707ce 0x57c00880030f02)))) (q (q (q (w 0x1d52001c7810076 0x122401540078016 0x1b3c355869307e2 0x314229801f026e) (w 0x1d2007c50d0f06 0x1dc0d8401182ba 0x3c3c680330562 0x1e0c052842701ae)) (q (w 0xc4bf819b03ae 0xba200ec76f05ea 0x1074201840f08ca 0x3141db80248047) (w 0x47c1a38254804b 0x9409c82850126 0x6d407d84230062 0x75c008897f0336))) (q (q (w 0x8c0f985730006 0x16e400e809f0336 0x75c008877d0582 0x8e3b780070006) (w 0xed403b80130809 0x1e3415883d301f6 0x16e400e809f0046 0x75c008877d0582)) (q (w 0x1c001897f0336 0x760ad87788023 0xc4bf81d70022 0x6b404f87828023) (w 0x103c3be83f7034a 0xfc41aa815d027e 0xa2c35883d30f1a 0x139410286fb04fa))))) (q (q (q (q (w 0x143c00f826f022e 0x14f40de800303ae 0x1dbc1dc875505ea 0x44001819b046e) (w 0x4411b801c8023 0x652008c00303ae 0x2c0c2e4401d82ba 0x143c00e877d0b72)) (q (w 0x6f429e833d0342 0xc0eb80070eaa 0x7340f9401d88f2 0x574035846907a6) (w 0x1722011c34d03ae 0x16e419a84790c62 0xa61b78184804b 0x2b4c00182b103ae))) (q (q (w 0x8c3be80250a4a 0x7406284790006 0xc6a011c0110ede 0x8c0de853d067a) (w 0x1dbc23c801d0112 0xd340ad40118022 0xf541868754803b 0x11e411b40239002)) (q (w 0x11fc3c18427008a 0x75c3aa853d1002 0x1df42dc80070666 0x4404f81e302ba) (w 0x6843aa40258006 0xc0eb80250046 0x26ea011c1e30022 0x7d43c181e10582)))) (q (q (w 0x8c04f84890022 0xc0ae877d06aa 0xbbc1a6813c804b 0x3ec00881d7004a) (w 0x62c0b0402b8006 0xac01282ef0f06 0x75c0ae877d0b72 0x27c00880031002)) (q (w 0x90a012c02303c6 0xc008802503ae 0x75c074877c8057 0x66c11b83d28067) (w 0x440f1880103ae 0x16e43c1818b0006 0x9404f802b0066 0x8e00180110046))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,12885934176),(2,1040449),(3,360472),(5,1253420),(6,1499176),(7,633889983548931146534397222937),(8,11275321440),(9,132507057758304),(10,58337459990946486665338935),(11,6288279922263919536238763205533721),(12,732891937394493123879929847825),(13,106115624263846),(14,1153027619760881708),(17,14966308960),(20,77380144848926075543289948),(23,4685909894469454659604),(24,79724055724060),(26,229255154393129),(27,1039897440581232572395092680720),(28,112159850864669),(31,33852284353152725176008720),(34,549498534341787708),(37,105565331324985),(38,703177749821777115434740514833),(40,105556941832233),(42,572010484828921881),(43,7951650457211626985303467270848604),(44,58492035665299827319150884659315023889),(48,756688307262029894),(52,402911603534287470364420850797956930076676),(54,549498534677331988),(55,132507057733676),(60,1085473622733078630),(62,4605276766547354335727587408496419905600634884),(63,1966185),(64,53330273738793),(67,186923150974995),(70,540415588130428418858223601302723918708752),(71,869288197913411628),(74,8892199941621522047072),(75,83572884127773),(77,1085473625350078492),(78,67076719222820),(84,208915733028924),(85,1085473625350078508),(88,106115489759272),(90,11584834534455803985946),(91,25502244956),(92,107606942281173402030587929),(93,572019279042813993),(94,7969961822626277163157),(95,869295893084733468),(97,1153027620231151799),(99,925793),(100,5798282454318275337859647625962469223068356971067841213166854004091550365929141567492),(102,6287802011520527106848753769906180),(103,572010484828938265),(104,2084425930695180890929630435571096191085585444913864146948),(105,209463877673001),(106,94905178138068790072827933),(108,229255154507817),(109,8892087301045785690137),(111,118210252169369),(112,1085489568738689126),(113,1062954528037675052),(115,209464549146644),(116,1153027620231143593),(117,1657386792661655593),(119,10805747849),(120,3416141),(122,102816686440476),(124,1572889),(125,106115691053182),(130,3984933604823004479517),(133,1153054008711536793),(134,23891599405),(135,102815008776220),(136,102814740275228),(137,120409073868828),(138,4259864304158219018464700833369092117988884496),(139,10957852425721525641241),(140,141303418986622),(141,65424901513241),(142,1573016),(144,1153054008510111870),(146,1711429987317686301),(147,105015911309438),(149,88521089130524),(150,121506437898268),(151,6936696432327499284508),(153,8117414157133414563868),(154,8117414157133414498332),(156,8117414157133011845148),(158,77378373745326615426113632),(159,132507191197798),(161,1711437683563659309),(162,77378373745326616365236268),(163,106115624296618),(164,3984775976087468785690),(165,9445705857618749947999),(167,15237474508084322050083),(169,7010591510957185433702),(170,1153054008711536823),(173,1153027620096893054),(174,106115691405438),(175,1572908),(176,9445602261634254635036),(177,869290396399943708),(179,703177749821822150881258446868),(180,107606942200088264483946500),(181,8523751516),(182,84628386293606159665537032),(185,208914793062445),(187,102816082632867),(188,12987016787981905403921),(190,124826276857142732424339497),(191,12986944727638283067409),(192,732894659248524229666949767173),(193,77378373745326616364810268),(194,92369178034256),(195,106113677910044),(196,13577312602188096577577),(198,7121289991997847896092),(200,1783461189855322142),(201,1085473623337058332),(203,106113677795356),(204,208914457829467),(205,106113677393948),(206,157161254251048699841595641234259020462998103765808566218679975940),(208,106113677860960),(209,106113677795424),(211,3914975527546003584279680633733164),(212,67077188984861),(213,106115221364764),(215,1153027620029784108),(218,106115691176062),(220,77379370009131377725997152),(221,105015911112830),(223,1153052359444095102),(225,4685981958108927680557),(228,579414275993167908674080931884),(229,105015911243902),(232,1630311),(233,7121285482900326932508),(234,1153054008308785278),(235,141300197212256),(236,15237582618115818586167),(238,122609909063777),(239,92919941062758),(240,442408),(242,111225344855152483302219793),(246,100617059360870),(248,140753461821566),(249,140752388079742),(256,89464347826474012186451973),(262,6014115999072938770436),(271,1603340847884378153),(274,129205167022124),(275,69825498292265),(277,7047494005754975993983),(278,208913383825453),(279,1085473625619234912),(280,141303351337057),(282,130854165962854),(283,12953559068),(284,111225344864159680141041701),(285,106115557187612),(286,229255423000673),(289,1153027620230996012),(292,121510732496924),(293,846773498378551340),(294,1062952877965000748),(295,94019519832167),(296,121509792972828),(298,1062952877964754988),(300,108863933407334),(303,7121289991997847920784),(305,10330428905398550601748),(308,1071978769655718014),(312,106114214690860),(313,66497856775233633371127836),(321,12953559098),(324,106114751537196),(332,10872856604),(334,13904159725234159616147472),(335,106114751782956),(338,12685107228),(340,106114751733804),(344,132504104607788),(348,9445602263833278488736),(354,945892580172179116144766713887),(359,981888085410471980),(361,812122821689136699504232480793),(363,106115557187628),(365,229254348742681),(367,195720653414441),(372,50582903922713),(374,8458458082579621847051328144220168),(376,208915397443681),(377,549498534005809177),(382,11585127268431583174698),(384,1062952328208990252),(391,130856783429758),(395,3501383071578177811993991674164262495066538013),(422,12953559084),(424,106114214592556),(431,1085473624411103334),(432,14093884494345543704638),(435,4685981958109129039910),(436,1783460091014864912),(437,38387564200828335626313769),(439,1153054011597127761),(441,549498534341607444),(444,141303418986592),(447,106115691372688),(448,869291496448401544),(461,10330428913094729293832),(464,572019281995604009),(470,67077793087524),(476,12953264156),(481,1157531219925631124),(482,141300197097568),(499,119311441272928),(500,102814336778268),(503,93696104703966974746763283),(507,12482748461),(520,8191345279406278180960),(542,532372554574119449971230244908),(543,14563868769),(549,1058449279075696684),(556,3800443643339194343465),(567,11806208975238510911513),(574,1572991),(576,8892159401528294359193),(587,1085473625686335584),(588,869299194237894700),(589,10200883209),(659,13577375657532494512176),(665,107606942240636057716105236),(678,314473646385201228491623096361),(689,56630687801352),(724,6789226047683496304688),(734,23891640423),(764,27202085455049552476389380),(765,218255339962372),(767,217706389553168),(772,3547417),(777,3350797),(783,3763523139640452431888),(784,15385134061506068627506),(801,3547421),(802,67077457805353),(807,14093884494345543311407),(815,3547433),(816,102816685588508),(819,3350827),(824,3547437),(829,3449143),(832,3547447),(835,3383611),(841,1540282755446136857),(847,3547457),(850,3252551),(856,3514697),(860,217710416576588),(863,224307486343244),(866,3449173),(870,3383639),(876,3481969),(877,216061149134924),(886,3514721),(890,3416421),(891,3449189),(895,3383655),(898,520009946601979083047069390682692925489239),(900,11437553315291949621286),(919,10920724719606486605832),(921,25569362023),(922,732891937394538162075562434568),(927,3383679),(972,3911115109376611991556),(973,3416405),(977,3383607),(979,8818030112621461872681),(984,3416445),(990,100066832949305),(991,1585320401456857117),(1024,106114751733918),(1031,209464213700706),(1042,1585329197751148561),(1053,94905178138069340432818202),(1056,11437553315291949621270),(1058,3394493675977620979744),(1063,195719982325801),(1065,208915732987964),(1078,3984789486336393797680),(1085,93696104717478324525719593),(1089,436879952932216857),(1091,1878058221969809413),(1095,22817767511),(1104,93694961032856553415655449),(1107,231454446256226),(1111,16624427273292065200537604),(1115,3984965144864071508004),(1118,32644797411105990808772644),(1125,1720444884563509310),(1134,195720049745956),(1152,968378385838825619),(1160,180324604911624),(1167,186923150942227),(1174,14093884496544566927422),(1177,14093884491596093177915),(1187,186923487027220),(1189,14094172729670101811310),(1191,67076719345705),(1197,1603340847951454243),(1198,1765480877145907216),(1199,84626873593023827017891857),(1206,93696104717478324525588505),(1209,89464347826477860678475781),(1212,8052849504587070771455789512204306),(1213,208915397484621),(1215,106115556016156),(1218,745532),(1238,28253585428),(1241,13135613107720948645992),(1242,1896118809564905576),(1244,67077457846292),(1249,549498535147175996),(1278,63473212956937401439810727507025707024),(1280,11806208975238511067181),(1286,1585320401456832537),(1289,38387564236874176417480720),(1293,279807093712985197594852851741),(1298,216056316764181),(1307,118761684787223),(1315,10330901791605359017992),(1318,59380540907580),(1339,572019281995989030),(1340,1612358493171146790),(1342,195720653889572),(1354,941353489002733713),(1355,552159645417589399154955108384),(1361,7932969247590541803664),(1362,869297544769233062),(1385,1966189),(1409,209464213700644),(1414,10872889493),(1440,103365435662364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2264135 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x6d440080210701 0x86001801101f6 0x1d52012c1d702c1 0x26b401b40218042) (w 0xd34160808908f2 0x75c183813d004a 0x1243be81f503c2 0x6d407d88010042)) (q (w 0x44001835502ba 0x22423c83728023 0x8c0eb81f28043 0xc7a001c0110006) (w 0xd54109877d054a 0x1a7c3388a01047e 0xce443681050e7a 0xa1c0de853d045a))) (q (q (w 0xc3bc8471000e 0x1e043de87810ede 0x37c44787828023 0x1a7c3628a0106aa) (w 0x8b43aa873d0e6e 0xc003828708e2 0x4400680110f02 0x4fc075878c8047)) (q (w 0x37c0ee40258a92 0xae0938269064e 0xac019c0810ef9 0x1cf4338823f0426) (w 0x940de8339050e 0x14f439b86f7043e 0x11c411687390db2 0x1e0402887550006)))) (q (q (q (w 0x4400680230022 0x1664453401181f2 0x8e2e589c30e6e 0x9623a833b0b95) (w 0x8cc2fc816f1089 0x2744c280730382 0x52439b86c5086e 0xd5c18a82170a7a)) (q (w 0x1cc434382c10b72 0x1df419c8471045a 0x7d40f08b41054a 0xc0af80110f02) (w 0x2340c8402b823a 0xa0414682170206 0xd5c18a883b01aa 0xcdc2dc88450582))) (q (q (w 0x6ec0e58480806f 0x4fc3be8489061e 0x5ec2de80370f7e 0x190c398868708ea) (w 0x1bb439b86f70e7a 0xc2c29e80250e76 0xde0fa81e10f1a 0xd5424485bd01c1)) (q (w 0x1d54025846f141a 0x1a7c37b86ed006e 0x9439e87370e76 0x7d43c6800d0a7a) (w 0x1fc20b8a1a804b 0x9429a828f0ae6 0x57c19b80030022 0x1162008c7810056))))) (q (q (q (q (w 0x1722012c33108ea 0x1df429e85b90e66 0x64c085833d08ea 0x31c3c6402b8232) (w 0xc008802b006f 0x7cc0ab81628057 0x57411d81d507a6 0x65c07d403b8232)) (q (w 0x8dc01ec3cf07ae 0xb041b480cc8097 0x14f42dc8020809f 0xc1c15b804b067a) (w 0xac3aa876f0232 0x574074404b8022 0x4643b7804b0efa 0x17ec027404b8022))) (q (q (w 0x9f401d877d029e 0x22f400c83ef0402 0x1de42d782f5039e 0x6f408c823702b6) (w 0x7c201dc7a30a06 0x5740aa87790f4e 0x197c01d80250efa 0x12c42786f30dfa)) (q (w 0xc08c87550a7a 0x8a012c02b0022 0x8e27f85350666 0x2004058812b0799) (w 0x1df40ae8321021e 0xc1c11b84710046 0x203c09240238ede 0x1e3429a84ff0046)))) (q (q (q (w 0x34c092402389a6 0xbbc17287788077 0xb4000818112f2 0x84c12786130482) (w 0x5740a386bf0d72 0x15ec3be854b0826 0x5cc0cc80eb03ca 0x19c432f87370e32)) (q (w 0xec14586fd0dee 0x1d54569878d109e 0x8c0fa81bd0a06 0xac0088003004a) (w 0x163454a80788003 0x408c813f056e 0x8e008876f060e 0x1e34012c0c70005))) (q (q (w 0x6fc01940238046 0xc0118119027e 0x943c680110002 0x8e17a88828003) (w 0x18c047851f0391 0x57407d80e300ba 0xc1c1a6824307ae 0x97c004402b8552)) (q (w 0xb64bf8289053e 0x25fc08c82b10079 0xee00080068067 0x1dbc0158119006d) (w 0xae00880010006 0xde07d803104a9 0xf607d83c104e5 0x1ba025c2cd0065)))))) (q (q (q (q (q (w 0xdc01e812f08be 0x3ec1e080310096 0xce01982b1069a 0x61c0cb8121008d) (w 0xac41a6803307a6 0x43c680110232 0xbd444180028067 0x1e3408c801d0ef2)) (q (w 0xac01d80110002 0x1e02000c0250066 0xe00080050772 0xa0a008c53d1499) (w 0x7042d182d100fa 0xc2404e8045010e 0x16ac39b86c50a7a 0x1cc4008835f161a))) (q (q (w 0xcf423a85b30b8e 0x143c0876f0006 0x89c00040038002 0x782001c0030023) (w 0xe3c680030022 0x4341af82990161 0x1dbc17887370dee 0x1e0411b85b30a7a)) (q (w 0x460088001000a 0x1d542d9853d0041 0x4008833d0006 0x251c10640038f1a) (w 0x7621380448023 0x22012c47d0001 0x2c341f380f7015e 0xac00e87828057)))) (q (q (q (w 0x1cdc37b85bd06be 0x16cc29e84790286 0xfdc18481a10002 0x25411b83790216) (w 0x2c0c0a1401d8006 0xfdc000853d08f2 0x1dbc28781bd0216 0xc241bc801d0356)) (q (w 0x7601287550006 0xde418382b702c1 0x1de400b876e8057 0xac3d186090cbe) (w 0x6a437986fd0136 0x5e29e85010b7a 0x187c3518a2504c5 0x114c0a5403387ba))) (q (q (w 0x103c01984390d26 0x182435883f11222 0x1bec00c827f0d9a 0x1cbc39a86f30dfa) (w 0x143c00f84e5022e 0x36c3bc876f037a 0x14f404d819b0056 0x94062801706f2)) (q (w 0xc00085b3003a 0xc19e80208007 0x7400085b30a7a 0x8e442940038f1a) (w 0x1bcc38a873114fa 0x13fc00085510a6a 0x74c19040178006 0x1cfc4968355002a))))) (q (q (q (q (w 0x16cc0e1877d002e 0x1e0418382370006 0x1e0200bc001000a 0x660008005060e) (w 0x82418e805b0269 0x6cc0c682b5079a 0x3d414c81df02ee 0x119439b885307ee)) (q (w 0x8dc00b816b136a 0x143c085350336 0x4063857300fe 0x1dbc0f080190006) (w 0x16cc2b9807f0352 0x244200bc0030002 0x1e0c1ee83e70936 0x424484950822))) (q (q (w 0x16ac4ae88ca8033 0x11c02f8138803b 0x8d40f683cd0532 0x1de417d8aa506ee) (w 0x4ec3528019003a 0x152450986b90db6 0x1194235840f0836 0x170c0c480eb0a4e)) (q (w 0x1cdc38c819b12f6 0xca419e873f0d62 0x1bcc37d86f70efa 0xa2c16f80bb075a) (w 0x31c00b83a1037a 0x143c085350b66 0xc2b9807f0002 0x9c200bc00b0007)))) (q (q (q (w 0xc0e8843f017a 0x1e0c00680050f02 0x5c3aa81e100aa 0x5454b40198002) (w 0x1ec21f80ef0892 0xd4414c8175012e 0x64138830706be 0xc15485b30f1a)) (q (w 0x16ac23880050f02 0x1d540f080550f06 0x1dbc0638001002e 0xfc0b8804c8033) (w 0x38c1eb401d82ce 0xaa4183834d0486 0x10f40d18152804b 0x199c10e80b48057))) (q (q (w 0xd844fe86bf0202 0x12414483cd06aa 0xce000864f0006 0xde19a847b08da) (w 0x124c164829d116d 0xcd42d98033062e 0xd8446580490c9e 0xc14483cd06aa)) (q (w 0x77a019c0370002 0x82c00081c506ce 0x29e40fc85a8806f 0x9201dc2ef0002) (w 0xc2928531078a 0x9600080050f02 0xc003876f0042 0xf619a80010b7e))))))) (q (q (q (q (q (q (w 0x21ec38481c7062d 0x16fc00187a30d0e 0xb04000836d0b56 0xbf4109824c807f) (w 0xd3424b87790562 0xcd400080050f02 0x257c45740458006 0x7428781c712e6)) (q (w 0x19ec43d88410e12 0x18f432a80450d16 0x1de42d5803f0c52 0x14ac29d8ad3092e) (w 0x11e401e85250a62 0x1e041a6877d066a 0x1c0448001000a 0xc00380210006))) (q (q (w 0x1df419a80010b7e 0x7607385c2800f 0x8bc01280218f1a 0x1dbc3aa8089060e) (w 0x42d980050f02 0x1e003803d88f2 0xf14292836f05d1 0xc56982b10a62)) (q (w 0x11e400080050f02 0x11e42d98020807f 0xa2010c0890002 0xac400381f508f2) (w 0x400287810006 0x1c3aa803f0042 0xa400e83c48053 0x11e42d980050f02)))) (q (q (q (w 0x1d5401f80890002 0x843aa401d800e 0x6e43158a468043 0x18420783e505b6) (w 0x7d423c81850a1e 0x143c083790112 0x8403780130002 0xc0038755007e)) (q (w 0x29dc0154007803a 0x2a9417981c50f06 0x2ac17d83c515a6 0x16cc00182d7035e) (w 0x1e041bb875508f2 0xae200ec001000a 0xc4bf876f0552 0x143c080070336))) (q (q (w 0x76435440218002 0x2e2014c00106d6 0xd63cd86f5006a 0xa4169896d0cf2) (w 0x3c21c816b08d6 0x143c080070336 0xdac28685ab0eaa 0x401085b30a9a)) (q (w 0xbb2007c78d0582 0x11dc35986ab0c12 0x143c0fa818507e2 0xdbc014c755003e) (w 0x1e0400182b10042 0xa201fc001000a 0x1c0cd81b9081e 0x8400080050f02))))) (q (q (q (q (w 0xc01f806f0026 0x22007c77d001e 0x4cc0888113059e 0xb4096824a8013) (w 0xff411282cf0896 0xfa400482510492 0x66c001897f001e 0x40028781000e)) (q (w 0xc1c01b8298801f 0xc3b782a904e2 0x1e0400783c5000e 0x1df4000836d000a) (w 0x8628680348027 0x1aac4b688a105a5 0x5ac23580210cf2 0x15341b5836d0b56))) (q (q (w 0x4c00082c10b66 0x1e0400783c50eaa 0x4e3be8001000a 0xff411283c30931) (w 0xfa400482510492 0x4c004c19b12fe 0x143c08003001e 0x69a007c001000e)) (q (w 0x4e4099803106fe 0xbec4bf82590532 0x1e0c1aa843c8027 0xf6400985631266) (w 0x1aac39b89110152 0x25fc00f8021136a 0x11943aa85b30336 0x143417d8ad308d6)))) (q (q (q (w 0x1e0400180ab0f1a 0x1df439f8001000a 0x1b0437989b28027 0x1e34569850d0026) (w 0xc4bf80ab05f6 0x4e00080050f02 0x3c3bc81e1000e 0x2ac56986448043)) (q (w 0x16cc00287810006 0x78401080298002 0x6ba010c00f0ef2 0x1de401080098012) (w 0x1e040038003001e 0xc0058001000a 0x240098028800f 0x400287810006))) (q (q (w 0x5c3aa82f50ef2 0x46c0194009800e 0x14cc015837f078e 0x1b1437b803b12b6) (w 0x1cdc34386ff0e7e 0x170c3be87830e62 0x11e4044801d05e6 0x1e34569850d0012)) (q (w 0x1de41a680ab028a 0x143c0800305ea 0x5c3aa800705de 0xf12004c0010b66) (w 0xa6400a877d006e 0xbbc0cd866102c2 0x1e0413882a903c2 0xc0038001000a)))))) (q (q (q (q (q (w 0xf32005c0090ede 0x59402180410456 0x9c20681290072 0xbf4109808f049a) (w 0x1cc439e86870c86 0x11e43be83350b92 0x9c4041800b007a 0x34154834d004a)) (q (w 0x16cc00481e10ede 0x400287810006 0x1e00b800705de 0x22c0b440098032) (w 0x1bdc23886c5123e 0x42d982f10e6e 0x26e2005c009000e 0x3600380010b66))) (q (q (w 0x2c064841502fd 0x1b1448f800d0116 0x1ba43a18737058a 0xbc433c862b0cae) (w 0x16cc0028003047a 0x42d5800708e2 0x1a2005c00905ea 0x1c0018059022a)) (q (w 0x19e417a80010b56 0x122c02b400f8cae 0x42d98a250f32 0x14ec295800708e2) (w 0x2372009c0850116 0xb0c00786210dea 0xb1400984d7036e 0x2423885b3000a)))) (q (q (q (w 0x22c00085ab000e 0x3643a1400f810a 0x2c0048007001e 0x2c06c86e88017) (w 0x342005c009000e 0x1824340879b110e 0x14001874b0e86 0x2417a80070002)) (q (w 0x4544b9819c801f 0x1d0c009c16d0736 0x106433c862b0cae 0x143c06c801f05d2) (w 0xc3bc85ab05ea 0x1d540048471000a 0x41188573002e 0xc05f4015800e))) (q (q (w 0x26e200ec2fb0033 0x1c00085b30a76 0x10fc51b80dc8043 0x74041801f1222) (w 0x1aac37487050f06 0x2423885b30c56 0xac44bf80170eaa 0x411882fb0006)) (q (w 0x4414c4025800e 0xb6c01240118106 0x5c3aa800908e2 0x4400e4025800e) (w 0x3c4443891f016e 0x943a1879b0f62 0x5c3aa800908e2 0x143c0044011800e))))) (q (q (q (q (w 0x2a8c0f3801a803b 0x14944dc401b86fe 0x6c0188255004b 0x1e0c00c80830532) (w 0x7400882ef019e 0x16cc11882b1002a 0x1c00b87550002 0x17ea008c00312fe)) (q (w 0x22c04285ff12b6 0xb14412817d0dee 0x1d0c3988737001a 0x143411e82f10dd2) (w 0x11c42d9878d15a6 0xbd400085ab000e 0x3600480170eaa 0x19e431586570025))) (q (q (w 0x36400f82e90832 0x14001800b001e 0x42d5800708e2 0x15cc287800905ea) (w 0x1d540048779001a 0xbec0c14005802e 0xc4bf8011000a 0x144a78008800b)) (q (w 0x1600380010b66 0x1400480230ef1 0x2e00b8755000e 0x5e40618a131295) (w 0x1ba43a1834d058a 0x1b411e85950852 0x1e341188ad30a1a 0x8400485b30006)))) (q (q (w 0x1404484710016 0x5c3aa80070002 0x24040128300801b 0xcd43be82fb06ee) (w 0x5d401787830b66 0x4002808908e2 0x2c00b8755000e 0x253c001800d0562)) (w 0x2400380010b66 0x17023a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h60 h64 h66 h82 h90 h100 h113 h116 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have good : Claims4 f s2264135 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z994,(R u37 Z1908 37),Z3327⟩,⟨(R (R Z436 u89 89) u105 105),Z1184,(R (R Z2376 u106 106) u126 126),Z3579⟩,⟨Z602,Z1425,(R u50 (R u36 Z2650 36) 50),Z3786⟩,⟨Z777,Z1585,Z2889,(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z184,Z1051,Z2053,Z3401⟩,⟨Z499,Z1212,Z2411,Z3620⟩,⟨Z652,(R (R Z1496 u89 89) u125 125),(R u101 Z2742 101),Z3835⟩,⟨Z803,Z1607,(R u57 Z2927 57),Z803⟩⟩,⟨⟨(R u71 Z320 71),Z1099,(R Z2193 u44 44),Z3454⟩,⟨(R Z544 u67 67),(R u57 Z1248 57),Z2467,Z3707⟩,⟨(R u7 Z713 7),(R u90 Z1527 90),Z2783,Z3881⟩,⟨(R u50 Z883 50),Z1638,(R u62 Z3178 62),(R u50 Z883 50)⟩⟩,⟨⟨(R u71 Z364 71),(R u7 Z1141 7),(R u101 Z2317 101),Z3519⟩,⟨(R Z572 u44 44),Z1384,(R (R u50 (R Z2565 u34 34) 50) u58 58),Z3754⟩,⟨(R u71 Z749 71),Z1559,(R Z2832 u39 39),Z3976⟩,⟨Z948,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z3262 u123 123),Z948⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R Z1017 u82 82),(R u101 Z1934 101),Z3339⟩,⟨(R u42 Z453 42),Z1194,Z2382,Z3591⟩,⟨(R Z621 u5 5),(R u90 Z1432 90),(R u36 Z2657 36),Z3801⟩,⟨Z788,Z1590,(R Z2907 u116 116),Z4158⟩⟩,⟨⟨Z261,Z1064,(R u57 (R u42 Z2070 42) 57),Z3432⟩,⟨(R Z515 u3 3),Z1219,Z2427,Z3652⟩,⟨Z678,Z1500,(R u62 Z2755 62),Z3854⟩,⟨(R u1 Z823 1),Z1612,(R u57 Z3011 57),(R u1 Z823 1)⟩⟩,⟨⟨Z334,Z1105,(R (R Z2219 u105 105) u123 123),Z3495⟩,⟨Z548,(R u57 Z1254 57),Z2483,Z3713⟩,⟨(R u7 Z720 7),(R u90 Z1532 90),Z2806,Z3885⟩,⟨Z921,Z1643,(R u62 (R Z3183 u58 58) 62),Z921⟩⟩,⟨⟨(R u71 Z368 71),(R u7 Z1149 7),(R u62 Z2332 62),Z3527⟩,⟨Z577,(R (R Z1391 u89 89) u123 123),Z2599,Z3759⟩,⟨Z761,Z1564,Z2839,Z3983⟩,⟨Z956,(R u36 Z1837 36),Z3300,Z956⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1022 u82 82) u116 116),(R u36 Z2023 36),Z3375⟩,⟨(R u90 Z469 90),Z1198,Z2394,Z3612⟩,⟨Z631,Z1447,(R u36 Z2666 36),Z3824⟩,⟨Z795,Z1595,(R u57 Z2919 57),Z795⟩⟩,⟨⟨Z287,Z1076,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3437⟩,⟨Z525,Z1223,Z2435,Z3658⟩,⟨Z700,Z1508,(R u62 (R u50 Z2764 50) 62),Z3873⟩,⟨(R u65 Z849 65),Z1627,(R u57 Z3015 57),(R u65 Z849 65)⟩⟩,⟨⟨(R u7 Z339 7),Z1126,(R (R (R Z2270 u100 100) u106 106) u124 124),Z3505⟩,⟨Z557,(R u90 (R (R Z1335 u82 82) u89 89) 90),Z2487,Z3719⟩,⟨(R u71 Z733 71),(R u90 Z1543 90),Z2811,Z3943⟩,⟨Z932,Z1655,(R Z3232 u64 64),Z932⟩⟩,⟨⟨(R u1 Z389 1),(R u71 Z1167 71),(R u62 (R u42 Z2341 42) 62),Z3534⟩,⟨Z588,Z1399,Z2619,Z3764⟩,⟨Z769,Z1571,(R Z2858 u103 103),Z4000⟩,⟨(R Z966 u67 67),(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R Z3313 u124 124) u126 126),(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨Z158,Z1032,(R u36 Z2029 36),Z3385⟩,⟨Z493,Z1205,(R Z2406 u39 39),Z3616⟩,⟨Z644,Z1471,(R u37 Z2716 37),Z3828⟩,⟨Z799,Z1603,(R u57 Z2923 57),Z799⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1087,Z2170,Z3446⟩,⟨Z535,Z1227,Z2462,Z3665⟩,⟨Z704,(R u62 Z1515 62),(R u62 Z2768 62),Z3877⟩,⟨(R u50 Z871 50),(R Z1631 u64 64),(R u62 (R u57 Z3112 57) 62),(R u50 Z871 50)⟩⟩,⟨⟨(R u7 Z344 7),(R u7 Z1132 7),(R u37 Z2294 37),Z3510⟩,⟨(R Z568 u44 44),Z1364,(R u57 Z2503 57),Z3739⟩,⟨(R u71 Z742 71),Z1555,Z2821,Z3961⟩,⟨(R Z943 u3 3),Z1765,Z3257,(R Z943 u3 3)⟩⟩,⟨⟨Z410,(R u71 Z1174 71),(R u62 (R u42 Z2348 42) 62),Z3574⟩,⟨Z596,(R (R Z1418 u26 26) u60 60),(R (R Z2643 u113 113) u116 116),Z3780⟩,⟨Z773,Z1581,(R Z2883 u64 64),(R (R Z4047 u60 60) u124 124)⟩,⟨Z975,(R u101 Z1891 101),Z3321,Z975⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z995,(R u37 Z1909 37),Z3328⟩,⟨Z440,Z1187,(R (R Z2378 u106 106) u126 126),Z3585⟩,⟨Z605,Z1426,(R u50 Z2651 50),Z3787⟩,⟨Z778,Z1586,Z2894,(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1054,Z2057,Z3424⟩,⟨Z500,Z1213,Z2414,Z3644⟩,⟨Z663,(R Z1497 u125 125),(R (R Z2748 u113 113) u125 125),Z3837⟩,⟨Z804,Z1608,(R u57 Z2928 57),Z804⟩⟩,⟨⟨(R u71 Z321 71),Z1100,(R Z2194 u44 44),Z3458⟩,⟨(R Z545 u67 67),(R u57 Z1250 57),Z2472,Z3708⟩,⟨(R u7 Z714 7),Z1528,Z2795,Z3882⟩,⟨(R Z885 u26 26),Z1639,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z885 u26 26)⟩⟩,⟨⟨(R u71 Z365 71),(R u7 Z1143 7),(R (R Z2325 u105 105) u125 125),Z3521⟩,⟨Z573,(R Z1388 u89 89),(R (R u50 (R Z2566 u34 34) 50) u58 58),Z3756⟩,⟨(R u71 Z751 71),Z1560,Z2833,(R (R Z3977 u60 60) u124 124)⟩,⟨Z950,(R u36 Z1824 36),(R (R Z3263 u123 123) u125 125),Z950⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1018 u82 82) u116 116),(R u101 Z1939 101),Z3341⟩,⟨(R u42 Z455 42),Z1195,Z2385,Z3593⟩,⟨(R Z625 u5 5),(R u90 Z1434 90),(R u50 (R u36 Z2659 36) 50),Z3806⟩,⟨Z790,Z1591,Z2909,(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨Z264,Z1067,(R u57 (R u42 Z2074 42) 57),Z3433⟩,⟨(R Z519 u3 3),Z1220,(R Z2430 u103 103),Z3653⟩,⟨Z679,Z1502,(R u62 (R u50 Z2758 50) 62),Z3861⟩,⟨(R u1 Z827 1),Z1614,(R u57 Z3012 57),(R u1 Z827 1)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1123 u82 82),(R (R Z2220 u105 105) u123 123),Z3500⟩,⟨Z549,(R u122 (R u90 Z1327 90) 122),Z2484,Z3715⟩,⟨(R u7 Z722 7),Z1534,Z2807,Z3886⟩,⟨Z922,Z1644,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z922⟩⟩,⟨⟨(R u71 Z369 71),(R u71 Z1161 71),(R u62 (R u42 Z2335 42) 62),Z3528⟩,⟨Z581,(R Z1392 u123 123),Z2615,Z3760⟩,⟨Z764,Z1565,Z2841,Z3994⟩,⟨Z958,(R (R u36 (R Z1839 u34 34) 36) u44 44),Z3310,Z958⟩⟩⟩,⟨⟨⟨Z141,Z1023,Z2025,Z3380⟩,⟨(R u90 Z472 90),Z1199,Z2398,Z3613⟩,⟨Z635,Z1468,(R u37 Z2703 37),Z3825⟩,⟨Z796,Z1597,(R u57 Z2920 57),Z796⟩⟩,⟨⟨Z288,Z1077,(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58),Z3439⟩,⟨Z526,Z1224,(R (R Z2456 u44 44) u64 64),Z3660⟩,⟨Z701,(R u62 Z1509 62),(R u50 Z2765 50),Z3874⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R Z1628 u64 64),(R u62 (R u57 Z3106 57) 62),(R (R (R Z859 u82 82) u89 89) u113 113)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1127 u82 82),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3506⟩,⟨Z558,Z1341,(R u57 (R u50 Z2490 50) 57),Z3722⟩,⟨(R u71 Z736 71),(R Z1550 u126 126),Z2813,Z3944⟩,⟨Z935,Z1656,(R Z3233 u64 64),Z935⟩⟩,⟨⟨(R u1 Z392 1),(R u71 Z1169 71),(R u42 Z2342 42),Z3545⟩,⟨Z593,Z1400,Z2620,Z3775⟩,⟨Z770,Z1572,Z2859,Z4001⟩,⟨(R Z968 u67 67),(R u37 Z1876 37),(R (R Z3316 u124 124) u126 126),(R Z968 u67 67)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z1044 u5 5),(R u36 Z2030 36),Z3386⟩,⟨Z494,Z1206,(R Z2407 u39 39),Z3617⟩,⟨(R Z647 u69 69),Z1473,Z2722,Z3829⟩,⟨Z800,Z1604,(R u57 Z2924 57),Z800⟩⟩,⟨⟨(R u7 Z304 7),Z1092,Z2188,Z3449⟩,⟨Z538,Z1228,Z2463,Z3666⟩,⟨Z705,(R u62 Z1516 62),(R u62 (R u50 Z2770 50) 62),Z3878⟩,⟨Z876,(R Z1632 u64 64),(R u57 Z3116 57),Z876⟩⟩,⟨⟨(R u71 Z361 71),(R u7 Z1135 7),Z2299,Z3512⟩,⟨(R Z569 u44 44),Z1365,(R u57 Z2506 57),Z3750⟩,⟨(R u71 Z745 71),Z1556,Z2824,Z3964⟩,⟨Z944,(R u36 Z1773 36),(R (R Z3258 u123 123) u125 125),Z944⟩⟩,⟨⟨(R u65 Z415 65),(R u71 Z1175 71),(R u62 Z2349 62),Z3575⟩,⟨Z597,(R u90 Z1421 90),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3782⟩,⟨Z774,Z1582,(R Z2885 u64 64),Z4057⟩,⟨Z982,(R u101 Z1901 101),Z3322,Z982⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z996,(R u37 Z1913 37),Z3333⟩,⟨(R u42 Z444 42),Z1191,(R (R Z2380 u106 106) u126 126),Z3586⟩,⟨Z609,Z1428,(R u36 Z2653 36),Z3789⟩,⟨Z780,Z1588,Z2901,Z4146⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1058,(R (R Z2059 u100 100) u103 103),Z3425⟩,⟨Z503,Z1215,Z2418,Z3645⟩,⟨Z675,(R (R Z1498 u89 89) u125 125),Z2753,Z3840⟩,⟨Z811,Z1609,(R (R u57 Z2929 57) u58 58),Z811⟩⟩,⟨⟨(R u71 Z330 71),Z1101,(R (R Z2217 u105 105) u123 123),Z3469⟩,⟨Z546,(R u57 Z1251 57),Z2473,Z3710⟩,⟨(R u7 Z716 7),Z1529,(R (R Z2800 u114 114) u126 126),Z3883⟩,⟨Z917,Z1641,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z917⟩⟩,⟨⟨(R u71 Z366 71),(R u7 Z1145 7),Z2329,Z3524⟩,⟨Z574,(R (R Z1389 u89 89) u123 123),(R (R u50 (R Z2567 u34 34) 50) u58 58),Z3757⟩,⟨Z758,Z1562,Z2834,Z3979⟩,⟨Z952,(R u36 Z1825 36),Z3298,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1020 u82 82) u116 116),(R u101 Z1941 101),Z3372⟩,⟨(R u42 Z458 42),Z1196,Z2388,Z3599⟩,⟨Z626,Z1437,(R u50 Z2660 50),Z3820⟩,⟨Z791,Z1592,(R Z2910 u116 116),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R Z269 u5 5),(R Z1072 u69 69),(R u42 Z2124 42),Z3434⟩,⟨Z522,Z1221,(R Z2432 u103 103),Z3654⟩,⟨Z687,Z1503,(R u50 Z2760 50),Z3866⟩,⟨(R u1 Z830 1),Z1617,(R u57 Z3013 57),(R u1 Z830 1)⟩⟩,⟨⟨(R u7 Z337 7),(R Z1124 u82 82),(R (R Z2222 u105 105) u123 123),Z3501⟩,⟨Z551,(R u122 (R u90 Z1330 90) 122),Z2485,Z3716⟩,⟨(R u7 Z723 7),(R u90 Z1537 90),Z2808,Z3940⟩,⟨Z924,Z1653,Z3211,Z924⟩⟩,⟨⟨(R u71 Z370 71),(R u71 Z1163 71),(R u62 Z2339 62),Z3530⟩,⟨Z582,(R (R Z1393 u89 89) u123 123),Z2616,Z3762⟩,⟨Z765,Z1566,Z2843,Z3995⟩,⟨Z961,(R (R u36 (R Z1842 u34 34) 36) u44 44),(R (R Z3311 u124 124) u126 126),Z961⟩⟩⟩,⟨⟨⟨Z155,Z1025,Z2026,Z3382⟩,⟨(R u90 Z478 90),Z1200,Z2401,Z3614⟩,⟨Z637,Z1469,(R u37 Z2710 37),Z3826⟩,⟨Z797,Z1598,(R u57 Z2921 57),Z797⟩⟩,⟨⟨Z289,Z1079,(R (R u42 (R Z2142 u34 34) 42) u58 58),Z3443⟩,⟨Z529,Z1225,(R (R Z2458 u44 44) u64 64),Z3661⟩,⟨Z702,(R u62 Z1510 62),(R u50 Z2766 50),Z3875⟩,⟨Z865,(R Z1629 u64 64),(R u62 (R u57 Z3110 57) 62),Z865⟩⟩,⟨⟨(R u7 Z342 7),(R Z1128 u82 82),(R (R (R Z2275 u100 100) u106 106) u124 124),Z3508⟩,⟨Z560,Z1362,(R u57 (R u50 Z2493 50) 57),Z3724⟩,⟨(R u71 Z739 71),Z1553,Z2815,(R (R Z3957 u60 60) u124 124)⟩,⟨(R Z938 u3 3),Z1657,(R Z3234 u64 64),(R Z938 u3 3)⟩⟩,⟨⟨(R u1 Z398 1),(R u71 Z1171 71),(R u62 Z2345 62),Z3550⟩,⟨Z594,Z1402,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3776⟩,⟨Z771,Z1579,Z2869,(R (R Z4014 u60 60) u124 124)⟩,⟨Z970,(R u37 Z1885 37),Z3318,Z970⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z1046 u5 5),Z2031,Z3388⟩,⟨Z496,Z1209,(R Z2408 u39 39),Z3618⟩,⟨(R Z649 u69 69),Z1487,(R u101 Z2729 101),Z3830⟩,⟨Z801,Z1605,(R u57 Z2925 57),Z801⟩⟩,⟨⟨(R u7 Z305 7),Z1094,(R Z2191 u44 44),Z3451⟩,⟨(R Z540 u67 67),Z1232,Z2465,Z3668⟩,⟨(R u7 Z707 7),(R u62 Z1520 62),(R u62 (R u50 Z2771 50) 62),Z3879⟩,⟨(R u50 Z877 50),Z1634,(R u57 Z3117 57),(R u50 Z877 50)⟩⟩,⟨⟨(R u71 Z362 71),(R u7 Z1137 7),(R u101 Z2304 101),Z3514⟩,⟨(R Z570 u44 44),Z1366,(R (R u50 (R Z2562 u34 34) 50) u58 58),Z3752⟩,⟨(R u71 Z746 71),Z1557,(R Z2829 u39 39),Z3972⟩,⟨Z945,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z3259 u123 123) u125 125),Z945⟩⟩,⟨⟨(R u65 Z418 65),Z1182,Z2359,Z3577⟩,⟨Z598,(R u90 Z1422 90),(R (R Z2646 u113 113) u123 123),Z3783⟩,⟨Z775,Z1583,Z2887,(R (R Z4062 u60 60) u124 124)⟩,⟨Z989,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3324,Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1002,(R u101 Z1933 101),Z3337⟩,⟨(R u42 Z447 42),Z1193,(R (R Z2381 u106 106) u126 126),Z3589⟩,⟨(R Z620 u5 5),(R u90 Z1431 90),Z2654,Z3791⟩,⟨Z787,Z1589,(R Z2906 u116 116),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨Z247,Z1060,(R u57 (R u42 Z2067 42) 57),Z3427⟩,⟨Z509,Z1217,Z2420,Z3651⟩,⟨Z677,(R (R Z1499 u89 89) u125 125),(R u50 Z2754 50),Z3841⟩,⟨(R u1 Z814 1),Z1611,(R u57 Z3010 57),(R u1 Z814 1)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1102,(R Z2218 u105 105),Z3477⟩,⟨Z547,(R u57 Z1253 57),Z2476,Z3712⟩,⟨(R u7 Z719 7),(R u90 Z1531 90),(R (R Z2804 u114 114) u126 126),Z3884⟩,⟨Z919,Z1642,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z919⟩⟩,⟨⟨(R u71 Z367 71),(R u7 Z1148 7),(R u42 Z2330 42),Z3525⟩,⟨Z575,(R (R Z1390 u89 89) u123 123),Z2594,Z3758⟩,⟨Z759,Z1563,Z2837,Z3980⟩,⟨Z954,(R u36 Z1828 36),Z3299,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1021 u116 116),Z2011,Z3373⟩,⟨Z467,Z1197,Z2392,Z3610⟩,⟨Z628,(R Z1445 u124 124),(R u50 (R u36 Z2663 36) 50),Z3823⟩,⟨Z794,Z1594,(R Z2911 u116 116),(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1075 u69 69),(R (R (R u42 (R Z2138 u34 34) 42) u44 44) u58 58),Z3436⟩,⟨Z523,Z1222,(R Z2434 u103 103),Z3656⟩,⟨Z699,(R u62 Z1504 62),(R u62 Z2762 62),Z3868⟩,⟨Z833,Z1618,(R u57 Z3014 57),Z833⟩⟩,⟨⟨(R u7 Z338 7),(R Z1125 u82 82),Z2256,Z3503⟩,⟨Z552,(R u122 (R u90 Z1333 90) 122),Z2486,Z3718⟩,⟨(R u7 Z725 7),(R u90 Z1538 90),Z2810,Z3941⟩,⟨Z926,Z1654,Z3231,Z926⟩⟩,⟨⟨Z386,(R u71 Z1165 71),(R u42 Z2340 42),Z3531⟩,⟨Z583,Z1394,Z2618,Z3763⟩,⟨Z768,Z1568,(R Z2855 u103 103),(R (R Z3996 u60 60) u124 124)⟩,⟨(R Z964 u67 67),(R (R u36 Z1843 36) u44 44),(R (R Z3312 u124 124) u126 126),(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z1028,(R u36 Z2028 36),Z3384⟩,⟨(R (R Z488 u66 66) u106 106),Z1202,(R Z2404 u39 39),Z3615⟩,⟨Z641,Z1470,(R u37 Z2712 37),Z3827⟩,⟨Z798,Z1600,(R u57 Z2922 57),Z798⟩⟩,⟨⟨Z293,Z1080,(R (R (R u42 (R Z2143 u34 34) 42) u44 44) u58 58),Z3445⟩,⟨Z531,Z1226,(R (R Z2461 u44 44) u64 64),Z3663⟩,⟨Z703,Z1514,(R u62 Z2767 62),Z3876⟩,⟨(R u50 Z868 50),(R Z1630 u64 64),(R u62 (R u57 Z3111 57) 62),(R u50 Z868 50)⟩⟩,⟨⟨(R u7 Z343 7),Z1129,(R u37 Z2291 37),Z3509⟩,⟨Z567,Z1363,(R u57 (R u50 Z2497 50) 57),Z3733⟩,⟨(R u71 Z740 71),Z1554,Z2817,Z3960⟩,⟨(R Z940 u3 3),Z1658,Z3247,(R Z940 u3 3)⟩⟩,⟨⟨(R u1 Z401 1),(R u71 Z1172 71),(R u62 (R u42 Z2346 42) 62),Z3572⟩,⟨Z595,Z1411,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3778⟩,⟨Z772,Z1580,(R Z2881 u64 64),Z4034⟩,⟨Z972,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3319,Z972⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z1049 u5 5),Z2051,Z3390⟩,⟨Z497,Z1210,Z2409,Z3619⟩,⟨(R Z651 u69 69),(R (R Z1495 u89 89) u125 125),(R u101 Z2736 101),Z3833⟩,⟨Z802,Z1606,(R u57 Z2926 57),Z802⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1098,(R Z2192 u44 44),Z3452⟩,⟨(R Z541 u67 67),Z1233,Z2466,Z3670⟩,⟨(R u7 Z710 7),(R Z1521 u26 26),(R u62 Z2773 62),Z3880⟩,⟨(R u50 Z880 50),Z1637,(R u57 Z3118 57),(R u50 Z880 50)⟩⟩,⟨⟨(R u71 Z363 71),(R u7 Z1139 7),(R u101 Z2311 101),Z3515⟩,⟨(R Z571 u44 44),Z1372,(R (R u50 Z2563 50) u58 58),Z3753⟩,⟨(R u71 Z748 71),Z1558,(R Z2831 u39 39),Z3973⟩,⟨Z947,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R Z3260 u123 123) u125 125),Z947⟩⟩,⟨⟨(R u65 Z424 65),Z1183,Z2370,Z3578⟩,⟨Z599,(R u90 Z1423 90),(R u50 Z2648 50),Z3784⟩,⟨Z776,Z1584,Z2888,Z4071⟩,⟨Z992,(R u37 Z1907 37),Z3325,Z992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
