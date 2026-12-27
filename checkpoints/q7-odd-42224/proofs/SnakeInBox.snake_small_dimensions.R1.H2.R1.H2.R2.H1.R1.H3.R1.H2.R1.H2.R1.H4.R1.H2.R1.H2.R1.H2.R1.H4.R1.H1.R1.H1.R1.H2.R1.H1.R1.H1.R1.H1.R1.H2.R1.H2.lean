import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138549740404776) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 6376054855) (lf 7986798679)) (node (node (lf 3288604689) (lf 15301640271) (lf 3288604689) (lf 3288604689)) (lf 132503030849705) (lf 139103053717709) (lf 3285391)) (node (lf 2214797333) (lf 1116994424628641944) (lf 108203214782563847118798886) (lf 3408193)) (node (lf 123705863905425) (lf 5436399625) (lf 1080994218402152652) (lf 3441023))) (node (node (node (lf 4630814725) (lf 12214362166) (lf 4630814725) (lf 4630814725)) (lf 7181131819) (lf 8120967255) (lf 2056315)) (node (node (lf 12013707411) (lf 138552693194836) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 53332689952801) (lf 3326223)) (node (lf 3959676955) (lf 4228341791) (lf 62129454227497) (lf 3359063)) (node (lf 29139809902627) (lf 1925315) (lf 62129856716849) (lf 1105999))) (node (node (node (lf 1630343) (lf 116560715481146) (lf 1630343) (lf 1630343)) (lf 1351139265060618276) (lf 6241869907) (lf 208915598884972)) (node (node (lf 117108257235091) (lf 16107044966) (lf 117108257235091) (lf 117108257235091)) (lf 846777897163571364) (lf 1153045214430625952) (lf 3227943)) (node (lf 1279072873453092876) (lf 4228259873) (lf 7449976939) (lf 3457383)) (node (lf 125905424130211) (lf 1712335) (lf 9445818464106941382832) (lf 16912449543))) (node (node (node (lf 106501) (lf 15301640259) (lf 106501) (lf 106501)) (lf 12819226791) (lf 6241869909) (lf 1720442135784570942)) (node (lf 84023517438318590189256710) (lf 9076653869361651925142) (lf 130307766132963) (lf 3391797)) (node (lf 12819095707) (lf 6778691653) (lf 68727060930661) (lf 3375481)) (node (lf 88859811084653856798556166) (lf 6107619411) (lf 2023603) (lf 136349643374616)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (lf 101716168335497) (lf 103367511432038389123694614) (lf 16712130743)) (node (node (lf 11879456905) (lf 16107044943) (lf 11879456905) (lf 11879456905)) (lf 131953274978448) (lf 6510338135) (lf 3391749)) (node (lf 84122774184073) (lf 105016045559979) (lf 62129454243941) (lf 3522881)) (node (lf 2617548835) (lf 12101532530699875680264) (lf 7584211047) (lf 10201653272))) (node (node (node (lf 13221568645) (lf 116560447045686) (lf 13221568645) (lf 13221568645)) (lf 129204361715875) (lf 8120885273) (lf 8389615675)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 123710025212113) (lf 3211543)) (node (lf 102815008776339) (lf 516151) (lf 8121098345) (lf 3318163)) (node (lf 55528894275619) (lf 7315529805) (lf 13577312605488510795824) (lf 14362001415))) (node (node (node (lf 2751537157) (lf 12483084346) (lf 2751537157) (lf 2751537157)) (lf 7449485359) (lf 104576584825608357357961242) (lf 208915598770268)) (node (node (lf 117110136316053) (lf 138554572243056) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163456660) (lf 6778806307) (lf 3408169)) (node (lf 2214846487) (lf 175926021586976) (lf 15906726115) (lf 3285391)) (node (lf 125905424130181) (lf 1712209) (lf 974931) (lf 100065759117336))) (node (node (node (lf 1187975) (lf 16107044931) (lf 1187975) (lf 1187975)) (lf 401455) (lf 6510321741) (lf 14093861976347205419070)) (node (lf 100615582834835) (lf 101717107974313) (lf 130307766132901) (lf 3522869)) (node (lf 14966841503) (lf 46734412128261) (lf 7584194637) (lf 3473785)) (node (lf 100617059377319) (lf 14295916691) (lf 1859795) (lf 102265856147496)))) (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 1108003719927611542) (lf 206716307161192)) (node (node (lf 7674638256168252833928) (lf 16912449615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187619) (lf 105784551419033653416149022) (lf 3514795)) (node (lf 101715094446217) (lf 9224218816401005428890) (lf 66528037642343) (lf 3195211)) (node (lf 12013838499) (lf 12175328519692063703106) (lf 7449927727) (lf 12080701492))) (node (node (node (lf 1105927) (lf 12214648886) (lf 1105927) (lf 1105927)) (lf 128655344124075) (lf 991317) (lf 8255135803)) (node (node (lf 3556974613) (lf 15033221216) (lf 3556974613) (lf 3556974613)) (lf 169328347856916) (lf 141302345474257) (lf 3408153)) (node (lf 119857371898002) (lf 4228341815) (lf 136905372803301) (lf 3375461)) (node (lf 29139809902597) (lf 14832738501) (lf 141303419347153) (lf 15301640199))) (node (node (node (lf 79790579942186610048679940) (lf 1695811) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468967) (lf 14832853147) (lf 139104127525053)) (node (lf 954862087049461892) (lf 11437512784544503578646) (lf 15772442787) (lf 3195179)) (node (lf 4228112411) (lf 680003) (lf 16846282987) (lf 3408241)) (node (lf 30239321546787) (lf 7584096337) (lf 1007667) (lf 10201194520))) (node (node (node (lf 1302663) (lf 16912449603) (lf 1302663) (lf 1302663)) (lf 401449) (lf 8389369941) (lf 141303956250849)) (node (lf 118209782161559) (lf 136901614297257) (lf 1062977070778040484) (lf 3473719)) (node (lf 6509830175) (lf 1026932878448541828) (lf 8389501005) (lf 3391869)) (node (lf 1384489) (lf 6241820693) (lf 2023543) (lf 13892911144)))) (node (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034107016) (lf 712789) (lf 1153058410315186360)) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 1004422578034032798) (lf 3211535)) (node (lf 828746454143238280) (lf 16912982202) (lf 66527500754985) (lf 3457357)) (node (lf 12013887651) (lf 1925325) (lf 131407344681134) (lf 12483354682))) (node (node (node (lf 581639) (lf 12482797626) (lf 581639) (lf 581639)) (lf 3288637453) (lf 794649) (lf 16846250171)) (node (node (lf 5704425477) (lf 15301656676) (lf 5704425477) (lf 5704425477)) (lf 103915996995733) (lf 1013431976714698912) (lf 3277083)) (node (lf 2214764557) (lf 105015911309487) (lf 131957033566376) (lf 3539301)) (node (lf 6778429477) (lf 663631) (lf 9445818464107210014928) (lf 16107044871))) (node (node (node (lf 684626317392527492) (lf 14362001475) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819243183) (lf 1810525) (lf 1139548160517701820)) (node (lf 47832447000599) (lf 105015642841255) (lf 13134568226422340206628) (lf 3440941)) (node (lf 10805829783) (lf 1728707) (lf 68727060930667) (lf 3539313)) (node (lf 56628540153895) (lf 1728595) (lf 13651140118577370775602) (lf 123155503644696))) (node (node (node (lf 1695919) (lf 14362001487) (lf 1695919) (lf 1695919)) (lf 925745) (lf 139103053766869) (lf 141303889133792)) (node (lf 7895918115861830975622) (lf 136901614280857) (lf 61029942616103) (lf 3440955)) (node (lf 2214797329) (lf 113263053914246) (lf 139104396091621) (lf 3539325)) (node (lf 10920940892388331929636) (lf 117112082825364) (lf 8121147447) (lf 125355600674856))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100067638165556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402149) (lf 6376054807) (lf 7986798647)) (node (node (lf 5436088337) (lf 15302516836) (lf 5436088337) (lf 5436088337)) (lf 132503030800529) (lf 1135030266232520908) (lf 3318163)) (node (lf 1677893641) (lf 1531963) (lf 108203214755541699262988326) (lf 3440961)) (node (lf 88521290481808) (lf 663621) (lf 1135037413930598604) (lf 3473791))) (node (node (node (lf 78582687194285503361908741) (lf 13087719478) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 58827831894059) (lf 6510272537) (lf 1024123)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 6510321745) (lf 3457297)) (node (lf 3959644179) (lf 516155) (lf 8121032805) (lf 3424599)) (node (lf 55528088969251) (lf 1925339) (lf 62129722695729) (lf 1695879))) (node (node (node (lf 1122313) (lf 117660227125306) (lf 1122313) (lf 1122313)) (lf 1351139265060618252) (lf 6241869851) (lf 208915598884956)) (node (node (lf 117110136283283) (lf 16643981414) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 1859683) (lf 3309863)) (node (lf 1279072873855746060) (lf 175926021586976) (lf 7315742763) (lf 3539303)) (node (lf 125906229436579) (lf 1695943) (lf 9445818463007429755056) (lf 16912539772))) (node (node (node (lf 630797) (lf 15302418532) (lf 630797) (lf 630797)) (lf 16040452263) (lf 8389369947) (lf 1720442135784439870)) (node (lf 84023517546408279848181766) (lf 9076626847213796245654) (lf 128108474425541) (lf 3424565)) (node (lf 14966579355) (lf 5704818693) (lf 7584194661) (lf 3408249)) (node (lf 88859811120685952352403462) (lf 5839151123) (lf 2056419) (lf 138548666662936)))) (node (node (node (node (lf 1597573) (lf 12080242740) (lf 1597573) (lf 1597573)) (lf 128105521160359) (lf 1108007568553951430) (lf 16577650871)) (node (node (lf 11879587985) (lf 16107823216) (lf 11879587985) (lf 11879587985)) (lf 1466419) (lf 6510338079) (lf 3416479)) (node (lf 101715094462613) (lf 7010609527555859234970) (lf 66527500755045) (lf 3547567)) (node (lf 2886000675) (lf 745549) (lf 62129856897071) (lf 11274616839))) (node (node (node (lf 11074183301) (lf 117659958689846) (lf 11074183301) (lf 11074183301)) (lf 129205167055019) (lf 794709) (lf 1007723)) (node (node (lf 29138736029715) (lf 136353804124246) (lf 29138736029715) (lf 29138736029715)) (lf 12550824083) (lf 141302345490653) (lf 3227927)) (node (lf 120409073901723) (lf 516143) (lf 66528037642281) (lf 3342687)) (node (lf 3557105701) (lf 7315628109) (lf 13577312605488242360368) (lf 14362402902))) (node (node (node (lf 22541666230281) (lf 131953878499386) (lf 22541666230281) (lf 22541666230281)) (lf 3154468903) (lf 14967087323) (lf 141304224768189)) (node (node (lf 117110136283269) (lf 138555109113976) (lf 117110136283269) (lf 117110136283269)) (lf 1499191) (lf 7181492323) (lf 3424553)) (node (lf 4228128799) (lf 175926021586976) (lf 16846266603) (lf 3309935)) (node (lf 125906229436549) (lf 7583965261) (lf 974899) (lf 102264782405656))) (node (node (node (lf 1302673) (lf 16107724912) (lf 1302673) (lf 1302673)) (lf 3288719401) (lf 8389402717) (lf 141304224751857)) (node (lf 118207768879251) (lf 101717107974297) (lf 128108474179749) (lf 3359031)) (node (lf 1318945) (lf 125908377247941) (lf 68726792429645) (lf 3539321)) (node (lf 783718705347707014) (lf 14698602707) (lf 1859763) (lf 11274838056)))) (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 1108007568553853078) (lf 141303956299961)) (node (node (lf 1204243) (lf 16913129596) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 123710025195735) (lf 3547567)) (node (lf 6789122479188201341064) (lf 9224227823600260169882) (lf 7584161895) (lf 3244363)) (node (lf 15235063971) (lf 1695949) (lf 110620845065368920025317422) (lf 12214255623))) (node (node (node (lf 73735) (lf 131953610063926) (lf 73735) (lf 73735)) (lf 3288686629) (lf 696345) (lf 16980599019)) (node (node (lf 29138736029701) (lf 131956428636256) (lf 29138736029701) (lf 29138736029701)) (lf 1387137825643986964) (lf 123709890896033) (lf 3424537)) (node (lf 2214813717) (lf 4228341807) (lf 132506789388457) (lf 3391845)) (node (lf 55528894308389) (lf 15906480325) (lf 141303419347121) (lf 15301927012))) (node (node (node (lf 92918464454789) (lf 1695939) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 16846151899) (lf 1153060609606910172)) (node (lf 1237015) (lf 11437512780695877238806) (lf 1053967672365564066) (lf 3244331)) (node (lf 6375596059) (lf 811075) (lf 15772442795) (lf 3441009)) (node (lf 56627600613411) (lf 7583965201) (lf 811091) (lf 13892780056))) (node (node (node (lf 1433735) (lf 16913031292) (lf 1433735) (lf 1433735)) (lf 3288670225) (lf 8389369933) (lf 141304157634800)) (node (lf 118209782145171) (lf 136901614297241) (lf 1044961022799544484) (lf 3522871)) (node (lf 270361) (lf 1630279) (lf 132507057873125) (lf 3416479)) (node (lf 26940786663461) (lf 12544200348022960848916) (lf 991351) (lf 116559507521576)))) (node (node (node (node (lf 2483134469) (lf 136351522422836) (lf 2483134469) (lf 2483134469)) (lf 1400875) (lf 8120885333) (lf 140754200477880)) (node (node (lf 82814444134824463330082835) (lf 14227914836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282405043) (lf 1843297) (lf 3244303)) (node (lf 828750302635278472) (lf 16912982196) (lf 7047274537) (lf 3424597)) (node (lf 8338730055520019054755) (lf 1794255) (lf 1974385) (lf 1105987))) (node (node (node (lf 1122439) (lf 13087752250) (lf 1122439) (lf 1122439)) (lf 7315267621) (lf 8120967193) (lf 16846119099)) (node (node (lf 5704687637) (lf 131956697071716) (lf 5704687637) (lf 5704687637)) (lf 103916265447589) (lf 1153045214564941984) (lf 3391773)) (node (lf 6241394709) (lf 105015911309471) (lf 136355080077480) (lf 3359079)) (node (lf 6778298373) (lf 647239) (lf 9445818464107210014896) (lf 16107233392))) (node (node (node (lf 756683911430455428) (lf 14362894422) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040468655) (lf 53332555817045) (lf 1153060608667254972)) (node (lf 47832446984211) (lf 105015642742935) (lf 13134550210374361710628) (lf 3457325)) (node (lf 12819112095) (lf 1859779) (lf 7584194667) (lf 3359091)) (node (lf 56628540137507) (lf 5839167571) (lf 2056439) (lf 125354526933016))) (node (node (node (lf 927837191354318982) (lf 14362992726) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288670225) (lf 123709890928845) (lf 3195139)) (node (lf 7896026205551422750854) (lf 136901614182553) (lf 61029808365607) (lf 3522875)) (node (lf 6509830169) (lf 581701) (lf 132507057823949) (lf 3359103)) (node (lf 10920940888539839889416) (lf 990909030104334484) (lf 974951) (lf 11275124776))))) (node (node (node (node (node (lf 1106053) (lf 102266661453876) (lf 1106053) (lf 1106053)) (lf 101716705222823) (lf 52232641470487) (lf 7986667575)) (node (node (lf 82209907429036952849055752) (lf 835663) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318457376912) (lf 1826911) (lf 3326211)) (node (lf 10330320810210796666888) (lf 11585104751532957909034) (lf 108203214782563847118569510) (lf 3473729)) (node (lf 123156108132496) (lf 5436383241) (lf 1957999) (lf 3539327))) (node (node (node (lf 10000343173) (lf 12214460470) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318601250) (lf 991319) (lf 8389615723)) (node (node (lf 14161240211) (lf 125358687682646) (lf 14161240211) (lf 14161240211)) (lf 12282388643) (lf 6510321697) (lf 3358995)) (node (lf 6107389979) (lf 4228309039) (lf 66527500738601) (lf 3359067)) (node (lf 3557072931) (lf 1053962173398220994) (lf 13577312605488510992464) (lf 14227767303))) (node (node (node (lf 1140924421) (lf 123157785346106) (lf 1140924421) (lf 1140924421)) (lf 1351139265060569100) (lf 6376087579) (lf 1711436586065690716)) (node (node (lf 99516071190661) (lf 16912449638) (lf 99516071190661) (lf 99516071190661)) (lf 828761849185206420) (lf 6913040483) (lf 3326247)) (node (lf 1302559) (lf 21475344432) (lf 7449960547) (lf 3211631)) (node (lf 99517145063557) (lf 1827023) (lf 1007735) (lf 92369177608216))) (node (node (node (lf 13691363460) (lf 835651) (lf 13691363460) (lf 13691363460)) (lf 16040583343) (lf 68725987057749) (lf 1720442135247568958)) (node (lf 84023517546408279781031942) (lf 9076653869361651826838) (lf 130307497681093) (lf 3473717)) (node (lf 12819095703) (lf 6778560517) (lf 68727060930637) (lf 3424633)) (node (lf 96218610196643) (lf 14430150867) (lf 2056403) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 13893009460) (lf 1204359) (lf 1204359)) (lf 128104447402121) (lf 999917328870719638) (lf 2039929)) (node (node (lf 14027071633) (lf 16643981391) (lf 14027071633) (lf 14027071633)) (lf 3691421747) (lf 6376087639) (lf 3449251)) (node (lf 101715631349911) (lf 9224227824150620029098) (lf 7047274597) (lf 3424585)) (node (lf 11208532131) (lf 876621) (lf 7584210991) (lf 11275395112))) (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (lf 129205167022243) (lf 8120967253) (lf 1007707)) (node (node (lf 3556941843) (lf 138552827412566) (lf 3556941843) (lf 3556941843)) (lf 1482805) (lf 123710025212065) (lf 3277079)) (node (lf 120409073868947) (lf 516127) (lf 7584161833) (lf 3490145)) (node (lf 2751766533) (lf 100344827939109294114897932) (lf 13577312604388730732592) (lf 15033171975))) (node (node (node (lf 2751602697) (lf 136351925076026) (lf 2751602697) (lf 2751602697)) (lf 4228243499) (lf 14832853203) (lf 141304224653501)) (node (lf 810731505810817156) (lf 11437260579116744491030) (lf 15772459235) (lf 3457321)) (node (lf 6375612447) (lf 21475229728) (lf 15906726059) (lf 3342703)) (node (lf 1026913085091496068) (lf 53331750395921) (lf 1007715) (lf 10201096216))) (node (node (node (lf 1433745) (lf 16643981379) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 68725718556749) (lf 141304224751841)) (node (lf 100615985504407) (lf 136901614297269) (lf 130307497435301) (lf 3408183)) (node (lf 270367) (lf 125908377182341) (lf 8389501029) (lf 3219847)) (node (lf 819750800968704134) (lf 14430134419) (lf 1728691) (lf 13087604776)))) (node (node (node (node (lf 1597603) (lf 125356405981236) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 9076798001593970114710) (lf 136905775456441)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 123710025162911) (lf 3383707)) (node (lf 720660063086346376) (lf 139100906021045) (lf 62129454243881) (lf 3260747)) (node (lf 11476983971) (lf 1679555) (lf 132507192090799) (lf 12214919222))) (node (node (node (lf 188423) (lf 136351656640566) (lf 188423) (lf 188423)) (lf 7315267627) (lf 8120868889) (lf 16980599003)) (node (node (lf 46732801155093) (lf 136354475212896) (lf 46732801155093) (lf 46732801155093)) (lf 1387137825643986964) (lf 141302345474209) (lf 3195163)) (node (lf 6241394715) (lf 4228341791) (lf 136904835899561) (lf 3424613)) (node (lf 55528088969221) (lf 15906611405) (lf 132507057660081) (lf 835591))) (node (node (node (lf 92919001325701) (lf 14227767363) (lf 92919001325701) (lf 92919001325701)) (lf 11879702699) (lf 14967070875) (lf 1153060609606910140)) (node (lf 30238247673875) (lf 11437512784544503480342) (lf 1876069) (lf 3375405)) (node (lf 6375596055) (lf 1614019) (lf 9224444023324234498218) (lf 3457393)) (node (lf 30239724216359) (lf 132506252353741) (lf 811059) (lf 116558433779736))) (node (node (node (lf 1433759) (lf 14227767375) (lf 1433759) (lf 1433759)) (lf 7583703081) (lf 123709890978005) (lf 141304157634784)) (node (lf 118209782210711) (lf 101716973658265) (lf 1062975421309026468) (lf 3359035)) (node (lf 270353) (lf 6912925767) (lf 139104396091627) (lf 3441021)) (node (lf 57727649128487) (lf 120960574963908) (lf 8121147495) (lf 117659019165736)))) (node (node (node (node (lf 4630618117) (lf 138550545711156) (lf 4630618117) (lf 4630618117)) (lf 3959808043) (lf 5839167513) (lf 136905708339384)) (node (node (lf 10134659219) (lf 131955623329876) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 53332690051105) (lf 3260687)) (node (lf 828750302635262088) (lf 1564735) (lf 66528037642341) (lf 3490133)) (node (lf 1351717) (lf 1925327) (lf 62129856946281) (lf 1597575))) (node (node (node (lf 1237127) (lf 12482895930) (lf 1237127) (lf 1237127)) (lf 7315169293) (lf 991257) (lf 2072701)) (node (node (lf 46732801122309) (lf 136354743648356) (lf 46732801122309) (lf 46732801122309)) (lf 103916265447573) (lf 9445746397716005126304) (lf 3522845)) (node (lf 1279039888104259596) (lf 105015844126878) (lf 136355549880488) (lf 3408231)) (node (lf 55528894275589) (lf 778319) (lf 8892402629997261095088) (lf 16643981319))) (node (node (node (lf 139277) (lf 15033172035) (lf 139277) (lf 139277)) (lf 11745452199) (lf 68725987057755) (lf 8255299679)) (node (lf 47832447049751) (lf 7010591510958326464662) (lf 13134568224772871192612) (lf 3522861)) (node (lf 14966595743) (lf 1613893) (lf 68726792478821) (lf 3424627)) (node (lf 56628540203047) (lf 6107603027) (lf 2023651) (lf 10201382936))) (node (node (node (lf 1187857) (lf 15033172047) (lf 1187857) (lf 1187857)) (lf 7583703081) (lf 139103322218709) (lf 3227907)) (node (lf 1253401) (lf 833265998702641304) (lf 56631493189671) (lf 3350935)) (node (lf 6509830161) (lf 4765294601) (lf 139104396091597) (lf 3383707)) (node (lf 10920940892388331929608) (lf 120960574849172) (lf 974935) (lf 131952670539816))))) (node (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 52232641372183) (lf 16712130775)) (node (node (lf 10805715081) (lf 1695846) (lf 10805715081) (lf 10805715081)) (lf 131953275027624) (lf 6510338139) (lf 3350935)) (node (lf 88520954929301) (lf 11585104751532957909018) (lf 1908841) (lf 3506497)) (node (lf 1335331) (lf 565257) (lf 7584211051) (lf 10200743943))) (node (node (node (lf 11074084997) (lf 13893025846) (lf 11074084997) (lf 11074084997)) (lf 102816082649251) (lf 712729) (lf 8389615707)) (node (node (lf 7748434236364146507923) (lf 14362132566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 12986944728738600452128) (lf 3522835)) (node (lf 10404369013426501148690) (lf 4228309023) (lf 7047258153) (lf 3277151)) (node (lf 6778298403) (lf 1679437) (lf 13577312605488510992432) (lf 14228185172))) (node (node (node (lf 22541666164741) (lf 125356808634426) (lf 22541666164741) (lf 22541666164741)) (lf 3288719399) (lf 6107586587) (lf 1711436586065690716)) (node (node (lf 117108257235077) (lf 136355548954736) (lf 117108257235077) (lf 117108257235077)) (lf 846776247694688404) (lf 7181475939) (lf 3375401)) (node (lf 2214846491) (lf 21475344416) (lf 7449960491) (lf 3244399)) (node (lf 125906229469349) (lf 1958095) (lf 974947) (lf 98966247473176))) (node (node (node (lf 9961593105864873607174) (lf 1597542) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 68725987057741) (lf 1720439936224313406)) (node (lf 87421443301523) (lf 9076653868811560468630) (lf 130307766132933) (lf 3506485)) (node (lf 14966579351) (lf 55531042086981) (lf 8389533805) (lf 3449251)) (node (lf 100616656707747) (lf 14698586323) (lf 2056371) (lf 100066832859176)))) (node (node (node (node (lf 1335431) (lf 116560312827956) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 1108007568553951382) (lf 8121147497)) (node (node (lf 14027202705) (lf 16644694136) (lf 14027202705) (lf 14027202705)) (lf 3959857203) (lf 6376054815) (lf 3482023)) (node (lf 101715631349909) (lf 9224227824150620029082) (lf 57731273498665) (lf 3539273)) (node (lf 11476967587) (lf 876635) (lf 7449960551) (lf 12080021511))) (node (node (node (lf 13221798021) (lf 125356540198966) (lf 13221798021) (lf 13221798021)) (lf 128654538793122) (lf 6510256153) (lf 1007675)) (node (node (lf 46732801122323) (lf 125359358771296) (lf 46732801122323) (lf 46732801122323)) (lf 169328347856932) (lf 141302345490593) (lf 3293463)) (node (lf 102265185853586) (lf 34638576148527) (lf 8121032745) (lf 3514795)) (node (lf 6778331173) (lf 14027432133) (lf 141303419347177) (lf 15033491552))) (node (node (node (lf 2751668233) (lf 138550948364346) (lf 2751668233) (lf 2751668233)) (lf 4228243495) (lf 16846135515) (lf 141304224522429)) (node (lf 954846693886673028) (lf 11437512784544503578662) (lf 15369789603) (lf 3522857)) (node (lf 2080595991) (lf 581699) (lf 16040943843) (lf 3375473)) (node (lf 1368103) (lf 62127843418129) (lf 1007699) (lf 13087473688))) (node (node (node (lf 1695889) (lf 16644595832) (lf 1695889) (lf 1695889)) (lf 7583703087) (lf 6241820749) (lf 141304224686305)) (node (lf 118208171548823) (lf 101717107875993) (lf 1062977070778040516) (lf 3424567)) (node (lf 2214846489) (lf 954875284410613892) (lf 7315693645) (lf 3375485)) (node (lf 819750800901554310) (lf 1744981) (lf 1126035161941164210) (lf 11274936360)))) (node (node (node (node (lf 873787397950718084) (lf 12080431156) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 6510272597) (lf 140754200477928)) (node (node (lf 3422724115) (lf 123159530176596) (lf 3422724115) (lf 3422724115)) (lf 3691405347) (lf 1008928926708908190) (lf 3227913)) (node (lf 828750302635278484) (lf 12685099188) (lf 8121032807) (lf 3342667)) (node (lf 15235080355) (lf 1794253) (lf 131957436039342) (lf 12482723847))) (node (node (node (lf 319495) (lf 138550679928886) (lf 319495) (lf 319495)) (lf 7315218469) (lf 991329) (lf 16980598971)) (node (node (lf 3556941829) (lf 138553498501216) (lf 3556941829) (lf 3556941829)) (lf 169328347742228) (lf 1153045214564942032) (lf 3244315)) (node (lf 6241345557) (lf 4228309039) (lf 136905372803241) (lf 3457381)) (node (lf 3557072901) (lf 1695823) (lf 141303419314385) (lf 1106022))) (node (node (node (lf 92919001391241) (lf 14228676692) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 9224371956933029675162) (lf 1153060609606779068)) (node (lf 30238650343447) (lf 101717107957911) (lf 13134568226422340206660) (lf 3391789)) (node (lf 10805829787) (lf 1630403) (lf 1941613) (lf 3482023)) (node (lf 56628003282983) (lf 1080978823360118928) (lf 679987) (lf 117657945423896))) (node (node (node (lf 1695903) (lf 14228774996) (lf 1695903) (lf 1695903)) (lf 401425) (lf 139103322218715) (lf 141304157569248)) (node (lf 6715326495144419672198) (lf 136901614280873) (lf 1062977070777794724) (lf 3391803)) (node (lf 794657) (lf 963883583311200390) (lf 139104127639781) (lf 3473789)) (node (lf 10920688686960707141640) (lf 120960574963860) (lf 8121147479) (lf 123156577386536)))) (node (node (node (node (lf 2483200005) (lf 102266795671606) (lf 2483200005) (lf 2483200005)) (lf 3959775267) (lf 794711) (lf 140754200363192)) (node (node (lf 10403094675) (lf 136353669906516) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 6510338081) (lf 3293455)) (node (lf 1269787) (lf 4228341815) (lf 7584161893) (lf 3539285)) (node (lf 2751766563) (lf 1794243) (lf 62129856946225) (lf 1695751))) (node (node (node (lf 1368199) (lf 13893058618) (lf 1368199) (lf 1368199)) (lf 1351106279309082636) (lf 6376104027) (lf 1711436586065690716)) (node (node (lf 99516071190675) (lf 138553766936676) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 1153045214564843680) (lf 3211559)) (node (lf 1279072873855795212) (lf 105015575691422) (lf 1925227) (lf 3424615)) (node (lf 99517145063587) (lf 909391) (lf 9445818464107209818288) (lf 16644104312))) (node (node (node (lf 5167521805) (lf 15033983072) (lf 5167521805) (lf 5167521805)) (lf 12819226795) (lf 68725718605909) (lf 1720442135784570974)) (node (lf 84022336846697872777953286) (lf 9076653869361651925158) (lf 13134568226422339960868) (lf 3375413)) (node (lf 10671579287) (lf 6778626117) (lf 8389501035) (lf 3252619)) (node (lf 88858040197222780681601030) (lf 5704933395) (lf 2023635) (lf 131951596797976))) (node (node (node (lf 3288473613) (lf 15034081376) (lf 3288473613) (lf 3288473613)) (lf 7583703057) (lf 139103322218701) (lf 3252619)) (node (lf 2214797335) (lf 1116994424628740264) (lf 108203214782563847118798918) (lf 3375425)) (node (lf 123705863954585) (lf 663623) (lf 139104127590605) (lf 3408255)) (node (lf 10920940892388331913224) (lf 1761367) (lf 974903) (lf 136350717116456))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x266a38bc71707211ac6358810494df253452c4a6d836614840ff494985da2522535c4c50a1e287c52184d894d3155c32c4a67851a0b4a532c47908ad238e17182e104c2238a531c2c50bda0fe2323c5d10baa191c530c73709b1297e18f82950686240452c4a41851a0aba06ac0d701aa19fa366c36114811af635e86cc94bb190452dc95f0b5925c60f3897094b3036430282d093670dd4281473793661cda359c7670d651a6634c806694af0dd426284fe94ab0bec30d4a538bca13041d783f494a31c0c49b8a248d1f1a3c3664a4f91ee07fa365c7670d95293614a831f03b228944c181fc949719ac4844a4983fe291e1a588f791ee1b2a522c0f305c51c4e38983909487269c3644a41898a135a51fc0f1082128f61b0851f09bd28ee02181fe947304d41f94a3781e20b8251ac0f105de0b82519c1e705bd28c61b584f48e2b06b40ff468187221a0438a4a2f839e140a476c5e3099a23b43294a2d91ee1aca515c28f124528a650781c9042a13c427983b300520dba493c17f124d289e07882e2944b180c0ec82ce9447141c0dc84de944313642e68640943f143c0ec81f8931b17442e5898c92070a34481430b861a0c2c31d815f0261273e0ec851b03f527364e686550762273a50ec17b12d21902470c8e1055d284623c8a10943711f41fe4a19816a0ada390c77d0e41285e04f8451026128564728640942714d40e4821494230f9c1fd4a0f83920db42794a0d89260fac2054a0b82d60d1a504c3290689281e1f383f4940b0704278477b8ef61df436f4a03850201ea500c573099a13ba4ffc0c707f127f62f9861093f71624244866493f30a3c15749f7898a13620edc2d1059e036c0ee81db0cfd27d6311864093e71d9c3ba49cd8cb6195c2ba857d1399199e2ff83290b12145446d416382c6115424b46658cce171433249f18c5e0c124f7c5cb0ba2198a4f6c5cd0ba2136c4f5c8f5055d27a644e866f112d1c6e3b3871a93cf17fc19882d093cb174432149e388b20fea4f0c3dd08be0fca4efc60b05c1277626784f093b71c441c849d9838e0b124ebc4890cc527560f4833905b926764ce813c93a708fc1228543044927462f483f6939f18cc4e6c635074925de4a7876e8e7725dc39d49cb83d201ea4e4c6090c39271e0e08214938b238430846bb8ee61aea4e1c9a1056d27062bc84f0937f12dc260815d03051b861d983b10ca51a2e15b868b0dc126764ce834c937b1cdc308868f0ed1258e47c834c8d171a2c4b149af8c4615b432049999226137a399c9af0e6626624ddc709069926e63148642936f177427849b58bb60c3a4d9c7570eed26c60f382a505c526be262850b09b526b647a84da85cb178417249ab83ce0a9416e425984b2238e0ad807a8d7b1a3c37246938d261af236dc7570db51cce471873293531d444d3c7730e6526960df82c08d5f0a7c16046838d061aba48fc51d0c2223e41a547098e12247c30846b58eda1ad236bc7730dad1b6636c86e293470a8405f82c28db31d9c36c491392261cca4d0c8df0e011b463b686d0933f179c32c499d92261aea4cdc66b0c3d2666285861090af215c00b49978cda187a4cac5110c21264e3d3887700f5264636c87358ece1cd241dc83b0f32005a4c7c2f905ea1ffa4c6c9530689262e304861a93130bdc4c3c5350c3d261618f8904930723fc3634981899e13ca4bfc4d10bdd1bae0b181308d2b1bac34a897d8dfe25ee0b9834692f3181c30d49778efa1d3a4bac3310cc525ce03383910d321db4388497185be0b8c0b280f8929b2534375496f868e240416846ef8dde23dc1a1496d8a62185a4b5c47d07ed25a6487834c92070ca4397c90306891cb6397872c92cf13ac1fc496585f218724b1c701069925861f2841092bf1dc43a8495d8e0a256e3478755128525664a7874e92af0a8406182c292ab25343bd4953926619824a8c34b126724cc3bd493b8e1224ec331473f8ece1cfa379c6930de5253e3be877a929b1a5437f834692971cfc3b3878092930a6c17049478c6e17ba3b2c7670ec925160af80a301ed250e2c485a6928309c449fc173069924f6242865e92771a4c3c249398f0224de3b386ee8e471e043b38722926b0f9c2f749338efa1bfa498c2b10dd31a4c374492f87ca102a358c6e10ee61ac23adc5d90c861d6c3be876e925b03041f483f6925711c43214929833a0862493c18100f5249634a83d90d431d6c2ec468780ce1a1c350492383560aba490c1b9055d247e349876a923b0c1432082350689246e0d982ae923305ec1a3471d8d1a1dd2348c6910e39242629b8908922f0a3c1584915921e0d1a489c7730e0124461a38643121f1c043b8c7730ee12436179861a92170bb430c490985ee1862483c77d0e752416301827103b20d0c481c2cf12031bfc47fc77d0dd523f629b861891f70d1c47cc76511ef1d9c381467f8006019c33d876d0d3119f6001867f0cf923d637288f38eae1cda478c28d056123be349870891db11dc23f83a491d7000c1c8867d0ebe1c4a474c47d0ca51a3634686e291cf190430888e58ee2238e3b9876291c31d8c46fc7730dc123760c7822f07430e8400b48db83b214042ea82ce91b310dc21288a291af108421d87d691ab2254210889691a7234c45c85111175234e28e850b1181234642688c7119f0c7c466c2790689) (q (ReplayFast.packedGroup 6 0x197a19ac3350cc52d26447865b0cae15d42be863515a52d1e2fe88aa968b25642d34b438866227a5a0c6330aee19621b1c00b06c52cfe191897a967b0c5c32d493f84fa248c46f8701127d2cee02781af04e207fc3478705127d2ce621c8896966f073c06982e6966b245c1918b30966726841a24b3193420d1a588cb1108212cbe0d5868a965b0cac196868496570d34594c6ff129e2c7a593c4c50a1e1362592caf510092c8e13e893e964315fc2bb8724963f18bc19189d6963b09f457e4725901a1c9258dc1af09b12c6616f82e302ca027407c4b17904e005400580130e512c564778ad4962726a42d34b1181ea125c2054951864625445844b0f84c207aa586c62f13ad2c2e0d788a4927724ec56a4b098c5e2bba583c5fb0b1218bc191866112662b52582c2ed0c392c0e176829b05812c061918ad495ff05dc1a64afd86460d1257dc62f06462be61a2893315dd2bde147832315c12bd63048af0928713142b181af09b2269c3a8894295e71f1c578c2ed0c35275e2fe89d695df17ec2c4866095db0764575c4c50a051df6005877c95a7002c5694ae9890e122c4b94ae7809e14b40ff427384e60174122470b80261c2a392c0150026002c3924ae591be1c045044ae391be1c0456a4ae195aa2b7e3808add91be248a56dc0b5056128f62b18a3c95b3151c56bc0670e96164a56ac271068929964a786609077005400987548efb0054009883a86c700543be4023817201841b18049035a008a197c32f14c92b4e00a80130e812b4621587d8959f181c4534acd89e613c41d9836e959706bc0ff4ac98bfe0b3a532c29503aa087416785c50609276e3f787eb0cfd084e2f283f68223084c0888210936b217443e87ad0cfd2616137855912e508260e782d301a60454104811691af1a1c39540e7818203a4073811313aa015c03d4873886e21fa437c75508521c62435c75d08761d52433c8d7114610a43ec4863851a1e9c158885f91be1bb242dc425087a1f5a42bc437087a1f62429c3790819208e26685ee90130a44149867c8f1318ec3c4830e8fdb17844da40e785560fa40738129014d1f3e324864108c611cc31287128f7717941fc47a7851a0b423cec28d059d1e26096839e8efb004c3b3477386aa0fea3b6c2951309005e3dd80168ebb1ebc3ae47578f861d5a3aac7890ea91d063df87408e531e5439447258f221c923b3c7a710ad1c663d587188e1b1edc386470b8f661c2a37ec78d0df91d7e31a8a64874b1e8c1d2435780820d5a1bbc3c306ed0de61e183788def1e8c37b43a58f3a0e9200ac0150749002e00583a48027004c1d2401790d6005a3aec85f002d1d5e43980168eab1f3c00b474190de005a394c823002d1c9640480168e33216c00b470d90ce005a385c863002d1bf63f680168def214c00b439f873e005a1abc357002d0d661ac8016872b0e5400b435586aa005a1adc35b002d000e37e80028d8b1bf436240678e52019a360c75f0d811aae3af86aa8dbb1db44ed467b8eda19ea04dc70b01351b3e38586ce8d4f1c2c36e45d98ece1762352c7670e19008e3b980228d471dcc37b43ad8eae0eb2042c75701091a7e3ab87548d371d5c3a044498efa1122344c77d0d1117663ae85d888931c9422443ad8e320eb204dc6a701351a26352809a810b1a8c04240678d3e019a342c69b00cd008e344802280071a1400141db8c02076a4e5c2ef1395035601a80d49453002c51449038bfe240a1c8c3bf072127361aa89cc94a711ec52948ed86b623b254cc607081d29961f38a6493ef142c4fb49d5854627524f3c29513cd078e01b81e283bf00dc0ef40df806a037a0f0c03703c1164e1df859289230ef4248405180660142072c03501c9038e01a80e281c300d407049498c1225221b7c35506dd016e01d805a80b300ec02c43d787820f5a07cc03d01f103ee01e80fa81ef00f407b41ed807e07b20f5c03f03d507be01f81ee91ab2a6446a4497878a125a1b8c35506e1165e1e3859689a70d6c2694499878a12621bbc35706ed16661e3859886f30d5c1bc4163878a058a4a2c03d12892b1e2c484c50a011a7634e806694ff11c453f467b8cf6000a562c6f70ee61dfa37dc70b0df51bd63be86f484b3022c12c4ac3899e066a560c5d509b12afe07982e08e8b175415946a18efa1a82388c63906190e461c885930e221db43a24abd929e1d8255dc65f157312142054ab78c1603d41704ab580120342559c6430e3a0ada558c0f1081928ee51d811c955f27cc03d82a3007a00fc16e49f3907e27ca556c52b13f92aae2f485e50aa92aa63e281b30fb52a9e0d988ba954b123c2468972954716244244a7f817629fa550c0ef092a1032209c3c5078212fa206c40d0bbe104a54fc6230c851d2602181148d3b1d2434e4a9d885a10d43ec4a9b851a289254cc42d0836228a54bc8450912210a54ac04302312a4e075840e952303c420749cb85c20b7c07689ca8dc7188c3714a8f81a6044a226c44d0896102a546c1b903561fe2545c52f0a2e1fea544c52f0f192a1e1e383c10b812a162b6856711752a0e1e885ac950314ac3084a7f8dc60ac24f9c79900f51b8e37189f30c8529f60698485081d29ee30585ee94f3072427842b5851e0ad253bc6230cc51a5e3af869694eb104420983eb092d29ce17b82c894e3241c363499b8a6e) (ReplayFast.packedGroup 6 0x194c2f28c0308721f2a541c27d09d621142ab8177069a1c1434f8a8298070fdc064831697e7243440f8bcd10823034535884717e618d423c865694d729ac4244bcd89d610ac422490d8c122f3448687ca97fb05dc4224bcd89d628c621c884494471824486473b8e7613fa3bec83f181a15d42be8be3181e1df230ac6330ca913ae33684eb0c2a2e944218a23108211f430f86171462177c2f886090cae25ac40f884901520af4194880510c60a3406c82b10f961b7c17d88ff144a1fa2511c6151799286e13c8a08940f02d4431465184e22ed230ac651108219b430a8c048ca31854275866d08fa186c2ef83f512d6139c1d98bc88c2b141c275866d0c2a286c2bc8bfd17e6139c29a884b0ca221243f48a23140e2102511c2790cda300c0d58a230dca1a3c0fc8ae703b2306a511c1ab1842248a50dca1b1082211c30a84eb0aae19b451187390dd2300c0dc8c24984328646114c1b98421f2a511c3610a0e137c51181af100a0bdc3f44a1b908e141c275855714360bdc17882fb100a207c3e58849051a131460d835d09ae309e39c86e91241306e23e83f507ca2eba50dc66d08fa13ac518865714361f2c17c831694371fa4336847d09d628c432b88470a0e155c41f8317057a25ac50d81af04e20f9c1ae83b309be1df439c85750d9e2b9c4254a31907e179431a863307ea0ecc3be44eb8cda28c4275884108fa194c2ed82130c360af418b44eb8cda13ac4238bcd183618546138c0398062012613cc27109130a61468ae5055d309e61387e905f63002613c4c50a0e06cc1b084db0e721ba4612c433055e308e3e5828d18430bcc40f4c1f896e30760ae8498983719b46024c1985f60be43f488050366076414682cf10be0aba5e6c66d174a2f3260bc6a10dbd305613e8a08980b25e45e6c419108528c641f86550cb618d4319847f0ef913ae336883f17fa23b42758841179a1fa429a84f1038e0c5a275c66d107e23b423e86530bca176c51883f509d6185a5e6c66d107e23b45e6884b0a6213c4277819d180a30543048616982b201440f828d055e1b7c47f884918270ca45124c05805e0fbc3368c0518252f36336827d08661f2c4248515182a201417c8bff12f217c43048843103e0dd42c48329131a2f3260ac66d1092305430d82f3103e0a34528c27d065229445044c158a2a17c43048607103e210c2c4828d06520dd45e64c138dc20dba608c0d30209303e31a8656981b195432d863317c5302e3368ba4946320fc31a863317e628c43be4abb87ca2aea5f1c83f08f22f8a604c4f10bba18724e6c5790caa27342f184ee980f0ca440f46ef8dde2892602c66d0bb6300e5ff8c0188661f2a5ffc2f90c352ff641f8bfd0c6a18cc5f9877d08fe196a5fec6570caa11dc5f94bfb88fa19b432b4bf98c120a6c17682c30c9e186a5fbc27d15cd2f765ee834c97eb0bdc4cd4bf3907e15dc2bf877c94c723dc0fe4645858a298c150829f0c892fc6069848510a5293e527834c97df211430e8bed8c0e2fae20f884297d317b41fb4be78ed62f964778a0897c712043be49c187f613b432c495f8a662702322c36d06a916a6322895f0b512f86193817182e20d1a5efc3490b5a2f7634f870497b709e42b38349121e19025ecc607125d280e12e8a0297af17fc05d8bd49407065411742838506280a5eac32910c52f4e146832905a12f46242816b09752f3e47f89070ccd27164e282b0979b076451285050d361bc25e5c3f507ee2f260168370978f11ec1ea84c0978b1eec1d88212978717443304bc185360bac1714bbf87c20f8c4754bbd8c1603c44b04bbb845a066a2a8c5510a9616fa5dcc2a5054e0d52535c1af04ea158c5354bb7852e0a6433d4bb5835e29aa5d9c5e907f125a64b48648976327d44af85a6975f109c4214b918eb21e142d5865f07922e425d6cba70ada23cc3bb8640975719044af85a4975315840d986410e3a0aba5d3c56d16352e963038616921718244854ba38ace09d452e4b058c122c125d0c2ed05360b125cfc2a1053e1d021eec12507b92e1e43e8b86973b09c450e4b95970a2e525cdc48514ed051e1908347028e0c1a5ccc24907212e5e0e782de972b2e4c4b9816f065a0d1a5c9c26b06560d125c8c48509712e3e3b8892a971b0a545124b8b8abe19025c4c7b910d225ca5c3c7ad10ba25ca5c2c27b02f20d325b6c46d0aca18fa264c4c916d92e0e3b187710ace190238acb410c6a15fc5a8419f91f20d12023c19f0cfa011c38a419f833e07440fc4b8182f21a125bfc1ff031207f259bcb3703f92df644980150016004c3ab4b7b887a1f521b1c87706c520ee31a86330fa6002c41d4b798af2194a385c70b16ef15e42bf8b75911600540058013002d1c2e45d88830afa0054005870a96e720642bc881496e30a3c56d4b6f90121c4a5b6c1a309b120ee3e986330c6a20ea5b5c19d03f12da60bb834696cf18443b588ef16012d960fc801903f92d8e1dc83bf0b552d861ac835b0bdd2d7e33d86be88b709ec0bc834a87bb0f7422d848708910cd63178155066905360a5814d0cc52d761df83bd0cbd2d6e1a883530d412d66317848b06690cce31783330b1a19825a8c7f116a12d5e05a8b3496ab19ac30d4b538476136a5a8c00b002a004c37e4b4f86462c224aac955163d2a0e2968a82969b12145a5c5890bf6))) (q (q (ReplayFast.packedGroup 6 0x296c52e875908ba119c31288ef175d1e6617c8805109206ac17c88050136207c146890d055d0df630181d9139e0df428146b196fe211435888430c0e026c40f80ef109e1e64235884906f2180c0ec8623065210ac32188410ede258447f80d305a92ebe1a2834d17c20c940be897296ff026c40f8b7f0ce230dc4254b7f8d6225e442146b18d62212239dc27b0e752c9633885310c3d2b1e2c48ac68d6303bc427851b0136207c31186b11316212c338861f0a62211c528c4c51759262e1948a510b1209f44c646b1883e211204dc09b164a1ac43f482f113151ac604d8c011082288c3e586090f2e20e441e86b1109609f4296804f084e210c1f28ab90d8e1b7c37f81ff16fe2e4c1a28b8503620cb462d46b18c12026c60088410f320de451187cb009e185c298884703662ebc4b080d302e602c435882b698bf182417888fc98bb02a422c83f681670adc15780b31011316e34c86850cf6202405582b098b3182417885350c31296e52d864898af14c430c4c558aba1c4a629c459153d30064c582f31801262e04d898a97df1cd46294ab9929e21242fd80ef109e188c2c4865f17de2ae2629c77513e91106290844098a309e45d84c4f81520ada626c32b065a25ca625c5150b1616aa624c55918912616137898512e631263128640988f16342c38972988b253c53b4c438dd20aba620c0250056085261fc671109530e62ae89f497e7158428f8a5c972b159c3244b9193ea1cdc3664ac795de295e4a5850481371e6404d884b0ce221141bc841f17e6210a220c1b303f103fe2848ac68137110442280ff0f96026c3048a571082106442180f117de104420685ed092a0b841718abb84c20cf252bc0ff0f961e6452b884306f22ef252bc09b0c121874077884f0ace141c077884f14ae211c29a87e9109209f46174a5781de213c4fa876f120e141c4248a318bfa162452b44418b3603bc24d86768207158442340ff8202212c077884f0ace182408080ff109504063388a3081ff03bc42789f50ede253c077884f0c461e641bc88490866109c2fd858910822aec421409b81de213c17987cb05da201417887e90f2e20e441e8623187a190c04d846b108a19c4425827d01fe040c080852d149d03fe077884f0c4620f441c8797187a190c15b868b0dca1a3c25288450ce22fdc425409b81de213c311883d10721e5c17887e905da201417987cb187a190432183ab08b206c40d0846b109221142fd86711096162413e8c390ab214541a2834d170a2e54596816b01fe04042208443101219f404d8b90987b1dbc3bc894f11de1ba45c28b93187e06c40d08c3d0562172c4048685165a05341a34c3d8156040433e8c3c987f0adc15780b30202202461ecb2d068d30ee39b864898731c1434f87010ee21bfc4a7827d01de213c3cb8839107a188c4fa86430756156442485150bf6162457785ab0cbe0cac196843f07a625ca61bc27d14121bfc47f89070cce212261ac46b153d26062988980986727d4194891498630d7426b4c2f8b122ec2616c6570b5e1962615c4cf09e613c42bf836e984b10442058167013a03da541ca831231308e57785cd09fd30660d581fe94eb10342088a750bda05a455b495992b213ba606c0c907ed2fb613f834c89d718ac2754beb84f216aa39dc17d069918061f283f489d718b44b940ef89d618043358bed109621145f58c19181a207c424858917de10e421587cb108217fc27583e512c22f6406980ef090a125c33284790f0a0fdc37980c90e75308606383f900520462606c4eb17d630344224c1b88f20fda60cc8450652207c606c79906f22fce21c842b0f962ef44204bef8f320de25f5cbeb10891df6303877c8c0318044bc8c0c8efb210c21188448c032fcc17b8601109613ac4228bef0f9610bc42083170ef9304e29884ef075e096e2e185b904b616625f9c4eb108a1fa45f787cb02f62fcc607c27106992fce5f982ed100a1fa45f787cb0e02237c0d580b1056d3036275884517de1f2c601c42310852c9e0d98b2697e71fa4275884517de1f2c0bd881f05fa2fcc2f886071092210c19481d901b20d1c48082d497e72fcc423881f0c2e21240ec850717de1f2c1948c02980b155c3284c0389d6211448c870304e206bc36581f897e71804425883f0a6215e44e682bb857613c42ee861697df21242758bef17da186a5f7c601109613ac179881f0c062fb430b8531108e0ca460c4bed97da2112551c5db09de13c43708959805e0dba486c6df11fe304a39dc7a71009180613c84eb108a0f4442485130c021824303881f1086162419485ab12b227ea300c90d0fd2180440282f70c351806275884507a224343f486010f9621242898aa30b561d644778a550c12282440f460189d621141e8817b17ba18042838aa30b5518063008ba510851806275884502f60f4448687e917de2fcc40f82f10c32141c29a88471092131430083750b121cec2d54bf389d621140bd860501b20ca41a589010f4d2fbe304881f10920ca41a5893313f52f361e8852d0b552a0e4d082b0921b24345e6884094d7158c2d3490d921a207c5418a6b108d2f8e146891a95072fcc486881f04fa13ac42287991506300c5f18317099a05dc1a687030d962fbc283843910921f2c0ec80c905f207e40ce864497df13c415d8bee98072fcc54184eb108a) (ReplayFast.packedGroup 6 0x2e22588c60b1621276e3c589da91c7321c47149c985e227224b8c00f12e109b61368c4a9463142451846318bf218421eec63107b904b631d812c8d9b14343664a3f8c1628fa5ddc2a9177529163058a44992f182c64b4b778aee2dda569c88f15a5300e31c8c0286f301041bc484d813621320cac19503d5330628a827d03f132fe06980430152046265ec5dd1599284e3a186cf03f1128e0e584a309dd086602a8219142532ee06281c505893086610815982b203ea65cc117196f021c02d4cb58bc20bdc162494d929a1e72659c1cd058d32c629b86710c3d32be38e8648995b0d940de84da9957107c4084ca9883e229263ac89f07ca22aa3c4c4c50a1a13621d1c439083e10ac3f088ab177a227a096c12d0556004400383a30f1231d41884ca7854e1d02652c60b01f11c5632d87150cad022604480590429328e15181e906720b7a650c5ed081531be0dc856318dd327e304862507ca14d41bc8bd9162232761cb844b04af040c5e483f4804b00240128c410433086412b81ee95d714345754971802225c264dc37107f53266191809a992f0fb407984149367143426289b2992b086410a82810b6627740f74c9385c6059416f4bdf82f60f445ef4c9187d2323c2f682c4991f06fc0e28358991b1dc4645c4590c9130ee1fc83f706ba116461d84d699130fe41fb83b106e1321e01e803f05c525c6152897094670a945194c85834a19f2641c56713e903e605180f8990317ec19585910cc131fe0e48218965705dc59549a5853e269263ec56117612cae18a8b2b013531ee31b829d062a0c3a539c1c514e531e645b866b116531c6450866b113931ae53b8c6b0efd2fbe2b08bef18e131de1fb83f501860d5263ac25f045d31ce3ba8a9e98e31584637c4c50a121362636c76f0c8531a62b086230c7e17ec6344c6b8ee226ba634c5890e431dbc4838449898a1424280442388921c8444b842311291c86217841d114511263ea87d9082e1f5a0afc3150646213207cc15f01f1088e38982230d09054608b80250235037e4a787210c4617f42468449081229dc0a880de922311ac311817712212cc659882b698cb0a941ab40898422022410a4c63817602c43ea437780820dda522c2a714892fce31185fd0ac2147c5a285870b1a19045f9876f07960f4c4a78aa50cc50b9613e834485bb0b9416e4bcb87ca11f45e54c61911e15dc2bf8ad298ab223c2be857515a5300e31b863b16f91abe0e186ae97c3004c00580cc973706ac3f34a6194c226ba5c8c7130c4f118c3134b8b856e0abc05680b70ba20a444f2867d0c82118c2398c548e8b0fd41fb835d01521d1426d4ae591ca27d255cc9e5055d056608e815902312a661fb83f501520d744d682b6921b1b04342483d862e195a0d4c1a9037a202433d8797815a0ac23bec1b309bd1ac62fa85190c211896303861c89470dbc1cc8c1282070f941fb40ef8c4a2e2a06bc57112e5026e358809b103e2e6c630884301ae21045c88805051a2b9456d40d798c2210c06b83ef15322ae206bc6b1108a300c077884f108a1ac40bd80d70fd22e6c04d881f0f2e20e441e877d0a0e14dc081884b12d2128c486477d81de213c04d881f0d622e6c06b87e9108a2f8442083e502f60d34380877111be1df430e82f7100a0a346314be182f60d34380877108ca2a7a5c8c60701ae1fa417b80ef109e187460085070206211c5c8884897371ac42198c650136207c4228a990bfe03bc427862301ae1fa41948b9b129e19845f0861f0ce209e44254b9b92fa1ac255cc0d70fd203bc427860707ca25e430e86710206212c55c876f13e92a6604d881f0bfe210406b87e90d6203bc42782f7100a0ca41468c6710860f9405888630562034c36f8a99129e2e6a633c5ff01b202c44314c6588721ac2631c623186d318621386b098bb07540e8867e987f059c07b4c37856231743214c1586ba0fd25e7c8ef18292e9e61284ab07ed035e13880d696ff0f943038bd912c230940b383f70f33112c24b40d781ae146c42440d78136207c19486b1009e026c40f80d71086181406c879916fd035e5d380d7109504063388ba481af181c35880d70202185a5d3c09b186e207a5a2cb450cc12dfe0fe898305a9116e22f897281af212428386b10136207c3cb8839107a180c0ec8bcf109614c4423804f16fe2e9c47786f30d9e116c16782d503f607f414b829901ae06d4135867e974f141c5e7884b0a62211c26280ef109e1ce45d341a3864e0c9437986cf03f607f40da81a304f6035434c8bb705a52f3e04d881f03b2141c358827d009e07f45e786c6980f02a40824bfd95de16245a24add83b20ca42ff828d0f3a2b7437641f3851a23bc37486f303e60d125d7c7710d912a5e4a78aee930f25dc57746b18f961ac43f48baf05f6026c40f80ef109e188c2ff898713ea1dbc4a78a96930f03bc427809b103e0ca41a389870ace212c3388bfc820703bc081884e930f0bec077884f130e187c42385370ac2212a081c5370a6a040c4254c018a6a18725d7c7cb0d621fa437f894f175e0bec04d881f01de213c3118a97865229dc3308be10c3e18743038849152e162461f4be18a6e21242c4884a975f026c2ff881e96ff026c603498785f6261a52dc5df07f1189e313864283e70b3c0f982ae8f33076442446b18d621e643e5490d8b5a)) (q (ReplayFast.packedGroup 6 0x2a1c133855718b2345a11cc88b110e06642ab839b073a1c2c117883f0472209c47a888f17ea297a326c873111d08e6326883f110e155c4c8823914bf1944406423985d20a6c16189a505820b8c0158238932317842f88609111e0cfc0ce81b9101a0ba4160464d907e221c2ab864d0ca2203436c888f11ea209c174829b00f201dc19e82df0c162426212887a91eb142c41f8295063e18bc31887610ed61d8c37a88ef134e0c141a2823313ed1b6629b8c5f12122a1c413860704ce21ec36c87d318ba2cac43f46d982e6297a328c4c50372143447a84d8893b0b8c11cc09d0ded08be2ab86d90c6e1274406829d061a08e4447866b045d127626286510cd6223c2fd850b09391b662ab864d062a2034328c1b90ca2209c52086e511e61e22328cc5f111e16be2fd833f8a16346211cc637098a17d4285849d101a0a74186833f033a08e219fc07900ee0b04174833e893b06e411cc9bd09b108be03c807718be0cfa0ccc88b073601e41ce821b04721c2c118822f0332063c2ab86d90fe206bc24e88870b5e269c3b187f100f201bc1e083c7050a170433586b1111d16be03c806f13ee223c3358285150d12763f881af0c6e155c1ce85af110e30b4447849d0cae264459386cd101a21dc58186511985264639c86a7035e09c4120449d862a20345938991093930b63f889f7134e1d8c35846d9910e18dc2ab807900ee1b642838537111e34744068315185a0b041638a1705d2346a68ec5f5037234664de89f68db3155c68c888f0cd62a1c62f8267104e340440681b914821b641204d01862a340268cc0110c6e155c03c80770bea142c3088763134e27dc0dc880d062a0b041748d191a370cfc1874d19873601dc09842398aae222c1ce83931126221c2c18239111e26064fa87750eca17d4250c5170c2108e61ce8079045e280c0c7821b0aae01bc1e083c7130214c41ae8239101a12843f8828504e217044b4c67110fe05dc2358968894314c417b82110b66262211cc5310aae34642d9867110fe27d43b787790eee253c37486a7093a1fc41d68239104d127613881ab04810eb617882108473188c64085fb10a21e7c1948d15148230cc3308a7704ee08e42c7849d09420eb45744d1980f201bc5438267050a317c68bc8271a2b282448789f49a2702fc06286f69a2310c443b4d0f90fe34360bd8c3291eb23d44fc49eb836627ac5934a15942a1ac2685c1cf19dd34262c48d091626204a684c58919562c4e13c8b12995332a44574c27851a309c6374b138ac631bc2848b129a0f324c651807a9a0b0d14681c90f135d340617b89a499ff162467ec9fd118533ee4d088f0945b28b408249839306287a16ac8b90366205a166c2d50b960b3267cc6e50d1a23cc3ba8a2096672ccc15b49538c46254c1724cf78bfa204267ac7750baa1cd426c4cf38baa171c1674cf191fe253c4e78a7d0cc533be30482f3144d2386318828d11c133b657289fc99d7162463e4aa78ffa2a9c40c4ce99182339e56e883299cb206413e87e499c71fdc13e88b299c3188c4eb4cdf8fee337620f87f499b72064577881699b320544178add1171335e66a87f90ffa14243fd4cd58a5a149c45d4cd38ac2137a668c0b102e61a2a667c34513422f8a666c655076a195a4cfc99f058d332e2e2864099930cc45644cc791be1dc44f282b0998b0a741614cc388f2120458b4c45816e2022565c8e5135d2a4e0e182c693db1b3c0ff47118ae613c2301c2ab0e5115462a687108a9f0fb454940e58d5a0392269c329105d12a648c8c450dfd097e64982df0336097c19e437d8362068433e42d38af615cc5be41b5898a17fc0ec850f0a061d0c39f86f30f02068e4f78a2481eb149c56540d58c0e22443e08871036a2e9428385310a6e0de445f88c51002131407a881d0c360be417687e3106e03dc450836101aa1ce40d784da81ab0764301804f0346035207bc3e5125e30940b38c89000e03da07acba50a6222fc46284c50a6e20041bc8507036a034c30381b305a620dc07887e3086622844bc83e5125e03d41be88f309b60d741fa84a908962c421bec3e513da02a41fb84a905af10e445b40f5974a14dc40088c50a6222fc28381b501a60b4c41b82f301e90b4e0d984c5051a180c0ec82d30dda1bc44d3868f0d360df426d40f5974a14dc4008531117e06cc15688c506f2141c0da86070c1a1f8c17e8433009e03d407982d711420f9449784d30a9e1b944f689f9015221345e28c028a9f114c0d984c50d1e23cc0ff84db04ce0d742a883f516fa11ec24b44d3917e1f8c21988a107ca013c0d982ad118a13142f780b113da1a3c47981ff164e136c133855706ba16fc1fc854f09a62f4e00480cc93db1b9415b49cf8bfe2f4a0dac60706f2258420888a107b2185c30d85070a6214dc45f88c5100213141b084330fc60bcc17c8837103a180c1468be303661b7c4f686a081ab0764301804f0de61b3c51282d5139e07f414b81b504f609ac06a4c95851a0ca45414c5d85f632c2609c5e909dd2eee2bd8c1281cf0034073412d801a04b24c2c3e512d50a262688bba850f0a1c036828887c309fc4c240df87c2037a625c53319290df628d837c988f0efc6234c2b806e317246dc60311b52a961de8aa497ab17fc5ea40e785de039a574c3bd15d12efe0048c2a86a30d445df4b899112) (ReplayFast.packedGroup 6 0x209c4a98bb1109a0a8c18e85590aca085c3e98b2301621c04158877110122e4210bc609110e0bcc16f82e1039e03c410b85048f47016413e831311260f041e287a28eef016413e831311260f041e287770f471c0c3ba834d02d605dc43f8c5309711dde03b880d0626224c02c827d19a21f4c44386cb0d1a330452082af039e209c14585cb0c120bcc16f8589063a254a189c88700b20c4c336887f093b05dc13e834d0e0a1a7c2c48bcc80ef0c4c02c827d00ee221c24e88930cda0c5443f883f02ee254224ec059110e145413e8a870f4628ac4418567093a2c8c3e9839d10ee11c4324895b0eed0e76064839c893b257402c439d85f2259432289670386072c1c9c3e906b101e613e888a80ef221c03b88931592016203bca8703e201e403b8a3705da0a6c58186af0586072c24e4077862619b443f805904fa2a1c0f888830a42158c03b882707a216b45f2875880ef0e741c980590b36160403c807705da0a6c58182c3005607340c7818d05be0cf431b8311142e1962572c5611a2912760f5849c959703141644ac98b12145413a83c6950f182451bc39b104d0c4e02c8313104e262c443431386262bd4406431380b209f44438589062623f64c68adf06890c4e1cd88270c120c743068323109a0a8c03c81f111fa224c189819505be0bcc3e98059143b09f40d58cd091fb016413e88870a2a222e2c483c78ace2ec21cdc887131601661cd8059078e1f4c17d82f3110e209c17c880d15ba1fc21e3c3c7084e21ea1e3c39b00df0f0c1e28bd9086621da02cc8fd11060e6c306805911160f041e3806f0a6e16f42dc82670cd619c4449887f0ada34144d786231a2a0c74191876f143a209c42689070fa61824151888705be0b840e780f1041621ea037ca3700de224a522c4c50a1e2eb251bc8fd11061fc4515c887142b143c4c0c4c5130101be1cd8059111601e403783c1078e19ac14285be9303188c5d648fd80de016444583c1078e0e6c29885bd00f20a14445839b00b214c447e880d05ee071c60448fd91160e6c1e383c100b214c42dc866b1126221c2fd867110fe0f0c1e288fd10ee2f6443d84891302187417882fb104e1f4c4c8c32909512606445839b078e0f0402c85310b7a099c30489b7104e067461449699342290247ec42f082e1f4c43d82fb0c4919d60e3895e87370e6c4478d11078e0f0402c888b0be616f4133842510f619d4413888714121c2628b870891eb0a6c17582c490e706ac15b472f85360bac16146f783ae07f2209c60b146d0e6e447839b112619341e08059078e222c33785bf04ce17cc28386110ed623bc1a6816b0825067e0cf86108db30c54161467587860f14100439b911e0e6c311888b0be6141c33a87f10a66220c2b688e68ceb141c30886230ec61dc4321845910fe09c4308876b11de0f041e2834d02d612e2328c02f06e10e6e24d863d00b2222c1e083c70cea0e6c2df458383b20b321cdc88f0a0e01e4037822f110614cc142422f8be60816565861084070a54664419987860f142148435040901660cc888f00b208bc4418557035e080a117c199111e01642ab839b16ee224c3118a15110d066602c855711160e6c1ce819911061c2c11782d2867f09c468a422f8a6207c403c806f050a09c44b48a86833301640cc855711160e741c984d50b0619ac117860915e20cfa1d6c9a70d990cfe30488870c1a07c44068b270e7223bc3748a2b109a0c4c18e8ad486270a8c31b839b00f201dc1898131014600440f582e6845f221c1388bb5104d085e1ba887a841717ec4d9420590f621dc100c60b125d01663f8855700b2223c1008205112508064458059111e08043378872840f09dc4b942019116085c02c888f0332155c1cd839d0402220c38582d3040b2b942f986110a2e221a100c2050aae0e741c984d50b060804103880c840b082c1028a86840f06e4101c5f3067e221a100c2010aae0f0c1e28203110e08bc47a88270536079c16282070dee030c64b8877083221ea103c0cb018a21dc21987d284032a1c1338201040e0eb403c829b053e07ba1d6c5f3039e01e403b82c1058a0c5441f833d06460eb441381e705c2027437b80cb1a21081e1008267039e17842f882c1058a0c5441f8207104e0c7c1d6c2950e5d081e30581e710f610a468987d280b3085c0cc855711160e6c1ce853700b2224c385866b150e080410288fd0bc2221c117883f0ca2203436c82c080b314dc2ab83c1078e016417882fb040a209c3e985c10ce2343a02cc39d072618f42c18079075a20340e3823903de002414f82c518020164625898880b3181c43d853700de0f041e382070b8219c443f841710ee032402c43ad873a0e4c31e8583039e155c4fa876f11fe0eb4309c28d06522b221d6c8270473182460042178aae222c1ce83930472224c2c18217075a06740e081c703921bdc4068981111e184c338887f13ea1dbc3bc894f0dd2290441382f1148a0a9c43d82df063a3382276c55713e90eb6449839d0726160c299855709da223c30985b30ce208441d6887f05f6209c68687d28c2714cc5438c5904ce345a276c9811125085e4c885b30bbe1774299806f1302223c30386710c2621ec43f8a29042e084420b81c109da21dc37b83f9018201624c0c8870aae26024c8c5f1110e155c4c8888f14bf2b9425049918a66)))) (q (q (q (ReplayFast.packedGroup 6 0x2eb64d089f88c3319ac30c4b2996522da2597c1ab0a4e122e5d6856d0baa30a205ec271165d025e31184650c861de4374876f129e0abc15b8097052202f433d867d0d322cb42458a769a671bfc5b44d3184e206ac0bb80bb0d1534be0df81c50e8134b616281c5191128de15383ed01e628dc0534d27934a0b0c69382c09a5717f444a4d298186032c5b04cf7856633da2e5c00b002a172a159c5f3056527fe1b689fe9a4f00ac3a04d258bfe20da691c5fd115134862fd88c49a3f0fe40148c889a3b17f445645cb80261d52111c32504de0d12090c5c50b960c1c1828123024a048433e8222895f0bbc3df84ae9a3711ec56949c783ce271a0c2c06d030934664118c3e9a2f10ac20f889485670acc689c5fb0bfe20c2688c5ff0bfa20aa687c5ff0f9112be17182dd1812096602a815102320964015820e841b03c417889c90c360de451f840d0bda12bc677820d0235341e2a08b98826b0f0409a830690ff1dc454f42b3856621fa664c42b113d0ace66482b30b8a172c2fd8ceb118a0de45de8a7f11350ace1598ca69993341c2f88cc9172134362f8861a9a0f0acc2f88cc9194e33ac67cc0f106f229d2675c5fb0bfa229a664c2b305e6329e2fd87dc994b02bc1be4abf98122afc3a04c458902311264fc1e900f5325e61f84f298cb0a9c6324c4b987e1802220c47d07ca17bc2208600988b004c00580150eb9278e3b187710ed61ba42f28917137202a44f14c3f86da0dac1d28013002a0d5261ec013002a002c3864c2d899e17ba614ccf9055d30261528ca697db051424b4beb807a01042084be5807a00fc16e4be1915e1b344584bcf88fa0f425e6c427114d2f26293850d0ff52e5e1f38b5081ef0f9407b841096370ff4273c4e70ca5102e61f840a8bd317a42ab84f080b301646834aaf80b22f8253ac05914e9273602c89cc85070164141400b80b2002a009c0590025039e02c80e6802b016400a425980b209624e5c0591395290e02c8aae91c7016447148ed80b223b2493c059124d01ee02c807a946f058c207493f89ba0d741fe48838d1a1dd44d742b38be60acc43fc5fb11851c7621c88b48dc30fd401683f687a30fd41fb86e117910ace2ff85fb10620f4415985fb0be21fec44d887f05e2220c65888c1172223142b085cb13ea1c7456d48838bf622c41e8842f11350f462ff85fb10620f4415985fb0be61fec03789c887a317fc2e285cb1106116449f8a3708fa0f4441b4a37927e17fc4d4c439105924fe44185fb0bfa0acc45383e50ff60de41788bd912f2112c2558b10926310e43fb48838bf617fc4418830912702841548728910717ec2fe82b3114e040c05485cb0be2220c3fd887f05e225e433688c50ac20ac438e89f4910717c42fd82b30bfa229c3fd837905e2258401e8c9e90ff1fec48488b88dc71b8c157487b8b8e21ea26cc52109b121ee2b1852116350f463218779016224c21e2c0a907ed0ace02c82b3078a17f42ff85fb0be6172c2f8887b07de229c41888b106f20f945068961007a03cc43f888311260f4430082b1005a0dac1aa868d1772133c00a87030bde18e4580884c910717ec3da8865110a0acc2e28459187a190a43fc5fd0bf6229c1f282ad0b8e172c16a88b9055e149c3468a990eea314a3e9c6e91245193621988948b4b14c408042b3878a17f42f982b31196220c45b42b38c9a0f142fe85fb10fe229c458866d174a0acc45c85310b4a2302159c5fb0bfa224c1e288b1114e19b45d285070b8e172c0d982b30dca23cc26d835d0c021f4a449c0a9016a0f42447ca4317ed221e52184da90ff17ec2f988c28c9b17f42f9864d10fe232c441c8ad01aa169446440d58ce2035243fc47d10f717ec3e94877886622723e9c433113519361e285fb116116962e5893e88830fdc0168bb887a3229c081889a878b06ac058817b04e21a2a1e0c323068d01de15182e280df230c29b88c080b301644478d110882224c037847d00b2223c1e083c5087a109425c87d310f628dc083898480df193402cc05900de01dc43f43c38652259203bc441112619b41e083c5096e11f420c887680df107c02cc0590882224c03b83c3078a21ec5ec860710ee01bc17d861b1802187433688830a0e21fc44383d10b12158c36689a90b4901be43d806f0fa52e46336861a9657144c1e88bea95e30c7c1a24a878d822cb251bc3c3078a103251ac60b054628d2515c76b143723bc4664a1782fa2fb2503c0bb122d259e0e28aca92cb0364503495d8a1233aa3f8c8ef143501de03b87f090a31474318483f8b120f1e13c83c6904f042410744498bea239a220c441107e0c8c428444190a20c7419488270546221c2fd80590b1201dc3f884411106158428489f519da1dbc44789070c120bc45cb84488883221c02c80770fe211044fa87750eca222c447895b8c1224261788c00911714444fe48518882188c02c89f50ede253c5778886901b14a430847a3831219fa3cfc5650eef11cc32444c98c7a0c62220c56700b10e6e16f8ca505b9085e064872e8333311415b40778736209c03b888f042e06643e9421780ee223c10b8908876f0df440480af05610c4e29585f90c222f3c3b541e3888213240f1421787860f1455840778f461cfc3468077101a1ddc0d88059110e145413e831311261834428879f076e2b742c485fb15f6) (ReplayFast.packedGroup 6 0x30aa0d1c8ff129e068a37ec1cb03861bf2377c1cb0e51122e1948323103d0dde34e827b16c90a2e0ec834b0dde1c0c14586cb16d60b1a0c2cc89005e0fe20b8c17105de122c5fc83770c12300458283790c3614dc6a38677195218f468b88b1112e228c63c81850ac61cf44d38be097f30a6c177839315d22c6a1c9c0550076032416281bf038e0e4c6444b1b819204641628cbb007a06fc647835507f110862108d789627241c4a785010b9a2d2a566c1c70a660b140628acc961b079c51984cf04be0c240cd4ae9817e03a408c448b82e20ddc2458ae905de182460088af1162187429b8d091165122e0b883770916107c17786091802187429b8d59114d2ba6177860919f10dde1bb88b511b205c4245c2ef1aed0e8e2c48b1286ef122c30583770746122c30588d894eb07041074a7180760462245c17105de0de453a837911b20e8a0cbc03d007e01c40398be500ee0cf20bec213163505c60cb82f30c1205c43fb817d116e188c2458b050a0e35ec458853114a222ba4f5c471130323543bc8a9e92370a3c60b448b82e222c40b887f70a3605f445b88130c46065c30482f30c36187433b8531115e06cc245417d82e2065c0be815b112e0de46a3830b8832228a0bec1711026065c0be88a30fee18f430482f30c3631e413e861d0a0e22c42c48375160e211415181ab11fa0c7416f81cf198229c4282417d9ace065a0b8c1970c120bcc0b88b050c36337c33b853106f2351c5828507083e22b431188ad0fea229c52888a482b71824179829b190e03245fc86d9058a0ff41fb802f07d20d640c68c9305be0cf40ad806d00b604720b8c1970c120bcc6bf8a230c3a337c33b853106f22ef466e860905e618742838171102e20744c0881482e30de45de830b013618bc191828f02fa2c343c2877f11de1ba437d8771060a246c45f88810f6221844fa854302e105f614783230c5e22b445387a910b222944f581b30ad627e45d686df02fa253c5748a76861718241798d83091236140d982a3063605dc6c3831d05be0b8412e80e90c72280c1854d85917e22043d888611245360e1bc8bbd1b05337e6bf8d851ac6337a6c5c8a903662c726c2c1971afe358c6c24d89914e2c1c4544d87868e1bfc380894f11be27bc1574d85883e288c33588a7093a22a26c1c8ad10f21ea442c89229b031e9442a8875124622826bfc1971ace345a6bec623165d35ee33b861a956b004455a4d6d88561fca6b4c6cb03fd359e1bc8d478c120bcc53ac0f114e9065e0cb8d47116135863748c4f07f10d5e05f80c506ad351e0cb89d3886e230a491cd4118691b4e37c86d311be1b5c13881ab1a92248c1958b2d052201744e94d4191aa1de269fc1ab13862b5269dc5850cc934c63b58610970f24cc5b447498a5e184222ec45d0ed5106e62983f6832f065c45a87490fee34ec40982eb0192225c20d8d7711451d263fb87ad10ba21f43a488a31a7e211431783231a62204c35887610ed61d8c4a788ef0ee2320433186611a820d14246848f0b1e22dc13d8a9f08e62e1a69fc7f70a321eb442e887d054634ec40982eb0db222dc31186110ec21dac3b1894f11de1dc464088e71a8e2a7a69dc7ad10ba21f4698c6b115ff1dac46ac8ef0dd21e5a3a4c7f70a3203c46bb82eb0e92204a3cbc4670df334ec149879688cf2e4c69e83471a7e0d320cbc8d5032e119c1f78d6088cf065c46a8d631acd065e46a8aff0192065c37c87fe832f23542338d31032e10843fa8d6911ca1ac20cbc2a30c1603c41f2807705c22c3c20781970676125c31d85ee9a632bfc05488d50192031c06084671ada10843fa8d31102135b631b82a30c1603c41f28077190e2d840cb894695ff119c1518d7115fe35b26b4cc3511592bfe23382a31ae22bfc6b44d73922a30d246ac4671aee23546b94d79882e227a46ac46711aa35de3058cf89aeb0c541604d73913e105c4554d718c1603c46b7c1191acb045c04388e29ac32134191889f16d21bfc4a78b1f1ac622aa37cc177103602a405e446788ce03c46b744678df2359444f8d611add11764778c0e82e305c45c98a9f08ce117439d89729adf35946b6c377074535ae0d989f89acf35a4358876b11de359a6b4c4210fe91d26358876b11de1b3c3a44d6782ee0f0421088429acb1be457f87f308421fd46b1c0f11ac3182c6afc37912c12bfe57f86b08e9309c40d58c0f03fe05ac3a44d3182ee02f237cc2eb085a1ffc698881a893f127c1a345d98bb21be26aec5ed18ca28fa5d6cbad0781186629b86189ab72a945a541858a6a14dc4578a311165056e0ad8185067935664528d091151355e33d86bf03bd35560df81c50ecd354e28b8d518a4622e26a7c0c505891dce1ac8772993f2f9464f82dc95d31984640858f15d119762e6865d0a01353618c80e9161d352e2388a9e982f305c4fc4b0f854601dc58782e09a9309c41a286ff0e02253c46f89ef12450976151830d05be065612e819495ff1dac4778afe9a8f0eac6a2c62701de303c38b816d02ea1a1a6a0c72f062a350243fc47110fd009e01382c49a8702fc0628b609a832c044224d3f84f62cb269ec16d02ea1a1269dc37d033134e605d887282e30cb40b8419983320aba57fc27115fd044e4fc830504660d12013c06b02b6044c013805a9a6f02fc06287409a6b1cdc26f4b1d963a)) (q (ReplayFast.packedGroup 6 0xa3453f40458516368c02282fb08560ca44cd889d11360f341ee8aca879b10ac145804505f6266c44e889b0b120de46d18329079a203a1eec3151266026a1e6cb690dfe23fc4a789cf0cca27ec0698485081a2252110c279043f158c5fe421d818a29ca042c055023101160228437113d01166d18b1506520a2c07e8ce1062a10b4446886d0f7a21340bb862f052a2ca45b486ff0e0a23fc37a894f07ba279c18389f116b2048c10e821f0442038435486ad0dba19ec34e8063079a011413b808499c30bd42168bf0962b368c194842d162933762c48664924b0a34492897e95970bd44d289a30ece35545654bf1934a34dc16482c3054234ba58ac1771b292b7e1df83bd0cc9224e30383ed01d60de4208472981d6214a36cc2f5062a0a744d286d9197602fc394479990120694157428b82e20a2c41687f711261e644098adf116e2c5445a82f91162076406483290f5e09c456a8d050e0622bc3658645033a146c0fc4ae584fa2b9258acb150fed2b7e449828b0f32204c3fb8171105a2b7c66e8845052a0ca458086ff11fe28944584adf851622d43fb8171105a0ca456a87030eca14bc318489385161fdc0b8882d112e224c45b89db865221fe56a887f0e01224e145889711260c2a333c3290ccd1e6614587f702e21e62449c8930c0e18f414588970fee05c4416832913b622bc56f881317fe244c63c49db9126181c14587f702e220b419489db1162199e6b3866695bf1e643fb49db8c7a22cc63c896c91270a2c44b843111691e66637882c8e5b122467081a30f0a1dbc37989e514491c1e303810306f22f6420881670f31180e0c282c48a9f2fc433144a78bda0fa437e82c4851705c414587e70652129c48888008517129c145854f02e2180c38383290e5a351c37f8911115a231424481a28e5b05c4383832907ca181c56a86ff13fe24444624707906e200c17c817708d609c41a687010ee219244d78567105e20cc29886250da7107c4154603894e05c46b9832902e2129c6b9828d15be2da2253c1710c061f9c194854f05161b4c3fa84a70fca3374594809a894f12243f383290f161fac3f7817716d2253437f87010e0e23fc4a788df0e5a273c4eb866501b60374315862d04a229044788189003e19f44ed871308d20f3425346d39986224c3f246038c060a2c2a781710da636a404d848b1b5636b459488a69b5b0a5451288ff0dfe2c026d5cb29105536a666e8811100612241948b690dfe068c40b4cdd81923372369cc6f0da50586186816106211b4e3018171105612246d48177181e1c0446f8323104a20843c986d29b5320ac2448d488c070a2c2a786031987181c1f28beb01920be45ff810307f2193c1648957058600bc53ec29f06a9180e2a7828b0c0e0f940b8860310060ca45b486ff102e27fe47f81a314fa160a4bfc32919e1180e0b8854f051631bc30148938652181c1f28177068e1bfc38088ff11be273c47880d30152103c08183f90896125c035815d022a00a402d4603904a20843c9860707ca235439c8dab0916180c4178831036618dc262850f09b62a641ae8cc307f20304063889312fe1ca2301c6370c0e0f944ff86031986040c0608893185a1ca2301c637099a208c6d486029b573524242837917b136a61548946970f2e1c670428b851605c46a14d6d91fe253c1688bf114ed350e21b8835119623ee194891085170a2c6b6476d91f61842145c54f1a8605c421b883510360ca40bb80c91186305c138876d05160c544264b1586521d2658a8748986b1a343ba8c349b4f14943084d738f2620844128923106d350e6a18d6d886e1ffa6a1c17118de34ce21b883496271624589454f8a9e35b2499cb6912662c2268bcc4709d61982664c3db07be03820eec28d11fe1a8430981dd09d5153e66481771b460ca42a7842b1ae622822a7cda7085634cc4078d170a9e226a699c32916d21bfc480c8ff1536226a2a7c489090a0ca40ec8d67103222a417c86070a9e34cc20680411a86026c4808b689a67034c2c188ff1a65345e3358bff0c0e345a6d3c32908562da437f81a3113536961c381fe9b4705c421588289a8718dc14e83151a860b040c9818f0bde0c3418883eb02c305840984d9d831e1ca26b3cd671b3a17445124da18cd625b26cfc29901c136762c4851515de359c4a588da927318bc10189390cc5366e19481f30f0a29da6ccc61b05f2205a6b3c9370f021bc434d81d90a2a19745774c6f8652359a333c3290b1219943c287830de61a6c33347238e4619921dbc62308ca190c3bc88ef17261ba434283b7012d078e290856318de078a684c66b1a11365e0ec82029787091c1248bc3059d332621b8cc89b2b227c40d8d938176364667d83469b1f24444504d8d88ba18426c2c2770695360e317884c9aff070c0e587409af7070c0e5870c9af309441674d67851a2b82650c5e1194135664778d4786522b52622c479188926ce0ec89b29a870a7431b8d430db1244e0d78a3d12262b52480c9010405342629889cc99bf09ec0ba834a99bb0be46474cc1817623c248ac915153d32a601a803705992c5658a876a8ddf070c3774c93987e0fea647c29d0db1305e545851b118513a6274865497c30a744a34377920e23fc19481d9144a068c2c188db052e0a640aa859101c21aa435683770cf52dae16782d101b6) (ReplayFast.packedGroup 6 0x11940d587f705e206e460088ae88cb286434687751a9510be0b9841788e224521dbc6230dbe1a344a787030eea19841a38b93170a27d454f816f0d320eac2a0845f0db9025e4d680bd0e4210bc029c0450fb21f8c3ef84170fae181c3d6831d06520cb419587c9076e14dc1788197193228cc20b87d70f0e1f343e882a319460b8455b80f300f60a0c3aa807d00a624a404b43b788ca2a7c3bc88ef0f0e1f343e887c50e760eda3d6c46507ba2a7a390c0bd135a0114390809b0c5e0c8c4848b5716e210bc0bc816f0dbe1a3443e885d0f5a22dc4a7877513720ccc5b6845f1a2d1c8605e89ad140a0c74194832d0656285c4e1859b0cee22dc416860905462b1462c82f1115e0b7c4588561039e162439089f4958b1eb442e887d0b361fdc67181a194e606840d88ac513ea1de447786e9170a316a562c0b50aca156454e8701170a316c4b9868d08be31ca54ec8df198e0ac422f8b6e94e7188c05a8a190d161a340bc8775153e2db4624845a942f26b405e8a05063a0ca4196832b085e270e2cd8677008a1f443e687870fb21f8c3e4846505462a7c3bc88ef13861f1450b83b7876e025a4e1c60918b20bc43ed82df0fba073c63443b783620eda484c7d90fc6188c2328a9f0ede253c57787dc817b26b4022863d13861f544848c71017a22724fdc1b913f102f644b817b016202f43f98c5f192a20a2484c9c3112e01143ea89ad13f609e41948cd1105206e40d58609113224243f949fb816209e45b4870111be0ac444d85891319270e4d68045085618f43ec89fb18f222cc05a817313860ca44168c5f017a1fda4e1c0b514e609c40d589c3068527ee05a827902e627ec66880bd065206e43fb882d12b622ba54bc68d14fb1c0c4664a738fee14dc62f882d12ca2e944514a05808a10ac3ec89fb82e60d1c37f8701129e237c56d85d115de22c24d6c045135a1f8445a842f113d26b602289ad153a225a4d6c0451089260e40482ae92df1504389484588762a743ea47af924215b465747a38bca18ec31c8c9280bf007c3d3809500bd1d7606281cb059108ee4d68a408433013461540d19306289202fc345068e1e7404082470f4501160b8828b008a1ebc10c80d10476204c06482f500be32443ae8932883715b461944058efe1dc420d423b808a086445b8171047620b21f8c623065223fc4a783f10f4e101453b423b908a1b7c37f876f1482282411d89f4908b0a3419487af11fe253c3d38a771ada100c45140d1808a086445b862302e220b4194828b112e27ec45a80d11026127c4518d4b0ede1de43ba88ff129e23bc38d8a770cc2123424788b11902163c1ed83290f5a217443e8a09068e0204238869912e6076c1b4c36901720fca0edcbb703b51ca62f582c4892f2b144f843cd8c460f321f8c28d065223fc4a786a10c2613ec33043938dbe1dbc478821d87e22a7a10cc171008a20b4145821d10261ca4422829504320bd40648329092e1d741c9811d023205ac069896e8ebb0bd43d780c919220a8414f875d00aa308210ec219008a05c441683290516087417d899b02ce22c445988a30a2626d61ba82210dfe2332449c16d035108862c48907129e308a10ec045116a05c4416821d0a2e22c210ec28d065218c447087610ed623fc47786e90f4e184c1a28347056202540c4824702da020405b89b4843301140b8882d06520a2c50282fb133622cc458851301a2204c10e8219108a22bc317822086172d3c3c286e901760ac2068c04502e220b444b82ad0516281417d832917ae364c069816b022e0544068889306151ca617a8728940b011445a804513f710c444b421985f614d40e38bbf04321d744ebc2a1017e0b1210ec2fb1a020c5410e89a30eb9220e13c8afa843314d417d82188e530c5414e89a5134632ec3ae464f91062482241c3e7183511a62678a04885b17842ef8932881b071c322405f85ea03241f283f907ee0ec402f848308961ca4206894c80bf0f941fc82c90586255c4d281c50bc22fac1aa404580be0a2c02282fb030a10b41948911083e22b2216c05f051605c402282fb0da60616312842d12f1017e0b88d43008b0114145805f08d20bec0b38cab019223642f085ed14aa30041fb81850c9e0b2246cc0c907262c6c1f489328d5b18bc5b48b290dfe229c54b88a888d311a402280c905160bd4647849702e234cc19488d911562ca4426449781920f941fc83f708f21ab424b8729129a0de4650494d85ea0e4c58d4729801a1ca224bc15d092d24ce16281c71a591ab617a80c9023a045c01d8055072603ac53e446980be10dc40d405f808a0a2c0b8805f05f6059c369841f06522da4382869f1336229c45485891655059e1bc83e50c0e2f644b08c0102ce125c1cb847904ad017e3568329126627ec446886d0f7a22ac244817716522da44a686ff0e0223fc4a786bb11be273c4eb866501b60374315862d04a2361c4788189016e19ec33e86990d6e1c4c093846900be04fa4fdc8d912671ab4194804501fa10dc43687bd0f7e05dc5b4894d0dfe1c0447f88df139e034c1f283ff148223c40c480a9015a02dc1fb867b08f21aa44298bed01c11ab60b88d3283531a6434281a90331127e17d8607093d0116215817110520ca40228d8e893f2ffc30e842d8a6e19da206c29d06310f763b78779129e23bc24f8a76879b))) (q (q (ReplayFast.packedGroup 6 0x1b2c59b8104834309f405a81ab056e237c48740e580f2093c24d862303421e2c3f587ef0ffa1fec20387e512a603f417e82cb00020086577801994361e12000c279065a0cac05a85890c4600041c5846d0aca331c2d4841d0efe0f3c0e28b4a80030cb41958a73016a00840bc834d0e021c0c3b88943198e1acc62480010032117c340841d01ca0412010c32d065629cc2c48623165a008462685590a262ec2010c0b508be190c3bc87750dd21c6c56d89e1004220224a9c7c505e6116e1e687e6880f0be417687c5076f06c43f3423d8c462db41948a0904460d1c3218c4904fe05bc22d41a180f206843dc888910d208f417c82ed0fbe20cc0d8c329085d06863118079080e276c1798ac90f6a221443288170fba02d40d083b712a60b9450c85870e0206c43b88b6d1539068613e832b065a0682487c6c915cd101e31182f91592243a03cc079080e200446488c50cce20da203c0790c46101c3f387fd0ff60ca45778aed8efe2ade3b88c82956b052402f440780f2101a4edc62304fa276c41887b5110a219440b8329051a07cc17289531a2a1de438085870aca190c46f845f14820ac4652871293b7199c4018667104a1e4c41089ea880f2ad44ed883286ef0ca437f870311fe241c0d186cb0b062bb42038376956b2b2455a8830921f243c3ee4ab584fa159c68a4a878a260f1a4a1c77118922a721bfccd706fd01e62198078922b14544a1490f9646243c49540798c1201e440087fd0ff6162430e84478a0e0f1a185c28f061501e603c8609088e1f8c46488c504fa2bec04d82a3122a35c4484491587de245455a8b0e888f01e422387b5110a21944f5881693db09f464181ab13da1de2223c0791592111a51bca8703bd111e3dc888910d208f64f5881880f3111c11e8ba1146e072c0e180bd0c1231cc55b8079118a1d5c58380e9161e026a03cc07916e21c3418e80e912912ade3048d4d002d01e6582850700f128de634824e940b09f457c437f94a222ea11ec29b047a0dfc3e28cef125310643fa437f8c120a6c16f831d06f218346398cef177e146c49488c906fe1624502492998b618345df827d146d08f61278c69047a111e40087fd0ff6162461a851318a108f60e780a918e6031405f84470d5e1d5c11e870c888f31cc5828507039e0de415f84471192231413e8b0712520c741a286ff156e2c4a223c60d088e2efc5eb831d01e22522223c1cf015208f61388623160a141c495847108321dbc3bc8775129e23bc34986cf0e362d7456a834d03fa07e418e8175088e25240a080f1047a30bc4544c738fc631c63ef8ac90fb931a63048b56957f182c5198abe98b710644544c4198820222623cc230ff130d62b387fc9693071c4ee423786c2131435189a7046e0c125a2c47f0ca518565a4847f08ee2b4c62a861482a718bc5a286ff0e0a1bd44a7869f060e198c2d6812502a60f4c1e58c4693bb19bc4ee42378d9a08dc26d4c338f061a7c53549ad84f2158c5fe83151b0500960e38535180226b40128cb4984726bc2b687750e6a1b321d6ca6b0ac60eb43a849ad838e14d44d64a6b84f229aa610c6090419306e46185070a1a144c45e88c70cde15e425788ed136329e41b7839907aa096a257c66f0a6615e447684ee87db1efc30580f1147e12bc4d883ed06b207a4493815096af18745ab861a97db0d5c5ebc419114d2efe5b8824f11862e3e3048b9111892dc631183790832229c562cab1090a2b1453b4b6f935e15b40d78d3496af19c429c43578536182c0788d7116ae26c41ab4b598cde1884317884d062a2d2432a847718a92d5e14d860b01e235c451f81971362031405f8358965705d46c24b1b883222aa566c1c7058a231c69b84cf15992c5624688aa945f145c28d87fe86e70dcc5174ad195de2b165c7877e940b173455b86650f061a6c20c8a050a012ade2428ab112110dfe13e85890c12093c5c88aef0f061a6c34f85ab083222b467781cf06fe1412541c1c30396005a521c34f06a613fa51bc623160a141c50bc56717f9281668588ac93bb15e4476895e938719c430d49ad997a30024bbc8cb1a6e18dc0c7830c9253026c4a48b03062a24560788909883222b247dcd2f0ffd1bf60e386fc8d6b2f944e5805703020472223c32d06560c8c01986990d6a111c46bc38707e5111e22383df024d22de0e189dc90fb20dc174880090bb0a746ba473b91f61f222e1c329106d170631185c10b8616142ab873b0cc11eb61f680f3081d1cee4bb863e849f10cc1274721863a0ca4191882d090f026c14d8637062a31ec243830c838b235c24841bf838a06fc00b4487817a027c30482ed1606065c015818f16c111960df81c50ea9108e3058a36849f011456842078cce1f7205ec29b05da0b0a04bc31d06520c8c3e487cb054618dc18a8c7b0caa195c66684510aa2172a029c24f0a01000e02289ad017a014c3ea88971142000c19488290c12025c6c087f305e206e46008898812f1f5444b88a100060ca4414832301360a8c3048d810fe60bc46518c35012d02ae0778206812f0ca44148323063a1f5443a88550f4a02cc596807d14862adc21140038c4621d442a87a5123212a437f8701090e253c46f87710cc227d454f854107561c5c38980b3034a06dc001880901562a0a029c0bd135a1c840298097116e10bc194882d0c12) (ReplayFast.packedGroup 6 0x317422d87e287170ca41c588f0812f0004611809700f214dc1278671174a2f321b3c5370ce2242c40b420d8362200a04bc24f00f2317404b40218c4615844fa876f129e2d743bc87870f9a00843e4409b8c4615844fa876f129e2d743bc87b510ca20c4010c3290bad0006494809b049e0d9c45f8815041a000445c86230041000644088610f62126c19480011171083631187db11722b4403c824f09a6182410684e887730f343e44367877220741d188c484df02ec2eb871f0f0a2bbc2e885cf0c5618b4158868d0e060d141a3827f04de05b44b9836708de0fca2ebc8ef0dd20d141a3827f04de224a1dcc0790772188c2b089f50eea1c6c40b847114fe02ec2eb836107e50ee60f880ff8a1216242b0862313ea2fbc4ae8bab0ede09fc13783b9120e253c07f8661006e06241948a36927b1b040ef409b8866026c03c468b8b121424535409b85ee026c3458929919222ec61188c08d171a2c46288b904f215845f6885f918a3454418468b8b12144c1d683c7117d0eb62c485130759026e3f187db012f308c3ee4079849e0fbc03c885f0946025c127807910be10cc04d87e50ffa19b43e28a230fce0ca4345471599f6233204dc66d0e2a026c441c7fd11061fea38ac637062a1c5432a8ccd08ee15dc5a8485f8866217a484ca8d04f23342443caef129628c242fc097049e01e433687c514461f9c3fc87fb098a2f241b0885f0fca2a3411d485f8cda24a2345c28d01762a5c15844518cda18dc18a86570caa333423b84508b03200c2b7c8191316205a263c66d0fb622ec45c8a23131620ba0f1c271035607e401b8a0916c62e4c23386c103c511462c0854d053a0c440b080070022027c65941cd963200ac0c681cc861718dc18a829d0cae195466684770aea004c0058015039a033c16342d58cda2bd2057c31d091618dc14e8c7b061a195c32a8ccd08a2153458b40978866093c03c866d07de025c05784a30616288c16a44619536217c5f142d5855a1a2c3da888510ca22e416a88310a4e0d845f1832904761b7c37386e50d1a174c26388ff0d221a3c4798703139e184c3be81d506c209c407a856f068601340a4897301761182345cadd0a3620bc0d9866786c2131426d87390dd2117a185c3ef049e01e404b80af0616128e33684a28b5306841b7430b87de1f6c554852706c20c2c37288f309b613143ee430b98c60ada057c097049e01e433683ef061602bc251c5310af2185c4768aa2815f01e4127866d015e205c5ff8419159d02be12780af0945034613881af176a03442ab82950caa0c5404d40af849e02bc336881505f2161e4bc84e988322292057c51b06c202ba251c66d1446250a185c097049e01e433683ef0f8e0c2c298857911da128c278430b849e025c3ed852706c216a43e487dd015f131413881af110e287a04bc24f00f219b404b80af0616288c674852d18de093c33688250f2620844188589017634fc0d5832d065609f412788d501761d643c2868b0b4e16ac0b581750ad20f24275893d097d0c2e12787df12261f74304852d04fa1f443e687870cda1624185809b054613a42ab85a711aa1d62274c6370a5a09f43e887cd0f0e0fbc47686530bde11641ec8c6311aa1c7c3ac83f3070616aa0a9c329199d02be33684e9144633541568153106622ec553832906c22f8c11d86df0dca174c26388ff11e6273c309877d03aa2f8c34687030dca1a3c373869106c221a444482710ade03d41a18049009a05246158b89015e118623083f284f72f8c36f88ff0c2607541948ccf0cc6198413d815515ad054e3368a2318de20943c98821105e06cc0a944e98fbe1e1c3e687d10fb62aa40a9ca3d11aa1ce204bc0791212025c489824f1432093c336815310320be44bc8c5a82a70ca4127866d04fa199c50487b5110a219440b8d990dfe0be42ed8acf11fe1bd44a7861f09d2026c31782950406279c183866303a2036c22280238dfe253c31786610b0e1c042968153004615a44754a198cda20cc4188803160e0be45ff809b0c3e176c274c85d062a13a2489c7df040f081c3e440979212093c03c80970a72265c17c88191006199c40b4097849e19b43ef87c70fb6025c4894909849e01e4336860914462bca22dc41d02f30354456407982f2093c03c80d5121105e6219817883430e645dd4179834205e403c845b049e1f141dec6711445068621981a0871733c436f41a180f206840bc421d877a0e2a0d0c24f0ce2068408085070a620ab4311821d14462cbc66c4a138c461b8c32185d50eea1cd426d421d8fba2aa43ed84c506c2136c39c87350dd21dd410e82b68343068420c89db90562b7445341a1849e19c451187d10f0e06821dbc1cf142614120bcc07902f21f9412789db0f8a0edc4f0c67112161fec2988c4693b719c4494c2f912f224a20bcc43302f1243e37f88ff120e21fe679850282f301e443f824f0ce20ca4487853113b61824485817918ad276e3e4880312a70be4592490f8652093c48786710f92250e40182f912f21064415490f849e16a630485a90f8e0bcc5ab45a98c120bb44e1446d82de2e0222fc0bb056d101e18283cf831607821c5cd9b104907161a28ab70e0106863e689ea82f30bcc3e340e58832204203cc07901ca200446488c50cce20dc17682f3103a06843f1404b82f22e1402587030d66)) (q (ReplayFast.packedGroup 6 0x21b43de8022848710c4514870111be107400088351982166c000841d106a16a440d831511ba262c4614225871a15a4031822504851b6636c880291bb1ffc3f089b510351c562c48a690b4d107646e859b01c6000438a8a2714521bfc3808703129e237c3b28a37109a2d3c20e8a07103528de29489fc9453166c07188cc944f10c42cd871501c6000442687ff04fa0d1438088df140e166c38a884d0c5e038c50288dd0002206c1758bbe815709a405541658382059248ac2751229287e2ff8d9a8883182c22049398bfe24e202cc2a300b1286e56f8d16924b0acc49242378a1a08da0edcca903b525fe159897e8c0b18145b54165854a2c32013c165004d097e152825e943317ec56346b585de1ad2356c3230d59246e159891a83e70acc0f9435785d60d5a4f5c5fb162508862fd822092730cc449c43f18bfa0fc246cc2f511b10966002825880b3321c02c48fd84e223f2431c2b310c518563378614936b0bd45f849b386462ca232ec5c50cb925de30289b284730bcc11c496585d62ba24a5c2f519751e9e15987a68f3b0acc3ce494385662a023d6c60b0f59211624d88448e5f07c460b471f88fa3112169c57905a51c5638f80e30b52000439788dd08621c5246ec00108621f82397c0010e5e14a43ff827d068a1c0446f8d3910360c544a1472f8fc214ac3e2471f8b52038c38f872f000204f438ac2ef11ba2fc438a48dd862a1c5640d80bb119a1bfc380894f11be0ac42e887148e5f16a446e800104f21cbc1a287030eca18444a1c2eb134621743ff8d7f117a245446148dd862a1cbe0008279068a1c0c3b286110ffe206c05d8d3e8e3f00043f0813d94561842019c033006e1e2c13e852b03f9038e21880e282630a8c31b831518f60bac397830d13462f9442e80c5031e0e7c098807511b9038e2d480010fc2038c00087ff00020c8c4268329106a0c7409e468984fe0df60ba834c827b28d458d401b8dd21a4c0cc82b1027a006c40440e380021f84191884d065220d44a1881b0176252c00087bd111a0ca419684670d560df420c80e286fb00043f08323109a0ca441a894310361ef4446886d0f2e1b94347827d069a1b7c23388d50e3e0a8c18e841901761f843de886d115603c4305852d05ce073c0fe81f916ca0e1c1be880907be28e4344494b8e02237c439494385460c7431e815f05d61cbc4bb82c091271d843b588ff11de1ba44e7834711e22ad452045a98b52000421888ca8b5300042d4877b8862231a38acaef118516a6311892b0b521dd43b2880c8b53000422dc26f1185071613c81c4883b0bd45df43c795fe18421e1c86d0f7a22344f543938a220f1a072ccd7107d02d63058a2680f3162463e827d01fd000605a8079000214d412780e50cda302c2d18c590fba0f0c274881681cb10cc05a88c507de01e400080b501ca0f344ad881708b60092072c95b106102d60008079049e0fbc05a867101ca08364ee8579095e072447685a881cb093c00080b50b4a01e43388c5f18ba03941c9820d065210744b288ac883b039412780b500f231743388c5f072606c4106c07901ca093c05a8c5d0ce2317c1c98079049e02d4338800118be169420e40b581ca01e40008535049e08343368c0b18b2168c38a80b50ef60ca447889650d1a29f4454477b849e0004072820d00f219b462c85350b461c54605841d883a20aa38ac3ef0fbe1f241948c630e29168e17d89968b0f168c4fa43b98652188c577877b11e1083621980e500f2083417d82f107270ee43f1420d81ca08342c38393079a23221c9c00100f214d431280e50a260e4c4da88ac8727188c577894f0725161e03c80010c56162428985870002256c03c420d800201e4194820d0c5708e4419420d86521624289820d0b0f0f1c41b420d800208e403c40e580f2000429a84d5049e0fbc072859b0ce208f41068b73095e23b453c85a8841b093c03c800101ca08f440e8c5d0f8e19c462f820c847b19c44c440e580f2000412780e5047913a63368988875b14d41d640e58cda14d4605898901c90eb622d8996847b01e4000853512b608f4303861d05ee116c106881c847b01e4000895b075a107411e43ad92b60fbc22d83ad065213a440e88190c462bb466d44e987de00921d6c45b004a200a044c53505ee071c0448c410e5228a211ec8ad0f5222a443c88591056188c1948aef0f0a1dfc4778771047909be2c48a86800301e4127800104de22e41d688bb0a6e302c27443ad8866144c137858709a620bc1278001075a205433680790fb60bec4bc88a506ea02ec11086df11e1161e12780010c5601e21d6c26f049e0004336807905ee161a137c00104de0eb4449492983721372449c24f00f214dc6058bd6875b093c000807904de19b462f8c5d075a10cc1b0850d098a1f2411dc1b9047509be000826f11250f0e45383c31061224e219824f00f219b45eb897905f61f72137c3ad000210cc127866d00f218ac13782fb12f21064449426f8fbe1e1c3e687d104de1f22449c8a910f21ea442c882b04df0ca4137462b8cda1824178861a875b00041d6824f00f210cc336845b12f22f5a1d6c433049e0004336807908b625e465883ac88b70bec22d43ad88320eb222dc2f70f8d0eb61d688a8812f0bc46584001849e01e400080970a6e19c45d284e8812f093c03c8001012e) (ReplayFast.packedGroup 6 0x76c07082ad003a018c0b88bf910020b540ad41718c1222845c8889b0bf605c2031c29b0c12321c156801d03b6038411b839d17f21fe403187fd024a1fea11bc7f3113617ec0228c5d04722274092889883b70384156801d0faa1f843e281db0fc60b5410fc7d902ce048a0edc6090f8a2c1460085370fb6064e3ef87dd024b17ec07f40e185360ab400e80e1024a064c44f88cb01920b0c1628c8f02be213431788c304e203242fd804508fa120c109892d1afe22f4287821f03a3231c3378c550ca5064e09280e103e20ab400e8609032607445c8815b11350746156801d01c2049446281938536182464385fb008a0ef45c888a111920e7448a88be824b0ab400e80e10faa1f843f181250fb9050e06580c30ea90496304812516aa1f7a092c2d50fb20a6c3048c8704fa048c1f2817712a21f2c42e8c8f128e18dc0c98d288247107c3eb40e183e203840918141024a230c031c3bd00c60a2a0a0c60911850496070863d024a19dc30d88c2824b048c070829b055a00740928143113e03240a082c482870a6c643839d1135049607088c303e22d5a091c7dd01c3188c0f8829b055a00742fd80e1008a048c1de889f01920b140ce81430bbe0fe41fb835d005e11640e881251179074628784c509b61cdc3214143853603241628a45117a05066bf80e91aca2592091c0e103e20a6c156801d02461824463889f0a2a162413e80c918fa0b1445e81cb024b35fc0748cb912c9048e070863d03e20a6c156801d190e048c09282c3058a070c0e58319161e03a45b083550f761d9a092c62303e22b241bf412381922b2444e40e18fc2188c070851b160a14c452887da81c32b243ef4067818a072c1624039807200dc281401d803a17ec461801d0bf6205c00e85ff00ce0be417687c880cf00742fd80231a262304031c5f1194e33ac5ff867119f10076000881b0b92098441a801d11960384000824f0046231c30a8315109a0a545ac888d10da1ef424d806301721bfc5958347068a05b4134868700ce1cac3a686c302461e1437986fb01c5048e33086630b260e3c2a38545092227c41ed85d881730a5447f86f5129e080c4f8866104a2151c07185930d8a1d32031c29500462c0437f870111fe1bd44a786bb13ce080c19789f1060e1984331815503a2151c09181250b260e443a3874d08de018c33e8687017205d40a140e18002093c01188c70c2a0c54426829516b222343de8dad0ffe2d2445e84c5046e14341b087010dda1dfc1a3834513ce32040a68d3d0d563324350873116a61b3200ec00104c220d4446886d0f7a1f8440d85c9003a21340a0898f01c2076a0a0c01d109a00041308835111a1ef42e4814103b70a543118023082e24ac0b681750ede1de447f86f5129e23bc10189f10cc228241238ad882830074426800104c220d440d85c90c460004446886d0f7a1f8420b892b06d203840b5876f053e2e7c3ff88ff1a6e015454789e6803b00041308835111a21b43de881b0b920c0c00e80010fc220d4203898f111a21b43de80e18c46105c238892b02da05d43b787790eea23fc4a781a311de1c6c51285830cc2320423382990b1e1aac0ed80e0803b188c127849b0046105c238892b02da05d43b787790eea253c47786930e3619843318a0904921a7403386990e4e1ae43a58593071e151424883db0eb60a645db812701720fcc00e8140880f0a7400088c306d3188c000888d10da1ef43f0802307de105c238892b02da05d43b7877511fe253c38d86610cc632042c78d3d0d56076c1b485fd0ffd0da65128d9f0b05076e34c83db03b60da4552426180021f8440d824f05360bac34188dd01e2104c3058bc104c2101c19e48dd80022c6a2fecc230bf915ae2b584d68d07000440d8023118e093c34188cb062a1852341c5c900021f8458d862306f22b122e4c6831a260c8c426831d054617243e3881b19ee0bcc20945c98646213418e8ca705d61722341c00110360004191884d065220d43f0831d053a0bac2098b1a8bfb2b3445e45c98546329c2098cea8b5322b407887e2893f0ba424f860b05820b0c4d28be501e600ac5b044878c6e0c5414e830d18f60ba424382c1058626945f2802b013e0e8224fc2e913bd121e1748a0305b910ae18e8323090d107618e8329091631ec14e8637062a2174647830d0056027c6ce4383801600545b040238866008c15985fb102e008c68980230be617ec46180230b520bac1c185fd08550e0e01185f30bf6230c01185fb0566205c0118d130b52008c2fd849f0b52008c17c859b070610722d4cca7004510ae2f88b911aee10ac451449f99d61fec610849e883b0a6c2f88ceb082633bc1308bff067a19dc203c37915410e0e1c1850716090e0e14e85c90b8a3484675847112561dd46b8871b01520fcc1c18ba2871b05240a685d105a10cd614a862f13ce0ccc07183350d861a0c183809901c1038e14a862f080e080a011c0230b36038c121ca2b1019008e121841d0b36038c0008835109a1ef4436888d052a18bc011838d0dfe1c0447f86f5129e1aec10189e7060a0c1c1998b4f0cc2062c04c8547024a078435f86c10cf61b7469e806108de02e40a1438d8486000420e88350b362342011c001083a20d4121884d0c5e166c071827d068a1bfc14a86f5060e049447f89e70132080c0e88295111a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c07082070c1236843ef82c30fb212743ee420785861f6415980010faa1f74103847906f2107c15d87d6840f1f6c28782b300021f54197866b040d0cbe3ed82f987461f7a161c609056600043ea866d08fa185c28382c304c61f7c3ee8b070f960a8c31b865309c215fc2bb89350b950b0e15980010faa19b423e82070fb9078e0f186bd0f2d081e3ed81f115521f443e68787098a2a642f286530aae2c9c39c88ef0dd21a9c15b86f904e209cc1228b2d02720d0a031c1f10f8e1f443e6878700c60bf410389230fb10aee1f28b10840f18241038c7104c719c44b642078c462cbc3ed41ed88b2350432141718c4614845d485610baa2982031c7c700c603863e48add0fb9018e3e380630c12270c3ef861d0a0e20fc3ee40d1975e27d2031c7d90fa21f343c38922804b0ab400e802500c6227c3f080c905d60bd44c788350bfe011406888c702e2232c07088bd113e032441a85ff008a03444638171119607b422c847508f62b4c29f86230bfe0ca43df886d15aa1bfc38088ff129e1dc453b86610c9227942b882cf144a07541c88d6d162907b644f80c90f7e24b41fb821307fa27446bf85ed07ce0db461f82c706b215cc18c81d1845a0a242aa826303d905c6241847d0cde315410988e881c30ab400e802500c61f841758835065208dc4c740d1906a17fc0228329019209f406888bd01c2232c241847d130a318410988ab0cb20c54504884d0dfe0a5431788ff129e0b44201866281c314b42ff80450b3618f4339827d0bfe0ca450486ff0e021c144a787710d3e29dc24285670c9216b422c83c9096d034641a85ff008a0ca40648ae5119611f41fe835d0a4206bc2b1899915a9018e17c87d501c21f8c06880630fbe19ac2988d090af20aea031c2f905ee1f14176806281a30be406887d905da1f2419482f70f8a343c3e887cd0f0e1f6c5b487dd0a1e0dda068c2f901c21f8c17b87c505da1f24336847d02e20af44b582130bbe185c068817d0fb5034619480d10fb905c632b865b0bca20ec1d983f481c30be407087d905da0be439d40e185da0be43e4832905ee1f1468780e100c61f7c2d287d70fba0dd40ec851b121e2b52070c2ed05f21f2419482f70f8a08dc3ed40639a1e081a012c2ad003a018c0708025113e1efc41a80c90bfe01140b888cb08fa120c49683f7042617b464882c50ffe35fc45e81d104e214840edc24f141105c607082ad003a009444f8063106a17fc19480c90f7e05c43ff840d008a03243df87ff19220fdc22c8623117a0da408e864302d612d4259876f0ef2253c47786610692161413381db118e17042df850700de155c2628c3a83b7188c5ed417181c20ab400e8025113e0324031883506521efc0b888bd0c8a35fc4968ad508b21bfc38088ff0ee2279451288c282e30094031883502470ca411b402581c2018c012812302e20b0c06481db0f862004648839d06fd05c60b882c39a2601120b8c0c902e20b0c3fe839d065e186c46c85ed07ee0da425a811c865f032421642c38192188c161832f073a1fec4c38384873b30040e38cb4870b032425383f708b22e52197c48b06520a744ec87e685870a2c1618385065e1fe21c2c0c90f6e32441bfc3f706d2047425a8bff0bc223621b4c05519110cbe06487eb0f16188c2b086410ede253c56f827917b62fcc0b587f5023a0f9468f42c382e20324311812515de1fe43d9877f19221dc41fb8459150a1922145c32909a60494418412381c2009403181f102460b0c1458d1119863492161c0c902e2076c41b82619192262c462424f8ac606bc38087030e0a269c365869f0473137c0ff83850b59076e5c885df12d506d620e85c2824707c407080630246344c145412381c20094064806302e2048c0da88310f6e2304194864504fa072c0e183450e1a159c3808c8d125906d60b881b503b622ec11bc2711a09076e0b881c5036b188c19484d3106614842b0827d0c8229743bc86cf16de0e1407a41718192254c4e185e10bbe180a091c0e1004a0324031812302e220cc0ec82711b5a0d1442586ff0e060a7447f86cb058a160c0ce80d3152a07da0b8c62304fa145450b41238192122c194829d10660b1413e85150b12257441785670dde169c4968c8d0ea10096156801d01c2018c41483290bfe011409187f315963174012889d1132226c2848125135a2282091c8290bfe0114194812311422e4433685db1136262c44e895301a22262091c89b0c4620a42ff80450652215443a87a5131622744a98671113225e42878377112a25dc1ba873d036a337c3b88b931872190c2398aa481c3018c156801d0faa1f843e4832901c21f143ee81710fc6266c09187df0f9618bc0ed87d902ce1ab20edc66d075a25e43ed88870fad05c607087c50f920ca40b887df0a6e32c431287d9170e1f5a0b8c6230f8a1f7409287db1802071c29a85e10c0e0b143eb8c4102b7073c1ba85131431048e42e8c8f01861192070c7dd01c21f8c3e483291a1e244c335861b0c3e176c29880d10fb503863ee80e10fb21f241948d0f1226048c30387d708d61cb2091c61d0a620de407b812281c31f7431187c90652343c3e887cd0f0e076448989c30ce22c94303861f0fb61f5c2838375041606d41bb873d090a0d1c3b8816b0c86116425d4063855a007407081db00c6227c5fc87fe80c7) (q (ReplayFast.packedGroup 6 0x394426862f060e2a6c37688df051a06ac4828133056d039631b88e90aea06ac38582b70152120a04cc051004a008400e80630566011404c82fb02a6231407288370566011462e8c271191054e336847d040e2e42072c2b3008a317417d86091722026e04d88c481330094010801d00c60144072820301321fea0a7c969119902660a981b303c62134245862f051e27e436f88ff0dea0c1c418879d0f4e02640a78527036627e436f82b3110a1b94347828f16b6086413881fe8433012410c41e383660acc02281e30ce20de4462888510ca20c431b810b06520a345f188e9114e1b7c372855711fe1b6c3d3827304e2037412280610c09078e0d988c9111221a4419866d08fa18dc194828d17c623a41e886df0dca33542ab83e511fe1b6c47988a90f4e09cc3be80dd06ca18120a9c27d02a6148413e882510421e4c46a87390eb2093c0f1420385660114511866d118903fe13e81b3068a235438087030f0a237c36582af14da07e44f7898d009a094424781a881cb01440128021003a018c1598045098a039407f82030ffa20043f3867108fa09ec41e847d0ce2176c31986350426186c5a8810f178d09fe48d83d9153109ee23e8637151a23a452085570afa15d43728b5111e60f9c60a84dc8407131415980450366143c13d827f0ce2143c0d984c508c220dc101847d109a2a6431783d91235080e41b847d0c6e080a13fc461106509ee194848b106620dc31b867108fa080e4748a990afa15d41f38b1681ff0094010801d0746018a072c2b3008a288c336867101370e8c4644051804a008400e80630566011431180e503e2317402887b110c2220445c88bb013620bc14583b915de1e1447786e90de60d1c5208ab50f4d026e45c82b3008a317445d8589088e272202cc93d0e2501460128021003a018c159804501ca317402c88c10136007401082b3008a3174460856113ea1dd439a86a50ede253c43288850f6a0bec0f8860918422724453850700a20c741918a33109a0a8c35a80c1018e1c3202cc2b3008a31740f880ff00b220cc19480e1069222a202cc2b3008a31740f880ff0f7221a417d82cb0c1230844e488a90a0e080c02c884d0c4626bc14784c505661dbc3ba86f5120e253c3508735060a082c64083e3195a062c6ab4059856601140f880ff040626bc1ba84c50c461dbc3ba8907129e1cd410584ff190229dc0e7858f091e123402c807d17120d7c2b54203863a0c8c519884b05460b8435a80e902e3031c00b40e5804a008400e8063056601140b880e5117106f646f86f90e2503963fc8cd9144619c407288ba82e30094010801d00c60acc022820302e219c451187fb10621ed4442827a82e305c43fd40518c460acc53b866117e6123c246858d0b4209fc50d868506be1a5c66981bd00a210041c4417180c606cc0b888c084070094010801d00c60acc02282030ce2288c50a83778fce0ca407087f506930fc436f86ff0ede23c41a3813b153d0aee3c98821056608740f6c62303d9080e03186230566335c03c8a450ff9018e40a8123008a018c40e866d08fa080c52a82078bbe176c1e8420382460114031881d0406205a0edc27d03b5080e09180450cda288c3f2880303b20de40858811040e201410186f10d3625da103c637180a23a2085c66d0c0e25e44c2810b12c1048e2fd881680c7018c0f88c5d102e049440c40638fca018c091880280c70ef4672881912ba205a00ec021003a0acc022800100c620a410382bb1142226c1a485350b450d263f984a31316227215dc3290566000402282bb0fe631741a1c1c511390be63b884ed136d0aee159800115ba226a103c2b30002018c414832910aa21d43d280451132081c450866d05761fcc17d8c5d12f2227444d88951462175c3a142bb86520acc0008be312021b7a103c2b30002018c4148207113509ee311832905662f8c57281f30dbe1de43c288ff187209ec3d34207856600040228add040e1fca031c2b30002011430482f31722228403188990c3a2c9444d8507107e2272031c2b300020bcc30480451722228444d806303e2081e62e81251139018e159800111360bcc3048045172222843118a450fe50076012801d101d008601287c700c61f1401087e305761f7417c87d7040e107c3ec420785f21f5c29a82b300021f5410387c9065219b423e86170bb62de43ef832f86ea144c46682210dfd0be629a82b300021f541038c0b05850aee01280210fc6018c3e287c70fb61f7415980010faa081c3e4832905761f6417c87d7091205dc0dc8d8685f3081c161c37916fd0aee26282b300021f5410387c90cda11f415d86170bbe176c4b583f50ca602a41ae855711e21b944798928857714dc17c421f87ca261430383791849081e30482f11722087a010c0630f8a1f1c15980010faa00843ed853513921f2407087d703260fc43ee4193851a188c36f876f148230dc4fa819d0bd1038630380e0804300843ee40e18c460f94103897f08b231b2010c7c700c61f1415980010faa038401087c9051a188c26282bb0fae0f94303892503250aee3e483290f8e0acc1f883dd0dfe2a7c2528346840f188c15983e5020602a41c540218f920a3431182b300021f543ec80210fbe14dc33881010c2e1f743eb85df07e2064e36f876f186d03863e289c90a6e064a031c7c700c6) (ReplayFast.packedGroup 6 0x1b7c346894f0e0629dc6408345068e020455240df818e0ff203fc01d063a0144191884d0fc20ca441a8a3511560a8c17788c306ea009440d88cb05660114010888d0f7a21b4085807f08b224b405b80a9018e0adc3a0868d13561dd408489c7190614cc46340b78d6a177c1fb407f86560cb41948323153e1b8c3b7877905220a4c47786e90d260adc0cc80b70d6e2cb469e867b069a1aa403f80df024e04fa0d0c5890a2613fa085c01d063a0144191884d0fc20ca441a8a3511560a8c4618375004a206c46580210f7e22343de886d117a131428680dd08b2118c23980e51872313403e89cb0bbe2a62072c50d098a0acc3b787790eea241c374873509fe06644b7878881bb2a7c50986e30ede0d7c1b282910526191c404867b0aba1c4c35480de80a300744658025103622343de886d0ffe014405dc623056623543bc878513ea190c3138661075615043898ae30df1018e5de88aa80a300743f08021065220d46b18025003a206c46587ff0f7a223443688d50ef2018c239832b065a22ac461872f0176132c028402f805e0d5205dc025003a206c46587ff0f7a223443688d50ef21d0c031847306560cb415988c30e5e0dd427f858f00a309c40284063803a00943ff881b119622343de886d130101463138973009a05d45274021804a007440d82b30fc2011444f8023118e018c01088cb00a206744ee81ab0ffd014600e80211196018c44f8023118e009440d82b30fc20114337857911da014429989b1095d014600e80251036227c22f86df11fe1ffc0728051106a2a6c461405181ca0074012881b0fc20acc022889f0046231c01088cb08be19bc031857900a202ec22c86530bca042c58d40bb8ba61734372868f0dce1a4436f894f113e0acc20c88ab11860de43978ab1090a02ec33483f309f60e1c0fd4051803a009440d87e10566011444f8023118e0084465866f00c615e406e84590ca6179431b810b109a22ac1ed805081bb00743f080dd1156042c00e80251036227c22f86e50d1e1b9c34883d90e5e02ec1388da507e5042e1bc8a3e81cb0074012881b0fc20acc022889f0046231c01088cb08be1b9434786e70d2219bc031888d0f7a21b4191884d0c6e2de413888c30e5e116405d81ff03f2012402681d3165a19f41ef88d68043007444f80251036039400e802510360acc3f0804500421ffc177837901ba0fb445540dd803a106444f4063803a230c00e88bd01ba232c0858835003a009440d87e10566227c2628063008a306c1b0823a8217007445e801d0fc2018c1778025113e206c159804506f20fb458d40e5879a20d206ec01d113e007461188bc80c70074012881b113e1ffc0d9850f0ccd0146317891a8043009400e881b0786227a00ec02500420074028806305f614d460089c90be2011462e899701ba20c446088c50652071206ec5351392189406e80e50c5622a40f188c881cb14d44e4862504de20dc0d088ac81bb204440181a11031018e028801d004a008407281ed0ff6018c159804501ba166c29885a5114e2194418810b118a026623e809882170ca41598623143e064c0f9848d11fe253c3bc879d0cc227d432181d50a8211cc1c840dd80c60acc022821d110a219441888c106f20ca413e8a09021614b437f8703114e23fc365879d0f4e036c06e8219183108764608063118a06f612e82b3043a09f43da88651062217c50f8a090ab2159424681bd0e0109ee46f86f884bb229c070883083db018c15980450c12288c17982630cda2e3c3fd87b5110a21940f688c1038a0c74191884d040e0c6c12e40e5804a008400e805100c60acc02280e50cda11f4511837902160264087c10f0fce1fd43fe81a186520cba087c10f19cd02663368098821f162413e898b0a2a2c1c4268637173623a42ab857f0aee169c58b875909061ba462740e5804a008400e805100c60394400810f15ba20da087c2b3008a182417982630c3a0de44648507177a162413e88ad15f60dd442682a3056606ac47e831d076e0b7a072c025004200740288063021e0ddc15980450c120bcc131861d01ca1ff2087c025004200740288063056601140d08ac919ce14c42d289db021e0aec0f1c3f10325043e15980451592339c13185df0ce22c9410e862307ee0fd4087835d0976130424283c9143e20843c988d50a360dd438787790f0a0e244fa8a9f0c4e29dc32f804d0a820eac62641a180c60acc022860905e6098c30e83790a0e2ef407288a906ea06840f142738f7221a444481ec848b0fd427185ee840f179431c863b040730fc1fa41e384e22b540d58d4911fa1c04381848d091e163c2c887710d9627d40ff8571009a2e220d0c507063a0c8c42582a305be073c1598271035607e436386c9120e237c28185d5055d0396283883e80c7205c09180450fca018c40e866d08fa288c2c0809984c6176c5bc4063824601143f28623159220641de8b250ce214c42d28263100620442ee85df0bb60ca40ec81a100c611d439285730a360dd404c85850b7615542dc808f04aa0a1204cca570cc1018e0ec812307ee043c28d83750976121453b87850f061bcc34d887e80a30074012802100c60acc0228051013222fc07287f905f6054a072c09911720094010801d00c60264159804500a222fc3368a23105e0a34269898b1536131c37688df0d46))) (q (q (ReplayFast.packedGroup 6 0x22643f98049112d0346219801c816f00740128001114222643f988970c4601262b68b9c804b00740128049016e00042fd85ff009a0d9c40140b78a6e040403fc427112901e62b68a608093009402485f10bf6014440780231031014617b861d1136008c03740498002226444e851f0002228444e80791135009600e8025009217ec40b804d9a2619c41768d0c80930004450889900021fcc3118a45113500960128049004622ec0d787fc809322640d787f2804b00942e385fb1182008c45088990fe6158444784d8804b000445088990fe622742b080d117ed008669580231a450076012801d10361f8415980450042012402688c700fe014423e80e480ff0074465804d118e01240ce87e1004a206c159804500421efc06d807f0a66023c03e80ff099e13cc2788c3f0aae0f9c4fa83f70ede23fc05b81110b6616d4141817f098102de012801d1036073c0f386131069023e266871080fb11d468d404d803a0094010881b00fe042405b87ff0fc20acc022847d01fe037c267807d020e20d44268323030e166c02487bd10da23440db82790dfe2bec47f86f5129e0cd44f38333009901f600e80b70ffe01fc3f08021004a206c1598045021211f407f8049033a22343de886d055206dc13c807d011e20d448188c30217282437f88ff139e1c1434f894f05661624289822115de19942d584fd0b9e05541e583d303b9023e23e80ff055218dc267818705661efc44687bd1ac60bbc0f388ab0336089c46189270b12144c1ba82210e9e1c542d585a706120f241e5855b011e26aa03ec01d016e1ffc03f87e10042009440d82b3008a042423e80ff099e01240ce831d065220d46b182ef03ce28cc455819b02820dd4289807c816f007401280b71035041e012801d103621341478323009206743f082ef1812079c0cd825f0436041c0a04109803a116c46540ff81be24b43a040db803a009440d87ff016f06ac024407f809200740128051903606e445e404d81c6036c5af4049809a007403f8051004a206c15987e1008a008423e892d01be1d040e089dd118e012441a8329029d01fe024801d004a0bfc3ff88350042206c15987e1008a014423e807f016e231c072c1370c6e03fa05bc32904fa14b417286ff0e021c0c47f88df0d96273c15b8cbf03fd01fe00e8025004201443f0881b0566011445e80b700fe231a05bc01d009220d419480e48093012400e87e10042009440d82b3008a014423e892d1ac622ac02680df18121d0446181e70382133c1ba89dd0336231c10d851300fa02dc426828f020f125c5a740b7803a0124028802510360acc3f08045009a008423e892d01be1d040e089dd118e358c45588c306ea144c60481e7099e066c03e82210e9e1b542c4821b030e0bbc3df888d0f7a18dc113892704f2090411f87150b5615a42ad8309079226ac030808f8972034c1a884850e46102203ec58903ce061c00e87e105de07c41658021004a206c159804508fa1efc44687bd10da0c74191832d065602dc4d5884d01da04240838227041e01ec133808f00fa12e45968699090a1b0436881df0a0a27ac39f86d50f020894275865e809b0144010801d0fc20094085804d118d042e40d82b3008a01fe30a80dd00c718dc18b404d803a22f4012881b0746230a024c01d0fc2009440d82b3008a01443ff810b00fe00743f08021004a206c159804500a211f4496806301be1d040c387ff111a1ef443686371ac604dc45588c704fa14b417286ff0e021c0c4a788df0d960abc0fc81ff052627bc4c6825100920134247867e80ff00743ff802510360acc3f0804500a2008423e80630646213431b8137118e09f46b188ab065601fc3a187590ed61e1409341378cde2de206fc36d01bd049e29687bd10da230c67f83750b5606841e583d30b9a132c6ad4063803a00943ff881b05661f84022805100c6042e4268b1d118e03fe18b861480c70144031801d117a0084012881b05661f84022863701ba231c072c01d0ffe149c012881b00420acc3f0804500a211f41f7888d0f7a21b407f88d505ca31d439c870111be1d12031c025003a206c45e87ff00420acc3f08045111a1ef44368323109a235431b806281bb11f433783d111d20f9c62a406391860de403187430e7228c459388c70aae19bc474407f804a00743ff881b111a1ef443688d480a301fc00e88cb0c46009440d82b3111a1ef44368051106a0a3452086e30dbe1a34231847311fe253c38187750f3a273c53b8661068e27d412881550a820392028c02101ba01fc028801d1196188c012881b0fc222343de886d1ac622ac46181370c8611644968127027e21344fc810b0dbd04fe17782b3008a1efc19d8339124e01ec02b811b023a0b6c05480c716661d041338a74824f0acc022892d024e0bbc05480c716661d0413381e70382209c4d541378ede1de44a788ef0dd232041a381991a79049e5f480b6821726e4239828f0c460acc37a894f060e0c1453b8661190204dc2a38aa5056a268459540dd80fe00744658623004a206c159888d0f7a21b445e80dd106a0a3452086e30dbe1a34231847311fe253c38187750f3a273c53b8661068e30e4128815501cb05d44b940dd803a22f403f88cb004a206c3f08021111a1ef443682cb1ac622ac4618623056614341ba80dd08c611cc0728c391716) (ReplayFast.packedGroup 6 0x188c502809701c21f9a0bcc07f004a0224025832902f21f9a025c60904c60a8c00e837900961ff4139820702b6049a025c04b0389025e3118a05029d012e04b82a3009600720adc3e5141a208c62540978a2614b43fd404b863a0de430482cb012e1fec44288650f6a09f40588b2300961c0413d8b2c812f0cac15986230b12025c37f8701120e253c46f877114862d745a589f5153e31242b2843f0e261b0405882b10baa0a4428080390df2077a04bc32d0c462c8c3f7878b0fd605cc058834d084e1fd45ec848516961dfc3b88cc70c4e11cc1f04089804a007404b8088820323fc1284097812e205c29a89c9100607c40ad810101b5056e194862303f62bba04bc535047a0bdc312812704de2f32044c07f004a007404b884d01120c8c0ad87e703ba220a128c6ff167d077614a85a50fea1a5452c415b86460de40ee815b1062230414a827d14121bfc47f89e714b2034c4538acf12c1056e583815a83bb344c2d2825082b70de441981d9084e24e40ad8d888113025c42680250c12098c04487e510322c1c40b4089960a141c044884d00fe00741bc83231602071437f88c1129e17ec53b8485084e2f646c4409780fe009400e809701fa07743f2880305fa2c942b741dd83ba1694026814f04a3188c13882250652282437f894f14ee19845e6832904e2282437f894f15be23fc65487030d961c043b88a250b06163c19f829913ca03641d5843f10b21c4c28d8046844b109c41541dd8c46344c0ee87fd0ff61f9c2c483290cc207ee3f8878483bb05e446088330652109c45483e50c0e27fc4be417984fa159c564885e812f009404b87e50c12098c40c8ac9102d025e00e860904c60a8c1768b050a0e022404b81cf00ee0b7c069831d009e05cc56a827114921c0c0ce86b3180e2e820adc48517b1022604487fc812f0074027817304e2298c1a64089907e1fea03fc07f003a10cc59c407f804a007403f82b30002022404b815b024a20a20adc00118b219c41a140978a6a0acc0008329139220a2044c2b300021fcc04b8329011220a204bc2b30002215443a87a5017502263048263056600043f9804f113a14b44f6407f81fa07740fd808900fe08f42d2809680ff14d410c880f05ee189403f40898a6a188c0bc82f10c4a33ac000880f113a225444d815b011107ee0ee81fb044a1fcc3f28001009a0862112c2250b4a0906688823b800201fa112c219044320a444e898b1135086601180010bfe20ca0fdc179085e07ec3f941798ce214c42d2817883f710bc311889d140a226a0eec31d06520774414880300460004026883283bb077429a8c5905e219c43128ceb00022274137889a83bb07743f987e5004627843fe41dd82e618240ee819d04c610cc407889d009e25245d08b2301a602a451641dd8c12098c43b827d164623dc57341799216025e4078cf70001009600e8025012e0b5a072c0b11669026e1948124812f00940728801012e22fc0dc809a824b05cc0588d908137007404d8837065207b204dc60905e2270c04d40e5812e009445f801d05ae06cc00e81f302f2232413e8cd080a3131413f4025812e0094028860701c2039441781250ff20bc44e481dd0309049604b80e5110221843d880bb003a06ac195804f110221843d888b90a3609c410c40e5804a014400e80fd01ca009402880ff004a025c0288d7d07ca04940dc8096828326bc13b87790d0a1ba4059412584420894262850d153211645098a9f06ba35843bc4051824a025c00e8141037207b41948051106105060a081fb012e06e41108051044b23043388c5f0ff508862b0851f043b27d467a8c2883f707ec0924219949e07fc23686c911be02ca0fdcd7d012d07b60b980b11661025e012801d01fa025c40e81ed03f603920fec94f11fe18bc2a789e683f7181c1f283ff117e0a6c17680ff160a05e428388c903f6200449983790196030c4628bd90eae16242428a33063a30cc33241fb960a141c45f804f04fa05cc0d78a4e83e7109c00e41ed812e078e00e81d3884e22b204bc097102a049430381d30ff20bdc0c2862503bb270c28388b9107e22ea0e9c025024a007407e80e5009e181c14d82ed01fe2c144e18507117605cc591827d0e06293c35986cb033a07f45d081cf015230441714125803a109c45241098dc231da04bc025003a03f404b810901cb0de40724109821200740928bcc82ab34443fb87f50fce12244c84125803a0504092814f024e32c417b80db884e204204bc109004a025c06d80ff07ca18243fd8379102e0bc41b389c912c22f6414d89791182141c0798485126612ac2b080cb0c0227d4386835d0ede1dd4519894f0e6a0c7426b85c714ed036e2fd812506f2036c0aa810190321f9429b810082ab0de45ec84850c12036c1f2829b05da270c5ab8933027e28cc18e8c6a812f0424012801d012e2f320a7c4270fe9025e00e80fd024a025c0a0c0b70039025e0a08819012e1f920a0c60905360bb40cb8b57138625c409f8c91126504fe06580c3002d049e21388a882130074083c527167503fe1bc80da81cb181c07b40db87ca2f6464e8b10816f10e403cc4271145009601282b30002228444c889b03720146262850d00f1009600e8025009310cc4074025809200942f885fb00a10096012801d00022ce2024c025016e171400e80d11142)) (q (ReplayFast.packedGroup 6 0x18dc18a8bfb016d011e0238cf70475011e07e8241053a0c5430482ed1606073405e40258036007407e83230652213401280590a6a011c091816f18160224161412392b60892087c6370cda11f44748b790aae20c441981730a26162413c8bdd0b4d02be41480030cda316202cc01d00360c8c426802501fa016430380af01ee022417e8b9105850226303863705460de4044847d02b503de07b82b30245016600e801b06462134194817d1352007407e801b0646213402c817d05fa0ca40128cf701ee05543368b25021e20c20bec02500b233dc07b863701fa182415180b70cda11f447486170afe15dc270817d126a2aba0aac6371006182415181551956204a0aac66d08fa23a430b8b2107ce091207bc0010fe6203c00184a3143a227202cc31500b1009631b832901fa009402381550c0e05bc1f2810702ce0bc41bc80f682f309e40dc8cd082df181c0b782b3000600045c882f1105105be401880f05e2008c30c881882c720a462f889c82ab0ca40128155016e054c178822482ab011c67b80010652203c41488990c120bc430c807f91360e8c44e40478c7a0bdc21581b4804b03f401280af020a011c03f41418c6e0f9408380ff92f203fc17e41078cda2f3a023ca8d0c6e242402387fd0cd610e4080410580fe0acc0018001181622643f98507167502be194831d085631ec0578795128a19b40b1885282031fdc3fe847d11d20f442be8575172d02be194842b062a02ba02cc329085602bc33686d30e410096012842700b101fe3f28107102901663fa88111616011e1388cd0804b0ca421582248037011c03f801b00b220d419488cb004a1efc080889f020a206c0e288c70a660a342ff83291ada064a082c01b00b220d419488cb0bfe009400e807f07fe011c080889f18ea041437f894f14ee12143808771038e03f40e289f5153e231c2ab84590a6613c427b89b7011e178c1bc8c3f082a251422b410592f60072080c8cb03620072059c9f5153e0eac21f8d06808f006c00e87ff009e016441a85ff0652232c311888d0f7a21b41388ad50dfe1c04381894f0ee21b2c53b866101660a5c14c89e5038a27d407783ab087e1c4c023867d145e06b41c881d503ed02ce00d8059106a0ca446585ff00fe1efc6b640598036034444f801b1196016440d801d004a01fc30580b3012e244442688b5054601f202cc01b1196009403f860b0166016400e81c705d20a6c16082c502ca10bc44f80cb01861d02059c02500360074191884d054601fc30580d10202227a02cc01b003a02cc42687ff16021c0c35987010ee2016403f860b009e05cc1f2801b1196007454f845907ee02a408280d31abd040603e871c81c315c42af87168167016400d801d0e3a006c01282a300fe182c03ec3e5016601f406ac639104502ce1bc80d480ff006c037c01d084e22aa02cc01b16860072012c01d00361c7400d87bf003a0094426832300b220d42ff82950202296407088aa80b3006c4658025109a0c8c45e888d0f7a21b400e806f00b2206a037c01b004a01bc068889f05d20a6c18c807992ae349a037c01b1196009442687ff117a0c8c11b40258036009441a88cb117a00740b9841a80b326bc0dc8d050ef209a40a088ef02de0d1a012c01b117a009400e801b00b2206c465806f037207b2037c01d10da1ef4446832b065a26bc0dc8779028223bc374834d016611b202cc2a303e2006c4658623003a03f4174807900b20ffc03f889f18ea24cc06580c302e61d0447d856d135e2f6c0f3828918821dd403e850700de1cd430084c5186101fe61188c280b30b2c0f8801b1196188c446886d11562d1c2b689af0ede1dd4483894f0e6a29dc330848d118613142868c8104161e242c784d7034e0d7c02c407985d20a8c00d88cb063a230c0f988ab157e308c44f8c75019624ca012c01b0ffe006c46588bd046e22f4012801d009e0d044d78baf01e900966818c0e8037007400d82d70036009400e80fd00f2228403f8535139205541bc817882ab006c0f1407f8036009400e880100fe20dc0e985a504c103860fe897c80ff006c03c88a1004a00743048263119201fc42682a303a60de41f28a0d01aa11ec5be8c0310450356103815a80ff2c1c46240798046000446480d51a39006e012801d00fe006c03c895b016e061417b8439105a038440940d78af613ba03cc01b00fe009400e80fd01ae21340de82c300f205520dec0b701cb0de4072411f8872204a072c60907ca2fac4b08bd9162203cc22584530c021b841aa8bb91859035e07e80d7058602da06bc0b7011318241f28beb05460de4383896117b22c4404e844b0c76180437085ef099e0d5203ccd11064601e448c84a90dfe122447f882b171a229a025c63b187d006e012807f009614d44e48089003a03f41bc8179037a039429a89c9003605cc0f68125068e0674419870105f2098a00dc53513920ca4419826302e602c419487931042209418e82ad06361fb408f801b04ee01744ce401b86560cb4596801b0ef227d4077862701ad06f600e81bd03ba20c463388a683bb188c577894f032608920dec32904de20c20bcc3e50c0e2f645d38ba48097022400e804b01cb213404bc17301c9012e04482ad00fe009400e80fd00960bf4592809719d21ff204bc07f004a0074044804b02f2025c0de87fa812f) (ReplayFast.packedGroup 6 0x42f980510e9101f6291861080b30034002875480a3011c18e8051065220a43ea8323108204c44078899000221543d288750faa148c02c87f3146a01e6212889480df00042f9851d0c221dac47786e90d1206a2028c00100a210c444c4059800217cc1e340518002011c026404f8f960124421404d8be62284311856d0a46239a024c29b05d6104a023c4310001009631b83150cb100860ce8c42803b1624535401b84f21ff2001c09b1051000600e80010e3a000400d80210c2a231c001884d04f22bec461402180420c5c001c01d00021c74023801d0002006c0b98637000600941f280210f7e03f423e8985026e1b84066809d118e0aac429827900fa12141a6860b0dfe20d4461894f06523372023c0010042206c00e801b0c6e009445e8179118e037438e40218002007438e801b00060ffc00087bf003a03f40248615118e008c44f8c7508fa04241fa8021168204042678c3f0882124c3af894510a50086000800307fe006c0248615118e008c63a889f08fa0fd45e583b30cb218dc4268323003a25ec382869f0e02269c37f86f5074e22f428f835d0f7e04240c3888d0f7a21b413c8563049e137c2d687ff03760f4c01080468093000400d8315109a057c00183ff0f7e0074024897b0dfe034444f8c7508fa261408481010572133c22085ef106a17c40fe40498002006c0af8003003a03f44bd86ff129e009423e83e517960fd41d783b30092231c3378bc7137e12dc04584851a7616fa024c00100360c54426815f003a25ec37f894f1612230a023c12103fa20d2012c01d00022d0a010c29b05d201e2001c06f0003007407e801b008e0004010804d02ce0bc40018025023e10e4024404d8cda25e4178821e8043007405b80470042000c00080250036007423e810117f60c5c33685350c2e177c4b580a90132036c026804f01b2218a027c87910b21ea445488a704f2042c481404d8cda31640874021803a008405b4049824a20b2010c0030002011c012801b003a19b40a982f10042213402485370c2e177c2ed8106804319b431b8021020e14dc2ef8616809311f4317804919ee19b4027829514b20132027c62f11fe24dc37f87810cc62f441e0404d812e2042024c833105620bc44388308043049c21388a502f22042001c001008e006c17b800302ce007400d8047000202dc001c2f709d2054a000c04700360124010816f0bfe0004001880f181614d429b807f113100860248047004a006c00e8cf70002000c44a880f0cda0134057828d14b223fc37f88cd041a0082026ccf70002000c407866d003a225444c80b1009a058c06c8bd4809b215443a87a50bae1d0c518889a8093011c00d801d05ee01242748989038e19ac42e884d009e225c44e889b02f609e44a84049808e009400d801d009201343038a4b009e226444b889d0a3e0142027c023000217ec460404d808e006c5fa80210046225420f88968093011c17b801b003a19b44bc8ceb0475011e00d801d008e0124026804f0fe60224498404d8092011c00d801d01fa013402c80898cda302c23e86010202139a02cc0e505850136024801b003a03dc024802500360134298866b1a12242c18a884d1a2600044148dad1135013600e801b008e012402c86071722169421982ed04410126023801d00360124026893080a3158c13c8bde809f00042fd87fa809b19b402687e50566000404487f2809b181c5c8866d020a0bb43f987e70bfe0002024c0470036007407e80510cd6012402780ff0099013e024801b00a219ac023801d01fa01344bc82ed058501360248025003a10cc0278899112e05ec05e4049803601443358047003a0134024808981120502024c01d004a013c02482b3000203d444c404d8036011c605850700a2181c5c8866b003a03f4026810505da0004185889b1052013c42682711499014600e802500a2335409184391165048e21c827d02e60d2c12788ae80b321dc0118b3880a3011c00d801d0cda01444268059024605061f28bcb08fa0fd41d98b3c824710cc0be40598c0e2e4433682ed00b204161f28985179611f41fa82bd0766196a02cc21919aa20a444c81db1139014633680fd08a205040824047804a006c00e804700a2213402c814e8203179431986350405016605b80590132128a02cc12704fa05cc4a88bcc80a3053c02880f7016e18dc336847d11d22de42ab810100b22062080c52d04fa0d1438187050d961a7c5fb85a70b1206ac40b40518c6e0c5405b866d17f610cc32b8ccd0caa11dc2bb8362808f009400d801d008e21340918cf70002056c02887f50fe60554335859b093611f408086330c6a06145a84051824601440b9819307821bfc380894f11be35ac4528b1f115d064e40889b31025000e001880e830b0f5460f8a5280a3048c67b80010c5e05f423e8427114a204445381b30a4e01420bec097101d056e05b812319ee0004317866d02b61f943f987fd08fa05f40b584bb090a0064331417d951a2eb20adc123084e22946c5881082ab1fdc0bd8954824702dc16a8123167e1bfc2138bcd11fe2e3441541238fea1f9c59f80d90dfe23fc4f340f582e602f61388a4701e900860108001113901660d581ec808f011c02c80b7011318dc07e866d08fa23a408385df07d20f9c30b85390afa15d41d28aaf001600543b94059808e)))) (q (q (q (ReplayFast.packedGroup 6 0x5664a1876b0dd205f2037c32d00dd048e09e81b11185042609181078ed61d8c37489a7124206e42b18ac081ef015463f40d183ce0342012c19d0dc5008e0ea80230212231418a8107027a230c418815902420094458866f11820ca404481b4804b05dc0118109118a05640128107027a230c41880f70afa15fc46088b904f2258c42840f7821223140118159004a05bc61e80f707ce0c5431b829d058e28444e0865081ef04f446180c901ed05660118109118a18dc18a829d08f2120461e81590196030c0b0822d0e1905be0118109118a0c540838831027a230c2fc829d0aee15442ba88b9063a069c4604159804604244628c8f08fa22c409e88c302b20bd407b4159821223140118c8f08fa04f44618107106217e40228300821304243fd8271020e20c468a81090ff6041c418888510ca1ed42b8816f0ed61d8c477877102b105be09e88c302121fec08388310bf21cbc308415981b23512084c1d5027a230c011829d11b206c207ac88510ca1ed406bc80d0ec61dc43b588ef02dd008e00080d71092042446080f50046226a07ac43d0fba041c41880f5118a18340ca818b1171042621e81071062212407a88c50cde05642ab87dd03aa23a40648bc50211062e083883110a21dac47788ce82b321240c588b103aa041c41880f5118a18340ac81b5917206c40cac47d019224b406f83f707fa0404241870d0bda04dc61f894d0a7a15dc45b4159836a041c41880f5118a2614453815908521f720acc47d020e20c42fc892d07ee0ff42f6835d129a1fec29286110ec6269c0d784de828f18bc4ba41098c6a18cc61e40bd853604c431b8c7b061a02f40ca839a820f04f446185f3020e051c04b889b0186042408581d28213041c0a380971136030c09e88c301fa00442f987b7021222e446286230ada354c4734147820e0664458813d11861f740ac804d17f224b43fd847d028d056608387dd01d202fc175819911620a6c0858158820f041c0eac0471135041e09e88c3036a041a0e9c7fb12821c0c3b281cd95161842083c13d118617cc14d81cd0fba0bac1628bf91af61fec45c85250c221dac3b188ef020e2c044628c8f1091073609e843d1185066609e89d28317126c06b41478332231209ac60f008a126c1a0816d02ea188c30788850f6a04d43b7894f14ee198412486870e561d342c9838f084a124209ac16d0c46221443287b50c4e190c32083ab015503d644288650f6a04d4314831f052a03d209ac629063e0a542fc8611028e1de4321818b0dda23fc35186ff0269062e31485f90c22051c3bc86410c860eac18f8295059e073437f86f5060e0c14221824b0316150c36e86bf0a5e07820e6c31f052a17e416886290c82190c1d58af1068e052431380aa828f0c7c14a85f911de1bcc37d8af1068e0b3c1828147048e02040fa890d079d06f64c280a907ca1b8430087b702020de409b88c1037a20c421e87dd0192205c0d9876b0dd223c20dec3e50c162ee45068d18836b03240d8c43d0fb9069e13c891e81af17cc458804501ed012e0d387fb056618840d888490c7618e40d6804b01ae141c29988e70ace230206bc5e309de035c2ab88c113ea23940d941b183620dac15985e50bc6278c308850707ea0ed427741b1836223043108b83036718342948cfc83630a3c0d387fb0a66178c3db81b109de13c40ce81c1055e00bc34687751372116421e892d0fb906c631085e50aae152c3208c3d0ef2113c37483c5122d069e0f88a8b034d06b631d86391879069e159863d034e18443b187710ed61ba4310864308b206ac15782b7051e02a442487a308e2226a0d3c8c51172069c29282b30c42239a0d3c8b90ada2312083c771134e06bc0834199917214940cc856d035e332c4de8a20833322e4292877503271d944fe41918652224a0c2c8e50c9105f629582b30356159c15785d111cd05ee1b681cb0e5213d20bcc2b3138905be111879f02ce0c9c09341679892189c3cf897307c20df20b1c3a5002a002c009835506b20fd20afc58b03ae14120adc33103f9012e31c804a82b30b1408b81190396060402d4155856e0abc05485d5127d02ce31180010be61d843b58763129e23bc3b88a770cc20d144fa859f0165054e2918000829f10c408087d48283011c3ea413d8c1a0002093c627068a0d1c0b683e082170a6c17489d882130fa4085847d0211048e159851d0c21048631b8656823f148439a876510f61842087c47d07e9042e2118866820f15b4510410582b2046207fc03d14e103e60e581c306b1006e138801a81ef10ec3ee40f58ec21dac3b186f511de1dc448e40e5831a064416f40dd8302011206dc5f706ea145c28140d9864a09a41a240d7987e035a068c1c1042103360dc8788817b0a8c187849f01f2121a05cc57d168902de5bb870b0aea22ea058c3a500260e0a057c4550dd5026e0e582c6813315c43244097886a000203fcb5d0c46224203ec95909e101e63b0894f16b901463cc867c809b011c3ea805100fe226400088550f4a21d42f9804d101e06e403c876b00f901e647786e9068a0d1c0cc82691a79013644c804d0fe62b2c18a884100f220a414a862f011200042f985230c221d843b587630dea02e447789a713e20d14045c233046a1e2203cc7f300020d5c03c4089800217cc28e813c809b2264026800080ff) (ReplayFast.packedGroup 6 0x2bc408386fe805717cc31b86210bce0b04325804710820c8c58086ff129e198c24281de802b18d4319807e801718d431985e3187e065401586330c6a30fc0058013002a00fa015c4810201002e31a86330bca00ac005848107f5065627a857f00ff004c00a800b007d01e60e389d6804306540108079101500860fd8001004214bc3f74021804200042f9807f1122082c06482f501ea10120fdc0010be600840fd89fc841b0f9412b4203835a069c0ef41fb8ec2253c03f408d83c202340ef40218002065410180230042202c0fd820b887a1f42103c4370001080e43c8425000107f60c9875283f703240c8810281ff17fc07f40e38662038a0fbc14b071907d601b8d5682bf14540af41a18bf606820a3c5ff028d07ce24d8678808b12fc02241ed897201120f1c4bd0089078625d804483bf12dc02241dd898201120c0c181008905fe0bf804483b7124c02241d588ee01120e9c4b50089071623a8044837b12c402241b5895a01120d9c495008906c62558044835b0f5402241a788f601120cbc47f0089064623e8044831719bc022415b8cde056a03cc023004300040c585cd056600844448079132900860d3802103221fba010c18b098a22042ea84c3032e257c010876a834f0acc03f87810eca065a0ccc7610c21062e15981970ec2241c28b818a832f0acc2504195808e21d20c8c51905661ac40c88761120e062a0c8c5d50d621f4c3b5418b87760efc27f417d84f222720adc15b000102861758d70813b182c04e80a105ce0dcc208401180222f4a007c28d0566184447081790ec21dac47f88ef001e0b420b1c62311cd0266239809880e7133c03940c58566188c53b866101de2a7c4fa843f07560e42022c0450001026e062809a80cf0bac14d8066808b215c01185f500890586267867482b70acc022885682ab1dac3b186e9134e055209bc32102da0d1a09ac24d047d048e55e899480bf03b4028400f801e017a089c0c90205043e15482ab002d03e60dc85ae800b001407c4107800a056a017c005005d03fe00281fc81eb001464840d7800a1dca05dc00518ed02e60028bb8815f0014141407b800a191203bc00506a901ce002835a80e300141ac406f800a214a028c00500f5012e3b587630dd21dc452088f10f9e06dc0568050807f00140348755072a0e7c1d08031008a00fc0254069887a000202cc315024100fe24d871f02c500f62058410807700143aa835506b210d4435810f0ecd00c62f98000800b0014000400f82920d1a006c28d02f100160078005087a0162002c005007e17e40068069017200ec01e8005001a032408a816b00d211743c6400d807e17e43cd87a100621e4400681910c21003628b87b6800b003c002800d08621d9a034c0c905ea03fa01fc79500e601a4181803f00e20cf45f286090f7e003c00680050046182c03b86b100de21ba03bc79500e601a41818071067a2f9400783230ed623bc03b879105d625ec02c407780d20106191862f0ec21dac37488ef0dea0a3c089403f80d20c0c3ca807300e200fc0078005007a003419e82e705361e44025800f001a0014000819700821e6c3d08031007a258443782ef017501be177878c80d31e54039807100d227cc03780af007a003c039807100d2010403b8059012e25844c94077807a00fc00080770f361e8401880d6815f00f401f800100ee1e6c3d08031015e035e5e082ef0f2202ee3c68aff0be602e65448610815f02bc000406f8f2a1824305806e815f003c002800d10dd01be3d584250f7d012e0238766804b14442244023804621240ea83230171008e011806f063607540008023102e01bc46280f510620a34012864f1171009601280f51062035c01188170176048c0cc88b100de23143db804b020e24b415484cf061a0c3c0c78227015e249c25d81350971035e011881700de2314159888510ca1ed406b88c081eb008c40b860d004a02ec0918199116201bc46287b7054603d40258107061a0c3c49684cf031e089c0578927097612e433981358b6e16c427840f580de23140118817117206e42b68d510439009605d8123033222c43db845908f611d40d68c3d0002009441882a3061a08ac1168553124e01bc4628023102e048c159888510ca1ed454f87790eea23543b287fb0c22039c2838d51141e1c32012c06f118a008c40b8199116211ec23a8c3d08b20a343d788b9026a03d44608533004a023a07ac023102e01bc46282b301e904d601188170ff606ac54588e081770c7405cc023102e01bc46282b3110a21943da8001038a02cc05c86110e02141c3b889af153e27d445c80bb08b2155c08384690ff5041e09180df125a1c3205cc023102e01bc462886501660acc3088123068e04d41a2406f833222c4011881700021834037866f118202e445c88d3020e33f205cc1991162075423e8137000101be0ea8001033222c423e8023102e221443287b50172230403788b9026f06f421288a680df0224195806e817305840cc88b10c6e23a423e80b9026e15d461e817787ce0f420b0c1610046205c0008849033222c4159866f118205be191824282c3008c0cc88b102c20c5c0ea847d0cb505860b088c10002212419188cd0e061d940d941618046205c424819911620acc2ba85790afa30f445c847713f606e436f894f0c5e0c8c5d68bd10cc5)) (q (ReplayFast.packedGroup 6 0xbc52d40d18566184402088430ed61ba44778761129e04cc42c87a905de04a44dd834704ce09e413b8269065a006c0d488a50a660342094c18702d604a405482b1056e174414981b719020a12094c2ef023a04a402b80508253079c15282ef1946089c2ee85df033607041b4408585de02144d5831d068e05ac08d811700ae02a448b81291085021638c80db010904ce02388948253275419d8050814f0a9c4ea812900a2029c19d85df05c104a609489d500a104965fc804c810727f43b4869f0ed623bc3b0894f0b1217d4466827906560cb42d589bb0b4e0ea4041855b046a356a088c2ef054a079c0e08ac301a2095405780ed05ba0cec0478230821f12640f640db8182031c38c404b9142031c3ab401b852e011c44e843d0fbe036c419804b051e006c464819107ca18043058103177a03c437080a918ca103c0bc88d303b6002c68c40db80960c7c06d81250fbd036e023889d003623240c8817f00960a3c18f8ae10ffa1ee443481330a0e011c44e82b3015205c448b86df0d1a23fc38182cf068a073c13381110382234a025c047113a006c464819110d21ee442580db00960a341948425024a2b8400788a90fbe1ff428388d3020611a40b8404b808e227441984251152358c02540db8036232431b8047113a064409a88bb016e0f9c24183f50dc202a4272810f0bde069c15988690f720b2c011860b0a2e22a430881790ec21dac2e885d505220a4c483894f0dd208cc64080db056e06dc0fa41358aae006c4648047113a064415984d50372055446986108037006c025c43d0fbd006e159804b0ffa14bc308801b0ed5012e023889d026a012c06f892d043a005c05481a5034f20cc14680ad02f1069617782a503ce02d414b404b808e22740d381c516ea012c4198d63052d012e29f88690f72012c056c5170045012e14682b30c2223840bc8763009606dc0d280ad0ee215c4313823c843b011c44e817f82060a5a09cc18102fe014209ac8bb11a60872038c3e900e1006e35386e911de21a43dc87fd00362b5460781ab10e61be409c813504490a5e21288a88517025c0264171818205c2142c67d04490a0e0c8892c84eb0ca405942578ec2253c47f80010c4600c419486130cc202cc27c800e843b15b40dc821c842b0acc533403d8bda0a8401e41ef82b607ca061c0070186326a07bc31f052a29ba033c1c7011d00260e382f50012015407b8067042a0a040f7407985ea01e209bc1910ca503fe07f802282670c7c00740ff82fa203c159870901fe05f44078841056604cc34688df0eea1d8c30885070a16226457e8841026e05f43d28855062e273445089b90c4e11cc055413382fa203c14787a510aa27e448b801f015a0c8c1a381330c5e0c1c351877f1902321411240ff82fa203c42082b301fe227211cc6110ed623bc0f1834482fb095c0be8239114222742b380010046144461742398472002c1418315050a09d432b428384ae05f444e802315f6210213ac57704e909ee357827a84ff0c7c6d6427b93461d743b342578472000413d80230bf61e9442a83790a2e09fc3f9828304ae210414282379142188c0b189fd0ae21d843b58763129e23bc3b88c81046d0a1600583150ca9095e000862f04ae2c0424286ff11fe365c414842515622252141cb7b000109fe000823904f6071c29984f7011e13c412d85eb075e0dbc4a58b7a84f7000401185fb0472155c2bc8a5f114109d60ea819706c508e609e826f113d06ee0dd836509b5012630688450842012208fc51d023e18420d7c51d13fa047e08f876b0ec61d4c36789a70ac606bc13a82388093012444a4273806229da137c43d0099098e0058b7884c3000429780310f4a215412fc80f04bb08cc698425780620c8c49d4249913a27a432a8657199a15d4124412382462bba128c4291129093e1228aac849b07540cb807e849707ec070424983aa0d8a122c2330ed5090e0478c9683c70d340a585670ec61da43b8869f0b4e094c0b3402b8cfa07aa010c06d0b3216fa005c02b001600840f18241832a071c02387f283c700c4000800b0c6e011c420852f16cd0656023880e804318cc31a807f074e00ac00586370c42078c018819d032a0a3c19189f9008e1b7c34688550dea253c3818305060e198c3308345088a151c13c8b98801f0084007404b8042012a0b3c02102cd049e010812681c30084070423d804223aa11dc021189906a601081a88157008405542378042351211ac02109d508ce01088d4844b008469e4221804230aa10fc02116590866010897284230084340420b80421c5a0fdc0210d0d07ae010868483c70004018802b033a002c31b819513f2237c3b184a0832b011c420416f831a07aa0a3c1ad03b900ae0008147001600ac31b8047101e210457b87f2829f23e455641478bc6257c00585f30c6e011c420816f113903fe0918b4e8057002c2f3802b058a03fc17a810081ff179c01582c5002a178c2bf84f50762267c32583af001618d431b810105d603fc02388410fe620a458086ff129e078c242814681ff011c42087f310522c0419186ff01fe05fc24c81de8203011c5bd402b8056178c0058637008e21043f9895f004622740be8afa8057011c00a85e30afe13d41d8800b075e00ac15e865b0c6e002c42085f3087a10dc0a7842513d20bac44a827d1052) (ReplayFast.packedGroup 6 0x1f9c07d87e9062a20042fc878b0fd60ca400e81cc8247189c11d857102c5041e08380fb0fd20a7402387f301920bac6b8812081f703ec090c4250fe903ee02387f301f620040c88113020f10f43e240fb8606132207cc6fd058900763b5876311de1dc400e406b8dda23fc3b886ff0039017e111879f02ce0c9c093403b83aa00ea02bc139023a045c02b805e80b7016c03580fa81ef09e411c40f3819201a40a140e18ed623bc56a82710a56078a06ec26b0ded034e1fa86e106e20e5c0d68203183a077203ec0d300f90356020882a81a71fac0ec88208173005c3fe408f8a66023a00dc0690ea9005e069801b1032005c14e80b911b2227205cc13d0ef5006e09e801b118d025e0e3807a802f04f4463801b1032212c06e85f30646005c3ef809702e625ec44e86ff01720ba441980f701a902e64d28957027e02e200bc2f512ce005a06ec13d118e006c40c884b01c20bd417487df01ba20ca070c16901c2034e06987de81c304f4463801b1032032407a83f703220c6206ec31f027a231c2fc817312f603dc37f80d5820e22a2069c13d087a231a00bc9a51346005a05cc1bf059102ce26881e50452066a04ec2450d610036054800c80cf1624033407d869e0d4c28140678652019c28c88db120e04a2033c5190bf223fc0cc4059853e2a4a01dc1db03c100c6299807c805b1d844a7862319020cac059401d81b20d1c0b680e0802300040a080310fba00743ef802d00b21f1c0ad8207032203743ed803b0a1605ac308876b11de0f043e586370242004407c4059828200b40c8802d003a1f7c3ee8001028200c40c5805904c61f2c3ed83230a1600ec0b5876c807707740d6820d10b500b63f187dd005a1f14311803b148a1f6a01dc0010fc61f7401687c50a3200c430887630ee21d844a7862302822a7c22c803b06da0dac42d837907ca034c3e480b90c1624bc24281db0cc6172c19180d50f9500ee300885a805b1f8c00e87df0282000401687db00761f2404e885b07ca182c1fc806702860ba40b289a480cf00043f18623005a1f6c00e87df028200ec3e4809d10b618042998a010f8e019c2bd81c50b950276299836d06d6216c1bc860b125e25840ed80f30b961d540e0808e80cf14cc42d84f718260fe4300819d01521164559403b803a1f7c01687db0282000431187dd00621e1c3e6832900761f1c28b800e807714cc0e380670076155c28b88e6807722dc27884f7136e050c61f89d110b60de4226402d8ada00043ee850b19d900763ee8589000200741c987e2803b00043ee8511003a1f2c1918b0903261e0200ec7dd003a1f6c016831507461f1a016c7dd0002050413c863702ee155c288858902450076000814104f200743ee85110b1200ec3e4809d005a048e0fe85a6813b0a8c0c886370a2205dc5a085570afe2ff403f831d061e216c1bc84550401007600087dd0a2216240a086210c461f8c4fe87690d3e00743ed82790b4e155c0168176803b00043ee851113fa1da434f801c807700040188329024500b60008437001600462ab8141026e062c3ef80010fba14440a0819100621e1c3e6855b0ad209e457d87cb062a1f1c04189fd0fae1d843b581030c020f94483894f11de1ba40548011005a05fc50482b100760c743e485d5013905fe00085110b1200c43c387cd0cc2199431682110e4e020c3b6816d092105de0c8865882e30214401416f803620620b4c047113903be32687d681c30d1413b80ef03f6189c0708777041505560ba821882a31e3c09e881b100e055428b8151029b1d8c3b8876b11de1d844a785f90652188c0b1827314122a7c1a3814d0ae210fc055415582a2201c13a4151827a206c2fc813d103602b430841358a462052094c7610c61049614a833113e1046e212811a802b005409b411b808e13142fa852302521d843b58763120e23bc37489a70072303c08d89bb0eda09dc21e8124817b0c5405e412586f204d42fa8329024a087c102832302a2046209ac31d0596049409980410faa1f5c30583e5026a1f1c10f81518372260a09ac2e9053628cc0a1893282671fd43e28bbd0fe504a62fa8610824b1fac41080410f99046e29181ba823320dc3f387c90db2207a029c25300a5042e08b8cb7023103ee1f483e501f503c61928d7881a723fc0ec832903460b3424280d300dd03b606483fc81cf001416340dd82b6098a06dc59103ae0cac640865d0cc9034623c863502ed004e2bf8577002500be1418191005e0ff2053c2eb053635c2043c2eb053635ba013c00101da01d4175829b0062009c0438023058a0b04064804710aa1e943f9852f014e0c5411b40a7808e05f40688840804f0cec175829b004e032405382c1008e05f43f98841004603465838047063210dc4f440a781fa032402682bf008e09ea013c2eb0536009a043c16f05b902160008055884a010602a804101e20bbc0428d5d016a07a4043805102d20de4558408780ae060408d40858082015430580f105de054412c818105b2238a02ac0410c1603c417784130bda357420781510366060464f404181fa010440881250216032409940418002008c28b82b30c220104421813305de015407480c101ce046404380a680ab0acc308804110861dac37488ef02660bbc04280ed01a21c6406d8055023a05ac06e89bb00a2099c0f48ca3041e))) (q (q (ReplayFast.packedGroup 6 0xc8c18e800105d2008c05e8847023605cc212804e8077211c08f884a806f00042f988bf006e00ec40086110ed623bc02680010be6047c014c8c9008600a2026c0010be600dc01d86110ed623bc40089410fc5010e1758d47106d00ee01b8001117e17cc308876b11de00ec50480010be618443b4869f03e221f44dd80230d1623240148042807722fc000803b00460d0408d403b800217cc01b86110ec6269c3b0894f0dea23fc0f888bf0f82049c01d808100c20bd40648bf9106e016402881eb0d820194427829d00990196092808b01c5018601b803b008705cc3f1403b800217cc3b640378002148c45f400f8652003a018c8710f8217cc297825c8053000c003859b0192018c01488bf0062019401d8061038600da014c003027a232c00380c909aa00a41f489d707f20d740ce8003027a232c0218022805322fc00380c90be601ac2f6829b053a0a7c1fc848b0eae00a408e816b0a461db2035c8bf019225341628801033a149430882710ed626ec367816b147501860018007019204f4465809710021094001813d119607c44568061036a001c29785f310e21f04035825d103901ae1f280c9023a045c1fc8d1f01d600a403b81c300c901860018801027a232c456852f01fa01bc2d488371ab21dac318403d807a16ec0de85bc807b000c1da806101222df42a685490a96166c01888bf0002155c03d803d039e008c2f985230c221d8c4d38761120e1314575837b09ad00f62f980030a4618443b189a700460de426289f709ae06741ae8425019a22b440e83e507f201ac06480f3007a066a048c0010aae1164311863f0eea1d9405689fc811b0614308407f811a20ba03dc431114101ae14d8a7a80cb032403d4061838a001a02ec09d0001016619b8bc280af13440e840518bfe07da026c0f5126501261778056808f17b407340098a66002201ec5e10079010e2fa8732807f14cc088403b819605ea01bc071017500c626a8030806b04d407d402d8a5e00ea015c5df1819008601a8037042a1e4a003c047000d007e2fa85191b19006e28e8108800f01a400380ad0001006619480150ef21e140358623000217cc1948661051a1e7407884f90189005619488ef0dd21bcc504834711e229043d3879d0102025400f8149048e062401540078002001c42a87a5002a01fc41440158022005400085f3000e188c47386110ec61dc432183ab0ec2253c42a802d0f4a09c42af82770fe60104552812304e5005600080070be618443b588ef068a0cb44dd862311ce1d8c3b886430756215401687a50abe189c0aa40138652188c00085f31412345437f859d14c9001e00088550f4a228400387f3000605a4009880f00d2004400a8829065214a400740158002010401185110105004e00088a1000e1fcc00c8841062a2b2c08040079142006442086370002001c44c8261062a004c0d7824880270004003843b0099001e01080010be621543d2825f114200644208315053a001c00d8013002a016401f401b84f60b0435781cb003500560248169000e0054414801305d6033a00ac27d0002053c5044013914200644208001062a0a7404d8b7a800f228400c884102fa000430680490126001c0b4827d062a00840f88637050e04b40098659049a065c0d881d3037a13340328043017e027c0088051033a005442e87ad0601010e049827d0032210414e88a1062a008400082c7198a067402880a3014a2f8402182eb0c16004421480ee808709f4010800103e2183441483011412045438180431ad1014614e83150c6e215463d8311063a086c1158ad50e021c0c36b86cb047e07fc0fc805d00c2010c0488051028a0cec11088288093000c45040198002006421d80010c1a0c0c07f88a1003207bc40781f30022013402487f3048219d403c82f502c217ac6a7876680930044000860d060603fc450801903de203c0f880b710520bac013829b084222540248abb016902de13f802280332284000860d060603fc4f4832300320004306830301fe27a45a78022815f0acc314828f16b502360468003062622ea046c8bf00421ec4430807f829a27f2031c3e7038a0fda01dc13d0a4e22f2018c0b705a62322010c52f0001005621a8250800700540c5800303aa098c06840038062062c00a81d504c60084026828b0006203a018c18b002a075413180d1007600c4000818b002a0754131828b04a100ee0c5801503aa098c068804c806300540ed83eb0c1600c45488010806303f400a81d503b618d41f584570042062c32b83170256078404681828043062c00a81d504c600c40ea81db0c6a0fac22b83970076195c0ab80c3004100c601880fd10b60002018c18b002a0754131801100620f9c08980d28063062c00a81d504c6013200ac0230002062c00a8263032209340318047032a1e9442a809d00621fca031c0150316098c0c8804702f90086145817c802b062c00a807f049a15f432d8127026e018c00a807f0afa062c09e8127026e17940d6825b0a7609340578113004102be0c580d2804306b42be824d0316051c0ef815d015e00840c1401583160e642ba8015024f09bc000410785162262018c5750732133401840c3862a030c09740ff81fe227a07dc13d103502ae40181511039026607d8000803b1dac3b1801d11de1dc4193834d0c4e026405540fb820e) (ReplayFast.packedGroup 6 0x1b3c01583f70066021c03e80f6801b008c026800b0012000c28880c90bea02643c587eb008e0fdc0c880f71001002602680c90069000e026800b0192018c09e800903e200340018283032201ac03d89d10a7a0102006c04d0046002400586b10ed623bc014804d00461ac43b588ef160209c428c81f100160324031802f068a03b4015892d00ee084c1fb80d7065233b40378087000a207c2ab8056801301a4011804d001603242fa83ef0012024401680990f161fac5458611008e1dac3b183f711de1dc400e80d91916189c0b681750495002e01185f5001602a40078519001a00440bc8a810baa1d8448380390b12290c02e4011804600440c8878f100e003400785190bea2a043b08769003e241c4a7869f02d605b40ba802304fa162406d85ab0b4e0f241d481ed046a2d32008c00f007a0036026800f02de000c1bc8011001a00dc41b8bbd00e500360118011001e1464006800a802301341bc808f02a2200c5de808a801f008c008800b0152003c001816f11161dac37482b711de14442fa81790baa1d84483803904f223340db89bb00a60894404834f03410046007801b000605bc13c8023000605bc5f3888a801f0134011800b001e1444445876b0ec623bc3b88011001a004c02788008027008c00580a9001e222c3b588ef0ec61dc40128011900e1e3c40e805f0035003e034800b07de0de400a800f15160034028400f809a008c0b7800b01820fbc00887c110e2012c01f8517001e20da008c04d0046005c00580c1018e004405485f50a2e18440bc876b0ba21ba422482b70aae0674020400b809a04f4031801303e2006400580030506064403b810307fa0fdc5f489d1004214f406b804300de177c01d8041031e06342aa859704ca01b403a80e505ce0f5c086810e8033008c009851903e217d4018827d15021d843b58769120e23bc37486cf0d3e00cc00c868913760d140a58055009221c437c81eb04da057c1c080dc80930124011405580461464017881c807b008c0f885f515021dac3678033100e038440e40318026006401e80310046004c024c519005d00f601180130a3200bc04740198026040c00c8073006f008c0d58519006d008609e82ff00b50066081808a8027004c0c881030242008c026819100c60ff4037800302de0fdc2ef8be900760a0c03b80d70a2217d402c80b30092165c555822d04f2122c0cf40138046006428880130fca20043c580648027013400c8021007a004c027c055106d004e01185110bea004a01ec04d0206109406a40218046006428885f50c221d8447f82cb002a008401e8871001d00f601180190a2217d4308876b0dd20054520819d0ec21d8c3b88c530046013447f82cb00420a3403185f5125a01dc1fe8be901ae01bc059813904120a240278088803301a41f78379007a200400c80518fce109409940198fd61e2c00c87e4807b008c026816f00c6005c030819d00b2014400a807107ee0fe422c806f00f2145c03f883700920a042ca803c80ff008c2fa86110ed61d8c3748771157101e601182cb051a290436f88ff00421b8c4388517001d016e026892d0206016a030c16f002e018c042807f00de2eca01ac2f50101006e02681710fc9002602680b900f2002401a801705ea0044041801b00c1005602680150fc9009601185110ace00940bc404582d60112048c0b900062002047c81d00062062012c5d10049011e1f48046810f23d404380e9000900ee005803a80b701dc1fb810500b6042a045c4251021019615981590fd603da027c0af107100ee02780650161005e01d8016811314a407b4073884a22b2026c04d000100460398010810b023c008408381f20042040c097002100fe01f8010808f011c008400b80160042004c009002101fe121801080f301e4008407b95060042002c005002101de06f801080df30fc008406b96ee0042032c57700210186279801080b30704008405183920042027c57f0021010e1b58010808313c4008403b8a66004201ac1c7002100be2f980138c2223946294011802600440008523045e004a016c7f30f8a026410b87e680370a7c03b4015810a02aa009c015002601a400080550fb5005601a881510c21ec43fc802d0035004e417802f117e00d440a82b310c21ec400082570c22005400c80130ef2161a01bc271056618444dd876b0ec61ba43b8887302762ae200cc0010032003a01ac001020e00ec22c8191117e00dc2f98a9f0ef21dd447787650c2200d406482f517f203d441783690652282c08e4037887a1f6a01ac52f0ff100be31e8011805e004445f881d00d21f8c00087c110e2054c007883700360214400401b800217cc12e4011805e000c000816f003600d440a80010be618443b588ef04f206bc4dd8a090fca05cc40180850021006e000800302de006c000800311a61ec4430800f105e21843d88001049e1fe40348011000201040418022805f00bc01b8043000217cc0938ad50e061d946d3807f087a013c212829b002202844524043824e000400181910172022401dc43d0022109408988a4805f00dc09380010c1a0c74021803b091618dc18a829d061a013c64782c70602063c017403b863a000401d8131009900ee19180010be61fa4001803a809f0004064804d887a0042021c1f106460ca401b82ad0002010c21e81188087)) (q (ReplayFast.packedGroup 2 0x32403180030b3600240068283032200ac1fb8be913a214f4002803b00810036011800d0d62008c02687690d3e1dac477800f0006003413e800b001214442cd80c900c604f403385890ce620dc2d58027014e0f2424c8045181d003e0268023001600240018511019217d43088567011a1d843b58459120e) (ReplayFast.packedGroup 0 0xe0004026813d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h36 h44 h58 h63 h64 h100 h115 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3997,(R u1 Z5 1),(R u1 Z5 1)⟩,Z997,(R u44 Z2175 44),(R u57 Z3013 57)⟩,⟨⟨(R u7 Z342 7),Z4120,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1215,Z2372,Z3324⟩,⟨(R u44 Z559 44),(R Z1445 u96 96),Z2616,Z3615⟩,⟨Z802,(R u36 Z1825 36),(R Z2802 u86 86),Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u22 Z1032 22),(R u44 Z2229 44),Z3105⟩,⟨⟨(R u65 Z421 65),Z4138,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1271 121),Z2444,Z3390⟩,⟨(R u14 Z602 14),(R u32 Z1556 32),Z2660,Z3716⟩,⟨Z866,(R u101 Z1899 101),Z2869,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4056,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R u22 Z1098 22) u30 30),(R u37 Z2281 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z470,(R Z4158 u115 115),Z470,Z470⟩,(R Z1336 u122 122),(R Z2487 u108 108),Z3501⟩,⟨(R (R u14 Z677 14) u30 30),(R u32 Z1614 32),(R u37 Z2703 37),Z3789⟩,⟨Z894,(R u101 (R u71 Z1988 71) 101),Z2910,Z3935⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z4091,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u71 Z1172 71),(R u14 Z2336 14),(R (R u63 Z3233 63) u64 64)⟩,⟨Z515,Z1390,Z2568,Z3564⟩,⟨(R u71 Z745 71),(R u36 Z1726 36),Z2764,Z3858⟩,⟨Z940,(R u57 Z2076 57),(R u121 Z2938 121),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4021,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,Z2196,(R u121 Z3029 121)⟩,⟨⟨(R u71 Z366 71),Z4124,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1234 u86 86) u96 96),(R u63 Z2388 63),Z3330⟩,⟨Z574,Z1475,Z2648,Z3619⟩,⟨(R u1 Z814 1),(R u36 Z1841 36),(R u63 Z2811 63),Z3896⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1062,(R u44 Z2233 44),(R u57 Z3112 57)⟩,⟨⟨Z440,Z4143,Z440,Z440⟩,(R u121 Z1279 121),Z2463,Z3424⟩,⟨Z637,(R u63 (R u32 Z1560 32) 63),(R u36 Z2664 36),Z3756⟩,⟨Z873,(R u37 Z1908 37),(R Z2883 u64 64),Z3923⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4060 u115 115),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u7 Z1139 7),Z2299,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z482,Z4163,Z482,Z482⟩,(R Z1340 u122 122),(R u57 Z2497 57),Z3509⟩,⟨(R u7 Z710 7),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u101 Z2732 101),Z3823⟩,⟨Z906,Z2011,(R u57 Z2921 57),Z3943⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4095,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u32 (R u22 Z1184 22) 32),(R u14 Z2344 14),(R u63 Z3237 63)⟩,⟨Z522,Z1422,Z2580,Z3570⟩,⟨(R u71 Z751 71),Z1730,(R u22 Z2769 22),Z3862⟩,⟨Z948,(R u121 Z2100 121),(R u121 Z2942 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1018,(R Z2220 u108 108),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨Z386,Z4128,Z386,Z386⟩,(R u57 Z1244 57),Z2404,Z3337⟩,⟨Z586,Z1498,Z2652,Z3663⟩,⟨(R u65 Z845 65),(R u37 (R Z1888 u5 5) 37),(R u63 Z2824 63),Z3904⟩⟩,⟨⟨⟨Z88,(R Z4045 u115 115),Z88,Z88⟩,(R (R Z1073 u69 69) u86 86),(R u44 (R u36 Z2237 36) 44),(R u57 Z3124 57)⟩,⟨⟨(R u14 Z452 14),(R Z4148 u115 115),(R u14 Z452 14),(R u14 Z452 14)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2475,Z3433⟩,⟨(R (R Z647 u69 69) u78 78),(R u63 Z1566 63),Z2684,Z3775⟩,⟨Z878,(R u101 Z1936 101),Z2899,Z3927⟩⟩,⟨⟨⟨Z162,Z4082,Z162,Z162⟩,(R u7 Z1148 7),(R u101 Z2311 101),Z3204⟩,⟨(R Z491 u78 78),(R Z1364 u28 28),(R u121 Z2532 121),Z3519⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1677 1) 37),(R u101 Z2740 101),Z3827⟩,⟨Z919,(R u36 Z2028 36),(R u57 Z2925 57),Z3949⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4099,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u32 (R u22 Z1193 22) 32),(R u14 Z2348 14),Z3307⟩,⟨Z529,Z1429,(R Z2589 u122 122),Z3577⟩,⟨(R u32 Z768 32),(R Z1761 u100 100),(R u22 Z2773 22),Z3874⟩,⟨Z970,(R u44 Z2130 44),Z2999,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1022,(R u44 (R u36 Z2225 36) 44),(R Z3100 u122 122)⟩,⟨⟨(R u1 Z398 1),Z4134,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1251 57),(R Z2434 u127 127),Z3384⟩,⟨(R Z596 u108 108),(R (R (R Z1550 u78 78) u86 86) u96 96),Z2656,Z3675⟩,⟨(R u65 Z854 65),(R u101 Z1892 101),(R (R Z2858 u115 115) u127 127),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4051,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u22 Z1088 22),(R u44 (R u36 Z2241 36) 44),(R u121 Z3149 121)⟩,⟨⟨(R u14 Z458 14),(R Z4153 u115 115),(R u14 Z458 14),(R u14 Z458 14)⟩,Z1320,(R Z2483 u108 108),Z3446⟩,⟨(R u14 Z663 14),Z1590,(R (R Z2696 u100 100) u115 115),Z3783⟩,⟨(R u22 Z882 22),(R u37 (R u7 Z1962 7) 37),Z2906,Z3931⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4087,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1163 71),Z2329,(R Z3209 u122 122)⟩,⟨Z503,Z1378,(R Z2563 u58 58),Z3530⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1703 65) 101),Z2755,Z3832⟩,⟨Z926,Z2064,(R (R u57 Z2929 57) u58 58),Z3953⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4116,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u32 (R u22 Z1197 22) 32),Z2361,(R (R Z3315 u96 96) u127 127)⟩,⟨Z541,Z1436,Z2601,Z3593⟩,⟨(R u32 Z775 32),(R (R Z1814 u100 100) u115 115),Z2790,Z3879⟩,⟨(R Z992 u28 28),(R (R Z2167 u108 108) u122 122),(R u57 Z3003 57),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4017,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,(R u44 Z2177 44),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z343 7),Z4121,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1227,(R Z2379 u78 78),Z3326⟩,⟨(R u44 Z561 44),Z1447,Z2618,Z3616⟩,⟨(R (R Z805 u78 78) u96 96),(R u44 (R u36 Z1829 36) 44),(R Z2804 u86 86),Z3884⟩⟩,⟨⟨⟨Z61,Z4037,Z61,Z61⟩,Z1038,(R u44 Z2230 44),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u65 Z424 65),Z4140,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1274 121),(R u44 Z2446 44),Z3395⟩,⟨(R u14 Z605 14),(R u63 (R u32 Z1557 32) 63),(R u36 Z2661 36),Z3719⟩,⟨Z868,(R u101 Z1901 101),Z2872,Z3920⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,(R (R u22 Z1100 22) u30 30),(R u37 Z2285 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z476,(R Z4159 u115 115),Z476,Z476⟩,(R Z1337 u122 122),Z2488,Z3505⟩,⟨(R (R u14 Z678 14) u30 30),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u37 Z2710 37),Z3792⟩,⟨Z899,(R u101 (R u71 Z1997 71) 101),Z2911,Z3936⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z4092,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u71 Z1174 71),(R u14 Z2339 14),(R (R u63 Z3234 63) u64 64)⟩,⟨Z518,Z1391,Z2570,Z3566⟩,⟨(R u71 Z746 71),(R u36 Z1727 36),(R u22 Z2766 22),Z3859⟩,⟨Z943,(R u57 Z2080 57),(R u121 Z2939 121),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4023,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1005,(R Z2217 u108 108),(R u121 Z3041 121)⟩,⟨⟨(R u71 Z368 71),Z4125,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1235,(R u63 Z2392 63),Z3331⟩,⟨Z575,Z1494,Z2649,Z3620⟩,⟨(R u1 Z823 1),(R u37 Z1875 37),Z2813,Z3899⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4042,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1064,(R u44 (R u36 Z2234 36) 44),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z443,Z4144,Z443,Z443⟩,(R u121 Z1280 121),Z2464,Z3425⟩,⟨Z641,(R u63 (R u32 Z1562 32) 63),Z2665,Z3757⟩,⟨(R u22 Z875 22),(R u37 Z1913 37),(R Z2884 u64 64),Z3924⟩⟩,⟨⟨⟨Z158,Z4061,Z158,Z158⟩,(R u7 Z1141 7),(R u101 Z2304 101),Z3188⟩,⟨⟨Z486,Z4165,Z486,Z486⟩,Z1341,(R u57 Z2499 57),Z3510⟩,⟨(R u7 Z713 7),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u101 Z2734 101),Z3824⟩,⟨Z910,(R u36 Z2023 36),(R u57 Z2922 57),Z3944⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4096,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u32 Z1187 32),(R u14 Z2345 14),Z3301⟩,⟨Z523,Z1423,Z2583,Z3572⟩,⟨Z758,Z1755,Z2770,Z3864⟩,⟨(R Z966 u115 115),(R u121 Z2102 121),(R u121 Z2943 121),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R Z2221 u108 108),Z3085⟩,⟨⟨Z387,Z4129,Z387,Z387⟩,(R u57 Z1245 57),Z2409,Z3339⟩,⟨Z593,Z1499,(R u36 Z2653 36),Z3665⟩,⟨(R u65 Z847 65),(R u101 Z1889 101),Z2829,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4046,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u22 Z1077 22),(R u44 (R u36 Z2238 36) 44),(R u121 Z3136 121)⟩,⟨⟨Z454,Z4149,Z454,Z454⟩,(R (R Z1312 u28 28) u58 58),Z2476,Z3434⟩,⟨(R u14 Z653 14),(R u63 Z1568 63),Z2686,Z3776⟩,⟨Z879,(R u101 Z1937 101),Z2900,Z3928⟩⟩,⟨⟨⟨Z179,Z4084,Z179,Z179⟩,(R u7 Z1149 7),(R u101 Z2316 101),(R Z3205 u122 122)⟩,⟨Z493,(R Z1365 u28 28),(R Z2537 u115 115),Z3521⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1678 1) 37),(R u101 Z2745 101),Z3828⟩,⟨Z921,(R u36 Z2030 36),(R u57 Z2926 57),Z3950⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4100,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u22 Z1194 22),(R u14 Z2349 14),(R (R Z3312 u96 96) u127 127)⟩,⟨Z535,Z1430,(R Z2591 u122 122),Z3579⟩,⟨(R u32 (R u14 Z770 14) 32),Z1765,Z2780,Z3875⟩,⟨Z971,(R Z2142 u58 58),(R u63 (R u57 Z3000 57) 63),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4031,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1023,(R u44 Z2226 44),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z410,(R Z4135 u115 115),Z410,Z410⟩,(R u121 Z1265 121),Z2435,Z3385⟩,⟨(R Z597 u108 108),(R (R (R Z1552 u78 78) u86 86) u96 96),(R u36 Z2657 36),Z3710⟩,⟨Z859,(R u101 Z1895 101),Z2859,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u22 Z1089 22),(R u44 Z2242 44),(R u121 Z3150 121)⟩,⟨⟨(R u14 Z459 14),Z4154,(R u14 Z459 14),(R u14 Z459 14)⟩,Z1325,(R Z2484 u108 108),Z3452⟩,⟨(R u14 Z665 14),Z1591,(R (R Z2697 u100 100) u115 115),Z3784⟩,⟨(R u22 Z883 22),(R u37 (R u7 Z1971 7) 37),Z2907,Z3932⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4088,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u71 Z1165 71),Z2330,(R Z3210 u122 122)⟩,⟨Z509,Z1384,(R Z2565 u58 58),Z3531⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1704 65) 101),(R u22 Z2757 22),Z3833⟩,⟨Z932,(R u57 Z2067 57),(R u121 Z2935 121),Z3954⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4117,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u32 Z1199 32),Z2366,Z3319⟩,⟨Z545,Z1440,Z2607,Z3596⟩,⟨(R u32 Z777 32),(R u44 (R u36 Z1820 36) 44),Z2791,Z3880⟩,⟨(R Z994 u28 28),(R Z2168 u122 122),(R u63 (R u57 Z3010 57) 63),(R Z3994 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1001,Z2183,(R u57 Z3015 57)⟩,⟨⟨Z360,(R Z4122 u115 115),Z360,Z360⟩,(R (R Z1229 u86 86) u96 96),Z2382,Z3327⟩,⟨(R Z567 u28 28),(R Z1469 u30 30),Z2619,Z3617⟩,⟨(R (R Z808 u78 78) u96 96),(R u36 Z1831 36),Z2806,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4039,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1049 u5 5),(R u44 (R u36 Z2231 36) 44),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z431 65),Z4141,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1276 121),(R u44 Z2448 44),Z3401⟩,⟨(R u14 Z609 14),(R u32 Z1558 32),Z2662,Z3733⟩,⟨(R u22 Z869 22),(R u101 (R Z1904 u69 69) 101),(R Z2880 u64 64),Z3921⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4058,(R u36 Z154 36),(R u36 Z154 36)⟩,(R (R u22 Z1102 22) u30 30),(R u37 Z2291 37),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z480,(R Z4160 u115 115),Z480,Z480⟩,(R Z1338 u122 122),(R u57 Z2490 57),Z3506⟩,⟨Z705,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u37 Z2712 37),Z3820⟩,⟨Z904,(R u101 (R u71 Z1999 71) 101),(R u57 Z2919 57),Z3940⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R Z4093 u115 115),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R u71 Z1175 71),Z2341,(R (R u63 Z3235 63) u64 64)⟩,⟨Z519,Z1392,Z2573,Z3568⟩,⟨(R u71 Z748 71),(R u36 Z1728 36),Z2767,Z3860⟩,⟨Z944,(R u121 Z2093 121),(R u121 Z2940 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1006,(R Z2218 u108 108),Z3052⟩,⟨⟨(R u71 Z369 71),Z4126,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1239 57),(R u63 Z2394 63),Z3333⟩,⟨Z578,Z1495,(R u36 Z2650 36),Z3654⟩,⟨(R u65 Z840 65),(R u37 Z1876 37),(R u63 Z2815 63),Z3900⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4043,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1067,(R u44 Z2235 44),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u14 Z446 14),Z4145,(R u14 Z446 14),(R u14 Z446 14)⟩,Z1288,Z2465,Z3427⟩,⟨Z644,(R u63 (R u32 Z1563 32) 63),(R u36 Z2666 36),Z3762⟩,⟨(R u22 Z876 22),Z1931,(R Z2885 u64 64),Z3925⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4062,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u7 Z1143 7),(R u101 Z2307 101),Z3199⟩,⟨(R Z487 u78 78),(R Z1362 u28 28),(R u121 Z2519 121),Z3512⟩,⟨(R u7 Z714 7),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u101 Z2736 101),Z3825⟩,⟨(R Z913 u86 86),Z2026,(R u57 Z2923 57),Z3946⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4097,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1189,Z2346,Z3302⟩,⟨Z525,Z1424,Z2586,Z3574⟩,⟨(R u32 (R u14 Z761 14) 32),Z1758,(R u22 Z2771 22),Z3868⟩,⟨(R Z968 u115 115),(R u121 Z2106 121),(R u121 Z2944 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4028,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1020,Z2222,Z3087⟩,⟨⟨(R u1 Z389 1),Z4132,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1248 57),Z2415,Z3341⟩,⟨(R Z594 u108 108),Z1533,Z2654,Z3666⟩,⟨(R u65 Z849 65),(R u101 Z1890 101),Z2836,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4047,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u22 Z1080 22),(R u44 Z2239 44),(R u121 Z3137 121)⟩,⟨⟨Z456,Z4150,Z456,Z456⟩,(R (R Z1313 u30 30) u58 58),Z2477,Z3443⟩,⟨(R u14 Z656 14),(R u63 Z1569 63),Z2688,Z3778⟩,⟨Z880,(R u101 Z1939 101),Z2901,(R Z3929 u115 115)⟩⟩,⟨⟨⟨Z181,Z4085,Z181,Z181⟩,(R u71 Z1158 71),(R u101 Z2317 101),(R Z3206 u122 122)⟩,⟨Z496,(R Z1366 u28 28),Z2541,Z3527⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),Z2748,Z3829⟩,⟨Z922,Z2051,(R u57 Z2927 57),Z3951⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4114,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u22 Z1195 22),Z2356,(R (R Z3313 u96 96) u127 127)⟩,⟨Z538,Z1434,(R Z2592 u122 122),Z3589⟩,⟨(R u32 (R u14 Z772 14) 32),(R u36 Z1773 36),Z2781,Z3876⟩,⟨Z977,(R (R Z2164 u108 108) u122 122),(R u57 Z3001 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4032,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u22 Z1025 22),(R u44 Z2227 44),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R u65 Z415 65),Z4136,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1268 121),Z2439,Z3386⟩,⟨(R Z598 u108 108),Z1553,Z2658,Z3713⟩,⟨Z864,(R u101 Z1896 101),Z2860,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4054,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u22 Z1095 22),(R u44 (R u36 Z2243 36) 44),Z3158⟩,⟨⟨Z460,Z4155,Z460,Z460⟩,Z1326,Z2485,Z3458⟩,⟨(R (R u14 Z673 14) u30 30),(R (R Z1603 u96 96) u127 127),(R (R Z2698 u100 100) u115 115),Z3786⟩,⟨Z884,(R u37 (R u7 Z1973 7) 37),Z2908,Z3933⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z4089,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u71 Z1167 71),Z2332,(R u63 Z3225 63)⟩,⟨Z512,Z1388,(R Z2566 u58 58),Z3534⟩,⟨(R u71 Z740 71),Z1712,Z2758,Z3837⟩,⟨Z935,(R u57 Z2070 57),(R u121 Z2936 121),(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z334,Z4118,Z334,Z334⟩,(R u32 Z1200 32),Z2367,Z3321⟩,⟨Z546,(R Z1441 u96 96),Z2610,Z3613⟩,⟨(R u32 Z778 32),(R u36 Z1822 36),Z2793,Z3881⟩,⟨(R Z995 u28 28),(R (R Z2169 u108 108) u122 122),(R u63 (R u57 Z3011 57) 63),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1002,Z2188,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z365 71),(R Z4123 u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1230 u86 86) u96 96),(R u63 Z2385 63),Z3328⟩,⟨Z573,(R Z1470 u30 30),Z2647,Z3618⟩,⟨Z811,(R u44 (R u36 Z1833 36) 44),(R u63 Z2808 63),Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1060,(R u44 (R u36 Z2232 36) 44),(R u57 Z3111 57)⟩,⟨⟨Z436,(R Z4142 u115 115),Z436,Z436⟩,(R u121 Z1277 121),(R Z2459 u64 64),Z3410⟩,⟨(R Z625 u5 5),(R u32 Z1559 32),(R u36 Z2663 36),Z3754⟩,⟨(R u22 Z871 22),Z1905,(R Z2881 u64 64),Z3922⟩⟩,⟨⟨⟨Z155,Z4059,Z155,Z155⟩,(R u7 Z1135 7),(R u37 Z2294 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z481,Z4162,Z481,Z481⟩,(R Z1339 u122 122),(R u57 Z2493 57),Z3508⟩,⟨(R u7 Z707 7),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u37 Z2716 37),Z3821⟩,⟨Z905,(R u101 (R u71 Z2000 71) 101),(R u57 Z2920 57),Z3942⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4094 u115 115),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,Z2343,(R (R u63 Z3236 63) u64 64)⟩,⟨Z520,Z1393,Z2579,Z3569⟩,⟨(R u71 Z749 71),Z1729,(R u22 Z2768 22),Z3861⟩,⟨Z945,(R u121 Z2096 121),(R u121 Z2941 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1017,(R Z2219 u108 108),(R u44 Z3060 44)⟩,⟨⟨(R u71 Z370 71),Z4127,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1242 57),(R u63 Z2401 63),Z3335⟩,⟨Z584,Z1496,Z2651,Z3660⟩,⟨(R u65 Z843 65),(R u37 Z1885 37),(R u63 Z2817 63),Z3903⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4044,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1072 u69 69) u86 86),(R u44 Z2236 44),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z450,Z4147,Z450,Z450⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2471,Z3428⟩,⟨(R (R Z646 u69 69) u78 78),Z1564,(R u36 Z2667 36),Z3763⟩,⟨(R u22 Z877 22),(R u101 Z1932 101),Z2896,Z3926⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4063,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1146 7),(R u101 Z2310 101),Z3200⟩,⟨(R Z488 u78 78),(R Z1363 u28 28),(R u121 Z2523 121),Z3515⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),(R u101 Z2738 101),Z3826⟩,⟨Z917,Z2027,(R u57 Z2924 57),Z3947⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4098,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u32 Z1191 32),(R u14 Z2347 14),Z3304⟩,⟨Z526,Z1428,(R Z2588 u122 122),Z3575⟩,⟨(R u32 Z764 32),(R Z1760 u100 100),(R u22 Z2772 22),Z3873⟩,⟨(R Z969 u115 115),Z2117,(R (R u121 Z2945 121) u122 122),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4029 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1021,(R u44 Z2224 44),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u1 Z395 1),Z4133,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1250 57),(R Z2432 u127 127),Z3353⟩,⟨(R Z595 u108 108),(R (R (R Z1547 u78 78) u86 86) u96 96),(R u36 Z2655 36),Z3670⟩,⟨(R u65 Z853 65),(R u101 Z1891 101),(R (R Z2857 u115 115) u127 127),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u22 Z1083 22),(R u44 (R u36 Z2240 36) 44),(R u121 Z3138 121)⟩,⟨⟨(R u14 Z457 14),Z4151,(R u14 Z457 14),(R u14 Z457 14)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2482 u108 108),Z3445⟩,⟨(R u14 Z659 14),(R u63 Z1571 63),Z2691,Z3780⟩,⟨(R u22 Z881 22),Z1958,Z2902,(R Z3930 u115 115)⟩⟩,⟨⟨⟨Z184,Z4086,Z184,Z184⟩,(R u71 Z1161 71),Z2325,(R Z3207 u122 122)⟩,⟨Z499,Z1370,(R Z2562 u58 58),Z3528⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1698 65) 101),Z2753,Z3830⟩,⟨Z924,(R Z2060 u100 100),(R u57 Z2928 57),Z3952⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4115,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u32 (R u22 Z1196 22) 32),Z2358,(R (R Z3314 u96 96) u127 127)⟩,⟨Z540,Z1435,(R Z2593 u122 122),Z3591⟩,⟨(R u32 (R u14 Z774 14) 32),(R Z1813 u100 100),Z2784,Z3877⟩,⟨(R Z991 u28 28),(R (R Z2166 u108 108) u122 122),(R u57 Z3002 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4034,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u22 Z1028 22),(R u44 (R u36 Z2228 36) 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u65 Z418 65),Z4137,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1270 121),(R u44 Z2442 44),Z3388⟩,⟨Z599,(R u32 Z1554 32),(R u36 Z2659 36),Z3715⟩,⟨(R u22 Z865 22),(R u101 Z1898 101),Z2863,Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4055,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u22 Z1097 22) u30 30),(R u37 Z2278 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z469,Z4156,Z469,Z469⟩,Z1331,(R Z2486 u108 108),Z3500⟩,⟨(R (R u14 Z676 14) u30 30),(R (R Z1604 u96 96) u127 127),Z2700,Z3787⟩,⟨Z892,(R u37 (R u7 Z1974 7) 37),Z2909,Z3934⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4090,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u71 Z1169 71),Z2335,(R (R u63 Z3232 63) u64 64)⟩,⟨Z514,Z1389,(R Z2567 u58 58),Z3563⟩,⟨(R u71 Z742 71),(R u36 Z1724 36),(R u22 Z2762 22),Z3854⟩,⟨Z938,(R u57 Z2074 57),(R u121 Z2937 121),Z3956⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4119,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u32 Z1202 32),Z2369,Z3322⟩,⟨(R u44 Z553 44),(R Z1442 u96 96),Z2615,Z3614⟩,⟨Z791,(R u44 (R u36 Z1823 36) 44),Z2796,Z3882⟩,⟨(R Z996 u28 28),Z2170,(R u63 (R u57 Z3012 57) 63),Z3996⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
