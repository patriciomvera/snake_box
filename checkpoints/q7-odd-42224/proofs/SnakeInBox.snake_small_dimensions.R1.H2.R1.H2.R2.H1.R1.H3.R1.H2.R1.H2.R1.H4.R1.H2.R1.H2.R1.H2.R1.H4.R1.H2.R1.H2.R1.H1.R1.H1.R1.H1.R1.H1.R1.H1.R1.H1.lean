import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2304747 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16107044871) (lf 286725) (lf 286725)) (lf 62125695688745) (lf 48934106505241) (lf 1007667)) (node (node (lf 10109185075051814371347) (lf 12215222326) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 35738356211759) (lf 140202833862875) (lf 115457101795695841518534718)) (node (node (lf 2214846491) (lf 14227767363) (lf 2214846491) (lf 2214846491)) (lf 117111747322053) (lf 62129454243941) (lf 3473719)) (node (node (lf 125355869667490) (lf 16107962480) (lf 125355869667490) (lf 125355869667490)) (lf 1695823) (lf 139104396091565) (lf 3359083))) (node (node (node (lf 1237127) (lf 109961363914776) (lf 1237127) (lf 1237127)) (lf 132504104607913) (lf 123709622395033) (lf 7986798647)) (node (node (lf 30238650343447) (lf 17047060606) (lf 30238650343447) (lf 30238650343447)) (lf 140200686117051) (lf 123709622460577) (lf 3482023)) (node (node (lf 12819095703) (lf 17046683715) (lf 12819095703) (lf 12819095703)) (lf 44535120453701) (lf 136904835915977) (lf 3227975)) (node (node (lf 8486285992611741450374) (lf 16913465468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 132506252353741) (lf 61030076833839) (lf 3252619))) (node (node (node (lf 112160656195725) (lf 105563585773596) (lf 112160656195725) (lf 112160656195725)) (lf 93696104730989123407855654) (lf 14698569883) (lf 17114833147)) (node (node (lf 48930482233353) (lf 139650191573046) (lf 48930482233353) (lf 48930482233353)) (lf 35738356260897) (lf 15504007331) (lf 3375385)) (node (node (lf 123705863954585) (lf 14362992726) (lf 123705863954585) (lf 123705863954585)) (lf 647245) (lf 7315742763) (lf 3391829)) (node (lf 58827831894059) (lf 14698569875) (lf 1974385) (lf 3506559))) (node (node (node (lf 927837191354318982) (lf 100066832859176) (lf 927837191354318982) (lf 927837191354318982)) (lf 1531963) (lf 139103322218701) (lf 114852565098911132447113276)) (node (node (lf 10404224882845128286226) (lf 13087801408) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1597507) (lf 108202919607636519910162470) (lf 3375401)) (node (node (lf 1335331) (lf 15034122324) (lf 1335331) (lf 1335331)) (lf 1679437) (lf 68726792478821) (lf 3277151)) (node (lf 4228259887) (lf 103367511432038939215151174) (lf 1085498367919587504) (lf 1597575)))) (node (node (node (node (lf 1335443) (lf 16912449543) (lf 1335443) (lf 1335443)) (lf 11216124826914795094032) (lf 136903762043093) (lf 111830139851395718072385586)) (node (node (lf 10403111059) (lf 1597612) (lf 10403111059) (lf 10403111059)) (lf 69823350956063) (lf 140202699612375) (lf 140204511707358)) (node (node (lf 4228112411) (lf 1835075) (lf 4228112411) (lf 4228112411)) (lf 1026932878649893058) (lf 62129454243881) (lf 3391803)) (node (node (lf 30239724216359) (lf 126459138850916) (lf 30239724216359) (lf 30239724216359)) (lf 909391) (lf 130307497500845) (lf 3309935))) (node (node (node (lf 40133852209157) (lf 117657945423896) (lf 40133852209157) (lf 40133852209157)) (lf 8855234388183685070992) (lf 9150562459341049888920) (lf 2040024)) (node (node (lf 84023517546408279781031942) (lf 13087719478) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 140200686117039) (lf 1013431976714698912) (lf 3195149)) (node (node (lf 18144022470681) (lf 116561655005256) (lf 18144022470681) (lf 18144022470681)) (lf 99135754527527676485877828) (lf 136904835899593) (lf 3424585)) (node (lf 57727112241161) (lf 132505178546321) (lf 110621361578709332567638062) (lf 3375485))) (node (node (node (lf 647199) (lf 10469629980) (lf 647199) (lf 647199)) (lf 93696104730988573316399126) (lf 68725718605853) (lf 17114816747)) (node (node (lf 10330573028832560988168) (lf 109963645616186) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 35738222010417) (lf 13134604257418583777378) (lf 3490073)) (node (node (lf 106113677893777) (lf 15302516836) (lf 106113677893777) (lf 106113677893777)) (lf 876635) (lf 16040960235) (lf 3539285)) (node (lf 102816082665643) (lf 102762974726248130400632900) (lf 62129722499121) (lf 10469212167))) (node (node (node (lf 5435957261) (lf 109962437656616) (lf 5435957261) (lf 5435957261)) (lf 137451705688234) (lf 8265136760400524181660) (lf 16980590828)) (node (node (lf 102814874558611) (lf 117660629778496) (lf 102814874558611) (lf 102814874558611)) (lf 811075) (lf 131407277777123) (lf 3506473)) (node (node (lf 1400995) (lf 16644735060) (lf 1400995) (lf 1400995)) (lf 5436448781) (lf 68726792429645) (lf 3375461)) (node (lf 7449468967) (lf 103367511432038939215052822) (lf 1085497268139327664) (lf 1105999)))) (node (node (node (node (lf 872488965) (lf 85772107743256) (lf 872488965) (lf 872488965)) (lf 106114751783081) (lf 136903762043081) (lf 16779067602)) (node (node (lf 1745043) (lf 14228488276) (lf 1745043) (lf 1745043)) (lf 69823216705583) (lf 9371950412022486253726) (lf 1148555359906676926)) (node (node (lf 6375858207) (lf 15435874371) (lf 6375858207) (lf 6375858207)) (lf 98530627489893313900199942) (lf 57731139051561) (lf 3350935)) (node (node (lf 56628540203047) (lf 139653278580836) (lf 56628540203047) (lf 56628540203047)) (lf 1958095) (lf 1957999) (lf 3441009))) (node (node (node (lf 40134926082057) (lf 131951596797976) (lf 40134926082057) (lf 40134926082057)) (lf 3959840803) (lf 104576584825608357357961242) (lf 8523849851)) (node (node (lf 118209782145171) (lf 116560447045686) (lf 118209782145171) (lf 118209782145171)) (lf 140200551866527) (lf 6913040483) (lf 3244303)) (node (node (lf 35736342732825) (lf 126457259802696) (lf 35736342732825) (lf 35736342732825)) (lf 128107132035271) (lf 132506789159081) (lf 3195211)) (node (lf 10920940892388331929608) (lf 6107603027) (lf 140203907735783) (lf 3473789))) (node (node (node (lf 1302673) (lf 15033663516) (lf 1302673) (lf 1302673)) (lf 12752183446) (lf 123709890978005) (lf 16846119099)) (node (node (lf 14563877015) (lf 117660227125306) (lf 14563877015) (lf 14563877015)) (lf 11806208975238779502624) (lf 13134604257418583777348) (lf 3326235)) (node (node (lf 123705863905425) (lf 16107823216) (lf 123705863905425) (lf 123705863905425)) (lf 1794253) (lf 16846282987) (lf 3473751)) (node (lf 1053937981860438178) (lf 12544308438262509879364) (lf 13577312605488242360368) (lf 1409159))) (node (node (node (lf 10805715081) (lf 117659019165736) (lf 10805715081) (lf 10805715081)) (lf 68723839311931) (lf 1826911) (lf 2089087)) (node (node (lf 981886983952621714) (lf 131954281152576) (lf 981886983952621714) (lf 981886983952621714)) (lf 1859779) (lf 128108608413863) (lf 3326251)) (node (node (lf 15235113123) (lf 125358687682646) (lf 15235113123) (lf 15235113123)) (lf 7315496973) (lf 132507057873069) (lf 3506533)) (node (lf 16040468655) (lf 999917878962176198) (lf 958547) (lf 14362001415)))) (node (node (node (node (lf 188423) (lf 102264782405656) (lf 188423) (lf 188423)) (lf 106114751766673) (lf 136903762026697) (lf 8523800679)) (node (node (lf 116558702772370) (lf 15436447846) (lf 116558702772370) (lf 116558702772370)) (lf 96114251522628260181950494) (lf 123710025179297) (lf 3252619)) (node (node (lf 14966595743) (lf 2031683) (lf 14966595743) (lf 14966595743)) (lf 7896134315035445444742) (lf 128108608659657) (lf 3473729)) (node (node (lf 127005875314855) (lf 139653412798566) (lf 127005875314855) (lf 127005875314855)) (lf 12396576851988690042896) (lf 69826572574823) (lf 3359091))) (node (node (node (lf 1207006482650996740) (lf 92369446043676) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 34638307680279) (lf 14832853147) (lf 8523833451)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (lf 9371810785588751483038) (lf 6913024035) (lf 3358995)) (node (node (lf 10625612834976808796176) (lf 139651399532616) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 7969930299079227113608) (lf 9150666052578913616040) (lf 3342667)) (node (lf 15637749927) (lf 14430150867) (lf 140203773452463) (lf 3383707))) (node (node (node (lf 1433735) (lf 16644276252) (lf 1433735) (lf 1433735)) (lf 35737953558569) (lf 139103053766813) (lf 14020088513050675347548)) (node (node (lf 1269787) (lf 131953878499386) (lf 1269787) (lf 1269787)) (lf 12953567392) (lf 1062977070778040516) (lf 3522845)) (node (node (lf 8264866511433774596240) (lf 16913129596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1794243) (lf 9224444023324234498218) (lf 3490139)) (node (lf 15906250925) (lf 1761367) (lf 132507192074449) (lf 12483354682))) (node (node (node (lf 14027202705) (lf 131952670539816) (lf 14027202705) (lf 14027202705)) (lf 35738356244535) (lf 12913148743045081579550) (lf 14093884496544902529086)) (node (node (lf 10478164998020239958028) (lf 13422362691) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 46734143692805) (lf 1044962122311188646) (lf 3227955)) (node (node (lf 1876131) (lf 138552827412566) (lf 1876131) (lf 1876131)) (lf 15906480325) (lf 139104396091621) (lf 3424615)) (node (lf 16040452263) (lf 999917328870719638) (lf 974931) (lf 15301640199))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107233392) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416572945) (lf 48933972287513) (lf 811091)) (node (node (lf 1237139) (lf 12483657786) (lf 1237139) (lf 1237139)) (lf 35738356211743) (lf 140202833862871) (lf 140204578824415)) (node (node (lf 4228128799) (lf 14228676692) (lf 4228128799) (lf 4228128799)) (lf 125907840344261) (lf 57731273498697) (lf 3506487)) (node (node (lf 1368103) (lf 2031840) (lf 1368103) (lf 1368103)) (lf 663631) (lf 132507057627309) (lf 3309933))) (node (node (node (lf 1368199) (lf 10201194520) (lf 1368199) (lf 1368199)) (lf 132503030800529) (lf 136904298930329) (lf 7986667575)) (node (node (lf 47830836387863) (lf 102266795671606) (lf 47830836387863) (lf 47830836387863)) (lf 106115691372719) (lf 1013431976714764496) (lf 3514795)) (node (node (lf 14966579351) (lf 17047249022) (lf 14966579351) (lf 14966579351)) (lf 40136939708425) (lf 136904835915945) (lf 3342663)) (node (node (lf 1384489) (lf 17047683198) (lf 1384489) (lf 1384489)) (lf 132505178579089) (lf 69826438324271) (lf 3449251))) (node (node (node (lf 112161729937549) (lf 10469531676) (lf 112161729937549) (lf 112161729937549)) (lf 93696104730989123407855638) (lf 9224371956933029675162) (lf 16980599019)) (node (node (lf 10330428900450345598984) (lf 105565599039546) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35738356228145) (lf 8634112179769926238370) (lf 3408153)) (node (node (lf 123708011454623) (lf 1835087) (lf 123708011454623) (lf 123708011454623)) (lf 745549) (lf 7449960547) (lf 3424597)) (node (lf 1342104577880973346) (lf 8043744303020015894674) (lf 62129856946281) (lf 3539327))) (node (node (node (lf 1187857) (lf 102265856147496) (lf 1187857) (lf 1187857)) (lf 94905178124558541550665770) (lf 123709890863261) (lf 14020088509751603462204)) (node (node (lf 10404368998033204142098) (lf 109964048269376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 565315) (lf 108203214755541699262988326) (lf 3408169)) (node (node (lf 3422871587) (lf 125358553464916) (lf 3422871587) (lf 3422871587)) (lf 5436448837) (lf 68727060930661) (lf 3318163)) (node (lf 7449485359) (lf 103366625961301253300994070) (lf 8892402629997261095088) (lf 13422362631)))) (node (node (node (node (lf 1597587) (lf 16912539772) (lf 1597587) (lf 1597587)) (lf 11216124835161333678096) (lf 123709622509769) (lf 2056419)) (node (node (lf 14161240211) (lf 13423181896) (lf 14161240211) (lf 14161240211)) (lf 34638576148527) (lf 140202699579551) (lf 140204511707326)) (node (node (lf 6375596059) (lf 1835203) (lf 6375596059) (lf 6375596059)) (lf 1026937276964839618) (lf 57731273269289) (lf 3440955)) (node (node (lf 56628003282983) (lf 131956697071716) (lf 56628003282983) (lf 56628003282983)) (lf 1712335) (lf 139104127393965) (lf 3342703))) (node (node (node (lf 40134925950981) (lf 15033630744) (lf 40134925950981) (lf 40134925950981)) (lf 3959873587) (lf 6376104027) (lf 16712007896)) (node (node (lf 100615582834835) (lf 109963377180726) (lf 100615582834835) (lf 100615582834835)) (lf 140200686117023) (lf 1013431976446263456) (lf 3244301)) (node (node (lf 35736342749213) (lf 117661166649416) (lf 35736342749213) (lf 35736342749213)) (lf 99135754527523827993837576) (lf 136904835899561) (lf 3457353)) (node (lf 57727649128457) (lf 132506252353681) (lf 110621361574202983892762670) (lf 3391869))) (node (node (node (lf 647215) (lf 13892812828) (lf 647215) (lf 647215)) (lf 105015642742935) (lf 68725718556749) (lf 17114816731)) (node (node (lf 84628054252200188107210760) (lf 12482895930) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 96716463925156082222497824) (lf 13134568226422340206660) (lf 3522841)) (node (node (lf 123705863938193) (lf 15435874383) (lf 123705863938193) (lf 123705863938193)) (lf 12175328519692063703106) (lf 15906726115) (lf 3359063)) (node (lf 102815948431523) (lf 12544200349672429731908) (lf 13577312605488510992464) (lf 10470088732))) (node (node (node (lf 3288473609) (lf 11274936360) (lf 3288473609) (lf 3288473609)) (lf 137451705688218) (lf 9298167940976811344028) (lf 16980590812)) (node (node (lf 120409073885339) (lf 15033958464) (lf 120409073885339) (lf 120409073885339)) (lf 1614019) (lf 128108608643239) (lf 3522857)) (node (node (lf 1859747) (lf 138552693194836) (lf 1859747) (lf 1859747)) (lf 6241755205) (lf 13429734148749317144652) (lf 3391845)) (node (lf 7449600047) (lf 119311441748119) (lf 974965) (lf 1695879)))) (node (node (node (node (lf 4630618117) (lf 92369177608216) (lf 4630618117) (lf 4630618117)) (lf 132504104607919) (lf 136903762043033) (lf 8389566565)) (node (node (lf 1286297) (lf 14362706006) (lf 1286297) (lf 1286297)) (lf 69823216672815) (lf 123710025212121) (lf 3187075)) (node (node (lf 10805829787) (lf 15436636262) (lf 10805829787) (lf 10805829787)) (lf 98531217785703672605851654) (lf 62129453998121) (lf 3375425)) (node (node (lf 100616656707747) (lf 131956831289446) (lf 100616656707747) (lf 100616656707747)) (lf 1712209) (lf 62129856929895) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 16644243480) (lf 110511187435657) (lf 110511187435657)) (lf 3959840787) (lf 14967087323) (lf 8389615723)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 140200551833775) (lf 7181475939) (lf 3260687)) (node (node (lf 35736342732817) (lf 131954818023496) (lf 35736342732817) (lf 35736342732817)) (lf 128107668906183) (lf 136904835670185) (lf 3244363)) (node (lf 10920940896786378440712) (lf 5704933395) (lf 132507192058031) (lf 3506557))) (node (node (node (lf 1433745) (lf 125354795368476) (lf 1433745) (lf 1433745)) (lf 12282282134) (lf 139103322218715) (lf 9372081034554964132026)) (node (node (lf 10805780617) (lf 15033909306) (lf 10805780617) (lf 10805780617)) (lf 11806208975238511067168) (lf 130307766132963) (lf 3375389)) (node (node (lf 123708011454617) (lf 2031695) (lf 123708011454617) (lf 123708011454617)) (lf 1925325) (lf 16040943787) (lf 3490135)) (node (lf 1053944579064422562) (lf 12544308438262711230532) (lf 13577312604388730732592) (lf 12214255623))) (node (node (node (lf 11879456905) (lf 15033761832) (lf 11879456905) (lf 11879456905)) (lf 68723570860061) (lf 69825364451415) (lf 69827243663455)) (node (node (lf 1286173) (lf 16644571200) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 131407143526599) (lf 3178801)) (node (node (lf 1384611) (lf 126458199326806) (lf 1384611) (lf 1384611)) (lf 14832771277) (lf 139104127639781) (lf 3539301)) (node (lf 11745452199) (lf 999917878962176150) (lf 958515) (lf 14362402902)))) (node (node (node (node (lf 319495) (lf 105563317338136) (lf 319495) (lf 319495)) (lf 132504104607917) (lf 119311307448473) (lf 8523800663)) (node (node (lf 1237015) (lf 16107536496) (lf 1237015) (lf 1237015)) (lf 106115691405495) (lf 123710025113761) (lf 3285391)) (node (node (lf 10671579287) (lf 2031811) (lf 10671579287) (lf 10671579287)) (lf 8486430125394151096454) (lf 136905372803303) (lf 3522881)) (node (node (lf 127005875298467) (lf 16644964464) (lf 127005875298467) (lf 127005875298467)) (lf 12396716465226540220432) (lf 62129856897071) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 11544002588) (lf 95118293082253) (lf 95118293082253)) (lf 34638307581975) (lf 14967070931) (lf 8523833435)) (node (node (lf 18143619768329) (lf 131953610063926) (lf 18143619768329) (lf 18143619768329)) (lf 9371806279240076607646) (lf 15504023779) (lf 3211543)) (node (node (lf 106113677910173) (lf 14227767375) (lf 106113677910173) (lf 106113677910173)) (lf 8560226109437932765320) (lf 1925227) (lf 3178833)) (node (lf 128104984289447) (lf 14698586323) (lf 8855513644349823500462) (lf 3408255))) (node (node (node (lf 1433759) (lf 138548935098396) (lf 1433759) (lf 1433759)) (lf 35737953558553) (lf 123709890928845) (lf 14020088513050675347516)) (node (node (lf 32437673631771) (lf 16644522042) (lf 32437673631771) (lf 32437673631771)) (lf 106115624206496) (lf 1892455) (lf 3178785)) (node (node (lf 8265006124671624773784) (lf 17046683727) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1925315) (lf 1941613) (lf 3162463)) (node (lf 1062946280693907596) (lf 52232641470487) (lf 132507191877809) (lf 12886007872))) (node (node (node (lf 1204243) (lf 16644374568) (lf 1204243) (lf 1204243)) (lf 35738356244527) (lf 12913288357382577569822) (lf 14093884496544902398014)) (node (node (lf 10805813403) (lf 13423370312) (lf 10805813403) (lf 10805813403)) (lf 55530236715013) (lf 1071984270166769830) (lf 3359031)) (node (node (lf 1417385) (lf 139652339056726) (lf 1417385) (lf 1417385)) (lf 15906611405) (lf 132507057823949) (lf 3457383)) (node (lf 16040583343) (lf 1777753) (lf 974899) (lf 15301927012))))) (node (node (node (node (node (lf 1204359) (lf 2031623) (lf 1204359) (lf 1204359)) (lf 62126769446953) (lf 123709622509781) (lf 811059)) (node (node (lf 1269907) (lf 12886310976) (lf 1269907) (lf 1269907)) (lf 69823350956087) (lf 123710025162911) (lf 140204578824383)) (node (node (lf 6375612447) (lf 14362001475) (lf 6375612447) (lf 6375612447)) (lf 125908377215173) (lf 57731273498665) (lf 3522871)) (node (node (lf 30239321546787) (lf 16913268860) (lf 30239321546787) (lf 30239321546787)) (lf 647239) (lf 139104127590605) (lf 3211631))) (node (node (node (lf 1630343) (lf 13892780056) (lf 1630343) (lf 1630343)) (lf 132504104607889) (lf 136903761928345) (lf 16712007896)) (node (node (lf 47832447000599) (lf 105565330604086) (lf 47832447000599) (lf 47832447000599)) (lf 106115691372703) (lf 8302034753247350751392) (lf 3547567)) (node (node (lf 14966841503) (lf 13422420040) (lf 14966841503) (lf 14966841503)) (lf 44535120453641) (lf 136905372803301) (lf 3375433)) (node (node (lf 26940786663433) (lf 139654889193596) (lf 26940786663433) (lf 26940786663433)) (lf 132506252353737) (lf 69826438291503) (lf 3187075))) (node (node (node (lf 647185) (lf 13087506460) (lf 647185) (lf 647185)) (lf 93696104703966975552176150) (lf 1810525) (lf 16980599003)) (node (node (lf 10330573015638421454856) (lf 12482797626) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 35738356228129) (lf 1876069) (lf 3424537)) (node (node (lf 106113677893785) (lf 1835215) (lf 106113677893785) (lf 106113677893785)) (lf 745551) (lf 7181459499) (lf 3473749)) (node (lf 1342130966160039970) (lf 1744981) (lf 62129856946257) (lf 10200743943))) (node (node (node (lf 1140957193) (lf 105564391079976) (lf 1140957193) (lf 1140957193)) (lf 94905178124558541550665754) (lf 139103322218653) (lf 139105067180253)) (node (node (lf 10404369013426501148690) (lf 13893107776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 581699) (lf 108203214782563847118569510) (lf 3424553)) (node (node (lf 10699552943005631823907) (lf 126458065109076) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 6241787981) (lf 62129722662989) (lf 3342687)) (node (lf 3154468903) (lf 103367511432038939215151126) (lf 1085498367919390896) (lf 13422878792)))) (node (node (node (node (lf 1597603) (lf 17046683655) (lf 1597603) (lf 1597603)) (lf 106114751783085) (lf 136904298930391) (lf 2056403)) (node (node (lf 1253523) (lf 1409103) (lf 1253523) (lf 1253523)) (lf 34638576148511) (lf 8265145767599913156766) (lf 140204511576254)) (node (node (lf 4228112407) (lf 15301640259) (lf 4228112407) (lf 4228112407)) (lf 1630279) (lf 62129454227529) (lf 3244351)) (node (node (lf 56628540153895) (lf 16644866148) (lf 56628540153895) (lf 56628540153895)) (lf 1695943) (lf 9298240007368016167116) (lf 3375473))) (node (node (node (lf 22541666230281) (lf 125354526933016) (lf 22541666230281) (lf 22541666230281)) (lf 3691405347) (lf 6376087579) (lf 16712007896)) (node (node (lf 100615985504407) (lf 12214460470) (lf 100615985504407) (lf 100615985504407)) (lf 140200551866551) (lf 1013430876934635680) (lf 3162383)) (node (node (lf 35736342749209) (lf 15034024008) (lf 35736342749209) (lf 35736342749209)) (lf 99135754527527676485877768) (lf 136905372803273) (lf 3490121)) (node (lf 10920724719606218145800) (lf 1728595) (lf 132507192090855) (lf 3416479))) (node (node (node (lf 9961593105864873607174) (lf 116558702215196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 104465886920854) (lf 68725718556701) (lf 17114816699)) (node (node (lf 10330573028833030774792) (lf 13893058618) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 11806208975238779568176) (lf 13134604255219359170628) (lf 3195163)) (node (node (lf 123708011454621) (lf 15436734566) (lf 123708011454621) (lf 123708011454621)) (lf 1695949) (lf 15906726059) (lf 3408215)) (node (lf 129205167038635) (lf 12544308438262711230546) (lf 13577312605488510992432) (lf 11275395112))) (node (node (node (lf 5436088337) (lf 13892911144) (lf 5436088337) (lf 5436088337)) (lf 137451504222362) (lf 9298154428528259072156) (lf 139105000063196)) (node (node (lf 837756402579759250) (lf 125357211287616) (lf 837756402579759250) (lf 837756402579759250)) (lf 1630403) (lf 131407277777095) (lf 3195179)) (node (node (lf 11476983971) (lf 139652204838996) (lf 11476983971) (lf 11476983971)) (lf 7315497029) (lf 132507057873125) (lf 3424613)) (node (lf 11879702695) (lf 122610110881991) (lf 1007733) (lf 14227767303)))) (node (node (node (node (lf 1105927) (lf 11543969816) (lf 1105927) (lf 1105927)) (lf 106114751766697) (lf 123709622493385) (lf 8389566549)) (node (node (lf 1745049) (lf 1835180) (lf 1745049) (lf 1745049)) (lf 69823216672799) (lf 123710025212113) (lf 3195139)) (node (node (lf 10805829783) (lf 16107044931) (lf 10805829783) (lf 10805829783)) (lf 98531217821735768159698950) (lf 132506789404901) (lf 3408193)) (node (node (lf 100617059377319) (lf 16644882534) (lf 100617059377319) (lf 100617059377319)) (lf 62127843418185) (lf 69826572574827) (lf 3482023))) (node (node (node (lf 756688309946753158) (lf 138548666662936) (lf 756688309946753158) (lf 756688309946753158)) (lf 11289668611578869858322) (lf 14832853203) (lf 8389615707)) (node (node (lf 6715326495144419672198) (lf 15033876534) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200551833759) (lf 6778806307) (lf 3293455)) (node (node (lf 35736342700049) (lf 16644636744) (lf 35736342700049) (lf 35736342700049)) (lf 128106595147913) (lf 8855486620552901755048) (lf 3260747)) (node (lf 89464347826477860678582280) (lf 6107619411) (lf 140203907735727) (lf 3539325))) (node (node (node (lf 1695889) (lf 126454307012636) (lf 1695889) (lf 1695889)) (lf 104465886920854) (lf 123709890977949) (lf 2072701)) (node (node (lf 14563942553) (lf 125356808634426) (lf 14563942553) (lf 14563942553)) (lf 11806208974138999439392) (lf 130307497681093) (lf 3391773)) (node (node (lf 123708011454609) (lf 2031823) (lf 123708011454609) (lf 123708011454609)) (lf 1794255) (lf 15772442795) (lf 3539287)) (node (lf 11879686315) (lf 14832836821) (lf 132507192107241) (lf 12214919222))) (node (node (node (lf 11879587985) (lf 125355600674856) (lf 11879587985) (lf 11879587985)) (lf 68723839311901) (lf 52232909938719) (lf 69826438225983)) (node (node (lf 10478164982626875817996) (lf 138551351017536) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 55530505183301) (lf 1071984270166999238) (lf 3309873)) (node (node (lf 1417379) (lf 131955757547606) (lf 1417379) (lf 1417379)) (lf 15906513101) (lf 130307900350637) (lf 3359079)) (node (lf 16040452267) (lf 972895731106496662) (lf 1007735) (lf 1835015)))) (node (node (node (node (lf 581639) (lf 10201096216) (lf 581639) (lf 581639)) (lf 132503030833297) (lf 136903762026649) (lf 8523800631)) (node (node (lf 30238247673875) (lf 2031788) (lf 30238247673875) (lf 30238247673875)) (lf 106115691405487) (lf 123709890961569) (lf 3326211)) (node (node (lf 12819095707) (lf 16912449603) (lf 12819095707) (lf 12819095707)) (lf 8486466157489704943750) (lf 132506789404873) (lf 3547567)) (node (node (lf 127005875364007) (lf 138554572243056) (lf 127005875364007) (lf 127005875364007)) (lf 123709085556937) (lf 69826572574767) (lf 3424627))) (node (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 65425170161687) (lf 16846151899) (lf 8523833403)) (node (node (lf 48930482233367) (lf 16644489270) (lf 48930482233367) (lf 48930482233367)) (lf 1581121) (lf 15772459235) (lf 3227927)) (node (node (lf 123705863954589) (lf 14228774996) (lf 123705863954589) (lf 123705863954589)) (lf 8560262142083443769480) (lf 7449976939) (lf 3211601)) (node (lf 1400875) (lf 14698602707) (lf 9372026984762365821102) (lf 3441023))) (node (node (node (lf 1695903) (lf 139648446742556) (lf 1695903) (lf 1695903)) (lf 31339772715033) (lf 139103322218709) (lf 14020088513050675216444)) (node (node (lf 32437539397651) (lf 138550948364346) (lf 32437539397651) (lf 32437539397651)) (lf 106115624206496) (lf 108203214782563847118798918) (lf 3359011)) (node (node (lf 8265006124671624773776) (lf 17047347326) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1925339) (lf 62129722712165) (lf 3211615)) (node (lf 1433647) (lf 47834326425623) (lf 132507057856689) (lf 1597447))) (node (node (node (lf 1812127763) (lf 138549740404776) (lf 1812127763) (lf 1812127763)) (lf 35738356244511) (lf 12913288357382309134366) (lf 14093884496544365527102)) (node (node (lf 990879889489084556) (lf 1597519) (lf 990879889489084556) (lf 990879889489084556)) (lf 55531042086981) (lf 1071983720075411622) (lf 3408183)) (node (node (lf 1876137) (lf 15302656100) (lf 1876137) (lf 1876137)) (lf 14832738445) (lf 132507057823917) (lf 3506535)) (node (lf 1450033) (lf 48934106603593) (lf 1007715) (lf 15435874311))))) (node (node (node (node (node (lf 1335431) (lf 2031751) (lf 1335431) (lf 1335431)) (lf 62125695639569) (lf 119311441764553) (lf 679987)) (node (node (lf 1728659) (lf 1409091) (lf 1728659) (lf 1728659)) (lf 69823350956079) (lf 140202833862815) (lf 140203773386943)) (node (node (lf 2080595991) (lf 14362894422) (lf 2080595991) (lf 2080595991)) (lf 954875284611965122) (lf 62129454243913) (lf 3359035)) (node (node (lf 56627600613411) (lf 17047486590) (lf 56627600613411) (lf 56627600613411)) (lf 778319) (lf 139104127590573) (lf 3285391))) (node (node (node (lf 22541666164741) (lf 116558433779736) (lf 22541666164741) (lf 22541666164741)) (lf 7084346957107568115856) (lf 8265118743802991411352) (lf 2040040)) (node (node (lf 84023517438318590189256710) (lf 12214362166) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 140200686117047) (lf 1013431976714764448) (lf 3178765)) (node (node (lf 1318945) (lf 13893173320) (lf 1318945) (lf 1318945)) (lf 57729259986953) (lf 132506789388489) (lf 3408201)) (node (lf 57728185999399) (lf 123709085524113) (lf 110620845065368920025317422) (lf 3219847))) (node (node (node (lf 385055) (lf 109961632350236) (lf 385055) (lf 385055)) (lf 93696104730989123407757334) (lf 68725718605909) (lf 16980598971)) (node (node (lf 10330573028833030774806) (lf 13087752250) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 35738356162593) (lf 107598678076773038304280644) (lf 3473689)) (node (node (lf 123705863938201) (lf 15301640271) (lf 123705863938201) (lf 123705863938201)) (lf 876623) (lf 109412288176133265261609002) (lf 3490133)) (node (lf 1342130966965370923) (lf 48933972369477) (lf 62129856946225) (lf 10201653272))) (node (node (node (lf 3288473613) (lf 13087604776) (lf 3288473613) (lf 3288473613)) (lf 104466155389082) (lf 139103053652125) (lf 139105000063196)) (node (node (lf 102815008792731) (lf 116561118134336) (lf 102815008792731) (lf 102815008792731)) (lf 680003) (lf 108203214782563297027211302) (lf 3457321)) (node (node (lf 1368227) (lf 131955623329876) (lf 1368227) (lf 1368227)) (lf 7315529805) (lf 68727060930637) (lf 3514795)) (node (lf 4228243495) (lf 103367511405016791359471638) (lf 1085498367650955440) (lf 1695751)))) (node (node (node (node (lf 106663500726406) (lf 17046757502) (lf 106663500726406) (lf 106663500726406)) (lf 132503030849709) (lf 123709622509721) (lf 1859795)) (node (node (lf 1286291) (lf 1695916) (lf 1286291) (lf 1286291)) (lf 69823216705591) (lf 9371954918371161129118) (lf 140203706269886)) (node (node (lf 6375596055) (lf 15302418532) (lf 6375596055) (lf 6375596055)) (lf 56630687899719) (lf 62129454227497) (lf 3277119)) (node (node (lf 56628540137507) (lf 138553766936676) (lf 56628540137507) (lf 56628540137507)) (lf 1827023) (lf 8855504637150434525356) (lf 3408241))) (node (node (node (lf 40133852274697) (lf 126454038577176) (lf 40133852274697) (lf 40133852274697)) (lf 3691405331) (lf 6107586587) (lf 2056315)) (node (node (lf 118209782161559) (lf 13893025846) (lf 118209782161559) (lf 118209782161559)) (lf 140200551866543) (lf 1859683) (lf 3211535)) (node (node (lf 18143888220177) (lf 125357748158536) (lf 18143888220177) (lf 18143888220177)) (lf 99135754527527676485861384) (lf 136905372803241) (lf 3539273)) (node (lf 10920940896786848227366) (lf 5839167571) (lf 140203907735787) (lf 3441021))) (node (node (node (lf 1187975) (lf 117658213859356) (lf 1187975) (lf 1187975)) (lf 12752183462) (lf 68725718491165) (lf 16846250171)) (node (node (lf 10805780631) (lf 116560715481146) (lf 10805780631) (lf 10805780631)) (lf 11806208975238779568160) (lf 13134604257418382426180) (lf 3277083)) (node (node (lf 106113677861009) (lf 16107044943) (lf 106113677861009) (lf 106113677861009)) (lf 1679555) (lf 16040943843) (lf 3424599)) (node (lf 837765199746654370) (lf 12544308436063486623812) (lf 111225344864161882050265136) (lf 1409031))) (node (node (node (lf 10805715085) (lf 116559507521576) (lf 10805715085) (lf 10805715085)) (lf 35738222026781) (lf 9298167940976408625308) (lf 16980476124)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 1728707) (lf 131407277777063) (lf 3309867)) (node (node (lf 15235080355) (lf 15034138710) (lf 15235080355) (lf 15235080355)) (lf 5167947789) (lf 139104396091627) (lf 3457381)) (node (lf 12819243183) (lf 122610110881943) (lf 958563) (lf 14228185172)))) (node (node (node (node (lf 73735) (lf 100065759117336) (lf 73735) (lf 73735)) (lf 132503030833321) (lf 136904298930389) (lf 7852564565)) (node (node (lf 1745053) (lf 15302230116) (lf 1745053) (lf 1745053)) (lf 96114251527134608856825886) (lf 123710025212065) (lf 3227907)) (node (node (lf 12819112095) (lf 16107724912) (lf 12819112095) (lf 12819112095)) (lf 127008023060679) (lf 136904835916005) (lf 3440961)) (node (node (lf 127005338443943) (lf 138553901154406) (lf 127005338443943) (lf 127005338443943)) (lf 62127843385361) (lf 62129856929839) (lf 3539313))) (node (node (node (lf 1155085) (lf 139648178307096) (lf 1155085) (lf 1155085)) (lf 1499191) (lf 16846135515) (lf 8389615675)) (node (node (lf 7895918115861830975622) (lf 125356540198966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7084410014100092207262) (lf 7181492323) (lf 3326223)) (node (node (lf 10625473221738958618640) (lf 138551887888456) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8560262142083443769540) (lf 9150634525732254580904) (lf 3293515)) (node (lf 10920940896786848227336) (lf 5839151123) (lf 140203773485287) (lf 3359103))) (node (node (node (lf 1302663) (lf 131951865233436) (lf 1302663) (lf 1302663)) (lf 104465886920854) (lf 139103053766869) (lf 68726792364093)) (node (node (lf 972865490711134344) (lf 126456320278586) (lf 972865490711134344) (lf 972865490711134344)) (lf 12953567408) (lf 15906709733) (lf 3440925)) (node (node (lf 7084274890716363292816) (lf 16912449615) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1925327) (lf 16846250155) (lf 3359067)) (node (lf 15906218155) (lf 990910679573217476) (lf 132507192107217) (lf 12482723847))) (node (node (node (lf 14027071633) (lf 126455112319016) (lf 14027071633) (lf 14027071633)) (lf 1564735) (lf 69825364418591) (lf 14093884496544902529118)) (node (node (lf 10478164998020239958042) (lf 139650862661696) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 55531042054213) (lf 1071984270166999206) (lf 3195187)) (node (node (lf 15369347235) (lf 16644751446) (lf 15369347235) (lf 15369347235)) (lf 14832738501) (lf 139104127639725) (lf 3408231)) (node (lf 12819226791) (lf 999917878962077846) (lf 974947) (lf 1835143)))) (node (node (node (node (lf 1122439) (lf 13087473688) (lf 1122439) (lf 1122439)) (lf 106114751733905) (lf 136904298930377) (lf 7986798679)) (node (node (lf 47830433718291) (lf 16912842876) (lf 47830433718291) (lf 47830433718291)) (lf 106115691405471) (lf 123709890896033) (lf 3350935)) (node (node (lf 14966579355) (lf 16913031292) (lf 14966579355) (lf 14966579355)) (lf 1646665) (lf 132506789404841) (lf 3211591)) (node (node (lf 6715398561535624495238) (lf 139654083887216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 132505178579145) (lf 69826438324327) (lf 3539315))) (node (node (node (lf 112711552966797) (lf 102265050841116) (lf 112711552966797) (lf 112711552966797)) (lf 93694038668630720082395158) (lf 14967070875) (lf 8255266875)) (node (node (lf 48929945346057) (lf 138550679928886) (lf 48929945346057) (lf 48929945346057)) (lf 35738356260921) (lf 15772475619) (lf 3277079)) (node (node (lf 106113677910169) (lf 14362001487) (lf 106113677910169) (lf 106113677910169)) (lf 8560262142083443753096) (lf 7315742819) (lf 3375445)) (node (lf 32438747488291) (lf 14430134419) (lf 9372022478413690945710) (lf 3473791))) (node (node (node (lf 1695919) (lf 11544100904) (lf 1695919) (lf 1695919)) (lf 35737953443865) (lf 123709890928797) (lf 14020088513050138345532)) (node (node (lf 50031738724379) (lf 139650460008506) (lf 50031738724379) (lf 50031738724379)) (lf 12953452704) (lf 108203214782563847118798886) (lf 3506467)) (node (node (lf 8265006124671490523280) (lf 117661971955796) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1053962173398220994) (lf 68727060930667) (lf 3244383)) (node (lf 3288719403) (lf 52232641372183) (lf 1085498367919587536) (lf 1105987))) (node (node (node (lf 3422740499) (lf 139649252048936) (lf 3422740499) (lf 3422740499)) (lf 69823350956091) (lf 123710025195735) (lf 14093884494345342271550)) (node (node (lf 1302559) (lf 1695939) (lf 1302559) (lf 1302559)) (lf 55531042021381) (lf 1908841) (lf 3424567)) (node (node (lf 1876141) (lf 15436873830) (lf 1876141) (lf 1876141)) (lf 15906480269) (lf 139104396091597) (lf 3539303)) (node (lf 35737416622121) (lf 48934106603545) (lf 1007699) (lf 15436144742))))))
set_option maxRecDepth 524288 in
private def p2304747 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179c2f4837b0a920d7a0a2c14502a611aa594c43508660fc2593c37706e60cda592c2a505460182591c277151d2c8617582ed066d2c7e10f8a30963b1a3c34683910aa2093c0cc85ba96370acc15a8060935b0d4c4d64b1987220e2c2f34b17843e018258ac3af07cd2c4e25d84f488df149c26c446b88de0d442354b11813611c41f94b0f8aa60742586c6310cf52c2e05280c89613026c1f34b07813a0322582c5b109e92c0e19483e116031a4c3924aff87ea0fdc1de848e81a701c4069803495fb266431088c095f725ec31188c095f3148c3134af7881a0fca57ac52f0c591ce639c834a95e7032c54b82d4950f12c42828a87156e1322578c41f0c5128d6129825103ee28d2577c3af07fa0bdc1e78a3b098d12e625b84b9135d2bb62968aeb883e18b2574c5ff07992b9e050809d0d552a361388a8c95cb060c1294ab585ee2ad2571c60707992b8630a866115bf29941e64add881a18a256dc19b14192b6632d89fd0ba52b5e0c98a0c95ab0294311824295a70c3c2714ad18432083403045f18be20132520c6590edf29043b74a39882e18a2364ca390d911b2e30985630cb51b163d186c48d4b1a9436546af8d5e0132567c30f159b12c426e4a4f84ee0b72373c5210c491a8635086e6936719044c3864112462574527864313662ae43374acb809a1cec3d286ac959306641274ac782f62282562c1671419272600480831392094c0fb8250958726fc0db46e58f461b92560c1b705a626fe4df86e4957f02c41294abd84de2af2399c73306952af609882ce9577081412f8031036e03344f0c6e70f2a1b1a3a0c9e10e812ae62c588a0956f1dac3714ab58962131a559c0af07e91096212862a95630bdc28684d0953b022454e4aaf899a180c1e74aad85ee1b32555c0af04a12aa62098628954f107c552c5290c492a8e2018aa18062033254fc4230c511cd60c9824e8d370d2c34d873485170624145824083a707cc0b681d2953b046c0784a9b8ece1b2254cc253049e026c13b80c705962a5e4df86c4952b02bc1294a9388a619aa548c4bb062e146427c43d38a420f4a547c621031a0902546c63704f2196c4e882cc9517006400d8244951313242fe865a950f14140c681ae93cb18042fd89e4950b09a41338651023603ba3a5c18d0a1606ca349c7b90e95079e03681af036e079c02686ad0d261b6c39d813700620e62541c04d05321c3e35987870e1d2a0608c8a7f80ea018253ec47f077a0fc253dc2850599277e4ef870694f3272c3d44a778c161a2a53ac30107ad084e112821300c129ce1d4806094e301d40f8806094df18c432d43d3862e290c30784f882bf187414285990a120f4a0adc15b00a2057a536c53d0a86131a535c11f087e123a33fc3af07c919f633f85f50cf929a631e826294cf17ec300867a94cb1ebc3a1c7a30e85298e30e828f0485298618284d894bf0c5c1fc4a5d8e620d2a52dc2af0562018252cc4830d19295e30683f294ab191c32689a48d3f1a7c39c4a3d853a28f2529c2ad04a1269e48d8807134d29461ce84ac949f190c322835e942b0aa415580608eeb28543ba4a4d85360942525c4bb09b11b563d686d494930de41bb8666948f108c3164a458c82199a521c31707e929063ca87b0947f0a9c3454a3d853e018251dc76f0f2a1d1251cc7670f6528de0f78a35822e0182519c74901f21b6635286d8946308440304a2f8f1e1dae3d6876a945b0a841354a2b8b0219a2366c3af079d1aee35d87a70d9928a62c386688ddb1e9c37649039206003a513c17d125d106e212841b12d128963f7893d00c11db63d1876c918f231c3ec800e944708842f349e593ca0b32510c5170c49287e50b862711f624a430b892f0c2a24dc4938a210c86135c50f866e944323ec4948617125e185449b89270cd619a42b98a1f936624b250ec9cb0dc1286e08f80ee943310243144a178c52105c4964a158f721e32509c28f0cf51bee37d87b90d812846026834b0d5e283e3d38730941b093c1298121016d282e38982ce941314943124a078c8219a2502c5250c4d280e28b86269403274416a49ff87720fd24fec7ab0f1d27be4fd878c93cb19e43dbc9e50f6d1c6e38d89ef0cf51de63d187788e0b1a9438249fb8f721eda4fcc7790f461ef24fbc6470c2127d608d8089016927ce09882d493e311c433b49ef8d4a1f0a4f6c7bd0dff1e8c37f49eb8332093c27c84fb097e07ec2de49e987ca279e3de874f8f461d3a4f2c7b90e25278e1dc83f093c31eb436149df8f721ea24eec44d0cb91e663cc860893b7111432c49d98e461ade026869f0d6d275e0a1815500c11d1e0fe85e88d471a8c3a349d583b605a40e949d3859e274638a87ab8f5a1eaa20ec41d0c51273e1d584a8937726ec33449cd8f721dd24e5c7b90df5272600781a1138f020c12949c5801206024e1c16b098527062978626937f1e8c38b46ab8006013434a87a70d5d1a6607c80f700720374355869780061a6434b49bd8f2a1dba4ddc581111526e6352871a936f1c544dac7ad0e8126ce229846106bd26c60288053056d26be001834b0d2e1e8439949ad86ba11b2379c6370cb5088e1d582230bcd17c635687a50de504f60a5813d00c10d6e1ad800e87a7063412c84df0c0a09021e5c3cb0be20f4a4d5c1910b36137a4d4c30507ad269e0468173001d) (q (ReplayFast.packedGroup 6 0x19ac33786430c8a162c4874b19851e1874115825d14c6241c120492391f62c6449189691066236c42c822b04f204c455e87130e2e272c3628ad5154625dc49a840b1305248e5b7892316ce216c46e826f026208ac13c82cf0e261c5c4e586c515aa2a8c4bc8411126d2d9e5b38b6a94bb09e41158131157a1c4c38b89cb0d8a29725b3cb6704f208ac0988abd0e261c5c4e586c515460fec335866f0c82190c322858b14ba0034005841f0ead2c6647d8923163220cc46d8859045609e40988175157a1e84389871713961b1456a8a8f1546021c0418977132a290c49a4b1996322dbe41a866b0cde190c322858b16db003400587a296332c6446e8b6b8cd619bc32186450b162da6006800b118d2c6658c885b16cf19ac33786430c8a162c5acc00d00161e0258cc279045623ec0988abd0e261c5c4e586c515aa2a3c5518a2c94bb03340638027005a24244a18987120e200a516c8fb0c4a27244cb8521126d2726335866f0c1a190c32289b30b16298c006800b01361e5417683f4924725ac48fc66b0cde190c322858b0f9700343e54889921622244318861107221f443d891f103e219248fc813045623ec13c8abd0e26272c56a891b90e2103443948899216227444f88151102222448bc81f1109222612e883b07f62384444841f1129241e0c48906922700c4481490f801a002c3d0490b8c522272483c18515cd240e06486fb14c523fe381873707cd23f61c289d9062923ee12c825b1025238641d826f11052226098888904f2220a454ca970199222616787170d8a0334433c0311115211628d8624903f19bc335862705b20b7c32085dd03de0aec02882289007187412047eb855a1fa632682688fc3193451647df89661e623eec8750ac621e23edc4390f9b194413647cb80161e6a0f3c00b0f39040e08181e68f7300144e447ad8c462d62007c803001d1e9e3fb87a68f4b202c3d247a38f8e1e8a3d0c8070f411e7e3ea879e8f3b1f6c3ce479b8fde240a3cac7f30f351e4e3ff87948f031f2c3c9477b8ff61e023b3c80f0ef51d8e3e687668eb71f443b147578fca1d6a1afc7eb06bd1c463f48756802b005438842ed804a0bb2170c7df05c10c761c6831c86330e3418c431b871a0c6a3acc7eb0eb10c561c2831486270e141894311870a0c4218ac2e506290c4e172831286230b94188435f8fc20d7a006c00d06bd002e005835e801f245c00747a79216003a3d2c91f001d1e8e40f800e8f43246c007479f9152003a3cec8e1001d1e6e483800e8f2b244c0074793908a003a3c0c90f001d1dee491800e8ecf219c00747639112003a3adc8fb001d1d6647f800e8eaf23f400747118fba003a1acc359001d0bb6176800e85c30b8400742ef85de003a1a7c34f001d0bae175800e85e30bc400740038e22000a368c7110da10d2e3b1834a809b1d8c02642358f4208d235ec7a10d791c863d087208d6b1e9c35a47538f4e297234ac7a70d291aa63d386a88d5b1e94356471d8f4a1d6a375c71d0dd51b7e3d186de8e531e8c39446dd8f5a1b72384c7ad0e111ae63b386b88e6f1d9c3a9472d8ece1cb2395c7950f251be63ca877a8def1e5439545478f72151a218c7b908611ac63dc86b081031ee404046098f3e182236fc79d0c111b763cd86088a8f1e042a344318eae10c235cc75908610d2e39b834a846b1be411a46b58dee08d20b2c6df02c91ac636e816481031ae4040404d8d6a0132356c6ad00991a76358804c80071a7400141e78706079a14bc205052d11ae58c846a9393002c4e44ae780322b9a55dc51315752abe30b8aae96430864590473187121cc225cc2e909712bbe30b8aee96b30ffc5ac4ab18c2e2ac24d5c62113550f4e20883d294c708ac53145a9871216a22d3c3890b4d16ae1c485aa88f30e1c23c447b870e11ea18ac01d06290c4e00e831286230074188439987060e621cdc383073511f61c3847c8153006405440a78032029a5abc2ad16ad29c61c88a7095030e3c540430785d60c1a01ac01f006902de01080b6816b008405a41a1804606822ddc3910b75067e011819e891f0e3c24743c385de0f0a184c2eb061116f61c885bc93870bc44e144c385e2130a248c38f092112361c7848c863b0bb418e431985da0c622dfc3910b7d0c6e176831a961f07d458740d3803e034a535c38f14d527d601089f496ab0e3c1c58b5496cb16645b1c4b109bd2d86574865c96bf0a9c16e4b5d8906129a5adc31709e92d661d780a507c91ace359804c96af19343484a0f88f20d2c507875c8d2b1a540014b55894a25125a9c2f706551c1e3dc8706946f01d451b4b51816209425a7c483074a102c25147998f721e62107c21d041e01825a6c1cb04d11e1632782688e630d2c2d387310f4e1e12378c1c50d3f0d2c34f86f0969702cc1284b49886e10cc3464b4786f60df40ed4b4595be1972126c021004609325a1c64f039a09a25a0c5af0d152cfe1b9837b0bc92cf623b847314212ce659c804c9677164427e4b398d5a1e9436d4b3780a6014415d4b358b6e1a2a599c38f071612aa3c3c6310cb91c3e18b83f6852f080410382970e1e0132359c7870d6529de2d88a7716092cc621b843904d52cbe2c185e49643055416f446b964211aa185c2eb06152cb628e85b10bcd11b6079846c94af120c2058a570d192cae1d783cc88d7) (ReplayFast.packedGroup 6 0xbdc1d7861b079e1cfc3a4874513f61bac37b89bd03620cbc55881830b8a093c13b867897e3107c3734bef913e216c5c5c175011e1e921bfc37f17152fb62cc86190ced15762ae84b309912fae2ca855d0b9911be181846e97d32554337866b0ade15fc322890e97cf0c0c28c84d897cb186c4bb4be393de17325f0c1fb0b792f7632185730cd90dfe1bf8bdc97bf09fc55e4bdd923e22425edc2df05b20a945684bd98306026c12b4b8f88062e3a5ebc3a10bd12f5600c801701912f2604f8696975b2eb41fa471d850e0a2434e437f86fe1c725bcc76b0e4d1f063a289bd09991c76337866b0c8619145c2858116aa162c4a8800b01310dfe021871d0f8217045bc837e97432f245d085d097930c3c30f878d0f221a4c3948b9d87c22e741964a9d8b320c3c30f83af0e5e1d543bf832d06560f841f384dd072a0be4239809f0971207e37581b686ff189c337866b0c86191426b858f03020dfc00481670132094c54e80fc8f8322945bc881e8e3b1c744518bc10c4e1f645b587c0978318a45c1c40d11a51c7638e8bc117922e0a5e9c5490b752e0e337825f040a18a431384d709fe2e0c38b86e5035e060c5e8c24f04a604845e3c083016d2e0e33589b304fe190c337855b04be08145e38abd083e2f3c01881b70dc61dac55888970b162e0a5e7c88b108e2f360ba808f0ead2f2e09888509793081433589b304fe097c3148627081a104427f8bc70e2e1b940db803112592f1e12f8abd178b22545e1cb1910a12f06337866b177f190c3228bbd0b1622025dec8af001a002c3cf4bbb85a62ee64df81ae976f1a4c3604bb5936a0f2a5d9c25104a607dc5d8c16703412ebe4638175110528be51785cc975b02cc24783f09757023c3ce4ba983ee06824e3c183138e28325d3c63d0db52e9627a84f903f216f25d1c167033d2e861c984a908e2279e33b89e707c12e7e0f885ba958b0bdc26649138c7a09fc3e3c2cd0f6e1b6a38ec8170f8e20643138b9b0e3a2de43e0c66f09ae06040048ac48e3b20a41d7862709fe18a41fd882b083e208438e88310a361494417882d0c3e0c3c30b82f7096213343b487710d261cb41f08b9d06511c76314882b083e208441483af0c4e13fc1fd89130e3a20b4501882f061e245c30f863d04fe166436d87c10f7e1cdc39583e10ba22e76238839309511c7630b82f70e3a2ac43b886a3079d2e6e314840d1055245e4d9866a922708145bc88148e3b156c33746db8c32166433c40438086245c41a8913134104e605283af07fe097437e8703136a2a6c39b83cd0192031c3d6842b005a041409c847b0e3a1b6a5ccc69d0e420c4a5cbc621031a14145c84b958e521e425c9c18d172312c42714b8f8a220bdc557491391ea244c4d2880b12b20b7c16c8a150432227a0b5c16b0c21244e46e89850c5209741fd840d083e25e449b80a51225245e48b8b8a971b16043374b8b913a2d9e4aa8b66971300c428981b6970f097406680c7005a2b9a48bc043122d02061d9809d0101247e49e891e970b223c44d857f15492e0e3358b818c8a2dfe4a48b7d801a002c3bd4b7b87660f3248bcb79046e245a5bcc66f16ee076416f4b778cd6191433789238b1615dc0f3c8e5001a079a021c043113a010c4aa892314bb05d438dc08f0f41010e02188dd0e36227a516c52111131044312471b92d609e4115883511f61c6c4448ad5123b25e4206898491130fec41a870315362614206841f12f224dc05288098062032238dc279045620d44ac8957123a202447d8a5d15aa2a3c4bc8a2d132e189428d84ff133a08144c284a708e21c6c24189a48e3709e41158a8f15aa187431e8a6304820624444871b05a5297641a87030e6e29744d28985094e11c424187ad12f1297637f87bd04f2187431e867b130a11c42534889880600c4050863d0c3a09e452e431d8dee1b1a021c043063a22245b5c8cd16d522264448b7582ea2dce04787a296ab05d45a9c08f001d2c660ba8a6b811e1e9a52ec13516321acc47e82f90ec20cac392872713f626d433d83cb085611e24e4c51116a5222647d866b0cde182c306862f0c82190c32289b30ab6162c2c0858714ba27244444a5d871e0e2c25489449393187413c800b001a003c3bd82050a1e2724176861d0456298c56a8a8f0482026c3ca8793030610341fc84fd091e016c2de488991f6189427f8b550c3a09e4005800d001e081444489c98e021bfc39587bd0ba619ec1c9847109521e9a444c22b15aa272218ec043063a2334491431d80860c744128922863b010c47d888907f6248c15e823707220e3c1c5805d00be212c25482b70639222602189231666251218ec68f14b9010e444831d069a015402e8355008603c607e808f01e10c764418815063a23ec5354b6f8a36189a535c2790cd619bc31786430c8a26cc30e8a6b0dfe1ef433d8471154a0dd42548894954b002c006875a94d709e41158ad51126103444a431d902a1f4418e4a518c1e0fc218ec8fb0cd619bc306862f0c82190c32289b30c4a0c745b78882863b2a9429685210b1e0de41ba8a5106fe03f40478a9d01e229ac1f98051063a00d419c4b6f850a18745b786ff0f7a19ec23884a711292dbe115828515aa298c04d8b6f11252dc64fd867896df19bc1fa83f306362114510858f06ea0dfc2568a6b01f9222611b888896cf))) (q (q (ReplayFast.packedGroup 6 0x1366127825304ee026c4f4867c860f0c1c26c4cf5875e0f82679c32909ba33c64e6872483872f540e14cef87720f5a676c09b07ed33ae25f861099d3180c2674ce78962273426e48898a5a2222672c50309623382671c5330c4d1dd63ba84dc99c31d34632c76b09992dae5b588d29463337c6328b25027628c416b4cdf8292337610f82de99b7190c3344cd9875e0f341f08cd7936a1d3266ac6a30e05334e2818c9d89622bba5b5cc9d16d6220a64ecc9d119a11842298b690aee220a668c131079a333e3a080c6993b2334334866f0c8a190c2308b68975f2ebc46786171939231e04888c6999b0c3c4684ccb996e1732664c3e5176e031a5d7c091175d1df639b877c97532ea41284cc78a56189a662c4610cdd330e22e866a998315243344cbf84be08145c44c9399261a2265ec9bf036932ee56182d4983709c460d4cb98a6618aa65bc72b0e312b7e30a844d15be314a5d5cbab110932d620489e297e707cc5f94cb381d209aa63ccad518f21eb25f9c16d03a12766312851b0a5a0c6a2e4c4ff130a32cc4ce85c910fa14cc291852b126e265c4c78cb5138f0bdc30b84b10806187c1878aef0d9a1cfc3a289cd0dee13742e283288b9317244ec898e8b9332cc4ce898509fe02e44058617196e265c2908937080600c417b8cb90dd21dc45c787490e8a1a9437b8c7f065e23d456e8bf304ba22fc55885c9138e06c25f9c0311546049c5f981b699731a8c3668cb4996f13140d18cb3130a136c57885348d5303dc07c810900721aa43574cb3930a13fc28d852d0a4a265c49b898f096232ca65acadd12f132ce17b861715ba25e42668a3b0d9927660bf889e93570634310873f0e92273435289ab09c6031c60f80a5014227641884cb1822a02d2657c3a5067d32b637c87009957009c0664ca98c0219e2653c3b5076e26ba23ac3e707d20edc34b873308ea1a72652c0a3013e1aaa651c22d045e1a52597c21d07462cba650c48313c52d0632782ad168128065008662993f158c64ec88302fe235264dc60d07e1326653789fd93fa1732580cb010659325e0bf8882983709d4441883f02ea306a64ac50b061e187c195832d05e60e4c26c85df095e324e2c884dc992305d462a4c8f937a1ec432d4c8d84360b7a0fcc4f909ea07e40cf4c8b881a1892644c3cf190f1d040644c8585ee1444641c4c70c060f22640c3a5083e12b2368c6d10e7131fe12f8131154531f630a83b1088e317432e4c7b881a2d7263cc7370e0531de4bf8add12e531d628b8c738f720262638c89315ba2252637c0b1077e290a366c3ff0d9931b61c1838518222e541964c6b8dee1d124f9c20513e531a612e825f11492cae1ff8b2a81b7036c09480f698cf1ca43d74bab82ea2eaa632cb2505b1318e3b684d098c308ac1478a8f13da2e9a62fc7af0e860f2a62ec7af0e860f2261fc943187d316e496831712dd316642a808f0f25315e16c82df04322852080c27d02020b3a62ac08f0f3508ce11884b50db907a611983b30db9078e0f481e3035d314e31b827313b90406080826498a3078c39845978966131a145c22b05150a3611580a1051908061008596989f16bc3248688989b023c3884c4b8e6612d434b4bfd8ea60a4c5fe8a10989307fc14382cc988f1dac4da82ff155d1e0e1158a8e8deb0a3c33c420b8dea082a2b5c56b06961e0a622c3b10791310e4068921142131064008915142130fe3fa8909142130f6101813505a930ee2ca867894d729ac4284c3982fe05e461bc75b011e20ea61ac17f11012f5625a84c8911b2f546058a10910f22343e7888714211fe64a3890d0ff22842619c3bd0c2130c6337857f0ade30be322837e985b1a4c1f34ba185be2e8416c49078482241c1214c2b89061a3a614cbd90195309e01381b6982f305c27b45978b2e17325eccbd903690a36146824295972b2c1cc4c2592b2003400587a48f9724f43e545798af2199a5bbcc1d16ed308e1d084a89843026c5724c1f805a04bc0664b7d8b02162c5be4c1d8af216145bec951001a002c0074b77931625242bf8b7c852b2ddc4424293852a0a4c3574c1b811e231a60cc02d026a03325b6c8250c8619145b64c17830606ba60ac89502fe25f2609c019002e032a608c383071217421b1c36506c60f2a607c2ef05e21842606c75306d70f341b583ce98170b9c17183ce981304b413e82ce980f1a543ae8478980b04b408780c698070ec421583cc98030e241c3867697ff0b9c1748798852318f41488bfd8b3a19e2021c04310fa19bc33586430c8a0dfc2c5885e86ff21b41bf4b3b83062cea5cecb9d10bd246e1fd83cf075e246a5fdc87517f305fc42f4bf784de2fd642f8839173b023c48ec1750ec50dfe006800b0ec5010e021837f12d620d44d08b9d133a189c502862909fe14b428d898f07f624dc4cb861705ee00c425884cd0ee21cb4195830f12392e861528212973b22fc46e883512d6189c31484ff07f62e8447a825f040a2fd449b8031103e1cbc3a4875517ee263c5018997130a10344bc83af061e187c5ce4bf787f6185c17b8985081a1b344bc4bf5883e26125d0c96b106a2fcc5d089a5054e0b625f9c1fd05bd2e8631e862907f6189c27f8bf3131e280c2948997126e166430c8031130a10344bc83af061e2e825f9c63d07f613fc30b8985083e103449b89790062) (ReplayFast.packedGroup 6 0x334e3d58c538c2a314a64bc391071e1a22124c22b051e0922625c4b10a02137a619c82b12c22ff61ff896e978305ec40a463f8d661b3c50880e30c7e099208dc11b016d070639981c10d392ebe240864b0d192dc61158271151e29e432e4b6b8336094a161c6310c3216645378c990f520b0c5b84b5b889a2caa5acc9b50ed62aba425c84b16b10e56318861b0ac6143450e85950b3a184c32d8d0b0f520e541cb89fb167a19ea53fc25b14f529ce0898a7e947725542bf856f121d103e3258c32816b0d7c005800d05de0bb43ca848307f20fc420780b491b718cc2b0865a91b30f3c46ac603098d234e2598c4a9197112467d48c98b720aa4345413b829204ea463c5ad097e2d6a462c5ad097e13da09dc13b00c1230e596886314e5220e241868890c716c434481250d1520fe02388da8fb32a3c0c6860509bd1f5e09380cc808f234c6968add008e2342110c21f0422088450a82d915021a34347864915f216ea3cbc5011a4d11d63b78a6e8643053416f4047808e218c313852b1a06334c46a420187f618a2023cc97178228ec46b86270a4223242008031118e228c052825d008e1a9406440479476235c31385211192146c46c8d2b072e0e545b588dd0a2e23542b18c971782100427f88c7114602943118baf0fae231446587550ee61e5c3da87c317aa011c3ec82fb064211d41f38201194d1f662b18623098e165c2fe86030cb20f94215875317fa1d7423d40478ee61d5441f88c311a62dac46e8a3b11ae189c28d88d90a2e23542b18c9717821484464840109fe231c45180a50c462ebc46687d9008e03fc23a84c70c06220c1f28ad108ee0b5c16f88df13b70aa44eb44759476235c313851711aa13fc5d78b6b11ba146c46c85630ee62f543da87550a4223246958397072a0e4c4698c971782100446388a3014a188c3eb88c511960bec19082f707d211d446784710c66105c4ed84a29a57234c51d88d70c4e145c46a84ff0a42232464b8bc1080200c446388a3014a34ac37b832f05ee34b651c88ce9a57097436380c88d5706240c286aa9a530bdc6444d1d8a42109a51dcd1d147618a2316c4ff0c592f065e088d09a3b232431488c71146325c12e818d0a16347467bc621014a10041878cf707ce181c3018245195a138a67bc6210eaa1d4438286f9048a18142714c818a3630aa1fbc48307e20fdc30683bf016a0484346433d99461aba039c41f074a0cf401a807100e63204255843308d530ae2d88a77160a13ec26081f7033d2f8e30383e6972b0ee42048cf697071884052830f162920fe41f8626943b2f8c33c4a01836a2874123483f992e231c451825d16d623745d787d7118a232c27f8b8311ae148428b851b1192235446c80310ac6081461582810506280441f8097119e100c17b8b95072a0e5c69486a50dd606d411d80c89a530bdc3a48773190a165c666c44714212e562e98b95065d2806102813104ea28044f98449089e1c5438c87ab0e56345c2e98397142130ae5c188d70a36236464b8521119232fc5c188d70a3623641028b6b11ba325c46388a304ba1b9438b8d2a970713fc64b88c7114609740c68c2b11b214b446480311a5213fc61588d90a5a232429288d5199a12c426d87d90636231c451818d0c422dac46e8baf0ee61dfc3e184df09c6164418788d11706237c5868471196a2b144674b839a5e1a243068b8307e133362588c970062231c451818d0c4209dc14288df1a5a1dfc26f84e30b221a3c6668d2f8906234a696c25d1a531bac0d94c2b918e228c0c6862109b613fc64b825d0fb2081469488c9063600c40da86e1139627340af88df18561814122809b014a23444698483081a0fda615cc97118e228c12e820509fe063469488c9006206d437089cb139a057c46f86e50e2e18845b588dd09be138c2c8830f11a230ac13b8d2b98360b32615cc2b11a534a610288c71146325c12e8b6b11ba2ebc29488d5150f158c5434d278db616645f14d258f561b8a5bcc4c716f20ca2681cb6b11ba14bc2958d0311b1347e295862a99fb148c3154cfb8c6a197264fc9b50791325e67e881898d70bdc5814adb8df21d12463c62919f6189c463851b11ae281446a852d11922704431862907f613fc01888d315ba105c46888cf061e0bdc1958c6b1a3d231e31488c7119228ee20f88d2918f23646928627063e325c46a8535193e33f440c8629118e233c17b8ab11476347a463c7d91432024456d88c69a4b18a46928cfb99f62062692cbaf15f2235c31385331192331c46a8b6b11ba158c27f8d25119e2ad43b886a305ee347c3144d25883a28643ec88c701222b5a691c6490c960944127848d016e1a3c00484ef034214bc2dd4d21822a094268fcbaf0d9a34765c188d09a370fbc1284cd38a66148c4648cd311ad279e1da84730c36166418789e69a330a1c1448a109a2f157c319865a9a2b16742ca8a109a2714b420c862a9a230b3c54b80ca993f2dac64f88dc9a1f148c27d4d0d98d60cba685c5630a1a2b62684c41119710bce1798d07888a0f5a682c599050e062c36d89f909c92b3628086190b322b325b2c50116c92b3e30d8599159d340e2b188d49a0329bc14289d299ff0bcc2634cfd8c5233ee21188d299f31df41f44cf787ea0fc4091808301692d2e1bb830a95ff1b6c2fe84dc93d30fdc57f81251695)) (q (ReplayFast.packedGroup 6 0x9744d5414b804a052a26cc61b09b12a761fe8a9c98eb14ac63a490784ba241a668c61519a1320e30a8c82994f18646824c638c2e318a19ec01706792dc612c8b708ff70b8c3fd4b1788022c5a46cc61711b132961c48d148d57006c35547d98c421f62642c01919492cf61c38b3c93cf185c64246638c26198a3bac4010ee918ee31d89e685cf0b9c65349c78a0e271a621c95b188531064a78c40946b354c51a4ad7800e2b5a567c501159d2e0e1fe8b829ab70ad469040738a5a01ca4ecc02513b131f631a8c7c987b097c61e4c1984be3062040c22f0101343612e8d0c91b7184c46d4ab58a062ad2124c61d049106ee05c81ba97cf12ec5f3446f8af611ba47ec01d11f92e165be8b84918f14744634c55812e31525b9c09316e52df62bb8b7c983b15cc60e4aa5911e2a925b4c8cd16d1243e4aa890e8637009418d4d5982da068219ec02d004e0cf26abcad51aab1c143044cd1889a33426a8c4b10c2e0ebc18783fd05ee138c56dcadb079d327e64f8726863b0c740654d43839a09b269cc5770cd12dc631b827916e134b654b80c69a1b06346864d2388a2116c0064d0d8a1633da685c95d001a002c3b349f38e2e0b4a4d6c25f13e5052e2dd831b074e12ac251814b135933e64b483b912ed3386258850309912e962bb866e86670fe419983f2941b354c5064b57897613d45d283530a920c1a18cc02506311fbe04182f0843f34341e441bb9382064c6718b571a16338457c87ef198e06ec6a8850715ba348c567821f147233e210fc61705ee087a670c8bb04b623c25c8c50317212b5e0048ad698371eac3304b5f81221e9a1dfc3bf01620fe2569c50309622b4a3fdc2f505f626ba3bac4b10a060bdc30b8ce11705197e17b86170999088618782f70c2e140c25884e3043f1ddc4da86cc837723b412d88b68327064c4e08d2e83271dd466385c10c520fec0dd82210cbe23b412d88b712fa105c56e8963198e25c41d7821f056a0ab45e3804704a62b7c0c98d348cbf08840dd86290c4e13fc57c85c10eea338c3fd840d0812354432f892d008e18dc2b1897f11d6258455a8c1b0ede34e23fdc2210c521dd43fd841716be354268dc64d055a1a2a3fdcce30eea2be431384ff04421fec5afc5c10c4e06e410f8253163b0ad45e347fb96ae348c67c89c70fdf23bc12d88b8844318a431384ff15f21dd467187fb1a56105c56e8b1d0fde08844a6893d138e25023f7c7ff0fde271c3f94b1d924e1f9411047d182f61f423fdccc7093305ec44b4211875e113457041bb998e06ec3fd8949131e355466381bb131e2be42e0877519c623b412d88b709322c7466f41bb8c52189c27f8af90eea338c0dd821116be2d5c68d8d231a5a23bc4758417138e33e2696caf91a36348c31384ff0c52096c45c89c71162105c6a84d2391d2096c4594d1b8c5210346a84cf99162096c4734cdf8c82330634682558d1207ec12a4b5f8c822be42e08ce30932065458e82550d112c76314862707de06e41294a3f87de2c72405c3531a8512663208af90c52331c10f82b5178e094c01181930932303a3fbc3c30c2112663208091010e109c30884c30a9e152c34484930ccd087e0ca8251163a048e0918bc6842306ec3138af90eea338c49b89971a9e08444bc81b902e6094c05887a4842313fc1ec880b138e25ac0488d2c8377189c3ba81bb0422202c4ac8a1519be216c2e4896b02e602443d242118c5217046638641192e3554335866906f605ec2c785490d12124c3fb41bb8b8206ec3ba8ce3043e084416b421f8ce2087c4d9817b113d087e2e08af9093218a41fd862709fe325c346868b08e2164451f8937132e22fc2588b1712f21024245896b00c2172410f885b02760b7258bc621061e029467c84dc947f325c6aa449980b2202c320868b04ab33042dd41bb854e09341538195163a0e3c31381bb0c5206541538b1d071e12642438b1716bd06ee51f821f037601840918254947f0a9c58e86290c4e0b746908a3f1a36348a51fc2a705ba348458e8af90c5228fc2dd835d1a361232641c6610f5e1d0c3b68c8293b70fb4344422184420b5c4ed82de8eeb338c4108cc7105a27044188af9105e1dd44154c9381221e8a3bac4b10c4e13fc314841715ba209c4148aef1926158c41a45cb8eea172a55ac6171569324e187861f075e0bdc30b864109620fec57783cf0ab61cfc33389cd0926324a6aac6410c5227046638221140e19ac16f82d706f6127408b8a1519be35540bd858e9aab0dec1ae854908d21a2450c848c9aa7008401182529aa323ac12d88b49a9f22fc12d88f496af238c12d88aa832b0654159824e8cbf0ab468d865e8cc7158c6478d028cbf19341568b57049e09440ca83eb0b76153c308411b8cc617b432f40898112046a6a6c6190b32158c28087970b9a09dc3c6824f139a060c6254d4b8c320a1c2d286788f2f18c42b187969a9321446a3c08f02e61e9a6a2c08f02e61e526a1c35d08d132663098563193111d630984749a8305ec4484d3f82f6224a69ec17b02e630da69dc44d168934e630a865d089a2f1269bc41f197134d63bd808f10a534ce323826a9a6311143354d2f82f6226a696cad70f4934ae0bd8894968b18545a2437986f20c2a23ac56308ea340a693c3d701220baa685c8f704b62302681c6130ac633ee25885010991) (ReplayFast.packedGroup 6 0x2c7a4f4c0551b19275e02a8d229357015453940b580aa02d24aec0551461230e02a88c292b301544f4413b80aa04ea4aac05518ad253602a8ba0929301545ed400b80aa002a4a2c05515a1003602a800c92830154592493d80aa28da493c0551635239602a8a5a919b015450a420f80aa083a457c0551469084e02a821290db01544eb482580aa28f23f3c05513d5018602a8060827b015409e475988b215dc685472d80aa2cc4005835f181d0e3e1c7889c8d77100c49646a18a46145c43a45ad8a46148443444bf897e193c2d645e38c861914487445f8d4206ca1c8c50f09910e3e5b3846108a6243c3218d3881c701f407186bb01510e362928c8a871716446654381956e32fa1b2cab709990d5e201893486ab26544bb8935152226321a6c6bd01510c864ca852f132508a61c882d280ab36a402a886c844f0c3c1f042178ace046a02ac05512a9051e10282cc81ab1aac12240c586ca284202fc275135901760c68b6480ab251406288e500be22bc113828501aa0d341aa8357028e212c02e8055153e20940ab81311666107c20b89271ad624f202fc94515ba0314472834d06aa0d5c0a3884b01aa178c41281310c520fec31381a300be017455d8bc7124e094c2908bb0828f251406288e515ba250410b8147104a08a457889268453035420081271575085e56e8941018a23941c5838f166612a420f841708461194493893d104a256430a80d5088a32fc6cc8b2a818b068c06a85c106aa017c02a8357069a2514062884b0642023c3ac8228818b085c412894515ba250422f893d07fe031445780a50e5a0e040188d0d01922534361838d136a252430b82f70d990e0610b882508be24f44a28add12820ffc06288af01aa1f9c1c0838b071e249c20f8bf1154e12ac251894d1292049c2228617096226ac595445f94722512062c0c5104a085e10b8944818b251422f895d0c520fec31384ff03462b7451c841f128224f449383af00620312396c5e3104a097c12e88e5115e1cb44a28add1282178c412825f11ca09744578a39127a0ebc5898927080200c406a85130346031654e838d1292185c17b88cd024e0312466c93d034603542e0805f00aa0e2c1c784a905be11140fe822907921d643a480830dd62b940d840c5947224f417b86170c361004366873f0e921d144fd86a50dee0314195809b07be09445268277119a18f433d4a9d947224f4313892715ba250420080d50b821f9c1c0805f00aa253429a8a9d02fe1a9411482df024e017c062809b04a62da60bc81a096272bc44a249518c2a0bdc2b183c9111f299432c46b1896a1ac20b6c16d033d0e4665b85d0871b145c589422796d2257210bc423071903564a883910716035410b88e50bca086c447421792aa03544a8838b0722089c2978216844f089c457886d12aa03544a8838b0722177c28d852d129a249c4a28a9f15ba2094686894096d3017c02e838f07221a3c64b864d056d1ee604d83e8844f255406a895107160e44113851b0bbd089e1c580d5072225442f2805500be0af43dc82268bc72a7c4a242178bc6085c4474a5194a213f2577c18d047d200e11588028eb305d43ac472d88be257206ac0d512a9117e1c783911b4d0e360a98b3281ab254406a89490afa223a06ac88f1b5625441aa8b7d184a03545b7894c81ab156c06a892715da251206ac0d5071a18c4396893d128a017402a838b071e2a7c20b84a31666117c0ab472d8a0a184c1c5838f156a0bdc3b8876d128a1cb43d78a9f0cb2209422280310806128c195840d061e25021c6c4b10a0a0e2c1c8821b0bce18a42968927128a2b7420b894115de24f206ac613071a03544a6438d92ba325c305838d0722146c27a40d592ba0d3464b8b690c9a0e3c1c8868f04ee068c02f805d09b6141425887b9115e0adc0c686210456323431484c901aa1da441289cb04ba09023dcc1750f721d626d5c86d1b5305ec4474da7854e1a3a589c38d07222c4a6d2ca7b1b4727445374da1888a128a6cfc4650cd5367620f840d063133ee30a861312c528be5178cfa9b37158c45b449389261a226ccc6a30dd1091e287861305fe361a11fc2470bf608fa4f0c031080606d44f080c89b2f066c127473d8c0a17dc12041f183e216f21ccc73d0731365605284789b2726344cd85631341364643982051301363e2e08d890a1a21d26c6c58b0aee00326c5cd8b1b1a2624284898a9b1b141428789929b1721d443c850110ed36266c4850f0a2624ba6c4c98b0a2224ca6c3c56309a136163208d838cd20dec3354d81871201343c481af040a16a2401c28f10051fa615087e8945f16645174d7f88ca245a6bec03f03b535ee2f383750bc135e618d83f89aef15bc33741eb8cf607ac33b4d75805a032a6b9c65101d609aa3c2c54d0f0935c635986bf015135be4c88285116d2ce622683af07fa2d121accc0f06b60d643294137967204da3d2c1670f4935b637d82429ad70814018825f080622a645482d29ad3189c6b3c5c917dd35960ba87a49ac72adc5584d6184ee09e4346864d107d357e258861d031a1414271877f0ef21c143de8d5d94ce2a3a68ac0310dd61d2a682c6170e920f3a612c5830ae230922d6c1cd0ae216b42ac49ab8a1226aa0a5c05302952a762838a9c8443187c1104b698c9a19243258b688047008c01284fa9357)))) (q (q (ReplayFast.packedGroup 6 0x5d412880b10ec539a620886289ccf225c732c1751a69398e29288b698b7059c5b94bbb84ea2946408881502ea2dca0d6cdff1c8a260c5e28a51035a097c5c3cd2b10e506b669581ac94a309dc142827f116a0f4e02386471a66397413441ad87a622d444a8873026203cc0d681fd1b2228ac2c086470c8a190c337846903eb2d1c1be8b3f03ea27520d6c2d30e2e1b14551892d035a34b45c380a5130222244b741ad98660ffc0d643d3826203cc439889502ea305404c808304a2094c0fb818303422dbc4c08d910a1e2eea0d6c92d07f61c4c38b86e514a2026c05f81ad030606341e9897e94a327ec4e58aef12fe316c5284bb7962a2edc0644d2d9a5a0b4a5c3c90912860b4c38a87170d8a1b940bf897d0a1e311c0d78189030a2e1a730c173001d397e0dd88609cbb02146a98e5b82d2303a4f9c6c513e53966421808f05c1395e69e8bf49cab023c00a4e53936a17b2728cca3120d393e12f8e4d8ce621ea574c17b10f517b62f68ae89c9707d42df4e4984be1b0c36286d5136a1c5c07c83cb059e312461e85889c8f0dbc3544e459bfe20aa5d4c08317522afa721c277050a205c128824f0106059c3d14e418c8e19a43358d8303ae15dc3ed800a9c7f09dc13f88190c8e34cc334866b1b0610e43c28db69c7b191c3354e3b90a22f2c4e9c44d13a538e637c86c68be319ac6c18b3108d108262f882089c6f15944694e358e3e0c4a719ce130cf12bfe2cc89cd13f62bfa718c119091d38be1848cee8ce705ec44e45ef8c26096410285631b49057e12c828502bd13462ad8ab082bf19cc0af44cb899617bc2684e2b84d238ac1364b11939635745888aee993f272c4fd824316222c3259dca43062e2cea194c50d05ee327c1944e2d913605d4046800e9c5704740774e2782d21e7a339c6731c4e18045474e29811a05d43c04e278b32142436d867313f21f62339c6ff0f7a1c0437c818d0a1219cc36d467d8632382a0afc2850b3219f43e187bf0e0a1be40af4b63831a2d8a712c18d1005388e4fd89cb062e1c3c59dc09b14a1299e238860f14ce19f459d824094a308fc12181830c02299c33c84710b222942710c18d15a5387e0bf889493a7185413a89d30f0d37860ba8de09c2f05e43cf46578cae0f22705c5171c2d1afe43d88f304b222f2036c06d026d169626b8668814f27344e58285031a2a3c6ae8aef0fb208bc08785a5014e382c35f4e1d8aee386e00587569c3315dc4404e17897607e60fc816709f138562c38dde9c2716440c184fa9c230bfc2664e0f912e0bdc4454d5d939627ec6ae4e0d82f21d8a451c28504fe228a6f5cdeb12d1382e3598203035d38260bc87a0985b026c6164e0783923562702c7270655380e19a831a955b185c55643e98cfe0fa418789289c03021c3084dff912a37be0ba8dee9bfb08146a64dfb840a244a6fcc0af12b22dac04682ec9bef02bc5b58de0826711041e1412b989204ac167813305a937a66f48de09beb02bc5d94df38136379a6f8c4b1131933c6678832a95b70ebc17b8adb159d057608b815d057137be04687a69bdb05cc3cd46738bfa19cc26f4ce58c2e33926f5c617131937a60ba889c8d3b034412981670d39339617b8ce49bcf2ea41294de584d2093c0f98d58806721541878846803f007c019469d9aa6191c0468c0e8267080c38e412b825604cc34e4b99870a2e626f1c019003a2c543f84de1811a1e826efc6470cd1078e3988c49137e078a0f5c1eb0e6219da5abc51716ad377627f8b571b1d376e4dc82cc9bb305cc3d04ceb8c8633aa57ec4c115f9375e4b6861b12bd2d9e0048b669bab24e430d892a9ba7217430d884e9b9b023c6e64dd18122303a6e7c8e904be21c26e6c7670c361e525f2cbe5134536de0068db69b971924325800c966b192459a4d979b2e1e826e4c64d1965371e3378dc58b162db26e1c99f0c3625d26e0c9a50c32265a6dfc9870c3625ba6dec9a50c3625e26ddc89d0b0615c44874db98c961224344458986de004c35445758b1215d44874db780161e8a6dac8950aee2f6a6d9c6410d1501e62ef80790bc136c622d890e95fb066c27c415d80a60572019c03300c127f64fe865a95f72bf430c861d11712b1657d861d0c3622ca559c8370c3a205a54ac5f70bd6144456244f1952a13c45594daf906e186c41447598cd6360c334885d0eb222826d6cc5d0f0d2aee55d86190c3625ca6d5c8370c3220ba5a8cb510f41315e2058c569b532ebc4874da78c821a224ebc45113ad36662db890e9b1b15dc48740e3820e038a6b5c9770c3e2652691c2ad04ad275e22d840513ae002c17689e2996f002c0074c97881612aa62bc31707ed3096005800d0f292f6e005800d0f4d0bae005800d05d52e86005800d0f252df62d8888294e30cdc2f485df004a29c25b3c19b14192d962308453121d2cce0068756964b008401283f4963f249c346868b09162c6e2da80608297052c0304b139576064c51b4ad192c2119442649bb937624da55dc9990c3e25ea55bc97f153b188445a4a9183fa0b2a51ac411083e28d2518c5b109ed27ae4f58a3094e7213c30f885494b724c42008972949b2934434850310ed29362888505126128f64c9861f12e928de43b861f10e128d64bf861f12dd27ae31089ea946322e43118972942b224c30f889893d7187c459405580aa) (q (ReplayFast.packedGroup 6 0x1be457787d909ce02942858310941f272c6ae8d9515dd02f630a8447076219743d489cb15de02f45a249ef8c6218543898715139627ec6ae87ab15de19e432e80a50142167c2258447141d1f76016803115951eee60089ef18210e561ca87bb10fa26744cb815f117d1eee1ca86310fba218443c8877050a1b6c3dd87ab13ba2fd23eec3950fba22ec0d88285185a38b441840a7850a1c4c38b89cb139a35743728aef17260f7c05347dd8c6218543ee88b9145e35344174d5182ea3162517ca2f0bde312e4c48bfb82fe2262517c275012621523eec20502be142444087dd144f05fc45b47dd8ac628ba1cac39510fa1f7443b46c98d92031a3eec8790b3218c430a87dd1cda196c3d489cd13f61b6c13b824f0306312c5fd4395872a289c4cb89930c62353646c8b3998b205d444c4a27872a289c59c4c2d93a62fde42b8b5196aa226a4e9c13113a52ce605c83c511362d5459c4a27872a289c5a84b8b98fe2a5c4d64b5181720f1444f8b8b167305d404c8ad78106379a513c2050c62353446c89d19872399a46cc275135a1f1e4e889dc8c7708143e345c782ce1e021cac1ad072a39bc046817902fe1d6a1cac6290846204c41a8831105e37f441642d18006167c239873884431cd45a841b18362088472742c982fe2272110c2bd0362097c12d8e5f017206b456e82210c4e06e45e84221835a0af40d8825f04b6397c314841f07f62b746e7886904420b2443c4221875e2dbc502887710ea0c3c1108aad03061cfc6168252859306c412f81ad057a096c72f82c90c52107c4348add1b9e0fec31380b9072a1a845568745137a1d244dc873f13f62d9c6a98bd109d61364023863d04fe2fdc33c8ab11cae171c09882d0872b170443488770a6a2b5c31d8bd085930af40d8825f04b6397c33881ad05862704671839511b224c44998937143e289c28082c891b306c40d682c302fa236256bc251049e026c0c18d5091b306b40d882c3138223646974a658a1a323a46cc1b1080619c40d682c3057a097c12d8e5f13820e54532840d0c5613fc6b386311cda126430a856305ee196c3d787430eda2362532c0b913820af412f825b1cbe2b5c5328979132e271c4c74a6584be18c47368a6512e22ce469a4a658c6218542b182f70a1a196c7438a650d990b0e12f8671078a21f43188e6d05862dbc5f88cdb1b172d5c6ce8a2099b721a443c88751b1e323a161c631057a097c12d8e5f017221dc1618aed140a2b7443488751b9e0bdc1108b91030620e462ec08f14190b0e43b8e6d0c2a21e43ee82c31b16141c55388688fbb2fe43ee4be99476243c4d3c4610ccd23ee5f4846108a6243c51d8cda91ab143413a8c8e8d7f23541e841b183621afc47d89a697230ebc1fe8c5c91f7195c35fcbc1036306c415e88fb0cae1afa47dc8fb102d2b964e68ae517213a3e2118a209d1b2fc43ab4e8b913a291e0ba87a08b5b21ec2d68a469d1325dc5f8892a9d073a0c0d64c5d8c2a3172721c6151316215c17b8c5d889a31744ee4c8f8c2a0bdc2b18c8f1b0d2ce613a8b388fcf18544b8884f12ea0bdc4ee876f1b0d06c63f38de9036138de2b48b3c96d3185432d87af0eda2ad44c64aff8126214a4eec61504ea27723f3c1b10caf2a7c0d64227875e0ff411342c99a9a158c16482c2836306c441944cb8cae2ad20d8cbc103610e562918cfd1b3a1f9a15cc4470cb906c672181ad078a0af4409839515ba062c4178b6f16ce20c4102802b15fe094a015c813106a18a41fd841f10422b7441483af16de20c4501882d05ee185c5b3862709fe19c46a98823103a1f141e28183033a13ac26c88190c7a2da412882b9022e010c222846108a60f245b6873f0e921d1430889fb0dd626f41e1867b0362132c266807b08e600ac71b4b69878a2bfe5b984e58106026226cc9f7010e0bba0c5c1ad0c52107c4108add1052062c4188797140a026c416825306cf060c3be418b835a2b744148629083e208418784db075e189c27f83fb1026208c40e87c50b8208142cc8aff0a6a1e34272825309b2026c23b8d51162a062c3a886f906cd13962cc84db0306139404d82510c7707dc5b443959c8606b41e28615177618ec4178bf110422dbc4188205072a1034510882d0ac629bc3d7876d15610e564188821104620743e2867110520c641ca8b57105918ee5dd8e43035a12dc129809b0f2e18ec418479795da2b743148a05104220a41fd882d061e339458a463b840a1e5c73844b78c6218540c184b70f5219742268c5b102112de4e689fb0db620c45768add140a20844148ad310590d9e18785990a0e18ec2e885cd09ba0d9c1cb84b7142135462cc850709c91df62818d5089cb0ff41878b150efa13926acc04708463562706c17d1c193a1e4ba82c312e510be21783b301c93a16128824f0106316c04c4e43835a390c741ca9f1bd1247648e817b02e61d6a48ec91d10bd3566046809304a218ac12780af150a059c0dc879503e61e0459c8d590a421d5a0d6c1ad170d3a0609a86ae9cfb05d444a41ad878a37fc415825f1cfa06b44c28e3b1cff03cc5e24e7d850a22d473dc2771cf30944127808302ce1e9a5dacbb50d8539de38d88589ceb05d43cf4a5d913a297442c4e73850a22fa1acc08f02ea0d62738c82d1cdf05fc40a4d71803235c2736c2751cad39ae0bd887110c2) (ReplayFast.packedGroup 6 0x29363228b84941f31fc36189b50ed62e3a4f2c4030c8e1adc3358857088a2ed463f490798fe2a5c5ef48d585ee0a140188403036208141668c6d0e2a1c5c6238729065e0cac1728907141d20760188d89017220744c588b7131208143138add0fba2d9c38b87c505a604c469a481d903a22ec4f28a2f008e09bc46a4a2f8c8e19ac3348d8308a638645de49e59716235641e84651b3e2efc337481d8062100c6c480b915ba2f440c180c1036625d437189b5155920661028ac305991f166a9827704fe093c02384eb09b11e5e26d85350c4d00ae32b802a8e6319a43358d830ade114c5bf402b835a029c01588150b0228ac337846116d9062e2bb8453109500ae0d6802b03161bc454f87308e9f19a43358d830ae6114c55247319062205c0af882e8de319f42068a20831700ac0d680a7153e062a35bc4651c79062e6c481ad106220744118821102e20b471f818b10321adc1378811102a11946e38d9e8317191c334866b1b06114c6db8577102900ae0d680a70caa0af454f8831040a38fc56e818b105e00ac5e840a7814e195c6b488348d6b185c69440ad83fa1782053c0ad035a029c54f86b500e7107c4ec80728d6b06b443484cb8c62189c2928add10ea21c417b8b9117e9029e0568b6f014d0b4639787c306560f7c586416393721bac61e8c490d5e1ad40b181b2826f1d543a787050f7a38cc11f40a7835a02b457680ad140a029c09b81ad0de22b7416843e98e6203121f3ccf117250b461688989125e25c468688b685a306c44e986310c2a0f1452683e7167212c42658925115623e43f1892b031a02941d783ff047e1bf438087030e0a311c36e86f90e6e3414116822f16c60fa417e82d08997100c01884cb05ee18544b988b3096234543b984cc87cf0f9c4988925115623e43f180bc87cf1e5c1ff83af0c2a06c401882f707ce22e43dfc0a519110f9e01883ff1a1a0f9a3cbc973127e22cc3f8890501791bc633882851ade22e44558a4d080600c456e83e791560bdc258861511660c3c1958c650e4d04de05383e7026d132e17b8615075e0c3c1958727136a1dac26546ed8d860322062c0310e261c943d48c3d18123124197878711b6031209bc1b113a606b456e8e670de218a41fd862709fe00cc37683af035a18a41fd8add0c2a06c401882f701722f440b38df3191100ce42a884710a600cc09b803105ee0cac04d8ae50e491bc6449884f0d93023c0ba8794896f100c46a43e784fe011c13b80b9035a094456e83958112093c6f282670c9e381c5f94137875e2154423803319ca0f9a082c1310d922772053c0ad140a02b45b780ad035a2bb405382750f7e2942053c0ad096e0e540d68add153e18c40d8882f0f8a208c40b882d104220a428280a705ee0c3c16682cf18922e446af8203020a04da25bc395035a2a7c5dd882f0f2e026c25b8252872b28141428631035a19c43788b6f07291bc640b8d6f012620f456e8aed116622ac17b8b90872b09dc0d68a9f04a220bc04d87968183143c20182f7197e2d6437140ad815a19c40d681b1072a21f406086f0920f08140d882cd0e2e1b942878c270e521c4c4e5840300620bdc19785c5072e27944834a0f8a1e185c38a876b0e26272c17b8397098e181448340c1933a08141e280c117e2263c49b8d89080600c417b881f0e921dcc55747dd8dca06da378c0ad0cae20d235bc22b0c7a08140d882cd0e261c5438c89cb0e0e27ec3b5872b17d6200c145826304ca19ec0c2842d1562159437840ad872a02b443c87dd0d6e27be13a8bf68f172d5442b46b793de06b22a1c2850c6218540d8865b1a0236943d487af025a04d40ff89cb13f61db435b86af1ca219e43c582ff0b4e150c26749ef929e20045f889330806226c5aa885711ab04c42268e4918fd1f7674188308e6308ac31889cb0e0e27ec14582650cf22c342168730815b0e5405681ad0c6219c41e280c11cda2fc466d47bb82ea3962056c395015a06b433883c5018218c446c87bb0ac6399a3ddc63111b206b43c7cbf11cce16b45e746ed979a222a2d6cd63197d0d8e41e888102ea023c3cf40c194422a9c6ce8b56802f005c06083630fb902b631880ad10d6208c10287bb09fe144c2128924815b0e540568813035a18c42d68e8f10ea2e7446a8838815b18541ca81b1015a1bb43c782750f7f024c714883a8f1f0814318861503620b3438987150e2e27ec3d586e50cf2277453785910ac6170c2a38afe8ddb2eec1028631059a1c4c38a871713f61eac372867914de16442b185c3105a151e28b84bb182d02b61ca8277050a02b43e287d304a2093c055819b002902b61428395036206b43df8275015a205c0e1c093107902b613b82050c6218541e28e851aa609441278e8f015a060c0ce806100c62bfc2b185470a1e06bc22584470385151e049884283870a1c14486af0dda09fc1028d19194a2fac259878d0f1e151c3b581c2835f158c30a81af0cb11efe1428395035a1efc40b8423050a18c4747862b17e222dc27f8c8f11551efe13f82770c620e540d881ad049e060c62d8d5917e20814408882113ba144c0d7c7b50dd606ba3b2c031036914f609a8c3d005a1c5c36286e517b2030a05ec18d050a18c430a81b113de31241678c3d025a1adc3918765017a283c3d48a6f0cba112c508853d0a7e19e43e187bf0e0a))) (q (q (ReplayFast.packedGroup 6 0x2bc2e0806d0bea035c0cd842504be216c41d8e3b02fe39942b1878e884b23642e486268337035c33880af0b8201b430d815d145a097c10281a3078a09dc128824f013602c40c1819b05da1d5c6ee89e0838705fc732415d8bea02e44bc8b6711b237346e940d7815e170403686190bea19c46a68dc0815f057435f861d0ce202bc5628aa9117902be0ae8de90d7e057433880af0c361a7406b40af82ba1afc30e861b0c3219c40e18be5132a22f4057825303322b6c43d41c382ba1afc30e85f70bea17ac3388425117e2bec5628a03145a22dc45585630a1a0bdc263876d0f5e27740e1442582ba1afc30d867109e2057435f861b0c321704338842482bb1afc4198671173636ba06bca9f057a024c4b780af08262aac31589591bf2057406b469d8d3a18a2278cae515f22aa4438442595ca280c27884ff084a3622278cd5309e2024c57b44f181e613c2572caa91575035e70180d695b72b6c5f28df713292b6e57284ff0a2618ac2098ada95ef374c177885495cb024c2e08ae509e313c43f380af145a2dac04687568fcf3a246df44f189e22aa44bc44f19aa61f9c177c0af08262dac315808d05de13c23f3c31f0bea0f1418c8b570fcd2b960d18df515752b6e4bb842512551afe0158833113a00ac6f046b987621ae22b2c2fd0aca1afa569c2051bb52b3e12e8d14959703cc3dd415f8c32057a532c62114c904de30e8136957b18747114aaf8c46355a194c61706512a263098a888cf7385433d48d385d2234a278c41309e12ab62848ca694ff185c7084a658a0a2d8a528c6231c4129365898d6a80bb186402e477d8c3e1df250fc6131b0d283e6348e5e844f187c11349d9803a2e623f7c61f15a5008601087ee83e736744ec416d83e605b24fcc60307a1279601080b300c126ee09880c68b3b3014601888c80db01b4015867280db00ac4d0802b133600ac43d806d005618c4055c8d914b901b6015887b040a01b40158833015606bc015863103620b3438a87ab13ba2972055c277050a22f412880ab1c1101b601581b1131a364c03681af84ea2972036c50f12a6201410286310c2a32642f78a6f15b2167445e87b513720b3416a82770512093c0368183089a06ba3a7c615187a33343c344998c2a112c2b48658805700ac663874f093200aa489c5811bbd1d3e3a78912936f100c0988ccf1559246e0988d2c922700ac46acaf90f8b05ec44c474f80561d3c4e081ad15ba00ac0d687c51a6e23522a5c54b09851f163e2802b1a7e1dd4201861715b622ea3e2c1ad005634dc3e288d582f6222a3e2c02b0c520fec36d8d3e8e9f06b40158a9f17811b6e1d78aad0e7e195e187869316122b921b3c12d1d01029e1fe8aac80d339b4532402b80d200ac5fc40738e0a2b52034c629005606b405380690db620e432b80b900e621a443a81b1081a0d9c43846db88ca30c46cf436785ee100c30b813112361d2435280c7013602944308b6f04a60d9c43b4069805606b40538069008e1b6c137883910be11946cf8ac3174a30ba36dc1ad014e00ac32b81b10c5201a4023827f10f202e443a86170caa0f1420f886905ee363c36d883908ca010c33781270ab60b3c63187168db72af44db891a8d6f1b6c4fc8ace80d3191c35b874f0cd219ac6c1845300d1195e015865710251d3e3238ddf158615dc335845306fd00ae0d68af1005516b603485770016075c71540698b1e153413680851c5500ae01581ad014e06c403485a58ce20f143988a051b1616b44988933040a244c02386270c8e1692398c17f0cf623842328d9f17ba19bc3228585154919ee323874e8b5b0f143388d8b0cf6011c48385ad08ca367c5ee866f0c8a161460e800b001a081448987928cf7191c35b86690cd6360c2b98453183a2e2c42545ad90ae37ec42a4069805606b405380690b5a19544dd888b0c861914561800b1665174e5b78c728b5b06b405385c10b5a1cc4321864516ee33145bf45ad8b82283c2d684651b3e19bc6bb8a4c8b5b20ec5158ac315950e663238a2b0cd619a46c184530ade00340c04069835a029c2d6806906d2011c1378847111611946cf8ac30cde2e9432289e91c350da6323866b0cd2360c2298291911627a470e4069926608143f188f91b1200ac0d680a703620a44455828514fe1c4c38a87170e32272c38389fb0daa1b943958c2700d2011c31e822b051a200c531867b15aa09940c2809d085a301a034c2050fc623e449286470d6e19ac3348847088a156c09885d301f201a41b48e5107310a4650f8933040a24bc3f287e311f224946c4802b017206b405381b10c4e14d43148add16ce136c1fd8e890f8a0ebc40c82cd004e00b438987150d2627ec3cb80470c7a0a44119867b190a11dc5cc8b148f2f2d9c26c84eb17a116b66c4802b014e06c40d68797103a06b405385ad131623544f2804704de214c44b84651b3e2b0c5d28b8093cb191c33586691b06114c5bf8577112d23561028285035a06c45c58a7f10a61c4c2328e3d1b3e272c4fd80470c1a18bc531867b013602942388af712e116b60d680a705ee23542d689e5008e09bc52845ad835a029c557804704de2bfc23285ad0cdd2bfe4708ac31596062e335818b0cd12b2e321864510952b0e230858b0cdd2abe32386690b5b156c2d648d5835a23545078a5190ae11946cf866f0c86) (ReplayFast.packedGroup 6 0x24244a183e4889310241dc81f308921b1c2f782e48893097c309863102620bbc45d8915129e2004142861d1a020b3c2b4856107cb1c4c38a871713f6327c3d586e50cf208b411788cb18a21ce46138002826f0c642248909026d066e2f788b4826f00c43388ac507ce25fc4c0851b0d7e097c309863112de22d414280a50336344409b87f50e261ea409681351892196c46d8569187e2cf41da83e48893112422f879707ce1b1e04b885688bf025c42a44498062097c09882ef08be11243cb86bf121225bc3fa88b5014a250c35544499222112222fc8bb12ea0a1405284011a21112652d87fd129625cc45c80a50d55006e00d8a1903f1006e0fc801b14721e321f3c6130ac632fc6928a6e8037006c51c89088037041c09885110062097c1f384011976006c0ff820300920d041a28347147230fa00dc1310a2200c412f844901361aac065801b08be1b1a3cbc41710891126128825304ee060c16789bf03650f9e51c896e85df184c2b18da313590b8e083825f0c2618c40fc80b909b6186418d82ef172a0b8c47c87e3115624ac14280a515de1bf44e586ff0f561c4c3de865b11b630f46248e3716190b8e083844905c63434172c09710790b8e30c82e30962141440e803104be184c31888b30fe20a143a58acf0fce1b843b987b50f8604b409a8d5d19c2236c32e8d4b0f2d0b8e018850505ca0b8c48288a708020f9a40ec389070e24fc58b88ac889304c4018825f0fce22b445387d3089222ca3f3c2850e9626fc16746ab8262097c30986311a222bcc06582030d861eac355865a85df041c0fc84db063619c451c87e705de24b23f3c409077232d45d68351086638ba177c2ef0f1b025c42842ef92861afc48482ee8d7f10044b742ef82621414258861904be1afc1778e3918251afe224896e8d57236c46585691a31113e21583b507c11126187840100621414258825f026232ec0ff82030d56112422786bf0d821b8465580cb0366061c64246bf8c3227344fd84dd0b3e2cf468c8b0c8d5704c4200803104be184c31886bf0f0e0bec3d487b5139a26e435287ef0256032c0c38bc883f31e340fc86ab0c322be44bf478d83f21aac4b0810710e625f4496840305ee1e343a289bd15291e362fc85eb079d1aae0fc85d180562582190c96100da26020fcc1f9138207e41c086190b9a10343158cfd12ca01b41904381805635020fcc107070219c40fc839196de2b7455d41f9820e0e04015893b120224a44b5896310de07cc01886130a22097c1c888b1050a22442e883fb081a257c0ba80a51a1a1e6c4b2807b0a3607e40cd84af0d821b843b480cb03661334096813505f61aaa2e8c031108a25943a58d0d0dc2257c4e58d5d15de11c4676419b814a272c0cd8e13047d0e460158b6f112205d456b879a870317442f585f50bee17e41c08967133a24cc2018b511c850e06036892912d6258c437856307020e422e8c02b125225ac4b1886f12ce184c2b18cbf0dc61eac53782751122324442645cd8ce2375c0368dc28b8711446d845478c620a1425d851714f61c4c38b89cb13f61b9433c859109ee060c12085f31b4a170c2a345998b3218c44e687790f1a1ef42e685d117da157c2b3839716791f162588d55151d1e5e2b4842b14211e3e0578e72820f041c6f481070edf2a7c6ff471b9aca227a35fc6130a0a12c4266876f0cb9041e083882701221e8c0ba881485df007400d84e2820f19c435f86190c3a041c4198be5132a37dc45e41078d7e187430d861900da19c40838d5305de2dbc5728daa85df20c44ba82ef13251a762b484c6882713fc2938df109b9041e55988bd15f62b1445d8413108901f6083807d1ae11096212885889e3096c6b689ba884b21ec0b9871a833718744e589fb19522b52036c19b00da39320d6c40b0635066e03686710056186430d819b03590f4e43b817318b106b60d68af910e506b63e2887683372b7431388710a462aea099c27704fe0f4a057c277050a228c6998647015709a40428e2680db02ac03681ad0c3a22d2036c0ab015e097c03685c10ce204cc30c861d15f62b1445e8c8b0a42145c40e88aa826702ac01588bd026625dc52e802b02be265414280af04be081409882d30e261c5c4e589fb0d8a31fc49a831708162af45338b3a826700ac057820504be02ac45e828507fe029448d8a5c815702ac4c1806d01560e3a045c08b026505760068c0e815719c401586190156066c56e8a2d125a01b40cd8add0ce202bc015861902ba20fc12f89071789066e33880af00da00ac30c861b02ba20fc055825f01722d9c6e68dd3120e1f9a0aecd530156057456e8a2d033612ec0bc84d8833724b4060897c82bb354c05c87970c4d02ae55d8add12fd01b62e0806d0c3a19c40558afb117a057457c886082bb02bc2e0806d0bea187405588bf11b222f43388ac515f620f4516808f1156385c06bc0c1116d02ae2e0806d0c3219c406b8be5132a02ac43d8199157e3762055c0d70b8201b405785f50156268206bc5c100da186c2fa80d702ba2be4438887d145a39b45018cda82bb035c2e0806d0c3217d43388dc1157621dc684893100d2331c4c440d781ae02bc2e0806d0c3617d4338815d145a10940cd808f09e21d5c0ba888a89e3097c2e083c5080600c40608cbf0dd22a6c064809b16d60bb45ab8d348337)) (q (ReplayFast.packedGroup 6 0x1e1c21583db0466112203fc01b000220fc13f898d1342041c12f89350062144413886130c62254c40289190806241c17b8c7d018a1c1c4fd810f03d60f6403f812d026a08d42fd85f904ca038c64442358c622c3433c84790ebe1d8439086b3062a168c17a869a80ff097c13882cf1a221c5407187ab188e099424c88db00fe08c44d741eb820e097c00d89350806268413889530a220bdc3098805123231f406289fb078a00c413f8631017219c44bb8be508520ebc58686791b5a11c423b8445089607ac09384a507260cbc397872713721dac3d58c4914da1d3a0f5c27104fe0b3c68889b905a1043e20182f718fa00c4288825f0c6218645b48d4b161a15a42b087530eba0d9c1678d1113720b440878478800300040b1c01b0ce5000600d89a1035e006c43d898d1342041c12f8163117a0a1444e800107b2184c403823512d233e420283e503d508d6083825f0337274c52e4163803621ec4c689a1020e097c0b1889d00020f643098935100e066c4b48cf9080a0f940d781eb859e1c543d58787088a078a0b1c27700020f6400d893510f626344d08807035e058c4ca819b12d233e420283e71336227425f85c303c705d4693419b835e254c4028107096e29720b1c01b134206bc1ec8935100e254c402810709b60c6c44e8b4314ba03cc25b896919f210142e183f51a4e02c40e58a848003006c49a810710f600c44c689a112ee100400088bd014a06bc0838953100a24643558a5c8003006c49a89a1131a066c000810704be0f940d782cf0f6e25dc3388be5161a11cc3188679020e1004018851104be24641678d1107ce1c541ef87ab05ea236c0f14001931a184c4a988051232041c0d780010e261ea461e88db14de15a40b18d18800307ac0d783e7020e25dc200867117ca00c4288869300020e520f5c3e5020d00064fd81af020e097c30986311232000438a87170f561b1446d8a6f019615a41ef81eb02c7232c52e400193f606bc1438289046e041c13086130c62254c4028919187a1c74026878914ba1aac04f83df07ba058c33b80010b4e08d43ef4163850e0a24026878913f6097c3098631013e32141ef83dd096a19dc3cc85a702c61ed446d43e787ce041a1cac1af020e25dc3388be512a6201448c83e5050e0a2413b84010062144412f86130c620bd41ca87150e2e1eac36286e50e5229bc614832d0ac6132a1cac6310a2200c420082f504be30f416a820507290bd630982f50ad20cac633865a872b0a1c144861307360cb439387ab11b61e1c2278d188337006c49a898d020e25dc20080310a2226844a988051232066c187839508be1b04389872506560cb417a83e504be032c16980a303fe132e101839a88bf006c4bb8935134226341ca867117ca27ec586847309620c3c28889cd09ba167c3f7818712a6201408383e5035e112620080310a22097c1678d111372027c3fd82d087cb04c452e439592ee201448c819b020e19c45f28953050e0a2413b830f080200c4288825f072a1b04370872506560cb417a839b040604d4614439b8d5a1cec1cd439584ee0c3c2588693139a1fbc26e81830cea1ee412b4073872a094200dc01b130a006c1f2807312d50f96338802b15ba36f20bbc6bf1259006e0bb8e1f00350b0e705892d12de22d4686897e83f307e443b8513126107e6283850910d105de0fc801b058605da171c0a505c50b0e20b8d1e82ef07e400d8107058605dc13a817f012e20ea0bbc417141205da171c9cb0d260b8a0bbc17702fe217c0bf889b02fe0e0410288810c3a151a0bbcbf90702105c0bb8933132622ec285818d050a33dc4ba83b90d8e2c440988a0a82ef2fec0af8881012205dc3cf4381857a096c50742c383f2006c1f28107082e2824161862b144205fc27f885f0702060c1278277113618c431d8898870305fc083886702fe131444d8205036a1b9438b89ad13a10b0e12f8bf883f3006c66381f90036041c22482c30702274c61c4449850a39ec61a43e584ea30e21c0c25f10e507e600d81f9020d0b0e0bf889083f319c40fc852b15f2322c55d838083f307e4161886f10d201b42658878858730e413a82c285df026c57942c382620b0c50482ef12ce253c4998801096d0bbe0368205135a24a44df8b88858710346ce8a050ce217345ab802b12ca24a44b3850b0062081465d41f984be0b0c43741378b0617a200dc1f91432006a039c0910e35006e00d8937131e07e408382bd12f20bbc43e8137117e353c3c78985082e2bd467e899d132e0c3c56686b70efe180403942ef8036041c0fc8137117e261449b89791a1a265c05282850062097c2008797133a08141728131012e216a172c9f3019504de00d81f9020e02e404887a517a1006e00d813703f10b8e5f18ad4826f28e44be401b803639b400d81f9020e0b8c50c82750f1a19c4562831904ea0bbc17280a5026e00c42888d0d16721e5c04b828504be18c442b8563040a28745008591030613f426080910f010bbe04b884e85c707e450c801b020e07e405c8275012e02442e38a0c83370c3c2828631040a2ab42cc8acc8037006c0fc80911239006e171801b126207e4083892d0f2e24cc1778137812e211a00dc2e3020e07e405c8511003604dc20483b9172a11243c6819b0a22097c3098631026222d4142861d1a020b3c2b485610fea) (ReplayFast.packedGroup 6 0x34f41618c3d005a080c38b86c50dca030c11d862d036903863b6874300020ffc359876108fa1b3c30a823d0472027407081c302ca112c2b482fd19d20f420e1c635088e1ae20b2c76d0c2a2844164856109661b7c1e384ce82c3000413b8d3d05860984172816115061f3c3e481751ca90586000827702c2304c40686c10d26358414484710f59058600082771a7a0b0c17282610c2a013437781650f521ed43d789b90d4a1d0c3b682d5018e03346558c0b0476029411c8ae70572058417a830882cb000413b8d3d05860c1c17286b30ec20a1c23d82770c2a059406386c10d861a4c4da87ad1816070c15c4165850e09dc69e82c304c2185411d80a504720ae40b286c3136a302c0e1c1c31422112c5b041c391b6070a0b2c0a5050e0134377861519562a8c1688ae7062a071c508844b0cba17f42f686a302c90c560b088db061305fc69a430785ca185410282d50e2a1c5c4da87ab0d8a0a1c68b821711190bd60d586b117aa15840e342e598322a5c61e42d19232241448a888911f10b2602687890c5e18cc62185a9142230fc6208a65120a2df44884289901a1fd414487f0858720e443f8dc912390ae6450889511260a263268a58850f185414342178896085a143c63505710906322800a81c7193c07141e38056234c26641b18c9e350a057cbd7060d01b632284530af100ae2238c44800300ac057806d000211744c1418f8482090c0c8818f15cd00060158983015e01b4000802b036219b420a8807113a15dc2c5890f0776078a142c581113908d61028e4c8363105422e860d14ea178a0cdc3fb081613c4052897680db02bc015896900da04ae4cd88fb130502be015889d015e041e0488a46815f00ac164802b130600ac4b489a1015e04ac0d88107005622f412d819a836304ac000840b005625a4036899b046a265408386190362274c0158a5c8257000420583d9005625a4036899b131a09dc1428287117a08d44ca812b044221ea095c4b10c3200ac0d7863112a62014000831f020e097c2828a5d0262277422687a90f6a27344dc86a50db230f416a812b01ee1c8403e8311018606942714235862e31bc28e8afd0f4102be01589a1005625dc1d7810707fe18c40d78d3b14b900ae000802b1a1202bc0008419197200aa057c235015d09fe0048ba8846b2bc400041eb80ce03e2015c0011cd200aa0bbcc3d142100ae000802b083218a20afcbf102672f440b18bb0805705dc0578671158a00ac458800115da04cc000841f005621bc0af86e712c905de000810701722f440b3816303422fc4057416397a2016c0fb80c5978e0942057c6710469006e31886ca8003006c4c18001071e006e062801b147234aa00dc0c5198e031400d89c112c201b4015861915f2264a00dc0c5003600043388add15f2058c55d802b12be258c4b28177107e18f435b80ae82ef191c3358d830cd237b422980850016038e2a6826c818b03140718add1c3d038e07180c5021f2b7443940e3818a2864071810f0002041c0f5883f04fe258412f802b120e18645b78d5102ed09fe494802b0c322dbc49841eb8c8e28ac448802b0c8e28ac30c817796de2262087c1070036038c6c48321125a260404b825f040a00c45e58ac081c72b74062c01b0002041c06280e3107e043c43988710c3600ac51c886e821f281408781eb142e043c0f581770511043e502825f0b4a28e418c867102662d5c3988dfb12c9038e07188710c3600ac4378647198621ca071c647140a043c18c80b903d6038c161410f84be330c2d2866b1b0619a422985730f95031600d8001020e031441f810f142e043c13f82d1112a18a41ea8b8c85a309fc439827f02ee043c144c0970062097c5e58d91115109fe51c810e8467213c41e8d0d10a9043e05c8163021e109c11942359b7e1742119c67103d6211455d85d083d717342e841638ce237540158928826717340158966821f19c40878391005621bc4af8031080204cc6cf84650c861914337857f0f9504ce437825f01722134098826f1a2202942e988b0821f1734015886f12ce3624018810f109a2b446cf866f0c8619143e5858b1121043e12f826f103103160628647021e1704334866b0ade115c5c2410f8c8e0314661892d0c8e031466180b901c622d41c0817710e636444b78031014a0b9404b8bca81c7354c5e881671ba1031605c8671018a0e04562802b10de257c458892908020294018896110de191c6cf8399109a259c098820505c903163238d5317a2059c6078e410301006e00d8000815f27044b3401b826602ba000c01b0592000205ec6a50dd62f64064407f888e0ec45a240018036260c0b18001107e09fc00d898d134224d44a988051232041c43d825f00fe22f430e822b017a25a406283b9080a327c04b871317be2162062c01b126a2684000883f10f6041c48c880512a6263403f88bd017a25a407180c4817b09c42f7861d0a22097c13f861308060bdc05e854318fa15a42b083e880ff08dc00d8001107e09fc4c689a1020e097c49a803104e2184c403867100fe25a407182cf0e2a1c5c3d586c50f0e111406283b9080a33bc693830906a20d4c0618653013618444ff84c1063503164a98805020e19c44bb8be50189038e098809710b10316200803104be09c413f86130c620b3c68887130e2a27ec3d58b0d11b6))))) (q (q (q (ReplayFast.packedGroup 6 0xebc56f827d04e201fe03f87b50dd618542af810315b1070e1ff886106c21f4c45688bb07362bb40f983a1115632042548031117211c4285830f1602089a0b0c3ff10c222b40e3830707fe21841b087d3115a071c30a88bb15da07cc1d088ab190222e4285830f02c2196c2ad81c305aa1c5c3628aa283871f4c45388ad03fa080c2f481c31cc5058601887b50f5e26e43948c3d07360cb2096c62f081a120c64583f70d1e13fc0f984ed0b2222ec18d8205154e366c4fe4069834627046638627117622dc29980691155046e346868b090e2c6a01ec019007a046a08fc6db12f5046e00080f1930e00044d1880f107e195456e897b075e0ffc56f885d06b22282062c00902de1fda01ec019107e09e413e827b04ee00f441f80c502c903be128868d07de18a2062c0b914b21a343458baf08e2121c06285910c6e09c430a88b3075e0ffc56f883d01de218444080f11176081407d89fd0ac6289a07dc86109fe144c57588aa81e31f542da85af041e01845de803b0b062752077c9c1198e189c57c88bb116e14cc45c86cb11561ea43498226807b20fc30a803d10b2314c22687af0e862cac05ec1ab130500f64c188bd12a620fc31b8271113a29644bb83ff007a2ba405580170a1e05fc4c6401784be081430a865b0f6a26e416a87af0e860ffc56c8017017902ae4a988051232159c2af807f85ca01fc508403d93361a343458baf090e201c2da85af027a01844878463007a03c200cc2770032250c000895b0c9a0e1c1c28615078a296449f83af07fe02ac4248275089a34ec2fa8cd88157193411d8b4d189902a61198846811310fc50d403f8f3e09346074019803209d413b80010112193401f880f130e228442e813d039203ec1334089803209d413b8001047a09dc00c8275000202e40778089034a20f2044ccb3000202e40448b4d034a1e7a044c26b01520f6404480aa815302a413440ef84ee006415f82c101de188c05283ff075e35842388cc881df09d40008160815709a44408d2303c21a2a054c89511262204241869103c2093a045c9050fe2284200cc0190262049c13b8001017200fc13581a50156000413b8019024e04c401f823d078a09dc00c81310002049c01f816107b209845a68a6b000200640938131007e09dc1e2816107b2098452e826b0116184411c828101520b1409a812d175e35843458471023e1eb43aa870502360214077411b84d207240e68b4d0c4632cc08d82890f1616ec2b184bb1ccd0a2657685b116720a0e686875682370a1c30a865b02361804319844b15162b2c5084261847620ea0d2c26904d608dc0b281a514b20224128403f8c9a193c328898711422174685817508c600fc07e80850ecd05860b0823d914221745a68cb30ecd05860b08b4d047a213c6598794847b2d3452c8a6a847719346b98cb30d1609a41e18b0f02e2184211cc62307fe0f641408135025a00043d486930f5a378c359876108f60d0c1a483ff05020b1409a86150f521ed43d786930d4a1d0c2ce87ac83c3154c5f941c784b60e0445e41ab94b225da0d2ce5d1181059673c88b4822301cc4ba41099a8e21ca039c977138221c200cc61504ee000405c8073089a006412d825f00ce043408487ae821b113430a89dd0c5e09ac06c80f70dae04263a18b2b1cd5019e450889d0326217a00cc27700e6059438a801903c20b5200cc26100e6113413b800100320ffc14481650e2a0b54088810d0f6a1b6407b80f90212019c5414165889a1b543d580f713ba0364317826a82c3225452c889282230a0c000827704c201cc00c83ff0512100c226861502220a5c10182d10d661b3c0b087b50f5e1b643a180f701f210bc2c483d082c3113430a828713ba046c0e185ff0c6615ac1b6837114660f42088c0730032100c1fd844d04ee000408687b50db203dc06c826b0c9a21fc49c8cb91345043603980f304ee0f1405c89dd0c5e0416135808501310066226801905aa1c544da87ab0bda277200cc0e10032113408287b50f5e1a9436c8743019a03e41e5806b0022391a082c0e1003211344ee811b0bda1d2435286d9019a03e4035801106e21aa2070c1050bfe3342039c277000201cc12f80a99a7a0b0a039c277000201cc0ee81e105020b5438a87170ed61eac3628d3d0586297455180a904a2093c73c808302ce3a340d040a9910220f445a88ab02c205d45768b5280e709dc00080b91a7a0b0c05480ff050604340888a5d01c20ffc039820505aa1c543b587ab057205860bf8e670a1e158c54440e1800202e406386c10d8a1a4c38b82d5040a01cc1ec83af0cfe2f1c1f1861f04a20c3445c88c1190222ea039c2b90f1605d4535862715ba146c03988b28153000413b8d3d058609840b083ff0512038414c8a830e1a30f401686bd0e2e1b14061809b0152094403d8e7511010386000827702c20ffc1448d3d0586185452e816501c2081416a87150f560a1c68b8217110e1eec50840e182c229740b2800104ee0ffc144840307f634f416182d105721e2c5048e6703861ea43da87af0f6626e416a86a5139a272c000827707fe0ae43c5804d0dde1abc13080e10356030c0e38027034a0cf435882450d2a020406c826b02ea19341c88a6a83571db4352861501c2158425980c3035613220e1c28711b6284422585690235059600083fb04ee) (q (ReplayFast.packedGroup 6 0xfe2318c22802b00fc0798001002a02c44d289b304ee0f1405c8987044e03120b7c6c51375031646f827911821394128403f8162000442e816f07b200544d289b3018a217413b80b90442237c13c88c1007e3172062c001016200544d2816f07b226cc4078277078a02e43368467039a116446f8d0b04f2230462e808f018a0d6a01fc08f02ce00fa110cd730f0a2ae468541cd934a09a459884671a16073445040f7826203da0b7c001016200544d289b304ee08844bd89a30c52189c12883eb049e1844275816f047a134c2a5423d8162000400a89a5136619a211cc26f0eb101963528065019901f656e89a280cb04c435286d9137603dc07c806500f9088600080b1118209e446f8015134a26cc13b83c5047234cc2f880eb1b0608843344239800202c4460827911be00544d289b304ee089e3358d830cd2114c110c7851a150876230858b148907865248585149505964d0819310f903be1c78982816302c40b280ee83a7189c3148533084d0656345866b1692360c334854902b905960b280b904ee0f640ca41c38172065600089b3024505f63c885ce82ef360c3348549121d059600089b304ee1a343458177107e09e40b288b482ef34cc134843f1b06154c0aec35f02b905965d78d8302c904de0d0800902de184421d83c281df00544d080151ad102c609b827904ee000405c80b1136603bc459812384a2048c34640ef816204dc13b827901dd0576005815c81df00044d98a5902ee03bc4c14177800226cc6d9868d091236140b2c6690a922ef2058c015026e09e44bc8277117e093c12880b10f4904de41f8015023e09dc09b897904d236cc6c2866b0aa62cc46124137826e09dc00a811f02c904de09b8015130904de00a811f04ee05dc4bc8d830cd219ac134854d026d05de00a811f04ee29620b2c2690d1a1a2c6c1866b0912154c006872c826f114c612411f8c82193446e41118746087409b40fb88e2121c67a80610646018c4ec40f18a362c12070c4e709be0c9c188408b927e022a00cc919100a254c4878361142100560008019002a03c2061caed07222dbc502893913322b744c88403023d02ee324864b1b9632da05bc83910e20ebc56f40ab8346185405c8bbd0faa22ec57681f3115632042018031117200f4459807f044e11c4055883d089a31fc3a08b2a81570e84231817c80ff1d4467286f70df222dc2bd80698a4a325201ec40d07ed005e45d89c110c1005600c883f04f209dc0b280fb007a09dc034824d003220fc13e827b04e218bc06180b700fe094404d824f0c4e18a40c184ff07f6107c055825f040a236400a83610176210c3e48849108e04443b24015840a097c324864b0c5e30946e5800b0eae005438882e10062005c0da8567022102ee27f85c101720d8405d817f0a6a023c5b3834e8177081412f861510ce207c57987b5026a0a1c68b8886815721c41d78adf17e901fe13b8019007a20fc13d827d00d203ec06180b704e21924325862f123220144a9890f12ee21ec1b083ff0156005c03f850f0a2626544c6893517ce15d444e40b7849a02ec128809b0c520fec20f816104be03845fb8629083e0fec31384ff049e0944324864b01722dbc5028177032a372c00581a100b602da0cac3a108c605f42438bc682ef213c019ca730065058643c887110d22dbc5028a3710ee1b6c43a40bb849a20fc324864b0172243c4bb887b13360ebc1ff83a115be2164231817d090e02ec5e38256825b07f42f28583113902ee2438977075e20fc1ff8adf10b2192c324890f04e218bc30a818303a604b405d81770cb502ee3258649121e25dc1d783ff15be216423183a104be09c41e280b90f6a26e416a8127095a10a405d8161165902ee4ca8d6b017505f634784a90b6a04f20bbc55b0c96192448783a1090e1a0c2f28161841e227205dc3a104be25dc1ff860b078a02e43d487b50d2626e437582d5024e12a42568471085219fc23780bb131a14140da412d83fa22742c18d7c818703ec0348019107e09f413d8271007a1924325862f04ee120c56e8919100a254c487887b01860d8412f8205022204b40588161015601fc6cb899482c318bc46c885908c6081412f836112a6201448c860d0c2a0fec20183f1126a0e7418b84a5132a049c28482d50e2a1eac1438d170a7a284203fc27b04e2081412f86150cb61ed44dc82d511b209f4284807e825b120c306825707e6060c20589350a261d92088c6150dc61b943d58717050e345c0bb40c38906093413886490c9620144a9890f133621ec1b0825f0d1e16c42da81030136279403186ad0d4e044442c813118a611343da86a50db2030c07c80270071044609e8463139d040e241860d14ae35e207dc27700d20f1405c873504a2026c07d81031866260c0c980e114d5040e1288195020617044c18a3f0c51040e11089c1130103ee13b8069007a093c00c883f04e218bc07d8ac9020626540be86631319040e0dc862681f7068c07d83ff02222b7411040fb959203ec4e08d3715ba264c4ba8a3d198e24cc36d898a81f71cd441f822112ee0ebc56f8e7680d3006441f8279117a22d401e864904f2192c5de83610fa6229c45681c704fa09ec138862f0c2a09dc05c806910c204b445983af07fe2b7c41e846302c2049c09a81c301f6040c1438d171421040e13d82c707fe) (ReplayFast.packedGroup 6 0x1d1c165411d917a20fc115899b0906313c1ec844d0c2a04c400a80b90316192c48783a1023a16c462b812d126a06461658a9718fd047600a8995023a2a3c66a83cc831f266c2418c4f0c9a2df444e817f148e270c70040e19342009c098801501c220fc31b811a831725dc45e883f0456113430a899b1232254c0988015057a06ac4418b7d0b6a265408e82b70c420f3408b873f0e9202c44e586a5126a00be01780cc81c3266c40388bd004e0f1432680e107f6100c1ff893512ee06ac1d280b1169e14c4472893d00e211ac2f4833f081e058e26a837881c303844bb813d875e04d60528cd081c319340d1844d0c2a266c48c8953100e2014098801507b229644418b7d11ca16444ca80630c42047466883cd01421cfc3a489cb139a26e435286d90596033407c8209002206440c7873d01c2328c38f411d932a18842418015075a181c08e84f10636026c0cd83f2823b00541d6860707f2026c278411b8f8e0b3a013c02704be02e408d819317e9046e013825f084903261568194804f032442880c9004d042e31182e28213045c15b4027804e00044d9866b0cd2360c22c8db481930004064802682030004064c9b31afe031641d8d85031502ee41c80b9154e089c3788847007a08ca01fc9c1107207cc05c803d007d02c61d28483192d02be403890f124e192408d402383e6320429785b101e2008c53b8d0f0446182c0cb88e510c60ada017c02f0052063a03fc52d0c4d009e0138bee805b081400a8001031a142457787d9006602842c9859b005a3602019ccbd0595009e52e8109004e01fc428807f002a2b743148627083e13fc42380310066206442b40338c4e13fc42783ff16de2814019407f80fe2f12055cd530c9a0ab41348cb31cb501fe6a98015078a2b743148627083e13fc03f883f0c6e02ac0578a0316a208140a387150e2e1eac3ee86cb006224ba057c6270c52107c0d18c390a6902ae00a80af0c52107c1fd81a301722dbc50280ab039d02be31384ff0c52107c4958031015e20644ba40af834602e45b78893015731740ba80a982c6068203fc2ad0395009e084861514ba005405d83d907fe009c42187c9109220f40528851007e215c0a387130e2a1c5c4e587ab0d8a2b5411f8d17042e0a1c117822d03121ccc3a9869706ce32aa01fc1a303e62bb464080a8804f2f1405d810914ba0d8c01f801501562fc426d80150c460ffc057893311f224943f1814700fe1c4c013802d13960b8c7288e34815f00c403fc0a507fe005403f87170d8a0322055c0a516722bbc4e5871300ff051c5a8403f87fe0f640d183c5057a17040f98aed190227ac08087d5115622e4018830f0a1601a403f803f0c9619245de80ab0d0a03142c18880807f22ac3ea86890d1a16442d785b5136204f4030803f023a2ef422a84430952183c1c985d90bb6175c19680af0e4a339c45b407f8c9a02c2034c1a303e6320445c830f07b227ac238848119ea1d4403f8ce50dee1be45de88b70ada01a2080c615002a000408580a5002a193408087e512622bbc38187370f5a11c4058c6890d1a16d4472813d016104066868b388177042430a8a5d078a02e405d884f10a220f40d1803d03e6089c42b814b10a6081441f8563151902ee0848a5d017625bc08088b5034600544c08d91026a0b3438b86e5197e28b44964135834626046c8897f059a14240c68bb88203068c44486bb039a20fc4968101108a146c2d88c2b04420fb4305868f09ee07dc5d14101802a18dc45a822b0fea250c4848615156e25fc5b88135151e111c225820303fe1bf44e587090f561c4c080863f0cb6284429f81e8826b142c0c680310c2a00540da8a010dc21b8c372809d139627344da8717151e1f641658607045a04d41e683cf06d6111c17c8ae70b4226ba0e6c1a30c9a088445a88890d76387c0e64221908a146c2d889db1855073630a89430fea24b4733897f05ee14442588acf1a0a1d243b987b50bfe0ecc53f849903c502ee52e8221039a297408483c50172052c05d883e83bb2a3c6568b968177068c05c803d044e18dc0128c8b09fe120c2068615002a000405d8205059a1c4c38a871913961eac3958d17042e0a1c32e86cb1822111445b890d18f6128c115834b024e04f41c98a8f0f1207742d582288177068c05c803d044e0c3464584ff0906103430a80151176262c11d8a2d09da24cc344803105ee183405d83f318f6026c0938403047b0c74195423b834614d44c983311b422dc2113caa70de20c6a110c0b903e600f40e6c6c91125066604787948213042441c817b1075042e41f86370215042652e80b9021207341ec8198839f22644458897142a1b6a0cccd53011e31747068167181e1dec3b1862f138239840cc866307a507361108add0399042652e81cf0211042e1ff83af014a08ac1218c79155e1bf41c382e90e1226d4131810b04c9073e5fa8af90c4e05cc2958533011e1e4c3cf877b0eea1d5a039c9c100e6073c43941098442042456e8a5c84433514438414b8c9a2964645840d090600f415882af0d120094276814a839f07cc01e40098ada12f43088559078600240e740b1816211544e741cd9a9221ca05dc62f088a118c32e80bb15a61ed20e5c64d0fd632cc11d81cb181d042e216810b0a8a11ec606875c818b00fc1d0893d0bc902c634485af02ba))) (q (q (ReplayFast.packedGroup 6 0x18e013809d0072000448b401989061a242db8b6509061a242db8a59055a0ad404f8019121d004e0008027013a002401c89b30b82004c1ff80bd12ee0acc24180650d11004e48c8953100e2014013809d001200e4098801500d625dc03882ad124e20fc03180a3088a1184229890f0a7608d416587130e2a1c1c36a89b501b603dc07c8b2b0bda0f2c06e80df002617cc1b789af04c606fc50840a3813a01c41598001004e002401c89b30b82291405180af17a61a22057c481121e15dc44e40a3813a009c01c809f843a2272038c06b004e02740e1803880d70004013809d001200e44d985c10906296434482b300cb16ec1ae8176807304c400a89a10c2a1134167811b0e2a18bc31b89b5107e2cac15681aa80330ef422180ed077e13cc207400993360064032802701e6027400089b3007225dc09580b3100e04c400a83c514762fa405786670b5e014c02883ab088a17940fe820f05961c544da80091bd62caa032c453050a291201cc12b0166120c52c8c4f056a2fa422981968033266c48c8953100a009c098801513421854226801912ee0ebc1ff8b2b19a21cfc3a480a30e0e26e435286d90596033407c806b00220194317864d15c220fc1b88699007208c4353826303be1ab2032c015004e04c44d0844d0c2a266c00c897716561d244dc82cb03fa0ffc1d78807013a01942d8868b055a249c41f83ab0c6e17942ad8ae080cb009c09889a1089a18544cd801912ee2cac3a486d901f20ffc35280cd002200544dc82cb00d603dc1d78cd1013e1cfc48c8953100a02746b5899500ca02cc41f863701be2b841b8807081672d041568da880cb26544cd80191ad6009c09889a1089a18544bb8b2b0e921b6407c83ff0d4a0334008801513720b2c03580f7075e334404f873f1232254c402836100ca20fc31b80df00e312e43cc82310d3101964cd8019004e26844bb83af07fe334404d8a530139006604e802701e60af405c8483189e040c2fd85f50bee0194306864d0c96039448783fb08060e8425584a307e60fc449a837d06f60ddc059831714e2055c19a806300a601d459f85910031019604e81030bee17d42fd8483189e201c01383c514b2220c5be8b1f00ca0acc156859100c60eac1fd84030956128c49a893d00e201bc0ae8019907e26544d0844d0c2a04c400a835106f60ddc235833909fe0c3407082cb0e261c5438389cd0daa1eac131826509c2036c330854101be079400c4103813a120c62789a1004e03cc15e80b902c61834326864b107e243c1d080e507f6100c25584a307e60fc449a837b06ee02cc18b8a7102ae265419a806300ea2cfc2c8811c81cb02742418c4f0c96243c1d0864d107e0f6401389a1089a185448c8953100e201411b8131002a03942d8868f124e04b4031816e81cb0274326883f07b2009c4d0844d0c2a24644a98807100a08dc09880150206249c03180e502df0b2c38a818b136a2b8a072c027013a040c34282b3132a120c627864b121e0e84326862f0c1a11340fe816f167e03945a789348207193441f864b0c5e120c62783d9089a185448c8953100e201411b8131002a040c347809b016616d466889bb00c2181c1d886c10d86018c0c587070daa1eac165826301b619840ef85410031058e04e8483189e26844038027078a29644418b7d163e0ab42c8899500c60eac41f806507f6100c25584a3126a24f4038811d02bb243c207815d0baa058c657415d8bd2149c4e1411d8c6e113430a8131002a0d441bb846b067214c4293830d10f62634209877f0eee26e436c87ab0596036c07b866103fe037c2b0801880cb201c04e8b1f0756296415682b316fa120c62789a1004e057448783bd00ca181c668809b023a0fe2032c9a1107e18dc03183d9089a185448c8953100a08dc098801503160b2c0cd855b0cc21ea43da870700ca077c131419b82de26820c5c637089a1854098871503161b543d580f906e219820b7c44d026207f407085e9006e063c07c809b02de1b5a0cbc3bd16fa120c5a7844306360efc076415d813a2964156883f100e2c7c03180271342113430a8919100a04c41b0815d0c0e08c41e687490d4a1b6406680f900221a620aec3611342027452c82ad107e201c58f80630566120c62783d9004e24644a98805046e04c400a815d06f60df40c580e10595063e1fc83330635062e31b844d0c2a005438987150e2e1c1c36a86c504c6036c4dd89b5079a2dec1d8834d038103860fe80e082bb268452c82ad107e18dc4038b1f16fa26541598483189e11345a789cf126a24f403780e101cb156c2bd898d05ee140c64140e193aa227204ec02701c2027407280011366005445e897707fe04d6052862309e226ec2f986c3021326d46988b2a81cb009c070809d0906369c00089b3152605da04ec131002a22f44a9891913421134167811b0e261c5430085f50c6618d431b89cb0daa1eac12180f7042e028404e86d101c902c652c84831b4e07ec6278b7d025602d408482b70162048418d83f9077a057205ac12b0906313c52c83d905622a4c05a412b8afe269a017c9cb0d4a00ba08ec1ad07e5038609588bd004e26840708977075e0ffc09a40e181c221ec4d0899b117a009c09880150172063c41f822b023a0fec20183f7126a0c3418b83a5132a2a3c0ee889d13962634389857d0a4e) (ReplayFast.packedGroup 6 0x21fc102807112f6268c490895b002a02e430a81470e261c5438b87ab0d8a1b9414382171a2e1d4c01388c100e6057c49c40738a2601ca013c71f13960ffc00a80a50216009c577831280fb0024000807112f600444cf89a3198e34dc57c89911272271c4cc407380621f72013c2050002256c40685130062009c0da40718012000403e40338cd62b0c2bb84531a15009e0c483671545004600080091346261c00880090002030a00bc43d092100460008009130e000400488c115da0e4449c89c1080621fc018801112f60ebc0528d0d13321bc4009c6b5132100460008aed127200c420181f3101e00542068c8b071a211427f899113320bdc567818d0e5e1dcc3bf88a1065e2ad453283930ab616442f281fd041e28042428cec801300041e280b90012004c12f81c7032600cc43883ff00e221e4013801102ca005c4d9819310e22fc431388690d42029c3a289bd008713443344027801202e4009819304be009c0798001038e00cc43883ff00e20f1415e807302b600440b289b30246337c06482b5091a10cc0214011801202e4009819304be009c07981c7006621c41ff83af04b602dc00882ad008d01ce05c8001038e064c00c809b04be21dc526887107fe18a420f8869061e2c543a689b5007205944d98b1d024501c62e0807f02c100ce00480130172064c12f810e802f18a468e8626802700240198015004e04c400b807117fa01cc0098001078a02e44c289b30246074c31382b3015e36442908a99026e337a039c01700e200241e280b900cb01943144071801201c45b7802715f2005c51680ae80e300240388017004e01cc73480ae80e7005c00480710002027a038c0170012222435d80331382009c31380190a4a026c4dd86c3136a1dac4968873171e25f2019c01700662ff40138131002a01c2019c033002e00240138073145a2be4057407387b200cc00b8009004e04c400a80b90a3616c444489c100e636e4496822118fe19243628bdb0e2e2a446bd4033802a009c098801700662ff4038c01300c72ff445a896f00d62612019c01712fe018c00b8027026200540518071116a21cc4c08d910a12063416580330e2602fc4e58aee80e3018c00b8001004e027400a813100e102be496887300da2602051c063002e0004004809f804e04c400a8d090d76189c00985c9013b26cc66f84890cd2360c6da407180262612032c07f084d018e00b8063004e019400089b31456005c5fe8027110200044d98a2b00d6224a032cbfd026200540328bfd130a04f44b74063802e000403189b314562252031c063002e002444486bb004e25fc4968071130a22d44be8873089a0bdc5678749079501c600b8e1e80cb004c45f40639382002200bc0090402005a01cc61516b5005e00b80090002009c09886290c4e2b7420f806315f22dbc28b802f007226cc032807110d2081454c84ef1b4e124c2408a451116162c1484071804e002400b8629083e018c57c8b6f0c4e145c56e802f00ca000401c89b300da21d44db809b04a613bc249866a80db04c400a806c80cb24cc4c5887918fe1d0405340398262005401c4063802e000400486270c52107c56e80270172018c03880650b9226cc09182b5013a2f1c00c409d998e05ec04e888b112e271c44c409d9266264c4c589b718421df2038c0630012005c56e86270002009c0988015017225d400985c91366048c69f801910e2092c1028a9880c7002400b802701e60f1405c89c10ba50066128825305662ec200bc01900c6002401380b9002e2be45f886f1005a00bc03588ab10c2035c45d406b800226cc00a8134805f25d44958871018225c2016c483007a322c2768da6802f00640008063136600240138131002a01a44f58017083e2a9c65c802d00d6218445d88b7040a185c16581090e2900b600a88b30fe225d44b98871040a0b2c389871713962734372802c802f000403189b3003201a44f580270262005400b802f00d622ac43088bb00db08140c8406b875e00044d98131014a33242388cc0805f22cc4ba892b12e621c40fc818d040a00c401940178012000403189b3003201a44f580270346331c017806b1172005c45589c7116d01ae00089b3014a01ac4dd80470d8201b434987ff17061f92017c00113d626cc0138131002a22cc49f87f3120a24ac4b9897105ee01b441f822b0cd611141e5873f005e1d22036c17309b2152c33440698906095452c401980c6002401382bd004600044d980b113d604ac57685c11382019c41f801900d6005c4558c7f00621b0c03489b5189e029c5de806d116d01ae00a822b014a13c200cc0b9003201ca033ca050731018e0048063004d019600a80270262004a031c131002a189c01cc0130b91006600a88b312e624ac1158c7f0df62a3a009c44d059e046c72987148023113430a825f0262000405c83cd15be1d0c41f87af021a019a004ce4f13060004013809d007226cc403801300120fec20183ff017a24d44bb8927062e0e9c2418a7d09461a242308d988013004c26d891912a6201c4028001004e02740048039136604c40798015078a00644bb83af00c611142308453121e14ec2db8b350d120acc156883f046a33ac16583c30e261c5438b807b0e0e1a4c36a89b50d8a03dc07c80db079a17b41e580cd01be00442f585f304c60dbc4d781bf01f5)) (q (ReplayFast.packedGroup 6 0x55e2d98014829f16e400a414b8b6e005209ec4c1002904de26d8534826b145c00a41338a3e0052096c523002904ae26d85368253148400a41238a320052090c51d0029047e26d81a0823b136c2dd411b89fa0052087c4fb0029043627b8014821713e400a410989ea0052082c5b10029040e27580148203136c26140fb8976005207cc4db063503de28a801481c3146c00a40d194060052012c807013e08dc01281a31a1a382c3ff409f9aa61f52017c86d128a0b7a016c1fb0b7d009e16f82d904322092011c2d905be0894412401581a223bc000899901c22594004882f0ffe008c04f80148047265407b88d701f6265c06888ef04e203e40008999132a00b445c8279045620bc017825b12fe008c4b98ad5014a1c0c4e58a9b0e26051c4c98d131262296c4044023804e008a07dc0fb113103e64b2899501a223bc004882f01ef2a7c4bf40e58c7a284a02dc05300b6056206ec0dd0101035e0978d748143028409480c681a3312c44c80d712ca26546a880fb132e113407280f70c2e034413b802d1172252c48887ff12fe2b7407c8c7713d6266459080a5075e00e4412873f0e86235c4e587070d261ebc115827304921eb43cc82630cc211cc25a84b303ca07142b4869e81f725fc56180fb0cd619a42298577174103ee3228643174103e6154886d12a9035e04880d681ef18dc31888d705422662072c89905b21ffc072886d12fd039610682d6805b26540708965005a23bc00480d181ca20ba016c0e10c4e18a4068802d01e60264041825303722eca016c62901a2189c3ff885518b22574047802d02f2059c4a08a0d029210444a6853481c3024407040ed8eda033a068c08d01a21e4c0b98bb281cb0234070c89901af05d43c940d584ca277c32d402f805e20ba067c6130ac6143426340cd85be0b5c0a788248193107454f8960818b086c44840c3876e0ed417387fb0d390306320866a817f033c0418cb0817b0c0417540bb98361bf205bc63d0de902a6258818d015102d62268c5f0cb102ce35183ca816312c417b86170a220d943a540af84560a3406a40a98c121c14122407f8152238c03f88f081571f0405340a991d6028c0558a3911ce02bc47688f107b202a45b789c1026502be50288f081572b7447440a98146206c05488a508060bdc30b83af014a029c644873f00621a4c4328b8315f223ba054c1bb18d22192051c08d0f3a05d4442409f8c9a05a46078085010e09ac30882af0aaa07440bf89c28067136c54f808d002a05a43d34015811a024c326826d1c560d441ae84410c2200cc4e18c0f02fe005204ec3a90bcd01f6686895e80e702a45e84071800225b4004883680d719bc335864513d101a604281b080cf09e43c140339b9605aa016c167049d008e202848307720fcc5928023012e019c01689d70c92296434489b1024207ec030402d880a120c1dc83f30066128c08a802c80cf120c3268a590d121844157854f09e616ea017c01110e600bc51c8009002221ba031c56312c500fe3658cc712c500f62c58d8c806710145ae402985f600a411e402f90f600460bd8010805b01dc0ab40279a261024422831b17290046008889c804710146504011802228e444a40119122002600080110012008c46f8271134a26cc11c4023802200044c3800100220024011885d04ea26944508a550066377a011c011000222840ba808f0ecd004600480b90022097c0e38e5704de09d441f8165023e032200ac005000e1d6a008c023004e000400889b3001219a42ad866b1b0a00f400a883f11c209bc5158a290aee031441c885710a6212c5e582050a1e10cc169838b0d11008e0138001002226cc011866b1b0a19541e280b9032a0ab4017802d007e018c428403f8cd219ac6c28aed154e114c2d6402d945a00b444484690866337a017c001002226cc0118195004e19a43358d85007a0f1405c803f005e11a42138433086a189434489f709a617542748534805f02e41e28011000226cc01e8023004e065401f82ad0cf60da40808067145e100c035802e807f0ab415786690cd63614016846906ba10e4207826d02e2075c0e8402d816a00b4034403d8022008c013803d19c600044d983c5017205ec334866b1b0a270466386290b1e109c2a48492807b00044d986690cd636141e2817315f2331c56e854b081e11a2013c011000226cc33584591b3e19a46c28db4804703bc008c03d00120f1405c8271107e193400880ab055a0412008c02300220024138883f035e009c01f82750c2a0d8c4f78bf5154e2fc41028e67150e2ce2013c0710046002401f82750c2a0d8c5fa8027109e211c05d83af07fe02940188072804f0d8c5fa802702ea023c3648757075e0ffc0528d0d00622ce433e80739a52399a013c8931116009c1d783ff014a00c459c867d1c1e3222038c00904ea0f1405c814b178900fe0d18e6c8023004401f898480db1644532403f8022008e44a800904ea2f0a008c0090022008c01ecd691341008e0048001057a02e413a8271107e19340d78023055a0692011c0b915da07cc1b1803f004600f459c802702ea1b2404782831239009e449888b1a1a217a008c9c1035e2682004c0010012004412f8ac710fd00460048001130e00240008011133e268c03e887f004e26946bf885d00da2bc449c402780120004008899f00fa) (ReplayFast.packedGroup 6 0x253c4a3861f0259033e067895704fe24ec30a83850706063c17b85f70c3e2de40c88563129d046613f893b11aa331c0b540cd8402033408c4165843a069411f815902ca02f419b427f92a609f60d586288247048c07d8a60825b033c4ab8389070a0e0c09640cf819e254c0f4c1d30c5107760f7866e819f254c49f80cf02331dbc41140cf83ba187c1a383450682012c02480450c520fec0ca81ab124a24ec06680cf10d6331c3fc401784fa19ac00b811903d109f611d821903d212420c7c387070a0e0c0c741dd92a609fc4ad864104fa24941a383450682012c02480450182111446a866910d6156c0ee893b0322253c289820105020a0e06887f88503185c17b838507060ca43018b7884ff09fc13e892512a618a431384ff07f60e1c1c283830356074c49d893f075e0bdc30d8b0284ff0d1c022804b06820d1402487f901a2254a13ec95304f704a4313426d80b2027c0ab85e683c7184c0f140c38c26030a130c61f0cad096e30f86da8153188405440d58c6e035212bc1171a4102de30e80b681cb1874072402d895600b212ac4a500590936254802c8497129c0164249894600b2121c4ad005905460a8802c82ab05540164141828200b20a1c143005908fe23f802c847b1154016423b88a600b211cc451005908d624e802c82a7054c0164233880a00b2118c40b005908be210802c845b127c0164229894200b2113c3ab0059088e24d802c84430e9c016421d874a00b210cc4970059085e24a802c84271214016420f890e00b2104c4810059080e241802c83ff0e8401641f988b600b20f9c463005907be230802c83db0e7401641e588ca00b20eec45d0059074e206802c8357105c016414d829a00b20d2c415005906760ac810a832b107c016418f875e31aa0b7c423005905ae0678946825b158c25885ca819f0e241c283830962140c17b8cf2819b0e1c1c283830062142c19687250d2627341f08603070a0e2426e407785ee0f4430180ce805b00b44c1406b8b22046a034c09f02dd01960f68ba280b703dc07d8014805b00b4722404384b2051a016cc1500d6258402180cd025a18c444a8b1910a2113430a802d1302158c5208d02805b01ac4b0800911d62e1c066812d112a05d43d38085163219c40d180b9191a086c02d82d7022e016403b8065057601a40168b2f0bca2f6c0eb87cc80cb0674032416984ba3892096c04300d6258400488eb130e04b431483fb170e033428286150fea250c06b804702d209dc15388b5153a097411587c5151e0ebc1d986fd12de26d43b58c471cd224b417b8ab50ad2078a0b4c2d705b2225410d820d00c61a3434786490355035e15087e90c9a035a096c62f0c6e20fc15087e901af0b5c345816903aa2c3a066c06b12c200244758043019a18bc3188637130e20fc0b882a10fc20b5c0e982d8819b01ac4b08043025a158c06b86150c4e04a449682f7019a2ac2096c1911301035e0358961170e010c2268615015e19644b787af02d61d0c3b6892d0d76279a057c615089a223c01c406b9cfa2d7a021c895008623ac00089851366261c0608d850cd236d422b8961001237bc41540439bfe260c3148983008601ac294862680d726144c1806b1cfe20ac0f2880b0086338c4398e6912de21444b083fb088a24244a1897d0c2e2cac39f87490e8a1a944de812d09fe04a40ca84b114fe22540ba810103ba011c0578073116902be4e580a504ba037406b80ae825b189c4c1404383ca25841fd806b088a260c496862709fe010c295812d12fa12c430b82f70f820f2a021c82b03ca24b44c18985084e189c439803109fe39fc4b083fb00d6111404c8083010e063c4be89c50c2e0bdc0d283cb13021cfc3a289fb0dee26f4197832b152a133455880430b8a0c342fe89b313e20fe20c7c62701a2135c0c78a07086638c424781e9824a0b620f2c3d500d72614335864300d622520c0c9c5030202640b38a191419069640585810436281c3348ddf0c8a11a41be8b47167e27540d2815683c3041434441df880e057203cc68b0d12178403c8125037607bc0df82b6827f01841354115872e23f2035c06b0cde19ac3d3858b048103363b886a314d61b340ba8c7080eb0b640f6811500ea0162017c027019a04fc0e5400591e22604002802e804f00140134023800a008a05ec0050179033600280cc83bb001426c4055800a01520e9c005135505be002816e8277001409d41d1800a25520e7c005129907360028948839700144a241c7800a0bc20e1c00512810706002893c837f001449341bb800a23920dcc005119906b6002820e813f00141094063800a2a02030c00510490166002806080af07b40cf404f80c6259a012c40707e1001e3d080090f3628e43d34005800e00143d38807013e016402b804f000e00140d683fb081a105c20f84230f2a28943ab87a3014a0ebc3e88763004a00c412e86b50ef506b63148806805b136c01641ab89b62e7a0d2c4db1c9501ce26d8072802b28c400a418f89b6063a00cc4db003106860f08014833b136c13f40f181e200520cdc67d0029065e5b38014832b136c51a419196de00520c5c70f002905de25f801482e7297c00a4171919200520b7c8c3002905ae516801482cb231c00a4163918a00520b0c8630029057e640801482bb290c00a415b833a00520acc3170029)))) (q (q (q (ReplayFast.packedGroup 6 0x3842968d0d1115022e06b80b9113a022c13e889081af22743b7881481ab235444e40cb856e0b72064c39302f903160f7823b001502de25885030cbd02b64ba897b174e234203dc15102820162037c001136501b6110805880d30544110802c80cf069410e824280c708ac146828f01ca02dc56a84790b2a05ac3b0405f85fe27e453f405580c20b6a027c20903c101160b88068807f050c109802c8067092c1b9802c80230044448402985ae0b640a18054802300444b440198df201b42f240118066233c01f80c511ce0044458822b04f2064406288e7138221bc12c8a8f0e021be40338827155218a420d8a0512be24a45288962802300fc06288e70022156c000896d140e25ac4e0886f0fda32443138629109a13fc29680e10a4a0fec49489630ac212c414188270032097c09880310136032c36086c3139a1dac0e9895f061e09843f78029030e011201fc011007e25ac0bf804e807f00442ad866f0cd2190c32281ef0f95006e0a18155039606e416b40118022006c473803f10de097c064403f800225b44b482830325006e00d817b10dd006e4b48175057a209c00d8033034609744588627039a1e6c043808304a2094c45781c10546047c081806f0c22076c2ab89d4802325a401988cf002225b400088e7018a05d44b382bd104e00fc10a81cb10de050c0e688b118c2189c314812907f624a40188903014a0a5a01fc01112da0004473896902ea0af441380c512ce006c01988cf05be049c0bf817b0f3621bc047884d007e25ac33782350c5100fe4b1863d19f609cc53786630f6a1a94313862902520fec5508928802325a400d8033119e281c4b5801111ce03140e8862712ce13fc0bd886f007e22c403d8cfb00be040416b405f8c6e07f41068063038204ec347884d0b2209cc4fe403f854e356c0e582d68023006c503896b007e22c402f8967002225a401988cf040a01ec67d8a8c80bf00cc467803f116209e4115801b12d2281c4b582710c6e2704437805f0cb6281467d405f8f521ed44e589b9151e0b340708105015900fe01988cf003625a4503896b04e218dc313803f12ce14b407085251252258c67d865b0f5e1db4670403f8066233c00d8969140e25ac138863701aa017c01f40d58066233c4b48c91109a09bc31483fb0c4e21bc102896b0c6e017c32d8cfb0a5204d41418929104e0064098803105dd006e00d896b0b1615dc3e5807d8c8a08ec335401b82fe006a03dc07b104e05e415e407b81a2019e03e8628803705d43cd80d711ce25a4033896719f6258c01988cf0fda01ec047884d02f60764139886f05ae0b7c2878277020225b423a801b0f5e189c3b68129143e13242ae8bd51252181410080df01a904060aa81b881d3056429c40d799f600cc46782710c6e019c4b3865b00bf1ed44dc805e802321bc00880c98506209a02fcc91109a0a0c413801100be21ba033c29300ce22c44b480c50c4e239c2ea800112da08240df40678066233c064886f19f625a406288e704b209c431b865b0f52272c0338190819327044b440c182b22ca2044c231049100ce01988e701120a7c0e580330512239a044c03311ce009c16b81d50396044c13340858536009c16b8257039500ce07480d711ce05ec43780850c9a1a3415688b104b209dc344859102fe05d4019808912d6032414880c103ae1f6a044c96312ce022413a8c55109900ce0bf896302ea1e6c042864d12d21a3415688b103761a242c8817b10de078462780330202299441386110efe2b3c1e089290f9614b40884089840a051c2b1850f1995021604281b10566239c15a82b905321934044820904d6346c3e58175037622c45978c5512ce213413a817b10de010c38a876b0f5605fc4b1804f0a1e2a2214cc2b305310ae6473827705710af6046879a835b06b42f242b984d6193407442b3810a0acc13381c9004e0ade0a1815500b10ad64b580c90866247a159c12503960a2214cc8e701d300044b640c992d6191c06440898d0e1934135808582ea022404240c992d619a46c185770f950226074879a810b0214044407d832a074c03e40c58c4e14b4494852f10de064406282d705be032441381191162343414bc1e912bd01f603e89288527160c2b887ca837f1a3c0df8689189e2cbc32587ca8523377c4b54289804e0b5c0aa8060850f06540e98318819b08ec0f780cc80930874090823102b209b40248243164e0c2a136c155028609b20b2c3bb047226a2012c3b902b200940908164850b055411282da85071dbc4b44281875e0ff41e640cf82fe033c0eec6450c86077455240c383de1dbc5b64045808a030a0f1c04503c509fe02289ae840301143fd41c3808a0a4a0c7c045069505ae022869a809b0114026412d808a2b9a08fc167023d04660aa81c2819f191432185850b0e2a92066c00103cd024e0478093011603340ba879c819b024c045809300122dd2045c81500122212022c04512a5012e1108155005901260ac8231066d0116100812d124a05ac08c886b068e0d141a0804b00920114067828302d604b44928347068a0d040258049008a18a406681d30115033e31384ff025a24941a383450682012c0248045019e07a4045416b8c4e13fc0968925068e0d141a0804b00920114314820103a624fc30f80cf050504b6734893f0c4e13fc29685290252) (ReplayFast.packedGroup 6 0x2aa013c62709fe028c01881a30086186c14383fb00220644023802705be20fc03280e9116e1e7c0558087095e184408d855103e103a612e80a51205011e0c8862709fe028c14381d30022053411a82b7015a04fc16b827703ee07ec08d84af0c1619ac04180ab10a622dc4c7844d008d02ae30b82f7015501ce0218072802701c456388f710fe24e413e862903d225b41fd816f12f6010c41b801300e7043403980e917a1004e01883af1182044412e80a5002501c613e862902de01c2066c295019a019e3218066817b0bdc08a4017817a005a03cc079002d008601080168037006c00b4141835a005a09fc289002d048e4898016810b021400b4027804e005a01ec03d002d041e0838016821f06c400b410d839a005a085c1cb002d04062bb801681fb076c00b40fb8b16005a075c571002d020e4ce80059336259c00288bb0c2a34bc43c862903d20fec0b7819512ea20c449983af014a097401881111a52262a007c1d1002d00164cd89670ede20c400488f1133618a40b7862703d234bc5e88167001e2d4c039808318ea056c12889c5054a0012074c15b056d038662f866081a7072400b40c38c7230ea05eca070cd608ec491408d82a601ee6468016809b013410540798b16086c0fa8b8c80d7272c4fd88030cf2060c03540699066011602280170cde37143354045808a030c033cd39002d016e2c08016808b08ec0f78db6808705d400b403b8afa005a01ac17b002d00be08d80e90219008610d82da803f264400088ec802b005427f8626802b028c4c6850f133600544d1800111e6005c28889350352069c27f818d0306068c00f8e8b011a20cc0178977033a0084024402f934620fc31e828f04560004479821b0c3a08dc05c8ad50dfe1ef4017810f0b221a04238821d04da00b416d824d034a2cdc5a58035067500be30e830d005e02444b4402f875e029456a83ff11fd007e00b89a3000223cc017883302ee086c10e826d0bd216042c189a1121e007c42c803b12d208e4033403b931a184c1e28049089a25dc05283ff190e2caa010c13d0c1e00840ef401f8ca2053411e80eb01fa00ec09f401589fe06340c181a3002a03ec02d810d029601e44cd8513126a007c4b481a501c2048c182890f06ea0dec19f80d30485007e03c8045002a063427f818301f604340a5814f00b6266c2898935017a2684004883300f606bc00f890f0c96010a00fc22f00f60c0c0f6801f067d010e0048833045e08246b0824b00d2010c11e883f0e2a334c42c40bd8c82068448780e1041208ec4b48009106601ec117824a80f306340c184ff00f20052022c015008a063427f818300f303ec0a3810a80db003400582ec808b01146f48832803f00b4107801e808b060c00a84c5031a016c4cd851306aa188c49a88f309fe03ec086814f0296042c18681a9034e0294022896907fe2eda022c123034a0384036837b121d00560c684ff0306057c28785110282266c49a8015020a058c305860f00f220cc3448161008a00244b48209034a02f4080890e80f305040c6815f0a2224d40c184ff0a1e266c08280150c16058c345868902ca01e2022c04511e5059610e822f0412179c48781c106f6090a0afc14113190546004882c828313fc0c68237034605040af8147850e18920a0c18d04f6362203cc0150c1601e2094c25d0c4e18a40c884ff025224ac18c80310282182c3218641028e1b8c4da876b171e06ac4af4147836606dc0c181fd02362f8416b41418cd6360c334823b184a15dc44940ad841a005a051c17f002d018e051881a808f011c13986370c2a08ac62987a90f5e272c38389fb17fe1d0c3b682651656037c4bd8871015a0974068827b00c625c46c48564827708ac1478a68826f18f41478e2513da1a02076c2f70c62158c4a886590c0603b43d741358a22100c17b89b50ed6311c09a40d78062144420182f7043e0cbc39389b50ed6311c06b413581ae0f22098c9b5014d047e10d8016822b00c4286840313920454197406980d21a32089c23313c501e60b081050bc2027c03c410183f20f5a036c2b70496090c107806c81c306940b2406980d206ea06bc60307661a740f140d588e20952067c14d05bd022e16c808b05ad01d603a82d68117050c04f4017913a047c0688017113a242c0d5889103a6224c1fd80e1113e047c06a885f01ae09ec44580310172225c70786170cd6044c0f281811101005e44e890b0356074c080808b01c2227c08f80d501ae02e432080cf0c8619143328aa506ea005c4e2824d029a0262080c0e1113e0774080411f81c2227c08f866901c2227c0ee811f8ab6227448581d3112606ac44881951116189c27f811f193a225a08fc89d09ae189a080c0e10cd2227a070c90b113a035c05c81d3032a06ac449888b01c2034408f885f020234344408c3901e631d208fc89d198e03860708897023e217c44e81d3112606ac44881951116035c4e388d4823f038444b8563113a065444581ab1122383c30a81d311260fec2e080d70172068c01881131102189c09b8197186e00e43a289bd1561044e1d7825d0f7d03860708c711139038644d889d01c2217c297810081c3226c44e80e1140a225a088c1a307b20c7c686819a81c3226c44e80d70322040429680e11116220420086290356096c44841018c4e2272070c0d7113a)) (q (ReplayFast.packedGroup 6 0xec00881530c2a21ec04788bd0156156c2228433086e10e40a5813704d618c403940678432051415b403b80fe004410e801b0076149c2f38225013e07040ab8125005a08c408b81088077023c222855b0036054c034802300fe003c6f5800b0056023408f814702b6041c4d08631012e22f441f816904e602ea00ec08d003a01fc008401d8076015c005855b088a003c4c68935156a0bdc0598770801703ac1bd800f121e01fc008808b00f603dc015808d00ae1114007813d026613fc21984350296002c4d0800d003a0c3404b887b131a24d41fc80c50062026c3764057801e0d5c04b400d801e2684402809710f6263449a80c505ee00c4702400b80560234005807f0022008c081400b80f604cc00d837b019a023c02b800b086e019a005c06d001a002c0e3811a819b01ec2ee807f06f600ac1ae846d02b5022e00d821d0242022a048c00f019901ee00d807b0117047c2f3407b845a01ea03fc0eb06f608e403f4073907e09cc048401b814e15241bd808b028e006c11c8011001e01cc04b408b801e07ec078808b00e1056e03282de82af0444083805882a714c410e8a22828f0adc03d414581e204da00dc01b03cd04f601a80a7001e025c43d825f04ba23cc04788bc822f008c01583c5022e027c16f81450205045e045811700f50426032807a8207156c00789a1107e09cc0814053801e25dc1ff809680a3014c02881470509040e4d08977012e18c402440cd900a263449a887b019a025a02bc0ed0206015c59f85e7020a085c03141058c1603a406b806d0211015e076809f00ae044409e8139026e042407480d7020a01b418c839f06f6177a081c0ed0206047c59f4103801e040c074815181ae243a081c10301da05b409c8063020e10cc0cf800d01d6156204ec1210139053e1dc8233012a0fca0a6c471013605ca079c401161501060798040808b07cc022414b847a01120a4c1490089039e0738044828f19c415d41418ce216f2031c68900c504fe346806282731a2c03141378d1e018a09ac20f00c504a60a5806282470abc03141158562018a088c2ab00c5041e1548062820b122c03141018542018a07dc2a700c503c62da806281db041403140e98c96018a06bc64900c503463268062802f140400b401384ba004a067c0090271033630b80d6818b184c09a405f8c2e017a03bc61500ed02de30b8564816b186409b40478c62011a024c3ff0421009601280488163003c08340af801e2972055c00f1b75029e0078de88133003c49a4097801e20ca03ac24f00ea094204ac20300c5013e031899b009e36ea049c99b00a2018c11381410bd204ac08240918cc229e4712408f839e04640454089801e24d4288898c80d7183c31e806a8087098c13281c501be010a027c64b009d021e00785e90bca04ac0ab4083847e022203fc00f121d01e600788f280e700244794071800223ca037c097008901a6007887a80cf013c0314043831e1bba003c043000d01960a680448057048c0154063801e268a02dc2730de50116007885880430adc01040238046022a003c0950122001c649402b80b619a40378643001e23cc03c85e2804f090c126823f0851008e03081550045006e006800b0035007e30984cc8037001c3d140178f561dac30984b10ac633fc115863704e61b7433083ad1a0d004e17b80310806185437186e9136a1dac09a8c47153600ac5ea859708962c1c13f400f801e004c13e86290c4e010c00883fb03a60654143816f09fe028c00d8017004e1e8c41a808f003d009e004807f11d2238c47a879d0ac62ac4047877110821a8c01c4017802618a40b7827d0022003c33889b3008a002400b401f903620a4410881104ea0ebc055844d095e17f42588ae101e2158c041401b82a223b2007c0130036003a009c629035600440b7819500c6009c0f4801f0c4e00d4009806700ca20a4438897904ba04a401880b080cf189c0ca8013008624dc3ab806702de06ac04780c5010d004e009863109fe06ac008816f032a0fec02181e9003e01a4002856300e201944108047179d01c630b892b05ee02d40cc884e80d3004c31881ab002206541fd802703d2007c08f807b011604fc06782b7045220fc0fd85e50ab601a4495884f05ee11341398c8280d3018c013811f027e20fc11580cf003e064425880130c6206ac008861702de06540f48237158a0ebc03287991042211c39f8038802701a400940638c5207a40d5819502de018c45980651155018e01381e9006a01ca013c01f00e223dc03f8063019a23d431886291756074c0d5884111d2011c008401f803e009c034c1950c51009e0f48013006a028c4b88875125e1dbc13e80270c5101961fd8011002601c41d7806500fe033404988f5108218c42268951003f028c00f406583a60fec0088013004e0194034803500e62e7441c887501322184068887d1706335c01c40698022029c3a289bd00d2026405b88d48133019c5ce8087047607bc1bf40878cde19ac04c80fb02020902034c0110c2e01a40c888d501062e7441c887d089a03b2034c011014e1d144de80b680cb00d440940278086074c1fd8011034601cc0138069106a205c5b9861510221134140873f139a39c4008861514a203b40c88082804f074c0d18073004d011e2b180ae804f028c008862709fe009c68688b70962) (ReplayFast.packedGroup 5 0x1c0388156800700c40038013012e00c44d0887b00060024003806304ba00ac41f822b005a005c2ad85631b26007408f8621031a006c122821d00321c0200bc02d000e00ac41f863704e608ac43d825d00c6184c00b801d096218840c68505003602a412281a5075a1bf43b587ab098e0bcc330401d800e266c08f80ed009e00ec049815700f604da00bc02d000e00ac41f822b10f60974031801d0c42063400d8245034a005c37e402d813602940a78976803724d407c8d0d003625da00ec87b00c6001c015883f0c26016c12e8237003a25dc015883f04561ea44e58ad504ee01ca00ec233005a07e411c890f01ae04a400e403184fa000a016c095029e02fc12540038012003c43d8deb134225a404b80b9089a001c0318075117a0974015883f0456000c2ad85631b26047c016821d0bd21794090859101e2299415b877f05b61c14591402d800e047c04880930726055c04380ca800718dc139896901721134024866112ee1ea43d78095139a03743a1876d0006266c0188231043a012c016824902ae019a018c969126a015c4f3400392ee025440289190a1e01dc1238bd5126a000c118872300960c440ab8b97027e056464d402b820200ac15b82db011a01b2004c06f000e0024007801380ea22f2004c097000e019400780111342016441f822b0c6e002404a80310026266c08f82db02ae089c049800b049900c604a80650462012c016824b02ae07b40a58151027d004e007887b00c6143c4d085630b82025c003801100b220fc1158637001202541ec825d100a246403289350062004c04582db027e04dc0fe810b015a03a406b8591023a06d407f890f0312011405e824d0e520322045c0070222042c0ad400990f609746f5800700ca018c4bb80a5075e02a404c80091336013c08f809301150266032809904ee0b6c0858135027e03a406b890f008a07b4126409984ba033c56a405982020162004c50f12ee0ffc05c8935085200c417b81310e9a1c9c3d6832f08e20262003c079000e01e40088009012f029c04b4099872600b200fc0630c2e022404c82f713f2007a01dc121013a35ec01d408d826a042a045c15705b501fe086811900e501ee16d82230bc901b6068813e80b300ac036810b00b2052416d402f84ce09ac08780d302da182c0a0802e80eb03ec03a407385ae0b6405682b680e3055466e406d81a20454036402b81a2048c015406d81ce09aa020c04101f900ee0768157020a00ea031c00f131900ee07681388057034c134401d812a018a00dc0950225002e055800f003601c4005801c803710dc219801b00c5002e015800f134204f400d800b00fe))) (q (q (ReplayFast.packedGroup 4 0x26f447e84c703121cf200ac1a30006187411b844d0c621954058800100f2018c30b8005008e19644bb87a90f6a1ebc4e689fb0db21d0c3b6805d00ee24d41188015003e03042368373006600fc238810b149e2c3200fc2310496090c10982210216015200ac003000201e40938143056e042c14e80d3005e03f406c803701e9004e0018655000201e40118d92801320fc00e8273089a001c001863d00c6185c0008079001e025c00a80490cc2004c4bb87a9126a002400bc07f117900264e58097000618740b48008802b025c00788051232000c0008079107e0074139844d0caa001c031855b0ac615842b48d93023e023c02888bd0c3a00a436086d30dc2007c38586ff0ef20a2c53188030036005c00a818500ae309c60f812c803f003c04b82731232000c0008079011e22f4014873f007225dc22686d301b61da4115828f023e18f409d8265037a037c020816b03fe1d8400f85e508f200942c880b4805308ac001828f0c3a18f44e587070516200c0c28042803b003c07789a0803708742f285e90b22299409040198006018c13f869501862fac10381c2802f036c026812f03d500260ac89fb13960a3c0728a6300d60532003c03500d1000e00189b300fa003c01e8668800700240018029000d004e309844d08060bdc07040098006) (ReplayFast.packedGroup 3 0x1b0c3eb40059066201448c81a30006187411b844d0c621954058800100f2018c30b80050a1e011c32c89770f521ebc3d889cd13f61d0c3b6872b00ba017c05b807717aa24d4118801901c600bc2c6829d06f60adc00d401980c6000c4e6805d13f6143c30e823701b227d4040818b02ba006423883ad0861006e13b8061161a088406a40158012007400388330026000c000807900c6185c00a811f003e087400d85e90eee13fc090876b0962132200fc003000201e408f8833100a001c0d1801d089a195403186170122015c0448935001a0e4c19282f7018a17a404383cb0dfa1b0c09580210e8a307c05080f304ee)) (q (ReplayFast.packedGroup 2 0x5a002c0a7015e003c0028009117a000c000808500f100160078833000e00740048013002a001400580ab001a0874041805312ee00e4052873f0e921a4c35287ad018e11c4093824c801b0054004801d000e20cc00980050156002c05888050346113432a80630122015c0448935001a0e4c19280c5004e) (ReplayFast.packedGroup 0 0x28c0588011001e393400180a710660014000807904ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2304747 : (runProg 6 (evenMask 217) (s2304747,get4 s2304747 0) p2304747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h48 h60 h64 h89 h90 h92 h94 h122 h123 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2304747 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3931,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1189,Z2232,(R u57 Z2925 57)⟩,⟨⟨(R Z410 u10 10),(R Z4000 u22 22),(R Z410 u10 10),(R Z410 u10 10)⟩,Z1558,Z2411,Z3237⟩,⟨⟨(R u7 Z707 7),Z4085,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1749,Z2648,Z3577⟩,⟨⟨(R u82 (R Z913 u66 66) 82),(R Z4149 u48 48),(R u82 (R Z913 u66 66) 82),(R u82 (R Z913 u66 66) 82)⟩,Z1958,Z2794,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3948,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1226,Z2267,(R u57 Z3014 57)⟩,⟨⟨Z499,(R Z4016 u22 22),Z499,Z499⟩,Z1583,Z2479,Z3335⟩,⟨⟨(R u71 Z748 71),Z4101,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1819,Z2681,Z3645⟩,⟨⟨Z966,(R Z4165 u60 60),Z966,Z966⟩,Z2051,Z2819,Z3854⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3965,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1363,(R u101 Z2320 101),(R u121 Z3132 121)⟩,⟨⟨Z564,Z4049,Z564,Z564⟩,Z1609,(R u121 Z2529 121),Z3432⟩,⟨⟨Z791,Z4117,Z791,Z791⟩,(R u37 Z1873 37),(R u37 Z2710 37),Z3708⟩,⟨Z1038,(R u121 Z2109 121),Z2859,Z3885⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3982,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1447,Z2369,Z3183⟩,⟨⟨(R Z620 u5 5),Z4066,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1659,Z2617,Z3508⟩,⟨⟨Z811,(R Z4133 u48 48),Z811,Z811⟩,Z1905,Z2758,Z3754⟩,⟨(R u7 Z1137 7),Z2191,(R Z2907 u128 128),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1205 u22 22),Z2252,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z424 65),(R Z4004 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1563,Z2420,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u7 Z719 7),(R Z4089 u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1761 u66 66),Z2654,Z3591⟩,⟨⟨Z922,Z4153,Z922,Z922⟩,(R u37 (R u7 Z1974 7) 37),Z2798,Z3824⟩⟩,⟨⟨⟨Z156,Z3952,Z156,Z156⟩,Z1231,Z2273,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z519,Z4037,Z519,Z519⟩,Z1588,(R Z2485 u128 128),Z3373⟩,⟨⟨Z759,Z4105,Z759,Z759⟩,Z1839,Z2687,Z3654⟩,⟨Z980,Z2056,Z2830,Z3873⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3969,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1367,Z2339,(R u121 Z3142 121)⟩,⟨⟨(R Z570 u10 10),Z4053,(R Z570 u10 10),(R Z570 u10 10)⟩,Z1617,(R Z2563 u18 18),Z3437⟩,⟨⟨Z798,Z4121,Z798,Z798⟩,(R u37 Z1885 37),(R u101 Z2729 101),Z3715⟩,⟨Z1051,Z2138,Z2875,Z3897⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3987,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1495 u89 89) u94 94),Z2377,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z631,Z4071,Z631,Z631⟩,(R u37 (R u1 Z1678 1) 37),Z2621,Z3514⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4137 u60 60),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u37 Z1909 37),Z2770,Z3775⟩,⟨(R u7 Z1148 7),Z2195,(R Z2911 u128 128),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3939,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1213,Z2257,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4008 u22 22),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1568,Z2434,(R Z3263 u123 123)⟩,⟨⟨(R u7 Z725 7),Z4093,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1787,Z2663,Z3613⟩,⟨⟨Z935,Z4157,Z935,Z935⟩,(R u101 (R u71 Z2000 71) 101),Z2806,Z3828⟩⟩,⟨⟨⟨Z161,Z3956,Z161,Z161⟩,(R u57 Z1253 57),Z2299,(R u57 Z3106 57)⟩,⟨⟨Z535,Z4041,Z535,Z535⟩,Z1595,(R u57 Z2490 57),Z3385⟩,⟨⟨Z770,Z4109,Z770,Z770⟩,Z1850,Z2692,Z3663⟩,⟨(R Z993 u18 18),(R u57 Z2070 57),Z2837,Z3877⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3973 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2356,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z576 74),Z4057,(R u74 Z576 74),(R u74 Z576 74)⟩,(R Z1630 u64 64),(R Z2567 u18 18),Z3449⟩,⟨⟨Z802,Z4125,Z802,Z802⟩,(R u101 Z1891 101),(R u101 Z2740 101),Z3721⟩,⟨(R Z1072 u69 69),(R Z2142 u10 10),(R Z2884 u64 64),(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3991,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1504,Z2382,Z3211⟩,⟨⟨(R Z651 u69 69),Z4075,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u101 (R u65 Z1704 65) 101),Z2630,Z3525⟩,⟨⟨(R u65 Z856 65),Z4141,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u37 Z1915 37),Z2783,Z3782⟩,⟨(R u71 Z1165 71),(R Z2217 u123 123),(R u57 Z2917 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3944,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1222,Z2263,(R u57 Z3010 57)⟩,⟨⟨(R u74 (R Z488 u66 66) 74),(R Z4012 u22 22),(R u74 (R Z488 u66 66) 74),(R u74 (R Z488 u66 66) 74)⟩,Z1579,Z2468,Z3322⟩,⟨⟨(R u71 Z740 71),(R Z4097 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1813,Z2676,Z3617⟩,⟨⟨Z952,Z4161,Z952,Z952⟩,(R Z2033 u48 48),Z2811,Z3833⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3960,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1353,(R u101 Z2311 101),(R u57 Z3116 57)⟩,⟨⟨Z546,Z4045,Z546,Z546⟩,Z1603,(R u57 Z2503 57),Z3401⟩,⟨⟨(R Z782 u48 48),Z4113,(R Z782 u48 48),(R Z782 u48 48)⟩,Z1866,Z2699,Z3670⟩,⟨(R u82 Z1000 82),(R u121 Z2093 121),Z2850,Z3881⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3977 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1399,Z2365,(R Z3179 u64 64)⟩,⟨⟨Z599,Z4061,Z599,Z599⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2588 u122 122),Z3458⟩,⟨⟨Z806,Z4129,Z806,Z806⟩,(R u101 Z1898 101),Z2748,Z3739⟩,⟨(R u82 Z1115 82),Z2170,Z2891,Z3908⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3995,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1554,(R Z2404 u48 48),(R Z3233 u64 64)⟩,⟨⟨(R Z678 u10 10),Z4079,(R Z678 u10 10),(R Z678 u10 10)⟩,Z1727,(R Z2644 u123 123),Z3557⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z4145,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,(R u101 Z1937 101),Z2790,Z3787⟩,⟨(R u71 Z1174 71),(R Z2222 u123 123),(R u57 Z2921 57),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3932,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1199,Z2238,(R u57 Z2926 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4001 u22 22),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1559,Z2414,Z3251⟩,⟨⟨(R u7 Z713 7),Z4086,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1750,Z2650,Z3578⟩,⟨⟨Z917,(R (R Z4150 u48 48) u60 60),Z917,Z917⟩,(R u37 (R u7 Z1962 7) 37),Z2795,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3949,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1227,Z2268,(R u57 Z3015 57)⟩,⟨⟨Z500,Z4034,Z500,Z500⟩,Z1584,(R Z2482 u128 128),Z3337⟩,⟨⟨(R u71 Z749 71),Z4102,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1822,Z2682,Z3651⟩,⟨⟨Z970,(R Z4166 u60 60),Z970,Z970⟩,Z2053,Z2821,Z3861⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3966,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1364,Z2325,(R u121 Z3136 121)⟩,⟨⟨(R Z567 u10 10),Z4050,(R Z567 u10 10),(R Z567 u10 10)⟩,Z1611,Z2537,Z3433⟩,⟨⟨Z794,(R Z4118 u48 48),Z794,Z794⟩,(R u37 Z1875 37),(R u37 Z2712 37),Z3710⟩,⟨(R (R Z1044 u5 5) u22 22),Z2112,Z2860,Z3886⟩⟩,⟨⟨⟨Z334,Z3983,Z334,Z334⟩,Z1469,Z2370,(R Z3184 u64 64)⟩,⟨⟨(R Z621 u5 5),Z4067,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u37 (R u1 Z1666 1) 37),Z2618,Z3509⟩,⟨⟨(R u1 Z825 1),Z4134,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u37 Z1906 37),Z2764,Z3756⟩,⟨(R u7 Z1139 7),Z2192,Z2908,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1206 u22 22),Z2254,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z431 65),(R Z4005 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1564,Z2427,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u7 Z720 7),(R Z4090 u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1763 u66 66),Z2657,Z3593⟩,⟨⟨Z924,Z4154,Z924,Z924⟩,(R u101 (R u71 Z1988 71) 101),Z2799,Z3825⟩⟩,⟨⟨⟨Z157,(R Z3953 u48 48),Z157,Z157⟩,(R u57 Z1248 57),(R u37 Z2278 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z522,Z4038,Z522,Z522⟩,Z1589,(R Z2486 u128 128),Z3375⟩,⟨⟨Z761,Z4106,Z761,Z761⟩,Z1842,Z2688,Z3656⟩,⟨Z989,Z2057,Z2832,Z3874⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3970,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1384,Z2346,(R u121 Z3143 121)⟩,⟨⟨Z571,Z4054,Z571,Z571⟩,Z1627,(R Z2564 u18 18),Z3439⟩,⟨⟨Z799,Z4122,Z799,Z799⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2732 101),Z3716⟩,⟨Z1054,(R Z2139 u10 10),(R Z2880 u64 64),Z3898⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3988,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1496 u89 89) u94 94),Z2378,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z635,(R Z4072 u48 48),Z635,Z635⟩,(R u101 (R u65 Z1692 65) 101),Z2624,Z3515⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4138,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,(R u37 Z1910 37),(R Z2776 u22 22),Z3776⟩,⟨(R u7 Z1149 7),Z2200,(R u57 Z2914 57),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3940,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1217,Z2259,(R u57 Z2951 57)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z4009 u22 22),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1571,Z2462,Z3318⟩,⟨⟨(R u71 Z733 71),Z4094,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1788,Z2666,Z3614⟩,⟨⟨Z945,Z4158,Z945,Z945⟩,Z2011,Z2807,Z3829⟩⟩,⟨⟨⟨Z185,(R Z3957 u60 60),Z185,Z185⟩,(R u57 Z1254 57),(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨⟨Z538,Z4042,Z538,Z538⟩,Z1597,(R u57 Z2493 57),Z3386⟩,⟨⟨Z772,Z4110,Z772,Z772⟩,Z1852,Z2693,Z3665⟩,⟨(R Z994 u18 18),(R u57 Z2074 57),Z2839,Z3878⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3974,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2358,Z3155⟩,⟨⟨(R u74 Z583 74),(R Z4058 u48 48),(R u74 Z583 74),(R u74 Z583 74)⟩,(R Z1631 u64 64),Z2568,Z3451⟩,⟨⟨Z803,(R Z4126 u60 60),Z803,Z803⟩,(R u101 Z1892 101),(R u101 Z2742 101),Z3722⟩,⟨(R Z1075 u69 69),(R Z2143 u10 10),(R Z2885 u64 64),Z3905⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z3992 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1510,Z2394,Z3225⟩,⟨⟨Z652,(R Z4076 u60 60),Z652,Z652⟩,Z1712,Z2632,Z3545⟩,⟨⟨(R u90 (R u82 Z892 82) 90),Z4142,(R u90 (R u82 Z892 82) 90),(R u90 (R u82 Z892 82) 90)⟩,(R u101 Z1933 101),Z2784,Z3783⟩,⟨(R u71 Z1167 71),(R Z2219 u123 123),(R u57 Z2918 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3945,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1223,Z2264,(R u57 Z3011 57)⟩,⟨⟨Z493,(R Z4013 u22 22),Z493,Z493⟩,Z1580,Z2470,Z3324⟩,⟨⟨(R u71 Z742 71),(R Z4098 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1814,Z2678,Z3619⟩,⟨⟨Z958,(R Z4162 u60 60),Z958,Z958⟩,(R Z2035 u48 48),Z2813,Z3835⟩⟩,⟨⟨⟨Z287,(R Z3961 u22 22),Z287,Z287⟩,Z1358,(R u101 Z2313 101),(R u57 Z3117 57)⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,Z1605,(R u121 Z2516 121),Z3424⟩,⟨⟨Z787,Z4114,Z787,Z787⟩,Z1867,Z2700,Z3689⟩,⟨Z1003,(R u121 Z2096 121),Z2855,Z3882⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3978,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1400,Z2366,(R Z3180 u64 64)⟩,⟨⟨Z602,(R Z4062 u60 60),Z602,Z602⟩,(R (R Z1656 u94 94) u128 128),Z2594,Z3469⟩,⟨⟨Z807,Z4130,Z807,Z807⟩,(R u101 Z1899 101),Z2753,Z3750⟩,⟨(R Z1126 u94 94),Z2183,Z2895,Z3910⟩⟩,⟨⟨⟨Z387,(R Z3996 u60 60),Z387,Z387⟩,Z1555,(R Z2406 u48 48),(R Z3234 u64 64)⟩,⟨⟨(R u74 Z679 74),Z4080,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1728,(R Z2645 u123 123),Z3572⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z4146,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,(R u101 Z1939 101),Z2791,Z3789⟩,⟨(R u71 Z1175 71),Z2223,(R u57 Z2922 57),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3933 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1200,Z2250,(R u57 Z2927 57)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4002 u22 22),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1560,Z2415,Z3252⟩,⟨⟨(R u7 Z714 7),Z4087,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1752,Z2651,Z3579⟩,⟨⟨Z919,(R Z4151 u48 48),Z919,Z919⟩,(R u37 (R u7 Z1971 7) 37),Z2796,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3950,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1228,Z2269,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z503,Z4035,Z503,Z503⟩,Z1585,Z2483,Z3339⟩,⟨⟨(R u71 Z751 71),Z4103,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1825,Z2684,Z3652⟩,⟨⟨Z976,Z4167,Z976,Z976⟩,Z2054,Z2824,Z3866⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3967,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1365,Z2329,(R u121 Z3137 121)⟩,⟨⟨(R Z568 u10 10),Z4051,(R Z568 u10 10),(R Z568 u10 10)⟩,Z1612,Z2541,Z3434⟩,⟨⟨Z796,(R Z4119 u48 48),Z796,Z796⟩,(R u37 Z1879 37),(R u37 Z2719 37),Z3712⟩,⟨(R (R Z1046 u5 5) u22 22),Z2117,Z2862,Z3895⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3984,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1470,Z2371,Z3192⟩,⟨⟨(R Z625 u5 5),Z4069,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u37 (R u1 Z1672 1) 37),Z2619,Z3510⟩,⟨⟨(R Z833 u18 18),Z4135,(R Z833 u18 18),(R Z833 u18 18)⟩,(R u37 Z1907 37),Z2765,Z3757⟩,⟨(R u7 Z1141 7),Z2193,(R Z2909 u128 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3937,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1210,Z2255,(R u121 Z2940 121)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z4006 u22 22),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1565,Z2430,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4091,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1765,Z2659,Z3609⟩,⟨⟨Z926,(R Z4155 u60 60),Z926,Z926⟩,(R u101 (R u71 Z1997 71) 101),Z2800,Z3826⟩⟩,⟨⟨⟨Z158,Z3954,Z158,Z158⟩,(R u57 Z1250 57),(R u37 Z2291 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z525,Z4039,Z525,Z525⟩,Z1592,(R Z2487 u128 128),Z3382⟩,⟨⟨Z764,(R Z4107 u48 48),Z764,Z764⟩,Z1843,Z2690,Z3658⟩,⟨(R Z991 u18 18),Z2064,Z2833,Z3875⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3971,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1388 u89 89) u92 92),Z2348,(R u121 Z3144 121)⟩,⟨⟨(R Z572 u10 10),Z4055,(R Z572 u10 10),(R Z572 u10 10)⟩,(R Z1628 u64 64),(R Z2565 u18 18),Z3443⟩,⟨⟨Z800,Z4123,Z800,Z800⟩,(R u101 Z1889 101),(R u101 Z2736 101),Z3718⟩,⟨Z1058,(R Z2140 u10 10),(R Z2881 u64 64),Z3900⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3989,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1498 u89 89) u94 94),Z2380,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R Z646 u69 69),Z4073,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),Z2626,Z3519⟩,⟨⟨(R u65 Z849 65),Z4139,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 Z1911 37),Z2780,Z3778⟩,⟨(R u71 Z1161 71),Z2201,(R u57 Z2915 57),Z3921⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3941 u22 22),Z88,Z88⟩,Z1219,Z2260,(R u57 Z2952 57)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R (R Z4010 u22 22) u48 48),(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1572,Z2463,Z3319⟩,⟨⟨(R u71 Z736 71),Z4095,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1791,Z2674,Z3615⟩,⟨⟨Z948,(R Z4159 u60 60),Z948,Z948⟩,Z2023,Z2808,Z3830⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3958,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1256 u26 26),(R u101 Z2307 101),(R u57 Z3111 57)⟩,⟨⟨Z540,(R Z4043 u48 48),Z540,Z540⟩,Z1598,(R u57 Z2497 57),Z3388⟩,⟨⟨Z775,(R Z4111 u60 60),Z775,Z775⟩,Z1854,Z2696,Z3666⟩,⟨Z995,(R u57 Z2076 57),Z2841,Z3879⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3975,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1392 u92 92) u123 123),Z2359,Z3158⟩,⟨⟨(R u74 Z585 74),Z4059,(R u74 Z585 74),(R u74 Z585 74)⟩,(R Z1632 u64 64),Z2573,Z3452⟩,⟨⟨Z804,(R Z4127 u60 60),Z804,Z804⟩,(R u101 Z1895 101),(R u101 Z2745 101),Z3724⟩,⟨(R u82 Z1103 82),(R u74 Z2156 74),Z2886,Z3906⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3993,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1516,Z2395,Z3231⟩,⟨⟨(R Z674 u10 10),Z4077,(R Z674 u10 10),(R Z674 u10 10)⟩,Z1724,(R Z2641 u123 123),Z3550⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4143,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,(R u101 Z1934 101),Z2786,Z3784⟩,⟨(R u71 Z1171 71),(R Z2220 u123 123),(R u57 Z2919 57),(R Z3925 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3946,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1224,Z2265,(R u57 Z3012 57)⟩,⟨⟨Z496,(R (R Z4014 u22 22) u60 60),Z496,Z496⟩,Z1581,Z2474,Z3327⟩,⟨⟨(R u71 Z745 71),Z4099,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1817,Z2679,Z3620⟩,⟨⟨Z961,Z4163,Z961,Z961⟩,Z2048,Z2815,Z3837⟩⟩,⟨⟨⟨Z288,Z3963,Z288,Z288⟩,Z1360,(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨⟨Z553,(R Z4047 u60 60),Z553,Z553⟩,Z1606,(R u121 Z2519 121),Z3425⟩,⟨⟨Z788,Z4115,Z788,Z788⟩,Z1869,(R u37 Z2703 37),Z3690⟩,⟨Z1023,(R u121 Z2102 121),Z2856,Z3883⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3979,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1402,Z2367,(R Z3181 u64 64)⟩,⟨⟨Z605,Z4063,Z605,Z605⟩,(R (R Z1657 u92 92) u128 128),Z2615,Z3477⟩,⟨⟨Z808,Z4131,Z808,Z808⟩,(R u101 Z1901 101),Z2754,Z3752⟩,⟨Z1129,Z2185,Z2898,Z3912⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3997,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1556,(R Z2407 u48 48),(R Z3235 u64 64)⟩,⟨⟨(R Z702 u94 94),Z4083,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1729,(R Z2646 u123 123),Z3574⟩,⟨⟨(R u90 (R u82 Z905 82) 90),(R Z4147 u48 48),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,(R u101 Z1940 101),Z2792,Z3791⟩,⟨Z1182,Z2225,(R u57 Z2923 57),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3934 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1201,Z2251,(R u57 Z2928 57)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4003 u22 22),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1562,Z2418,Z3257⟩,⟨⟨(R u7 Z716 7),Z4088,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1760 u66 66),Z2653,Z3589⟩,⟨⟨Z921,(R Z4152 u48 48),Z921,Z921⟩,(R u37 (R u7 Z1973 7) 37),Z2797,Z3823⟩⟩,⟨⟨⟨Z155,Z3951,Z155,Z155⟩,Z1229,Z2271,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z515,Z4036,Z515,Z515⟩,Z1586,(R Z2484 u128 128),Z3372⟩,⟨⟨Z758,Z4104,Z758,Z758⟩,Z1828,Z2685,Z3653⟩,⟨Z979,Z2055,Z2829,Z3868⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3968,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1366,Z2335,(R u121 Z3138 121)⟩,⟨⟨(R Z569 u10 10),Z4052,(R Z569 u10 10),(R Z569 u10 10)⟩,Z1614,Z2562,Z3436⟩,⟨⟨Z797,Z4120,Z797,Z797⟩,(R u37 Z1880 37),Z2722,Z3713⟩,⟨(R (R Z1047 u5 5) u22 22),Z2119,Z2863,Z3896⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3986,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1494 u89 89) u94 94),Z2375,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z628,Z4070,Z628,Z628⟩,(R u37 (R u1 Z1677 1) 37),Z2620,Z3512⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4136,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u37 Z1908 37),Z2767,Z3763⟩,⟨(R u7 Z1146 7),Z2194,(R Z2910 u128 128),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3938,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1212,Z2256,(R u121 Z2942 121)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4007 u22 22),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1566,Z2432,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4092,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1773,Z2660,Z3610⟩,⟨⟨Z932,Z4156,Z932,Z932⟩,(R u101 (R u71 Z1999 71) 101),Z2802,Z3827⟩⟩,⟨⟨⟨Z159,Z3955,Z159,Z159⟩,(R u57 Z1251 57),(R u37 Z2294 37),Z3105⟩,⟨⟨Z529,Z4040,Z529,Z529⟩,Z1594,Z2488,Z3384⟩,⟨⟨Z769,Z4108,Z769,Z769⟩,Z1844,Z2691,Z3660⟩,⟨(R Z992 u18 18),(R u57 Z2067 57),Z2834,Z3876⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3972,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2349,(R u121 Z3149 121)⟩,⟨⟨(R u74 Z573 74),Z4056,(R u74 Z573 74),(R u74 Z573 74)⟩,(R Z1629 u64 64),(R Z2566 u18 18),Z3446⟩,⟨⟨Z801,Z4124,Z801,Z801⟩,(R u101 Z1890 101),(R u101 Z2738 101),Z3719⟩,⟨(R Z1070 u69 69),(R Z2141 u10 10),Z2882,(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3990,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1503,Z2381,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z647 u69 69),Z4074,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u101 (R u65 Z1703 65) 101),Z2627,Z3524⟩,⟨⟨(R u65 Z853 65),(R Z4140 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u37 Z1912 37),Z2781,Z3780⟩,⟨(R u71 Z1163 71),Z2203,(R u57 Z2916 57),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3943,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1221,Z2261,(R u57 Z2954 57)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4011 u22 22),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1577,Z2465,Z3321⟩,⟨⟨(R u71 Z739 71),Z4096,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1799,Z2675,Z3616⟩,⟨⟨Z950,Z4160,Z950,Z950⟩,Z2030,Z2810,Z3832⟩⟩,⟨⟨⟨Z247,Z3959,Z247,Z247⟩,Z1341,(R u101 Z2310 101),(R u57 Z3112 57)⟩,⟨⟨Z541,Z4044,Z541,Z541⟩,Z1600,(R u57 Z2499 57),Z3390⟩,⟨⟨(R Z780 u48 48),Z4112,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1865,Z2697,Z3668⟩,⟨(R Z996 u18 18),(R u57 Z2080 57),Z2843,Z3880⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3976,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1393 u89 89) u123 123),Z2361,Z3178⟩,⟨⟨(R Z597 u92 92),Z4060,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u82 Z2580 82),Z3454⟩,⟨⟨Z805,Z4128,Z805,Z805⟩,(R u101 Z1896 101),(R u101 Z2746 101),Z3733⟩,⟨(R u82 Z1109 82),(R Z2164 u122 122),Z2888,Z3907⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3994,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1553,Z2401,(R Z3232 u64 64)⟩,⟨⟨(R Z675 u10 10),Z4078,(R Z675 u10 10),(R Z675 u10 10)⟩,Z1726,(R Z2642 u123 123),Z3555⟩,⟨⟨(R u82 Z897 82),(R Z4144 u60 60),(R u82 Z897 82),(R u82 Z897 82)⟩,(R u101 Z1936 101),Z2788,Z3786⟩,⟨(R u71 Z1172 71),(R Z2221 u123 123),(R u57 Z2920 57),(R Z3926 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3947,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1225,Z2266,(R u57 Z3013 57)⟩,⟨⟨Z497,(R Z4015 u22 22),Z497,Z497⟩,Z1582,Z2476,Z3328⟩,⟨⟨(R u71 Z746 71),Z4100,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1818,Z2680,Z3644⟩,⟨⟨Z964,Z4164,Z964,Z964⟩,Z2049,Z2817,Z3841⟩⟩,⟨⟨⟨Z293,Z3964,Z293,Z293⟩,Z1362,(R u101 Z2317 101),(R u57 Z3123 57)⟩,⟨⟨Z555,Z4048,Z555,Z555⟩,Z1607,(R u121 Z2525 121),Z3427⟩,⟨⟨Z790,Z4116,Z790,Z790⟩,Z1870,(R u37 Z2706 37),Z3707⟩,⟨Z1034,(R u121 Z2106 121),Z2858,Z3884⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z3980 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1411,Z2368,(R Z3182 u64 64)⟩,⟨⟨Z609,Z4064,Z609,Z609⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2616,Z3485⟩,⟨⟨Z810,Z4132,Z810,Z810⟩,(R u101 (R Z1904 u69 69) 101),Z2755,Z3753⟩,⟨(R u7 Z1132 7),Z2188,(R Z2906 u128 128),Z3913⟩⟩,⟨⟨⟨(R u1 Z401 1),Z3998,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1557,Z2409,(R Z3236 u64 64)⟩,⟨⟨Z705,Z4084,Z705,Z705⟩,Z1732,Z2647,Z3575⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z4148 u48 48),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,(R u101 Z1941 101),Z2793,Z3792⟩,⟨Z1187,Z2227,(R u57 Z2924 57),Z3930⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2304747 ok2304747)
