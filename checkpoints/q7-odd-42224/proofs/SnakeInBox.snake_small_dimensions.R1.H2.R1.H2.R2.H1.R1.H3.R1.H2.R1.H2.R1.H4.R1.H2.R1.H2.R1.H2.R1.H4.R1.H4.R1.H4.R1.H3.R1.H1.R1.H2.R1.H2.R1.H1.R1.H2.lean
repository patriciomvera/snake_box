import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2486812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 211114554818624) (lf 57349) (lf 57349)) (node (lf 106113677910173) (lf 139649520484396) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472885) (lf 68725718605853)) (node (node (lf 112710479126669) (lf 3440941) (lf 112710479126669) (lf 112710479126669)) (node (lf 8486322024707295297670) (lf 15033983072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 811075) (lf 8634112179769926238370)) (node (node (lf 117108257235091) (lf 3211615) (lf 117108257235091) (lf 117108257235091)) (lf 16040452267) (lf 1925327) (lf 16040943787)) (node (node (lf 120409073901723) (lf 14228185172) (lf 120409073901723) (lf 120409073901723)) (lf 12819292327) (lf 972894631594852500) (lf 13651140118577370775602))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 8265006124671490523280) (lf 139650057355316) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356244527) (lf 69825498701911)) (node (node (lf 1433759) (lf 3506487) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 138551887888456) (lf 58827831877675) (lf 58827831877675)) (lf 125907840344261) (lf 57731273482279)) (node (node (lf 30238247673875) (lf 3359079) (lf 30238247673875) (lf 30238247673875)) (lf 1450157) (lf 1062963875027648652) (lf 139104127639781)) (node (node (lf 88521223397517) (lf 102264782405656) (lf 88521223397517) (lf 88521223397517)) (lf 1531963) (lf 1777753) (lf 16712130791))) (node (node (node (lf 188423) (lf 3490065) (lf 188423) (lf 188423)) (node (lf 29140078338053) (lf 105565599039546) (lf 29140078338053) (lf 29140078338053)) (lf 106115691405471) (lf 140202699612319)) (node (node (lf 11879587985) (lf 3260741) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131685) (lf 117661971955796) (lf 26941055131685) (lf 26941055131685)) (lf 7896134315035445444742) (lf 1908841)) (node (node (lf 7895918115861830975622) (lf 3539315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959840803) (lf 15101206733) (lf 69826438291503)) (node (node (lf 6375596055) (lf 98966515908636) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 136904298930391) (lf 8523833451))) (node (node (node (lf 10268778629) (lf 3440925) (lf 10268778629) (lf 10268778629)) (node (lf 125906229502117) (lf 12885549120) (lf 125906229502117) (lf 125906229502117)) (lf 9371806279240076607646) (lf 123709958062240)) (node (node (lf 7748434236364146507923) (lf 3342673) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936768500368374268044) (lf 138553498501216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 128107668906183) (lf 1908965)) (node (node (lf 14563942553) (lf 3244417) (lf 14563942553) (lf 14563942553)) (lf 11363464594523139899412) (lf 14698586323) (lf 15906513073)) (node (node (lf 35736342749213) (lf 139648446742556) (lf 35736342749213) (lf 35736342749213)) (lf 35738221912093) (lf 9150593986187843240088) (lf 8523604031)))) (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521223381137) (lf 12080144436) (lf 88521223381137) (lf 88521223381137)) (lf 103915996946589) (lf 68725987057741)) (node (node (lf 112711552966797) (lf 3211569) (lf 112711552966797) (lf 112711552966797)) (node (lf 1908903) (lf 16912449603) (lf 1908903) (lf 1908903)) (lf 1859779) (lf 13134568226422340206660)) (node (node (lf 86321931657349) (lf 3342687) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 1679437) (lf 68726792478821)) (node (node (lf 981886983952621714) (lf 15033491552) (lf 981886983952621714) (lf 981886983952621714)) (lf 16711606453) (lf 103367511432038939215151174) (lf 1859795))) (node (node (node (lf 4630683653) (lf 3178761) (lf 4630683653) (lf 4630683653)) (node (lf 6644097059) (lf 13087719478) (lf 6644097059) (lf 6644097059)) (lf 69823350956087) (lf 52232909938719)) (node (node (lf 1140957193) (lf 3440955) (lf 1140957193) (lf 1140957193)) (node (lf 102816082665643) (lf 14362001487) (lf 102816082665643) (lf 102816082665643)) (lf 125907571875973) (lf 108203214782563847118798886)) (node (node (lf 47832447000599) (lf 3178857) (lf 47832447000599) (lf 47832447000599)) (lf 12953460881) (lf 909391) (lf 15906676941)) (node (node (lf 103914654638229) (lf 109961363914776) (lf 103914654638229) (lf 103914654638229)) (lf 94902964506261946789871642) (lf 53332287348809) (lf 17114783959))) (node (node (node (lf 1237127) (lf 3375385) (lf 1237127) (lf 1237127)) (node (lf 11611185315) (lf 13893058618) (lf 11611185315) (lf 11611185315)) (lf 140200686117047) (lf 1843297)) (node (node (lf 1204243) (lf 3375433) (lf 1204243) (lf 1204243)) (node (lf 26941055082509) (lf 16644735060) (lf 26941055082509) (lf 26941055082509)) (lf 40136939708425) (lf 15638257893)) (node (node (lf 18143619768329) (lf 3219847) (lf 18143619768329) (lf 18143619768329)) (lf 12148170899) (lf 123709085524113) (lf 17114718443)) (node (node (lf 10805829783) (lf 10469531676) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 136903762043033) (lf 8255135803))) (node (node (node (lf 13490135177) (lf 3522847) (lf 13490135177) (lf 13490135177)) (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (lf 35738356162593) (lf 1859683)) (node (node (lf 46730922074131) (lf 3375445) (lf 46730922074131) (lf 46730922074131)) (node (lf 8707709976289488437388) (lf 138553766936676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8560226109437932765320) (lf 16712016073)) (node (node (lf 32437539397651) (lf 11543085063) (lf 32437539397651) (lf 32437539397651)) (lf 846776247694688404) (lf 14698569875) (lf 130857454665904)) (node (node (lf 18143888220177) (lf 105564659515436) (lf 18143888220177) (lf 18143888220177)) (lf 68723570810925) (lf 1794139) (lf 140204310388927)))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 13893009460) (lf 123705863938193) (lf 123705863938193)) (lf 7084401006900703232156) (lf 51132995575837)) (node (node (lf 385041) (lf 3424565) (lf 385041) (lf 385041)) (node (lf 1450121) (lf 13422420040) (lf 1450121) (lf 1450121)) (lf 55531042054213) (lf 13134568226422339960868)) (node (node (lf 117108525670533) (lf 3490145) (lf 117108525670533) (lf 117108525670533)) (lf 11879702701) (lf 7315628109) (lf 68726792429613)) (node (node (lf 51129237069845) (lf 16912449543) (lf 51129237069845) (lf 51129237069845)) (lf 1581237) (lf 122610110882003) (lf 2023543))) (node (node (node (lf 13221568645) (lf 3195149) (lf 13221568645) (lf 13221568645)) (node (lf 12013838499) (lf 116560447045686) (lf 12013838499) (lf 12013838499)) (lf 34638576148511) (lf 123710025195735)) (node (node (lf 3288604689) (lf 3350935) (lf 3288604689) (lf 3288604689)) (node (lf 102816082649251) (lf 15302516836) (lf 102816082649251) (lf 102816082649251)) (lf 7822338331541218279556) (lf 131407143526599)) (node (node (lf 84023517438318590189256710) (lf 3285391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1466419) (lf 1958095) (lf 15906480301)) (node (node (lf 846764701413228684) (lf 117657945423896) (lf 846764701413228684) (lf 846764701413228684)) (lf 105016045559979) (lf 53332287332377) (lf 16577650871))) (node (node (node (lf 13745036271621) (lf 3490073) (lf 13745036271621) (lf 13745036271621)) (node (lf 125906229436579) (lf 125356808634426) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309471) (lf 6510321697)) (node (node (lf 5570224147) (lf 3162443) (lf 5570224147) (lf 5570224147)) (node (lf 90673421238059478307651596) (lf 125358687682646) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 99135754527527676485877828) (lf 16712016103)) (node (node (lf 10330573015638421454868) (lf 3441021) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12550824099) (lf 1728595) (lf 17114718383)) (node (node (lf 12819095707) (lf 13892812828) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 136903762026697) (lf 8389501021))) (node (node (node (lf 24740957921293) (lf 3211559) (lf 24740957921293) (lf 24740957921293)) (node (lf 10847144907794593103878) (lf 138551351017536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 11806208975238779502624) (lf 7181492323)) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 139653412798566) (lf 3154468903) (lf 3154468903)) (lf 745549) (lf 1925227)) (node (node (lf 10404369013426501148690) (lf 12214255623) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34638307581975) (lf 12544200349672429731860) (lf 974931)) (node (node (lf 53328528777233) (lf 13892943916) (lf 53328528777233) (lf 53328528777233)) (lf 139101174472891) (lf 6376087635) (lf 140204243140798)))) (node (node (node (node (lf 1597587) (lf 3424517) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 125356405981236) (lf 123708011454609) (lf 123708011454609)) (lf 9298010295745849426076) (lf 105181121531399715726917660)) (node (node (lf 1187975) (lf 3359031) (lf 1187975) (lf 1187975)) (node (lf 32438747504683) (lf 123158724870216) (lf 32438747504683) (lf 32438747504683)) (lf 55531042021381) (lf 1062977070778040484)) (node (node (lf 7822230220957885309074) (lf 3424613) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1450159) (lf 15906513101) (lf 13429788191944845393964)) (node (node (lf 85837127663781805736280084) (lf 85772107743256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1581209) (lf 9076798002144061571222) (lf 7986798679))) (node (node (node (lf 13221666949) (lf 3244303) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 126456051843126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 96114251527134608856825886) (lf 123710025162911)) (node (node (lf 10805715085) (lf 3522881) (lf 10805715085) (lf 10805715085)) (node (lf 1053937981860438178) (lf 16912449615) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630279) (lf 9076870068535266394278)) (node (node (lf 118209782161559) (lf 3359091) (lf 118209782161559) (lf 118209782161559)) (lf 3557187603) (lf 12396644407632502292496) (lf 139104127393965)) (node (node (lf 4228128799) (lf 16644243480) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 119311441764553) (lf 8523849851))) (node (node (node (lf 9739988966106397196292) (lf 3244315) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 139650460008506) (lf 12148056197) (lf 12148056197)) (lf 140200551833775) (lf 123710025113761)) (node (node (lf 12013707411) (lf 3293515) (lf 12013707411) (lf 12013707411)) (node (lf 130303739125901) (lf 139652339056726) (lf 130303739125901) (lf 130303739125901)) (lf 99135754527527676485861384) (lf 16712016103)) (node (node (lf 88520954929301) (lf 3383707) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 6107619411) (lf 9372022478413690945710)) (node (node (lf 14966841503) (lf 125354795368476) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 123709622395033) (lf 2072764))) (node (node (node (lf 9887797121270329483268) (lf 3195179) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282355879) (lf 14228676692) (lf 12282355879) (lf 12282355879)) (lf 869299194305052832) (lf 15369789603)) (node (node (lf 46731190509573) (lf 3473751) (lf 46731190509573) (lf 46731190509573)) (lf 12819243183) (lf 1679555) (lf 109412288176133265261609002)) (node (node (lf 120407060603027) (lf 12886007872) (lf 120407060603027) (lf 120407060603027)) (lf 11437512784544503578662) (lf 119311307530437) (lf 1007667)) (node (node (lf 53330676293657) (lf 125355869110316) (lf 53330676293657) (lf 53330676293657)) (lf 103916399599773) (lf 122060489244826) (lf 8523620417))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 100067638165556) (lf 123705863954589) (lf 123705863954589)) (lf 106115557073053) (lf 53332555767885)) (node (node (lf 112711552868493) (lf 3457325) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368229) (lf 15302418532) (lf 1368229) (lf 1368229)) (lf 1614019) (lf 1876069)) (node (node (lf 99516339626131) (lf 3244383) (lf 99516339626131) (lf 99516339626131)) (lf 12819226791) (lf 1794243) (lf 15772442795)) (node (node (lf 120409073868947) (lf 14362001415) (lf 120409073868947) (lf 120409073868947)) (lf 12819292311) (lf 117112082825364) (lf 2023651))) (node (node (node (lf 1409359877) (lf 3522821) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 102266795671606) (lf 1335331) (lf 1335331)) (lf 69823350956091) (lf 53332690001951)) (node (node (lf 1695903) (lf 3522871) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 139651399532616) (lf 58827831894059) (lf 58827831894059)) (lf 112713432342661) (lf 57731273252903)) (node (node (lf 47830433718291) (lf 3408231) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 663631) (lf 130307900350637)) (node (node (lf 103914654638235) (lf 105563317338136) (lf 103914654638235) (lf 103914654638235)) (lf 67624193466427) (lf 53332287348821) (lf 16712130775))) (node (node (node (lf 319495) (lf 3211543) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 13087752250) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117051) (lf 140202699579551)) (node (node (lf 14027071633) (lf 3342661) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131661) (lf 123159530176596) (lf 26941055131661) (lf 26941055131661)) (lf 8486430125394151096454) (lf 57731273498697)) (node (node (lf 7896026205551489900678) (lf 3252619) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12282405043) (lf 123709085556881) (lf 13503516619794991923246)) (node (node (lf 6375858207) (lf 100066027552796) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 123709622509721) (lf 8523833435))) (node (node (node (lf 13490004101) (lf 3490077) (lf 13490004101) (lf 13490004101)) (node (lf 125905692565637) (lf 13893107776) (lf 125905692565637) (lf 125905692565637)) (lf 1581121) (lf 123709957996704)) (node (node (lf 1220629) (lf 3227987) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 139653010145376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013061) (lf 136904835899593)) (node (node (lf 7969714099905612644488) (lf 10200743943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141674136010772) (lf 14295916691) (lf 130857723298000)) (node (node (lf 35736342749209) (lf 98967589650476) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311917) (lf 9150562459341049888920) (lf 69826438225983)))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 13087703092) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971885) (lf 53332555702301)) (node (node (lf 918820095555379332) (lf 3244337) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1450149) (lf 16913031292) (lf 1450149) (lf 1450149)) (lf 1613893) (lf 13134568226422340206628)) (node (node (lf 117108525703317) (lf 3375457) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622125) (lf 7315529805) (lf 59930565189677)) (node (node (lf 1286173) (lf 15301927012) (lf 1286173) (lf 1286173)) (lf 1581239) (lf 103367511432038939215151126) (lf 1859763))) (node (node (node (lf 4630814725) (lf 3211529) (lf 4630814725) (lf 4630814725)) (node (lf 6644129827) (lf 109963377180726) (lf 6644129827) (lf 6644129827)) (lf 69823350956079) (lf 69825364418591)) (node (node (lf 2214731785) (lf 3506491) (lf 2214731785) (lf 2214731785)) (node (lf 102815948431523) (lf 14362992726) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 108203214755541699262988326)) (node (node (lf 47832446984211) (lf 3359083) (lf 47832446984211) (lf 47832446984211)) (lf 1581233) (lf 1712335) (lf 15906676909)) (node (node (lf 6936696433977169445004) (lf 10201194520) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 94905178124558541550665770) (lf 53332287348761) (lf 17114783927))) (node (node (node (lf 1368199) (lf 3408153) (lf 1368199) (lf 1368199)) (node (lf 12148056227) (lf 116560715481146) (lf 12148056227) (lf 12148056227)) (lf 140200686117039) (lf 6510338141)) (node (node (lf 1543675923) (lf 3408201) (lf 1543675923) (lf 1543675923)) (node (lf 59926672416781) (lf 138552693194836) (lf 59926672416781) (lf 59926672416781)) (lf 57729259986953) (lf 136904835916005)) (node (node (lf 48930482233367) (lf 3375485) (lf 48930482233367) (lf 48930482233367)) (lf 12550856883) (lf 14027399313) (lf 16040943791)) (node (node (lf 12819112095) (lf 13087506460) (lf 12819112095) (lf 12819112095)) (lf 35738222026797) (lf 123709622493385) (lf 2072701))) (node (node (node (lf 7379382255801213173892) (lf 3178785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540137507) (lf 125357211287616) (lf 56628540137507) (lf 56628540137507)) (lf 4362592305) (lf 6913040483)) (node (node (lf 46732801122323) (lf 3391829) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 139653278580836) (lf 3288719403) (lf 3288719403)) (lf 8560262138234951729288) (lf 2040041)) (node (node (lf 50031738724379) (lf 11543830572) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 8043744303020015894674) (lf 129757943038128)) (node (node (lf 35736342732825) (lf 11543273516) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 6376104027) (lf 140203773386943)))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 116560312827956) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401697964) (lf 68725718556701)) (node (node (lf 647185) (lf 3473717) (lf 647185) (lf 647185)) (node (lf 1044931881714614408) (lf 13893173320) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 46734143692805) (lf 130307497681093)) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783085) (lf 7315496973) (lf 59930162339885)) (node (node (lf 51129505521685) (lf 16912539772) (lf 51129505521685) (lf 51129505521685)) (lf 16711688373) (lf 122610110881991) (lf 8523800679))) (node (node (node (lf 10000375941) (lf 3244301) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 117659958689846) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 140202833862875)) (node (node (lf 5436088337) (lf 3375425) (lf 5436088337) (lf 5436088337)) (node (lf 129205167055019) (lf 15436734566) (lf 129205167055019) (lf 129205167055019)) (lf 8412634141899923931268) (lf 135805726941383)) (node (node (lf 84023517546408279781031942) (lf 3309935) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691421747) (lf 1712209) (lf 139104127590605)) (node (node (lf 846763051944411276) (lf 123155503644696) (lf 846763051944411276) (lf 846763051944411276)) (lf 105016045559963) (lf 48933972287513) (lf 16712130777))) (node (node (node (lf 40133315338245) (lf 3522841) (lf 40133315338245) (lf 40133315338245)) (node (lf 12148121765) (lf 126456320278586) (lf 12148121765) (lf 12148121765)) (lf 140200551866551) (lf 106389051217826615441096736)) (node (node (lf 5570256915) (lf 3195211) (lf 5570256915) (lf 5570256915)) (node (lf 90673421238057828838834188) (lf 126458199326806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 99135164195684672269221896) (lf 15638257865)) (node (node (lf 10330573011789929414664) (lf 3506557) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12550824083) (lf 5839167571) (lf 140203773485287)) (node (node (lf 14966579355) (lf 116558702215196) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 119311307448473) (lf 14020088513050138345532))) (node (node (node (lf 24740957888517) (lf 3227943) (lf 24740957888517) (lf 24740957888517)) (node (lf 10847144912193109417990) (lf 139650862661696) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12953575613) (lf 6913024035)) (node (node (lf 29138736029701) (lf 3539285) (lf 29138736029701) (lf 29138736029701)) (node (lf 4228243499) (lf 16913465468) (lf 4228243499) (lf 4228243499)) (lf 876635) (lf 7315742763)) (node (node (lf 102815008792731) (lf 12214919222) (lf 102815008792731) (lf 102815008792731)) (lf 65425170161687) (lf 12544182333624451366932) (lf 974899)) (node (node (lf 53330676293661) (lf 116559775957036) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 6376087579) (lf 140203706269886)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 7084274890716363292816) (lf 126455917625396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808193998979228) (lf 1826911)) (node (node (lf 1302673) (lf 3408183) (lf 1302673) (lf 1302673)) (node (lf 58827026571307) (lf 125357748158536) (lf 58827026571307) (lf 58827026571307)) (lf 97926090784102505085681668) (lf 1044961022799544484)) (node (node (lf 7822230218758660702340) (lf 3457381) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953460911) (lf 15906480325) (lf 15906726117)) (node (node (lf 85837127663780156267462668) (lf 94568200896536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 2040001) (lf 9076770979996205891734) (lf 7986798647))) (node (node (node (lf 13221798021) (lf 3260687) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 16644489270) (lf 1351717) (lf 1351717)) (lf 96114251522628260181950494) (lf 140202833862815)) (node (node (lf 14026940557) (lf 3547567) (lf 14026940557) (lf 14026940557)) (node (lf 1053944579064430763) (lf 16913129596) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687899719) (lf 8781695141208057757862)) (node (node (lf 118209782145171) (lf 3391859) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 123709085556937) (lf 9298226494919463764140)) (node (node (lf 2080595991) (lf 138548666662936) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 136903762043093) (lf 8389615723))) (node (node (node (lf 9740205138888510980100) (lf 3277083) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 12885450816) (lf 15369412773) (lf 15369412773)) (lf 140200551833759) (lf 123709622460577)) (node (node (lf 14161191059) (lf 3342667) (lf 14161191059) (lf 14161191059)) (node (lf 103915728511141) (lf 125359358771296) (lf 103915728511141) (lf 103915728511141)) (lf 114912455614661) (lf 15638257865)) (node (node (lf 88520954912905) (lf 3408255) (lf 88520954912905) (lf 88520954912905)) (lf 1387141674136125476) (lf 5839151123) (lf 16040960233)) (node (node (lf 8191210140627843104918) (lf 126454307012636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977645) (lf 136904298930329) (lf 16980476092))) (node (node (node (lf 86321394720901) (lf 3244331) (lf 86321394720901) (lf 86321394720901)) (node (lf 15503581351) (lf 14362001475) (lf 15503581351) (lf 15503581351)) (lf 565315) (lf 15772475619)) (node (node (lf 46732801187861) (lf 3490135) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 1794253) (lf 16040960235)) (node (node (lf 120409073885339) (lf 1597575) (lf 120409073885339) (lf 120409073885339)) (lf 11437512784544503578646) (lf 119311307415701) (lf 811091)) (node (node (lf 53330676293649) (lf 126455380754476) (lf 53330676293649) (lf 53330676293649)) (lf 139100906021037) (lf 53332555817045) (lf 8389402689))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 102266661453876) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472877) (lf 68725987057749)) (node (node (lf 95118293049477) (lf 3522861) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450151) (lf 2031683) (lf 1450151) (lf 1450151)) (lf 1630403) (lf 57731139264581)) (node (node (lf 117108525670547) (lf 3277151) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 1925339) (lf 1071986469458690218)) (node (node (lf 837756402579759250) (lf 14362402902) (lf 837756402579759250) (lf 837756402579759250)) (lf 9076653868811560468630) (lf 118761551593620) (lf 2023635))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 105565330604086) (lf 2885984291) (lf 2885984291)) (lf 35738356211759) (lf 69825498701855)) (node (node (lf 927837191354318982) (lf 3359035) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783114616866) (lf 14227767375) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377215173) (lf 56631493189671)) (node (node (lf 30238650343447) (lf 3457383) (lf 30238650343447) (lf 30238650343447)) (lf 12953460909) (lf 647239) (lf 139104127639725)) (node (node (lf 103914386186389) (lf 10201096216) (lf 103914386186389) (lf 103914386186389)) (lf 34638576050203) (lf 48934106603593) (lf 16712130743))) (node (node (node (lf 581639) (lf 3227927) (lf 581639) (lf 581639)) (node (lf 55528357404677) (lf 109963645616186) (lf 55528357404677) (lf 55528357404677)) (lf 106115691372719) (lf 8265145767599913156766)) (node (node (lf 14027202705) (lf 3211591) (lf 14027202705) (lf 14027202705)) (node (lf 59926672416811) (lf 125358553464916) (lf 59926672416811) (lf 59926672416811)) (lf 8486466157489704943750) (lf 197919140266056)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 14027432081) (lf 13503584176538449985582)) (node (node (lf 86441664369572614550798358) (lf 102265050841116) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855786745484361882) (lf 136903762043081) (lf 8523833403))) (node (node (node (lf 10268844169) (lf 3522845) (lf 10268844169) (lf 10268844169)) (node (lf 125906229436549) (lf 116561118134336) (lf 125906229436549) (lf 125906229436549)) (lf 35738356260897) (lf 1013431976446263456)) (node (node (lf 15944596496403) (lf 3277139) (lf 15944596496403) (lf 15944596496403)) (node (lf 8707655931444491223180) (lf 126459138850916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8560262142083443769540) (lf 16712016101)) (node (node (lf 1269787) (lf 10201653272) (lf 1269787) (lf 1269787)) (lf 99517816152213) (lf 14698602707) (lf 130857723297968)) (node (node (lf 53328528793625) (lf 100067101294636) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311901) (lf 9150593986187843141784) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 123705863938201) (lf 109963242962996) (lf 123705863938201) (lf 123705863938201)) (lf 139100905971869) (lf 68725987057693)) (node (node (lf 918828891648401540) (lf 3375413) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1351817) (lf 17046683715) (lf 1351817) (lf 1351817)) (lf 46734412161093) (lf 13134550210374361710628)) (node (node (lf 117108257235077) (lf 3408225) (lf 117108257235077) (lf 117108257235077)) (lf 35737416605713) (lf 6241755205) (lf 68726792478765)) (node (node (lf 18143888236557) (lf 2031623) (lf 18143888236557) (lf 18143888236557)) (lf 1499289) (lf 103367511405016791359471638) (lf 1728691))) (node (node (node (lf 78582687194285503361908741) (lf 3326217) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 87650737709102135901454371) (lf 12214460470) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956063) (lf 105784551419033653416149022)) (node (node (lf 3288473609) (lf 3277119) (lf 3288473609) (lf 3288473609)) (node (lf 129204227498147) (lf 15033172047) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289221) (lf 108203214782563847118569510)) (node (node (lf 47832447049751) (lf 3309933) (lf 47832447049751) (lf 47832447049751)) (lf 1450129) (lf 1695943) (lf 16980484301)) (node (node (lf 720662262378037388) (lf 13892780056) (lf 720662262378037388) (lf 720662262378037388)) (lf 94905178124558541550665754) (lf 48934106505241) (lf 16577781975))) (node (node (node (lf 1630343) (lf 3424537) (lf 1630343) (lf 1630343)) (node (lf 15369281699) (lf 117660227125306) (lf 15369281699) (lf 15369281699)) (lf 140200686117023) (lf 53332690051105)) (node (node (lf 1812111379) (lf 3457353) (lf 1812111379) (lf 1812111379)) (node (lf 90671650296583557193433100) (lf 139652204838996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 57730333745221) (lf 128108608659657)) (node (node (lf 48930482233365) (lf 3391869) (lf 48930482233365) (lf 48930482233365)) (lf 12282388643) (lf 15101206673) (lf 17114718439)) (node (node (lf 14966595743) (lf 109961632350236) (lf 14966595743) (lf 14966595743)) (lf 35738222026781) (lf 136904298930389) (lf 8389615709))) (node (node (node (lf 1155085) (lf 3277089) (lf 1155085) (lf 1155085)) (node (lf 56628540203047) (lf 126456722931776) (lf 56628540203047) (lf 56628540203047)) (lf 4362592289) (lf 7181475939)) (node (node (lf 15944596496389) (lf 3424597) (lf 15944596496389) (lf 15944596496389)) (node (lf 3288719399) (lf 16644882534) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769480) (lf 1908937)) (node (node (lf 10404224882845128286226) (lf 12080021511) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680295) (lf 1744981) (lf 1007735)) (node (node (lf 53328528777241) (lf 13087637548) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187757) (lf 6241869907) (lf 140204243271902)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 123705863905425) (lf 117659824472116) (lf 123705863905425) (lf 123705863905425)) (lf 9298023808194401697948) (lf 68725718491165)) (node (node (lf 385055) (lf 3506485) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 116561655005256) (lf 1400875) (lf 1400875)) (lf 55530236715013) (lf 130307497435301)) (node (node (lf 117110136283269) (lf 3375461) (lf 117110136283269) (lf 117110136283269)) (lf 11879702701) (lf 100344827939109294114897932) (lf 68726792233005)) (node (node (lf 51129505521677) (lf 17046683655) (lf 51129505521677) (lf 51129505521677)) (lf 1482905) (lf 9076798002144061571270) (lf 8523800663))) (node (node (node (lf 13221601413) (lf 3162383) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 123157516910646) (lf 12013854883) (lf 12013854883)) (lf 69823216672815) (lf 123710025195679)) (node (node (lf 82209907429036952849055752) (lf 3408193) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 129205167022243) (lf 2031695) (lf 129205167022243) (lf 129205167022243)) (lf 8412670170696942895236) (lf 131407143297191)) (node (node (lf 118207768879251) (lf 3342703) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 53331750395921) (lf 139104127590573)) (node (node (lf 846764701413179532) (lf 125354526933016) (lf 846764701413179532) (lf 846764701413179532)) (lf 103916399648923) (lf 53332287234073) (lf 16712016089))) (node (node (node (lf 40133852209157) (lf 3162395) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611185285) (lf 16644522042) (lf 11611185285) (lf 11611185285)) (lf 140200551866543) (lf 123710025179345)) (node (node (lf 10134659219) (lf 3244363) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307602444) (lf 16644751446) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 99135754527523827993837576) (lf 1908967)) (node (node (lf 10330573015638421454856) (lf 3539325) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 6863008549520194945170) (lf 6107603027) (lf 140203773485231)) (node (node (lf 12819095703) (lf 117658213859356) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 136903762026649) (lf 2072812))) (node (node (node (lf 42334217805837) (lf 3260711) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745419427) (lf 13422362691) (lf 11745419427) (lf 11745419427)) (lf 12953575585) (lf 15504023779)) (node (node (lf 46730922074117) (lf 3359063) (lf 46730922074117) (lf 46730922074117)) (node (lf 4228243495) (lf 17047683198) (lf 4228243495) (lf 4228243495)) (lf 12175328519692063703106) (lf 7449960491)) (node (node (lf 120407194837147) (lf 12483354682) (lf 120407194837147) (lf 120407194837147)) (lf 65424633159703) (lf 12544200348022960848916) (lf 1007715)) (node (node (lf 35736342700049) (lf 117659287601196) (lf 35736342700049) (lf 35736342700049)) (lf 103916399665309) (lf 6107586587) (lf 8523849825)))) (node (node (node (node (lf 873787397950718084) (lf 3457285) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8265006124671624773784) (lf 16644472884) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1564735) (lf 53332690034775)) (node (node (lf 1433745) (lf 3424567) (lf 1433745) (lf 1433745)) (node (lf 32438613270563) (lf 126457259802696) (lf 32438613270563) (lf 32438613270563)) (lf 97926681079912863791333380) (lf 1062977070777794724)) (node (node (lf 7822230220957885309060) (lf 3506533) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12953460909) (lf 13758931085) (lf 16980484331)) (node (node (lf 85837127663781805736230924) (lf 98966247473176) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 2039961) (lf 9076798002144061472918) (lf 7986667575))) (node (node (node (lf 7231862348606289805445) (lf 3293455) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078338083) (lf 138550679928886) (lf 29140078338083) (lf 29140078338083)) (lf 106115691405495) (lf 140202699612375)) (node (node (lf 10805715081) (lf 3178821) (lf 10805715081) (lf 10805715081)) (node (lf 1053944579064422562) (lf 17046683727) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98530627489893313900199942) (lf 9076843046387410583718)) (node (node (lf 118209782210711) (lf 3424627) (lf 118209782210711) (lf 118209782210711)) (lf 3691405347) (lf 14027432137) (lf 1957999)) (node (node (lf 6375596059) (lf 139648178307096) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 119311441764505) (lf 8389615707))) (node (node (node (lf 9731907717) (lf 3326235) (lf 9731907717) (lf 9731907717)) (node (lf 15369281669) (lf 13087801408) (lf 15369281669) (lf 15369281669)) (lf 7084410014100092207262) (lf 123709958062288)) (node (node (lf 10403111059) (lf 3457357) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884133) (lf 126458870415456) (lf 130304812884133) (lf 130304812884133)) (lf 119310502125765) (lf 16712016101)) (node (node (lf 10805780629) (lf 3441023) (lf 10805780629) (lf 10805780629)) (lf 1387141674136125460) (lf 102157552558725185994768402) (lf 16040960209)) (node (node (lf 1318945) (lf 16644276252) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 136903761928345) (lf 16980476092))) (node (node (node (lf 95117487743109) (lf 3309867) (lf 95117487743109) (lf 95117487743109)) (node (lf 15503646887) (lf 14362894422) (lf 15503646887) (lf 15503646887)) (lf 581699) (lf 15504007331)) (node (node (lf 46732801122309) (lf 3539287) (lf 46732801122309) (lf 46732801122309)) (lf 11745452199) (lf 1925325) (lf 15906726115)) (node (node (lf 102815008776339) (lf 1695879) (lf 102815008776339) (lf 102815008776339)) (lf 11437512780695877238806) (lf 118761551708356) (lf 811059)) (node (node (lf 87046201075363972919820304) (lf 16644407340) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100906021021) (lf 68725718605909) (lf 211114689265760))))) (node (node (node (node (node (lf 548869) (lf 3195139) (lf 548869) (lf 548869)) (node (lf 123708011454623) (lf 105565196386356) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472861) (lf 53332555767837)) (node (node (lf 112710479093893) (lf 3178801) (lf 112710479093893) (lf 112710479093893)) (node (lf 1368201) (lf 2031811) (lf 1368201) (lf 1368201)) (lf 1728707) (lf 59930162520101)) (node (node (lf 117110136283283) (lf 3318163) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 1053962173398220994) (lf 1941613)) (node (node (lf 981871590655615122) (lf 15033171975) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499317) (lf 1761367) (lf 2023603))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 12214362166) (lf 2886000675) (lf 2886000675)) (lf 35738356211743) (lf 69825364451415)) (node (node (lf 1187857) (lf 3391803) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318601250) (lf 14228774996) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 117111478853765) (lf 108203214782563847118798918)) (node (node (lf 47830836387863) (lf 3506535) (lf 47830836387863) (lf 47830836387863)) (lf 11879686289) (lf 778319) (lf 16980484325)) (node (node (lf 103914386186381) (lf 13087473688) (lf 103914386186381) (lf 103914386186381)) (lf 67624193450027) (lf 48934106603545) (lf 17114783975))) (node (node (node (lf 1122439) (lf 3277079) (lf 1122439) (lf 1122439)) (node (lf 55528894275589) (lf 12482895930) (lf 55528894275589) (lf 55528894275589)) (lf 106115691372703) (lf 9371954918371161129118)) (node (node (lf 7674638256168252833928) (lf 3342663) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 59926403964965) (lf 126458065109076) (lf 59926403964965) (lf 59926403964965)) (lf 1646665) (lf 197919140249672)) (node (node (lf 13745439023113) (lf 3187075) (lf 13745439023113) (lf 13745439023113)) (lf 12148170915) (lf 15101206729) (lf 16040943847)) (node (node (lf 10805829787) (lf 105563585773596) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 119311441666201) (lf 8255266875))) (node (node (node (lf 13490069641) (lf 3490079) (lf 13490069641) (lf 13490069641)) (node (lf 8412526040113556504708) (lf 117660629778496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592317) (lf 123709555343520)) (node (node (lf 29138736029715) (lf 3342675) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486540) (lf 16644866148) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 7969930299079227113608) (lf 15638241481)) (node (node (lf 32437673631771) (lf 10470088732) (lf 32437673631771) (lf 32437673631771)) (lf 12685058197) (lf 14430134419) (lf 130857723101360)) (node (node (lf 53330676293663) (lf 102266124582956) (lf 53330676293663) (lf 53330676293663)) (lf 33538661785629) (lf 9150593986187708924056) (lf 140204310388959)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 12080242740) (lf 106113677893777) (lf 106113677893777)) (lf 139100905906333) (lf 68725718556749)) (node (node (lf 253969) (lf 3391797) (lf 253969) (lf 253969)) (node (lf 1908901) (lf 17047249022) (lf 1908901) (lf 1908901)) (lf 55530505183301) (lf 13134568224772871192612)) (node (node (lf 99516339626117) (lf 3440993) (lf 99516339626117) (lf 99516339626117)) (lf 1369121227842879504) (lf 7315497029) (lf 68726792429645)) (node (node (lf 15944730714125) (lf 2031751) (lf 15944730714125) (lf 15944730714125)) (lf 2039991) (lf 103367511432038939215052822) (lf 135255098540210))) (node (node (node (lf 10000343173) (lf 3178765) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 13893025846) (lf 11476967587) (lf 11476967587)) (lf 34638576148527) (lf 105785658228184424664121374)) (node (node (lf 5435957257) (lf 3326271) (lf 5435957257) (lf 5435957257)) (node (lf 129205167038635) (lf 15301640271) (lf 129205167038635) (lf 129205167038635)) (lf 125908377182341) (lf 108203214782563297027211302)) (node (node (lf 84022336846697872777953286) (lf 3211631) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12953460881) (lf 1827023) (lf 16980484269)) (node (node (lf 846764701413228692) (lf 116558433779736) (lf 846764701413228692) (lf 846764701413228692)) (lf 105016045559987) (lf 53332287332425) (lf 16577781943))) (node (node (node (lf 1122313) (lf 3473689) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 123157785346106) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309487) (lf 6510321753)) (node (node (lf 1812127763) (lf 3490121) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238059478307651620) (lf 123159664394326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 57729259970569) (lf 15638257893)) (node (node (lf 10330320810210796666888) (lf 3416479) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388627) (lf 8265082710607389065360) (lf 16040911023)) (node (node (lf 10671579287) (lf 10469629980) (lf 10671579287) (lf 10671579287)) (lf 68723839311931) (lf 123709622493337) (lf 68727731888189))) (node (node (node (lf 24740152582149) (lf 3359011) (lf 24740152582149) (lf 24740152582149)) (node (lf 10846928735012479320070) (lf 16644571200) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 4362477601) (lf 6778806307)) (node (node (lf 29139004497941) (lf 3473749) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 138553901154406) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443753096) (lf 16712016073)) (node (node (lf 10404368998033204142098) (lf 12080701492) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 12544200349672429731908) (lf 974947)) (node (node (lf 35736342732817) (lf 109962706092076) (lf 35736342732817) (lf 35736342732817)) (lf 106115557187741) (lf 6241869851) (lf 140204243271870)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 123157382692916) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401632412) (lf 105180088500219139439820828)) (node (node (lf 9961593105864873607174) (lf 3522869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 25841543503907) (lf 117661166649416) (lf 25841543503907) (lf 25841543503907)) (lf 55531042086981) (lf 1062977070778040516)) (node (node (lf 6641530511650192507012) (lf 3391845) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460911) (lf 14027432133) (lf 13429720636300764741676)) (node (node (lf 85835946946058649289785356) (lf 17046757502) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 2039989) (lf 8191327264458147414166) (lf 8523800631))) (node (node (node (lf 11074183301) (lf 3211535) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 125356540198966) (lf 15235113123) (lf 15235113123)) (lf 69823216672799) (lf 140202833862871)) (node (node (lf 9731940489) (lf 3440961) (lf 9731940489) (lf 9731940489)) (node (lf 837765199746654370) (lf 2031823) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 9076870068535266394310)) (node (node (lf 118208171548823) (lf 3482023) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 53331750363153) (lf 130307497500845)) (node (node (lf 1302559) (lf 126454038577176) (lf 1302559) (lf 1302559)) (lf 105015911276699) (lf 123709622509781) (lf 136905708339416))) (node (node (node (lf 40133852274697) (lf 3195163) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369347237) (lf 138550948364346) (lf 15369347237) (lf 15369347237)) (lf 140200551866527) (lf 123710025179297)) (node (node (lf 10403094675) (lf 3260747) (lf 10403094675) (lf 10403094675)) (node (lf 130303739125925) (lf 138552827412566) (lf 130303739125925) (lf 130303739125925)) (lf 99135754527527676485877768) (lf 136904835915977)) (node (node (lf 10330573015638421438472) (lf 3359103) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1482805) (lf 5704933395) (lf 140203773452463)) (node (node (lf 14966579351) (lf 123155772080156) (lf 14966579351) (lf 14966579351)) (lf 33539064438813) (lf 136904298930377) (lf 16980476092))) (node (node (node (lf 9887797112474236461060) (lf 3309863) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 15503515811) (lf 14227767363) (lf 15503515811) (lf 15503515811)) (lf 12953559201) (lf 15772459235)) (node (node (lf 46732801155093) (lf 3408215) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 139654889193596) (lf 7449600047) (lf 7449600047)) (lf 1695949) (lf 7181459499)) (node (node (lf 102814874558611) (lf 12885426183) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579116744491030) (lf 12544200349672429617172) (lf 1007699)) (node (node (lf 53328528744465) (lf 123156845821996) (lf 53328528744465) (lf 53328528744465)) (lf 139100906021045) (lf 14967070875) (lf 8523849793)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 8265006124671624741008) (lf 138550545711156) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356244535) (lf 69825498701915)) (node (node (lf 1302663) (lf 3473719) (lf 1302663) (lf 1302663)) (node (lf 58826892337187) (lf 16644636744) (lf 58826892337187) (lf 58826892337187)) (lf 117111747322053) (lf 1892455)) (node (node (lf 1237015) (lf 3539301) (lf 1237015) (lf 1237015)) (lf 11879686289) (lf 15906480269) (lf 15906726061)) (node (node (lf 88521223397525) (lf 100065759117336) (lf 88521223397525) (lf 88521223397525)) (lf 1116998272919437464) (lf 9076798001593970114710) (lf 17114800375))) (node (node (node (lf 73735) (lf 3326223) (lf 73735) (lf 73735)) (node (lf 55528894275619) (lf 139650191573046) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 122610245099679)) (node (node (lf 14026940553) (lf 3227973) (lf 14026940553) (lf 14026940553)) (node (lf 1417261) (lf 17047347326) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 9076870068535266164902)) (node (node (lf 6715326495144419672198) (lf 3506547) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405331) (lf 114912724066449) (lf 69826438324327)) (node (node (lf 4228112407) (lf 94568469331996) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 123709622509769) (lf 8389615675))) (node (node (node (lf 110510650499205) (lf 3391773) (lf 110510650499205) (lf 110510650499205)) (node (lf 99517413499013) (lf 109964048269376) (lf 99517413499013) (lf 99517413499013)) (lf 9371810785588483047582) (lf 1013431976446263456)) (node (node (lf 12013756563) (lf 3178833) (lf 12013756563) (lf 12013756563)) (node (lf 130303739076749) (lf 16644833376) (lf 130303739076749) (lf 130303739076749)) (lf 119311039013063) (lf 15638241481)) (node (node (lf 14563877013) (lf 3211649) (lf 14563877013) (lf 14563877013)) (lf 1387137825643986964) (lf 14430150867) (lf 16040960177)) (node (node (lf 18144022470681) (lf 138548935098396) (lf 18144022470681) (lf 18144022470681)) (lf 68723839311925) (lf 8265118743802991411352) (lf 2089087))) (node (node (node (lf 95118293082253) (lf 3375405) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875298467) (lf 15033172035) (lf 127005875298467) (lf 127005875298467)) (lf 680003) (lf 15772442787)) (node (node (lf 86321931657363) (lf 3277149) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 1794255) (lf 15906726059)) (node (node (lf 120407194820755) (lf 14227767303) (lf 120407194820755) (lf 120407194820755)) (lf 11437512784544503480342) (lf 118761551708308) (lf 679987)) (node (node (lf 88521357631641) (lf 138550008840236) (lf 88521357631641) (lf 88521357631641)) (lf 106115557138589) (lf 51133398294557) (lf 211114689036352))))))
set_option maxRecDepth 524288 in
private def p2486812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2edc4de84ed0ff2151c4d946c58f3e1eda0b6c5a10b8a15cc2a989b0800b009401388810d821b6c37386ef15da2b9c50e866b0d1a246c40f889300030014028808f004a008c001800106c60d7c1e483330d8a05b2440c00502ca047c05680ab014e00940118021009e007c5c385d3073a277450e810b02c60e341068a3b15be0ccc3fd835f15e6223c4488817103622d44408bce970f00140b2811f015a02ac05380250046009c010804f003e0e741c68b8713ba2b2451d833306be223c4488895102e206c41088b5110223c45dc8bcf15e61fec56f8547041a199a5e7ca87131e2adc5ea801d01fe058c10681ff15be02943fc831915ea1d443b287070e5e2f3c4fe4bd597a611c41e383db079227f452a83210e5e092415582e297a7107420f8a5507fa0d441df4bd187b60f7c4ff4bcf87b60b525e6cb4906c12f2e1df8bc986a62f1e1a8801c978b0bfc0524b998e5e10143ee485f8cea1a5a049c94f10bd00160298051012626a45cc8051012600144dc4bc38b96151c5cd4bbf8e4e1a625d4c7070fa92e86190872f0ed52e6e32e8667039a086a2bac51b0fa90e96397832117410016028809317220144029809313522e6c05680ab004a008c1ee80050ba21edc3cf87a5137a2efc4cf400580a226b44b289a700a626a405580250046009c010804f003e26bc1d285750c2626cc4dd85d70f6e2edc00287d517521cd44cd409380a6024c5a24bbf88520ccc43c49198e9a1fba48bc72f0fa9024e5cd8b8707ba02ac028808f004a008c01380210006000404986c10db61b9c3778aed15ce19ac34689191236206c40f8861112606741b085ef06660cd40b886c586de04ba049c093073a263a049c04f0042009c011802501562e1c5cd83dd177e245c0568053011e007c0018bc301260e741c68ae7178a28ec199836310f22244449841f1036207c52a8861123606742f7817110aa20144948bc115e61f44348868f0cd61b125e2c00513f92f0e5cd8b8707ba02b405580250046009c010839d071a00145648a3b13fa0e94199861310f22bcc20f8a5517830fec3ec4bbf8bba17645c2857515bd2ef620f8470977712fc3d6859a8127174c2528093049a007408085630b012ee62d08ba316e92ede3d087a309892ed6476894510c12ece252869a976309d41494baf86660d7a5d6c01d122f120c24284ea91332c64346408b85c20b8c28f808a910711040524865923624dc477480985f2072c05245758c0e0e960ce88611036224447683610efe15d218bc82510c904c649b8882812712945be869a81230c5c0524007929e245a002c091015a02ac0288093011e00940118021000e000c00083e706c622344488827103622644308881033a0b5416685ef0a221bcc27a800511ae2024407884310b604bc09881710f3a0cec1d28378975715842bf4ba989da13ac28b84b6974f1cbc3ee4ba587d618340ce4b7d8f1219e45be85809747154c2b94ba18a8e1daa5cfc637173b1ea42cc4b9b80a22e5e5c18b95972a268a5c5c3eb0c261f4a42bc25705250dbe42182a79292215a137c891128a2202048c091011e0144137836f06e202b4055802500460a9c5cb89a310f22e2a5ccc6ef13712e5e0288b95873626e25c9c321065627a25c6c7350fad21e61ee887906b22bfc45a42a7854e023c048805104de0dbc1b880ad01560094011835f111e205c45a8b8310f30f7423848758c6a17e2153c05117190016048800510f20a9c43a4b91872e267253cca7900392e3e2a384ec971b2e1c5c5c99d17130e5c4dc4b87873a0e5450e4b858bba174c5644b83873a0e645374b8193022a9c0524b7f8a8e199a5bec10100392dee2b180e096f3251448c4a43948625d400e4b7786561d925bac5dd0b8e2b525b9c32b0ed10a9e279816b054d21d646988570126023c003800302e20a8427a426f800a000c000812f04de211c498887496e31e8436587b696df19e434d4b6d82a22dae44c895910912da604b84f5106e252446945798f1215e434d4b678dba1eda5b2c5cd0afd2446489891096c7157c2cd48a3904a228a5b0c6e50d312d7e0b283ac92af25644ab4b5d8cea1b3c35c4b5b839e037409f4b59873a26a25abc55f0b3122764a2889c96ab15843c74897904a225a5a9c55f0b292d463ae8662969f054c5a6c88f1697253c4254b49965e22525a3c1010ac615fa5a2c39d153d2d0e10a80a4927324e43c04829812e016c41a894710512d060898368907f01fc1744815812e205441f4b3f87d22cf6121835a967708cc1404b39840e08640524b378e0e1f4a59ac6dd1669098639582610d312cd639586988b93172454b4b33866a1f4c1ae8b31960e2542597c82111e12cb619a835c96571bac3b54b29809e031a593c2e905ce08bc15e494d929e2532592c54d0cc52c8e39687d4964315a43c7492192b2248258fc8b3163b256444c4b1b8012025c4038949106d20ce0ce819900f205a4419880d8012202e406880a9633224c58bc93712352c562a6865c962715942cf4b1186660d7245cc82511711126224845308212c3e4a788ea961b1c9c3ea4b0b8136027422e4b09801213d4405894311a92c1e40d8890960b153419687689027002440a8812960702fc1494b0191320dea57fc94f111d2bf61908764910f025c1878835128e221a57dc2110406029257cc4a50af9) (ReplayFast.packedGroup 6 0x1f4a66cc63719af151c2df865c9273256449c4315864e0c540524cd585560ef2669c31f0149334607e8ccf82de202e004880b10b1234e27a874311a625244974ccd87720b82626cc4d06b9332e1a58cc787f2331a664c34b198f0abc1de4cc58e921fba661c72b0d3908d611a878e99831b843b54cbf92b20a5445283aa997b18ac3138b6899771d343b24cb9812e20d44a3886a96bb1eb45ae46658e56095c34e459d8a5e14ac33245978b2e1e142ce4cb784d20de2456c439115a025a41dc931107532d611d829299671cc43b344b7890612da658c3ed088611e2657c6d30e9a1da2656c1dd08f132ae07d8c769953019c0634ca78e921c7c3b34313910202941898478994b04d42cc4c8184d23202223c5530ae1111622384450149328e22c845b0149328612189b4991b32343474c9f8dc2327638d8c9b8cee1a6264cc5310a561da264bc5530b19325613d87570d71324e3b9877118ed32463a687ec991f19d463d4c8d891613ba645c7010571322612482ab05c1321e1558238990b0cd41ea83608c3b156430e8588990701fc10481b49007251c4018008917f250c45f4c81883a0de263fc39d134531f6094815298f71e9c3a686b698f31e9c33e878e98ef0d745a4857098eb12445754c738b0616142af85e498e30f7c53948db91b613d2637c35d169a053a636c5b101ee31a2635c34507e60da2634c15718cf2d341ae4c65866a0f241ae4c6386660df2630c335083e312a62fc7850af93176143838498b7157c2dc857e98b3154c2d284910ae621943444c578ce219cc5844c558c0a15c258fc41f067611c458f8c4a98a71ddc2b84c518666303a627c12502422c6a596c3d5165930ee2488c3a989b1dfc2b848ed8fa623b42b84c4b82521e741bd4c4989761aaa623c32306260292426c9451099214e36c87b6904b20944294c45872e288241bc837012d310e5a6815698830e7457a4b0181ae0622413c8270f3a04a45804c3f8dae1eda61ec5190fb92d2e1cb8af491ab235427a48eb969623aa61dc66b0d1119363268150987316c40fc81509833037460c4c3781f630d63038c2c98671a343bd8572985b16bc6164c318c36194a617c491174530b6248857698570e744de4c2984ae1a62613c5d7184b1b8c3db4c238d9e1a62610c0f70ae5307e1218bd70d113076195876a91af23fc407c4f5101e235a60dc08905d130660e7818890a3244c42844a989521a6a5fac6750d9e2fd25a1c205168527ee36086890d2219ac12186d913f5305e020804306f930562e68584982703dc1b148f592b223d2608c34b087a0efa607c3e906b510ee04b843b115b20ec49888ac981b12ac2be4c0b8ac2160a604c4010fb1301e33a84a50d9a1a6a602c25d095e1a6a601c6370fd93006318865c8d6b1ad41494bff8cea1d4c39086b90fde1c1434c827704f6110c12b82b697fb1d2438e876297f71d1c33d86b697f318c42b2859497ef15842be4bf5849a1a6218cc31901492fce38d86770d2d2fc6086858097df19f413b86bc865f1bb43b54091865e02425f6c54b0149234606082fb0149201640288d109e92fae19a83c906b52fa61bd8379025609b41358b1a97cf2524403422183a2061210ec21d013608825f2c5530b152f8e26a80af09a12f8607b85b306ba1dfc2b94bdf8f8a0eaa5ebcb1906b52f4e3a883190ed123b64a88451928a23b2227c79708660dea0edc051014a05cc22883be80a30aa4227400180a2076c0008b949793129434b416d897e167a000c05103b6014c4d480010156029c0128023004e0084027801f02da26e2431c6790d31208646984f4903f0cec20f83ac889f113c1de416d872e05b21acc82110c50b663fd89ba82db26b44b289a7133a0d644cc816d078e0f7c1e483db137626844cd8bc90fb61c9439c850702f60f0c1d282d9036105b6377881f133a1bbc0b6836297970f2c52b4bbd87922ef25e3c45508ae02925e2c72714d52ee631b87a90fe123c62198a729123209c45283ac911f0aac1e148838abe15fa430c6ed1741206e21f8882902f071c1d2c3bf0786072c5e2435987ba206a0edc39500a62d1400f804f004e008c01280a7015602b44308b83023e0e7450e838d14760ccc1d28359111e205c45a8471083e076c52a8bdf17ad0e96543898f156e0f1c1ef83c907b62bcc52a89fd074a2bd444880a502e6115c5e543a58ff22b7c37683a483b70e745648a1d071a28ec199835f112a20844788bb9150e263c55b841d083e10a452a8af5178e02940b981ff02c6076c07f863b003a2b7c5e98bd4978f0e741c68a3b083e295420e8ac9143a0ccc1af8895104223c45dc8a87131e2f1c0b18bdf841a2b7c3fd8af317bb0ff43ec4bc781fe00741a882b1034b0ef40d283c491230aa422a83c1077a05dc5e34861800202ac012802300420e744ee8a1d10c20f745c14861943a277440dc19710c2206c448836297af174c085816297131ba43db400180a200045eb8b8897b710343ec4bd98f1215fa5ebc39500012f563fd8af2979f14ec3334b97880e1f625c3c5470bb2199a48dc3db0792279a000c05100022e5a440c44b089a0292000c05300a200045a289a8800b2d242b9400180a200144ce89b90dde01440278001103f26bc2e8881e800301440118027009e00040b6c895104223c40b6881f8f6e26b44b289a70f3e)) (q (ReplayFast.packedGroup 6 0xf5450347178e2e13d449648d7854e05ba30bc8d70c2d35c60dd83ac9adf305c4b84d6d9a4234ec5b44d6b8b7e19826b4c5650f1d359e02b815682db1eb40b64d6583ea20726b1c6370cc535861a089389abf02242904d5d85ea0df26adc43106f5356655d801b002200644954941954e250246ec72711b9355e3968cf89563150433148dd95621cb400d801111b935563938a189aa7151c3314d518e4e27e26a7c33519ed353620e87ee9a9710dc21a88369a9317ac2b88d4791fe18626a2c041007e05526a1c48709121e3a4acc8db100a204c45e834112b212726a0c50f0aed34fe41088ff8ae214342b94619901e23fc30c4d3d900e21c269dc47f08f615ca69cc1e3038205422f5c5550bd615c269bc0f718c934d62a98557108604ca699c823106e22f440385570ae215cc286849c997332e40fe4d3188fe120449c4d2f801e046a696c0d7023534ae2aa85fb0ae1020e0418b269a531e5456a4d27892e2da24a0c01112812c060da8b01036133e65318cf891c700444714d258f3e1e9451f4d23912a2cbc6104d21808200fc0a94d1f919a224a68ec0071195346e48f868c99f7284467d4d19823e054a68bc0d5028134560fc81eb13ad344e517801b002200644834d118aa616c461c858b1a1f23d44244d0d8b6203c430385708d9719d436586989a1712443464d098bf6180c46d4d078a9e02ec172464d8252154c2d8888d112a23d44288b2f0c99341633586aa8c9b24f43268570948700445214ced802233b2312ca2906bd187e30f862516d1340e14e8673045934062d38553025215c40ca815099ff170467048b193e21cb400888b091bb006446e4cfd8aae15c267dc01b003200444734cf98036006400888fa8207043c081891299ef03dc1ae46d78dae21be2e287b6909f21bc4274cf58b2e166402685650ace006c2434cf38f4230fa458c019003622c2521c01b0032290a471c01b0032238a4a0c01b128133c6625893d19df107430d87f099db006c00c891299d70a6458d4ce9892615da673c8a111b2163262bc7a10f462b4a5ffc6cb0cea2f9e34d86990a3612c2429c7a110a502d6038853701692ede3cb837896771e9c3a986b6951f0fe403f82e0951729fc556898716352a1e2a68666950715343b54a8187f220fa53ec815121129e62b086330bf12976199894906ba28a657f889a9417165c2cc87ad098527b633b878e93970d2c22983c4934f0d4c1a8850293170cdc19c880c9303146c2c14945928a0efa4bec34b08a60ef24bdc05d018d21d62b0818110e925ae336893892cf1e1c1df49598cde24e24a7c35107852526199837a928f0ccc1bc46bb8d761e0c35f49458306140a4a1caa705560abc0088941803224ea49fca63055e004453182ab055e006447d41db8d9e2ffa051c3f903b5027e04f80a2927b1e745f3401d93120072495c993125524964b289249227263c489490792e6241a47dc97911f5239e4b788e69277260453c48e5930a2392471c96711c523764c588dc9183265c46048b192d622c2283c97d0a0d12160268484926f14b45db493180962cea262c52d0989130629684c0898714b426144bd8a4a11f425e450792f6141a00dc01b0a0d0046008850680330064283401d95020072495ca8b003924964d3801c92272a1c00e49079452007247dca5d0039239e505801c91cb29f400e48e39396007246eca8300392306547801c916327b400e45038a060072242c4850039121e243801c89f313e400e448389060072244c489003922be45888ae90bb22c442e482d916220b227ac90709e9025e48380968013241c00448bb926223022aec9430ab921ce4a18872908b250c422482192922082403c949100d20c64a488309047251c4114855928e21520e2c8bb038900b645d802c910b22ec4424867928a219a40cc945103121064a78840914f253c4534835922620d205ac9130169236648988fa919f244c4674515926e1452408c9371021233649b892490df24dc46646f992b21be2116c95904591e0649f878090d325043c04867927a1e02420c93b0f011be649586f88abb238c2ae483d91ce157241cc8e50ab9145646e851489eb236427a422d90de08b20e2c869038920d643381c4816b210405a4097907a025a411c835012d207641c8096805b208c0164819903200b2408c81d00590026408800897d31e645f44c4f8082313a5ffc7a717fd076e1a581da91a714a446948178902315a051c0a3102d2df62448b7c905300fc4144be78b4e2f9a64ac7a7192933962b085f880a30d2c028444f8676113a097c041025d09c6021827084e7010c139455d88fe15723a2c5290e89127623d849c8e8714a43a1462d8a4e18b2317c5270c5d126e23d849a80b700fc02d4059807e016225ec045097914e629185388267010409948d18a6223425dbc485176d12c624184b080d7011c035454f8a56153a0a0c049028104fe024813e828701240a14b3b85fa2cea140c04b0501191e29786468ad7121c2b544b3890612ca25ac48309691a0624486808c8b14bc32244c5890a1312260c48509811d662988758898712142614c8b8602322a5adc04916b5338e2a480a499c318dc3304cdf8f5a12fc35b4be78aa604a42c5483b9076025a421c00917ce210a403c807001133761d688a5911a20264ac88a4818303044044cdb92a2) (ReplayFast.packedGroup 6 0x1b241304e41841e3902724c7470cf6337a723c7470cf61ae2722c3211835390e20e8cac9c8308040524e3f8a8e1da2614c6750e5630a25f6ccaf1c7a2fb2647c6c9191d38f63a687a70fda07643f74e1d828e2952707c1750bf137ae299876894971bb43b4497580ce13a20a3c14714ae38fc4ba4a4786660d6a4bac14714ae25d47078e3c92eb296471e814714ae1fec5278a4b1c3a37ac0a2838f144625d45238dcb149a1e7409485a70aa60e5c502833301ee247467b8dc1084a109c446889511ea21445978c9702a230840fa84c9105138766f58145028e295c4ba839b148238747208a4d0fee29646e5c5c11b86372c3624e419c3a051c52b839b1482383c6f5838f14460e5c5028b4f149538760a38a57073638745204a4b9c82292a5a7c5a702520ccc07b8b4f19ed39062e6814714ae38ec3cf8a591c7f1fdc71ec39b148138ee37587b69c7320940aa4e378976163a71ac9010c5d38ce192872b0d2e1a643b582630a2e12c26fec12906661bfc6fe837c9c632c74490837d0d56047c25c859a9c5f1e6c09485ad097638bc2c6877f0ef60df46dc86aa9c5f1e6c47e88f9114623341be877d0d5538b631b85950b2e159c09f81d50fe138ae1be8e298efe1632713c55f0b761e8c712ce0d0afd388e3cd81290976325a710c0e901ea201a70fc0e5101934763448d1d09a138763fd8a4e9b43186c6d04e1b81de07ac621cc4306c52e262e88b889c3320dc40e88071316039c1ae442d8e7a09a4357442b885610b45b44c55894a1a7237fc55301ee315215ec255010a0ba417086ff057904be36c86be8197032c0974e1781c615fa6f9c6e91be52dbe36e8b6e9bdb37b42c74e0f872e3792468c7630ed6080c4684b6d96da2522706c59b0b2a075c06a813e905f13142e284c28d9719d427e87210d96383c34b4077904620bc03b47358e6a383270ac5530b11384e26886a712422322706c2570d952fc62af857c948b1dec3534a43894e2fc24d0c1290b56312c3bf858a828f0e3c5118397140a0ccc61f86eb073a26840a38a4d0f4621bc3db8a450b4216ec5258cf7112a224c5978b170faa1c1c397872713ce2944121849118421d7e3bd868e828f0e3c5118397140a0ccc61f86eb073629040a38a4f073a26840fc8a490b561e740948e091c1a292c4f38b0d0faa294438e872d0486290c1ad8561111a225458e885112920df40a88155083a10a413480e3009e29642bf85830f3e1fbc2e884b30ebe00ec14942fb8ed61d8c17d87589c231ba44374e0f807612c2706c333187e0e6c5208147149e07e409487d9081e27140778e0b98ce0542704c33301ee193467b4e0789761a9a61fc3c70fb1230e24e8813118504763d085d1187d046608c800d023921be3d1886e9c0b16ec3db4e0386fa2dac0a94e018aa615c4691c589161e23da529c8d91129051e1cd8a410dd6366c5268147149617343db87850f221e7c3d287d916ca296451183c701c60d9c2148a0514ba04a46f541478dd6051c52987a10f6e175c52285db1342366c5268a41161a294469187d89bfb2cbc45041479bfa175c52287d50e0e1bac6cd8a4d028e1c9c52841478d86051a6fec6eb0f6e1e7c52c8a410f4a288c2148d9b149a1f641e38799073a26840948dfd123b03dc52e486590ca15ba0a3c5a509761e642a9866b092231643448915123a23d4467858d0b12134426a861b0a66051c32e85db134137fe12183629bfb0e5c5024dfb83d615c46fcc8eb02a137de49c888c9a47169424885531a46271407881eb174623cc412815102520e3c5114d23878e10342078a0513ce090c6914dc7825203dc6e34d239a46304a6fac58b1a1e05426f9c5d70f6d37c63cf878e9bdf07b40a847d78e4e1f5a6f6c8d9124d36866d087ec9bd70e744d04de98cea1af25dfc6e1177d379e2e985809bc716c46f14de587be0f3c5024de3866603dc62a8de196920d726efc1f918d9377618183050fdd373e17e8dce9bb703cc6e0815710962bfc587835f005630826ecc24706bd370601280271b81375e6ea892b19ab0d4466a4dd586a605dc1df4dd39896363449e4dd18f2e03ec6e44dcf84660ae218cc32d063137363db8dcb8da21ba42614b1b80aa2c6a6e4c3dd1b8f10a452e4dc5866610a41bd4dc38f46170431b85950b2e159c5dc838f03aa04fa5f0caff161e2f826e0c00506bd36fe0e4813e9b7b151c2774dbb821615fa6dcc8cd113d36de2be8db58afe36ce01c84b29b6315043334ce38cc2199c31d8ce29b5f15642ad8b088c5316342c7855b101a18a26d6c34d069e120a314c8d50c5220726d5c12702462c6a19ec33d067e201a659c3270a8a32ca6d4c4a51b461a6a6d3c63716a5369622987ab1989368e3c485808eab1d543f74da18e7a1a9a6cfc325080611e26cec7950f3228846478a1a9b371e8c2e087b69b3315cc6cbc8eb02a53656344877b0add364e2a385d70ccd36461d680cf0de70eac1d686f302de217446d4d8f8f3616cc2a984bb0252339c1be4d8d91b222826c5c13b0ace2eea5d1c5a71745309e3cf8c269b130d241a389129b0f169c2234d8582ce077c0cc4d838b6231526c0c431085e20726bfc56906921e3a130c67504c120fe191883e9afb155c2b94d7b85de234a6bcc66d0d11356e19d81251ab535de3a487ec9aeb2354337880c9ad718dc6b54d73879e))) (q (q (ReplayFast.packedGroup 6 0x23d4412893d02a230ac0a9402581ee0ccc2d381290aa63664610802511d223cc58e88f5104a312c1be893d1c4605441368c2b838602ac4144be7901a36025dfc79f185523463c18be687271ecc1c945378a6e07dc26b884f909e05521c9c3930f0a3b4c01c857c8dc71e0c3718bb28c530abc1e1439387261e7c3c28bbf15d623446dd89bd1db63b2c11d8e5d0afe17345718ecd14020e5c3144ecd8f461e943cf87850f0e09241fc88c102ee375407081d5028518a63cf87a115e234943d18ad90d8638bc135826d14420ccc2d68129157a265454687910c52039c0798807125e3b741ad8b3f078e3b3276ec6c3097622344498a45162e3a2c76bc70b0e8918a62d686c3097619ac1af888d112a224c47a8851162e05447458ecf03ee18a272ececb04763b6c692879f0f462b641c98dbb137a04a43c880e30226041451088c106660d7c117888d034a2c7472e4ecb9db61e7c1c98bbf11a236ec4de87a115e22bac36187a315b234943c887870f063b2c0898105144223041998e2f044609a41368239055628041218ed7078e0fa47664edb9a4a1e7c3d18ad9072636ec4de81290f22296476580e3022628847688ed49b771e142ea8dba9db328a46254ed794421b0c25d866b157a265454680e302160d844de888d112a224c09485ad11ea214458b81531d163b3c02b86298e161c4c31448d18f3e0e4c3d18ad91a4a1e4476b80e30226042c0828a21137a2304199812911a208ec117835f111a2c744a4841d034a296420f8ed4834b1e1c0d248d19a4a1e7c3d18ad907263b5c08589bd02522efc575811314420ccc08288c11546038c37785d10f422bc433589970f221e1476c839b0afa29cc2458ed1028e3b6c500824306be224c58b868f0a8e364c38388d09db71e943cf87870f060aac1fc83c304720ef40b9827508bd3b461e48ed09db334943cf87a315b20e4c76b810b137a04a45df8aeb0226288419981051182038c3c887870f062b8c2d5839b14e607e45b68151083e21244258147163a2bfc1be835f04d2090c11c82ab14013b5e3cf8785154617442bf4ed1883e29725dfc6e507261e7c3d18ad90f422bc455e8995151a34943c887831d96038c089810b020a28844de88c1066604a4111824d17661a645df8aa30e562bdc25d85ad14020fa41ae8a5d1d92223444a81b9163a23d4428837d0b1a054c136855b00ae2c6a765c7b31da50e4e692879f072e288419989e107263b2c57187a315b20e744de80ef18cf319c6f7c1290b5637ba1c9c79f1da20e4c5104ed1878e1e7c7684393878e1e7c1c98a7307ca3b32765c79f1d96311276ac39b14e53b2e1ab8ecb002e17343c2839d022e15fa767c495048e1a32765c5cd0f3e27843d18ad90f422bc455e8995151a34943c288c101923b2c5758ecf072e28841998ed5154615fc36180e3020226f40948e2f1d9216b41ae826d04d607a40ef8895103a2144406805502a53b5669283330f3e17344cb89370f462b64377839b14e63b540718101137a04a40f58c6f009e2e3a76ac5cd1da71e142bf4ecf8f3e0f1c7678a211da30fac7664ecf8f3e17344cb87851d193b363ec8af69d9717343cf89e1132e24dc3d18ad91a4a1e0c372839b14e60e5c1ce8a21137a0ccc1ee812901de07ac7648aa3094a2ecc14684ea9d9316b47054ec7957e006c00c88c09d8b2b242af8ad49d1719ac361868a85af01f401d82d70a41060e0c18353002e003428289451d160f0a522c8f5124229142c64ec38f061a62760c34f12253afe08889129d7b03dc248857289c3167c27085989d771b9c34b4de98d9e37a2260c04d09813ae62be857f007203542444eb781e230d275ac67d04ee1ae2759c30b1d0134163618d048df30a8437c4eb18ace04ec2cf4d0b8d8619ac6854eaf87f205dc0d94c498d8619ac6244eab9d5626ba247c48f092a2c22756c7f914493aae2e68ea98ff226ca753c7f7137536563618d949d4b01ac04e8b050a9a1d6437d876a9d47192c3e94ea188a61fba3c0c58d11b21e0232bc6570caa031a74fc79b097604a46f686a69b2b1f4c4a8845116f2365274ec3e904860d8274dcc7b0e9a130474cc5930fd93a5e03d81aa9d2b12bc60281110f12160a749c4bb09a1050611e880c81bb03740a04e918fea29a2747c51b096d3a362bf857d020e120a745c2ff05713a263fa8a729d0f1d443f74e85961e361a741c5b10b4e2b3a740c83b10b62da40b787c7075929561fb840114aa108c5374141839e050273fc0f300aa055a151c8d50546207273ec5b70afd39ee31987f0806300c425b4e798c26361a73bc0fb01de26ba73ac3eb07ba29c24e8c67504ba093424286bc91c727444714e738abe16dc6db4e71866a1efc66e8c0e9cdf2adc390873319d939b655b872d0e3a33b235fc7ad0db612fc35f4e6b85fe0c0c11c4d698f5235a2734c3d70759399e28188e5090a01243d48b129ccb141c00c801b090e121447286370f52167c2ca85c3027d398e00d80190022141c1aa8d4296ff172c5bf4e6188122d0272fc5730ef61a2272ec41d129135d63368d74901717cc40581709cb71e9c72d4803900622f424d4e5b8eae112c3f74e598afe15f4071848b11320d8a72bc6370f521652177c2ef05da1aa272ac7a71231394e03484ec9ca3201c4444e4f847e2032726c72f0821392e364885e84c3) (ReplayFast.packedGroup 6 0x14ee13e86db0b7e362c25f8bf90d7a19ec33e89370a76244a559ce2d0f2a2b545648ee30b6e1e443c987971566131c7628b0d1b653b8e7168adf0f2e3b8c51d4ef78afa00e42bf4ee387163ab63fc8a6e9107038c4414db38afa15fc2ba8db29c5b1e5c1c78e2d0f2a28cc2e08a3507363ab272ec7f7147938b63cb838f0f2628e436c87910f6d380e2d885b315310dbe3b980f706de1dc42d98ef2956715b456a8a9f0b722aca6ebc67b1cb934062dc8af899331594724436f96920d7a099c0cf02de0dbc0994bd78dba366a29dc4a30a7613925dbc70713e238725c6c3c707b62e344fe4b6195e62b842e08ad6967716cc54f4ab395da2b5451d8ec515922a7c5dd8ab300921e3c2be857f007236b255dcb3b0e5627fa55bc4a50b092116422813282770b3c024813b0146244c12a8a80956719f43c485b9177601246eb4aab878e0f7c553c7d915e52a4e3758aec94c704fc2cf4a4981ce03cc4094a2f82522472508c28505c114c625d85888a5719bc11642cf956e0b3c29585310dd61d8a4f8c3fd0fb926b61298c6a91bb0a241c2452f84aa3b8a296c26b100d140619d8ef689ff1ea471642cf859e0c845b042cf859e0a242958531050a1da227bc33308522eda167c9f1059e2aec28084f70e763c1c78242cf9c062acc38384ff0a0223741678a490a5e298c55b83970a5a284248fc1eb163d14b633582430a5a1a2c48f889717d514be7018ab30e0e14ac2988b730d822924781866b066a090c1e88bd70d150b3e16787d88a5b090c29585310d821b0c5b98ab71526298c297838f073a21bc1ed8a2f135a2aac1998a4708523b62167c66b0e0e14b427f85010a5613dc1e383f707fa28444718243059e28bc5238895112621445978131162e1a3c3458e8b156e122c3608a9319320e7443784e50ba20c244d68aab154e340416a42cf871e2ada137c26f059d3c167828a629e0f1b841958c989e0b1fdc2978ab69c071b547014f03872228425b0cb61156d3c06453889a96c314ac29886eb0ed12afe33c8b608a5f0094298852f0fda2afa77fc5cd1c452d861268b609dfb175c2e084c086ff06fc0a8437786fe1dcc1bb4efb969a054277cc795142939ae3be876f06f1210e07b89b8819703f407588430195334e1ef8a24990f09dc64342df87f20b7c66a4c8985ce0b84383823b0d150b7e00a82df1912030417c8e6b03a2334a735c3f90361253e512888f8666312a16fc2ab002a003c44783f906a2022403f801b10362f1c33f894f03a2028c22f8e6b060e0b7c3824c8985560054007888f07f20d441248c89151e022400d867f129e39ac0e880a49def10cc5db4ef5969a0d8a447c3f902f6269c4474313880606c403f83129de703dc2b84cfd81d233f2778c43f07813bbe36e869d1d861dac3db851709c6153a776c7690a321d9217fc2ff05c139c61ec82431ce13bae38d87490ecd3ba60bd81b09dcf18142bb4ee5865611e2771c08505d122460b288909dc30fa43888243190b1efc6428b310fa53b7e15482e09dbb05ec1df4ca58ace3292423c83b108e04ca76dcaeb085228da76ac7290e363562766c6370b8619825b5cb6b06f53b2e20e87f0990f0d4433e8249190d3b1e0aa8b6b06fd3ae63758eb09c4b157c7124eb18f461eda6e2c7971b893a7e1868c4e9d371cc438f8d589cfb05ec0d94e5d855e1c7c3a387049c97181c07d85530b4631da724c17b0bf139163c486969c4700943db4d499a7635221d1c0f1074514de02b853683e311fc0f84d0390d2340a0c1c0130305386e2af8e7c8097012c02686ba9c0714b429886ba92b311ec4ac4d339a7634ca6a4c5271a9137f63d38e9a9bf716ac6fe4d0181e2340229bc5b50a6d123e23d848e9b8316b474f49a18f3a26826d5c0411b55338e07e8dc0997b149c65e459d8b3a338a6e4c7971b91187e293861e948b1e645224dd78f123ae26e6c6c91851200e23d8802857b003c15e4dbb87ba386a6d7c3f91bad34d623f8dae83e3010469a40b583e202d24e8c6cf13a135462d28e229a4b1cc472246ff8b621bfa681c04d1b9933b61a08d0298771b0c61d4c038f52300a611c675184504be3d0812e98eb1b44362483f880620fa36bc7a30dad22c639788b0813f026c04f4c458f623ac2615c6d31c912efe3938e4a96771cbc6a849458cf62cea49bcab719d920be026882e90d3013449b44c5809a1312261c04d0985209e3c1862585fe0c1c38240258f3e009476a4393866603dc312837c804b34945df80250f3e0e4c56687a315b2169c09485530f422bc455e8791072e288419980f706be223444a8b1d11ea21441be893d1c4605440a98d3904da02ac6e088288f9f312c4518868804b1e7c0128c448747184c6fd4025977e1e7c1c98acd0f462b643d08af11a4a1e441d18abd004a1bbc3728c7515450e8e5df879f07262b3407b8d25066608ec3d18ad90b4e04a44cb89370f422bc455e87910f060094245802b0d362bac121849114022a8c1d18e03009e36ea1d1c79f15461e8457887830d362bac3358bbf07262b3407b8d2506661e8c56c85a70252154c4cb89370f2209b46dd804f00c6054c5a788491272209c1e38bbf0f3e0e4c56680f70f462b644cb8abd1a4a1e1c20e8c2b1b0e0e8c3e7814715ee0ef43ed872505561ce44a28ec69b771ecc2754c2b81ee169c09488e911e6)) (q (ReplayFast.packedGroup 6 0x1e7451846cb965e389235acb491c490dce5618e2515b504fe0a287710ee604fc39a838f1e4a03dc67b8895165e0dcc6c189ef0d960e3c792877101ee1dcc09f8cf7112a2cbc1b98d8313de1cd43c887b70b4230842458b131b3628d454c879b1c4a2b747968ada86e71dcc09f8f2519ee2254597838f0e6a05143b8837313de1ad4365c7b50dca1b6479184c31c4a3c4c3cd8a9c8d6b0e3c1b989ef0ee604fc7928cf7112a2cbc35a87350ee21e443db85a11842122c58985871b362d8451a8a990faa1e6c7128add15b619d4365869b050627446f485670b263caa589c7710f22130478e8f0b1c4a3c6478d86751bd20a0c34d49ef8f221bbc73187b686e70dcc3da8f1686e7051429d86b5071e192409f873507361dcc7928cf70ee222545978d0d1e0e3c243c887b713de20bc79387d50fb23c443b8877319ee22545978d0d1e1e103c1fe80f70b6234ac47f8d3b10a2348458388b7111a20241ab8791187207e408f83731c4a3c8c39087331ae618f458949ef828a14ec35a838f0c9204fc39a839b0ee63c9467b8771112a2cbc68685b11e0e3c24610848b0f2227bc53889c714be1f547128a6b0cea1b2c399869b19f20a0c4e8863d0aca05e42fc49ef8f220e3c09f873507361dcc7928cf70ee222545978d0d01ee16c47838c21091634ac47f8d3b10a2348461c81f91bbe3cb44f78ae91c4a2a824f7c77319ee2c1c45b8895165e223440487710faa1f6439783731c4a015c5578a3713f234044ec43738ee628ac54889cd13de04941b9812107fa11c470e830b061a3a02796c6750d360a0c3a686b89e571ccc6f8801901be17e2784c5df1e16388c36c8f189e0f1e44377886f0f6e3c2c7838f091e321f641fe874d1caa38f4025831908ba32bc18184df025d3c9635a838f1e4a1b64518879d158221bc3c887b70e6a1d3471e804b0fda0c646fe863d1dda19ec4a04f2995ba1e6c51a4e638b8a175c7314f2795de1e6c51e4f2594621e6c5634e258b663af235ac53b028a1e4435a838f073628943cd879d14ce16ec7124f2395ca1e6c51b4f219e163c62732ca670f3229b235ac7350a76051435a838f0ff6399235ac4630e6a04fc29d81450ede1dcc1c78e6503f23c5c2d087b50b7617447838f0b09822c3478c8e550e9a38f4025812f063209ec3b2845d0e0e1cbc3ec83fd0d6a3c24077835d18d2224c58b8f1b04861a3c78e8f1f899e1a2a78eca2b0f3a2a5a78dca370f3a2b42732c7911cc93c2e3cd8f0a9e3328e43ce8ad29e2f1e4471d43819caa1d341c086ba9ccb399471186d90dde130c789879b0f3a3892789ca35147213fc785c799146539962dd85cd1cc72b3c3ce8a349c4b388c36c86ef098638945694e05881e1f6239ac53b0e6a2b8c1c78a3f0f361e745788ad90db2366a39ac13f0a761dc43c8873515ee0e3c51f879b0f3a378c5788ad9159a1b6470247358a761cd45008abd151a265409f87710ee61e441c7839b147e29cc3cd879d03f22bc456c86d90dae1edc55185a10b762b3407b8cf718ee377c4468895160e180c30385fb00ae202442888b70fb2278461c8d0187fa0dcc09281211c3a3acc2384735827e14ec3b887730f220e3c1cd8a3f14e61e6c3ce8af115b21b6436b87b71b362a8c2d085bb15c62b343fd8cf715ee225439a8b2f1d7a2baa189c55f1a010b3e167831285bf0b3c16f4e41859e39926b9c2cf1cc52fb61678bec99eb0b3c7204319859e0c62008c2cf002100661678018988f0b3c6234cd3859e33d200dc2cf00351116167844481830b3c0604ca3859e328a5e3c2cf178d22061678880862b0b3c18a4091859e02425a1c2cf16852ce61678b38874b0b3c1d240a3859e028a40dc2cf1035029616780a495f70b3c57d4c91837e10ea09fc39b027e284661f8f028d6b27943ce89f4827f0e6c1ab8c3f027e0dbe70e83c91ae629c209fc39b071e3c2c61f8cd30f363c5436c8f131dc60f1c0a287911b361edc43785a10b761ad41ef8a6914be2994302836f0476349416786d907360e3c648800d00160214508813f19f1324616782df11f60d4c0bb83c3192224fa35acaa115961ad478b82551a493c5e16787730ee203dc16f879112560d4c2b3878f0cea2ba475e88f3112e0d7c11d8d248d6b0b3c4c982df028a1e4478b892b010a09545088d59027f18f42b287f10fda115c5e3813f063e017435a859e9e2f1e441a9817707860abc6ac8c918c7a324278acaef07be29b2508c7530cf60abc50886b899a7334c51e4f139e0e0f7c7864f11944a1e6c5364f0f93861e6c4ed4f0d944a1e745334f0b87360f1c29d87d918e131e61a88c789e13270c3ce89d49e0f28f43ce8ad69e072f4453883e913d1017e02f84a30a7e13ba256c111095a1612771ce7513be0f7c4e34c7198e22bda716c7f515e530e607b8c3895671fe456f453b9c5a14ec579879714760e2c3fb8a6e8f271fdc579453b956638b43c8879315da1e5456a879714763b8c29d8a9f0b661dc43b68773071629bc7818e1d1a6e108c1e4888d112a202459783ad18423af40b2848b15ce1b3c42f8e6f0c623c162b285f89e0738b43cb8a3b071629bc55987910f262bb43ca8ad51dc614ec54f85b30ee21dcc1a58f0319ee22545978c211d7a122c57386cf0cea217c3c785651cdd3c0e1e383db07ba27f44ee87db0e4a1ce449b86311931) (ReplayFast.packedGroup 6 0x1b6437784c2809b0d7c09f8c7306be028c29d813f15ea05143b88773009a2b2407b8cdf07161c9454f85b303b62b9c71288f3112e33dc61f8af3171a3c6c10989dc83b704fc0268ac9028a028c29d8af506be337c3c8863707161c9454f85b3131e1dc43b687730d9e19d464a8b3903b62bcc5c68cf7111a22544048b2f1842122c6b187ed0ea614fc20e8443110238745af85428a7f39ec49b85190d2d076e09f898f01460d7c29d8af50d9e19d464a8b3919be0134564876d0ee630fc0ed8bb919ee10742218881111a38744488542809b0d7c051853b027e2bd43c88f2f0abe01321afc0a30a7604fc29f8af51e6218dc1af87710ee61dbc5738739159233dc44a8b2f1c4a335c54f47398e7204fc29f8aed0f3628ec4c780a30a762bd479886370f2216dc2af8599027a1d4458a80a48e7304fc3b78ae70a7e2bb43cd8a3b131e028c29d8af51e6218dc1af87710ee620fc5648cf7112a2cbc7128a9f0dda1ce241fc13f0a7e2bb43cd8a3b131e028c29d8af51e6218dc3c8856d0b6e157c6ab8599027a0c643768e3e8edf04fc29f8aed0f3628ec4c780a30a762bd479886370f222c34579876f107e2b2407b87490ea2335c54f85b31e36277457d8b250cc6328c2a08aab9cf624da41fcf310ada16dc2af8af91aad1dbe09f853f15da1e6c51d898f014614ec57a8f310c6e1b8439cc7f3160a328a29fc13f0a7e2efa392c5bf1e4514fe782853f1d82028a29fc27d0a7e130436dc6d50e9a1aea29fc0a3027e1b6c4c7874d0a8e38f45828bd301490dbe0828ebe86bf04fc5558a6e859f0d5c1b7413b94ca0f7c56540a3827e04ec576879b1476028c099c38b14dd028e09f813b15da1e6c51d8f310b0e3c143928ac901ee2b7c2d8876d0ee61fec0518cf71926223444a86070bf620244288c39059e10742298e1d075a06ec09942cf8ee204fc56f8725159216c43b98f0502762bb43cd8a3b0ff6028c67b8895165e308424588511872047c5798f31028a1e441678a9f0986179c712859b15ce1e342b283851cde0a2472242cf827e1fec579898f0f222744196854b0dda1fc4799876a81472bcc4c783c707ba0f6c1e489dd13fa3874229834b19920b7c0518dd5077e0c7c489817b04aa24dc39c8a80827704fc3928ac901ee2b7c2d8813b059e324c30286071e1e2bca167c13b027e3c143928ac901ee2b7c2d8898f0ee21dcc1e382cf15e63c6c6c183d507d227744798e1d13fa225c2218c871baa0c741af89130476021417082a919ea32c2167c13f0f223c143928ac901ee2b7c09d838b14761e7456a876f15ce263c0a287710ee60b3c54f8e2511e6225c1af823b048627f472a8443110238741e989dd0e5e20fa167ce5b078e263c1ab86db097e251429f87f1089a110c44080911c3a0f4c1e889dd13fa33d415e807f059e34b40da453f931e190c31e80a5126e019c29f84e91e23146c3ee413b827e3c1456f8725159229bc09d8bbf86ae05141cf413b827e1fec579876f15ce263c0a287710ee61e4409d8cf7112a2cbc7128a9f1caa38f418c845917d904ee13e898f078e0f741ed83c91e4a27744fe8e1d08a60d2c6648c870146220c1df831f027605ec39c89368edf04fc07b85b1131e1dc43b986cf0cea32543b78a6f1e222bcc78d860513ba31dc67a8b8d87aa0fa470e89fd063a32c23b7c5b1027e1dc43b987fb15e62e3467b8895165e30842458bbe8e4b04fc3b7872518e72bb43cd8c729e6b1ca449b4f3195aa1e64576476f9e621c94782813f071605141ab87910daa1d343b786d50e9a0cac776898f0abe1fbc3f684430c7a24dc33d8e470f1e37f413b835501b215fa3b7c55f0b7212fc706876e9e6718f47364f318e4a3cbe09f8cdf95aa1e74639c38b147513762bf84dd0b05307e0f689c697b32c64347488388a60d2c1c24725827e29bc56f87fb0e491f6e255869a8edf16e45ec8cde8e4b04fc4c78a6f0ada3c140a2876f0ee61e4457987db15da1e6c3cc8a3b15aa3b1439289d111062a7c5868ae70d863cbc07180ef13ba31cc70287d5091627f43838c1e9e5f04fc56f8af31e0a1f6c576879915aa15b45378ec50e4a1e444c7879b147627444418a9f0b6a130c0fc877306ba22544288151023e167c796c63d1e5739b43ea4883865a04fc3b78773062616e437680670a962b9c441876b09de2e841ae8707091627f44498243162e1a3a3edcf05027e2bcc4c787910daa1d3472a8e3d0fda0c643b28e6d0c7a2b543ce8a3b04fa116435d8bed09811c9657983c707ba0f6c1e489dd13fa38743ed87390e4a24dc31e8e489e4f06bc0d981c90172087a792c3c707923874229834b077e03741c24f05827e14ec57a45438c6e358c2a18ce19e0a24da026c5b7009a2ee42258b3919c12f3e2e58bce9e371dc43b98f1a9e4712fc27f4f1d8022006400d88e49e37184c1f58c769e330064008801b003912ae25784ab1e2f141c789c0190036120a399c7330fa93c4661f8c930c0e3c3e3ec840713b93c2e33c878e9e1312ac39b869c9e0f1d2449b4ec18e9a300a731c6370abe16dc70d8b9d1dee1f6433080d50352045a6abcac90f222bb4261879915aa3b1431b85b70b2931ee3698c7a9a770d2c3c74d01869a3b02589c71d1aad27be2b08936809b0124026859a93a3328c3f887ef0c861ed63a880a48b3b2bec2ce47359582)))) (q (q (q (ReplayFast.packedGroup 6 0x3dce01780391b793c9e2fa855702e124fe3ef84630ada24fa431c71f1e310946128886281c305dc7938eaf01c202242b48f3e9ee3171437484ee9edf0cec70e4f6d806a12c2081c10313b93dae4fe8f6713b9211e02088469ed31cac3b54f6785be040a7b2c6ed0ec53b1e3708ae6927f2acc1cb893e9a8f351c6294043808200fc0218ec69ec3008403b4ead99ea0da249fc5fb0c5b1fe450b45fb8c5a29a42fd8f3891c3349437589790e561a641718a8111c21e24154893f014a076472448e18dd6095c34c8d250f1619dc76e8cf88bf737843168a6914ca268c2fd8ead11c23d8430389c717ba29042198f4a9d5b17ec6f0862d14d2268c53280f714de30fc1c78c13144a22547048433165e299c5208e111d5a181c7b1cbdd138d3ab652f8a69185a3d7a2fdcde10c5a29a44d18a650b6225dc52d8a611d5a238461f8f610c0e180c2fd89c717ba29043e283351a9e223444a8b1d101221445ef83ad044a0e3c512891d1c120de40908d5b14ce0bc40b78e111d02216452f81f71cfe20327b0cc3f047616c407b86eb071e28947048b1114ce22547088b2f14be15dc248848b14d62f1434e48e18c5a29ba416c82d11c13d2e1c78a249d5b18b45328de1134629a42d880f714b629847568c3f1826223444a880912ae21445978d2b1ec21944303864b02a2271c5ee8a410f8a0cd45ef83ad0fca1bd40dd80cf1e953d866f089a3187e304c44a8b2f14d216c407b85771b0e299c7088a5f09223d7e5868a6a9eb70a9c41b462d8c5a3a7e3fc87f715c1337e1348a4f809e0a4a316cf5b06e72acc6f087f9136629fc4c387d9078e0dcc70283fb0e5e275c68a8a4f1a6e1f142118335111a22545838b1d1012255c42888b717be0eb4238816702d605a418486eb071e1d9451a873d145e0de43f28acf044e18b43d1886f12061edc54c880d0b4239fa1b9c9b3078e0d5c4fb8cdf13ae345420883a106e610a442dc38f14690dce07b86eb071e28d4199891d145e2c44567888d160e1e8c4378b1d116e1edc1bc84710616168454c80f71622224c58b8895165e0d64428812502420ccc4c38a7f155a31a473f8057189e20ec11e822910b62c3456d83730922155434781710596065a66fc3c71366261c53f8aad03160ff466f8a4f0dba34dc3e28423066a223444a8b07163a20244288b2f116e2f7c1d6829d05320e3c51a891d145e356c56787a310de2d9c54c85a11d3e07d4627883b0926216c7af8c209d3f2ef473f8e9e9ebf15542ab816e99bf062c5ee8a4f08461f144d98f2d01ee2b6c121836311262c5c44a8b2f111a202419a8adb048629fc55686eb071e28d448e8a2f159e21bc54c837309221dec2aa868f0e26337a796c3dd07b63cb44eb4f5d892e15da7adc7f915853d663fc8ae09eaf154c49c4ebd8efe0cdc19c8ebd1eab201c415805a9e7b0ce479e4f538eee1f046a44f5188fe11ec53b8c2113493d3e3fd8af69e4b04345be4de1873a3c926bec0eb1bc235f27a6c899148d2fbe36c8bee9e4b2bd41ce8f2515bd1b3e367869a907b204c41e4db59b6a2fc27a5c16f10ba34227a4c2df11f53c961ce8eac800b03f424c80051e493d0e07e84991e4a2d242bb4f3d81d63cf2792c0fd1bb135f60758d7c996b0c2465a4edf87fa3c92469c2571d850c461888ede895b0b7c1fc878d0ac2158c24383bd095a0abc0084743877a3d0c1e145358e86234c49a853510293d1e4ff83cf13cd3d16474856e9e8707440c34137826e165a590c35316413d063ec840d081e278a79fc35302ee18a400c4f3d8aae31da132c25104ca244a79dc25f06d13ce63fa8a709e6f03ec5884f338082010c1bb4f2f806a12ca796ce0513ed3c960bd81ae9e4709a435d4f1b8b462b2277ccbe51df13c3e0348f05894a1b9c2754ef98b1e12ec54a4ebf8dda3afa766c10d122538fe19a8e3e9bdb31242d484bb1bd93afe2a584ec9cb7129436f84e49c83103c1714259863e0292125c24b04b223ea432c66b092221943464e3f9bee2faa626caff161e31326f2c9db09762732022c041008a163a6c8c3dd137d111e30380fb088d07860f081ef103935c60208045192e260a6b1cbd1143e0f8c4f14d579bca0b3c50f4d2981fe04244954cf5849609644894cdf9ae2364213fc67d04fd335e0e981cd035532c608381151a85324e6948af4990f013477c8a2080b313545f1805898e702040da483f8022006c41f46d78a9632ba0edceed126d013636b81db009a2efe4dc846317051e5657b879714791dce57b879515ad0d7e3f685930d6d076e36b81db14761e7456a879b15da01344dc835f0f221dcc56f8637131e1fb43ab8b431d991dce36b8a6f0ee62f5257ec6d515f92e364fe87310e3e24da59cc7fb14dd2c56394871b126d224631e87ec8ee70d7c36b81db14761e7456a879b15da1e443a68f2d0fd91c9612e824d12251b5e0ed804d0dae0e744cf879b136d1b5e0ed835f073a1b5c3b9804d0db21e44362874d1c7a012c3f68dfd063218f433d867d1dda1c9241fc01912491b5e36b8773809a0e744cf879d13611dc636e8e228edf00447204009801224ca3a9c7fb15bd1ce63b180c5818a1d9213fc27f0d791c9600c80111249150e4f684aa8a7f107429dc73d0c361fca1afc1db06be2bd43cb8a3a86bf01341ce89bd0f2e267a0edc04d071e04fe1c689b88147) (ReplayFast.packedGroup 6 0x1d8c17d84fd0e9612dc5a18f7302c53b6e12280f9143a2b2434f866b1daa2a7c7c084911e9a090c48b89fc9d57118c6f08ed5159217642e18a9f15aa3e047554ed587920f6c1ee8e1d13fa277439789f09d5712447a68741048603ec4fe8e0513b904fe122813e9d531f1471f4c2997d60d8c70e80e301f6277410689f11dbe39b24ceccb7035909161ce824490331fdc56542458fee26ec58680f9133a09143fb89bb136a206442989b690333aa4335804d09ee26bc1c7899f187e1bac3db878516ca15f43ea80e309161c1c5888893162e1a3c121872f133509164ce804d09ee3aaa07cc39701f107be5d58f2a83c31e94614418d870e28ea07cc3951371000619d8bdf075a0a6414e82a102d2059c0b5800108e207bc0f0818d16d221cc40687131cba091416a8131113d000619d8bdf053a0a6445988b7163a113c72e887110ee201c04b80f900e6091424c800110313b4638786889d7f1fec56748478376033c4234ebd846e1a024d6c9fd1ed626b25b5cb6b0f853a9e2df84c29d37004400d8d429cbb0cec3e28f8d0a01219607d83dd16211f3e19087ce805b03b401645a38d86219201fc03f1cb9111e2d18446858f1b0c1634be9807e3af2470cf3317d1142e3dc850a8f9f095c47046d987f21b6229ac79d0f9d00b624a802c8a5314a429a4e3f809a38fa1afc7ad06bd239e1fc88e69cbb02a47b04dfb8f323be26bac4811ae937b63cc8dec93a31eac4e84b6d809a2db26bec79d1bf529760268a5c945f0ce46be491f8f3a28ba1e6c3cd123d384e0268ed0872701341c94c8587aa32126cec04d1b392476026891c9b8f0ff477446cf8cea1b3a298c7990a61290e2e98a429b1b019c75f4c498f3231226b2c3f91e7d34ee3d58d3a9aaf170475c4949809a25224a3c04d128d2fbe3d08bee9a93118c6ab48918f522242441c79f0fdd1ebe3d5888284ff1ebc13f4abb8d062aea6a3c72f1d35340e3938ed4997b3bf46814cb78a3a3cba614c7af15d92f46075833906b90126024813d01491f0e0f580f102a11f0669c85eb1ad91b6616f898f077a3754154891315f602140da450b8f821f0c3bb8d4689ef142c5868bd1127e142c1cb838f17ae1b9431386d90f4219d46148b711be6358c77e8f991bd209a4141869b09162f8444d84f71cb91b663138bd1127e142c1c78bd70db2118c5698a391e2a371a5e8c50b073a2c3475346d98a162c3434f893f0a162f5c262839d0db23a9c62b8429196e1fdc56b8aa1145e175c5c78df317a20a343c18b34996f0ccc21487f715ae31666258d8d1aa1315e1c78e5c8db3142c5868627872e1fdc50f450b927e1f7c2b68d490a16189c572839d0dd60e3c4da8d9b146e3b6c56884c5025215d454d8d5111fa228c4a4844f14323de40a346278a1624fc6a487df0db20e5c6cd8a19073a0e3c5688c3f136a28dc76d8a2e8a1724fc6a48627187e1bac1c78d9b0a163e7426384910982316407b8be1113630bc214833316221d041bc889315a6315c1348b170d7a19a43ea87070e5e1a3c12189f4985f03dc2d98a33185e23cc44b8d371826051c1218bc113c9316649f86eb1b360e3c7ce84c709820e7461f856d1f3e26dc7a9842906661e842a9874101f626643ec8bdd081e051c4cd87c504863e4c71f888d0cd22c7465b86bc8e8316945888b49185d142e49f8d490dd6366c1c7839d0c4e30fc2b6869f098a142c2ba8f99135115d637585748a1719ac36184911c2616cc07b8be11136248c47b88cb1ae2142c21483331aa224747a683791afa2aa453d8247047e09b44068c4f1aca015c634450b9ae21244361866b144e28cc25d8c590a621a9c5f184d10e7e1d042858cbc9c271244361866b133e26c47a684bb0b4a090c4cd872f06422e843b285330e7a384a7cec93f073a3e7461f8f990bae33cc5698dc714713e764db8f9d13513e7e1ce899e9ea72b4c62b89b10db2176c3db4dd197ba2752313c93f1a923d4c7cf839d0dd60e3c6cd8397133a28244b68a03142a16cc21481290aa637e44e087d917ba0f1c0a387c50676113c6e88dd3113619bc313862b114e2c3c1d68c2f019a03d46674df98b6607ac0788df9185d3e7e1cb8a0d14363e762eb8cf29ea724fc6a4856d0d3e2e443758d9b098a3d4c1cb8a0d0aeb175c2a38b8f09ca15d40184f53927e1bac6cd838f0b660e5c5018a150252354447e88f711462c3c2278c2f028e03c47c84dd186761f3a37ec6fd0d012e461ce8b909a9335243fb8ae89a9324fc1ce86490fee26ec5b085530b4e3e6c07b838f147a10a41998f530252312c6e987cf1ba2226c3368d489f370e5c50f4f999456371c54b4f53866610a47a98dd290d705bc42a886a9a932c3c6a44f53866603dc2d381291896374444d8b0f1ea53e5e1998cf69f2b16946174f93987e0d8c5f58e77028e2f744cc4f9197ba27025b0c64916c23e3e75c8ad683570ee40d54d6583c635927c6c3ab044e09c27c5cafb0361239e16f81b5035e02140bb88e69f133b746ac402b8056262a68dc7690ed61c743ac402d80e6091402a802d1a353e1e6ea8cf4858f124433588a7000e0b1c1d54f85875a05942fc4f83898a2e3a163cc3b058e1a327c0caed1eff1b0c12fcb0d15cd093e12f824f12253df63e28f7b9c3a3de61fb87d8971f1bb45c745318aa616942984f7781ae0f127bac0a10571)) (q (ReplayFast.packedGroup 6 0xfec1fe89fd13ba097c0f580f70b66013412184911b760d8c5f0805500ae2254449884b12b62cbc58b8e250aee2fa461987770ef6155430886c30d1e1c2c2158879061635ec3e087e48003216c55980010fb212b2000c4ad161a12b435a80010b6e386a000c85b027e2a7c2568a5507ee387420589fd081a27740f58ae7078e1ad455a898d150a2b242d980f1059203c424885b303d61f1423888b3116a22dc4048b0f109a15cc3e181570efe01541d682c70756059c000829d03e10b265738ac909220fdc70e87c5081a277420589fd14aa0f1c3ea87071cda159431885f902ca0e1c51d833b075a22a4455845116f20d642b981970ef60b24347499d80ae36aa35ac4ad161a216c55984ad0fb212b442d813f16363c7c70e87c50846245c54f8ad515ce287470e86b515920cd41e484c1131e2ad44c6846313fa10441218beb111a2c744048c4b07560eb451d82a1053a05947968aed03c21b5413e827f0d761af41b7874f0f12160c57d899c9e5b090c5f58893162e19ac3618e8b1c7e3b3c3898d348d6b154c35a8d369e3f216c5738b1b143a2b542568f2d15921f64256813f10b62a7c2d683c707f60ff44fe89dd048607ac0778dbb06c622544498851162e05440948a3b06961f543838e6d1d1615840f0878f0cd23c7c3474f2d827e216c54f84ad0aa6389476a88f3112e304c1218ba7978227f258dc4ad10b62a7c09f8ad50b5a2ad44c68a851e5a387421187c50fb22e9c1e3840d13fa27740f5838714760cec0948b1f18960c2c186889d114222a44288bdf075a05540a8829d02ce033458d4f2d9ef212b2720c113104606bc0bb8cf490b704fc0a28e4110b616ec1c78f119c4e214c261485b90b639ce58684ac90b70e5c42d84ad027e3c445db8f331c3a0e3c3fc8a171e5a0cd47398f53959e2b6c51a8e05189627dc44d824315fe291a799cbb7071e2f743168e738ff22b3c51a8e7313ad3c467208f33095939ce0948e729c83118c1cb8e411ea61e5c27b8d571ed539061cb885b095a2c347204e7383d603bc5b64e418fbe321c27b8a13187e04fc5608ac51ce6274c5ee8e1d066a3cbc625889b15fe229c5f58bdf0476090c14a89f306421cbc7204e7381de3cbc0948dc89c37157c70d8e730afa0d9c7884f6b8fbe17ec5094f419e8227025d3c40b174d3d860778c4290b712b4586885a9eb30d4c242485b88520e5c42d8f530b76157c6d94f539e7e013427b8f2e9e7f0e3c501485b88520e5c3ef8c8709ee1fe4797885b1e6717346d987851c753cbe1c78a309e4b1c2c34744ad895a1e4a78ac59f16b617e2411c34510452d0638a870d11b5237e1fc834b19963b7449b41ab80fe06ac547482387ea2d023cac82311be14e2256c7f71eb21fdc78a8acb0b9a3ae43fb84ad1e2a2b2c09f8ad718522bbc78a8acb0b9a0e3c51e8aa10b5a10a43ef8795097638a44468f250f061e141cb8ee9143e358c1998e1706b93c9678a8acb0b9a2d9a78ac7df09ee355c3b94eb18b763ac277ec7290d2d2ede5db8a99176e16ac54b4ef9960a0292774c257166938a60948b1d11ea38a2766c04d0bf52d0e3fd8a348c4f284c64384f6895b1fdc7ac87f70c4e2ba45a184ad04863b344ff4ccd81de2972256c5cd027e12b470e8423066a2fac4468b1d071e28f46258f8e895b1734231838f147a10a41998ee913be12b4523888d163a312c5b044ad93260f1c78184ad05be315c2b1892b022209540428ccd03693ba621480ef07ba29740948f8e9dbf04440da4ecd8b9a1bac19087b70f0a15f477b84b30a2e3a36398876a895b12b47464d45820a044400e40459a8a343c0224eab996e1612714ce29189533360d980c119993a3616f8c569abf3bdc7464c578afe15f477b8105090530a62e68852976f16d42d68ace9033013440c4b878a821cc46af4b4390321e5c62b481989ee2062430c86113f91d2e1348b1d128d09160808ecc82bb12943738bb31e4a36a209fc24513721f7c2318de1027e173c3a58b87168607bc0ae8b7e970f2c343a54b43848a26e409f87df08c637843a585cf0eeb36cc3ea82fb8ac239b209fc2450fee2bcc58682450fbe118c4dc8de1131e04fc57686d50eea17642a382fb0ed20c641028b868eeb091407c8a1d0fbe118c4dc8de115921d2c76a813f15da1b54573898f153e0e3451d8775048627f43978ba115fa15342a087470e9e029449b8b430c6a1f74330840f0b86277456a80fb0e811dd612289b901f2287402687df08c63784564813f071a28ec214874b1daa2bb436a898f1852223458e8957128e09a45db8eab0cd21dd476f87ad0d721cf43a787e51686186c3304edf89821aec17d8edb8eba1f52755c0f9048a28744dc87df08c63784564874b1daa30a44498b1715ce2a7c2488dc597521a3a5dbc0f9048a28740268ac913721f7c2318de1027e0e3451d84290e963b54614888d163a251c134895715ce2a7c2488aed0daa263c2e18ad50982154c3a086bb01f61cf43a789dd16862edc3ba87e50c362d443ea4bb7848a03e450e89b90fbe118c6f08ac90e963b546148893162e2b9c3478ea9176d1d2e122879285f7263c3a78b430ccd04fe1228ae701f228743ef8463137237844c7869f0cd61fdc579813f14763b547558edb00d21bb42a38dbd1742122c4fe8243148e22344498b1d162e3714347811f0e0e) (ReplayFast.packedGroup 6 0x29459280dd0aa6169c30d87af0bfe28ea380c10f1e7515ae53d898316d108de76e8dd50fde0ef42b58c8b046e1e3a371c7011b9d1ad65dc8ad48c332ee45194103868a1ad41de8c8b020618647c389dc8d6b0fd4316c39713b9189e41b8077100e0b4c111823b02070da40818619804a1fba2ffc1290f3a37d22fdc397135915d64f089d713b63b044ea450b94122da2015c02b1825139e07180f71382239c4f144a39aea1a3224cc9c5140a381460989e704862c34528446f86820a745ef427584ea08e2214c54d12f5108e0d981af00fe0e921b9ceaf0112359209fc3e5027d0b1e7a383e317950a1e1e38d630dc21cac12b832105d2330c13fc51d1ed907c619a8df7165907be07e824106c50786406898b047a303a09fc3dd143d047619e884081170de41bd826d04d6313a000c0010fb207c2000c08b1566022c0f78a1d03c228ec0f8811d000204fc2e5828713ba03bc6e481290faa2b542a382c683df022c559808b03e2047400085cb06ce07ba0f0c08b000207c408e81e1156612942e5827f15f215847378eba85231df43474287800204742e581f1011607bc0d48b7e83c3022c559808b15ce07c408e898f0002172c0f785470fb2038c3ea83c70e0e39b42b0857d1dee122c6d68367143a0a441b18893162e1a3c334866b03c21e3a08ec11d161a07c208ec08b159207c4000813f023a28ec2148797127e151c14389dd17b628741488ed5123e291c56a8b070b7e22dc333865d03ba18c42388e6d08450a1e0458a3b027e0514231839f027e07ac04580010f2e24fc2a381f108523df43ec83c707ee387419d813d050e374c56a82c7084611c445989570fca1cf47b242c7980239b209ec5a10b7e2dac0948ad4823b022c56481f1156a2a14000813f0fbe118c163813d070e2874026837301ee3b5432485470522304c4468895160e255c59788b7023a199c32e81dd0c3611c418484230dda39b43b486310e7a2b543f285a70a15047609f808b15920e1c50e804d08c61f7c0f883731daa00042a3829118262c1c45b8893162e225442880f7027a0b1c57381eb08e211bc56a87b1023a2bb433584a3029e047c2a38423093239b4396871d00c618c466944a38cd6013c24cc4230e0e1bb4646446f827e169c25142878a8e0a1a211c309065d0a1e30d865c827b022c56481f1000204fc3ef8463070e287402683730a8e0a4409e8ed5182504f609f8001011607c456482c7083a108c70e8387143a013423187df06e603dc2a3829106960a1c4ee87e103d62b9c4c788951126214458b84990b4e2b5408e846f15da047c09e866b029e013c376831909de1dac24587070d1d126644a8b2f10a2223447a82911592287407b804d1b761f0c027811f08de2b545d18e15091612e4273446f8f6204741c2828904f20a1468d42c781162b2457381f1156a26345428001098e04fc3ef85a10ff22b7c2a385bf15aa324c2a982c7070e287414880f71daa304c446889511262c1c40488f510a22cbc09888b71de6308447f8499094627742858e0513fa15d40ee846f1aa6186c2c581230bf6387419a8ea9075a17bc6ba45fb93e21c1c73682d500da371a2bacc4302a211c4093842a8947154c09f8c13112a2cbc61084991de603dc47f8b07116e214404581f1156a263400084c703d636ec3e185ff08e2048c0938d751d5238745d3842b815a0c2c41442c781162b2400087f915be16fc56a85530fbe324c2a385a103e204fc233846d0fc20e1c50e829101ee304c621888d112a013c47a8b2f1c2a308425c848b0dda13a2148ca1d15ce090c430428787fa27c476e8e6c84cb172c2a382651cb509fe2e5878915f109961898af9098a158c1328c0683e3022c3c9411d897e362c369827f09ca13b448984a30061022e00086ef10de0004045811d0855022e0f887d91d3e000421585d1098a022c78282c71711022e21580010ba2131437781f10fbe151c6f98b8f1b1a13943c187870f0a011c031828705220a3424f876b0ed21bec3ac873b060208e462b808a885710ac0f887d889ef03bc588442b8fee10aa206cef70afa127c78b41f18002384427b81f1000204fc1c783970aea18b420687f90bf518460b881968bf72b3c51a8adb085204a42fd8a29129110362e886ef081917ee1e38a471622090c07789f7081e275a2bac7df08c6321c2fd87df0c4d13de0f88e9e895b285c3fd8a1e88571f7c565877309ed103608e84a50f6e131427582c7851a1b8a0f8c1f1161a00042eb81f119e61bbc6cd87b7098a1e141638b65081a06a46c9440d800204fc0a284630817151c6c68b9a858f175c67986ef1b3613142ba41f180020b1c1c7813f03e2175c1e387f7147a10a45b08b8902521e1470b8a5c858f20640f8c0010bae04fc0a2846303e2151c65e8df316fe36343c28b9b03522d920f8c397142613dc3cb8f3e800312b43ec8e7310b612b400086b5156616dc3ba4001878e04fc42d8001143a013454f8ab5131a12b43ef8463159217ec2d980f703e2387421187c5066a34dc446889511262c1c4048b2f162e22dc1d683ab058e27f420789dd03d6059c634847100ae0b261758886858f38743248a1d15922a7c55a8a850f960afc15084110316097c07b85b30486124471285770ef6155434787130c3107c642d84ad0002287456483c7153e2ad44c68a85027e))) (q (q (ReplayFast.packedGroup 6 0x3ae476587ef0b8a18f439e87490e9a2a846ac8aef13e339fc02b8509102e2054463c8c709cd279e7cb888d11ea2c74199802519e10e260228af2833f1a043c7418d833e0e2450e819f07123cfc0cf8389031a27163cf8a1c92f702b4414418d831a067c1c4841d083e281409485a70fe2186c49e88fd104a1f0c7c8495b8e3a1f52473c7491646344a1c4c387072e0e22380c50711cd0e2651d841f1ef5067e0228a1f031a2bcc1c48001004a011451e8045083e295c1a281290b4e161c20e856d0fe2186c49e88fd104a1f0c4ef83f5046e1c046d7418d833e107c0c68a1514660e2456a48ab9cf62c8c78e418d9156067c0c6841d083e280c4b787a913a21fc43f7863d0e9233ec50e85450e5a026c4b7811c927f15542b848e780323a6a455c045143e067c20f8a3d07122bca437cad717722b8221dc6070331067e20e8045033e1ea421d87f10fde18f432187510e920e5c50f896f19f60294179c72d05e510ee70e8045143a3de4579419f95ae28547bc8a4c808b10ec0008045033e28fc1c78af4833f067c00080451442013423180f70aa6169c40c87fb0f9631c455e8995084a0ccc7cb812918ee223444a85fd11ea214449e81510c5e07d453e443b808a000456c8001008a2bd400080450ff6355c571404588760114430c38f0ea50c9e2a283271d191db63fd8a168d530084414443b808a0e3c35480450f5610743f8861b009a03dc23683df10c2169c2a98df5023e206442d87ef1cf619241b58001131e1e4c3a68749014e153457689370876108470e834b0f5e0a24142876b0e6217fc0c5823288772ad421d876d066a17f463b4861871e1ad2292c5270a4911f6026847d1a463d4242dc5a70b0e35c46878d209033070c0df437f83720dfa3b6c4fd09f62ad44c6804d0a3e10ec3dd867103e117fe3d587ef0e921d443f8863b177239ec2b68145131e24dc4ee879315f6150404085ff150d1aa6022819f0c330e3c50e456b943a39ec4b78bb90fe21fbc3c98a150c361d343a485a71436131467d87990ad6270407886131c0212ec50685d71b1915ae50e8bb9142a25bc3c9856d031608446c98a0d0a6223dc003856b0e0e1ca461d8a188ad725bc0a2886080bf3b740084045833e10740008045079e107c5018a3b16860cd401286190aa615aa022c467033e01145a18427084a00043a98025083a15b43fd846d0fe21fbc50b89890e7a1d243a8874d06663e5c56e888d163a23d46788acf0c7a190c78c80a50a8a029c28585a10b661dc454c86e900be04740338e8f1ee1142e4c38aad102a231c7cb889510a22234490833301ee0134634815106e20484273877b0ce6376c54544e78d5e1aa426584bc85e7151408e41bf837206fc6fa40459c3a000427380450ef21db43bb87bb0f7a0bcc012850a85e7067c20e846d05e5142e0cf841d0fe21fbc73d861b0c761d242b5850b0a1233ec3b7846d01ee169c437456b97721fbc3a684c50e921fc430d8e7b140628ec30c8d13147233dc2d38541111a225447a8b2f0a623084515848b0bae1ba4272450b883a1fc430d8bb9033e1094213893f10b615ac49e88fd112e228c7cb8d6f141e142a2b5caa90ad5147e542898d156a24dc2848b68808b3874273819f083a000423682f3004a0112179ca1d14761ad4137c0f71f2e169c074c1291df5011620e8e1d1772139c0cf87f10fde186c3a684c501d201142d085b30b4e186454b893f12b503a620e87ef0e921fc431d8e7b08d60bcc2128a03147625cc689854101d2047618c8b2a81d31c1c398872913ca28dc121826f1825011620e8e1d17721fbc3a68f210fe2186c23684e7033e00040228a03145a25c44b9861901ee1e4c2a98df5014e3242022c41d17721fbc3a68f210e921fc431d861b1cf6067c21388e70f2622ac2a680a710323c8447383190dd62a0c38387d30bfa183c309851f0aa604a449e80451bea23dc07b80e901ea283c5048a1b102e047441b451f942a1dbc4ea80f70666147c1088b2918d122ae50e88ab0d69139e0cf841d000211941f283e307be28744b789c1140600945dc879304223b2c50a861b0aa6169c094879d09ce37d24adcd8d0f2521863f787490fe218ec73d87930632218454186eb126d24fe009800b002a25bc47288eb81ee24f45298b1090c31fc431d87930632218454186eb13b9239e009800b002a25bc47288ab81ee154c437c1291be921862a087ef0ea21fc431d8bb90f260c6457d8a8301022a1c2fd86eb0bc5216e05387929033255444b894b11ea24f47cb8a148fef23ac6c347c18b8213fa3dacafb16491ec604080c68a4b149470a8aa88f271fc43f7863b0f691dd61c48a3e833f067c70e818d883e0e5c0c64773810206b215ac7f10fde39ec31d82b48bff178c2fdc31919510fce1848ca8856b263c3a8874915f6029449b80811601067e0008b4b08da119c3fd8345083a067c15a83f3072e08ce4ee8adf04661ad40b285530b4e0f141d1811f025228ec3d78da51b9d0ad61a283bf02ca0e5c119c9dd15be03c430986b503322ed46c3419f883a00040c5810f057e17ea087c34507ea0ef40878103004a1fbc1b4822f1915040e1a283f5077e05cc1de8edd03162b7c4c7810305620ad400d8afb18e60292087c34507ea0efc0b983bd1baa038c087819f072e051456f8913131e2ee435a82330562) (ReplayFast.packedGroup 6 0x2f1c57d852b964a142e3f58b0488431d4c210803f0a16149e66c8ad48843149c4ee8ec10841149e01f852395aa142e50e891f147513fe50d891f1471108623185870c6e13fc0ee8ab1084202be31b858719322ee46018457015d13fe261814509fe168401f8a1d156a2a1451d8a9f15da013407b84d59f2e11f6199888d18d22c74235c05700aa022a234c1c10c5d06f63ce81bc88cf1fb43f8875108cd08ae42784d4837b1efc2d385530b0e04a419d837b1ba614d444d88a10a4e12044538b0f11b20eac1d68d710455043e1cb810f070e06f211bc7290dbe1d8a0decaf3007e000455a8a85131a277451d83f5081238744fe87bf06761fec23485530b4e374c625889b114e2c3c1d583ad05420a742f981bd046d11a63fd83a715bd108603b82d18c6e263c168410f870e043a19fc7fb15be27744c78ad50c6e2ee422c8ca3037f263c3da410f95e606fc2d38553007e00043fd8ab5150a263451d810f1c3a1efc19d8dd3189614d444d88a7161e0eb41d5822b8be606f437b822b046f18bc4808e211a7d043e3fd8adf147627744c7810f08ae11545e38afb164a153451d81290f3a263c2d385530c361fac2c588f7000e0c6458284650ece1b8436a8a9f0e0e2b9c61d8aec821f0d14094879d0ff62b7c4ee898d150a2ad42d385530b0e00fc000856d077a108414a861b1ba6162c19f88fd11ee20944518885161e0ddc23489fd046e043c08187a70fce078c0fa80e315da23fc2b8857302a609b43e880270c4d11a61a28f670db1119e3da8bc688cb1bb45824421877e0ef40b9898f0fe60c043da80a4837f2bcc3fd8adf037e0e841d3c07705e7118c4c789dd15aa18dc168cc030e920c1c22e8afb03a22ac467041bf837e3872166c5b115bd06fe03b845515e6263c4ee8ad5178e1fec56f86370f6902be3a4876e80ef2b545dc80458ea62bca01fc467000201dc0df803f03d60114510826f05e628fa022c0af0002011403b846515ed00fe03b800113c20b3438380af037e169c2a98587008a2bdc5468abd132a11945108c8701ee20643ec83fd081e296450084211a6e0cd444a889310a22cbc0988c2111fe11b42358c691bb6054401f812305a20e9c14e899c88cb3de452c841f0ee90fee19a8c76871307ac0788198837f06fc179c38f015d0b360008077008a1f5457b427981e220940ab80f103d6209418b87c3033206740548846837f000403b804515ee30fc0008077147e011457b841f14b22b647bc8a211f2e22544498b2f162e1f543838af51c221cbc3938aa314022bac712824309221d7a0c6cba9187502be03b800115e901de13c838f015e06340008279004a10741c487f10c36013407b80771a22048c09481f9028a15b42d3855308fa06fc42d8a2d0fb20f1c1668e1d084234dc19a888d112a224c63b8ddb18d2392c47a8b2f0262180c4e1858917461f5420784c90e0e0e9c4f242cd815e06340008279004a10741c487f10c36013407b80771a2204a45ee89c3088e23cc3ec889707f6304c58689e5048628da03bc279071e00040c68279071202bc179846513ce11a40fa81eb01ee154c012841d0fe2186c2d3804d037e216c1ab8a35145a270c73d82cd0fb22f742078d731c3a1f544f285090e66108469b83350e0e28dc4498005048604c403b42f384f20e3c17943a787920d5c23182bf0822062c01f897b05a20b5414e824311850bce057818d01ee154c02685a7000209e4012841d07121fc430d8df50252220c51a8e7b11cd0b361d3888280ef01dc16a40af815e0e3c13c40af88ce06341ab838904f20004012841d0fe2220c0578e1d083e28cc31e864312e61d443a480a505e635ca057c18d071209e41668001004a10743f8861b110603dc28580af146625cc5dc863d0c8628d43ec83fd1386181c626890d0ca614cc3a48d130e5a0472285c1eb0a162f7468a450b97723742057c18d084e10941c48279059a0004012841d0a5603dc1998c69009a3e5c4468b1d182e22544888b2f06b20e8420e87f10c36142c5548acf0fb20ff44ea86071a1a10ec32980af1e4d142e20e88830e9239547cb889510a203dc0a8837102420ccc634804d111a2c7460b8911165e0d6449083a10c361cf431e8e110fb20ff42858d2b0dc6181c686843b0ca63c9c29180af815e3d6a371c04d139a238c4e789f113b5142e07b833318d22b7454c80570a1514ae4418bb914a10e9e37d87d4859b05142d085b10b661b1437780a3152e1f0454c427988da119c0c68a4d04de03dc2d3804d0aa6206442d8389008a107451d87ab08d61fc43f7861b1bea047c09182791c3a108469b8335111a22544498c691bb623d45978131162e385447f8335150a2ad4026841d1caa2c345768ae70cd624e43e387c9074e2c245b484f5047e02a4496852b059a1a8c38c868a84f3263c2c387af051209e4142897d07f61b8c4e585f703a602943228e6d150525f64be87ab0fde2f043714a4d949a2b52528c749115529361c4841d0f521fc431e87ef0e9221be5918936870b0e1414482850ed50e26233804510de28f41c7838885af0efc0b983bd0552029476e8d47062a151416b8c1a90df0e240c68045083a00044f3886f0b6206347cb889510a2107402283890002279c4378c3906e204841998ddf03f22b5c597888d1242109c21280251572264407b804d1a56)) (q (ReplayFast.packedGroup 6 0x169c2938a9e827b04f456a818d8aa604a41d1413d8c262a1455a898f131a03c40f5803f0b0e2ee46018ec108ae2f1c39e8aed0632029c3cd802b074615c409288e911e62c7449088b9104a0c5c2388157033a04f4443802104da022c73584e7067a231209ec61301e215c44748b1d0f36029c5428ab5008e23b43bc8073011500ae576879b0c6e1ea401f85510efe00ac5b584c3023e04f45ce40478e0e1c447638a82805700fc2a8877f0b3e047c5b5400380561264015838f008e063400187d917ba103c70e84d91a6e223447a82cd009a14940a2856d112a2cbc7a880f710a2348458388b710120cd401f89fd15be2b540fc8ddf187234ac2a98471015a048c09388ff1d651366023818d00062f7470e8d37112a2c1c45b88510faa1f6401587ab007e263c56f8e6d13a207e461c88910aca18f4238811f0e9a1d742fc859f0986068c0d383f2808f011c0158499871e2772023c00317ba00ac0c68499112a2cbc1c780f70a0e1f543d5856d028a1b2c5d1848b1cda18cc3f6874d0eb61d7426c84c50cba011c27485e28d971f5438e8b230f56261478e88ab194618cc1088b248a0f1eac2c386370fda1f5437d8b2309b2004c00580151cce141a24cc3571a6e1262316c91f159d00ae0c6804d000600fc000862d004a1b2c4e489cf13860ccc7cb891f111a224c4ea8b1d162e38444a389cd04d200ac31389d713b611ac6ef46cb88c600fc0018001031a18b401286cb01ee01342b681450fb22f7420781470c3234dc4468895160e2c7440488f510a22cbc45b8d6f0dc63a0c2928f51161a3d4c0fc8ddf187234ac23880ad0dee154c48f8ba3024e338c4f28a37092210aa37bc03f146627d4568812502420c2c74086038c063d72371c18d0006118c1ab81748d970d5c29a462d831a000c4ee8357007e118c29181758f522f743ea8b230e3a35cc44885650c7a17e43a887f102ea117229ac7d517ba2c8c38e85351ae6080c319862d1cf515d63d48bb90c6e15d40e5862d8fda0c1c22e461986660cd451145358faa2f74591871d1ae618cc29a45758f5218dc29acb510fd9063629a818d0c3114d60c68a1d000606344e08b230aea285c3ec8f4107fa2814501833b000200940fc803f028a1f546aa871d19f618b43a6875b0d8a20bc2ff8a15163e0c2c18685348c5b22443f68a150c36374a29ac5e914060cec2d88a0912da283c0a28a1b105e19ac2ff8a150aa6312c6e985351136192c31187c7161e349c2b745ff8aca18f478a4575831a000c4e087d512de2c8c38e8cfb0c6613644e287ec89b31d443ae8afb0cc510863ce8e2883e3072c22e418d8006043e5ed862c805719242ba8b0d031a2762001c10f0006287c015833f03e228f219fcae1009a2a2455c803f1c120ccc7cb8ad71bbe22343d48b1d128e2bcc70882691542189c2358aee805700ac0f8c38f15e500ae50f8993007e051451e891f15ae372c57940038056000c430414b8f7e07c2001c10f00560e3c001803f143a013407b833f0aa6052c2d384d90a8e223444a8b07195e23d459788b70612361c23887cd03ba10843318e1d0c3607c42c48669097231ea0a5c003067e154c2c38a1d153e130426c8c8f112a1b2c57340038296131c01f8a1d009a03dc55a8a8515da17fc2a985a709b2223444a8809165e361c5d188ff0bfa1f342108e1d066a07c41d6866b0ce2236c402885d117a12740018ddb03c605ba2ffc9dd131e2b545dc8d6b0422328a0a5ca1d01ee0cfc2d38a850296078c0938efb09b1052e50e804d01ee0cfc42d85a70aa619240008ab515da2a7c25d814b09b334dc70e842188a617fa015c10f084200ac26c86d98002009401f8b430ff6285c7cb891f111a3afc58e894704d2189e42986d10e9a3a6435d44d988c6119e65e86eb0e9a012c72a812f160a09ec5e383319c7a1172015c03f005605245a187fb142e247c7088ebe8293175c020c6ef0d8900ae01f802b1686380c3fd8a99142e3ca456e8a7f155a261c07b8333123a3e5c0928121111a225458e88cf165e11ac4a38c6904d609b40fa8a8b09261362015c4c3007e00040a286490f823c8401581e303ea01045018a2712e228b44e18a2b147228cc07b85b30aa612ec0a4814b911a225447a8b2f0a62325c5d188ff0bd618bc0918493102e240c480898b10421eec49c41498b6603dc4b98001004a304c67b8d3704760cc40a384670c3618cc70a88f7161e2f847ca848b146e1b7464e869d0e521c02020c6490c4e03dc199891d1f2e247c02081490296223444a8aa914f62a5c5698b1d119e2cbc0458947092609b426cc5770c1e1e5426c86a309a500ae0a284c30f823c84324803f00021b645018a2712e2270c5158a39146603dc2d986e308e222cc45a88b711ea2bfc5878be1109a14c467b85eb005634e4481862e8dc716cc07b8a2d12e2192400083090dc6223444a86f711ea214469c85308dc725cc37586e28def12ec2a985b301ee223444a88f5124221445978531192e39fc0ab8ba311fe17ac0918057099e205c31782ef14f91b8e36284bb0b6603dc000802519ee34dc3be814708ce186c32a8e150ed223f447b88f90e7a20945f088cd0d4e133c0ab46d98c4e03dc1998f9704de223444a8aa914f62a5c5698b1d10a216cc73f815700ae022a313c649004a27044b78a15037a051c375856b08aa) (q (ReplayFast.packedGroup 6 0xa14448835f1dda1e2c33d8700804300fc13c8f210512008427f8ad280430514166856d0056000401286eb0f6e177c2638e83000603c40f5803f031a008451389711466280c51a8a371c96111c19b833911e622e444b882508e2304c0ab80ad048e3d52010ce8301e200fc19f86070042010c07881eb007e2aa453d8317142906361668003031a2c3416540219d0603c401f833f0042010e3fb8dee804300fc0f5804301e22aa450a8c4d1f2e0ccc48e88b5113622546348379024a11c41ac8b2f04d609b4056819d004234ca19fc62d142d0b2e166833f095906367418b43031a3afa13cc02b1c220b347018587000603c40f5803f072e0d3c165804d161a09e454c8a7515222a745158a9b0c0e0c5e1998c4d18d23d0c45a889b08e202b4045427981e209e45728add147230d4177cb491f2d09e602680f103d600fc18b8607189a22d4491884b08e21f0c0ab8e7f00ae0e245168a370cd630d436182ef04f223ca1c4c0f10c0e313444d8f970666251c44a8c7704d609b4597847f189e3adc5574317809a29fc55684d514690b2e0158e11072e0d3c1668e03000603c40f5803f12da283c5068a1b1406285c3cd8607161a28643358c350d8623a447988ef124222e44128317162e11c43e18157033a30ec177812500ae0b2c443434f859a380c00184ad067e1fec1a78a98867f0b3419f8a3c869f013407881eb007e184c3fd8b43189a29fc5568add0666226c2358c68859b00ac1c7802b059a168436285a70b66051437780a30f822a5a1a0c0f11cf10cbe1c7802a859b00ac1c78001059a00ac012800308c6119c6f981d5072e2c340f5803f065e0d045018a2b185e28da1a0c03f0252247c5068df914310cbe79080f114662aa453d8a15152e2b4c23e8f36859b0514231802b05120524001803f08ce32f43e082cd147a2d8448f8a1e859b3c8407881eb007e184c166855310b6063427f8d870746289c5018a2b11e6049c09183fb18ee12ec4128317066e380473f880b07110b367908a33155229ec50a8a9715a60ccc6348c4d113611aa144c397005501162a5832e80570d043d580030056011456f898f059a07ac1448e550e9a38f422c87ed0c360c643a68607131e2fb454f8b0d15ce3adc228890f0daa37ac3294289800600ac56f860701e207ac01f834f15aa0a241a78ad515da000c015804515be181c55a82cd01e207ac3ea8b0d0e0e1cbc57389fd1b0e0c2c18688f311de209418b8b170f86055c0ce8c3b024e1aa21a7c003031600ac022834104431eac3ec87d5161a1c7473685650c7a17e43f883b30442005c1a783838d0235a21a0c0030056011426c818b08c60a8e3d487d90faa39b444885650c7a1d442fc87f1076608840bf845c84671eac6518792837b1b04541402b8056000c0c581bd0fb208cc795428988e23a1445a42338f5639ec3ea872f070e11220dec03f000607ac579861301e206f456a8d8711e622e423883090b4e154c4c7802b0f5608cc3a687ef08a6328c70e854d0f7e1d9c38388ec8467000c0f58af30c2603c40de8ad51b0e23cc18b819d0b4e20940ab8021007e22e423880ad0712154c1d1812311d22a1455a898d00563cc45768233049e38743df816b11da0b2c2898833102e3582127c7ab1b4a114c555423395da06f4798800303d62bcc30980f115aa361c4798317033a169c4128157004200fc45c8471015a0e242a983a3024623a45428ab5131a14241198e1d0f7e05ac4768817059624e41a08832846706f40018af315aa154c2d383a3023e263c01587ab0c9207ac0c5845306961ebc119879305120c9a0dec02b0c6e263c4e8854d037a168432e41bd931e00ac4e8854d1772114c76087ab0c6e35dc5798003049e24dc2b282a30efe0e8c08f81bd0b3d0a8e5798e1d0f7e029c2c38613150a2ad44c6836b03d600fc151847107061c1c3e9894b12aa202413c82eb07550e0e184876b0706105a151c7bf0c2603c40f588b50546024c4a684e1833a144c3e9424f80562ee42298e1d131e2744053858700062bcc3098a85156a26341b580f103d600fc284824f0efe0d042b888f31172209418b827908e2055c0ce830b004220ca127c02b049e000a20bc59f09c2130a151c7bf0c2603c401f88b3116a22dc4048093109a0eac6c287c3161e15c467e8555108a0a8a127caf31772114c70e87bf131e27442a68ec115da11643d586371aee161c309836b01e2062c01f846319b22c9454f84c3018202e462285070a42139c2458417082a15dc12788e9197e0b92283c7070e522b9c2488d9489cf2ad407881eb007e1484593848b13fa15dc47988b904f20c2c23844d9807e28ec2918ad50b4e04a43ce8b6b06763dea24cc5750fa907565dc86370f521fb41838d771d822c8c24c81f108ba35ac0ea84c30b3e1e342b2870089332c8c3d486371aee2ee42c384570ede15942fc83b30fb106f675385988057000c01f8145147600ac3ec81bd0a462b541fb85a702521e7470e833b16d506f63d48ec11e56336426185fe827b36e4357402b95e628ec3248003007e000409e8e1d037a2b5401585b319b22a7a19ec5410e9a1b5477687f30182198a015cad51476387419d8613150a2ad407881eb007e118c35a8c031d821d44576802b08ba1e6c2b881cb11d223cc6b58b1d104a2a7c2358156827b28ec001813d0b66) (ReplayFast.packedGroup 6 0x2bc5618a7f130e1bac5c48e23153216842dd8acf098204a44478a5d1136228407380f315fe236459f81e115b6240c6478add09760b42057c003072e0d3c3ef83830666000c1608ac5167e223458e8c4b158218dc55880ae8583000c53b897f009a1f7c0128463184e2f5c5b38467152a2b042d08ac70252223c25d8a5d1136228407380f315fe23640f08dfb0b1a240c160442d8e220e9e1218e8a85e7314411e82f281a7040c0ee800308c627f451d8af315be0f8c18b846d08fe387419d87bf01a628742098e131292038c44d81af114e2d7a069caf308da11fc70e87bf14760cec0018ac903ba2dfc54f831707c62ad44c7898d0316044c1d38ae7085a034c57684d51136229c1d68165035a32dc2c185850f1237f226acc4b1d822b52069c7110f7e0cec3cd86c301a510b638887bf06762ad44c686c10daa2bb43cd80d38cd60dec44d88a7000e253442083ab075a1a243e980d30bda0a8414e848e874f000c5648af31c3a1efc51d833b03ba2dfc54f846d062e0f8c0fa81e3074e161c3ce8c4b0b5a130444d88a1191e229c46c8aed07560eb425d82a1053205942c785f3085911fe0018ac903ba118c0a28287073d10b612d86e1193a29e428f43f58b6e369a179cc5104823862168c58d0b1e0b062f8862e8057263c01584470a162f1a143c3f51c81040e08187df004a000c1cb8d6307460e241438ae1142e2b0c4c48a7f155a261c3758b891c462a642d085bb159e13041608add0e9a38f464789450fda191418c84fb0e761d92160c1290666013425d8ec901ce03cc168888f0842227c4508849111a22cc46688d902aa314423882c10b1d0b46094804d084a109c765861b0b1e23f444b882503c2055402b881c850f1f7c1c180031596284c19986eb050e0b445628b3f111a2c746258d9b15810b46375804d0fbe00940018463184e2d9c5eb8467152a16845608ac7097604a44478421113e2284424888d1166233446c815518a211c46fd82c18b1a013c11d83090c361dec149842d0fd90a1e3ef8025000610747658bb90fde39ec30d863b15821d443a4874d02522e044a08ac704220cb40408db11b26195c2d08dfb009e38e447e4103800627f451d8af315be0f8c18b81031c3a107c19d87bf050e28744a4889b163a2bfc45388b318a211fc1d5428794762bcc0018adf062e387425683e303160a1c5738af30e2228ec0018adf062e387425687bf0676107c1f18a85156a263c1d38b1f1896226c4538007129a0eac1d687d305420b042f786170a1a1a3c334866b15da1d3471e8c951df10a1e0018ac91c3a1efc51d833b083e0c5c12d82651d2a32746c482870f061e143c8869b06f612ac44d8633114e3e12143ca9f00062b2474a8a3b1c3a0cec20f83170316118c0a2844716160b44179806b09822c7c3ce8c4b0b5a323c18488a115da0a4c46c84bb1bba0a04143858c895b1efc19d841f07c61b0436a86e115da2b9c3cd866b0e220dec44d8b1d114e001c45983ab0d1611fe16084708207000c5648463028a040c1cf447d89161a3a223c98f0fde39ec3c98749065a105e79a8a8287f71bb436a86e1153e2bb4573871104862cfc1f2cb191d150f3e30d873d1b810e8e4f9838313ed0e265188a3507071bac77f435f958203a60748b10869f284c50b833f8b9a0ce637586c4865f2f4c2ce43179592047c0948ad51d8a16dc5cf41038fbe263c1fa81131046040c67a8bc7031b05dc144403f848e393a001c001007e000c231818d144230fc638418d807e0632180c6411c1d0bfe46e832685db0b346c889e2859b0f841ed89c0857b0af416687ee857b021417f82bc859b021415e830105c10b2e3198e488357029457d831f03550a260d980b9035d0a1e33c85510f1d0a1638e88b0807f0a1401f425985be37541de83bf09f20aa40b982590a5d0a1661f800284f304a45b6419f84762eba09fc35300950176372885680970b7c0bb85670c52067a01fc003078e09e46a48d63027e012c579899313be00fc1a58453199636bc16b8f88807f00fc2318a3d00ba2b840fc8a1f01ee00040128003027e277c6b18d49078e00fc2b683210dd6388c2d08b6d023e04a456b8e11050e0a143a68dd711223bb46ac428586420b7c4c984c3050a1e341a9859f125618f46a3852e850b0b7c1428bc7064e0a24282838285130c8416f8d471aca14bc6a1405d943e28f4199814908ce2d845508c5915dd012e13c800307be012c3b6403d80ba095401e42858fe20ef42c882af033d012e00183df143a0004012813f13823524025856a84f3000c1cb8af304530f941f183cf135a38720c6c0011695000e000800315ea0e3c0008003151a2af44ca803f147e0e5c510804d01ee3e5c199891d123e223444a8893160e049456c8b1d165e2c5c45b894704d2063457181f90ff6377c2388af7009e02b418482ed1c22207440a8887154621cc375846b052609c411d8b0d04522bac61684911e4a34220c6c003000200fc51f83971442247c6ab8ad881bb2b540a2811f01ba345c6fa81dd03d61dcc4ee404b92de2f1c10886eb0a5500ae4c787ed0fe21d440df8bc6804302945e38e8680070cbc166802b0006062c2b68463028a00840c682890db20b2c36888530e9a395471e85df00960c6436b87650fb22f1c726418d80420004015802500871b4442986270e9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38745768a9f098602bc2d686c11c5e09ac13684bb0cd600b4056879b068a000c56f83170fbe2b2438883e103d62a1455a898d1c52212448a894b02a20554745868901c6039402b823b09160da4403892f106e06dc081861b0172034e3c2858281731b044c780210a9a034c1d98a791aee1fb449b875b164a02e4290410389761e6c2c78dc111fa1d140e287bb03221f4a069c7ef079e1fc2057cac915aa3b142db8e56815b1e6c0018adf062e1f7c0f58a85156a263420e8425084e1ad42d684bb1c5e0db413580ad00ae055442488f5148a14ec2c740ad90762074482880d01ca156c3c08df50f7a18ba040c02b08c605141cf89dd01022bca04ac26b101902064fe83e103d61fec56f803b80062b241328a9f04b61b8464e8a3b062e263c0408aed00761e0c3c287a91d861a6c56a84ab0b5a12ec31985f902ca025470e841f06761efc1d68f01189502563198875012a2c145e387f2812b0c643cd873d0ea21d740528663017a0a4c13480770b1a1dfc3bd813d06f901de3cd88fd11f2228c466837d0efa1aba01dc003159209940408aed04b61b8464e84470076107403b4081991e3b042604077953e000c51d831715921a7c26183f515aa16b425d8421109222cc0aa8471009e0c241498ddd050100ee1a382510cf21ca44f7878e805700ec1c7803b13fa00ac5d4800315920e1c50e8b0d15ce01dc56f81f904860f6c4c787ab028a2f7470e8beb11262c1c58b88b70faa39b42b083010632020420e8459194602b404a8470815b1f54736856115ce263c04f86ed17da019c2a58aed098a19ac23e84e8813f17946d940958faa39b43ec88910c7a1d343ae8ce515da069c0d18e8b07e62a7a040ce6d131e1fbc3f88e550ea21d743ad863d15da1314052866b1d161a3c54f848b12e901de3ea898f046639b404e8633037d00ae01d8af300562b9c3fd89fd15e60e1c50e898f0f56118c56f80771c3a104c19a82b504660fec04a407795be27f45798387143a090c38880031592263c3d5834b08a601dc3f78233049e1cf43a682110a9a0cb40408db1179e2bb406385a1153e31743618e8b0976047c5228914805700ec57987fb15be0e1c231802b0826263c3d582330dc20ad404ac2110a5500ae56f87ab0dc200aa01dc18b0fbe000c057809f072e00ec4f989e512d227ac4f18bdd12360ccc3ea8e1d0e0e107c06989f9022627d4094888f1c26226c45080e301e6039c57f88a7000e2144523823f101a222c08189f703f216ac58f828502aa02b418785e9012a0bac66783a882073bfc60a848b13f5034e3e58aba8077000c057809f072e1f7c0128463187e00ec5188a0317ba1f5470e8707161a28dc089824317d6224c58b8b89145613047458a391caa1d3471e845d060604ba01dc0af013e0e5c0698bdd1c3a2c34081841f067605240fc864902261f543838bdd0fbe009423186eb17122c8c38e8bb71ae61584180818d0252223c58f827911420c24071885118160554259804f007506362608ad1152e090c12f888d11262c7458b89471d1609a4569874d025d052608987df004a118c29a8f5282070e5c5ee8b0d0676107c3ea87df004a118c0818a1703f2044c50a81290b56312c58f88a1061221440a881550dd62e24591871d01c6013c6b98c0b0ac212cc180803b801a003c01d8355052637c46ee868108ba3952089c5bb0abe38446d94103828a17340a48e6310a636cc5068a151e42286c2a88129189616b425d8ce681a7000c057809f072e1f7c0128aa514ee284c026833301a607e40818b0d158a097c4468895160e2c7442888b7111e11c4560830d1c22010c19c8a95158e168473f808a8207107c5ee8e1c81a7000c3ef802508c614d4561409f815e000c2318145159227f408180d3078e0f6c1e58a1d1c3a044c1a282871d5a027c0c6821e81a728ec5ed8a1d03ea034a12fc243148d07d650e8a3b08c6223458e8bdd02ea38746308ad4820728ec23187d917ba2f6c24c83c71c3a287456a841f111e226c57f80d3948e090c12f40af815e034c3fd8a3c81a702bc0fa80af02060e5c6b180030ff62b2c50f80d308da2ba41218a47111a2c744478ad708ff16ec19c446d943e0ccc026899115122ae40018acb1ac61f7c01281f908da2b5c09485ab189609e444d88a1163a03cc57f885111b222cc5c4815508e22a8426080570616323c57784bb0b1e188c70c823d148d11b637287df0b76388a069c04d00062b2c0a2841d083e38740698ae90486291c44688f5067216842dd8ad702520e0a069c7df004a1b9474a80d308da0d4455f867916aa340a236c92b0ac604141a9817716f627b41e28f7502850e0e20e87df004a2e2476587ef1542186c3a6858f09762bba069c9930b76034a163ca15141a286c25d84208583009471d40d38626034a0fac7fb13fd040e5ea80ae81a71ea42af857f18ae383463c84c2815f040c06981f503c607743ef8003015e387416383890fbe000c20f833b05822b845618a7f155a261c4fb87bf072e285c3758e230b762b3c447889b15fe229c179829907550b063ef800307461f7c00182c107062b2a160c7df072e0e0c19d841f0006284c1608ac5167e223458e8c4b19fe2b02057c7df000602bc168cacb07062b82057c0030fbe0e2400183971ac61f7c1d18003072e1f7c01281e303ba11b41a7804d0666) (ReplayFast.packedGroup 6 0x2a7c26080ed013e2bb43a68b05034d027e2d681290f3a12ec361809f1c5e21241348a4f02a903b62d6802b00062b24190814903d6094c094879d150a263415f86c10daa2a4c71784bb04da09ac04f884902a2055407180ed01ca015c635880d1c3a222c18783cc8077000c564822904a60c8439586e1031e3b0c01d81eb029106f634086fd09fa329c3818d06831f0c8412982610e561b8434e87651e1209443b584a50ea20a04581854e8293094c15f89dd135a102473082bd1b11011e30d858e80870dac797402b80560e3c021402b808600ac02380031592118c1c387ab0fb2112420887f10fde39543a487d5161a39b42b085f71a763af44e5404795e6052401589fd00860e1c50e87fb15be277407781eb07c2000c564898f031e172c54f84c104422bb411981bd065a158402381f504e509e62558efc837b263c119832d008e06f4139cae704860f941b1422184fa1b6a0dec98f04661eac37081f5088e18cc2fc841d08a6059470e87bf066a3374632418f93ba03bc56a898f031e15442b08233065a1534023865d0c3607d45738243044206f454f422186c6224c58b888d11ea01342d68c430b121324265869083eb153419686e11dd6105a0decd8d0dae13120c7c98f04660cb42a6865d0afa063c319849f1e0e11920c7c98f046615343d5865d0afa3bdc3198d010f1e19a42a18ae70966090c28d81bd1cb105260158043024e1f641c384491caa0882093caf3015f000c051c7530b0e02bc66c81490985027e09488f5084233bc2c74093804a2e242dd8f1081032b0c6cd80a31b85010e04080930fbe00ac001809f072e010c17689e313e627941d183390b760a1c4fa4043872e07ac3ef802500060f840218a31144e25c4516838914060ce45c48649009a03bc2d085bb161a28ac5198a3704860d8c6dd888d112a224c583805500ae24844288359162e22dc0a88123024e063c20e8471061636ac40a8837012e0cdc3378935054e21dc0e28a3904e61d3471e822d0fda191414e82c30bd218420e2c6c309763a2c76b86a6831f220c72a873d1472063633586c31c0d010e1f0804304f207d41f086eb0d8a174426085a1161a07ac3ef8025031a1e74094828712da283c5048a0d14320a8c424887f1166242c48a8def02aa038c07680e5009e015c15a847106120c2c0c78a1b0e9a2fec35d87651dda1da43f682690e0e33ec299861b06ee17a460586531142122c305819111b220d42c78b69099635e20c7c0e501da04a43ce866b0d8612ec717826904d60a4c409880d047624d440e86230b1e370447e8745038a1c2c37a818f05a50ad65048a0f12da107421284271d96395441b861b1436201c1358dec8547283409484c1163a23d415182c706ee1d3479142a38f3a10747658e550c3638dc50d418d8d8a16841f081eb142a2b445548a7b152e013419980ef04be090c446889518d22c74490885100aa015c0a882a310f2063423583090e0e32ec56942a3824a29ec5548983083a10941b888831caa313c40a873d15a619bc463428781de0ccc63341f580060d3c37581f4850b04a4764427983d6000c5098ac106720ccc07781290b42382a021c145008607562dd86c50146389a021c4630006075470883e103d61f7c0128aa514ee2a5450980430b6a013419980ef158e2c34562825f048619ac361827883ab11fc0ea8ac2813f1f7c012800313a626fc4e18b89072e0ce417689c10b4216ec02689d502522c344ec825f111a2c7447a888f083a3b2c72a861b1bca163a049c081005627f44ee81eb07c228ec0018ac908c6024c04f8a1d066603bc14282a315aa04a46f7884b15fe097c1b18ec915ce08ec54f872718a90a160778333009a07ac1f08a85156a1b0437086d50dda2b9c5768a9f04be090c33585b504f3223444a802d18d23d3458e892110a2015c264808b02a209961b88d04813f000c56487d913ba024c3248a3b156a118c0a283f705462c3470e8ad5013e131c2d581290f3a07ac1e6841f06760c2c1bd88a110a237bc0aa80ed12f6087e31181671069027e3ea82fb013d024e0f583e100062b2451d8a85131a1f2c3ef846315be1f6418b87d503aa39b456a85610c6617e40b280931c3a0fdc1d98a1d0fe60ccc077875d1d9219742e58a9e81271e740f583e1079a107c19d837b1136024c45383a9053a0b0c3fe819712c203b470f4081810200ac001821f03f209945658a3d13be0e5c19c8a1f0b4216ec02680ef15ae09e40948def1a1e0e0a132c02b01021fec10fc7df00060e8c16880030fbe02e41c483e30dd60e5c1a781f581de2c4444a885103d6000c0a2821f08c607d423381030671087e09481510b420ce20fac7df004a06fc5c48df3158506fe26181bf1586389c56741bf8fbe3bfc3e08ac081731bac05c4103958616ec56740b993a63bfc4eb408188c605141cf8af301022b9c4fe802b0ff6277451d80031592263c231814515be02e40818aed0e9a2c140a481a7178613020d3c74d0f4e395435d8bc71bba0cc20a4c74d0f4e263c31b88911aee0cf449b410393ba02e456f80031592118c0a2869f02062a7c2e58cd9027b131420541038cd61a7c0018adf062e1c441f081eb098e1b0c261802d015e02b43618e2f04d212ec2d6879b1c522124459891502aa11c4745804f196902e60018adf062e07ac25686d50dda)) (q (ReplayFast.packedGroup 6 0x36c43db80e18966317a04bc03711f6041406e80b914de0384538841b04ae0b6c16e8a6b0172281c07180dd078e08ec1b1888d1242040402686eb012e1fd453487650ed6151c6148d9b0e7a297c536818d14cd038606e80e105ba1f52070c0b9006e2c3413340dd94de0e7437580b9140e0384535804d01c608ec4d1809701ba29a42e68d9b18520e3c65e8a6714da28941468129175e2e3c4468a5f163a23d42d684bb0d86223c2c787e3148903760708a6b012e1fd406e40ed812e268c05c8a07006e08ec47d8117044608bc37580e3071e28945d7888d112a2c7447a885101da3ac453340ed86660134071897714c2296c2d586210252223c2c5844f06fa05440a9841d05ea10dc2ad8a4103ee069440e8b89101a015452f409793461bac05c8a07009a00dc071823b12ee298453980251dfe0ce41c78093171229a42d08a2514ce297c1998baf0252223444a8893163a24844288b17111e0df46f78151083a0bd41bf89c703ee395404b810514da24cc47d866b038a09244f440e18172281c01b80e304761b8412b824d13d223ec06b8101020a268c4e383e706c6223444a8b1d10a229bc0708eff071e024c5348a251bde299a070c7d714e21fd4534838f0b9a366c5b38a2514ce04a4447844f083a259c52040dd8fb229c205fc4fb0a0a1cea05cc107049502b608288fa8147041406e409f8dc23da2047c5530b4e0ccc07b826f123e2d3c63b81b90156184c0fe403d83822522015c7290ed500760158917003900ee3ef8770803b00ec1c780e1017e02b4015803b007a038402e80a30fbe00945c48bb709820ce419086eb08c6007416786191c3a0afc20f80b90316023c4c98ae115ae2ba455081f9111e226c57f835b0476027c57780999caa2c2c0d3408f883e013400187bf0ff6040c53f898715b604a44478e131136228407980e715fe229c46c808f06b60eb40f1823f0131038601d833f0079007600e803d007603b42e685a1014602e405fcb43147902e6056803b0fbe000c07080ef13be1fec05c405d86421bac12b8ee90e56373433c876b1dde02fc04e828100b9038668a84631dc603a475f8ad6803b00f405680a300560b7c01d80ed0b9a03841fc8321003a049e12a80850a5e349473e871f00210076056802b007600f407685cd028a118c05182df01c2037400e87fb125503761fc80dc803b17341fc8463028a00740428e7d04aa0c8469288630a5d03860708d4481db0ce401d40e1822207e4071810511ca24ac48381290b560f7c041401d87f20b7c6a2801d01bb0d4c07040a38076028c01e40af8e46326a056c03b1f3600ec01e833f072e1db2051c145008502061a98f76808716ec7088f10807b010c04080e300062b2c53b897f007600ac15f8463028a28c40578ac10e6a04a4051813b1cee03cc073833313a600f470e87bf083e223c44d88a115fe229c46c8a4707560eb4112808f03c6053404cc0ad199d023e20f888f11362bfc52383330f7e229c1d58225101a21ec4038889075a2c7c17582a5061e13cc0478cce807b000c56580a308c604ec3ef802507f2000c56080dd111e226c3fd8aff1586291c11d803d08aa115c0d58099170100f601e87f081bb0fe416f841d1d96375449d8085007a39f466b8644807b0b7c1fc8dd51276095404283111cf618ec01e8b80815f000c565803b028a161c23187fb15861bac2338cd9037d00f60428255063e2a0401e8a8f0a36250a040c0810087000c021803a8103000c231803b1596028c09d8a3101022b0405781f90b560d7a057c02b0076000c56580a31462118c09d8081158204a47098e1d1622223458e888f083a225442887df004a2b0c76587ef0c7602bc1af814f0b4216b40278a950e9a3e0a057c00303ba07ac4e983f905be375449d8255010a0c445c0831f0851020601d8003028a1fec04040a380060e5c50940839df62c4201dc02b122e2bcc06e87fb15be000c015803b070e287405781eb01de028c0c583df156a263c4c682bf0466020c05384531c3a1efc19a8b2d111a2c1c40488b707560eb4238816705910376001802b00762bcc1c38a1d015e07ac07780a3031610743fd8adf01071eac73d832115e60e1c4c784630fde08cc06e87490ea2105449b8731010503761a587ab0fde1d3426287f10c362b541c38a1d07be01340018ac9131e118c0a280ed046618ec1278a9f0a9a1cc42d68385023e03743bf8ec8815f00ac01d8003159205144ee80af0ea60c844c78127046608442a68b25194e1fac3198cb3126d049e3d58e7b024e263c3f787f1046604f43a4863b06de24dc68b834d05fd04f63d587ef0ea21fc4190823315f6153473d863b00fe06b40638c190312037c62e412788a6263c1a583f911be1cc412c403b8056245c231814500760e7a076c98f027a1bb42a385cb065d02b62fa85f30b1500ee0158a3b024e2b5457980031592118c0a28253045200ec57380ed0f0e1e9c7308aed098a27740568a9f0ea604f62e5840a815b07ac3358129150a263401582bf0b5a12ec3618e2f04da09ac09e81490ff602b20a4c5ad03d604a43ce8e29109222cc0a8815508e2039402b8e51061d04f624a8055045503b6579802b00762b9c09387530056000c56483210292062c231814501da151c2e58caf027903b6015800315920c840a481eb04a62b5451d898f08c6) (ReplayFast.packedGroup 6 0x29cc374803b14c202b46128a6b1e96154c2d38333169e09bc48f8005015606e421a8828815b21a43d284ed144a013c5a740978072297c2a38a670dd200ec0718b89020632f43d284ed144a013c09483330cce0774637404b808629cc533803914be00ec0718a41012e012c5328b890f4a2894094843314b9025e61f82ce80970cd42a385a70aa6353c44a8b2f0cce30840ee848b18d2013c0f540438072297c37486c5007700e452f86e9003e038c2d085d10bba175c2e28a651346299c1cb8a070236046400b80db01b2035c01d861b008623a447a893d1e95010e503818f14ca013453486ff14e238146f887d5161a2f744f481bf178a1bf45208381027612e444688f51c2900ee0c7879f14ca29a46bb803b0dfe29c459185f919f100ee3cf88e911e62c7444b803b14822cb46a78c3f14e100ee3f8841d08a6253a01cc03914d2131c0218a6b0dba012c01d8a73012e2dc43db8a6d09861e941cb80ad140d025e04b857b024e3ce201dc097003e038c01d85d50af606244d18b6f01ba281c47d8a11020a307c0d4404b808629ac01c804b1bc2057c01d404b871e289401c8a6914ca16bc0218a6b098e007c07189a3072e0174503811b1422063c06d80d5162238243cf803b112a2c1c5338b2f12a2012c2cf882f17fe0a0c313404b94ca190c31e804b14e2340c3ea404b92f20c6436e86050aee314c24587d30e0e047434b87650cee1d4467c85450149010e1c78115144a1a0c01c84c7003e038c4bc83570666010c53684c30cd61b0c056879f031a299c1ce8e2714ca046c08c8491002e036c06c80d50b3e190c18c804b03c608ec12189e9037a37c2025c79f078e30fc167804b1421063636186eb009a00e453485a9097606340a481ab13450636071888d11d22c447ca810314c9052609488f50842291429f858e815b0134512803914d2131c0718a731bc2063c71389a30206299c5db8b11097604a444688f50291010e0718039144a29a4263801f073a268c021818f0206214c58885bb112a299c26088511bde2fbc05689c68087131c02184c1031a164c429418d8e9a1e843f640438e9a00e41ce87a10dd6289426380e312f22fec63a8e55034e04bc20e832d04d23bb44a38cf91136224457f85df02062c4201cc39d072e131c00f8039008612d4503811b0232036c06c80d7031a0f1c61f82cf14222e1c6b282cb1dba39241e181d905520e3c22f418d8086299401c8a6b140e038c6ab8a670e823d2a021c38f0085040e00f8c3f059e3b8c50881051e91010e01c8a6b185229b436185cd197a025c4d184c7003e038c5128e271e1a299c71786eb072e0ce41348eff0f6e281c3c28db302060c8402141039d4a0a4a01cc0e30dba2f5c533803914ca173404b8b0d18523bfc5b38a6d1cca1e0c3d28b35144a0454021c4bb1e062c444468c7f11ea16b40948e290fc2163a01ccbd714ce32f436e864901c625dc530856d0aa616941cb839d071e281c6ce89a302322894094818b066600bc5a78b1101d2247c02b888d10322c746ae8cb8805f0f1c61f8f030f9e0b3a00fc037005e00e40218a69020607ac52f801f14d61b7434d80dd0f0619d45b38a6d0bb617344d18a6517ae299c1cb838f140e28947818f9714a6354200fc01f022b0e5c503401f808629a40818033006e25e400f83c71e060b3c771818d1a4a0c4438f801102f63e2a00fc10314e200bc01c804314d207ac52f801f01c604545328111021a30a44e389a314da19ac36186eb185229b42e6804d12ee298452d8eff0f6e366c3dc87a514ce289409485ad01d212ec717833314ba07a413587811a96156c40341eb8bae07d208acf4b008629a407186eb0e82366c5334103808629a401c802f006e038c0938397140e30fc1c78a250666040c532811510a629b433581eb03ea297c24886c303c507d63748dbc83d7281c12189e91c0a0e7408c41e391320d8208ac5d70b82297c3a08a66820717343ea8b130ac23bda021c3970c92010c37581aa808704545388a070c92268c021811114ca063c08181be838b186c70a41bf8fbe29c45038c3f144a05d44f38a66835737840af86c48087281c61f80e3071e28940218b4d1621010e51289a301c6271c08c8def0086299a093ca6b178a1b7434e411581c61f2c0938a65022a04440868a07138e3b8c4d1838f144a2c4444a88511bde1fd40498a6683531b7434d87830f6e16842dd8a6701d23d2a093c39701c6049c37589e90f9600e401b8a071e060694535871104860d8c3028895160e2cbc4a887d30eee0e746c189a2834b181434e838f0e0e0e7451289a31622378c583877719b5049e01c8033005e00dc0718397140e03741c7839d0dd619242b6818f0f3e268c5128a6b057e18145c9829304d2049c6be8c2d14ce384452f418f9d9a29ca093c269144a1f2c00788e911e62c7444b89471f2e10741e382cf06220a043fa891914e5037636e8cc281470b7c1fc80a301ba049c47d418d857e2e4c2974189812e0454083857b16de23ea0a6c54b0ed10526310858e827b0e3c021413b866a090c1e8835a82070e3c53740ed8fde1fb4448841d08a6186c53389a11449037616f80a3022223ea05cc001159a000c4de4097851e29bc04b824d002e037405c8037073a045c0d480ed14d2173408140ed812e0e7400b824d01da29aa081ca691b26))) (q (q (ReplayFast.packedGroup 6 0x1b2408c40158da20462009c001003a2302005c00b132e00040d289788017263c00a800b0026069447d801d073a25920efc33307ba32aa0dfc71b0ec506f61958cc083730c7423c41b78bfa24fa0d5c3d31e6d064e0c9815483531ea42ff41a781e637620d2c39b131d01960328162831f02ac26b418d807e23520c4c3f10fb105d619a83d506b5046608c8a6d07362bb20aec55f0b7a15fa08ccaed00022bc41ce811882b31b7c5e44149824a077c0a8413f80a6204209ec583130212ca09ac70709161a42093c0851dbd046600e89b6822b07b47b04103803e29ba07ac5650b2a2fe431e8de081bb00d428e84b681af013419a87c5127103562b381350b35028e3e283ad17be059c0b48cea800f001c4208ecf0133156c2ac8d35091e3b4204bc15901aa36fa047c79f171101de30c835a80bb129c24f8f12809705743738f0f180a0934242404782523332021c269128d00ee58c813a8073000c0a2801d159a2b6409e8af4805f1efc49c401f872e2e0c375838f140e268c00f8a250f6600bc52f803b1be617445338a6914ca03dc704864d01ae30fc5d7832114e208ec01c8cdf1af900be5c186eb003e1ecc2d08397140e01341c78a25134625dc5308a5b098e025c53384c10252028c538804314d600bc0258a6900ba27a43fa8a73191e29b425d80771482023c20e842f08620264023888c813304a402682f3022a2124023c8f5008e1fc2047c7bf02520ccc026894914ba108444d88a101de039c079888d114e23640f083ad0b1e187442c862302dd01de6478a6d097604a4026897714c2296c1d0809901ce03cc03b894908422284446894b11b231442c7858d0c3a08f43bb881316823a8a03bca5b14c225dc09483a1013203cc0738c8f14da12ec026841d011e1fbc3f8873d0c36163c47e8077112e20941358c5103c20454403823b083a04a44bc897714c2352c5398c8f0fde1fc4536873d0c3612ec2c788fd00ee2094134826d02aa207402781b706320a4a047c41d02520ccc026897714c2296c0f281f7011e0bcc21a82f514e60df464788a10fe229b446c861b1c6d0266199804d01062c4452e81e503ee023e44687f5163a3574456404b82520ccc2d0804d12ee298432485cd14ca03dc0418b1114ba2d3c04780ab037222344368b1d1aba20ea017c02f1dc5010e1cb8a070146131c04b84c114ce2e0c375801f0b420e3c51289a301ba026402186490b9a29940258740808729c44d18a670252131c2d08a690bbe040c07a8042813329c4512812914820b3c04c88f114b903d607a8e888207271c77181ed010502660268a2512f2290404c8b2d14da223425d86c3029103761cb8a07014629c45c189a3071e289404b8a670252131c26083330dd6007c2d0804d12f225dc5308a5b01ee03bc07380f314ca271c2e68a6901ba29cc07a804314820b3c3df81031136228457f88a710a223641ad823f101a04546c083ad013229b425d858f0c3a188c667411580ae07dc0aa410382520ccc026897714c2296c447837d083a395453684bb0d8609ac29b8be681eb0ccc1218b3f0e2222344498b1d162e223c745841d1caa29b206ec6eb003e268c07b8a650b9a3a42051cb8313460e3c512809714ce04a4375801f0b420e5c5038c3f01ba29cc07a8a650b9a29a45868a6b014603bc4e38bdd1c0a29044f4813b1452113a051c08314ba07b421980a281eb299c4d180f70e823d7a04bcb830dd6007c1c78a2513460e5c50385bb0b822994534818f012e30fc7cb8895165e3d7c75b8175138d025e5c186eb003e16ec1cb8a070b82063c3ef89a314ca03dc534838f144a0ccc2d0897714c2296c5388605012e29ac02e89e91e06378c7cb8c4d1e7a1ddc3bd8555111a2254583889b165e25442bb80ad0fa6122c28787070e1a2d040d2885f161222bc11d8a6d04d608b414b839319da251c0928438812f2e0c375801f0b8229a42dd8a6514e218141cb8a07134603dc0c7838f144a0ccc3d98683185a23a447988ef163a23d444b8b17165a3e5c5d78b3f14820f1c5088ee304762e4c692809705be29b409f8c3b11f61c1c297404b9cea012a076c0ef1bdd0376533838f0f3e0134512833301ba22345868a6b167a245c4f440dd825216b458e88f5189610743f88e550c3638dc53640db8b26130201dc6e90b8a00ea06bca111c1102b607a8ce881473d8c520403b873a007e00f803b0f6e1e143cf8397140e15fc0c740978e9a375c0768cf880970ccc02684910b6603dc4bb8a610aa63e540948d9911d223cc02b8b1d104a223c1be815106fe0bd465c403b8c9200ec52f89a3003e25dc5308d9b10a61edc5338a6d0f0a1e942d68a2502520e5c50383330afe299407b8d511b1e23f41368897104a228c588815302a2223c61f8e7500ae06e465c403b803e012c1c78a65134600ec2d38e1114cd00ee01d8397144a281c53289a301ee151c65e8d9b09da1394533804f091604a42a98d988077045400f803b00973b4c5c4404393d22e4c051403b8d8a063a01cc5b101ee04a46cb86fe803f045463f803914be384401c8a5f01c6299c0218a73003e29a40c785ab1712040c3d28a250252020c52e81ed0866271c5208bdd1e71007e0a28357007600e452f801f12f2151c02580970236046406c80d7015a0f1c3338211074902b6533809714ca00e452f85470086) (ReplayFast.packedGroup 6 0x4660d282190a42081c24f80a504fa09ec1168119098105f61a983f502fa029224bc4970b890c8e191807d05d119161c283f48967013463143898dd2388a089ce0514022f745ed8a21161a2bac1218a5907a2044c5cb8a7282272f6c5108a59066a2c341c48acd15ea044c1c7839d15b228fc03b89bd083e3b621c4c003188226f2083c6e7176500360068017020e0e242c1845f096518ee376849f09dd18e63f881f109f118de3a48d770912184231ac211014918ce24184168c63081c24c83ce8c5b1bb45e94629814e022a313c16902d61712311c4c10449188611182ec8c3b00744d746178986139a308c3150ecd17fe1cb8ac88bf7081c10c80a48beb135c27345f18dda1d922ccc49f09d90c7608f8371063a16622f3cb19085917963df8b328a571bb429545e18f5211fc3f845df80ce0a4a2edc4890fd60c643b445d987d603a2144c17b0511148610c82070a41175e64e87da8bab158457c40e582d203940cc41bf84ce06fa20bc253082d0cc6128855f0661173e24d88bf0ad517362328e2286bb20342b3426f809a0cd41ae888d163a356c3268c4b04de2d3c2178571815616a2223c5530b4a15c20c6c447031902662238098800f111c00340a3888e028a215c4470855172e2238b408b8b111c58444a3888e128a045c4470115123e223848e8b87111c74045c1888e1bca2dfc447115916de2238d808b53111c65c45a7888e2da22cec44712b116562238d6c89eb111c27a4593888e20122c8c447101d15f622388208af7111c46d4579888e20ea2bac447106d15ae22388d48acf111c40e454f888e205a2a6c44711c1152622388288a8f210c564454588fa136208bc18b022d111e2238ab48a87127c2724541893e139a29fc55f1b6914ee23e84e6868b12b41a2424b849607dc5e4433185020cc229bc4f30186139a29ac7a908fe35da206c95b081914be273849f0e4e1d746d987850fd914ae24f876a8453096413b82288a4f13b427585170021149623f87ec8a47139c26c81cd04321486052809104fa1da228fc4bf042e1362045c79b011514762198e5c88370fac20d427989f609e20a5c04d0295103622f840c8727026c1c940d58b8e035211bc53d046d097e1ed825e8a371b8433245138c92179a287c6490bc1143632485e48a1719242ef45078c92153a10ec6490439140e324864689ff192432243cf8cbe0f3a27cc663079d13ce33083ce89cf19741e744d98cce0f3a10ac215079d086610c83ce8407080c1e74205840a0f3a103c207079d135e31883ce842f085c1e744d58b6e0f3a262c5c3079d130e2df83ce897f17641e744b78caa0f3a25ac65b079d12b62a683ce895319641e744a78a920f3a24fc547079d126631c83ce891318ec1e744878c6a0f3a241c633079d11fe31b83ce88fb15041e7420d841a0f3a108c211079d11b62e783ce88d7176c1e744678b820f3a232c5cd079d084e10983ce88bf172c1e7422984a20a0411444498b56112222cc5d7079d111e1ce89ab0736111a224c1290b1d111e5308001003a2af2222c3e7167906360c68716867312942e98338884b12447a643cf879e1094534433f84a20a04706428985120cfc0d7400980121d121e7c3cf15bd065e036819688731b9c254402f867600ba17bc2f70e890ace15980a4883703ec3098c7686ef19e41bb43cf88360f3a214c4a51b5215e42c1442587362b7a211c1f70f1d106e000801d15c5035614080d4882f088c3f64415849e08b2141c5b90505104e0fc82670e09102e127832b0e3a099c3b2404b8ba6012a138c501089e09c40908d3c8813088c12783fb8fde1fb43b2873903b20d3417c834f08b90fd619e83be87e70f9c6ff43e5883a047c4a44043883a010a1f1c0a701490f3e1ce89b2879b0f4c1b043cb806e045a13ac351056209d21d4c01705560b7c3a1405d8abe09443c7400b80160172025c00b00950b5e00582d68043002c01043a58016108a08ec00b02390e8e0058c568727002c2fd43898016357a1c3c00b19610c660058318870b002c4d343838016311a1c0c00b09050dde005848886db002c281436b80162eb21b4c00b090d0d8e0058a0a86bf002c22240c1801603021a7c00b19450d360058bc6868b002c440431580160c5219fc00b07490cf6005881a8673002c5be40a580160292048c00b0121028e1eb80a2866f09dc11643318b7216520a7c04f029d0cbe376854b12e90c7e07783eb16210c7630d87e4862f1d4422587f28623184c07d83eb06120d8444a8b07165e2544187cc530fa50c263bc877f11d904665ae811885ff3ad408c42fb8d3e1bf2179c6cf02310bb657e811885d7375c08c416d82da046216ec6bf02310b6e6f4811885a3373408c42cb8d3e20ba164cc2b02310b1e72381188587308c08c42bd9caa0462097c12f02310ad671e8118854f251408c42a390a6046214eccaf02310a5e5fa8118850f301c08c42839776046213dc27b023109de13b8118850312fc08c427d8e9e0462139c7570231099e3a3811884c31ac408c42598cfa0462129c7a7023109463d68118849f1b5408c424b8d9a0462124c6d3023108ce34f8930845f1a7c140422d8d760462115c6b9023108a635e8118844b1adc08c42238e9a0462110c6b3023107e633d811883ef19d408c41f58d3e13120f5c69f0eb1079634f84c2834b)) (q (ReplayFast.packedGroup 6 0x32c12e824d0ef21eec3de801306b603244468895163a23d459785310c3600f476585eb0c5e251c07e852d1201032e3ef839b003e0e5c354801d0e66016437580eb0476032c0a383df0b4a154c2b6804d0f3e0dcc1c7828b04ba093414686cd00260ccc36a8a4706a6266444688f5127214c4334861b0f1e35dc3f687f10ad21d441a68701040612b43d840cb87be1efc06540eb9c4611ac28c89ba819716942a984bb009a38fc5f584810ce619c44468895101223d45978531192e07042f580fb0196207c2f980ea80b31e7c33586c300b2176c6854059803a1e7c12386c3092219ac2d284bb07da1ad4290851111922f8c02c84d08e670e744b143898fbe0e22154c0fb055119fe2d585d981de17622aec5050c69006e00d855c855b19fc15687048d9b28945188003133d0dce1b98ac48abb00640088013802624921f6c5530cd6124435a8f4486e71b34535428985120dca192c3ed0ab90afe192855c806700cc2ae42b7857e0ada308c6110ab914e629c855c86470c8c2ae437386e61572398cbc10ab91886310855c87530ea42ae472f998e1572175c2eb0ab90bb6176855c837306e42ae4127824e157205fc2bf017d027e04f855c85af0b5c2ae40af815e157228dc51b0ab90e961d2855c85a30b442ae42df85be1572395cc890ab91c8e66a855c83070afc0c1471f9c66157238dc2bf1b9d1c666cf855c87070e0c2ae471797321572381c2bf19150c5618a855c8dff33242ae46fd99061572028c0510ab91bde5d0855c80ff01fc2ae407d80fa1572157c2af0ab90ab6156855c8deb0afc39d4085810a1572155c2ab0ab9103e207855c811b0afc04642b9857e0ae215dc2bf05750b96172855c85cf0b9c2ae408981121572379c7370ab90b8e171855c85d30ba42ae4419857e1062377c71f0ab91a1e398855c8cef1cbc2ae425584aa1572131c2630ab90c86190855c8807100c2ae43f987f21572292c7a90a49114620e862906790f3626284f285531efc309857711e6114444b895105520f32075c0eb19a10aa6154868717150aa6228895111d208fc123804d0f7e0cd45c589390e121c3c33b41c38552157201ec1c300790b86170855c86731e2452183388dcb08142a246e392ba1f92206c55f08191b7600089a28db70e3c4dc46b99c0a2c34650855c88b3135c279438988b20e22290c66b0db5146601289bd00022e52204c49f04921482012cb0d136a1f54396871d107e120c20b866b0e0e10243ef851909ce26e401284590d7211944d489b1135e1b0c36dcc3b0bb71ad448a45198e5a1c7441f84830fbe1d743f68025137110264dc87df004a1f54396871d0eb620fc24187ec854f105c12782530bb611fc24184090a32127c153883e8db3117c57c46d78e56157236ac3330aa6106c58689ba8d77127c35d41f188fe07c21f6c6e111a506062208180864b0c941f684788a3f127c28f46d38f720cec21983d9089e3c041d646458f721c443e9403387da084c0bd81b1006601fc32246d1858e099c12884c10459121600d801100321212367c3e71c95030624f84bf0ed2030426c46cd800626d22e8c4c70b921744365c9b100062b02364c0ed01de3bd235fc79b1c611af619a83d31c95095e12b855c831f0c9c50e40b38166063a35dc205079d17d619d843317bd103624f85f508191ae63d184670f6d1ade661855c8d5b1e6c58e89210d5a1aac39e8d4d1cd51ad63cc84bb11ea24846d085308d531aa45c846b3864a1572358c34f0fe11aa61cd801d140d1a7e2d6858a8c6f0fb42ae45398e3e18da193c39b140e0004510801d17210bf6193855c85f31d443b482f90fdd0ade64582b705fa08aa202c4050ab9016629c882d00b11a4e26a8b5283f71c2c389857c83cf079c0fd85748cef155c2aa85c48c6b1d2433b8d7687f70ad412982230eca02441fd4203840618d2103c49f040d03160628506820f093408346818fb2101c08145b58b6a26e22c2c5830d021612344c13314751a062af850c8a93152421a808a89ff10fc1df41d38bee074c27f45f1972617c233ec77b0131150e22f85428bab157c26a857e8937117c2ea4427884e0dea014c49b0052009c0ab467b96b60d8a33bc7ef03b213fa33ac7bb0f7a15aa1c3c60f1a810d9e1278768868712b427c4317862e17ec27c42fb89aa2fc209ec3430f561e3c3ec87d5027a0e1c17d86930b0504f6007867906ce04f2114c2490451041e33c81068cdf15846d9455d93fa0e6c1ce89e91336000400e8a0081a30344094855c814701cc038833b01450e4e2a583928ccf13545b1418d8e121c3c0c64665839e17e2331c9b90cbf197c5374661912a224c5978b171cbd04ce1c689b90266197e000801d15e9166637685988cbb120c27c45eb91fe17ac32dc57d1c69166603484bf0b310f3619a83cc8b932dd42e48a9e814711bc0514659848a2b22214c6e708510a9e26082a6840b085410280a486d3158c1b441f18f5213142f087ed0a6e07c42794411857e1042183c7ed0fe207c61a7834d060e07c2253c4a709b104d609a87d48caf0c3418585668cab0f7427b464989f213cc24f85e28c8f117c2dfc49f09b115c629084f8830306041e044b18ab604ac2c54033835e00cc0d8443984ba10e20a8c1510ae2054a17ac37105ea03bc588889510a205240a98083015616fa103c47d0961) (ReplayFast.packedGroup 6 0x130209ec88d101217d204ec32b0a55021e0098f2a80f719b4385868a804b0f1c203826f1621003600987d5001a120c736400d801a0c5c1a2808680370244295400d8faa00340098e6d090614bc2a084e709e614dc0438ac9153e14cc3ae830700f6169404e400d92b6004c006848310dd00362d08013004a14cc256849f003600342368b45010e2b2404e8edb0fd90276586841700261fa43ea807b0e0e12ec573866b0d86124468e40879db61fca00dc7ab0d6100360098a6f082e009424f81e508fa256c00d81a9004a11f44ad801b161a12d400986490faa33942b0875d0fe607441cf87d917b60032012c95b010e1fc43f987850ea2040c01280a509f208140e38b230bf2006a012c4f90136168404385e10fe21fcc08187510f561e144ad801303ba080c1028b0d16461f64089802500360f1c00185f9013a0e7c006c3f7001a061204ec5ff14262b043668e7701d1021e0818087013a000c09e8518813b021c04e813d842a13e204ec7d5010e027420b895b00261cb433b801b0cba080c09e8ac90fb20ecc672413d96162b243ec845f0ac204f4208408792b6004c0438ac90fb21f5423684f90e5a072c10d81a30d02339400d40878206000c28c816109f101ee009852515a900461a9835100220e7448940119706004410581090f0e000415483010fe100465c18bdd073a2bcc3fd83110912120c084820b0f0e0c14043807b00220be40524311970600041544305836a0ed40d64301869a0ebc1db8e9685c30c5412a82e08417082410681ff0416004c53787870ff2008415442f9869a1d52177c00114dd0a7624f829c85b318cc15442c98ef61a142b940158486005206ac5c700d21bb416482510502035407a8526859b13d443e42cb81f60fca160c20d0225042e0858112856b044c1b483a28553004c57a42a78806044a146c3db0519012e252804b0202158c6f342a3849a2ec2148c3050525035612880d4851b0f9c145c68102250a0e009813284df03bc089422988be10242df421d8426044a0eac6ed0299051e1a38f0a8227044c4ee412f8abe0a0a06ac24900d208a406a836a825b0e64771411d8f8e25aa089c39d073626644e3801d00022782075c4d909f2135c2f140b984ce2dda015c47d0055007e26a853e8027004c1ce80b90736007c00089bd01d627841cb838f064e28fc32a889510a203b401c40eb81720e6c00f80130002044c7a740cb81ee184c1f582ef0aed031e2198e1c81730e7400986eb0736007c00085cd0171024e388849101ee090c0498e250efe1dec5ec8e9c8127090c38888f311de225c58b82911d39023e07b826e80ef04ec70e4041825a109a01ec4910b5e0aa201dc74b11190056388831080270e741cd801f003a004c1cd801f05b201041cd801f0076051c3988bdd007a2c343ec83f70d52013403b87d50cde1c1c2dd80cb098226a436d899f136a0ccc12f8243111a224c58e8b171d16088c00a82bd190208b203bc39b003e01dc3ea872d003501de01d814717ba00f4009879f0e9218d475081d4807b023c1cd8b0d06e619ac00f8041007a1b0c01d81470e620e5c35482cd0486007436d89af084a267a01dc38f074201041cd801f0fbe01dc586809309820e5c354803b0446005415e82b5045a09ec22e403b803a26a44da87d50e0e19dc01d83a680ef0e5c047839b003e1aa41e480770c39023e02080130736007c00a82a307f6105c285871d0e5a18f400d40778d520e6c366801f008200f402c8b0d06e6090c36184910cd63d32020c0130736007c3cf808f0dd201042a5853d073a04741d0828d1c221b14075855d0d96168426f841d069e1b343ce833b072e1aa41e4801d135e1af42a989990fb2103c58687d50d720dcc383875d018e01dc3f680a5111a224c30d8ddd163a23d458b8589025e0de435286a30d1504761ce80410a7a152c1cd801f0f3e051c1a680eb998a1fbc3f8801b0ea219040524041873a0e6c020808f00260a2c00f40418dd21bdc020879f0dd20be405286c50bba16841cd801f1c2217445fe808f0faa031e15a87990736007c3cf87070e4e1cb41b9801b0cd617a432087f1083a116c22b86cd1c3a0cec00e8733134a26bc5c885530486097c0028e3f111a224c3e38b1d162e0dec4a3868f025609ac24b40418dd2023c009839b013601042ee806701d60dcc14682a7023a1c1c196829d059619ac274848b01ba031c10e87d917b60ff43548e1d048600ec347411d81360472153c3150cee1daa146c39b003e004c04780410bba0a2e3fd81c19376000c56540eb81360474020839b003e004c2ee872705b2032e1cd801d003d004e1c4801280b319dc3ea403d9352000c54a40138736007c00e8b59007a0e6c00f801d00260e7402c400989760ccc335804d0fbe0f6c121825f1e9a223424a8b1d12421ab41bd86a704d609b4095800880b31f7c4d78465058100f61cd801f003a0a8c23582a70579004e1cd801f003a004c1ce879f1362119c71d40138ada0e6c00f801d072e1aa43cf85a500b21bac1ce8373071e1b340098c9f0daa266406587ed0fe200f43a8845d0c721d7423e86991ae61e2418040cb8fbe1dc424184b7091220fc394811c807b1fb43f88751069a080c1a140138ada0e6c00f83970d5201641ce801d071e1b344d283730fbe1bac07583df0b4a154c399879f0476)))) (q (q (q (ReplayFast.packedGroup 6 0x115c1544317889a0aa218ac44b05510c4631e82a8860f190c154427384e60aa2182c44305510c0e3a882a886031d24154422384460aa217cc4530551094e12982a885cb1ea415442e18b722d5a16fc37506390546690815081470f5c051408f8006023a16bc3d50bc903c630380f081370cec04d41438f8e050a020c79d00810b3e23d85ce859b0fac6664039800200e20eac32d03a90af61a883a8855f1e7425841bf834a06fa056c5b30159027e190809e808b0cb402242ad8022291a152c01317190a760098b1485131b5c19242838e3a104a13cc0131cd9080e1018a6484ab1e1425b8db680970ce402541c780262a7a0e0c61509c106ce009898c824f120c1544085802626e202fc0131509004661f83dd02260f7c1ed83c708c60b3c16f805f1a52004409383a505be05dc0b9892b014a02140e182e0824f0b7c69486fc80bf0f6c1ee811308c60b3c16f83df078e070412a82791256021409381b3038e0b8416f825504f224ac1dd83b900bd09e61a9828884ab0444082892a80bf0b5c397805e848f0f5456485470c0a179211fc66b1d161a2c3478a9f0d82122c2a1423184860fa46288b310c8903c607881ed0339048e118856d0cb2048a116c4fd04f105060f78bd102820d6a10bc3b905c1026e20f837880fb026c18a807d04aa0ba204ac0950acd084e11982e4841b0fe40894203959200741ce89ae803b000400e82a883f3126c22f84a5093e1b7c72d8bf3090a09e43c48c0c83e301343df83351a61077e23f82a8839703bc14541c9831e2c4451d40c5818a1d8a0e2c56108da15fa0dacedd022506ae0da811283531e7419d886682bf09f4181822c82871c2c37c413d8a0228a40d541398226100c0d7412d8986135c1e7412384620dbc06c8365079503061ec8e1c8133135c33d85f880ef070c2fd81b880db0eac1d682a502d60b32004c3d5027a05d2003c01305de0aa40368033000e14d4262847f0a7624da003c0130d12004c019800903ea001c2cc8a9e800f00240368013000e24dc23e8ad500660bbc154800d15e612ec36180210d0e01dc05087510c2101de10286870cd611f4009804d06421d9c39e86a7124e23640d4854509f22b242d081c48043090c2f38c50801301b40098007126e00cc53782ef0552088c0048021111a2c7415e80770492030203bc94704d2130420a402184be1a1c310400980260bbc154841d0579001e00982ef05521d2403b8d7709120c64003824f03f20a74311400780260bbc1548077198a10746bb84890c3626340068af314de00cc56a828314760ccc3a486f1009a2a1433581f50b322a7c36180090a721bbc15684ad096e00840528e1d0c4a1efc3c4809904d6001c47b8531159219642bf4099989236e44a340778026003457982ef14de0f7c0198ad5050628ec15487490f06094c0fa8599153e01dc11f826b148e347c62440778d8619ac19986f1009a004c4c68077111a224c58b842d1d9e026437789390e0a1efc1578e1c80ef0ccc37883df009a004c4c6835b04be091c3778705052a0abc70e87bf083e0eac4548b790132219a036c01305de0aa4537848300da01dc4dc80031592038622f854080ef127c00982ef0552120c25f862d0d7501b600982ef0552120c27d8683002a2b24019846d09e614dc5d58307021a0382019c0130cc500560098a9f092215b400a888d119200cc071854701f6044c106806d15aa169403b84f90a660e6417782a90c661b0c7494077890617dc15481af05de100c1f7807680db135c1e6403391d222340098a9f092200345798b2d1f2a387456a806d1372024c00185b314de15dc0198613022501b62b284d7002600345798b2d1c3a13141b1813914760ccc5888e9d07be04b40198a6e802b004c54f801300da26e40918e1d0286085c00a8113002205ec1f783f5035e12b40af84d8802b004c0068af307d603ec00a84d715aa1d04344401589f213cc25685a1067a005415f41438026003457982ef14de0aa4241863303e21b0c3358ad50aa6169435a87850f56392451d81130c26077a091c01300da26e4026800d15e61efc19a812305de0aa431981f10cd63d5c56a4123802601b45df411d8c1e1c3c3e9406d90122c7424885e9009a004c0068af3131a2a14049800301ee16cc537813314760ccc0658113042600cc38c84031c3a10741ea87bf165a356c1d68947075628bc449816502de089c0d88859101a01b401f80551021003600987cb010e17a4586814308c61c5c5428ae7001a080c0fd895f1001003600682a9039614640e480131592021c0a18c09031e1c5c17c8e1d07a2353c44a8b2f111a1f142a38b0d15ce17a424f811d081219ac06b8553042a2b5208ec4c711ea0cd4026898d09b213e42d084c30c362b542a98ba317ca048c47f8005023a167217cc1890285080e0a18c09039614640c780130392151c38b8b0d15ce090c5648203153e044c24885b307e60b26330889511262cbc58b82c90d1d09be13e8764843709ec116421589ae185a105c0f101de284a101cb970285072e1cc81428393050c0438b0d0392147c236866e839307240a187d907e20f1c5cb81131812004c00682a90a32063c70e8ad500261a2421980468393021c58684fb09aa103429f41438026003417782a8812f072404b85d5028506a623686e483470bfc19b816184a2) (ReplayFast.packedGroup 6 0x1dec2db803f0d1904ee31b8077077a0f041a981868273001c1828e1d02720b2c1b5817507361a241b1889b15fe04ec1d2417583be0d9a09cc00701ba08641828e1d083a0dac0ef861b05960e4c1b3839b150a2634344836302521e7419d889b11422364157858b0ab20e9457f8139031a05d21c9c00701ba08641b581df0b420d9c2d6839b094e2a7a1b5c191000d0d9e1cd8ad483230e6c5df413987aa1efc57f88a7129a2cb41d687d301c605940c88138859f1ef43dd82ce86470874153847884e7117c1298339068609cc19685fb06450d8e20e83051ede312a17cc11f02520be456a419382520cfc2d6819286c3077c10e84c309e50cbe02680f710b6023a003c00700650ae613585c4800f001c165420d84460d9a0fdc20d057207ec0524007872a001c0c742ed84460bb2191c4a70149067e180819e85030c941b7414d829a0a02163c32b049e0b1a18dc21d060a0d94772430980fe06aa165cae7059629ac00e839d13690aae1a882aa85bb09ac67642d983be185a165c39b15cd074e19b833905ca074a0b9c3f502e60292163c2230ed212b414042c5841e029215cc31d057107ee19281fa857308340b983be8503094c06e821a826f1314196813684df077c1a1426380262f52130c01315e61434006425989aa2b52124c3110a1908d6112819f0981088613186f30645086e111833883f7070c1de41d789aa087475581aa839f0dac3ec4161849e10540b082c6833f077c17282a88303077c172869282db2c44344413f80262b2407d8085025e0c2467b841b160e1ddc4a88b8a825f004c59d80848007004c042800314dd037618b831501490306376849f16e501ee16c8253090a0892029c0c115e500c601887d8809338741e8818e806300c4129822308e60ce2018c053049200c4024827916ed012601887d908020d6c1f8805304920124048814d0ed2029403d816d043501ee006801304f60b7403d404981ba075c0e7804919ca04ba06ec0dd0ac204be2b2812e81bb014c09f80dd025d05b626d84df17ed03761cc80dc827f18fc0b6412f8fb210041ad83f1001a004c03d404983ae1992018cedb00621f641d1872d08020d6c1f880530492012406e85d31ca50376029838b001a03742dc812e81bb2c343ec835b080a0f1c00683a500262b9c56a8689010a090c36440498716099c242822104c215841cc84dd0f1e036408b800f06a900c63ec840106b60fc4029800d002600c4140807a8063014c1c583a30fb21cb413e8267161a10041f88249001a004c01880dd0732143c02482511ae50376197847701ba0e4a024c0a50a1e09442b2863f00923c5205ac31b04dd028628280a105720602018c4e5006213b2024c04902d9021e12c823480f72b2456a8e1d0d7a063a029c0531812063a029cb0d033e0034009804d150a26345738a9f0fb20f1c1f8840506b63874121833500a61b04344807b010e1f5438384450bd210cc3e2888d112620244ab81310bea39a4051846f05420a640b2816902ce0b542478ce50c361f946bd85290c161452043c01308161f641f88e1d08660cac19a87c5080a090c1ad83c7131a2a14026800d04f224dc1d187650a12145c39e858301c60d8444688931012255c2fa8e69014611bc3f282a1053205a40b586270c3e123c09f4053961a004c5738a9f00a61a2203dc561010d014e3ec83f11c3a0cd4202824306b60f1c009898d150a003422284330f8a223444a889310122c5c2fa8e6908de01ec14c816902ce05ac24786910e260b1425181fb00a602d209ac1351815067e16581c7033e0e92164c50502f6060c1fa83c3041e0ae469781ae833f13ec0098b0d001a2b9c564868906560ccc16483a306c6141c07d8c35074e02ec479840505d2225c0cf42c9801a004c56485af09220b241cc8546859319dc121870705922eba1d3c24301f630d41f38bcc874b0e440c742cb8816004c165893708021cb461e83a3849e3072165c1c7031e0b2c1c7c01315910b2e0098b0d15ce004c49b8717001a1cb41b18c3711e6225c165436386b61f720fdc5750b4e07ec6bc414d849205321a2c22308290be62af84d505ca077c170836283130624177403b8d820c9418e80a505f210740098a3b00ce2a7c1a2873904f21c9c33b8ae70d86094c15483111ef213040c784150076097a1a2c013153e3dfc1114067863a004c19280a505f2152c0ea80450dee088c383872715ce3de40c782430cd6019c2a58a3b031e0e7c12f8893162e1a3c245832f09de171c0fa415980fe044a062c1a502b203120aec10b02b90af613685a88557083415582bd02f60f0a19fc5ad18f90cc658e88f51c5504be2af812f06620cfc0eb8bab06890e2604482e886eb10d40a84211842213e21b9c31914950dbe18183388317062c20841b1831610620c3c18b030d06160c58184822706c408941ad835a044a0d7c1af02250846108811283ff07fc08942018402044a03fc07f02250426084811282230444089420f841e044a104c20902250dae1fe811286cb0fbc089435b880e044a1a7c3ff022503fe07f8112820b041408940898112044a0bdc17b022505ce0b9811283430684089417982f2044a0bbc17702250d363ef8460868b1f7c28141eb8fbe07aa154c7ed05510d0e3f882a886731fbc15443378fe60aa2196c48905510c9622a82a8863b)) (q (ReplayFast.packedGroup 6 0x8e16580230006001c0168029002601ce0c783e7048619ac3448af31372019c38880210c1a07b4077889511262c1c1ac8b2f162e25440ce803b0d1e1f4c03980750ada0b3a014c029073601a60c78689153e00845794029898e00a2033c18f0d1231445794029831e090c3358013065606cc042868915e61c441f48c51111a22544498b0710a22cbc58b89510d1e122c01d856d0052038c07380f300ce3874069805880cf1efc3e9860905ba200a014c067002600a470e830506ca016423c82e503ba03a456a4029809a00bc64285ed0c12194404180e90052048445d883880cf004c2d58ad505ca016470e87bf0c9e1f4a02cc30506ca0a0423c8343039a0b1201dc547159216c4302830e805b008c0018463000e0b2c01d8059031e0f9c121804d0cd6004c0e3805f010a1a242da86c3005a072c0f68333088a04540f18083111a015c2648b1d124209940454059800601161ad87d88077063c1218013010a1a2402c87d9051a0d6c01286c9111a2b5458e82e50076011417083e50685016619980850366017c0098243009a19ac2a38ac9175e16c444688950c9a2c745978ad50c0634ac172803b008a0aa41a1873d083a0c1406e837906f63874053826d024a050c2d3403b862a0dba01cc2430c0e0e9c3bf821880470e64001c003020500161a383808007001c131803b000a016400380670f960f840f98013010a000c34482030fb200e41fb85870b5604a470e8b1f0676107c62588a110a205546f7802301c6087c21584c704c21f545d5827880cf0e5401d40658082153201dc01d010a01641658007000a098c0c7824300ce080c1ce8689055a224c58b87d903160194129824f0446066c17f803b07620c741228283063204d40ed406584860e7434482ad11262c5c03281c717523a2a032c66b00d2174c376806503ea13ac2458dc480cf063c033839d0d120ccc1d386cf153e035456a406780ce004c3444067831e03ec3038243009a0f840f982ad0666004c02f81b3111a225458383a70d9e2c741ac88b7038e2b5421d819d00e601c40328e1d177a026c0b3816906160252032c2e50dda019c140804506850016137810f0206007404282cb00b2063c121810304de001c009868904be22344498b1d162e03fc4a38269000a15b408587d502ba1c1c13c8c0b1756122c5c2868f098219ac1a240058206004c344825f111a2c7407f8949023e251c4498b1711ea06cc02f8243009a080c03284c700d21bb4061826d04d6001456a85c905ca057c181830103fe058c08480451646334a022c311060e09e402280a4800b097c4468b1d12922c1c45b833300223c6c2a980410256001440688070cae079c238415f8cd6004c19c82a90c36076418c87650e0e09e434583110d462b5478d8e1481ff107c0e78e1c81871bb41018013009a094c111819b01aa0aa40ea8ad50c3607640528f1b1c2a12e40af406580261a240e38d0b04a6093c111819b05fe0aa420e80ff03b225244a38319023e09a41068eed068a141c06180db00c9016602c826e81ff042407f8912841314346db41ff841207fc052426f84de09ce0098af284df040c3fd8006843316bc2d1419b84a6086a0c6c17b126d061e0098a3a800f00340034139865a0d0a024ce1d15aa063c51d8ac900920cba01fc1591a5a06aa003c03f011e001a08ec2e504dd03863598322811f0e6c5794079895a136201fc36b000e04e408e82cb07361a244c68a850722063c04783eb063e2254597818d1c3a061c56a804706822b2401f80e1153d00fe217831f111a2c740268d5b11262c5c44a835910a223d407783eb067e00fc02b80550aea15e441889050c5e13c4300816b1dc201e40cd418d8d120c7c4468b1d07d60ccc026898d08c60e841a182e515aa04a4023837d05ea16842d68541153d023e165800702720e6c3448391031e0dac08e898d043a061c56a831b1c3a0f540478ac909e6117c54f8ee504e60a9a0c3c11d02720b941a1411d8596001c09c839b083a0c1406e836b023a2b543448129060a387419d87bf01ba086420e839108e60d8c0c7889b07aa011c52e88a701c604ee1d68165035d047670e839b0d120cec3df8a850722063c02683d5027603bc166831f05f222345838ac9163a20244a8861306f20eac5c5811d1dc2089c178870900d904ee0538361153e04ec26a853682770f54026814506761efc4c68a851592151c2d984911a9e24745f08a2f111a2254583812511362024597895106f20eac0db811d05e2170a09cc13906d60cb40ef80070122186c165839b02760634157834f07220e841968091036211e40c385fa869f0b2c003836b02720e6c30d81df065a024409d818d15aa0abc1d08689153e16b41c8818f036232b42ec42af8596001c30d81df065a02441b5818d07b21a2456a821d08f20d3c0c7832f1592191c1658689000e2a7c139c021058d06363888ad50d121e74094898d08c638741c8818f07d223ac199824315922cf44468893163a2c5c625837d02ea0bd42d68a9f04e607d411f4175843a0d9423c413b83be0b2c003836b02720e6c56a8689131a2a141968091024e186c1c88323031e0fac07788eb008e0c7c564888d112a224c47a8851162e04ec70e803f153e117c0ba80a5030f0c0c06041758432129a01fc79d025216b419f82af0b16163c02b84cb0992) (ReplayFast.packedGroup 6 0xcbc446889315aa2c744048b170a0217d4134829500b60a9400a849f0259016e00180010206002415386b30722063c165809d05c60b9c54f801504760a3c0448d0b00b5017e001800102060e6c00480030002040c02c82a7154d0166001800102060e6c34480590026000c0008103074a26e400187b905960004081831f160e25445c58707013a04bc54f84910195016602c80030002040c1cd800303122bca02cce1d0596017c3098067031e03ec59682d7111a1c24387880903e2004c02c868880cf000c00083910205017e0018001020600340474059866a0f4c00187c5001210cc09e85f505e2089c036404f8002040a00fc10500e9002e009800305de0e64004807100261a2409989b90722063c199801f093e002c22f86ed013a15041f580ef054a08a432384d703ba2b540fa812909da013c637401f831e0ccc4dc81b300be002419080030f72071c02c824f003e019c56a85ad00fa038410e841d111e226c57f88a700e63874175833d02b20bf40c6407387aa2cb40718094803f093c039801f15a9016e368893680b3063c19989b900061e5c00483210f720b2c2b6866b0d8607940428ad500b6016418f83eb01de223444a8893163a202449c8359162e3b3c0498e1d08a23b9403b81dd07821cac0b28196812710cc227850101260eb202dc2cb0d8619ac19980030f7200241e382a70c6e016c0778e1d111a224c0a58433163a202458b82cd128e0eb47678093824209ac0b5883c810b0b2c361866b0666000c3cb87b9001216b409484bb1c5e1e04135807300fa038420e888f0842227c4468915119a069c353873f0cf901f61f585d91c86011a039c00900060f1c1538637018e011a02cc55f09aa0162038c01300d300345794067849e007e26a801f08fa148a02dc3c709ee0a9a02cc21d03ae151427984d904aa383201cc0030fea004c01c8af2807b070c1e040398012000c00087170205009614d829f06b900861bf83748017087432340098012004c177800280130e44009800300421ee416587110f9600240c782430366017c00081030d120ccc0128ac9001600bc0428067111a225444987f5046223d44288131162e180430a8229038e00f43bd80390d1500f6114824f07ce013400180590a4600f423e85fb04f602d436886f480b301342d084d515aa011c09487e10b1500f6114854509e6186c29f8ad502521a7a01cc0ef06660f9c121804d12721a3c26784cd0292310c0a981e9032a03442b382d3053615aa005c2cb031e002401080030f721a24199802515921c443e58243009a0004081866b073201cc042806700d203bc44688951126117c060809d1242255c49c8851162e1cf437d80bf0aa208fc005864718be12e40fa863b03ba1abc16f814e804b1c4407d8b8b16623a72010c013031e09cc0018001020600843ec83f11c3a0cd43e282cb006219ac006800907ce06cc02f8689086600bc04280ef004a07b452e888d112a202406b83590bea028c1d682a1033a05ac30580d10ad500be0018001170500861398013059600340c780090006000408180310072181c07d83e70486017c3448333175e223444a8b1d10a20d641cc80850b6205240788f43022a01c42a440098596063c12180030002040c009868906560ccc0178273007a087402c8ac90c8e071c6078009111a387458e81750732107419e8085095a223c12c84d88013000c21983e906660b2c1218c0f046200840048e71111a17bc14c8b1d101214742278871019e06ec46b4059807a063c017827300261a24001800102060874199832b0596090c02f8c0f046222342fe860f163a016470e81750732107419e8085095a024c44784d9153e130c56a40598596090c1998c0f111a2c740018433089e002473882a1019e06ec0b7885d0af500f601782730fea000a017c00300020a2a011c5f7035d001e17283110685000e0018391031e03fc06980230006001c1658059002604cc07783eb03da1834009805f0366061c0e4888d112a2c1c428835912a203b40cc8ad502ca0b940178e1d060a18dc39182bf05020efc1a181cd06a60c440528913054a01f2017c0ef03da2e941f5860d03320ccc02687bf01ca0b5c0b581c10e0e1c24176857d0b2219ac415802f107200f42d88c6d1e8602a402d410b83420f0203ac111122501660118003054e03fc0a280d308c6001c009868902661acc02c8e1d0f7e0f5408581b903ba080410780a506060cdc08783730be201d438382a50c9e091c2b0831115aa03a4071858309c62eaa087c003066e008c35982a701a6001c0878707054a1a1c123856106220822087c7670eca141c147838880eb118c2f88707054a1f4c188895315aa24442d5807482171acc02c8e1d07aa1efc19982a7083a037423a807f02b206ac0b280e3075a22940e4410986061d9202cc305054e01640dc8787041e07ea07fc1910005035666f84b281a7034c047800281a7008c38b80028187107431480dc812b107423a813a80470254011404384460cac0a6402381860b2c0c7824300060e6c0338689111a2c7401182530006093c111832b1dda05343b286f502c2010c10d40c3804600c400140958722000a03ac32b0dda07543b480dd0a6630c419b402d867616dc045402380060e44011402986560c141b2805908f21e1c4b3820f077a074c0b982b10e05))) (q (q (ReplayFast.packedGroup 6 0x92017c107003e00bc0a185830ac6054a022c48b1dcd001600981330009010e43581fc807f18dc1a58051182205cc0bb830902d6046a01bc469192d00861a5843d06ca06d2002c037007e00dc006800507220bba002c2ef000a093c01b832b005624dc0ae80b8800b28ec17780211c3a10cc0c78af3008601141f480051592012c1288ad5123e0642025c2ef004238740c78af3006e010c02283e902320e6451d8433153e00145648a85131a00dc4dc812f01d63e5c48f891d0a66223444a8ad5023e2c7440488cf09ae15942cf85f508de12e414c8271092601542694021831e2bcc021804507d228ec0028ac9073226e47cb8895165e012c3c3825115aa0d04010404b95e6063c02180370232093c51d8005159204ec59081530732024c4dc812f091609fc065811280870cac01b824f147600145648043093e14ac28f83e902ba26e42b882150c3623ac56a403f8276088c127803f093e03fc0a2807a8017017c0054045849e001409d80c68087127c359805f0ed500fe129813b044608d201bc0c115e62ce47168253049e04ec111832b00861d940ae822501561302012c03f00e100861b282c902f613fa005c0bf04fe0ba2002c025073a030401b800b004200141ab804500960092022c0210089012e0258253004a04ec111824f02d2089411584c10b7a157c02e8087056e0d540808ca50b020c440a58d73010a1c12022c2530446093c09d8225004a012c05182ff008a130202cc12709e501167ac805c806f0e340124021804a0e345428020804b004c0998024806301dc0888584804b2a14012813b0062094c5798663008a093c051808d0faa01640a78e6d024e0e1401b40598062094c0128af300ea016433183570276093c051808d029e1f5473687d906b6025408b8bab0a1a11cc003409581be036467282491755023609d824f014615841b48e6d026901d6017814d025639b42b08c0b0246053a02cc02515e600c41298059031d00de1a18ce503a200da02cc13b049e028c02c810b021e025407285611afe051a018c02100620bba012ca850f9600141ab839f004a0084163403781be0612012ca3b0cc6001401082530276009403a80370246023c1b4878e80eb08ec4dc825302be0fa403a86c915aa093c111808d01570c44154407582be08ec4dc813b00ea093c051808f0072023609d816904460574062407598a2223458e825318b62b541b1821a804b26e400280210256093c0858707011a01d4012801e811b094c077860d05ae3874182821a80eb04ac085813b049e028c111815d034600e61b48bab06da14340bc83110bf1009611181a28043013c1cc802115e5008e2b0836502f6008c2fc4021801600141ab87b907d200e411d898d147626e4628889511262c1c428813112a202dc0108a9f0fea01d4383808502ba1f4c17d85e90ac2185456a8583008e16b40c985d9006e045c21a8437015601540ca80c90b4e00941694075849e02d409d807500ee04d45bb83a302a60da413384ad01ca0294243817f0bf1008611d8a3b18a22254428888d163a0ccc23180b7153e1fd4046808502ba0bec2b08ad50b0604a42d68c4b01c60082046c24f027601d403b821d02d204d45bb83a302a6007c13384ad01ca02340bc81ac816f1fd40b34039801600143dc8a3b137200e43fa831f160e254444a8851111a2c741f4810b0e0e1f4c09d824f029604ac54f832b023202dc56a84d508b102de09480d5032500e6002800b147604ec127809300ee052c01c810b137204ac19580bb034609dc13e875d052601ac05e80b702260aec11c87f50f0e148c2b880db0259044e1b2817b022502ee09d824f012601dc0a5816906661ee40268381003e05e40c18e1d08661fd410e85d5035a2b5404680bb189608443b4889d0c361cf4371418386ca060a002c005072e0c9a0a3c147070100061bb800082d7088400040c5818a00020b4c22d0001059e0fc800082cb06f40004163993e0002025c04b000100ae0158000828f051c0004161854600020afc2570001057614e800082b30a2400041558db200020a9c7250001041e0838000829f108c000414d8496000208cc1190001052e2eb8000828b06fc00041438852000209ec439000104ee0fb8000826b0a5c000412d85b60002095c2870001045655b8000821f0bcc000410b8586000204fc09f000103fe11b8000815f02bc00040ed8a360002072c4ab0001035e189800081a7234400040d19c8a0002067cec30001031e38f800081832c3400040bf8d6e0002051cc0500010256390800081271a6c000408f849a0002044c25d00010026004849c810b1a540004077895e000203ac697000101ce34c800080e31a74000406d80121b1a033c6790001017e36b800080b71b84000405984b6000201fc4a1000100be2528000802b1b9c0004005805e063c1d283950dba00040fb81a5180a096c00a869b0692001200ac00103ee096c00a828700ba130201cc001034a3272017c3a50cbd0056000825303ee0694111822480170b4400040098d060002001c2a70402083c1c1833d014a070c08582e6800300e4000800b071d000601780030002040c1cd86890006002c000810300b2087400482a701c20e4400a8e1d067a110403f8159042e00fa00ac9b9000600040818059043a00241c8818f01ee017c16583d5165a) (ReplayFast.packedGroup 6 0xc54f8a8508c628ec00583e9002a03bc18f8895165e005c564812f0196184c0db87ff091a04fc4af870d0af9005e002818f000e0034579831f111a2c740048003153e26340f2818115aa16b41958026802b063c003800d15e6002c1f48a3b066626e4004804d00062a7c542898d0052387400a8ac9025e01247cb888d112a2c744288d5b005a047200ac005001200a470e818f000e0034579800b07d228ec4dc8003153e0794231818105f22b5425d85ad002a009452e8895086210bc4288150802b26e417c800d15e6063c542898d01e6039c00a888d03c225843ff4015800a013458e88f50662356c2c6858f04d615643178a491211002e003802100130e64099800700d200140c78a3b066626e40268003153e2a1400381e50012077410e831f01de0fac446889500162c74490885115aa005400b8ac9025e032c20d81571cfe020c00d877b099e132404583710d55005e26a80970b2d005626b84a902ba0592004c0050f721f2c0c78a3b066626e40018a9f150a2634004831f01de0fac4468895160e2c744288b2f12a2006456a8015159204bc0658b8b036e052400d848b09261234076808b0e1a10d42ca4015800a0cac003805b005628ec00181e5002a135400b8e1d0362113c772811f0cce165c0ec84d7069a057441389368033001447a80ef009a12ec09485ad008e0cfc198858d0292006c21a805504d6156c1ae4017800e135400b80790679005e003832b0056000c2af84d50baa13642798ef7022e12b404c849901020acc00c40158656016c001815f00be03b404f8b77095a007a004c32b0f72063c51d8333137201340018a9f150a2634003846300120fa400b8ac90a8e04bc7cb888d112a224c58e8809165e04c40db80231c3a10cc22780151ab60eb4237812102de010c667885d00de02c412085cb05a9008e0028f97112a21444468b1d0666118c0ba841d067a114448e8947014e39fc09282bc802f001400483e900b601340018a9f150a263400b8ad5097604a42d680231c3a10cc369844f14ba033444d88a101e6229c46c846f0b1a163c2ac862b199d008e1958175083a0cf452e84ad01c60594011815c805b0014231841d01ba030c1bc80a7057a39fa014c0070635009e1f487cb08c604a403e8047096606c41d082f48043017c02d809f02b212b406e81390041007e002807702c601ac14881ea803707a46b3401789aa157c77b84f3056a135c033808f0295002604f84ad00b60e6407082a706be002200ac005031e1a2419989b9150a2634012808318d22234090805700aa2c74016808b101a0dc411e8cec80170ccc142400781820e640998005031e26e40018a9f0b6a00545798a8503ca28ec199800b07d6183407781ed063e03a40418c69111a225456a811f00aa2c7448882e50186016c195800702ba1d940b283010a6624dc32985170c3603442cf400b800a2bcc0c7801500160fa451d83331372000c54f85b5150a263402d80291c3a1efc00b888d112a2c1c58e88f510a22cbc4a8801f00362b242898547009200ec01386051e7a378c05681b7070e0b9438685510ef60ae435f401f800a0ccc4dc8003153e16d40268a850e0e007c3e980c30ca239fa013c005031e0fa451d8a9f0b6a26e40f28ac90a26151c0248de31dce0b942a884cf1a32166a00fc0050e0e05743e980070c962b5425d844880370cac00187650602006c0a9808f0112041401c80e50b09006e0388073003601dc033801f0071005e002805b15e6063c00a800b07d228ec4dc800303ca3e5c62881c9071e08ec0718163003615845d580310a1a00e417280070622005c18b8a6280370574072807080170a9c02d80098012000c195800a802b0304716400b82be016c0054009800a0cac00182a700be03b40af82e900ee0b8c03f823300d60a4a001c0c107362bcc1cc83910006063c1f580151372082c56480090036127c0b68895165e0d0416c8ad480371ee400a8009000626e40c78ac90416127c1f5816d112a2c1c597895106822e2c56a8707098618c400d401587220024001845f02aa04543c485630029009609981c8802b04f408b400987360e641c88af3000600244dc818f0d122b540f6867e80132bcc1c88133000a000c30684c701ae063c1f58e77131a2a144dc8a3b159207b46f181c9066616c40658c4d18da1ddc2ab8555112a2c1c041889b004e0d644a8812501e207040cc8009015222f445f8855005a05c2001c39b07320e4400189b9004a04cc10e8167093e02740ae84f909ae0054024402580be0272001c3990722000a010c09102120292001c38b000a000c017856d098e00845428af31372063c70e80531476181407b85b1009a18643df82471a9e0cbc3fa8de3189a3cf43868715111a1dec2aa889b1246164c27a857d1012356c4948933118a170425e82f700da1a9a010c003005e2bcc4dc818f1c3a03dc2d88b2d112a2cbc02280ec8007000c57987f5005100560c18015011e02241b64015800a05ec0c18505002a0d9401080a106da02440318293045e1c6c778402182f6141400a836500ce09d41a881730652177c38d83c280070d94017856d004a10f401086ff171a24dc001803e804b0d9400a86b302be009415580af126e05ec025843f0079012e0028015045e177c149817d00c6244a017c02f159100960af80150d0e)) (q (ReplayFast.packedGroup 4 0x2bfc420804900a600fa000c01f0686003c0478000803f0024542805706860cdc00f87870e06054c0bb83c480af0024005841d063a0c941f18004803f00241a183370f0e033c381815d02f60f1200dc009003d005e00b801a8033004c57987fb0015005e02f80ed06420062003c007002d00160328004801b04dc00640558282005a029c1ef002d01462238016809f1314006404b90ca005a001c00301ea0032024cbd1002d011e79e8016808b0014298801680030004069404398ee005a01fc54f000900f62468016807719c400240398c1e005a01bc5fd002d00d62a98016806709ac00240318d420012017c5a5002d00b607e8016805315bc00b402783ca0012012c4bb0009008e3098016804303ec00b401b8002006c076401f801a0b0426281df09e500760068005093e12fc2cc84e703be07d200dc207013d0066006800502be018401a82130525005e1c780018032000c0068013002e013c086810100020914236805b02a6052c039812700b2139c102815b0ec2058200cc00d002e004c236805b00322d1c0a94019801a005c0e2846d02c6052c0728da2802f004c00b80c115e5005e3fd800314dd005607c801d0015003600180328017000c0814009809e000e1c8839b0732000a003c0371c29000e099818f000e003457989b90012) (q (ReplayFast.packedGroup 3 0x16c00e8027153e005c00080210096008c44a8b2f00a22b5402782e5033e00340018937063200aa000c00b0012004c00e8a9f00b6063c1998011009a2a144c6801b15aa00d40178025001e010c023802d003e22d444d88f71196011430d80011c3a1efc20f809b000a00cc1868813177a24240598007006217cc0d488a9075900060048a8500ae000200fc00b031e0ccc0098011150a263457f8b0f129a0ab402a80290476122c01e80710cea2cda007c00b001200940178035031e0ccc0098011009a2a144c68039006e1f34007889b11ee010402280070cb6240c01d8df700a9003e005818f0666004c008804d131a) (ReplayFast.packedGroup 0 0xa8013026603040058009002600645798a3b031e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486812 : (runProg 6 (evenMask 217) (s2486812,get4 s2486812 0) p2486812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h110 h120 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z787,Z4016,Z787,Z787⟩,Z1539,Z2339⟩,⟨⟨Z288,Z3530,Z288,Z288⟩,⟨Z969,Z4090,Z969,Z969⟩,(R u37 (R u1 Z1678 1) 37),Z2537⟩,⟨⟨Z470,Z3752,Z470,Z470⟩,(R u71 Z1171 71),(R u101 Z1896 101),(R u101 Z2742 101)⟩,⟨⟨Z641,Z3922,Z641,Z641⟩,(R u92 Z1372 92),(R Z2167 u122 122),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z810,Z4033,Z810,Z810⟩,Z1555,Z2388⟩,⟨⟨(R u71 Z330 71),Z3578,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1032,Z4112,Z1032,Z1032⟩,Z1750,Z2598⟩,⟨⟨Z496,Z3784,Z496,Z496⟩,(R u120 (R u84 Z1221 84) 120),(R Z1957 u110 110),Z2784⟩,⟨⟨Z680,Z3944,Z680,Z680⟩,Z1447,Z2223,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3397,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z881,Z4050,Z881,Z881⟩,Z1582,Z2424⟩,⟨⟨(R u71 Z368 71),Z3637,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1077,Z4132,Z1077,Z1077⟩,Z1813,Z2647⟩,⟨⟨Z541,Z3841,Z541,Z541⟩,(R u57 Z1253 57),(R u120 Z2051 120),Z2824⟩,⟨⟨(R u7 Z723 7),Z3962,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1497 u125 125),Z2255,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3454,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z908,Z4068,Z908,Z908⟩,Z1605,(R (R Z2484 u110 110) u128 128)⟩,⟨⟨Z436,Z3696,Z436,Z436⟩,⟨Z1123,Z4151,Z1123,Z1123⟩,Z1852,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u92 Z591 92),Z3889,(R u92 Z591 92),(R u92 Z591 92)⟩,(R Z1313 u58 58),(R u121 Z2096 121),(R u120 Z2901 120)⟩,⟨⟨Z761,Z3979,Z761,Z761⟩,Z1514,Z2272,(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3320,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z795,Z4020,Z795,Z795⟩,Z1543,Z2343⟩,⟨⟨Z293,Z3546,Z293,Z293⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4099,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2562 u58 58)⟩,⟨⟨Z477,Z3757,Z477,Z477⟩,Z1182,Z1905,Z2758⟩,⟨⟨(R Z651 u69 69),Z3926,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1424 92),Z2191,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z827 1),Z4037,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1560,Z2395⟩,⟨⟨(R u7 Z335 7),Z3593,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1051,Z4116,Z1051,Z1051⟩,Z1754,Z2616⟩,⟨⟨Z503,Z3793,Z503,Z503⟩,(R u84 Z1225 84),(R u37 (R u7 Z1974 7) 37),(R u120 Z2791 120)⟩,⟨⟨Z690,Z3948,Z690,Z690⟩,Z1468,Z2228,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3432,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z891 84),Z4055,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1586,Z2435⟩,⟨⟨Z387,Z3652,Z387,Z387⟩,⟨Z1088,(R Z4137 u60 60),Z1088,Z1088⟩,Z1822,(R u120 Z2674 120)⟩,⟨⟨Z551,Z3868,Z551,Z551⟩,(R u121 Z1271 121),Z2055,(R u120 Z2834 120)⟩,⟨⟨(R u71 Z736 71),Z3966,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1501,Z2259,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3467,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z917,Z4072,Z917,Z917⟩,Z1614,Z2488⟩,⟨⟨Z444,Z3707,Z444,Z444⟩,⟨Z1128,Z4156,Z1128,Z1128⟩,Z1867,(R u120 Z2690 120)⟩,⟨⟨Z605,Z3901,Z605,Z605⟩,(R Z1339 u122 122),(R u121 Z2109 121),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z769,Z4002,Z769,Z769⟩,Z1518,Z2276,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z799,Z4024,Z799,Z799⟩,Z1547,Z2347⟩,⟨⟨(R u7 Z305 7),Z3566,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4103,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,Z1726,(R Z2567 u58 58)⟩,⟨⟨Z484,Z3762,Z484,Z484⟩,(R u84 Z1209 84),(R u37 Z1913 37),Z2771⟩,⟨⟨Z659,Z3935,Z659,Z659⟩,(R u92 (R u84 Z1431 84) 92),Z2197,Z2999⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z845 65),Z4041,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1565,Z2409⟩,⟨⟨(R u7 Z342 7),Z3613,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1060,Z4121,Z1060,Z1060⟩,Z1760,Z2632⟩,⟨⟨Z515,Z3823,Z515,Z515⟩,Z1235,(R u101 (R u71 Z2000 71) 101),(R u120 Z2795 120)⟩,⟨⟨(R Z702 u110 110),Z3952,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1475,Z2236,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z152,Z3437,Z152,Z152⟩,⟨Z899,Z4059,Z899,Z899⟩,Z1591,(R u64 Z2451 64)⟩,⟨⟨(R u1 Z402 1),Z3661,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1100,Z4141,Z1100,Z1100⟩,Z1839,(R u120 Z2678 120)⟩,⟨⟨(R Z569 u28 28),Z3876,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1279 121),Z2064,(R u120 Z2841 120)⟩,⟨⟨(R u71 Z745 71),Z3970,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1505,Z2263,(R u64 Z3172 64)⟩⟩,⟨⟨⟨Z261,Z3500,Z261,Z261⟩,⟨(R Z940 u20 20),Z4077,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z1627 u28 28),(R u57 Z2499 57)⟩,⟨⟨Z453,Z3713,Z453,Z453⟩,⟨(R u7 Z1141 7),Z4161,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u37 Z1875 37),Z2700⟩,⟨⟨(R Z625 u5 5),Z3905,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1358,(R Z2140 u58 58),(R u57 Z2921 57)⟩,⟨⟨Z773,Z4007,Z773,Z773⟩,Z1530,(R u37 Z2287 37),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3332,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z804,Z4028,Z804,Z804⟩,Z1551,Z2353⟩,⟨⟨(R u71 Z319 71),Z3572,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1025,Z4107,Z1025,Z1025⟩,Z1732,(R Z2589 u122 122)⟩,⟨⟨Z489,Z3778,Z489,Z489⟩,(R u120 (R u84 Z1215 84) 120),(R u101 Z1934 101),(R Z2777 u56 56)⟩,⟨⟨Z675,Z3939,Z675,Z675⟩,(R u92 (R u84 Z1437 84) 92),Z2219,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,Z4045,Z859,Z859⟩,Z1577,Z2415⟩,⟨⟨(R u71 Z362 71),Z3619,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1072 u69 69),Z4128,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1765,Z2642⟩,⟨⟨Z529,Z3833,Z529,Z529⟩,(R u57 Z1245 57),(R Z2035 u56 56),Z2799⟩,⟨⟨(R u7 Z713 7),(R Z3957 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1487,Z2251,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3445,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z904 84),Z4064,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1597,Z2470⟩,⟨⟨(R u65 Z421 65),Z3668,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1112,Z4146,Z1112,Z1112⟩,Z1844,(R u84 Z2682 84)⟩,⟨⟨Z573,Z3881,Z573,Z573⟩,(R Z1309 u28 28),(R u57 Z2076 57),Z2858⟩,⟨⟨(R u71 Z751 71),Z3974,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1509,Z2267,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3519,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u84 Z948 84),Z4086,(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z1656 u128 128),(R u121 Z2523 121)⟩,⟨⟨Z458,Z3721,Z458,Z458⟩,(R u71 Z1163 71),(R u101 Z1890 101),Z2722⟩,⟨⟨Z632,Z3910,Z632,Z632⟩,(R Z1363 u28 28),Z2145,(R u57 Z2925 57)⟩,⟨⟨Z777,Z4011,Z777,Z777⟩,Z1534,(R (R Z2325 u110 110) u125 125),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,Z4017,Z788,Z788⟩,Z1540,Z2340⟩,⟨⟨Z289,Z3531,Z289,Z289⟩,⟨(R u92 (R u84 Z998 84) 92),Z4092,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,(R u101 (R u65 Z1692 65) 101),Z2541⟩,⟨⟨Z472,Z3753,Z472,Z472⟩,(R u71 Z1172 71),(R u101 Z1898 101),(R u101 Z2745 101)⟩,⟨⟨Z644,Z3923,Z644,Z644⟩,(R u92 Z1373 92),(R (R Z2168 u110 110) u122 122),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3338,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z4034,Z811,Z811⟩,Z1557,Z2389⟩,⟨⟨(R u71 Z331 71),Z3579,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1038,Z4113,Z1038,Z1038⟩,Z1751,Z2604⟩,⟨⟨Z497,Z3786,Z497,Z497⟩,Z1222,(R u37 (R u7 Z1962 7) 37),Z2786⟩,⟨⟨Z681,Z3945,Z681,Z681⟩,Z1451,Z2224,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3424,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z4052,Z882,Z882⟩,Z1583,Z2427⟩,⟨⟨(R u71 Z369 71),Z3641,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1079,Z4133,Z1079,Z1079⟩,Z1814,Z2650⟩,⟨⟨Z544,Z3854,Z544,Z544⟩,(R u121 Z1265 121),Z2052,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z725 7),Z3963,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1498 u125 125),Z2256,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3456,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z909,Z4069,Z909,Z909⟩,Z1606,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨Z440,Z3701,Z440,Z440⟩,⟨Z1124,Z4152,Z1124,Z1124⟩,Z1855,Z2687⟩,⟨⟨Z594,Z3895,Z594,Z594⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2100 121),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z764,Z3999,Z764,Z764⟩,Z1515,Z2273,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z796,Z4021,Z796,Z796⟩,Z1544,Z2344⟩,⟨⟨(R Z295 u69 69),Z3547,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4100,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,Z1712,(R Z2563 u58 58)⟩,⟨⟨Z479,Z3758,Z479,Z479⟩,Z1184,(R u37 Z1908 37),Z2760⟩,⟨⟨Z652,Z3928,Z652,Z652⟩,(R u92 (R u84 Z1425 84) 92),Z2193,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z830 1),Z4038,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1562,Z2401⟩,⟨⟨(R u7 Z339 7),Z3595,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1054,Z4117,Z1054,Z1054⟩,Z1755,Z2618⟩,⟨⟨Z509,Z3801,Z509,Z509⟩,(R u120 (R u84 Z1226 84) 120),(R u101 (R u71 Z1988 71) 101),(R u120 Z2792 120)⟩,⟨⟨Z699,Z3949,Z699,Z699⟩,Z1469,Z2230,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3433,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z892 84),Z4056,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1588,(R u64 Z2438 64)⟩,⟨⟨(R u1 Z389 1),Z3653,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1092,Z4138,Z1092,Z1092⟩,Z1828,Z2675⟩,⟨⟨Z553,Z3873,Z553,Z553⟩,(R u121 Z1274 121),(R u120 Z2056 120),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z739 71),Z3967,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1502,Z2260,Z3158⟩⟩,⟨⟨⟨Z189,Z3469,Z189,Z189⟩,⟨Z932,Z4073,Z932,Z932⟩,(R u64 Z1615 64),(R u57 Z2490 57)⟩,⟨⟨Z450,Z3708,Z450,Z450⟩,⟨(R u7 Z1132 7),Z4157,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z1868,(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨Z609,Z3902,Z609,Z609⟩,Z1341,Z2112,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z770,Z4003,Z770,Z770⟩,Z1519,(R u37 Z2278 37),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z800,Z4025,Z800,Z800⟩,Z1548,Z2348⟩,⟨⟨(R u7 Z306 7),Z3568,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1019 84),Z4104,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1727,Z2573⟩,⟨⟨Z485,Z3763,Z485,Z485⟩,Z1210,(R u37 Z1915 37),Z2772⟩,⟨⟨Z665,Z3936,Z665,Z665⟩,(R u92 Z1433 92),Z2201,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z4042,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1566,Z2411⟩,⟨⟨(R u7 Z343 7),Z3614,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1064,Z4123,Z1064,Z1064⟩,Z1761,Z2637⟩,⟨⟨Z519,Z3824,Z519,Z519⟩,(R u57 Z1239 57),Z2011,Z2796⟩,⟨⟨(R Z703 u110 110),Z3953,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1476,Z2238,(R u92 Z3088 92)⟩⟩,⟨⟨⟨Z154,Z3439,Z154,Z154⟩,⟨(R u84 Z901 84),Z4060,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1592,Z2457⟩,⟨⟨(R u1 Z405 1),Z3663,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1101,Z4142,Z1101,Z1101⟩,Z1840,(R u120 Z2679 120)⟩,⟨⟨(R Z570 u28 28),Z3878,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u121 Z1280 121),(R u57 Z2067 57),Z2843⟩,⟨⟨(R u71 Z746 71),Z3971,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1506,Z2264,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z264,Z3501,Z264,Z264⟩,⟨(R Z942 u20 20),Z4078,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u92 Z1633 92),(R u57 Z2503 57)⟩,⟨⟨Z454,Z3715,Z454,Z454⟩,⟨(R u7 Z1143 7),(R Z4165 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u37 Z1885 37),(R u37 Z2710 37)⟩,⟨⟨Z628,Z3906,Z628,Z628⟩,Z1360,(R Z2141 u58 58),(R u57 Z2922 57)⟩,⟨⟨Z774,Z4008,Z774,Z774⟩,Z1531,(R u37 Z2291 37),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3333,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z805,Z4029,Z805,Z805⟩,Z1552,Z2382⟩,⟨⟨(R u71 Z320 71),Z3574,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1027,Z4108,Z1027,Z1027⟩,Z1734,(R Z2591 u122 122)⟩,⟨⟨Z490,Z3780,Z490,Z490⟩,(R u120 Z1217 120),(R u101 Z1937 101),(R u120 Z2780 120)⟩,⟨⟨Z677,Z3941,Z677,Z677⟩,(R u92 (R u84 Z1438 84) 92),Z2220,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3386,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,(R Z4047 u60 60),Z864,Z864⟩,Z1579,Z2418⟩,⟨⟨(R u71 Z364 71),Z3620,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1073 u69 69),Z4129,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1773,Z2643⟩,⟨⟨Z535,Z3835,Z535,Z535⟩,(R u57 Z1248 57),Z2048,Z2804⟩,⟨⟨(R u7 Z716 7),Z3958,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1490,Z2252,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3446,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z905 84),Z4065,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1598,Z2479⟩,⟨⟨(R u65 Z422 65),Z3670,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1113,Z4147,Z1113,Z1113⟩,Z1845,(R u84 Z2683 84)⟩,⟨⟨Z583,Z3882,Z583,Z583⟩,(R (R Z1310 u28 28) u58 58),(R u57 Z2080 57),(R u120 Z2886 120)⟩,⟨⟨Z754,Z3975,Z754,Z754⟩,Z1511,Z2268,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z284,Z3521,Z284,Z284⟩,⟨(R u84 Z950 84),Z4087,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2525 121)⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,(R u71 Z1165 71),(R u101 Z1891 101),(R u101 Z2729 101)⟩,⟨⟨Z635,Z3914,Z635,Z635⟩,(R Z1364 u28 28),Z2158,(R u57 Z2926 57)⟩,⟨⟨Z778,Z4012,Z778,Z778⟩,Z1535,Z2330,(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z791,Z4018,Z791,Z791⟩,Z1541,Z2341⟩,⟨⟨Z290,Z3534,Z290,Z290⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4097 u60 60),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,(R u101 (R u65 Z1698 65) 101),Z2544⟩,⟨⟨Z473,Z3754,Z473,Z473⟩,(R u71 Z1174 71),(R u101 Z1901 101),(R Z2748 u125 125)⟩,⟨⟨(R Z646 u69 69),Z3924,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1393,(R (R Z2169 u110 110) u122 122),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z4035,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1558,Z2392⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3589,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1046 u5 5),Z4114,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1752,Z2610⟩,⟨⟨Z499,Z3789,Z499,Z499⟩,(R u120 Z1223 120),(R u37 (R u7 Z1971 7) 37),Z2788⟩,⟨⟨Z684,Z3946,Z684,Z684⟩,Z1461,Z2225,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3425,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z883,Z4053,Z883,Z883⟩,Z1584,Z2430⟩,⟨⟨(R u71 Z370 71),Z3644,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1080,Z4134,Z1080,Z1080⟩,Z1817,(R (R (R Z2672 u20 20) u56 56) u60 60)⟩,⟨⟨Z546,Z3861,Z546,Z546⟩,(R u121 Z1268 121),(R u120 Z2053 120),(R Z2830 u56 56)⟩,⟨⟨Z728,Z3964,Z728,Z728⟩,(R Z1499 u125 125),Z2257,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3458,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z910,Z4070,Z910,Z910⟩,Z1609,(R Z2486 u128 128)⟩,⟨⟨Z441,Z3703,Z441,Z441⟩,⟨Z1125,Z4153,Z1125,Z1125⟩,Z1865,(R u84 Z2688 84)⟩,⟨⟨Z599,Z3896,Z599,Z599⟩,Z1322,(R u121 Z2102 121),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z765,Z4000,Z765,Z765⟩,Z1516,Z2274,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z797,Z4022,Z797,Z797⟩,Z1545,Z2345⟩,⟨⟨(R Z296 u69 69),Z3563,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4101,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z1723,(R Z2565 u58 58)⟩,⟨⟨Z481,Z3759,Z481,Z481⟩,Z1196,(R u37 Z1910 37),Z2762⟩,⟨⟨Z654,(R Z3933 u60 60),Z654,Z654⟩,(R u92 (R u84 Z1428 84) 92),Z2194,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z61,Z3359,Z61,Z61⟩,⟨Z833,Z4039,Z833,Z833⟩,Z1563,Z2404⟩,⟨⟨(R u7 Z340 7),Z3610,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1056,Z4118,Z1056,Z1056⟩,Z1756,Z2619⟩,⟨⟨Z512,Z3816,Z512,Z512⟩,(R u120 (R u84 Z1227 84) 120),(R u101 (R u71 Z1997 71) 101),(R u120 Z2793 120)⟩,⟨⟨(R Z700 u110 110),Z3950,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1470,Z2232,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3434,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z894 84),Z4057,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1589,Z2439⟩,⟨⟨(R u1 Z392 1),Z3656,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1097,Z4139,Z1097,Z1097⟩,Z1832,Z2676⟩,⟨⟨Z559,Z3874,Z559,Z559⟩,(R u121 Z1276 121),(R u120 Z2057 120),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z740 71),Z3968,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1503,Z2261,(R u64 Z3161 64)⟩⟩,⟨⟨⟨Z247,Z3472,Z247,Z247⟩,⟨Z935,Z4074,Z935,Z935⟩,(R u64 Z1616 64),(R u57 Z2493 57)⟩,⟨⟨Z451,Z3710,Z451,Z451⟩,⟨(R u7 Z1135 7),(R Z4159 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1869,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R Z620 u5 5),Z3903,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1352,Z2117,(R u57 Z2919 57)⟩,⟨⟨Z771,Z4004,Z771,Z771⟩,Z1528,(R u37 Z2281 37),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z802,Z4026,Z802,Z802⟩,Z1549,Z2349⟩,⟨⟨(R u7 Z314 7),Z3569,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,Z4105,Z1023,Z1023⟩,Z1728,Z2586⟩,⟨⟨Z486,Z3775,Z486,Z486⟩,(R u120 Z1212 120),Z1931,Z2773⟩,⟨⟨Z667,Z3937,Z667,Z667⟩,(R u92 (R u84 Z1434 84) 92),Z2217,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),Z4043,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1571,Z2412⟩,⟨⟨Z360,Z3615,Z360,Z360⟩,⟨Z1067,(R Z4126 u60 60),Z1067,Z1067⟩,Z1762,Z2639⟩,⟨⟨Z523,Z3825,Z523,Z523⟩,(R u57 Z1242 57),Z2026,Z2797⟩,⟨⟨(R Z704 u110 110),Z3954,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1479,Z2241,(R u92 Z3098 92)⟩⟩,⟨⟨⟨Z156,Z3441,Z156,Z156⟩,⟨(R u84 Z902 84),(R Z4062 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1594,Z2466⟩,⟨⟨(R u65 Z415 65),Z3665,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1102,(R Z4144 u60 60),Z1102,Z1102⟩,Z1842,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R Z571 u28 28),Z3879,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1282,(R u57 Z2070 57),Z2847⟩,⟨⟨(R u71 Z748 71),Z3972,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1507,Z2265,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z267,Z3503,Z267,Z267⟩,⟨(R u84 Z944 84),Z4079,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u92 Z1638 92),(R u121 Z2516 121)⟩,⟨⟨Z455,Z3716,Z455,Z455⟩,⟨(R u7 Z1146 7),(R Z4166 u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u37 (R Z1888 u5 5) 37),(R u37 Z2716 37)⟩,⟨⟨Z629,Z3908,Z629,Z629⟩,Z1361,(R Z2142 u58 58),(R u57 Z2923 57)⟩,⟨⟨Z775,Z4009,Z775,Z775⟩,Z1532,(R u37 Z2294 37),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3334,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z807,(R Z4031 u60 60),Z807,Z807⟩,Z1553,Z2383⟩,⟨⟨(R u71 Z321 71),Z3575,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1028,Z4109,Z1028,Z1028⟩,Z1735,(R Z2593 u122 122)⟩,⟨⟨Z492,Z3782,Z492,Z492⟩,(R u84 Z1219 84),(R u101 Z1938 101),(R u120 Z2781 120)⟩,⟨⟨Z678,Z3942,Z678,Z678⟩,(R u92 (R u84 Z1440 84) 92),Z2221,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z87,Z3388,Z87,Z87⟩,⟨Z869,Z4048,Z869,Z869⟩,Z1580,Z2420⟩,⟨⟨(R u71 Z365 71),Z3632,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1075 u69 69),Z4130,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1787,Z2644⟩,⟨⟨Z538,Z3837,Z538,Z538⟩,(R u57 Z1250 57),(R u120 Z2049 120),Z2806⟩,⟨⟨(R u7 Z720 7),Z3959,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1495 u125 125),Z2253,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3449,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z906 84),Z4066,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1600,(R (R Z2482 u110 110) u128 128)⟩,⟨⟨(R u65 Z424 65),Z3675,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1120,Z4148,Z1120,Z1120⟩,Z1846,(R u120 Z2684 120)⟩,⟨⟨(R u92 Z584 92),Z3883,(R u92 Z584 92),(R u92 Z584 92)⟩,(R (R Z1311 u28 28) u58 58),Z2086,(R u120 Z2888 120)⟩,⟨⟨Z758,(R Z3977 u60 60),Z758,Z758⟩,Z1512,Z2269,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨Z285,Z3524,Z285,Z285⟩,⟨(R u84 Z952 84),Z4088,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2529 121)⟩,⟨⟨Z460,Z3724,Z460,Z460⟩,(R u71 Z1167 71),(R u101 Z1892 101),(R u101 Z2732 101)⟩,⟨⟨Z637,Z3920,Z637,Z637⟩,(R Z1365 u28 28),(R (R Z2164 u110 110) u122 122),(R u57 Z2927 57)⟩,⟨⟨Z782,(R Z4014 u60 60),Z782,Z782⟩,Z1536,Z2335,(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z794,Z4019,Z794,Z794⟩,Z1542,Z2342⟩,⟨⟨Z291,Z3545,Z291,Z291⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4098 u60 60),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,(R u101 (R u65 Z1703 65) 101),Z2548⟩,⟨⟨Z476,Z3756,Z476,Z476⟩,(R u71 Z1175 71),(R u101 (R Z1904 u69 69) 101),Z2753⟩,⟨⟨(R Z647 u69 69),Z3925,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 (R u84 Z1422 84) 92),Z2170,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3341,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z4036,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1559,Z2394⟩,⟨⟨Z334,Z3591,Z334,Z334⟩,⟨(R Z1049 u5 5),Z4115,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1753,Z2615⟩,⟨⟨Z500,Z3791,Z500,Z500⟩,(R u120 Z1224 120),(R u37 (R u7 Z1973 7) 37),(R u120 Z2790 120)⟩,⟨⟨Z686,Z3947,Z686,Z686⟩,Z1462,Z2227,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3427,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z4054,Z884,Z884⟩,Z1585,Z2432⟩,⟨⟨Z386,Z3651,Z386,Z386⟩,⟨Z1083,Z4135,Z1083,Z1083⟩,Z1818,(R (R (R Z2673 u20 20) u56 56) u60 60)⟩,⟨⟨Z548,Z3866,Z548,Z548⟩,(R u121 Z1270 121),(R u120 Z2054 120),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z733 71),Z3965,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1500,Z2258,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3465,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z915,Z4071,Z915,Z915⟩,(R u64 Z1610 64),(R (R Z2487 u110 110) u128 128)⟩,⟨⟨Z443,Z3706,Z443,Z443⟩,⟨Z1126,(R Z4155 u60 60),Z1126,Z1126⟩,Z1866,(R u84 Z2689 84)⟩,⟨⟨Z602,Z3898,Z602,Z602⟩,(R u92 Z1326 92),(R u121 Z2106 121),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z768,Z4001,Z768,Z768⟩,Z1517,Z2275,Z3254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,Z4023,Z798,Z798⟩,Z1546,Z2346⟩,⟨⟨(R u7 Z304 7),Z3564,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z4102,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,Z1724,(R Z2566 u58 58)⟩,⟨⟨Z483,Z3760,Z483,Z483⟩,(R (R Z1205 u20 20) u56 56),(R u37 Z1911 37),Z2770⟩,⟨⟨Z657,(R Z3934 u60 60),Z657,Z657⟩,(R u92 (R u84 Z1429 84) 92),Z2195,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),Z4040,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1564,Z2406⟩,⟨⟨(R u7 Z341 7),Z3612,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1058,Z4120,Z1058,Z1058⟩,Z1758,Z2620⟩,⟨⟨Z514,Z3820,Z514,Z514⟩,(R u120 Z1228 120),(R u101 (R u71 Z1999 71) 101),(R u120 Z2794 120)⟩,⟨⟨(R Z701 u110 110),Z3951,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1474,Z2234,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z141,Z3436,Z141,Z141⟩,⟨Z895,Z4058,Z895,Z895⟩,Z1590,(R u64 Z2447 64)⟩,⟨⟨(R u1 Z398 1),Z3658,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1098,Z4140,Z1098,Z1098⟩,Z1834,(R u84 Z2677 84)⟩,⟨⟨(R Z567 u28 28),Z3875,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1277 121),Z2059,(R u120 Z2839 120)⟩,⟨⟨(R u71 Z742 71),Z3969,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1504,Z2262,Z3168⟩⟩,⟨⟨⟨Z259,Z3477,Z259,Z259⟩,⟨(R Z938 u20 20),(R Z4076 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u64 Z1626 64),(R u57 Z2497 57)⟩,⟨⟨Z452,Z3712,Z452,Z452⟩,⟨(R u7 Z1139 7),Z4160,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z1870,(R u84 Z2693 84)⟩,⟨⟨(R Z621 u5 5),Z3904,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1355,(R Z2138 u58 58),(R u57 Z2920 57)⟩,⟨⟨Z772,Z4005,Z772,Z772⟩,Z1529,(R u37 Z2285 37),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3331,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z803,Z4027,Z803,Z803⟩,Z1550,Z2351⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3570,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1024,Z4106,Z1024,Z1024⟩,Z1729,(R Z2588 u122 122)⟩,⟨⟨Z487,Z3776,Z487,Z487⟩,(R u84 Z1213 84),(R u101 Z1932 101),(R Z2776 u56 56)⟩,⟨⟨Z673,Z3938,Z673,Z673⟩,(R u92 (R u84 Z1435 84) 92),Z2218,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3384,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),Z4044,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1572,Z2414⟩,⟨⟨(R u71 Z361 71),Z3616,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1070 u69 69),(R Z4127 u60 60),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1763,Z2641⟩,⟨⟨Z526,Z3830,Z526,Z526⟩,(R u57 Z1244 57),Z2029,Z2798⟩,⟨⟨Z705,Z3955,Z705,Z705⟩,Z1485,Z2250,(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨Z159,Z3443,Z159,Z159⟩,⟨(R u84 Z903 84),Z4063,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1595,Z2468⟩,⟨⟨(R u65 Z418 65),Z3666,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1109,Z4145,Z1109,Z1109⟩,Z1843,Z2681⟩,⟨⟨(R Z572 u28 28),Z3880,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1288,(R u57 Z2074 57),Z2850⟩,⟨⟨(R u71 Z749 71),Z3973,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1508,Z2266,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3505,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u84 Z947 84),Z4085,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u92 Z1644 92),(R u121 Z2519 121)⟩,⟨⟨Z456,Z3718,Z456,Z456⟩,⟨(R u7 Z1149 7),Z4167,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u101 Z1889 101),(R u37 Z2719 37)⟩,⟨⟨Z631,Z3909,Z631,Z631⟩,(R Z1362 u28 28),(R Z2143 u58 58),(R u57 Z2924 57)⟩,⟨⟨Z776,Z4010,Z776,Z776⟩,Z1533,(R u101 Z2317 101),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3335,Z35,Z35⟩,⟨Z809,Z4032,Z809,Z809⟩,Z1554,Z2385⟩,⟨⟨(R u71 Z327 71),Z3577,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1030,(R Z4111 u60 60),Z1030,Z1030⟩,Z1749,Z2594⟩,⟨⟨Z493,Z3783,Z493,Z493⟩,(R u84 Z1220 84),(R u101 Z1941 101),(R u120 Z2783 120)⟩,⟨⟨Z679,Z3943,Z679,Z679⟩,(R u92 Z1443 92),Z2222,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3390,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z873,Z4049,Z873,Z873⟩,Z1581,Z2421⟩,⟨⟨(R u71 Z367 71),Z3635,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1076,Z4131,Z1076,Z1076⟩,Z1799,Z2645⟩,⟨⟨Z540,Z3840,Z540,Z540⟩,(R u57 Z1251 57),Z2050,Z2817⟩,⟨⟨(R u7 Z722 7),Z3961,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1496 u125 125),Z2254,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z180,Z3452,Z180,Z180⟩,⟨Z907,Z4067,Z907,Z907⟩,Z1604,(R Z2483 u110 110)⟩,⟨⟨(R u65 Z430 65),Z3689,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1121,(R Z4150 u60 60),Z1121,Z1121⟩,Z1849,(R u120 Z2685 120)⟩,⟨⟨(R u92 Z588 92),Z3888,(R u92 Z588 92),(R u92 Z588 92)⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2093 121),(R u120 Z2889 120)⟩,⟨⟨Z759,Z3978,Z759,Z759⟩,Z1513,Z2271,Z3211⟩⟩,⟨⟨⟨Z287,Z3527,Z287,Z287⟩,⟨Z958,Z4089,Z958,Z958⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2532 121)⟩,⟨⟨Z467,Z3746,Z467,Z467⟩,(R u71 Z1169 71),(R u101 Z1895 101),(R u101 Z2736 101)⟩,⟨⟨Z638,Z3921,Z638,Z638⟩,(R Z1366 u28 28),(R (R Z2166 u110 110) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z785,Z4015,Z785,Z785⟩,Z1538,Z2336,(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486812 ok2486812)
