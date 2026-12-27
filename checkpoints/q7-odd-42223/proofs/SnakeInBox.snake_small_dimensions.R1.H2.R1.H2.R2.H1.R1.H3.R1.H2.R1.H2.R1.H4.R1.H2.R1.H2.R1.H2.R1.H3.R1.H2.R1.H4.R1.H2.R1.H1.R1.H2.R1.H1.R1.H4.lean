import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2395718 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (lf 89464347826474012186542088) (lf 119311307415701) (lf 141303419347121)) (node (node (lf 647215) (lf 125356540198966) (lf 647215) (lf 647215)) (lf 3691405347) (lf 123160135155924) (lf 8523833451)) (node (node (lf 12282159251) (lf 16107143280) (lf 12282159251) (lf 12282159251)) (lf 2105521) (lf 13134550210374361710628) (lf 3211543)) (node (lf 123705863905425) (lf 5436448837) (lf 9224444023324234498218) (lf 3424597))) (node (node (node (lf 4630585349) (lf 14227767303) (lf 4630585349) (lf 4630585349)) (lf 129204361715875) (lf 1777753) (lf 811091)) (node (node (lf 3288604689) (lf 1597519) (lf 3288604689) (lf 3288604689)) (lf 1499191) (lf 17114587355) (lf 14093884496544902398014)) (node (lf 972861642219094152) (lf 55531042021381) (lf 108203214782563847118798886) (lf 3227943)) (node (lf 2751766563) (lf 14832738445) (lf 132507057873125) (lf 3514795))) (node (node (node (lf 319495) (lf 10201022488) (lf 319495) (lf 319495)) (lf 4228243495) (lf 6376104027) (lf 1859795)) (node (node (lf 14161191059) (lf 14227767375) (lf 14161191059) (lf 14161191059)) (lf 3825655849) (lf 123710025179297) (lf 17249067249)) (node (lf 1279072873453092876) (lf 15637995717) (lf 57731273498665) (lf 3309881)) (node (lf 25841275035683) (lf 12396716465226540220432) (lf 69826438291503) (lf 3244399))) (node (node (node (lf 92919001391241) (lf 11274936360) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688745) (lf 53332555817045) (lf 17114783927)) (node (node (lf 14295441557) (lf 126458065109076) (lf 14295441557) (lf 14295441557)) (lf 69823216672815) (lf 6913024035) (lf 3449251)) (node (lf 14966579351) (lf 647245) (lf 15638241449) (lf 3342663)) (node (lf 127005875314855) (lf 1794259) (lf 62129856946257) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (lf 97318121824393) (lf 9003002018649834406036) (lf 9445818464107210014896)) (node (node (lf 1433745) (lf 139650191573046) (lf 1433745) (lf 1433745)) (lf 1499315) (lf 1826911) (lf 8255135803)) (node (lf 48929945346069) (lf 565315) (lf 130307497681061) (lf 3408153)) (node (lf 1335331) (lf 6241755205) (lf 7584194667) (lf 3490139))) (node (node (node (lf 4630814725) (lf 15301640199) (lf 4630814725) (lf 4630814725)) (lf 7315267627) (lf 6510288921) (lf 2023669)) (node (node (lf 10805715081) (lf 15033172035) (lf 10805715081) (lf 10805715081)) (lf 93696104730989123407855654) (lf 1843297) (lf 141304358985951)) (node (lf 3959676955) (lf 15369609413) (lf 131407277777063) (lf 3457321)) (node (lf 6778331173) (lf 778319) (lf 130307833233612) (lf 3375461))) (node (node (node (lf 1368199) (lf 13892780056) (lf 1368199) (lf 1368199)) (lf 11879702695) (lf 6107586587) (lf 16443547861)) (node (node (lf 46730922074131) (lf 15301640271) (lf 46730922074131) (lf 46730922074131)) (lf 34638576050203) (lf 123709890961569) (lf 3162371)) (node (lf 4228128799) (lf 14027366537) (lf 7584161893) (lf 3440955)) (node (lf 56628003282983) (lf 132506252353741) (lf 132507192090855) (lf 3342703))) (node (node (node (lf 6198790635083801870468) (lf 125355600674856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695639569) (lf 6241869909) (lf 7986815033)) (node (node (lf 17044108140563) (lf 125359358771296) (lf 17044108140563) (lf 17044108140563)) (lf 17114325175) (lf 15369789603) (lf 3383707)) (node (lf 2214846489) (lf 12175328519692063703106) (lf 7449976939) (lf 3260747)) (node (lf 127005875364007) (lf 48933972369477) (lf 13577312605488510992432) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 11275395112) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 14967054487) (lf 9445818463007429755056)) (node (node (lf 1695903) (lf 1695802) (lf 1695903) (lf 1695903)) (lf 12282388627) (lf 12913153249393756454942) (lf 1711436586065690716)) (node (lf 84628054252200188107210772) (lf 1614019) (lf 8707908163813707907236) (lf 3277083)) (node (lf 87650737709102135901454371) (lf 100344827939109294114897932) (lf 62129722662989) (lf 3277151))) (node (node (node (lf 10000375941) (lf 16107044871) (lf 10000375941) (lf 10000375941)) (lf 1351139265060618276) (lf 1843417) (lf 2007219)) (node (node (lf 14027071633) (lf 15435874371) (lf 14027071633) (lf 14027071633)) (lf 93696104730988573316399126) (lf 12986944728738600517712) (lf 140203773386943)) (node (lf 10604470418) (lf 15369543813) (lf 9076870068535266394278) (lf 3522861)) (node (lf 125905424130211) (lf 1827023) (lf 69826572574827) (lf 3539301))) (node (node (node (lf 22541666230281) (lf 126454038577176) (lf 22541666230281) (lf 22541666230281)) (lf 12819226795) (lf 16846135515) (lf 1040503)) (node (node (lf 46730922074117) (lf 16107044943) (lf 46730922074117) (lf 46730922074117)) (lf 11585104749883086422042) (lf 9445746397716005126304) (lf 3227907)) (node (lf 4228112407) (lf 14564335753) (lf 132506789404901) (lf 3178821)) (node (lf 88858040197222780681601030) (lf 132506252353681) (lf 140203907735727) (lf 3457393))) (node (node (node (lf 106501) (lf 139649252048936) (lf 106501) (lf 106501)) (lf 16174686383) (lf 6510321749) (lf 206716105588792)) (node (node (lf 10256632915856606773254) (lf 139653010145376) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 140200551833759) (lf 8634112179769926238370) (lf 3326217)) (node (lf 6509830169) (lf 1925325) (lf 109412288176133265261609002) (lf 3178833)) (node (lf 8486322024707295297670) (lf 12544200349672429731908) (lf 141303419363565) (lf 3391869)))) (node (node (node (node (lf 1597603) (lf 1105978) (lf 1597603) (lf 1597603)) (lf 3959808043) (lf 1108007568621060246) (lf 974899)) (node (node (lf 5435957261) (lf 15435874362) (lf 5435957261) (lf 5435957261)) (lf 2007205) (lf 123710025195679) (lf 208915598770268)) (node (lf 88520954929301) (lf 1613893) (lf 1892455) (lf 3359011)) (node (lf 12013854883) (lf 14832738501) (lf 7584194637) (lf 3375457))) (node (node (node (lf 13221798021) (lf 17046683655) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 123709622493337) (lf 2023603)) (node (node (lf 1543675923) (lf 1015875) (lf 1543675923) (lf 1543675923)) (lf 1107989974220161174) (lf 12986944728738332016672) (lf 9445881521099197104318)) (node (lf 6241394715) (lf 1630279) (lf 9076870067985174806694) (lf 3408183)) (node (lf 125905424130181) (lf 53331750395921) (lf 69826572574767) (lf 3457383))) (node (node (node (lf 9731907717) (lf 100066832859176) (lf 9731907717) (lf 9731907717)) (lf 8781505959783715651750) (lf 14698569883) (lf 8523800631)) (node (node (lf 117108257235091) (lf 17046683727) (lf 117108257235091) (lf 117108257235091)) (lf 34638576148511) (lf 6913040483) (lf 3293443)) (node (lf 12819112095) (lf 1044949476048404616) (lf 132506789404841) (lf 3162439)) (node (lf 100616656707747) (lf 12470404363979179180050) (lf 8855513644349823500462) (lf 3424627))) (node (node (node (lf 385041) (lf 12214460470) (lf 385041) (lf 385041)) (lf 16174686353) (lf 8389369941) (lf 8523849851)) (node (node (lf 10671562903) (lf 139653278580836) (lf 10671562903) (lf 10671562903)) (lf 2105535) (lf 55531981545509) (lf 3260687)) (node (lf 10805829785) (lf 1925315) (lf 15906726059) (lf 3293521)) (node (lf 57728185999397) (lf 12544200349672429617172) (lf 132507191877809) (lf 3506557))))) (node (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (lf 89464347826477860678582280) (lf 121510330671253) (lf 132507057660081)) (node (node (lf 9961593105864873607174) (lf 126456051843126) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405331) (lf 123160135155916) (lf 8523833435)) (node (node (lf 12282224791) (lf 139654083887216) (lf 12282224791) (lf 12282224791)) (lf 2105505) (lf 13134568224772871192612) (lf 3227927)) (node (lf 15100813465) (lf 6241787981) (lf 1941613) (lf 3473749))) (node (node (node (lf 4630618117) (lf 14228185172) (lf 4630618117) (lf 4630618117)) (lf 11678343330) (lf 6510288981) (lf 811059)) (node (node (lf 5436088337) (lf 1695939) (lf 5436088337) (lf 5436088337)) (lf 34638441930791) (lf 140202699612319) (lf 14093884496544365527102)) (node (lf 972865490711134344) (lf 11953868503918561476612) (lf 108203214755541699262988326) (lf 3309863)) (node (lf 55528088969251) (lf 8707854109071898083468) (lf 132507057823949) (lf 3195235))) (node (node (node (lf 581639) (lf 10201096216) (lf 581639) (lf 581639)) (lf 7449468967) (lf 6241869907) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 14228774996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825655833) (lf 123710025113761) (lf 17249067233)) (node (lf 1279072873855746060) (lf 13356277897) (lf 7584161895) (lf 3326265)) (node (lf 30239321546787) (lf 15101206733) (lf 110620845065368920025317422) (lf 3260783))) (node (node (node (lf 10268844169) (lf 13892911144) (lf 10268844169) (lf 10268844169)) (lf 3288670225) (lf 68725987057755) (lf 2023655)) (node (node (lf 14295408773) (lf 131955623329876) (lf 14295408773) (lf 14295408773)) (lf 69823216672799) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 14966841503) (lf 745549) (lf 16175145129) (lf 3162443)) (node (lf 100617059360931) (lf 1728659) (lf 62129856913489) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 10200743943) (lf 1204357) (lf 1204357)) (lf 97318121808009) (lf 9002984002601856041108) (lf 8892402629997261095088)) (node (node (lf 1302663) (lf 548922) (lf 1302663) (lf 1302663)) (lf 1466531) (lf 69825498701915) (lf 17114816747)) (node (lf 48929945346057) (lf 581699) (lf 130307766132901) (lf 3473689)) (node (lf 2617548835) (lf 7315497029) (lf 7315742821) (lf 3162463))) (node (node (node (lf 10000343173) (lf 15301927012) (lf 10000343173) (lf 10000343173)) (lf 2885984269) (lf 15101272277) (lf 2056437)) (node (node (lf 11879456905) (lf 15033983072) (lf 11879456905) (lf 11879456905)) (lf 93696104730989123407855638) (lf 53332690018385) (lf 141304358887647)) (node (lf 3959644179) (lf 13758931077) (lf 131407143526567) (lf 3522857)) (node (lf 55528088969221) (lf 909391) (lf 131957302001868) (lf 3391845))) (node (node (node (lf 1630343) (lf 116558433779736) (lf 1630343) (lf 1630343)) (lf 12819243183) (lf 104576584825608357357961242) (lf 2007269)) (node (node (lf 5704425491) (lf 15302516836) (lf 5704425491) (lf 5704425491)) (lf 11585104751532957909034) (lf 9445746397716005191888) (lf 3187075)) (node (lf 6375612447) (lf 15638143173) (lf 62129454227497) (lf 3522875)) (node (lf 56628540153895) (lf 16175079633) (lf 140203907735787) (lf 3375473))) (node (node (node (lf 1155085) (lf 126455112319016) (lf 1155085) (lf 1155085)) (lf 11216124826914795094032) (lf 8389369947) (lf 7047159865)) (node (node (lf 30238247673875) (lf 126458870415456) (lf 30238247673875) (lf 30238247673875)) (lf 17114325167) (lf 15772475619) (lf 3178761)) (node (lf 6509830175) (lf 1695949) (lf 7315742819) (lf 3342667)) (node (lf 6715398561535624495238) (lf 46734814781461) (lf 13577312605488242360368) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 12214255623) (lf 1335431) (lf 1335431)) (lf 1044931881915957384) (lf 14966907031) (lf 1007735)) (node (node (lf 1695919) (lf 14227767354) (lf 1695919) (lf 1695919)) (lf 1466533) (lf 12913288357382577569822) (lf 208915598884972)) (node (lf 84628054252196339615170568) (lf 1630403) (lf 9003056068993060733092) (lf 3522845)) (node (lf 11208532131) (lf 14027432133) (lf 7584194661) (lf 3293535))) (node (node (node (lf 13221601413) (lf 16107233392) (lf 13221601413) (lf 13221601413)) (lf 1351139265060618252) (lf 15101272217) (lf 2056439)) (node (node (lf 14027202705) (lf 15436636262) (lf 14027202705) (lf 14027202705)) (lf 105015642742935) (lf 106389051217826615441096736) (lf 9445881521099734106334)) (node (lf 14631026843) (lf 125908377247941) (lf 8781695141208057757862) (lf 3359023)) (node (lf 15369281699) (lf 1958095) (lf 62129856929839) (lf 3359079))) (node (node (node (lf 9739988966106397196292) (lf 131951596797976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819226791) (lf 14832853147) (lf 974951)) (node (node (lf 5704425477) (lf 16107823216) (lf 5704425477) (lf 5704425477)) (lf 94905178124557991190806554) (lf 9445746397715736690848) (lf 3252619)) (node (lf 6375596055) (lf 15638077577) (lf 15638257893) (lf 3195205)) (node (lf 88859811084653856798556166) (lf 1728595) (lf 140203773485287) (lf 3482023))) (node (node (node (lf 630797) (lf 12214288438) (lf 630797) (lf 630797)) (lf 11879653521) (lf 6510321741) (lf 1693418338057388088)) (node (node (lf 100615582834835) (lf 126459138850916) (lf 100615582834835) (lf 100615582834835)) (lf 1144019320927797406) (lf 1876069) (lf 3162383)) (node (lf 6509830161) (lf 1794255) (lf 16040960235) (lf 3211601)) (node (lf 1384489) (lf 12544200349672429731860) (lf 132507192107217) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 1597575) (lf 873787397950718084) (lf 873787397950718084)) (lf 7181033515) (lf 1108004269683425430) (lf 1007715)) (node (node (lf 2214731785) (lf 16107044922) (lf 2214731785) (lf 2214731785)) (lf 2007189) (lf 17114603743) (lf 2089087)) (node (lf 88520954929289) (lf 55531042086981) (lf 61029942616163) (lf 3424547)) (node (lf 15235080355) (lf 15906480325) (lf 8389501029) (lf 3408225))) (node (node (node (lf 7231862348606289805445) (lf 17046757502) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228259887) (lf 14564368537) (lf 2056419)) (node (node (lf 1812127763) (lf 1597564) (lf 1812127763) (lf 1812127763)) (lf 1107986125593821334) (lf 12986944727638820388896) (lf 9445881518900173848766)) (node (lf 6241345557) (lf 1468216364241534982) (lf 1908841) (lf 3473719)) (node (lf 15369281669) (lf 62127843418129) (lf 69826438324327) (lf 3359083))) (node (node (node (lf 92919001325701) (lf 11274764328) (lf 92919001325701) (lf 92919001325701)) (lf 1450033) (lf 16846119067) (lf 7986798647)) (node (node (lf 14295408787) (lf 17047347326) (lf 14295408787) (lf 14295408787)) (lf 69823216705591) (lf 7181475939) (lf 3326211)) (node (lf 14966595743) (lf 1044953874094915720) (lf 15638257833) (lf 3211591)) (node (lf 127004935774371) (lf 1745107) (lf 9372026984762365821102) (lf 3252619))) (node (node (node (lf 647185) (lf 13893025846) (lf 647185) (lf 647185)) (lf 1080961229026295952) (lf 8389369933) (lf 8389615723)) (node (node (lf 12282175639) (lf 131956831289446) (lf 12282175639) (lf 12282175639)) (lf 17248542897) (lf 59930162274341) (lf 3293455)) (node (lf 123705863954585) (lf 1925339) (lf 16040943843) (lf 3342673)) (node (lf 57728186064937) (lf 121510599237843) (lf 141303419347177) (lf 3539325))))) (node (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (lf 89464347826477860678565896) (lf 9003002018649834406084) (lf 141303419314353)) (node (node (lf 1187975) (lf 131953610063926) (lf 1187975) (lf 1187975)) (lf 3959840803) (lf 121510666338508) (lf 8523833403)) (node (node (lf 6715326495144419672198) (lf 17046683772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 17248428193) (lf 13134568226422339960868) (lf 3277079)) (node (lf 15100813457) (lf 7315529805) (lf 62129722712165) (lf 3490133))) (node (node (node (lf 2483200005) (lf 15033171975) (lf 2483200005) (lf 2483200005)) (lf 15704899755) (lf 53332287332377) (lf 679987)) (node (node (lf 5436219409) (lf 14227767363) (lf 5436219409) (lf 5436219409)) (lf 34638441930775) (lf 17114587295) (lf 14093884494345342271550)) (node (lf 972865490711117960) (lf 11953940561512599404548) (lf 108203214782563847118569510) (lf 3326247)) (node (lf 6778298403) (lf 663631) (lf 131957302051044) (lf 3228003))) (node (node (node (lf 1122439) (lf 13087473688) (lf 1122439) (lf 1122439)) (lf 7449600047) (lf 6241869851) (lf 1728691)) (node (node (lf 1220629) (lf 15033172047) (lf 1220629) (lf 1220629)) (lf 3825541145) (lf 123709890961617) (lf 17248952545)) (node (lf 1302559) (lf 14564335815) (lf 62129454243881) (lf 3359035)) (node (lf 56627600613411) (lf 16174948557) (lf 110621361578709332567638062) (lf 3285391))) (node (node (node (lf 11342585993) (lf 116559507521576) (lf 11342585993) (lf 11342585993)) (lf 7583703081) (lf 6510321755) (lf 16577781943)) (node (node (lf 954846693886673028) (lf 14228095060) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819292335) (lf 15504023779) (lf 3514795)) (node (lf 8191210140627843104918) (lf 745551) (lf 1080992019110461608) (lf 3195211)) (node (lf 127005338427555) (lf 14698569875) (lf 62129856913457) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 10201653272) (lf 1335429) (lf 1335429)) (lf 792726454291169416) (lf 9003002017000365523092) (lf 9445818464107209818288)) (node (node (lf 1433735) (lf 1597498) (lf 1433735) (lf 1433735)) (lf 1466515) (lf 53332690034719) (lf 17114816731)) (node (lf 48932092911641) (lf 680003) (lf 9003074085041039229124) (lf 3490073)) (node (lf 6644080675) (lf 5167947789) (lf 8389501035) (lf 3211615))) (node (node (node (lf 11074084997) (lf 15435874311) (lf 11074084997) (lf 11074084997)) (lf 7315218469) (lf 1777877) (lf 2007267)) (node (node (lf 14026940553) (lf 15301640259) (lf 14026940553) (lf 14026940553)) (lf 93696104703966975552176150) (lf 53332690018337) (lf 140204578824415)) (node (lf 6107389979) (lf 15369674949) (lf 131407143297191) (lf 3440941)) (node (lf 6778298373) (lf 1712335) (lf 1957999) (lf 3424613))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 14967087323) (lf 2007253)) (node (node (lf 1677893637) (lf 15435874383) (lf 1677893637) (lf 1677893637)) (lf 11585104751532957909018) (lf 8302034753247350751392) (lf 3195139)) (node (lf 2080595991) (lf 14564237449) (lf 7047258153) (lf 3350935)) (node (lf 56628540137507) (lf 15101206673) (lf 140203907735783) (lf 3408241))) (node (node (node (lf 139277) (lf 131952670539816) (lf 139277) (lf 139277)) (lf 11879702697) (lf 53332555767885) (lf 206716105719896)) (node (node (lf 30238650343447) (lf 131956428636256) (lf 30238650343447) (lf 30238650343447)) (lf 17114325151) (lf 15504007331) (lf 3211529)) (node (lf 53328528793625) (lf 1679555) (lf 7449960547) (lf 3457357)) (node (lf 8486285992611741450374) (lf 51133264076869) (lf 13577312604388730732592) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 12214919222) (lf 1335443) (lf 1335443)) (lf 1044931881915941000) (lf 1108007568621060294) (lf 974947)) (node (node (lf 927837191354318982) (lf 15033172026) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466517) (lf 15101321435) (lf 208915598884956)) (node (lf 84628054252200188107210760) (lf 1728707) (lf 9003074083391570215076) (lf 3178785)) (node (lf 12013838499) (lf 14832771277) (lf 68727060930637) (lf 3318163))) (node (node (node (lf 11074183301) (lf 1015815) (lf 11074183301) (lf 11074183301)) (lf 1351139264657915916) (lf 1777817) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 16107044931) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 855784546461073558) (lf 12986944728738600517664) (lf 9445881521099734106302)) (node (lf 2214813717) (lf 125908377182341) (lf 9076843046387410583718) (lf 3178801)) (node (lf 11342749829) (lf 1712209) (lf 69826572574823) (lf 3408231))) (node (node (node (lf 9740061023700435124228) (lf 10201563160) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452263) (lf 14967070931) (lf 974903)) (node (node (lf 10182981044251920580612) (lf 1015887) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1564735) (lf 9445746396616225063072) (lf 3260675)) (node (lf 6375858207) (lf 1044953874766020804) (lf 128108608659625) (lf 3227973)) (node (lf 88859811120685952352403462) (lf 6107603027) (lf 140203773485231) (lf 3359091))) (node (node (node (lf 9664831620) (lf 12214362166) (lf 9664831620) (lf 9664831620)) (lf 16174686377) (lf 8389402717) (lf 206715166064696)) (node (node (lf 10268893331) (lf 131956697071716) (lf 10268893331) (lf 10268893331)) (lf 1564849) (lf 57731139264581) (lf 3211535)) (node (lf 53328528744465) (lf 1925327) (lf 15906726115) (lf 3244369)) (node (lf 31339370061863) (lf 12544182333624451366932) (lf 132507192107185) (lf 3441021)))) (node (node (node (node (lf 1409359877) (lf 1105999) (lf 1409359877) (lf 1409359877)) (lf 3959775267) (lf 1108007568620961942) (lf 1007699)) (node (node (lf 3288473609) (lf 1015866) (lf 3288473609) (lf 3288473609)) (lf 16443023509) (lf 15101321375) (lf 14093884496544902529118)) (node (lf 720660063086346376) (lf 46734412128261) (lf 61029942616103) (lf 3162407)) (node (lf 8338730055520019054755) (lf 13758931085) (lf 7315693645) (lf 3440993))) (node (node (node (lf 73735) (lf 92369177608216) (lf 73735) (lf 73735)) (lf 7449485359) (lf 15101272217) (lf 2056403)) (node (node (lf 10134659219) (lf 17046683715) (lf 10134659219) (lf 10134659219)) (lf 1107989974220062870) (lf 123710025212113) (lf 9408965512754617893054)) (node (lf 6241345549) (lf 1892551) (lf 62129454243941) (lf 3522871)) (node (lf 1026913085091496068) (lf 62128917192721) (lf 61030076833839) (lf 3441003))) (node (node (node (lf 10268778629) (lf 11274838056) (lf 10268778629) (lf 10268778629)) (lf 3288719401) (lf 9224371956933029675162) (lf 17114783975)) (node (node (lf 10268876933) (lf 123159530176596) (lf 10268876933) (lf 10268876933)) (lf 69823216705583) (lf 6778806307) (lf 3350935)) (node (lf 12819095707) (lf 1044953874766020744) (lf 16175145189) (lf 3227975)) (node (lf 100617059377319) (lf 14698586323) (lf 9372022478413690945710) (lf 3375481))) (node (node (node (lf 385055) (lf 116560447045686) (lf 385055) (lf 385055)) (lf 1466419) (lf 123709890978005) (lf 8389615707)) (node (node (lf 100615985488019) (lf 15436054630) (lf 100615985488019) (lf 100615985488019)) (lf 17248542881) (lf 13134568226422340206660) (lf 3326223)) (node (lf 15100813471) (lf 1053962173398220994) (lf 16846282987) (lf 3342675)) (node (lf 89464347826477860678582308) (lf 121510330785989) (lf 132507057856721) (lf 3359103))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 8117540287063797563540) (lf 9445818464107210014928)) (node (node (lf 1302673) (lf 12214829110) (lf 1302673) (lf 1302673)) (lf 3959840787) (lf 123160135106764) (lf 8255266875)) (node (lf 1253401) (lf 140750240481440) (lf 130307766132963) (lf 3326231)) (node (lf 1008894837821472912) (lf 5436448781) (lf 68727060930667) (lf 3359067))) (node (node (node (lf 4630683653) (lf 15033491552) (lf 4630683653) (lf 4630683653)) (lf 3288686629) (lf 5973385241) (lf 13651140118577370775602)) (node (node (lf 11879456909) (lf 14228676692) (lf 11879456909) (lf 11879456909)) (lf 93694038668630720082395158) (lf 9371954918371161129118) (lf 115457101795695841518534718)) (node (lf 1269787) (lf 14295867589) (lf 128108608643239) (lf 3408169)) (node (lf 2751766533) (lf 647239) (lf 131957302051020) (lf 3342691))) (node (node (node (lf 1237127) (lf 10201194520) (lf 1237127) (lf 1237127)) (lf 91277957943850287122169894) (lf 6376087579) (lf 9224480056518695862450)) (node (node (lf 1677893651) (lf 15034081376) (lf 1677893651) (lf 1677893651)) (lf 1405154423445192728) (lf 141302345474265) (lf 141304291786976)) (node (lf 2214846487) (lf 14564253833) (lf 7047274537) (lf 3391803)) (node (lf 30239724216359) (lf 14027432081) (lf 110621361574202983892762670) (lf 3309935))) (node (node (node (lf 11342651529) (lf 123156577386536) (lf 11342651529) (lf 11342651529)) (lf 7583703057) (lf 68725718605909) (lf 2023607)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 12819292319) (lf 15772459235) (lf 3547567)) (node (lf 1318945) (lf 876623) (lf 1925227) (lf 3244363)) (node (lf 127005875298467) (lf 1744981) (lf 13577312605488510992464) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 11274616839) (lf 1597573) (lf 1597573)) (lf 1044931881915957412) (lf 9003002018649834291348) (lf 9445818464106941382832)) (node (node (lf 1433759) (lf 647226) (lf 1433759) (lf 1433759)) (lf 12282388643) (lf 69825498701855) (lf 139654822969562)) (node (lf 84628054144109948558278664) (lf 811075) (lf 9003074085041039229092) (lf 3522841)) (node (lf 2886000675) (lf 7315628109) (lf 68727060930661) (lf 3244383))) (node (node (node (lf 13221568645) (lf 15436144742) (lf 13221568645) (lf 13221568645)) (lf 1351106279309082636) (lf 14564368537) (lf 2007251)) (node (node (lf 11879587985) (lf 15302418532) (lf 11879587985) (lf 11879587985)) (lf 93696104730989123407757334) (lf 53332555735073) (lf 140204310388927)) (node (lf 10404369013426501148690) (lf 14295801989) (lf 9076870068535266394310) (lf 3457325)) (node (lf 11342749859) (lf 1695943) (lf 62129856929895) (lf 3457381))) (node (node (node (lf 22541666164741) (lf 125354526933016) (lf 22541666164741) (lf 22541666164741)) (lf 11745452199) (lf 14832853203) (lf 2023543)) (node (node (lf 5704458261) (lf 15436734566) (lf 5704458261) (lf 5704458261)) (lf 11585104751532957843482) (lf 9445746397716005191840) (lf 3219847)) (node (lf 6375596059) (lf 15637979273) (lf 7584161833) (lf 3547567)) (node (lf 56628540203047) (lf 16174948497) (lf 132507192058031) (lf 3441009))) (node (node (node (lf 5167521805) (lf 11275305000) (lf 5167521805) (lf 5167521805)) (lf 132503030849705) (lf 68725987057749) (lf 206716105719864)) (node (node (lf 10256524826167014998022) (lf 15033401440) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 140200551833775) (lf 15772442787) (lf 3227913)) (node (lf 2214797329) (lf 1794253) (lf 7449960491) (lf 3490125)) (node (lf 8486322024707362447494) (lf 51132995510293) (lf 132507192107241) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 475143) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 999917878626533526) (lf 974931)) (node (node (lf 1187857) (lf 15301640250) (lf 1187857) (lf 1187857)) (lf 1351829) (lf 140202833862875) (lf 1711436586065690716)) (node (lf 84628054252200188107194376) (lf 1859779) (lf 9003074085041038983332) (lf 3277089)) (node (lf 15235063971) (lf 15906513101) (lf 8389533805) (lf 3342687))) (node (node (node (lf 13221666949) (lf 1106044) (lf 13221666949) (lf 13221666949)) (lf 1351139265060569100) (lf 15101272277) (lf 2023635)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (lf 1107989974220161190) (lf 12986944728738600452128) (lf 9445881521099733975230)) (node (lf 2214813709) (lf 8412670172895966150788) (lf 9076870068535266164902) (lf 3359031)) (node (lf 15369314469) (lf 62128917192781) (lf 62129856897071) (lf 3424615))) (node (node (node (lf 92918464454789) (lf 139648178307096) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 16846151899) (lf 8523800679)) (node (node (lf 10268876947) (lf 1695868) (lf 10268876947) (lf 10268876947)) (lf 34638576148527) (lf 1859683) (lf 3285391)) (node (lf 10805829783) (lf 972891882010476680) (lf 16175145191) (lf 3293509)) (node (lf 96218610196643) (lf 5704933395) (lf 140203773452463) (lf 3391859))) (node (node (node (lf 13691363460) (lf 13087719478) (lf 13691363460) (lf 13691363460)) (lf 132503030800529) (lf 6241820749) (lf 2056315)) (node (node (lf 100615985504407) (lf 15301836900) (lf 100615985504407) (lf 100615985504407)) (lf 1564833) (lf 59930162520133) (lf 3244303)) (node (lf 10625756950164884619280) (lf 1794243) (lf 16846266603) (lf 3260753)) (node (lf 57728185999399) (lf 12544200348022960848916) (lf 132507192074417) (lf 3473789)))) (node (node (node (node (lf 2483101701) (lf 1695879) (lf 2483101701) (lf 2483101701)) (lf 7181131819) (lf 1108007568218308758) (lf 1007667)) (node (node (lf 5435957257) (lf 17046683706) (lf 5435957257) (lf 5435957257)) (lf 134152365310100) (lf 140202833862815) (lf 14093884496544902529086)) (node (lf 972865490711134356) (lf 55530505150469) (lf 108203214782563847118798918) (lf 3211559)) (node (lf 1351717) (lf 15906611405) (lf 8389501005) (lf 3490145))) (node (node (node (lf 188423) (lf 100065759117336) (lf 188423) (lf 188423)) (lf 7449468971) (lf 1794139) (lf 2056371)) (node (node (lf 10403094675) (lf 17047249022) (lf 10403094675) (lf 10403094675)) (lf 31339772715033) (lf 123710025212065) (lf 141304358904033)) (node (lf 1279072873855795220) (lf 14027382981) (lf 7047274597) (lf 3277113)) (node (lf 1368103) (lf 12396644407632502292496) (lf 69826438324271) (lf 3211631))) (node (node (node (lf 11342520453) (lf 13087604776) (lf 11342520453) (lf 11342520453)) (lf 7583703087) (lf 1810525) (lf 2089207)) (node (node (lf 117108257235077) (lf 125358553464916) (lf 117108257235077) (lf 117108257235077)) (lf 69823216705567) (lf 7181492323) (lf 3416479)) (node (lf 12819095703) (lf 1044953874766004360) (lf 132506789388457) (lf 3260743)) (node (lf 127005338443943) (lf 14295916691) (lf 1974385) (lf 3408249))) (node (node (node (lf 647199) (lf 123157516910646) (lf 647199) (lf 647199)) (lf 3959873587) (lf 123709890928845) (lf 8389615675)) (node (node (lf 10671546515) (lf 139653412798566) (lf 10671546515) (lf 10671546515)) (lf 1450145) (lf 13134568226422340206628) (lf 3178773)) (node (lf 10805780625) (lf 1679437) (lf 16846250155) (lf 3391829)) (node (lf 89464347790445215167578120) (lf 121510330785941) (lf 132507057856689) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241e2a4853f11f5 0x241c479854311e9 0x242e19684049213 0x12ea486c5431109) (w 0x1482239c3b708e6 0x84a0e7c1cf0b6e 0x1f7a487c55903c2 0x244e3f889118fe6)) (q (w 0x245e34989158cde 0x7c248cc67f0d25 0x246e10982150326 0x16a448ec37b0909) (w 0x1b443ed8766923f 0x1dfa490c00706d2 0x1f4c3d749238fe6 0x1c36986d0924b))) (q (q (w 0x1b343f686f48da7 0x4a4493c0070106 0x50c09f80710256 0x2c00a81bc9253) (w 0x1cde3ff87368017 0x1ea4495c7ff0f65 0x13fc497c521125b 0x196c26c81a90396)) (q (w 0x24ce39b87dc9263 0x1fc249ac3d109a1 0x1b943c249378fe6 0x24e617486b68dcb) (w 0x246a49dc31907e9 0xbb413a809500c2 0x24f62c186969237 0x24fe0be81850129)))) (q (q (q (w 0x1bf24a0c4750969 0xab236ec0830dba 0x1bf632d85210c46 0x15437987eb0dd5) (w 0x5e418346eb8106 0x67c287494384ea 0x96c2fb85f503fa 0x251e3ea8626928b)) (q (w 0x246a374c6e907a6 0x11e434a491b85d2 0x3641ef84089293 0x25363ff87ee9297) (w 0x1f5631386950faa 0x10524a7c5830d25 0x72c290495187b6 0x13ac12b85da92a7))) (q (q (w 0x78415b85350a6e 0xf6c20c49558512 0x2566244869c92af 0x1f824adc92b0fb9) (w 0x1ffc3fe495d8fc6 0x1cf6373873c8ffb 0x1f2a3dbc7e30f6d 0x24dc3e6495f8ffa)) (q (w 0x258e1ed841a92c3 0x1fc44b2c7f30f35 0x1e7a4b4c4b512cf 0xdec241479f8f42) (w 0x1bd43f6876492d7 0x16bc4b6c08306d2 0xb6c350496f8b6e 0x1f2e3ff87ca92e3))))) (q (q (q (q (w 0x1e624b9c4e90a25 0x183a4bac69d0ffa 0x6dc108497784ea 0x193447249798ac2) (w 0x38421d812092f7 0x25fe0c1886692fb 0x223644688190035 0x30a3d6c7e30f59)) (q (w 0x36400d498187be 0x26161e584d49307 0x261e41188c30129 0x19ba4c4c6410809) (w 0xf2c1ae498b8a86 0x229e453801a931b 0xfd44c7c9230fbd 0x264e4c786729323))) (q (q (w 0x26024b2c9650efd 0x108c1fc499581b6 0xcf429a499788e2 0x13a44c1840a9333) (w 0x1e724c1c6490c82 0xcda370c4bb0dc2 0x266e1ae835b0726 0x264e2118993132d)) (q (w 0x1f344cec7f30f55 0x26861368094933f 0x1cba4d1c9110f55 0x1c4a397c7f70fa6) (w 0x77410947138dce 0xb9415a49a584da 0x5660ac8094934f 0x1e843fc49a98496)))) (q (q (q (w 0x76414782b49357 0x26be31c82bc935b 0x7744d3c9a705ca 0x1ebc3e987829363) (w 0xc44189835a8f07 0x1ad24dac01b1367 0x14024dbc2e90cc2 0x8324dcc4d90a7e)) (q (w 0xa3c15d49bb83ae 0xcb428949bd83b2 0x1f4c3fb49bf8c92 0x8dc39786929383) (w 0x270e33f86948e5f 0x1a4a4e2c3df0815 0x106a4e3c6790b36 0x19b24e4c33d0cc6))) (q (q (w 0x273636f89cb8fbe 0x19bc4e7c6e30fc9 0x1f143af49d18f5e 0x274e2e880948ebf) (w 0x2756329833d10a1 0x275e33082f10571 0x106a4ecc4e50a19 0x8424edc3db0cbe)) (q (w 0x9bc10949dd8362 0x27860ee809493bf 0x8523d9c7cb0f65 0x9d43e5c2130326) (w 0xbac176809493c7 0x279e3fe87ee93cb 0x27444dc49e98d42 0x27b61e184d493d7)))))) (q (q (q (q (q (w 0x19b24f7c4230ce1 0x198415c49f18a76 0x27d60db829e93e7 0x143a4fbc76506d1) (w 0xcf420f49f989d2 0x27f633382b893f7 0x14324ffc5b50bcd 0xb6c1554a01865a)) (q (w 0x1f8c3c04a038cb2 0x84a502c7f50f03 0x183a503c255049a 0x1a82504c5d104de) (w 0xb2a505c6190c3e 0x184c3514a0d8d0a 0x190429a46a38d4a 0x4c2352c33d1392))) (q (q (w 0x19e4349413182ba 0x283e1de85ec82bb 0x13fa508c7ed0d99 0xcf420d4a1389b2) (w 0x1d8c1b44a1581f6 0x93404a46cb8d96 0x19443374763815e 0x28661e78094942f)) (q (w 0x286e13c82710129 0x1ad250ec41306ad 0x18ec35a4a1f85d2 0x17340f085309443) (w 0x174197835a9447 0x289e06f840a944b 0x28a62d084e70a19 0x1fba515c26f0129)))) (q (q (q (w 0x25343a24a2d8e6e 0x28be07b8094929b 0x28c62e484eb0a5d 0x274a519c6510ce1) (w 0x1aea4e9c17d030a 0x183c50d82ed093e 0x144a51ac5cd0cba 0x28de32481b9066a)) (q (w 0xcb451cc5530a25 0xccc2024a3b89ca 0x56c0578094947b 0x29060dc8210947f) (w 0x19b4521c9130d25 0xc1a522c5490b1e 0x7f2523c17f04e6 0x1a4a524c5410396))) (q (q (w 0x1a52525c4ff0c36 0xab2526c6a113ce 0x1a4a527c03f0082 0x19fc16d865913d2) (w 0x196c0e582a893d3 0xcf42a9853494a3 0xaea529c4e50cc6 0x186c27f4a5581f6)) (q (w 0xcc42894a578d2e 0x296e3d0870c94b3 0x297633a81110fce 0x18ac193842d0809) (w 0xb5c1544a5f8c7a 0x1bd40418a61838e 0x195400386cd0d9e 0x1b3e13f80eb01da))))) (q (q (q (q (w 0x1da2531c1bf0a45 0x81236bc3690dae 0x76415b4769834e 0x222407d89c894cb) (w 0x299e329865511fe 0x832534c5630c21 0x1554287411b8236 0x29b62b0850e94d7)) (q (w 0xae2537c65311fd 0x18841fa4a7181f6 0x164c27f4a738a02 0x6fc0fe4a7589b2) (w 0x29e607d841a94ef 0x1c9a53dc4d909f9 0x1eac5394a7d933a 0x1d9c1b4477f8efe))) (q (q (w 0x1eae32a88888ecf 0xfd253fc1010575 0x185430b85010f06 0x1dfc36f87df0ce6) (w 0x1dfe2a8850e8dbf 0x45c08880510d9d 0x19b44d18a128d9f 0x2a060f082b68f07)) (q (w 0x1bca541c9330ce5 0x2a1604187710fd6 0x1ca2371c6e30e51 0x7f433a8729939e) (w 0x2a1e26c851e939f 0x1c3a37ac6f50105 0x163c34946e78dce 0x1c364d5870c8e1f)))) (q (q (q (w 0x1a443d7c9c10f5d 0x2a262d6860c9383 0x17b2545c1710975 0x2a3e3498a8d92c2) (w 0x1a5c502ca0507e5 0x3b407589269523 0x1b4406380069527 0x18741f946d18fb6)) (q (w 0x2a5e23783f2952b 0x13fa54cc06706b5 0x188c34b8a9b8f5e 0x18cc15b4a9d8c3e) (w 0x101c317840e953f 0x103e37087e0880f 0x193414f86450815 0x2a8632085388dc3))) (q (q (w 0xae41038629053d 0xd1c20f4aa3856a 0x290c33a43478832 0x19c2552c5490b1e) (w 0x562488c7f11222 0x56615d82b904a6 0x2a9e1ed842d0811 0x15045248a7d09fd)) (q (w 0x1dac1b44a7d89b2 0x2aa623a86948ed7 0x13b43234aab8cfe 0x17342974aad8cba) (w 0x1f6c3774aaf8cba 0x1f843f187ce8ddf 0x2ac603382128fc3 0x1d52559c5490cd9))))))) (q (q (q (q (q (q (w 0x1b2400347558fb6 0x19e435046c98fd6 0x2ade0328212956b 0x173c2984ab984ee) (w 0x2aee314862d03be 0x177255ec6670c8d 0x106255fc4e509ce 0x252560c0e70912)) (q (w 0x139455748199032 0x2b1648886949587 0x294a563c6790ca2 0x17c5204ac983c2) (w 0x121c1b784809483 0x121e2ae850c8903 0x19ba565c4e50a5d 0x175c2984acd8a9e))) (q (q (w 0x165c47a4acf83be 0x18b42884ad18b36 0x18741f845118a2e 0x26ac34c45178d2a) (w 0x2b2442847858f0a 0x13fc30a866c9357 0x19a427f4ac98a92 0xeb430746698c2a)) (q (w 0xdc448e4ad38766 0x1aec31986b8923b 0x1aee03080b48d73 0x48a56ac9110d31) (w 0xf342694ad781f6 0xbbc178809495b3 0xadc0f085d895b7 0x1adc1d9863f0afa)))) (q (q (q (w 0x268256ec6610d72 0xc4c1aa49a184e6 0x18f43594adf8622 0x127c50d860c95c3) (w 0x2942571c6c3097a 0x218c46786b905aa 0x2b961d983b110f6 0x2b9e17382e50129)) (q (w 0xd52574c5ad12b1 0x29ba575c399072a 0x113420a4a6f8ca2 0x16b434f4aed889e) (w 0x15cc1be4aef85aa 0x2bc63078611073e 0xae415b80f713c1 0x1fc64e687f093c3))) (q (q (w 0x14024e6c0f50831 0xd72579c62107d6 0x174435c4af5809a 0x12fc0c2893f13ca) (w 0x155c2e6860e95ef 0xcde188833695f3 0x213256fcadf15e1 0x1eaa578c423084e)) (q (w 0x288455747ab8ca2 0x175c04a4a218b9a 0x1f1437c4afb8d7a 0xdac1b984848df3) (w 0x198c19e841c95fb 0x2c0633c869495ff 0x105e20b86370839 0x134a20ec9130d29))))) (q (q (q (q (w 0x17aa581c3b1075a 0x1ad2582c3b50b5a 0x1fac38a4b078ba6 0x182238ac0830de6) (w 0x1af2584c6c10b9a 0x244c34b4b0b8c72 0x191a587c673161b 0xf4430641998332)) (q (w 0x150c3364b1184f2 0xe7c3064b138ca6 0xba44784b15872a 0x19e45868a16962f) (w 0x2c6e2e586b49633 0x285a58ec0670249 0x224440c4b1f8a9e 0x2c8607d84169033))) (q (q (w 0x1832591ca050d29 0x113435b4b258ba2 0x1c240884b2788a2 0x2cae31f86b69653) (w 0x2cb633381030571 0x1da597c4890829 0x1aec09283a10062 0x1ff43ee403180c2)) (q (w 0x1efa599cab51663 0xda42e187650fda 0x1b6c3a687a686d3 0x251a3b2c00709c6) (w 0x17e435c47a78ffe 0xf2c21884ca928f 0x40415c4b358936 0x2ce64888690966f)))) (q (q (q (w 0x67259dc6790ca2 0x2bc4d44b3d89d2 0x1d163ff8744815f 0x2ce23a5c74f0e95) (w 0x23d24d4c46f0846 0x231a59cc54d0a9e 0x15c1064b3f899a 0x1b3636680069683)) (q (w 0x28325a1c1df04b1 0x28443804b45842e 0x1be40414a11800e 0x2a6619e8a988df3) (w 0x198c5a3c33d0a5d 0x2d2e24d84ce9693 0x2a5434a4b4d8d86 0x2d4626c8520969f))) (q (q (w 0x1b041834b538b6a 0xf3404a4b5585d2 0x1ae458284d096af 0xec41d68b3e960b) (w 0x17761d985dc967f 0x176a278c31709e1 0xec425345db8766 0x7c602481f0894f)) (q (w 0x17620f5c04903d5 0x1240f645d98766 0x7be02481ee83db 0x1a2082c0470209) (w 0xec451f4069808a 0x28ee3248a3a947f 0x2afa3b1c3b30ec5 0x156455d4abf8766)))))) (q (q (q (q (q (w 0x3be01f80ee9577 0xefa078c03f01e1 0x10c19d43bf874a 0x14e01e80528677) (w 0xc8a02ac03d00a9 0xea424843238612 0x124e1d484928923 0x170a2e3c3ab0b8d)) (q (w 0xc2419245c38756 0xf061d283c0864b 0x138a2e2c3ab0b89 0xc341ec44e3861e) (w 0x74e02081d287b3 0x7520e8c04103a1 0x19c4bc41d58082 0x280e13f8a0292f3))) (q (q (w 0x2892509c53f1425 0x19745674a258876 0x2ae62b18ab8959f 0x1a920e7c65b039d) (w 0xf437546a58cc6 0x24c62a089308dd7 0x260a4cdc9b31335 0x19445334983862e)) (q (w 0xda61d583689367 0x28d2533c6c515ed 0xfc5494a358d86 0x2b7e5698ade9527) (w 0x1b3a571c3b115c5 0x1b6c00346cf8582 0x1b5636a80068db7 0x20a003c6d9000d)))) (q (q (q (w 0x1bcc04146d98dee 0x20e37d80828de7 0x64237bc71b0321 0x1ccc12341918e32) (w 0x1bee3b78390848f 0xf621c8c76d0721 0x1e2422543d98efa 0x112e3c3844a8e33)) (q (w 0x138a38dc7a309c5 0x1eec2b844e38f4a 0x15c63de85708e67 0x189a3b6c7d70c4d) (w 0x1ffc0c846278fb2 0x91e3ff82468323 0x1cca225c7ff0895 0x1f4c3dc47338ffe))) (q (q (w 0x1df63e987d08edf 0x1bea1c8c7d30721 0x1e8438c46fb8f42 0x1d1e3f987468e33) (w 0x1bda3b6c7f30ed9 0x1f8c31346f78fc6 0x1cc63a787308c4f 0x1d62395c74f0e55)) (q (w 0x1fac3c5474f8fd6 0x1c763f5871c8eb3 0x1d4a379c7eb0de5 0x1fb436647538fda) (w 0x1e1e3f689f68d9b 0x1d7238dc7ed0e35 0x1f6c381475d8fb6 0x1c863ed87208e07))))) (q (q (q (q (w 0x1dda271c7db09c5 0x1f143e147778f8a 0x1b563e286d48f13 0x1de23c5c7950f25) (w 0x1e543ab47798f2a 0x1e3ca80068eaf 0x1bc2041c7950105 0x1d3438346f18e9a)) (q (w 0x1c963a687248e0f 0x1b6a3a1c74d0e85 0xc5c00d46db8e9a 0xc46188801a862f) (w 0x6a1b6c36d0035 0xde400d4315862a 0xc4e189801a86f3 0x6a1bbc3770035))) (q (q (w 0x228c00d474d9142 0x1e5642f801a8f27 0x6a3d0c8bf0035 0x22cc00d47a3915e) (w 0x1ee643b801a8f4b 0x6a3ddc8450035 0x22ac00d47bd9176 0x6e45b801a8f87)) (q (w 0xdf200bc01706f9 0x641be400f801e 0xdf640d837c8033 0xcee1d3830b0675) (w 0xc4a3c9c81f0f25 0x20743a643138096 0xdf640f837c8e9b 0x1e823cac8110f29)))) (q (q (q (w 0x20ac3d147a19076 0x1e9641787a48f47 0x1ee23e2c823114d 0x20343dd47b9902a) (w 0x1ef641b87bc8f77 0x6a3e1c8270f85 0x10d44d9401b9066 0x1f4e33289548fa3)) (q (w 0x1f123ebc2eb1235 0x18d429b47d9802e 0x191420645338a66 0x10bc09245378c62) (w 0x18ac31e840a8fb7 0x11ec33d87668fc7 0x1fae34c869308d6 0x1e9a3f6c6490a29))) (q (q (w 0x79c3d047f389ba 0x10323ffc65114de 0x242a40dc39f0736 0xf3c05a481d8c92) (w 0x2874266484580c6 0x21de273864690bf 0x10a43dd48a18c92 0x10a442448a38f86)) (q (w 0x18f420448a7918e 0x217449348ab8c56 0x153443348af90c2 0x174c29748b391d2) (w 0x184c16548b78cba 0x9fc0e382190552 0x22fe32c82a89177 0x29d2485c08704f5)))))))) (q (q (q (q (q (q (q (w 0x9942f6491b8352 0x26ce0e18a9292ab 0x22ea4fbc219124d 0x71c4d948bb85ae) (w 0x1f6600c87d89367 0x287600c80171119 0xafc50189b30551 0x29d616d865904fe)) (q (w 0xcf429786410829 0x2d661db896c95ef 0x1ef25adc6410a5d 0x1aac5ad4b5d8516) (w 0xfca355c4170836 0x1b411b4b5b87ae 0x13840c84b5f84c6 0x1445494b61843a))) (q (q (w 0x2d8e15f81170222 0x45a550caa1083d 0x25b25b2c05102ea 0x28725b3c48b091e) (w 0x65c3234a1d801e 0x150426c852296d3 0x1a7a5b5c65b0396 0x17625b6c6570b6a)) (q (w 0x64c287424d849a 0x9542ed81eb0ae6 0xcf42728a530a5e 0x14d412a85da96df) (w 0x1a145b64b718a5e 0x5400680e496e7 0x2dde0dd8a5896eb 0x1094067847107e5)))) (q (q (q (w 0x2dee4cf85e896f3 0x6400780170f71 0x6a427f4b7d90f6 0xf04365877096ff) (w 0xfc01e81129703 0x2e1629c88ce9707 0x1f625c3c12b05a1 0x257c2f447d9801e)) (q (w 0x49c244845c9713 0xca42a9850c9717 0x121e1948486971b 0xfca5c7c2df0d41) (w 0x13fa5c8c3d508c2 0x1c8a5c9c58509b6 0x1a723bcc3bf0ef2 0x1e525cac5b50cae))) (q (q (w 0x2e5e0078019002e 0x2e5a5ccc5ad0a61 0xc6c3c34b9790c6 0x2e765c985051737) (w 0xf5c3d384f907e9 0x2e7e0d181ab0d9a 0x2e7c5c98b9b14e5 0xfd419086cc9737)) (q (w 0x18941428287173f 0x16e434f4b9b9736 0x2e8e34282dd1743 0x68c26e8af30f4d) (w 0x1a142478b8e95e7 0x2bce1428af2974b 0x2e9e186830f0f4d 0x2ea61d583a90d39))))) (q (q (q (q (w 0x52e0a4814b0d41 0xfcc1fa83890649 0x1bd43a886cd07ae 0x54c5c74bab8de6) (w 0x28440784b8f8d0a 0x112a5d6c3d71423 0x2ebe1ea84610916 0x1b325cdcb911735)) (q (w 0x2e6c06480d115e6 0xf5422083f295e7 0x52c5c781109763 0x1e342484b8f8d0a) (w 0x13c07881129767 0x1d4438283250002 0x2ed65c186f30df2 0x2dbe331855316dd))) (q (q (w 0x2ede186830907e9 0x1a845dccbb10921 0x112a5ddc68505b6 0xf5409684691762) (w 0xa1414386cc8897 0xc6c26d878688d3 0xf5c5d583f50f4e 0x3c437a8bb7000a)) (q (w 0x2ea437c87051722 0x2ea437a84690ffa 0x11a65db86850ffa 0x75427d871b0e3d) (w 0xf5c07583f50f4e 0x2eec0ea471b8316 0x1b325d5c71f0f1a 0x1c6c5d58bbd834e)))) (q (q (q (w 0x62c5db87fd0d0a 0xa4366871e8e37 0x9fc14383f503aa 0x16d40c5871b0c4a) (w 0x80c2f582050ad2 0x1df4395854f0bda 0x1ff45c78b830fca 0x1f7c4918bb70fba)) (q (w 0x2840898b6500f2 0x1b9c02881170146 0xb1432886710fd2 0xe241fa4079884e) (w 0x11b4258418b87e6 0xc944cb4389876e 0x2eae13282028e37 0x1c6c0278171022d))) (q (q (w 0x1e7c5c884930712 0x2edc2a78b9b0fce 0x26743f486e71706 0xb1433887dd0fbe) (w 0x1bd43798751084e 0x1b9c5c186f90f22 0x109c16286710fd2 0x1a1c0c587868e37)) (q (w 0x2edc37a871b0c3a 0x1fa43738b831722 0x1c6e21382c50ce2 0x90c27184f903f9) (w 0xc92271c2610b6e 0x1d4427185e909ee 0x1fa439586cb0ece 0x138e13087e50efa)))))) (q (q (q (q (q (w 0x138c2b6856b0bd1 0x414387a709c7 0x1f943be87dd000a 0x6340fe400184c2) (w 0xa410240058382 0x14271418d809e 0x1f943be87e90e56 0x1614192400584c2)) (q (w 0x1d9c3a885b30bd2 0x1e9c14286d30d92 0x62c000818d000a 0x1f745c88bb707ea) (w 0x2e0c3f2877d0e56 0x613087e90dce 0x7f40d183251325 0x2edc16286db0382))) (q (q (w 0x71c0784005884e 0x1b9c39581130406 0x1b2c3a880048383 0x109c5c88bb70ed6) (w 0x124c0e08389009e 0x1cac5c8800107ae 0x1b9c5c187e70f3e 0x109c16286710fd2)) (q (w 0x1e3438082610a9e 0x430e8b788003 0x17b41c583f88003 0xc92002c3b708da) (w 0x1b6c3a882850fe6 0x191a0e0c76b0d96 0xfe21c4c315062e 0x17b4271c3830702)))) (q (q (q (w 0xe941d585ea89ef 0x15ae0d4823689f3 0x21d22b6c4e10a45 0x1d9a2dbcba704fe) (w 0x1b3436986f50b66 0x7f400f82028fe7 0x2e6e0b984ba803f 0x1bd25d3c1a309fd)) (q (w 0x1e1a5dfc2e305c2 0x17a427185b10896 0x1bd45db86850bda 0xf2c2684bc19706) (w 0x3c00b801a9787 0x7f25e2c8d30032 0xb7412e869f0486 0x5bc08b4bc78d0a))) (q (q (w 0x98c1024bc980a2 0x10845a58af09797 0x1f6646187d89697 0x1084214898511b9) (w 0x1ef25e6c675130b 0x235c00c800f002e 0x2e7412186f4979f 0x2a141df4bd18bd2)) (q (w 0x2a162f485ed0486 0xfd25e9c2870da5 0x1dac36d83d70192 0x13ee2c8858509f6) (w 0x198414482e90571 0x297444380e70b0b 0x3241f984af0d9e 0x17b41db87f307ae))))) (q (q (q (q (w 0x235445c88350bd2 0x1fa437387dd0e6e 0x1f943be87df1246 0xef416284270cea) (w 0x6ac0d184fb0bda 0x248c46a88b9106a 0x19d43f2877d0fbe 0xada257c2c5084e)) (q (w 0x1b3e14484fb85d2 0x71c44387f38cc2 0x2f442c887870dea 0x7f410281bf00a2) (w 0x22e441a84af1726 0x26743f4872b11aa 0x19d43f2877d0fbe 0x2972257c2c5084e))) (q (q (w 0x3a621380c901d2 0x2e4c5ce85910f0d 0x3b42c28886973b 0xb64155458581ce) (w 0x62c5da83f497a3 0x248c38d86170caa 0x1b9c2138b650fbe 0x28e238dc2c50fd2)) (q (w 0xfd447e831909ca 0x21fac6170ca6 0x166427b40018f0e 0x1bd45798a8489ef) (w 0x14430a861b0636 0x81427f85050486 0x164c0d485e903fa 0x29dc5294a3984ca)))) (q (q (q (w 0x194c1fa88fd033e 0x16242d985e887eb 0x2e441fa80018002 0x1a6c36188ef0e36) (w 0x1cac4ce8a3911ee 0x22e446a87dd0fd2 0x1df413284f7106a 0x19d43ef89230fca)) (q (w 0x1daa1fac427058a 0x1b745e085890896 0x19443428ba300f2 0x1ff427b83f5120a) (w 0x1f943be82650dce 0x1f743f487df1246 0x235421382c50cea 0x2e3a1fac8351172))) (q (q (w 0x1b9c3ee87fd0ca2 0x192c47b45b38fd2 0x33c51c83f514ef 0x1f7446a88b9106a) (w 0x1f7c4ce89230e56 0x19d43f487e50efa 0x2f1a1fac2c5084e 0x28e62348bad0342)) (q (w 0x297408b804f14ea 0x19440678bc916f2 0x1b04477890502e2 0x20d41fa89010d8a) (w 0x1ff439b88d51172 0x248c373872b0fba 0x109c33a87e90fbe 0x161448243f5858a))))))) (q (q (q (q (q (q (w 0x33c0b485b314ba 0xfd42c2c4270cea 0x215416288e5113a 0x1a7c2d68b4687eb) (w 0x11a444382dd0cca 0x44408b804f14ea 0x1a1446a88b9106a 0x11a65b287fd0e6e)) (q (w 0x1a1434f85ad1691 0x33c0b8846894eb 0x23dc27286c511de 0x29d416f86c1120a) (w 0x1f7c3fe86e71246 0x194433887dd0fd2 0x240427286c1120a 0x151c2a788f711fa))) (q (q (w 0x22741fa853b0a9a 0x215416288e5084e 0x1a240c5876a87eb 0x1ae2234c61d0d0e) (w 0x29d624d893515b6 0x148a579c4e90a29 0x248c5bc4b478676 0xb1421386750fbe)) (q (w 0x126c5824b8f8c2e 0x1f943be8b8f11de 0xba416284270cea 0xc1c12d8655110e) (w 0x2c1632a888705d2 0x22e425780010e35 0x1df4002890511aa 0x1f7c4918b910fca)))) (q (q (q (w 0x616284270cea 0x1e1c2c483bf0bd9 0x1b743b884690896 0x1627b86f50de6) (w 0x9ec059849b09a1 0x221a234c2e9060e 0x1411c84691176 0x22e441a88e51792)) (q (w 0x1d1439b885511aa 0x1f7400088ef1202 0x1f7c49187e90dce 0x109c33a87e50efa) (w 0x24044828b05058a 0x240413288e510aa 0x239442a82c50b0a 0x642a88e5019e))) (q (q (w 0x13dc3c385891781 0x1e437a844b04ca 0x1b9c46a88b9106a 0x1df43ef89230fd2) (w 0x19445d186850fca 0x109c33a87dd0ffa 0x133a002c0cf058a 0x1a8447784890862)) (q (w 0x1a1400282df174a 0x1ff448080010ca2 0x239421386750fba 0x286a000c855058a) (w 0x1e61838005965a 0x11a615489b30555 0x12be0d081c303f9 0x124c1e087770f21))))) (q (q (q (q (w 0x5c425d84b509c6 0x13de5e48b9108e2 0x1b4c38dc04f0ed1 0x10c45a64769895e) (w 0x1fa437384f711de 0x1f9c3cf87df1246 0x177c16284270cea 0xb142c280cf120a)) (q (w 0x5c45dd44f790aa 0x1be40278791022e 0x71c0e18a031526 0x161613f82db0552) (w 0x16145b28bc311dd 0x20d416d86a10912 0x161634288d51172 0x50c52e80711471))) (q (q (w 0x1ff45bc847102e2 0x248c39587130fba 0x1b9c5e486510fbe 0x109c16286750fd2) (w 0x26ce1428bd29177 0x2b9c35084891269 0x22ec477807905aa 0x20d42c288870512)) (q (w 0x1cdc41b88d71172 0x1fa437387dd0ffa 0x109c33a87df1246 0x16cc3428651058a) (w 0xb142138675019e 0x239444e800109ee 0x2aba000c3f510aa 0xb5403c44f7867a)))) (q (q (q (w 0xcf429785ad0d3e 0x1994342883711ae 0x19c43ee87fd0512 0x139427b89050ca2) (w 0x6fc5294079884e 0x161613f82db0552 0x1cdc2c28079110d 0x194421386710fba)) (q (w 0xb1427284f7120a 0x153c47b88fd1202 0x429d854d0a8e 0x239442a889d07ea) (w 0x1e62d7851e8003 0x191a1fac66313f5 0x4437458587c2 0x22b4414896c8003))) (q (q (w 0x2edc4b648bb9192 0x154c28749fb9706 0x13745d34a3989ca 0x293e5278812960b) (w 0xfc20c6c18d0649 0x1ee25b2c30d0612 0xea42584b83851a 0x165c3494b8f874a)) (q (w 0x2eb63ef8937174f 0xb1433f84270cea 0x27ce17489f2976b 0x23725ddc5b10d3d) (w 0x285c21488e70d86 0x16cc36e4bc18cea 0x1fa437382c51792 0x2ed45d68bc08b67)))))) (q (q (q (q (q (w 0x2eb616280010cfe 0x2ed641288a912d9 0x45a2dfc5bf0d3d 0x24dc48c4bc18142) (w 0x2f4e33a8bc78fbe 0xb425eac2db0d3d 0x25225ebc285043a 0x19d45ecc7df126e)) (q (w 0xb145edc67f084e 0x237435f88e697bb 0x19d433784290ca2 0x1b1455488dc97bf) (w 0x238c5ef87df126e 0x433f8bad17ba 0x2b6c57d4bad858a 0x105c31e83cd0206))) (q (q (w 0x275424d8415099a 0x194c42b883f10a2 0x2bc432786510caa 0x203433a866f0842) (w 0x11bc5634afb9092 0xc840d58a7297bb 0x2f625efc99d1246 0x19443364bd98cfe)) (q (w 0x1b143608af110ae 0x6ec27f884e97c3 0x15ac4274be3833e 0xd6405a855300d6) (w 0x1eec04a89d500b2 0x40408181e90632 0xae415b83f103ce 0x2c4c327861710a2)))) (q (q (q (w 0x994424880d0cda 0x1ae1da8be110a6 0x16405a803310bd 0x79c0f487bb012a) (w 0xadc2da810110a2 0x199c59688570572 0x1ac2108af10d86 0x99454785e9076a)) (q (w 0x1df418082f908f2 0x1fd43fb87310f02 0x212440686930ff6 0x2bec160883f0512) (w 0x214c2cb8be110a6 0x212c33f8bd917c2 0x14c2035c001175a 0x15ae33284ed03ce))) (q (q (w 0x1b0c44a485f8aae 0x57434c889f08de 0xb1433a87df126e 0x2e844b649d5884e) (w 0x27525d0c787177e 0x2f7444f49d58b2e 0x226c36286c1112a 0x224c213800113aa)) (q (w 0x1ae0358841058a 0x1b4a4eac5cd14e9 0x2f4253ac76709ba 0x29825d6c27f01da) (w 0x294c47d4a6184fe 0x252633f894897bb 0x8f6121823d03f9 0x1db614383d70ed9))))) (q (q (q (q (w 0x25f0c9371291 0x23825edc2c517b6 0x194c473887d13aa 0x208c46186510caa) (w 0x165c1628bd293ab 0xcf40f4853897a7 0x238443e866509d6 0x2ad42d685b505b6)) (q (w 0x285c3ee87fd0d3a 0x239c4c387d90ca2 0xf34244849d092a 0x27b426a84cf169a) (w 0x2f4c210842911ba 0x1e424f6c2c50cfe 0x1e2624885c30f12 0xb144718bc71799))) (q (q (w 0x1f7c49b8aaa969b 0xb144718bcd178f 0x2084235896c97a7 0x29845d688c1114a) (w 0x1b4c0d0822e97cb 0xb4438d812b027a 0x2d52117c21904ba 0x1b7447381451436)) (q (w 0x208c46188210b66 0x1fa43738bc91182 0x1c6c4d94145858a 0x21f40a2825d045e) (w 0x16345f2876b0ece 0x1a541c78bc908d6 0x19fc5e988dd13aa 0x1cdc46088a51042)))) (q (q (q (w 0x1cac39887dd0e8a 0x1f7c49b87e90dce 0x2d3416288e3179a 0x8be3df85c2828b) (w 0x16343b58bd70db5 0x334063846b0276 0x2d340a28695071e 0x230445288210cfe)) (q (w 0x1f7c49b87dd0e8a 0x261416288e3179a 0x45ed89ed11c6 0x54c25a414580d6) (w 0x2f8c01d4147828e 0x2a441f880c50632 0x25423c80a70156 0x79c0f481010f76))) (q (q (w 0x2cb415b83070572 0x20fc42b828905d2 0x185430b865110a2 0x19b458982c10c9e) (w 0x1e043d6895d15f6 0x212440686930fea 0x2d5201dc67f0b2e 0x215c14482e9000a)) (q (w 0x19b41608651107e 0x2f64424880d15f6 0x16425803b10a6 0xb6c57d8b310d41) (w 0xc1a01dc6510582 0x199c57382b70492 0x25401d883f0512 0x215c244849d079a))))))))) (q (q (q (q (q (q (q (q (w 0x2bc45a584d5099e 0x212c42480050842 0x19fc0358145101a 0x136c5bf40058002) (w 0x33c23c8b4e8077 0x1f7c49b89230002 0xb1444984270cea 0x1352002c0051082)) (q (w 0x23c4035c3cb0862 0x54e4628bb4828b 0x2b122d9c5ad0d39 0x1e041f8498588de) (w 0xcfc30349b38fea 0x2616211898493db 0x2bee3fa878107f1 0x25741f986170ce1))) (q (q (w 0x11e44a487f50f02 0x41628427019e 0x2d360968bae9697 0x86410f807312d9) (w 0x19fc118872f16be 0x1b4c10e86f6976b 0x34c31286210196 0x1d9c18c899707e2)) (q (w 0x160c2cf858d0a1a 0x7e40fd8b4d176a 0x19445638ba503ee 0x19fc21184f710ae) (w 0x192c423880b1086 0x14ec2a3885109ca 0x153c429854d109e 0x1cc43f787fd08f2)))) (q (q (q (w 0x25243fa87810ff6 0x2134362806a83ef 0x45a5885303ee 0x239a035c0050a9e) (w 0x10a423a8ac709ee 0xb742c6836883ef 0x24dc55a869d0d26 0x1f7c23d846b0ffa)) (q (w 0x239c3388ac70fba 0x135451a84890842 0x1b141e58bc313aa 0xb1427281f711ba) (w 0x212c46f88e111c6 0x1ac45288c31046 0x153c2a3854d0a76 0x1ae000867f000a))) (q (q (w 0x191a0fbc62f0a19 0x13da37bc3e5051a 0x2b1c44f44f789ca 0x109c162847909ee) (w 0x210444b88991136 0x151c2a7806b1126 0x4002853b0a9a 0xb6416b86d88003)) (q (w 0xef41db896e800b 0x4fa035c5ed0bd2 0xa7a27bc12902d2 0x2bec34848238512) (w 0x4041f189c892df 0x25d64ba84b093ab 0x28d62cb8265151d 0xf5423389b30d29))))) (q (q (q (q (w 0x13f431083f09367 0x2e9612a81ea9697 0x25225dac59b16fd 0x2bee067847915f6) (w 0x2f0e34989610bcd 0x2f3649287f70d25 0x17a25e9cbb50b36 0x2f6e0ae8bd792c2)) (q (w 0x179a2eac5d50d69 0x10524afc69d12be 0x19042054be38c7a 0xcb42898be58c5a) (w 0x1d4c3764be78c92 0x24fc2694be98646 0x1b325f5c5d10936 0x29f2140c2810506))) (q (q (w 0x29f60d482650b26 0x2fb633380fb12c5 0x28ba01dc58b0075 0x2b9c15b82b903d2) (w 0x2fbe30f869e945f 0x2fc602780cd022d 0x1f8e3f183991155 0x133c26a849f16ad)) (q (w 0x2fce1e5835e96af 0x12d25fac1570209 0x296c3cf81111582 0xcec3ae876694b7) (w 0x2fde14482b69583 0x28aa5fcc31906ad 0xf141d14a2b84ee 0x1b343ad833a97f7)))) (q (q (q (w 0x185c1eb852317fb 0x94c12a86b497ff 0x11e450289489803 0x1c140774a05819e) (w 0xab415486d502a2 0x300e31387f48dab 0x3016439867f110d 0x102a603c3350621)) (q (w 0xcb42054c098876 0xa341458c069817 0x2a4a603c29f0dc2 0xbac2ec4c0d839e) (w 0x1ece3d9851e981f 0x140a608c5930bd1 0xef45ac4c138c42 0x289e1978a2696b3))) (q (q (w 0x48260ac6830d39 0x305e06f840b005e 0x105a60cc4eb0c8d 0x1345fc4c1b81ce) (w 0x267c27e4c1d8a02 0x1a8c3408b66933f 0x1012351c5b516da 0x308622f8c1f87b6)) (q (w 0x10224b2c96507e1 0x412611c3db01c2 0x10540b08c25817a 0x3142054c278836) (w 0x30ae03181229853 0x13f2595cb2b0571 0x30be1ab8c2d8632 0x1a62618c0e10dc1)))))) (q (q (q (q (q (w 0x2c343364c338f5e 0x30d630a861b161b 0x2a1a5a9c53d16a5 0x30de29e86570b6a) (w 0x250261cc1b70a1d 0xd41084c3b82e2 0x259c34a40358056 0x25a64b48694987b)) (q (w 0x16c62dc85b112d9 0x1a6261fc61b0d21 0x56c5954a8d951a 0x5844eb4b2b82ae) (w 0x17dc50f86b90c7e 0x1d9a50fc2e91436 0x1a54349838f08c6 0x118e33e8694871f))) (q (q (w 0x310627284e903e1 0x310e06480d10d99 0x2e2434f4c458226 0x311e2268ade9713) (w 0x1ada355c33d0d55 0x18f41f1810502be 0x312624d8415082e 0x249a625c1610209)) (q (w 0x1c2a493c1c70386 0x166c44b470b924a 0x19ec2c68692924b 0xc1c4e986b8989b) (w 0x313e4d1867293a7 0x7745fb4c519426 0x72c311852098a7 0x130c5924c5594a2)))) (q (q (q (w 0xc1c49fc9d3127e 0x194c2a3866e93a7 0x27c04d84b8964b 0x1acc0b186b48137) (w 0x280262bc5cd0cba 0x1afc3594a018c92 0xcf45f64c598936 0x2b0e2a88ac297db)) (q (w 0x11345938c0f0d65 0x27404f85ec981f 0x2be462b8a1898b7 0x294c5d28b489433) (w 0x13ac2984c5d89ca 0x9d41074c5f8b92 0x17242758b4898c3 0x4940ab812098c7))) (q (q (w 0x175c17586b498cb 0x31a64d184fe98cf 0xc8a635c91302b9 0x28ba636c6c90ea2) (w 0x1ca43394a2f8cca 0x118a637c1fd0e53 0x1974633446388d6 0x2a6e54d89c698cf)) (q (w 0x258a638c4290ce1 0x31ce07d8667085e 0x2b9c04a80f70579 0x148215ec27304da) (w 0x136c53a4c758b6a 0x31de0df820c94eb 0x1196232848b0969 0x18643118c690ce5))))) (q (q (q (q (w 0x31ee54a869098f3 0x31f61f280bf08b9 0xecc32f8ae1083d 0x1612570c3af0762) (w 0x6722c2c68d0cbe 0xad2128c25104a6 0x259425842b5935e 0x26be1488a7e92cb)) (q (w 0x84253fc6791551 0xc4a554c20f0156 0xbc19b4c7f851e 0x29362448a4c805f) (w 0x320608f802b0245 0x320e14781e70575 0x852642c0650429 0x3f415c4c8780ce))) (q (q (w 0x136429e85209913 0x32362c7815c9917 0x323e13f82db0561 0x16d43f7892b1915) (w 0x324e49b89c69923 0x177264ac17112d1 0x1c340874c978ae6 0xc1c0ad86b68e1b)) (q (w 0x1aca64cc09513ca 0x25264dc3b30762 0x324264ecae71912 0xa4464e4c918cae) (w 0x2d4e32b8b52993b 0x13fa64fc2a316d9 0x1f52650c4d90a7a 0x1fd43d6850307d6)))) (q (q (q (w 0x123c35043eb8d22 0x328e32c8bbf0dea 0x1ad2652c58f1941 0x84a653c2eb0ba2) (w 0x271a654c0450092 0x32ae65287ad0fea 0x102420280db0621 0x32be19e835a995b)) (q (w 0x2c8a658c39b066d 0xfca659c0cf08f2 0x1e1606784790f0a 0x16d429e858f17b5) (w 0x6bc0da87a0996b 0x32e61cd8610996f 0x17c65dc1b90429 0x2d245748414997b))) (q (q (w 0x1945734ae9867a 0x32a665482b70426 0xd6265fc1e10575 0x2992660c05f0662) (w 0xb41094a65851e 0x2f346524cc3841e 0x67c14f4bcd8b1e 0x77417782b6998b)) (q (w 0x12ec4b38698998f 0xaea4b3c17108ea 0x13f2664c0470092 0x102418c845f1866) (w 0x24dc28b4ccb8816 0x6d418a45179246 0x191414f4ccd835e 0x179a667c3df199a))))))) (q (q (q (q (q (q (w 0x87c2b847b38f66 0x1ac41834cd18b5e 0x184464b860e99a7 0x335e33c869c99ab) (w 0x336615d815f056d 0x336e1f18101083d 0x200266ec3190a25 0x76c2984c939926)) (q (w 0x279c5b94cdf89da 0x92427281f093cf 0xd401b82150a26 0x169a01ac00d0056) (w 0x15c10a4ce18ae6 0x191420a405784e6 0xc5a672c2b719c7 0x10142048037017a))) (q (q (w 0x2b9c596809499cf 0x33ae17c82b899d3 0x144a676c64319d1 0x24ee26b86211276) (w 0x33be3db880316e5 0x33c62c9825f0bd1 0x32a2679c5610a19 0x190c31a81e10ab6)) (q (w 0x29062b08a409953 0x2662560c48b1581 0x26660f0855b1952 0x14d4139826d19d9) (w 0x19940f0833d1332 0x9cc5a049998ab6 0x32a61398c849683 0x33b631a86290a1d)))) (q (q (q (w 0x1046209841106ad 0x236c00c80170f41 0x11f423f801899eb 0x33e6056806899ef) (w 0x37467dc1b5053d 0x33fe39581fc99fb 0x1d843b5833b00f1 0x1e61ea83d70db6)) (q (w 0x33d646d800f19e9 0xb4e33f821d05a5 0x22da50ec8911439 0x155c63148b789d6) (w 0x336e3338cda98c7 0x1eaa4d7c667135d 0x168c24347ff8ffe 0x2e362728b8c890f))) (q (q (w 0x1dfa341c683175d 0x199c53c477f89ca 0x2ebe32f8c5894f3 0x329a62cc661198d) (w 0x19646474ca78d82 0x32f62b08cbc991f 0x2d82660c5611981 0x1a245a64b61850a)) (q (w 0x26ce33e89b2969b 0x288262ec55318b9 0xbc45954a218cba 0x285621a8a1485e3) (w 0x562169c28505a5 0x203c45741599992 0x2cae3248c06915f 0x31b2355c65d0d55))))) (q (q (q (q (w 0x4464e4c078612 0x32763268cac98db 0x2b02656c64119cd 0xea45b34ac18752) (w 0x112e344844a96cf 0x3152344cb0316ad 0x1044934b578cb6 0x2d661d28b58924f)) (q (w 0x303a2d8c3ab0b61 0x1b145f54c0f86f6 0x18163028a1e97d7 0x274a49fc6c5127d) (w 0x326c64c49d38d8a 0x11a615f8468943f 0x2ffa3b4c2bf0ed1 0x13e40354bff8c42))) (q (q (w 0x2ba63318ae880d7 0x2e82542c4f91509 0xc240e04ba19752 0x16941b885aa8383) (w 0xebc1d985328b4b 0xbc633082f08b57 0x32b250ac6671429 0xc2c5604c558c5a)) (q (w 0x303e3468c0e9583 0x18125f5c3b317d5 0xc345ff46058cc2 0x2a160208a84861b) (w 0x4725d0c6591741 0x10ec5f24bff80c2 0x7da5f2ca01065a 0x6fc5cc41f78c82)))) (q (q (q (w 0x326639e87b09733 0x32b624d8433099d 0x331e02986f10ec1 0x339e26c8c4f16fd) (w 0x34062d185a1179d 0x13b44db8c6703d5 0x1974299852f0c76 0xde41bb868e9a07)) (q (w 0x2bf459f4d058712 0x1be438280f095fb 0x34262148a329a0f 0x143a4e6c3e31399) (w 0x24dc63d4d0b8b42 0x1a2c58d4d0d9246 0x343e31d86b69637 0x1f1a688c2c510b1))) (q (q (w 0x14408a4d138106 0x91434e417582ea 0xa2c5c14d158d42 0x345e4ae866c9707) (w 0x1cba68cc7df0ce1 0xfe2397c59b0352 0xb5455a4d1b88de 0x11bc2118b0c9a3b)) (q (w 0x183c1cb86089a3f 0x34864898674872f 0x2b325bdc5b516f5 0x1eb44ae84ff0c2a) (w 0x34343ef4d238a9e 0x3245ad4d0d8cea 0x2d6e0688bde8193 0x22fa4b5c37112d5)))))) (q (q (q (q (q (w 0x184c34948bf85b6 0x34962c7850497bf 0x2cba693cc6b142d 0x1ff461b8b950672) (w 0x18541544b2f9256 0x153446f4d298c46 0x18641534d2b90ca 0x2dec65042a7855e)) (q (w 0x18660a88110855f 0x1ce25bdcb3910d9 0x24cc3374d2d8e8e 0x34c613f88bf1a5f) (w 0xab2550c6631541 0x218a699c28301d6 0x230c13a8d1f0a8e 0x231c2ae89bf15a6))) (q (q (w 0x2b4a69ac6570cf2 0x326a569c55f04ea 0x6dc6304d378cc2 0xdac2d48d398abe) (w 0x284a69dc8d306ea 0x16a24e8c53f13a2 0x234c1ba836b15a6 0x233c0f0887a95a7)) (q (w 0x76466d87929a7b 0x212468482c310f6 0xeb41d88cc100ce 0x1fd44ae88c7075e) (w 0x236c0db821502ba 0x1b0436288d70b52 0x18042c1837506d6 0x3845954d3f8bf6)))) (q (q (q (w 0x236c56188ce9a83 0x350e1d786510ca6 0x234c69d8d3f15a5 0x2e41564ad390c6) (w 0x194c32a8d3c8173 0x230c33389509a77 0x34fe17486b89a7b 0xdd41b5867f1439)) (q (w 0xc641ac4d4586e6 0x352616089169a8f 0x2c0a6a5c5470cf2 0x10845904b038306) (w 0x2574424866d1a9b 0x57448b87f5058a 0xec42a38d4b10f6 0x21226a5c679075e))) (q (q (w 0x198c2974d4f9606 0xecc6a588cf09ca 0x21ea6a8cd43075e 0x151c174867f1a92) (w 0x1b0446786b91122 0xecc6a888db1586 0x235c6a183af0762 0x350e569858311a6)) (q (w 0x35461ba836b0b51 0x35145214d439a86 0xb142108d4e9487 0x290e521866f0cda) (w 0x34fe1d883b31a7d 0x34fc46d86511485 0x2b9413f88909487 0x6fc29c4ae590f6))))) (q (q (q (q (w 0x31226a9c2a90c76 0xacc29c4c498cbe 0x1ae469b8ae10c76 0x195446d88cf10f6) (w 0xecc32786510ca6 0x245a69bc3af0762 0x236a6aacd371a8a 0x21ec69f8a431a6a)) (q (w 0x235c4678d550582 0x35442a8850b0a0e 0x2b4c6a1853b0bf6 0x233a285c8d30b06) (w 0x17ee69b85511a96 0x2f4c26c8557119d 0x34fc46d85fb1196 0x21ec6a2853b11a6))) (q (q (w 0x31cc46145fb8582 0x236c46386511a3e 0x35142fd86c10d8a 0x21ec29d88d3075e) (w 0x17ee16288490582 0x234c2cd855d1195 0x35322fdc8d70bf6 0x2b1a521c3af0762)) (q (w 0x236c46b8ad388ea 0x34d652188c70d82 0x236c5218ad3118d 0x234c69a88d71a7e) (w 0x2b1c46b4d358bf6 0x108426888db08be 0x1b1458181831a7e 0x234c1d683b11a6a)))) (q (q (q (w 0xbfc2684d358bf6 0xeb41d88ac708be 0x235c3628d3f11b6 0xecc362860d0bf6) (w 0x350e46983ad0a16 0xec421084271a79 0x10b44a84d3d875e 0x352e33383af0762)) (q (w 0x11bc6a6c41d0ce9 0x34f446b8d451aa3 0x231c6a588c31092 0x34d44248d3d1a86) (w 0x233a69ac53b0bf6 0x29440df80e71542 0xecc16d8d311406 0x1f7439b83af0762))) (q (q (w 0x2a8613f86550cde 0x197464d82d51aa5 0x236c36086b915ca 0xec41d9827f1542) (w 0x1f7439b81f3075e 0x287443d86550cde 0x234c1b9837506d6 0x17ee69a85fb0a76)) (q (w 0x14e245fc27f117d 0xebc1d9863b0c66 0x2b9648a815c9543 0x326e21084271a9d) (w 0x218a69ac0fb083d 0x17ee46985fb0ac6 0x229a6a1c19f18dd 0x199c53848a79486)))))))) (q (q (q (q (q (q (q (w 0x29c633382b69487 0x108421189511185 0x352e46383af0762 0x17ec30383010c15) (w 0xecc1d6850b11a6 0x9942cb8bda8a17 0x2e122fdc5b50a8a 0x6f45e68193032e)) (q (w 0x142c1d783b31196 0xf7c18a48d3833e 0x352a5c2c1b30376 0x3842054d4b8cbe) (w 0xec45904d4f87b6 0xec469a4d53875e 0x249c1564d35875e 0xdcc1b58a1c9aab))) (q (q (w 0x336c43d4a1d86ea 0xebc1d886551aaf 0x245c1608d569ab3 0xec4448867f0b2e) (w 0x142c46b854f075e 0x11ec34c4d579ab2 0x18a469a4d598b2a 0xb0443d82c51092)) (q (w 0x12a40c18afc9a6b 0xc6421088a70816 0x21242a785051592 0xa7c0cf87ad058a) (w 0x1a4c3fa895d1a6a 0x235c6a2850b0b2e 0x356e160887b0512 0x35760dd81b30f25)))) (q (q (q (w 0x34d414f8d5b1196 0xb0443d82891aae 0x229c0c181249a6b 0x234c564802d0842) (w 0xa7c0cf8d5d1196 0x257469a862f0c6e 0x165c34987f50f5a 0x21246ab850b03e6)) (q (w 0xa2446b8d45058a 0x14e2469c2c110f6 0x64c65088cf0cce 0xebc1d9819f032e) (w 0x1eb46ab80dd0f26 0x35142c786910fea 0x230c23c82c110f6 0xb1442488d301c2))) (q (q (w 0x6720cbc50b11ae 0x328426b88cf03ce 0x65c11281a917a6 0x163c34887f50f5a) (w 0x3514285854f0126 0x1e4c160887b0512 0x230c23c8d5701ba 0xb1442488d301c2)) (q (w 0x354a049c8d706ea 0x169c28785150696 0x24c46581b309d2 0xb0443d850b0bbe) (w 0x234c6ab80dd0f26 0xdac1ba82c51092 0x1af2049c8d30536 0xbe435e419785d2))))) (q (q (q (q (w 0x349c3278d3711b6 0xec41d98597122e 0x3514049850b0a9e 0x2f1c33a434b91ae) (w 0x34fc36188c7114e 0xdcc1ba88910d1e 0x24c28588d70a9e 0x19fc5d3434b8696)) (q (w 0x1f7c49b88910f27 0xd2c43d8655159a 0x24e46b850b0126 0x33021a5c653122d) (w 0x24c43183af075a 0x150c56588ce914f 0x142c1d783b30a76 0x24e049886291a7))) (q (q (w 0x33b2431c4750d31 0x177c1ba836b0b4e 0x2b2e04981b70a16 0x24dc431c59710c5) (w 0x33060db8092978f 0x14bc660894f19d9 0xebc1d984e50aaa 0x322a4a7c6790126)) (q (w 0x233c43d85b5193e 0x108420a86630cce 0x1ff44ae866d142e 0x271c3f787f51256) (w 0x142c1d783b10a92 0x322e1ed86510cf2 0x2caa64fc42f1a81 0x2441d88417184a)))) (q (q (q (w 0x24c0db8c9f075e 0x253c4674091903e 0x1f7c3fe893716da 0x24421086710fba) (w 0x142c15082db0586 0x212444886510cf2 0x207c04981b7193e 0x13a407183168123)) (q (w 0x336c1448647053e 0x1a3c048887b0cce 0xdcc1ba83b1036e 0x1a6c049881f075e) (w 0x322c465864907b6 0x60c26840919186 0x3921bac3ad0762 0x6dc14f8cdb114e))) (q (q (w 0xa2452288cb0c96 0x11e456382c310f6 0x19e428583af0762 0x109c04983e70ca2) (w 0x347a1d6c0911092 0x194433c858f0a92 0x14ec56588d2914f 0xdd421188c691a7)) (q (w 0x257446984850cda 0xdac44889490fea 0x2c0a1b5c3e706e6 0x232c45388c7087a) (w 0x142c04883ad06d6 0x19e452240918ca2 0x2421b5c50b0ca2 0xb0c43d43738606)))))) (q (q (q (q (q (w 0x108457e43759a7a 0x229c0708b1c914f 0x117c58c83751092 0xdac2108373167e) (w 0x24436384a90126 0x15242c785df0d36 0x14ba1b5c50b1196 0x345a1b9c4e50aaa)) (q (w 0x252457e87f50842 0x60c254865107ce 0x177c34d80910d8e 0xdac44888d30a16) (w 0x10e46a04375875a 0x207c0db83751186 0x177c34d80910d8e 0x24c1d6836b0a16))) (q (q (w 0x24c2ad85aa8123 0xebc1d9837286d7 0x34ec33643738126 0xdcc465854906d6) (w 0x28744a487f512ba 0x236c28580930cba 0x2c4c467436b8122 0x1fd44ae850b06d6)) (q (w 0x326a1b5ca1d1292 0x236c1b58d4b0d86 0x34fc624436b8122 0x10846a586c31606) (w 0xdd604888db075e 0x1cdc15580e715c1 0xdd416186710fba 0xecc35c82d51a6e)))) (q (q (q (w 0x34fc43d827f0762 0xeb604888db1122 0xeb442484391605 0x230c04888db0d86) (w 0xdcc465436b86d6 0x19b446785490cba 0x24446d850b1626 0x2aac448437386ea)) (q (w 0x1f7c49b836b118e 0x21ec550819686d7 0x34ec3298655119e 0x24c1d883b30c9e) (w 0xdca048c09111b6 0x24646b809106d6 0xc42049c3bd1735 0x152c5bf41978662))) (q (q (w 0x152c27f436b8b26 0xdae30a836a86e7 0x191a1bac42d1039 0x2cc10943ad88ae) (w 0xdc20440b3815a 0xf1c1af4037880a 0x32ba1d7c0590656 0x2521d8c05f0656)) (q (w 0x2443e940958122 0x142e04887d68767 0x5622d5c0911435 0x2444f041598122) (w 0x1f5e0488a668fa7 0x2b6a40fc09113c9 0x24405748498122 0x21ee0488ae6815f))))) (q (q (q (q (w 0x5a00cc0910031 0x24400740178122 0x22460488a2a801f 0x1812453c091145d) (w 0x24450c46058122 0x231e048893e9187 0x33a2465c09113a5 0x24463648cf8122)) (q (w 0xaf604882bc91a7 0x268246bc09119ed 0x2444cc48db8122 0xdd61ed83748123) (w 0x14c249fcc4b0829 0x12c20d494f8b9a 0x153c33a4999808e 0x274e3ef86749343))) (q (q (w 0x278629d8aaf1671 0x181a4f2c557155d 0x2b7a50cc5cd0aae 0x340a50dc279079e) (w 0x1b0419e85cd0aae 0x28ae2748646943b 0x1e92517c5d3136d 0x299e00b8019001e)) (q (w 0x2a8636085cd136d 0x2b2e00b80190621 0xcd41998adb86fa 0x3c00c87c28667) (w 0x10c42694ae1802e 0x2bf600b801a95cf 0x31fa517c68b145d 0xf8c3234b038522)))) (q (q (q (w 0x1a3419985129633 0x14d46618b02967f 0x12ca5cdc64303c2 0x17342994c2588e2) (w 0x128435b4c498ab2 0x195c32c88829897 0x31fe5eb869298db 0x2772645c0630129)) (q (w 0x21243e949dd83b2 0x643d147d39992 0x1eea64dc00f002e 0xca42894caf802e) (w 0x76c07a81969983 0x19c52986ab06b6 0x65e2aa8435067a 0x1aca355c0f50241))) (q (q (w 0x252661c68d0942 0x1af20bcc17f02f2 0x84a674c68d0942 0x184215ec1e1057a) (w 0x129404a4cf784f2 0x2c1e3458b069a2f 0x275a625c68d1895 0xf3c57c4d3581ee)) (q (w 0x5e40f489a69a6f 0x2541d7800e934f 0x7a40f384a5062a 0x2bfc45b83e10092) (w 0x28544ea855314a6 0x621d7c0fb067a 0x32ba69dc68b0d1a 0xeba657c00f0032))))))) (q (q (q (q (q (q (w 0x345c35b43af886a 0x36c07183889a2f 0xb401c83589a7b 0x34541b4869c9a7f) (w 0x1b2636486fe9a2b 0x320a37fc6791309 0x129c20f4c838cca 0x35162a6866c9a83)) (q (w 0x1f0a645c0451915 0xa7a6a5c1bb0366 0x3743e24d53818a 0x1e7c3f34d5781ae) (w 0x6bc0da87c49ab7 0x357e29f87f09abb 0x35860d781b50f85 0x1a526b1c7bf0b89))) (q (q (w 0x2c0c53c4d658fe2 0xed425d4d678c8a 0x302e3248c0a9ad3 0x5625f2c55d17c9) (w 0x3ec090811f0152 0x15741aa4d6b8cce 0x15045da4d6d865a 0x85c0ce4bb589b2)) (q (w 0x35c61e7835c9adf 0x19b26b9c0d70f85 0x1140904d7592b6 0xcb42b0835a9aef) (w 0x2e526bdc0671af3 0x24ac3fe85210c36 0x3334188840a9afb 0xa7c67e8047035e)))) (q (q (q (w 0x3336070864d0242 0x1e526bfcaab113d 0x14026c0c1bb0366 0x64c5d24d838642) (w 0xa9a5d2c5350a5e 0x338a153c03f0082 0x6ec3d24ce38c72 0x6ac6c14d858366)) (q (w 0x266c01c835a9b07 0x2fbe5f782a89b0f 0x2d426c4c1cb117d 0xce460d4d8b8396) (w 0x72c2a385250dfa 0x36361eb80ee9837 0x19ba6bec5b51af9 0xee436e4d8f8a9a))) (q (q (w 0x2d642e183690f92 0x3d403381208773 0x14fc5434b5981ae 0x34c18e8996950f) (w 0x6d407a87bc9b23 0xfc26c9c121035e 0x304e3d687811826 0x33326cac4e9137d)) (q (w 0x19346674ccd80ce 0xf6636d83d8999f 0x365e14680d7053d 0x1e8206fc0df1305) (w 0x102a6ccc0d701ba 0x2e161968a3b170a 0x366e2148af11095 0x1e9a6cec7550645))))) (q (q (q (q (w 0x1bc43bd4d9f87ae 0x138c1e080550de3 0x109425d8117013e 0x36861208520884b) (w 0x265c08b80210849 0x6d40d7801a9b47 0xf8c08084189b4b 0x341e01f8d069b4f)) (q (w 0x1a7a4fcc1b313f1 0x1cdc3fe88bf1732 0x11241eb812e9733 0x7fe02981fe825f) (w 0x2dfa540c6651501 0x36026d4c4d90a82 0x1ebc5094d81836e 0xaba6d5c9c70b36))) (q (q (w 0x2f6a6d6c1a90b26 0x36c62cb8daf8b6a 0x147a6d9c0bd01c9 0x6a6dac30b061e) (w 0x298a6dbc1b30376 0x158c4c64db98672 0x36ee0d787bc931b 0x284a6dec5831425)) (q (w 0x36fe0cf8da50b26 0x37065b68b311625 0x49256cc43d15b1 0x3e40914dc380c2) (w 0x2bde3318af69b8b 0x83a6e3c5cf0129 0x321404a4dc983b2 0x83a642c5631122)))) (q (q (q (w 0x158c4488c8503ba 0xc2418784fc9b97 0xb2c0c781d29b9b 0x14c37883be831f) (w 0x13c62ba84f08de3 0x19c252ac66714a9 0x35c3de4dcf884e 0xa041554dd181ba)) (q (w 0x11dc03981409ba7 0x11c08180948283 0x17ac1c283be88ef 0x153c10145eb8bd2) (w 0xfde31083f69bab 0x2e0a6ebc54f1079 0x19745834b838512 0x330e32f8cc2960f))) (q (q (w 0x27e2674c65f19d1 0x12a46cd49f98c96 0x369e3338da69b37 0x3152588c6c51621) (w 0x5fc5ff4c55808e 0x2fb62168bec97ff 0x2b62513c43b144d 0x194c4e84ad98302)) (q (w 0xec62ad83b093a3 0x2e6a54cc4351531 0x15046c54b9b8c72 0x376632886fe9b17) (w 0xd2000c1f30001 0x1a1c66840358372 0x376e3268d3c99a3 0x2e1253ac30f14e9)))))) (q (q (q (q (q (w 0x195c6be4b858c92 0x339e2a08ce69afb 0x36b2698c6591a61 0x14f41574dad8a82) (w 0xee61d583b8855f 0x1e260dc2c11835 0x156c54c40798c2e 0x1f4e33087d29533)) (q (w 0x33426c5c65b1b15 0x163c6914cd18b12 0x339e3298ce69a47 0x36b215ec6650579) (w 0x196c60d4dad84ca 0x1c661ea87188cb7 0x1cdc2dc81c717dd 0x63c45f41c78ffa))) (q (q (w 0x225a0c7c27f0d0a 0xe225f7c89914a6 0x32fa1c4c00f0032 0x2ec6834c1b8cca) (w 0x1c943e4414d829a 0x90c2b7818f0b86 0x1ff445f8a0d0d3e 0x1c9613f87370e8a)) (q (w 0x10e02180410a45 0xa7a65fc1b51b75 0x1eea683c0dd0376 0x332a6ddc0e301b6) (w 0xe41884ddd89b2 0x26fc06f8be69bbf 0x3786196856101bf 0x2a6a685c4e71a15)))) (q (q (q (w 0x36c00d4a9b8b36 0xdc64e4de381c6 0x2e6632c8b98993b 0x1f0a6f2c4df0a3d) (w 0x14326f3c0e301b6 0xf54591450d8b46 0x16343b54de988ce 0x168c2884deb8b3e)) (q (w 0x123c50582cc9bdb 0x3272505c6850252 0x2f9a6f7c64109da 0x2b4034802d0056) (w 0x2b6196835b06aa 0xdc202832715b5 0x18ec2748d3c806f 0x6dc2898be70c6a))) (q (q (w 0x2b6e19686490ac2 0x34525f3c2891485 0x2ece5d487871766 0x37b268ac5630c1d) (w 0x4d41f94d3d8652 0x87450641398272 0x29d42804ded850a 0x2ea433c88d49be3)) (q (w 0x37ce36e8dea9753 0x1c6633e84670e31 0x19c2388c7770e21 0x4044fe47778caa) (w 0x6a467f87b09beb 0x2bf22a0c541176a 0x1a2c346800f1a76 0x18660a486188f63))))) (q (q (q (q (w 0x2bf60d081c516c1 0x33fe2a581a903f9 0xfca1c4c0170711 0xdf41c44df787aa) (w 0x37e62a185208713 0x181a6a3c04d1a8d 0x2e7a6fdc5a30aba 0x151448d4b9f9886)) (q (w 0xf2c24d8ae69237 0x1afc59a4ae78d7e 0x310e25186b6966b 0x29a2123c219048d) (w 0x256c3394a69879e 0x37fe32588f29bfb 0x38061f084a10831 0x351e1fc8d47022d))) (q (q (w 0x11b423083ef1be1 0x381635889349c07 0x2cfe324863b167d 0x3122703c39f0b4d) (w 0xccc2864c4983c2 0x158432189be8a1b 0xa4459b4e0995b6 0x382e329898a966f)) (q (w 0x344e1d58d130b89 0x38260db842b1c11 0xada559c4271565 0x2c4a0cac193032a) (w 0x157c10a441d883a 0x1a2c60c4e0d836e 0x383e2a689169833 0x28ec0d981bb0625)))) (q (q (q (w 0x2da669d8b689c23 0x1a5434c867f1249 0x152455787b0924b 0x6464d863b0626) (w 0x306400b8389001e 0x14fc3d143898a76 0xa2467d4aaf8f4a 0x6ec0d9831499f7)) (q (w 0x35de0238d769c27 0x37d2525c59b1495 0x117c5264df58512 0x19441e884d509a6) (w 0x19842ac8a22949b 0x385623a8d649447 0xce416a848919c9 0x30dc5b68b95037e))) (q (q (w 0x339649587fd16a6 0xaba67fc26519fd 0xdec2d442af8b26 0x2f7c3374e1786de) (w 0x86412e82309c33 0x1c4c3988b5f1252 0x166c33f86970ff6 0x38760b884751c37)) (q (w 0x1eb44ae836b0cdd 0x19744a74e1f8a96 0x1a7a710c559129f 0xb7616e82cb047e) (w 0x19ca711c5490cdd 0x1cb41184e258852 0x27aa396c5931c3e 0x152469249eb8a7e)))))))))) (q (q (q (q (q (w 0x27d614489f49c4f 0x19b26f2c5af1bc9 0x53c35047e18fc2 0x35ba0a7c2df059a) (w 0x1cf415482cb037e 0x191a6b7c27f0e96 0x113464e8def0516 0x25440b084a708ae)) (q (w 0x198c1ed833d1392 0x371a714c64d0842 0x156c1d985331572 0x306c540815f03c2) (w 0xf6c20443b38512 0xa2c64e4dc78842 0x38ae33183db0c8e 0x2d3a716c3cf0c1d))) (q (q (w 0x1dd25a7c923126e 0x165c34c4e2f8eaa 0x38ce1448d6a9c63 0x1a5a71ac3db1995) (w 0xf3c66a4c039806 0xd6266ac0ab0112 0x2eb46aa4e378156 0x15746ca4d5584fe)) (q (w 0x38e633f87a69b2b 0x1fe406786e507f1 0x2f52372c4790d22 0x9a41014bd58d0a) (w 0xc4418a840484d3 0xdf400c800f002e 0x1904277803686fb 0x38ee1628ce6806f)))) (q (q (q (w 0x35ec51b81b10625 0x175251bcde10ac2 0xc9c56545d58d16 0x2f45fa4acb865e) (w 0x12f434441198232 0x12f634586b70baa 0x1b0c40f8e051621 0xaa40a880ee8d13)) (q (w 0x24dc53f42a9855a 0x2fd61a7840a9623 0x27065da859b1381 0x2834094812b13ed) (w 0xae24fbc685059a 0x2f9a6bdc2e901e6 0x3d420d4de185d2 0x2e6c5404e0587c6))) (q (q (w 0xe7419b4b9b8ab2 0x69c49040338066 0x1394535439d8342 0x19c2ad821094d7) (w 0x38fe61a84fe9c7b 0x1a62720c65d1831 0x24dc52b4e439226 0x6a45254a57933a)) (q (w 0x299a525c937133a 0x1a4a722c68d0d16 0x282a4a6c2cd129a 0x292c4e94e4785be) (w 0x361447949d38a9a 0x185c5914e4993a6 0x14ec4df4b238c26 0x5fc07d8c2a9c97))))) (q (q (q (q (w 0x20bc1448a4310f6 0xd0c05a4c2b886a 0x21ec17a82f7067e 0x393633382b912c6) (w 0x29bc707c2c51c1d 0x6bc5b4859b10d6 0x4046c28ddf11e6 0x23f403b867f1c9a)) (q (w 0x102401c83991132 0xa24417829f0816 0x193461588510cce 0xb545a24d8587b6) (w 0x299426b8623033a 0x1eb443584fd03b2 0x1fbc3fa82c50e8a 0x19fc2cd89c7122e))) (q (q (w 0x372c4354b458ca2 0x23cc5a289090a9a 0x199c144882f065a 0x36c3d28c2b10a2) (w 0x361414b810301c6 0x2d1618c88fd1132 0x39145fb819b0c8d 0xa245a288ff05d2)) (q (w 0x1e941ed864d0cce 0xc9c6c280e301b6 0x38760d48e1c968b 0x11fc3f688eb11e6) (w 0x21ac3238e45073e 0xba45fb8a650336 0xa2446688b1105a 0x193461588510cce)))) (q (q (q (w 0x1e940c480c507b6 0x83a726c0e301b6 0x21ac29d81d911b6 0x20b42148e1d1c2a) (w 0x62446688b1105e 0x383c4354e1d8cfe 0x191c2bf819d03b2 0x387447588d709de)) (q (w 0x299a2bfc67f0b36 0x191c1cf84510aee 0x15fc47984e915e6 0x2d1460f8e4d14de) (w 0xa2414b889911fa 0x193461588510cce 0x36c3d280c507b6 0x15fe0818d8501c6))) (q (q (w 0x23ea46bc59b122d 0x200c526895d163e 0xb1422b86a1094e 0x122443588ff0c8e) (w 0xbe417b87ff0336 0xb5417382e910f6 0xaec20c89bd0cfe 0x15fc44c88fd0572)) (w 0x361407180db0f4a 0x21443338289105e 0x10b41ed864d1856 0x29366158b750aff))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,990908476992716841),(2,119686534117683002794442758),(3,14942159955973048942596),(5,125355601207443),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1080952980809744496),(15,89464347826477860678582277),(23,1026937276964839561),(24,547234787033035532597908938897),(25,125358554259597),(26,73753035317166962457616517),(27,73752850809213623079706787),(29,1603340298196131881),(33,13208400238713586335751),(41,1188963496839159812),(42,1188972292932182020),(43,1044928033289543813),(52,756688309946753156),(53,500914421643819640010762882085025894088710),(60,32702359268957250212457692545367717987218651922436),(65,14942214005766452543494),(72,127005875314822),(73,12987016787981905887249),(74,95668115996806),(77,12986944728738331500553),(86,70126147119328881896915096),(87,105015240040582),(89,1044950023857815697),(92,767558489734897463723427012627),(100,12544200349672429264915),(111,574473397201542199399748411526),(116,31435207508692062565507091),(119,1252017190694215698),(120,1252030385236402194),(130,819742003801809042),(140,100066363891861),(141,53198971810228306418278551),(151,10404346509174138716187),(152,12819062930),(156,12544182333624451080219),(160,1279069028584996884),(162,77380624486814178847211616),(163,12986944727638819987479),(165,14093884496544901898271),(166,2877935295169147625488),(167,945881095376892777165056524319),(169,554629177676250378731163729936),(172,9076622340864248823952),(174,208915733127276),(186,693275741697817789794676293649),(188,95668317397126),(197,12544182333624451440660),(198,53839737680053527868115015603807658009),(199,427446166400878266673539182869554963791912),(200,124825206662251983023669283),(202,1107989974220054691),(203,77682892790174935692812422),(204,75566940623001156505100451),(224,37726371519691933227391263385283316031883854266372),(227,8376949638745599293726225085095977),(231,108203030288100962167349295),(232,10846928735012546469922),(233,10847144907794660253730),(234,10847144912193109418018),(245,819750800968704162),(246,1035923583082487970),(247,1035927981531660455),(248,1035927981531652258),(251,1062977070777917636),(255,49186790657683288132431426656669925380),(279,14462751817976563679278),(286,89464606297072073175277604),(291,124825649438162294101368870),(294,1080995317913796785),(296,8338788606713825362083),(308,732894659248524227467725119496),(320,14499438109751106387972),(339,1396149973103861767),(340,6288235307459238464549777781751826),(343,4685981958111746195492),(346,104465886920854),(350,70126220757662196755923078),(361,11585118262331839897626),(366,945881095376892777165056524335),(376,1153061704621629599),(390,7261360160768445546259188925120516),(392,887298196832829572),(393,109412279795844),(394,950348591616016516),(395,1022406185653944452),(401,1459212463857246212),(402,1459221259950268420),(409,1053968221517553861),(411,1026937276964839556),(413,2670663),(419,1108007568217915529),(421,4612235516962535170104),(436,277332120402588647808542720046),(437,1603346895869878313),(438,923326993851793540),(441,107598567396306946577735716),(442,15369732309),(443,986377388634980484),(444,1058434982672908420),(446,73753109063630655013429452),(452,42374132442591254809778657848599134313),(455,980563363679120083354257047618),(456,128452353245149422426816524),(459,9445818464106941358256),(462,2150158270771006118232481115291654),(470,74357940935343790536409266),(471,1148544913941913753),(472,1040450274937086085),(473,9371986429822308262022),(476,18445188629502782599727253331441336326),(479,1513262256791060496),(480,1513271052884082704),(492,222854597576037129198608891908),(501,170161456580996710507124760424439295016981),(506,127008492896406),(507,12544231877068844466196),(515,990910679573102740),(519,13909281931324297969696),(520,1004417079267483784),(523,122060287819926),(526,4612235519711247040600),(530,32156827529098476517428733506245213678480058908676),(549,124834135071056535090585620),(561,25502392411),(562,12987079838376621965344),(564,421969742677092898114105378711087295365124),(569,12987016787981637361696),(571,100616992120976),(576,15034196180),(579,1099010815599329485),(584,1576312652513886238),(585,1576329145188302878),(595,1144037465621479582),(599,89464347826481709439066147),(606,42540468488703771131197112792959418502),(625,12544182333624384331796),(632,1067479570826682530),(635,10478164997470417002516),(636,1657386792259280944),(637,1148553157192073382),(645,631422266376500904736559669382),(646,4949504701120663904890212757184717),(648,1062977070777794724),(651,15385147558010628513860),(665,1071984270166769830),(667,990909029164671124),(672,37782732347130697788760102),(693,1071984270166646947),(694,108203214755541697383677987),(696,126941712560545388294848554),(703,126458132881510),(706,1148552060566462642),(722,16108069092),(725,132503030710406),(728,2576145827663652890332513010057222),(729,14094388902452215595102),(731,15237830327094399754299),(735,115457101795695841316945967),(737,13503521126143666995246),(738,13503584177088541573166),(739,13503584176538450182190),(746,9445881518899972260015),(748,1080995317913796782),(749,1144046262788374702),(750,1144045712696983726),(757,911225422852347124974847655952),(765,572025879736934441),(770,9408924973207454621830),(780,84628054283738580041015316),(787,15532708014095745040434),(813,886458768070679617315417808937),(820,13134617768217264201764),(833,15237582615369187237914),(836,631422266524052355272494284934),(849,4259615215139179625607818890244983145778774022),(850,1044962121639837846),(853,972861642084868232),(860,1153061708313116862),(861,62870636635070971071570060),(868,10219793473103403728900),(869,14352044320389790793794),(870,14499438098204019703812),(871,140204242821286),(872,119988322720105807885680644),(873,14647012050793696116740),(874,3456776130016700186244668786318051409599184900),(875,14794766178158820032578),(876,14610172612439680614406),(877,15089733908562725355524),(878,15089787958356128956422),(879,257522056795314166894040481812),(880,972894630655066260),(881,3481897),(882,37783433354948290812608537),(883,3547417),(884,15237960931483593752626),(885,23575750763100529028571140),(887,3252489),(888,29017208385577808033816580),(889,14351918195407746891782),(890,14462598659850004201478),(891,9224480056518695936147),(892,14794640053176776130566),(893,129661279064764051601522700),(894,7261870194180952373614738944606230),(895,4686036009553343717432),(897,3252503),(899,3350807),(901,2924825),(902,115153431089379335219609608),(903,1711436586065731685),(904,2760987),(905,3547421),(906,10662569380665836568582),(908,15827869416879370706970),(909,89464347826477860678475781),(910,3186983),(912,3252519),(914,562167574122569586529438705137073774845992),(916,1337633967495118904),(917,3547433),(918,34155880898644133745598500),(919,4612235513110485868556),(920,3547437),(921,124826092376219787239112746),(923,3383607),(926,3547447),(929,3350841),(930,3383611),(931,3416379),(933,3547451),(934,89070240825423),(935,3187015),(937,3219781),(938,3252549),(939,3318085),(940,3187039),(942,3252551),(943,3285319),(945,1076457628526428294),(946,2150187987981889525463080228667396),(947,14610298737421724516418),(948,65968943141580608564037695745023950854),(949,15053020595190753755202),(950,126035018231857714397929491),(951,3481959),(955,206714092060727),(956,1328614672068870160),(958,3481969),(959,9003096605238333579428),(960,3449173),(961,35667296643782474791059492),(962,4612172455571360464921),(963,14499618272979467206722),(964,2271904730338006229879626697916446),(965,3318111),(969,208915598811195),(970,756693807639068712),(975,3514721),(976,1144003375592931454),(977,1026909785281298532),(978,1035916984536039526),(979,15237560108916392214578),(981,17047142519),(982,3449189),(983,3121509),(984,1148555909796561008),(985,2393604140929220610521119094079558),(987,3449191),(988,819744202422255670),(989,729666712316706840),(990,89070240825468),(993,1008895386771816544),(994,954852191243370580),(997,1044931881915932808),(1000,139652070842487),(1001,9408663734191557648528),(1002,37783433399989785114329138),(1003,9408924968811958116486),(1004,1053962173800874068),(1005,959354691829006472),(1008,202867815022680),(1009,1130522268021661844),(1013,14611532742963090800706),(1014,8707894651364685938852),(1016,209464884789336),(1017,17114259622),(1022,3383679),(1023,1144006124372000887),(1036,95668115996730),(1037,9003078578194030895252),(1038,1031445275444158674),(1039,140200551514246),(1041,134152700854420),(1058,8892123365033620152460),(1060,1148522920622030982),(1071,1085498367583641763),(1073,208915598811233),(1083,75566940623006105582846130),(1085,105015642554502),(1094,89070240825402),(1096,1085464828318040198),(1104,75566940582470409327886514),(1105,8264871011734195830873),(1107,8523220018652425355398),(1109,1130524467246309524),(1111,415961757322706005379592093700),(1113,1026943871617933408),(1115,1148547113166889158),(1117,564532698138107373520033136656),(1119,11437553315291949621286),(1121,633902378359572664728616812678),(1123,631422266524052338778813243526),(1125,77077913394049357761085574),(1127,824256600021794950),(1129,1107986125325230224),(1131,4612235522460093292600),(1133,97318121750662),(1155,131956831232101),(1156,131956832239721),(1157,1080961229026295967),(1158,1080963973174321206),(1159,8892371075659052949640),(1160,209464884658232),(1161,3121529),(1162,209464884789304),(1163,4612235522460361752632),(1164,208915598770235),(1165,1603343596663906345),(1166,15772393684),(1167,1067478470845169868),(1168,2150158270771006118228631549427716),(1169,3416405),(1170,208922511122524),(1171,1582191373794258791636246970105860),(1172,386576056526328996030301003998396661497862),(1173,3383655),(1174,2941285),(1175,107900983327660189825122342),(1176,4058770141607484645417),(1177,3088695),(1178,77380144799411771899379857),(1179,3416445),(1180,9445881521099733975223),(1181,6896623450106886094795237938077716),(1182,1711498158918287452),(1183,609131789071190608975794200722),(1184,12987070831177568550944),(1185,9445818437714434056345),(1186,402934868776915099712931983710390831095846),(1187,77380661380303429066801329),(1188,208915598581819),(1189,9003002018649833939091),(1190,37783433354933995416469530),(1191,9408924972660920434854),(1192,1108007568621084870),(1193,886400735498763035597200613417),(1194,13577312604388730732585),(1195,1108007568621084822),(1196,14094316844858177667182),(1197,3088743),(1198,3449209),(1199,2576168112700828914875934930878544),(1200,3121521),(1201,1108004269884752022),(1202,240188780772721990180549558340),(1203,4612172460519364100121),(1204,37783433305411993916342304),(1205,15772418269),(1206,2150158270771006118235229424582662),(1207,309521886043754414385807261716),(1208,115457101795695840444506167),(1209,9003056068991047205027),(1210,2576168112700718175857000131002448),(1211,9445818464106941382825),(1212,125905424138393),(1213,16442687572),(1214,117108257243272),(1215,756693258352721960),(1216,7859114700806403817619),(1217,567045152502920110435027959940),(1218,4612235522459623399480),(1219,954858789118541908),(1220,9003033546046450606276),(1221,1693418338661490744),(1222,8892344072204706979976),(1223,3088725),(1224,13909241395078958186516),(1225,35667149038294789903548436),(1226,959364587500781715),(1227,1531277205324726292),(1228,135254427451527),(1229,70126110225840184721735812),(1230,3416421),(1231,13614183572338788548676),(1232,1693415588204314665),(1233,3088741),(1234,1044935730609332360),(1235,8523220009306576568454),(1236,37783433399995283008036920),(1237,8449433037409717370904),(1238,855784545857069206),(1239,12282282131),(1240,100617059377302),(1241,562999987106652228),(1242,70125667260751747770007684),(1243,1153061709118554295),(1244,1603338098971279396),(1245,6494042136800291741832),(1246,1107986124989816982),(1247,1044961022799683748),(1248,4612235514213554683945),(1249,208915598639163),(1250,9002984002600916123795),(1251,208915733127269),(1252,127008090243222),(1253,228706338275416),(1254,1108007568620593299),(1255,31435318189165301587034148),(1256,486445391383298084),(1257,563005484664553513),(1258,127008090022035),(1259,1148518522240098454),(1260,9003074085041173471428),(1261,1148536666531086486),(1262,8560320675132556468360),(1263,8892375574860164022408),(1264,77077544423139636843192361),(1265,1085495064887845000),(1266,1148550411634622662),(1267,14056991003448674074683),(1268,4686036004055584038967),(1269,4353895527686974406692),(1270,77380144857966264442216645),(1271,1693418337587601464),(1272,206723823353944),(1273,140200014921878),(1274,1099004215442088084),(1275,427415755929323171560023963161679183790084),(1276,129757943210147),(1277,254443782487278882599412736104065745586019662980874256),(1278,104465887019158),(1279,111225861386506744800010320),(1280,1062977070778040533),(1281,11437553315291949621270),(1282,4612082381929344098329),(1283,1076487866035806344),(1284,77380661380308926557708457),(1285,115464000900485858934087711),(1286,11585127269531094761514),(1287,111225344855152483302244369),(1288,163424406938748711427205283844),(1289,1603340847884836900),(1290,127007687368857),(1291,206716709699640),(1292,9445881516151260635344),(1293,77380144830936419401400465),(1294,140203907670184),(1295,633902378359595152490049437830),(1296,77380661380308928101400766),(1297,9408924972110828724393),(1298,1044952224827121797),(1299,1098995421160874117),(1300,9003096604688644874436),(1301,75566940623002805772632227),(1302,3121463),(1303,1153061708111863991),(1304,9076883580983483097286),(1305,206716709568568),(1306,4612235519711314051113),(1307,567044850271465191934327406726),(1308,1099008066954502308),(1309,127008962683044),(1310,73752924596188818204934349),(1311,1004400035360940166),(1312,125905424138373),(1313,104465887019161),(1314,4612235522460697272408),(1315,1153025969554137233),(1316,732891636823294734149783724068),(1317,1878069771070382121),(1318,1035928530549121126),(1319,11437801045707047976967),(1320,93695551328666912121307177),(1321,15504023718),(1322,100617260679321),(1323,126035128867289459990429732),(1324,9003056068993060470917),(1325,583965419778721227991349012619957507399700),(1326,31435318189156504420139028),(1327,138003474981069),(1328,93696104717478324525719593),(1329,108205022599511867673821254),(1330,1107989974220087459),(1331,1053968771273293926),(1332,9445818463003671339153),(1333,9003074084491282948260),(1334,9003074083391569993892),(1335,17047535735),(1336,104465887019174),(1337,7221379649562506678158901750562836),(1338,250093812170447533423001124868),(1339,16442687588),(1340,972892981521997977),(1341,13134568226422474448964),(1342,4169428086949073575977),(1343,208915733127265),(1344,1040435979809603753),(1345,1400684362278305848),(1346,61146779985817826891402312663854989328),(1347,13208400242012121243718),(1348,9445818463005818880111),(1349,12986944727638820388889),(1350,37783101313563760603562032),(1351,37783433377477285340905520),(1352,309521886043754414385807376404),(1353,1582191373794443236556237485244420),(1354,12544339963460102823956),(1355,102763306790159455309414420),(1356,127006747730073),(1357,4686036001857030864932),(1358,37782916828106975730884644),(1359,1130507972357013670),(1360,1148555360108077239),(1361,57430728741759515966472329),(1362,4612235519711112790072),(1363,134155184283796),(1364,1044928033423917201),(1365,208915598680123),(1366,77078245471474781429055651),(1367,8486529183691675041897),(1368,1044931881915957401),(1369,13872483030314798194713),(1370,14093884498194169839678),(1371,1044931881915957393),(1372,132502493905041),(1373,1103514415360499881),(1374,9224471039422762508466),(1375,1144045712361414830),(1376,4685950429615417294919),(1377,1148550411634647238),(1378,4612235522459287879736),(1379,572025878327525432),(1380,113652161634521761922613284),(1381,1053962173867925638),(1382,1693418338661105705),(1383,9408884439714182324393),(1384,131956697178221),(1385,572025878663069752),(1386,4612217502563220258872),(1387,972878135564640392),(1388,1153045214564393105),(1389,8449581680388421787782),(1390,633902377990552192321987133609),(1391,633898146455031147736273125552),(1392,1053965472738410592),(1393,631422266597888873914160619654),(1394,4686036009554082070584),(1395,140203907621024),(1396,7748454942596971502354531498279030),(1397,1044956624082018502),(1398,1108007019066622150),(1399,14094388937636923261046),(1400,123155503587413),(1401,9003074083389556687011),(1402,1044953874766020617),(1403,1071984270166966488),(1404,9445881516150924902576),(1405,4612082381928404574233),(1406,1860043274912604195),(1407,127008492945558),(1408,208915733127260),(1409,109413689352324),(1410,13134568226422339739683),(1411,1153061708111863998),(1412,9408924974860010840240),(1413,9408965508355497377971),(1414,37783433399995283477856344),(1415,309521886412761362250599170104),(1416,229256698241121),(1417,206715770167384),(1418,9445818464106203160752),(1419,1008911332173398112),(1420,9224480056518695600275),(1421,9445881518900375281854),(1422,972870438983245972),(1423,1693423286463430697),(1424,999917877821104281),(1425,4612221997366486147092),(1426,206715098693673),(1427,9445881518899032973502),(1428,125731532119097580047220756),(1429,8449581680387482091654),(1430,104465887019167),(1431,8377244298097210755910629065547877),(1432,3137913),(1433,13909417057457074323518),(1434,140203907621084),(1435,135252682399891),(1436,131956697014313),(1437,4686036004055450058808),(1438,8449410519962276364451),(1439,77078282319927483605622948),(1440,761199607497760901),(1441,71939609518613187676946601),(1443,108210888664127307311235110),(1444,130857454854370),(1445,7221379650771543236788617971671108),(1446,15237582615369187237947),(1447,15385147558010628513812),(1448,108203214782563847118823462),(1449,13208440776058035019814),(1450,1148550408412987552),(1451,7261870194180952373618037546737705),(1452,118758598451347),(1453,1032473428561955796012945842181),(1454,98416089661564),(1455,1351139264590807057),(1456,15237474508083852247075),(1457,3122224120148755144278218918196238449356472324),(1458,1531274456747122755),(1459,2576128492272046993798200480104454),(1460,631423777976407215946939539619),(1461,13208332683067693391913),(1462,14093884496544566927422),(1463,76775792637627842386378920),(1464,628947897750370604595241828550),(1465,14093884491596093177915),(1467,1099005867797004421),(1468,1531277205324840985),(1469,1080989266169692265),(1470,1053962173263822902),(1471,13134568226422340206633),(1472,277330608654923736974124138512),(1473,12013568054),(1474,8523427205130031890566),(1475,11585104749883086422035),(1476,2576168112700828914875934930616368),(1477,9224362949183414198299),(1478,1099008066954502349),(1479,1585320401323098191),(1480,12544222869320035377172),(1481,13134590746069945851940),(1482,14093884496544566927454),(1483,1053962173263708200),(1484,562187348620351752458918858281664356220983),(1485,8892371079507813466281),(1486,65305546110558776927524043133746167844),(1487,534980375038277396597455464525083279769606),(1488,4259615216634763967248433248561690547450937350),(1489,14093884494345543311407),(1490,609136625549358428175966994597),(1491,208915598884977),(1492,210015244697679),(1493,89464680084048367610806280),(1494,93696104717478324525588505),(1495,1148555360108134625),(1496,12544213862120780636180),(1497,4259615216634865394156568640982651165454385182),(1498,1603350193733673001),(1499,1531272257522393108),(1500,866660789736636188410287210516),(1501,115457101795695841719967806),(1502,118779396932022974044848134),(1503,118479416146543790589607942),(1504,693273020434100502167801700360),(1505,37783433377478385121165392),(1506,1080992568060772464),(1507,229256563925089),(1508,84628054252205135909519377),(1509,89464347826474012052168712),(1510,4612235519711247114276),(1511,128657491853436),(1512,767558489845582434514896150550),(1513,4612235514763310546985),(1514,14093884494345341984823),(1515,14056927951404959334448),(1516,207266331140155),(1517,38388006967750141965828144),(1518,1080989815791288422),(1519,208915598860396),(1520,229256563695675),(1521,1130538761300148422),(1522,8892393618948440137876),(1523,12752183449),(1524,1193500085842386948),(1525,77077913407560158388289670),(1526,127007888695449),(1527,91266311028794),(1528,84628054252205136379322373),(1529,8892375602351109079176),(1530,73753072152125359902589065),(1531,135252682399910),(1532,972891882009985093),(1533,8892393614000101294220),(1534,2619734914735068463108),(1535,761192459732680849),(1536,9445881521099733590183),(1537,309521886412761358952064237618),(1538,12214820918),(1539,25390246427773483714920452),(1540,9002970490152766611604),(1541,1031443076219551892),(1542,32702359268957250212440356246034249900080356261892),(1543,77380661402831324217843931),(1544,13577312605488242532400),(1545,1042378157802076468892043608100),(1546,14093884494345342271579),(1547,73752444949314401803092101),(1548,77078097897524392185446578),(1549,1040432131183288470),(1550,7221072671868413954247777107345417),(1551,1098999269854716100),(1552,1098997070629994589),(1553,1098999269854716057),(1554,106389051217824416216514592),(1555,74356907845604322384740501),(1556,9002984002601856040981),(1557,126456119369830),(1558,13134969048988400787554),(1559,7221072671868414098366813877084258),(1560,972894630655066265),(1561,196271215050844),(1562,4612172464368393093208),(1563,13208440776058035019846),(1564,9003074085041039229097),(1565,12987070831177568550937),(1566,194072191909980),(1567,1711436585126092892),(1568,1031449121452834983),(1569,77380661420849020523757727),(1570,534970405564630251497344240197709959593990),(1571,633898146455040156584795308208),(1572,9408924972108949676201),(1573,1153061708849963198),(1574,25502392427),(1575,1607849945137348664),(1576,292186494105866033488359522340),(1577,1107989974220136617),(1578,8375812720143709257879),(1579,9445881521099398504607),(1580,1148518522240229545),(1581,13577312604388730216457),(1582,1040457420219154594),(1583,9076883580983483097254),(1584,1085495064887869604),(1585,16175161575),(1586,972864940955304072),(1587,1153061709118496943),(1588,13909331477518141374500),(1589,207266465685612),(1590,126456052047991),(1591,292185284589538910177780351012),(1592,1693418337587363865),(1593,117111277412505),(1594,886403455877045606638934573094),(1595,792726454156722215),(1596,32644834507274263938359332),(1597,940937193163728710173769506836),(1598,9224371956933029175443),(1599,37783433377478385121165360),(1600,972865490711134341),(1601,127005875265686),(1602,8892114362782906040454),(1603,1044931881915941017),(1604,9076653868811560411283),(1605,95668116070537),(1606,1711437685778686053),(1607,11437553315291882373142),(1608,14056991003448674394150),(1609,210565000568933),(1610,37783433305411993916342297),(1611,1144045712898310318),(1612,2924855),(1613,1053967671761666148),(1614,73752592536779443454361734),(1615,1031441423663308934),(1616,13134590746619634556964),(1617,65139919988403118505392991128179048454),(1618,13134644792563942072356),(1619,1148555360443703471),(1620,127554691563665),(1621,4686036006804967432228),(1622,9445881507354093289625),(1623,1053962173263577112),(1624,1067478470241067140),(1625,4612235505966143651865),(1626,4686036006804967432240),(1627,1144007225158811774),(1628,77380144830929271703249072),(1629,8560320671284265549957),(1630,125905893924997),(1631,92919806705788),(1632,9003056068993060806820),(1633,140754603065563),(1634,134152365178917),(1635,1472690273363501060),(1636,135252212596871),(1637,40545835399340253686278708235583922274),(1638,7969952804431033737362),(1639,959382730449256582),(1640,15495773987504701325371),(1641,9445881515050876141728),(1642,77380624486820780614754441),(1643,14093884498194169970782),(1644,1107986125593821343),(1645,122059079737491),(1646,9003056068993060470853),(1647,9076870068535265927331),(1648,131957436293324),(1649,122060287819955),(1650,8377244298096214631730648749760613),(1651,3984960646214125551657),(1652,140203706245310),(1653,1157560356446814358),(1654,1112518865903722660),(1655,13245334264205453803579),(1656,13577312605488242532399),(1657,9003074083391570215081),(1658,1144042962843959422),(1659,9445818463007429755025),(1660,941344691298836612),(1661,1098978925734953093),(1662,1098976176955924613),(1663,10920981453923043057702),(1664,1085497817693896828),(1665,77380661366798129219289256),(1666,628947897897692317117173514372),(1667,1099004215106412677),(1668,1693423285389688857),(1669,9003096604688644874404),(1670,309517654655811810594019278868),(1671,9445881518899435651262),(1672,819747494983811097),(1673,311994743918519630106273644550),(1674,9445818464105330507945),(1675,633902378359595160186630832262),(1676,228706338144312),(1677,102763306790159455309299732),(1678,14094172729670303137886),(1679,37783433399995283477897301),(1680,209463945134136),(1681,127244054709420435014230052),(1682,107599010140684363212816420),(1683,572025879401398328),(1684,11437427216151650689062),(1685,1026937274548166740),(1686,2580791),(1687,170981977817144),(1688,4685941401522824208422),(1689,93696104703966974746763283),(1690,1148518522240098457),(1691,9445881516150924640401),(1692,132506520461478),(1693,140204578537635),(1694,1085495068914720932),(1695,1044949476048150661),(1696,628947897160002724545655193750),(1697,408555880113173237165707304998),(1698,1693418337856061481),(1699,3791507838552988494352335045440649873563262996),(1700,37783433399995283477553193),(1701,1031447471044313184),(1702,4612235514762706485304),(1703,1098997070629994649),(1704,37783433336938840306917432),(1705,134152365309973),(1706,28317910073432023154060602921871686607079924170756),(1707,954852191713271892),(1708,208915598811213),(1709,3088737),(1710,954856040809250900),(1711,1715936336127238232),(1712,1008899236337696864),(1713,14462814868921438257198),(1714,4612235522460093218904),(1715,972878136839708804),(1716,12987449133546133454880),(1717,972878136772599956),(1718,8892362086604223414470),(1719,589406613808621345643085979123021953564727),(1720,8892375597402098376840),(1721,8264871012284152971360),(1722,197370256883800),(1723,118757524668551),(1724,8449581680389763965064),(1725,9408947463717465038995),(1726,124826276857169123925016614),(1727,1711507504834256993),(1728,125905155538984),(1729,107598235323386772274356229),(1731,70126110225840184721973384),(1732,93696436957031684236566569),(1733,13208364209366676987945),(1734,10256772556582583205911),(1735,1693418337855799337),(1736,1531277205324800005),(1737,65288230001864950351462524),(1738,1085493418573201571),(1739,134151425695891),(1740,1144003376062832766),(1741,116558433886297),(1742,1787975236655292420),(1743,124826092412243085223149587),(1744,886400735498763035597200678959),(1745,32156827529098476517428734414009561607719648174100),(1746,1080956830375624816),(1747,122060287697043),(1748,1603340847884836905),(1749,572025879065829412),(1750,572019281996062761),(1751,38388006967749042185756720),(1752,4686036006805034557488),(1753,954846694020915332),(1754,13208400242012188368963),(1755,1080989815724458096),(1756,108206203411816663474823266),(1757,959355791273533464),(1758,1603411766384828452),(1759,107603253144056433667268709),(1760,4686022496006085214270),(1761,7969754636150751002769),(1762,972865491113812104),(1763,1098999269652856921),(1764,8560113505701406736547),(1765,8892154895179552374918),(1766,1603340847951945795),(1767,1693418336782057497),(1768,89070710726780),(1769,65304613132084923109252828698909917188),(1770,89464679867871187450511368),(1771,756688307866116120),(1772,572025878663045176),(1773,75566940483363176556175494),(1774,40545835399340253686278708235583938661),(1775,887299847174111366),(1776,17114259609),(1777,1080981019430133872),(1778,108203214796076295335501894),(1779,1008923425392205920),(1780,4612235507615612444692),(1781,15053106174029839581250),(1782,1414200106143932451),(1783,73752998414692509659340934),(1784,484579372508107798630940965591815636959236),(1785,2535571098588731946560855728062470),(1786,12752183443),(1787,12544200351321898524692),(1788,108203214796077944535793702),(1789,9445818464106740056269),(1790,1616857144392089656),(1791,134705610276964),(1792,1148553159608303766),(1793,3969674219586561100392815582411545615609675780),(1794,1108004268877750419),(1795,131957302051037),(1796,1031448024021540998),(1797,206715770167352),(1798,1085493416090214536),(1800,1040457422299783314),(1801,1031440324218732678),(1802,4612235522460093259864),(1803,15906668763),(1804,14021218918205875879992),(1805,1393934064272104148386757318373448498930679814),(1807,1896077572308402217),(1808,9408924972110828609702),(1809,1693418338661474360),(1810,13872483025366727196697),(1811,13134644792563807584292),(1812,9371986444117972402265),(1813,619043772641100326359594082438),(1814,9445818464106941120657),(1815,2761029),(1816,208915598811228),(1817,118759537975444),(1818,4949442797768739561456041345196130),(1819,8560226107788530950289),(1820,124826203092707527279206450),(1821,3984960646214125428761),(1822,1040424433796546713),(1823,881451090888018862703907635236),(1824,9408938485109069856946),(1825,207266331328604),(1826,1148555909125472358),(1827,14094726672422590177311),(1828,569502291648346305464663212073),(1829,1031448573777313897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395718,get4 s2395718 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395718 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d164178ca910f5 0x7743d2805708ed 0xa245fb82b9166e 0x359429d8b450cce) (w 0x21442138a050c2e 0x15fc47084791856 0x185c68c4b458cfe 0x21ac1628a05169e)) (q (w 0xa5c47e8479168a 0x15fc4708427149a 0x22640628c2b10a2 0x21ac1628e48949b) (w 0x2cdc0ca87a5036a 0x30ac42884270cce 0x293447e8289053e 0x27da5bac57f11c2))) (q (q (w 0x6dc6f688f30642 0x1fbc43586250e8a 0x2c041628a0515f6 0x21ec47f8097158e) (w 0x11e45ba82d505d2 0x293414f889911fa 0x2334458882f105a 0x15fc47084270512)) (q (w 0x1efa526cc2b10a2 0x15bc10c85c3173e 0xb34167869f0c4a 0x1d143fe878105a6) (w 0x29143f787f5024e 0x2dc08089c70186 0x20b40d781b50f4a 0x238421382891162)))) (q (q (q (w 0x18bc61588510afe 0x19fc53782d51bfe 0x23f417488ff1132 0x351205bca4d053a) (w 0x2dc43582cf97b2 0x21442bf88e1084e 0x22645378dff1856 0x2de52688fd05d2)) (q (w 0x15fc4708427059d 0x29bc6ff8c2b10a2 0x293447e82e91132 0x6243a289f6859f) (w 0x2d1431287ef0642 0x21ac502894915f6 0x23fc04b80b7059e 0xb54174887b1132))) (q (q (w 0x2334458882f105a 0x21442bf88e1084e 0x293447e8dff1856 0x23f45a28898816f) (w 0xb3e33380b714ca 0x23fc47d86c10d69 0x19fc23c8ac7154a 0x109c0f682551132)) (q (w 0x37fc315857f11c2 0x2dc5fb8a4d11fa 0xb3c43582c50cce 0x386a169cc2b10a2) (w 0x16ac5aa81670352 0x2b1c55288ff11f6 0x20bc41680cf08f2 0x238421388cd1162))))) (q (q (q (q (w 0xb141448b2d0afe 0x226433f818910a2 0xb3c615886b05a6 0x293447e80b71bfe) (w 0x300205bca4d0532 0x5e408e42cf8c56 0x3cc06b80671362 0x15fe161867085a7)) (q (w 0x12d23d2c4711515 0xb0c48b4a4d82d6 0x8740c84b2d8caa 0x1ad20c8c4dd0386) (w 0xb842df41c38cbe 0x1d6437986cb0926 0x841c083250ea2 0x12d43d2809f01da))) (q (q (w 0x4444cb8b91152a 0x1b9c491879f022e 0x1fa43ef87e70ffa 0x19540678dcf0fba) (w 0xc9623882c3084e 0x2cd22dfc479158d 0x271a3accae70fae 0x235c2a687250fde)) (q (w 0x1c9632a867f05b6 0x20bc392875911fd 0xb0c2ef889911fa 0x299a3d2c0b71106) (w 0x24d42d185a1092e 0x20bc17b881f0d12 0x17cc46346898d8a 0x133c26586b905fe)))) (q (q (q (w 0x168453348c78d8a 0x127c2d588cb0b46 0x20bc34488c7092e 0x2ebc1e58bea8d13) (w 0x231e41785a31c8a 0xf4440f8947060d 0x334a465c6c509a6 0x232c24f8ae30b56)) (q (w 0x20bc34487d7118e 0x18d468746898d8a 0x23cc21886888faf 0x2eca344c8eb0f4a) (w 0x1ff449b8bad189a 0x11ac3ee87df0e6e 0x19fc563867108f6 0x1a2463c2c30caa))) (q (q (w 0x3354015829515b6 0x15741968bf30816 0x108421388e107b6 0x37fc34488ff118e) (w 0x23ac36287a511e6 0x2dc44188b1105e 0x41c2ef88fd1132 0x11d42148ac48d13)) (q (w 0x220c32a82c30d12 0x226447e867f016e 0x59c6b48a088d13 0x250c5238307012a) (w 0x1e9613a850b0d82 0x1f2425d81730db9 0x87c24585c30772 0x283455a82dd0d3e)))))) (q (q (q (q (q (w 0x1e9447f82db1416 0x3594160853b10d6 0x22c4417882d0ce2 0x177c33f827f119a) (w 0x1ff43a2865508ea 0x1e7c3fa895d0fde 0xe423d2caab0ff2 0x12ac28283690456)) (q (w 0xb7434f866b043e 0xb6c3928a0d156a 0x166c32a867f04fe 0xcfc17a86108457) (w 0x197c4a886b70682 0x113411588ff0d82 0x16a4479843f08a2 0xc6419683991596))) (q (q (w 0xf6c204840b12d6 0x108c470864d01c2 0x1ff43d687a50842 0x1fbc3fa87f70e8a) (w 0x220c458882f1556 0x21442ef8899016e 0x23f423a84a90d12 0x10fe24d88ca8457)) (q (w 0x1a7c10f812d0f11 0x53c16e82cd156a 0x19fc3a287fd141a 0x37fc22f8c228957) (w 0x25244e3869511c2 0x23fc16d84ab0fde 0x60c32a8433087e 0x1a24428822b11d6)))) (q (q (q (w 0x220c13f882f0bbe 0x226447e867f016e 0x1bec01482368457 0x11ec13383bb087f) (w 0x1b6c3c386f900e2 0x1e343c88797043e 0x12445068ded05ba 0x4b43a287fd0e62)) (q (w 0x1fec3fc81290256 0x5744f4894d0fde 0xb6c2cb867f04fe 0x2334458882d0cd7) (w 0x16c421f89f68d13 0x12ec2f28173026e 0x1cc423a85971aca 0x282c3fc879f0ff6))) (q (q (w 0x4b43fe869f1bda 0x218c3f78745059a 0x89c546443f8cfe 0xcb447989091a4a) (w 0xf6c070840b0632 0x10a447088510c9a 0xee421f84210846 0xb3434f821f025a)) (q (w 0x1eb45058a0d05ba 0x1fbc3fa87450ffa 0xb6c344847510c6 0x2334458882d18da) (w 0x19fc05b888304fe 0x8ac47d85971132 0xd0c3ed443f91fa 0x113460789510606))))) (q (q (q (q (w 0x1024205896b1596 0x214432683db01c2 0x1084211842911c2 0x10fc47f865f105e) (w 0x236a1a1c22b0952 0x10d410a82ff1b8a 0x21ac42881b700ce 0x23cc29d854f0586)) (q (w 0xd0c5228d650ce2 0x220c32a882f08ea 0x1a4c3fa895d016e 0x23ec2cb88990cfe) (w 0x299a1a1c8fd0456 0x134c48e8c0f072a 0x10c40c18cad1c12 0xb0c160885110d6))) (q (q (w 0x20bc522867111e6 0x2dc44186550cbe 0x19fc34987f512ba 0x8ac47d85971132) (w 0x23ac24d86c311fa 0x1a2621f88ff0686 0x303c1ca84bd14cd 0x2b6465684d3103e)) (q (w 0x1b0c32f882f0306 0x382443544bd8936 0x19bc56688e11212 0x195441782c3084e) (w 0x2de47d80b71106 0x108405b84bd10a1 0x25741a188eb0d12 0x226433f86930fea)))) (q (q (q (w 0x23f411588fb0b2e 0x2b3205bc43f11fe 0x31c6aa422b8582 0x2c145af8b631526) (w 0x2674398854d0352 0x1f7439b8a610fbe 0x1fa43738bf10caa 0x10fe2a68e248687)) (q (w 0x12f6044808f030d 0x71a344c68512e1 0x99438d41c785c2 0x1c6e14689948db7) (w 0x25f23c4c55d1401 0x2d3c3ef479781ea 0xcb421d80de8f4b 0xf6c217840881bf))) (q (q (w 0x20be02d8cba905b 0x158c3078c9714d1 0x345a428c3cf0112 0x37a2435c65f103e) (w 0x10d456b48838cfa 0x22c62388a4c9133 0x5e2463c46f1385 0x19c07d88991362)) (q (w 0x233612b85dc9197 0xd2a470c58f122d 0x1224599434b8a86 0x245c18cc891d7) (w 0x122455a48f3902a 0x23f623c8d6491f7 0x205640a866711e5 0x20ca479c0e11aed))))))) (q (q (q (q (q (q (w 0x1a941e580b70a86 0x11c211882706ba 0x10840258049008a 0x152441948ff8a76) (w 0xcb44c6882b9056 0x14ec025804506b6 0x1f1421187c29067 0x203409188f30306)) (q (w 0x2402380110586 0x108440a80450026 0x20663448818901b 0x122424d87fd1076) (w 0x209c33784170fba 0x443e2842311fe 0x12c0098009008e 0x1954046808b010a))) (q (q (w 0x209e4068421102a 0x2aba479c42111e6 0x4429d8833015a 0x20ce02580130012) (w 0x20663ee87fd1031 0x122441d88330cde 0x258c20b89c90cbe 0x12c02388f307b6)) (q (w 0x1954046808b010a 0x209c4068421102a 0x20b6070882c901b 0x18a432f84a7089a) (w 0x20344518963082e 0x11c0088421104e 0x22c02580130012 0x3b40b68a5c901b)))) (q (q (q (w 0x2aac41b416d8586 0x4c0048011111a 0x20ce3ef8937104f 0x2400888270f85) (w 0x13f2413c7df126e 0x209a451c9d10052 0x802413c6710026 0x20aa04ecc6f013a)) (q (w 0x84c10882751b02 0x12402280110a76 0x11640a82c11022 0x205432a880d104d) (w 0x114419866c8093 0x2400887c30092 0x203440a86550026 0x19c4022866c8093))) (q (q (w 0x11640688150caa 0x1f7c4468be1106d 0x4c0048011008a 0x20ec40c80448013) (w 0x266420b865f0912 0x12c02383db0856 0x261c02488150caa 0x214046808b0012)) (q (w 0x462338df68013 0x2da009c5a10c0d 0x243c05b40458aa2 0x12628c8564808f) (w 0x2da025c5190bb9 0x13ac05b408589ca 0x23629380b68117 0x2da215c52b016d))))) (q (q (q (q (w 0x146448444e58b9a 0x149e28c890689d7 0x2da295c52f016d 0x14c405b452f8a6a) (w 0x14ce29980b68a63 0x7c229ac539016d 0x14642ec41f18a32 0x7b628c81ec8a73)) (q (w 0x2da0f7c51903dd 0x154c05b45518aae 0x155e33280b68aa7 0x2da2adc55b016d) (w 0x156405b45558aaa 0x142e28c850a8ab3 0x2da2b2c663016d 0x78405b45cd8cba))) (q (q (w 0x13b627680b683c3 0x2da2e4c5c9016d 0x175c05b45d38ba6 0x14a629480b68baf) (w 0x2da2e7c5cf016d 0x79c05b433d867a 0x76e0ed80b683cf 0x2da296c52d016d)) (q (w 0x7a405b41df83be 0x7960f280b683d3 0x2da2ecc9c9016d 0x1a9405b45dd94a6) (w 0x198e51d80b68cbb 0x2da332caad016d 0x2b3c05b46a595f2 0x20465a180b6901b)))) (q (q (q (w 0x2da40acabb016d 0x22dc05b481996de 0x15ae2b580b6904f 0x2da415c85f016d) (w 0x28e405b48339612 0x20ee5c680b6906f 0x2da42fc9d5016d 0x2b0c05b488d914e)) (q (w 0x22de62b80b6914f 0x2da3bfc77f016d 0x318c05b48f398be 0x241e62e80b691ff) (w 0x2da484cb71016d 0x2d2405b490f9442 0x230e46180b6926b 0x2da4a3cc67016d))) (q (q (w 0x2ba405b4963942a 0xfd61fa80b692e3 0x2da4c3cd03016d 0x2bfc05b40918122) (w 0xec61d880b6931b 0x2da4cac9e1016d 0x2a6405b42bd857a 0x272655080b69333)) (q (w 0x2da4eaca1d016d 0x286405b49e193ca 0x27664ec80b693cb 0x2da505ca2f016d) (w 0x269c05b4a15960e 0x286628c8a6e934f 0x2da50ecd37016d 0x65c05b43af875e)))))) (q (q (q (q (q (w 0x288664180b6832f 0x2da517cbed016d 0x2e1405b4a39974a 0x293654080b69477) (w 0x13c2529cc1b016d 0x337c05b44f18a32 0x29be57b80b694cf 0x2da518ca31016d)) (q (w 0x2e6405b4a819bde 0x2a8662480b69533 0x2da4a7c94f016d 0x388405b4aad9832) (w 0x288e51180b6955f 0x2da1d9c3b3016d 0x2e6c05b4abb9c22 0x2b3e71e80b69587))) (q (q (w 0x2da56bce41016d 0x38a405b4ad99c56 0x29ae53580b695c7 0x335205bc389016d) (w 0x146412643898a32 0x214628c8850849b 0x2a4228cc5191199 0x1ae230fc61f0c4a)) (q (w 0x1a9a466c5d105d6 0x24fc20d46a78912 0x3ec2198d408837 0x17a2219c66714f2) (w 0x10b420a493f84ca 0x123c0a584b494f3 0x284601f8a1095cf 0x19ca2b6c33b0ad9)))) (q (q (q (w 0xa244424ae9884e 0x3ec6404af78caa 0x108c56a4af99ace 0x9240f54ad588de) (w 0x256004809483d7 0x260a285c0090a15 0x2451f49838012 0x16ae00485aa947f)) (q (w 0x207a3b1c0090ec5 0x24424481f8012 0x2be00480ae9093 0xdb243dc00910f5) (w 0x2418a436d8012 0xde60048378862b 0xdda4dac0091369 0x2418b43778012))) (q (q (w 0xc460048310862f 0x224257fc0091655 0x2444648918012 0x18160048604911b) (w 0x287a461c0091185 0x244674a1f8012 0x2c1e0048d04919f 0x24246dc00911b5)) (q (w 0x2464f40918012 0x2cae0048dda9613 0x269a15ec0090579 0x240bc49a78012) (w 0x65e004819682f3 0x28ea599c009199d 0x246e54a3b8012 0x2d0e0048c9c966b))))) (q (q (q (q (w 0x2a025a2c0091909 0x2456d4a818012 0x28de0048a3695b7 0xeca5a4c0091bbd) (w 0x2456543b38012 0x2b660048ad89597 0x384a571c00915c5 0x241694b5f8012)) (q (w 0x1d66004875885a7 0x21aa06fc00901bd 0x24465486b8012 0xf6c2b286468013) (w 0x1aee13986ba9197 0x24025b7c0e1023d 0x2bbc15b4b7195a2 0x262a577c1e70ad6))) (q (q (w 0x3dc15a4b759662 0x2e3640f86b6970b 0x2e66561806110f5 0x2e6e29d853f1065) (w 0x28da4d6c2e71359 0x37b44fb4a378876 0x18d40cd82b6973f 0x2e9619c851e8337)) (q (w 0x2ebe40f8c430129 0x15c5a081f10ab1 0x2ece21685d880af 0x19ca5ecc4e50d65) (w 0xa2468349919322 0x2fb619e8e0497d7 0x2fce55d80db1475 0x303e145828d0f85)))) (q (q (q (w 0x93260cc66b11d9 0x2d4a60dc6b90d16 0x16a2611cb6d0546 0x253a615c833072e) (w 0xc5a4a7c045010a 0xe541af4c4389d2 0x21ec5614c498732 0x2ae60f082751572)) (q (w 0xaf62ad80670579 0x10846408d73023d 0x23c43ef86511a8a 0x219c45982e91496) (w 0x269c5108a530572 0x23a414488ef0aae 0x2ed40048866934f 0x11e434c87f50f5a))) (q (q (w 0x23bc2cd80e111ba 0x21ec551811c94a7 0xa244d88bff02f2 0x2b0e33f88949547) (w 0x294c551886717a6 0x23bc4d3853f09b2 0x1c540bb49a791d2 0x1a7c2e089290296)) (q (w 0x1fbc3fd87fd0e26 0x62451084791292 0x35c07087c311ba 0x23144548825018a) (w 0x23bc3288679020e 0x1704031811c8b83 0x21ec44a8179012e 0x2fac5f382d505ca)))))))) (q (q (q (q (q (q (q (w 0x27cc47889a70c96 0x292c3ef45c18512 0x2d524d3cd450e2b 0x19844784a218b56) (w 0x170607d85c094a7 0x19e447488b311ad 0x20b446e4aa391de 0x2ffe477845f08f2)) (q (w 0x1fd44ae8b250bb9 0x2a8c3258bff0d2a 0x23bc47886790caa 0x170443f88670582) (w 0x1cdc45f889498af 0x19e45ff86950fde 0x219c16088ef11e2 0x315c0df85c110fe))) (q (q (w 0x315c3258aa298af 0x21fc32a88670582 0x49262bc8f10b82 0x5e414e8c5d886a) (w 0x9d440a8067042a 0x14ec29f854911da 0xa7632588e918ae 0x85262fc55b12e1)) (q (w 0x67c47682750ac6 0x19c62f8a13165e 0x257414e866d0842 0x1fbc3fa87fd0f5a) (w 0x192c474859b138e 0x19e431686290c5e 0x170443f865511e2 0x306214ec8ef18ae)))) (q (q (q (w 0x3066643889504ea 0x23144548825036e 0x170443f865511e2 0x3062631c8ef18ae) (w 0x23a42cd8a13033e 0x2314454882518c6 0x315c2e0887f0caa 0x2ffc34a87f50f5a)) (q (w 0x23bc4788679053a 0x23a461188ec9833 0x14ec2b085630cde 0x170443f86551832) (w 0x1fbc3fe892b18ae 0x2ffc34a87f512ba 0x23bc4788679053a 0x23b433588949833))) (q (q (w 0x231445488250ab2 0x315c2e0887f0caa 0x308e60c88ef11e2 0x225416d866b0955) (w 0x2314454882504fa 0x266a13ec8ef0caa 0xcf45f68c63199a 0x9f467e8067086a)) (q (w 0x1fbc60c85651846 0x170443f8bff0d2a 0x23bc62b88f10cf2 0x139449a427d853a) (w 0xa7629d88b3010a 0x12ae4778ac30d25 0x23bc23c8be511b9 0x2b0c34a466b91da))))) (q (q (q (q (w 0x165c2cd88e90cd6 0x1f7c49b84ab0b06 0xa74476466b91de 0x19ac566866f164a) (w 0x219c160827d0caa 0x230a14ec5c110fe 0x29c03a466b8b56 0x14445fd86110376)) (q (w 0x29e2d18329078a 0xc1a098c13108b9 0x233435c8179128a 0x9fc44a49458fae) (w 0x1a5a4cdc2d514a2 0x23725f2c8ef1586 0x2fee47784790876 0x2ffe2b18275190d))) (q (q (w 0x77c40f89430129 0x1b0413a8213143a 0x14fc2a488ed00ce 0x5fc6e14c198a76) (w 0x19c2ad82129847 0x9fc71c4c5783be 0x1b8446e889507d2 0x284c27e819f0632)) (q (w 0x5e446d8c5709b2 0x1084033812518ca 0x1eb43f7865511de 0x1fd44ae866d0fea) (w 0x30642e0887f0caa 0x102260cc27d053a 0x23743268b3317f6 0x2f9422f88ef08f2)))) (q (q (q (w 0x29625fdc29d1832 0x190c6078c198ac2 0xa7432581b7053e 0x23a42cd8bfa853b) (w 0x278a14ec8ef053a 0x1ad24f1c0670ac6 0x266c4e085ad0cee 0x1ce432f89d51262)) (q (w 0xb040d48a570d82 0x21fc4f188671166 0x35c3e1827d0b82 0x38446e847901ba) (w 0x23bc2cd84f3053a 0x9fc33f86269263 0x136427e83e9112a 0x19542a4866d0f5a))) (q (q (w 0x1fd42e0887f12ba 0x11e449888ed0d32 0xa7407088dd0b36 0x76c56743e991de) (w 0x219c6b083e91337 0x1fd44ae866f0582 0x24c447685490d32 0x170443f86550b36)) (q (w 0x11e406e80d70f86 0x23bc14e80e111ba 0x641cd851287d3 0x16142a98837104e) (w 0x192c607827d067a 0xfa447484e91a96 0xa7406e80d70f86 0x342c2c280189263)))))) (q (q (q (q (q (w 0x303c13e855d090e 0x23a42748d4b0c96 0x37406b87c307d2 0x371446d427d853a) (w 0x158410a89e385fe 0x1084160886700ce 0x1fd44ae8b131316 0x9f447685970d32)) (q (w 0xfa44748d4b1262 0x35c07088dd08f2 0x170443f8655053a 0x2bec44a427d91de) (w 0x26fc18c88dd084e 0x9f442688ef0a26 0xd2a14ec4e90c96 0x154c43382c51586))) (q (q (w 0x9f4426829d0ac2 0xa7647788ed0b2e 0x29121f4c2c513a5 0x219c2ad86531586) (w 0x23bc13e884d07d2 0x2fdc5978b168b83 0xb0c43f81d90cce 0x19fc5d389170fde)) (q (w 0x23bc2cb884d112a 0x23741ed84210a92 0x156c329827d15e2 0x79c0ce49318b82) (w 0x13b419e82170836 0x6a4132872d0aca 0x24c44338049058a 0x108457888dd07b6)))) (q (q (q (w 0x23b413e884d0b82 0xa74474828b002a 0x1f7c3fa8e188093 0x165c1628a4b1c3e) (w 0xcf429745c18a92 0x194c27681db0e5b 0x11e46ce49318c9e 0x1a646ac87eb0052)) (q (w 0x267449b84fd09fe 0x19bc48b87df0c36 0x36bc52940298a92 0x21ec12d82b7149a) (w 0x21fc0ec8ca9041e 0x219c49880290586 0x23a42a480490b82 0x213446288a9053a))) (q (q (w 0x23bc476859704fa 0x170443340498516 0x1246a58d6111d2 0x23bc476827d109a) (w 0x16b429a4049802a 0x219c60c88e8853b 0xb0c48b854f0a92 0x225443f867f0caa)) (q (w 0x190c3188c0f0512 0x23bc2cb827d109a 0x373c33188dc8fd7 0x1fd42a4895d11d2) (w 0x19fc5d3834b122e 0x23bc2cb827d109a 0x24c64768655112a 0x274e3268de7053d))))) (q (q (q (q (w 0x294e47687eb0092 0x109c06784791a19 0x9f44268a5311ba 0x294e47788ed0b2e) (w 0x23a4561c1e10bb9 0x153c2a1854910ce 0x23b4498887f14a6 0x2934554887a9263)) (q (w 0x14ec2a18a5383c2 0x21ec2ad8aa895e3 0x2c5e3f581e1149a 0x11e43c2861d1ac9) (w 0x194c4e988dd084e 0x219c43f8af1162e 0x1fac49882c50586 0x23b42cb827d109a))) (q (q (w 0x19b23f5c04911de 0x24c6309861b18d2 0x29143fa87ad0cd1 0x23a42a489310d26) (w 0x21341628867036e 0x23bc476859704fa 0x219a334c7eb033e 0x25740db86750a9e)) (q (w 0x1a4c55287f511d2 0x18743c249d391de 0x23b42cb866913a6 0x213421387eb11de) (w 0x38bc1df466984fa 0x1a624e9c3810646 0x102c22f84211a42 0x352c19683df081a)))) (q (q (q (w 0x19342cb85c111d2 0x12433488dd1bce 0x21343f5854f058a 0x219c47688ef04fa) (w 0xc64210840a8b83 0x1eb44ae8e271592 0xf7c47484ab0fea 0x379c2e08d61036e)) (q (w 0x67c33488dd0c9a 0x23b42cb80490fd6 0x2e6c571404991de 0xb0c2d5866f0a7e) (w 0x260443f80ff0caa 0x1134229895d1b4e 0x1fd44748c0f1c2e 0xcb41978acb0622))) (q (q (w 0x117c4b5840b0d32 0x21342108dc707b6 0x23bc326804904fa 0xb0c43f44539bce) (w 0x140c30a86711572 0x284c024827d109a 0x1706216840a8a07 0x2ccc32685030632)) (q (w 0x19a632a857e8a07 0xa7c14487eb90fe 0x1eb44ae8503033e 0xfa443384ab0fea) (w 0x23bc326827d109a 0x104e20986b88a07 0x139414489f305d2 0x23c4453887f0d82))))))) (q (q (q (q (q (q (w 0x12432886530caa 0x219c4fa887e91db 0x9f442682c50586 0x1f7c49b84aa92d7) (w 0x23a4476896b0ce2 0x379c32684530a06 0xc9c5b4829e88a7 0x12ae145864d0816)) (q (w 0x128470089390209 0x191c4358037010e 0x100c1938d3b194e 0x197c1ed86c1002a) (w 0xba41768104806f 0x100e32f8b271c02 0x41430686b10831 0x1b0417482ed0b56))) (q (q (w 0x270443345038cbe 0x2254308867f0ac6 0x279447784a50b56 0x2e92476c0490d82) (w 0x1a5c49b8a790f6a 0x1ae435b85ad0cee 0x14fc26c850311da 0xf141cf89e50ca6)) (q (w 0x101422f84030906 0xf6c32f84ab006e 0x23bc326827d0842 0x1b04229828b002a) (w 0x6bc14f40378092 0x79c36744038516 0x11ac0a944ab8b9a 0x5bc0b48a610076)))) (q (q (q (w 0xd0c39b899d14ae 0x195433987dd0fbe 0x22541bf84ab10fe 0x339c1ed86651a76) (w 0x219c45982c50352 0x9f442688c51152 0x114c14588ef0c9a 0x2aba0b4c8e9006e)) (q (w 0x31820b7c4ed03b6 0xf621a1c0490ac6 0x1a5c07581ad08d6 0x267449b82ad1426) (w 0x1f743ef87370f4e 0x21fc161827f0ce6 0x13641a181bf03b2 0x19fc0b786530a7e))) (q (q (w 0xdc0b481af112a 0x9f442688a9104a 0x62447783e70092 0x26b201bc8e908a6) (w 0xb0c43f8b350206 0x284c46b8867033e 0x9f4426853f176a 0x1eb432886790092)) (q (w 0x3ae477815d0fea 0x6bc0ed855918c1 0x219c1628aa282d3 0x23c432880eb02d2) (w 0x9f442688e9006e 0x26fa01bc4530092 0x6cc6ca40eb8aba 0xde0248453006e))))) (q (q (q (q (w 0x7dc4fc8de70b81 0x1934024832d0aba 0x23bc2cd88e90b06 0x7b415b4037806e) (w 0xd0e40f890e82df 0x25745098ab90fd5 0x166c5f287f50f5a 0x1240cf81b711d2)) (q (w 0x11e413e884d084e 0xf66477803711ba 0x1b046538057143d 0x21fc16185bf11e2) (w 0x18e431f8c0f0512 0x9d420183d9053e 0x2374213804911de 0x15e13e884d006e))) (q (q (w 0x261a1ecc5510091 0x1b0427283d9067a 0xb1447785bf11e2 0xdc46e842710ce) (w 0x114e024827d109a 0x2f240088df318f5 0x248c49b8bad14c2 0x1fa43ef87370dce)) (q (w 0x114c2a386730fba 0x22a4412887f0caa 0x219c1628427118a 0x9f442680cf112a) (w 0x23bc01b88dd08f2 0x92425e8b5488a7 0xf64209890e88d7 0xadc23581ed09ca)))) (q (q (q (w 0xba44f98823032a 0x1b0422982890cc2 0x12447785bf11e2 0xb1401b88dd084e) (w 0x9f4426805710ce 0x6564ea804880af 0x1da410180510db1 0x11ae23c8be488a7)) (q (w 0x14fc33987df126e 0x166c01b88dd084e 0x23bc02b864b11d2 0x9f442682c30caa) (w 0x11ae23588ee897b 0x140e33987df126e 0x23c22e0c6c11185 0x9d440a85c10b7e))) (q (q (w 0xdc46e84270092 0xb0c47780570c56 0x1b3e25e827d109a 0x119c30c82e113f5) (w 0xc6c1f7869f013a 0x16b40df86791676 0x14bc478803b0a0a 0x1cac491899d126a)) (q (w 0x15444ea87fd0dce 0x1f743f487df067a 0x219c45981a90ce6 0x195416184bd0d9e) (w 0x23742138049118a 0x18b413e884d006e 0x192c474859b0c52 0x219a170c8ef00ae)))))) (q (q (q (q (q (w 0xdc46e842707d2 0x192c474827d109a 0x12455c88ef00ae 0x11aa233c2e110fe) (w 0xdc46e87ad0fea 0x192c47488ef0b36 0x234c3e144bd80ae 0x32a404781d900be)) (q (w 0x158c59a8c61042a 0x9d425e8a13033e 0x23a42cd86290092 0x21fc47780570c96) (w 0x219a170c46705c2 0x166c23382e11c76 0x23bc02b864b11d2 0x213401b88dd084e))) (q (q (w 0x11e463d405784fa 0x140a170c9371246 0x23742138547058a 0x194c13e884d006e) (w 0x26bc17281ec88cf 0x8f429044bd966e 0x54c1ce86210392 0x2f2406483f309ee)) (q (w 0x16342cf889508f2 0x1cac491801108ce 0x1f7c49586e70e26 0x151c33987dd0fd2) (w 0x22a44128867058a 0x237421388ef118a 0x31413e884d006e 0x2bea0a9c65300ae)))) (q (q (q (w 0x23a42af85110632 0x109c47785830b36 0x9f4426803711ba 0x225402b82970092) (w 0xb544fe887e88cf 0x128447886a10d12 0x2b8405e8c7d0912 0xac31d85a301ca)) (q (w 0x38342898d0b0a22 0x12413a86530abe 0x120414d8295052e 0x225433f82e11002) (w 0x1fd43c083f90632 0x3140a9846708d6 0x9f4426842700ae 0x23bc01b88dd08f2))) (q (q (w 0x140e0df8c608057 0xc840d2830d0ac6 0xac474853f09fe 0x18843c087ad07f2) (w 0xb8454887f50f6a 0x19fc23c846708d6 0x23bc4128297112a 0xdc46e84270092)) (q (w 0x15c062827d109a 0xb0c6e7402b82a6 0x78443f81538caa 0x2374015827d109a) (w 0x104c4c34467806e 0x1b0427289f305d2 0xb141ec8ac711e2 0xa240f0886708f2))))) (q (q (q (q (w 0xdc46e84270092 0x23bc015827d109a 0x22dc4a3866a87b3 0x65601581948827) (w 0x160c17087df08cd 0x65413a85591066 0x21fc16185bf11e2 0x109c02488ef07b2)) (q (w 0x9f4426803711ba 0xf660158057018a 0x9d42ac88f31855 0x13942e6894f032a) (w 0xb0c2df88f10d82 0x109c02488ef10fe 0x9f4426803711ba 0x318201bc3d90056))) (q (q (w 0x2f402485591ac2 0xac2ab82890576 0x12602b83d9006e 0x219c16285dd1545) (w 0xba447886510092 0xdc1448557056e 0xac13e884d07b2 0xde34686468057)) (q (w 0x19e4329853f11ad 0x15e2b18c868093 0x6562b2833d184d 0x21aa13ec68d175d) (w 0x36f450e42bb994e 0x2e6402343d994d2 0x77408d89b0808f 0x72c698411b82f2)))) (q (q (q (w 0x10ec4c144678a8e 0xcfc205446b865a 0xb6c54c452f868a 0x24242b989d88c33) (w 0xeac28f466b8a56 0x9d455846cf874e 0x1d663ac802a8ed3 0x13643d947c38846)) (q (w 0xe9433c895e8fd7 0x2e3a40ac3a90756 0x288c43c482588de 0x1cb62b2872c909b) (w 0x6400b800f0e99 0x27bc6ad8b8e90cf 0x10dc015487f8846 0x1b0e361802a886f))) (q (q (w 0xaa21cc4390055 0x1b1401544c7898e 0x1afe35f802a8d8b 0xaa1e1c3c30055) (w 0xf24015447f88fe 0x126e24d802a8793 0xaa24bc4970055 0x127c01544998932)) (q (w 0x127624e802a893f 0xaa25fc4bf0055 0xf3401543cb8796 0x130e261802a879b) (w 0xaa1e8c3d10055 0x10f401544c5898a 0x10c6218802a887b 0xaa260c4c10055))))))))) (q (q (q (q (q (q (q (q (w 0x132401541838306 0x11f623e802a8993 0xaa24ac4950055 0x5ec015417d82fa) (w 0x6160c2802a82f7 0xaa0c0c1810055 0x132c01544d589aa 0x133e267802a8997)) (q (w 0xaa268c4d10055 0x134c01544cd899a 0x120625484808057 0x120a253c4a9094d) (w 0x12a40c344838952 0x12a625486c6830f 0x2332269c08902f1 0xf146fd46c78d82))) (q (q (w 0x1a2632c8688912b 0x1aea454c65917a9 0x10d45f646bb82fe 0x1da62b187689167) (w 0x6421b7c36f0a19 0x19640e34191834a 0x53e342814e838f 0x235a16ec68505b9)) (q (w 0x19fc4a6450d8cf2 0x29e2ae80a6916f 0xa20c7c2db031d 0x5c419240298b1e) (w 0x10f40c184d4864b 0x16ac2e7860e9187 0x56c0c288c5812a 0x1d32466c4cb09aa)))) (q (q (q (w 0xf2c30848d79832 0x23a64bc886091bb 0x23b626780b10995 0x29e2477c5430679) (w 0x165c4af48f1867a 0xe942c787ea9273 0x1fae46a83ab074e 0x6cc45085770a29)) (q (w 0x36c273874d0516 0x11f4205886701c6 0x22ec1ba832d08fe 0x23bc19e86530fd6) (w 0x20403f807b12a2 0xf6c1b3836506c2 0x2052273c8d1086e 0x197c2a188d90b2e))) (q (q (w 0x2354273864f0aca 0x2802273c64d11a2 0x33e2450c553010a 0xd540db81bb01c2) (w 0xcb43318a3b06b6 0x14ec4a6c43717e6 0x1524464495f8a86 0x154c4a6495f92be)) (q (w 0xf2423f84ca929b 0x1394661886692d7 0x11f447f88669303 0x10dc4b583cb0996) (w 0x2ed4430498389ce 0x1ae4057860f0ac6 0xac23e88670b96 0x25ac46a83cb0996))))) (q (q (q (q (w 0x1ed44ce84e7086e 0x1edc4018ba911b2 0x232429f84d90d9e 0x219a057c9830ca6) (w 0x15742658a2908fa 0x10dc4b583cb065a 0x2be057864909ce 0x139e328849b11b1)) (q (w 0x172e5d48b31142d 0x1ede22684550809 0x219c23f8989090d 0xcb42ae8a290f6e) (w 0x1ede0578649086e 0x14524c1c9371c61 0x186c5e149878366 0xe9c1d285970f66))) (q (q (w 0x139c4a688d50756 0x2bc3db88d112be 0x11f42d58ade8f67 0x60c08f84d502c2) (w 0x1b3a3dbc3cb01c2 0x60c08f46cf89b2 0x23646498ba89313 0x1ecc46488d50936)) (q (w 0xd52057c0af09ce 0x125419e88ff1596 0x14ca3d9c3cb086e 0x179a104c60f0412) (w 0xeac1d2858f0a92 0x257c49c49ad91aa 0x236446886790ca2 0xe9405786c30d8a)))) (q (q (q (w 0x2be46a83a90756 0x25d249cc28b0e99 0xeac1d2867908ea 0xa3449c495f8752) (w 0x1e7c23a84b09273 0xea41d2866d0fce 0x27f646a80af12eb 0x10842148d4f108d)) (q (w 0x1a344334a1d815e 0xf7c40d8ad70c8e 0x198c0d9874d01b6 0x19242e6808513b2) (w 0x288e595829e943f 0x3ac59f863509d2 0x23444308a29036e 0x14ec50f85430a8e))) (q (q (w 0x257c46a4a1f8c92 0x259c423495f815e 0x6ec28880df0b06 0x235405783a5143e) (w 0x37e324853b143a 0x190c49c81bb0a25 0x14ec4af88d901be 0x19241968a1d13fa)) (q (w 0x2bc23a88d481bf 0xd6c07c8c8a92bf 0x24d419e85d904aa 0x1b3a50fc5510e5a) (w 0xf6c50f46cf8a7e 0x10a461d4a1f8876 0x1b3c50f88471477 0x1dbc3be89ad11a2)))))) (q (q (q (q (q (w 0x335c40388050f3e 0x235405783a90756 0x28ea50fc0df1192 0x28ee05788d50752) (w 0x19c443082c31099 0x28ea426c4291a8a 0x232442687e70f3e 0x2bc50f88d901be)) (q (w 0x15243f089ac909b 0x213429f89fc8fc3 0x2bc21487e111a2 0x14ba426c0df1192) (w 0xd7c32680e11666 0x15444f0886100ce 0x24ac4ae86cf1a8a 0x2bc5c787990f3a))) (q (q (w 0x287c46c80df1192 0x2134423895f0876 0x21363268a1c8a5f 0x21343f0452f8a5e) (w 0x2342426c0df1192 0x299a297c84d0a5e 0xf7418a8acb0b92 0x2136197863707be)) (q (w 0x23642e68037016d 0x2e3c3cc87fd19ae 0xcbc49c884d12be 0x153429f8861064e) (w 0xeac32689fd0a76 0x232446a80af0752 0x2b2a01bc52f01be 0x159419e88ff15da)))) (q (q (q (w 0x26746628500816f 0x1364426c6cf0f6a 0x38449c8409016e 0x37c464854d0c9a) (w 0x10a442384210632 0xdc1ed852f065e 0x1e5c666495f815e 0x21844f0c0671272)) (q (w 0x10a4423832f12be 0x14bc05780370842 0xf6c5568aca806f 0x193449c85cd0b0a) (w 0x20543f588d9065e 0xdc468858f0a92 0x37c46488d50a5e 0x163c4cf89ac806f))) (q (q (w 0x213405b452f91aa 0x21842a6852f11a2 0x232407089e10812 0x190431684d701be) (w 0xc6421680370c86 0x2dc540452f865e 0x1b3a2c2c42d0c5a 0x23442c2853f1aea)) (q (w 0x14bc42384290fc2 0xdc06f88c9015e 0x2cac29f84ec8a5f 0x14bc2058a1d13fa) (w 0x18b406f88c9085a 0x190c320863b0c6a 0x10a464a4037806e 0xf6c23a8963108e))))) (q (q (q (q (w 0x184c329865510f2 0x2bc46a83a9006e 0x194436188d8806f 0x11bc61e8824815f) (w 0xdc4608613015e 0xb0c43c40df91aa 0x21840cb8091108e 0x1f84589854f1176)) (q (w 0x1fc03d86c111a2 0xd9c1b283610102 0x2574336846f10fe 0x1ff45d488d90f3a) (w 0x230446a88250f32 0x30e20cbc0df006e 0x242449a85730c96 0x23bc2b2808510c2))) (q (q (w 0x19b4589853b0a9e 0x23645d4880312ba 0x23443f088bb0d86 0x1ec06f81970d8a) (w 0xd941b0808100fe 0x6ec3a640df86ce 0x24d42b989f90a1e 0x154c04288b31212)) (q (w 0x109c4238565067a 0x65e32580371182 0x13e40df81f511d1 0x65c2a1898b0a4a) (w 0x109c42383ab074e 0x22ec401895d0ede 0x2ea4402877d135a 0x234405786c311b2)))) (q (q (q (w 0x230406f84230d8a 0xd841b2807f006e 0x2be1b3807b0102 0xf34237842312c9) (w 0x322c1ad835d0632 0x105407c83d3012a 0x23041d483a5131a 0xcf42b288d5006e)) (q (w 0x76c46b40df886a 0xb044308d810c96 0x11bc43f4197810a 0x7d601b88c111aa) (w 0x25464583cd06b9 0x21e21adc435093a 0x65c1d7c8d9075e 0x159445981f51752))) (q (q (w 0x235441287990ffa 0x95406f835b0846 0xcf42ee8085126a 0x37e01b88c10aa6) (w 0x37c3288655075d 0x192c0db8d9681bf 0xebe13a86a4832f 0x7dc1f0832910cd)) (q (w 0x10c424d8583082a 0x1e7c3be88250bce 0x153c33a87e70fca 0xe944ea882711a2) (w 0x109c2a988d50756 0x15940f980371182 0x37c42382c5067a 0x2ea45988dce83ef))))))) (q (q (q (q (q (q (w 0xb140fb88d90ca2 0x37c42380371182 0x2ea4598877683ef 0xec443344f98caa) (w 0x10541f083e3062a 0x13e446c88270936 0x21e432a81f50862 0xcf42ee809103b6)) (q (w 0x211c21385530aca 0x218401b88c101be 0x6dc52943b183ee 0xec416188790512) (w 0x37c42381f710c2 0xf2c1aa40df8aa6 0xd520fbc33d0862 0x1ae21d8c33d0862))) (q (q (w 0x16ac176852f893e 0x1a962a883b08b0b 0x1a92367c97511a9 0x1dbe367874d8796) (w 0xdc460842303ed 0x38dc1cb41f78aa2 0x243c4338849078a 0x139419e88ff1986)) (q (w 0x194432a88d910f2 0x21e23cec551015e 0x82416184e50766 0xec41ac884703ea) (w 0x1544057833d1332 0x1e743b7854d10c2 0x7d606f88c903ee 0x2ea419e834311b1)))) (q (q (q (w 0xf3c41287990ffa 0x7dc3ce81f50796 0xdc46088d50aa2 0xfb461f41f5815e) (w 0x257469284ff1592 0x1f343e7899d126e 0x23044d6858f0a92 0x132a104c8d5006e)) (q (w 0x108c1a1c4d5147e 0x2bc01b88c10842 0x21841058d868767 0x20946a2833d0862) (w 0x200c3cf895d0766 0x19e4328869d100e 0x181c30888d90b9e 0x32c41cc839313ca))) (q (q (w 0x7d42a88039066e 0xeac0cf820911a2 0xdc46088d50752 0xe606f88c9015e) (w 0x18442e784310685 0x2bc1cc839b0c0e 0x10c419e835c83eb 0x37c01b81f5005e)) (q (w 0x209428b879a83eb 0x235401b88c108de 0x8242a881f48413 0x82e3ce81f58632) (w 0x209219bc0af075d 0x2ea440383b10f3e 0x1534430833711b2 0x7d42a8820b0ede))))) (q (q (q (q (w 0x232401b88c111aa 0x260446c41f581be 0x1ff43ce8cd711fe 0x209410487990632) (w 0xea41d583c50796 0x2bc01b88c111aa 0x12743b141f583ea 0x132c26a86070c22)) (q (w 0xd7401783990736 0xcf42a883cb03ee 0x23040fa84210846 0x7d606f80af006e) (w 0x139c24d881511b1 0x23442a488d50b1e 0x108c06f88c903ea 0xa7a0fbc0371182))) (q (q (w 0x251c435420b8232 0xac40a83cd11b2 0x18bc31e820b0caa 0x2c8420a8ce310f2) (w 0x159419e81f7131a 0x10842118427108e 0xe405780371182 0x23242a488d50b1e)) (q (w 0xe60fa88d101be 0x24dc01c8bdf0fc1 0x23444d6858f0f9a 0x235406f88c903ea) (w 0x1ed44ce8bb48073 0x23044a4888e81bf 0x23620fac8d5006e 0x14945d481bf09f6)))) (q (q (q (w 0x7d43f7892b0ffa 0xa2432983ab074e 0x199c01c85470072 0x236c032820c83ef) (w 0x7645328cd910f6 0xaa0ecc289035e 0x314a19bc3cd030a 0xcdc1a1c8cf10f6)) (q (w 0xa2433381f710c2 0xaa0fbc431015e 0x219c08283c302fa 0x18f4345868d0832) (w 0xb0c27c88d90d6e 0xdc4608847084e 0x7dc43c8431015e 0xc1c07c88da8727))) (q (q (w 0x10c403381830246 0x117c20e88d0875f 0xf0c04a84cb0ba2 0x1a3420c886701fe) (w 0xe4c31e86770d16 0x236432f86b70d72 0x211c21382c309f2 0x235401b88c1075e)) (q (w 0xcdc0fb88790072 0x234207fc0af0862 0x1f743398acd0f86 0x172c29288d91256) (w 0xe9c2a382c10396 0x194c01b88c10756 0x2f8440043938072 0x207c46c888f1752)))))) (q (q (q (q (q (w 0xcdc1c9886101fe 0x2bc01b88c111aa 0x21e421880390ca6 0x24dc0fa40af83ee) (w 0x126c46c8ba91002 0x2be01c8653015e 0x31ea07fc17d0129 0x190c2c1829f018a)) (q (w 0x82418c85130a22 0x248c49b864b036e 0x151c3cd88bb10c2 0x1b3c258853b0a7e) (w 0x194c057846f0846 0x235401b88c10072 0x2041b0836506ce 0xe941d4807b00fe))) (q (q (w 0x11bc3d2866c806f 0x252443940398846 0x108c33687df126e 0x129460d886a80f7) (w 0x1fe13988db04da 0x1d743c3833b1bc9 0x20601b878f0f1a 0x2c4c057cbc70fbd)) (q (w 0x7de0db8ca883eb 0x1f7c104c479169d 0x116422d864686c3 0xd9e22a83ac86cb) (w 0xdb21c9c4990999 0x242a1d2c1b301b6 0x16ac18343a7811e 0xeae1608d888753)))) (q (q (q (w 0xeb632882c11506 0x7b21d9c32919e5 0xb9c21943ed8326 0xdc49444339486) (w 0x139e01b86ea88b3 0x2d8a27cc0371525 0xdc36c44fb806e 0x172e01b87668a2f)) (q (w 0x20a367c0370de5 0xdc37a4083806e 0x1bae01b86f88db3 0x1daa36ec0370db9) (w 0xdc3c346f3806e 0x1b5e01b86d68deb 0x27ea365c0370d95 0xdc5ce46f9806e))) (q (q (w 0x70601b81c08ec7 0x2efa3b3c03712d9 0xdc234476b806e 0x1601b800488d3) (w 0x249a3b7c0371819 0xdc1c74787806e 0x1a8e01b86a2871f 0x1e23ccc0371945)) (q (w 0xdc53a4079806e 0x53601b814c8f37 0x24823cec0371be1 0xdc6f547a5806e) (w 0x1f0e01b8e028f6b 0x2e021cec0370739 0xdc4fb47e1806e 0xc9601b83248fd7))))) (q (q (q (q (w 0xa2402c037173d 0xdc2294029806e 0x114e5e486f8806f 0x201e23f847d16f9) (w 0x15240aca8115b1 0x1d542e5482597d2 0x23c2426c323108f 0x1224430c56507b6)) (q (w 0x197c345887690cf 0x21de2e68bd890d7 0x191a009c5c90025 0x19ca43cc2890aae) (w 0x1eca43fc5471432 0x387c3fa47b38aa2 0x163c162845f0d22 0x2b2c2be8534911f))) (q (q (w 0x20545408c1f03ce 0x1ecc481888f1686 0xf6c19e8a79092a 0x1eac47388f90c9a) (w 0x108432786130ca2 0x29e229ac4270852 0xf6c2b2833d0f66 0x2ce2447c9030f67)) (q (w 0x10a44478a170f66 0x14d61628535159a 0x223e4738d2b142d 0x7cc4478b250a69) (w 0x33d229ac427058a 0xdd4514847f08fa 0xb14592488f865a 0xf7423e881c9177)))) (q (q (q (w 0x10a445d894c9183 0x125420a48bb8a6a 0xec419487d907c2 0x159419e83cb11fe) (w 0x285c59288e30a76 0x14d445d88e7163e 0xb142108429084e 0x6140be88c48a6b)) (q (w 0x192c24348bb8d8a 0xac26a844d19ea 0x240a462c6c50796 0xb1429a8a331342) (w 0x336c5bb87a09193 0x121c0f38cf506ce 0x192c2ee833d11fe 0x19c432787ab0512))) (q (q (w 0x28cc43f8085008a 0x21fe46482c50a6a 0x13541ae8aeb005d 0x10c419e88bb0762) (w 0x19d2464c3cb0aa2 0x28cc43f88f90a9a 0x129a29ac2c50a6a 0x1f444c683e102c6)) (q (w 0x1eac07d8653086a 0x320406b87fe8fa3 0xa2452a80fb1ad6 0x1f4452147ff8f56) (w 0x14d442b87ab0512 0x211603b88448fa3 0x2fac243827902fe 0x192c4818289111a)))))))) (q (q (q (q (q (q (w 0x151c2a78889010a 0x351433682c111f2 0x384719487f8ce2 0x198c0c985dc91a3) (w 0x153451288f90f42 0x1594459833d0a76 0x22241608b250cde 0x108421188e711a2)) (q (w 0x14d442b87d110fe 0x2bb40bd83928327 0xca40f280191916 0xec42ee890706ba) (w 0xf2c47f8565067a 0x23e40f2c551087a 0x1eac0f9866f0a9a 0x2312194c8890582))) (q (q (w 0xf2c2a880850026 0x14d419488568727 0xb0456689030326 0x2702194c7ab1112) (w 0x2c9419443b18cfe 0x290a194c8890582 0x2be43e8c06310f6 0x21fe07d81830246)) (q (w 0x64c29a88570842 0x10f43ff43298652 0xca40c18d450fff 0x64c29a885711f2) (w 0x60c3ff866c918b 0xca40c9853510ae 0xa2407d81588653 0x1ffe32787ff0302)))) (q (q (q (w 0x10f40c186c50725 0x105c0f4835a8727 0xd6e07d85dd067a 0x151c2a783931205) (w 0x215c0c988c50652 0x10f41ad41938a6a 0x16b449a41e583ca 0xd6e5ba8b6c8653)) (q (w 0xe4e2d085a30fb1 0x105e32f849b0d6d 0x2aaa462c56311b9 0xf4401548d1922a) (w 0x1eb450988fe91ab 0x224c33f86930fea 0x18240cf85a90b06 0x13cc4728563190e))) (q (q (w 0x12439248d7878a 0x212c6cd83e891b3 0x16d402b88e291d3 0x85c5ac88111aba) (w 0xb6c4548a0d0b5a 0xdca10bc89304fe 0x184c30d8e231346 0x163c69187f50d22)) (q (w 0x23be598869c9023 0x23c60be81850129 0x342247fc4310995 0xcf457649098586) (w 0x366c2bf490b8aca 0x33922bfc6551096 0x2194048890f8cce 0x239c161853510fa))))) (q (q (q (q (w 0x30643e249158842 0x192c321828d0516 0x249e160887c9243 0x21f2494cd9b1c29) (w 0x19546a449398caa 0x257e160866e928f 0x126c20a49658caa 0x25d60b084ce92db)) (q (w 0x12124c0c5d10129 0x194c526499f8732 0x257470f866f10ca 0x274a4d0c2890a92) (w 0x14142f68c5b0042 0x164c0d48265040a 0x1f7c3e7872b133a 0x285c4d1ce1f0fd2))) (q (q (w 0x19fc4a349ad8a92 0x15244d1866e93c3 0x4ac09687a49347 0x111c3c5849093cb) (w 0x1a140c782cd0e46 0x5dc22c418f84fe 0x1bd4062871708f6 0x108461186eb0db2)) (q (w 0x4b410e821f0432 0xb2c522884b0252 0x9fc32a8b2d116e 0xba440f887d012e) (w 0x15242c98821114a 0x1fbc3a2867f05aa 0x27de3c987fb0e26 0x156c09282970429)))) (q (q (q (w 0x2454210884b00ce 0x19446938b73148a 0x1ff44ae89f711ce 0x19fc3c987ef0fea) (w 0x164c17b82f511ca 0x237c16a88e30a92 0x268449c49f790ca 0x24e62a48593122e)) (q (w 0x122424f868911cd 0x236c54783b50056 0x10840c1830704b6 0x19545968a451096) (w 0x1ae24d0c67f0a92 0x16b447389fb8936 0x27f62a48c7f196a 0x212c04a8c591229))) (q (q (w 0xc1c08d817d030a 0x2c4c0cf89fd04b6 0x21f41448a4d194a 0x1eb44ae89391342) (w 0x1e4c3f787f50ffa 0x164c4fb88e50cfe 0x46e43288e311be 0x239248acbe71b35)) (q (w 0x24e63ef89370f26 0x293432989150cda 0x355a4d0c2890a92 0x366c07d8d6b137a) (w 0x26f633382890842 0x19b432882e911cd 0x1e4c3fa895d137a 0x237c2a489a111ca)))))) (q (q (q (q (w 0x2686471811b10ca 0x39c14b8c770561 0xbdc17a8123024a 0x236c18349bd85aa) (w 0x5e2105c0f90416 0x82c09182ff1376 0xa6c06b80dd0f8a 0x197c167429b852e)) (q (w 0x3574473829f041a 0xbfc0bc80f5042e 0x21f414d81250242 0x3004473429b80ce) (w 0xbfc0bc820d042e 0x18fc1498295024a 0x1ff44de829b0c72 0x19c3f787370e8a))) (q (q (w 0x10846cd88e50f26 0x9fc32a89390cda 0x219408d89a110fa 0x46e47188df0a92) (w 0x15242c989e111c9 0xb5448a89d2842f 0x35144f28505116e 0x185426d84dd0f5a)) (q (w 0x1b403887df0c46 0x2f4c51a87f500e6 0x19fc3c9872f1496 0x164c41088a511ca) (w 0x21f413281a90a92 0x238c46f811b042e 0xc8c3a987988237 0xedc1de80210c36)))) (q (q (q (w 0x17b41028b7f0a0a 0x200c0e3872b133a 0x1f743f487df0f9e 0x164c4d68a171c3e) (w 0xb0413281a90a92 0xc8c3ab87c6838f 0xedc01082178b8e 0x81411e803b0a0a)) (q (w 0x1cac4ce85ed0bd2 0x268c3f487df0f9e 0x15242c989651c3e 0x29f413281a90caa) (w 0x46c44942938582 0xb3e1ca802a8237 0x9d456f43bd899e 0xec444945c78ac6))) (w 0x11342e3886508be 0xf2c0c184d50056 0x239446f811b087a 0xea7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,990908476992716841),(2,14610105065593773359110),(3,14942159955973048942596),(4,12282306713),(5,125355601207443),(7,128657491853445),(8,12544348970109601751060),(9,77380144844453266335596646),(11,128657491853459),(12,128657491853475),(13,1080952980809744496),(15,89464347826477860678582277),(20,4612217505312603127864),(21,9445732883617782431840),(23,1026937276964839561),(24,547234787033035532597908938897),(25,125358554259597),(26,73753035317166962457616517),(27,27038940019215878157921162376815636148890854637574),(28,4612217500364532523028),(29,1603340298196131881),(33,13208400238713586335751),(34,132506789388390),(35,8892154899028178575462),(36,572025879065829432),(37,1144045712696524903),(41,1188963496839159812),(42,1188972292932182020),(43,1085464278562275481),(52,756688309946753156),(53,500914421643819640010762882085025894088710),(60,3991987215448883082575401922032945063151058948),(61,55010737009965991981654070),(63,77380661375782235105730663),(64,7261971707682357459949306293878850),(65,1823983139865886726),(66,15369789542),(69,15772442726),(70,128108339716198),(72,12282306662),(73,12987016787981905887249),(74,11678236816),(77,12986944728738331500553),(78,6003885427965483984394715668971537),(83,1153054011127726285),(86,70126147119328881896915096),(87,207266331369569),(89,1044950023857815697),(91,8892326057807204360294),(92,767558489734897463723427012627),(100,12544200349672429264915),(111,1616860992615784489),(116,31435207508692062565507091),(117,1085493419446018212),(119,1252017190694215698),(120,1252030385236402194),(127,95668317323360),(130,819742003801809042),(140,100066363891861),(141,1153053461304737876),(151,10404346509174138716187),(152,75566055071195379099230354),(156,12544182333624451080219),(160,1279069028584996884),(162,77380624486814178847211616),(163,12986944727638819987479),(165,14093884496544901898271),(166,243219670457573392),(167,115464000900497403604779039),(169,206713890725913),(172,9076622340864248823952),(174,208915733127276),(180,132502493880422),(182,31435650374677664054321172),(183,609123930057148857516322734183),(186,693275741697817789794676293649),(188,11678261401),(189,88521357598816),(190,10805829728),(192,88520954880096),(193,10805780576),(194,10805715040),(195,725166411626971233),(197,12544182333624451440660),(198,53839737680053527868115015603807658009),(199,28685426421005134016463799293714893882573610876958),(200,124825317383255969558241315),(201,1693493106324774953),(202,7969939295830033997926),(203,125905424031891),(204,75566940623001156505100451),(205,1022421581300121763),(224,4605269960899894192796785007392835296508821508),(225,1153061709118554302),(227,38387564191834880199696390),(231,108203030288100962167349295),(232,10846928735012546469922),(233,10847144907794660253730),(234,10847144912193109418018),(236,135252212523171),(237,92919941062758),(239,96218610196582),(240,100616656707686),(242,72846340952448292921065568),(243,100616522457190),(244,100617059360870),(245,819752450236145826),(246,783718705347706983),(247,819750800968704103),(248,819750800901554279),(250,563012082741289048),(251,127558718136465),(255,49186790657683288132431426656669925380),(260,1878069769996509204),(261,5192901030704690742376016588775575),(267,2555858464789129561761245917724676),(277,1693418338661097513),(279,14462751817976563679278),(286,89464606297072073175277604),(291,124825649438162294101368870),(294,1080995317913362535),(296,8338788606713825362083),(308,732894659248524227467725119496),(318,9445881518898898387088),(320,14499438109751106387972),(329,4649088468863674671145),(333,520003634046860242831925809468466529509460),(334,9076816006643677257830),(339,1396149973103861767),(340,6288235307459238464549777781751826),(343,4685981958111746195492),(346,104465886920854),(349,9445881521099734130832),(350,100616656592998),(359,77379443805119272885420128),(361,100616656593043),(366,115464000900497403604779055),(368,15385147566806721536020),(376,1153061704621629599),(390,7261360160768445546259188925120516),(392,108312768168068),(393,109412279795844),(394,116009349562500),(395,124805442584708),(401,1459212463857246212),(402,30226724541558284922068998),(404,127558516334694),(409,1053968221517553861),(411,1153043564894232672),(413,2670663),(414,1630310),(417,1107986125593845904),(419,1108007568217915529),(421,4612235519711582675000),(429,38387896309805346776924216),(432,1697925784901689364),(434,9076897086833690034331),(435,9076897086833958805682),(436,277332120402588647808542720046),(437,1603346895869878313),(438,112710814679172),(439,604187585586018543077418508493),(441,107598567396306946577735716),(442,15369732309),(443,120407396073604),(444,129203489095812),(446,73753109063630655013429452),(452,77380624486820774910435431),(455,119697676230361338300080194),(456,128452353245149422426816524),(457,8892398122548403535956),(459,9445818464106941358256),(462,262470491963644306756775067654),(466,8449568165190620586116),(467,131953274978463),(468,1153054008509989022),(469,11437553339481406758953),(470,38387232159450951974314025),(471,1153025969554137184),(472,4612149944720518766633),(473,9003074083391570288809),(476,18445188629502782599727253331441336326),(478,9445732883617581105248),(479,1513262256791060496),(480,1513271052884082704),(481,14027432032),(484,132505178579040),(485,16174948448),(486,14026940512),(488,132505178087520),(492,7221171721278021909428560582189092),(500,563005484664430617),(501,170161456580996710507124760424439295016981),(502,783718705347731559),(506,122059884773478),(507,12544231877068844466196),(513,134151761322132),(515,990910679573102740),(519,13909281931324297969696),(520,1004417079267483784),(521,1153061709118578790),(523,1153061709118160992),(525,74356907845604322384740498),(526,4612235519711247040600),(530,32156827529098476517428733506245213678480058908676),(533,131406874599526),(536,1777760),(537,76774833271809875639681177),(539,14564368480),(540,119311307055200),(542,14563876960),(543,113643380930293430313361433),(549,124834135071056535090585620),(553,31060032041904160473561124407502513475222893699092),(556,47189459995473967980527260616219557894),(561,25502392411),(562,12987079838376621965344),(563,4685936897923196837929),(564,51509978324425546537373823031492870148),(565,1031449123533037700),(569,12987016787981637361696),(571,100616992120976),(574,121510733455456),(575,121510330736736),(576,14832795745),(577,121510666272865),(579,1099010815599329485),(584,1576312652513886238),(585,1576329145188302878),(586,14967070816),(587,140202699612256),(588,122610244640864),(589,17114587232),(590,14966579296),(591,140202699120736),(595,1144036915529629793),(596,141304291786849),(597,140200014798950),(599,89464347826481709439066147),(606,9076622335366757769319),(607,122610378874976),(608,122610110439520),(609,122609573568608),(610,121510599204960),(611,141302077005920),(612,121510598811744),(613,9445732885817342951520),(614,8191345279406278180960),(615,9445732885817342558304),(616,9445732885816805687392),(617,10805780625),(618,9445723876418527690848),(625,12544182333624384331796),(626,140203907735654),(627,1697280615260121800708),(629,131956697014375),(630,15235047526),(632,1067478471247413351),(635,10478164997470417002516),(636,163424709612943488351884935172),(637,381130873798179934303072853734261856043012),(641,1085495064887853095),(645,77077913376016266144456807),(646,4686036009553813610552),(648,1062977070777794724),(651,1783450743219552262),(652,1144045712696664167),(659,131948442607717),(660,131407277252710),(661,9076870068534930620518),(662,131404995551334),(663,9445881514498905596000),(664,9076870068534930358374),(665,1071984267951915110),(666,1693493106256977945),(667,990909029164671124),(668,1080995317913337959),(672,37782732347130697788760102),(680,16175145062),(681,15638241382),(682,128108473950310),(683,16577388646),(684,132506788896870),(685,15637749862),(690,2023526),(693,1071984266945257574),(694,108210888664127307310743587),(696,126941712560545388294848554),(703,13872906390119979319351),(706,9445881516151394410592),(722,16108069092),(725,16174686366),(728,2576145827663652890332513010057222),(729,14094388902452215595102),(731,15237830327094399754299),(735,572025878059065400),(736,9408965510001677680742),(737,13503521126143666995246),(738,13503584177088541573166),(739,77380144781395174098600105),(740,132507192090726),(741,1783483732595408962),(742,17114783846),(743,132507191599206),(745,140203773485158),(746,9445881518899972260015),(747,140203772993638),(748,118761349890150),(749,1144046262788374702),(750,15369289830),(757,911225422852347124974847655952),(765,572025879736934441),(770,1148550411768488113),(780,68626385329631267472830494568171896887),(783,37782916774056632907096084),(787,15532708014095745040434),(813,886458768070679617315417808937),(814,1044953871947055206),(817,125908376911974),(818,77078245471463234409357414),(820,206714092052505),(821,42207978943120860556383315862975184998),(833,15237582615369187237914),(836,1720444882952609847),(849,519972560441794387891505622361117085007878),(850,1085481872559751264),(851,115460643593078191449555006),(853,972861642084868232),(860,1153061708313116862),(861,936841641494454412),(863,141304358903904),(865,17249067104),(866,17248952416),(867,140203907596463),(868,10219793473103403728900),(869,1751958535203815490),(870,14499438098204019703812),(871,1751925545827958790),(872,119988322720105807885680644),(873,14647012050793696116740),(874,3456776130016700186244668786318051409599184900),(875,1806001730732261442),(876,1765436344710070278),(877,89464680084048367610699781),(878,1841997538375368710),(879,257522056795314166894040481812),(880,972894630655066260),(881,3481897),(882,37783433354948290812608537),(883,3547417),(884,15237960931483593752626),(885,1805968741356404742),(887,3252489),(888,29017208385577808033816580),(889,1837526928123854914),(890,1769972933713297474),(891,9224480056518695936147),(892,31060032041904160473561124407502513469175244161040),(893,129661279064764051601522700),(894,7261870194180952373614738944606230),(895,4686036009553343717432),(897,3252503),(899,3350807),(901,2924825),(902,115153431089379335219609608),(903,1711436586065731685),(904,2760987),(905,3547421),(906,1697925785975562281),(908,15827869416879370706970),(909,117108324352147),(910,3186983),(912,3252519),(914,314474553042879642188315557943),(916,1337633967495118904),(917,3547433),(918,127558516785254),(919,4612235513110485868556),(920,3547437),(921,124826092376219787239112746),(923,3383607),(926,3547447),(929,3350841),(930,3383611),(931,3416379),(933,3547451),(934,132504305320032),(935,3187015),(937,77379665125481119291801684),(938,3252549),(940,17114734688),(942,3252551),(943,3285319),(945,7971868421699069449160649796501540),(946,2150187987981889525463080228667396),(947,262470491963644309505084358662),(948,132502493905049),(949,14462819345579271913478),(950,126035018231857714397929491),(951,3991987215448883082569658491182933721760268292),(955,206714092060727),(956,1328614672068870160),(958,3481969),(959,9003096605238198829158),(960,3449173),(961,35667296643782474791059492),(962,4612172455571360464921),(963,163424709428498568361369796612),(964,1085497267938148565),(965,3318111),(969,208915598811195),(970,756693807639068712),(971,117108257218696),(972,7951650389209365051915210374381574),(973,30529029805961730265759748),(974,59152755433118627688743013153593409540),(975,3514721),(976,1144003375592931454),(977,1026909785281298532),(978,262470491963644302907209203716),(979,15237560108916392214578),(981,17047142519),(982,3449189),(983,3121509),(984,1148555909796561008),(985,132505446170720),(986,1837537374759501890),(987,633898146455040153835814461536),(988,819744202422255670),(989,729666712316706840),(990,89070240825468),(993,484579372508125134325294681740415988711428),(994,954852191243370580),(997,1044931881915932808),(1000,100617260572809),(1001,9408663734191557648528),(1002,37783433399989785114329138),(1003,1153061707574919358),(1004,1053962173800874068),(1005,959354691829006472),(1008,33853834064321745101799440),(1009,1130522268021661844),(1013,52174774864004437486433490827676270596),(1014,8707894651364685938852),(1016,209464884789336),(1017,17114259622),(1022,3383679),(1023,1144014920934678624),(1026,6368991072266166685355649527758852),(1027,8634071639123921993782),(1030,9408884436961980653670),(1032,37783101282031963725963300),(1034,9224471036124630524006),(1036,76775792637626739720519782),(1037,9003078578194030895252),(1038,1031445275444158674),(1039,17114325136),(1041,134152700854420),(1042,25390246427776782115610628),(1043,1148547113166618726),(1045,1085498364362252390),(1046,134155184283801),(1047,8560320671284265689221),(1049,9408924974860010389606),(1051,1099008066819752038),(1053,1099008066820087910),(1058,72845307696084986889379972),(1059,1463728159052103746),(1060,140200551833744),(1062,32039855012065095621033988),(1064,77380624486789990195535975),(1071,118759537926246),(1072,14899912806),(1073,208915598811233),(1075,14295023711),(1077,9408938485108935639218),(1083,9445881521099398430822),(1084,9224471039422762508390),(1085,12819292304),(1087,118759537975392),(1089,562999987106652180),(1094,824256598612508774),(1095,628947293324345276578342617184),(1096,132503030800542),(1098,1153054011731779789),(1100,100616052613256),(1104,129757741752422),(1105,881445952805707044341013741573),(1107,1148550411500175462),(1108,1720444884026351671),(1109,1130524467246309524),(1111,415961757322706005379592093700),(1112,12986944728738332057631),(1113,135250199076966),(1115,4612172441275964211226),(1117,8892375593001568485472),(1119,11437553315291949621286),(1120,1031444725688344672),(1121,1153042464845799520),(1122,9445818463003671339104),(1123,1711436584387780667),(1124,9445818458608040198240),(1125,9224471039422963794022),(1126,633898146455026643036596387936),(1127,100617260744848),(1128,4612217500364532310072),(1129,1107986125325230224),(1130,77380144785897670455730272),(1131,42540184515155327465306332678784327764),(1132,38388006963241591247405111),(1133,11879653534),(1134,9445818463007429492832),(1136,37783433399998032256999480),(1140,64078676812779239231881257),(1141,13909849404121283477566),(1142,9445732885817342435424),(1143,13909417055807807012958),(1144,11678261344),(1145,9076883580983482564710),(1149,14094316844858378993726),(1150,4612235522460093186133),(1151,1153043565163184224),(1155,1031424381501587558),(1156,1693423285389680665),(1157,121510733480038),(1158,1080963973174321206),(1159,1022603761196063652250276126821),(1160,209464884658232),(1161,3121529),(1162,954867586888900697),(1163,4612235522460361752632),(1164,208915598770235),(1165,1603343596663906345),(1166,15772393684),(1167,1067478470845169868),(1168,8449563647297610612820),(1169,3416405),(1170,208922511122524),(1171,954863182198284329),(1172,64078676812790785513422945),(1173,3383655),(1174,2941285),(1175,107900983327660189825122342),(1176,4538385488073689071652),(1177,3088695),(1178,130857454813286),(1179,3416445),(1181,6896623450106886094795237938077716),(1182,1711498158918287452),(1183,13577312605488510992425),(1184,12987070831177568550944),(1185,9445818437714434056345),(1186,27040635133135676508386716764394517354691179126822),(1187,4612235516962534776873),(1188,208915598581819),(1189,9003002018649833939091),(1190,125908376404064),(1191,1148550411499913318),(1192,1108007568621084870),(1193,886400735498763035597200613417),(1194,13577312604388730732585),(1195,1108007568621084822),(1196,14094316844858177667182),(1197,3088743),(1198,3449209),(1199,1693418338057117737),(1200,3121521),(1201,115461003092070),(1202,206715165794345),(1203,4612172460519364100121),(1204,37783433305411993916342304),(1205,77380144785897674012991584),(1206,9408947481861554749536),(1207,309521886043754414385807261716),(1208,7748454941085445265887543006511206),(1209,9003056068991047205027),(1210,77379369995594190497701984),(1211,9445818464106941382825),(1212,125905424138393),(1213,16442687572),(1214,117108257243272),(1215,756693258352721960),(1216,1148550412170936464),(1217,229256563925084),(1218,4612235522459623399480),(1219,9003074083391570215075),(1220,972861642219094112),(1221,1693418338661490744),(1222,122060287426662),(1223,3088725),(1224,292185284589669533260483854356),(1225,35667149038294789903548436),(1226,77077433733652595927203881),(1227,1531277205324726292),(1228,107763482173542),(1229,761198507919089766),(1230,3416421),(1231,121510666338501),(1233,35667481097708563572654121),(1234,1044935730609332360),(1235,4612217500364800983081),(1236,37783433399995283008036920),(1237,8449433037409717370904),(1239,12282282131),(1240,100617059377302),(1241,562999987106652228),(1242,8560262116790984835204),(1243,1153061709118554295),(1244,1603338098971279396),(1246,6288081824961432690923378938667058),(1247,1044961022799683748),(1248,4612235514213554683945),(1249,208915598639163),(1250,9002984002600916123795),(1251,208915733127269),(1252,1148555360107683942),(1253,228706338275416),(1254,1108007568620593299),(1255,31435318189165301587034148),(1256,486445391383298084),(1257,3542153209055784599556),(1258,140203907154022),(1259,1148518522240098454),(1260,9003074085041038983270),(1261,1148536666531086486),(1262,8560320675132556468360),(1263,8892375574860164022408),(1264,4612172464365708435497),(1265,972874837633736840),(1266,262466260354309245034119086084),(1267,14056991003448674074683),(1268,4686036004055584038967),(1269,4353895527686974406692),(1270,77380144857966264442216645),(1271,1693418337587601464),(1272,206723823353944),(1273,140200014921878),(1274,1099004215442088084),(1276,129757943210147),(1277,1153061708312854624),(1279,111225861386506744800010320),(1280,1062977070778040533),(1281,11437553315291949621270),(1282,4612082381929344098329),(1283,1076487866035806344),(1284,77380661380308926557708457),(1285,1153061708111470694),(1286,11585127269531094761514),(1287,111225344855152483302244369),(1288,19949268425140223562891268),(1289,1603340847884836900),(1290,1153061708111528038),(1291,206716709699640),(1292,17046626407),(1293,77380144830936419401400465),(1296,1148550408412856478),(1297,75566940622994007532011682),(1299,1098995421160874117),(1300,9003096604688644874436),(1301,75566940623002805772632227),(1302,3121463),(1303,117110270533734),(1304,9076883580983482826854),(1305,206716709568568),(1306,4612235519711314051113),(1307,8449626716384091381906),(1308,609136625364764877852272533606),(1310,73752924596188818204934349),(1312,125905424138373),(1313,104465887019161),(1314,4612235522460697272408),(1315,1153025969554137233),(1316,732891636823294734149783724068),(1317,1878069771070382121),(1318,855784546461098086),(1319,11437801045707047976967),(1320,93695551328666912121307177),(1322,100617260679321),(1323,126035128867289459990429732),(1324,9003056068993060470917),(1325,583965419778721227991349012619957507399700),(1326,31435318189156504420139028),(1327,138003474981069),(1328,93696104717478324525719593),(1329,108205022599511867673821254),(1332,9445818463003671339153),(1333,9003074083387744747622),(1334,9003074083391569993892),(1335,1071984269562937446),(1336,104465887019174),(1337,7221379649562506678158901750562836),(1339,16442687588),(1341,13134568226422474448964),(1342,4169428086949073575977),(1343,208915733127265),(1346,61146779985817826891402312663854989328),(1347,13208400242012121243718),(1348,9445818463005818880111),(1349,12986944727638820388889),(1350,37783101313563760603562032),(1352,309521886043754414385807376404),(1354,12544339963460102823956),(1355,102763306790159455309414420),(1357,4686036001857030864932),(1358,37782916828106975730884644),(1359,1130507972357013670),(1360,9408924953966001070182),(1363,134155184283796),(1364,1044928033423917201),(1365,208915598680123),(1368,1044931881915957401),(1369,13872483030314798194713),(1370,14093884498194169839678),(1371,1044931881915957393),(1372,132503433453670),(1373,1031441426012061798),(1374,9224471039422762508466),(1375,1144045712361414830),(1376,4685950429615417294919),(1377,125906363687014),(1378,4612235522459287879736),(1379,572025878327525432),(1381,128657491927237),(1382,1693418338661105705),(1383,761199607497826406),(1384,131956697178221),(1385,572025878663069752),(1386,4612217502563555778616),(1387,9408938485107660308582),(1389,1031443076219289769),(1390,633902377990552192321987133609),(1391,633898146455031147736273125552),(1394,4686036009554082070584),(1395,7748752016770491319457928920629279),(1396,13872483025365921890329),(1397,1044956624082018502),(1398,1108007019066622150),(1399,63475626845951724394519941797177639014),(1401,9003074083389556687011),(1402,1044953874766020617),(1403,131953408794736),(1405,4612082381928404574233),(1406,1860043274912604195),(1407,1031443076219175060),(1408,208915733127260),(1409,109413689352324),(1410,13134568226422339739683),(1411,76775866442589394179342468),(1412,125908376912025),(1413,9408965508355497377971),(1414,37783433399995283477856344),(1415,309521886412761362250599170104),(1416,229256698241121),(1417,206715770167384),(1418,9445818464106203160752),(1420,9224480056518695600275),(1421,9445881518900375281854),(1422,972870438983245972),(1423,1693423286463430697),(1425,4612221997366486147092),(1426,206715098693673),(1427,9445881518899032973502),(1428,125731532119097580047220756),(1430,4612235516962534776857),(1433,117112149713044),(1434,1085468126852972702),(1436,131956697014313),(1437,4686036004055450058808),(1438,8449410519962276364451),(1440,761199607497760901),(1441,9003002018649834406050),(1442,1085463179050647710),(1443,108210888664127307311235110),(1444,108312969625746),(1445,7221379650771543236788617971671108),(1446,15237582615369187237947),(1447,15385147558010628513812),(1448,108203214782563847118823462),(1449,13208440776058035019814),(1450,1148550408412987552),(1451,7261870194180952373618037546737705),(1453,1032473428561955796012945842181),(1454,98416089661564),(1455,125908242702482),(1456,15237474508083852247075),(1458,1531274456747122755),(1459,2576128492272046993798200480104454),(1461,13208332683067693391913),(1462,14093884496544566927422),(1463,972894628239057046),(1464,131956697071725),(1465,14093884491596093177915),(1467,1099005867797004421),(1468,1531277205324840985),(1469,1080989266169692265),(1470,1053962173263822902),(1471,13134568226422340206633),(1473,12013568054),(1474,855784545655709849),(1475,11585104749883086422035),(1476,2576168112700828914875934930616368),(1477,9224362949183414198299),(1478,9445881521099733975184),(1480,12544222869320035377172),(1481,13134590746069945851940),(1482,14093884496544566927454),(1483,1053962173263708200),(1488,4259615216634763967248433248561690547450937350),(1489,14093884494345543311407),(1493,89464680084048367610806280),(1494,93696104717478324525588505),(1496,12544213862120780636180),(1497,117112082448486),(1498,1603350193733673001),(1499,1531272257522393108),(1500,866660789736636188410287210516),(1501,115457101795695841719967806),(1502,118779396932022974044848134),(1504,693273020434100502167801700360),(1505,37783433377478385121165392),(1506,1080992568060772464),(1508,84628054252205135909519377),(1509,89464347826474012052168712),(1510,4612235519711247114276),(1511,128657491853436),(1512,767558489845582434514896150550),(1513,4612235514763310546985),(1515,14056927951404959334448),(1517,38388006967750141965828144),(1518,1080989815791288422),(1520,229256563695675),(1521,1130538761300148422),(1523,12752183449),(1525,1099004215441956997),(1527,91266311028794),(1528,84628054252205136379322373),(1529,1031443076219461734),(1530,73753072152125359902589065),(1531,135252682399910),(1532,972891882009985093),(1534,2619734914735068463108),(1535,132502493888665),(1537,309521886412761358952064237618),(1538,12214820918),(1539,25390246427773483714920452),(1540,9002970490152766611604),(1541,1031443076219551892),(1544,13577312605488242532400),(1545,1042378157802076468892043608100),(1546,14093884494345342271579),(1547,73752444949314401803092101),(1548,9003042556541085712517),(1550,7221072671868413954247777107345417),(1551,1098999269854716100),(1552,1098997070629994589),(1554,106389051217824416216514592),(1555,74356907845604322384740501),(1556,9002984002601856040981),(1558,13134969048988400787554),(1559,7221072671868414098366813877084258),(1560,972894630655066265),(1561,196271215050844),(1562,4612172464368393093208),(1563,13208440776058035019846),(1565,12987070831177568550937),(1568,1031449121452834983),(1569,125909316288644),(1570,534970405564630251497344240197709959593990),(1571,633898146455040156584795308208),(1572,1044956624082018440),(1573,1153061708849963198),(1574,25502392427),(1575,1607849945137348664),(1576,292186494105866033488359522340),(1578,8375812720143709257879),(1580,1148518522240229545),(1581,13577312604388730216457),(1582,87971199090824),(1583,7748440082782437746711202043445350),(1584,1085495064887869604),(1586,972864940955304072),(1589,207266465685612),(1591,292185284589538910177780351012),(1592,1693418337587363865),(1593,117111277412505),(1594,886403455877045606638934573094),(1596,32644834507274263938359332),(1599,37783433377478385121165360),(1603,1044931881915941017),(1604,9076653868811560411283),(1605,95668116070537),(1606,1711437685778686053),(1607,11437553315291882373142),(1608,14056991003448674394150),(1612,2924855),(1613,1053967671761666148),(1616,13134590746619634556964),(1618,13134644792563942072356),(1619,1148555360443703471),(1620,127554691563665),(1621,4686036006804967432228),(1623,1053962173263577112),(1625,4612235505966143651865),(1626,4686036006804967432240),(1627,1144007225158811774),(1628,77380144830929271703249072),(1630,125905893924997),(1631,92919806705788),(1632,9003056068993060806820),(1635,1472690273363501060),(1637,40545835399340253686278708235583922274),(1640,15495773987504701325371),(1644,1107986125593821343),(1645,122059079737491),(1646,9003056068993060470853),(1648,131957436293324),(1651,3984960646214125551657),(1652,140203706245310),(1653,1157560356446814358),(1654,1112518865903722660),(1655,13245334264205453803579),(1656,13577312605488242532399),(1659,9445818463007429755025),(1661,1098978925734953093),(1662,1098976176955924613),(1663,10920981453923043057702),(1664,1085497817693896828),(1668,1693423285389688857),(1669,9003096604688644874404),(1672,819747494983811097),(1673,311994743918519630106273644550),(1674,9445818464105330507945),(1677,102763306790159455309299732),(1678,14094172729670303137886),(1679,37783433399995283477897301),(1681,127244054709420435014230052),(1683,572025879401398328),(1684,11437427216151650689062),(1685,1026937274548166740),(1686,2580791),(1687,170981977817144),(1689,93696104703966974746763283),(1690,1148518522240098457),(1692,132506520461478),(1693,140204578537635),(1694,1085495068914720932),(1695,1044949476048150661),(1697,408555880113173237165707304998),(1698,1693418337856061481),(1699,3791507838552988494352335045440649873563262996),(1702,4612235514762706485304),(1704,37783433336938840306917432),(1705,134152365309973),(1710,954856040809250900),(1711,1715936336127238232),(1713,14462814868921438257198),(1714,4612235522460093218904),(1717,972878136772599956),(1718,8892362086604223414470),(1719,589406613808621345643085979123021953564727),(1720,8892375597402098376840),(1724,8449581680389763965064),(1725,9408947463717465038995),(1726,124826276857169123925016614),(1727,1711507504834256993),(1728,125905155538984),(1729,107598235323386772274356229),(1733,13208364209366676987945),(1734,10256772556582583205911),(1735,1693418337855799337),(1736,1531277205324800005),(1737,65288230001864950351462524),(1738,1085493418573201571),(1739,134151425695891),(1740,1144003376062832766),(1741,116558433886297),(1743,124826092412243085223149587),(1744,886400735498763035597200678959),(1745,32156827529098476517428734414009561607719648174100),(1746,1080956830375624816),(1747,122060287697043),(1748,1603340847884836905),(1749,572025879065829412),(1750,572019281996062761),(1751,38388006967749042185756720),(1752,4686036006805034557488),(1753,954846694020915332),(1754,13208400242012188368963),(1755,1080989815724458096),(1756,108206203411816663474823266),(1757,959355791273533464),(1759,107603253144056433667268709),(1760,4686022496006085214270),(1762,972865491113812104),(1763,1098999269652856921),(1764,8560113505701406736547),(1766,1603340847951945795),(1767,1693418336782057497),(1768,89070710726780),(1769,65304613132084923109252828698909917188),(1770,89464679867871187450511368),(1771,756688307866116120),(1772,572025878663045176),(1774,40545835399340253686278708235583938661),(1776,17114259609),(1777,1080981019430133872),(1778,108203214796076295335501894),(1782,1414200106143932451),(1786,12752183443),(1787,12544200351321898524692),(1788,108203214796077944535793702),(1790,1616857144392089656),(1794,1108004268877750419),(1795,131957302051037),(1797,206715770167352),(1798,1085493416090214536),(1802,4612235522460093259864),(1803,15906668763),(1807,1896077572308402217),(1809,1693418338661474360),(1814,9445818464106941120657),(1816,208915598811228),(1818,4949442797768739561456041345196130),(1823,881451090888018862703907635236),(1825,207266331328604),(1827,14094726672422590177311),(1829,1031448573777313897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2395718 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cac4ce8c1d0409 0x28223abc7e90fbe 0xbac48a47c78ac6 0x1f7c160866d10fa) (w 0x166c5da899d13a2 0x23940d4853f0ca6 0x21f23a9c8df0ea6 0x166c4e882c11442)) (q (w 0x237c0d4811b11ca 0x24e63a9809502fe 0x6fc0cf892f07b1 0x84c10a80950b5a) (w 0x19c44887c70c1e 0x46c49c88650ac6 0x237c29f84d90ca6 0xa3407989d687b3))) (q (q (w 0x1f2c1098d5d03e2 0x19c2b1808f00ae 0x24be1448d348f8f 0xf6408d82750f8d) (w 0x150412d83068f8f 0x72c40f817911ca 0x21f22a0c8df0582 0x1f1c4328541125e)) (q (w 0xf661ec808f010e 0x6a43e3ca9b11c9 0x268646f853f09b2 0x357450382d303e1) (w 0x1da464387cb0c1e 0x21942b1806704ea 0x46c1ec88e71342 0x321c0cf8a9a85a7)))) (q (q (q (w 0x14fc26c827511ca 0xf6608d856311be 0x1f2c0f885d111ad 0xb4c46f82750ed2) (w 0x239c033811b0ac6 0x1d4c2a0476987b2 0x1da443289a111ce 0x46c16983cf10fa)) (q (w 0x239c49789388a83 0x239a3a9c5411342 0x1d4c43283d90fa6 0xb4c1e785410512) (w 0x271c47242d38236 0x19b43ef893711be 0x237c29f86531b36 0x2cd21ecc8e705a6))) (q (q (w 0x1f1c0be8541833e 0xf6413a887b060e 0x237c29f84d90236 0x9dc42843d991ce) (w 0x194c28688e48ea7 0xb0c47388df0a7e 0x46c3a983d910fa 0xf6643282d31096)) (q (w 0x1da643282750235 0x366c472859b12cd 0x46c46f83b50796 0x140a3e3c2d31096) (w 0x16b44e88521033e 0x1f1c308860f0b06 0x194c33787dd1256 0x158c46f853f09b2))))) (q (q (q (q (w 0x140e3b4811b10ca 0x224c0c2867f1251 0x3164178809511ca 0xb0c43e828916aa) (w 0x21941ec87690a06 0x237c29f86530236 0xaa1ecc2d31096 0x126c19b86c701fe)) (q (w 0x127401540ff8796 0x166c4e8450382fa 0xb1446f81a911ca 0xb4e169884b07b2) (w 0x21921ecc7e10975 0xb144324521924e 0x21f455c88648ed3 0x3ba3e3c2c3058a))) (q (q (w 0x1c840e98c8f0176 0x87c2e187c10e06 0x37b416588a9029e 0x1cdc3a287fd05ba) (w 0xb6c4e388b70fde 0x9fc32a859b0bbe 0x20342e047c18cfe 0xe5c2d485750aee)) (q (w 0x170647384e51066 0x11c43e88930f82 0x212c0f9855904ea 0x46c16988e50f8e) (w 0xc7c3b347c191be 0x1fac16e8505088e 0x1eb455a814f116e 0x188c26d84dd0e8a)))) (q (q (q (w 0x2f4c3f787f51002 0x19fc32889c71496 0xc1c44988e705aa 0x25c13c817f16aa) (w 0xb0443e8289111a 0x1f044328d2b0352 0x208445287c71096 0x23942cd82d30236)) (q (w 0x1944286431f91be 0x5fc5aa88e7088f 0x237c144888d04f2 0xc7c47282d30236) (w 0x21f44f088928a1b 0x166c4328d2b0a1a 0x1702286c8e511be 0x11c43e88930e4a))) (q (q (w 0x177c286855904ea 0x239416988df0236 0x282c43e4047863e 0xe5c4ae85a90afe) (w 0x1a4c2ac87f51066 0x237c2cd88e910ca 0x207c50a450d89ca 0xe5c30785a907a2)) (q (w 0x14342a8883309ca 0x1ae4474849e8a1b 0x16ac13a82ed10ca 0x1394449867f0a1a) (w 0x2394169811b11be 0x3424464450d808e 0x239c4e387f512ba 0xc7c023884b0a1a)))))) (q (q (q (q (q (w 0x239416988df0236 0x14d458887de808f 0x208dc8e710ca 0x117c08d83cb1176) (w 0x41c02380451602 0x14d43ef893711ce 0x27b44ec411b90ca 0xb4e27288a7008a)) (q (w 0x16843ec868d0825 0x214325848705a6 0x239408d82d3808e 0x57451688be8237) (w 0x6fc0f0887d1126 0x6dc53585831a72 0x11c08d88e50c96 0xc7c16988e6863f))) (q (q (w 0xb0c561887c863f 0x46e023811b063e 0x76c3e28275105d 0x192c0db89791b2e) (w 0x168c422431f808a 0x322c08e44138efe 0x6cc14b87c501e6 0x21c13c817f0826)) (q (w 0xa244468beb0112 0x2194160887d0827 0x212c023864b063e 0x192c209431f8236) (w 0x104e08d884b008e 0x11c0d981b7120e 0xa2c6b787fa8a1b 0x239c3e282db02ba)))) (q (q (q (w 0x19fc18f82d30662 0x21f432a88e51126 0x11404285130826 0x160c08d884b1b2e) (w 0x11c325850d0efe 0xb4e24b88768237 0x143c3048255157d 0x2cd41e58502863f)) (q (w 0x28cc43e84211b36 0x224c0df8c87117e 0x1fd44ae87ef0e6e 0x9d418f858302ba) (w 0x1a6c0db855f1a72 0x104e02388e50c96 0x56c319848108b9 0x2cd418382b902fa))) (q (q (w 0x30443e80bd10f6 0xa7c16180e5017e 0x1d4c4908cbd1096 0xc7c1c9811b190e) (w 0x6dc2af8d3904ea 0x104c023864b0d36 0x251c43d887c817f 0x1824307858307a2)) (q (w 0x1a6c0c183070a32 0x21942a388e50cf2 0x48a0adc11b017e 0xb9417b82e71916) (w 0x108443e8be701f6 0x224c4688e150582 0x239433c865702b6 0x46c05f88650a8e))))) (q (q (q (q (w 0x56e023864b1a16 0xf2c28f8ac10d39 0x182430884d70b5a 0x31342c1859f0a1e) (w 0x24dc33c865715ca 0x1f743ef892b0ffa 0x56c42582c50a6a 0x21942a388e50d36)) (q (w 0x11c325811b017e 0x104e1c989f882b7 0x21f4233c2c108cd 0x7b466c850d9126) (w 0x143c67689f90c86 0xaa2acc8650c96 0x19b421089150932 0x212c4ae887b02f2))) (q (q (w 0x251c16287f510fa 0xe4c3018ae502ba 0x9e42d585590b06 0x19e432b815b04e2) (w 0x21942a3804711ca 0xad20adc11b017e 0x16ac1f6887b01fa 0x26ba07ec27104f2)) (q (w 0x160c46e449987da 0x60c42582c515ca 0xb9418388650a8e 0x3f432b88e50932) (w 0x11c0dd81b30f8a 0x3f608d80bf02b6 0x3f42acc9151c29 0x19e432b849905ca)))) (q (q (q (w 0x2fc432854711ca 0x6ec0d987c50236 0x2194286804702b6 0x156205fc11b017e) (w 0x134207ec18305ee 0x157405f415b88be 0x9f420940bf808e 0x9c413c860503da)) (q (w 0x2fdc08d804704ea 0x2fc47382e90cc2 0x18340c383c884fb 0x151c1c987d901fa) (w 0x175465388650d1a 0x194c04a85d118b2 0x19fc33082890236 0xbc402388e51126))) (q (q (w 0x239c13e82e9060e 0x1da456240fd817e 0x245423a8e0d1096 0x3f40c280a902fe) (w 0x224c33f827d060e 0x194c05f88e705d2 0x2a602388e50236 0x12ec07ec59f0fc1)) (q (w 0x1e7c62684630d32 0x15fc3ef87e7126e 0x6140bf8d9b08ea 0x59c2ef88a5012e) (w 0x130c1c9860c82ff 0x2542e886c7092e 0x194c44988d102fa 0x239c02388e502fe))))))) (q (q (q (q (q (q (w 0xb0408d8547017e 0x61e17f80a910fa 0x5e46cb81d70f89 0x9f60db864b105e) (w 0xbc623a8d9b1589 0x25436384c31411 0x212c16182f102fa 0x9d4449867f04fa)) (q (w 0x61c432855f1a72 0x194c05f88e702fe 0x2394054887d0236 0xbb45a2417f808e) (w 0x6dc13a830705d6 0x157424b8ade830f 0x19cc210833709aa 0x29441e887370fba))) (q (q (w 0x194c18382d5103e 0x350a13ec2c10a8e 0x1f5c015850f0842 0x127c2fa85f70bf2) (w 0x96c2d582f50b0a 0x72c16088d104fa 0x9fc0c388650a8e 0x239c325817f1126)) (q (w 0x239408d8653017e 0x2a6054887d008e 0x20da05fc43101fd 0x7f42f4819f0b06) (w 0x1fa43f2872b0efa 0x24d433a81bf0b5a 0x212c16285530bba 0x10d42a78421010a)))) (q (q (q (w 0x238c023864b04ca 0x338429540ff8152 0x144c1cd80a90aca 0x6dc53580850aaa) (w 0x11c32580ff10ca 0x46e33f8a3481ff 0x24d207fc33d01fd 0x17a42d680850aa6)) (q (w 0x224a0bfc54f04ca 0x5fc3e689370f26 0x239405488e3008e 0x5fc2cb88e482ff) (w 0x24d20bfc0a911c6 0x2142d381878ae6 0x29ac289839b0aa6 0x5fc432827d836e))) (q (q (w 0x214054864b0aa6 0x19fc449417f808e 0x13542108b1285e3 0x46c3fa83b512ba) (w 0x5fc2a188930f26 0x245a08dc0a911c6 0x60c42582c505e2 0x5fc32985430236)) (q (w 0x46e05488e30b2e 0x257417489151625 0x36bc3fa887d11ce 0x165c2a1879313c2) (w 0x238c0bf889304ca 0x261c3e242f18152 0x18ec5f58e07133e 0x212c48e8b271af6))))) (q (q (q (q (w 0xa241748661136e 0x21f42d688e7058a 0x278463f8daf122e 0xbc408d88930cfe) (w 0x150c023864b04ca 0x238c2cb817f0ca6 0x14bc46d411b8152 0x1f5c53642f1849a)) (q (w 0x381c1788307097e 0x46c43281b7123a 0x2a4023817f0c96 0x212c03089bc85e3) (w 0x207c43e827f165a 0x194c2a182f105d2 0x1fbc39b867f0b2e 0x1fd44ae8b130842))) (q (q (w 0x46c43288930f26 0x18605488e302fe 0x3140a18387077d 0x1b744fa81670ef6) (w 0xb5416f887d060e 0x179c454825b04ce 0x16d45d18daf16e6 0x208422f806111ce)) (q (w 0x1fbc3fe85970ca6 0x1fdc3be87fb0e26 0x46c43288930f26 0x238c0bf85430c96) (w 0x132a030c0470152 0x2e542f38489076a 0x126c26542f18b6a 0xf3440f43938842)))) (q (q (q (w 0x1ae2209c4c3060e 0x16b420988ed103e 0xed42f685e704b6 0x18417888e70726) (w 0x1ff433f85970a86 0x10843fb877d0fde 0x1e4c3fa895d1626 0x2a4471817f1126)) (q (w 0x321c17a829a80c3 0x366c2b080091242 0x2574589842100c2 0x1fbc3fa87450ffa) (w 0x21940db88930f26 0x238c0bf80470236 0x60a023c8e50152 0x1eac29d81251a3e))) (q (q (w 0x19fc0338c87086a 0x32dc482859b113e 0x2a651387a080c3 0x239c3268b330806) (w 0x1e82030c8f900c2 0x1843258403197a 0x76c60c87a080c3 0x347c1d7411b810a)) (q (w 0xc0417a811b0a86 0x165c0338979042a 0x192c0cb81b70cfe 0x46e44f87ab0ac2) (w 0x2fac108826f03e1 0x192c006805b105e 0x6dc5ff417f836e 0x1e8403389dc8423)))))) (q (q (q (q (q (w 0x844481811b17d6 0x65c3258561120a 0x46c58488e68237 0x60c092411b836e) (w 0xa7c14580a88423 0x19340708b331b2e 0x2a43cb8cb68153 0x1bd46b140a980ce)) (q (w 0xa6e145829e84df 0xbc6491899d1695 0xaf632982bd0f55 0x239c1c9c4791209) (w 0x236c03044138152 0x48463280fb01ea 0xfe40628061886a 0x19c05488e70826))) (q (q (w 0x18603380608827 0x319224cc1df13bd 0x84c65b889101ae 0x14fc29d8067159e) (w 0x46c47c85491206 0x49426980948a1b 0x76c6cc852f98ca 0x152448184990a1a)) (q (w 0x14ec08d88f90a7e 0x166c34c449980ce 0x562286c7df126e 0x56644c80fb09a6) (w 0xfcc0c483d70f49 0x20e40628d991bee 0x143433644d3917a 0x23e415e8471120a)))) (q (q (q (w 0x126405488e70236 0xf2c1af450d886a 0x143410845598ac6 0x26622c2c43500ce) (w 0xfcc0c484db00f2 0x16140628d9909a6 0x20e433687dd1256 0xc8418d82bd117a)) (q (w 0x2a4473811b11f2 0x14342ac89030932 0x19c2098319086a 0xe4e05488e70726) (w 0x104e15e84990cd9 0x24142cd84710d31 0x1fd43ef8413087a 0x239c1c987811246))) (q (q (w 0xe4e08d88f90152 0x13f419c83cd17f1 0x75c26c8523012a 0x321c106855b037e) (w 0x60c09180f911b6 0x18406b8d99196e 0x1fbc3fa892b0f5a 0x19c15e811b11f2)) (q (w 0xe4c21084990846 0x11e434c80a911ce 0x23e42cd80a911ce 0x30ba030c9050236) (w 0x227a054c3b50bc2 0x252444f411b8f26 0x19a415ec7df126e 0x241403088571112))))) (q (q (q (q (w 0xe4e0308857084e 0x318428181d71689 0xa448185630796 0x10842148adb11f2) (w 0xa5c0308857117a 0x36c07187a1052a 0x1a5c18c8c208053 0x1f7c4ce893709fa)) (q (w 0x166c29f84d90ce6 0x19fc3268adb11f2 0xb0c0148295113e 0x1eac444806110ae) (w 0x36c07187a102d2 0x10da209c39311ce 0x1266161853f11a2 0x126447c855f12e5))) (q (q (w 0x19340b484130802 0x38c3d08297113e 0x2224030885701b6 0x10061c988e70f56) (w 0x165c209c9111231 0x1eac01484011206 0x222403088570586 0xa61c988e7113e)) (q (w 0x6dc19680850a25 0x2cb429d854911f2 0x193448185970696 0x222403088570586) (w 0xe4c473889f0cfe 0xf2c23e85c68803 0x215c21084291b8e 0x134e0db8d0a8933)))) (q (q (q (w 0x104a286c3cb15bd 0x222442b82c30f56 0xa42008499113e 0x1841c988e70c9a) (w 0x34e42af831e8053 0x160c2cd88f9036e 0x193420082750052 0xa6482839311ce)) (q (w 0x240a18fc94d11f1 0x10063c98aab0d8a 0x240c711898b063d 0x257433884290d8a) (w 0x1eac16184010fea 0x241444f888910ae 0x1841c988e70052 0xc7e58980908053))) (q (q (w 0x218c3fa895d0852 0xe4e014806110ae 0x34e465481dd119d 0x385429f88f9036e) (w 0xa242b18ab91432 0x18442b84290052 0xe4e1c989030cfe 0x1fd44ae831f0051)) (q (w 0x36c3d0431f8f26 0x76426c8ccb01c6 0x199c04888f909d6 0x239c3268adb07b6) (w 0x165c18f8421084e 0xa2403088570bbe 0x77453840618052 0x183c2b985190096)))))))) (q (q (q (q (q (q (q (w 0x158c55c83cb118a 0x1b1413a80290512 0xc7e33383428053 0xe4c03080291205) (w 0x26fa014c905113e 0xa3420d40618ac2 0x14413443438c8a 0x13e462286d884d3)) (q (w 0xc841fb8d828727 0x1d742b643f781a6 0x1006076851709f2 0x1e4224cc28d1631) (w 0x38c1b645598dae 0x60c183456d81b6 0x28c25845858d8a 0x87c10c87668b47))) (q (q (w 0x175603387da8b83 0x15562aa804510d9 0x30622d1c5a30969 0x10ec40e41b98372) (w 0x17b61e586068bc3 0x1352302c43d1639 0x1b5e21b86698796 0x1da627681db0e59)) (q (w 0x1e5e0c083cd0055 0xc523d0c3cd0129 0x5ec04a47ab87be 0x197c4b6417b8302) (w 0x48a3e0c43707b6 0x13523e3c067087a 0x120c1be40318062 0xdb61bc837706da)))) (q (q (q (w 0x1f4e0c184390249 0x33ea3edc2e71709 0x60401847e18c9a 0xa2421e8d6a8063) (w 0x20ce2d68c7e8fd7 0xb9c43d88db156d 0x5c43868a7e85cf 0x20e633381d88e1b)) (q (w 0x183c30885730a31 0x21164f387928a33 0x132626384c9060d 0x1d4a428cc911919) (w 0xc1a3a9c87b05f2 0x2266362887791e2 0x85243bc6c310ed 0x110c34b48cf8ac2))) (q (q (w 0x1d243a286270fde 0x11142248c028887 0x2012221c443059a 0x1116038806d04fe) (w 0x322a224c4391311 0x29540ac825302c6 0x305c20c8b031486 0x10bc639866707b6)) (q (w 0x584253425381f6 0x1d2619e85d912a2 0x1da2402c4e900c1 0x154439647698ab6) (w 0x74246bc1e709da 0x237628f85230486 0x782474c437183d 0x1342488c1bf16a2))))) (q (q (q (q (w 0x236c43b491591e2 0xf6c21687489243 0x249e36288c48e93 0xb9e0f0855b05cd) (w 0x254a494c2831b3d 0x37f4497c6550a8e 0x182249cc6550a8e 0x9d452389431302)) (q (w 0x12424a9c6c10a16 0xa0c05c40818102 0x7401282008173 0x9638182a8803b) (w 0x196a141c4751589 0x26e24b9cd7d0912 0x233a4c0c53f189e 0xf2c01548cf80ce))) (q (q (w 0x262607085d4930f 0x8124c5c1b70cc5 0x37943d2499f8042 0x1ae2a1806a9343) (w 0x3752460c4371181 0x10dc20449ad8e56 0x15943a449b787b6 0x135424f87a08e93)) (q (w 0x27623d0c8f1099e 0x102a4ddc32d0aa6 0xcbe326832f01c6 0x275e32a82c318e1) (w 0x14be07080630a5d 0x2a9a27dcbf109f5 0x1d242b289dd95da 0xf6c4ea8195067a)))) (q (q (q (w 0xdd42ae8ade93bf 0x2a2a4f3c3cb1182 0x10f410849ed88ea 0xb345c586888423) (w 0x27de13f82db0d0a 0x126c20b8337103d 0x77c55849fd8862 0x16d40e58972940f)) (q (w 0x25ce49587370a9e 0x1862504cb910f49 0x30542e546198d0a 0x16262c485991582) (w 0xedc36e82e30d45 0x16244ff85e9014a 0x16d419d87610eba 0x6c60d888048b13))) (q (q (w 0xa4a505c267141d 0xf8c43541c7838e 0xeb62a383ac90d7 0x1e92507c2451b41) (w 0x28561f883d707aa 0x28662c5859d0de9 0x1e250ec43712a1 0x1a9250fc4d90636)) (q (w 0xf2c2828a130632 0x12b625681428d4b 0x1daa510c3371719 0x1d7428b476b8d9a) (w 0x212642482b6944b 0x1a42490c49f1241 0x2143354a2d88de 0x13840e28c748cd7)))))) (q (q (q (q (q (w 0x7143af8b469467 0x3c4508870509c2 0x9fc16d8a0c81e3 0x442ac8bb88ebf) (w 0x28363ee89648ab3 0xae40ac806310f5 0x18e07d86290c62 0xc1a07dc17b0055)) (q (w 0x26da0bdc1830d86 0x357c4e3462988be 0x137c6684a118ca2 0x28fe2cb85e89477) (w 0x25862a78e3112c2 0x36c2521c7cb03e1 0x253c5ee4a5384ca 0x29562ee88f8929f))) (q (q (w 0x2ce419e84e50a65 0x28824a7c53b129e 0x2886361868d092e 0xc4a532c9370d31) (w 0x299e00c800f002e 0x1d143988445046d 0xb6c34c87ef0ff6 0x29d621e811e94db)) (q (w 0xb3253cc4f51825 0x9fc16d8a031a5a 0xf2c4614a818cf2 0x14ec042872c9507) (w 0x2b4a545c1cb037e 0x22a45f74a8f8852 0x295429a87dd0ffa 0x14cc2d6854f129e)))) (q (q (q (w 0x14ec0e5854d067a 0x153454588f7037e 0x1746b88094929f 0x13b42e787a301f2) (w 0x1cb42998e050cba 0x213c19e84350aca 0x17742a6853b1672 0x1760e581bf129e)) (q (w 0x1b7232ec421099d 0x1c5c0bb417382e6 0x23bc33641778dd6 0x16f410d85708e2f) (w 0x3ee1e580fa8437 0xcda2b8c653150d 0x1ed22dec4310936 0x153441e48ef8e0e))) (q (q (w 0x194c4538aa1109e 0x194c19e865110ae 0x375c4d5884e914f 0x194c45388530a92) (w 0x2aa469f87ba914f 0x156c42480b3135e 0xcf414481e10ed2 0x19443f988568167)) (q (w 0x194425588568fe7 0x4044f9494f8ca6 0x215c144894f0f76 0x67c411494f8ca2) (w 0x1eb454b8e3f018a 0x163c34887f50f02 0xf1c1ac49ab88de 0xfd423b805906b3))))) (q (q (q (q (w 0x7a419e85290d5a 0x1a34007832b0c7a 0x26ac21849af8d16 0x218420a884b0842) (w 0xcf445386170c26 0x3fa52ac64f0ca6 0xd5c210842d1356 0x1aa404a8059078e)) (q (w 0x213c52a849b094a 0xcac4d789350aa6 0x1a2c3468855001e 0x185c309862b0c7a) (w 0x194442b833d114e 0x194c4a787f303d2 0x1fd43d6836a81ff 0x213c237858f0d22))) (q (q (w 0x193432588551096 0x154c52c43c78c26 0x26ac42786918376 0x212c6cd89ab90aa) (w 0x184c24d83c71196 0x20f414488a70c2e 0x193c32888570166 0x232e07f8653129e)) (q (w 0x1641e6852906b9 0x263415984770d7a 0x11de0f4833d0862 0x229c30b86131355) (w 0x3fc23b8d9b1096 0x194442b894f0fe6 0x194c46588610c9e 0x3fc4658477078e)))) (q (q (q (w 0x194442b80b3107a 0x194c4a787f30c9e 0xfd415986bc8167 0x164195835881ff) (w 0x12942508095001e 0x22c215808d01fe 0x7a4059863b0c82 0x193c19e894f0fe6)) (q (w 0x16632888570ca6 0x1394045c5511269 0x194442b805910a6 0x18ec4e4408d8ca6) (w 0x214c3288857011a 0xd7a02cc65300b2 0x6dc660408d8862 0x1d4c17340b38c96))) (q (q (w 0xf2c2a888ba81ff 0xcae2c989548567 0x30420ffc1d503fd 0x6fc14e435984ca) (w 0x1cdc3fe88bf0d3e 0x30dc0e78588853b 0x1f9449587fd0efa 0xf1e26c86590fba)) (q (w 0x362a215c2c11271 0x196a06fc85501be 0x1cdc49587fd12b2 0x215c33c8a170fba) (w 0x151c16086550eb2 0x215a23bc42110aa 0x24ac4b9865b0936 0x214c56687dd0e6e))))))) (q (q (q (q (q (q (w 0x1084160865508ee 0x186c49e8af288ef 0x117c6dd892f0366 0xcb4605892b126e) (w 0xf6c3ee87df103a 0x108423b8d9b0cde 0x21542a382c10caa 0x11de06f884f0c96)) (q (w 0x7405c86c901a9 0xb0430d8d4c81ab 0x151c23b842b08ea 0x2524420452990aa) (w 0xb0433987df126e 0x1dea2c4c6550a8e 0x29411d83bf0dba 0x30d42f385e90706))) (q (q (w 0x2b42ae88530b2e 0x1624425880b086e 0x14940a883390a52 0x24ac3be8a51055a) (w 0x1f743f286230e6e 0x213c23b86730856 0x7cc32a885501be 0x2960e585470582)) (q (w 0x2ff2056c55d0159 0x195433940df803e 0x19ba1c1c5470582 0x1954394442b8fba) (w 0x2f0223bc5470582 0x1b3436e804f003a 0x1b9c19d875b0ec2 0xfc06f823b01da)))) (q (q (q (w 0xb042a381cb0e56 0x8045de875a81bf 0x138406f810b0676 0x24bc2928b57007e) (w 0x1cac69986fd1b6a 0x1f743f487371256 0x72c2a382c10caa 0xb0432a866f014a)) (q (w 0xf6c60540a58a8e 0x195470a88f681bf 0x24ac497861b1b16 0x42e1c187dd0a8e) (w 0x145436c819f0139 0x32c00e83190d9a 0x23941da8c248477 0x17442f0855d0c1e))) (q (q (w 0x16ac183816702f2 0x122422a84a3089a 0x72c2a382c1128a 0x24fc4808d010d82) (w 0x1e7c23b80a50b06 0xb543f2877d0fce 0xb042a3892b16ae 0x42c1c187dd0e6e)) (q (w 0xfcc11d83f088ab 0x1345d5423b88e2 0x23943c4897d1202 0x298448284550476) (w 0x29453b889d075a 0x36d43ef892308ee 0x39c01f8d8b0caa 0x2d5c0e586fd02a2))))) (q (q (q (q (w 0x135c39b82c10a8e 0x24ac49784e10c42 0x385408583830fba 0x24bc30d85470caa) (w 0xfe1c187dd1256 0x80c369809b0a2d 0xdd4472401f803e 0xb0432a8d2e8137)) (q (w 0x38406f410b8a8e 0x5462a38a0c81bf 0x3843708b5f0815 0xe3c472423b8c92) (w 0x137c6da80a501be 0x1f7c49b833b0eba 0x1494497861b12ca 0x151c0e581511256))) (q (q (w 0xfc21084230caa 0x237c4ed88f881bf 0x196c244869d01be 0x1bf430d833901ce) (w 0x1ff44978d8b0a4a 0x195408581511256 0x10840e585470582 0x227201fc03f0846)) (q (w 0x11aa06fc2ad04fe 0x5463248641144e 0xe0e1e5855d0c21 0x23c17683a710ed) (w 0x48c05e8124871f 0x8b411481fc874f 0x24dc37182cb0d2e 0x294439c873b0e8e)))) (q (q (q (w 0x8a633f827f0396 0x1ae434585f90499 0x8a416a841702f6 0x60c01584cf08be) (w 0x10aa114c49b087a 0x126c1d6c65b1256 0x10f42a382c10caa 0xfc608580a5007e)) (q (w 0x151c16086550759 0x42c052803f087a 0x186c34e889e875b 0x1f7449587fd125e) (w 0xfc42a3865512ca 0x24ba1d6c3ad0912 0x151c311896512b6 0x1f7c5f088e68857))) (q (q (w 0x241408f819301c2 0xeb407388bf0306 0x42c1f8842b055a 0x1954052803f087a) (w 0x1bca01fc1cb0582 0x2961ea8d8d0e0e 0x1a542b4847b04dd 0x42e33f84630d26)) (q (w 0x42a08fc2631a25 0x29843ef89370f26 0x16dc0e58737117e 0xfc150867f0fba) (w 0xb42085c6550582 0x316c116859913ca 0x1df43a286d3000a 0x1cdc5278a510fca)))))) (q (q (q (q (q (w 0x8b613f82a10fba 0x27ea08fc265023d 0x16b408589050d86 0xb540e588bf007e) (w 0xb043ee873714a2 0x9a4200410b84fe 0x22fc48242698396 0x23443ee87370396)) (q (w 0x195416085470216 0x11c452f804684df 0x1a2c25a8bcf08be 0x1b0435c81c30912) (w 0x2fc467482691202 0x215445c842902e2 0x24ac01f85ad04de 0x1e7c3f4872b0dce))) (q (q (w 0x72c1568a610fce 0x294416a82a1149e 0x234413f87dd0e6e 0x195416085470216) (w 0xc2c18785228387 0xc2e24985a284d3 0x1c0c187c6eb0f1e 0x2e441f98d8d0e0a)) (q (w 0x59c09e8458875b 0x15a408e82d1046a 0x13406a86870ade 0x8045b0811f04c6) (w 0x22fc530874503fa 0x294416c82a1149e 0x9fc39b82ad01ce 0x41c0e5892b04d2)))) (q (q (q (w 0x23dc21d8afe81ab 0x38406a819f0352 0x151c468803f11ca 0x1206ac6550582) (w 0x684369801f04c6 0x35200fc2d9034e 0x1fa439587310e26 0x3560e1810b0fba)) (q (w 0x2c2a08fc4230759 0x8b414f84890cee 0x12bc53b819f003e 0x99448d81fd0406) (w 0x1fa439585ad0b5e 0x1f9c3cf87df133a 0xb541508a4f14c2 0x9a413f873714a2))) (q (q (w 0x4f60e587dd1256 0x7c0028b610da5 0x1b0435c84890b46 0xfc2d6813d1202) (w 0x9bc495826905aa 0x74062842311a2 0x47c05c87e90e56 0x70c08380d508e2)) (q (w 0x293c52882d90216 0x22fc13f82ad0542 0x248c3f3879f14c2 0x1cdc16085470fbe) (w 0x7e32a81cb0fba 0x19ba06ac32f0f45 0xb042a38655003e 0x47e0d98b488217))))) (q (q (q (q (w 0xfa09ec6811775 0x150c38b41c38b6a 0x12d20fec6510b6a 0x248c3cf8b91026a) (w 0x1f743ef87e70d06 0x80e24586510cda 0x1c8419d81d10a49 0xc44205422d8eba)) (q (w 0x18e0318252846b 0x832129c00910ca 0x8840ce426980ce 0x2d4a110c4ef03ae) (w 0x29e41f5426f99de 0xfae1738a4c875b 0x23f448043f189d6 0x31644908adc8857))) (q (q (w 0x7dc18f445585d2 0x281430b8d650a76 0x109c480867f08f2 0x221444d800910a6) (w 0x7de442828911c6 0x10aa235c0911109 0x214c21389030d0a 0x1152215c89b0012)) (q (w 0x10ac48080390d86 0x7dc14483f1019e 0x238c442800910a6 0x207a0fbc46b0ca6) (w 0x1be2215c6c30b7a 0x50c225858d00da 0x1c4c49182e1175a 0x1fa43ef87370dce)))) (q (q (q (w 0x33c1618ae90fba 0x8e40b3837f084e 0x21dc18387b110a6 0x195403f841702f6) (w 0x11e444d86c303ee 0x1fe480842b11c6 0xecc1e1839f0995 0x27f431d862b0f62)) (q (w 0x13ac361849b0862 0x19fc141407f80fe 0x13a466e899682f7 0x33f414f801b018a) (w 0x192c0db81970f02 0x14ec27587f510a6 0x5ec70a8aab0586 0x1fc21189010cfe))) (q (q (w 0x7dc32a88e31136 0x8e60dc801a80ff 0x13ac42981970516 0x19fc0bd8e150586) (w 0x108c31886430caa 0x238c44d89010507 0x2d021d9c07f03ee 0x105c40f82eb03e2)) (q (w 0xa341458da50036 0x1fc31f83b30d86 0xe4203fc1f70542 0xc742cf81430146) (w 0x323c0e686d301a6 0x1bd437580ef00de 0x1e3c3c687910e06 0x15bc095812d0922))))))))) (q (q (q (q (q (q (q (q (w 0xb7445486a102a6 0x25743af82cd029e 0x1cdc3a287fd0e26 0x1fbc3fd87f50fee) (w 0x20c448084791292 0x9fc32a88e3116a 0x1fc48182db0d0a 0x1092037c89b03ee)) (q (w 0x248c3cf89930642 0x1f7c3f385270dce 0x5c448483250fd2 0x22d441880cf0586) (w 0x28e238865503e6 0x12240b284a90415 0x26f446d82ff024e 0x6dc10a82cd156a))) (q (q (w 0x1cdc3a287fd0c96 0x14ec2758067086a 0x29fc1418d650fde 0x108c05188531202) (w 0x1a1416d806f08e2 0xa84471807f1206 0x226c0fb827f0caa 0x1f240b984ba80df)) (q (w 0x22a42b785c30772 0x1e7c3af82dd029e 0x1fe43a287fd169a 0x1fe238827f0fde) (w 0x20c403f8aab1201 0x108c0378655116a 0x28e0fb889b11c6 0x5964cb83191331)))) (q (q (q (w 0x100c0cb80850471 0x1adc0b0811c82e7 0x207c04a830105fe 0x32a464381df0c7e) (w 0x19c2e68acf053e 0x4740cf83ac823b 0x14ec0b988f516e2 0x35943c08165018a)) (q (w 0x47647184710846 0x20340bc806718b9 0x594062811d0c5a 0xb0c29d878110a6) (w 0x25244c28d650fea 0x28c48189010cfe 0x195447184710846 0x1bc44d81f704fe))) (q (q (w 0x4760c186048147 0x3746d2899b0035 0x28c037811d01ae 0xcf4218896c823b) (w 0x17345688a9107a6 0x19fc23c85bf1206 0x28c037889b1202 0xb0c47180cf084e)) (q (w 0x28e0fb811d10a6 0x240433f847912dd 0x21428985830632 0x192c0db8a6b0aaa) (w 0x214c21380cf0146 0x238c44d81f3023a 0x24dc580406f80de 0x280c54087390276))))) (q (q (q (q (w 0x4243148ac68147 0x28c073844910a6 0x1bc32689011136 0x6dc57f40a3818a) (w 0x214c03387d28213 0x1bc06280a30586 0x14dc19a801a8147 0x42414f84c7051a)) (q (w 0x6dc037864d0806 0x4ee4028de2823b 0x236447a81b7023a 0x240c4c488530586) (w 0x226c48086c30606 0x4ec037411d80de 0x10dc0844165836e 0xcba084c06f02ca))) (q (q (w 0x2ccc146801b086e 0x596037864d0806 0xb0c0a180a102ed 0x1114536814f05ba) (w 0x240c16d80a30e4a 0x1c4c3d68a1315ae 0x1fec3fa87450ffa 0x11f456586970fde)) (q (w 0x10dc5a1840b08be 0x9fc32a88b51062 0x2b4447a889b0cfe 0x100c59989010212) (w 0x19340b2829f033e 0x125c5e240a180de 0xd4c1a784cb0746 0x88403a820d041e)))) (q (q (q (w 0x1e84044826d03ae 0x11fc3d889fc80eb 0x2364481843700ea 0xa5414b88530586) (w 0x2840718de301c2 0x47408488f50b4a 0x1d6037889b1202 0x221403788391bc5)) (q (w 0x2b446ee40a180ea 0x2ccc48088f507e2 0x2214050864d15b6 0xfac037843700ea) (w 0x22141448075110a 0xb0c0bd407580ea 0xcbc42989010842 0x1bc44d801b144e))) (q (q (w 0x2bdc322863100ea 0xa2c1468289110a 0x27d40db813a8143 0x1bc32680a107e2) (w 0x240c1748a4c8147 0x28c33686510ca6 0x28421489d7110a 0x240455587f512ba)) (q (w 0x281a051c89b00ea 0x156c084c17905fe 0x23d45688a131312 0x38414f819f036e) (w 0x1fd43d680a310a6 0x226c32689011556 0x1be050807500de 0xb1421383610ce1)))))) (q (q (q (q (q (w 0x33c32a806f10da 0x2861cd85a680eb 0x27f203ac07511c5 0x126c218833d17c6) (w 0x2062051c6c30b9a 0x188c5a3411d8c96 0x98c01b413b8eb6 0x4ec15680ed09f2)) (q (w 0x34cc0d386cd048a 0x2d1a01bc1a10396 0x1b343ad80371a52 0x72c69981a70342) (w 0xab4140813a806f 0x27411e804f0802 0xfc21380370402 0x1cdc3f4872b1256))) (q (q (w 0x72c2a38ae90fba 0x91a01bc2c50caa 0x8f412e81c9141e 0xe7431084531256) (w 0x3241f9858d0b3e 0x226c23c82e109ee 0x1cac49180cf0022 0x1fa43ef86e70e26)) (q (w 0x151c3298ae90fba 0xb1421388b51062 0x46471806f10da 0x1f7c027c4270411) (w 0x4440b880a2813b 0x27cc073804f0e12 0xb14213809d0a6a 0x33c144806f10da)))) (q (q (q (w 0x238c03a88850022 0x13e0288bca8023 0x2dfa008c0111201 0x248c4ce83f30c42) (w 0x19446f0890280a3 0x23d44b28d45110a 0x1d6037886d1672 0x24dc2378ad10d31)) (q (w 0x108c42980750fbe 0x276160877680eb 0xc6430b89f10a25 0x31427483f907e6) (w 0x192c6db88230036 0x1bc436809d110a 0x151c33388b28037 0x27cc48186510cda))) (q (q (w 0xa245f5801b01e6 0x1e044ae809d110a 0x192c44d8aab0fea 0x21b4211846f00ea) (w 0x1d6480885300de 0x60c06b80f314e9 0x2fac23c801a8193 0x21b404e88850c96)) (q (w 0x37843ff401b80de 0x32400d88f51a8a 0x1bc436809d110a 0x3264a4889a8037) (w 0x240400d87810fea 0x240449b80c88037 0x214c03a801b0fbe 0x252448989648037))))) (q (q (q (q (w 0x3b6051811c8193 0x21b436182291135 0x119c44d411d80de 0xb042a3811d1206) (w 0x21b208ec06f10da 0x2ce444d806f0192 0x21fc442811d01da 0x240403a801b0842)) (q (w 0x1bc436801110a6 0x2c6cb401191c6 0xe6c1cf84048037 0x3260708dba80eb) (w 0x47607180db160d 0x34619080d114e5 0x16443e184dd1429 0x2e4c2828a730a02))) (q (q (w 0x5961908a1e8277 0x5ce1eb80cb07e5 0x5de13f814717a1 0x32c16380070e81) (w 0x21b2065c0cf01a6 0x146444c41a180de 0xa440b741cd8d8a 0x290c109416f802a)) (q (w 0x1fbc3fe88a883bf 0x1574324888e83ef 0x7240a6813e8417 0xce447c852316d6) (w 0xd7c1ab85470aba 0xc6421883cb0e9a 0xfe402686170c42 0x2f2408b811107e6)))) (q (q (q (w 0x109c16280cf08f2 0x1c4c37387dd1256 0x14d43ef89230fd2 0x239c0148871120a) (w 0x141418c88e8841b 0x832109c54d0352 0x117c10942218416 0x88447c859b0d2e)) (q (w 0x2674106864d0cfe 0x241429a87df126e 0x83644f802910e2 0x21c42a687150a69) (w 0x442109c9050052 0x67c2884221818e 0xf042ae832d009e 0xb142ef89bb0a8e))) (q (q (w 0x1cac10988f90c96 0x1b2c3b885830fd2 0xe1462688bd08c6 0x10a43f3879f13da) (w 0x18745bc88e70d32 0x248c23a89370d2a 0xa443885350fbe 0x140a106c20d120a)) (q (w 0x16ac1e582138862 0x33c17042298d8a 0x1f7c36283830b06 0x241401488710a6a) (w 0x8a410588e7084e 0x1b140b381448417 0x166c52b4145841a 0x23e42a682298352))))))) (q (q (q (q (q (q (w 0xa443885350fbe 0x51422f89050416 0xdca0a2c20d02e2 0x82e2c7870f0f5e) (w 0x1f740e281a316c1 0x109c16185be8347 0x8e628185aa841b 0x49211ec6c51505)) (q (w 0x26d202dc0dd00b6 0x156c03387691166 0x9761ed8bb2848f 0xe92136c6511745) (w 0x69460341bb8376 0xa0e27f84fd035a 0x14ba148c43b1861 0x1fc448c40898112))) (q (q (w 0xab6329859b0a7e 0x2d7a170c54d134d 0x1924411840b07be 0x3844e2823a8607) (w 0x8ee19686490876 0x1ae219ac28b1455 0x197c625435389ca 0x241415e819286af)) (q (w 0x10dc1598668857b 0x241438a819286c3 0xa443888f90a9a 0x1f7c49b8d7e86e7) (w 0x241401488710326 0x10244a58b5e8723 0x117c07084390efe 0x270c47389030b06)))) (q (q (q (w 0x252400f87931232 0x1f7c49b83730c96 0xa443889050326 0x47a00fc89f0722) (w 0x1124181882301e6 0xaf447380e10872 0xa4438801f1112 0x7e1c883730c96)) (q (w 0x64c3ef89370235 0x514481802910e2 0x7e482801f10ae 0xa621a8565048d) (w 0x28dc06c83df1811 0x266206cc649065a 0x139c089411b8662 0x47e3e881588227))) (q (q (w 0x21220a2c2d3003d 0x566330809503c6 0x133c1ca8a210909 0x197c24d843d0056) (w 0x16120c9c6c307ce 0x14ec53742478b56 0x1d8a15ec5b50b5a 0x1e3443486d3035a)) (q (w 0xaf424880ed0f1e 0x21740d085b5087a 0xa843fa87ad101e 0x37b4328814f1152) (w 0x4b43fe86890912 0x19fc16d82cd0256 0x11e458087ef0e8a 0x167c37d40ed84fe))))) (q (q (q (q (w 0x1b4c37a83b5063a 0x10f43c7878d0056 0x4ac07686c50922 0x37b410f8489025a) (w 0x1a240a78445059a 0x217413f82db0ebe 0x1fe4328867f101e 0x2c043f787fd0e8a)) (q (w 0x199c08f40ed88f2 0x3b442c811f8512 0x25fc0c9886f003e 0xc3a076c83d10b6) (w 0x1c143818219025a 0x51c07782cb059a 0x20a0c9c27f054a 0x74c391878b0616))) (q (q (w 0x87410c812d0252 0x9fc16582cd0562 0x5060698140854b 0x1c642d188af0ece) (w 0x1e7c23c880f10ba 0x1b4c0a086f485a7 0x506249878f0f1a 0x1f5401384f50ec9)) (q (w 0x5041ea89b31762 0x874164821f05a6 0x1fe433f880f10ba 0x1e040b987fb0e26) (w 0x9e23c88c70fea 0x24c0d086c106a5 0x122424987910dd6 0x179439941418d36)))) (q (q (q (w 0x1ed43b382330782 0x1b7431084e30ef6 0x168c09c8135026e 0x4b40a089410962) (w 0xb5c16c802705a2 0x38540c982a505aa 0x216432a827f0eee 0x203c42e869b1bc2)) (q (w 0x1d1439b883d0cfe 0x25743fd87310fde 0x1e040b987f90f3e 0x108c23c88c70fea) (w 0x122421a82bc804f 0x2174454868900fe 0x231c3f787fd101e 0x108c33f86511c2a))) (q (q (w 0x32c30f82dc80ff 0x1ed404b8ded0dd6 0x1cfc3a1888d05aa 0x2164163828917ce) (w 0x37645a68e4700fe 0x2174013801f0ca2 0x108c41e8479101e 0x231c3f787fd0e8a)) (q (w 0x21ac2508016804f 0x197c325828d139a 0xd5c1f0813080ff 0x342c5cb868d0942) (w 0x1b04053807f1b02 0x1b3203fc4350c96 0x29407787011b22 0x146c28e8627191e)))))) (q (q (q (q (q (w 0xb6c4548ded0b76 0x9fc03f801f1c8e 0x21a429d811f10b2 0x10741568e150342) (w 0x1e040b980270ca6 0x1fd439b87450ffa 0x108c24088c70fde 0x203c42e883d01da)) (q (w 0x216c33f847907ce 0x139c386402790de 0x1b4038814d00ff 0x2960b88143027e) (w 0x183c43d825517ed 0x16ac3a68389039a 0x1b141e5835f0a06 0x21a2053c4310cce))) (q (q (w 0x2c4c4b88085148a 0x29421880a70342 0x19446b2853b10b2 0x7c58087fb0e26) (w 0x20043a2814f05ba 0xf4c31283190fbe 0x32cc57d8b4f0fde 0x7c3288b01041a)) (q (w 0x33c213867f08f2 0x1bbc02a810e814b 0xa244f9878f01ce 0x2164249806d00e2) (w 0x1c4c0a984f70286 0x25a43fd87090fbe 0x5c44638b4f1106 0x33c213867f08f2)))) (q (q (q (w 0x682065c0a50d36 0x1b0c05180bf083a 0x19fc23c80a50196 0x21bc42d8027084e) (w 0xf6c2168c0a804f 0x9c21688648147 0x166c29f8a7a814b 0x8ec20588690632)) (q (w 0x392a05fc64d01c2 0xba46d387d71b02 0x385442c848910d2 0x10a44eb8c3b055a) (w 0x275432980bf107a 0x1eb44ae879f07b6 0x1d6455587f50ff2 0x21bc33f802710ca))) (q (q (w 0x32e36080a510b6 0x29e196855d014d 0x2e5c1c6856713c9 0x11fc23e8143027e) (w 0x20f408688e908be 0x208c18c80c501c2 0x67c0d681a509fa 0x1fd454d87130f5a)) (q (w 0x271c29f84d90ff6 0x21a42cd82ad0092 0x1934407885d014e 0x21bc42d802710ca) (w 0x2fa053c0cb003e 0x189c41e87ad07a6 0x14fc26c8b2d0fea 0x9c432859b138e))))) (q (q (q (q (w 0x1944052886f0cfe 0x216c13f80cb003e 0x140c2d589e681db 0x29c42c80ed10d2) (w 0x9c43286c50796 0x8ec43440a7814a 0x21944eb80ed107a 0x2aac3fa895d004e)) (q (w 0xdb2076c86f10b6 0x36c07182971b2a 0x436326832d0606 0xab421482531079) (w 0x3b442c810d10d2 0x21bc0138865014e 0xf2a053c0a510b6 0xd7c62480ed8906))) (q (q (w 0xcbc016840707ba 0x208c00581bd1692 0x1fbc3fe8aef023a 0x21943268869138e) (w 0x216c437867f004e 0x32c00f8651014a 0x29c2ab82890aa2 0x8ec5f980ac8017)) (q (w 0x1ff44338ab4815b 0x271c42c87ef05b6 0x29c05688690016 0x216c437802710ca) (w 0x32c00f8651014a 0x275c1a5894c8017 0x219411d883d0586 0x25742cb867f004e)))) (q (q (q (w 0x68442d87930fea 0x2a32053c86f0016 0x20c23d83bb04ce 0x4b438f87230dea) (w 0x22dc6f6813d03a6 0x9b416d814f191e 0x1cdc2cb880f10ba 0x1e4c3f787fd0e8a)) (q (w 0x1992041c27f0caa 0x1e54193828b1a76 0x7c1ed832f0816 0x38405280e70106) (w 0x1524596883d0036 0x21a42cb885b0cfe 0x29c437800b0342 0x9c432864d10b2))) (q (q (w 0x6e013886504ba 0x6c26c86e9017d 0x21a42a48b2d107a 0x216432a827f014e) (w 0x29433f802710ca 0x1fd43d687ef0b2e 0x2c0d0885b0f26 0x194468e401b90de)) (q (w 0x12ac0f3801f17ee 0x218442f84890f2a 0x99c28b40838aae 0x16d46d782df045a) (w 0x24ac2cb884504da 0x194c3c987ef0ffa 0x16f40ac40a78a86 0x29c00f86c3071e)))))))) (q (q (q (q (q (w 0xa840d0880f0312 0x32c25e87948197 0x2fc41e84290cce 0xf6c19780831626) (w 0x9c432801b0512 0x1eb43f787fd014a 0x216c3c987f512ba 0x2e437800b0342)) (q (w 0x6e29f865318a1 0x13fa013c0cf0895 0x21a2041c4db0b16 0x26da052c53f0a8e) (w 0x87c3d240bf8232 0x125447f40cb843a 0xcf4413866a821b 0x238208cc5530aca))) (q (q (w 0x1b0c4fe411d8a92 0x11040aa80808263 0x2e545808db50b2a 0x19e41ad85b51a4e) (w 0xc4a040c5430ca6 0x102c23f80db1a76 0x28843458acb11d2 0x197c3e08131065e)) (q (w 0x1b0c023864d07b6 0x4c621384290842 0xb0c40980a710e5 0x1242053c189058a) (w 0x1e3c0aa83bf06c6 0x8b45ca8b6d0eea 0x97c3f7892b0ffa 0x36bc5e1869304ce)))) (q (q (q (w 0xa842da86790b2e 0x1ff449b8080826b 0x2063ee87df1256 0x10a409a82c5159a) (w 0x4de0c485430ca6 0x29c040c0811c15 0x32aa053c429026e 0x2b6c14f8881033e)) (q (w 0xcbc3dc8b8301b6 0xb14161885907b6 0xcba09bc64d0842 0x4dc040413987b6) (w 0x2892040c0a70852 0x2e545b6833b02aa 0x138449587fd0a3e 0x99c12f87ef0006))) (q (q (w 0x294c6d78693026a 0x194c33c85b50b2e 0x4c400f40038a86 0xe2148003014f) (w 0xe0018081014d 0x132c1e1837d0fb1 0x192423f8a3c8103 0x1a2428e818e814f)) (q (w 0x22fc0a782dd1152 0x1a1414e413185b6 0x27ba09ac6370c82 0x4de32a88bf1266) (w 0x280460f81191c0d 0x1084471832d0c92 0x2dec042867113de 0x153c2a3853b03e6))))) (q (w 0x4f6228840c8233 0x25c448584ed18a9 0xf6c21687491766 0x26146954141803e) (w 0x19442a3853b0282 0x50600f867903e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,990908476992716841),(1,7858875987483010211865),(2,14610105065593773359110),(3,14942159955973048942596),(4,12282306713),(5,1376296),(7,128657491853445),(8,16107864176),(9,77380144844453266335596646),(11,128657491853459),(12,128657491853475),(13,3984960646214125551652),(14,89464347826474012186419205),(15,2080894),(18,8052884171139448055770782187585554),(19,124834135071056535090585625),(20,92919001284710),(21,9445732883617782431840),(23,1026937276964839561),(24,633890589783012151840377806944),(25,125358554259597),(26,73753035317166962457616517),(27,31132976098837046600343558),(28,4612217500364532523028),(29,1603340298196131881),(31,60480052191273),(33,13208400238713586335751),(34,132506789388390),(35,17181605972),(36,572025879065829432),(37,1144045712696524903),(39,89464347826474012052234257),(40,8458032231207030175588179803185172),(41,1188963496839159812),(42,1188972292932182020),(43,1085464278562275481),(44,100615515463704),(45,972870438983245957),(46,57728051781671),(48,1031448573777354916),(49,14295687321),(52,756688309946753156),(53,61146779985817524696903957444972232710),(55,16107511920),(58,9003078579843499704525),(60,3991987215448883082575401922032945063151058948),(61,55010737009965991981654070),(63,1416267477408829453559050082941232895441895428),(64,5192901044004350686840960148308052),(65,1603340298196131876),(66,15369789542),(68,118761551241361),(69,132507124908134),(70,1044949475913695328),(72,12282306662),(73,12987016787981905887249),(74,11678236816),(77,125908846346324),(78,206714092052521),(80,131957302051013),(81,15369674900),(82,125355600715879),(83,8449581680390569566304),(84,59155027303168508309372590439126548561),(86,8892362086604223086694),(87,207266331369569),(89,1044961022799618217),(91,8892326057807204360294),(92,93696104703966974746730515),(95,73752592523251598853595232),(100,117108861214744),(101,222852179097177081184545456132),(104,7221379649562506678158899602989061),(106,68916741670855885708214372),(108,1031448573777354905),(111,93696326344119587055124502),(116,31435207508692062565507091),(117,1085493419446018212),(118,1085489020862603468),(119,1252017190694215698),(120,487303957653347341565812738088995521708036),(125,77380144785897671395319904),(126,309518863766161917454315962384),(127,1144046809322545321),(130,819742003801809042),(132,1044928033088282726),(133,56628808704041),(134,1153042465584447584),(137,381130873595333553532054414320381246701572),(140,113647882012413009907351593),(141,1031417233669136486),(142,4612235522460697272376),(143,1499289),(151,10404346509174138716187),(152,4259869779082362713614173141904370447587622952),(154,68625675361085295746792848339610566711),(155,38386973823953183627993126),(156,14497259653),(157,266421884609505296358924246448382610204095529648963588),(158,75869098178331381450965140),(160,945862965215854364271372075049),(162,77380476912861037133086816),(163,12986944727638819987479),(165,14093884496544901898271),(166,243219670457573392),(167,115464000900497403604779039),(168,125909316837529),(173,9445732879216514170973),(174,208915733127276),(178,487303126885849986572636982142785829486598),(180,132502493880422),(182,31435650374677664054321172),(183,74355948493302104469954663),(185,1531274456747122707),(186,693275741697817789794676293649),(187,58492319653696599542671592703031435295),(188,11678261401),(189,4612217496515637633080),(190,10805829728),(191,72846340952448842677133415),(192,88520954880096),(193,10805780576),(194,10805715040),(195,1067482319874179174),(197,12544182333624451440660),(198,53839737680053527868115015603807658009),(200,124825317383255969558241315),(201,263426354461070287921352966964143411854448505733136390),(202,7969939295830033997926),(203,125905424031891),(204,75566940623001156505100451),(205,1022421581300121763),(208,16107044904),(209,13909308957867918041123),(216,125908376952995),(220,1099004218327769221),(221,1031441426414870677),(224,4605269960899894192796785007392835296508821508),(225,572019281995685929),(227,4169419070403902775302),(231,108203030288100962167349295),(232,10846928735012546469922),(234,10847144912193109418018),(236,135252212523171),(237,92919941062758),(239,70124412945220525681082471),(240,100616656707686),(242,72846340952448292921065568),(243,100616522457190),(244,100617059360870),(245,819752450236145826),(246,783718705347706983),(247,819750800968704103),(248,819750800901554279),(250,563012082741289048),(251,1715941284398981175),(254,4686022496006085263448),(255,221520354177198895020160516792557362565327520924827652),(257,38387232132431555381100629),(260,1878069769996509204),(261,37783433377473436647235620),(262,572025877857493017),(264,84122572750944),(265,140751448301664),(267,2555858464789129561761245917724676),(269,126941712551537639015858223),(272,84628054252200188107210771),(276,15385147564608570753065),(277,1693418338661097513),(279,14462751817976563679278),(282,604180029024783584518598705284),(284,9445818452010702610528),(285,15369674905),(286,132505916350560),(291,1085471974405382240),(294,1080995317913362535),(296,8338788606713825362083),(302,14295416934),(308,792726454291169433),(311,38387564200851425773183014),(318,73753330478608783041175654),(320,14499438109751106387972),(321,7220805245384278306746795611537414),(328,117111143039129),(329,4649088468863674671145),(333,134151425777812),(338,17678243533229271150428660474567862468095942880938516428275718),(339,1396149973103861767),(340,6288235307459238464549777781751826),(342,563006585048858683),(343,4685981958111746195492),(345,132501956509792),(346,104465886920854),(349,9445881521099734130832),(359,77379443805119272885420128),(366,115464000900497403604779055),(368,563014831386066985),(371,105015642759270),(376,1032474637598514425730978979908),(385,8449581680389629862036),(390,7261360160768445546259188925120516),(392,108312768168068),(394,116009349562500),(395,124805442584708),(399,100617260703888),(401,1459212463857246212),(402,30226724541558284922068998),(404,127558516334694),(405,13577312602189506150441),(407,118761551708293),(409,1053968221517553861),(410,9224480056518897189027),(411,1153043564894232672),(413,2670663),(414,1630310),(417,9076770970648477851800),(419,1108007568217915529),(421,4612235519711582675000),(427,140754602909886),(428,13577312605488242532393),(429,38387896309805346776924216),(432,9445818454210060796000),(434,9076897086833690034331),(435,9076897086833958805682),(436,277332120402588647808542720046),(437,1603346895869878313),(438,73752444949288013054115937),(439,604187585586018543077418508493),(442,15369732309),(443,120407396073604),(444,129203489095812),(449,9445818463007228166240),(457,209528913934635077107860606077781173577319317176893444),(459,9445818464106941358256),(467,972865490711109768),(468,1153054008509989022),(469,11437553339481406758953),(471,1153025969554137184),(472,4612149944720518766633),(476,18445188629502782599727253331441336326),(478,9445732883617581105248),(479,1513262256791060496),(480,1513271052884082704),(481,14027432032),(483,62642445447189709023025867579644633094),(484,132505178579040),(485,16174948448),(486,14026940512),(488,132505178087520),(492,479136183966797951541965190702804450410512),(500,563005484664430617),(502,783718705347731559),(506,122059884773478),(507,881516070503235680685217095685),(513,134151761322132),(515,990910679573102740),(519,13909281931324297969696),(520,1004417079267483784),(521,4612217502562951585848),(525,74356907845604322384740498),(526,4612235519711247040600),(536,1777760),(537,76774833271809875639681177),(539,14564368480),(540,119311307055200),(542,14563876960),(543,113643380930293430313361433),(545,2535603293493341052534759136649266),(546,777464730501241050458788831238),(547,572025879132938296),(549,124834135071056535090585620),(556,47189459995473967980527260616219557894),(562,12987079838376621965344),(563,572013781484757033),(564,51509978324425546537373823031492870148),(569,12987016787981637361696),(574,121510733455456),(575,121510330736736),(576,14832795745),(577,121510666272865),(579,1099010815599329485),(585,1576329145188302878),(586,14967070816),(587,140202699612256),(588,1126035163149254803),(589,17114587232),(590,14966579296),(591,140202699120736),(595,1144036915529629793),(596,141304291786849),(598,85837312288881519165079564),(599,89464347826481709439066147),(607,122610378874976),(608,122610110439520),(609,122609573568608),(610,121510599204960),(612,995414827412619360),(613,9445732885817342951520),(614,8191345279406278180960),(615,9445732885817342558304),(616,9445732885816805687392),(617,9003096604688644874409),(618,9445723876418527690848),(626,140203907735654),(627,1697280615260121800708),(629,131956697014375),(630,15235047526),(632,1067478471247413351),(636,163424709612943488351884935172),(637,381130873798182412903419017594761765920788),(641,1153040265822593120),(645,77077913376016266144456807),(646,633898146455031147736272863328),(651,1783450743219552262),(656,954863187835650105),(661,9076870068534930620518),(662,131404995551334),(664,9076870068534930358374),(665,1071984267951915110),(666,1693493106256977945),(668,1080995317913337959),(672,1085468126852923429),(680,16175145062),(681,15638241382),(683,16577388646),(684,462804790350083580810558671695880894267412),(685,15637749862),(690,2023526),(693,1071984266945257574),(694,117111747002517),(696,1612349146651205702),(703,13872906390119979319351),(706,1085471975613341792),(722,16108069092),(725,16174686366),(728,2576145827663652890332513010057222),(729,14094388902452215595102),(735,572025878059065400),(736,222852179097177081185350844422),(738,13503584177088541573166),(739,77380144781395174098600105),(740,132507192090726),(741,1783483732595408962),(742,17114783846),(743,132507191599206),(745,140203773485158),(746,959359640101134484),(747,140203772993638),(748,118761349890150),(749,1144046262788374702),(750,15369289830),(757,911225422852347124974847655952),(758,9445818464107210014816),(765,572025879736934441),(770,761196308224704608),(780,8377244302933504330168505729482807),(814,9445732885813583937625),(817,125908376911974),(820,9445818454210262597728),(836,1720444882952609847),(840,1099004218327474278),(849,519972560441794387891505622361117085007878),(850,107603289762791465692168228),(851,115460643593078191449555006),(853,972861642084868232),(860,1153061708313116862),(861,936841641494454412),(863,141304358903904),(865,17249067104),(866,17248952416),(867,140203907596463),(870,14499438098204019703812),(871,1751925545827958790),(872,119988322720105807885680644),(873,14647012050793696116740),(874,3456776130016700186244668786318051409599184900),(875,9445818454210061271136),(876,1765436344710070278),(877,89464680084048367610699781),(878,1841997538375368710),(879,257522056795314166894040481812),(880,972894630655066260),(882,37783433354948290812608537),(883,3547417),(887,3252489),(888,29017208385577808033816580),(891,9224480056518695936147),(893,129661279064764051601522700),(895,4686036009553343717432),(899,3350807),(901,2924825),(903,1711436586065731685),(904,2760987),(905,3547421),(907,38387896309803697576853592),(909,117108324352147),(910,3186983),(912,3252519),(917,3547433),(918,127558516785254),(919,4612235513110485868556),(920,3547437),(923,3383607),(926,3547447),(930,3383611),(933,3547451),(935,3187015),(938,3252549),(939,513181702691892848882239763234423254097956),(943,1414200105942573098),(945,7971868421699069449160649796501540),(947,262470491963644309505084358662),(948,11342733414),(949,2576029446791558767948389159059460),(950,126035018231857714397929491),(951,3991987215448883082569658491182933721760268292),(956,1328614672068870160),(958,3481969),(959,9003096605238198829158),(960,3449173),(961,35667296643782474791059492),(962,4612172455571360464921),(963,163424709428498568361369796612),(969,208915598811195),(971,9445732883614091321440),(972,7951650389209365051915210374381574),(973,30529029805961730265759748),(974,59152755433118627688743013153593409540),(975,3514721),(977,1026909785281298532),(978,262470491963644302907209203716),(979,15237560108916392214578),(981,117112149655684),(982,3449189),(985,132505446170720),(986,1837537374759501890),(987,633898146455040153835814461536),(989,729666712316706840),(990,89070240825468),(994,954852191243370580),(995,761196308224720992),(997,1044931881915932808),(1001,959350843202666592),(1004,1053962173800874068),(1005,100616455315609),(1008,959367337286467717),(1009,1130522268021661844),(1013,100615582810208),(1014,8707894651364685938852),(1022,3383679),(1027,8634071639123921993782),(1032,37783101282031963725963300),(1034,9224471036124630524006),(1037,9003078578194030895252),(1041,134152700854420),(1042,25390246427776782115610628),(1045,1085498364362252390),(1046,134155184283801),(1047,8560320671284265689221),(1049,72237929957493804771377200),(1051,1099008066819752038),(1053,1099008066820087910),(1058,4686036006804967112763),(1059,1463728159052103746),(1062,32039855012065095621033988),(1064,4686036006804967432230),(1071,118759537926246),(1072,14899912806),(1073,208915598811233),(1075,14295023711),(1084,9224471039422762508390),(1085,12819292304),(1087,118759537975392),(1094,824256598612508774),(1096,132503030800542),(1098,1153054011731779789),(1100,1085471975613513824),(1104,129757741752422),(1105,881445952805707044341013741573),(1108,1720444884026351671),(1109,1130524467246309524),(1112,12986944728738332057631),(1115,4612172441275964211226),(1119,11437553315291949621286),(1120,125908779966560),(1121,1153042464845799520),(1122,9445818463003671339104),(1124,9445818458608040198240),(1126,633898146455026643036596387936),(1127,1031421083033829529),(1128,4612217500364532310072),(1129,1107986125325230224),(1130,77380144785897670455730272),(1131,132503433404518),(1133,11879653534),(1134,59488916131983744046680402108340305954),(1140,1098999269653250144),(1141,13909849404121283477566),(1142,9445732885817342435424),(1143,1256573022828707906),(1144,11678261344),(1145,9076883580983482564710),(1149,14094316844858378993726),(1155,1031424381501587558),(1156,1693423285389680665),(1157,121510733480038),(1158,1080963973174321206),(1159,1022603761196063652250276126821),(1160,886420382720331309042683936869),(1162,9445732885816805802080),(1163,4612235522460361752632),(1164,208915598770235),(1166,15772393684),(1167,1067478470845169868),(1169,3416405),(1170,208922511122524),(1171,1085497264380911712),(1172,124826092412243085223190547),(1173,3383655),(1174,2941285),(1176,4538385488073689071652),(1178,130857454813286),(1179,3416445),(1181,6896623450106886094795237938077716),(1183,13577312605488510992425),(1185,9445818437714434056345),(1187,4612235516962534776873),(1188,208915598581819),(1190,125908376404064),(1192,1108007568621084870),(1193,77077913394053204642308199),(1195,1108007568621084822),(1198,3449209),(1199,1693418338057117737),(1200,4612194985664594706473),(1201,115461003092070),(1202,206715165794345),(1203,4612172460519364100121),(1204,37783433305411993916342304),(1205,77380144785897674012991584),(1208,7748454941085445265887543006511206),(1210,77379369995594190497701984),(1211,9445818464106941382825),(1212,125905424138393),(1213,16442687572),(1214,117108257243272),(1216,35667112162822690261368868),(1217,229256563925084),(1219,9445818455309774225504),(1220,117109331067033),(1221,125908376952934),(1223,3088725),(1224,292185284589669533260483854356),(1225,35667149038294789903548436),(1226,77077433733652595927203881),(1227,1531277205324726292),(1229,761198507919089766),(1230,3416421),(1231,732891937874158013240905596933),(1232,32702415033070578003093229486564827089663913148420),(1233,35667481097708563572654121),(1234,1044935730609332360),(1236,37783433399995283008036920),(1238,130870389189672236684197896),(1240,100617059377302),(1242,8560262116790984835204),(1244,1603338098971279396),(1247,1044961022799683748),(1248,4612235514213554683945),(1249,208915598639163),(1251,208915733127269),(1253,228706338275416),(1255,31435318189165301587034148),(1256,486445391383298084),(1257,3542153209055784599556),(1259,206714696032281),(1260,9003074085041038983270),(1262,74357940903814744451367060),(1263,4949504695679796528648507754332257),(1264,4612172464365708435497),(1265,972874837633736840),(1266,262466260354309245034119086084),(1268,4686036004055584038967),(1269,4353895527686974406692),(1271,1693418337587601464),(1275,7748657970505590600471017901482039),(1276,129757943210147),(1279,111225861386506744800010320),(1280,1062977070778040533),(1281,11437553315291949621270),(1282,4612082381929344098329),(1283,8560081979954259239014),(1284,3791270979592454923379585587350416290236907524),(1285,13577312604388730871825),(1288,572025879065829464),(1289,1603340847884836900),(1291,206716709699640),(1292,1769974583719051330),(1293,77380144830936419401400465),(1294,1108007568419635296),(1297,75566940622994007532011682),(1300,9003096604688644874436),(1302,14020088513050138386517),(1303,117110270533734),(1304,9076883580983482826854),(1305,886403455877045606638934106147),(1306,4612235519711314051113),(1308,609136625364764877852272533606),(1309,1891573973084069947),(1311,13577366650333441097776),(1312,125905424138373),(1314,4612235522460697272408),(1315,1153025969554137233),(1316,732891636823294734149783724068),(1317,1878069771070382121),(1318,855784546461098086),(1320,93695551328666912121307177),(1325,583965419778721227991349012619957507399700),(1326,31435318189156504420139028),(1328,93696104717478324525719593),(1329,108205022599511867673821254),(1330,229256563884124),(1331,128657491853511),(1332,9445818463003671339153),(1333,9003074083387744747622),(1335,1071984269562937446),(1336,104465887019174),(1342,4169428086949073575977),(1343,208915733127265),(1346,61146779985817826891402312663854989328),(1348,9445818463005818880111),(1350,37783101313563760603562032),(1351,572025878662807577),(1354,12544339963460102823956),(1355,102763306790159455309414420),(1358,37782916828106975730884644),(1359,1130507972357013670),(1363,134155184283796),(1365,208915598680123),(1369,13872483030314798194713),(1370,14093884498194169839678),(1372,132503433453670),(1373,1031441426012061798),(1374,9224471039422762508466),(1377,125906363687014),(1378,4612235522459287879736),(1379,572025878327525432),(1381,128657491927237),(1382,1693418338661105705),(1384,131956697178221),(1385,572025878663069752),(1386,4612217502563555778616),(1389,1031443076219289769),(1391,633898146455031147736273125552),(1395,7748752016770491319457928920629279),(1396,13872483025365921890329),(1397,1044956624082018502),(1398,1108007019066622150),(1399,63475626845951724394519941797177639014),(1401,9003074083389556687011),(1402,1044953874766020617),(1405,4612082381928404574233),(1406,1860043274912604195),(1408,208915733127260),(1410,13134568226422339739683),(1414,37783433399995283477856344),(1415,309521886412761362250599170104),(1417,206715770167384),(1418,9445818464106203160752),(1421,9445881518900375281854),(1423,1693423286463430697),(1425,4612221997366486147092),(1426,206715098693673),(1428,125731532119097580047220756),(1430,4612235516962534776857),(1433,117112149713044),(1434,1085468126852972702),(1436,131956697014313),(1437,4686036004055450058808),(1438,8449410519962276364451),(1441,9003002018649834406050),(1446,15237582615369187237947),(1449,13208440776058035019814),(1453,1032473428561955796012945842181),(1454,98416089661564),(1458,1531274456747122755),(1459,2576128492272046993798200480104454),(1461,13208332683067693391913),(1462,14093884496544566927422),(1463,972894628239057046),(1467,1099005867797004421),(1468,1531277205324840985),(1469,1080989266169692265),(1470,1053962173263822902),(1473,12013568054),(1475,11585104749883086422035),(1476,2576168112700828914875934930616368),(1480,12544222869320035377172),(1481,13134590746069945851940),(1482,14093884496544566927454),(1483,1053962173263708200),(1488,4259615216634763967248433248561690547450937350),(1494,93696104717478324525588505),(1498,1603350193733673001),(1499,1531272257522393108),(1505,37783433377478385121165392),(1506,1080992568060772464),(1508,84628054252205135909519377),(1510,4612235519711247114276),(1511,128657491853436),(1513,4612235514763310546985),(1515,14056927951404959334448),(1517,38388006967750141965828144),(1523,12752183449),(1525,1099004215441956997),(1528,84628054252205136379322373),(1530,73753072152125359902589065),(1531,135252682399910),(1538,12214820918),(1539,25390246427773483714920452),(1540,9002970490152766611604),(1555,74356907845604322384740501),(1556,9002984002601856040981),(1558,13134969048988400787554),(1560,972894630655066265),(1561,196271215050844),(1563,13208440776058035019846),(1565,12987070831177568550937),(1568,1031449121452834983),(1569,125909316288644),(1571,633898146455040156584795308208),(1581,13577312604388730216457),(1583,7748440082782437746711202043445350),(1584,1085495064887869604),(1586,972864940955304072),(1589,207266465685612),(1591,292185284589538910177780351012),(1596,32644834507274263938359332),(1599,37783433377478385121165360),(1603,1044931881915941017),(1604,9076653868811560411283),(1612,2924855),(1613,1053967671761666148),(1616,13134590746619634556964),(1618,13134644792563942072356),(1620,127554691563665),(1623,1053962173263577112),(1625,4612235505966143651865),(1626,4686036006804967432240),(1628,77380144830929271703249072),(1630,125905893924997),(1631,92919806705788),(1635,1472690273363501060),(1637,40545835399340253686278708235583922274),(1645,122059079737491),(1651,3984960646214125551657),(1653,1157560356446814358),(1656,13577312605488242532399),(1659,9445818463007429755025),(1663,10920981453923043057702),(1664,1085497817693896828),(1668,1693423285389688857),(1672,819747494983811097),(1674,9445818464105330507945),(1677,102763306790159455309299732),(1679,37783433399995283477897301),(1681,127244054709420435014230052),(1683,572025879401398328),(1684,11437427216151650689062),(1685,1026937274548166740),(1692,132506520461478),(1694,1085495068914720932),(1698,1693418337856061481),(1699,3791507838552988494352335045440649873563262996),(1702,4612235514762706485304),(1704,37783433336938840306917432),(1705,134152365309973),(1714,4612235522460093218904),(1718,8892362086604223414470),(1724,8449581680389763965064),(1728,125905155538984),(1729,107598235323386772274356229),(1735,1693418337855799337),(1737,65288230001864950351462524),(1739,134151425695891),(1741,116558433886297),(1745,32156827529098476517428734414009561607719648174100),(1747,122060287697043),(1748,1603340847884836905),(1749,572025879065829412),(1750,572019281996062761),(1752,4686036006805034557488),(1753,954846694020915332),(1755,1080989815724458096),(1756,108206203411816663474823266),(1757,959355791273533464),(1759,107603253144056433667268709),(1760,4686022496006085214270),(1762,972865491113812104),(1764,8560113505701406736547),(1766,1603340847951945795),(1767,1693418336782057497),(1768,89070710726780),(1769,65304613132084923109252828698909917188),(1772,572025878663045176),(1774,40545835399340253686278708235583938661),(1776,17114259609),(1782,1414200106143932451),(1786,12752183443),(1787,12544200351321898524692),(1788,108203214796077944535793702),(1795,131957302051037),(1797,206715770167352),(1798,1085493416090214536),(1802,4612235522460093259864),(1803,15906668763),(1807,1896077572308402217),(1814,9445818464106941120657),(1816,208915598811228),(1818,4949442797768739561456041345196130),(1825,207266331328604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2395718 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb040a9c11f1101 0x5062a6884f0282 0x2574211809d02a5 0x17445f8896813b) (w 0x237c51788810582 0x2024401873d013a 0x213c2a3801f0282 0x219c46f409d8a9a)) (q (w 0x153404e88f68283 0x56621689de813b 0xf6c216885f01a9 0x19340ac80d591ae) (w 0x15342a788f50a8e 0x56604e810703e6 0x153432886ff11ed 0x5640f98d2b058a))) (q (q (w 0x213a04ec01f013a 0x1fd44ae85350f6e 0x1b5c015845f1602 0xf2c15986c5086e) (w 0x232400f88f511ee 0x14ec47a809d0d8a 0x2762a7854d0a8e 0x1354034890b1435)) (q (w 0xcf421881e506ba 0x5661e582b30d8a 0x21429d81f30d22 0x4404e864b0a8e) (w 0xcfc29941898a9e 0x88c138824f0c16 0x7aa0c7c5c90b02 0x182c17d85ab1912)))) (q (q (q (w 0x23cc518833f0026 0x5c2e4818f0c66 0x27e44ec8311051a 0x192c243869103e6) (w 0x2e0c219418f810a 0xb1416087bb16fa 0xc5453386511352 0x7c33c8019002e)) (q (w 0x160c2d087d91a02 0x192c2438691031e 0x31468d418f810a 0x192c289829f0632) (w 0xfd422b8878837b 0xf9406b80bd107e 0xd9408080c2839b 0x241c061c3e50aae))) (q (q (w 0x6f40d98377039a 0xb043fa8b830f02 0x108c4d48a2d058a 0x214348865103e6) (w 0x22a0e9c6790c96 0x2140e980470be2 0xcf466d408b8b06 0x241c146855706ce)) (q (w 0x192c042869106ee 0x17409b889c83a7 0x89459e41378582 0x221c2b581e70b9e) (w 0x74c14581b3026e 0x14ec2a381f311ca 0x4de1bd854f0022 0x2b4c16281cd0185))))) (q (q (q (q (w 0x7cc4838423051a 0x192c042869106ee 0x30c1608ad28187 0x151c04e801f0846) (w 0x73615089068187 0x14d442580f319d5 0x11d44e187f512ba 0x73443e85571126)) (q (w 0xddc14680c3008e 0x63c09b808b13f2 0x192c00881890d22 0x153c00f853b03e6) (w 0x22e2a3809d010a 0x4f2061c23b195d 0x20fc0d988791b76 0x28a406183dd0476))) (q (q (w 0xcb43248085090e 0x8ec42940c38cc6 0x4de16282c10186 0x160c3288c6b0231) (w 0x7c09b80851402 0x151c2a7809d0116 0x108456941198a76 0x22c09b8119015a)) (q (w 0x7c2a3854f013a 0x22c4a681f30a76 0x240208cc547013a 0x10b448541379a02) (w 0x21450081370136 0x274045811907ce 0x22e29d85470a9e 0x8dc11880730b81)))) (q (q (q (w 0x27636283608137 0x46627481b3137d 0xaa09bc3cf19ed 0x21e20c4c431092a) (w 0x23bc077418f810a 0x4b405d8129046e 0xb3415f81f903f6 0x1cc445f82b1088a)) (q (w 0x196402e873d0e96 0x17613f82db0cf2 0x2e1a05dc6c51191 0x1d9c369821f050e) (w 0x150404d40ef8a2e 0x1b7439a87b504d6 0xc7c04b80870d9e 0x1cc40a782dd10d2))) (q (q (w 0xf5416287450ffa 0x16fc3f787fb0c4a 0x22b444b89491966 0x19e432885df1052) (w 0x26e14488df084e 0xb740a6802300fd 0x5c4312813f0286 0xb1457d8cb3019e)) (q (w 0x1fec38987451bb2 0x19443f787fd15ce 0x11bc34a87f90f3e 0x2b12011c679084e) (w 0x80a03fc6550582 0x18fc54f412988c2 0x7c6f08880825b 0x64a0a6c6510caa)))))) (q (q (q (q (q (w 0x142c16682a50256 0x9fc00f810705aa 0xe5c35686c68257 0x291c64d82bb012a) (w 0x4ac1ab89431636 0x19b4434853b04ea 0x534414817b00fe 0x1fbc3a287370cfe)) (q (w 0x1fe43cf87f512ba 0x7c32f8475124a 0x21a41a0895280ff 0x120c0858e1715da) (w 0x2a9c6048399016e 0x237c1ed864d01c2 0x220403f84210846 0x1fe00f865f1bc2))) (q (q (w 0x6d43d180d70d55 0x15c3e58067086a 0x4ae03382750ac6 0x6d402d82ff0429) (w 0x237a0a7c067086a 0x37410884230272 0x10d40a7853b0cda 0xdb209cc14d00ce)) (q (w 0xf6c326832f0806 0x2574336842311be 0x194c29d88630fea 0x48407a88f70ab6) (w 0x53e03384350422 0x2bd20c9c49b003d 0x39c25c8115076a 0x218419e85d90912)))) (q (q (q (w 0x73621683db0aa2 0x299c1b78641014d 0xf2c2ae8d6d1452 0x19244608437065a) (w 0x79635f801e83a7 0x7e61c083850a09 0x1f144fc8601119d 0x7ee0db8197008e)) (q (w 0x5fc41786010efd 0x11c32581b703f6 0xdc41b7417f8abe 0x5c40a141fb8c92) (w 0x11f42864203819e 0x32e2108c64d1686 0x1c44f2421d8792 0x21820a1c13f0286))) (q (q (w 0x127420c422388ae 0x7a081c6670206 0x54406c4225892e 0x5462b6881a81b3) (w 0x2dea059c5610165 0xa24526422d80de 0x93e3258bea8467 0x1f820cdc28f0335)) (q (w 0x1934416425381c6 0x9b62ae8d3c84d7 0x29a2143c64d1685 0x157c269427784ee) (w 0x4e0228012853b 0x21fa152c43d0f2d 0x9d449342bb887a 0xafe0db88ce857b))))) (q (q (q (q (w 0xcf2163c0850d21 0x192c19a42c98a8e 0x546326815085a3 0x27aa169c6511565) (w 0x193440a42d78ca6 0x646142819085b3 0x10fa045c9950115 0x10b405b4285858a)) (q (w 0xb7e33c869e816f 0x2092185c6390685 0xba407f430f8042 0xc4e32b8a3281ff) (w 0xd6207dc43d01f5 0x152c195431d8a96 0x86e26f821a864f 0x2ea184c3091099))) (q (q (w 0x194c6fc40bb8f66 0x80e23882028657 0x27820b6c42902d9 0x195c1ad43318a9e) (w 0xcfe2a7893e866b 0x374a1a1c26512c1 0x194438b42a7854e 0xd5e26c88a286a7)) (q (w 0x110a1acc43b0f6d 0xa3c577435b8cfa 0x2a62f180a8851f 0x156203cc62100f1) (w 0x10b44ab4363976e 0xd9e330801e86cb 0x7a1b6c65f003d 0x1a3400f436f8d16)))) (q (q (q (w 0xdce2e6801e86e3 0x7a1bec6a9003d 0x1ac400f43858d82 0xe36357801e8713) (w 0x7a1c7c4e5003d 0xba400f43918ba2 0xe662eb801e85d3 0x7a1cec4a5003d)) (q (w 0xbbc00f43a38942 0xbae175801e85df 0x7a176c2ed003d 0x1b0c00f43a58ba6) (w 0xece24f801e875b 0x7a1ddc6b9003d 0x1adc00f43d58d6a 0xf76359801e87af))) (q (q (w 0x176a00fc6bd003d 0x1a6c02543e58d36 0xfae34d84a68097 0xbca1f8c69b0d1d) (w 0x1a6c25442f38d36 0x10064488d1487e7 0x2244032821d0119 0x2362b183cb012a)) (q (w 0xfaa202c2db1089 0xf6c4b843eb82c2 0x103622f82288813 0xfd220bc5510bd9) (w 0x1b4a1fac48901ce 0x2a143ba814b01d2 0x24c458281f9077e 0x164c1328cff064e))))))) (q (q (q (q (q (q (w 0x2d6c4ce87dd0ffa 0x13c3f2877d0fbe 0x109c33987e90e56 0x6a42a682c50ca2) (w 0xdb40c9836481d3 0xd962a88e2c8297 0x22a410f86cd045d 0x1ff416e875f1bda)) (q (w 0x218210fc2db0e8a 0x19c2117c25d07d6 0x13b40cc42dd881e 0xd54017835c8333) (w 0x14602887de805f 0x14aa1aac65105b9 0xdc41b7835d94ce 0x213a1f5c3730c76))) (q (q (w 0x183a106c8f7041a 0xd1451c40ed81da 0x16a40568663010a 0x3b41bd860f0c12) (w 0x2b630783cb0902 0x3b616082c31079 0xd160768d11107d 0x103e5cb82c5195d)) (q (w 0xd7a212c2c50015 0xb41afc3cb0aa2 0xffc3d583fd053e 0xb643c882b07f6) (w 0x1934420867f1382 0x20fc41e884f0512 0x117c076842510aa 0x15d42b985770b42)))) (q (q (q (w 0xfee1cf840f090a 0xffe1b382e907ad 0x9c419c84c90829 0x6fc0f685470a46) (w 0x191c5fb84d7010a 0x103e325828905a2 0xbd41e8804b0c1d 0x214283887b05ca)) (q (w 0xffc3338647081e 0x1a5c32587ef1256 0x164420867f1c2e 0x3b441f86c50512) (w 0x160c22f8855107a 0x113c228844d06f6 0x3512076c42507f6 0xbd62a682290fbe))) (q (q (w 0x63a1fdca651395 0x19e46b2418f8c96 0x3dc15c440f8ca2 0x5845b784848857) (w 0x5860c1802b089a 0x16141238603087a 0x3ea219c6c5073e 0x10fe362808f02c6)) (q (w 0x1f4a220c43d01d9 0xf6c307844397ea 0x12142b980e10c9a 0xf2c015844d16fa) (w 0x60c362839f0882 0xaec219843f0b56 0x3b600580ed0582 0x10ce1b8836f1935))))) (q (q (q (q (w 0x10fe42a8dab109d 0x110613a86c51a29 0x11042fe84c50421 0x9d436283db035e) (w 0xdec24280ed0ae6 0x6dc2d44211873e 0x3b41cf82110883 0x11261c883ba8423)) (q (w 0xba41838899097e 0x5f459a444f8d8a 0x3fc13a86c5060e 0x2c32108c21101da) (w 0xdcc1ae44538cf2 0x5160f283eb028a 0xd7642a82c3110d 0x158c1e586c512ed))) (q (q (w 0xbb4175809488ab 0x118622a80ec85d7 0x11f440382c3195d 0x11ae22680fa88c7) (w 0x3104325834d0a25 0x23c4242844d0056 0x854107805708c6 0x110410782550b52)) (q (w 0x17c42b985f50be6 0x3b410884610bde 0xfc44340ed873e 0x311c015434d90de) (w 0x301458744418842 0x118601f8547069a 0x1614242825708d5 0xe7c2fa85f107ce)))) (q (q (q (w 0x5c18a840a88c7 0x384199800f0032 0x118c023847d0872 0xe7c2d4864b0be2) (w 0x74c2d443338ae6 0xa6a231c573073e 0x192c07283770366 0x34e4230800a8537)) (q (w 0x23c432981f10882 0x117c2278391071e 0x17bc2d680ed0b06 0xe7c2d485f30bea) (w 0xd32220c5f10ae6 0x95c12a8d39056a 0x1bda230c5ad0096 0x2cec23080850aca))) (q (q (w 0x7dc41f44618c96 0x21544208da71602 0x11042308421084e 0x160c22f829f017a) (w 0x16a432585ad01da 0x1214228844d008e 0x17c42b9833308c6 0x561468015073e)) (q (w 0x20f42b285471a4d 0x15920fbc42710aa 0x2cec2308101069a 0x15cc2d6858303ee) (w 0xe441c688988203 0x6dc28486f70202 0x192c076845f002a 0x121422880470b52)))))) (q (q (q (q (q (w 0x15cc2fa833308c6 0x110200ac39f0be2 0x121400a829b001a 0xe7c2d4833308c6) (w 0x12c16341018ae6 0x121400a829b0c96 0xe7c2d4833308c6 0x29c200ac1010ae6)) (q (w 0x349c44381f78512 0x34e4005803f0a8e 0x5412b82550b9e 0x16b407685830202) (w 0x562b9839f0b52 0x6400b83150469 0x10e4070864d001e 0x159420d410188fa))) (q (q (w 0xc545338101086e 0x11f400c800f002e 0x1142954235873e 0xc5c11a85570b52) (w 0x3c5338019002e 0x3e23e8015073e 0x193400a82890059 0x6600785750aee)) (q (w 0x1a2016c1eb0159 0x6641fe835f06b2 0xac0168a1b001a 0xf2c1598455086e) (w 0x541cf85510a62 0x15dc326847d0d8a 0x159400c800f0aea 0x540428934801f)))) (q (q (q (w 0x3c1cf891f0aa2 0x19340708442801f 0x16ac2428adf07b6 0x10f40158161089a) (w 0x661e586c50306 0x1a94016cc990755 0x349c47b889d110e 0x21ec185829f033e)) (q (w 0x102c1a78341016a 0x16ac18381d30c9a 0x1b1421b83cb0a06 0x199c0f740698a76) (w 0xde4323819d04a2 0x1a414b80db052a 0x140c2d583070c1e 0x193422a83cb0d8a))) (q (q (w 0x15d42bc8437065e 0x12fc2d480770aee 0x6400780ed0b06 0xcbc0e9839f002a) (w 0xa2455e4019886e 0x1a445f888680d3 0x36a43d4873707b6 0x2c69388f7113a)) (q (w 0x1b1412c83bb037e 0xb46d440ad8c9a 0x23dc437889d110e 0x2b4175887b1a4e) (w 0x16a42bb85750af2 0x6142ff853b0b06 0x3b41cf84bf11e2 0x74c00a8455001e))))) (q (q (q (q (w 0x64c1ed8018801f 0x1b14007802b0016 0x10dc00a84550796 0x1b1411c860e801f) (w 0x5400784370796 0x23c40c48484801f 0x3c2ae860f04e2 0x54362839f0796)) (q (w 0x12fc22488f08033 0x6448f402d8d8a 0xb200cc39f001e 0xdb450e402d85ee) (w 0xdb41ee40ad8326 0xba408240ed8326 0x107c21e83bb02be 0x299c0c9836d082a))) (q (q (w 0xbbc1ea4017802e 0x390c337410586ce 0xeec1d985aa82bf 0xdc41b7801682c3) (w 0x8e430640178c7a 0x67627980ba8333 0xd3412a825703ed 0x22720f5c5ad0096)) (q (w 0x1f6c3d28855004e 0x31bc44381bf038a 0x183412d85ab1492 0x1cac491817303d6) (w 0xc843ee87e90fbe 0x2604339858b0b3a 0x194c45c883519ce 0x7ae43781a90a7e)))) (q (q (q (w 0xd342d585ad1629 0x62415d8503179e 0x108421388550306 0x117c36282bd03d6) (w 0x6261e5819d0032 0xe44306824b0775 0x109c42a819301f6 0x1d5a0f5c1e50796)) (q (w 0x21542b8843d0672 0x37dc3df80cf0b8a 0x7140e487a50d9a 0xfdc01d8c6f0b3a) (w 0x96c43781a919ce 0x177c303860d0ac6 0xf2c26c88b9106a 0x26743ee892b03ca))) (q (q (w 0x19cc3ef892302e6 0x7ac0ce86530a7e 0x71622f80190312 0xd32017caeb005d) (w 0xbc2b185f7089e 0x16b42b883390862 0x19cc3ee892b038a 0x13cc00c818903d6)) (q (w 0xf2c0ce853f0ca6 0xbe1f3891d07ce 0x641e584370331 0xd342d681898d8a) (w 0x25ec0344199833a 0x6245e7857d0af6 0xf6c23f847d0332 0x2154212802f11ca)))))))) (q (q (q (q (q (q (q (w 0x16ac544834c8313 0xf2c21e85030576 0x6740c486c50032 0x66600c82bc8313) (w 0x8ba0cec1af1b91 0x71621682d91216 0xa20e4ca0702f1 0x192c13e411b8236)) (q (w 0x23dc042853b0bbe 0x150c2a7886f0a92 0x198c1038d7883d7 0xf8c0dc831483df) (w 0x1cdc06f41b98c5e 0x23940738ae90fba 0x19540df81ef0bb2 0x2140ed81b9067a))) (q (q (w 0x221c08d88550586 0xc9447240df83c2 0x215406f842d0862 0x7ac45c88350236) (w 0x21bc0f0888711ee 0x21bc2b0872c81bf 0x37e47b80df010a 0x108c4cb898f1625)) (q (w 0x10f44ba87c68237 0x3141bd84850236 0x100c18c85a70602 0x7c405985130a1e) (w 0x92446d81791882 0x192c15f81b712f2 0x2406c85610bbe 0x46e0f5866c81b3)))) (q (q (q (w 0x5e617483ad060d 0x6e61c7838507a9 0xf54183839904f5 0xba45f341e18372) (w 0x7c6210832e83df 0x16920fbc19307ad 0x1b4400242078032 0x64402784fb08d2)) (q (w 0x1f7439b81a914c2 0x163f4872b0dce 0x1332027c28d16b9 0x1dc01983a10822) (w 0x75c04a83cd0d76 0x3e406c88db04d2 0x60c03387c70ed2 0x13a019c011087a))) (q (q (w 0x366325864316ee 0xe3c17583eb0371 0xf3c30640f986e6 0xa0438382a88323) (w 0x1b520ebc75b0ec2 0xcec291862309c2 0x1cac05c801d03ae 0x1f743f487371256)) (q (w 0x151c16081cb0cea 0x2e61b783d6803b 0x75e0c186c50055 0x8d6336845f0cb9) (w 0x8e61e5838f0c1d 0x7940f9853b014a 0x2c9406a88f4814b 0x108c6a840d5959a))))) (q (q (q (q (w 0x94617782b68497 0x95e0da81af0f45 0xcc212cc96b0865 0x369a13dc8f515a2) (w 0x237c12987a3085a 0x25c1398023033a 0xb1429d8869063e 0x25a42448ad3081e)) (q (w 0x19fc0b8842908ea 0x25744eb88810512 0x9f644b8aab0fea 0x55c59a8df504ad) (w 0x8cc29c8275060e 0x22a140c2890572 0xb146a68b250592 0xeec12a828110d2))) (q (q (w 0xd9c31d836f025a 0x220413e83ff05d2 0x1fd4244895d13ae 0x11d40b88aab12d2) (w 0x22e44b867f0852 0x151c052838f02c1 0x2b4463f40a59672 0xeec2d6838f11ea)) (q (w 0x23c40bc825b0326 0xd9c1748bf703d2 0xa7c23f80e482c3 0x7b41f684d1001a) (w 0x14e41e488f102de 0x18ac1b7843304aa 0x2fdc14483ff0776 0x5840c9836705d2)))) (q (q (q (w 0x19fc08381f3014a 0x586174808b112e 0x2b4427588330775 0x236c13a83b311ea) (w 0x774478817904b6 0x2fdc0b088690466 0x225c33f82e906ce 0x9d446241618116)) (q (w 0x1e4c0ae88f50b06 0x225c33687df126e 0xb9a0b7c8690ca2 0xa1a0f6c0ff09d6) (w 0x10dc0ce83db001e 0x13ac13a809b118a 0x5bc29d81ed0466 0x22040b0808b10d2))) (q (q (w 0x5be2a383608137 0x122430685ad06a5 0x10dc36b84cb05fe 0x160c568816f0796) (w 0x16fc209845f11be 0x194404d82c5158e 0x22c44b867f02c2 0x23ac06a409b9102)) (q (w 0xba443d8651066e 0xd2a06ac2c505aa 0x22620b0c8f515a2 0x79c0b081e30b56) (w 0x35415b8df50f46 0xa2444b867f058a 0xf6c08181f10cce 0x22c440842711be)))))) (q (q (q (q (q (w 0x23d206ac09b0842 0xc14384950b8e 0x2440ec8337079a 0xf6c06a8869063e) (w 0x108421388df0cce 0x22c44082890136 0x10dc2b684068137 0xe44109808c81ab)) (q (w 0x87406a88df041a 0x15cc1038e171936 0xf2c22a8563057a 0xbaa046c275020e) (w 0x83c12a88990096 0x15cc3e581af00ca 0x11542b182bd011a 0x2ec13a809b0116))) (q (q (w 0x4c4056408d8116 0x1d143fe833d11be 0x245c3f784270e6e 0x2b440b087930826) (w 0x19fc434808d11ea 0x9fc16186550116 0x3b2046c8970136 0x237c21b819304b2)) (q (w 0xfc01b84670b5a 0x9ec45688290176 0x22c04d808d112e 0x1954214817a8117) (w 0x5044f4408d8586 0xcd40838ad1041a 0x23d4161867f05b6 0x22c04686c5075a)))) (q (q (q (w 0x38c41c288f4811b 0x225a04dc47515a6 0x24dc04d408d811a 0x2ce4434409b8fbe) (w 0xe1417480d58466 0x19c433a8d090ca6 0x10a404688810116 0x26e214808b0136)) (q (w 0xba447a81f50465 0xb1413e8869070a 0x234440808b0136 0x244434409b8852) (w 0x2cec22982c509d6 0x1944362808d1102 0x3b6045809b075a 0xc162823310d1))) (q (q (w 0x234440866d0cde 0x257417c865111ea 0x1b14568815d0fea 0xe045809b075a) (w 0xbe400184eb01a9 0x26c362808d1102 0x165c07640038116 0xc46f842708f2)) (q (w 0x22c04d86c511ea 0x16b401f838e8007 0x2360c983ba8117 0x26e26880190c19) (w 0x356085827906c9 0x3843f188d10871 0x24dc34a847911be 0x213c0a689650fbe))))) (q (q (q (q (w 0x292076c67f0006 0x6e421980ed00fe 0xdcc04580d505d6 0x213c1c288970216) (w 0xecc12340a58006 0x213a06ac3850776 0x1612076c00303de 0x213c1c2889700fe)) (q (w 0x29443482750006 0x225a081c0ed1102 0xc427807f80fe 0x10f40184131870a) (w 0xbac09883d10063 0x29443482750206 0x213c1c280ed1102 0xc443440a58006))) (q (q (w 0x220413c83d10582 0xc61c282e905d6 0x220414483670855 0x16b41c78869007e) (w 0x161406a824704ea 0xe1403f40318062 0xc42780a50062 0x220402e89648063)) (q (w 0x1fec3fa895d17ce 0x213c456882914fe 0x3ea02ec8690006 0xc444b805d093a) (w 0x213c13882750b56 0x22203fc3010006 0x4ac02e40898876 0x213c03f8585112e)))) (q (q (q (w 0x213a02ec0310006 0x29ba03fc0030256 0x10d444084670aa2 0xb7c24485ad023e) (w 0x2aac3f787fd156a 0xc4001884f029a 0x1fc434805d05aa 0x119c05d405d912e)) (q (w 0x54c02e88970062 0x21a2018c003109e 0xc42780310256 0xc3f5884e8063) (w 0xcc4302886880bb 0x2b4444b805d1102 0x213c0c1803111ea 0x95c019405d8006))) (q (q (w 0xc406e80d70f46 0x213c02e80e111be 0x53411588690006 0xc427803111ea) (w 0xc44c188f480ff 0x17407088df08f2 0x220202ec003109e 0x1743ef807f0576)) (q (w 0xa202ec003109e 0x2c4c59c88690272 0xc447a84230cda 0xc427814d00ba) (w 0x25f407a89b480ff 0x21a4033814f0806 0xf6c440832f0456 0x1934070843b023e))))))) (q (q (q (q (q (q (w 0x213c0a6807f11be 0x2bc01888f50006 0x23dc01888f500ba 0xc611283fe8007) (w 0x61a02ec2eb07ad 0xeb411c407f8aea 0xdbc1268a4c814b 0xecc07d40af8c7e)) (q (w 0x105c00c88cc81af 0x132a076c3cb0aa2 0x64c1ff40fb8032 0xeb447881dd025a) (w 0xe5c07c410385d2 0x3e61c2855106ca 0x4ae0d484791021 0x40206bc08f01ad))) (q (q (w 0x185471a410188fe 0x4e62a885308263 0x5061b381dd04a1 0x1e1423c861707f5) (w 0x163c0af414d884e 0x3ec462414f8a92 0x60446a40fb8796 0x3ee21080fa82a7)) (q (w 0x64c0a580bf099d 0xbac0c98152817f 0xdbc08088aa82a7 0x782080c0e10872) (w 0x2f120b0c37305d6 0x11fc23e803f074a 0x5be1dd84cf0b5a 0xf520a9c3ad02a5)))) (q (q (q (w 0x6061b9836f074a 0x29441c480ed0021 0x2a7439c843d054a 0x11c23c82291022) (w 0xbac0d4859b075a 0x224160854d05aa 0x3e20c3c00305d6 0x81c26a842119ce)) (q (w 0x22c2d583d10c1a 0x61c420833110a6 0xeb417682eb030a 0x61e00182c10b36) (w 0x204400880d70b55 0xeb40238479060e 0x60c00181a90582 0xeb40c9816e81af))) (q (q (w 0x3520eec4390306 0x268c0ee81e18116 0xb0432a80d707ce 0x22c04640d78006) (w 0xb0423c881110a6 0xecc1d441dd8352 0x1d20f6c3ad0776 0x6040dc8caf0c7a)) (q (w 0x130c30689d106e6 0x16ac32681ed0982 0x22c1dd83b3044a 0x77442589a310a6) (w 0xb040d4818701ae 0xc2cd8655075a 0x8945e740758016 0x10f446184cf0786))))) (q (q (q (q (w 0xa9206bc183075a 0x1d442a83ad0326 0x62411e418785d6 0x12140c982ce8373) (w 0x60c21e80d71216 0xc53e818110aa 0x61c03a886f0582 0x2240b040d7875a)) (q (w 0xeb453e80d70202 0x60c001886f0582 0x2402044c07510aa 0x21540c3808903c2) (w 0x82a03ac07510de 0x22da044c11d0c2a 0x1374038807313ca 0x82c397862309b6))) (q (q (w 0x10f40a9888504ca 0x21cc602881310ea 0x166c03a82d505d2 0x232039c0030352) (w 0x1f342f4808d8b5a 0x166c1d682651496 0x17e40eb40d78a9a 0x161412380d50766)) (q (w 0x1f4a06ac885087a 0x91c055801101c2 0xae412480f7012a 0xd9c183828917ee) (w 0xc03980d701aa 0x2c0c18075075a 0x19fc0468c7e80e7 0x166c1d682651082)))) (q (q (q (w 0x19a2046c2e90a9a 0x56c4e040ab8842 0xecc1dd838f0bf2 0x3561d683070b56) (w 0x130423c82871095 0x78c1dd863d1382 0xb41c8810503d2 0x210433f80d511e2)) (q (w 0xba4046885317ee 0x1cc41e883f06ce 0xb603a83ad0006 0xb442a81ef110d) (w 0x108419b402d80ea 0xe6401f888480e7 0x5ba03ac5ad0722 0x2f12046c011086e))) (q (q (w 0xcda06ac3950796 0x4ac0e340d78862 0x2464174881710e6 0x6a41628d230fea) (w 0x19dc04440f78b36 0xc742d680f707aa 0x348c4e887cf06e6 0xb140d4859b075a)) (q (w 0x10dc20688ec8113 0x195433987df0022 0x3de2a682c5110a 0xf441c785ab0135) (w 0x64c0398ce701ee 0xba417682eb030a 0x224162859b075a 0x23c404688848137)))))) (q (q (q (q (q (w 0x26c0c983bb00ea 0x2360018089075a 0xe3c6738421130d 0xeec03a88f1011a) (w 0xb142cd83ad0326 0x1d6001809b0112 0x109c471847f0101 0x2b2046cbc50842)) (q (w 0x339c0088bf70a5a 0x224162859b011a 0x18ac04d83bb06ce 0xeb41ff836f06e2) (w 0x108406a802a811b 0xe3c4788ce70156 0xdc41b7808d0722 0x1d40c983bb07fe))) (q (q (w 0xeb416280890136 0x1d6001859b005a 0x22629d853f0149 0x239203ac0750015) (w 0x6ac06880e70296 0x248c4ce84690556 0x19cc3ee87df0e6e 0x227404b807304fe)) (q (w 0x22e41d682d505d6 0x1ce32a82c50a9a 0xef2040c4210101 0xdc45e7808d8862) (w 0x6041cc83d711e2 0xeec2d6834d06e6 0x21bc1d6888700e6 0x20423f88e480e7)))) (q (q (q (w 0x232040cbcf084e 0x164c00d839911e2 0xeec43781a9058a 0xdbc0408bcf05d2) (w 0x1cc1ff862b06e2 0xb403a81930006 0xf2448a4097875a 0x25c48081890722)) (q (w 0xeec1b8836f179e 0x64c03982e907fe 0xeb4001802d00ea 0x1ce1c88454805b) (w 0x1d621b847f017d 0x179c2d6801707b9 0xed434c87f70efa 0x23b41de802b08be))) (q (q (w 0xeb42a4843106da 0x166c0c982eb030a 0x81c15e40178006 0x5c03783d109a2) (w 0xeb417581850326 0x8d44924017805a 0x1f3c309893712ba 0x16b451f8c7f0f9a)) (q (w 0x96c46d83b30776 0x5c01683ad060e 0x25e001858f0a92 0x24ac20a83390ae1) (w 0x1c3c52287ef0842 0xdb41eb863d0cee 0xeec2d683990ca6 0xc04b88f10326))))) (q (q (q (q (w 0x226204bc017075a 0x25c037827500e6 0x1ba00bc017005a 0xdb40fb40738112) (w 0x1ce2a480728113 0xeb4175819301ad 0x26e1d683ae812f 0x1e9c0d281ad00f1)) (q (w 0x164c3ee801b1256 0x1cc26c806f0ce6 0x23c417f83990722 0xdfc03a88e5011a) (w 0xdc41b78bcf0102 0xf5c1dd862b0cee 0x227413f836d0326 0x25c04d88550586))) (q (q (w 0x20d41d688870caa 0xc01680171172 0xeec05783fe802f 0x5e413a88db0766) (w 0xb400b82e90206 0x15241164017875a 0x1234458402d8006 0x80413081d50f0e)) (q (w 0x1c8c3768053040a 0x2c1400386cd0f4a 0x24c3f4872b13a2 0xc6c5c987e70f3e) (w 0x11c41fb81730276 0x19d43ef8923133a 0xf62003c4230a9a 0x1e7c5e48b910106)))) (q (q (q (w 0x1f9c3738923133a 0x5c433a87e90fbe 0x33c36f831b08e2 0x14e2a684290352) (w 0x2372039c31b05e1 0x6fc15840758676 0x10a40b681128103 0x23627383928107)) (q (w 0x1e0a04bc39d07ad 0xfea04dc53f0ca6 0x27c25940a58846 0x1bb43c680550926) (w 0x166c23a83fa813f 0x2be0b28b788157 0x1d3c38e82c300e9 0xc3c0638751022e))) (q (q (w 0x282c05782830646 0x1e7c3be84fd08e6 0x24ac3738923133a 0x1f9c3f281a5035a) (w 0x26c3ee87e90fbe 0x164c21481711626 0x1d632984d90a92 0xdbc1bc836d0931)) (q (w 0x13c40da82990b52 0x1f2c1c88609072e 0xe142b1805703be 0x2be033800904ea) (w 0xcac46d81bf04d1 0xf541eb85ad073a 0x7cc0d0800309b2 0x5ac25b40bf86da))))))))) (q (q (q (q (q (q (q (q (w 0x2a43b084890dba 0x16b419c833b003e 0x14f426c832b0a46 0xc146e2401f8ca6) (w 0x7c0df826911b6 0x19c00b8003017e 0x7e1b681f30342 0x22c4246833b1341)) (q (w 0x24c366875b0db2 0x1e7c0e781730636 0x221c495892305e2 0x6940d688351172) (w 0x2ac3ee87df0fce 0x11c42118b130136 0x194c29e859309b2 0xcbc1888c088153))) (q (q (w 0x38459980f50806 0x218c4bd88e512fa 0x26c3d684210fea 0x2a42c980671942) (w 0x39c04040bf8012 0x224c091826904fe 0x21f416a82fd05f6 0x298c13440818012)) (q (w 0xdf420a83010672 0x282c040801f0c7a 0x1eb43be879f039e 0x1fdc3fc87371256) (w 0x218c1b687ef0fea 0x2394410887d08ea 0x164c03384d9008e 0x2405486530a7a)))) (q (q (q (w 0x2bc0d080bf033e 0x5c210800303e6 0x100c1978310803f 0x38459982911b2e) (w 0x67c210801f0c9a 0x7cc05781a1017e 0xa4200fc003002e 0x1f7c472899d185a)) (q (w 0x67c00f8b130156 0x14f432980a9017e 0x2405781a10b26 0xc26c801703e6) (w 0xbac2d58190803f 0x11d41d8408185da 0x7e00f800a8153 0x2be16081a913a1))) (q (q (w 0xdbc30683c5179d 0xe8c1ce83d50b56 0x166c04083bb06da 0xe1404580af0b06) (w 0x221c05488728103 0x206040811f0117 0x166c23a8c331769 0x7c04089010153)) (q (w 0x221a040c0170006 0x1fd443180af823e 0x36a44e887ad0582 0x2042c9801f0352) (w 0x3ba00fc0170006 0x50c54a806d0436 0x80c067831b004e 0x1d144ae817108e2))))) (q (q (q (q (w 0x248c3f487130fba 0x1b3404f40818fbe 0xc8450c809e817f 0x33c4cb8027022e) (w 0x282204fc17108e2 0x35623880cf02e6 0xd441a48c29022d 0x18441c881df009a)) (q (w 0x318206bc5630c12 0x7640d78c271b72 0x158c665892b0192 0x19341b683db0fde) (w 0x11d42108d9b0d32 0x20f442a859b0156 0x3be329853f09b2 0x1c400d81a50101))) (q (q (w 0x33c101809f07f2 0x1fa438986e708e2 0x1f9c3cf87df1246 0x19cc3ee8737175a) (w 0xb0c32984290a7e 0x45c0278d528103 0x158c10a804d00be 0x5c400d819f009f)) (q (w 0x1fa437382750156 0x194c29f82c30ce6 0xf7c65f405f8852 0x17c2c1804f01ae) (w 0x1b9c040897b008e 0xa8416186730fd2 0x9d445c883502e2 0x3bc21480ab10de)))) (q (q (q (w 0x17e1c286530a7e 0x16b4509892d1221 0x14fc59a8401033e 0x2c413b85830ca6) (w 0x5041838157012a 0xba41448bf70572 0x20613a838506ce 0x204443805f1139)) (q (w 0x3bc21480ab10de 0x29202fc6530a7e 0x22e403a408188de 0x1aa03ac83510aa) (w 0x5ac1ad82cb044e 0x73c29184590546 0x20fc19c867f04fe 0x6940ec841b1082))) (q (q (w 0x282c06280c901b6 0x1eb43be8ccb194a 0xf6c3a2892b0e26 0x210c405864d06da) (w 0x1fd43fb814f107a 0x10a46cd87ef0ff6 0x2ac43184750842 0x17c0d0859300ea)) (q (w 0x14fc00f84d9002e 0x1202fc6530006 0x884603400584fe 0xba414482b901ce) (w 0x354002808b06ce 0x6a44c0853f15fa 0x339c2c5859d0fba 0x1b9c5f887df1246)))))) (q (q (q (q (q (w 0x10a432982850fd2 0x22e444e82c502e2 0x17c054883510aa 0x1600b8003003e) (w 0xe3c00fc27501f1 0x236c0e4405f800a 0x7c437406b98ca 0x55425a401f871e)) (q (w 0x20c155814907de 0x20e21184f9011a 0x33c412182451a51 0x13fc06884dd0106) (w 0x282c2118c790a0a 0x137436640838b26 0x31c02a82830dda 0x1b9c52e8115019a))) (q (q (w 0x19d43ef899d0fd2 0x27e4338c3a80ab 0x1752052c2e90465 0xa2058c55b0212) (w 0x1ac092402981ba 0xa421a80670ab6 0x2fa035c0050053 0x5b408b81a5035a)) (q (w 0x33c0b980831722 0xb0c0b8842908e2 0x1b9c3ee87370caa 0x1f7c4ce89230fd2) (w 0x1f943be87e70f3e 0x39c12e408393ae 0x20d404188e500aa 0x1e7c23982c31172)))) (q (q (q (w 0x282c21481710fce 0x164c4eb87e50efa 0x1560528855110e 0x5340408655107d) (w 0xa1c57584828107 0x1da419e83db0746 0x15fc055842110c2 0x27a05fc55b0caa)) (q (w 0x2fc41f887d0852 0x1fe44ae879f0106 0x1ac02a88630fea 0xb400280a5002e) (w 0xc02f81a10b26 0xe741dd40558016 0xe1407c85ab05da 0x1ae002805f871e))) (q (q (w 0x1f7c4af40839202 0x28bc5258131110a 0x153400280e10876 0x20c001859b00aa) (w 0x27e03580110c9a 0x27c429842907d1 0x5c041800300aa 0xb04443406b80d6)) (q (w 0x6a408381ef000e 0x1e45c88350b26 0xb1406780510ce9 0x108c238800710aa) (w 0xc2a5859311ca 0x1e00b806b00aa 0x215421482c5139d 0xba45fb81ef037e))))) (q (q (q (q (w 0x1c1f38293110e 0x152c0d4800506e6 0x1ac02a82650006 0x20410b4007802e) (w 0x2e4c282823f00e2 0x1eb4118823706d6 0x1fec3fa83b70e62 0x11d44318a8d0686)) (q (w 0x9942a585930352 0x1402a806b000e 0x1822002c0170006 0xe8c1eb40078722) (w 0x1ca00bc36d06e2 0x331a028c46d0b3a 0x80419d82630042 0x360c0b987a480ab))) (q (q (w 0x140018471169a 0x280c09a83f480d7 0x1ff439b82db0d12 0x2063ee833d00e7) (w 0x1b9c491879f1b45 0x34243f487df0fce 0x33c0b884710846 0x10d414b8d928107)) (q (w 0x27e13a806700ae 0x2bf41e98963110d 0x1e6c03581c10ebe 0xfdc01d879d0196) (w 0x248c4ce805102e6 0x1f743ef8745169a 0x6a42a68d450d0a 0x2c44e88351172)))) (q (q (q (w 0x108c00286510006 0x1ae42a809f08e2 0x284417a80290015 0x1432880030846) (w 0x1bea04fc06b08e2 0x87c1dc83690642 0x9fc22282190ade 0x2d3416d875f1152)) (q (w 0x11c400286510006 0x20fc42087fd0e8a 0x27c405883d0122 0x1e7c573817316ca) (w 0x1fd43fc87fd0f02 0x29fc17a8a110fde 0xc035859b0cf2 0x11c421180050ca2))) (q (q (w 0x32a46fa8cbe80d7 0x221c144831f01fe 0x7cc2b180830586 0x21bc16280528107) (w 0x1403588b90106 0x1c4409740538006 0x4fc03680230782 0xc6c24787130406)) (q (w 0x25a44b382c30ff6 0x2b4c53f86e50f0a 0x33c029859b0cf2 0x108c238806b02e2) (w 0x15a011c0050006 0x19c09080f5197e 0x9d442a80e1085e 0x2272029c02311ca))))))) (q (q (q (q (q (q (w 0x292202bc00b0216 0x24ac3958b6b00aa 0x259416b87dd0fd2 0x14fc0d481cb0582) (w 0x22a02ac00310de 0xc01188e500c6 0x10bc05b840a80c7 0x239407083db04d6)) (q (w 0x1564bd885500aa 0x18c4728a2f110d 0x14c42a80550016 0x32fc02740538046) (w 0xb3407381270e36 0x1a1413f82db1406 0x1d1437388e5113a 0x24243ee87e90e6e))) (q (q (w 0x10a44bd80050586 0x37d2027c27502e2 0x158c0ce87bd01fe 0x2394443825304ea) (w 0x13e0298023009e 0x36a44dc859d0611 0x11945f8854d0076 0x1f9c373899d0f3e)) (q (w 0x14fc33687e90fbe 0x5c421480050ca2 0x15616280030352 0x1fa437382c50399) (w 0xc14287e70f3e 0x10a400281710ca2 0x13c472886f00aa 0x2592027c02300a6)))) (q (q (q (w 0x284c01440538a9a 0x212c2b18c87033e 0x12b202ac2750006 0x20fc16d8689088a) (w 0x3140648563033a 0xc6461886e11082 0x373427e8421033e 0x14fc5088a130086)) (q (w 0x11d4328859b09b2 0x1fbc3fe892b0e8a 0x1fd43d687fb0e26 0x9d4001800514fe) (w 0x8bc19e89dc80c7 0x14326842d0aca 0x18c0b480c900d7 0x1fd43d6859b00aa))) (q (q (w 0x156001800514fe 0x12244308ab910f9 0x10a44848a111876 0x1e7c3fa895d00aa) (w 0xc0028a7f0ff2 0x259408f887c80ab 0x18e4258d2b10ca 0x1022036c0a90015)) (q (w 0x2f4c21084d70aa2 0x1b4005854d05c2 0x1ff4328867900c6 0x29fc3fa895d0fde) (w 0x18e02a8003000a 0x284461d886710c9 0x1540318429050a 0x1fd43fc895d0f3e))))) (q (q (q (q (w 0xc011804f14fe 0x2404011c0050ca2 0x251c5178884809f 0x166c00881a10152) (w 0x13c00286790006 0x2aa02ac023005a 0x13c02a88530852 0xc3288023005a)) (q (w 0x66411e4023800a 0x8c42a80030372 0x16b435384ca809f 0xf2c22a802f0862) (w 0xb6c57487dd0ffa 0x1a1436286510586 0xbe001853f000a 0x67c087870b1425))) (q (q (w 0x59c59a80e7009a 0xc1c04789b1134a 0x158c07f85831132 0x9d40678427057a) (w 0xc01788870d8a 0xbe011804f113a 0x173c268816305e5 0xaf455c8307002a)) (q (w 0x1b141e582b308aa 0x14017801584ea 0x2b2c474402f8046 0xaf40078e170ae6) (w 0x2394007c02308aa 0x1e92017c02f12f6 0x1a140d180270eda 0x136400d859d113a)))) (q (q (q (w 0x1f740d488b9106a 0xec2138b5b1246 0x194457487df133a 0x15340278425000a) (w 0x6e017886f0006 0x6e00d80230175 0x16b4306858313a1 0x9e00181a9007e)) (q (w 0x66c0f1812d00d1 0x221c17283db050e 0x5f447885ab004e 0x1b141e584370dae) (w 0x109443780030312 0x23944bd804f005e 0x239404e80230036 0x8c01781890036))) (q (q (w 0x115200dc9010006 0x161416a82df0b5a 0x271c3f787fd0ca2 0x6c002802304ea) (w 0x122407d40278006 0x542d682ad0d3a 0x1ff4328867908aa 0x1b1413a89c70fde)) (q (w 0x2104001801b000a 0x2a013c023004e 0x1a742d680ed1382 0x8f4015845f0912) (w 0x194433c843d0796 0x271c3f787fd0306 0x1401180270d8a 0x12015c0030036)))))) (q (q (q (q (q (w 0xac41e81a9087e 0x8c05d8003004e 0x284400a8424804f 0x9c01184271b9e) (w 0x271c3fa895d0ca2 0xae001801b000a 0x3c21280490175 0xc01580470c9a)) (q (w 0x1b14013801b000a 0x28bc429400f8046 0x111c44284d9058a 0xc2cd894717a6) (w 0x1400881a10cf2 0x3e007801b005a 0x1fc396825507c9 0x1fbc0ae401b926a))) (q (q (w 0xc00780050b26 0x6b4133876a8047 0x32d45b68929034a 0x1fbc3fe84d9179a) (w 0x19e400780030e1e 0x29ba013c0050cb2 0x2ad434f84890b5a 0x99c4e9402b8cf2)) (q (w 0x32d45e184fd035a 0x16d426c853d179a 0x1c3c3fa87ad0b26 0x1433c800f0006) (w 0x2e8403e8798805f 0x1ff44988b930ec6 0x1df450580510fba 0x26746e681290fca)))) (q (q (q (w 0x1944211866d0fbe 0x164c2ef802d000a 0x1a8a024c003001e 0x2d4c4ff82a3076e) (w 0x1eb449587fd0f9e 0x328412f82670f52 0xc2c989d1055e 0x3c00285df005a)) (q (w 0x6fc12d8268809b 0xb6c1378b89009f 0x194400185930d0a 0x3c2da85df005a) (w 0x1240e34055800a 0x12600181a9001e 0x16e42d88b671161 0x1df401d833f1416))) (q (q (w 0x1f944ce80510f3e 0x4a46a287df0fce 0xb432885930846 0x3c00180050bbe) (w 0x316c01086f08077 0x1dcc17182a68043 0xe041df876f011a 0x179c27e81a504ce)) (q (w 0x26c1ab81cf0bd2 0x19442c985b509b2 0x24ac39b85df005a 0x26743f486e70fba) (w 0xb4c3f2877d0fbe 0x14600780050006 0x81428281f90041 0x1f3c395899d064e))))) (q (q (q (q (w 0x3a470f87e90fbe 0x164c0e382c100a6 0x6a400285df005a 0x8600782650006) (w 0x13444e819f00a9 0x13645c88350052 0x15619e80731139 0x242416187dd078e)) (q (w 0x22e4437804d10aa 0xb43288003106a 0x136002800f0bbe 0x221c048800900e9) (w 0x3c001804d10de 0xf402089ac809b 0xb0402980490fd2 0xf600782650006))) (q (q (w 0x254411784570389 0xcf40238557085a 0x22e41f988870076 0x1346d6803d106a) (w 0x3c00280030bbe 0x374465f80328077 0x19c02d8605074e 0xf9c2ef8183087a)) (q (w 0x1432880548067 0x1443ee88550586 0x215416182d3084e 0x1400780030066) (w 0x21bc45c88350076 0xf60c189888067 0xb0c33783350101 0x1a1416d803d10aa)))) (q (q (q (w 0x21bc01988e5113a 0x142ef802d0ca2 0x1de2019c03b001e 0x33c40e8831b04ce) (w 0x2d4c27e85e90bce 0x24ac4ce877d034a 0x1f743ef87e50136 0xb42c982d3084e)) (q (w 0x1400785b50bbe 0x1da01ec00309b2 0x19414380b508fe 0x7640c28273079a) (w 0xf6c21b8667063e 0x215401e88e504a6 0x221c14480090122 0x2643780330076))) (q (q (w 0x20d445c8021015d 0x3a2010c0090076 0x26746378dcd0082 0x363c4d187df084e) (w 0x9940108855058a 0x164c01d80090352 0x177c01686510006 0x11a004c00f000a)) (q (w 0x19e43288d1f07e6 0x32d46df804e8043 0x1fd43d685df10a2 0x2433c800f0e1e) (w 0x266a019c003000a 0xcc2ad89b5035e 0x19c21e83a700b6 0xb400480210306)))))))) (q (q (q (q (w 0x3c2ef80030b26 0x2c2019c00b000a 0x164c599843b1bba 0x3c2ef802d0006) (w 0x2c32680e10012 0x243c41f40338066 0x108438787ef004e 0x2914213880b1086)) (q (w 0x19e43288003001e 0x2102013c0050012 0x244015883f05b6 0x109c3fe80270ab6) (w 0x1c3c52287ef0842 0x19e400786510006 0xba013c0050012 0x164c01680090042))) (q (q (w 0x1400785df0006 0x2cb443e402b804e 0x9c425802b0122 0x164c01680090cf2) (w 0x1400785df0006 0x2f6a013c0330016 0x123c3b086dd04ce 0x2e545b6833b0482)) (q (w 0x1ff461b8b530086 0x16d426c80231256 0xb432880030b26 0x2433c800f0bbe) (w 0x1da40644023800a 0x8c055842900d6 0x177c01686510006 0x9c0028009001e)))) (q (q (q (w 0xf9c01780088047 0x317c26b8cca8057 0x1ff404883db032a 0xc2c9870f0fde) (w 0x3c2ef802d0ca2 0x193400280090cf2 0xcc01380230056 0x3c0018a450842)) (q (w 0x1400486790ca2 0x1c840ff40238016 0x16e41df87750dde 0xe1c04c807109ba) (w 0x28d45e98bdb0e4e 0x164c52589470e5e 0x2433c85df005a 0x8c6d682650352))) (q (q (w 0x9e001800f000a 0x9c16284271345 0xc2c98021004f 0x177c01680050ca2) (w 0x860118009001e 0x36b411782230389 0xc00780050046 0x194401180270042)) (w 0xb84001800f000a 0xc32880090046 0x3800a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,990908476992716841),(1,228),(3,77380144848956862405927038),(5,1376296),(8,16107864176),(9,9445818462457472614502),(10,1085460427452498016),(11,140752186753150),(12,132507057758304),(13,8855504636050788048998),(14,2393579375477793147822497480220678),(15,1085436787751174184),(18,8052884171139448055770782187585554),(20,11342651494),(24,9445858986054938247264),(26,73753035317166962457616517),(27,31132976098837046600343558),(28,4612217500364532523028),(31,60480052191273),(34,132506789388390),(35,17181605972),(37,1076488965479981159),(43,92367299076151),(44,100615515463704),(46,9445859000900962615422),(47,16174268518),(48,1031448573777354916),(52,1126034062429536439),(55,16107511920),(60,487303126885849981736859885181125485707268),(61,55010737009965991981654070),(66,15369789542),(68,1153058956312035424),(72,12282306662),(73,12987016787981905887249),(74,11678236816),(75,9445859000898815254654),(80,131957302051013),(81,15369674900),(83,8449581680390569566304),(86,117111276945504),(89,125909249663145),(92,9445840980455139557502),(97,72846340952473028509745176),(108,127558718218364),(111,558508483046834216),(117,1085493419446018212),(120,487303957653347341565812738088995521708036),(126,309518863766161917454315962384),(133,56628808704041),(134,1153042465584447584),(140,127558718496931),(141,1693421637532000344),(143,1499289),(155,1153054011597586577),(156,9076883582632347353190),(158,75869098178331381450965140),(162,4888650044669473167813821923639392),(163,12986944727638819987479),(168,1067470223769706658),(172,72846340952448291511779424),(174,208915733127276),(175,4612217502564025598008),(185,1531274456747122707),(186,693275741697817789794676293649),(187,58492319653696599542671592703031435295),(189,4612217496515637633080),(190,10805829728),(191,8892362084402246918228),(192,1153050709974827110),(193,10805780576),(197,12544182333624451440660),(198,53839737680053527868115015603807658009),(199,1126025815018365030),(201,14966308960),(203,125905424031891),(204,132505983590496),(216,125908376952995),(221,1031441426414870677),(222,56496895906931820655242097581858947157),(225,572019281995685929),(233,132506520821856),(237,92919941062758),(242,141303418437728),(243,100616522457190),(244,100617059360870),(245,8322424937),(253,8892375604550803562701),(254,4686022496006085263448),(260,1878069769996509204),(264,8892398118148007264313),(274,122610244370528),(285,15369674905),(286,132505916350560),(293,4612235514763042005048),(295,125906363555973),(310,132506520756388),(327,7748489605218716289179136627228774),(333,8449595190635803066500),(334,1099010816002007209),(338,1153043560666374240),(345,132501956509792),(346,104465886920854),(349,12282175584),(351,125905893925017),(355,134155787608166),(360,1126035162142490787),(366,35666890761361409905721376),(372,12819292286),(373,12818972798),(385,8449581680389629862036),(390,7261360160768445546259188925120516),(392,108312768168068),(393,108203546837467972772372515),(399,100617260703888),(402,30226724541558284922068998),(404,127558516334694),(405,13208377724013984366630),(407,118761551708293),(411,1153043564894232672),(414,1630310),(417,563012083211010089),(418,100066833662009),(419,1108007568217915529),(422,819747499480563815),(426,38386973855494325548810272),(430,100065759690809),(433,56494725384531687110663900353500790804),(435,16577388670),(438,2023550),(439,16846250110),(440,16846119038),(441,16576921702),(442,15369732309),(443,120407396073604),(444,129203489095812),(449,9445818463007228166240),(450,17248952446),(455,132507191197798),(465,14967070846),(466,131407411134566),(470,17248010336),(477,1153052361390276734),(478,9445732883617581105248),(485,16174948448),(501,9261337509270549151846),(504,138004414546047),(505,141303351337057),(514,4686036006804967088183),(519,572025879132864600),(521,4612217502562951585848),(526,4612235519711247040600),(530,11274756121),(536,1777760),(539,14564368480),(542,14563876960),(549,124834135071056535090585620),(553,38388006990267040322519128),(554,132507124441184),(576,14832795745),(577,121510666272865),(579,1099010815599329485),(599,89464347826481709439066147),(613,9445732885817342951520),(615,9445732885817342558304),(618,9445723876418527690848),(641,1153040265822593120),(651,1783450743219552262),(656,954863187835650105),(661,9076870068534930620518),(680,16175145062),(681,15638241382),(683,16577388646),(685,15637749862),(690,2023526),(694,117111747002517),(725,16174686366),(729,14094388902452215595102),(741,1783483732595408962),(743,132507191599206),(750,15369289830),(757,911225422852347124974847655952),(765,572025879736934441),(780,8377244302933504330168505729482807),(866,17248952416),(873,14647012050793696116740),(877,89464680084048367610699781),(882,37783433354948290812608537),(883,3547417),(891,9224480056518695936147),(905,3547421),(909,117108324352147),(917,3547433),(923,3383607),(930,3383611),(938,3252549),(958,3481969),(960,3449173),(975,3514721),(981,117112149655684),(989,729666712316706840),(990,89070240825468),(1014,8707894651364685938852),(1022,3383679),(1041,134152700854420),(1051,1099008066819752038),(1053,1099008066820087910),(1059,1463728159052103746),(1071,118759537926246),(1073,208915598811233),(1094,824256598612508774),(1098,1153054011731779789),(1104,129757741752422),(1120,125908779966560),(1128,4612217500364532310072),(1129,1107986125325230224),(1144,11678261344),(1149,14094316844858378993726),(1155,1031424381501587558),(1158,1080963973174321206),(1169,3416405),(1173,3383655),(1178,130857454813286),(1179,3416445),(1181,6896623450106886094795237938077716),(1188,208915598581819),(1190,125908376404064),(1198,3449209),(1204,37783433305411993916342304),(1212,125905424138393),(1217,229256563925084),(1221,125908376952934),(1224,292185284589669533260483854356),(1225,35667149038294789903548436),(1231,732891937874158013240905596933),(1265,972874837633736840),(1271,1693418337587601464),(1275,7748657970505590600471017901482039),(1282,4612082381929344098329),(1291,206716709699640),(1297,75566940622994007532011682),(1302,14020088513050138386517),(1308,609136625364764877852272533606),(1309,1891573973084069947),(1312,125905424138373),(1325,583965419778721227991349012619957507399700),(1328,93696104717478324525719593),(1331,128657491853511),(1333,9003074083387744747622),(1343,208915733127265),(1351,572025878662807577),(1354,12544339963460102823956),(1355,102763306790159455309414420),(1373,1031441426012061798),(1377,125906363687014),(1379,572025878327525432),(1385,572025878663069752),(1386,4612217502563555778616),(1389,1031443076219289769),(1401,9003074083389556687011),(1405,4612082381928404574233),(1406,1860043274912604195),(1408,208915733127260),(1417,206715770167384),(1423,1693423286463430697),(1425,4612221997366486147092),(1426,206715098693673),(1428,125731532119097580047220756),(1458,1531274456747122755),(1470,1053962173263822902),(1473,12013568054),(1480,12544222869320035377172),(1508,84628054252205135909519377),(1515,14056927951404959334448),(1528,84628054252205136379322373),(1531,135252682399910),(1538,12214820918),(1569,125909316288644),(1599,37783433377478385121165360),(1620,127554691563665),(1623,1053962173263577112),(1630,125905893924997),(1645,122059079737491),(1664,1085497817693896828),(1668,1693423285389688857),(1679,37783433399995283477897301),(1683,572025879401398328),(1692,132506520461478),(1699,3791507838552988494352335045440649873563262996),(1702,4612235514762706485304),(1728,125905155538984),(1741,116558433886297),(1752,4686036006805034557488),(1753,954846694020915332),(1755,1080989815724458096),(1760,4686022496006085214270),(1767,1693418336782057497),(1772,572025878663045176),(1786,12752183443),(1795,131957302051037),(1797,206715770167352),(1798,1085493416090214536),(1802,4612235522460093259864),(1816,208915598811228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2395718 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x23ea002cca9063d 0x266fa8cdb05aa 0x155c0f485cf0271 0x212c161887c801f) (w 0x8e27980028043 0x241a013c59702b9 0x2272015c5530232 0x262c001402d8c32)) (q (w 0xbc0158002805f 0x191c1ef8aba8057 0xe3c0fd83eb0a56 0xdcc0428649008a) (w 0x8ec001402f8006 0xeb41b880308067 0xee1628a8e8063 0x253400180450186))) (q (q (w 0xc561800b0542 0x1063248002807b 0xa021c5610005 0x192c0014045865a) (w 0x1360db80028093 0xa027c55d0005 0x144c00140518366 0x1564bc800280a7)) (q (w 0x63202dc7ed0005 0x121c00140638046 0xd601a800280cb 0xa035ccbd0005) (w 0x3404001406d9276 0x1ce69c800280e3 0xa03ac3750005 0x2b6c00140779b02)))) (q (q (q (w 0x1fe579800280fb 0xa040c8950005 0x20ec00140839c1a 0x2362ee80028117) (w 0xa047c9070005 0x8c19240998aa6 0x27641b80028137 0xa04fcdb70005)) (q (w 0x29ac0014085810a 0x2a60dd8002814b 0xa055c0eb0005 0x253400140af849e) (w 0x2d60cb80028163 0xa05bc29d0005 0x18400140138026 0x2ee460800280c3))) (q (q (w 0xa05fc8a10005 0x6c400140c3857e 0x3261638002818f 0xa059c0b30005) (w 0xb4400140cb8706 0x28e0518002819b 0xa068c3030005 0x5fc00140d58232)) (q (w 0x3760de800281af 0xa074c1590005 0x29c00140eb83a6 0x3b61368002814f) (w 0xa077c29b0005 0x63c00140f59482 0x8e01180de81ef 0xa06cc0d90005))))) (q (q (q (q (w 0x26449a40039886 0xec42983430b5a 0x2c058808508ea 0x1c6a01ec03d0122) (w 0x116c1bb80b181e6 0x2c41bc40df815e 0x3dc06f83f10266 0x208c04380510f56)) (q (w 0xf407080af111a 0xf601582890082 0x3dc0a8836f0b4d 0x10405f80c90f56) (w 0x3f2017c289005e 0x57c16e817510c6 0x19f433d86e7126e 0x35343f487df0c26))) (q (q (w 0xb140b884290cea 0x11d414482b901ce 0x2fdc0f3802e810f 0x155c01e802f85d2) (w 0x4f437b403d8056 0x1c43de87ab01b6 0x11405f80d50192 0x155c2a880850082)) (q (w 0x6e04c801a815f 0x2be0578085017e 0xf40578557005d 0x160c693402b8056) (w 0x104029805b0a76 0xf630c87ee805f 0x26419e8a390139 0x6a020c565010a)))) (q (q (q (w 0x154401e401b810a 0x11c44983f314fe 0x3764015808510fa 0x20d404d403d8aca) (w 0xac47288871172 0x276014804080b7 0x296024804d0149 0xb604285510059)) (q (w 0xf402d809d10a9 0x1594016405b8092 0x221c4f787dd0036 0xac02d803d11ca) (w 0x294020402d8ca2 0x324188403d8092 0x374145828d00b7 0x28b404ec7f50f02))) (q (q (w 0x14c0158d9b0cf2 0x156c0248085009a 0xac1a2802106ba 0xfca057c03d0b06) (w 0x2c6023852101ae 0x1340ed805b00a5 0x1240428055016a 0x374028808e80ab)) (q (w 0x2c16080c91706 0x1fd429d878100aa 0x21433c8a2d1a3e 0xf42c180490ca2) (w 0xb405780b10846 0xa4437403d8056 0x2bc01e88870582 0x6c0204029805a)))))) (q (q (q (q (q (w 0xf60bd8892805b 0x7cc00f802300dd 0x104c56a8892803f 0x1a6404e80208047) (w 0x195400f84750046 0x2940158d9b0b06 0x124042804d00a6 0x1b9441f401f8ab6)) (q (w 0x7c43e8887180a 0x14c2c18d9b0632 0x156c02680a500aa 0x124014802b010a) (w 0x8e160800a803f 0x21942a788d11125 0x17c008865511ca 0x267c4c940558056))) (q (q (w 0x145c36980d3034e 0x12bc44e8a6102ee 0x20d443781eb04ca 0x5cc5b280931c62) (w 0x1cac49189370f3e 0x1fa43ef87e70e6e 0x108c23889ef0fba 0xac02f801100aa)) (q (w 0xd0a011c0230caa 0x26402f80110652 0x2164238802b010a 0x7c011887d110e) (w 0x92a00fc0290056 0x165c2a78ad50c26 0xe9405080528047 0x23c49a804100a2)))) (q (q (q (w 0xa604c8049010a 0x36047800d01d1 0x32020c2eb0301 0x4c0a2400d8132) (w 0x15440f283cb0102 0x6a009c085071e 0x56052801f002a 0x6e2cb854f1a4d)) (q (w 0x12400f800d0059 0x1042d3400d802a 0xe6c00983ad1952 0x156c042804d00a6) (w 0x7c00680a50092 0x540098028802b 0x172006c01f001a 0xeb41b88225054a))) (q (q (w 0x212c01d8864802b 0x2619e8008803f 0x243dd402980ee 0x1240648029058a) (w 0xa3c00f80dd0ca2 0x1fbc3fa87fd0f02 0x385453f8ad30a76 0x155c01580851b36)) (q (w 0xa2433c86510122 0xb1400d80108013 0x11c42588650d8a 0x7e048800a8037) (w 0xac58f80e90021 0xa602480c90132 0x44698211026d 0x21436282b3001e))))) (q (q (q (q (w 0x3e04c85570056 0x165c132832918fd 0x1eec00780110a9e 0xa3c00f8029058a) (w 0x155c04280990192 0x1ff433c86510092 0x2c043fa895d0fde 0x244004801b08f2)) (q (w 0xcf46a340098056 0xed404c86e71246 0x34241aa87e90fbe 0x33c213847102e2) (w 0x3e162802b11ca 0x10c40f3885f0f79 0x3c02480c9011a 0x2442a809110de))) (q (q (w 0x21942a780868013 0x19b2007c8a51096 0x8c2a782c500b2 0x1fd44ae800f0016) (w 0x24402f801110c6 0xac6cd855705d2 0xb141048b28801f 0x22a00dc0cf02e2)) (q (w 0x60400084851c0e 0xc400983ad11e2 0x2fdc0f4800b001e 0x1242ab802b05d2) (w 0x600680090122 0x1240648df50f79 0x155c17482b703ce 0x3400480010512)))) (q (q (q (w 0x108c59180388003 0x3408f80008013 0x18ec31580648003 0x16ac0038094801b) (w 0x20d401b8886800f 0x4e000800f9172 0xdb200fc04d00c1 0x19c43f38a5b151e)) (q (w 0xf6c23a81710852 0x194c05180c5085a 0x42c42040238002 0xd14011883f107a) (w 0x28c06d8003003e 0x421683db065e 0x222c40b809a8047 0x194c0bd889310e6))) (q (q (w 0x11745be40298002 0x2dc076863b024e 0x24342448053027e 0x25a418c83d30e26) (w 0x2bec50287fb0012 0x33c4398c051292 0x5c401480210586 0x10c240804908ea)) (q (w 0x260008d9b009a 0x18ec1a389f70745 0xa7c06e80bd0c6a 0x32bc1f080ef051a) (w 0x9d4076808300d6 0x1ff43c08011016e 0x1fbc3fa841d0e8a 0x212c42089490cfe))))))) (q (q (q (q (q (q (w 0x11d46cd8009107e 0x13402184810092 0xa2004c0230002 0x942e540299b36) (w 0x15a45c8838b0c4a 0x2a5451683f9152e 0xfc00e81cb02e6 0x202c41f884b107a)) (q (w 0x248c49b80291086 0x19c43ee87df0e6e 0x11d43298d9b068a 0x2601180090002) (w 0x15b41cf80a900fd 0xc03484510906 0x28c216832f01b6 0x12402283db00ea))) (q (q (w 0x10c0268004803b 0xec00540058512 0xb1400d803c8047 0xba415c80e70016) (w 0x199c3298d9b0046 0x210200dc0010512 0x366c2a38e150cfe 0x1400d883d00b2)) (q (w 0x260008009003a 0x239200dc42d00f9 0x364443801b0136 0x22e441a8043000a) (w 0x11441b680cc8037 0xe7c48084830386 0xc028807f0156 0x38c06d88870f7a)))) (q (q (q (w 0xf6c03a80a3003a 0x760008049008a 0x4472800f10dd 0xa840a380f0801f) (w 0x4445f88173001e 0x24ac37389230f3e 0x1f743f487df0fce 0x239433a8471019e)) (q (w 0x21bc1628547003a 0x194c21481710036 0x400488b910aa 0x18ec3218a228013) (w 0x124063801f0c6a 0x25c003400f809a 0x160c33b813705d6 0xdb4329815f0d2a))) (q (q (w 0x1e0008385009e 0x10d403389e30185 0x25742908b248037 0x2c0420787f50846) (w 0x4200ec0010a8e 0x1f7c49b800710c6 0x2c00e85470cde 0x11d4329811f0036)) (q (w 0xb0403d40078002 0x2c2a380070a42 0x194c019811f0036 0x221a003c0010012) (w 0x1c00d811f00ae 0x2e2003c0010012 0xdb419b8a6705d6 0x2ec1d680ad0326))))) (q (q (q (q (w 0x2621b83db014e 0x214c04f82c5005d 0x7606d80eb008a 0x165c718826517ad) (w 0x2c00e85b50a8a 0xcbc06d8003003e 0x1d4051845f0012 0x4003843707b6)) (q (w 0x762d580ca8007 0x5f42d585b30c1d 0x195c26584d50912 0x4200fc0010d8a) (w 0xdbc20a8a67001a 0xbac00b80890c7a 0x10c40c9836d066e 0x7a006c007075a))) (q (q (w 0x2c94210883d0332 0xf2c32b8ac71b9e 0x25743f787fd009e 0x433c86950fea) (w 0x115412a804a8047 0x402480b700e6 0x140c00c801c804b 0x103c210801f003b)) (q (w 0x94212883d0a8e 0x1a543f787fd0046 0x1b14027804708f2 0x433c80070796) (w 0x33c2138362803f 0x1f7c49b80268047 0x9e0008543142e 0x84162800510c9)))) (q (q (q (w 0x248c01140219096 0x5543ef85870b2a 0x37040fe8b1308a6 0x150c33c8657084e) (w 0x20fa011c00108f2 0x20f40028841080a 0x9c01080230bf6 0x4003801f0022)) (q (w 0x11e44c1401f8006 0xd0c059883c8043 0x18ec1b785ad195e 0xbac00b80890776) (w 0x10842138193066e 0x3401087df1626 0x1c1d6804708f2 0xe001801f0002))) (q (q (w 0x8f41e586c50039 0x5e003843d0022 0x133c1de80150909 0x60c21e819306da) (w 0x5a00ac007075a 0x96c6d840178066 0x2a00ec0010186 0x5c2a1801d0bf6)) (q (w 0xcc00a80030002 0x257470540038006 0x1fc2c185e90f9e 0x38c06d87bd00a2) (w 0xb141a680d104ca 0x240443785b50a86 0x1140758437001e 0x1240018855000e)))))) (q (q (q (q (w 0x3d46d9400b8002 0x1b419581bf056a 0xb6c4958923110e 0x37043ee87df05aa) (w 0x16d42a186850cda 0x1bc06c889d053e 0x1c021804d004a 0x109c06780490ca6)) (q (w 0xc42a800b11ca 0x434038400f8002 0x140c2d586110032 0x13c36283cb0862) (w 0x18c4c84017800e 0x16643ba80790eaa 0xc4c36d85e90bd6 0x5c00885b504ca))) (q (q (w 0x1b9c395877d1792 0x1f743f487e51256 0x21bc2a382c50cea 0x23940678427001e) (w 0x22e441a80070016 0x400188550ca6 0x2600380090017 0x36004800b0019)) (q (w 0x10c40c9836d0831 0xd407280c1017a 0x2400380050086 0xc06c8049053e) (w 0x160058043009a 0x26440c5884700c5 0x112c57e8a3b061a 0x248c44e81bf0db6)))) (q (q (q (w 0x2fdc132892b0e56 0x1f743f487df12ba 0x4c08d82e906ce 0x150c002886f058a) (w 0x23940678427001a 0x20d442a800b0012 0x400186531172 0x260018016800b)) (q (w 0xd32005c01b0009 0x442da800b0576 0x1400180330012 0x52000c001000e) (w 0x280010066 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h22 h58 h60 h64 h92 h93 h94 h100 h107 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u26 := (R u90 Z1288 90)
  have good : Claims4 f s2395718 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,Z994,Z2158,Z2900⟩,⟨⟨(R u7 Z316 7),Z4044,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1250 57),(R (R Z2378 u78 78) u126 126),(R u57 Z3116 57)⟩,⟨⟨(R u107 Z535 107),(R Z4163 u126 126),(R u107 Z535 107),(R u107 Z535 107)⟩,(R u96 (R u94 Z1647 94) 96),(R Z2565 u58 58),Z3424⟩,⟨Z802,(R u37 Z1906 37),Z2748,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3921,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1062,Z2223,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z342 7),Z4083,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1341,(R u107 Z2420 107),(R Z3234 u64 64)⟩,⟨(R Z596 u92 92),Z1732,Z2616,Z3501⟩,⟨(R u22 Z865 22),(R u101 Z1940 101),Z2780,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3944 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1146 7),(R u37 Z2278 37),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z422 65),Z4114,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u60 Z1403 60),Z2468,(R u96 Z3299 96)⟩,⟨(R (R u14 Z677 14) u30 30),(R u100 Z1847 100),Z2651,Z3586⟩,⟨Z918,(R Z2034 u36 36),Z2824,Z3821⟩⟩,⟨⟨⟨Z184,Z3988,Z184,Z184⟩,Z1189,Z2330,(R u121 Z3038 121)⟩,⟨⟨(R u90 Z482 90),Z4135,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1571,(R u57 Z2503 57),Z3333⟩,⟨(R u71 Z749 71),(R u37 Z1873 37),(R u100 Z2689 100),Z3651⟩,⟨Z952,(R u121 (R u107 Z2102 107) 121),Z2862,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1002,Z2166,Z2907⟩,⟨⟨(R u71 Z321 71),Z4049,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2382,(R u57 Z3124 57)⟩,⟨Z550,(R u37 (R u1 Z1666 1) 37),Z2574,Z3433⟩,⟨Z811,(R u37 Z1910 37),(R u22 Z2757 22),Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3927,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u22 Z1080 22),(R u60 Z2242 60),(R u121 Z2930 121)⟩,⟨⟨(R u71 Z365 71),Z4089,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1363,Z2435,Z3240⟩,⟨(R u14 Z602 14),(R u100 Z1750 100),Z2627,Z3512⟩,⟨(R u22 Z877 22),(R u37 (R u7 Z1973 7) 37),(R (R Z2804 u86 86) u126 126),Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3950,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1161 71),(R u37 Z2294 37),(R u121 Z2980 121)⟩,⟨⟨Z444,Z4120,Z444,Z444⟩,Z1461,Z2474,Z3317⟩,⟨(R u7 Z713 7),(R u100 Z1857 100),(R u60 Z2658 60),Z3593⟩,⟨Z924,Z2051,Z2833,Z3825⟩⟩,⟨⟨⟨Z188,Z3993,Z188,Z188⟩,Z1201,(R u14 Z2336 14),(R u60 Z3061 60)⟩,⟨⟨Z494,Z4147,Z494,Z494⟩,(R u96 Z1586 96),(R u121 Z2523 121),Z3341⟩,⟨(R u14 Z759 14),(R u37 (R Z1888 u5 5) 37),(R u37 Z2703 37),Z3666⟩,⟨Z961,Z2119,(R Z2881 u64 64),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1020 u92 92),(R u107 Z2203 107),Z2911⟩,⟨⟨(R u71 Z331 71),(R Z4055 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1277 121),(R Z2404 u43 43),(R (R Z3179 u58 58) u64 64)⟩,⟨Z569,(R u101 (R u65 Z1692 65) 101),Z2590,Z3446⟩,⟨Z833,Z1931,Z2765,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3931,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u22 Z1098 22) u30 30),(R u107 (R u100 Z2254 100) 107),(R u121 Z2934 121)⟩,⟨⟨(R u71 Z369 71),Z4093,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1367,(R Z2456 u64 64),Z3257⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R u100 Z1754 100),Z2642,Z3534⟩,⟨Z894,(R u101 (R u71 Z1999 71) 101),Z2808,Z3783⟩⟩,⟨⟨⟨Z158,Z3955,Z158,Z158⟩,(R u71 Z1169 71),(R u101 Z2310 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,(R Z1472 u30 30),Z2485,Z3321⟩,⟨(R u7 Z722 7),(R u100 Z1862 100),Z2674,Z3632⟩,⟨Z938,Z2057,Z2841,Z3829⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z3998,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u96 Z1217 96),(R u14 Z2342 14),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,⟨⟨(R Z519 u43 43),Z4152,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1598,Z2537,Z3359⟩,⟨(R u14 Z771 14),(R u101 Z1892 101),Z2722,Z3689⟩,⟨Z969,(R Z2138 u58 58),Z2887,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3908 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u22 Z1025 22),(R u107 Z2219 107),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z338 7),(R Z4060 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u94 (R u90 Z1332 90) 94),Z2412,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z573,Z1712,Z2594,Z3477⟩,⟨(R u65 Z851 65),(R u101 Z1936 101),(R u22 Z2769 22),Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3937,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,Z2262,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z389 1),(R Z4099 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1390 u92 92),(R Z2460 u64 64),Z3261⟩,⟨(R u14 Z656 14),Z1765,Z2646,Z3574⟩,⟨Z906,Z2026,Z2815,Z3789⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3982,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1177,(R u101 Z2320 101),(R u57 Z3012 57)⟩,⟨⟨Z470,Z4130,Z470,Z470⟩,Z1565,(R u57 Z2490 57),Z3325⟩,⟨(R u71 Z739 71),(R u100 Z1867 100),Z2680,Z3642⟩,⟨Z945,(R Z2086 u43 43),Z2855,Z3837⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4039,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u96 Z1228 96),(R u14 Z2348 14),(R u57 Z3106 57)⟩,⟨⟨(R u107 Z526 107),Z4157,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u96 (R u94 Z1636 94) 96),Z2551,Z3386⟩,⟨(R u96 Z790 96),(R u101 Z1899 101),(R u101 Z2736 101),Z3694⟩,⟨Z985,(R Z2143 u58 58),Z2895,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,Z995,Z2161,Z2901⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4045,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1251 57),(R (R Z2379 u78 78) u126 126),(R u57 Z3117 57)⟩,⟨⟨(R u107 Z538 107),Z4164,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u96 (R u94 Z1648 94) 96),(R Z2566 u58 58),Z3425⟩,⟨(R u96 Z803 96),(R u37 Z1907 37),Z2753,Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3922,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1070 u69 69) u86 86) u93 93),(R u60 Z2235 60),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z343 7),Z4084,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1346,Z2424,(R Z3235 u64 64)⟩,⟨(R Z597 u92 92),(R Z1734 u36 36),Z2618,Z3505⟩,⟨Z868,Z1957,Z2791,Z3767⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3946,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1148 7),(R u37 Z2281 37),(R u121 Z2943 121)⟩,⟨⟨Z436,Z4115,Z436,Z436⟩,(R u60 Z1404 60),Z2470,(R u96 Z3300 96)⟩,⟨(R (R u14 Z678 14) u30 30),(R u100 Z1848 100),(R u60 Z2652 60),Z3587⟩,⟨Z919,(R u100 Z2048 100),Z2829,Z3822⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3989,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u22 Z1194 22),Z2332,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R u90 Z486 90),Z4136,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1572,Z2511,Z3335⟩,⟨(R u71 Z751 71),(R u37 Z1875 37),(R u100 Z2692 100),Z3661⟩,⟨Z954,(R u121 (R u107 Z2106 107) 121),Z2865,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3895,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1008,Z2167,Z2908⟩,⟨⟨(R u71 Z327 71),(R Z4051 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 (R u90 Z1270 90) 121),Z2385,(R u121 Z3142 121)⟩,⟨Z555,(R u37 (R u1 Z1672 1) 37),Z2580,Z3436⟩,⟨(R u1 Z814 1),(R u37 Z1911 37),(R u22 Z2760 22),Z3750⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3928,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u22 Z1082 22),(R u107 Z2250 107),(R u121 Z2931 121)⟩,⟨⟨(R u71 Z366 71),Z4090,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1364,Z2440,Z3245⟩,⟨(R u14 Z605 14),(R u100 Z1751 100),Z2633,Z3515⟩,⟨Z880,(R u37 (R u7 Z1974 7) 37),(R (R Z2805 u86 86) u126 126),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3951,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1163 71),Z2299,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R u14 Z447 14),Z4121,(R u14 Z447 14),(R u14 Z447 14)⟩,(R Z1469 u30 30),Z2482,Z3318⟩,⟨(R u7 Z714 7),(R u100 Z1858 100),Z2660,Z3596⟩,⟨Z926,(R u100 Z2054 100),Z2834,Z3826⟩⟩,⟨⟨⟨Z247,Z3994,Z247,Z247⟩,(R Z1207 u32 32),(R u14 Z2339 14),(R u60 Z3072 60)⟩,⟨⟨Z496,Z4148,Z496,Z496⟩,(R u96 Z1588 96),(R u121 Z2525 121),Z3351⟩,⟨(R u14 Z762 14),(R u101 Z1889 101),(R u37 Z2706 37),Z3670⟩,⟨Z964,Z2126,(R Z2884 u64 64),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3905,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1021 u92 92),(R u107 Z2214 107),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z332 71),(R Z4056 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u94 (R u90 Z1319 90) 94),(R Z2408 u43 43),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z570,(R u101 (R u65 Z1698 65) 101),Z2591,Z3458⟩,⟨(R u65 Z840 65),(R u101 Z1932 101),(R u22 Z2766 22),Z3755⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3932,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u22 Z1100 22) u30 30),(R u107 Z2256 107),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z370 71),Z4094,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1384,Z2457,Z3258⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z1755,Z2643,Z3536⟩,⟨(R u90 Z899 90),(R u101 (R u71 Z2000 71) 101),Z2810,Z3784⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3956,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u71 Z1172 71),(R u101 Z2311 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u14 Z458 14),Z4125,(R u14 Z458 14),(R u14 Z458 14)⟩,Z1473,Z2486,Z3322⟩,⟨(R u7 Z723 7),(R u100 Z1863 100),(R u100 Z2676 100),Z3633⟩,⟨Z940,Z2064,Z2843,Z3830⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),(R Z4034 u93 93),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u96 Z1225 96),(R u14 Z2344 14),(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨Z522,Z4153,Z522,Z522⟩,(R Z1605 u93 93),Z2541,Z3382⟩,⟨(R u14 Z773 14),(R u101 Z1895 101),(R u101 Z2729 101),Z3690⟩,⟨Z970,(R Z2140 u58 58),Z2888,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3914,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u22 Z1027 22),(R u107 Z2220 107),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z339 7),(R Z4061 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 (R u90 Z1333 90) 94),(R u107 Z2414 107),Z3211⟩,⟨Z577,Z1729,Z2595,Z3481⟩,⟨(R u65 Z853 65),(R u101 Z1937 101),(R u22 Z2771 22),Z3759⟩⟩,⟨⟨⟨Z87,Z3938,Z87,Z87⟩,(R u7 Z1137 7),(R u100 Z2264 100),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z398 1),(R Z4100 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1391 u92 92),(R Z2461 u64 64),Z3262⟩,⟨(R u14 Z659 14),(R (R Z1787 u36 36) u43 43),Z2647,Z3577⟩,⟨(R u90 Z910 90),Z2027,Z2817,Z3801⟩⟩,⟨⟨⟨Z181,(R Z3983 u93 93),Z181,Z181⟩,Z1182,(R u101 Z2322 101),(R u57 Z3014 57)⟩,⟨⟨(R u90 Z476 90),Z4131,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1566,(R u57 Z2493 57),Z3327⟩,⟨(R u71 Z740 71),(R u100 Z1868 100),(R u100 Z2683 100),Z3644⟩,⟨Z947,(R u121 (R u107 Z2093 107) 121),Z2856,Z3854⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4040,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1231 u86 86),(R u14 Z2349 14),(R u57 Z3110 57)⟩,⟨⟨(R u107 Z529 107),Z4158,(R u107 Z529 107),(R u107 Z529 107)⟩,(R u96 Z1641 96),Z2560,Z3388⟩,⟨Z791,(R u101 Z1901 101),(R u101 Z2738 101),Z3696⟩,⟨Z988,Z2144,Z2896,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,Z996,Z2164,Z2903⟩,⟨⟨(R u71 Z319 71),Z4046,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1253 57),(R (R Z2380 u78 78) u126 126),(R u57 Z3118 57)⟩,⟨⟨Z540,(R Z4167 u126 126),Z540,Z540⟩,(R u96 Z1652 96),(R Z2567 u58 58),Z3427⟩,⟨(R u96 Z804 96),(R u37 Z1908 37),Z2754,Z3713⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3925,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1073 u69 69) u86 86) u93 93),Z2236,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z344 7),Z4085,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1347,(R u107 Z2427 107),(R Z3236 u64 64)⟩,⟨(R Z598 u92 92),(R Z1735 u36 36),Z2619,Z3506⟩,⟨(R u22 Z871 22),(R u37 (R u7 Z1962 7) 37),(R (R Z2801 u86 86) u126 126),Z3769⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3947,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1149 7),(R u37 Z2285 37),(R u121 Z2944 121)⟩,⟨⟨Z440,Z4118,Z440,Z440⟩,(R u60 Z1414 60),Z2472,(R u96 Z3310 96)⟩,⟨Z705,(R u100 Z1849 100),Z2654,Z3589⟩,⟨Z921,(R u100 Z2049 100),Z2830,Z3823⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3990,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u22 Z1195 22),(R u14 Z2333 14),(R u121 Z3040 121)⟩,⟨⟨(R Z488 u78 78),(R Z4138 u126 126),(R Z488 u78 78),(R Z488 u78 78)⟩,(R u96 Z1584 96),(R u121 Z2516 121),Z3337⟩,⟨Z754,(R u37 Z1879 37),(R Z2695 u124 124),Z3663⟩,⟨Z956,(R u121 Z2109 121),Z2866,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3896,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1017 u92 92),Z2168,Z2909⟩,⟨⟨(R u71 Z328 71),(R Z4052 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 (R u90 Z1271 90) 121),Z2386,(R u121 Z3143 121)⟩,⟨Z565,(R u37 (R u1 Z1677 1) 37),Z2588,Z3437⟩,⟨(R u1 Z821 1),(R u37 Z1912 37),(R u22 Z2762 22),Z3752⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3929,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u22 Z1083 22),(R u107 (R u100 Z2251 100) 107),(R u121 Z2932 121)⟩,⟨⟨(R u71 Z367 71),Z4091,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1365,Z2442,Z3251⟩,⟨(R u14 Z609 14),(R u100 Z1752 100),Z2639,Z3530⟩,⟨(R u22 Z883 22),(R u101 (R u71 Z1988 71) 101),Z2806,Z3778⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,(R u71 Z1165 71),(R u101 Z2304 101),(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨(R u14 Z451 14),Z4122,(R u14 Z451 14),(R u14 Z451 14)⟩,(R Z1470 u30 30),Z2483,Z3319⟩,⟨(R u7 Z716 7),(R u100 Z1859 100),(R u60 Z2662 60),Z3613⟩,⟨Z932,(R u100 Z2055 100),Z2837,Z3827⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z3995,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u96 Z1213 96),Z2340,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨Z499,Z4149,Z499,Z499⟩,(R u96 Z1589 96),(R u121 Z2529 121),Z3352⟩,⟨Z765,(R u101 Z1890 101),(R u37 Z2712 37),Z3675⟩,⟨Z966,Z2128,(R Z2885 u64 64),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1022 u92 92),(R u107 Z2217 107),(R u57 Z2920 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4058 u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 (R u90 Z1320 90) 94),(R u107 Z2409 107),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z571,(R u101 (R u65 Z1703 65) 101),Z2592,Z3469⟩,⟨(R u65 Z845 65),(R u101 Z1933 101),Z2767,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3935 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u22 Z1101 22) u30 30),(R u107 (R u100 Z2258 100) 107),(R u121 Z2936 121)⟩,⟨⟨Z386,Z4095,Z386,Z386⟩,(R Z1388 u92 92),(R Z2458 u64 64),Z3259⟩,⟨(R u14 Z653 14),Z1758,Z2644,Z3545⟩,⟨(R u90 Z904 90),Z2011,Z2811,Z3786⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3958 u126 126),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u71 Z1174 71),(R u101 Z2313 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z464 u26 26),(R Z4128 u126 126),(R Z464 u26 26),(R Z464 u26 26)⟩,Z1553,Z2487,Z3323⟩,⟨(R u7 Z725 7),(R u100 Z1865 100),Z2677,Z3635⟩,⟨Z943,(R u57 Z2070 57),Z2847,Z3833⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z4036,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,(R u96 Z1226 96),(R u14 Z2345 14),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩,⟨⟨(R u107 Z523 107),Z4154,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u96 (R u94 Z1634 94) 96),Z2544,Z3384⟩,⟨Z776,(R u101 Z1896 101),(R u101 Z2732 101),Z3691⟩,⟨Z975,(R Z2141 u58 58),Z2889,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3919,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u22 Z1028 22),(R u107 Z2221 107),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z4063 u93 93) u126 126),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u90 Z1334 90),(R u107 Z2415 107),(R Z3232 u64 64)⟩,⟨(R Z593 u92 92),Z1730,Z2601,Z3498⟩,⟨Z859,(R u101 Z1938 101),(R u22 Z2772 22),Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3940,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1139 7),(R u100 Z2267 100),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z415 65),Z4101,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1392 u92 92),Z2463,Z3263⟩,⟨(R u14 Z661 14),(R u107 (R u100 Z1799 100) 107),Z2648,Z3579⟩,⟨(R Z913 u86 86),Z2031,Z2819,Z3805⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3985,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u22 Z1183 22),Z2325,(R u121 Z3036 121)⟩,⟨⟨(R u90 Z480 90),Z4133,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1568,(R u57 Z2497 57),Z3328⟩,⟨(R u71 Z745 71),(R u100 Z1869 100),(R u100 Z2685 100),Z3645⟩,⟨Z948,(R u121 Z2096 121),Z2858,Z3858⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4041,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1235,Z2356,(R u57 Z3111 57)⟩,⟨⟨Z531,(R Z4160 u126 126),Z531,Z531⟩,(R u96 Z1642 96),(R Z2562 u58 58),Z3390⟩,⟨(R u96 Z794 96),(R u101 (R Z1904 u69 69) 101),(R u101 Z2740 101),Z3706⟩,⟨Z992,Z2148,Z2897,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3885,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z999,Z2165,Z2906⟩,⟨⟨(R u71 Z320 71),(R Z4048 u126 126),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1254 57),(R (R Z2381 u78 78) u126 126),(R u57 Z3123 57)⟩,⟨Z546,(R u96 (R Z1657 u92 92) 96),Z2568,Z3430⟩,⟨(R Z806 u78 78),(R u37 Z1909 37),Z2755,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3926,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u22 Z1077 22),(R u60 Z2239 60),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z363 71),Z4086,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1362,Z2432,Z3237⟩,⟨Z599,(R u100 Z1749 100),Z2624,Z3509⟩,⟨(R u22 Z876 22),(R u37 (R u7 Z1971 7) 37),(R (R Z2803 u86 86) u126 126),Z3774⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3949,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1151,(R u37 Z2291 37),(R u121 Z2945 121)⟩,⟨⟨(R u14 Z441 14),Z4119,(R u14 Z441 14),(R u14 Z441 14)⟩,(R (R Z1415 u26 26) u32 32),Z2473,(R (R Z3311 u124 124) u126 126)⟩,⟨(R u7 Z710 7),(R u100 Z1853 100),(R u60 Z2656 60),Z3591⟩,⟨Z922,(R u100 Z2050 100),Z2832,Z3824⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3992,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u22 Z1198 22),Z2335,(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨Z493,Z4139,Z493,Z493⟩,(R u96 Z1585 96),(R u121 Z2519 121),Z3339⟩,⟨Z758,(R u37 Z1880 37),Z2700,Z3665⟩,⟨Z958,Z2117,(R Z2880 u64 64),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3899,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1018 u92 92),Z2169,Z2910⟩,⟨⟨(R u71 Z330 71),(R Z4054 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1276 121),Z2392,(R (R Z3155 u93 93) u126 126)⟩,⟨Z568,(R u37 (R u1 Z1678 1) 37),Z2589,Z3439⟩,⟨(R u1 Z823 1),(R u37 Z1913 37),Z2764,Z3753⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3930,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u22 Z1097 22) u30 30),(R u107 Z2253 107),(R u121 Z2933 121)⟩,⟨⟨(R u71 Z368 71),Z4092,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1366,Z2450,Z3255⟩,⟨(R Z625 u5 5),(R u100 Z1753 100),Z2641,Z3531⟩,⟨(R u90 Z892 90),(R u101 (R u71 Z1997 71) 101),Z2807,Z3780⟩⟩,⟨⟨⟨Z155,Z3954,Z155,Z155⟩,(R u71 Z1167 71),(R u101 Z2307 101),Z2999⟩,⟨⟨(R u14 Z453 14),Z4123,(R u14 Z453 14),(R u14 Z453 14)⟩,(R Z1471 u30 30),Z2484,Z3320⟩,⟨(R u7 Z720 7),(R u100 Z1860 100),(R u60 Z2665 60),Z3620⟩,⟨Z935,(R u100 Z2056 100),Z2839,Z3828⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z3997 u126 126),(R u14 Z262 14),(R u14 Z262 14)⟩,Z1215,Z2341,(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,⟨⟨(R Z515 u43 43),(R Z4151 u126 126),(R Z515 u43 43),(R Z515 u43 43)⟩,Z1597,(R u121 Z2532 121),Z3353⟩,⟨(R u14 Z769 14),(R u101 Z1891 101),(R u37 Z2716 37),Z3677⟩,⟨Z968,Z2135,Z2886,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3907 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u107 Z2218 107),(R u57 Z2921 57)⟩,⟨⟨Z334,(R Z4059 u93 93),Z334,Z334⟩,(R u94 (R u90 Z1331 90) 94),Z2411,(R (R Z3183 u30 30) u58 58)⟩,⟨Z572,(R u101 (R u65 Z1704 65) 101),Z2593,Z3472⟩,⟨(R u65 Z847 65),(R u101 Z1934 101),(R u22 Z2768 22),Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3936 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u22 Z1102 22) u30 30),(R u100 Z2260 100),(R u121 Z2937 121)⟩,⟨⟨Z387,Z4096,Z387,Z387⟩,(R Z1389 u92 92),(R Z2459 u64 64),Z3260⟩,⟨(R u14 Z654 14),Z1763,Z2645,Z3572⟩,⟨(R u90 Z905 90),Z2025,Z2813,Z3787⟩⟩,⟨⟨⟨Z179,Z3959,Z179,Z179⟩,(R u71 Z1175 71),(R u101 Z2316 101),(R u57 Z3010 57)⟩,⟨⟨(R u90 Z469 90),(R Z4129 u126 126),(R u90 Z469 90),(R u90 Z469 90)⟩,Z1564,Z2488,Z3324⟩,⟨(R u71 Z736 71),(R u100 Z1866 100),(R u100 Z2679 100),Z3639⟩,⟨Z944,(R u57 Z2074 57),Z2850,Z3835⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z4037,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,Z1227,(R u14 Z2347 14),Z3105⟩,⟨⟨Z525,(R Z4156 u126 126),Z525,Z525⟩,(R u96 (R u94 Z1635 94) 96),Z2547,Z3385⟩,⟨(R Z783 u32 32),(R u101 Z1898 101),(R u101 Z2734 101),Z3692⟩,⟨Z979,(R Z2142 u58 58),Z2892,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z1032 22),(R u107 Z2222 107),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z341 7),(R Z4064 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u90 Z1338 90) u92 92),Z2418,(R Z3233 u64 64)⟩,⟨(R Z595 u92 92),Z1731,Z2615,Z3500⟩,⟨Z864,(R u101 Z1939 101),(R u22 Z2773 22),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1145 7),Z2276,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z418 65),Z4102,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1402,Z2465,Z3298⟩,⟨(R (R u14 Z675 14) u30 30),(R u100 Z1845 100),(R u60 Z2649 60),Z3585⟩,⟨Z917,(R Z2033 u36 36),Z2821,Z3820⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3986,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u22 Z1186 22),Z2329,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨Z481,Z4134,Z481,Z481⟩,Z1569,(R u57 Z2499 57),Z3331⟩,⟨(R u71 Z748 71),(R u100 Z1870 100),Z2686,Z3647⟩,⟨Z950,(R u121 Z2100 121),Z2859,Z3859⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4043,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1248 57),Z2366,(R u57 Z3112 57)⟩,⟨⟨(R u107 Z532 107),Z4161,(R u107 Z532 107),(R u107 Z532 107)⟩,(R u96 (R u94 Z1646 94) 96),(R Z2563 u58 58),Z3412⟩,⟨(R u96 Z801 96),Z1905,(R u101 Z2746 101),Z3708⟩,⟨Z993,Z2150,Z2898,Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
