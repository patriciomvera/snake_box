import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1759193 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 9371810785588751483038) (lf 1711436585126035516) (lf 17314234372)) (node (lf 55528357437477) (lf 14832853147) (lf 3440955) (lf 55528357437477)) (node (lf 11879702695) (lf 7047258153) (lf 1523770) (lf 11879702695)) (node (lf 12416639145) (lf 62129856946225) (lf 12416639145) (lf 12416639145))) (node (node (lf 5435957257) (lf 1613893) (lf 9445881521099734106334) (lf 5435957257)) (node (lf 1324087980348211239) (lf 17114587295) (lf 3342667) (lf 1324087980348211239)) (node (lf 62126769446929) (lf 16040960235) (lf 126455380754476) (lf 62126769446929)) (node (lf 68723570860077) (lf 974899) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 101165808402568) (lf 1925339) (lf 1157564759124345024) (lf 101165808402568)) (node (lf 89464347826477860678582280) (lf 15772475619) (lf 3342703) (lf 89464347826477860678582280)) (node (lf 132504104607889) (lf 132507057873069) (lf 132504104607889) (lf 132504104607889)) (node (lf 35738356244527) (lf 8523800679) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 14966841503) (lf 16174948497) (lf 3178785) (lf 14966841503)) (node (lf 129205167038635) (lf 108203214782563847118569510) (lf 3219847) (lf 129205167038635)) (node (lf 105015642742935) (lf 62129856897071) (lf 105015642742935) (lf 105015642742935)) (node (lf 140200686117051) (lf 8523833435) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 1187977) (lf 11806208975238779568176) (lf 1153060609606779068) (lf 1187977)) (node (lf 1384613) (lf 1810525) (lf 3277117) (lf 1384613)) (node (lf 12819226791) (lf 128108608659625) (lf 1966192) (lf 12819226791)) (node (lf 12953526441) (lf 13577312605488510992432) (lf 12953526441) (lf 12953526441))) (node (node (lf 11879456905) (lf 15302492357) (lf 9445881518900173848766) (lf 11879456905)) (node (lf 12282306727) (lf 140752388325584) (lf 3211615) (lf 12282306727)) (node (lf 132503030849709) (lf 62129722712165) (lf 131953610063926) (lf 132503030849709)) (node (lf 12953559227) (lf 13651140118577370775602) (lf 12953559227) (lf 12953559227))) (node (node (lf 2214846491) (lf 14832771277) (lf 3285391) (lf 2214846491)) (node (lf 128104447402149) (lf 13134568226422340206628) (lf 3457393) (lf 128104447402149)) (node (lf 3959873587) (lf 132507057823949) (lf 3959873587) (lf 3959873587)) (node (lf 35738356211743) (lf 2089207) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 12953329823) (lf 761925) (lf 3227943) (lf 12953329823)) (node (lf 33538393350181) (lf 9076843046387410583718) (lf 3441021) (lf 33538393350181)) (node (lf 1107986675685179542) (lf 13503584176538450182190) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 140200686117039) (lf 16980599003) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 13691617421) (lf 106115691421873) (lf 69827243663455) (lf 13691617421)) (node (lf 11611218085) (lf 16980353229) (lf 3440961) (lf 11611218085)) (node (lf 35737416622121) (lf 16175145189) (lf 100066832859176) (lf 35737416622121)) (node (lf 855787295844155546) (lf 141303419347121) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 1237015) (lf 127557309087940) (lf 141304359002305) (lf 1237015)) (node (lf 127005875314855) (lf 140752388227232) (lf 3457381) (lf 127005875314855)) (node (lf 106114751766697) (lf 68727060930661) (lf 126459138850916) (lf 106114751766697)) (node (lf 139100906021037) (lf 2056419) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 2080595991) (lf 14832738445) (lf 3211535) (lf 2080595991)) (node (lf 8560081976655523119240) (lf 1062977070778040484) (lf 3252619) (lf 8560081976655523119240)) (node (lf 1499191) (lf 132507057627309) (lf 1499191) (lf 1499191)) (node (lf 34638576148527) (lf 2023607) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 1319057) (lf 135254830104726) (lf 3195179) (lf 1319057)) (node (lf 103915728511141) (lf 62129454243941) (lf 3383707) (lf 103915728511141)) (node (lf 4362543159) (lf 140203907735727) (lf 4362543159) (lf 4362543159)) (node (lf 140200551866551) (lf 17114816699) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 11678236816) (lf 9445602264933595545776) (lf 14093884496544365527102) (lf 11678236816)) (node (lf 1368103) (lf 1827035) (lf 3195211) (lf 1368103)) (node (lf 35737416605713) (lf 7315742763) (lf 131952670539816) (lf 35737416605713)) (node (lf 1126004372998013082) (lf 9445818464106941382832) (lf 1126004372998013082) (lf 1126004372998013082))) (node (node (lf 1499287) (lf 127557309071496) (lf 17249050865) (lf 1499287)) (node (lf 1384489) (lf 7181475939) (lf 3359083) (lf 1384489)) (node (lf 132503030833297) (lf 68727060930605) (lf 131956831289446) (lf 132503030833297)) (node (lf 16980091053) (lf 2023543) (lf 16980091053) (lf 16980091053))) (node (node (lf 12819112095) (lf 16174948557) (lf 3211543) (lf 12819112095)) (node (lf 1342104577880981547) (lf 61029942616103) (lf 3449251) (lf 1342104577880981547)) (node (lf 93696104730989123407855638) (lf 8855504637150434525356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69823216672799) (lf 8389615723) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 1400997) (lf 6107586587) (lf 3424567) (lf 1400997)) (node (lf 3288719403) (lf 62129454243881) (lf 3539327) (lf 3288719403)) (node (lf 12416639145) (lf 1144046262788374702) (lf 12416639145) (lf 12416639145)) (node (lf 140200551833759) (lf 1711436586065690716) (lf 140200551833759) (lf 140200551833759))))) (node (node (node (node (lf 2483101701) (lf 9371806279240076607646) (lf 141304224768221) (lf 2483101701)) (node (lf 55528088969221) (lf 14967070875) (lf 3522875) (lf 55528088969221)) (node (lf 16040468655) (lf 7584161833) (lf 1572928) (lf 16040468655)) (node (lf 12953526441) (lf 62129856913457) (lf 12953526441) (lf 12953526441))) (node (node (lf 3288604689) (lf 6778626117) (lf 9445881521099734106302) (lf 3288604689)) (node (lf 1324114368627277863) (lf 17114587355) (lf 3244369) (lf 1324114368627277863)) (node (lf 91882494582086001678942224) (lf 15906726059) (lf 131952938975276) (lf 91882494582086001678942224)) (node (lf 68723839311917) (lf 1007715) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 1270064574955216914) (lf 15705260236) (lf 3195139) (lf 1270064574955216914)) (node (lf 89464347826477860678565896) (lf 1892579) (lf 3375473) (lf 89464347826477860678565896)) (node (lf 7084346957107568115856) (lf 139104127639781) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 35738356244511) (lf 8523800631) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 8191210140627843104918) (lf 16174948497) (lf 3211553) (lf 8191210140627843104918)) (node (lf 15772115115) (lf 9076870068535266394310) (lf 3375485) (lf 15772115115)) (node (lf 855785096552431766) (lf 69826572574767) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 106115691372719) (lf 8523833403) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 11342585993) (lf 11806208975238779568160) (lf 1139548160517701820) (lf 11342585993)) (node (lf 15369314469) (lf 8389369947) (lf 3350935) (lf 15369314469)) (node (lf 16040452263) (lf 16175145191) (lf 2064508) (lf 16040452263)) (node (lf 1531963) (lf 13577312605488510795824) (lf 1531963) (lf 1531963))) (node (node (lf 11879587985) (lf 1630279) (lf 9408965512754617893054) (lf 11879587985)) (node (lf 15503532199) (lf 122060556337312) (lf 3277151) (lf 15503532199)) (node (lf 106114751783081) (lf 68727060930667) (lf 138550679928886) (lf 106114751783081)) (node (lf 139101174472891) (lf 2056439) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 2214846487) (lf 15906513101) (lf 3350935) (lf 2214846487)) (node (lf 97318121824393) (lf 13134550210374361710628) (lf 3482023) (lf 97318121824393)) (node (lf 3691405331) (lf 132507057823917) (lf 3691405331) (lf 3691405331)) (node (lf 69823350956087) (lf 17114783927) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 1319071) (lf 16577519767) (lf 3326247) (lf 1319071)) (node (lf 59927477755949) (lf 9076870068535266164902) (lf 3473789) (lf 59927477755949)) (node (lf 1107989974220062870) (lf 132507192090855) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 140200686117023) (lf 16980598971) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 385041) (lf 106115691421857) (lf 14093884496544902529118) (lf 385041)) (node (lf 125905692598437) (lf 138553297944780) (lf 3522881) (lf 125905692598437)) (node (lf 62126769446959) (lf 132506789388457) (lf 102265856147496) (lf 62126769446959)) (node (lf 1126004373065261226) (lf 9445818464107210014928) (lf 1126004373065261226) (lf 1126004373065261226))) (node (node (lf 152834129715218) (lf 114362498449544) (lf 17249067249) (lf 152834129715218)) (node (lf 15503646887) (lf 140752254009504) (lf 3359079) (lf 15503646887)) (node (lf 97318390276241) (lf 62129722662989) (lf 131956697071716) (lf 97318390276241)) (node (lf 12953559213) (lf 2056403) (lf 12953559213) (lf 12953559213))) (node (node (lf 6375596059) (lf 1712209) (lf 3244303) (lf 6375596059)) (node (lf 8560118005452542083208) (lf 1044961022799544484) (lf 3375481) (lf 8560118005452542083208)) (node (lf 30239992635415) (lf 139104127590605) (lf 30239992635415) (lf 30239992635415)) (node (lf 69823216705591) (lf 206716105719864) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1581217) (lf 135254830006422) (lf 3178801) (lf 1581217)) (node (lf 8707709976289488486564) (lf 7047274597) (lf 3408255) (lf 8707709976289488486564)) (node (lf 3825655849) (lf 140203773485287) (lf 3825655849) (lf 3825655849)) (node (lf 140200551866543) (lf 16846250171) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 1187857) (lf 9445602264933595545760) (lf 14093884494345342271550) (lf 1187857)) (node (lf 30239724216359) (lf 17114587355) (lf 3244363) (lf 30239724216359)) (node (lf 62126769446957) (lf 7449960547) (lf 138549740404776) (lf 62126769446957)) (node (lf 1548349) (lf 9445818463007429755056) (lf 1548349) (lf 1548349))) (node (node (lf 1237129) (lf 181426532859980) (lf 141304224686273) (lf 1237129)) (node (lf 57727649128487) (lf 15504023779) (lf 3211631) (lf 57727649128487)) (node (lf 106114751733905) (lf 68726792429613) (lf 138553901154406) (lf 106114751733905)) (node (lf 1135012671898730668) (lf 1040503) (lf 1135012671898730668) (lf 1135012671898730668))) (node (node (lf 12819095707) (lf 132505178579089) (lf 3277079) (lf 12819095707)) (node (lf 11745468587) (lf 108203214782563847118798918) (lf 3473785) (lf 11745468587)) (node (lf 93696104703966975552176150) (lf 1957999) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 106115691405495) (lf 8389615707) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1400999) (lf 14967087323) (lf 3473719) (lf 1400999)) (node (lf 3288719399) (lf 7047274537) (lf 1376296) (lf 3288719399)) (node (lf 1515703) (lf 1144045712696983726) (lf 1515703) (lf 1515703)) (node (lf 7084410014100092207262) (lf 1711436586065690684) (lf 7084410014100092207262) (lf 7084410014100092207262))))) (node (node (node (node (lf 1122313) (lf 1581121) (lf 1153060609606910172) (lf 1122313)) (node (lf 55528357404677) (lf 14698569883) (lf 3178813) (lf 55528357404677)) (node (lf 12819226795) (lf 132506789404901) (lf 1867876) (lf 12819226795)) (node (lf 1581241) (lf 62129722695729) (lf 1581241) (lf 1581241))) (node (node (lf 5436088337) (lf 6778560517) (lf 9445881521099733975230) (lf 5436088337)) (node (lf 1324114369164197927) (lf 140202699612319) (lf 3260753) (lf 1324114369164197927)) (node (lf 97318524526761) (lf 9224444023324234498218) (lf 138550008840236) (lf 97318524526761)) (node (lf 1423172670715281452) (lf 1007667) (lf 1423172670715281452) (lf 1423172670715281452))) (node (node (lf 14631026843) (lf 7315628109) (lf 3227907) (lf 14631026843)) (node (lf 97318121824421) (lf 1876069) (lf 3408241) (lf 97318121824421)) (node (lf 8855301943827497320592) (lf 139104127639725) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69823350956091) (lf 7986798647) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1318945) (lf 679955) (lf 3277089) (lf 1318945)) (node (lf 1417261) (lf 9076870068535266394278) (lf 3391869) (lf 1417261)) (node (lf 1107989974287311014) (lf 69826438291503) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 106115691372703) (lf 17114833147) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 1384585) (lf 11806208975238511067168) (lf 1153060608667254972) (lf 1384585)) (node (lf 1417381) (lf 8389369933) (lf 3375425) (lf 1417381)) (node (lf 1450033) (lf 132506789404841) (lf 2080894) (lf 1450033)) (node (lf 94905178124558541550665770) (lf 13577312605488242360368) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 7674638256168252833928) (lf 2670663) (lf 141304359002353) (lf 7674638256168252833928)) (node (lf 100617059377319) (lf 140752388325536) (lf 3318163) (lf 100617059377319)) (node (lf 132503030849705) (lf 68726792478821) (lf 125356808634426) (lf 132503030849705)) (node (lf 12685107373) (lf 2023651) (lf 12685107373) (lf 12685107373))) (node (node (lf 4228128799) (lf 14832738501) (lf 3547567) (lf 4228128799)) (node (lf 6789194545579406164104) (lf 13134568226422339960868) (lf 3359091) (lf 6789194545579406164104)) (node (lf 1548453) (lf 139104396091597) (lf 1548453) (lf 1548453)) (node (lf 69823350956079) (lf 2023655) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 12953329823) (lf 135254830104774) (lf 3408169) (lf 12953329823)) (node (lf 59927477723173) (lf 9076870067985174806694) (lf 3539325) (lf 59927477723173)) (node (lf 1515577) (lf 140203907735787) (lf 1515577) (lf 1515577)) (node (lf 105015911309487) (lf 17114816747) (lf 105015911309487) (lf 105015911309487)))) (node (node (node (lf 148437157003280) (lf 141300197744817) (lf 14093884496544902529086) (lf 148437157003280)) (node (lf 15369314469) (lf 1826911) (lf 3547567) (lf 15369314469)) (node (lf 35737416605737) (lf 15638241449) (lf 125355600674856) (lf 35737416605737)) (node (lf 1126004373065261210) (lf 9445818464107210014896) (lf 1126004373065261210) (lf 1126004373065261210))) (node (node (lf 12282224791) (lf 127556637982856) (lf 141304358904001) (lf 12282224791)) (node (lf 127005875364007) (lf 1859683) (lf 3424615) (lf 127005875364007)) (node (lf 106114751766673) (lf 62129722662957) (lf 138553766936676) (lf 106114751766673)) (node (lf 16980123837) (lf 1859795) (lf 16980123837) (lf 16980123837))) (node (node (lf 6375596055) (lf 184723389906960) (lf 3260687) (lf 6375596055)) (node (lf 8560118009301034123400) (lf 1062975421309026468) (lf 3408249) (lf 8560118009301034123400)) (node (lf 93694038668630720082395158) (lf 139104127590573) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 69823216705583) (lf 2056315) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 12953329809) (lf 6241869907) (lf 3260721) (lf 12953329809)) (node (lf 8707709976289488486540) (lf 57731273498665) (lf 3441023) (lf 8707709976289488486540)) (node (lf 4362543145) (lf 140203773452463) (lf 4362543145) (lf 4362543145)) (node (lf 140200551866527) (lf 16846119099) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 2214731785) (lf 9445602264933327044768) (lf 141304358756543) (lf 2214731785)) (node (lf 56628540153895) (lf 2089183) (lf 3260747) (lf 56628540153895)) (node (lf 35737416572945) (lf 8255299691) (lf 102266124582956) (lf 35737416572945)) (node (lf 35738222026797) (lf 1007735) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 1515671) (lf 1794253) (lf 17249050817) (lf 1515671)) (node (lf 89462576903014139050622984) (lf 15772459235) (lf 3285391) (lf 89462576903014139050622984)) (node (lf 132504104607913) (lf 132507057873125) (lf 138554572243056) (lf 132504104607913)) (node (lf 1564735) (lf 974951) (lf 1564735) (lf 1564735))) (node (node (lf 14966579355) (lf 1974481) (lf 3244315) (lf 14966579355)) (node (lf 129204361732267) (lf 108203214782563847118798886) (lf 3539321) (lf 129204361732267)) (node (lf 93696104730989123407757334) (lf 69826572574827) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106115691405487) (lf 8389615675) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 124256223805604) (lf 14832853203) (lf 3522871) (lf 124256223805604)) (node (lf 7449485359) (lf 7584161893) (lf 1409068) (lf 7449485359)) (node (lf 106115288719529) (lf 1974385) (lf 106115288719529) (lf 106115288719529)) (node (lf 9371810785588751548590) (lf 1711436586065559612) (lf 9371810785588751548590) (lf 9371810785588751548590))))) (node (node (node (node (lf 11342585993) (lf 35738356260913) (lf 1153060609606910140) (lf 11342585993)) (node (lf 11611218085) (lf 16846119067) (lf 3195197) (lf 11611218085)) (node (lf 16040452267) (lf 15638257893) (lf 1884262) (lf 16040452267)) (node (lf 1515689) (lf 13577312605488510992464) (lf 1515689) (lf 1515689))) (node (node (lf 5436219409) (lf 15369609413) (lf 9445881521099197104318) (lf 5436219409)) (node (lf 11745435815) (lf 17248805073) (lf 3162463) (lf 11745435815)) (node (lf 106114751783085) (lf 1941613) (lf 125356540198966) (lf 106114751783085)) (node (lf 1423205656064114732) (lf 811059) (lf 1423205656064114732) (lf 1423205656064114732))) (node (node (lf 14631256219) (lf 14027432133) (lf 3252619) (lf 14631256219)) (node (lf 92919941079177) (lf 13134568226422340206660) (lf 3441009) (lf 92919941079177)) (node (lf 8855301943827497287824) (lf 139104396091621) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 35738356211759) (lf 17114783975) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 158331889238032) (lf 1794259) (lf 3211559) (lf 158331889238032)) (node (lf 59926672416811) (lf 8781695141208057757862) (lf 3416479) (lf 59926672416811)) (node (lf 1107989974287310998) (lf 13503521126143666995246) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 140200686117047) (lf 16980599019) (lf 140200686117047) (lf 140200686117047)))) (node (node (node (lf 13691388045) (lf 11806208974138999439392) (lf 2089087) (lf 13691388045)) (node (lf 1876133) (lf 16980353243) (lf 3408193) (lf 1876133)) (node (lf 35737416622125) (lf 15638257833) (lf 94569274638376) (lf 35737416622125)) (node (lf 94905178124558541550665754) (lf 13577312604388730732592) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1812127763) (lf 1892551) (lf 17249067261) (lf 1812127763)) (node (lf 127005338443943) (lf 1153043565163184288) (lf 3391845) (lf 127005338443943)) (node (lf 132504104607919) (lf 68726792478765) (lf 126456320278586) (lf 132504104607919)) (node (lf 16980091067) (lf 2023635) (lf 16980091067) (lf 16980091067))) (node (node (lf 6375612447) (lf 15906611405) (lf 3162383) (lf 6375612447)) (node (lf 8560118009301034123428) (lf 1062977070778040516) (lf 3424627) (lf 8560118009301034123428)) (node (lf 12617973924) (lf 139104396091565) (lf 12617973924) (lf 12617973924)) (node (lf 69823350956063) (lf 16577781943) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 12953329809) (lf 122059885166742) (lf 3522857) (lf 12953329809)) (node (lf 103915728511147) (lf 1908841) (lf 3359103) (lf 103915728511147)) (node (lf 35737953558569) (lf 140203907735783) (lf 35737953558569) (lf 35737953558569)) (node (lf 105015911309471) (lf 17114816731) (lf 105015911309471) (lf 105015911309471)))) (node (node (node (lf 1433759) (lf 7121298999747529801888) (lf 14093884496544902398014) (lf 1433759)) (node (lf 15369347237) (lf 192420910940190) (lf 3227975) (lf 15369347237)) (node (lf 62125695672361) (lf 16175145129) (lf 126455112319016) (lf 62125695672361)) (node (lf 1126003273486385306) (lf 9445818464107209818288) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 1302679) (lf 127557309087880) (lf 17249067201) (lf 1302679)) (node (lf 1035927981531660455) (lf 6913040483) (lf 3457383) (lf 1035927981531660455)) (node (lf 132504104607917) (lf 68727060930637) (lf 139653278580836) (lf 132504104607917)) (node (lf 139101174472877) (lf 137455464104146) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 10805829783) (lf 1712333) (lf 3326223) (lf 10805829783)) (node (lf 8560118009301034107016) (lf 1892455) (lf 3424633) (lf 8560118009301034107016)) (node (lf 93696104730989123407855654) (lf 139104127393965) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69823216705567) (lf 8523849851) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 1368229) (lf 6241869851) (lf 3359031) (lf 1368229)) (node (lf 8707709976289488437388) (lf 7584161895) (lf 3473791) (lf 8707709976289488437388)) (node (lf 12953526455) (lf 1080995317913796782) (lf 12953526455) (lf 12953526455)) (node (lf 140200551833775) (lf 2072701) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 3288473609) (lf 9445602263833815416992) (lf 140203773386943) (lf 3288473609)) (node (lf 56628540203047) (lf 1826975) (lf 3293515) (lf 56628540203047)) (node (lf 62126769446953) (lf 109412288176133265261609002) (lf 125355869110316) (lf 62126769446953)) (node (lf 68723839311931) (lf 974947) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10805764233) (lf 1925325) (lf 17248952513) (lf 10805764233)) (node (lf 89464347826477860678582308) (lf 1876195) (lf 3309935) (lf 89464347826477860678582308)) (node (lf 132503030800529) (lf 139104396091627) (lf 139654889193596) (lf 132503030800529)) (node (lf 35738356244535) (lf 974903) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 12819095703) (lf 1712273) (lf 3326235) (lf 12819095703)) (node (lf 12550774955) (lf 108203214755541699262988326) (lf 3187075) (lf 12550774955)) (node (lf 93696104730988573316399126) (lf 69826572574823) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 106115691405471) (lf 8523833451) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 1351717) (lf 16846135515) (lf 3359035) (lf 1351717)) (node (lf 7449468967) (lf 62129454227497) (lf 1490998) (lf 7449468967)) (node (lf 12953526455) (lf 62129856946281) (lf 12953526455) (lf 12953526455)) (node (lf 9371810785588751548574) (lf 14020088513050138345532) (lf 9371810785588751548574) (lf 9371810785588751548574))))))
set_option maxRecDepth 524288 in
private def p1759193 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2fc04c8164822304440e682088bbf05242af45dd83a610522edc1b309f91766146833707f1175e0bb85cf811e053a2e4c2bb060e0b42199c177043e172410d43298652173c19984988bab0d5c1214003817e000c06045d3837213f2085c3cd060e042a0e0c111038208222e8c04d009e105a0eac3e303aa0d8c20a45cf86520b3411184988b9b0d6c17245cb838a0b8a291c1b70a4517260f2812e86530ca415c82c88b730d7419483888b47089c18382ce8a47087c10d81e50b7113c60e681cf002913860da850289bf0c9c26cc08105911316262838885c70f8c268410b845e0aec2b282e302160de4190807705a10dde081837688fb082423e84d0855f094c15744d187820d7c20a44cf886206d420444cb836e0d3c20644c98a460d3412144bd845609ba25cc22f05c612de1da826c895712ac14b44ad89fa129e0ce850089170f0c0ab43ad82260cac2ba42eb8262062410b42e785ce0eb4175446b891611aa22fc48b08bd08ee256823a894b12f4252446989a211a224bc4d1092d1266270849880031384000448789c2121a24ac4df094d11be24a846e875313641d4449f89961322229c4cb096d0c7e278831e8753133c1d4431f89720c7a11dc49f04750056229801486c30f141b04375878e0dd22ccc2f30b3115c60a485a289af0d7c15b82dc88ab0f3411782e28887115400a400188860002266c4d70ae21052241c301060614ca23fc49509051176278847e888b13c42664129827204a400c41ff81be064a0fec0430002111422e401783fe005c0fe44758ae6134a016c475097a1192008c02d04a200422a5c3d70b4e152c1fc42498492093c1cb4461886a0dbc1ca43af875e0052227c3f1079210aa1d7c44f09be1182139c373084509be13783af04e5171e1eb83fc8b530f342d44455897a11522e2c351072d170e185836f0731154e13e827b04d9139e0068040885307940f1801883f304ec27341f783ee07e400c402d800e00b2213c4290756109a11fc23f0aa50dd6057837505c9170618183d28b7f037c03e45bd87ae105a2ddc0fb02ad1606058800d01a90d2e1d98409080e09f41a544a182fa1602007c251001d11b6250823a87730adc17a83b908da0b222a7c19f0a9d12c625882c88b7304d409380188b170d6c1cb44b18b1612c22dbc33107f5114622880148b6b02c40b242038212080a2d9c3e50a1916c604a8183029d16be18282d08b5b06f40b3449b893608ea236c4af08d916ae01c81668aaf00e40c08166893b0c24168403f807e0332224c23b089212720e8c09b03a2055a15ec3b1057a155c202456380d6158a2bec03902d1159615d83cd045e0c1c174455f878a02740ab45518abe082220dc2c907460fea1dcc2f5013a02fa1c8c41b080e09342cd434b849e0cf6191824285330a04022426b80de04ec0c4821c846f06a40a7405987720bbc02c822f079a09ac284825d046208dc13f829904860dac16082e28533089c2828301001a13ea13fc29904ce09b2135c3cd045e0bbc17e83030a0a13ec15d80ab05d104b601a801881a30194105408b8aca11fa02cc50705ee142412e82f30a0a0bec27d82ef001a08e41138059076a099c121833d0aa1016615f82ef04ba003411c822700b2022a053c12d0031022e04582d1067a090c14c82a905560e440358071014e034202cc25d001a08e411382370aa20d1c1a5829304fe0a0402c826b076d016600681870b2a15f409f805887730ee41e9412f828204bc00c43b98b4e14341dc83bd077e141c27f829d007216a611782728b4f0eec1e9402b8056040c00c4599856e0b222a2c3d707f5106e2068409067e0d342cc44198786072c1af82f90a89007e00f801d04190e7620d839d083116961d083a5082d168e1e181d302b1168621885668b3f0afc1684499893208ea2cec1f303ea00622c1c1dd0b05166e1f3859987d2090a2cbc57309c507a60f481eb0031165606a807701ad164e05680188b23037c079458f825a03522bdc35505a10fd604681ba85a70f2c0fc8166837706e40a7414587ae0cec1fd4059808215ec0808145012a0afc11a82d305a201ec1138347067a06ec00c824300b20fd40cc458d875606522c5c4cb09d5162605481688b0f0adc17982ca8b0b079c1e58422814f029c00c458383be00622c0c0ad03c6058a273c12b0031131626284af89ce12ba11ac1870a8108a611b8235048e08a2238c4e108e1147e048851e8aff0974159457d80e601022bdc315030e15e604a80d28aef01740224575802a08ec22884e10931159e1f2840689df1394262447d8ace13ba226c44d08f915ce27884ee896b12d42b8c4d909e915be1f583b68adb136426b456b89ea11e626c84788ad3027416e456789e212322b2c4f109c5158e0388018899b13341d44457878a0b741d3815a8897005422584568ac30d2c04b82d081eb03dc03c80f48abf123c272c4e709c9157623b84d2896713c4259447789e211da2adc20b09ae136424844478002111622384448ab3132c2584493889a124a2abc28f0522090a2aac00104761114268849a8aa709041494551812a0b422a7c3dd07f515361fd83d30a97139427384d488e70054091844f09be11ca2a4c3ed0a8f0fbc1214545813a05bc16e83a702ad0d8604f836105b9150e2a1853105ee14ca2a1c2fd05e614e22a0c089029d) (ReplayFast.packedGroup 6 0x68c0cd814f06f7023427e435985ae14cc18b850907a20f5c050851506f605ec01c85ac81430d7c230811f01410d561aa82bd0af5044e1a7861281430d7c19883d70a8a115c2718121022612cc2b984d7082a072c050432386b20c8c022433d833612b419e859b08120e04203433d85220d5c206428183261024203824f05020cf21c0c345063f0a3c121404f809e0eba142c285076d0ae61c0820881b307340e7845108e2071408f85f10bde16e415c84c301b20c7a05ec099017913e602d852a89d70444105804f0c3511f60d184ea88d3073c1d740a188d202821bdc11f08f9031605680c507320e6c19f837a84530034187822f045112e61e684b8862f116c27c4101862e003406980d70202029c2b18037008113e60b884fe8993158c0204285850a065a25bc039019d116e0b6845b096b0f4401c858888f7068c2fe445b82ea13ea22cc28b07f9115e1af85c288a7020419a82c8888b0f3c2da4443835a13f220cc089011a143a1a0c4770ae6122c1a0841486d7023c2cf4251835a025c0a740f584a203d20ddc17903750d96132844485c306f410385e085bb05c42ad805882df061c04a814e80b705bc0e582dd05c100060b782fb0bee134c26e846f000101160c9819700b6011216ec2dd06ca0e942af436586be0be426882dd096a17aa16ec47909ea11ec229809d05f20b7426842e183960d7c1ce84f909ee1134229841884df0cfc264422b813a0bec1708457045609ba183c55902ad089604685908107020c11241558ae611dc11785a90062055207fc0ff02ad05561e6815502b202641d285a5082a0a541ad84b6806708bc1e683070576042c01982d08597066c30c85d2823b04542f4403380ee0ba2012c025075d00062598477039602742af836b0a8217ac0a5805506ca00cc22c845b023a0002112c22505950dae23b857306d50476221811d0005035605380d488bf13ec28384fd056e117a30ec1af029d164e10582090046043c1d744118b26058a16ec3a308220b72309c3eb0c25186e104820b023a0eba00ec01d075d0b461a3831105a1186608a820886f305d408a820e819f0f3c06742e785d20b9c16083788c1f05e405882c3011204121f6c2c30c1d0b4e01a82d284e70fb4139461780de01a400c42a387de0a8c210457b812615ea30ac1c702260822309c1b1080d184611382428c1f02cc1744579815215e2096c1f7025918360048018805710c41f2802a8b5f10b42044585864e16ba015c02b0b09182e1b782e481c30b041f980e084630c2c12e82308c13046c0cec19d09e305c40df820888d311a4278455787a2155a1c2c38504110eb622e849309ca063c104804907fa09dc1d644eb82360ce42754607866e1002302c11f041117d619c83fa8b9b0d6420545ab8292055a2cbc56d07a515761e885aa896f12dc1764541813a0552245c149091514e60a4848b098b15741e943a18306150202fc05f0b2e006217fc4830a310b2626282c8859b040405b415d85fe020c11282cc82ab05741d081548a6f037c16180b3011a01f20b5c3cf016605ac01e8164873f0e9c1cf815686f3040c1bc40878156021a299c5370a7214c417c85328a730bd417f85388a6f145428c82f10a2d0b3619882cc849f101c12784088917074c24544c586be1312100c5370396149a082c05f02ca01f40828200875f0ebc033436b8b4a157a043c2c3010e16fa1a0c0990b990386070834106d60c921d6c1210759015e18580568bd70f142fa45d5877e17aa2d7c2bb0b5d168e15d85a2899317542644549861615222eac3450ba9132e21d84ca8c0706d41c8438b804a008c1c5400b8276002a300c1db02c90d0e1a184068b2f02b40f6816485c7165c1714169858602ac172405f82d2017c0b245ff816205a22fec3390a8917ee1e081cd06ca10522e1c2f108c30cc42754145834605121b8c37108450b2615b82f10591098619883d707f20f041af84e309660adc17882dc8017002c06b40cf816605a2014c0cf0052034a125c0990199015e21a84610b860dbc125826100ad12c6258814489df0f3c27745f9830200d4020401588d200522b0c3050ac115261b582c108a90f2e09e83ca8a5b0c0c29680b10a2514b617e852c8797060c0674057878e10d42a481e9084500ae0f383cb0436086402b802a80c30dbc1e3842100c2108a2fbc3bd05f60f4a2fac55f013a0e9c16e432f87b20cbc1fd416789e612bc163405780ae059a2f9c3a307f117c60e681cf0ae90cae19585f0875b044c1d685750be30f641fd45ef86c60d742ba45ed89ca151226bc2f109ad17ae0b883d28bd3068c104416b879e02cc0b541bb812206ea2f3c0c1000b00140204221859600141104487890e069a137c03104dd0e461a3840707220ec416745e5875213a209fc19f0a01029e09f80a68b8b02440d6814e844308841194559874a1052277c17f085204b60b28167016a04b21dcc081022e0cd41dc425b8296000209cc13904b61712275c54509de0e2226cc3d703960f0c20b445f86320cec2ac84eb07f506ce09b81b3043d0c6619d84d8808706340c783190086117c2364135836604d22ebc5db0bad0c6e18d84448ad705240e9855f0ad60b8a2f1c1bd084d158615d85608a5b159429641358436087c09a81e88093070c1058049031d07460a481d086db0db41f684208bc3)) (q (ReplayFast.packedGroup 6 0x142202dc3d305de0bcc18083d10162017c02d851680bf10e4177818104ba003402f806b018a0352058c2ef05fe150c17c80b1045e0b9a02dc22f0481013e07e804e805b048c0168066805305ec02d8079077600840bd80290a0d01e60bd805b00f103de0e580f709fd011e0e581bd0a5605ec02d8079008d03de0de80e2808f14ec023851a81c705ec2ae40dd87ae16da06cc2f101b102f61a2832281670f0c1a040a18166141a046c33b096101ae03585f880bf06040804043848a010a014c205081e0f3c27d830d01620e0c044802900bd01e628583bb00420c5c0468079017a028402c40bd84a2141c02c84fd079e137426a80bd09ca01fc2c28544811b0c5c07180dd0776103c102830107a613542728145011a03da050c3d701421402046c3cf09fa0b0c059808d020903de26e849309a615cc29781c5033e07040f640e381c6141205ec46f0926068c08a811d06f204440de81cf003a02f40b240e387760c5c18083d309aa13940a285070a6e13f206ec4b70a6102860e2819f0141016e02d80a5870a13ea031c60d0991016e031805a80f3066c2e740638702142a02dc3170bee016c1dd831709ba124c08884d30ae6018c17081ba80c70c5c12884fd0a1604740de855c80b7016c1eb850a80b70eec18b85f700b60b84050405b8a0a0bec05c82d700b6142c18b85f709aa139403185c680b7016c2854063862e17dc26a84af06fe01fc134858680b706b422f404782f2111200bc179079e17fa007c3bb062e003c1158490801f0c5c1be8207001e011c02c850109f6134c1f18573082e075400b804e808f0df40108317081e011c248856d02160f4a023c31706fa0084103800f09f6011c0d88234808f046c1048017833608d2007c07906fa081c0108317081e081405c811f01c6005c114805b0606169c26984dd09b611dc2b98201092611bc24f8209041a01941578025075e0074052838d071e006c06180c106b60c9c03f809903360df4102850709fa140419e83e30ae2105c0188295008e0a44201828f04860b0419280dd028e003c07b404788160ec41f4804700fa018c06d801881c7047c1be820700420c5c11483030b4e134c26e84db08ee15cc1008493093e082410682af004a0e3c193819b07d6102c148828f0486038c02242af809617441d28158814b009400e80a5071d08a603c84fe82170bf417b830306fa06bc157810b04521452157c51702de150a100c57308ee0d8c04d830680f301e4248856d062e01620f6c2010a5d06ee100850080f307b41be8021032e07b403c837d040e008418b81bb09ea08ae2b680588377082408d81bb045508061f1804f082d07b60f68078836306c427e407986fa081c18b8079055e123424885730ada08042d383e30b960bbc1818417082a145c14a835b09710abe03c837d040e008418b83590412065e0cb84ac80f30df415780788457103c102851d0b960e0c290404f84160824011804e81930f1411540c58192031217ac11705e9016e1e0805a87db10ec301415587860552115c1730455031605880c485930bc416442f585ea114a1dbc3c30a710e160bd84b487070f3c307437f82f6053a096c3cf025908960d6822485470f942d7429987920a8a139c3c704e509061e783ec847b06d41d040798042081c1bf819b00f2065e0bd83f480f30fac0bd81670c3a07bc03c85cf032e011414c823d048217321bfc31707a61374249820906b3047c27d42f983020bbc2c0854283db06042ab81ef03da00642b1800700720102103c1cb040e13fa170c1c50a01081e0e282070a010abe18184fa840f06f40b3802084030f4c17b852d0a5d059e1f581af02f6064c03c861c8043142c010850881b3134415b816680430f5c010831704020abc09f820705c20fec06c838485c3138c2768573092610541c18208840f0f5c1e9820709990abe18b82b903460aba15cc1870b8a13f2157c11b0aa211ea103c3d309ba124c15c854c840300840de81cb0aae13fa076c3cf0a0d036624684910ae615b420a837f07a5029607680c28043142c01085088143134c26e8573092613ac20b402189f60f5c050840f040a110418b811f0042170418184d309ba135426d8573092611bc272849f014a105420b820d06c60a5403285d1003a0364061807f064e07362e48506814b072c05283b709fd02960e781cd03960f5c2ec811f041e171c195828b003a0304052849908cd0086050831709060be41eb83170b82135427285d908f6136c24f84dd08de124c2698573023e120c20782050882008420b820d052a019410380d98a960e3c14482ae8043047c20780d90b72008206cc5310402066c1e7817b029e01fc1704021839a072c08f83d70662152c1c7828b08da11ac05280c10042036217cc3d70a9a081e19885048143142c050850907ae081c17c851105ee072c2ea847509a10be602d84fe840f0d7c18b820705ee05ec23e83d30a1e134c12885730b96144a103c35f07ae0c5c17c811f07a6134c26e84db0ae6124c24f84d10bf60e340e78025076e083a050c3590142146c27c853c81430b5c299831708a2028428c80010a5102861eb835f0142115c10384150b2e13d222bc33106be0e242cb84c688a31454000852686b30b5c299831706b214d429e83d302f6134c25984d7013210361e8857c86b30d641dbc17b0703) (q (ReplayFast.packedGroup 6 0x14040d48502825704ac30b4105887e01cc10e405587ae16f420a815906ba015422484aa810704141fc83a3058e020c111855482f3051c0bc41b3887e06ca057c0af0b1d088612082d703f1084e1678247072504ce0b9813283eb026415a8194802f00e400b406d80da0a7c158415f89ba135423784af0442030a0a6c1bd042608440208031029a092c0af41a183420f740fa424d849a0a4a0dcc1b90acd0b0e1df817307a507d61df81730a9903560cf80d4825306ec0eb8552824b04a41cb40d582920efc1e981bf09a6137400a84770926157c161820b00460352077c3c9053a1092053c2a1083e029c1cc405d824a07d4215805d01dd0be601c817f00e6010400484290ab90a960e282a485e30f9426742098866043409482090542178a16ac08f05a90bb60b9856a85ab166c1a983b1044e0b520bec17d0665054e1d3815305bd08ce12f823285d3025428f42e7801a01cc020821d05cb00dc0fc42e184be01d415842d78542109a168c26303d10b361e4829d06d90b2614e842084e701cc15940d5833e0352045c3dd0115014e1f18052807f062401f417d82fe09ca087c3c3021d03ee0be80fa80430eec010416f8376075c0b740b383a602ca161c19f09e104ce17d809d076d04960998125003100fe30b80ad007e1282032c3ef00c90b0604480ab03620f2a15ec35b0329040e09d814702050aee0e28165084509ce139806980d204ba157c13b07d90a960b2842080cb07a403280188507001c020427f8c2e0102139c3330432078c30b41438356050a137c429043908560c4821503f2091601a8162820306bc080424185ae0dda08ec11d0a0d034e06985068207040c28340b38166141a0b4c1690a0d005e00b85068463111428340338066141a067c0cf0a0d04b60968506845f09cc283422b85ae0b320b5c16b0a0d03860708506810f021c283405780ae141a114c5610a0d081e22a850680c30184283420189de141a0f9c5a30a0d07b61ba850683cb159428340b5816a141a057c0af0a0d02ae055850683af08bc28341d586e6141a0e7c2c30a0d07161e3850683770f3428341b1861a141a0d6c3090a0d069e187850683330c2c28340b785ae02da0cac2ed0a0d05e6172850682df0ba4283416586de141a0aac2c10a0d051e15d850682770c14283406f831206ac037821b0276160a02dc3f1084a016c0ca412387ba048a0a2c00d0312035a0a1c18900dd048e0d085f481f7087c10d81e503f1010e0f88166802b0f740cf81bf029205c41df84d309ba135423b845d092600542728159031e01242a683fd005f00bc13b8042817706fc0a48171077e055c0ac819f09e2082c07d80230147012c1d74015837e05240b883bf0926113423f84f10416055c02480fb004602ec00a80a28117063c04583fa81ef1394257808101ed034e006830f01a5047615d849c8223079c071406f843e08640378582821f0f8c2ee40ef832a03bc0cc410b8b3a01ac212805d0329041e2f283fe820b0f6419683f880a7075c0c78053082d040e1e3860a82030fac20440fd866a0b2207bc33b083503c60df85de81cf067c1ee83d309a613741d684d4818b0f7426984dd09aa117424984e5031a012410480c507f503561ee83d30a9a134c26e845d092606340248209018b03e40738472817305dc0b240b1838e043c2f4409b876a16fa03cc1f30326041c215406b803216741b84065854a109202dc2830aed013e1468606808f0f6c22c402d867e090a014c19b02de13ea000c00f0a1200a405c8001062e003c00e8205068e10e412e8311057a0e441c9839b00b20b44078810309a6137427e81430ae6124c1bc801b0162044423440298002003c00e802909f6142418a843906aa13f2014c31700b20c5c007801d005a01ac014402d839600a627f850900b613ea000c01d005a00a428d80470a4a0eec01085610a76000403c852a808f00b4014851b022a0eec0108317003a011c10484910ada17dc29d83cd045e152413f86110461011e0238029862e013c0e5802909fd00b61dd8021005a007202dc181062600342bc402d812a061c080401d8a0a016c07b801d005a066c11a84fa805b019407b805b003a0c5c04d805907760c5c00784d309ba11dc2b984930412082c011802d055e0e942dd83ae8137019407b831700b201ae1dd84d309ba11dc2b9849304160abc2c9404f809e0162016c023082a174407e802c809f0f5c1dd84d309ba15cc24985bd082a013c104406580b613fa00ec3bb062e0c041e984d309ba11dc2b9849308de03541fb84ff018a00740328415073a0e941f083e302b2069c02a8485092a0a5a032c3bb001e0c5c18083d309a6035423b857309ba124c23784ff003a000406283f700ca0e941ef83e302ae026c1b38487097501961dd831706020f4c2698573082e0a541ad847709ba124c23780d509fe007400780650a11007618083bb0102045405f820d0186026c157801c80cb10e412e82b105520194147820d021a01aa06ac4ff0a160eec18b830107a6134c2b980010b7a0a540aa8506818b0eec088820b055e186a02dc50500520eec18b800f01ee103c02d805f062e029426e849309a615cc21c800f0162066c0cb83eb080e093c204833f063d02c6104811504ba10e4104820b021a01942bf82b1051e0a541ce835b00d709bc1cb405f801e) (ReplayFast.packedGroup 6 0x1b40cd82230a8a02340e9814909c60214038808b08ba15cc065805303f901b6039806d0a120bd404884fb037a139c172821680db10fc12e821f00da04ba048c2f307ae0d7c26884f301d217b203ac06f0056142c00883d70bb6173c282807301f2142417c84ff01ae13ec0eb8131012203340de809901b209a4130406f80de00ac28585db0676141419c8509064e0c441b5406f8056142c03785090662173c282406f864e00ac28585cf0a0a0cec09b837b01e6036c30b80f8802314340c28011022213fa008c0110a120bdc21b802b0a1608140398135067201bc27d81a10a02088c0f0821a80df0044284802b02b61404003809500c607e41508142802310dc0c2806f03c207ac0f481e70a0204bc131807509fe03e405d801109f501be0c2806f012e13fa037c205030a01a411180bb09f604f40b3402b80560b5410284e1087a00de054814f049e0c7a015c2410056142421d83f7031e0be412e828f09fe01b40c18049025e0cfc2c5402b887a00ac27d800700de1402015c505005613fc0b980d7077214340db82f1038e072418f402b8a0a05fc01b8117010203f4015850c806f05fc01b81510c2e078c093821881ef068c07b418d83b605aa022c44301be0112072c18d09f9024e04984fc8023039400840f581ea13f202ec05d09f9049609284fc8227044c27e41df841213f2043c08709f9038607084fc8137026c27e41dd84a213f20ecc1ff09f904d609a84fc83af0bac27e41cf899613f206dc0db09f9049e09384fc83930d1427e40df81be13f2098c13109f9071e1ab84fc81e703cc27e415f86a213f208ec34f09f9024604884fc817f137423784d30ae6075c0dd8073030a06a40e38217023a086c08682a702be07d405f41c780e606f40ee858303be105c306825f052a04a415541538abe150401884bd02a504a60eb8129049a08ca0d9c3c9059106060f8823082b706a41d0414d844a13f20a1c073086e0b840f48181055a08fc110406f80de050a066c00d0199035e1af8048817705cc02c80bb013a05cc0a484d308ee157c0de848b01e2140c06b814d0a7d035e0b984d308ee03c4281814902e6134c23b855f037a02741df815b0062137423782fb00e606140b3810d0bcd02ee26a84e509a605240b984770abe06f4024835b0176035c0398437030a109c0c68167054213f409781230a11035e0b984d308ee03c428140bb89a605cc23b809d09161432024c0bb009103260c281a90b9d02ee17d82c309a615cc1df82950966035c1d1841301921432024c0bb05f605cc1df8048819302ec17d8173077e0a74024c0c9096601220c6c185026903e60d984fc81770bec0b983bf0989012626983d2805f074c17681730586075c26984770ae6122c20a80990579008e0a481bf02e2067c1ee802f041613c401180bb031a012407c84728177120423c80ba837304ec1a48212836f06e427e4139827213f20d3c433053a109a0a2c199040d00ae0da802a81270c540498144832b08a427e416f813a026417781cf02dd063e12e82728313158c113825704720ac4150860c8307090c148850a830306240b3c073086e08720b1c25d08660aa2058c11b0672068c26e84d509b6124c272849f016217a4107832f009e011c0de81c9085615d41ad838a81d313cc27b84af093e03a41c4416187e2167421541518a4613f209bc13709f9014630a8051091903fe07f842481070fe41ed8082829b06d40c28073087a086a01bc1b709f9001e0a68037000e13fa01bc18b011201cc0a88183001a139c01b81f9043e033410b84370405053611e850b07ba14140cd85b709c613a423b856d00b205b42ed800709fe0efc0a48073001a139c0a6803705ce07e421b85950a1a069c0e9803e81d7076c0b340e981d603a42cc414f87ce0d0a095c3eb04ce0d2c022406f825601ba08ec1bb04da0ed41d9819500f6064a084c617055a0acc150829e820f0acc20e82aa81df0fc4219829d01dd041621982cc81df03bc07fc24b0b39039e18e831a813f071c07f4051896611dc1b0809f038e0e7a017c171077e06fc0a4848d08ee056424784e508ba0f740cf818f07f60ff4028802e81ab0f740df814902e20efc06a854d066e039a031c187001a018a07dc3d907b6126a06bc3bf05f615a2065c14b06c9031e174811c815b104c20a81d9052d02a616a8408812f079c04b4069887e086c0348218812f0414169812e80ef069c123407180e2063c13b8279020d01c6240845d0752138c13a83fe80c70c5406b4041887e185c10e403f85c6048a01dc5d30a1500d60b0810900c5006601a817b0076010401f8018808307bc01d817b0082006600c814e8083007404b84ad000100fe03b8162807705ec169850c8033066c000401180e20042003c0070072060400c401180220aca00cc4a104fd001e01d81810942185c02080190302031c003842902c5006600c803f030202a414184288153006407d803f01520604135821d0196104200cc0fb015a02a400c40fb815200fc07d818104de07e41088244803300d40b0826b0031032e06585f8807f04ac01f40a98152060410a80cd000e10a401d816284df0604066803f000e09ba163c5b305aa007214fc25f003107de14e824b03ee03ba125c07104be0ac2123c1cf015605ba0bcc09905de0d6c16c81bb02f1090611e84fa8447)))) (q (q (ReplayFast.packedGroup 6 0x173c1458505001a000417e805909aa12bc19484a9000a0df401085030776142c1eb84d30ae6000c0c684ff015a0d6c03b80bf09f500360c2807f046d000600c85030006142400684fb0362001428580010a1a071400b84ff086605c402c80150a020fc41528061057601ac13180a680030074014800080331424001800d058213ea006c00d02da05cc27f8011800600e4067400d8a12000c00680110a0a051c00f80230a1a059421a81b90031008e00f80030276051c102805909a6001428583d7004613fc0dd80b30a02088c0f2807b0322064c14383f304860d240f94023800603b405c8177016a01040a08200803f000c09d801f0a1a001428583d7037a0eec02c84d30ae610541ad8003028e081a00fc1bd00b2134c23b810303c2079c04c850109fe0efc2d54019857608bc2a34011801a14240088289087e063a008c509001a0c0402c84d5000a142c00885db0032061403440198006142400680050a16016426a83010022139409b801f064e006428683bb004610fc2698573037a10541ad81990729006609b843f02ca0064168839680470014285800307ae0f74286850103c2006200fc0050a16000c1fc83d700ae1432008c4e5095e0c6419d85f2801b1424281800d0a0a0014285805909aa000c00e850d060203dc008819b027e0fc40708165038a10cc152810b053604e41214011800a142c02c84d50a120034282830101ee000c00e850d02ca1374249843303be0a6408280110492090a00cc43302ca0aec117842707de090c150815f04b20492008c433034e0a740de80d105590036002850b0006051c0ca81a30002000c286816502890016006805909aa12bc00283eb0006004400f82c5060206ec01185090032143400e8503035610ec095856f080e044c15a84de8033000c0118509000a0fac0d78018804700141f583f7006a10f42178503001e143200fc0030a0a00cc28280050006051c0e2856f085e06bc1f58101029e093c13e82428023001403684fa801b003427f817102e60904281400d800a03ac18b8502800b00142708317000a066c27080010a1a0b1c1fb803b036a1404001805909ba124c00884ff037e1824284842d057601840fd800d059613ea006c003030e06c400680ae80230294002800300b2137424984e102d606f416540058022140c01284ff000a05cc12040058006004428180230a12140400f850d005a009427f82af0a0a10ec02c84d309ba11dc2378571006209041808081030a01cc10f810d000a030a016c43b039e04dc08e80f50b36101a012c0110a06008c284843b02f9008e00885030a0210f4011800709f6141417e801f0a1a0f8c1dd802507620eac17c802f09fd009621e8023000e13ec28282fd003e14341f183bb07ee000c204828f0306055417c84ff037600ba011c2d5006d007e1f284310b42102421883e507ee0a3c0c183210365004600880010a1a10bc00182c70022000428681c50812093c00f842103aa0c7a00fc001053a143200cc42d054a0a8c203824f04f600b2008c2c7040a1404253801f09fe0efc0b881bf02920164269847702ae056411a84fb02de07440088407085e10e402f850c802308d427d805909b6127c26e8493064e0474284811f071e083402580248007008c0cd82350046004428180190a16000c27f801f02f6010c30e850d011e007200fc1970a05000e008850309f605d402c84dd08de124c26984770032142c0788501007e000c08f81150a1210e40894003813a05d417d8003018205d42af825b08c61504106801f0096019a01fc04906b60044281817500b2134c23b80f10a02008c0cd80190a160b1c0de81cb0a1a10bc21182810b19008e0088503004605c400c850b077a00fc02e850905ee0144031850100db06bc11a406382e2016426e849309a611dc0df814909e2056416e81210145017602e80110a06000428680190a160cfc1a68243051e0a6c0b1405d8032142c008850300021434217802302e2016426e8493058e06dc2038405035e0a3c1488501048618240828508807f006428580110a060004286842f004605c402c84d308ee0b1c27d80f10a0200d628581af0202101c127828f03060cfc0a780bc804713fc00885030032142c16380010a1a10bc0fb40198022140c011801909fe05c402c84d509ca153c28080350346014c01f82b909f5014e0b8805909a615cc14a829d09b2143201fc04906b60bec0b8805909a612cc23b83bd02a606f40e5844f0a1900f60de81cb0856143201ac0110a06008c00c84ff02e2016426a84e50a9e140426984b3077a000420083fb0a1a0a2414683d5074603ec1e4829d02c6125c284822d05ee02c416f82db013202741ad84fb083201740c380cc804700442818053007a140400c84ff02e203540df80bb0292016417b80c509ba008c08c8493033900660bd801901c600d4206403d8022140c02980010a1a0f2414e803f07e2141407f84330a120ce41f883c9088600ac15c81dd011e01e401e80b7013609c2029c3270022140c0d1813f057200fc282808f03ba05ec15f80df029a08ac03e403f858a0cc400e850901de1432015c1f107e2110c0ec4011830a00ac285801100a614142e78205044601d417c84ff0266074c27d803f012a142409e806280a700ac285801107ae01bc1de82f3056e01d410282f909fe) (ReplayFast.packedGroup 4 0x14340e280150a020fc400c80090a0900662218003028e037c14280448013143400c8503000200240c384fb023e0c0c00680150a0200ac27f83bf0006071402c84db093e134c23b80050a160cc41c4835b003e052c132809f01ce0da4260801d077e0fc402c84dd0926134c23b8161007a006c10681590096112a00fc001000a142c08f830309b6127c198838906b60e3c26a84af02ba000c0e284e50106111c14684a304aa007400d81608013003400c8503002a1404015844300b2000c0ee85050012021c27d400980020014285833105fa13fc1f88003038a136c24f811f07120e3c1ad8253003a01e421581610ac600240948106803b0014029850a802b0064281800d00b2135427284dd09260014285800100060f740cf854f002a1764023832b0b6e0c9c27f846d0a0a031c0bd812d09f6006c30281c10386112a00cc00d086e01cc0724017800a142c0008003064e0cc4282808f0399004e00082fd060614142d884fa801b016426d849f09aa139426e8493000200142858003001a143400980170a05004e19c81a30236011c027832b0bd2083c224823b009a119425f806700260da41c5401780060714002850b0002139409185010352078421b805a801b0014285800100b2135427281230a020ce41be802107ae140c11183f9030a)) (q (ReplayFast.packedGroup 3 0x24a006c00500020df401085030012000c00684ff02e606ec08784fb06b6001c0d68168801b00240b6801080130014000837d00120084281800d00270be427f400d800a142c000805909aa139400483d7001a141419883f90516004c28085d90776134c2b984770292074c02a400d800a00041be80090042140c00985010a16016426a84e507ae17641dd800d09a615cc23b85d709fe05240e9810f091601540bc828b002e152a009c00d000a00041be80090042140c2ed805909b6127c26a84e50a16062c00980150192141200ac3d70bb20cc406e83f9034a0a2c24484a508920d742dc8387004e0952004c00d0006) (q (ReplayFast.packedGroup 2 0x1404004800302da001c27f8173015613ea003c0ed01421802002c00902da00040028003001a14340e2801109fe05c40b9850309f610dc0038147012a06b40f6800b0312042403282928023003428680090222116c281400d800a142c000837d0042140c00684f309ca048c0098009000205cc27d80070262) (ReplayFast.packedGroup 1 0x3000200240b680050a02001c281800f02ea05c428684fb030213fa003c0050a0200240b68003000e13fc0b984fb00160224069400b800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1759193 : (runProg 5 (evenMask 217) (s1759193,get4 s1759193 0) p1759193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h44 h60 h64 h74 h76 h90 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3897 u14 14) u78 78)
  have u67 := (R (R Z3898 u14 14) u78 78)
  have u33 := (R (R Z3966 u14 14) u78 78)
  have u97 := (R (R Z3967 u14 14) u78 78)
  have u39 := (R (R Z3969 u14 14) u78 78)
  have u103 := (R (R Z3970 u14 14) u78 78)
  have u42 := (R (R (R Z3971 u14 14) u78 78) u106 106)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u89 := (R u121 (R u90 (R u81 Z1270 81) 90) 121)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u36 := (R u60 (R u44 (R u42 Z2237 42) 44) 60)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u100 := (R (R (R Z3968 u14 14) u36 36) u78 78)
  have u107 := (R (R (R Z3972 u14 14) u43 43) u78 78)
  have u112 := (R (R (R Z3973 u14 14) u48 48) u78 78)
  have good : Claims4 f s1759193 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z1603,(R (R Z3184 u58 58) u64 64),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z877,(R u101 Z2311 101),Z3593,Z877⟩,⟨(R u71 Z1161 71),(R u60 Z2662 60),(R (R Z3964 u14 14) u78 78),(R u71 Z1161 71)⟩,⟨(R u76 Z1428 76),Z2863,(R u76 Z1428 76),(R u76 Z1428 76)⟩⟩,⟨⟨(R u7 Z341 7),Z1712,Z3258,(R u7 Z341 7)⟩,⟨(R (R Z938 u3 3) u17 17),(R u112 Z2418 112),Z3670,(R (R Z938 u3 3) u17 17)⟩,⟨Z1202,(R u101 Z2729 101),Z4012,Z1202⟩,⟨Z1509,(R u57 Z2922 57),Z1509,Z1509⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R u101 Z1901 101),(R Z3312 u124 124),(R (R u76 Z597 76) u108 108)⟩,⟨Z995,(R u121 Z2525 121),Z3825,Z995⟩,⟨Z1228,Z2783,Z1228,Z1228⟩,⟨Z1555,(R u57 Z3010 57),Z1555,Z1555⟩⟩,⟨⟨(R u71 Z751 71),(R u100 Z2056 100),Z3469,(R u71 Z751 71)⟩,⟨Z1058,Z2619,Z3868,Z1058⟩,⟨Z1384,Z2813,Z1384,Z1384⟩,⟨Z1583,(R u57 Z3117 57),Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z1628 u64 64),(R Z3207 u122 122),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u90 (R u81 Z892 81) 90),Z2329,Z3602,(R u90 (R u81 Z892 81) 90)⟩,⟨(R u71 Z1172 71),Z2677,(R (R Z3976 u14 14) u78 78),(R u71 Z1172 71)⟩,⟨(R u76 Z1437 76),(R Z2881 u64 64),(R u76 Z1437 76),(R u76 Z1437 76)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1763 u66 66) u97 97) u106 106),Z3262,(R u71 Z366 71)⟩,⟨(R u81 Z945 81),(R u112 (R Z2482 u108 108) 112),Z3752,(R u81 Z945 81)⟩,⟨Z1212,Z2754,Z4046,Z1212⟩,⟨(R u90 Z1527 90),(R (R u57 Z2929 57) u58 58),(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨(R u7 Z707 7),(R u101 Z1933 101),Z3324,(R u7 Z707 7)⟩,⟨Z1000,(R Z2563 u58 58),Z3829,Z1000⟩,⟨(R u57 Z1248 57),Z2791,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1559,(R u121 (R u107 Z3037 107) 121),Z1559,Z1559⟩⟩,⟨⟨(R u76 Z790 76),(R u44 (R u42 Z2128 42) 44),Z3501,(R u76 Z790 76)⟩,⟨Z1087,Z2644,Z3876,Z1087⟩,⟨(R Z1391 u89 89),(R Z2832 u39 39),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z1588,(R u121 Z3137 121),Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z1634,Z3225,(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R u90 Z901 90),(R u112 Z2369 112),Z3616,(R u90 Z901 90)⟩,⟨Z1187,(R u100 Z2685 100),Z3982,Z1187⟩,⟨(R Z1494 u89 89),Z2900,(R Z1494 u89 89),(R Z1494 u89 89)⟩⟩,⟨⟨Z493,(R (R u100 Z1865 100) u108 108),Z3294,Z493⟩,⟨Z952,(R u112 (R Z2486 u108 108) 112),Z3780,Z952⟩,⟨Z1219,Z2764,Z4153,Z1219⟩,⟨Z1535,(R u121 Z2939 121),Z1535,Z1535⟩⟩,⟨⟨(R u7 Z716 7),(R u101 Z1940 101),Z3384,(R u7 Z716 7)⟩,⟨Z1019,(R Z2589 u122 122),Z3854,Z1019⟩,⟨Z1341,Z2795,Z1341,Z1341⟩,⟨Z1564,(R u121 (R u107 Z3041 107) 121),Z1564,Z1564⟩⟩,⟨⟨(R u112 (R u76 Z802 76) 112),(R (R u107 Z2219 107) u108 108),Z3519,(R u112 (R u76 Z802 76) 112)⟩,⟨Z1113,Z2648,Z3881,Z1113⟩,⟨(R u60 Z1401 60),Z2841,(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨Z1592,(R u121 Z3144 121),Z1592,Z1592⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1654,(R Z3235 u64 64),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z917,(R u112 (R u107 Z2409 107) 112),Z3663,Z917⟩,⟨Z1196,(R u37 Z2710 37),Z3995,Z1196⟩,⟨(R Z1499 u89 89),Z2910,(R Z1499 u89 89),(R Z1499 u89 89)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R u100 Z1870 100) u108 108),(R u112 Z3304 112),(R u107 (R u76 Z529 76) 107)⟩,⟨Z970,(R u57 Z2493 57),Z3801,Z970⟩,⟨Z1224,Z2768,Z4158,Z1224⟩,⟨(R u90 Z1544 90),Z2999,(R u90 Z1544 90),(R u90 Z1544 90)⟩⟩,⟨⟨(R u71 Z739 71),(R u112 Z2051 112),Z3424,(R u71 Z739 71)⟩,⟨(R (R Z1044 u5 5) u17 17),Z2601,Z3861,(R (R Z1044 u5 5) u17 17)⟩,⟨Z1364,Z2802,Z1364,Z1364⟩,⟨Z1572,(R u57 Z3110 57),Z1572,Z1572⟩⟩,⟨⟨(R u81 (R u65 Z843 65) 81),(R u37 Z2294 37),Z3575,(R u81 (R u65 Z843 65) 81)⟩,⟨(R u7 Z1132 7),Z2654,Z3886,(R u7 Z1132 7)⟩,⟨(R u90 Z1422 90),(R Z2856 u103 103),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z1598,(R (R Z3179 u58 58) u64 64),Z1598,Z1598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1605,Z3187,(R u1 Z38 1)⟩,⟨Z880,(R u101 Z2317 101),Z3596,Z880⟩,⟨(R u71 Z1165 71),(R u60 Z2665 60),(R (R Z3965 u14 14) u78 78),(R u71 Z1165 71)⟩,⟨(R u90 Z1431 90),Z2866,(R u90 Z1431 90),(R u90 Z1431 90)⟩⟩,⟨⟨(R u7 Z342 7),(R u42 Z1729 42),Z3259,(R u7 Z342 7)⟩,⟨(R (R Z940 u3 3) u17 17),(R u107 Z2420 107),Z3691,(R (R Z940 u3 3) u17 17)⟩,⟨Z1205,(R u101 Z2736 101),Z4013,Z1205⟩,⟨Z1515,(R u57 Z2923 57),Z1515,Z1515⟩⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3319,(R (R Z621 u5 5) u14 14)⟩,⟨Z996,(R u121 (R u81 Z2529 81) 121),Z3826,Z996⟩,⟨Z1229,Z2784,Z1229,Z1229⟩,⟨Z1556,(R u57 Z3012 57),Z1556,Z1556⟩⟩,⟨⟨Z754,(R u112 Z2057 112),Z3470,Z754⟩,⟨(R u81 Z1067 81),Z2641,Z3873,(R u81 Z1067 81)⟩,⟨(R Z1388 u89 89),Z2815,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z1584,(R u57 Z3118 57),Z1584,Z1584⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z1629 u64 64),(R Z3209 u122 122),(R u100 Z186 100)⟩,⟨(R u81 Z894 81),(R u42 Z2335 42),Z3613,(R u81 Z894 81)⟩,⟨(R u71 Z1174 71),(R u100 Z2679 100),(R (R Z3978 u14 14) u78 78),(R u71 Z1174 71)⟩,⟨Z1447,(R Z2883 u64 64),Z1447,Z1447⟩⟩,⟨⟨(R u71 Z368 71),Z1765,Z3263,(R u71 Z368 71)⟩,⟨(R u81 Z947 81),(R u112 (R Z2483 u108 108) 112),Z3754,(R u81 Z947 81)⟩,⟨Z1213,Z2755,Z4048,Z1213⟩,⟨Z1530,(R u121 Z2935 121),Z1530,Z1530⟩⟩,⟨⟨(R u7 Z710 7),(R u101 Z1934 101),Z3328,(R u7 Z710 7)⟩,⟨Z1002,(R Z2565 u58 58),Z3830,Z1002⟩,⟨(R u57 Z1251 57),Z2792,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1560,(R u121 Z3038 121),Z1560,Z1560⟩⟩,⟨⟨(R u112 (R u76 Z791 76) 112),(R u107 Z2216 107),Z3506,(R u112 (R u76 Z791 76) 112)⟩,⟨Z1091,Z2645,Z3877,Z1091⟩,⟨(R Z1393 u89 89),Z2833,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z1589,(R u121 Z3138 121),Z1589,Z1589⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z1635,(R Z3232 u64 64),(R u7 Z305 7)⟩,⟨Z903,(R (R Z2380 u78 78) u106 106),Z3619,Z903⟩,⟨Z1191,Z2686,Z3983,Z1191⟩,⟨(R Z1495 u89 89),Z2906,(R Z1495 u89 89),(R Z1495 u89 89)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R (R u100 Z1866 100) u108 108),(R u112 Z3298 112),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨(R u81 Z958 81),(R u112 (R Z2487 u108 108) 112),Z3784,(R u81 Z958 81)⟩,⟨Z1220,Z2765,Z4154,Z1220⟩,⟨(R u90 Z1537 90),(R u121 Z2940 121),(R u90 Z1537 90),(R u90 Z1537 90)⟩⟩,⟨⟨(R u7 Z720 7),Z2011,Z3385,(R u7 Z720 7)⟩,⟨Z1020,(R Z2591 u122 122),Z3858,Z1020⟩,⟨Z1355,Z2796,Z1355,Z1355⟩,⟨Z1566,(R (R u60 (R Z3074 u58 58) 60) u64 64),Z1566,Z1566⟩⟩,⟨⟨(R u112 (R u76 Z803 76) 112),(R (R u107 Z2221 107) u108 108),Z3545,(R u112 (R u76 Z803 76) 112)⟩,⟨Z1124,(R u60 Z2649 60),Z3882,Z1124⟩,⟨(R u60 Z1403 60),Z2843,(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z1594,(R u121 Z3149 121),Z1594,Z1594⟩⟩⟩,⟨⟨⟨Z334,Z1655,(R Z3236 u64 64),Z334⟩,⟨Z922,(R u112 Z2411 112),Z3665,Z922⟩,⟨Z1197,(R u37 Z2712 37),Z3997,Z1197⟩,⟨Z1500,Z2911,Z1500,Z1500⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3305,(R u76 (R u74 Z574 74) 76)⟩,⟨Z977,(R u121 Z2516 121),Z3820,Z977⟩,⟨Z1225,Z2771,Z4160,Z1225⟩,⟨(R Z1550 u78 78),(R u60 (R u57 Z3000 57) 60),(R Z1550 u78 78),(R Z1550 u78 78)⟩⟩,⟨⟨(R u71 Z745 71),Z2053,Z3427,(R u71 Z745 71)⟩,⟨(R u81 Z1050 81),Z2615,Z3862,(R u81 Z1050 81)⟩,⟨Z1365,Z2806,Z1365,Z1365⟩,⟨Z1580,(R u57 Z3111 57),Z1580,Z1580⟩⟩,⟨⟨(R u81 (R u65 Z849 65) 81),(R u101 Z2304 101),Z3577,(R u81 (R u65 Z849 65) 81)⟩,⟨(R u7 Z1135 7),(R u60 Z2656 60),(R (R Z3960 u14 14) u78 78),(R u7 Z1135 7)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z2858 u103 103),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z1600,(R (R Z3180 u58 58) u64 64),Z1600,Z1600⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z1606,(R Z3205 u122 122),Z141⟩,⟨Z883,(R u101 Z2320 101),Z3598,Z883⟩,⟨(R u71 Z1169 71),Z2674,(R (R Z3974 u14 14) u78 78),(R u71 Z1169 71)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z2872,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩⟩,⟨⟨(R u7 Z343 7),(R u42 Z1732 42),Z3260,(R u7 Z343 7)⟩,⟨(R (R Z943 u3 3) u17 17),Z2424,Z3692,(R (R Z943 u3 3) u17 17)⟩,⟨Z1209,Z2748,Z4015,Z1209⟩,⟨(R (R Z1521 u14 14) u26 26),(R u57 Z2925 57),(R (R Z1521 u14 14) u26 26),(R (R Z1521 u14 14) u26 26)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u78 78),(R u37 Z1913 37),Z3321,(R (R (R Z647 u69 69) u73 73) u78 78)⟩,⟨Z997,Z2541,Z3827,Z997⟩,⟨Z1232,Z2788,Z1232,Z1232⟩,⟨Z1557,(R u57 Z3014 57),Z1557,Z1557⟩⟩,⟨⟨Z758,(R u57 (R u42 Z2074 42) 57),Z3472,Z758⟩,⟨Z1076,Z2642,Z3874,Z1076⟩,⟨(R Z1389 u89 89),Z2824,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z1585,(R u121 Z3132 121),Z1585,Z1585⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z1631 u64 64),(R Z3210 u122 122),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u90 (R u81 Z895 81) 90),(R u42 Z2346 42),Z3614,(R u90 (R u81 Z895 81) 90)⟩,⟨Z1182,Z2680,(R (R Z3979 u14 14) u78 78),Z1182⟩,⟨Z1469,(R Z2884 u64 64),Z1469,Z1469⟩⟩,⟨⟨Z386,(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),Z3292,Z386⟩,⟨Z948,(R u112 (R Z2484 u108 108) 112),Z3756,Z948⟩,⟨Z1215,Z2758,Z4059,Z1215⟩,⟨(R u90 Z1531 90),(R u121 Z2936 121),(R u90 Z1531 90),(R u90 Z1531 90)⟩⟩,⟨⟨(R u7 Z713 7),(R u101 Z1936 101),Z3339,(R u7 Z713 7)⟩,⟨Z1017,(R Z2567 u58 58),Z3833,Z1017⟩,⟨(R u90 (R u74 Z1331 74) 90),Z2793,(R u90 (R u74 Z1331 74) 90),(R u90 (R u74 Z1331 74) 90)⟩,⟨Z1562,(R u121 (R u107 Z3039 107) 121),Z1562,Z1562⟩⟩,⟨⟨(R u112 Z794 112),(R (R u107 Z2217 107) u108 108),Z3509,(R u112 Z794 112)⟩,⟨Z1094,Z2646,Z3879,Z1094⟩,⟨Z1394,Z2834,Z1394,Z1394⟩,⟨Z1590,(R u121 Z3142 121),Z1590,Z1590⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1641,(R Z3233 u64 64),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u90 Z905 90),Z2382,Z3620,(R u90 Z905 90)⟩,⟨Z1193,(R u100 Z2689 100),Z3993,Z1193⟩,⟨(R Z1496 u89 89),Z2907,(R Z1496 u89 89),(R Z1496 u89 89)⟩⟩,⟨⟨(R u76 Z525 76),(R (R u100 Z1868 100) u108 108),Z3299,(R u76 Z525 76)⟩,⟨Z961,Z2488,Z3787,Z961⟩,⟨Z1222,Z2766,Z4156,Z1222⟩,⟨(R u90 Z1539 90),(R u121 Z2942 121),(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z2033 u36 36) u39 39) u48 48),Z3386,(R u7 Z723 7)⟩,⟨Z1021,(R Z2592 u122 122),Z3859,Z1021⟩,⟨Z1362,Z2797,Z1362,Z1362⟩,⟨Z1568,Z3105,Z1568,Z1568⟩⟩,⟨⟨(R u112 Z804 112),(R u37 Z2281 37),Z3548,(R u112 Z804 112)⟩,⟨Z1126,Z2651,Z3883,Z1126⟩,⟨(R u60 Z1412 60),Z2850,(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨Z1595,(R u121 Z3150 121),Z1595,Z1595⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),Z1657,Z3247,(R u7 Z339 7)⟩,⟨Z926,(R u112 (R u107 Z2414 107) 112),Z3666,Z926⟩,⟨Z1199,(R u37 Z2714 37),Z4001,Z1199⟩,⟨Z1502,(R u57 Z2919 57),Z1502,Z1502⟩⟩,⟨⟨(R u76 (R u74 Z575 74) 76),(R u101 Z1891 101),(R u112 Z3306 112),(R u76 (R u74 Z575 74) 76)⟩,⟨Z991,(R u121 Z2519 121),Z3823,Z991⟩,⟨Z1226,Z2780,Z4163,Z1226⟩,⟨Z1553,(R u60 (R u57 Z3001 57) 60),Z1553,Z1553⟩⟩,⟨⟨(R u71 Z746 71),(R u112 (R u100 Z2054 100) 112),Z3445,(R u71 Z746 71)⟩,⟨Z1053,Z2616,Z3864,Z1053⟩,⟨Z1366,Z2808,Z1366,Z1366⟩,⟨Z1581,(R u57 Z3112 57),Z1581,Z1581⟩⟩,⟨⟨(R (R u81 Z859 81) u89 89),(R u101 Z2307 101),Z3579,(R (R u81 Z859 81) u89 89)⟩,⟨(R u7 Z1139 7),(R u60 Z2658 60),(R (R Z3961 u14 14) u78 78),(R u7 Z1139 7)⟩,⟨Z1425,Z2859,Z1425,Z1425⟩,⟨Z1601,(R (R Z3181 u58 58) u64 64),Z1601,Z1601⟩⟩⟩⟩,⟨⟨⟨⟨(R u76 Z184 76),Z1608,(R Z3206 u122 122),(R u76 Z184 76)⟩,⟨(R u81 Z891 81),(R u101 Z2322 101),Z3599,(R u81 Z891 81)⟩,⟨(R u71 Z1171 71),(R u100 Z2676 100),(R (R Z3975 u14 14) u78 78),(R u71 Z1171 71)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R Z2880 u64 64),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩⟩,⟨⟨(R u7 Z344 7),(R u100 Z1750 100),Z3261,(R u7 Z344 7)⟩,⟨(R u81 Z944 81),(R u112 Z2469 112),Z3750,(R u81 Z944 81)⟩,⟨Z1210,Z2753,Z4044,Z1210⟩,⟨(R (R Z1525 u14 14) u26 26),(R u57 Z2927 57),(R (R Z1525 u14 14) u26 26),(R (R Z1525 u14 14) u26 26)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u73 73) u78 78),(R u101 Z1932 101),Z3322,(R (R (R Z650 u69 69) u73 73) u78 78)⟩,⟨Z999,(R Z2562 u58 58),Z3828,Z999⟩,⟨Z1233,Z2790,Z1233,Z1233⟩,⟨Z1558,(R u121 Z3036 121),Z1558,Z1558⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R u121 (R u107 Z2102 107) 121),Z3500,(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨Z1080,Z2643,Z3875,Z1080⟩,⟨(R Z1390 u89 89),(R Z2829 u39 39),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z1586,(R u121 Z3136 121),Z1586,Z1586⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),(R Z1632 u64 64),Z3211,(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨(R u90 (R u81 Z899 81) 90),(R u112 Z2358 112),Z3615,(R u90 (R u81 Z899 81) 90)⟩,⟨Z1184,(R u100 Z2683 100),Z3980,Z1184⟩,⟨Z1470,(R Z2885 u64 64),Z1470,Z1470⟩⟩,⟨⟨(R u1 Z398 1),(R u107 (R u100 Z1799 100) 107),(R u112 Z3293 112),(R u1 Z398 1)⟩,⟨Z950,(R u112 Z2485 112),Z3776,Z950⟩,⟨Z1217,Z2762,Z4060,Z1217⟩,⟨(R u90 Z1533 90),(R u121 Z2937 121),(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨(R u7 Z714 7),(R u101 Z1939 101),Z3382,(R u7 Z714 7)⟩,⟨Z1018,(R Z2588 u122 122),Z3837,Z1018⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2794,(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z1563,(R u121 Z3040 121),Z1563,Z1563⟩⟩,⟨⟨(R u76 Z801 76),(R (R u107 Z2218 107) u108 108),Z3515,(R u76 Z801 76)⟩,⟨Z1104,Z2647,Z3880,Z1104⟩,⟨Z1399,Z2837,Z1399,Z1399⟩,⟨Z1591,(R u121 Z3143 121),Z1591,Z1591⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),Z1653,(R Z3234 u64 64),(R u71 Z330 71)⟩,⟨(R u90 Z908 90),(R (R (R Z2404 u39 39) u43 43) u48 48),Z3645,(R u90 Z908 90)⟩,⟨Z1195,(R u100 Z2692 100),Z3994,Z1195⟩,⟨(R Z1498 u89 89),Z2909,(R Z1498 u89 89),(R Z1498 u89 89)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R u100 Z1869 100) u108 108),(R u112 Z3300 112),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z968 u67 67),(R u57 Z2490 57),Z3789,(R Z968 u67 67)⟩,⟨Z1223,Z2767,Z4157,Z1223⟩,⟨Z1541,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z1541,Z1541⟩⟩,⟨⟨(R u71 Z736 71),(R u112 (R u100 Z2048 100) 112),Z3390,(R u71 Z736 71)⟩,⟨Z1022,Z2594,Z3860,Z1022⟩,⟨Z1363,Z2799,Z1363,Z1363⟩,⟨Z1569,(R u57 Z3106 57),Z1569,Z1569⟩⟩,⟨⟨(R u81 (R u65 Z840 65) 81),(R u37 Z2285 37),Z3572,(R u81 (R u65 Z840 65) 81)⟩,⟨Z1128,(R u60 Z2652 60),Z3884,Z1128⟩,⟨(R u90 Z1421 90),(R Z2855 u103 103),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z1597,Z3158,Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),Z1658,Z3257,(R u7 Z340 7)⟩,⟨Z935,(R u112 (R u107 Z2415 107) 112),Z3668,Z935⟩,⟨Z1200,Z2722,Z4011,Z1200⟩,⟨Z1504,(R u57 Z2920 57),Z1504,Z1504⟩⟩,⟨⟨(R u76 Z577 76),(R u101 Z1892 101),(R u112 Z3310 112),(R u76 Z577 76)⟩,⟨Z992,(R u121 (R u81 Z2523 81) 121),Z3824,Z992⟩,⟨Z1227,Z2781,Z4167,Z1227⟩,⟨Z1554,(R u60 (R u57 Z3003 57) 60),Z1554,Z1554⟩⟩,⟨⟨(R u71 Z748 71),(R u112 (R u100 Z2055 100) 112),Z3449,(R u71 Z748 71)⟩,⟨(R u81 Z1054 81),Z2618,Z3866,(R u81 Z1054 81)⟩,⟨Z1367,Z2811,Z1367,Z1367⟩,⟨Z1582,(R u57 Z3116 57),Z1582,Z1582⟩⟩,⟨⟨Z864,(R u101 Z2310 101),Z3589,Z864⟩,⟨(R u7 Z1148 7),Z2660,(R (R Z3963 u14 14) u78 78),(R u7 Z1148 7)⟩,⟨(R u76 Z1426 76),Z2860,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z1602,(R Z3183 u58 58),Z1602,Z1602⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1759193 ok1759193)
