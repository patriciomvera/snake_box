import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 57349) (lf 57349)) (lf 127005875314855) (lf 1925327) (lf 7315742763)) (node (node (lf 918820095555379332) (lf 11543830572) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702695) (lf 1761367) (lf 1007699)) (node (node (lf 118209782145171) (lf 109962437656616) (lf 118209782145171) (lf 118209782145171)) (lf 138001528627387) (lf 68725718556749) (lf 141304224522429)) (node (node (lf 6509830161) (lf 1695811) (lf 6509830161) (lf 6509830161)) (lf 1859779) (lf 57731139018789) (lf 3424553))) (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (lf 1044928033423917192) (lf 13758931085) (lf 8389501029)) (node (node (lf 5435957257) (lf 15033491552) (lf 5435957257) (lf 5435957257)) (lf 3288670225) (lf 999917328870719638) (lf 8389566517)) (node (node (lf 50029725442067) (lf 13892943916) (lf 50029725442067) (lf 50029725442067)) (lf 8389107765) (lf 139103053652125) (lf 17249042656)) (node (node (lf 11208532131) (lf 13893173320) (lf 11208532131) (lf 11208532131)) (lf 125908377247941) (lf 1892455) (lf 3359031))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (lf 1053944579064430763) (lf 6510223437) (lf 1135037413930401964)) (node (node (lf 1269907) (lf 13087473688) (lf 1269907) (lf 1269907)) (lf 12685058213) (lf 66526426865689) (lf 17181909224)) (node (node (lf 10478164998020239958028) (lf 117659824472116) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 851282596235411612) (lf 53332690051153) (lf 3383707)) (node (node (lf 55528357404677) (lf 15435874383) (lf 55528357404677) (lf 55528357404677)) (lf 44535120453701) (lf 7047274597) (lf 3506497))) (node (node (node (lf 110511187370117) (lf 3473789) (lf 110511187370117) (lf 110511187370117)) (lf 130304812916909) (lf 14430150867) (lf 7449747505)) (node (node (lf 12147990661) (lf 13087506460) (lf 12147990661) (lf 12147990661)) (lf 991287) (lf 14967070931) (lf 16980598971)) (node (node (lf 12819112095) (lf 126456051843126) (lf 12819112095) (lf 12819112095)) (lf 105015844126878) (lf 1153045214564843680) (lf 3195163)) (node (node (lf 99517413499013) (lf 138552827412566) (lf 99517413499013) (lf 99517413499013)) (lf 128106595147913) (lf 7047028777) (lf 3293515)))) (node (node (node (node (lf 155655) (lf 3342687) (lf 155655) (lf 155655)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 16040960235)) (node (node (lf 9961593105864873607174) (lf 12214919222) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 103367511432038939215151174) (lf 679987)) (node (node (lf 7896026205551422750854) (lf 117659019165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1126004373065261210) (lf 123709890978005) (lf 1139548160517701820)) (node (node (lf 88521223381137) (lf 14362001475) (lf 88521223381137) (lf 88521223381137)) (lf 55531042054213) (lf 107598678058756990325784612) (lf 3375405))) (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (lf 32438747504683) (lf 8707854109071898083468) (lf 8389500973)) (node (node (lf 10805715081) (lf 15436144742) (lf 10805715081) (lf 10805715081)) (lf 97318524526761) (lf 48934106603545) (lf 991351)) (node (node (lf 10404369013426501148690) (lf 125355869110316) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661785629) (lf 53332690034775) (lf 3219847)) (node (node (lf 15235080355) (lf 125357748158536) (lf 15235080355) (lf 15235080355)) (lf 8412670170696942895236) (lf 108203214782563847118569510) (lf 3309881))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (lf 59926672416805) (lf 6510223377) (lf 909415)) (node (node (lf 10537345171) (lf 116558433779736) (lf 10537345171) (lf 10537345171)) (lf 4228309015) (lf 66526426767385) (lf 17181909224)) (node (node (lf 14832607389) (lf 136351522422836) (lf 14832607389) (lf 14832607389)) (lf 4228341815) (lf 12986944728738600517712) (lf 3162383)) (node (node (lf 95119098552483) (lf 16912449615) (lf 95119098552483) (lf 95119098552483)) (lf 57729796874309) (lf 8121032807) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (lf 8707655931444491223180) (lf 14430134419) (lf 1657385142991847472)) (node (node (lf 954848893111255172) (lf 117658213859356) (lf 954848893111255172) (lf 954848893111255172)) (lf 991285) (lf 9224371956933029675162) (lf 2072701)) (node (node (lf 12819095703) (lf 13087752250) (lf 12819095703) (lf 12819095703)) (lf 516129) (lf 7181475939) (lf 3490077)) (node (node (lf 8412490009117514285188) (lf 138553498501216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8560226109437932765320) (lf 136904835915977) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (lf 2751782949) (lf 7315529805) (lf 16040943787)) (node (node (lf 1302663) (lf 13422878792) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 103367511432038389123694614) (lf 1859795)) (node (node (lf 10330573015638421454856) (lf 136350717116456) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 4094124085) (lf 123709890928845) (lf 7449862207)) (node (node (lf 1008894837821505680) (lf 15301640259) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 55531042021381) (lf 125909316706469) (lf 3522861))) (node (node (node (lf 1155205) (lf 3375473) (lf 1155205) (lf 1155205)) (lf 10994736874783114616866) (lf 778319) (lf 130307900350637)) (node (node (lf 14027071633) (lf 16912539772) (lf 14027071633) (lf 14027071633)) (lf 3691421747) (lf 66526426882121) (lf 974951)) (node (node (lf 981871590655615122) (lf 100067638165556) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021045) (lf 6376087639) (lf 3293443)) (node (node (lf 55528088969251) (lf 14227767375) (lf 55528088969251) (lf 55528088969251)) (lf 98530627489893313900199942) (lf 128108608413863) (lf 3440955))) (node (node (node (lf 40133315338245) (lf 3506553) (lf 40133315338245) (lf 40133315338245)) (lf 90673421238059478307651620) (lf 123709085524113) (lf 7449927727)) (node (node (lf 14295474323) (lf 126454038577176) (lf 14295474323) (lf 14295474323)) (lf 104465886920854) (lf 6241869907) (lf 8389615707)) (node (node (lf 2214846487) (lf 13087719478) (lf 2214846487) (lf 2214846487)) (lf 516127) (lf 12986944727638820388896) (lf 3326223)) (node (node (lf 125905692565667) (lf 125358553464916) (lf 125905692565667) (lf 125905692565667)) (lf 99135754527527676485877828) (lf 57731273269289) (lf 3342663))) (node (node (node (lf 24740957888517) (lf 3506559) (lf 24740957888517) (lf 24740957888517)) (lf 1433647) (lf 12544200349672429731908) (lf 958563)) (node (node (lf 47830836371475) (lf 136349911810076) (lf 47830836371475) (lf 47830836371475)) (lf 991257) (lf 53332555816989) (lf 14020088513050138345532)) (node (node (lf 2214846493) (lf 116560715481146) (lf 2214846493) (lf 2214846493)) (lf 1441185969645944864) (lf 15504023779) (lf 3211553)) (node (node (lf 56628540137507) (lf 136354877866086) (lf 56628540137507) (lf 56628540137507)) (lf 876621) (lf 136904835899561) (lf 3473749)))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (lf 128104447402121) (lf 14027432133) (lf 7315742821)) (node (node (lf 927837191354318982) (lf 14228185172) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288703017) (lf 999917328870719638) (lf 8121131093)) (node (node (lf 87971199107208) (lf 102266124582956) (lf 87971199107208) (lf 87971199107208)) (lf 33539064438813) (lf 139103322218653) (lf 1720442135247568958)) (node (node (lf 2885984291) (lf 16643981379) (lf 2885984291) (lf 2885984291)) (lf 112713432342661) (lf 1062977070778040484) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (lf 129205167038635) (lf 1827023) (lf 130307497500845)) (node (node (lf 1812127763) (lf 98966247473176) (lf 1812127763) (lf 1812127763)) (lf 3959840787) (lf 66526963769429) (lf 7986798647)) (node (node (lf 51129505521677) (lf 109963242962996) (lf 51129505521677) (lf 51129505521677)) (lf 103915996946589) (lf 123710025162911) (lf 3449251)) (node (node (lf 55528357437477) (lf 15033172047) (lf 55528357437477) (lf 55528357437477)) (lf 7896134315035445444742) (lf 1044962122311188646) (lf 3375425))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 103915728511147) (lf 6107603027) (lf 1076488969238724782)) (node (node (lf 14295474329) (lf 94568469331996) (lf 14295474329) (lf 14295474329)) (lf 104465886920854) (lf 104576584825608357357961242) (lf 1007675)) (node (node (lf 6375596059) (lf 116560447045686) (lf 6375596059) (lf 6375596059)) (lf 4228309039) (lf 141302345375905) (lf 3227927)) (node (node (lf 125905692598437) (lf 123159664394326) (lf 125905692598437) (lf 125905692598437)) (lf 99135754527527676485861384) (lf 66527500738633) (lf 3162443))) (node (node (node (lf 95117487743109) (lf 10470088732) (lf 95117487743109) (lf 95117487743109)) (lf 7449468971) (lf 12544308438262711230532) (lf 974947)) (node (node (lf 118207768879251) (lf 100066832859176) (lf 118207768879251) (lf 118207768879251)) (lf 34638576050203) (lf 68725987057749) (lf 141304224768221)) (node (node (lf 2214830097) (lf 126456320278586) (lf 2214830097) (lf 2214830097)) (lf 811075) (lf 15504007331) (lf 3211559)) (node (lf 100616656707747) (lf 1679555) (lf 1049465172316979368) (lf 3408215))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (lf 100617059360931) (lf 1794243) (lf 7449960547)) (node (node (lf 253969) (lf 12080021511) (lf 253969) (lf 253969)) (lf 12819243183) (lf 48934106587207) (lf 1007667)) (node (node (lf 118209782210711) (lf 11274936360) (lf 118209782210711) (lf 118209782210711)) (lf 138001528610971) (lf 51132995575837) (lf 1153060609606910172)) (node (node (lf 87046200935750735069642768) (lf 1695939) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1613893) (lf 107598678076773038304280644) (lf 3522857))) (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (lf 1044931881915957384) (lf 15906611405) (lf 7315693645)) (node (node (lf 5436088337) (lf 15301640199) (lf 5436088337) (lf 5436088337)) (lf 401449) (lf 53332287348821) (lf 7852564565)) (node (node (lf 50031738724379) (lf 116559775957036) (lf 50031738724379) (lf 50031738724379)) (lf 4094009373) (lf 9298167940976811344076) (lf 17249009888)) (node (node (lf 11476967587) (lf 116561655005256) (lf 11476967587) (lf 11476967587)) (lf 125908377182341) (lf 108203214782563847118798918) (lf 3178809))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 6510223433) (lf 1957999)) (node (node (lf 1728659) (lf 109961363914776) (lf 1728659) (lf 1728659)) (lf 12617949348) (lf 66526963769417) (lf 2097401)) (node (node (lf 10805813403) (lf 123157382692916) (lf 10805813403) (lf 10805813403)) (lf 1135011022429847708) (lf 53332690051105) (lf 3178761)) (node (node (lf 55528894275589) (lf 15436734566) (lf 55528894275589) (lf 55528894275589)) (lf 48933703852103) (lf 66527500755045) (lf 3522881))) (node (node (node (lf 110512261111941) (lf 3506557) (lf 110512261111941) (lf 110512261111941)) (lf 130303739076749) (lf 14698586323) (lf 7315529777)) (node (node (lf 14295474309) (lf 109961632350236) (lf 14295474309) (lf 14295474309)) (lf 8120623129) (lf 16846151899) (lf 16846250171)) (node (node (lf 10671579287) (lf 136351656640566) (lf 10671579287) (lf 10671579287)) (lf 105015575691422) (lf 1153045214430625952) (lf 3391773)) (node (node (lf 125906229502117) (lf 125359358771296) (lf 125906229502117) (lf 125906229502117)) (lf 128106595131529) (lf 136904835916005) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (lf 8486322024707362447494) (lf 1679437) (lf 15906726115)) (node (node (lf 1302673) (lf 12482723847) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 103367511432038939215151126) (lf 111830139851395718072385586)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 1126003273486385306) (lf 139103322218715) (lf 1153060608667254972)) (node (node (lf 123705863938201) (lf 14362894422) (lf 123705863938201) (lf 123705863938201)) (lf 46734143692805) (lf 107598678076771388835266596) (lf 3391789))) (node (node (node (lf 1122437) (lf 3506535) (lf 1122437) (lf 1122437)) (lf 32438613270563) (lf 1695823) (lf 7315497005)) (node (node (lf 11879456905) (lf 16643981319) (lf 11879456905) (lf 11879456905)) (lf 97318390276241) (lf 53332287348809) (lf 8121147495)) (node (node (lf 102815008792731) (lf 126455380754476) (lf 102815008792731) (lf 102815008792731)) (lf 68723570745373) (lf 6510338139) (lf 3227907)) (node (node (lf 15235113123) (lf 126457259802696) (lf 15235113123) (lf 15235113123)) (lf 8412670172895966150788) (lf 108203214782563297027211302) (lf 3326265))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 59926672416781) (lf 101553310987325458780586000) (lf 7449927727)) (node (node (lf 12147957907) (lf 117657945423896) (lf 12147957907) (lf 12147957907)) (lf 3691307031) (lf 103972048137830297584074776) (lf 2056315)) (node (node (lf 8117414157133615939724) (lf 138550545711156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 516155) (lf 12986944728738600517664) (lf 3211535)) (node (node (lf 99517145063587) (lf 16913129596) (lf 99517145063587) (lf 99517145063587)) (lf 44535120437257) (lf 7047274569) (lf 3211591))) (node (node (node (lf 7379382255801213173892) (lf 3408255) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488486540) (lf 8043744303020015894674) (lf 1657384043480219696)) (node (node (lf 954862087250788484) (lf 123155772080156) (lf 954862087250788484) (lf 954862087250788484)) (lf 8120606761) (lf 1810525) (lf 14020088513050675347548)) (node (node (lf 14966579351) (lf 109963645616186) (lf 14966579351) (lf 14966579351)) (lf 499761) (lf 6778806307) (lf 3522845)) (node (node (lf 8412526040113556504708) (lf 126459138850916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1044945627757707400) (lf 136904835915945) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (lf 7046832169) (lf 6241755205) (lf 15772442795)) (node (node (lf 1433759) (lf 1695751) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 118211661586583) (lf 16779067602)) (node (node (lf 10805780631) (lf 138549740404776) (lf 10805780631) (lf 10805780631)) (lf 4094124077) (lf 139103322218709) (lf 1720442135784570974)) (node (node (lf 1008894837821472912) (lf 15302418532) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 97926090784102505085681668) (lf 130307766132933) (lf 3522863))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318601250) (lf 909391) (lf 139104127639725)) (node (node (lf 14027202705) (lf 85772107743256) (lf 14027202705) (lf 14027202705)) (lf 3959857203) (lf 48934106505241) (lf 974935)) (node (node (lf 1286173) (lf 102266661453876) (lf 1286173) (lf 1286173)) (lf 103916399599773) (lf 6376054815) (lf 3326211)) (node (node (lf 55528357404707) (lf 14228774996) (lf 55528357404707) (lf 55528357404707)) (lf 98531217785703672605851654) (lf 127008828350631) (lf 3473723))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (lf 90673421184014633310388236) (lf 1008921229322190992) (lf 131407344877774)) (node (node (lf 14295670931) (lf 136349643374616) (lf 14295670931) (lf 14295670931)) (lf 12752183462) (lf 6241869851) (lf 8389615675)) (node (node (lf 4228128799) (lf 109963377180726) (lf 4228128799) (lf 4228128799)) (lf 4228341815) (lf 141302345490653) (lf 3490065)) (node (node (lf 125906229436579) (lf 126458065109076) (lf 125906229436579) (lf 125906229436579)) (lf 99135754491495030974873608) (lf 8121032805) (lf 3424585))) (node (node (node (lf 42333143932933) (lf 3539327) (lf 42333143932933) (lf 42333143932933)) (lf 3288719403) (lf 12544308438262711230546) (lf 958547)) (node (node (lf 84022336846697872777953286) (lf 138548935098396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8120508441) (lf 68725718605909) (lf 114852565098911132447113276)) (node (node (lf 6509830175) (lf 117660227125306) (lf 6509830175) (lf 6509830175)) (lf 565315) (lf 15772459235) (lf 3457315)) (node (node (lf 56628540203047) (lf 138553901154406) (lf 56628540203047) (lf 56628540203047)) (lf 876635) (lf 128108474212521) (lf 3490133)))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 15906513101) (lf 8389501035)) (node (node (lf 1187857) (lf 14362001415) (lf 1187857) (lf 1187857)) (lf 3288703017) (lf 122060220809366) (lf 8121131061)) (node (node (lf 1269787) (lf 11543273516) (lf 1269787) (lf 1269787)) (lf 68723570860061) (lf 139103053717709) (lf 1720439936224313406)) (node (node (lf 2886000675) (lf 16644595832) (lf 2886000675) (lf 2886000675)) (lf 125908377215173) (lf 1044961022799544484) (lf 3473717))) (node (node (node (lf 73735) (lf 3506545) (lf 73735) (lf 73735)) (lf 102816082649251) (lf 1958095) (lf 139104127393965)) (node (node (lf 3422773267) (lf 100065759117336) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 53332287332377) (lf 2039929)) (node (node (lf 10478020867438799962124) (lf 12080242740) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 139100905971885) (lf 1008928926708908190) (lf 3482023)) (node (node (lf 55528894308389) (lf 15034081376) (lf 55528894308389) (lf 55528894308389)) (lf 8486430125394151096454) (lf 1071984270166769830) (lf 3408193))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130303739125925) (lf 5704933395) (lf 7449976913)) (node (node (lf 12147957893) (lf 98966515908636) (lf 12147957893) (lf 12147957893)) (lf 450613) (lf 14967087323) (lf 8255135803)) (node (node (lf 4228112407) (lf 117659958689846) (lf 4228112407) (lf 4228112407)) (lf 4228309023) (lf 1153045214564942032) (lf 3277079)) (node (node (lf 99517145063557) (lf 125358687682646) (lf 99517145063557) (lf 99517145063557)) (lf 110514274869385) (lf 57731139051561) (lf 3195211))) (node (node (node (lf 95118293082253) (lf 11274616839) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 121510330785989) (lf 974931)) (node (node (lf 100615985504407) (lf 102265856147496) (lf 100615985504407) (lf 100615985504407)) (lf 94905178124558541550665770) (lf 53332555767837) (lf 141304224768189)) (node (node (lf 53328528777233) (lf 136351925076026) (lf 53328528777233) (lf 53328528777233)) (lf 1614019) (lf 15772442787) (lf 3227943)) (node (lf 127004935774371) (lf 1794253) (lf 1117020816129196200) (lf 3424599))))) (node (node (node (node (node (lf 286725) (lf 3277149) (lf 286725) (lf 286725)) (lf 127005875298467) (lf 1925315) (lf 7449960491)) (node (node (lf 385041) (lf 12080701492) (lf 385041) (lf 385041)) (lf 16040468655) (lf 52232775721031) (lf 811091)) (node (node (lf 6715326495144419672198) (lf 13892911144) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855787295844155546) (lf 68725718556701) (lf 1153060609606910140)) (node (node (lf 88521357631641) (lf 14227767363) (lf 88521357631641) (lf 88521357631641)) (lf 46734412161093) (lf 107598678076773038304280612) (lf 3195179))) (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (lf 1044931881915941000) (lf 14832738445) (lf 7315693613)) (node (node (lf 5436219409) (lf 15301927012) (lf 5436219409) (lf 5436219409)) (lf 3288670225) (lf 48934106603593) (lf 7852564533)) (node (node (lf 10404224882845128286226) (lf 117659287601196) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8389107757) (lf 9298154428528259072156) (lf 3187075)) (node (node (lf 15235063971) (lf 117661166649416) (lf 15235063971) (lf 15235063971)) (lf 7822338331541218279556) (lf 108203214782563847118798886) (lf 3211577))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (lf 26941055131661) (lf 53331750363153) (lf 7449960551)) (node (node (lf 10403111059) (lf 10201194520) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 53332287234073) (lf 2040040)) (node (node (lf 12684861595) (lf 125356405981236) (lf 12684861595) (lf 12684861595)) (lf 1135011022027194524) (lf 53332690018385) (lf 3227913)) (node (node (lf 88253503491431971867082756) (lf 16643981391) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 57729796874311) (lf 57731273498697) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (lf 6936768500368374268044) (lf 14295916691) (lf 1657385143260479568)) (node (node (lf 14295670941) (lf 13892812828) (lf 14295670941) (lf 14295670941)) (lf 434217) (lf 14967070875) (lf 16846119099)) (node (node (lf 12819095707) (lf 138550679928886) (lf 12819095707) (lf 12819095707)) (lf 516157) (lf 1859683) (lf 3440925)) (node (node (lf 125905692565637) (lf 126458870415456) (lf 125905692565637) (lf 125905692565637)) (lf 1044949476249747652) (lf 128108608659657) (lf 3178833)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 5436448837) (lf 15906726059)) (node (node (lf 1433745) (lf 12483354682) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 103367511405016791359471638) (lf 2056419)) (node (node (lf 2214797335) (lf 125355600674856) (lf 2214797335) (lf 2214797335)) (lf 1126004372998013082) (lf 139103053766869) (lf 8255299679)) (node (node (lf 123705863905425) (lf 15033172035) (lf 123705863905425) (lf 123705863905425)) (lf 55530236715013) (lf 107598678076773038304034852) (lf 3440941))) (node (node (node (lf 11074084997) (lf 3539303) (lf 11074084997) (lf 11074084997)) (lf 58827831877675) (lf 663631) (lf 68726792429613)) (node (node (lf 14026940553) (lf 16644104312) (lf 14026940553) (lf 14026940553)) (lf 97318457409680) (lf 66526963769431) (lf 8121147479)) (node (node (lf 102814874558611) (lf 136350985551916) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665325) (lf 6510338135) (lf 3252619)) (node (node (lf 1017906985415508131) (lf 136352864600136) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 1630279) (lf 128108608643271) (lf 3359035))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 13745036271621) (lf 13745036271621)) (lf 59926403915789) (lf 123709085556937) (lf 909359)) (node (node (lf 14295441555) (lf 123155503644696) (lf 14295441555) (lf 14295441555)) (lf 93696104730988573316399126) (lf 1794139) (lf 1024123)) (node (node (lf 1302559) (lf 102266795671606) (lf 1302559) (lf 1302559)) (lf 516151) (lf 12986944728738600452128) (lf 3244303)) (node (node (lf 125905424130211) (lf 117661971955796) (lf 125905424130211) (lf 125905424130211)) (lf 48933166948361) (lf 7047274537) (lf 3227975))) (node (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (lf 8707709974640019669132) (lf 1744981) (lf 974965)) (node (node (lf 954862087519223940) (lf 125354795368476) (lf 954862087519223940) (lf 954862087519223940)) (lf 335897) (lf 53332555817045) (lf 14020088513050675347516)) (node (node (lf 14966841503) (lf 12482895930) (lf 14966841503) (lf 14966841503)) (lf 499745) (lf 7181492323) (lf 3490079)) (node (node (lf 1368103) (lf 136354743648356) (lf 1368103) (lf 1368103)) (lf 1044949476249747592) (lf 128108608430249) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 89464347790445215167578120) (lf 7315497029) (lf 9224444023324234498218)) (node (node (lf 1695903) (lf 1695879) (lf 1695903) (lf 1695903)) (lf 3288719405) (lf 122609976533143) (lf 8389599349)) (node (node (lf 10268893321) (lf 98967589650476) (lf 10268893321) (lf 10268893321)) (lf 4094124061) (lf 123709890928797) (lf 1720442135784570942)) (node (node (lf 1335331) (lf 15435874371) (lf 1335331) (lf 1335331)) (lf 97926681079912863791333380) (lf 130307766132901) (lf 3375413))) (node (node (node (lf 1351813) (lf 3441009) (lf 1351813) (lf 1351813)) (lf 102816082665643) (lf 1712335) (lf 139104127590605)) (node (node (lf 7674638256168252833928) (lf 92369177608216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 66526426882073) (lf 974903)) (node (node (lf 18143888236557) (lf 12080144436) (lf 18143888236557) (lf 18143888236557)) (lf 139100906021037) (lf 105784551419033653416149022) (lf 3350935)) (node (node (lf 55528894275619) (lf 14362001487) (lf 55528894275619) (lf 55528894275619)) (lf 98531217821735768159698950) (lf 1071984270166999238) (lf 3522875))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (lf 90673421238059478307651596) (lf 1728595) (lf 131407344681134)) (node (node (lf 10537345157) (lf 138548666662936) (lf 10537345157) (lf 10537345157)) (lf 12752183446) (lf 6376087579) (lf 1007723)) (node (node (lf 6375612447) (lf 12214460470) (lf 6375612447) (lf 6375612447)) (lf 4228341807) (lf 123710025113761) (lf 3162391)) (node (node (lf 99517413531813) (lf 136353669906516) (lf 99517413531813) (lf 99517413531813)) (lf 99135754527523827993837576) (lf 7047258185) (lf 3457353))) (node (node (node (lf 42334217805837) (lf 10200743943) (lf 42334217805837) (lf 42334217805837)) (lf 7449485359) (lf 12544308436063486623812) (lf 958515)) (node (node (lf 84023517438318590189256710) (lf 94569274638376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11511308763640348606488) (lf 68725718605853) (lf 14020088509751603462204)) (node (node (lf 2214830105) (lf 123157785346106) (lf 2214830105) (lf 2214830105)) (lf 581699) (lf 15369789603) (lf 3309861)) (node (node (lf 88858040197222780681601030) (lf 138555109113976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12175328519692063703106) (lf 136904835670185) (lf 3539285)))) (node (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (lf 1044931881915957412) (lf 14832738501) (lf 7315742765)) (node (node (lf 2214731785) (lf 14362402902) (lf 2214731785) (lf 2214731785)) (lf 3288702993) (lf 118211594469526) (lf 8389566565)) (node (node (lf 32437673631771) (lf 13087637548) (lf 32437673631771) (lf 32437673631771)) (lf 4094074925) (lf 121510330736797) (lf 141304224751841)) (node (node (lf 3422871587) (lf 16912449603) (lf 3422871587) (lf 3422871587)) (lf 117111478853765) (lf 1062975421309026468) (lf 3506485))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 1712209) (lf 1135037413930598604)) (node (node (lf 5570256915) (lf 102264782405656) (lf 5570256915) (lf 5570256915)) (lf 3557187621) (lf 66526426865737) (lf 8121032793)) (node (node (lf 10478164982626875817996) (lf 13893009460) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 139100905971869) (lf 1004422578034032798) (lf 3514795)) (node (node (lf 29140078338053) (lf 15301640271) (lf 29140078338053) (lf 29140078338053)) (lf 8486466157489704943750) (lf 1071983720075411622) (lf 3440961))) (node (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (lf 130303739125901) (lf 6107619411) (lf 7449976881)) (node (node (lf 14295441541) (lf 100066027552796) (lf 14295441541) (lf 14295441541)) (lf 450601) (lf 16846135515) (lf 16980599019)) (node (node (lf 86441664369572614550798358) (lf 123157516910646) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911309487) (lf 1013431976714698912) (lf 3408153)) (node (node (lf 125906229469349) (lf 126458199326806) (lf 125906229469349) (lf 125906229469349)) (lf 128107132035271) (lf 8121032777) (lf 3244363))) (node (node (node (lf 95118293049477) (lf 11275395112) (lf 95118293049477) (lf 95118293049477)) (lf 91277957943850287122169894) (lf 14295916741) (lf 974899)) (node (node (lf 118208171548823) (lf 11274838056) (lf 118208171548823) (lf 118208171548823)) (lf 94905178124558541550665754) (lf 53332555702301) (lf 139105067180221)) (node (node (lf 6509830173) (lf 138550948364346) (lf 6509830173) (lf 6509830173)) (lf 1630403) (lf 8634112179769926238370) (lf 3260711)) (node (lf 100617059377319) (lf 1925325) (lf 1117020815994978472) (lf 3490135))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (lf 127005875364007) (lf 1925339) (lf 7181459499)) (node (node (lf 647185) (lf 12214255623) (lf 647185) (lf 647185)) (lf 11745452199) (lf 48934106488855) (lf 811059)) (node (node (lf 7895918115861830975622) (lf 116559507521576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1126004373065261226) (lf 105181121531399715726917660) (lf 1153060609606779068)) (node (node (lf 123705863954585) (lf 14228676692) (lf 123705863954585) (lf 123705863954585)) (lf 55530505183301) (lf 107598382910851810972958756) (lf 3326251))) (node (node (node (lf 4630585349) (lf 3424615) (lf 4630585349) (lf 4630585349)) (lf 1400875) (lf 15906480269) (lf 8389501005)) (node (node (lf 82209907429036952849055752) (lf 15435874311) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 401425) (lf 66526426882133) (lf 7852433461)) (node (node (lf 10404368998033204142098) (lf 123156845821996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389107741) (lf 1826911) (lf 3195139)) (node (node (lf 11476983971) (lf 123158724870216) (lf 11476983971) (lf 11476983971)) (lf 8412634141899923931268) (lf 108203214755541699262988326) (lf 3227961))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (lf 59926403964965) (lf 5436416017) (lf 909419)) (node (node (lf 14161207443) (lf 13892780056) (lf 14161207443) (lf 14161207443)) (lf 3691405351) (lf 66526963769369) (lf 17181909224)) (node (node (lf 14832345243) (lf 126455917625396) (lf 14832345243) (lf 14832345243)) (lf 1564735) (lf 53332690018337) (lf 3178765)) (node (node (lf 88255274378863047984037892) (lf 16644694136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 48933703852101) (lf 57731273498665) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486564) (lf 14698602707) (lf 1657385143260479536)) (node (node (lf 14295670917) (lf 116558702215196) (lf 14295670917) (lf 14295670917)) (lf 434201) (lf 14698569883) (lf 1135045110511911098)) (node (node (lf 14966579355) (lf 12482797626) (lf 14966579355) (lf 14966579355)) (lf 516145) (lf 6913040483) (lf 3473693)) (node (node (lf 125906229436549) (lf 136354475212896) (lf 125906229436549) (lf 125906229436549)) (lf 936859236700815496) (lf 128108608659625) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 6241787981) (lf 16846282987)) (node (node (lf 1695889) (lf 1597575) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 103367511432038939215052822) (lf 2056403)) (node (node (lf 2214797321) (lf 126455112319016) (lf 2214797321) (lf 2214797321)) (lf 1548349) (lf 139103053766813) (lf 7986864191)) (node (node (lf 725166411895472272) (lf 15033983072) (lf 725166411895472272) (lf 725166411895472272)) (lf 55531042086981) (lf 128108474425541) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (lf 58827831861283) (lf 647239) (lf 139104127639781)) (node (node (lf 11879587985) (lf 16912449543) (lf 11879587985) (lf 11879587985)) (lf 97318457376912) (lf 53332287348761) (lf 8121147447)) (node (node (lf 120409073885339) (lf 138550008840236) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 6510338079) (lf 3285391)) (node (node (lf 1351717) (lf 138551887888456) (lf 1351717) (lf 1351717)) (lf 56630687899719) (lf 128108608643239) (lf 3391803))) (node (node (node (lf 22541129293829) (lf 3473785) (lf 22541129293829) (lf 22541129293829)) (lf 90671650296583557193433100) (lf 123709085556881) (lf 7449960551)) (node (node (lf 12147990675) (lf 125354526933016) (lf 12147990675) (lf 12147990675)) (lf 105015642742935) (lf 6376104027) (lf 8389615723)) (node (node (lf 2214846491) (lf 12214362166) (lf 2214846491) (lf 2214846491)) (lf 516143) (lf 12986944728738332016672) (lf 3260687)) (node (node (lf 99517413499043) (lf 123159530176596) (lf 99517413499043) (lf 99517413499043)) (lf 48933703852041) (lf 66527500755017) (lf 3260743))) (node (node (node (lf 24740957921293) (lf 3473791) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 102762974726248130400632900) (lf 1007733)) (node (node (lf 1237015) (lf 126454307012636) (lf 1237015) (lf 1237015)) (lf 991273) (lf 68725987057755) (lf 14020088513050675216444)) (node (node (lf 1318945) (lf 13893058618) (lf 1318945) (lf 1318945)) (lf 401441) (lf 6913024035) (lf 3178785)) (node (node (lf 56628003282983) (lf 138553766936676) (lf 56628003282983) (lf 56628003282983)) (lf 1044949476249731208) (lf 136904835899593) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 5167947789) (lf 1941613)) (node (node (lf 1695919) (lf 14227767303) (lf 1695919) (lf 1695919)) (lf 401455) (lf 122060220809414) (lf 8121131109)) (node (node (lf 10805780617) (lf 100067101294636) (lf 10805780617) (lf 10805780617)) (lf 8389107771) (lf 139103322218701) (lf 1720442135784439870)) (node (node (lf 2617548835) (lf 15436636262) (lf 2617548835) (lf 2617548835)) (lf 117111747322053) (lf 1062977070778040516) (lf 3391797))) (node (node (node (lf 1613957) (lf 3457393) (lf 1613957) (lf 1613957)) (lf 102815948431523) (lf 1695943) (lf 139104127590573)) (node (node (lf 1204243) (lf 94568200896536) (lf 1204243) (lf 1204243)) (lf 3959840803) (lf 53332287332425) (lf 7986798679)) (node (node (lf 51129505521691) (lf 13087703092) (lf 51129505521691) (lf 51129505521691)) (lf 139100906021021) (lf 123710025195735) (lf 3416479)) (node (node (lf 29140078370853) (lf 14362992726) (lf 29140078370853) (lf 29140078370853)) (lf 127008023060679) (lf 1071984270166999206) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 90673421238059478307602444) (lf 5839167571) (lf 131407076245678)) (node (node (lf 12147990681) (lf 92369446043676) (lf 12147990681) (lf 12147990681)) (lf 12282282134) (lf 6107586587) (lf 1007707)) (node (node (lf 4228112411) (lf 13893025846) (lf 4228112411) (lf 4228112411)) (lf 4228341791) (lf 141302345490593) (lf 3211543)) (node (node (lf 95119098552453) (lf 138552693194836) (lf 95119098552453) (lf 95119098552453)) (lf 99135754527527676485877768) (lf 7047258153) (lf 3490121))) (node (node (node (lf 9887797112474236461060) (lf 10201653272) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3154468903) (lf 12544308438262509879364) (lf 1007735)) (node (node (lf 100615582834835) (lf 98967321215016) (lf 100615582834835) (lf 100615582834835)) (lf 1531963) (lf 53332555767885) (lf 141304224768237)) (node (node (lf 53328528777241) (lf 125356808634426) (lf 53328528777241) (lf 53328528777241)) (lf 680003) (lf 15772475619) (lf 3326245)) (node (lf 96218610196643) (lf 1695949) (lf 1117020816129425608) (lf 3359063)))) (node (node (node (node (lf 873787397950718084) (lf 3457381) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 15906480325) (lf 59930565189677)) (node (node (lf 3288473609) (lf 15033171975) (lf 3288473609) (lf 3288473609)) (lf 401453) (lf 122060220711062) (lf 8389566549)) (node (node (lf 32437539397651) (lf 109962706092076) (lf 32437539397651) (lf 32437539397651)) (lf 4094074909) (lf 139103053717661) (lf 17249042680)) (node (node (lf 87650737709102135901454371) (lf 16913031292) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 125907571875973) (lf 1062977070777794724) (lf 3522869))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 5436448841) (lf 1067481769849749676)) (node (node (lf 1237139) (lf 10201096216) (lf 1237139) (lf 1237139)) (lf 11363716799950764785700) (lf 48933972287513) (lf 13872496543863466164312)) (node (node (lf 10478164998020239958042) (lf 116560312827956) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 139100905906333) (lf 1843297) (lf 3547567)) (node (node (lf 55528894341157) (lf 15302516836) (lf 55528894341157) (lf 55528894341157)) (lf 1646665) (lf 1908841) (lf 3473729))) (node (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (lf 130304007577765) (lf 5839151123) (lf 7449944145)) (node (node (lf 14295670937) (lf 102265050841116) (lf 14295670937) (lf 14295670937)) (lf 450585) (lf 14832853147) (lf 16980599003)) (node (node (lf 10805829787) (lf 125356540198966) (lf 10805829787) (lf 10805829787)) (lf 105015911309471) (lf 1153045214564941984) (lf 3424537)) (node (node (lf 125905424130181) (lf 136353804124246) (lf 125905424130181) (lf 125905424130181)) (lf 114912455614601) (lf 8121032745) (lf 3260747))) (node (node (node (lf 112711552966797) (lf 11543085063) (lf 112711552966797) (lf 112711552966797)) (lf 11879702699) (lf 120960574963908) (lf 1007715)) (node (node (lf 118209782161559) (lf 13087604776) (lf 118209782161559) (lf 118209782161559)) (lf 105016045559979) (lf 68725987057693) (lf 141304224653501)) (node (node (lf 6509830169) (lf 13423370312) (lf 6509830169) (lf 6509830169)) (lf 1728707) (lf 1876069) (lf 3326247)) (node (lf 127005338443943) (lf 1794255) (lf 7449976939) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b6e2b385c30b112b660668ad7803e2b561bd837d07d5109e1fb8983086a10dc1d583e881030994133842701012b4e34b8699128a037c4e84ad190ae1d5a546c99b151a2752567c81f10721fc2566c5f10bd626a454589aa9597007c564c1f905a11da637a8769102a218a563c28307e7058404c43298ec20ca404f809d01060094013802300061dac269850307e52b161bd837d07f2260c22983e695872a2c4b04ac19516274a1f9c3f30252093c159878f057e1cec3cd4abf886a10dc1f6479989f61dae0a087650e721e643f782bf0d1211da39fc73f0ed52af64308a9190721e3a518c9a9152228c255dc66b0b1a2ae64198ab790ba206a55ac39b154e166c06681cd003d2a861128223034207aa195c1cb0585094e15d89f1152a189454586a30656094c187831913ea089c4bd86e106150cae195862d0a0a2a8412b4ab3809e0134042808305961df2558c6c512212abe1f683eb08320eaa556c5751557032c00f4aa98d3211e427d84b915352a9e2ba8a8c954b129c551c45708e92a860a0878f10721d9a54fc5bf0bda16242b388d088f313ec25c8478953b1d5c544c8570ec11e2e42e878a84a71634544825295371544530ca610fd92a6648a80df12452a5e42b8784952b2524540c0df13a90fce04280050f0a0fcc5404a93930e007a548c93903ba26a2547c71d0d912a36066801e9517159c31285c104ae161c544c78d150f213440e4a8592d2223400f4a838be6077411043f387e6048c1194a818fb61d840438083000e000c094822d07e91df60028003000203cc0fa875b105e1df22bec57d0d8529fe2f886c894fb219c1b84a7b90aa1d5253cc7fb101529de434883094eb02241fa874b10ae1f6a539c2d305ae05a40834a718a3e1c1a409c815102529be2a58a6d90b6298642e880c9493118424e457d8afa26bc34a89ad0d8a15f44d7869d13521a7c4d186a112721a544d680df1492230a525ca25106528e639d883714991bde3fd88308afb1bdc461857d05e226b22bec57d0dee230c51c8a498be2295a51cc6f7118629b449c857d1472077452b4a398afa29b449c8a390dee230c38e89a702fe19bc33682c314920c3c19d8571123e26ac14f864906e2219c38a4a39912225fc1a3834b12d61b8419882c30612030452548679472219a37bc57d0ce219bc3368a61134e1bdc1a38a6f12721a6c4d6834d12a61b1416982d50b7e178c0f680ff13562694324852d0e2629642d24827909a209a537c6f70afa22444bf80cb14960b0c198834b12d51bde53086f7134d298638e8a608def29b449c86f7135a1a64533c0df13451bde5338a6d127215f4337866d112226844bf86c50bc617c41dd89ab1202192438a88670e821ee437b82dd093a03fc4a94a6d8afa1a6c4d686c50be229ae172890094cf15f4337866d134a14b438b88670e821ee453389390d361a9c4d689a3112225fc06e80d9019a007c4718575063e05f41b8829f0546247c480863703b229a62f8859894cf2694337866d0a5a1c5c43387411016037c4d184a301ae238c532c4fb02fa152a531c2dd120129864d686990d36297e4d180df12711bde448897f0dee0c3c19d833d123e238c14f8a5b82fa0dc237bc2c30186292a2bec9a90d4a1a5c3518939135a268c38e89a70afa1a3c2308465148a1bdc06f88c28ff721a443346f7934a14b4448810b095e0b7c4a986f7068e0d2c16a896b020e0cc40b183088def0b7c4a986730cde19b438b886d0e721fec24580ef05ae296c52b457d93521a8c4d186a51272037c4618a4314ae26a434b89ad0e3a269c0bf86a313461a9449c866f0cda22444bf857d14ba0c3c19d891f053e0dc43dc87bb0e821cdc433881b0e2a1c5c32486f71355297616180d30c95296e338866f0cda07b410089ab0c92169438a8a59904e2134436457d92fe0d1c1a582d312d608040fc86e106620c1c34986130af9295e176890094ab1b8434946f78d4a24e434b89ad0d8a291438e89a70d46268c33889a112fe149c29689a50936125c08185b10b5a0b4c34986fb0dba1b7c37086f70df20b0c204836108fe06bc210828305120e0c13585870c4a247a529c84d109529462b885e70b6d293e5108846949b19243334a4b83a6079c00f4a498b32291e37f82c2948b16fc3624a4385be254a520c20105a616e42dd85770522195251fc48b147b21b451dc84d0ff528e643487b8896b12d44d2479f8e7e1e7a51bc461092d20fe34586ef107e21a442c4a3594521e72518c89112fe037c06d80cb003e15d42cd8a310b3128ce28286ee9463107c1d24a2f831a02623a1c83f0d15016e044805b0e9221543a14a2d8fa21d4604487350ea128ae03d809894531cf43f94a278f76289642e885a94472064510c86910451e8643487a0943f007c10480bf05ad1cb6425884d0f791cae006872d0e55287641c881e8f871cfc3e14a1b90ba1fb250cc50b0a2e102250bc00d07ea1cac42287dc942b216c42e88488f2f21743cb4a1383aa0b0a325c1cb03b6007a202c405003d11c6238867308f107ce0f9864b0b49284627885290a95283e50784ad09862692507c9d90962269a506c4ad098e232a505c9cd095a273a504c39b08fd281e2e985c913d528162e9895e94070b0c500c0cb01b6072c00f49ff85b627f6170894893f722244fcc2e1115927de16d82df1171) (ReplayFast.packedGroup 6 0x26aa194c0510122094c36282b185d226b2048c25305d2094c18f809d009a020c01280270046000c00080910b7e17b42f985f513e227b410fc5670d4a162440e881f0e721cec3b2879b02820afc26982b1056604a454e80f2812304cc077809b0096087c0248091115a0fb408c81910ab21b2210fc04b04a62b540108329156a0aec09980ef0136046456c821f0322024c24c82ad154112660e4822103f2126210fc021009603bc1948ad904a6046456a8ab5157e0aec04d81870132087c0fb8aa105060b4424cc6c5084f0b6c4b143298096008c0138025013a094c18f8abf01de026c08c8329084e07641108225050202640c386c50d5e2752213c32901de012c0118027004a0274129831f0576008409980ed0186006408c8ad515660144026809b0106000c0008427155e0eb454c84990a7e061c04c82a9044607fc1de848101ea1d543ab87250e5220043b087db0996162c546849b0aae1b1a2c5c09d010e020c01280270046001c001876b09a6140c09483f505660afc3ca879b0f3a1d0439d873d1046207c3f984750cf61a1455586190b152aae4f586450b55126654c831f026604640c8816115560b5424c4a998d4a1a9c4e843298652094a357c9e70d4e1e62194c31f013a01340418025004e008c001800115321abc3b58ac10a0a0ca44968a8f125d1abe15d8021026603b400c86ae95830c7c04e8025004e008c555c7990d8a279a54cc2bb004204cc07680190d4e1abe3628a8c89330b6c4ac432985b60ca456880f284a72acc028804d010e020c0128027000e000c00082530d5e16fc24c89390bda17cc4a38945152b1aac2b386970b12206440d87410e6e208c42485a70d7e121c07a83b10eb61da641787ce89331abc2df8253156601440128027009612640238891150617b456988a511521aac2b38adb10321d0441186490b49126635782530d7603bc050809d00a2026c013804b004212644bf89a101be268c55489a70aab04640c380cb0132007c32581f7043609fc0d685750af217da24cc04b01de094c35785f315a6037c2f685bf0142027404d8025004e008408c80cb152a07543b48a9906f60df41bf8987158a265c1f386ab15b6155440d84990e6e262c42484a70d7d2a6606f81190196075400f8aad153204cc0c8816115922b323b4c9bf13261da400f8a99830e2b7c04c4a958d5e17cc2f6809f004a009c0118a991326247454a8996953303bc02581190046009c012809d013e028412986af0bda17cc06f8a99030e032c04d8021003e192c5558aad013207dc10d828305a2280c18782e11586245a556c3f7086a10dc1d583e6955703bc04d804b137e02640fb821b05c20a0c168895e95331da45558aa915320c8c5604aab924e279454ac32315151da63b489d08d5f014402580211556094c07780a1013a014404d8027009600843578a011271297e39b88490d7d28064d0897f0232032c06f801f0c96268c1108aa903ee2bc44d346af84a62acc07780a1013a026c01280270096008452f8a010d5d288e1db849c8d5f04645118ad30d5e2b640e48221152a0892357c945127a24dc49f8aaf15520eb44a1818701320aa411181fd03fe24c43578946944724f449b81d9156a089449f82a9155202640c389429403075411280df15aa288c5568a0095cf1b3431686ec94bf03bc02581190042012c01380250136027405080ef1566094c52f8a230afe2a8449e8a9515ce061c574809895cf04cc077809b032205845734a95927a0a0404c818712862aa449f8ad903f22a52511c57f01be109c08c80cb15aa192c00f822103ee288c578c1870131288e34b857f003e2abc0fc81fb075a2bc455489d30d56288a578c69712ba2794357c6af1447170c2b38adb1446169a566cacd15db0b844ac4acd95520b844ae4a5f84a603bc050809d0136009c025802114be24dc49e8945156a24fc55489430232061c04c8acd05022ba61418ae785a22a52566c22303fa2a56170893094bf037c5748a0115ce2a0a500c9bf13a22aa44f18119030e2bb404c828104411da655489e284a7046c04f809d00a2026c01280270046012c010876904a622442fa88ac84a716fc129897f127226b452f857d0be217ac50189a913560c3c2b38acd0b12247c40e833b065a1ce44d7896b10be141436986ee84a716fc07785ed0be617d44f889ed138e266c4a48a950ace1a8c1298589125a207439c8765023228041548099030e279c27d814114630c3c5014a0183aa086c4cd89c702660464065801f03ee069c04c8081030e0c3c4f384fb02811da6559809d00a200940138023009600845558a0115e224e44d68a5f0afa075451882c3061e0cec4d785050c421da40a04af18d8a266c4a48a9503aa08841128aad13da1a8c4f680df13362abc06583ad003e07e40fd896313e21ae42b385c10b4e288c2c44aad955a0b0c130859895df1a043774aab911e011c024888511222a0c06f8aae946328c449c4a0195561b144cd8a0112912bb64a2899314012aae010804b01360144555822115cf0a041564aab8446089402381a115ce25fc555893895cf2b9c5748aa095d71fbc426876495d3088c023822501962b543254ae7844a07743628948957b095c55e86ec95cb20e44304ae38736166a10fc1c9055207dc10f4ae183f20b5a56fc2a903ee086a56ec1f90435)) (q (ReplayFast.packedGroup 6 0x27c04e8023000a239c4c3801f02761d8c39b87bb06e20b841a38ac912b10016010804b01de049c06f879d019604640928007013e027404d8025004e008c32581f705ee049434c802101de049c003809f013a01340428083004a009c01180050006000409d87630eca1d9c39b87390e761eec3f7878f154a03d43ab83710e520b841a3878505f228c41be837f093a262a518c0cb003e2b2448b832d14051e764c1879c8c97032c08c8a3103ef2384325801f03ee02640b08ac905c223720fbc1f71506086c11088ed055217b446c8a8b11dd28c6065813b0ec61cdc3dd837114620b841a3896915962532518c13b0ec61cdc3dd834b06e106160e4821a824f0494093804b013603bc1748885127a0b840c289308fe708dc185479d957e17cc5564127824a001c07780a1013e027404d80270046012c01081268e6b1cd43f1413d95d604f23aac6490cd1162e296871682bf057c16440818182007c0e48237060e02040b28740824f049c17488da85930c2418581610b15049e1748885024e0c54499832712961b841918915061e046449e8937059224fc066801f039208dc185808102be1d06154809885930c54499832712961b84187893d08da2aa407689430182061c3a0412782761d8c17087370f3a24c2092c007013e027402880230042049406b8ab3024e25fc4488a03061e04ec3b187370f7603bc1b8834705920b544a94127956628d4456899b0eaa032c093801e8eab266c4568a30824f03bc09d87630e6e1eec1b883470592049a092c0ef00a2026c02581250eaa24e444889a105b606144a9479d8f760dc41a382d4830b04640c2809903fa0b5a3aac125146a252402580ef0136008416d8963133622b44e38119030a032404c801f03ee0b5a092c007013a01440128027004604943aa47998bea1b223aac93911c626b418f86c5027616fc2f885eb0eca26a44d587390d4a159c40e8588824b1fcc00380ef013e0274027804d0136020c01280270046012c01080030002049409d87630e6e1eec1b88347059203cc3aa87250f460bd408c879d01da005400c8a35138e2a343cd89630f320b444f381fd15e11e762368a35115a2a34093cac912c5049618f8a351291001e0278127009a22d409288f7000e1e3606b88d685f3093c12b860104650496027804d024e22d400388d701b204944834127809a049c04e879d00a2230c00388b3146a234c04f8025004603944648aa10fda1fbc39b87390f761e3455a830f065e0ce445e88b7049e0be41b84ab5819e2aae43b88c10c960b0a3b0c2c3019e192a093c79d01ae012c04d8051013a0284003879d156a013404180df11ce2a843f68737101a0b84472887911c203bc0108003000203cc46e87570e521d840938aab11d6046406581870c96007c04c8ac903f20a0c10d4ab581ae2ace47187f3946a23c23cec04d0f3a1fcc558c2e911712aae26a84d30a991fce3ce800701de028404e804d0106012c001800105c20ba407988db0eae1ca43b0812709aa134c3f989430a9a203439b87ed1542036449f4aa18d32001c0268083004e000c0008aa501ea1d5c3948761024e135c2698476953b1fec42c4a99844606841124a7789f21542411ca7710452a560fe80988f3b001c028804d0f3a230c49c88e3024a03644d1479d809a1e744698a358bea1b123e7c32111a91e7600387cf0be617d44f688f112921a9406c879c824b1a9c092484b8d4e1a844eb4801863a0c8449747cf800e1f3c06c86c511e11fce0c581188f9f1f3c362879c824b001c0268083004a009c001800105b603cc3ab87290ec2049c09284d709a60acc1888477146a0afa3cec007009a020c0128027000600044a489ff01e61d5c3948761024e049426b84d305660c4415f879d102a27543f984768f9f1b143cdc9490d4e27523b5ca99127e1a8c4a2474186160c242c5c2890131087e0e68220800f013c003804d116a087c2c580df120d162e010804b004e0094027809f014203bc00380511202013445a858b043e1cf404e809b1552242c43e88ff120a132e170811911f2032c0c3801f0996026239ec87d11fe16fc48885e90bde037c487890d120e032c2b386a3003e162440d8737106619ac363c6250c421b1a10fc04f000e23dc0278007043e0ba4488421f863e162c2df804f00a2001c480809d009a020c01280270046000c00085e90bde243c10f890c8b17008402580270136013c04e80ef000e013445a80a10b151b1e489825311e9162e558858b01be1abe17488f68b172ac443e890511fe241c554890b0232061c04c82e911ee032c00f82e111f2132e10182d684a7073c194409190ba1d8a003cab300a201340438083004a009c00380030002024446182530b7e17b42f985f511a2233c54a88d284a7013404882531172132c010887711821b14469804b14ba0b0411080d3003e07e42acc2e11175132e048804d01421b1446988c90d32094c45c80511566027c04d80870106012c001800105c203cc243c8bb0eb61cbc3e780ef090e0b441108223050607541564487800e000410088d10d5617243248669106220d43a087391046212c2d486bf090e0ec224cc20104410ca619d82c284a7013404886c505d2234a048c05104a6024415883290b7e0244129831f013a01440268083004a009c0118003000217c42f589a9043e) (ReplayFast.packedGroup 6 0xe9e1bd83a687530dec1d446538876194a32ac43b0ca9195e21d86568a7b10e429e43bd86fa0ef21dcc37d0771196621d865887770df41dd4b0380862c0a3b1c1470ec5059e21c816696d710e421a8b6a96df19242b385a48e9f1d3c04447278e4e00325b6c05d04351ebe3d7885d10d52dae2ae89ba8f6b1f143da47ad90d21eb2563c0af158d2da62ba81ac96cf040416a4b65855602623a1c8690e852d8e11b830696c31b8c18347878ff6211a39ac23107ea1cd43c34b5f8e26149c24b4b5d894e13044654b5b82060b525acc423084a09aa5abc1d704352b9e57386ee96ab03fc24f4b5381322d46022804705a12d3e35585c90d7d2d3609883089697116450b4b498a6614c453a4b478712160a3b7c76f01112d162a483c109111dbe3a488550edd2d0e3248978968303f429c849e967f1b34377482f87ee0ffc292474f905e1d3a59ec4b90982233259dc1af04dd2ce625c84a713b12cde4ba852d12e50eae1bd83aa964f2c9c1d583ee966b0edc24b4b3380fa075c1364b3181f2126a597c45708e5297e21d84370b75216e52f885a952b0b5416980fb15292cb63218714965701a408c4b29837e06dc4864b2786f60df41f24b2581fe0462591c765108d2c8603280b4963f1bbc58ec68108dd2c6e22b848c963315c42da473d80c61cf258bc68908e92c560e4823704c92c4e11b81ac8a531174294848896231b3438b4b0f8d5a1afa3e4c8450f912c363568b0b8ba61afa3a2c8450e892c262fa8b0780d20fba582c49d093e119c29d4b03815200ac08b806a9603288442c4aff8da613fc37747e38fc60fd257ec7210d852bee30b870887e70b5c16a828d07e50f8e57980230ddd00be01783e300d52be634e86830d0e1bcc40f858495ef115c252838908ea2b3c2c14af58bea01a41f54af38d3e13e42394af18d0211ca575c1ed05ad299e1c48a6695d30ce41614ae7804611ca572ca870b052b7e3768ad9949619aa569c1f914e52b461d785a6959b207c2c14acb8dd6207e572881e958b1a74561c6210dd91d7e426875e8e971d2c0444ac1875e2ad62b385a2956701fc1364aad81121f9442a874895531f0c1b8427f84fe0902550c20105a5287e00c80bf143e0b5c14682d48f0321343c04a9f88861542546c10105ad1f763ee83f495172a6c5004a678ace160a52ec68f146303fc24e4a2f871217542c64a1989f62802501c5890d0a11d2500c4b7071211c24c3c34705a525a607f82d4903b179c2cc481b83f20b4a3efc3a10b391cbe1fa872f0fbd1c9634787248fef0e7c2cd47ef866a08e4136473b8e76077c11085990b36107c01783a48fdb061c51747db81fe0b5a3ecc5e704391e7617f83428f1f1a74573477d8d260c34231877c8f0b0c1c18286e50efb058c09847678d6e19242968669091220c43b2c8690fed1d8e06084df89be04c23b0c5d30c421afc50a86ec8eab17c439ec1df04411cee0ef83a30b3514de29b8467092d1ce6231847e8e6f183c34947298ae6165a030c061073a0faa392c39708fd1c6e39287d907e91c66324852d0249192e34b85670b0915561de85ed077113a6304865505220a2c18344cb8bfe180c2c1416782ce139429d448788ae122a17cc1ed040227c42b386b10b49049638d86770e31014636c82fa809f19f43418716809b25240dd89ec804f0a3c14282228047217c003c84d0fdd0006027800105f2013445a80d7009e000446b8021009e000443e88ff05f2014402688b5120a001c077809d0136009c011804b01be241c09284cb121511e622a849a85f30144000804f0d5d07de0938099027704ac1af8308824f08d40934051809e00040108027004a027c05080511202013445a8911027623dc39e86c482771b142df85e90bde243c48685670d4a162440d873710661d52043c39b0b2d020622c84f308ed00163248664800301340028051118628d446982e911720004187808111aa0c9450988b6810301340028051118628d446982e91172000404088c9118221dc1878a5c8103013400280210046026c04e800700a2230c0138a3511a60ba445c800110ee23040fb8080810715d42cc408188da0c3c43b88c1118e22cc1918315024a22dc45e88cd0dc203a4061808106120c2c11a8239013228640b6870909d218ec2044001809a00140138025013e028402888c3146a234c09d88d50d2a00042df85f3119e188454f8003957219aa000c04d000a012c04d809f00a2230c0508a3511a60ba445c813b11aa1a540278087010a020c001800105c203cc3be848685931f6c1fa413d8d9a1bb209dc005009a008c003809d027a04ec4598877118201444618a3511a60ba445c81f7867a1d8209ec7630e6e1eec0268005013a027c02888c301de28d4469837105c20d1c16a88ba824f0d7418341258d3211e427d813c800b049c09280ef01420274028809b004e012c010800501ae238c5338891134225fc35d8aa9134e15545004005824e035c002415f8e6e1fb423a4005809603bc09380df013600843ce8005061e057c43c8323142622020afc30f02be2384501415f861e032c08c8315064e280c2018969133e1b840af813105910016025812701be0494003809d004a009c0118021000a223c023804910f22264541813b0d32229455787650bda1ce4454881d15b5001601080ef024e037c0658125000e))) (q (q (ReplayFast.packedGroup 6 0x13ec16b88d7067a0b0c0d08035019e1f5a5edc2e711692f66009801d00361f5a5ebc34b1721005600a8bd2817305dc27d844301712f562218a8a97a70bb446a4bc98c4a24ba00ac01517912f4632486b10e252f3e30c85690b092f3622c84ed08e52f2e32386190ccd0d5e1ab871697930bb44694bc78d66277a5e2c09301160aba5e1c64917222f0637b8666977b1b743178708802b00545de4855802621525dfc7b90ff62ec25dec2ed11912eee2de89c29317004c4c54b9f973e12725dcc34f06a21cc25dbc71b0fc92ed63f88a1d0b112ece4a08bb18db20d2c2c54b73927a2dca5d7c1b90b092eb616982d702d22eae05f8106975305fc0ba88ea974f255c00e8013003620a25d2ca1b08e1005649b8014974706e4312858517432ae43334b9f82062e7629d8496817302e43344b9b902620ea5ccc4bb09f611ca00ac2ed00292e5e1468208972b1b642c54b938ae2178c2cc4b918db22e025c7c5ef0d892e360f18328851f16d42dc828f0ca90056172801497171c4c51e848897130a6c312844315751da627684f70fc51d664338b80802b22e400a86c28bff2adc4198a4c817320ec4098550802b22ec45e871d119a1b641a580151196115c35984a30a5a1c5c439887110de1ed43c988130eda121c24480ef05aa0b5c1468361029a02e42d08209003200440d082c3067a03a205cc2a306961b6445d88c510ea234410280b901e61d6c3ac876907661784221854f0cd206043268730817302dc15c80b910720bf418783130586078445b40158e3a005446885ff035e0ca445b81b9170a233a00ac2a3119a168432485cd170221bc3b686690cce110c46186c50bde233c31288b70652073c0f08015107117fe38e88cd11a22e0c46184b70886178424082a3118a21d445f8b85119e1a8c1c483b510762084438866b0cd2280c2c485ff0c4619343f886790e9a1c5c1ec805516ed0ed61c486a3096e110c3b98a2907a228045018475076a13b427b88190cf61f2c3fd8715170f191c1644b858bc61b122c5c6b30b152e0e2f486c497031ac4324871496ff1f4c41a4b7d8ace169a5bdc4f716ed2de63e9886c931f004c4c74a1f8bd216da4c1c0131305265e4e38a1f132d2dde295852f14e92dd622d847296e7007400d801310292dc607080cf106d2d163128a2e9673073c1614b0f8a7e1c82549c5e9134928b62208a74943f1c1c38586dd0dbe18ec009499f876e16d4348849693371fec38a49978e0e1c2c36e86df0c76260a4c9c3b707cd263e00e801b1509262e00e801b0ff911e6293847890ab007442a4983803a006c41b497f88e215441c1843d07dd10be2178a2d0769254614f866a926f0b7416f88b49183230446c831311bd24763028a7491ff178c2b888e18b36166420f83a491830c54191891891530ccc03d826491430a5c30d8a74913b1d44404489985560aa45a94891839207e416b82d301f60d7404c80650556086a447c23716c20072440c451016912d644084b51185220625884c9119521e62b9869290d304ac1af830490bb15ac3a148578c42243242ac01b1085213611a82370f6e026200ac015143d07de19981f6908b1a54587401f9142007a420c8b1108120e643b8838906f22b441b4829911220a240ac8851029210e44c8a92900f227440348039152200a3fec8790ff91f8645287e08faf21f43eb47d591021f523e6c8910f99155621b855488132254204437d80920df21dec43707790ee621b83b8877710dc1dd47b7912a1eda1dac42f07690ece21783b2876310bc1d843b586ea0ed21d9c37507650ec61ba83b08813223c204401d803a1022009c0130811006e00d8408803f263c00f4841933e007a41cc8c1003d20de4cd801e9053254400f4815926e007a403c98b003d200e4cb801e8ffb238400f47e19326007a3ebc8ff003d1f5648e801e8f9b25fc00f47b79306007a201c403003d0df61be801e86ff0dfc00f43f987f2007a1bdc37b003d0e061c0801e8e671edc39947ab8f6e1eaa3bfc7b70efd1dde3db877687eb201c1fa400d900e00323d3c8450f4d1dee422877a8eb321143ac47c5908a1f32164c85705911c9e42b872681132154044427d8f8a09f23c1c7c50f051e463e287908d17213434547d3909a1f4a3a4c85d0e91057640a815c814f20540534793902a1ff23b9c8150fad067e41c819e8edb20e441b4753907220a23a6c8390fa9136643484d88d17210c345474990821a2a26cc80309b10fd63f083f484fb1e4c13e419f8ee6067a0aec76d02b9029e3a980a681131d2404447318e9a0222006c73100191cce399800c95ef12ac5a24a1f8036287a39dc0130e751d8634e876094071a8c5014ad58d462bda274c43b09d12a9e1c08aa6955f2b54557405b8076016a58bc675162d2c3e2568b0e945f1a8c5174b0d8d2e2c320f9c6b903e51fbe31987ee8c97170c325455586fa1552040c69f01012a9634c8aa4950701a45414adb8d2e2b6a0fac03f03e903ce01e80f2872b0dcc1ca4535886214d21c9c3730725016601d805880af00ec02b43b580820ed21d9c04107650ec602083b0889710b422540f5807a03d2017c043005d0e961bd83a480d7010c0354453886a114a083c045020d04260228108820b0114082420b808e082a104c04704110836023820c94172ce4505453b887214ea235c37f08d5) (ReplayFast.packedGroup 6 0x1d4c2448c798d0a168a63bc5770d2531d626284b7117a30bc4b84a2d889228b201cc039074931ce0ea832898e317ac3604823904619a2637c4430bc219a2636c44318d131ae312866698d312dc2a84c67943611ca411c8230b45318e2d1882b104e1e4c436848918c31a046134a8b898a110c0bb84fb15151fe650d87f898bf17ac6284ba598be2e9463089330d4e25c406e80cd150931865d280db18bb032c5424c5b81a6039c5424ba598ba2e944be869f12e21a846318932974b318462d88fb174a25c4633896b0bde31a2633cba512e21b0c38e897518c2316c47d844318ce25e42f18c6992ee1a9449980df1891319e62d88fb054631842df86710cde19b43248669106228843fd82dd0b4a1c5461a894c974b1b0c62d88fb05461c744ba8c610b7e1a9c351893312ee15d40e985e30bde0b0c4bc896b067a1bfc3248443096e237c2ce866909f60e0c5d28832973713ec22184b702fa2e6a632c3af1715318e06f8c5f98be22f2630cc5f117a3184362897a98c31a6434d897101be24ca62fcc5118b7316c62ec97b0d321a6c4b8893301be0bc445e4bd997b22b2262dc88d0d8a16fc2f585f10bea25e44bb896b07761a7435286a312fa24cc4b880e501be034c07388df117a2a1412989190c4a05d4338866f0cda1b0c38e89750c9213142218665154620c44b987fb16bf11845af4c598f2620aa62bc2d7172f2e5c16a4c558e3a1b0a629c1db03962a125cdc551173619aa628c2ed11f5313e2b88692989b07440f28404989715c42dc4c4985da22f2623c2ef11f5311616e894c98870c8418b89328c030c5c3004c418232062407647bf86e219ac3b687be944f0a7c3148371144e1bb23e5c67b08ae116c2d387270f960ec261fcb7305ca0ed261cc287187130f609683089873069c11f4aa38d620ebc29685a30a9e204c415450387121a8c2b384bf0d6e0ebc56a8aa30fd61fc4510874d0b46196c1e844d185da244c2fa89af0be227bc1c486a30bd627cc2b384bf0b7e05d432482e7129613444978625053e2e842c144d18d46159c4e4899d115e30e461d897d06962f5c36c887310d61f0c3da8a1b156e0dc423a84710b060a5c153868909a2140c30c82fd023a29d261dc1d5065a0b0a61cc30f063e284c4a54c3787060f9a61ac1ed130d30ce1768912980311fc01b83a68c3f187c6004c3188ba117c50b4c2f81fe2922616c23d035930ae37b8664949704f452586668c030c3c1908325064e24cc48c88df0586073c3004baf975e18b4614ca1d10c21bb2613c6b30a5a1c4a612c6ed14961992611c1e315d1308625b8471179a0e1453a4c098d3e14146048358975f18b45d74c1f8b061a142374c1d8d3e11642798c070ddd0a6e314829b15bd306e37b86689833078c0f381d3182f236406787d4980b23bc0708c04982b23740708828982704042348a22954712a45514c118d3e12ec27c8c090dd529b634f835914da3042597c4a9165d304625f844302ee29da607c9390bd2251a606c4bb15e5302e51286ee82ab048c0aa4c0990be001c2384c0790be001c2374c0591de033c4014c0388b611d2600c569175d2ffe07080cf10852ff615c845b0e910d66369831b14650566164835902b229d25fdc62112ed2fe654b874a97ef15e410285b697eb08142de4bf391d60ce449344c98992268a5f8c8eb17df033c070801e8a03140431386ea97db0ddc1b9846e8ad71f9422541b18ad606c25f5c9bd1322228c53a46458c8a168a5f4c5750b392ab6556844a97cf199c321861497cb272c00e8013003621025f1c5270e2d0bce17988c890ab26cc42a4be183da16921adc6ad090d0d661ad83590e9506c60d885848c03033c0708a84802b0bbc00a45078cd61804224874a899f133c23984130a0d2f7606780e11071217621684330cd1201619d833d11b11f1e1bf83810d250ade3f1871b0e661f1c15b885d07291cbe22084f70a91104e239841308e9141e39788050a0d180e301871297b30d1c5c04b8d86ee0dcc23a4b878c6e1c22267c459099e11ca5bdc53f0e45055622c84ed0a5613620a9c15302aa1c5a3fac43308621c4a1abc6d90a5e0d5a300c66b0cce11045c343558db20d540acc64d0e29005600a89131222056449b88f8876b24145ec419d90de1d4c2d1415997b623dc48388b50d8623ec38e890b17c205fc25d8bdd033a24040ac86a3121a0ed436241598e3a242c0bf84bb17ba2f8443d86c5076a24340ac87f4876b0d2c2f1890f17ae21cc3e18371053e2e3447a41598d0a1a24221834b097605fc47e887b12060e242ea815917ae21cc43588710f861ed450d8ab710260dc40288a010b06153c15382970c022dea0acc5d507121a14221834b0db212ec0bf88fd10f6240c0ac8371053e23d419481af0b120ed441041598cf61a2436c87b90f7a1eb43fd87d300a20bf438b871507b20f4413c815900a610ba5f0c30f06260c545efc2c311ea235c01a80cf04a61f5a3fac44306960e242ea84750fd61fd43f88a1b0ff61f0c3a6880d17ae0dc41e8854f054e0a5c297842e833b23ec36c82c511fa240c1df8b83171e243c48685c117ae192435886a30ace21ac4378ab70ea6168c2d283b103da1f443e282d305ae1dfc0b4836104e207d40ce81970e9216145e784590c461f725eec457176214b435988710f26204c245854b01de)) (q (ReplayFast.packedGroup 6 0xd1c1ae81250412149c00c80110936118462041578ff61d9436686b30a6213642488b1102ae03ca5edc2e517b5335e17282db11f13356483890b09462422669c45107dd334629e855c992b0874055822096cb0a0c5b2473789fe29ba063c2d305220b5c0638c950e6e1952667c57103be07341be85b894070e242ea86691066286c55b8a02999b0b9c46d4ccb85ce250a664c2e7127d262e472898a991332242a44cc78d9a1acc31085d5174a191c326869d0dda2c0442c843f088e1fec5a48716998b209c436882b0f261acc24486810e25318e1d786b3095614b4631867f0d0a2e2a661c9c70c5e18d44c14cc18bda0edc2dd4be58dc21b945f24cbf85120a340d64cbd83a60b0a18cc31905f932ee23a86850b0532e6278852b0a9532be07f849a89eb13d46574cb781f60462050c19d05d225ea04ec0a1013a153a65aca4f0b5130362e08b4295df289450d84f915de3032655c08d00d52286153862711412fee2b2858297831c5c53c854a820b11840824ba597821c525a1cb810c922f020cec74712fa2e940ce88fb0d8a16fc2f58bfb12f21b345a18cab0dda292c42c836718bd32ce2f586c497f71d1c4be85f117f532c62f886c4968717ac5a14caf8da21bba656c825143611ba655c7470c0225f2622c6210b1906760ce8c44983b192460e4ca98b4e329e3a987f095b32b6437a4ca589d611ca0cec19d0d85328e543885f0279319622e85310d6619246324ca1869e327e1a88a748d9f186c3674c9d852e228453a86cf8d9e1bb264cc64d0c8e29d21f1c45709f20f8a537ca6f0ddd32562bb8654992700ac01a822085b3110c2e58004833b067416c4c8d8b821612633c85918bf1fec5c04c518bd616ea624c29106c130461e5847097eb07b42d442d985b225ca5bfc62107123042587cc6710192c0631085d515bd22361c283d085b31b143a3897d0c022e94366888d068e0b6447d85eb0be225e44bb8b810c422c3a4b6ca2502790b6616c8c48911b323416c88bd111a25b458082d2961f2a7409e4b0185b222f43a3897d0e423234580810112d618045878971146e11842a9847f006e2a140fc8c50961f16fc3a3897d174a0bb447d85eb0be225e44bb8621027a207c5334b01993a22344b6cc5f0775222e24f853919310b6664986c5191a32540cec6c5191a25ac2df874712fa1b343008b0f174a222c4b3896d0d660b644bc83af0c922c044bb85f111f60a8c525861b18b6189c02a8b4917161c4c342819c80ab01542238bf516fe19a262dc649069e07bc60ecb8114b216a2580c62115822c0409e42d98d661b14646896b0b7e1d1c4be86cd0c022c3c5d2888b12ce25b42f185eb12ee23ec31082a3027a292c56f885910be19343238447087e1d943fd8a8716922c441a3835114ea1174244848b078203bc60e858d05b2316c4b84bf58b960ebc1eb4b6f89360b5c146816d06c12ad62e086b10c922ad25afc5c116dd2c3e587897516be22f43628c8d12d62fd44b884a5192b25cc07f8c95193b127c64dc53905aa326616b8c97851a0d8264ac88d19292fd63628c8d16be22f44468bf512e603fc6178c95877616c416b4bf58d8a32344b5874712fa2d7c45e888d09020ee45fa862112ee17c447d80df05ca24ca5fac5bf0e8e25f43008ba517ea25dc2f885e311f625e41518c8a97eb1d1c4be8601174a04f442f8a8710b228842df86cd158225e42f588fb0546292c56f8643078e16342c18c5b0aca2fd2560c6b30c922b02646c74712fa2e0c2f785f512f225dc47d862119192c3e3a38b0e96bf1d1c4be86010e8e25f45af862112ee1b142f88c5096bf1d1c4be8ba505da23ec09e86c510b21fec3a3897d0d9a22342fa85eb12d60eec4bc84bf09661ac4324897116be25ca649c7470e41324627f8b3e98b706ec62d8932991b0a8c2df8ba50c02322e3248a4a85b3081416c4c758e121a342cc4c5d8aea166c2cc863507492e8e221854e820b127424b816b017e0412596c7fb16591bde09286f718dd2a8e5c0867f0b451d9e3308a2d0daa1c523a3cc5512ea22343a389790d8a16fc551896b0776110c3b38ba3129a0b7416f834d05b623ec45e89330be225dc63a8c5d123131d63248ba5053e1894334883110661fec55b812514ce149c51b8970974731543a389790d8a16fc551896b0ece25d4221888d077619244b78c75166e03fc08088bd02fe0bb417388fb1266314c19482c312320cf414f88df0cd202e441d8971102628dc293854e966f127c582816d16b52a8e36285bf0e8e25e43248ba50bea17bc47d897705460bb41728567117a24cc62e8ba312311d9e4b986b112ea322c25583690b9625d422186b10c9225cc59b83af15460d9c3428766947f0b4c16b834701de28fc09247478e8e3232647c20105ad00e65c980390b2d1d1e62a8975174a1b142df85e30bd625dc47d82ed05ca22f44998c5d123206e45c4838901be25c203bc0890e8e01da62ec32903c2094c62e4c8d970625aa645c97312ea12ac59b4c1b869e193414b8c1b02491cbe27b83850e5e3226530846e98fb1b5463e4c8788ae1222642c0ef0231320e230847e990319245c081250daa2dda63fc4430ace188c1c380051572160a63ec6d714e931ee435887110de2adc3b9876d0b120f6433481af00960a4c10d4b378c9225d44b98b370e320ebc438886f0f26) (ReplayFast.packedGroup 6 0xa041064d5b84720c2a084c6330e09022e0458065021204626acc5090a2200726aac6a5071a070c2c44d3f927221dc4a04cdf935221dc4ed4bfb87ca16d41c18bfa999b275423089de98ff159c2e2858498f305b4270853a891b172c1d78765144231e42464c4b85ce2c7a5cdc20114852db60eb8b6c963f014c539c2f112911cf62f9873c8e530e6c2f987289487179c62543b98c5e1c12029c2e700a50a3e69b8a72807315c42da828f07fa182401c410f80920ee2063cc9500d60882029ca451a7e25146aa85670d62192402985a503da042c58f8cdf05da23dc063893d110a220c49a893b088613141df853f173624fc3b58a43071231fc4a58ac502fe2f5c0ce86e11aae0b4c0b4834701322e04092809b0d021b545bb82970cd220cc6668ab70c2e299a029cd550c9234fc4a2810b163e337c17688f7018e221444189351276110c26283bf0a7e20ac5108773102620c400286690c32188c5cd893f07120f64029810f17460a5c5bb4d5783fa0d741694d5585da354e47b8d439966251a063c885077e25041dc8877128e17ac10085bb018e29ca666c8331076286c4098b990aa2333427583370e1134fe1768cb111ed34ce4098ba29a5315e41c04cf788fe00dc05f838097c328845f082d299bf337c67accf505da23da67ac10b17b5337e51a8d3298f71a940df862519192e6e36284610be217ac1dd8b7f946e2e7c1fd84db18012c7e08589f6958b159c4378c7b0ea634a2521c6cd16fd1fe63fc86c290ef172c3248c628ff327dc3fc81db10ee351c2f880110056324c01b82250b360a042b8820c90ef27dc3fc8a3514862b140ce8cb310ed2b162ea81db05860cc40738ce31a7e1b34310869d158a12fc58f885e90ef350c43b8a350776290c2ea87f913ee1b6416f8bd710d621c44378a2510261d4c5628ac112ca33dc38e8af319ea04140bb84c5088634fc27d8550958b354c56247f993ee28d43fc4867953a2e423fcca4305be1fe46aa872119ea2bcc4338d470baa31cc66f89170c4a0c8c60f8b9b069620a40ce8d2f86620caa433c2c3061e1bfc19d83311726337c0ce8d4317ae219c6974d5594861c746718d1b1aaa32c46a34d5585be1754310869d0e8e35523fcc2df035e072c0ee81d51052351c66f89170baa18943fc8b9b19ea1c746718cfd1aab32cc4b04b9b85be14fc3908af31736034c69f4d5383b6346a6a8c5c516f92b4e00c8ad29a9f11a408084a0888b11140c085509a9b11142a74ad18b8a159c56847f9861e0c8c3fc4d4b870e0e3450b487791120b7c43b4d49918e0b7c4ab4ce18a5a162c340848882d30b5c0b482d293ef33844fb4d4785be257a6a2c8d5064222e26a1c2df12c1350607087b69a7f0b7c4ac4d3d88d61a4a60fc17f08861efa379c6f310be001c5438c1e9a77175458fc389000e2a1c65d4a678d46299a56cc1cb03b60dfa1b7c443096e0dba53bca1b144a2c7a1b7c4f915b20fa41b78863102629da69cc2e7129534de022804705ad34d610e8c95055934ce17389389a63316424646f58c4230a4678402d843a00b4111405d855601740eb82248de302fc16a43e98dea19bc378410d895e0432031c063073e0fa2697c34b02fe0dc2083c6290279031606281069a5b0b9c4a34d2b8d62192431085c1181a199c1a3883105a62884694c1ed19cd28fe3598a3e9a4f1ac41a786510e29349603181df0449348e20d84529a431a8c587c17d09f62c3a68fc1dd058530363668621181934760ee8ae28d931c843644d1b861e0b0a68cc4571a250436359852d0219345e34e8621149533f634e8cfc9a2b2ae42c24d138a0a2b9a688c9e50eb31d641b84d0f861e0cc40ce8bb1069629f2684c7e1019e23b260ac6e106620c22579c8dd067a1fe646e80cf0586072c60a410d88ae342408687f915e5247613c891c9a1b0da45374d0b864a1e3a1f1c4a30d3e0f8c1614d09895e1a7c27c8d0895cf1a7c5734d098a96203450d8b2e9a0f107c1d54d05853e249267dc4570d6e14b467d864903da28fa681c29f1245340614f892a99ff0a7c4944cfd8c42328c6784cfb8c921acc6738c61104e03bc43682d5068e1c623fcc7f9090d33e623f80d306f5337e16f8cde99ef0b7c4ad4cf585be2572679c043008e088a678c69d0c4232362b38c8c961f2c3c2a54cef953208324fbc9f7117533a631086cd19d133b63588b5e87c70c3c1f14ceb8a5a13ec5e043598d3e0d62674c6eb0d6233a2670c2e719c133a632488591442339a630c52d0c92339c41588270f2621b4630848a86a70ad41a982cc99cf159c2e085a499cb339467389cf095e2732673c4bb09522762672c8c9119a128c4654ce385be2592670c9f71261337e14f891699bb17d4034822499b70ddc1b9847682c70cc41a5897a820f058c083488b840a0b5a26cc2e91222136444586c499b300ac08c488b8b7e0ba44888cd717b603fc15d887d120a0b5c16a828d13362cdc617849d093e1c7444585570a72212c234891302320264190802b01561f5c07681a1040a069c48788a90e8e18a447a499b8b620eea26cc2e912221b1415d8cd717b60ba448884d912262e3c42b8321121a1a942df85e9121e1d1e36686b10c9204f4525885906ce266a26ccb8f121a03fc43e89050e3a1b145c18b37121e0eb41f08649156a0464413886d17ae1d1c16b82d507e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2c5415587408a3b0bbc17580c513e203141998b630d1a34ec447863901ca01346c189f5129235cc4f642eb85d6360c062871e85d701ec199801714e222a428e816505d62d9458a42eb81ca01ec1998a711a7608dc6be80c513ee06bc132829305d6013448842eb8d5e0d1c1758945129630344a349f781ca01ec1998a711a7608dc6be80c513ee0ccc69d823700f635f40728d7f128a362e172890c9aff03141998d3b046e01ec6be8d650c420bbc4894d6593da18844fa49f7866629c44fb426384c60b944a348a98666005c69d823700f635f406280e5158e22a413582650c2e06bc4fbc34713ed29c63708a7093ef35d44fb82ef13e927de6ba8d6f04c627c4175894684c71b341518b42818b1b0c062801701ca360c11b83331aca1a3c1838d8b061605941318d8d0e42062c6bf89f69b1b005c69d80e51b06362c6b2868f046e0ccc183830b02ca36446c6853d15fa14542ae4d8d815a36326c8c333018a359411b868f060e005c6c5830b02ca098c0728d831b1a220457e4d8d83ee03644fb4cbf921a30344874a2b87ba16dc1de42638506098a23ec3ef07ce17a41de4263813202ac05986c50bd20ef423e83e6818b08dc199801714561a443478307061601ec0b280c503922c541558cbf013103161998d3b046e0314515868f060e01ec6be86910a2a362c1318d8c9afb07446be826c84c708dc183830b02ca005c29e8263158e0a0c2ae80b30131098e11b826b04ca06841314d8d8bf21b123efc7fb0d9a2e02062c0d90189165615188f6818b0ccc2ca80e51b1608dc18280c51b1918e60e886390fbd363616a89f68b2b0ccc03d82371b1a09b40d08595002e2b1c28e81650506362c00c828f06c536362ca801700f62b1c28e81650506026415583031b0634ec1998d7d1b1a1c846c885f90d8136462bc820504c5363e366858a963f2c7c45c4d8d81ca27da6c5c4611ac936266b685d51219147611b8d3b0666052c5b0851d003935f63188d7c9b0b0b744ae459580f608dc1998d85115209ac1328595034206942fc82630d1e3592131c69309d2098a6c3c10f0b79098e2de8461021d01ee11b80171a760ccc03f807b003a15ec5b086e302ca07dc1b18cbf0522098c30a48a9846e005c69d833303922c54454807f003a15ec5b08cbf02ca02626c2c6c91b0734ec19986e10a3e1c246c0c63b0c6600726bfc2370666005c00c8869051e0d740d088a9013135f631c801c9af718844ed4d79921624044848877121d359669d8a2b1aca00742bd86e30d2535de5c089469aeb23dc4868913121e35ce1908cfc9ae30a0c1b14d6f9ade175c2e689ea9adf24342e0890e956732fc1b14a2b846e005c69d83331ade2acc0e88575197e35c41d0801d0c622d841368165145535c62ba81d108fe167428e863100392ace6b782371a760ccc559847f0a3a051c5b0801c956708dc199801700220e9c20f841d08422acc13581a5158e052c18186929adf08dc69d8333111e147406c80e508fe107c55981c91ad62f6c47b4d6d8bae17844d44d6b85da35a617288b89acf242c17289429acb0e5c28e847e9a971c1421187069a770ccc09786e50fe5347636b852b0e26196c2a44a278d460e245134a15942a1e3a55ec69d0c5a06e455e4b618dc60c2a306c60d16c12cc62348b3099f70d344af4cdb8a0a115c2528ae6985b20bc5b546f38d8a16fc16080df01b6035c0658d37170a1bcc19686e7040a15e43cec16905a606b414483608dcf1f1c20284030dcd1bce1878d370f3a21041bf837d0ffa210c3e687e10faa1b343148a310a0a0e2440384a50de51e76102857905a61e740d6476f8ede060a5c4c1a110812c4e067832b01c2210257bc1cf03c221023e5c57903922c4a2cbc6910b2d1d9e216876682b31ad40ac44cf894633ea1bbcb8d099d0dbe34f836e854b0ddc3e54055854a0152513c1b9171122461928a268767005c448427b8af630b20adc4f90d3e1b3437788590ff6309c251876508ae1acc296848910be001c237886310262bdc2c5827b090e056c219803d0a96152405187310f8a19241d942b786e60ada64ec2a7193905663fa81589843336c610415788ba055a267c431099d1f2e34287ca98c31adc63046f38d3e1bca62dc6b118b501562f08054817312fc05c4b898bc22e2267bc3731a9533863598ce099771a8c65d4ce98d4a34ea64cc433193128b62168a2c96031a74580472f896e1cba5a4c43116912ebe34e8bae97171acc5c54b7788622dda37ac69d0de931963488cf694ef1a7c53b4c118d3a33a21e7c3cf182131760088c5c98631b5c6324aef8d3e2bba39ec3771861140e2e58502802b083c00a43f39a6e0fca39dc73d0e75333e2f38cce95a7005c5694aff86362bfa560c5f31a391b6e2e08ac08a031a7c28041558db605525b6c2ab16d9299e2e28a6680c717cc0314d258be634921a9c6b506a51fe608587f886b7129c1ad442f808210ba5ffc0e517fd2f7606b8bdc931f25bc4c74983938e260a4cdc04713352f963718be48aab01242aa43bd80920ef21ddc049077525ee0ce897a910301ec440464588b2116c39986449ac7069c10446458fa21f8c1d886449ac31d443b44d5f817e04626aec5670d46115c1d784a50712169c653cca708e928a625284570d46159c2e283890b1220864108a2908e91d5602f8755044a) (ReplayFast.packedGroup 6 0x121c6c5c10cce20cc55b838d07ba248c533891e871b24fc533893882a324ac4a38d0113a627944d581bf145e000e2ea8443000501de27485fd1382229c49589471a0227944ee89ab063a06fc35286b30a5a175422184ab0cd6306c418883d106620ec3b28791156e204c24582570b1a2e8c0a8838d030201da2fec6490bfa250c493829f07b917f63248d3f0bfa0f74291c523124917f614f8d050a4721dc48f44e993d6337c4f1442983ee0cdc370801d025e143c1858709034e08ec181c3030c7d09ee2118cb3139627cc0fb894b125e0a7c32483dd13de15d40e685f10b32166c20f864104f607e413143dd8c4a0f72211c32f06550f7663d85c117410c0e0e685f11a690abe0e68a6884db31ec54388350b8209ae312829f1499098e16d896484bf05a46ab80988417280c10e41f7866601ec4fb80b503ee082c59c80c4841723e429188f6837723e41708910815f27f4498407b86662ce403d40ab8d3e1a744e8407b93260ccc11b820b00f621a41318d3b1afa1d0403f826b046e0ccc0088d3b00f635f410588690e82097c131807f03760d1c5b1868d003206bc13682af1a0e108c20d80ab015e03ac16a80ff077a14f41f3855d0bf235e436282ef009909ae3b582931ade1ba46ba82e5128a251c31082658bfe3232131c333046e01ec10581bb068e09940d082d283770ccc03d8237041621a43a089931a7635f459c86e9037635d4131862105ca25120ddc333035e099414981bb0605098e6b786e904c635d2105c25f13260ccc00b8d3b046e01ec6be820b04d610a456383dd03921d04136812b1b050f76135833300f634ec11b8d7d1326082c19983dc88532c541ee426b8416264c37483331a7608dc03d8d7d060a04ac3a088f9069a0c0c27482648417083c199823700f603140e78265178a082c0d6868d0851082e140820a84bf0ccc69d823700f60074447857b0dc6097c13586150506195c12f8237066634ec00e8b61025602d4565425f9a760074199807b046e2d840958741111e15ec6be899304be0f7405a81f711ee073c559452381ae24da1eec6e907ba13a60d781cf1ae90f761a3823704ca0c0e1498cbe84bf264c69d801d0c2e0ccc03d823716c204ac3a0888f068e35f412f8d6f06060b0c13141bb83760b946068944837727ac0dd894686070ccc03d82371a7600745b0812b0e8235f412f8d6f1326185c4478347039e098a157c265035a0a04157425f866608dc03d81f7016a097c5e9826484bf097c16e82c3126107de05a89f719ad02d64fb8579040a02d40fb830307ba0ba44888a1f0bd20a146bf82ae87bb0b9418143a98642056a181c333046e34ec03d8d7d0af208140d681cf13ee251447b83a914e107de19982370af208140d681cf13ee34ec03d8d7d060607dc4a283a911ed07de19982370af208140d6807f1a7601ec6be81cf0ed606bc4fb899305ca215c0fb4303866608dc05a8579040a34ec03d8d7d13ee17f45fb85b9050a043c6b9869309260b5a0fbc90d120e24041908ca3145d02d605a82370af208140d681cf066621a403f8017002200646c3835d0132062407540b5846e01ec199826b040a15e44c986e900fe005c69d80b516b2148c00e86e30c1207dc5fb85bd06060f8444043038666005c69d823700f635f44fb82050af201fc4c986e9016a148c5ac801d0dc607dc135860917ee16f418185fd17b608dc199826b0af208140d681cf035e27dc4a28d8111ed0c0e18187db021d0c0e0338880816b0ccc00b8011046e15e410281ad039e01ec135886900fe00640a580eb1b0e0d74181809909d22fdc2de82d701fe045408783dd0169361e10282d28a472d6429143a980fe06bc0d281cf03920ea40628d818c2e2e0c17285d7127e165449c8a2f150e20d417686671172190c6b8c7db1b0d0ea603f83331a7608dc03d8d7d039e07240d281af132609ac1498bd30c42175c17286cd05a60d1c14182af01660ea42f485b70b72190c1db8ba517cf1acc4a043a9927e18840088939075228bc00e8a870dc620d45f34acb846e01ec199826b1a7635c444744299ae20c1a1d4c93f0c421dac1d48939085228bc2758aca97a7073c062c2e50189264e199807b1a76264c6c0823717a609940e78b151ad52f4e19980171a7608dc03d89931b022f4c489874102560c141858ac717ca360e211814a97a70b944a580d717a535ae6b589129aff02ac0598237066601fc0088d3b00f635f450183fd164d35ce37186549327264c199807b046e09b40e48913039e35ae172894a94070a1432a499386661b843848333046e01ec13586e104da07241838283055e02cc055830b02ca0a4c0e781a5034206bc03f80111a7635f400c85190a420eac00e86150c860d8c32b869308d61f6c4c98a03119e0bb44864a039ad62404483890b096e110c5014b6592921c6e17289108ad71c6c2b546af85de0bae1728948818b0b74498407f85d627dc35780c501ca01fc538c2ef129101fe17589f705ca1aba03dcd3b066601fc03d888e93ef07ec3e546af818a039428ec6af12210bae6c180c501ca08dc69d833305d62d8c44783050d1a01fc31c812b0a3a1d0447b890d121e29c448989f70b862442538c3331a760bac447807f046e0c1409587410a3a2d8c34686391b06039413281af1ae927de14983211153192468b4741802e)) (q (ReplayFast.packedGroup 6 0x224c2b385c119e21ae42c187430052066405e800d0eea0712157c98b111d09ee44a890500c6255c417889502a2077403189570dd209ec4e186cd069a2e0415782c310d630ec19c8a2512de23941ac89b301be3522157c27b112a17c404b840107ee190469a82af0419262e44a89058c020c84192893d1876248244ac1e91209223e031884585c2255a417c2e1138d1ede65989c28953018c4ab81e9120a0b8465989c680c7018c2df818f1386172436289c6831f07a4482820114bd018e0f4890502a210dc21d80631386080443085bd05ae271c2bc80bf0f6e0bc406d88c680c707a4482815108020ffc1fb8063131e30ec4908629053e19246958a4b137e1a5465889c6811f1924035c29f0c52292a031c6e902a20bdc41789bf108a231c0f48905086e0ffc04a808f080210d41fb806b03f2223c4c5818f09521edc03180e7134226cc5368c2c89531b340a884370872034c6a789b3095226da447c0cf1a8101ae42281e9120a0774161809708020b5c05f806b067203841208b690f6d01ae46381e9120a0774161834300d6324c2f882f1138d01ae0f4890503ba0b0c04787b701d215d40d68ac104b201ac10d484583d224140ee82c301b6035c06583430f6e07e42ba81ad05ae096408a821a905f0bdc36681510d3a1884376885f14a6223c4e385d305e2231c0f489050dd2025c04a80db01ae032c06f882f0f6e07e4422836105a1211608980ff16d621144db488f8d3a1b3431086ed10b21fec4308bd7138521a61d7848882a324f40f4890502a20d344ab889513860ba41b3888f138d054649e86cd10d22e044e18151112b218417489c690d31b3449e86a103d224144358a250dda0ba43108869138d223e6958869996226fa430c1e9120a08042f58a5e8deb08f44db451989d62bea0f4c1e905de271a1f1c455091508f621b843916a907a60f482e5127907a636183ff08020fdc15181e9061e08f44e183e313960cf438e8331131626ec4b7817d06960fa653e8b9087c708f44e185cd03d20c3c15183ff08020fdc1f1832f065a262c490862905da231c06f89b30a0a0fa451c886087c70f8c34f89b301be223a1f1c96f0dd208f44e185cd03d20c3c15183e30c920d2c5c88a4b05da21cc31488c70f8624841b8833901be05bc61643e38da614644df823d138617340f4830f07c6248414d8443171e26821f1c6d30a3226fc0f4830f05460ffc20083f70672078c4c5817d15fe0b7443289570f860bb41b888c7068e037c16a89b301fe0f8c4db4519847a270c2e681e9061e0a8c454423d83d20c3c13d89bf0bae08f4490833b065a272c4b786210d3a0b7436986ed12ae217c54382ed118e1bcc13d89bf086e10d421d85e917f508f613d89bf03d20a8c361843707fe100421c83f7047a272c19e871d131626ec0be8d0f136e28dc4d98a271706268211ec27b137e06e431285d703d20c3c151843708761a7436686ed175e0a6c432885f0aca1e0c54385bd0b6a16340f685e9042a0f2c4d041e9841e146449081e913960c9444a809705861b3437a41e9841e025c0f4827b112a0b0c65e81e7047907a628c820f112a10041fb863f012e0254161803503d2068c0d082d306c21b8418587630e111466361843707fe100421c83f710d2272c38e89bb112a0b0c28c81e301a6353c06580cf137e26cc4db8ce513161a8c4fbc4570a5a2c3a434c895086e0ffc200843907ee0b0c36688690a32034c6a780cb019e26cc4db88c7131612a62548d188deb00d437a827b197a08f6104823c8deb06bc21b843b137e07a437a81a1034a2eea44ac2dd12ad008e34f83890c4211bc01186ea911f0bb446348818cd633a441a427b8bc609ea434c3ff08020fdc1938d1b1316033c28c484d81de123a41ec325175d1d0607b82d68bff225404a808f01aa03243b1884d061515ee04a8763061114660e781e10f6d10a6289855a88472adc533440b864204f2150c2a106e10c0e0348abe84f710dc21d8b18847b0b5c05f87b6846f0ba4697893c80ef09ec659807682a30b6c4ab40778dc20cdc095842300ee1c24275851f0a42143c1578151085215ec11e861501d60c1a0a8c401127a270c4dd89b3137e08dc0fc8150855f15d41574151899e26dc3ed8a35118e26840bf84bb17a901de3708337025601dc4e186e1066e04ac4dd8423127a0ffc20083f702a208de16d8ba682a30fdc2008151086e025c21c81f9060608dc0d68691092e26dc1c6c877146a2682181c1f9060505460e681c90c7d04ae38e85190e0d03ae148865680ef1b8419b838d085208f4183834716c204ac2bd8693080e07dc21180110032185c317807708d6341c2058363011a348c20d80eb02a1106e4a282db12bd102e0fc87db146a054436285bf125233fc4a289e31352233c18e8c1e80ef0e34214862f0dc215ec349861703ee11842118077146a13a42fe892b128e34044f289ab037e1a9422085d5070e2aea1c6c1f7066e1b84211840b1a96148438e87090c2e18d420f841b00ee1a4c0d5830b02ce11fc07583bb02a2125c27440eb8022006458480ea80ef108c0998a3508aa01dc2308151125233fc4a289eb13c626a418e86490d62172c333883114420e345a18c1f0cfe233c16d85a512be0f760f687da871b0d1c40d8cfa82a305442e08649071a0a7c681891f14ce2a1c41a89270886) (ReplayFast.packedGroup 6 0x29a602f821a94bf30bc526c0dd06f9290628d89fd802600744fe471b8d521c6a51cc20105a128be01a88369447361c41b4a1f8d6227ca4fec01b1071272e19a8704938f19ec33c866d0b062b3c23b49c38c4a2b520c2cb6d0556061441b49bf81aa1f1a4ddc2050b71087e0fc821e8e77263c39d4191811a06424dbc9b7094612dc4d249b7939a12ac4d1406780ce02624d9c2a318dd1c6e38d89b30d6a258a4d9c9a11966335a4d0c6b10d6a2582463c6b50d66256a38dc2e70e36231c46986b10d6627c44ef898b84021f6a49ec05f19b2150c01a821a918f262c49e88c7132732cc07f8a350d8a1b0c1dd849f0aae1f6c10c8118931f0e24566498b918e24f44c0c0ff0af625be36289578bd617d41dd493d85ce32cc2db48c79966225238dc8c70e3504de09b82fc918f231c36145b18fb616c451848c78d66231c17284d8924333a442f48a991521b12482c6b311952396172890e913303fc36288990af5231e1728908915330bc44cc5b10fb5225635886b313b916de35888d089932d9c41b44c1898213222aac5bd0aaa16da447c321111d224e18f831111bd223e188897c90c30c844eb48458c5e16723dbc51b0f6d20be0fe80988fdb0cdc18447b78036004c00e801e87430e8c1d08409003600741bd47758aea1a4a3b1c7071a9614344c1428f840a0a3a2f2c31111f50256374831f012a0662043c5e50ae2021c66184630a1a2822024c0450092127239dc6770cda2b0a37ac9e314ce279235cc1ed0c830d1c168463f824629d22ffc38308f9164e275854c88f71a4423d859c84bf164c381400d801a097a0fbc00d03ed01ee006807a816b003405a45e3801a35622dac00d132501fe006807e8af7003459b4013801a004a00dc00d0035156e0068898876700341d9401d801a00722a1c00d158d14de0068a948a0700345a943f3801a0fca254c00d160910ee00687ec887300345204099801a026221bc32112c910d65b688368857333c3ec43ff8bce0ffa13dc2010bda304c1db85370b7215dc2bc898304f620da214c03708fd103e286851b1305100615d8cc887ff15c4667873b018d02b605680b304450fde2f585e312190f964878399946a26aa1c6c90f06c732c44f543498bd617a448043038dba1b7c4c142cd8bae161213dc399089a0f9211ec5e3007107a601b83e6838b0e7c1bd4199861e0c4418e897b125a1b845c3405393e2277c4b18ccd13aa26b41db8053146e2e7c271869282a31b84384409593aa23c428f89f480c7152c207854e80a715e434883b7144628dc5cf804509b63192006c00d00a6271c35886b5138621844ab40538d52003600689c7112a014c2df85c90bba270c4d0815112ae0b8c18188c680a700344e3805313661a640318095118e130435f4097897a1afa04ac00d138e014c4d9869900c60b8435f8957094e1bd2029c00d138e0bc4174893d01be231a006c00d139610d421c809713761c7402984291365014e00689cb012e26ec38e889518e2270c0298097137602540068a8f1395025604a88c7112a17c42fa89bf0a06268204ac00d13961c7444a8435087202545478c710ab626842f889c309d6144c1d789bf13662ad41c484a508ae1a8c6564097912a1edc029838d1129025644a85f50605014e00689cb112a10dc1ff8097012a10e44db8a371366014c11e8a3506c61b0c65886c5093e125c4d0871d137e16fc2f580f90d1e26ec35183891386110c25b8649158a2f5c4b780b90c2e1894490833506121c242ff81308173299c55c866480a700344e589b70d861c744dd88c7086e10e451b89b3112a28d44d081990c92172c6a48d4f00a631cc490829f0172239419e832b1a8106664e188611a91018e03189c7033225bc0f489c310c2255c00683f717ca272c04b809506c60b6c49e8331038a15ec38441e980c6271c324819912de213c3b688511026212450d88470ff622544c08893086e10ac21c81e912ae09ec4dd8349136e28dc51a89b3134212dc2e584430cd20d3416682a7052e1c540928543190219bc340838508dd0d2613d89bb03d2255c42387fb069a1c6213dc00d1396018c62a89c683d300344e58063138e07a411e89b718aa22541c689ba83d3018c4e38649001a272c427876d10a2204c46381e90e3a26ec13d86c4859b00341fb8be51396172c22186690cca154414f861709d62484157c3350e1109ee0bf88951302224c2df85f10bea26fc4d084c508862e8c3348665046f0a9c14b86190c462dda0f4c0630d86271a0ccc063138e1b6442387fb0f4200344e58895086e10e421d834b17ae1c5c4e1886118a217ac4ab81ed0b6a0ad4166869101de128454789b70a5a26ea031c2e9127a06640318844838b00344e58331112a10041fb8c3b0389018e00689cb112a10041fb8c7300c625bc5f283310e12071616181dd0c7d018e42387fb05ee018a0ccc2e9127a211c3fd819905c2255c031c96f012e02545eb836100c6270a0ccc199124230ec44a4199848600344e5833107ee2f9444a8097012a100411b823f0ec60c2a0c7c77b1771054644a85ed031d018e5508894801b0034490829f131609ec4df8063138602f62e088a880c7262c254400d912a0abc4e387b71316018c4ab889502a230ec4b783490da60ad413d89bf0d3a188437688590f5a0bec17e885f150e090c15d81e91302))) (q (q (ReplayFast.packedGroup 6 0x30b419886e105860064008857903462ecc235c6930616139c2354b6596ca32a603982ef121e2d9c06580d701b6037c5d988d7120e242466a869913ed2ece07f857b11160df25b7c6990d3624fa508cbb312651e06196892e80e701cc68c406380c6284453a42a581fe11845b782d480e701cc06f8b6500e6037c5b341a98dc203fc23082d71a6e1f1c0d48a54842735d4478407380e6084c15289d512f627d436c834b062e1a7c27c8c67167d0a966d98daf01fe2d9c06b82d5068e36dc0be82ef11ad084e0398213122227544bd82a513be14b42518bb110e2204c53288f101ae0baa152c073042625ec1a589110b4203fc2bd83bb16ca2d4c06b82d705aa094c47881ed035206840c8892d118205f408c829900960f841ed83710b361ef44f687810b8e06e410a42138426282c6d78b6701ae33aa109cdaf0b4203fc2bd83bb075a12e434c8b6701ae032c06d82d705aa0df40f681a9040606840c88361023205b41f083db0936166c22a82ef11ae243427d85670b8632a423940739a4235344ea89f50d3e01cc6d889df129214b4251845701ae2c3c478407389f21a7c36688ad122222ac4cc85a101fe15ec16b82d518ae0eec0f68203068e0d7c0ca83bf0132019c04d811902de0624478832719222164432885f14421fec3e1873f000e2c441b881411a92084c0398417054a11da6a6cd211b7236bc5b380d705de24244898d4d11ad36e62d080ff0af634dc16b82d518ae0eec101834706be0264033811902de06246d78db789720bbc48988d70d9a13e41938bc108f311e45734d218b4231046db89df13aa14b4251845716ca2d4c06b8331197a23c469089ec9b6f36bc2d08c4114161a645b380d705de24244fb88d6988303fc2bd8d3718ae0b5c16a83bb0032004410181a106be02640338c411b6b0cc41614db39b5e0bbc47d890912260c5c0ad4db185d227544fa83a913bd36be177890699d70bbc47d88d712121b641a5817d19d536b637280129aeb32446ba8858959b2b34478485b90b61bba0e4c1c904360aa41558098994f115c1c48ca70db5057e22b85f11b42278c412838902bd36862f886db13c532fe06a80c91b412b2e2f8876b159632fa6d5c4cf197d2c2627d8b089b530b540c8c16103220d826d3c3150622236a560c76b158227426d2cbb1075e21c43c98ba09b47201c6d0c8770f99367e2fe89da9b3b036c570801e9b37072c0ed801e97cf2f9c4f34d998e4e1de40fa46b98ff61ae26cbc16313e936564098a649b2701a434c869713a217cc10f8d918196036c4214d8d8662360e1958d818196036c4034c518d9a31426bfcb1106ca056a35cc7651442122434086850e2e1ae42d34d7d90ee26b26bac7fb17a133c634a869b129533862e783af19e1327e69f89468a53220c49a893b1272236c4a083af0b9e05f467886bf18c6211c428864f0ca21d944098ce10a5205ec0318c9e9ac30ba449f4d59868e25a26a6c32702b520be5a8882f05a1352e2df86bf108e1fec324812496c703545b14d498e2a349c3278b76999313ec0be8bc10d0233226a0c2e9128d34ee5b188369a67251c17489f09a4734cc4384d1992160bbc4f3473782fa1cda678c87110da1e4c52984890ce61afa66fc6a313d9272e37089ca99931a9c5874acb90ee2b2a661c30705a60a1c6b14cbf90ee268a30ac2390c2932b647783af11c5328e174894080cf010c0334c8d8c6e2fa2643c31f11b131de1c08c6f85221552628c17d064e1cda61ec5dd0d7d30b669b8c138dc2032c5fdc0db0f8d2f9e174894297cb204c54f4a43928224e40878ba31486203c4a28a5316191f2e1008323062a245449987cb05ae34dc00680f716da2052449c201063e0c7444988d905ae1f2c69b800d01ee2db43fe4bd581aa20521adc52d0eca0d6c5e9c0ef05ad2f162a1821a977708044c3858a82f705ec6a64baf82e205e43984ba7866a2e1a5d0c52d190d2dae01e80411636226a5b3c2e905de23da5b1c2e910292d8616b86e11a6e08143e348019002252c192891496b323dc190891282e705cc2a5488f9886223c4a545e58bca23da5a9c0cb01b620da59cc44319112cde4108b4496530ca40f081cf0196210a58cc52d172a28f42434b15903e1632584ca19000e203c54f45b98b7216ec2bb8a02960b1b3466d4acb934a27dc4714ac193b627dc47646079212241c46b852d0a931a9c5654181921224044838913067e0cdc47a819d047a2ca45d8890d10d62adc5a2413b8136026201cc909120e115c353852d120221ec47e8903088600e460d813b033a1b64159831106962ec4439886b10e21ed43a4881305f60bf43038ba30a92053c0c08d608277242429684431836241c35384570e5e21ec47e89030dc234dc09d89bf11ea2b0418e829f068e0d7404c809b160a0dc40b9875118fa162c438886f10261db42a486690c8e1da201cc5bf00723622582c52d0f721f043fd88130b1604945d186d50dae193457fc17314e926fe37081f7019226fa56ac0c901aa201a560c6e1187a1fb41698307025e30e42358ac0959b27543cd8acb88ae2c3a563c1cb03b620da562c2010af2072c3ce4a2f865628bc1614ac18dba31da4ddc57913752afe65e8253119e289c45b4abb8d662732147c019051d2ae635988e89567034c07387c6952b0bb44844a718d66201a536c71b17cd) (ReplayFast.packedGroup 6 0x27542518acc800b00e4031857f01fe346457083ad0a521dac16b81ed000a25244a3893f0ace170c25c85a7149e1afa002c03907c603fc044806902320b5c0f680630afe34641d68d3705d227c447885671b5201a407f8ae10a52275427d831f1ab21dac08c816f0dc225a41f98543013602c424d8005044a0fbc01a83ab1a0e07ac20e82ae800b22ac4cc85bf0b4e20b44128a21104e19243e18a1b106221b438a812506e21a0436a8545052e11dc5bb84150009126e27d8cc90a4e126c22a846906fe11cc01a87eb044a28842df85a687c700e403180c90b1603641f14489853e0dc21f1c0c90afe1dac1f18949128e250449f8a0b0b861afc423835b03f22f521f1c2e913e2277c26789d48113018c1dd8d19011225244a389391282283c34b85c3073b0ebc296817b87c61afa031c0391a6e0e74031817b077a12242c8c0690be6087c1f683eb073e2b5c07b811901620fca0bdc17b091114a60668a5e82f701a407f81191a6e25a40c8854302f6349406681a882f717cc03480ff02321b844b483f30a8602c4692822507de03b42c880c30d25018e1dd8d190a46164c2968949110624d449d89471272236c50785cf075e33840be852918c6049c337864f0ca2202c38b817b06a2018a2c9c2e91afa27c2291cca313bd0e7601c8d37073a148c244458b81fe346457080d506f9148e03480c90be6087c06a8ad6891327b4174894487c7049c423439d877634640448c9e856326b44ea8da512f502260448d3310ee0ac2044c2e913bd01ce291892a807301cc57e8039121601cc362839d01ae037c47589cf030225d40448b850bd234844f189a713b2115c25283e3124e094c194803507ef032c00f43e387121a8c0dc8b3681130c541a586d9054616fc44f89b913ca19245eb8b4310e621c443787c30f261d4c3b683710cd205e40b8841107c60efc2f7844b13c61f9467381ef01110f8e4f28649113e26344d383bb1a32276422b84a5075e122462d85a30ada2d221cecd67007301cc36187210072037c039803901ae1b140c0819d0db20d2c1f185e90bde0fdc1ce852d0b1621cc43887c3102611ac0be831506e2161415189068b0b128c532446b91ce3534477439d873a24221fbc6c501fe346416a83e1032204621f1c073007206040ce834b0db2035c1f18b851a4226dc235852d0b1621ac4388a1b10260fdc4db80d711ce23b4471857788ae1a8c1c4847488d724246d882531b010f8e1a586d9077634646bc89b7073a14b42c588710f26204c1f183f782fa29942a7844313450f8e4738cad17410e761a589dd11d22f5c151817d062a29f20c0cbb3185a0cc43708c4100320b0c0d281a308d5049e3b2884d0d7103c62318c00807301cc361872100e600e43628181073a23dc484852d024e0d2425580f1033a0d2c5ca887110262e8c0be80d911ad03c60398181121214b436285bf0692110c60d84ab07ee21ec47e89030dc2036446b817d063e2e8c4058817101a1d943fd87c3156e03c41a382d305aa16bc07783e30d2503c635281250e2e0dc4323867f0d021b5c32e82a70916160c2c28387036a29d40788cf6824f01cc01c839d0302242447b887b11fa1b142df82c51af2243c2f78649121a1a942b38127033a179436c834b05662e54439886b10de1ed455b87490ea60bec63d845f19ce09dc0cd81f50ef22a5c393823103862f3a093c90f00e61b140c08d790bde24342b386a5121214b42df86e101b2137c46b87b910162064418817d063e31ec47a8335024e330c1a3835f06e2019c2bb80050b0610f42ff45778c2e198c2c98150873b01cc01c81810d8a0e742d082e51282303c2ca852d095615dc508887110262e8c0be860781b2236a2bbc5a10d8a303c2218181128212ac5c289450b7e1b8406c88db02fa2e8c408876d136619ac32186170c4a245419a81510a1a146c5b985770c290e761728595073a0674508834b10e61f0c06c88db1b4e296a1cec6c5128e34fc2f789450c9216544a085bf0dc2036446d817d073a137c3dc883106e2199c1a3862519860cd448a44df8c9228843fd8ce7186a1c621cec9471a7e036446d86e10d8a17bc4a286490b2a250444285bf061e0c8c6618915068e0d741af871900ce21bc3a9876d19ce199c33481ed0c2e10f416b870908fa03dc26f839d0fe60dea265c35d0131060606e80cd03520a9204ec2a31a5500e60398afd00e61ba4362809d11ee241c26585e9069212dc57f810f0c0e060401c44ed8db22f8a265c9070d8a243c26589091af217bc267890c8997243c3628c411a3206741d683bb17ae17bc4378d751219027603986c50b7e363c2d08b850bd21dac1728883126a24ec442893f181e16544a28389096e289c221891515fe250429684570e5e322460d84fb09da236c4df819d14220d2c43588710dee2adc3b9881309960f6404e854e95ff03fc68c899b05ad027604e8afe9b6327344ed89a5144e24926c7c6c505ca251c49f8d8f128234fc2f784cf1289363e4a386c5188234640ce83ad07762f5c2f7886f128a35d63a98ab49a9b133c4764d1981fe15ea039c0731a31348607f857b111632a60658b6581b60df2039c073195227c45b280df0a9733ac4ef852d13aa035c478817d09f6128c22b854b10161d943fd848b176203bc4bd82d517660d1c6c789f499d703fc4458b529767)) (q (ReplayFast.packedGroup 6 0xdf2031c0cb09be348406f806313ce273c4d389d913c6282c58681eb9092286c2bb40638402348408784390b7e0b5c07780cb09be037c2a589b700c613c442386bf0d321a5c4e84063936e27344d2806313b5011e06583eb155e2a0c10f839f008e0dea044c089007200140658d37082a0ef42c881eb13c6279c4f28d9b0b9219245058d930d7e211c4278a210ff61db46738bd703da25d410d800d05260aac3338625124d07ae1de80cb08f214b424d81eb13e208bc4e983e51619126e25684a313a907ae296849b099e27546c981eb169d126e4f689d11b26281c22b8649169e28fc42381ed090728843fd85a50cfe2f4223cc3bf0196277c4da889b131227744e689db1416364c2b385c301ae1afc47480db108e2124428817d09f6201c5108a1b102611c40ca84730aa210341c88644882b03fc68c8ae116c90f9642888130b0a0f8a0adc0d7161e238a044c3bb007200140658d190112279c4f289cf134e276450585cf0d320ebc35f88470eca2c6c0778d9c811300e41dd8d19000a032c4db815b09d202242968dab13e2274c4d5869708ae0e242218c8909f60f8e06b88ee8113277c4ee85c30111056e0ee82c301b6056c1adc1f9103615d4109c79d02bf0bfc0d64089936e277c4e689a500c71a5c35f88491436035c50c88e8809f26dc4f689d113b626a434c8088800b00e40028cb3009e26044ec89431962278c4f280630d8a28d44d38da10bfa209c4368bd712ea0ecc06e80cd003d018e4e78063146a269a031ccb31302276465889e30d4a2794252815f0d89013e0278039000a260451a8c9e809f00e4002804f0d8a086408a82d6809f00e40028d371962013c0318a35016213a41ad80f701f6084c25589ab0bfa03741f187cc842732c451a841480c732c44c083bd042626da027c04f0072001469b8cb1041e018c51a80b109d20d6c07780f701f6105429680dd08f20f944778803088605f418f81f91036153c0e48347102e3404554447990ee31842fe87cd03da072220ac9dd1b3e037440383e383f207221adcae1019a03740ad4063807200146588981077a018c109c5f502f72bd401b8aae80c700e40028cb1009e260456086c500c623a44e689a502fa2c22031c52d1596274c2a488ee809f00e41f1804f0096017c032806901b226dc01c83e3000a34dc658806301de03ec04c8d57033a0d2c36284e90b7e0d6c4ee89cd134a0e242218bd716f20f62031cae100c5056e6d1880280c7032456a8cbf1005013e01c83e3000a013c06c8a35136d013e06c8039000a28d401c80051a6e0f8c0ad80fb01de0324658821301aa05ec027880313a6206c1d4807706c1013e296876b197e018c0fc881b03921ffc51d834700e61e7c43684e9063a06fc027421383fa355c0ce834b04260d6e2968bb1163221c44e9879300c5084e4ee8d9f03920aa45ab880680c7121c031417b81f6277456a81f90392367a0adc0c9077a2b8406a8ad510060dec57a8cbe800b00145f340b181fe2b842944005800a00e405888ad129227d435086cd0642056c20a89df07522eec4ea886b144a324406c88f082b727d419086cd0d4227c40ad89df0a5a084c4fa83a90935056e4f886cd07c635644788c67192102c6002803919e202c469b841502b6328c29684ad06b5056e06c8a0b194614b464780ef05d224fc4a58487147a35fa058c0050162056c0bd8ca30a5a33c41adc2e911b631444a5417b895a328a0adc0050162036465182e9127e252c0ad8c43100201ec0648b62816300e407f8d1907c62b840bd80b1097235820bdc0cd149902c667882e9127e236c4a584f9064e1b3423c8736810f173c1d7817a800b0d6c01c80051a6e105410084831292277c47888930a5a05f405884fd095626b403485ed010e0b4c24c822313da0d1c0d782930d4a0dc43dc87bb0ff61e5c027c04f057d13f64ef852d04020b5c07784f10f72202c169820105ae0d1c1b88293022a080411185ed174626b2278c52d0eca1fec24586811775137e10085e7199e1262241c0391a6e1054651852d05d2236c0be87cb04020b5c0b482d301ee120c02f8065102a02642bc8c6e89070804169834705ae03dc2568a430bda12641118ccf052625141b8872d16190d6e01c80051a6e1054100835b05ae277c07b8483093703644ea44838a5a080422b84a3147e190c2aa80d51a510d6e06c820114160ba44a0893f06b614b422b884709062c344a24483840229443218a3e882b080407f8d19151a28e4570893d06f90f8e064858a873b09b4496427380d20e6c2f983ea838b22b44f685f307d6087c0e2422f93d617cc1f5821f073e200a044c5cf0739018e24783af134500160318005011225244a389410d2e170c25686bf03d7137c42340898072018c044806907c600140f58d370d4a0ba44f889df11e2159c20a80ef01ee03ec117827301421b641598bb110d621bc3a4875309062ad2139c6e10e46137c40c8c7b125a0cd44e586330ec508be18f817d0a5a159c4558999138a1a9424d80a10db20d2c1598bb1178221cc435887109fa13c43e1879f0f6a1d24409837105fa014422f854f023a09cc0528a75057e1d2c11781c30e4d126e6ab809918c2137c0f68819030a31ec496441595c20eae06680dd106d07ae2bf876b0a4614b40588d4114160ba42e186bf127e236c6ca88508163) (ReplayFast.packedGroup 6 0x24e42c28337142221c443787930eda2e841d78947047a25140b3c5d50c4a110c4a840f580ee00040ae80f5096e0b6c0aa832b0196036c51a87cc82ab28d449c40f580ee0d340ae80f50656032c06d837d01ae1ff42ff85270a5a201c24f84970586011456c40f580ee0d34000815d01ea05f427d82db196603e207ec71914f214a207cca35196224e43b58945153e0e24405880d0ff6286c58e8d7681eb01dc1a6815d000232cc0aa894711b6029c1de8941193e14b438c80690bea2bd443883ed0f261064229848703123212053c649127624d44418a3501f21b1465889390b7e1dac4a2844301720e242b386250c32188c48a80a701aa067440a86d9056a2f5c0ca886b10e22adc5fe87490ee6162422c83d90fc6009439940a78d8a255c05380fd008a03e437485b501aa0dfc2018b9c814f1b8424e849f02ce31e43f6400180ee1ae403b815d069a1cb417080d70cbe23c41878331067605f44bd892d0e6e128c25b89ad053e0dc43dc87a113be0ad436c817d115626644e2834d02161eb43fd831900a20d5c38b8715023e08a411585450c861d340f6835301ea1d5c3ad87270e9e01c4000829d014e1f041b8474d99822e044f8473782fa197c187834d0e6e197c18787b909111cde27d86d9069a05f45e082b50f5a0144114822d0a5e14ac4558999053e0dc43e088130e5f28b42a8472d93fe01da0b9c52f02e51bde2a882750ecd1ae617089d48cc70cac6c8465f86562d4a2f2c7c1102631b22c9c6a7180510ce21984310249055616d807782ba00144ac859300ee24c42a68af3033a056c0aa829f0c89055618a84fb02fa0dc43dc87fb02aa0d5c2f240038c4a0a7c0018b4480ef164c0ae800512b232c44af807711ba05f427d8a3512a628645308c6c81f311a407c86c512ae127203bc00502ba164c658895f12b21ba406480d51052065403b819d02b60acc36c86a712aa253c4438a350d8a254c2df85eb088625843248b910ace02e44358bfd0c32188c55b87491aaa2d2a2c9c00512b205744b18063093624c42c9864598e6245a2c9c4b915e613ec2a6815b15e605f44a686d9062a163614f83710f721ef43e087fb14a6204c38a86bf0cbe154224dc0050935161e14f837117ca1f022a6c3310a970cac06d84a9819620a224dc2e912c505760ae849a8907161c338858c80ff01fc23280e306fd05760ae80050906335c06f88f682cb0c1c0b2830a8907057400280df018911e62bc8a5488cf0aec3508cf113e9112632484828597119c00c8c1282bb11e4002854b11f2164c66b88f715fa241c27d817d02660d3443d88fd02ba149c295852f0a5a242459886c50b7e0b2c0ce82b50db20c540ac890106922e3c487890d17221a8c2b3886b10de1d243a98455156a0eb424b41598db20ad41a684b7088631b44058817101e1eb43fd87c30fa601445c0871506aa0dc430282a702b210bc44642cb88ce036c00b87d682bb241c27d817d02660d3443d89030bfe335425184b712021b145c18b8f0b7e243c48686490ace0494438886f10261d4c2a68ab519ce0eb41d887d103e611241658751029a0574254811d008a03e4233819c8bff13ec0be8bc10cde1a0458745fd993231f438a45938a96235c2c980d711ed164e0028cd68a970b742a58479000a25642c985270a5614bc296895b16622bf427d888902fa04cc66b89310546119c0ce831502b6179636c894f110e0dc43dc87c10ff6204c5c8871506aa25843238b83145a31a44a944678dc20cc460982c3034a068c34983070616119c0b2c1650261164e0028afd19ae24c42c9834702b6169e3708331060e0b0c06580db034620a22c9c4fb02fa164c4b08b850d8a257c2f486a312a612dc221838917821a046444593911205f41518649024a21cc3e18371062a0c8c0ce891704a6304a2c5c1cf0ff9161619e833f1229152e16e854a8a9f28f4092412d825a356c00d41e5821e08f44d5407d8dc20cdc5c3850f0a4201f40f287ef0025152e00288dd000a035c062436d8d9a0db41b28d0c86db1b345888bc110d60db460545498196036c3eb45298a5a161227ec6d912f513c60e981e7106d133e28687b68957237416e88d68937242c0028d84806700cc1d34479800a06ee0dd846b85ba0bbc4b14415871e2d221f5c0a30edd0ac6158895a87cb18dc4e542b192c221dc4a9421983ce074c3eb415b869a0d2c4a6408999be2752031c9630d322562021c3e1077500e621e8c36800b00e400280df008628d46588cb30d8a0eec3618d190e4213a463980d700c627944e789a713b2249c6d08625104a2adc37a40638b7e26dc03980630a5a11ac6d589d313561a8c22b84fb07122ce2031c9dd139a2694027c6490886189405c4043800a00e4031804300be019406f804f1a42080429b82d702d2003407b8099158a31da027c005019600e403180690776346402580050112013c4f389e5139e269c4ec89e314161a5c2e183af07121afc1ea874d109d013e034806500be010c4db8219009e056c4f882b1106e07e4006415b8a5a26dc34b815b13a6021c4d1415b936e14dc1a3815b100607e4570800d01de2c644bc415b88ae14b44db808702b5013e02789ea8433017c403811515c10226034805f00860774161811506b60b5c1c0821911c1018e00280390196037c04480630bda10e424c81cb03b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33a41ec86230286164c30c8025036a2f3450b41438d4e0afa096c1d9086d02a625b86a7116632cc0be84fb11a231b4405880d0ff6286c5788b8080fb00043708bdb146a230c25b807d047209744678151025a185c319816f028633a44fe830b0f7a203c43684cd04b60dc463684f701510c7e36c831e886f18dc2f8859918ea15cc290850f13f90c7e5c08311996623420c9c001116e0fec5ed8a35032622dc0df814c8327230c001814d9962233a097c3fb000204ba054c297054e0a4c43a88bf118a320446885eb0bfa05340c980a904490976290814b8c761c22097c30f063e22cc18e88b70622067403e88cf0dc22f6c51a836b0472230c38484b70886175430b8880825b1b84384863b0c6627f4097814b04ba0c2a03ec6e10dd216d45c3807d0a42143c0968838884f0b9c46643fb80020ba417388d287ef1a0436a837687531d2c14b8c990ccd08e637485b50dc21484287812d13fa20e4319823916650e5e5b7879a86a7131c59e88c8815f03745534001800202bc002895d05c22bf44f342758f5e0142057c001015e0d4c06f894281fb192451087fb154502be000800512ba0d340ae80af12de32cc4f280fd134e172c1a9894307520e5c13a89750676278c36c8189124d09d62f881dd047a317413a83f6872f0cac1cb43a99a5e0e5e06d83f686a7001400082db12b909d62f8875481eb15cc42240af800200144ae82e113cd013e2f3859a8003000406f804f0d8603d4390404f800a013c057407780ee02ba07ac00102ba001413a8353196625bc0b580f501be327a1a9c00101be001413a80ae8563348c5d8427580020574002804f196625bc0b580f505b60ac207ac0690bea2bd41f6839701e905ae4b78461146a28dc5248cb102d614ec1fd850d1801013e16d849a8003013c002895900020b8457e89d4809f013c0008afc809f013c000815d000a0c3c03b8275097212dc4b189f5129226b41a684f90d3e01a459f82c110b221943fd87c31622151c1b88293044a16fc2f685f313e235943a3427580ee0c3c13c835307521a7c18784f9167e21643fd834d162214ac366871510c6204c0b9885f000e2fb443287c304ea0b844ff83c981ae23c21d4c0690d3e13e459f88631026217c529800712c624c435f85bf01ae23740be897e86fb0b844ad435384f213e434f830f167e218c409817310be001c5f686cd10b21fec43287c306a60d3458887150a560df41d4827582fa0dc42a882e104ea22ac3b343a985c227fc19c88f086fb1a7c18784f9167e0d3443287c313fe0df40be82e106e20a7c496437d8d3e0c3c27c8b3f10b21fec1a68863102605cc36687f510be001c3d682e1115626b449688f1088a0cbc4bd82b500a208a41168c2086a709e434f830f09f22cfc42f8a5312c630f44a9433793fe258a13cc9f505c2259203bc2e9084d013e0ae804f000201dc1a68279094612dc16d822b06321b3434f833702fa0c9c648885910ca1fec3e18b1106e2149c1498b3106a60df403485f519ba2a6467981d715ad0df649c832b01b61f321a9ca351122247a19bc15d0752035c1a9893884f30004027815d00ee0d3419b822b0d9a13e434f827902fa0c9c648885910ca218c3fd87c310261c541b886610aa109e60ae804f00020d4c19b815d0002013c65883a906fa035c4a2893b04561a7c27c86cd00ee0d341e48939033a18041c482b5167e29dc42c885f06da203443587ad000e14bc38a805104f218144418939088a30821e4cc3b019207dc5ea437d82ba0ea41a9837c8753236c19580db01961ff21beccb104561a7c27c837d167e217c06b84f9000e24e4500894486fb035c40043378002013c16d807782ba00144b284f90d3e152c4988437167e217c003807711ba32c44af8a19066d01de002815d0a9624c403b84b7066f0d4c4a94077800a057403b8965086e0cdc1a9c7210f310cde002815d0d3e13e459f885f000e32c44af8953071211bc22a83370a4e0db219bc96f092d0c666c189408457252c19580db0196210203bc96512b60ea403b404f80020574002804e82ab216443288630ff61f0c40987150dee0dc2027c04f12ca258c03184f90972055446e817d064e324442f8863000e294c40986bf0aa216fc21e847107060f24583895282ab258c174807781ae24c2027c9ff05c2197a000c077009e0d340ae800102aa0c3c65989d305b624fc19e83310676239c0ce8d0302fa0fa20aac077009e057433182db127d03f603485f515ea0fb420c80f588a602340598cef0159013e000815d00ee0d3407a804f096e32cc16d815506620cec0ce86d9146a1b1465889ab123e16fc4d4864901f30a7c053c6251749013e07a830f00ee0d340ae8001009e05f416d8cb3014e03e42ff8331067614b40ce892513ba0a7c1f440f9928203f44a340a7869a05f416d84fb061e120451a80f90d8a32c42ff8331067616fc295852f033a1b6405389ab123e26a40c4c29f02b318945a140a789f605f41a68587123621fc0ac404f81ea01dc1a6815d000232cc02783bd05b6029c47488db11de0cc4402829f10ee067468788e3163205bc0348c84814f0cf419b822b1282067403485f515ea2c641f680ef0832114c0c48118809f0574000807701ea32cc51a86c5196216fc16d80a711c6236c47788ed009e2012053c33d014e251a115c8db1282) (ReplayFast.packedGroup 6 0xe0c2df8581119e166c2b88b4f11a111be3748afc88a70cbc589444586720b0c0678af6882f0ce416180cf006a073c37343c5806a2e2214ac32d03c60b0a010c46d004201f457e4239861e0c94193860105860a5401a823884b70d1c67d86f10fc108e661d832b182d06d619782c303422f720aac32711660c94300825b116d008603e8025000208e40aa8347069a0d2c1b48365036a12ec17882ed138a266445589f512c625ec48886cd09f21a7c0868a6f167e277c388885910be218c5ad82d31036355c51080071026140c0f6820109922dd42a8809b13e200845dc872b0f8a15bc2d585a5078a0ec20dac8d511a622ec27c869f167a0bbc59f88b510be294c16986bf04021724468415582aa06d40bf82f113ea1b3434f8890836b055400088d511a61b3427c869f064a2cf417782e1167e22d445d885910be1fec52987150d7e190c2df889102fa22cc0da82c117ba0d6c5fb88cf0b8623420aac417097605fc17882ed133222ac4fa86cd09f21a7c5e0852b0a5e11140aa897a888b24b461d8910884f07dc5b844178002235446988b709f21a7c59e82ef06da22d4295852f03aa105c0be8ae91165105e45a869f09f21b3445b8875117e30ec45e8155862e055459f425b83ee2f7211cca73117101f611c825b00fa105c213817508820bb44858c731966249c4f2829f06460dc43dc87bb0ff61e2c5c8819d06621b841618d9b03ba03044f1830b0c4a089c1284441868e0d341a5895d086f067418fc6e10662305418f8306884f01f412d823911d60cf421382ed1215109e1958bee882f01f411c83fb85e2279a1b9c89d0a6902de1958bf080fb096c11c84bb02fe01f419d8331016e067436c834b02e613ec5e084310a560bb401ec03d11ea28d4659891f12562a7c53c8b8082e70cc40ce834b0db20cf4187817f100a0bb446b8cb311de0a7c3ac40b784b601f4198833b067a08e40bf84bb012213ec17882ed138a058c4bd892d0db202a65e0852b0079024617888f080fb08e425d825b000202dc16f82ed08020b0c01a83fb026603a405f82d505ae0d1c14685ff0a4e10c4295852d082e0674213803d862a1b6425d817f09f605cc14f858706e21ee43dd87bd0f821fec0488a1b0ebe204c1aa814108e202a4038806f06e601f402d803d0221109e00c842718e628d465989250776353a213c8f50412078c5c1890d1516240220bc0bf05aa0b5c14680c301820064370830b14aa184c11f8c3b18ae2a542d98d4e87f70b7c176840104ba0fec0ce831306960b0c0bf829f06e21ee43fd8bd7082e0cac6598c04882f0bb446b890f019e2e0c10c80039202000c48644018ff223e21fdc2c3006a1b8469b83fb0656077451a87c71a12033c00188e287f70a7c46b80cf0432243435180030c4a24043628b830b7e0994487425d84ba2f7a18fc0c1058634dc01a81a30f8d0a5646b88f503ee033c07087d684bb0cac1618c73006a305a0b9c52f02e62f044068a1b067d091621985fc816f096c11c80b7068e0d2c17882ed12f6244460a819f818228ba05bc23902fe12ec12d825d063e27144cc88ab11e213ec16f82ed12c624446398a2f058624b405b81dd064602244f689f713be2a340f6820113e2159c1fd887310d621c443787c30e7e286c4098371028211cc0b98295053a01c412286890e96067c39343fb864613ec14f83710f761f040488a1b10260504238833f14ca105c0378d48867f19bc578431f85e208e212ec25b04720bc417680cf145e244212dc0251286312c11cc025000222e4466823911a6096c45a812f146a22cc461817d09f612dc636880d143611c450c8383119e07742f88a7f148e167a12dc001004a22e411c88d3119a083c16e88bb04b6339425b86c5118616fc5c78b83119e234415186a304ca189445b833b04a60ca4125803501d202fc5cb8a8c84b7000401288b90dd2096c198801484b7000401288b905ba22ec11c88d3041e054446686e9058600d412588b301d217fc00c80bf0186149c29682d505ae232c14684a1041216cc52a801484970b0c4668bdd197a073c46788b705462afc35186250bae230c1328b8311a108e600080251172233459e82ef05c222d445d812f116613ec11c834706960b5445e80bf06622aaa11ccc73116e1a640da830f067a0cc445988bd02fa1b642c641b58d320b0c19581dd03262f7446788b302fa0c8c4fb88cb151a080446885c30d7e214c42487c30e7e2adc1b881410496192a0c9c1cb03b620e20a8c347069a0d2c45d819d05aa0b4c19882c3017e068401a8838825f0cf41958bdc80fb1c5403e8716804b04bc01283fb02a20d1c1a682e70e42000446688d5117613e45ed8a7f18e2233c16988d103da30420a8c00107f6009442582e7119a23543e786cd09f22cfc42c87fb17020b944688143996622d2012c025025f000420088c8825b345433240258002109c1738024815313dc220855080fb14bc64c402587f6000446288bf10ea00941a3834d06960d441a788bb033a2f6c51a836706d22d441698d57118607b4100844311a2192443b85cb119619a45ad88311076026451088130136169463687510ada1da2012c12f07f600040c98bdb146a230c054833f00022f6c51a88c3088612dc43a88bf118a1a9c03e88bd05660c7c439886b10e221b43cf8a1b0ee604b446783890baa)) (q (ReplayFast.packedGroup 6 0x241a6836506d200a44b1834d129e255444386cd0d3e0d441a780150a7e035c06d80cb11ba20a428281950dde2164432885f0ff61cfc0038141027e0444038807500de2ee43a8872b1012116c09080bb14ea14d4301883e80531a7c366834d01ae237428286ef10ca1cfc4a78955110e0d441a780db019604fc0a0882900e201d4037819517721cac22d8121017629d441f85690ada33ec5c28960801302a400f836506d200240868129068e0d2c36680290196035c01d80b70656235a094c009058500a6014819c821b0d1c06586cd06ca0d9c1a582ef12f60b0c0d7802909e227b43c7862d10ca1e44128822705aa035c3c240098582002205bc8d703b61ff2020c1dd0431002605486e9003e090c00480d706850026054869f003e0cbc0048041021a235c1a380db01961ff40fc8ac9022a08842df80b6821b02a400f836506d200ee366869f0a0a1bbc42f8007068e036c065803b02220b5407f810c8223115c2538472821b242440d880680830d941b482ef11e200ee34f86cd0a0a1bbc432873f138a22ac4cc8351069e0d1c5a98141027e06546c3807100ea01bc4f88bb90ea21cac22d812101761f8c2b6883e801302a4366869f003e0aec1b2836906a20d341a583470d760b5407f80f70d8a036c2df80b70a0a00ec37782f510b221943d287a30f4e1fec39f8a8914f61fd40a0813f00de2ee402080091136055c09440b786ca0d1c3fe8d870c521d1c477403b802a02a436285bf068e0b4c0f682d501fe1b3434f801f06ca0d9c1b48351069e0d2c29f85050dde2164432885f0ff61cfc3c180070fea050409f807100ea01bc05b8b8f170a00ec10a824d0d9a1a7c236805919b61d1c0f240598e8e277201dc351069e0d2c01d8bb90e961d145448059021a11cc1e68476816f1a7c28286ef10be2a1c43287830f2218a405b88a313b61d4414d8cdb0fd2112a05bc1b90c3e06c410a8251046600ec5fc40a986ca1a7c366834b117a11b400f80a9065e22cc28286ef10be2a1c00388650f221cfc42c8a21016e0db445a88d3069a22ec462887506ca0da41a8834f06960d1c0a0813f00e201d40378bb90e961f243e28a89021a11cc23b86bd094e12f41ca83b105a607b41008b7d11a1043626b845b025102de282834d118a21d434f82bb06ca0d9c1b48351069e0d2c35d814100de2ee43a587a7152e0bd405b88cf037218b412886c50b7e187c0d88232816f1a7c3628b850b7e023c46840a9869622f41a688bb068e01f616182d505a602fc01a81b501d1007e1a58347002a007c05480b700fa02e44be833b123102e61988780816f0d340ad8965122e36d412981e1095101f603e80cb05860b4c62a83c4815322dc46a815118e60db445a401f869a0d2c00f803d0152056c196891681530d2c1a380a912f6246417788fb01962d4406d8a8503f22b2407d8115039102a63668365068e0054196832f11b21414054892d12d2249422b84a715cd02a63668b5105aa0b4c07f892508ae03ec07b869f0a0a1bbc42f800701b6045466d84770faa247c1c1820308fa114404c403d917a0cb445b401f8d9a0d941a6834b068e007c01e807d8586032c03e82ef012302440ea81cb03b61f52048c8f503c2073c3eb407d925a073c5a9403d868e0d2c1a683650d9a007c45e88b706da30ec45a401f833a0b0c01a801f019600a441481cf122d00a606580d7058600d416a86c505a603fc3c281a1042e201c14387fd19b6358c2f487cc803f00d445d88b705aa073c05f8838802b0054000846d004a250c014801f12160c3c46682f113ce28d44d3803d053e01f44f4844106620cf40ce8ba919661b64688407d8dd21a7c3148721027a31c453f885f150e1bd201ec4bf124e2fcc19d832d13d21c840ce8a7f18120e244f1401f802a11b40128943003e27a403e81af0585007e00f803d002a00a4485846d004a250c000869f0d9a233405b808382ea224200fc01508da00944a18347069a007c4ae403d88da009400a89430052242c50989268053005400082ed119900860e98082803f0b0c16a82d3006a02fc0d0801e802b11b40128001163e00a401080010222005405c803d097605fc0d783cf05e2109c4e289110db231cc161892d067a024427d80a8817300540888029004200044698b3d007a22d4469869911aa06bc2138db50db231cc09788b7118222cc0be84fb0b1900f6000836d002b0054086819d0db204440148021035e121c0bf84bb058602e4194817309f617fc218852b007902e64898721146a1b0453f8c71135e16fc26889ef13e6110c479864906722f2405c4487802a04340ce81110052000446a88b5025e28d445988c3062a05f427d84b70b0e31cc45b4015821a00a4000846d002904360148021035e0004086411180520084000811108e30d2c237c1af084f0f3c6da88bd05e225ea1e7c8d505e227d21b6c2ed05de234a088c34b033a06bc086c2c306620cbc46a88f309a21b22014c00108da00940148b1e80b724b421388f0805311bc010848705e21a7c27c84bb06da0b7c4b1852f021a277c1768911138a05fc3668239167e2bbc42f87bb0eba203443580070aa211c4014805b0e2a19841b8405b85da0d1c1a782d305aa2d6c0fe80ef0a06044404d83cf00b5121e23780210002234c59e84f90d3e06bc0aa8b3f10be001c52984710d7e) (ReplayFast.packedGroup 6 0x234410082d30252233c0ee85e714a20a4469a412984020b5c0778129118617b421c83ad076e232c5ae8b0d16462c6a094c6250ba61a6425e83890d7e212450d8ab719750486060801f11a60ba445c836d116a235463988b70d32002400a853f0b92192414f811b119e077421382c30db22e44189833d168621cc437886d1166185c31587c30ea61db452983710cd21afc0bc84a7097a230c22585f30fce16643e285650762168a08dc29f0c4a2d0c13286d908dd030600f88d306da22d400480c111a2080416b80ef0d9a046c46185ed08720eb41db88cb16ba2c6c3b28a3b108e21b45868715119e190c528411b8d9a1a6425e85dd0d7e211c42487fb14362adc38a864314a2233c310838919750306366801f11a60ba445c8699001217245c0886b144a34dc36686e902aa1d1c37786290c42141445b88cf11660a5420b401f802a007c45c86a701822f6c1908311146a230c2e587470c42053200fc6bb058a002400a82bb003e083c51a82f511861e9465988d10182231445f8155021b1b3434f85cb17021d1c43586270c36289416484f30ddd007e00a88b5003e030662a88d4811f29546da80c3006a0dfa00fc8c5117e21d4004869f0d9a055400f88d11706230c15185e1170a233c31083891602345c09e8447087e193442c886510be1fec3e1800706e2054c04085fc803f0554366869f0dd234dc00482a317021734324801f149621ac45e8629144a0d6445b84171165007e0aa82a3181a17344678747052a18a445b4009802a0d34004801f011e24c44b282e918aa258a054c4a5194d023e00f8009068e023c05482d280bb0b4407b803101420ecc02e81d71a7502de1d786490b9630c433486670b461044223856d14e902a61a380b7006225a42918b51002a07b40fc820103fa0ef406a80c105d227c44d682d501de19242e580a8818311b41cb8949128e24e425380c081ab10ec0188069196e046404c80bf08a207a469d40c1810e173c1d78711196a1afa05bc01505aa0b4c62a80ef01fe03dc0f6894b13c20b94489881b1962080442089ef13e60ef401b86490b822bd405489ae811f005445c88d505d23154469401f80120d941b3834d003e24c41748cd712c61b142f8895f0bd602f44b04059911207fc0fd843b1abe20a2014c05905d227c44d6892d005227b202cc947122a24e44a280298f1e18b440f8c7e803f002400f802906960d1c1b2836900b2005203cc031044216fc03682e913e2023c496406d928e023c48a405d85a203ec07b803101420ecc2ad8a691a750166050805905a600c40fc805d0192035469d405d96a200c40fe843b12d2148c366869f00f20ba44788505160a1bbc4d6886500d21cfc08c8cb7028203dc3c2809900ba01b461c82ab08a22c82014c34716a20d9c01482d505a603dc0d08035080a0fe42018c3f1962080408687e081430284499405996a225a429182d300621b340fe843b00b203dc064807905d223c45828b2b135901e622b894911b6129c6894059806207f421d81f91a7603540158059196e026202cc0310dd211b41a280ed055601e4590845100b20ba44788b051359016646d8b05127100c6357851c8053005402c834b033a0d1c16a80fb01ee03fc1698b5106ca0d9c23680b7006203b409082d5022603ec07b80ff05a62d443eb8d87034e080c661830501321b8c3728147005100c608a81130dd2035401880370f0a0a1c04c80c11962017461c82ab04de2c84227863c81830a1c47b890911ae358c582834919a629aa05bc2d5022603ec07b80ff05a62d44236820f05ca030440a80ed1b0e069c1018cc3060a026437186e5028e02da060c2d5022a03ec07b80ff05a62d4406a8031006e1e140948c3900bb101c3718b4c80b30d1c1a5819d05a607b416a80fb01ee03fc00a8b510d9a1a7c374836506ce0da42368113022a03041a280ed006200dc094811b0a6e32c4100855b00ba337459085bf087a0164097838d160226aa097c6cd025e34ac4d4412f99b6357447640599af6016208dc69f11ae23dc484850519b61bbc535886508fa1cfc2268451027e026408d8235061a1b8c6d641298d9a1a7c172894111b6336c49c847d08a202641408235040e09a44a386170b9a322a060c18b069606741a382d501f603dc07f82d306ce03540a281490182048640d8cb10402096c086cd2b100503065a880c105ca1f5c0d38203061a026437186e5005300a461f40c1902a069c101830d01321b8c37280b796e600a629e844f0ab9007e0048367068e22e41748bdb11a60b4c10088d11a560532004c34d068e002400f815b1176169c4b2401f8012007c121834b068e005401480b701820b04065810d12f6314c623410d81962d4401a80d702420bbc08681cb1082101420186e1182a0c1c0988093047d0436489810d0fad04864fa8b53021b1b840d1830681830b541698c5501ee068406d8840816f22f446a83310dc2305401a83070182068c41c40298012007c1b3834b068e00a405b82c3068e0d2c6cb82ef021a23ec06d80cb10362a12088c55d0e021582086c331122602ee06d80cb1036210205bc19d05aa0b0c19882d30d8a03bc07f80f701b607b42df89e11082361c0fc89f31226192405489af171e27bc351803a815312941d78b1b18b216a201dc1b90c4a0992014c8bd1b6a2352004c01f0152))) (q (q (ReplayFast.packedGroup 6 0x35c04f8111014e23b2088c32719b5029e252869f071215dc5678c44813f1a7c4ed88e90712051c40f8c44808f1bcc161403b803e002400a846d0b42048409d809f00760bbc0538111025e036c1de80cb03d202ec023896b0db207ba023c0690be6011a0f7c699134a129c0d941e9935e21040fc8a8282231a6448089130222242425380bb11f606d636c81b397021e1c5a740bb9b6a032c02040a788da005401d82ef0d3216840d9812f077a029c34086d50dae1b6405d80d718e6036c0da80690196011c50381e9094e1afc42388531092213c3b287fb0f86286c55b876d16d610cc0f781ff1b6a259c48c8d4b11be104c0ed86250a660b241d441ff835e0244312864a83df1f84697897683d336344b941b592d60cc4065832b0f9902ee097869913de27844d785c3094e1afc423884914421fec50d864916be04940f6852700d21c7c06588b101b60cfc42084eb0396157c5e280ba825f03fc11a8ae11951029e34c85a1036a31cc503812f13b624943248d05014d076e191817903fd06d634c89ef13c2170c09741b388da005401d82ef0d322404489818b0b86044448484a703661afc36586d9109223ec50d8ab7066236d40d7864b0a320cfa088c0d701fe34dc16a82d701b6032c165828d0fae10ec1b081a1023214e41618b5507be04420d9c5c30d3204be25386bf18be211a01dc5a113ea26b40eb892d0076076c03480db0cbe0a7c1de80cb008e0cc40e285bf12f602963128bc28077244401d80a50db225ec6da80cb09e102960eb892d01ae23c429f82990646271445580cb09e236d44bd8649170217344398b430c5604bc0f7822904f900ee0eb892d12220a64044818b0b8e00ea04fc13b0b42007c00483bf077606d40f486990b9e025c25e884710a62124428876514421fec3e18a1b0ee608d45b581b31a3e0c3c11f8457010e0ebc2988533042e104c5c68433002a14fc38a8d270c9e29d41bb817906e2029404f83d6847f27846c68b9112e508d607f8a311a6e2b84103c0db01960dfa0d9c6990b9e025c4238a21097a06cc04383af040e085e33f82118e1a168a103c5330a621a642e78097108e1fec4248a1b10a61f0c00a853f0e2a349c3278457097a1a6406d837708ae032c2bb84130fc227bc5f58253065605e4494830f03ff0a741b841b38d32173c04b88470eca12f45b587fb0866212455b88530f8627846c689db1312035c63988c112e6159c1c48adb14ce23a449286d917fa07040d982491a4e1cac5d7837083d306d4107813b02420aec00f82c5001227d44cc89c505ea31cc3d4865f125a0cc44bd86d903b6277c25285cb053e30c45a1861d0c560fd20edc0ff15c22d4a0dac5a1077e0eec09d8121003e002400a81b503b60bbc48980d703d2242407f8b551a6e0b5c16a85390596325a0f4c699012e211c0f2c3af01f9076e09d8121003e00244fa81db03ae24b406b8911115a06d42d083bf077600542fd81e513be03fc1658c9b16a907963248299075e03f441886670c2e00845a941db83ae24b406b8911115a06d42d083bf077611b4044818b0ace0e240dc858910321fec51489df05962d54276897a83af094c5a9413b8242007c004813a836b173c2e88910834f05e4150418b921a0bbc4f641738d3e1bb442f8a8714a6299c04b89ec82771b3434f8b8110d621b45128a53028e04ec0ad81490792036c06b80cb0b921ff404b81f91506238a0adc5c10c4204a20a4c0d711d9041e1928106828f1a7c1938a3282770f24177878c82531b343a3836b1685048615d801f058a002400a86bb18aa04841078993146a32c417a87a5025227bc4f089af0d4602a2094c6c50b7e08e434f80c1132226f408689a88243005400f86c50b7e31542d08009024204ec48989ef0c920a8c5c789af0776052433f86d9033a035c14a88f3125e04a4191815a82530494438886f0f261d4c09481470b49056e33f8649002a149c5aa89e1094a0ebc07e88230f721fac21e837102de1574275833e82930a8c324801518aa27244ce88af170221ac438886f14361e4c3a9876d0cd205244f087db146207b422a85a50b520f041e1867108e9052615184a5075e04a42998c5b016d04ee3668009003e048400a86c50b7e1aec15d82c50a7e19245c0887310d621bc3e18a250ea61db4280814916862174334861b0c5204ec0ab815b064e346c06b8c1911d9056e34f86ef06e213cc051856a82af0dd41bc85a282771b142d083bf027617e20a4c5010d3e0dac15186ef0d9e23f448182f509e61eac3f1413b8d9a2e04437876d0c921b142df8b430cd218a421e813b064e306468d413b90e21e4c4358a2510e61f0c366869f002a1bbc1b884eb0a0a05bc2ae8527025204ec3ed80ff0a72035c16a88d9051a0a541b0413b81ae23a2094c457094a21a2090c0150d8a16fc62a85a10a7e15fc35185f9077e0484457899d1392244c151803b125e035c4798145061e04a409d8b5f028f0f744f041458586032c57b413b8546192469b812916be07b410881ef05a605a413286190c4604bc5c88125033a2d241ae813a825f21cc43787c30eda0dc4334817102f22ab2094c649105a288441387c3106221b41b886670cd22f2c5c081790c46112c36b8bb682431b1435185bf018334ac310836b0e8d007e00f836d11a622d417488b90182235463988b70242) (ReplayFast.packedGroup 6 0x71c0ed81ed053e1d2c1d4824704f9032633f8a210422049a05bc5cb13e102d61d78649170221c443787930ea62c6c2d480ef15d501b62368039010a0e5c4f889c5115626644a483bf077600ec00f8015064202a429184a500d902a645680a781fe28c416b8ae108d20dfc0fe843b19b101b61d784570d9a002400a853f00d9021601d8039003e00542368cb118aa1dac4c9808513de27cc05489e0810b11b401c803b19621dac1078085128e0e344ee8621094a248420540858d9a11b401c8015007632c43b580090a7e056c4a288a3132226f44ed832108ae12941d7806d8c92172c0948c31021a03f45c586270ee21ee441888590a66051c64e83710cd2028c0c1403b8072007c0048031007601b40428b8312010216036803105ca2e0c49c406d802a00c45c28c551ad61a7c03688f716b2243442b813d10be33a4252890909b21b0a036c3bf002a00c45c28c551ad61b3434f82e51ada25142ca83890c4207fc5d289150c9a01b44a080ff11160e2449d893511061b3402a88db028e0c9c42c886510be2c043fd87c3000e10fc2238371010205c42fe406d894a0e2436684570276236c49d8935110616546638c43016a01560648bd4807700e401d88e5128d00ee01c8031002a31546b5869f001200ec02a86c50bde29ac49c405580aa0b940ad890c80ab056c4a2403b807200c400a801f0d8a16fc36183bf077634dc62a800908da1a7c01d80ff16aa297451885270aae14e42348b1119b21f6c16a886b0f8e03b41468a2506c207dc400806d05ca041c47a403b8d9a1a7c00480150a7e00ec43d88fd12062d64484810d08ae12941d7864902522e04618877101fa2e2c313886f0f7220c442c85330ea6051c64e80b706e202140c1403b8d9a1a7c1728883126a250422b84a5075e1924094805518b62e2c313861b169100e600f800908da00ec0538111025e0a8409a8699025e26ac1de89dd00d2129c065822f0ba61afc424884f143628943b6818b13e631cc4958d01154a189401c866a83171b340a383e2826b04bc09a82011a6e0b4c16b816901ee09242aa8291013232cc4d68ac70bda325209ac39913e10446004801f0076029c088813505de243c2b880db01960a743eb82191b0e08140af8cbc826b04d45c2826f170a032c2788212826b27c45c789aa8223002400f803b014e0054088813503160bbc0f7890e83170bd41828cea826b06e435d82ef0316243c4898909094e04d20b2c29f1552214a09ac0d711ae240c47e887b01b6032c3eb81951b0e222c102857904a603ec12688f5035e0b040d1816511f60d8436c8271161a1b1c14f813510a506e6053801508da0bd41688305031626b44fa81d7125a0a640dc81d7125a2714455899901ae036c0658b5311e2288c0ca888b040a15e407d8113049a0b040d1816512f60d8413882910b7a28ac31282570db2149c09a88730e2d095e2b0855d0a161be469e413586461f0c3da879106e2095c5d7813500e21cac15c82fc82cb1b8452a816509ce0c2a182cb8318aa26ba17ac9f118aa27ca088c01f00761b3408882ef121e07bc4848457094e035c46b83271a250446004801f0076029c00a811101fe34dc16b82d501b6032c146843b023208d4675888b17061f3211ac0ff05aa0b5c14689f113561b1403383e10a722d52088c009003e00ec0538111046a0b4648883490d8908d606b81a70d9a1ba410981af046a2e0c4cc88ab138a062c5a988f1039e0c9c0a3892d10b221943168299157a1fec3c8807500de2c4438a82510a6214cc48e42358196036c06b89ad1352043c47187cd0d8a0c9c10285790b7e16f415186431a2d084e06580db058608d45c18b53144608142bc8212846b011c4d641a793be2e0c4d241118d9a243c4f889eb13ba1b142df82a30c422e94323864d08ae265445386cd0d3e035c47783270a0a051c42c886510be1fec3e180071622069c20a8476814f0efc05382ef046a044409781dd1a3e036c08780cb17360d6c4014111921e07bc088891301760a762b880db019608643eb82050f390446366890901ae044446b4235814e11b411a812f053a0a861008d3705a60b5c0b480f70492155414883610caa35cc2038d3c853b1a644f589dd0712176404b8849050f286c55242498d1a15e45fd423585de1a64487890d0712176404b884914362a9410bc90903df03fc4458548814f0054053812f042e27c410082d701ee2b1c0f789f51b6a2b145a94217825e32cc62a89dd042e27ca053c015014e08d412489f113ea09be2b880cb16a613c4102824d9b6a1e72124cc55170a27ca11ac0a7002a11b40f489f1122227b44fa808919d6075c49681b90bb60e241df89df021e115c25288210b12159433f84a516a615dc10287eb165a16f20f4c6c51a6e31544f989ef046a07a44f04235894a0efc62a8047035e1bcc2bb81450fe224bc50e8b44814f029c11a89f119d607be36681ef13bd08d636683bf170a0eec11a89dd16aa035c29388ef162208fe54e8146846b2e1410bc6cd01ae044447740a78d9a029c4f889ed0712085c67589de842f115c252813b079107fe685862d03722c5209dc69f027507be06b811111e1029e1df8d370d8a17e405381e98fb616c41028206814f0efc37486c50bf2011c0d785bf0d9a029a09dc505180e051a090c69f071218846148c44814f)) (q (ReplayFast.packedGroup 6 0x164170808b04f206ec32f833112f60ad419d892d01ae23c4236808913da175414f862505820e240dd865f13f60c3c0658b53049207ec0d6822700a21ec43d987ad000e2a1c54887b90b0609541b88685027211da045c05905c206ec04581350bda01a40658b53158e07ec110408b80b21b3423682e1011227b41e480638baa18841c4808b028d01660dd8015012e04d42f6806900c607742b88a830b360e7c02c4063812e04d4236806312c6253c4aa88870376257c50280a704f21534579894d0db20c54076810d094e2c3405d884710a6186431187fb0f861c5438b83550cba2d240bc837081db01a42f683b701b62aba05dc6d908ae129c586884710921eb43fd8a1b156e1c5438b8cbb0c8e14c41c78391056e0ae408f82fc814f258c502895f0376025c09a85ed08da018c053862110b2217c01d87fb14a6190c58886bf0a4e129c4cf810c812f11b40318963037616841df85dd012e212451280a704f21534579894d0176257c064c1dd0bce15c406d88e08177177404b88470ff61b6438a8355062a21443b98849156e286c42987c3097a0e241438cbb0cba196c1b883d102a605e421740a78d9a051c06b88dc804f00e4659802680771b3438a8ba510d60dac4b64027802a00e4005801f18aa2e1405b803b004e1b345c186c5014e16fc06482dd017606bc090832501ab032c04840bb801600e405d801e8103020464c40c987121a8c05b88f903fe245c05d81e1039e12a205dc3890c421a8c05b8d1b01ae04f4255808b90be14140038a870b061a1423b401f9176007c1708cb311a500e600580090072032407680bb011601da05dc96105c227c2045c9fb002a11b405d813500d2035454181dd0be60894140843b041a035c08c8019197a15d4010859b083e0984156808b08a20fb424984950d26157437e84dd0a49035606a827902920b844f6865f0b8204ea0a4c64912c6257c502854d129a2e44437876d0142191209ac95305c226b205dc649041e172c0a4815704f202ec09a82e1133222ac4e280d70cbe25ec478830f06761b645c882b5125a21cc437829f0f861ed43b6866706e2076c02882fd0c3a18ac0b882290c7d055e2e5869f0d9a2e04435886d144a294c0a38097079105262e580d504f204d417089ed0cbe04ee19d892d053e18945a1833109f904d6236896300c6153425e81b5129904361be89de81db032401c800b001203b4086894702230b6c4b0410d8012002c01c80c901da32c400a846d0ed6106c0ad80f398aa098c4a540ed81da32c451a89ab01da005406a8c55146a26ba06ac6cd01a903b600a8c5519621b142df80ed13e627ac34f86210712062c42f8007150e160c34280d708ee141447740ed802a1b142df8cb118aa0aec32480ed0d9a1b644f7822b033a02e40508625084620ca076c649002a1b142df8cb118aa0aec5c0887310d621bc43687b5156e1d4c3b6815701aa27bc4e4822b12ca1a8c2b380a114ce339c18781f30172186431182c703e225f4345805108b21cd206acb8110d6289434f815b028e0522064c0390016002400a88bb11a20b844698c5519622354467869f02b500e60058009003e02dc01c81ba816f335c06288f6814f298c4a94039802a00e462a80270d9a2e044358a25028e01b606b84aa8077257c16e890c8073258416e890e804f244c16e8964803f24dc45d400b802a11b400f80390076002c174888500da080405389390bda01a411180b701ee03ec26f802701fe0212013c069004d02de51c85430231029e10082e9110a029c07f8a8d1472222c49e8814814f12f41df82e90d321aec291810f173625142ec81eb012d028614f8c6a80db00e400582e90076007c004801500da24e403480a101fe04640c683f2814300541748947110a1a6435d853f08da148c1de84a70b22281c4a286bf0c9206cc0ad884710921b643fd8a1b014204946ab80d500320044076813307ed01b600582e90072251c44286990d7600ec00f8009002a0efc25e85cf07761afc42381e5014e148a005c03b0072007c004801508da002c1008d37196601b44d685ed00d209ec16b849901ee03ec6678085004f009c32a809907fa324c2288b26810b08042f68084816b080469b86cd0c42102c42c87fb0e2a190c042c55517ee324c1c0406d88da32cc1cb89491a6e08041df82d701fe03dc291810f08ae12945cd89ed07121754042806d0cfe1b644bd800d00ca06144e1892c810b0efc0878b9b13da1fac2bb406d8ff61c5432185550aca1d0c15e8bb5162d002e01d8039003e002400a846d001601b44d68069002a11b41cb89f1115a252404280ff01ee03ec29183bd038a115c05a86d912f6355c06a81f903920e7205ac5c10c92159c4568b8110d621bc55b87490ea631ec15982f9125a25ec0c2800c815301a44f880ff01ee0ef40ad81c4810b22b416b811903fa10ea036ccb118aa1dac4c983bd00da26a44d7815b135501b665885f500d205ea005c03b0072007c004801508da0efc1dd8085129227c41cb806d13ea02dc054852308ae12941d780b50d0619fc36a86d701921e543dc87eb106215dc4f680f3094a115c0058474816b002425280b481e732940cc400b875e115c4e288ab1332083c16280150a7e0e2c1c282c90fc61d5c3bb86490b4620b44158cc50f2614cc58d80ef01e60afc1bb82d70016) (ReplayFast.packedGroup 6 0x222c5c2894500aa18842eb88db064e14145738adf138e10f41c183c712720edc03383e6800f19e433b866d000e25944d0846b01ae2e0c46e86c5170a254c0a385bf12be217c310838915c9001e003809f978e33ac4f840079a6e035c0458a45000d022e55c88ef01fe222c36282070b61001e06b82a3000e01de03b830f064e0c8c0a2892e80ef19dc03b808b06e21eec5128147170626ba045c16f034e03fc5c1888b19b2032c3e6407780ee2bf45c281e880ef34dc33b814710ca1f0c1b8816f00ee03fc4458cd90d8a032c1bf85b080ef0efc33b846d021e08f402381af013d001e69b820f0cf619dc3368a1f112a01dc282814712d203fc3ed885f06ba315c361800703421c84161843b08e611dc1968119125608d41e3829a810300f400586a90d6a1c6c33c86770cfa19b446a88bb10ea16dc46988b900fa34dc0aa80810266022c0ce8417116e041c44888590f5a0bf4028814f0452050c31485e105360dbc0c54081916632cc04088b481170cbc16181af17ba022c65e88ce810317840a3885f150e2e144678621168d00f600586a90d6a1acc358871b068e0d2c4bd803d0102031408681b511f103160a880c5118e222406b82ca82a304840e2408191a6054445c403d80161aa41b28367068e1ad435986b10e3600f40dd810d12ca2684498808112c504364b482d3021a24220ddc8bb0b6e2a8445a403d80161aa41a386b3007a16fc2f081bb00f907164b48a6c837706e44b486c508d506e636289de80fb16dc4698b83118500f600586a906960d943878367068e1ad438d866d08da00f403e8965018a26842358081910e020203ec6a90d661ac438d866d12d20b5416989e113be25044ee80f7040a292c0358d1714e2185c49289db03c22e4a01ec97b11aa22ec45c806b007a01f203ac3f10c5601d41198254836b153449841a38c922bec33340d581aa0ca20cfc1cd06b506660e88c8c832f1ac460e418f8b8209920c5c42d07d5060e198819e82f71ac42244179900a097207ec6b101f9003e007893c801b34dc00641738d6e12320adc5cd18b5005e00b81c882af1a74622415385da1002027c571009d052635b8ad082831a84205413f8aea18e2022c04518c9015606b8054827714fc1a941398a26133a09ac3bf1b1100ce210803282630ecc456820105ae003407b8434825731cc45c412181ae1b841988c15060e032c5a88db501b6068c201813101f60b5208fc2a90131046e01e88b8821b08044ee40f9864e0c94187815501ae032c16180db0b162362076c6491a2e0a8c01f40bd8e3a29fa03dc33d025501be10785a1007e0c8419388011172236c03d8054807f170432486210d9a04f467e80bd184a21641538297085a28843fd8b5f0e2a00fc0cb834d00dd03263bd81f4818f188430086ec817712fc05d40c191aa055456140bf9702296436d40a7851e023c2d78bac813b0b7445d407d80fa22e2040c34d129e0d44366869f01ae2e143628b8311ba257c2df8953028e188468b8adf0712217c223843f000e020203bc32707c501ae192806a80df063c0fa401591aa234404e88ce801701dc00582f105da2444173894905be258c00a810b08da01bc044c9f100b7080402d406f85e20bb448882e7129231cc496829f0dd2042c037829f13da022431285c104ca11c408d406f83ba109c161833d11e205d4031c34b062a0fa202dc2d305ae05a405f8ac7145e36d419e836101d20a0c015821a803f206c26440158016042c03b83cf05be0bc44b182ed1222005429f805b135a018c2f980a705e20b9c4a482ed1222077416182390d9a1a7c4e288ab003e1bb442c886510be1fec39f800717ae2e045e88d2712f60d441b48c3b065e24b44788505027e050459784d500de0dca00fc6cd0c2e18a4010892d16e20a5400f406380ee002c178805b135a042c1e7869f05be258c1768911002a27b46b28063014f27c4100827b1759018e2e0815b06ca1d1a02dc00b05be0bc403b896305da244408583bf014e27c410082d700b602fc1ff405b80160b7c178807712c6029c4f882e712920bb448884bf02160f3c366869f13da018c01cc8f10baa2dc401c8ac5064a016a05dc5d5047200e2053c00b021601dc1e786cd0d3e0bc4173894905da24442e580a703ba08e416187470c5224b414a8339003f25ec00f88f0814f172c005810b00ee0f3c366869f05e227b46b2815b06ca05ca03bc00b002a01dc0538c551a71029e03b800b05da0b9c47b8cb3001601dc696869f05ce0bb447b82df0802029c658894480ef005462a800b05da0b7c2008027146a32cc03b89ab135e15f40538cb11351029e2e080c080ef002c0138cb100ed025e64980c6811717540904077801612fc01382ed05be10046598d370d8a16fc03b89f313de134432488f308a611140ce892f0db20d2c07c40778d3e1b3411c803913d61d1c31489291876067420b834b172208fc47640398d3e188401c402785da244c3668239004e2e0c02cc901097e2e14480869f121a215c6c4803987121bb442f8007150e32ea013c2ed121e08e434f80270e8e35bc2e58b8f1201009e36688570c5223d4611829511ae067400fc1470696219a005c009001600e400f802700ee06ec236805905c2022c06480971505022e02c82e10376197c04581350bda01a404b82c10441025e0fd8b528117)))) (q (q (q (ReplayFast.packedGroup 6 0x2514037800100da01ee62a894a80df1ac435a8a6d128e22a4498406d8d3a1ba4036820f1a861ac401f806f188501b605b86c50b2a16fc6958947181e22a4536894100da01de193860680db188434e86cd127624d44418d170dda2b7c66386470e22216421f8447068e1d94650845d05aa03bc24883c30915019e02a80670e36002c03b89d1196201b203bc71b001601dc659806c80ef1c6c005800118aa21844eb89d300ee083c02140778e36002c036c2e5120d019e0028059804624fa02ac00511721c6c00588c91ad222d402a88d5146a32cc62a8067118501566b488b5029a22e41908d6900aa22d2020c0d101c620e2002c02300822a0402080df004601040028959069a01644838663196232cc18789d113a6170402189d706620cec4bd89231a06029202cc2dd12b1010600280231192234c04e88b51966234402c88d518aa23340b588cb146a010202cc09d00b100560698192800b008c0368a8100da0054011807701be241c4eb8cb318aa274c358800480ef008c03680150472037c4838cb313a632c402189d080db005401188c911a622d451a88c300b2235462a8cb300cf23340b588d110ee232a02cc8b502aa32c446780558622010e34e86b1007d005601180431502010c00a820f0046016402a8c5502ba037c4e98d2115750156011801500aa010a02cc6b10002315402ac0df13ad010e01180151192234c46a802d18aa233402188d10546015423080e50d8a2e0c5c288b30b7e230c467817d088601441298479116e230431287be80ab0a3c028c0e701a620e2021cc55119a34dc15186c500a2232c0218877119e17bc461405188c20394459817d00c622f4023cdb514aa1b840d28ab2808700b4465871910de1d4c67681ed1759010643b88c2802b010400a802300862a045c280df13a5010e020801500462a0407c80df0d8a16fc36686e913a202ac4e982a31a2e18845c1864315be1bb44d1804710ca217c0d78783150e055c16683cb0aca08540f68d708083005401188c911a623443748afd0546055436686e91706230c5c285e1119e1a7468b86211602030432186470c9a10f421f844710b221943d687c302aa231445f887501ca039c06988b3107208144458579051e0b4c2de8461068e1254349837102de05c42ae8a7509d6178c37188bd0f3a048c0d78af905f9005600a80230d6200042d086cd01be036c065884313aa17341518d2b00821b144e889230bde074c2ba829513460eec3ce897103da080c1a58197075e27344b48b4106c1005601188c9002a039445940418532173401e401582aa1ac42d086cd0dd200542e68649054600f445b81e3052a22f407380d306962e44031883910e621ac43785750f3a1ed4512875303da16943388687026e1bba01ec6490d621b3403586290ce2199c5d28831068e2f82011c00705e2000c011800718960b9c6658c551291000e00382f10005006616f89628007000c00c896305be001a00cc01900161ad402a40038032008c003810b08da000c488800b0d62022201cc347069625ec0c18c14800700640118007001619b433d86b1005a315401c8133067a033c0bc82c3008206bc01e8b831966000c485403d921e0cac6024039975200e45c18cb31202242c46b84bf08862e6427d8a9a80732ea448789e511de31cc51a84bb09f624ac4d583230b0d00b61a3834b086d008e005871b0d621aa40118949128e006465988f68047001c011800b0d6a1aa40a989628047002c35486b10cf619e433b866d000e00f44fa8bc713e200644888201151a0b4c0b48ac7004625ec5628361062e20dc148828314a2330401689ed1aca26b42df873a804708040068c950bce17b44f689ad097e008c2828038807b002c33b8007003200f46598913170608e402c403d8032002c3588677000e287c4878a35135602ec1b1401985da001e00586a90d6a1acc358871b007a001c00c8043178e25244f88ceb12c5010e028806700aa1c6c2368d3700da010c14f80d5125632cc47a406d81ae0cc403b82cb0631014662a871b00a224c44a3889914d90146151820f18aa11b403d897b008626844ae8b8312a60144036404392f6315469b80d7011601f407f89690d8a15ec6908191008501f64ee89d900a22a4c0dc407b81ae01dc4638889059501de62a81808033002c35485b711a6050c0058007120a1aa44698c55119a01f438d88b90b6e1ad445d803d054600644bd805111660cf416181af0495014618a84fb02fa17941b840199a6e1b841988db5035e006403d824a803336d401a846d01d200640808a8d0186023c2d9849c800f002c35486b50d661ac4040800700a2019e38d8d53129101460288bc713e2258c4c5891080a3014402ac9a1196623e2028c0511966085a028c895121e264c57e4007810200f400586a90d6a1acc358871b0cf219dc33e866d0546001c4bd805512961abc4a3893b1106223c5c289450c42175c063883d1a2e2b7c42c886510be191c32687ad0f862a1c17e805106e206c40a7823101462fe202ac6790cee19b402a8965134211ac5c28b8312be35b44a98621131e031a02ac2a3013e01545228d3700ce035c0454067826601da02ac89512d203fc3ed828d0d861b141b0872102c22d04021c0430231001e151871b0cf619dc336800712961abc498894714da25a407f835f06ba) (ReplayFast.packedGroup 6 0x144a48029019a11b44d6808b13be043c040809501ba2e6c41b89f103f207342ba83af035a089c2e5807500e225ec159827517ad01c601f8031005200144a4871b11a60004040806d0a26033406e8837039a26b404589df021e2e6c4f883af0b9611b404a81f90aea06b403a80fd10621e243248227032a22b44e288ab0dc20ecc11d892d08760a7c128824f03460364334862b0c3a0bfc478843d159201c4044c55d01de1cf4293854f092101d632481f9032a00fc469820f058a01b400289490e36000428988ad138a22ac4cc834706960d441a78ac912f6036407d811502260ecc11d88f1043624b404c82930166026c2ae8bb90e96149c3bd8a9703ea16a40bd88270f1221b403a8c7d0e2502060188081007e27b4469806d0116043c4ef89ad019a02244bd86d9017e27c410082d701f6037404ec837144615e41b082910b79022601f89ad13da17540148031010200144a486a511a601b438d80010116043c28980cd01ba20dc0fc83b3125a189414f826d13e215e423c8b610b7a05a423181130c8614f45d2855d0cfe10f40964081807e27b4469806d000a25240668347069625ec55089f101ba09b441b83b3125900a6002803f066e00fc4698029006201a44fa86cd000a252419084670e36000403688ad01020e6c2f983ef08a202244bd82b3013e0504377861709d6165c504408980ba0d7c2654081807e00c40148005129227d423389ed0112020404e803f11a601a400289490e36000403688ad06ba10ec066811901fe02a42f680b4811300fc4fa8031011227b2040c97b0566020404fc03f13ea00144a4832108ce21943cf82be811300fc107800512920c84044409d807e083c00289490642023e1a38089954201ee02189f0805300fc0028337007e00a401888d300da00144a4808b021e2e6c4f8807d13ea0c84233807b019a01e44bd82b30fbe1e5415f4079807e234c002894913ea0c84233871b000201b4456835f06ba10ec04c806502320b3c06e8185106e073403c407b807e00c403d88d280bb206c06680dd1a7500a601f8005066e00fc002894913ea0174040803f11a601b400289490e3600c4045810f13be0b144f6807d041e26b44fa86cd0642119c4e288ab1332216442f87fb0fa62a1c38a8643005225ec04489f1040216ec2df8056805300fc469806d000a252438d80010062022c4fa832108ce22b41af835d08760264066806502320b3c06e8185106e00a42bc8554811730bc07f8c8f0775017601f89f5000a252402e80819aca050202ec03f11a600c416289ed00fa083c4d689f50d9a00144a4832108ce1c6c036846d1156266442c87fb1622149c040805d12f6022455089f081131714044405d800a00fc469806d08da252438d89f500fa1fec58885270102288401889ed135a0c8423382f7154227c4014814903da0172040c523199a32ba03ec031007e234c1a68963068e01ee036881b075501de32485cb0b4500c601f8005006101b601f80678046275202ac7110b4500fe01f8cb1007e019c002805500ee01b45c288e480ef001402a8067007e01b438d800118aa00146b5800500aa019c01f806d00f602dc47e890310fa1a842d0871b00022e3c36283bb120216fc6178649121201ac1d788f500fa23ec03b85090a220ed437188790c621194626847a80fb1a84324806b0d9a0c841a582b317ae03f40cb887310b21ed40a086cf167e0bf417d862709a6066c13b873480f7001402a8067007e0b940364077819a01dc040807b0ca603ac308807d05a90206066807700f61a4404086310c29020623180dd06fe04fc00e407b88fe163c34940778d1e1b8c372806f874211fa036c06d170a251a036c06f000201ec47b86cd0b4201bc49a88830c920a8c16e85cd12622e3c1dd8939185e25041d7815b00da16a42d181ed0ce21a142b680771496189c4c38d7701fa21c441887930cd2111c5a48bd3092101b632486cd1442209c418886d0cce19a45e8861b0c4e111c5a4403f8102001402a806700da1c6c000803f18aa27ba040c03f000a0154033806d0e36000404080f30e3600046598a35132631544d789e113e61b6c1368827125e21b45eb897b0766033406e88408103001402a806700da00fc38d80010d861c746b5403f800a0154033806d010200fc20d8cb313d61c6c0008649137a264410786a10d9a0c841628a3513261b144d489db0b7e0ebc035892901162e0407e819710e621bc42c81ed0f6a1d4c0a08b3f0d9e168c31386870ade0334047897b05fa0bec269827701921f72047c3b3001a2db43f0408b868e206c06e825a807f001402a806700da0204659803f0222019c02a8cb30e360004310814110be2a1c3e988590ff626544e088a7041e28d44c986c5135627742df8057068e206c06680dd100500fe38d820f0d420c8401f40898566159c38d885910be1eb451087fb0e862a1c17d81491a4e117c6aa819b1b310206002805500ce01b46c5800500aa019c040806d0112215c487814110b2217c3fd87d3150e02dc47e887b120622a45c186c5121224042df8057068e0b5416980f7040a03743eb40578d9a0c8438d8b110e2a331c29985310c9a198415382450e620e1c3a281570386015c1e9848507b10226172806c8103001402a80670b4201b435083210e3635bc076407d8d221a3c03f877c80db)) (q (ReplayFast.packedGroup 6 0x1245c283ba808b001467a804d000a004400c802d18aa21f40118907008e25ec07288d7062a240409a84611216243443e806d0d8a1b0c02285f90b5a266c3498a8d0df61be4161807501221b1c14f8c1e808f118402340558046268a01fc68f0dba1b7c037402d80220014016897b14ae315401f82ed00b900b60168cf4807b0b0c69b8bad03422aca016c10b00da0cc418f82c306be34dc5d68bab0342315c05386c48033004400c8004804b016438d8c550049007e03989268033042c173806d005a2c7c62a89428023001400880190022001403c801100aa01fc01e801f00f9022607380d3106d01f6008807f00fa00f200fc1dd0586067c4568023003e27541808ab280ff00440028079002200f401189d5000a042c03f407d80462754008800502160b9c0448948803f00141738023003e01f44a4408b85da244202ac011000a042c02a803d0046275416f896305ce252403f80898102039407380d30686007c41b81f902d20d8465580168103034c517407f81ce034c569883680ab00440028019002227b401e80050022015403cc2e71291015600889f50d3a1b340028055004627540728c3b11e2020c4964055802227d44d68347154227c402a89df003e01e403ec0e713a901e6358800a80ab0d1c55089f10b8a159c358800509660ebc61d892d1a1621645108055024d00f6008804d122100460088cb1007a30cc002404988c201245248a37173e040426d84e3190610a4349857506f500fe01f89a7007e12bc4d2405d921624240bf852d0561015e17688d6807b0044658800500da01740028cf512f60c5c1a580570d9a004400286c5170a16fc026890310f623f4487803d0d6219245c08c2303c621cc435886f11ae039c06987c30f6a28943a981750fae0dc42ba879d03da16943388687025213d417e811d11410176002805d00db0b7c0a9405d802200141768cf50d8a2e1414a85bf007b243c47a829f0079015e00880051962009a019c023120d009e1768cf5004e241a017c2e70009004600282e7000a004402b802f1296338c4f78afd0d8a1b0c07285bf11e605d403682ed122632cc4ab80e701a627cc51b88410c92149c2a9832b0396206c0fc8c83068e00cc1d38125083e21cc43787c30eda0dc40508293125e02e402e826880db0c3c19182c301a62bdc4974057805e252c026891313c226bc4f78cb30baa27cc1d78649156a2884413883110da02845eb892f187625ea017c011000a042c02b8945114a01e4230804d121a2bf436286c3196616fc4ab89eb149228dc08281030aa6320c03a806d103607e400b8c3b06c202340174079800a0044026890d0216351c65989eb1352172c4528ad300da30ec07380d30dcd01b64948cff0079015e0088057062e0c9c4bd804d0472200446d8afd03ee221403f806c80eb10a467c406d8a2a11fc21480d106f5015e02b804d000a1fe416f88f880af0134008800500ae010c57e869d0d9a01b465988f700ea0d1c03c80e5112205d446b407991ea039c06987d7012215e410282c3065a1e7203ac6c30d8a118416a82d3020208144cd87d7146e154c214406d8d3a243c1dd89470d8a292451b86c30b7e040429385530c42039c641813d10060e0c42c885f10361fec54383470b0619e4588405d83561e7202bc04d00220014021810b00ae32cc47b828f01ce034c3eb40578216243c4a38ad301ce034c401404d85da0012022c46116fd00fe26284b313b1004600282e7001a00443588023006332cc4e9401180220032014c02313a50046005893f134627442ea800b13ae1a741078cb3047203b44e9400d800a008c1768906800b00a40d7803f11a6001403688ad0022011406680dd106e0134488803113da003419b404d929201340db839b033224b2022c011005206bc01f88d3000a252403688ad13ea0c84022891100d200c44f6804313e227fc2f6849912c500c62f980af15c5004601f88d3000a01b400883ab0aea0114488805d007e0114488801111a601b400289490e3600040188513005206bc038892d037a0a7c03e83370a2601c449683ab0dc215d40ca89ad0e3622b44e288ab011607e44ef810f035a2e6c11d89f1087619242e583af01fa20c40d186690cce0bfc21e843f0c3a0224564403180ae00c4002803f00da004446983ab0aea017619b8029035e07e43ce4057807e001419b803f11a601b40028011019a00c4045810f173601e402e4045800a00fc1754011805206bc01f88d3000a252438d800100da27b402681bf122224b402b8513019a01d4040897b06960cdc4bd86d9135a22b404589df021e02fc4f8820105ae03ec04e801100be2db4022821b01320a142aa40818dc20aba03ac63b0c6603c44c14057807e00144a4802913da06fc496804d122226b42ea88d300da2714455899913ea35941908043028227c442c885f0ff61f4c54389ff12c6022c09889df12f60d2c02b40718dc22e9a014c029007e001419b4029807e234c0368029019a00c403880dd00d220dc00689ed0be6087a006c03f11a601a4036800512921c6c00080cd01ba20dc0fc8075002e24b4456800d04da0a944f880851892288a03ac187196d003601f88d300da00144a4871b0002144c06680dd106e07e445681a9076624b413689f108f2355c0b4800d08c610ec2288cd080e300c401f88d300da) (ReplayFast.packedGroup 6 0x49e0c68000824b1424000412188a2000208fc51700010476289800082230764014410d85560aa4048407d881a0e4c03e844a80030004466800d07f504262f987f6800300344f386a90001041650a801e818b02dc06a84650189040e317872881db02e43494095944219242e483af17ea03b2029c09500a500f604a803c808b02540224075812a01d2080c095156503f604a837a81f3025420240f3812a0fe204cc0950a6d024604a809880ff0254078883907f2100c2028083000201fc04840f185e2001203fc53f027201fa076c3af0b9e19240b980ef0c8203f2041c6a9000900b62d0802c8053020c0144085810a00a2022c045005103ae550802881d32e6c014404f809e00a2073c5b90051039626f802881c7222c01440e1958a00a206bca5100510356627802881a326ec01440cf991e00a2064c5550051031e6c38028818b10ac01440c3999e00a2060ccb3005102fe3ec8028817b07ec01440bb840a00a205cc579005102de1008028816b179c01440b38bda00a2057c5bd005102ae2dd80288153168432940a78b42195a052c5710051028e2d083bc813f16842fb409d8b420eea04bc5a10bf5025600286bb13f234dc44440918046210a014c02900ce251a047c1cd15b900ee0fc803a81171b4427786ea805300a404580df11a1022e00682f113e102261c18482810b01a42f68220810715c440e407b80f62342040c69b0d2e251203fc409003a004c00d837b06fe11fa03ec7c90fcd01ee005800505d2013417088b9117601b41008aa100a20b042bc815f158901e60fb88b680e71184349406f8a5a123a036c32b00a1019e174800480bb1434520400d8d76003202dcab7109220643fd8a21156a2f4424286be80af1a5c312818e80ab13fc42d401783f2005a029c1e703a60dfa026c2f105de22d2024c18d0001011e31089d0807b325408f821c8077073410e40398072321c48a403986460c7446d402f89c214f2016c61105161962013c8d502aa3512004c0230012239c00280259192035c6b04009804623240048011004a2744483800505c20ba44ac893f18e6036c4918663066225c436c802713a600142e18188804f323c56280f7108500964e889d7064e0014174893f120e0b844ac812f139a1b3434b86a9008618842e9876113a600ec2588c8f1a6e190c4d180f70109007e34b85d909621afa008c2ef00090026002834706960d340048023119225c44ac81211ac1002e00286a900162322004c005069a0d1c35482ef00120d9448389d112b2275c5508046800b0034008896305be0012008c00d000a01e40068019002203944784011800a009c00f8025003200343918011125a0cec4cb851b081e0c0c0844011801a0c8c016800d13ce009401c800502ea0b1400c846d00220efc198802f12f6018c029402f804a00340b1833106e22efc4bd4027801a001403c801100320094289800502ea003423688ad005e00e4176803d12220c3c198837112f61ee436c80630ff6009c4f88643008a080413d855480730a8c14f891118e624b2018c6e106621c22017c025001a001401c808a804b00340178949001a00940088019115a0014045839b0be607742cd868d0aea2aca012c00d000a01e4006802513d9009e38a81250d621acc5e3852713e2333459a4025803200344fa800505be0bb401e896312220c3c012892d1876039c0698837158a01ea012c00d13ea001400c80250d3a1b34072808311e10096006800505be258c00c803d061e0bb4488808f13e90066033800d802228d40068031002200640128005009a33d436182c301a6009c07387d6804f11840d286930dba1b7c37c8725003900660028c33000a33d40028027064e00640728056804f00445c78026806300140188cf4808b1a442bc80748063001403680250022001408582c3175a06840188b83041100c65d68093051a2eac16a4025802228d40128045003e0012012c031066225ec0228005067a2ea419d80110d8a17a417688f511ae009448740478086274a022cc55006300445c7830f004f004400282ed146a2e0c486891310ae243c6b7869d0e8d00660088005146a009a008c005003201e400c8011005b01140024011800a0064008803105be0bb44b18911033e0222008c03100220cc400c800502160b7c17689631222039c06982c1005a20da018c0190022001408589d500160bb40188910808b008c4ea803d85da020448840318d621ad44f8805b12c500b60fc8ac50bee025a012c29f00c5006600c8005008a007e08582e7163e332a00cc025005a004462a816b005a32c4008802d004a315400c8005006225ec00f89a5134e2ec40bf88730f8631cc48f83130911007e62a87f9021e31cc00f85eb0871007e36c84e9003e17541898625053e056460f89e48063042c3708331007a1fe2012c011004a00b40088005006202f40ee8db512f6008c4e7804713a6013c01b88fe808f0174473817f00c631cc6814031805a00640088005008a0154023897b0db2008c4e88897130a273c0bf84c5009200c202ec33d01c2033c1958842809317542218649170221c443788130eda2e8c16c82370cd1011e61d8d2f004627444e7892317fe1754681862511ce0c8c60f404598aa0042016c02d008a00440268023120e0124002804700d9012638e8a8f0a26320c01f825e808f))) (q (q (ReplayFast.packedGroup 6 0x170c04085670146245404f862507ce0e0c2c18a87106a09aa012c121013d007e0038081006e120400c80a30002012406e80cd102a012c07d8017122a07e42368945001e088c0308293127212c40128b4e8033000402480dd019a205402580fb002e24540fc800f000e251401b8481018202e406489490c861ab42e98625014220cc41a8ab714a6007c49c8121016602141f781af0111000602580fb01ba033440a81f9006e120404880010172031c14880c88003003c01b8007128a012406e80cd102a012c07d8017122a036401c848114da024400280570032252c08e85bf022607e46ab809912660d041a38283043606bc01d838308fe1a3c01787090002185c21e802a807724cc36c808100762512025c049001e01e41f98118809303740668815032a001c4a28935006e1204162820f009601a408a893901c629b42b385c5075e001404084b1003e021c42388510a6228843b98d510b460f54328864f070e07d43bf80d28077016c56d4019800a083c0828939008602ca003c0070046037449f4007807603bc0418005006e12040858007127e0064087893901d212c41d78095108e2d3c33886731a6201da01dc0050afe00dc240810b041e033c0518007127e012425883af012a211c5a7866f0ce201dc0668827102a21b45ec400f80b2003c00c80370902043c69f80e8801f00dc0068949095a003c07d80ef128a00ec048806500be01c405b822301ce2c341d6806e80bf00dc296800d1292020425686ad001e03bc2df86bf108e1d943fd848b0d02309c38b834700bd00ee01b852d128a00344a48081095a1ab400780fb01ee03bc01d85bf0d7e211c3b287fb09162ec43408933184e0d7402fc64901d500ee01b848100ae01a402f810f1272205401d80d080af07f41108223035e0a4c0868283122a015c0754071928a00344a48081006e12b43568059001e03dc24080a30b861afc423884f14421db40308939029207b4038816712290186032806107da20540fc80ac80e303ec07b806516da005c40a400f85aa0164066800f03f2037440a400f801e2b843a08814806f01c43ed80b700e6045c00286ab006d01ce039807101fe046403480650fb607f405b809102da02745aa407980ca049c08c407392d201c6033894101be008c4e6401980d202c413980a30031010645e88b300f20102037c8470eca01ba024c93f117223dc49c82731289011e05b80d5006a02d4062816908ca0a1408680c31a6900f61f2807116f6047201bcb2501fe01241f94019819e03dc07240039ac2000c68189230032275c1928629000a1a5401b85c9191500660028019000a000c039803d15da077406580470662036c42181f915062da402783fd074a03d2027c27f0482086c0468093051204544174037806e00f60088906806f01cc01e80a503ba02d4027803711c100f603980050022241c0ee80a5007a02d42cd802900fa08841ed80ab0c12280c05f407d919202dc1718958808f32f46c8403d814a07740848085019602f4421403b896214b4043402b8c9230ac5c840258ace1aac04d85d30d2e1aec31288471092213c5108ab70eda192c2c1866b035e070403e83c1077e354404f81ed1929006617888c88007225c4c280f312e2000c30b800d13aa00944eb833b0e161c1436e86df09d6006c42a89d10d52148408f869711ce006430c8b29119204ec0bb86bf108e21443fd881306ae0d5468e872e804b009400689d50006185c02381e3005236ba012c025001a27545098dae804b0ce4473800d13aa1aac0798971062e009434a86d30006185c00c804703c60bbc17889071192036c065884303f22da45f487db150609644e689a3074a023c258841d08322c0c02a8128804b04944ac4003800a000c01288e6800703cc4b8800313ae1b4c34a831b0dda217c52988590ff60b844ac8011120e2f5c34a81d5016e05a4086803d017e02cc4e889a301fa12c426089cd0fb6232200cc5df0ba6172448389d103aa00a2001c01906761c1400d89d10ba60cec00c87050e161b7436f8855023e148447384250036274427580f312e2225c4c28b2911921a5c35484c702ee1afc423884910a2213c3fd8ab710261db41ab83550aa232e45168003179e0a4c59d4019803200144eb8c73120e0bcc59489d6803303cc4b88073003227540928959026236bc0f18a1304c2089401d802b10860bc406588c882631a5436983170dda21643fd82ef120e2f5c05a41258d72006635d801881fb0b844ac8b4f05de2c341788907139a232405b87da81e70a54039c00505e20022012c2f10049011623181251411007602280728037007400d800500ce0bbc019c05903ba00ca001c0030a0d035e0018a7481a7000c3f1403f8006228201ac0b701ad0076002801d0036008c6b0401d85de1a3400e86350b3a00dc00d82c30046241c17882e111922564065819f01f9007636f86dd0025006e36f86dd0d1a0e84098803f006a006c00e8b67000900760e980d301e5006e36e86df006a006c00e807e807f1b7436f83a10d1a00fc098c59d025f18d4009c01b003a004c03f403f8dba1b7c0ef81cd007e146c00d807e825b02940ee80b50b31000e00180671275000e002800313620bc406f88c4810f1ac404340958d62025202dc5c100b501be359806e80ef1ac403b40018aba0002094c5630001) (ReplayFast.packedGroup 5 0x211c424884f0ff62adc3b6864917ae028445e800f0082001a012c07b001600b446a8027119e00d410780250085009e002804d005a002c03d800511aa1a5401388bb0c921724035800f00ce22e4509802f833e0142016c07b001600b445e834b172221bc3b6802f119e00dc00d804a805f00142e486490142003c174812b009900b603d80050d76002c370803d119e01040168b7b005e1c1c01f870480830cc419a88b904da003a016c02d00f6001401e88cf004e22ec0058041053e0a8c00788b518e62ac2020c6e1001a185c2b386970b9219243338b4310660d1c55b83070c1a001c61c82d2807b001435d800b007a003c14f8037005a01ec02083311561010608e86e10b9200345de86170c6a2d0c009834700720c2425a809d09ca28da01fc60b00b9001e08e800d0296185c31980130b060e0c003402d8db21b3400286bb00160ba4026802b002a22e2013c2e100090066107800b11aa00644678025008601ea012c325062e0c9c0204019800a235434a86cd010600640138643004a00fc2e4802d014e02a40d9806b00aa0a14304834b001e22cc45e81d90666099a01fc019000a02d417482e1007e22e445d860f03ba02dc1054037806a006c01b803f801600141708047117500de01b801b0dd200d400c800b000a1aec5bd80a90c5e1c0c39484eb0a3e230c459844302fa154440582e90ff622e45eb81dd084d00de01a80190016001403d84c30152040c4614035809a001200cc005010621d445f801911aa009c3668695004a00d44238849109e00dc3fd8a250eda2cfc09e81070c2e003c08886490b9206cc5e883510a8200fc3344035800a1a545a78034804b001434a800b00f6130c32485c9118601ac1cd85f3001e07642cf86170e8d006600286bb16f6002c02b8019004a017202bc00500ae22cc19e8ab080af0014558817d000a0cec198800f117a0a7c0318035806a1562029c00501061a5c585800505d222e419888bd06960cec007817d061e0592025c005023a0134005800505d20b8445c88bb002e1dd403a40498106001438a864905de00ee09688b4801b04743844001801a252417888b9001a25241708b67000224c201cc463141100de42888131092289442387fb09de3474045402f827628342308a548057109c45c401f8d221184232846300a616642ce83a107360e8c07c810f012e02ec00f8b68804b1b741dc401f8c2202ba00cc01b0e0d003e00282e9001d005e23080df15a60402007c0050046248c00782f1116d003e06f8914800f143439c4001800e042c0048007001e00dc24080dd019a2054024804b01f6005c0008019000a007c35d8025128a)) (q (ReplayFast.packedGroup 4 0x13a006cc73001d002e002804d001a019c45c806d0015003601280671172003446a8007067a22cc0298037119d003600286e9000e00640264007804a002c002800711aa1b3434a800d001e0ba402682e1117222ec0098c3b069601440d980e08027003c45c811b1425003600388d5064a001436680250016020c174804d05c222e445d800d0ec2233a006c1dd005e0b0a003c0070dc222f401280050036233c34b800b00ce22e41a586cb05de22d40d982e1117603840284007800a2ac40058007119e001400b866f001a185c31786370c6a003c009829f08c6011446185dd01aa1ba45a1834b0029003600b86750cde002c08e8007119e00140418875117e0034018830f06760cf445e800f11660d2c14f82ef009222d4439886f03ba1f0c3da876d00520dc40ed82fd05f619242e48171024608b41148669174a104406b40178016047400388cf004a001400b8031117a1b641a582ef036600ea00bc00b023a001c4678025000a020c30b862f0c6e18d40078013053e00e446185dd0d7e213c3b686670c92005c00e810e802f002c00388cf000a1aec2ac80a501d21a4c00f84630c5e04ba003c007002d005615d80050d76002c02680150055005e002800b05c20ba402688bb1172005c0768050800f001434b80250016020c2b385c30d7e) (q (ReplayFast.packedGroup 2 0x1417480008007001c00286e90d761c7c00140078022241c003897113ae001417482f1127e00241988d1e800f001435d801316f600144eb80f105de002400286bb05ee004c003890705d20b8449f803312b2032c06d8663001a01fc37f857517d200840fc81ad0be6003c1fe83a48027000c4ea400f8486) (ReplayFast.packedGroup 0 0x230006001406f8000800b0014178800a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h56 h63 h74 h89 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R u1 Z3 1),(R u1 Z3 1)⟩,Z952,(R u101 Z1896 101),(R u37 Z2710 37)⟩,⟨⟨(R Z295 u69 69),Z3902,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1161 71),Z2170,(R u57 Z2924 57)⟩,⟨⟨Z535,Z3987,Z535,Z535⟩,Z1477,Z2346,Z3200⟩,⟨⟨(R u32 Z778 32),Z4082,(R u32 Z778 32),(R u32 Z778 32)⟩,(R u101 (R u65 Z1704 65) 101),Z2557,Z3510⟩⟩,⟨⟨⟨Z35,Z3782,Z35,Z35⟩,(R Z1020 u92 92),(R u101 Z1938 101),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z341 7),Z3926,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u32 Z1199 32),(R Z2222 u123 123),(R u57 Z2953 57)⟩,⟨⟨Z606,Z4007,Z606,Z606⟩,(R u32 Z1513 32),Z2375,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R u65 Z840 65),Z4104,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1755,Z2594,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1073 u69 69),(R u56 Z2025 56),(R Z2803 u120 120)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3947,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u74 Z1331 74),Z2239,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z678 u10 10),Z4026,(R Z678 u10 10),(R Z678 u10 10)⟩,(R Z1547 u96 96),Z2437,Z3341⟩,⟨⟨Z883,Z4122,Z883,Z883⟩,Z1819,(R u56 Z2648 56),Z3618⟩⟩,⟨⟨⟨Z182,Z3877,Z182,Z182⟩,Z1117,(R u121 Z2093 121),(R u56 Z2869 56)⟩,⟨⟨(R u74 Z483 74),Z3967,(R u74 Z483 74),(R u74 Z483 74)⟩,(R u32 (R u28 Z1401 28) 32),(R u101 Z2313 101),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z739 71),Z4045,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1603 u96 96) u127 127),(R Z2486 u108 108),Z3443⟩,⟨⟨Z907,Z4145,Z907,Z907⟩,Z1854,(R u56 Z2666 56),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3757,(R u1 Z9 1),(R u1 Z9 1)⟩,Z966,(R u101 (R Z1904 u69 69) 101),(R u101 Z2729 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3906,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),Z2191,(R u57 Z2928 57)⟩,⟨⟨Z545,Z3991,Z545,Z545⟩,(R Z1496 u89 89),Z2356,(R Z3209 u122 122)⟩,⟨⟨Z795,Z4087,Z795,Z795⟩,Z1726,Z2565,Z3527⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1025,Z1957,(R u56 Z2768 56)⟩,⟨⟨(R u71 Z365 71),Z3930,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1209,Z2227,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R Z625 u5 5),Z4011,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1517,Z2383,Z3320⟩,⟨⟨(R u65 Z853 65),Z4108,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1762,Z2619,Z3586⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1089,(R u56 Z2031 56),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u74 Z467 74),Z3951,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u28 Z1347 28),Z2243,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R u74 Z697 74),Z4031,(R u74 Z697 74),(R u74 Z697 74)⟩,(R u32 Z1554 32),(R Z2456 u64 64),Z3382⟩,⟨⟨Z891,Z4128,Z891,Z891⟩,Z1830,(R u56 Z2652 56),Z3635⟩⟩,⟨⟨⟨Z187,Z3881,Z187,Z187⟩,Z1125,(R u121 Z2106 121),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u74 Z488 74),Z3972,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u32 (R u28 Z1407 28) 32),Z2325,Z3158⟩,⟨⟨(R u71 Z748 71),Z4052,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u32 (R u28 Z1612 28) 32),(R u57 Z2493 57),Z3456⟩,⟨⟨Z913,Z4151,Z913,Z913⟩,Z1867,Z2681,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u28 Z972 28),(R u37 Z1908 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z327 71),Z3916,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),Z2196,(R u121 Z2942 121)⟩,⟨⟨(R Z568 u10 10),Z3996,(R Z568 u10 10),(R Z568 u10 10)⟩,(R u32 Z1501 32),Z2366,(R u63 Z3231 63)⟩,⟨⟨(R Z808 u96 96),Z4091,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1732,Z2577,Z3534⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3826,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),Z2786⟩,⟨⟨(R u71 Z369 71),Z3936,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1239 57),Z2231,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z647 u69 69),Z4017,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1533,(R u63 Z2394 63),Z3325⟩,⟨⟨Z868,Z4114,Z868,Z868⟩,Z1787,Z2630,Z3593⟩⟩,⟨⟨⟨Z154,Z3863,Z154,Z154⟩,Z1098,Z2055,(R u63 Z2824 63)⟩,⟨⟨(R u74 Z473 74),Z3955,(R u74 Z473 74),(R u74 Z473 74)⟩,(R (R Z1388 u89 89) u92 92),(R u37 Z2281 37),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z710 7),Z4037,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u63 (R u32 Z1563 32) 63),(R Z2461 u64 64),Z3390⟩,⟨⟨Z897,Z4134,Z897,Z897⟩,Z1839,Z2657,Z3651⟩⟩,⟨⟨⟨Z264,Z3885,Z264,Z264⟩,Z1129,(R Z2139 u10 10),(R u57 Z2916 57)⟩,⟨⟨Z506,Z3977,Z506,Z506⟩,(R u32 (R u28 Z1413 28) 32),Z2333,(R Z3182 u64 64)⟩,⟨⟨(R u32 Z761 32),Z4056,(R u32 Z761 32),(R u32 Z761 32)⟩,(R (R u32 Z1630 32) u64 64),(R u121 Z2516 121),Z3470⟩,⟨⟨Z932,Z4159,Z932,Z932⟩,(R u37 Z1876 37),Z2688,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1006,(R u101 Z1932 101),(R u56 Z2754 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3922,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u32 Z1193 32),(R Z2218 u108 108),(R u57 Z2949 57)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4001,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1508,Z2371,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u1 Z817 1),Z4097,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1751,(R Z2589 u122 122),Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1058,(R u101 (R u71 Z1999 71) 101),Z2798⟩,⟨⟨(R u1 Z398 1),Z3942,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1254 57),Z2235,(R u57 Z3014 57)⟩,⟨⟨Z667,Z4022,Z667,Z667⟩,Z1543,Z2415,Z3333⟩,⟨⟨Z877,Z4118,Z877,Z877⟩,Z1813,(R Z2644 u123 123),Z3614⟩⟩,⟨⟨⟨Z163,Z3873,Z163,Z163⟩,Z1104,(R u57 Z2070 57),(R Z2858 u127 127)⟩,⟨⟨(R u74 Z479 74),Z3961,(R u74 Z479 74),(R u74 Z479 74)⟩,(R (R Z1393 u89 89) u123 123),Z2299,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u7 Z720 7),Z4041,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u63 Z1571 63),Z2481,Z3425⟩,⟨⟨Z903,Z4140,Z903,Z903⟩,Z1844,Z2661,Z3661⟩⟩,⟨⟨⟨Z285,Z3898,Z285,Z285⟩,(R u7 Z1145 7),(R Z2143 u10 10),(R u57 Z2920 57)⟩,⟨⟨Z523,Z3982,Z523,Z523⟩,Z1461,Z2341,Z3187⟩,⟨⟨(R u32 Z772 32),Z4060,(R u32 Z772 32),(R u32 Z772 32)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2529 121),Z3500⟩,⟨Z945,(R u101 Z1890 101),(R Z2696 u120 120),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,(R u101 Z1898 101),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z304 7),Z3903,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1163 71),Z2172,(R u57 Z2925 57)⟩,⟨⟨Z538,Z3988,Z538,Z538⟩,Z1489,Z2347,(R Z3205 u122 122)⟩,⟨⟨Z780,Z4084,Z780,Z780⟩,Z1712,Z2562,Z3515⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1021 u92 92),(R u101 Z1939 101),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z343 7),Z3927,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 (R u32 Z1200 32) 56),Z2224,(R u57 Z2954 57)⟩,⟨⟨Z609,Z4008,Z609,Z609⟩,(R u32 Z1514 32),Z2376,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R u65 Z843 65),Z4105,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1758,Z2615,Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,(R u56 Z2028 56),Z2806⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3948,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2240,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u74 Z679 74),Z4027,(R u74 Z679 74),(R u74 Z679 74)⟩,(R Z1550 u96 96),Z2439,Z3351⟩,⟨⟨Z884,Z4123,Z884,Z884⟩,Z1823,Z2649,Z3619⟩⟩,⟨⟨⟨Z183,Z3878,Z183,Z183⟩,Z1121,(R u121 Z2096 121),(R u56 Z2875 56)⟩,⟨⟨(R u74 Z484 74),Z3968,(R u74 Z484 74),(R u74 Z484 74)⟩,(R u28 Z1404 28),(R u101 Z2316 101),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z742 71),Z4047,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1604 u96 96) u127 127),(R Z2487 u108 108),Z3452⟩,⟨⟨Z908,Z4147,Z908,Z908⟩,Z1860,Z2675,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,Z968,Z1905,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z320 71),Z3907,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),Z2193,(R u57 Z2929 57)⟩,⟨⟨Z546,Z3992,Z546,Z546⟩,(R Z1498 u89 89),Z2358,(R Z3210 u122 122)⟩,⟨⟨Z797,Z4088,Z797,Z797⟩,Z1727,Z2566,Z3528⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3791,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1028,Z1958,(R u56 Z2769 56)⟩,⟨⟨(R u71 Z366 71),Z3933,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1220,Z2228,(R u57 Z3001 57)⟩,⟨⟨Z628,Z4012,Z628,Z628⟩,Z1520,(R u63 Z2385 63),Z3321⟩,⟨⟨(R u65 Z856 65),Z4109,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1763,Z2620,Z3587⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,Z1092,Z2033,(R u56 Z2813 56)⟩,⟨⟨(R u74 Z469 74),Z3952,(R u74 Z469 74),(R u74 Z469 74)⟩,(R u28 Z1349 28),Z2248,Z3105⟩,⟨⟨Z702,Z4032,Z702,Z702⟩,(R u63 (R u32 Z1557 32) 63),(R Z2458 u64 64),Z3384⟩,⟨⟨Z892,Z4129,Z892,Z892⟩,Z1831,(R u56 Z2653 56),Z3644⟩⟩,⟨⟨⟨Z189,Z3882,Z189,Z189⟩,Z1126,Z2112,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u74 Z490 74),Z3973,(R u74 Z490 74),(R u74 Z490 74)⟩,(R u28 Z1409 28),Z2329,(R Z3179 u64 64)⟩,⟨⟨(R u71 Z749 71),Z4053,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u32 (R u28 Z1617 28) 32),(R u57 Z2497 57),Z3458⟩,⟨⟨Z915,Z4153,Z915,Z915⟩,(R Z1868 u108 108),Z2682,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z988 28),(R u37 Z1910 37),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z330 71),Z3918,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,Z2211,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u74 Z573 74),Z3997,(R u74 Z573 74),(R u74 Z573 74)⟩,(R u32 Z1502 32),Z2367,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R Z809 u96 96),Z4092,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1734,Z2579,Z3543⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1974 7) 37),Z2788⟩,⟨⟨(R u71 Z370 71),Z3939,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1242 57),Z2232,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z652,Z4018,Z652,Z652⟩,Z1534,(R u63 Z2401 63),Z3327⟩,⟨⟨Z871,Z4115,Z871,Z871⟩,Z1788,Z2636,Z3594⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,Z1099,(R Z2061 u120 120),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u74 Z476 74),Z3957,(R u74 Z476 74),(R u74 Z476 74)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u37 Z2285 37),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z713 7),Z4038,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u63 Z1566 63),Z2464,Z3397⟩,⟨⟨Z899,Z4135,Z899,Z899⟩,Z1841,(R u56 Z2658 56),Z3654⟩⟩,⟨⟨⟨Z265,Z3886,Z265,Z265⟩,(R u7 Z1132 7),(R Z2140 u10 10),(R u57 Z2917 57)⟩,⟨⟨Z514,Z3978,Z514,Z514⟩,(R u28 Z1414 28),Z2335,Z3183⟩,⟨⟨(R u32 Z768 32),Z4057,(R u32 Z768 32),(R u32 Z768 32)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2519 121),Z3483⟩,⟨⟨Z935,Z4160,Z935,Z935⟩,(R u37 Z1885 37),Z2689,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1017 u92 92),(R u101 Z1934 101),(R u56 Z2755 56)⟩,⟨⟨Z334,Z3923,Z334,Z334⟩,(R u56 Z1195 56),(R (R Z2219 u108 108) u123 123),(R u57 Z2950 57)⟩,⟨⟨Z599,Z4003,Z599,Z599⟩,Z1510,Z2372,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u1 Z823 1),Z4098,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1752,(R Z2591 u122 122),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1060,(R u101 (R u71 Z2000 71) 101),Z2799⟩,⟨⟨(R u1 Z404 1),Z3943,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1288,Z2236,Z3052⟩,⟨⟨(R Z673 u10 10),Z4023,(R Z673 u10 10),(R Z673 u10 10)⟩,Z1544,(R Z2432 u127 127),Z3335⟩,⟨⟨Z879,Z4119,Z879,Z879⟩,Z1814,(R Z2645 u123 123),Z3615⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,Z1109,(R u57 Z2074 57),(R u56 Z2862 56)⟩,⟨⟨(R u74 Z480 74),Z3962,(R u74 Z480 74),(R u74 Z480 74)⟩,(R u32 (R u28 Z1395 28) 32),(R u101 Z2304 101),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z722 7),Z4042,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u63 Z1572 63),(R Z2482 u108 108),Z3427⟩,⟨⟨Z904,Z4141,Z904,Z904⟩,Z1848,Z2663,Z3663⟩⟩,⟨⟨⟨Z287,Z3899,Z287,Z287⟩,(R u7 Z1149 7),Z2148,(R u57 Z2921 57)⟩,⟨⟨Z525,Z3983,Z525,Z525⟩,Z1469,Z2342,Z3188⟩,⟨⟨Z773,Z4062,Z773,Z773⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2532 121),Z3501⟩,⟨Z947,(R u101 Z1891 101),(R Z2698 u120 120),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3746,(R u1 Z6 1),(R u1 Z6 1)⟩,Z958,(R u101 Z1899 101),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z305 7),Z3904,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1165 71),Z2175,(R u57 Z2926 57)⟩,⟨⟨Z540,Z3989,Z540,Z540⟩,(R Z1494 u89 89),Z2348,(R Z3206 u122 122)⟩,⟨⟨Z785,Z4085,Z785,Z785⟩,Z1723,Z2563,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1022 u92 92),(R u101 Z1940 101),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z344 7),Z3928,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 Z1201 56),Z2225,(R u57 Z2955 57)⟩,⟨⟨(R Z620 u5 5),Z4009,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u32 Z1515 32),Z2380,Z3318⟩,⟨⟨(R u65 Z847 65),Z4106,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1760,Z2616,Z3582⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1079,Z2029,(R u56 Z2807 56)⟩,⟨⟨(R u65 Z424 65),Z3949,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1341,Z2241,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u74 Z684 74),Z4028,(R u74 Z684 74),(R u74 Z684 74)⟩,(R Z1552 u96 96),Z2440,Z3353⟩,⟨⟨Z885,Z4126,Z885,Z885⟩,Z1824,Z2650,Z3620⟩⟩,⟨⟨⟨Z184,Z3879,Z184,Z184⟩,Z1123,(R u121 Z2100 121),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u74 Z485 74),Z3970,(R u74 Z485 74),(R u74 Z485 74)⟩,(R u32 (R u28 Z1405 28) 32),(R u101 Z2317 101),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z745 71),Z4048,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u32 (R u28 Z1607 28) 32),Z2488,Z3454⟩,⟨⟨Z909,Z4148,Z909,Z909⟩,(R Z1865 u108 108),Z2676,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,(R u37 Z1906 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z321 71),Z3908,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),Z2194,(R u121 Z2939 121)⟩,⟨⟨(R u28 Z552 28),Z3993,(R u28 Z552 28),(R u28 Z552 28)⟩,(R Z1499 u89 89),Z2361,(R u63 Z3225 63)⟩,⟨⟨Z802,Z4089,Z802,Z802⟩,Z1728,Z2567,Z3530⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3792,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1032,(R u37 (R u7 Z1962 7) 37),Z2771⟩,⟨⟨(R u71 Z367 71),Z3934,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1232 u96 96) u120 120),Z2229,(R u57 Z3002 57)⟩,⟨⟨Z631,Z4014,Z631,Z631⟩,Z1531,(R u63 Z2388 63),Z3322⟩,⟨⟨(R Z859 u89 89),Z4111,(R Z859 u89 89),(R Z859 u89 89)⟩,Z1765,Z2623,Z3589⟩⟩,⟨⟨⟨Z152,Z3861,Z152,Z152⟩,Z1095,Z2048,(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u74 Z470 74),Z3953,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1367,Z2276,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z705,Z4034,Z705,Z705⟩,(R u63 (R u32 Z1560 32) 63),(R Z2459 u64 64),Z3385⟩,⟨⟨Z894,Z4132,Z894,Z894⟩,Z1833,(R u56 Z2654 56),Z3645⟩⟩,⟨⟨⟨Z247,Z3883,Z247,Z247⟩,Z1127,Z2117,(R u57 Z2914 57)⟩,⟨⟨(R u74 Z491 74),Z3974,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u32 (R u28 Z1411 28) 32),Z2330,(R Z3180 u64 64)⟩,⟨⟨(R u71 Z751 71),Z4054,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u32 (R u28 Z1618 28) 32),(R u57 Z2499 57),Z3465⟩,⟨⟨Z917,Z4155,Z917,Z917⟩,(R Z1869 u108 108),Z2683,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,Z993,(R u37 Z1911 37),Z2748⟩,⟨⟨(R u71 Z331 71),Z3920,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u32 Z1184 32),Z2214,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z574 74),Z3999,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u32 Z1503 32),Z2368,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z811,Z4093,Z811,Z811⟩,Z1735,Z2580,Z3563⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3828,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1051,(R u101 (R u71 Z1988 71) 101),Z2796⟩,⟨⟨Z386,Z3940,Z386,Z386⟩,(R u57 Z1248 57),Z2233,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z654,Z4020,Z654,Z654⟩,Z1535,Z2404,Z3328⟩,⟨⟨Z873,Z4116,Z873,Z873⟩,Z1791,(R Z2641 u123 123),Z3596⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,Z1100,Z2064,(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u74 Z477 74),Z3958,(R u74 Z477 74),(R u74 Z477 74)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u37 Z2291 37),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u7 Z714 7),Z4039,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u63 Z1568 63),Z2470,Z3422⟩,⟨⟨Z901,Z4137,Z901,Z901⟩,Z1842,(R u56 Z2659 56),Z3656⟩⟩,⟨⟨⟨Z267,Z3895,Z267,Z267⟩,(R u7 Z1139 7),(R Z2141 u10 10),(R u57 Z2918 57)⟩,⟨⟨Z515,Z3980,Z515,Z515⟩,(R u28 Z1418 28),Z2339,(R Z3184 u64 64)⟩,⟨⟨(R u32 Z770 32),Z4058,(R u32 Z770 32),(R u32 Z770 32)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2523 121),Z3495⟩,⟨⟨Z938,Z4165,Z938,Z938⟩,(R u37 (R Z1888 u5 5) 37),Z2693,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1018 u92 92),(R u101 Z1936 101),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z339 7),Z3924,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u32 Z1196 32),(R (R Z2220 u108 108) u123 123),(R u57 Z2951 57)⟩,⟨⟨Z602,Z4004,Z602,Z602⟩,(R u32 Z1511 32),Z2373,Z3302⟩,⟨⟨(R u1 Z825 1),Z4099,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1753,(R Z2592 u122 122),Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1067,Z2011,(R Z2800 u120 120)⟩,⟨⟨(R u1 Z405 1),Z3944,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u28 Z1290 28),Z2237,(R u28 Z3072 28)⟩,⟨⟨(R Z674 u10 10),Z4024,(R Z674 u10 10),(R Z674 u10 10)⟩,Z1545,(R Z2434 u127 127),Z3337⟩,⟨⟨Z881,Z4120,Z881,Z881⟩,Z1817,(R Z2646 u123 123),Z3616⟩⟩,⟨⟨⟨Z179,Z3875,Z179,Z179⟩,Z1112,(R u57 Z2076 57),(R u56 Z2863 56)⟩,⟨⟨(R u74 Z481 74),Z3963,(R u74 Z481 74),(R u74 Z481 74)⟩,(R u32 (R u28 Z1399 28) 32),(R u101 Z2310 101),(R u121 Z3136 121)⟩,⟨⟨Z728,Z4043,Z728,Z728⟩,Z1590,(R Z2483 u108 108),Z3433⟩,⟨⟨Z905,Z4142,Z905,Z905⟩,Z1850,(R u56 Z2664 56),Z3665⟩⟩,⟨⟨⟨Z290,Z3900,Z290,Z290⟩,Z1151,(R u74 Z2152 74),(R u57 Z2922 57)⟩,⟨⟨Z526,Z3985,Z526,Z526⟩,Z1470,Z2344,Z3193⟩,⟨⟨(R u32 Z774 32),Z4063,(R u32 Z774 32),(R u32 Z774 32)⟩,(R u101 (R u65 Z1698 65) 101),Z2537,Z3503⟩,⟨Z948,(R u101 Z1892 101),(R Z2699 u120 120),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,Z961,(R u101 Z1901 101),(R u37 Z2719 37)⟩,⟨⟨(R u7 Z306 7),Z3905,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1167 71),Z2179,(R u57 Z2927 57)⟩,⟨⟨Z541,Z3990,Z541,Z541⟩,(R Z1495 u89 89),Z2353,(R Z3207 u122 122)⟩,⟨⟨Z791,Z4086,Z791,Z791⟩,Z1724,Z2564,Z3525⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1023,(R u101 Z1941 101),(R u56 Z2767 56)⟩,⟨⟨Z360,Z3929,Z360,Z360⟩,(R u56 (R u32 Z1202 32) 56),Z2226,(R u57 Z2956 57)⟩,⟨⟨(R Z621 u5 5),Z4010,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u32 Z1516 32),Z2382,Z3319⟩,⟨⟨(R u65 Z849 65),Z4107,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1761,Z2618,Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1083,(R u56 Z2030 56),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u65 Z428 65),Z3950,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u28 Z1343 28),Z2242,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R u74 Z685 74),Z4029,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1553,Z2442,Z3372⟩,⟨⟨Z887,Z4127,Z887,Z887⟩,Z1829,Z2651,Z3632⟩⟩,⟨⟨⟨Z185,Z3880,Z185,Z185⟩,Z1124,(R u121 Z2102 121),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u74 Z486 74),Z3971,(R u74 Z486 74),(R u74 Z486 74)⟩,(R u32 (R u28 Z1406 28) 32),(R u101 Z2320 101),(R Z3155 u127 127)⟩,⟨⟨(R u71 Z746 71),Z4051,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u32 (R u28 Z1611 28) 32),(R u57 Z2490 57),Z3455⟩,⟨⟨Z910,Z4150,Z910,Z910⟩,(R Z1866 u108 108),Z2677,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,(R u37 Z1907 37),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z322 71),Z3914,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1174 71),Z2195,(R u121 Z2940 121)⟩,⟨⟨(R u28 Z563 28),Z3994,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1500,Z2365,(R u63 Z3229 63)⟩,⟨⟨(R Z805 u96 96),Z4090,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1729,Z2570,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1041,(R u37 (R u7 Z1971 7) 37),Z2784⟩,⟨⟨(R u71 Z368 71),Z3935,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1233 u96 96) u120 120),Z2230,(R u57 Z3003 57)⟩,⟨⟨Z635,Z4015,Z635,Z635⟩,Z1532,(R u63 Z2392 63),Z3324⟩,⟨⟨Z864,Z4112,Z864,Z864⟩,Z1773,Z2624,Z3591⟩⟩,⟨⟨⟨Z153,Z3862,Z153,Z153⟩,Z1097,Z2052,(R u63 Z2817 63)⟩,⟨⟨(R u74 Z472 74),Z3954,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1384,(R u37 Z2278 37),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z707 7),Z4036,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u63 (R u32 Z1562 32) 63),(R Z2460 u64 64),Z3386⟩,⟨⟨Z895,Z4133,Z895,Z895⟩,Z1836,Z2655,Z3647⟩⟩,⟨⟨⟨Z261,Z3884,Z261,Z261⟩,Z1128,Z2138,(R u57 Z2915 57)⟩,⟨⟨Z493,Z3975,Z493,Z493⟩,(R u32 (R u28 Z1412 28) 32),Z2332,(R Z3181 u64 64)⟩,⟨⟨Z758,Z4055,Z758,Z758⟩,(R u32 (R u28 Z1623 28) 32),(R u57 Z2503 57),Z3469⟩,⟨⟨Z924,Z4156,Z924,Z924⟩,(R Z1870 u108 108),Z2687,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,(R u37 Z1912 37),Z2753⟩,⟨⟨(R u71 Z332 71),Z3921,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2217 u108 108) u123 123),(R u57 Z2948 57)⟩,⟨⟨(R u74 Z583 74),Z4000,(R u74 Z583 74),(R u74 Z583 74)⟩,(R u32 Z1504 32),Z2369,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u1 Z814 1),Z4094,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1749,(R Z2588 u122 122),Z3564⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3829,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1054,(R u101 (R u71 Z1997 71) 101),Z2797⟩,⟨⟨Z387,Z3941,Z387,Z387⟩,(R u57 Z1253 57),Z2234,(R u57 Z3013 57)⟩,⟨⟨Z656,Z4021,Z656,Z656⟩,Z1536,Z2409,Z3331⟩,⟨⟨Z875,Z4117,Z875,Z875⟩,Z1799,(R Z2642 u123 123),Z3613⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,Z1102,(R u57 Z2067 57),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u74 Z478 74),Z3960,(R u74 Z478 74),(R u74 Z478 74)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u37 Z2294 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u7 Z719 7),Z4040,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u63 Z1569 63),Z2471,Z3424⟩,⟨⟨Z902,Z4138,Z902,Z902⟩,Z1843,(R u56 Z2660 56),Z3658⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3896,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1141 7),(R Z2142 u10 10),(R u57 Z2919 57)⟩,⟨⟨Z522,Z3981,Z522,Z522⟩,Z1447,Z2340,Z3186⟩,⟨⟨Z771,Z4059,Z771,Z771⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2525 121),Z3496⟩,⟨Z944,(R u101 Z1889 101),(R Z2694 u120 120),Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1019,(R u101 Z1937 101),Z2760⟩,⟨⟨(R u7 Z340 7),Z3925,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 (R u32 Z1197 32) 56),(R (R Z2221 u108 108) u123 123),(R u57 Z2952 57)⟩,⟨⟨Z605,Z4005,Z605,Z605⟩,(R u32 Z1512 32),Z2374,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z833,Z4100,Z833,Z833⟩,Z1754,(R Z2593 u122 122),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),(R u56 Z2023 56),(R Z2802 u120 120)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3946,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R Z1313 u10 10),Z2238,(R Z3073 u64 64)⟩,⟨⟨(R Z675 u10 10),Z4025,(R Z675 u10 10),(R Z675 u10 10)⟩,Z1546,Z2435,Z3339⟩,⟨⟨Z882,Z4121,Z882,Z882⟩,Z1818,Z2647,Z3617⟩⟩,⟨⟨⟨Z181,Z3876,Z181,Z181⟩,Z1115,(R u57 Z2080 57),(R u56 Z2865 56)⟩,⟨⟨(R u74 Z482 74),Z3964,(R u74 Z482 74),(R u74 Z482 74)⟩,(R u32 (R u28 Z1400 28) 32),(R u101 Z2311 101),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z733 71),Z4044,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1591,(R Z2484 u108 108),Z3434⟩,⟨⟨Z906,Z4144,Z906,Z906⟩,Z1851,(R u56 Z2665 56),Z3666⟩⟩,⟨⟨⟨Z293,Z3901,Z293,Z293⟩,(R u71 Z1158 71),(R (R Z2164 u108 108) u122 122),(R u57 Z2923 57)⟩,⟨⟨Z529,Z3986,Z529,Z529⟩,Z1475,Z2345,Z3199⟩,⟨⟨(R u32 Z777 32),Z4080,(R u32 Z777 32),(R u32 Z777 32)⟩,(R u101 (R u65 Z1703 65) 101),Z2541,Z3506⟩,⟨Z950,(R u101 Z1895 101),(R u37 Z2703 37),Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
