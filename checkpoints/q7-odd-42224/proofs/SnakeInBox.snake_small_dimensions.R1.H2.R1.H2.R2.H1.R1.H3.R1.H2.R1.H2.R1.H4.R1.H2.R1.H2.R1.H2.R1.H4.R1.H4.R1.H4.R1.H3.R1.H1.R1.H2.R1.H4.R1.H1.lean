import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2479660 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15301927012) (lf 286725) (lf 286725)) (lf 12282290339) (lf 1925339) (lf 139104396091565)) (node (node (lf 9961593105864873607174) (lf 13087703092) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622125) (lf 119311441649815) (lf 8389615707)) (node (node (lf 47830836387863) (lf 16912449603) (lf 47830836387863) (lf 47830836387863)) (lf 105016045559963) (lf 139103322218709) (lf 3211543)) (node (lf 4228128799) (lf 4362575929) (lf 57731273482311) (lf 3211615))) (node (node (node (lf 4630585349) (lf 10201194520) (lf 4630585349) (lf 4630585349)) (lf 15637733513) (lf 8707854109071898083468) (lf 140203907735727)) (node (node (lf 10805715081) (lf 12214460470) (lf 10805715081) (lf 10805715081)) (lf 3959840803) (lf 53332287332425) (lf 8523833439)) (node (node (lf 7896026205551422750854) (lf 15033172047) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723570860061) (lf 123710025195735) (lf 3522861)) (node (lf 1318945) (lf 55531042021381) (lf 7047274597) (lf 3244397))) (node (node (node (lf 581639) (lf 109961632350236) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 132506252353737) (lf 1085498367919587504)) (node (node (lf 46730922074131) (lf 123157785346106) (lf 46730922074131) (lf 46730922074131)) (lf 93696104730989123407855654) (lf 123709622493337) (lf 8389533761)) (node (node (lf 7969822186296669536392) (lf 139652204838996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100906021021) (lf 123710025212065) (lf 3375425)) (node (lf 2617548835) (lf 98531217785703672605851654) (lf 16175145161) (lf 3506553))) (node (node (node (lf 13490069641) (lf 13087637548) (lf 13490069641) (lf 13490069641)) (lf 8707709974640019669132) (lf 12544200349672429731860) (lf 2072757)) (node (node (lf 117108525670547) (lf 16107044928) (lf 117108525670547) (lf 117108525670547)) (lf 4362543159) (lf 51133398294557) (lf 3416479)) (node (node (lf 981886983952621714) (lf 131956831289446) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911309487) (lf 1876069) (lf 3211601)) (node (lf 12148056227) (lf 114912455614661) (lf 62129722662989) (lf 12214255623)))) (node (node (node (node (lf 1335429) (lf 16912449543) (lf 1335429) (lf 1335429)) (lf 15503646887) (lf 7315497029) (lf 9298240007368016167116)) (node (node (lf 1302663) (lf 116560312827956) (lf 1302663) (lf 1302663)) (lf 16174686383) (lf 118761685827734) (lf 8255135803)) (node (node (lf 84022336846697872777953286) (lf 13893173320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855787295844155546) (lf 139103322218653) (lf 3490073)) (node (lf 6375858207) (lf 1597507) (lf 108203214782563847118798886) (lf 3375461))) (node (node (node (lf 11074084997) (lf 125354526933016) (lf 11074084997) (lf 11074084997)) (lf 1044936280432230564) (lf 909391) (lf 8855513644349823500462)) (node (node (lf 14027071633) (lf 123157516910646) (lf 14027071633) (lf 14027071633)) (lf 33538661720085) (lf 48933972287513) (lf 17114579134)) (node (node (lf 84628054252196339615170568) (lf 16107044943) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35738221912093) (lf 123710025162911) (lf 3424565)) (node (lf 35736342700049) (lf 117111478853765) (lf 7584161893) (lf 3309935))) (node (node (node (lf 1630343) (lf 117658213859356) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 8265082710607389065360) (lf 974947)) (node (node (lf 29139004497941) (lf 138550948364346) (lf 29139004497941) (lf 29139004497941)) (lf 105015777091735) (lf 977398781112287384) (lf 7584096321)) (node (node (lf 32437539397651) (lf 131955757547606) (lf 32437539397651) (lf 32437539397651)) (lf 851282596235411612) (lf 123709622460577) (lf 3178821)) (node (lf 11476983971) (lf 8486430125394151096454) (lf 8255283307) (lf 3391869))) (node (node (node (lf 9887797121270329483268) (lf 116559775957036) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 14564368581) (lf 138553767657652)) (node (node (lf 117108525703317) (lf 13423370312) (lf 117108525703317) (lf 117108525703317)) (lf 3825639449) (lf 68725987057693) (lf 3383707)) (node (node (lf 103914654638235) (lf 139654083887216) (lf 103914654638235) (lf 103914654638235)) (lf 140200551866527) (lf 57731139018789) (lf 3391829)) (node (lf 15369347237) (lf 8560226109437932765320) (lf 68726792429613) (lf 1105984)))) (node (node (node (node (lf 1335443) (lf 94568200896536) (lf 1335443) (lf 1335443)) (lf 11879637157) (lf 15906513101) (lf 9298240007367613317292)) (node (node (lf 1187857) (lf 126455917625396) (lf 1187857) (lf 1187857)) (lf 16174686353) (lf 53332287348821) (lf 8389500989)) (node (node (lf 100615985504407) (lf 125357748158536) (lf 100615985504407) (lf 100615985504407)) (lf 35738222026805) (lf 139103053652125) (lf 3178785)) (node (lf 14966595743) (lf 811075) (lf 130857454854342) (lf 3506533))) (node (node (node (lf 13221601413) (lf 139648178307096) (lf 13221601413) (lf 13221601413)) (lf 1044936280432214152) (lf 1958095) (lf 132507192107241)) (node (node (lf 1543675923) (lf 138550679928886) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 5973286937) (lf 8523849825)) (node (node (lf 84122774184073) (lf 17046683727) (lf 84122774184073) (lf 84122774184073)) (lf 68723570810925) (lf 140202699579551) (lf 3359031)) (node (lf 123705863954589) (lf 8412670172896167502018) (lf 132506789404901) (lf 3391859))) (node (node (node (lf 9739988966106397196292) (lf 131951865233436) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 97318390292645) (lf 5704933395) (lf 1007699)) (node (node (lf 46732801155093) (lf 13422362688) (lf 46732801155093) (lf 46732801155093)) (lf 104465954168982) (lf 104576584825608357357961242) (lf 3219847)) (node (node (lf 87421711769747) (lf 126458870415456) (lf 87421711769747) (lf 87421711769747)) (lf 35738356244535) (lf 1013431976714698912) (lf 3408201)) (node (lf 55528357404707) (lf 40136939708425) (lf 16040960235) (lf 10200743943))) (node (node (node (lf 112710479126669) (lf 126455380754476) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 14832803989) (lf 974903)) (node (node (lf 99516339626117) (lf 14362001475) (lf 99516339626117) (lf 99516339626117)) (lf 12416639129) (lf 105181121531399715726917660) (lf 3326217)) (node (lf 121506572181645) (lf 1144019321196298414) (lf 13134550210374361710628) (lf 3539285)) (node (lf 99517413499013) (lf 12175328519692063703106) (lf 139104396091627) (lf 13422878792)))) (node (node (node (node (lf 1089541) (lf 10201071640) (lf 1089541) (lf 1089541)) (lf 11879637129) (lf 13758931085) (lf 140203907735787)) (node (node (lf 5435957257) (lf 102266795671606) (lf 5435957257) (lf 5435957257)) (lf 3557187603) (lf 6510288983) (lf 16980484285)) (node (node (lf 118209782145171) (lf 139651399532616) (lf 118209782145171) (lf 118209782145171)) (lf 33539064504365) (lf 9298154428528259072156) (lf 3309863)) (node (lf 12819095703) (lf 55530505183301) (lf 1071984270166769830) (lf 3457383))) (node (node (node (lf 7231862348606289805445) (lf 102265050841116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736874783114616866) (lf 132505178579145) (lf 132507192074417)) (node (node (lf 84672462880915) (lf 109963645616186) (lf 84672462880915) (lf 84672462880915)) (lf 31339772698647) (lf 123709622509769) (lf 1040449)) (node (node (lf 119309428007061) (lf 125358553464916) (lf 119309428007061) (lf 119309428007061)) (lf 103916399665309) (lf 1843297) (lf 3359035)) (node (lf 123705863938193) (lf 8412670172895966150788) (lf 15638257865) (lf 3408249))) (node (node (node (lf 110510650499205) (lf 100067101294636) (lf 110510650499205) (lf 110510650499205)) (lf 130303739076749) (lf 46734814781461) (lf 679987)) (node (node (lf 86321931657363) (lf 14362001472) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558581) (lf 122060556427418) (lf 3285391)) (node (node (lf 120409073885339) (lf 126459138850916) (lf 120409073885339) (lf 120409073885339)) (lf 34638576148527) (lf 7181475939) (lf 3244363)) (node (lf 55528357404677) (lf 99135164195684672269221896) (lf 1941613) (lf 11543085063))) (node (node (node (lf 918828891648401540) (lf 100067638165556) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 103367511432038939215151174) (lf 7986667575)) (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (lf 94902964506261946789871642) (lf 139103053766869) (lf 3211535)) (node (lf 8117414157133615939724) (lf 4362592317) (lf 130307497435301) (lf 3490135)) (node (lf 56628540137507) (lf 1925325) (lf 139104396091621) (lf 14362001415))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436144742) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503515811) (lf 1053962173398220994) (lf 132507057627309)) (node (node (lf 1187975) (lf 109963242962996) (lf 1187975) (lf 1187975)) (lf 11216124826914795126800) (lf 122060287959238) (lf 8389615675)) (node (node (lf 47832447000599) (lf 16913031292) (lf 47832447000599) (lf 47832447000599)) (lf 105015911211163) (lf 123709890928797) (lf 3277079)) (node (lf 2080595991) (lf 4362575905) (lf 57731273252903) (lf 3244383))) (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (lf 15637815461) (lf 663631) (lf 140203773485287)) (node (node (lf 11879456905) (lf 13893025846) (lf 11879456905) (lf 11879456905)) (lf 1482805) (lf 6510288981) (lf 140203773386943)) (node (node (lf 1253401) (lf 15301640271) (lf 1253401) (lf 1253401)) (lf 35738221977645) (lf 140202833862875) (lf 3244337)) (node (lf 35736342749209) (lf 97926090784102505085681668) (lf 57731273498697) (lf 3162479))) (node (node (node (lf 1122439) (lf 10469629980) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 123709085524113) (lf 1085498367919390896)) (node (node (lf 29139004465171) (lf 125356808634426) (lf 29139004465171) (lf 29139004465171)) (lf 93696104730989123407855638) (lf 119311307448473) (lf 925793)) (node (node (lf 7969822190145161576584) (lf 123159664394326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996946589) (lf 123710025179345) (lf 3440961)) (node (lf 2886000675) (lf 98531217821735768159698950) (lf 1080992019110461640) (lf 3539321))) (node (node (node (lf 13490135177) (lf 109962706092076) (lf 13490135177) (lf 13490135177)) (lf 8707709976289488437388) (lf 12544182333624451366932) (lf 1876181)) (node (node (lf 117110136283283) (lf 16912449600) (lf 117110136283283) (lf 117110136283283)) (lf 3825655833) (lf 53332555767885) (lf 3449251)) (node (node (lf 1286173) (lf 138553901154406) (lf 1286173) (lf 1286173)) (lf 105015911309471) (lf 57731139264581) (lf 3244369)) (node (lf 15369281699) (lf 128107668906183) (lf 62129722662957) (lf 12214919222)))) (node (node (node (node (lf 1597573) (lf 16912539772) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 7315628109) (lf 9298240007368016167084)) (node (node (lf 1433735) (lf 117659824472116) (lf 1433735) (lf 1433735)) (lf 11879686289) (lf 999917878962077846) (lf 2072701)) (node (node (lf 84023517438318590189256710) (lf 116561655005256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366643761306) (lf 139103053717709) (lf 3522841)) (node (lf 10805829787) (lf 565315) (lf 108203214755541699262988326) (lf 3391845))) (node (node (node (lf 13221568645) (lf 126454038577176) (lf 13221568645) (lf 13221568645)) (lf 1044931881714614408) (lf 1712335) (lf 9372022478413690945710)) (node (node (lf 14027202705) (lf 125356540198966) (lf 14027202705) (lf 14027202705)) (lf 11363464596172608782372) (lf 5973385241) (lf 140203706269886)) (node (node (lf 84628054252200188107210760) (lf 16107823216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 68723839311917) (lf 140202833862815) (lf 3473717)) (node (lf 53330676293657) (lf 125907571875973) (lf 62129454227529) (lf 3342703))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 90671650296583557193433100) (lf 8855378520966094717072) (lf 974931)) (node (node (lf 46731190542357) (lf 139650460008506) (lf 46731190542357) (lf 46731190542357)) (lf 105015642742935) (lf 1794139) (lf 3162371)) (node (node (lf 50031738724379) (lf 138552827412566) (lf 50031738724379) (lf 50031738724379)) (lf 1135011022429913260) (lf 1013431976714764496) (lf 3293511)) (node (lf 93469629776035) (lf 8486466157489704943750) (lf 7315742763) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 117659287601196) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 14564368533) (lf 1040503)) (node (node (lf 99516071190661) (lf 647235) (lf 99516071190661) (lf 99516071190661)) (lf 4362543129) (lf 68725718556749) (lf 3178761)) (node (node (lf 121506840682651) (lf 139654889193596) (lf 121506840682651) (lf 121506840682651)) (lf 140200551833775) (lf 59930162274341) (lf 3424597)) (node (lf 12148056197) (lf 8560262138234951729288) (lf 59930162339885) (lf 1105987)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 11208532105) (lf 14027432077) (lf 1957999)) (node (node (lf 1140957193) (lf 131953475846196) (lf 1140957193) (lf 1140957193)) (lf 3691421747) (lf 48934106603593) (lf 68726792364093)) (node (node (lf 118208171548823) (lf 126457259802696) (lf 118208171548823) (lf 118208171548823)) (lf 35738222026797) (lf 9298167940976811344076) (lf 3178789)) (node (lf 10671579287) (lf 1614019) (lf 130857454854310) (lf 3539301))) (node (node (node (lf 11074183301) (lf 94568469331996) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 1712209) (lf 132507192107217)) (node (node (lf 10134659219) (lf 139650191573046) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608667668) (lf 123709622509781) (lf 8523849793)) (node (node (lf 119307280507029) (lf 17047347326) (lf 119307280507029) (lf 119307280507029)) (lf 68723570810909) (lf 8265145767599913156766) (lf 3408183)) (node (lf 123705863954585) (lf 7822338331541218279556) (lf 15638257893) (lf 3539315))) (node (node (node (lf 9740205138888510980100) (lf 138548935098396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 103915460059301) (lf 6107619411) (lf 1007667)) (node (node (lf 46731190509573) (lf 647232) (lf 46731190509573) (lf 46731190509573)) (lf 101167352037526) (lf 14967087323) (lf 3227907)) (node (node (lf 102815008792731) (lf 131956428636256) (lf 102815008792731) (lf 102815008792731)) (lf 35738356244527) (lf 1013431976446263456) (lf 3457353)) (node (lf 55528894275619) (lf 57729259986953) (lf 15906726059) (lf 10201653272))) (node (node (node (lf 112711552868493) (lf 131952938975276) (lf 112711552868493) (lf 112711552868493)) (lf 11745452199) (lf 14295802005) (lf 8523800663)) (node (node (lf 117108525670533) (lf 14362894422) (lf 117108525670533) (lf 117108525670533)) (lf 12416622745) (lf 123709890978005) (lf 3178765)) (node (lf 6936696433977169445004) (lf 1144019321196298398) (lf 13134568224772871192612) (lf 3359063)) (node (lf 8412526040113556504708) (lf 1695949) (lf 132507057873069) (lf 647175)))) (node (node (node (node (lf 872488965) (lf 10201096216) (lf 872488965) (lf 872488965)) (lf 15637815463) (lf 15906611405) (lf 132507192090799)) (node (node (lf 9731940489) (lf 12214337590) (lf 9731940489) (lf 9731940489)) (lf 3959873587) (lf 5973401673) (lf 16980353213)) (node (node (lf 118209782210711) (lf 14227767375) (lf 118209782210711) (lf 118209782210711)) (lf 33539064504349) (lf 9298167940976408625308) (lf 3326247)) (node (lf 14966579351) (lf 55531042054213) (lf 130857387475110) (lf 3506535))) (node (node (node (lf 73735) (lf 10469507100) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 132506252353741) (lf 132507057856721)) (node (node (lf 1220629) (lf 13893058618) (lf 1220629) (lf 1220629)) (lf 30239992635415) (lf 123709622509721) (lf 1024113)) (node (node (lf 6789122479188201341064) (lf 126458065109076) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021045) (lf 53332690051105) (lf 3440955)) (node (lf 123705863905425) (lf 1630279) (lf 132506789388489) (lf 3424633))) (node (node (node (lf 10268778629) (lf 102266124582956) (lf 10268778629) (lf 10268778629)) (lf 6936768500368374268044) (lf 48933972254741) (lf 13651140118577370775602)) (node (node (lf 99516071190675) (lf 15033172032) (lf 99516071190675) (lf 99516071190675)) (lf 31339772813337) (lf 1810525) (lf 3293443)) (node (node (lf 120409073868947) (lf 131956697071716) (lf 120409073868947) (lf 120409073868947)) (lf 34638576148511) (lf 6778806307) (lf 3260747)) (node (lf 55528894275589) (lf 99135754527523827993837576) (lf 62129722712165) (lf 11543830572))) (node (node (node (lf 918828892453707908) (lf 102266661453876) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 103367511432038939215151126) (lf 860249)) (node (node (lf 30238247673875) (lf 15435874371) (lf 30238247673875) (lf 30238247673875)) (lf 94905178124558541550665770) (lf 121510733455517) (lf 3260687)) (node (lf 8117414155484147122316) (lf 4362592313) (lf 15369543845) (lf 3539287)) (node (lf 56628540203047) (lf 1794255) (lf 132507057823949) (lf 14362402902))))) (node (node (node (node (node (lf 1106053) (lf 16107044871) (lf 1106053) (lf 1106053)) (lf 12282355879) (lf 7315529805) (lf 139104127590605)) (node (node (lf 1302673) (lf 12080242740) (lf 1302673) (lf 1302673)) (lf 11879702701) (lf 999917878962077846) (lf 8523833403)) (node (node (lf 47832446984211) (lf 17047249022) (lf 47832446984211) (lf 47832446984211)) (lf 104466222637226) (lf 139103322218701) (lf 3375385)) (node (lf 4228112407) (lf 4362543153) (lf 56631493189671) (lf 3318163))) (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (lf 15637717129) (lf 647239) (lf 140203773485231)) (node (node (lf 14026940553) (lf 116560447045686) (lf 14026940553) (lf 14026940553)) (lf 31339638579237) (lf 53332287332377) (lf 17114710238)) (node (node (lf 18143619768341) (lf 15302516836) (lf 18143619768341) (lf 18143619768341)) (lf 35738221977629) (lf 123710025195679) (lf 3375413)) (node (lf 35736342732825) (lf 117111747322053) (lf 7584161895) (lf 3244399))) (node (node (node (lf 1237127) (lf 13892812828) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 132505178546321) (lf 1085498367650955440)) (node (node (lf 46731190509587) (lf 126456320278586) (lf 46731190509587) (lf 46731190509587)) (lf 93696104703966975552176150) (lf 123709622395033) (lf 925761)) (node (node (lf 7969822190145161560200) (lf 125358687682646) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100905971869) (lf 123710025179297) (lf 3522881)) (node (lf 11208532131) (lf 127008023060679) (lf 1925227) (lf 3187075))) (node (node (node (lf 1155085) (lf 11543371820) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 12544200349672429617172) (lf 1876149)) (node (node (lf 86321931657349) (lf 17046683712) (lf 86321931657349) (lf 86321931657349)) (lf 35737953542169) (lf 68725987057749) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 139653412798566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866551) (lf 59930162520101) (lf 3342673)) (node (lf 12148121765) (lf 8560262142083443769540) (lf 68727060930605) (lf 12483354682)))) (node (node (node (node (lf 1204359) (lf 17046757502) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 1433759) (lf 123157382692916) (lf 1433759) (lf 1433759)) (lf 16174686381) (lf 122060220711062) (lf 8389615709)) (node (node (lf 100615582834835) (lf 117661166649416) (lf 100615582834835) (lf 100615582834835)) (lf 104466155389082) (lf 121510330736797) (lf 3277083)) (node (lf 10805829783) (lf 581699) (lf 108203214782563297027211302) (lf 3424613))) (node (node (node (lf 10000375941) (lf 131951596797976) (lf 10000375941) (lf 10000375941)) (lf 1044936279761125512) (lf 1695943) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363464596172608782356) (lf 6510288969) (lf 140203706269886)) (node (node (lf 84628054252200188107194376) (lf 16912449615) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723839311901) (lf 140202699612375) (lf 3506485)) (node (lf 87046201075363972919820304) (lf 117111747289221) (lf 7047258185) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 125354795368476) (lf 40133852209157) (lf 40133852209157)) (lf 90673421238059478307651620) (lf 5839167571) (lf 974899)) (node (node (lf 29138736029701) (lf 548928) (lf 29138736029701) (lf 29138736029701)) (lf 855785096552431766) (lf 6376104027) (lf 3187075)) (node (node (lf 10404224882845128286226) (lf 139652339056726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1135011022027194524) (lf 8302034753247350751392) (lf 3342663)) (node (lf 1351717) (lf 1646665) (lf 7449960547) (lf 3441021))) (node (node (node (lf 95117487743109) (lf 123156845821996) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 14832804037) (lf 974951)) (node (node (lf 117108257235077) (lf 14227767363) (lf 117108257235077) (lf 117108257235077)) (lf 12416639157) (lf 51132995575837) (lf 3211529)) (node (lf 121506572230805) (lf 140200551833759) (lf 13134568226422340206660) (lf 3473749)) (node (lf 15369412773) (lf 8560262142083443769480) (lf 110016824881924623630434348) (lf 1597575)))) (node (node (node (node (lf 1597603) (lf 100065759117336) (lf 1597603) (lf 1597603)) (lf 15637733541) (lf 14832738501) (lf 110621361578709332567638062)) (node (node (lf 2214731785) (lf 138550545711156) (lf 2214731785) (lf 2214731785)) (lf 3959857203) (lf 5973401685) (lf 14020088513050138345532)) (node (node (lf 118209782161559) (lf 131954818023496) (lf 118209782161559) (lf 118209782161559)) (lf 35738222026781) (lf 8265136760400524181660) (lf 3211559)) (node (lf 12819095707) (lf 1630403) (lf 1071984270166769830) (lf 3359079))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (lf 32438747504683) (lf 101553901350691461298487312) (lf 132507192107185)) (node (node (lf 10403094675) (lf 12482773050) (lf 10403094675) (lf 10403094675)) (lf 846777897163456660) (lf 119311441764553) (lf 1040497)) (node (node (lf 119307280507017) (lf 117661971955796) (lf 119307280507017) (lf 119307280507017)) (lf 68723570745373) (lf 9371954918371161129118) (lf 3506487)) (node (lf 88521223381137) (lf 8412634141899923931268) (lf 132506789404873) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 139648446742556) (lf 84122371432581) (lf 84122371432581)) (lf 130303739125925) (lf 5839151123) (lf 811091)) (node (node (lf 46732801187861) (lf 1695808) (lf 46732801187861) (lf 46732801187861)) (lf 104465886920854) (lf 14832853147) (lf 3252619)) (node (node (lf 120407194837147) (lf 138553498501216) (lf 120407194837147) (lf 120407194837147)) (lf 35738356211759) (lf 1013430876934635680) (lf 3490121)) (node (lf 29140078338053) (lf 57729259970569) (lf 16040943787) (lf 10469212167))) (node (node (node (lf 95118293049477) (lf 138550008840236) (lf 95118293049477) (lf 95118293049477)) (lf 12819226795) (lf 990910679573102740) (lf 7986798679)) (node (node (lf 7822230218758660702340) (lf 15033172035) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 101717040857240) (lf 139103322218715) (lf 3244301)) (node (lf 8117288054694580748428) (lf 1144019321196232862) (lf 13134568226422339960868) (lf 3408215)) (node (lf 1368103) (lf 1679555) (lf 139104127639781) (lf 1695879)))) (node (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (lf 12416508041) (lf 14832738445) (lf 140203907735783)) (node (node (lf 10805715085) (lf 13087719478) (lf 10805715085) (lf 10805715085)) (lf 3691405347) (lf 48934106505241) (lf 139104060407996)) (node (node (lf 6715326495144419672198) (lf 14228774996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723570860085) (lf 1826911) (lf 3309867)) (node (lf 14966841503) (lf 55530236715013) (lf 1908841) (lf 3539303))) (node (node (node (lf 188423) (lf 10469531676) (lf 188423) (lf 188423)) (lf 129204361732267) (lf 123709085556881) (lf 132507057660081)) (node (node (lf 15944596496403) (lf 116560715481146) (lf 15944596496403) (lf 15944596496403)) (lf 34638307581975) (lf 119311441666201) (lf 1024097)) (node (node (lf 7969714099905612644488) (lf 131955623329876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399599773) (lf 123710025212121) (lf 3277119)) (node (lf 725166411895472272) (lf 56630687899719) (lf 16175145189) (lf 3449251))) (node (node (node (lf 10268844169) (lf 11543248940) (lf 10268844169) (lf 10268844169)) (lf 8707655931444491223180) (lf 51132995510293) (lf 2072805)) (node (node (lf 117108257235091) (lf 15301640256) (lf 117108257235091) (lf 117108257235091)) (lf 3825655861) (lf 53332555817045) (lf 3326211)) (node (node (lf 981871590655615122) (lf 138553766936676) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705591) (lf 7181492323) (lf 3342667)) (node (lf 10773348923200854310916) (lf 99135754527527676485877768) (lf 68726792478821) (lf 12080021511))) (node (node (node (lf 253969) (lf 12080119860) (lf 253969) (lf 253969)) (lf 16040583343) (lf 103367511405016791359471638) (lf 1693418338057388088)) (node (node (lf 47830433718291) (lf 15436636262) (lf 47830433718291) (lf 47830433718291)) (lf 94905178124558541550665754) (lf 139103053766813) (lf 3293455)) (node (lf 8117414157133615890572) (lf 4362592305) (lf 1062977070777794724) (lf 3490139)) (node (lf 10846928735012479320070) (lf 1794243) (lf 132507057823917) (lf 15033171975))))) (node (node (node (node (node (lf 1204357) (lf 16107233392) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 6241755205) (lf 139104127393965)) (node (node (lf 1433745) (lf 13893009460) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 122060287959190) (lf 8255266875)) (node (node (lf 47832447049751) (lf 13422420040) (lf 47832447049751) (lf 47832447049751)) (lf 104466222637210) (lf 123709890863261) (lf 3408153)) (node (lf 6375596055) (lf 96716463925156082222497824) (lf 108203214782563847118798918) (lf 3514795))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (lf 828759099600830600) (lf 778319) (lf 140203773452463)) (node (node (lf 11879587985) (lf 117659958689846) (lf 11879587985) (lf 11879587985)) (lf 31339638464533) (lf 5973385289) (lf 17114710206)) (node (node (lf 84628054252200188107210772) (lf 15435874383) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 68723839311925) (lf 140202833862871) (lf 3391797)) (node (lf 53328528777241) (lf 112713432342661) (lf 7047274569) (lf 3285391))) (node (node (node (lf 1368199) (lf 116558702215196) (lf 1368199) (lf 1368199)) (lf 1053944579064422562) (lf 132506252353681) (lf 1085497268139327664)) (node (node (lf 46732801122323) (lf 131953878499386) (lf 46732801122323) (lf 46732801122323)) (lf 93696104730989123407757334) (lf 1008925627905638600) (lf 794689)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 139100905906333) (lf 123709890961617) (lf 3547567)) (node (lf 11476967587) (lf 7896134315035445444742) (lf 7449976939) (lf 3219847))) (node (node (node (lf 9887797112474236461060) (lf 13892943916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288719399) (lf 14832836821) (lf 1745077)) (node (node (lf 99516339658901) (lf 13422362691) (lf 99516339658901) (lf 99516339658901)) (lf 4362543157) (lf 53332555767837) (lf 3547567)) (node (node (lf 85837127663781805736230924) (lf 138554572243056) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551866543) (lf 59930430971973) (lf 3375445)) (node (lf 11611185285) (lf 7969930299079227113608) (lf 68726792429645) (lf 524295)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 927837191354318982) (lf 125356405981236) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833297) (lf 1777753) (lf 8389501021)) (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 139103053717661) (lf 3522845)) (node (lf 12819112095) (lf 680003) (lf 131407143297191) (lf 3457381))) (node (node (node (lf 11074117765) (lf 138548666662936) (lf 11074117765) (lf 11074117765)) (lf 1044936280432230536) (lf 1827023) (lf 62129856946257)) (node (node (lf 1204243) (lf 131953610063926) (lf 1204243) (lf 1204243)) (lf 11363446580124630417428) (lf 6510288921) (lf 1040509)) (node (node (lf 88520954929301) (lf 16913129596) (lf 88520954929301) (lf 88520954929301)) (lf 33538661785629) (lf 140202699612319) (lf 3522869)) (node (lf 88521357631641) (lf 125908377182341) (lf 7584161865) (lf 3359091))) (node (node (node (lf 40133852274697) (lf 126454307012636) (lf 40133852274697) (lf 40133852274697)) (lf 90673421238059478307602444) (lf 6107603027) (lf 1007715)) (node (node (lf 46730922074117) (lf 1597504) (lf 46730922074117) (lf 46730922074117)) (lf 104465954168998) (lf 6241869851) (lf 3195139)) (node (node (lf 10404368998033204142098) (lf 125359358771296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564735) (lf 1013431976714764448) (lf 3375433)) (node (lf 29140078338083) (lf 48933166964805) (lf 7449960491) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 125355869110316) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 121510330671253) (lf 974935)) (node (node (lf 117110136316053) (lf 14228676692) (lf 117110136316053) (lf 117110136316053)) (lf 101717107974297) (lf 68725718556701) (lf 3293449)) (node (lf 121508719730843) (lf 860289795624386718) (lf 13134568226422340206628) (lf 3490133)) (node (lf 15369281669) (lf 8560262142083443753096) (lf 132507057873125) (lf 13422362631)))) (node (node (node (node (lf 873787397950718084) (lf 102264782405656) (lf 873787397950718084) (lf 873787397950718084)) (lf 12416589991) (lf 15906480325) (lf 132507192090855)) (node (node (lf 3288473609) (lf 139650057355316) (lf 3288473609) (lf 3288473609)) (lf 3557187619) (lf 48934106603545) (lf 16980484317)) (node (node (lf 100615985488019) (lf 138551887888456) (lf 100615985488019) (lf 100615985488019)) (lf 68723839311931) (lf 9298167940976811344028) (lf 3227943)) (node (lf 14966579355) (lf 1613893) (lf 127558852591782) (lf 3408231))) (node (node (node (lf 13221798021) (lf 100066027552796) (lf 13221798021) (lf 13221798021)) (lf 32438613270563) (lf 123709085556937) (lf 132507192074449)) (node (node (lf 10403111059) (lf 13087752250) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 119311441764505) (lf 1040481)) (node (node (lf 119307280490633) (lf 123159530176596) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665325) (lf 9371950412022486253726) (lf 3522871)) (node (lf 123705863938201) (lf 8412670170696942895236) (lf 16175145191) (lf 3375481))) (node (node (node (lf 9731907717) (lf 98967589650476) (lf 9731907717) (lf 9731907717)) (lf 103915728511141) (lf 1744981) (lf 811059)) (node (node (lf 46732801122309) (lf 14227767360) (lf 46732801122309) (lf 46732801122309)) (lf 1515577) (lf 14967070875) (lf 3260675)) (node (node (lf 102814874558611) (lf 139653010145376) (lf 102814874558611) (lf 102814874558611)) (lf 35738356211743) (lf 6913040483) (lf 3195211)) (node (lf 55528894341157) (lf 99135754527527676485877828) (lf 130857723322538) (lf 10470088732))) (node (node (node (lf 112711552966797) (lf 139649520484396) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 1761367) (lf 7986798647)) (node (node (lf 7822230220957683957892) (lf 15033983072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1531963) (lf 123709890977949) (lf 3162383)) (node (lf 8117414157133615939732) (lf 1144019320927797406) (lf 15906676933) (lf 3473751)) (node (lf 56628003266595) (lf 1794253) (lf 139104127639725) (lf 14228185172)))) (node (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (lf 15637880999) (lf 15906480269) (lf 132507192058031)) (node (node (lf 14026940557) (lf 109963377180726) (lf 14026940557) (lf 14026940557)) (lf 3691405331) (lf 5973401625) (lf 2089087)) (node (node (lf 7895918115861830975622) (lf 14362001487) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570860077) (lf 105785658228184424664121374) (lf 3457325)) (node (lf 8191210140627843104918) (lf 55531042086981) (lf 62129454243941) (lf 3178861))) (node (node (node (lf 319495) (lf 13087506460) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 132505178579089) (lf 1085498367919587536)) (node (node (lf 29138736029715) (lf 117660227125306) (lf 29138736029715) (lf 29138736029715)) (lf 93694038668630720082395158) (lf 123709622493385) (lf 1024065)) (node (node (lf 7969822190145161576596) (lf 138552693194836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100906021037) (lf 123710025212113) (lf 3350935)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 15638241481) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 11543273516) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 12544200349672429731908) (lf 2072789)) (node (node (lf 99516339626131) (lf 15435874368) (lf 99516339626131) (lf 99516339626131)) (lf 35737953558553) (lf 68725718605909) (lf 3350935)) (node (node (lf 981886983952629915) (lf 139653278580836) (lf 981886983952629915) (lf 981886983952629915)) (lf 96114251522628260181950494) (lf 6913024035) (lf 3178833)) (node (lf 11611185315) (lf 99135754527527676485861384) (lf 59930565189677) (lf 12080701492))) (node (node (node (lf 647185) (lf 12080144436) (lf 647185) (lf 647185)) (lf 1450033) (lf 103367511432038939215052822) (lf 8389615723)) (node (node (lf 30238650343447) (lf 16107724912) (lf 30238650343447) (lf 30238650343447)) (lf 94905178124558541550600218) (lf 123709890928845) (lf 3326223)) (node (lf 2214846487) (lf 4362592289) (lf 1892455) (lf 3277149)) (node (lf 10847144907794593103878) (lf 1925315) (lf 139104396091597) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p2479660 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27f453b4abf8cda129c55ec5a70cf92aee08a82f105a12ae63638956956f17fc55ac6c512d1290e2628a428eb7080416746d987e21b643ad4ab380ee098a558c2730392091a557c127155b1f04384c7870e112aae34a864f0add098619f824104c1269e0d989a6955304541694aa793020aaa552c0d105652a763e787728e7b0cc4155435f81020d7c37d87a70e7929ee0c880a7011d261e3eb883f108a261c2ce8a7b10962a7442085af10a2169c42785ad109a2a8c42a86af15312a8e30e8591078e2a8629386a4953f044c2434a9d94fe2a0c4c38a7b1096167442287d70cba21342d485a110a2213c2208a690c3a262435386a5033a023a54dc619152d2a6632e8852952f17c431f4a958c2e1642549c52109052a4629186a4951f0a240474a8d8412165a545c61d0412164a544c65d10992a1e1cb89ec930f261c4258a7b8d8e20ea4c3c9870cde2124336884f0cd6215453d852710a22a1630e86a4930f261c541c8550d7220ea540c5c10c8d261e33e898710921254423865f14ff214c53cc6bf1075261e4c3884b09461af453c4a7d888a023a4c3c527130e263653d8850930f123c422883f0fae20ec35f88530d4a1aa43108619131a153c2a5818f130d29ee362883a94f3214c32f884694ef0a5418882aa94eb155c2b74a738f8e1b3a2e6c3cb0b720f1a2e3c5c70b9a15b2538c44d08f502661ed809907ad29be06884a914db0ab432c846294d7267c1554a698c420a243224a678f9a1dae3de876a94cb297c0478a6382a60d8c1834a5f8476297a3abc75707e1298619b830694bf0d8418249a98cc226a252ec3131191296e363895494b30d9c1b4808e94af149c354435d86ba239252ac23f0615294e36388a894a31b1c4604a4f8d722152516c3070616063c5164a4d850a023a525c36505a129261b38304948f130c074813c948b1afc40c4a43886e1552520c509036e11042628554947f1b1c4254a3d86460c4442d4a3b8d8a214251cc22f038a08c251bc9ad08c528d6144822e94670c8c193887494630a340f48230945f0d3c1834a2d84ea023a515c1e3045928a614686010c8d289e0f2828d046128961b682d0944708241164a21867e230250fc65d12cd287630e86a694371b144034a198d8a245250bc3c5091128563df899d1405284e36386c512a52846363888c941f080400b49a5934a162a506ca0311b9282e10082d294131adc4724a0793660aba502c29305ba0aba501c5570b4215c2500c01713ff0e4c1ca83ea93fb267c2b849fb8f1e1eb43b649f984020b324fbc26f13eb063c047470f8dce1c3a38fc7ad0e3d260e4c1878a93e71f2c3c549e78946278c4f349f1846208bc0e281f293df0fb41f5840d077127b624a89eb889a118a4f4c3c50b2d279e27384a308c9279620b864693c7276433e49e190ba0a3447049df8f7219f24eec4c301ba05024edc46313b3263c3dc49d78d8a224a4eac6c512b5274e179887c91df23bc00b49d188820fb24e7c7f7123a023a3c6c7bd0f1922de45b87e5002d27164e28910939b1984333893e9397065c0ae49c9824e1cc639887cf0e09271e04083f10df21f1c3ab49c58b7a245239bc6e70e6d1eee3de87ba938716cc2c949c193461eda4dfc193016e04724dec19509b126ee28384f7080526e624f890c936f0cac46849b5855a26ce373872e936304a44d7c7270f961c1a4d6c6d50e5926ae4858495121926a635f8916934f06ec047499b8f5e196a4ccc08100a61bdc3e286ea8dff01bc13146df81021b7c37f4997866226160eb82aa841f0724107497589ee1542484c72f0cfa1b9c3e147c9872e118a2e4c5c90f3f261448b46e9889a196a372c6e30f991b56372876e8da70a5415646d18f961f22366c4470aa11726352861d1226186431087f11212197c32e86610d52242c48888830cda16844cb85c9113e0d941b688d11172023c14a831113321ee4370872705560ab40e6899b03ae03544318841052201bc1a382628b931aa43308883132e197448886a50c3a244c2d0866d069e197c48587f1121223a41e486190c4218b414985c9121a120c246848f01f219f416186f50f6d172614989970b4219b42ab834f0d16242447488e70fde1254226867d0f6e1ee437486e10e621ebc39387690f160b0c160865b020a041c0fd81f90da217642e486cd05560abc18780d50d3a25d442046cd83ae076c2b5800308be1b2c20586cd0f3e17b2368c7f11212241c47387ef0ade15b40ed839f00061b3c36986d10daa1be43ac80810122023c1b488b90d0e1a241f849a58f12268e3e787948deb1f3c39841678006020436787c70df1059614a829311720d9444f406982ce059403481490dea268600186d50da5267e395899d8f5a1e3a4cdc6010bf2218c0eb891093332424474867d091e1b1c487898d088e152a4cbc2e711a1265614982ac8e8b1b9c3a2499381f20b0a4c8c3650691263e3e58768931b13d428284029317000c1f886d30f6a1d62371c6e30e5115e62bc82309313111c14886448dbb000c36f86dc930f111c04749858d7e23424c1c7cb0f7126063dc897f8f961c9a4bec28d0c8125ee0dc81b1011d25e62d08209122525de2db8209045d0ffe1ff801692eb13f4288840292e71264257882492e324d424c893692df25bc4ac85a512b525be2d485a112c125b63f182e10fd1) (q (ReplayFast.packedGroup 6 0x131425d88d111b21a942d3844d077a184c2308a670ece1dbc2ec87cf0f0e191c3ca872d0b7a161c592856511b92e363c7836516b92e2e08a84849713023c5c3c045008e0b32369c8bb0da526ee4dd8b858ae61aec4f04b83969e2d724ddc9bb15092e0619e8b4384820c124ddcb431682235446789bb0d5e23945bfc6190d4d2d0e5a0878f150a235446789bb0fd22d745a18b4e96c71884353478f8ae61e3c42e4b5f8b5a19f25a1c44716c91e3e35786bb16821e3c2b984db1136234447088e50ce20b7414984a7168620ec19980d516c60ab446e87270e5a17f43e587870f721dbc33e84650b3a0e5c5af4b4391c2235446789bb13c218645a18b6496fb116422f4b7b8c3a1902388c0810dee1f1438845198bfa2d7a245c6230d4d0fee1e2848a87e70fcc1fd85188df71e9c37d4ad98cd62b625bcc4a30956209a5bbc41b0a252dd6251849512852dce3378671114d2dc603781728bcb17945ab4b6f85ba0ba440a43b987260ee25b6c5b50c3a19125b5c1630a312da606a8b1296cf01840564b658c3217cc3214b638666035414982dd0ce20ab439387290e5a1f2c3de87870f721f343b7867d08c2119432885670d292d861e2848293270d3c4c9478f96c2226c14982dd0ce21e3a22cc65508b215c25b0c5c115091e3e46a88cf0ae6136c35e86bb0d5e236c47089e111ca11045ab84f710760ccc06a82ad0e4e1cb459987cb0f0e20643dc876f0f1d2d7e0f4857c8ae715cc5aec6af11c92d6e226846096b3043409d4b578c8a191c20d85d1080503de01980f6959319ac5644b55882a103c1f24b5180c60512507c671115917961c9839507c915ce5a085e50ae62064507866f11b22d2625d8b48941f2d2c3f488d504922a14507854103762d42507c8cf11aa1fa450782f109b61dcc2a3853d16a20a444cb841d0d521a9430c840309ee01ec016802f02762d4e165822696a32d3c3544a0f85e2017402d8b4f05a20b3c0868a0e969f0dac1b6808e8ee71fa446a8145028602ec07c81150222236422684610ece1f3c3b9847b0a3a154c223808f06d61aa25a6c4430aa52d2e247849511b22d262938115090d2d1e08a8142968b0bc4337866d11b2237c1048aa896631aec4a445738ae62a12551ca9d0f6d2a1635d88e0932f017405645739682179419884db1032226c33882dd052615cc41d80d5055a1c9c39687cb0f0e1ee43b7878f088214fc46884a708c22a1422688d88f1f1fa446a878f091e129c24a88d111b217042938a69134e154a3c7c7e911aa19f4230859d089a29a446c89a709762a8a2b9c2dd0ce2179440c88d5119e2d0426d850709ee06dc20189970e4e1ca439587cb0f7a1eb43dc87cd0f1e15cc33e848f094e125446888d908822a8e29385528ae70cc42ce8aa311ba075c2f485ad0d2a2344327844100c6131459885729547167430c87e911aa233c2f7863f08822a8a4cbc8d5119e141c27b84030c320a4c4cb88dd0b7a17bc31f8b438a7e1a925a0c6bd11b52cfe218842b0c892cf6226847c9677081c31385928a37125433e45178a360fdc28b4b39859e0814047811105a12cde326864b16252cd6022804909192a1621584410a8e121c2418045072a2a141e446d38fca023a2f2c4db066212ac06882e90d7a23543f488db166a0ab415986d30ca6196414981d7116a299c44d88dd0bb2179447085bd0d5e23941b286a90d4e14fc29586210c8e0a440474b3589b60cc425580d105d21af446d87e911aa233c393872d0f961e1c3dc876f08c2192c33e86bb0d5e167447088e516662a8e46885a71546237a599c4ab09b6034439687870ede118422688d905d21af446d864b0d5e239429386bb11c21c9c3e587b90cfa16742208b350aa606845994b3585d2034425584db097214f446c844d08c21dbc3c3872d055a1b4c3578293116a239444d83650d512cce06887270e5a1f2c3c387070ede2c0c232804b16630e5c1f74b2f8baa0912596c1df047e096a595c1df040608fc0e54b29840e187c2c94b27852201841174b25852a0c741584b238c3a16d42c94b2180de06d40be4b1f8f8a1b2c0014b1d85ba226a58dc20900c608ba58cc0f908f927664ec845e962f18742c84b15889a2c4e15689ad08c11d7619388e487e31d741f84b118ba21912587c12d135e0ab2586c29506220ab2585c29305892c26064831b05592c1e168821d05a927d616982d104f227d2582c0c902592c0e17480d102592c0622684930736118c4fd856c95ff1944230473d85261cf257ec0ff01f6059a57dc293055d1b4e18e86d295f307d41694af785ca0aca3d7c39b0f5d2bd61578af38cb21182533c69514ce1182578c1030cf20b0a577c3bd0b151c2e2c386130c851b9e373870a95db0b9447246f98df20202575c9af02592ba62ab858695cf267c1584aa7954e19f2572c19702c12b8e3038ab295c31edc33e4adf8d8e239256ec209059d1e2e337844d0cfa276423046e18f161b843dc867d0c92192c2b889fb08c52b6e08c82d295b319c445947598eb20fc23c5c7690f162b423d7c5570ad91ba62ab844d0cea118c37487670f9e1eba56bc115091114ee29d812695ab0e6c2d5857495a703542738acc95a315c432a8462959b12845664acf873627aa566c39b08c92b2e08a82d0959319b44b24ac7868e1a72562c07702f92b0e06884629583) (ReplayFast.packedGroup 6 0x19443438689080e0fc22f0c66512b90d6e1ad82c28bb717842ed856b07e21b7422880c108c5247649780150016004c3e24713923a1c4a492c60512492ece59c85ff11c12ec621d855096971804303892a8c0b17e4302892b925600540058013002d24964ad89250bfe00540058b4a975f19bc5384bad888215425d5c2950e392ea633888788db31b64203c461080e118a36cc6d90efe13c25d3c38f0716118a266c44f099a1182388c0d1161906b638881ac974b118c1d086ce974702d407a4ba181f2049a5cfc44f09ba11825cec1f50b251c4e0058712973707d407c82d49673235459c4b99834a21424dcc00b13712e5e01e803b02512e563a9872a97270f6c2b88b9193e61d425c7c76d133a15c259fc5ff1499221e4438b3e971b03e409440b38166047a0d5c1ab034a212a451c8a3002a002c00987b297132a743824b85873615c229dc6a504fa1aa2252c103089a1294392872d153a1c2436a853a9707155c2c5453b8f9614ec2304a4d801629325bac6010d391cce39982ae96af219c43985ff14cb002c5324b4b80261e125a2c45108c12cfe00a801300161eb259cc0150026002c3d84b2f8d0e0bea38ec0d1055908e62f18ad48007000c38e8238958305f40bc80df02c1299600980150e7d0196032824e949b005400988b69373005400987868e27005438949058e6a1de423e4903920620cc189883892070c54194885a91ff188c2c84121832602dc09048fd867a01bc12d48f991ea24843fe816691ef111c2aa48f3888e191a477c13d043a04fa37fc33d0dfd23a61458285171118261d780370c12098a467cb43002522763da849f0f45220614987f5055a1cce4bf873290c321844dc881e90c3126c2588824907f0d94186481d86ca0c123fbc05701591fd614982c28fdb0a4c160415b82b60ff2389c0130f4d077658f89a10e261d642f381dc8fd70b9c56047d7867a29923e5c6791499005e40380168f8f1ffc3e347c590161f123dac7d30f691ece3f187b28f631fa43d847ad8fbe1eb23d3c7f711dd1e8e3fd87a68f33200c3d147878fae1e623c2c8010f0d1df640687848e7f1f6c3be45cd8fe21cfa216c42d0b99100e3fa8402872b01241ca43898fd60e22107c047041d0f2e21683ca878f10b41e343c9885a0f221e1c42507850f0621283c0877f10941df43c3871a0f0a1e0c38d07810efe1c683be88071fb42014015802a100a005c00b0805004e0098402802f23fc00b47c791ee005a3e2c903002d1ed640e80168f67227400b47b1919e005a3d6c881002d1e9e47980168f4723f400b4799907e005a3c3c8f9002d1e1648280168efb218400b473f91d2005a1fec3fd002d0e561ca801687130e2400b43f587ea005a1c9c393002d1c6e39f871a8de31cfc37840818f0a0202001c78500051bbe3c286ee8e971e143a546d78f4e1b5a38bc7b50e2d1d5e3e387568d9f1f1c36746db8f8a1b6a3a3c7c50f451c863a387208def1f2c37b44d18f0e13423bcc7870ef11d563c387548ea71eb43cc46fd8f5a1d4a32dc7b30cb51bde3d8865a89a31df426840818dfa020236dc6f70101000e36d80028daf1b5c0014afd85e22ce22f2cb3f0bc927fe01e8afc8f1712543c549ef93fe27ba4ccc03b1331293624b8a4c960712ac5814b278b822c9a130c5f704c129d62d08a748b9b0e542e64b2985ce29da518c5bd146125e62d6897883fb00fc0fe4109807a04220ffc03f03fd185621486148a3f109c28f43a387160e8a029c03b00a5014601d8050878701041e143c180820f021dfc041077d10d62118434821700f40854a7b8b6e2ca2225c42f14f50ece1c983b2885710ac22544498856112208fc045023d04860228120823b011408e420f84e6083a314c4310c5125c65ba89708a6b10bc29a43b187260ec21dac39307690ede1c983b68a6f10bc29b4533885e14ca1e5c39507950f1e1ca83c68c5710c431543c9872a0f2213bc277165d26fe02289be9667155c2c44af38a4e153a539c3c50b212936226810308f51bee37d80808e03000c539870093ef167411746cf8d9e000a4ddc057044d1efe3df899d0ae91f3e17e87250e731f3c39c499b814e27da3dec28b14991e5632b856e8f1f046416846cb8006077436587c50e251dce293876f888212e42a547698f9e266a143c28f050e023a1b9c23f06090dc61b9808d06e115ce02d814286eb15cc1ba885c883b01744cb8145083a00b403d472f892a12ac412472982360b42393c7c30f721d1c3e5872f0ed2159657982ac8a2f011402382d486eb2e141ba43f38c42190a1bac78f13760dd43f4868b08ae0fcc28b872710320bc42b281bb16711c9e26d883b01aa233c345845707e6145c25582e90d5e239435d86a914ae2384269853f11b22d5c2ce878a8acb1e3c4dd83750fd21a2c22b83f305e22ce43c7868b08ae26ec28b837505e21fa44678b5d05a20b3c0868201002e01b44cb853f0d510dd65c289bb10760354199868b08ae0fcc28b878f171a22d42b2881906ea1fa44d3836b16b91596341829509b612ac1748b370d5e0ab435d88e50e4e1ca459988e10f961ef446887b90f9a2afc33e869511be16742ec8b7a86eb1a2c4dd87e908ae0fcc3c78b83171a22d4043808506ea2a1434584571376145c3c78b4b00ba2d1417886831076035419984db088e25dc3b988df0a7a))) (q (q (ReplayFast.packedGroup 6 0x1842536c5b714d918260188608984f19d464349c985b627220b3c03d02cd1cce16d873297e70b6464043a38cea2fca123c38b07450026004824697fb0c945fe4bdb867a2f6a5e9c38f17a527d663289f4980f16cc6214baf85ba30ea4d8c2db13612d5e2498c0696130a5458449bb851626ea3d7c5a30f5d2d2e24a8bae94cb18145ab4a4d8b6a309a302c5f7169517d62fa860490cf219c53248bb91762932216c04908590f2e02483ca879301241e442539266002c12947338526034439982c48e6f2bc439b865a8a6f134c29b4c898aae11341de84930736162c5ff8462990f124c1de844d0aae168c1cd85710f121e4454e87550daa11f41ed846301f2012c05d8140990b09041854c838bbe1852640c31106a222024e3c281138d31fe27984ff002909561ce81db0ae1094e499801500261df2128c3470bee1a720b5c06d000e00dc014825304a2095418380ad084205ac0ae4bf3953a268c5f9847c98f3082463c4c7d81a20e6c23149bb83ce26ea1f1c48d07c6121a63dc20913d316e44f44c798b66165a2b5c1d30ad50f1e02483c686c308141b082ce98ef144434e459f83ae178c2cf4c7585d20b8c43c4b838b462e0a639c6d10d2931c608c848c970b168c2ab8b8498df0cf40ab817a95df168c2ab8aee98db0b4c0cc82ce8b570e6c2d54ae786ca1a9a3c6c44d09de032c533451587f214523bcc7790f211dae2f181d715ce167a2d5c6950f9a1dac3c68bca854f16ac1cd876b0f1a0a9c2ed4c6b89ee1362634c06b02e50a9e1538ad498cf1a9c352819d0a653196022804705a5318e102836b059d3186145805718bf079c1184bc1978211f262ec20905a5316e0e789a0989b02dc6264c5983de08c228ac4010a2909de13b86ac98af105c1dc4c5591ca0b7c4594bf983ea2fe22cfc5570b3e15ba576caed112d0d0e1a182b498a7125c46c4c5180c608c2627c061046131360c9811e9897148c354420b84160b4a3cac795056100ae01583b8989313bc5e44c478452028c1164c4586660c944714c4383de078c1ca8596937303241564845908a26e22ccc5b9078a16620e5c27504f2072a620c013002a0e543d18527091a120c25d811c98770a4c3388aa6986303543c545db88c619542b6456b8ad6176c2278462902f193432b88170cf91f963f288b4985719c416e8293065e30c23acc13305a515662ac8758967f04344ee4749822a12dc24443a3963e1d241d14817930615ba3f2c3250fca30ec45e80d5167e231436388c10d7e1b1446488c70882168417385c11452216c0eb82b30e5625fc4ce87b9140630ac1cb848f09562f540318816967f1f942dc86c711821afc36286b91192231c2208b3e94470bc45114c3f85e204440a14b7b85e225da0c6c145031a0502536c2f1041208bc0a28141031a2a3a3f2ca6d117216b43f2832505ce1b1c4608b7b18561f0c3dc89b313e60acc2b880bb01aa03241cb88bd102e130423a8501183330644644c2b985630f636288c696f722e42538c3c94db22e45bd8a6d187b22f461dc6bf0cbe2322536c32505ce2afc06a839b094e1f0c3dc89b3131e29b2134c26904ce16225bdc1d710b62dec4624c3784120bc41674b7b8d7e1b1435c88c9118e232c2db8601051a2dea3f2c557118a30dc3f286c50d8e1ae446388c11196187455083c7187316dc58b4c378aae23142dc8a510d8a231c2208557118a306446486b9167f22ec465861d15361a9431f8523167d30d615586570ae130ae33e866d0cde231461588be9867074c4d04c3183ae2a9a617c0d5185b0e6c4f64c2b8d721b1c46588c1185318745504c278c2e29ca612c6170b25308e1dd8bf4983f22ec27e8c1e94fb2db460d8a7c984319744614c1f8a22293260ec5b1162d306e30e86a5033a1a9a60cc6bf1169305e0aa84d8982b17043224c1394ea30464c1867c981f01841f44c0d8f6e2afa4d8c49702060a4c06889b10e39302e3c0851e9813196423e4c078cee040c1de8b3c980b030406786ce972315b45c883d698071e5c600c98f08bd2ffe3a9876c979b14745e64bfd85ca03240d28aeb15ed2fee3ca82aa97f3012c117424783ce01d4131825b0ba6091a084c0b102112fde30e859a939327243fa46f3882a0ee2033c6db0de6019a5fac44d08f12fce32a858697e3268c2c342718c8e18fc138862a97df1134230847917db263c3ba4beb81a222025f4c56d17cf27ec22f4be583ae0aca5f1c7690e492f8623d8b89024d2f7e0d38126979b2f343524bd7864e0c5c43d4273935a0ab2122c273048903360668bd7025a1c1c4bf898f055e009c5614bdd83b60aba5ebc01f00422f5a5edcbd906e61f125ecc157060d1cd657887350f9509160e48244951f0a445474a6f92fe263c5374bd7946e0aba5eac44107dd2f4e22984551315059e08080fd02cd2f4614e829f0d9d2dfe1b28b7e979f18943534bcd8c26161a5e5c56d0caa117a39ac7790e691ece41b80f10f6527ae24b89ea9793125c5ad4bc39786237a5e3c9571232253422084b90aa92f1648783c512851bde228846285430a842ad86f6978711045b6435b8ab215b207fc29b01fe0d6a5e0c6550b152efe30c86a48eb31d642ad89a0977b082c2c9423d847a175a18ec317063a21f25ddc44f08bd2ee6258890a976f212c06f80f10f8d2ed61c7838b08bd1f2605d87c8925f) (ReplayFast.packedGroup 6 0x226c32f86bf11612ee635f8d14966312ac5dc461199a618445988d1311c52cc6669861116621afc30e8d158d8a259a598ccd3041218445988aa101492cc6337894b085a1874598442d8b3610b42c94d139a2618745424d138412164c2db8a8498ff13cc63f4d118d7e252a687c61d0b29343605d847499a718443358b3591ca27a635f896a8c23082450780a50c96193459a865f0c22149c352861d13d2343438e872d0daa334c68788d099a7193438e872d0daa0294104852713d21a9430e864b0cba1b146694d0d91ae33d6362893c8c2319bc46c861119971b144a44ba38d8a236259ac66b0cde2534507864b0c9a197c4a0871d0e5a1b5432e8c7b12be12a448c4a0f966a2e8c3368a0e97472cd45648b41014a19b446f83111996231259acb35174619c457b4ba3966a2b6405281230ce22e8c44d8527064a0c8c18886a5106e216444c86230a1232c43038c3b11452cd6052866b02462cd43ae8ba3063a332e1b28a56863b0a8c665831d064e22d2665cd0d11c52e8e33788d9064e33d259ac30f014a19ac09182a30d16332c67a85270cbe295c35283650c4618746828b3506d60d945d18b4e9a0b3414679c325062220e25d1c50912f61a7432e8551087a02ac04f860d02fa05e40048ba299970c3c29c880d11ca0c94191831110aa333c43b88cb16561f5c0dc828b00de05e40ac81570efa079c3fb8261087a094a571c6c3115d0296338866d19e6029446d8951115208245098a538b6e3332052c66d014a139636388de814b02942578a5315c61b1c2724ae3814a1934571871d0d8e1cb436a8d1119962342688c64b1a1f12a4684c65d11b9332e665866f0d8e31ec46c4ccb8ce23422571ca530d8e235a052c6710cda33cc18780a511be22b4665832506460c444278871118a072c1b28b4317b2145c18387990fae05640f3828b15c6002a052c0a51a15343618888c89a171b1c683c6bd11c502963388d091a0e33cc1b280a5001a001400787b11a070c4445b40a599e60824091868b19ea0a8c68185b70c3a197461280a49a131b1c44d4d0799e628746814d05916a0c6c41d4d038d8e340636188e099eb19bc67a88d8968319b4337894694a734045298b409a03294c5dec65f11c502965de80a494a719b45098a530d8e2542529c67114a633cc545c5b71515029666b86a5052214b43228641193e0294300800b03e608aa308c5b70c3a18445b98209143a165460d836b078e33fe5478a7c99eb19bc3368b73128e252c1048cf499f733ec4ad85ad122933f61b282d499f716bc2d4891089f3115c27c850a99eb0c941888849117e0d9467a8cf699f308140474cf786820c1a67acc4d05a933ce3358adf95be255a63fc4ff096631fc0058013072a120a678c4b90aa533be0058013002a1e8a676c013001600543e34ceb802600541c94ce980260054005879899cf11046714b6189722d82672c5270966120a671c61d0b6a18fa670c5b5162d337e1d4847499bb00542e64bb391c217c45d94cdb8bfe10e431f4cd9808a01242444cd7969e1aa4353853119ab18840474cd392b612a448a44e591c6235c06884e5166d26b64d684a899a324dc2848846999f255c2848854999b18742c94ca592c619dc45844a9895231f2217c42f194931fe2178c7e839710bc0e54c41885e310253ec42f14f929b62178a6c951f10bc547400b885e002a009c42f0025233e21788ce91d310bc4744015885e00524cdc42f13352d3e2178b4e94b310bc52c4afd885e2bf2143c42f050d27d621789f4934f10bc4d34a2d885e28b23ebc42f0fad023e217808e92f710bc4bd4ccb92c60c9c46f4af795ee22c2664c89b0cee237a663c17302fa13540b04cc59466238c198885c988b3114429832710751d763ae896a998726742b64cc1814a02ac1174cbf89ee30ea65ec1a1024d32ee1dd83da8a1724fc429850d09f6247227cc50f09f2142c4224cb981aa2c3265bc2e315e11cf616e873c97d7040c5f54cb5877a11e2659c10d05a532c628483410d3932be16a821f05a12c960f38b2499370acc26d830f0d391efe253839b0f7e19f2535c9f30f5d26962ab83bd134a1eba499c0b10589235664d872a885f235435c842e8863136c2a5442f886210bc35289328b3f167c0eb8a6a995b0a4c16c82aa858f061409342bf858e193415f4cab86ea235a3dec9af024d19ce339888a83970cf411f81cb0f7a054c1854ca9889a040c23e4ca78cae19241604b2d963e1baa380c48f0289042606b80c70e02042257bc3271135072e19e81cb06e51ef600787bd165929564c08af684b30a4c57841cb847e003c52a833d00ee01bc00a8a59061606543eb8377039609f412c85d6994b181c2fb8014994705dc0bd809d00f1295619e815914a9328640b82ae8ad703445ee856b055d2d160608b44993f19142088640993b1eec33e4c9b933a29d22edc39b094e176a503ca070f8532660ac8178992f17c434e4b2580ea098a3d4c0810f5116ae2f485aa95eb263c57a46e5866217a40eb8683164a1b9434a4c958d7a22c2649c23b04b532460ac83068ba7174c1824c8f8be2228a646c6bf0cba22c2645c5fb0bde2472398c7310585321e19e83069903180c2f9891c988705640bd4c3b82b21362304c3ad0c112fae16d8bea96130ba4584471185ca1c42308c04700921652305c60b07f2)) (q (ReplayFast.packedGroup 6 0x1cca6d6c33d1b592d360dd8b4c99330d0464c4da38cea368a6b2c0611ac92bbe33a8aee9ad70bbc6b54d3f82c634fa6bbc33d1aed1fd605287f48fdb02943f64d0381ce340a5bcc53916f132063008c80991717e46454d73883235ca58dc2f10b3a25bc58d8cfa9acf0174113433b8676359a6dec0c71b770a64156411b808a046c0474bd197a20b0a6dcc1a50196049a5c3c0f916792c6618b8bd71b0220e41a1c2f3068507265c381c88db3194436c4ac58a0e2b12567c44d159e1d9c57cc3bd153a2c6457c4d9f8346367a6b7c2930e393376009800b19b910be431842f1add36de28286070d392b1e2848ac69b6b0c0c0b94d9390a6037c6c9438b87160e442b64db392f605e26d8c1571b5a05da6d7c06f145936b627b85071aed36ae283817c9abb17045478c4f040a08a208bc1171ab9313e2e08a8f189e023a5c1c2e111612be64d18af91705340e06c8d02969b13145a64da983c21f124e8c5c113a1369e1e48b8b12190d0e0f283429b4b0e341c885869b4711342498cb49913168c6444da1889a12542304b879b4207940f081eb0e7d07266d08b87056a039c07582d1059e0c1c182811103920ff40ae4da1821a0b426cfc1a90df1364e6c988529b3b0bb44584d9b85d620ba6ccc5fd0c8d365e08c84869b2b170431f4d9381e21f1236cc6d915fd0f666368a8f044d019e00d806687870f641ef85a70785364627e8c3a9b1f181c59c47658de21d92278c7d7051e1bfa0a7c44f08a2053a267c407099e13c2130c1cb0ffe33b46bb826100ea0ffa64cc4fd193136361cf846495eb25fc57a49c38412270a63ec659052e0a6463e86cf1b171bb402948ed871e0e2c4768ac310352de62578b7910450d0e073834284e7031c13986f69aa727f46564adf9aa62b7a6c4c5ad0b8d361e0f282b49b0b16845744d83838207fa5eec063027928de06b83a1146e035c5ee46f7818e1bda65dc22d0b2e012c65d4d3b868234ea649c2851925301e06e8c069af70c146bd830a9b0321d418b885a965b2cb40284d7f8ece117a6bec34716e935ee0ca815c8227044c2424d798be21c4a6bbc157190a004a6b8c0d91ae135d606a89949ae700c41da4d71821e34da1bbc18f06ed34ee0ac8d3a9adf17dc009800b0b99330e3b6864f1985105603a817d02e600e426a84149adb21bc1cd8862942b2afc1cd8a149ad7036c086814093bb27740768394980f03b43d84a23841216cc6038a229acb17046b24d698736075c3704a2b80c60bc42df8a2b07da0fac1d58a01021a050c05489f497c70a545f14d67867e215a6b2c44507d934fe18a8d3e9ac704540a0813f014227d26b0c409048d357e0ef8227050a0a2c0474d5d82a202e26adc315062220d26acc88b064a21226abc00500b6351c14281e71aab08141134d538d6e1ae446d4d4f81ca353a6a8c6cf0e2a07f26a7c0d90f8d35360f081eb0f61352e0f081eb0f45351e02d80e51a8d352602e81b50275351e09d8d29835e34a267ccb8719f20b325f3c55707362f9c2b84be397c629da2b2c97f131e15926a2c4e71861350e1de884099b3010c66c4b71801a055c5b8808e9a8317fc4434d3f9a0a21ea69ec325106534ee27e81769a6b036c07587b096b7139c06a8b5a9a3f1f944614d0381ca1eb23a5c74b0e311fe601e8041167a1fe21afc26b06bd2b260748ac8946728cc44a832b10ad28f651e887b0626215a5becd030f592b361cd89f3131e2df45664bd797ae0c7444a4c95841216dc2cb4b4981b203943e24ae381b203943d14ac981b203943d34029805200dc1f44673814a19cc44b40a5814a19b43388ae316822b2441588ad192a2d244a84c9595c619b42724ae38ce234d45718c9516e630a44578671192a1b1444d4c958412325469d81151a3d34ee69a8ae3192a30a4052882d014a348e3628818992b34d43378d23192a2522691c2090c3a10b264ac66f17452b8e3388d2311522b8c64a4d3782ae02e2647c3db01320142571cd350ce2348c5b988a915c61f8c30e85b718362a3c64f8d2f191e1902691c0a51a6e19bc6918d3991b21b1c4a14d37904e1b1c40c4d2d801600546964a5b8d7e296a69ac66b0cde253405288311a462b62698c2f11a6134ce2228b6c998f01bc663451380b6051220ac4150a2534c610482cc92fb16dc4be4d2f8a5a1a92696c0130f6934ae09f8145022601740474d29836a023a693c00b002600543c24c4180163102692c4f71239348e08a8cd29a432a3c4bb4d1f85e20b4a68dc2f11a353476313842c815718fc0558640941f0cf45074d1b98ca2d3c57e4a2b840228aa68cc1ef00d600e268bc34f0c26345628e86aa80ab01540a24cd980be023a669c2f118b92cde02d85730282266c0198226941f2c843eb40a585d20292326c52104a5184632f8940814b0294325864d141e18445a08ac90cda237c669895919b224ec06884ab0e3a2cdc39684db0daa12a448984b90a4e152c2208d138d8a258266cc6110cda19c445680a515922d0429384b30906336424383c90236344c2e08441151e152c27985e49a271844336865f12c6237c360896099a7184433688df0cba323635f89628c23283c052864b0c9a184456c8cd30ce22dcc45284ab0e3a1cb436a8ac3072e323445584a9113e12e42dc83c5152623fc1f28437114532363088671191a226a669c6110ce2) (ReplayFast.packedGroup 6 0x29424b86a90a3a2f8407c8477143a2abc10b85231182254432e8711129e25fc2d089de842f11dc17280d1089a029424b86a90a3a2f8407c8aaf143a1a9c30c82171182254467687110bfe1c9410f8a9d0872368c4874217943a145c16882d5195e1054100821711e617fc53289250016004c45d81d70f320a542d08aa6955f1a9c3548cfd0a2e2abc26b8ac5060d2abe5258cfd042e32bc35386190d522abc10f8ab30a6633b40cb8411158b20fc19f84de956723cc20a4aaf8c02137c34c881c86bf0d7c45448a183ae14c640b8aa686bf0ce41a788af143a22b43f188a106f603441728497014a11340c281890d721a9c20a86130122197445585a10aae19f43db87c3134626cc2c4871106bd10fe1f4854307d50336255837f06f2033419c837b01a20b94052834f087e229c69c86c50d4e312c4a486190c3a33bc4a3865d0bfe10ec4a2821f0b4203e4557867c887f0b940528d6f12fe1b143dc89490cfa28744a385a10cba2512066c6c7019a0d3c19c8a570ffe0dec06882e514261aa43538a1d19ae14b430c895119da17fc21f8355024e03e410f4355814a1c243e0867d0cba16844a7421f85a20b5410f82170c8d03361a78a5711520de41bd835706aa0d3c52b87ff05ca284c35486a7143a14c4309862112a2023c04880cc8ffb0c1c0a983050476023c6488c81050e10fc0b58ab286731afc255880b06f6034417280a505460d3c562833910a61ff40d286c708ee11344aa8bb90d521a9c6258415088e147430e861917c20f2c48e80f905a20b54583821f042e0efc323834d09be17ec20b830512ba0fa446489ad122d0ce635f834f02461ff43628338972f295c52d4ac58d7e22c41bd87bd02061ff23dec379095603441728d6f06fe1ef22c6c43d05161fda1bdc37b0b1924861a888b08b1b24843308a110b1a2484330866f172e21e43ef8497089a0d3c0918c4b0d521a9c28e8ac5106a06940658be101f21b1444984150c32221c2ff82d105aa087c10b88f2958b115c4eb85090d4e312c3ef8619158a221a5cbc58d124219841a8887b069e28445c4c103092e1aa428e87cb0ef61b9c6dc86c5186d24862c686bf112a1b1424b86bf069e259c332895d171219bc35486a70a3a18744908a7097131afc5c482b7172d0ce619c8a5a972f0d3c07c8d9d05a10ce64b3880b08ee115c20a80850372111c3538c4b0c322474283833897131b1435f866512ba22c41a7896715c319bc24b86a90d4e147430e87cb1243258c54e85a115c123e6429850712a91ff636386bf12960d3c52b89548f6719844a5458d869e1afc2c686bf14221b1c33089548b1b295c1e9c94b0cc2222a1dfc43f051e371a163c4270f65062624b84770ff22e245cb4185831206120c0c181058d0af66168bed1b4503ee648800a819b1ff449086df0e9a35bc39687090e4a268c14980d1014a2c3c09382bd01f60efc32a855f019a23e21dfc58d0b120f4c1df4185830206145f04b7781a235bc24b8b6782061ef2562c43b0d4e1884354852b14ae10544bd833980e20ce447b49cb92f6141c36647b3884a2fd448f46ff8b82132220ac6a90d4e14ac66a437380e205d219cc4c903e32a3c5b340f189ae272a051c51712f60ce418283070d1632445ec81531abe0dcc12087b30a2e1f5c03780f1176e1f1c0be81f116ee105405186fe81e30ce46488bd9060e054c1b9830504821ecc28b87d700de295c3d18cef01e236aa3d9c8a918821ecc5624d5f90da21ac42c85270d5a357c26fc5d50489134634084df09a1376e42a884b10a2213c61488489b5f0e442b84c21918e20e443d8ac7154a216c0eb8c209abf0bb41674c6f85da357206fc00d01be31bc6d78d5e9bb31a4c2324dd782f636bc0bb4dd198de01dc6bb4d819ba2224a52ecd81065629726eac1cb0f31374e06b81d505652fc617985c117e1374641a8ac710ad373e2b6840b08bd2eee26f8bba9b9b03e43984db5801a00143da49d1878a274261bc893106a14241a08cb11922325c6a04b7590ae0cec5ba4bf180c6289a4ffc5a10b5a30dc489428197e21eda0fcc2c1058607ec0fc89fe812f2bac09383870202025c1408998960b21c40e58d770f310ce619c8337106526b622689ad0e2106ae0d58b05109536ce0648aeb95d60aca4dfc48d137e136247ec0771b651d7e0378db511f91b6e36d875f0869302608186f5153a30226e5c0c911013726079817c9b8f180c3234c0998122bc26e2c5c1151e28e266fc0ed19bd370e01b8392958f1804563405581da0152286c50d09f635da6e0c5a70b4224426d4c1eb1b510106020803f0b151c6e38d87aa9b7f018c6d8c4c513a134de10482d498bb0bb456e473185da317216fc2df0e6236e263ec4b90791046608c8d3698cb33641f34be78cba19844474be39a0a20d25adc0d5064a2652268c44f09a105ae1fb816a959b128456647bf8b462f9a049c5ad0f7d019e1958092807700ec03349a58cea2692248c49116b5104620784110d392c6601d8c7c82d702140b547378cf21cda1eccc6507b115660528be281270cb458c40678126019a1c8c3910ab12dc619e8b70966f001459b49a58b4626924e4c0a5139122060528880954f02945534d5f867a36c2139c29904e5351e0028d469a33003c6af405780ae34625f5c67917d52fce0528bf2991319d46444733814a)))) (q (q (q (ReplayFast.packedGroup 6 0x9140278a10848b12ac31686bf009e11dc01d86b908ae14e42938c2915421aa411a86130c42066407c8045011e024455980d1110209142b08669099e0d944e888c50e221cb43848db9024e376c0d089c093a3034405284ab0b4219f43db87c30f72268c4d986e7131e369438e8aa50252076c58c44cf8076034444080a50c42023c25588ad043a16844e8867d155a36e2122c527185208d407c86a9177e12ac5608365099e197412288c31b7226bc38844cf81a212ac4b188c90e221cb44bf87090f72049c55f81a1099d2b06458865d11552ace255889511221974336888f0b4219f43e186e71b7220d44bd89c18a121b32027c6611772198435f866512ba013c52d84ab1016149c6148aa10e0a2efc4b186130c42111c33685570b4219f43db87c313461b9c2c383bb091a03e46dc88530372272c6928550848b2a843108527109a20044bd8cd7048a1b3427b8d26809f013c3308bb885fb270433e404f8cc2296c332866118522a8455986130d7e22c4652895d12c612ac2ab85a10cfa1edc3e182fd009d2ace2938aa114ae188435f885304a6202c3b789cb14b1271e4e388a88f7b1ef44a349c795662232479c0cb189120fe2228a808eff167433e46ff811e2d3c31386a68af3032c25586bf1296111c01d81a50cde02143bf86ff107e113426d84e109da15e435188f30c8a0e1c2ce8c9d0e8515e6223894b0cde12ac22b81230d4a0d4c2a58631014213241f4839713da1dc44c789b30f721c4433e88950b4236742bc895c91e702443378901125a2024291837d123a320408085c5138e21d241fc5d90bf6105c4ae85570b422c0448b85c1181d1bfe22386bf1296032c22b812311e6190c2ce86a30f16136c37f854a8eff202c5474705969e105211ac23509190f8e24683e30791025e1d080968df71afc5b984ab0076252c5dc88b1020636e438287090dea25e43e082bf077619f40fa859d0b06343c4b144cf9176245a17ec9a30dce162415d8db8809f240449686710a4e12ac06581a500760b7c07c804f107e245a027c67109562afc3db87c30dea1b9c027423598fa121a027c04f0259053e14a86d905f60bf411a86fb0e1a1dfc0a784cf16251b6634386890db12ae62f885d90bea005400580130cfa0ce41ca85a10b9a33843cc4ab785461c446104ab397d6250a517c1d715a9278e2718d8c93a320dc6b78981130d270e4578beb129126fe13e836e91330a4c14a8898930714b44df492599da17c44a945f58bea24942f8895a92f319e460448cb831e0dba23cca9d0daa1ee4255867d0b3a202c4658917088229a44bd88bb129611344f58da1072e136c2a8851d0a5611e404783bb181d232e55f85ad12c6257430e89c2917711042938cf0907f12e424347bd91222fac456476f8a4e11dc65f8a57154206161b48184809f013c02681f88ce7024402940df82ae36b406f464d830e147a2ddc365059d0f466028ba486ff17ec2dd863e80e30fdc283807115810df628e86a308f62a743db867d06f316744c4435f8b8226221a9cbad0992153a129ca570a4e202c352827d0c320dbc4bd8195048a31ac48e42458a0e2ec210ec97b0d9a13dc4e581858c323102066cb971a2100ee1bc86b90d7e03344b586610cba257c32688b30d8e0f4435c80cd0c9a22cc35f896b0cba257c3308aed112e087424b834f0bb200ec36289690c020d7c43b403b8d721afc066896b0d32176433088970c9a1b1c4ab88b301a20874226849715da11dc33981850cba257c498834f0246215412288cb06a61c44396872b12fe1c2436a871f0f720dfc1be86c516062b0c203867d12d200ec2b48ac7049e21da122cc91060e0c142e98c4d04a60b5430382448c9b033435c86bf12d6198444b821d02061ef221fc29516250d7e0eb8aa50e5a1cac384899d1b7229d421f421d819a1ae44a686bf12d60d3c10e8661112e0d7c187832506460c4442a887711962e0464882530c0e31da1afc0cd0d721afc4b58661112e0344052865d12be2bb4363895707a21a5c1af45d58d8a2b1c4b443d1819a1ae444b80d1014a12ac57686bf12d60d3c4ab85d50d3a136c66787270aca0694362867d0e0e25a45d083d08bab033435c889701a212ac57686bf12d60d3c2ea8855034a1b144b4864d154a1c440eb88cb067e21da326c897014a2bb4396897f0e121ee4093867d01f20f422eac0d109561ae435f80cd12d60d3c6588347119621dc388829503ae1cb4553870906fe1684093843f92ca03e469b43d1843e0b54220897906f719744af435f89561ae435f80cd12d62adc36289690be219342ec85f912be1dbc48c85ad13c60ce62d6867d1306176a10ec0cd0d72253435f896b18aa22cc330865d15b2225c4af8ab90d7203341a888cb0d7e25ac1a7821d061e0c941918a2f060a215443b8241196205643038252843b0a4c06884ab019a1ae46b7897f06fe1b143dc8b0f12d219f402585ad0b4224644b284b913a103361bf8379019a125c226833906f6034417280a5069e2ddc36386c506be1aa4353851d17c203e410b8a1302ba231c38882950e4a1cb44bf8b0f153a1b543dc804b17ea27ac33e83bb07a20e5c2ce843f122905762958c4b08ee115c69b8a4b19fa32bc1e58961043a07d4102862907f217542e8883f19620574003865d0772256c21f8c891229085e17280d1089a) (ReplayFast.packedGroup 6 0x3c0238803135a2c8c2e6414f8256033c15184570166158433486bf0c5a0294068812503121b1c0d584ab009e00ec28b86a9082a287410b851d012223ec49381a50346213c563887103ae2a94392872d0e722a7436a814f14e2231407c8aae8257033c151845701661584334862d024a113405281ab095616842ab867d0f6e1f0c12289b306ca1c443f28c2081671afc36380b3129e19744aa40b38d7e18b406780a5054606ac25584570256059c32e80b3100225641b28b4f0c3a230c22386a50e22148c4bf85f50f721dfc31f4167901619a44b187050b62187422386a50c7e148c645412b824a033c06880a5035612ac027857f079604ac32e88010e0a111c059836511861c44396897f0daa1ee44f6867d157e0e5c2ce8c0f122102ce0d5865d10021c1422380850c5a049406786c7009e048c62586a7042e17d430c81a1034a087c693884d189a02cc28283728257013c2bf83cb0d7e049422680cf01a202940d582b70956202c382812b06ca2324388843f0af21c94396897f08f2214a095c1ab0d7e202c3828447010a033c15184570cd2049422680d1014a12ac027812318961aa43538c8b0a3a186410f891d01f23134059847b17c21dd40d081a50aca214c26d8372824b013c66580cf014a1b1c02789430ff606ac25587050d7e252c32e8945024a19f42d085ad128e243430e835e824b013c35f894b0cba251406786c712861fec0d58705012223c406884ab0f861ee44d986e7131e1c74552871103b622fc58c8365171a2aba067c12b0d8e033c1ea888c819f10c414e866f089a06ac255804f08ae048c35f80cf0202187435286a70a3a0dac0b380cb024a1f7c44a88350e0a14244bd837911ee19f426487b70543338454e8c22824b187435386a50cde04920b3c61d0d4a147433781670fbe1c141bc867d0f6e1ee454e898f17ea30b41dd8ce11105059e30e86a50d4e19bc22681258cc2202c3828dcd06f904064b186611121033e218862d053a19bc22681ab0956013c01d86b908ae048c2d085570cfa1edc3e187b9153a268c1228745058e1fe41b58365099e032c06781250cc21f7c43f887b106a1c14284897b01220d4c28e810114e1049606780cb035619bc22684ab0b42155c33e87b7048a0d941b5804f153a1fe416387c30e8a268c3dc86bf0c5a00ec35c84570246240440588c910a61c14048816706fa0406092810104d20e1a0b3c80b12f62efc1a989cb1a4904064f985570b4219bc226810102ce1b7c37c82a10f561a1c34487570c2a0e7c2c481c11405133e0d5829d0cde113425584310b42155c33e87b7048a0d940278a9d0ff20b1c3dc898f0f861b9c3a289a308ae048c6d089ed185a136c1d085e10cc21f7c441887b0e0a024433981a1099d19ce4c78ba70aae113401d8127070e040413486df02ce24bc15045e18cde12ac2d0867d0f72263c6d084db185a06ac22685570f6e09141b2836b009e15fc1e586bf056e115c091880b1192245c382857910a625ec267c3530d460d7a218c6bf03510a7602786bf07a506ae027803b08620a740d586c5138506ae0278b7308621afc01d829d03562fac3f18ac1054612ac267867d0b3a16842d687bd113e306c59d8cfe899f133c01d804f08620a740d58beb0fc61afc560812305460bd406887c30f7226cc4c7871d154a30b444c8165039a0d9c1b48c4e899f013c5b984310d7e00ec14e81ab17d61f8c560812305460bd406884ab0d521a9c50e84150a3a184c45682bd0b42155c44f867d0f6e268c2c481f5164d06ae0278431053a1afc5b984ab0076229c4a58d6f0cba1c944bf81ab0dea1ee436287ed0cfa25240fa85a10b5a251c591890c88631b1c01d89c707ab198452d429d809e1afc010812b977219844eb402183520f4c2268b73095600ec09180210cc21f7c17a8879020604ac14e88910c3a1a9428e847b0e6a2a7414d87b710f619f41bc8a58853b040c3ef84ab0b4219f43db86f5153a2bc415f8b57053607d4441887b164e2962095c03b0d522e2428e887b05361cd2010c44d16e612ac01d880b1162040c5708021019e04ac4b1861d18361a9428e837d0e6a270414d88c88257040c4058901125a2024255803b0b4219f43db87c30dea2a743738af1057e2f445ab829b03f61bb44648d9f14b219cc0954021820612ac22b812300421474352861d12c616843c5867d09b61f0c1a986e7197906a65f385e1112900860c48103089a12ac01d847b17c21cd43bd8775153a06a414f829d0dce263c3db812913da2e9c33e80210d9e0f546c542458d521a9c28e8613153a268c23d8b9b0b1106ae4a28beb1155046e5ff88f2809f06ac50981ab009e12ac4eb8bb90cba275406880a50a4e295c352861304fa0d5425c8b61090e25bc122811b0cfa110c218872686ab02942558cfb0cfa1f0c3dc89b3131e1c7432c84a902c90916068803b046a03e402281991102023c456809113a106ae35f803b0956091426780a50d8e255432e894f0356187450e835511520d94528871112fe1ee433e859d0b5a29cc48743559ade1c9437a85b7173a1fb20d5c4cf014a1b1c12286bf12aa19744a787ff11ea0344255895106aa2ab42d08cd70cfa02443e187b90e4e26cc4c784db0e3a2a940ed81d7163221b46be81aa955b02942558951115216844848d6e9383023c52c8b62899f)) (q (ReplayFast.packedGroup 6 0x239417ec99d14ea237c5298a84838f197c471866311ba11c423580e310fa00cc05d82d705d20b7440c889b01ba03a43d8883b03be071c505885d025e2d7468d881d116a1b9427486bb11b6155422388e0843f087c46c849f0cfa16845e182fc87ab0ba440c43d18d5e238a1dfc3f7080218321c6c3f70802183a071c0e31a990e0e24d867c86fb27ec61643798d76238a1b9c52309ea1b321afc5ad05d212c45534355840234621a9c5bd1b310bf646883c70b4e16b446f8c1d11b902ce052839b094216b433e86e10f72031c06b89f301662b3216fc2071a390b1e52e88e310ba0c7c45a42a18f3216843c2429d83762b7a147c66f077a169c2c54277893619b417e8aee84a710a43d48614848b0e341c7847c843f149c6728bbf18fe1dcc61483c8843b1afc49f42178bf6191a0d5c4fb1885068e19e807500721824120825a831312cc579418584122fda095c1e30451047e07c888081e3075c65640df83821b2a051cb671329013e36380de8043028c35c8021009e225c363832310ee0c9442a875d01bf17544ab40b783b630ca051c0210d7201c635f866112d500ee1768d8680430bac0278021007601c469f8be2812f14bc60b405387a2362a01dc6c500e20084029804f00761b1c4608311111900ee51e824902c636045638311118d00860388021009e0c3c1b285170146037c04b86c50075025e52f8365060e1aa426b819701e2023c46780b7195e0efa010c04f0706008402780a300e228fc1928a108077224c192885080431b14029804f014601c406684ab007600841928097106d0086027830f00a6028c06f8db7019a1a2c449802116ea11dc52b8aa109ea061204bc8511b02025c06889c881bf033469e8856819b0ca419188348147014c02780710d8e1b1406680a312a618046be851109fa33b412086190bad028e65880a30c09033606f80cd10da0c8c44640cd861e142465880a3192e17fc06680ce81bf224c1918872819b0c8c44340718cc2014e027805300e20334464831510a503361968317107101c60278053188a1afc429832910ea01c444a836514c2048c1768a4b172e3132038ca5b0d8a014c35f88b10ce2214c06584ab0076259c0388db905be1c1c3848659131e1f0423084db0df61dcc6148917157e258a038c6bf12ce03e408180711295025e07c8103109201c661481a280a7013c187805317ae297404b86bf1016296c5dc8705010a06e4147844700e22d9448e852312e902ce27184dd08ba36ba04bca5b00a6013c18e86bf0d8a2ee4010825312cd014e52d804f012e0c9c4058cc5061e014c1b28a5f17021f5c6488bdb12f6002c037858c80a7013c04b83271016331406880a5054612ac187803b08ae048c57b82f5019a0d9c1b48a5900a619f45dc83830b3a262405986a30439014e4058a5906d20d9c15181230f6e1f0c37a89b304b21fb457d894b03ea07342938cbf1376062402980f4819b025c0278af701a212ac01d83830166033204bc09702b9028e2918cbe812f296c29c8163009e0c3c22b8123025609240e580df03ca025c15b82ed1496318c1b28a63056a047c6c984770145068e29382348313023c4bd828b0ebd025e04b81678d7e202a095c04f061e048c09582ed14960d945318bd90eb6047c29381668257013c095809682cf09dc18240978d7e2ee40108097172d057635f8894829f05ec04e817682570034002800f10160cac39f40cf8c0a29942f888728167040c4e4409794b20d9c29389cb0edd014e0ab8dad17b235dc1b388fc809f0bac35c804f156a1ae402780970cc2225c05286c712ae19744af81251232110401d80b310aa069406884ab1262033c2e08a2910ee075c552872d0dc625fc38486d50e861ee433e85a112ca31ec0294125814a12ac2d6839b0cfa29bc3dc40cf809e1ae404b8661112e034405284ab0076048c45982f51ade0a4c39286e312fe2c3c37a87430f72012c3f683870cfa07d413f89f68167255c3308897014a19744af84ab101a1424563887703ae2a94392897f153a1ee433e859d0b4216b44b2891914f611044bd8551178e14745f58bf511660eec54640978d72013c4f44053929a025c4f5404f85d602cc50980b3019e013c0d580a501a204945dc865d13aa1a2c22686c70956115c091812b06ca0d541e6814f012230f4388829500a5053e50d8b4e825704ac02781ab019e0294068812501662ee425586a90d4e14743628961029e231c388872512fe2a743dc8bf50cfa0eec2ce8a8c829f1474226812302ba03e46268be119ee2e62095c1ab019e029409280b3177219744ea844d095616842ab867d0f6e1f0c12289b306ca1c4461e40b3824a033c05286c7035612ac059812b029e254430e8a1d0d4a0d9428e8a510e2226b439282a1121d053e09580cf0166049422680a5035612ac2d085570cfa1edc3e1824513660d943888a50825702cc35f8125089a033c05286c701a206ac255804f08ae048c095814f06da0dac1b28167012206243888295135a014e392872d12fe28dc54e86d50f720b1c47689ed0cfa158c2b48559125e1b64378805317f906260d580cf024a02cc095814f06da0dac1b281670546115c2b086690c5a034405284ab009e048c3f288c51072187428481b90d4a2adc47b85230e5a25fc26486d50f72339c2ff8ab882cf1c14369800d000a) (ReplayFast.packedGroup 6 0x160028100801b0a4c16e898503ae2352002c7e9008a003c002800d0d721b143be8043100d01160248005001a003c0238787023e0adc26d80890ffe14043d387b112da1ae4362877d100e186455087fb092a1134022808b85260c945b440898092011c29c865f0a2901260078005001a01241a284f50a0a100a041c2dd186101260248235101901260b380438086011633087de80870014006800f008e1e1c3d883250d8e1ffc08f82b712da197440086710116022402480430e7e180434e865f067e1e9c1b78c391aea295c150897f0ff61ee428d4043800a003400780470f0e0c9436387ff023e19c4024804501e225fc3dc80830fa6010c3f885ad0cfa123c24d84890ff5010e02480431b61020e04580890106008432f89ce808f003c002800d008e0d163e386c70fd1011e0238509020109462f7863e808f13943ed80470826094408f8671001e001400685fb10161a7432f86610bb21e9c07a865d0fbe200416e81d701261fc45208167900e1b143f44047801e001400680470682059c3d840478202047c0078005001a22dc14d841304a202ec33882b7011602240248047068a1ec44b6836f0fbe1ae43628351161a1df4403872512fe295c32e8bf70dea1ee43fd82a1196e19f43e984951591104e04580890106003c002800d036e36d43d880210d7e273c32f880a84a302240418005001a104c1fc84010bf6202c128807902fa05d41a081608bf71afc3f44413882613963f486c50d7e201c6be880a8827047c15b808b011201240238043001e0014022800d0fb6104c45b87b106de1ae436286bf06261df4403880b14ae19745fb866110020a843ef81d7175e123c09e889c88271fa436286bf100e202c69d8cb10bfe100a1e0c31b1ae90df6209842a86e70f043a581fe823f003c0068005023e1e9c3f182350f6200843e9877d0106346a11ac6b90fd1047e32f810182ce1fa203bc8df191a04044488673023e01dc4278325046901de438833f0e0e13944a881b70a121be40be817700ee01d42fd42358cbe24ec339811f10e20cfc3b784e512a2040444886b912ca08d43628961158e18043ae884f0d3a035426d8726823f197c08f8d12846b13944a887071006129c24a8913128e295c2938b4d14b1047e272895102022244191893b0d722594339876f0c0a1b4c42780d506e622b41be8a570a4e08d41a7811e86e7040444884e512a21b4c42780d50e0e200c382836516fe06ec1b98ce90a0a19745218959122627fc6b446d389ca25443698cb086fb040444883cb09ca254438380a51aea25fc3dc837d0cf91b4e2ec870709ca25440808891014a17e452089591226075c04946738ce6344c35c84e512a21b4c489865f127625940808891118a1dbc3af865d12b20bf44bf87b904921c1c0528a410c0a11041a4867d0d3a167428284f5153633a2369c101112223143b7875f0cba25640eb8311052a16b455384a70da519ce689870709ca254440185f10bfe33a4339877189ea148c54886210c66269c2a8476f82020b9c448475f9a261ae44b284e512a221c40808891158e213c32f893b01aa2c344bf87b90ebb040427289510c02197c49d870711220294302867d0b3a0a34323844107920df632e837d12b1181638384e512a2200c3028495134e251c3a2c62115411c4625580d1014a0714092839b0f72263c6ec83388acb0ccc27785648e0f237c646865f127620ac01088de8df712f45a346f981b203946ea46f182a633da372c2e90b5a205c1af46df80b63162095c2010255065e1b2834119ee1aa46488abb032d1b661b28aba8da7197c49d41018546040446f437d8b5a36fc4894197832e14ca11cc37d0471040635f81008d9b036c5ac46738d722592334c2f10402359c68d460985e204346a48d1a8c0b125425386b9128e244c45d89648bf7056458245e180ea37222eac5ef0bf6002a2c6c1a71b650e8e171866d0b4e0ef41d1457993e61b4455540bf817e36ea2b4c0630b7208b22acc063096e0bc408a8749141627740a0452f89062a4c2968ade8833135c5724181806210641dc401f8206034414980a50ece1dc437a8a9d13661b9c12c82c5167a0abc0948127030209ac00f8095133202041de87191b05145e05282950d0a1da2087c10f0911143e0ac8dd687530ea41d28cea89f731d40818dca89d30294337888a89c70c8c5f244dd933e0bf2235c46b10b9133e2d488a08943040c5f94479861e0aac1598295019222d41a0883a88d717dc6c744618d0616aa22eca5913821aa40cb8306887f0bf41dd8725153a2fd2218cb8f18590e8e0818a9d12f20e8c68b847e882b27f4158434d888a191217ec29503ae0c641554257859e2c9c5a7421f81a2032446b850f1075071e257867c838b12c45af40e3838e0c3c071887d014a00cc05d81cd0cc6197c46e88e3038a1ec40f980dd04ae206417486bb0d7a0acc47088db12fe1ee410f8b5c838b198c46e865f038e038c43e80bb03be0d34074881905d207141e888e4838f197c4718b5d082a20640e3865f11c6198c46e80e310fa029401980bb039a07143d881f301c2092462286bd0566236c4bf87b90d7623844f0821e838b238c0e681c503be217466285e905660bf43954415838e197c471866311ba038c43e80330176073406e80e90f6231140e281df056621741e8872b0bd2))) (q (q (ReplayFast.packedGroup 6 0x65c498818912c2008424a8821123e1d14415418992620624483865f1176246c24a891e92c3197c48d4959865e26124abc6c511a5062655f880b1236247c280818891b7236c49489558d76230246dc8db12870b9c46948db814a250c3db89a30852169c46d8906921f1abc49648db91b62494487882092a700844694943928625460cb894f8d8e234a4a1c90f104224944838abf11f524962de84c500c611041f68101124a24c449bc6b911a524962208a69105622ea487c8d3004223ee331891a91b7065c35e88c18cba24b2454c49b196910a621284290b0d22360ac8c8690db0ba4173881890970a54553481d85160a14047414f829e20740bb482785e21fe60868a4a8f8f017468d475f8b8231423a4cab104b91b66368898f066a13bc3fc460785e206143a58063078d065e30381968d2f11dc1e387bc8c4f0cc42f4800c8c0f236c3458a5a8b8713bc2d54559878a043a22dc9db0cf90e9e08f86a484c314541e4419792aa065c330888c832f255432f8196848715640238748832f255446d8197048609841d389711426176449b80a50d72255c17386010bf221b44a785c303ae230429880930b42243c30285fb10e222743af43a78bb224dc35c89570042209c173845b055a1cac4ce862710da284c31685f90bfe24944a78d2f03ae29d408f426192aa065c121893711b60084413832506220c8c42588c110da072c6a78606848724dc46d86b912ae008441382e704c21a5c34e865d09b6251c4a785a10f16250c1d3832506220c8c42588c1048621b234bc261126e029446d86b912ae0b9c18789470cba253c2d083a712e219f43e1892f1366075c5868a2110d90e9e49b80a511b61ae44ab8947129e155c2d08021104e0b9c22d82ad0e4a25fc4d187b9157e19f4487848f00c6170405586130c32161c1dd852f13de0fac1d38cec88b70a4c14a88a90db22302130ca1311b5090e19f81cb09fa14446b8845b04c1065e49b88db0d72255c010882712aa02ec06a884b0d2e065c1a3869d09fa144467682431425116e0f387c6848718645df82430d4e175c0ce88fb04ea0dba0cbc93701aa212c05288db0d72255c010882705ce21b432e894f03ae284c4a385a1032e1cac4bf899d0f72280c22d867c832f075c1918b2901e223040cb88a8928f047c28a80aa927716740554697926e035442580bb11b61ae44ab89551276253c4a388c10c0e1a5c2ff8a128d2f1a5c1a08951192e284a4a8cced0c1a05640a7845c8c0f25541a085f70c0e33b434b850e928f170c43686278c02284a2e1c5d9126e029435c895705ce075c17e80930e4a1cac4878a9d133a29d42448a130bfe047c30285fb0d4a227428e862704f20f242f88ced1a5e0eec2e1897117e924ee2fc8a128487117430c81b50d4e319c2eb8d710606090c63487c681571a9c352864101560674438826f10fe0dba497c7c313661ee464d8af4924f0cbc5f24913869e03e43fa48ff85e21dba2b4c2f1041215a247ec111011d23ee178860918c6346c4798085198d0ac618d82b08ef30ef433a8b3d0ef21eba47bc66112cd23d654e89a317811dc6008823f039635ea305c2490c150016002877088bb001422e450f800a143a1d4c005075123ce0028d2884af001412b48f1800a370a3fec0050ff91bfe00286fe91db00146eb41f1800a07c246fc00518dd23560028dc4919f001462748c5800a3572278c00509e122b60028a2a914f001450748a1800a34aa3a5c0050e95227e0028cd68c4f0014313461f800a187a44ec005151d056e002815a872700141c943fd800a0ff244cc00514010ffe00283fe87eb00141fa4891800a266a43fc005169d21c60028a58909f001457e4287800a0a1a225c005089520ae00289a6903b0014516408f800a023a406c0d509de125458a480b89362af2403c4ab0cf912d625a8482900703245ef48018cc21eb23ffc6bf0f8a1f3601087cc8ff71afc3e247f18b82111460747cd8cbe1e9a371c4ef01aa0ccc3f882b10e5a1b8c36a87cd0ff32bfc34a47f18ca619645334077987201da16fc2df00ed15a62b480768fd32a2c03b47e394a601da2bfcccd00ed0f8e2bf83e28dff1bfc03b4185830a01da3efcb7b00ed1f6e54a80768faf34dc03b47318e6201da3e9cc5d00ed1ef663c80768f5315fc6d34799997601da3c3cc9500ed1dfe51180768417082c03b47738afe2d023b7cadd00ed1d7e69980768ebb25f403b474b9a4201da383cd3100ed122e24580768e0b338c03b46f999ce01da369cc2900ed19ce2bf8cc88c57334c03b442d885a01da1fdc3fb00ed18a659580768b33166403b42718afe09c2313ca7d00ed188e53980768c3f29b403b461d949a01da30bcc2500ed181650e80768bf7306c03b45c3978a01da2dcc8ff00ed16de53d80768b6b2cec03b45b396da01da2d8ca8d00ed166e58b80768b2f285c03b420d841a01da103c20700ed163e2c780768407080c03b43c5878a01da2cac61f00ed164e31380768b23188c03b451b8c2e01da104c20900ed14562db807689cb16cc03b44898b7201da209c5b500ed083e2bf820e880715fc31443cb8b3601da1e4c59500ed0d162c980768543165c03b42358b2201da0b3c57f12dd047e30e8076820315fc1e540898afe18aa024c57f0b85011e2bf83c8808b25dc03b40438b6201da007ccc308bd) (ReplayFast.packedGroup 6 0x75c1f18543032e140427a85e50772227401a819b02790f8e0d9829d036e227404788550c8a03542ca85a10dc108f635f896b0d8e0f8c4af823d03ae21dc14686010e3a2464253861087c71afc32e896a847b19ec24786bf12d61b1c052865f128200842538495106224644a684410b82018c51483ef07da21dc1cb83bb078a0c8c50185570f12354c4d188b30b160bc44b8421d847a087467a43cf8c5604343bf421d8d8e08742fd894e847b186c44482e7117a0c4414a80a519ea1b1c35f893f047a21a41f186130cba24e42d0855705fa075c3928aa70fd6268c24783970b0e0eec1e7890b1057170441543e38d72250435f893f0d8e33d41f186a50a0e148c4a887cd913a190a1f1c23d10d21ae435f893f0d8e33d445e861b11120c44220890b0b4e110448584471282186c44486a50d4e141443f865d126a229449c849b0593075c5d7423d8d72250435f893f0d8e33d41468601047a0b2432186a7088e21fa164c9410c020a3438e80471216186c44482e7014a184c310861912ee197449c8557131228a41408935113e203428283e3010a1524638811505920b2c050882306aa26ec3e642818b4e0a0211eccf50d7e24fc30086c7051a1c7448585a70d72250430d888905ce029411e86130c4218644bb865d1272155c4c4898b0a0a24d4140c551077a0a024c5c6a9119615224c4c43b088e1c4c047850709b20654354423d99ea1afc49f86010d8e0a3435c89410c8610ec35286a70a0e148c389823d06dd25f6088813a92f706e404749298a0e0e9a30dc929139917ee28a8605074e17ec283854d113a186a4bbc4f50a021c4a4bac26f179d25c60fa8aa892df07641ce857092db041423e49658d72235a4b1c1e505da082428a828d045125861468a8092af14142414955823e1d72442c48f16f222124a9c2870c8525462ff8d78929f1ae44a0473d83ae1cf2320c5c10c81250e22083ec8c3710ec223808f0e26186c2f88640926f111c0cb4931888e190a496c6030be61c4a494c6bf11ad1c762e0871c901b141435445ed80c208aa2a6c5230d4614d644e8644829f05640a744b589ea140447d435989ae14d2128c3c5096a104c40641ad880a17b207fc92f0cf9025628d8250803f029414a82ad0e4a1bd407f84a515e215344d88359012a06b2002c005003d2496002898a8db7001436d41f9800a07e21c8c005072115ae002856a924700145e941ad800a06b23abc0050ead0fc600283f08103001404041dd800a077248fc0d1140e201a48dc4a70cf9243e21d8542920f0aac1598295117a035441c48fb8d722ce2475c6b51059236e262884388860f9a2c2c63510850b1654e86f50ce212ac22681030ed211f42c282c490232044010885c91a7141425d8482800b234c00286bf125923064d188bb8f6e201a442c5050a89219622585449087148c355482b88820f92410c64504320f22406c441084614841e2861d07520f92405c43b09fe15123f9c547015215123a2c505177d1c7622086468df314145c54203840601fa1f5c3ed07d610340054005800a198444246d38a0a1a9233bc5950c8913ee33a8af883f319dc0fc42db8cea2b3a00fc2db003d0e8e15184fa831312741d140a385b6028a059c1890165166e33a88648ab300fc6a842d986662032045c2d90115133e2f184ce83930bbc0e4455585b22d6a2a9c6751969154633a880a84ef168c13b454f8bc628ba2a6c2db16ed07c604281f0887312f42ac425985b609621bfc43906fd03c619180f080cf1a2c03345198b7a1462261c4c319bd14e62128cd0898f14e426344498a72112229ac5390a6914ce29c8532832f154c0cb454b8a9a065a2a4c551032d151e2a781968a8b152c0cb45438aaa065a0ddc1bb032d06c60d88196836706cc0cb45218a42065a27bc4f7032d13d627a819689e713cc0cb45418a8a065a259c4b3032d12ee25d8196897312e40cb44c5898a065a29fc543032d14f62a381968a5715240cb443d887a065a223c447032d110e2218196888311040cb45298a82065a293c53f032d149629481968a4714ac0cb45098a4a065a283c523032d14162938196887710ec0cb44ff89fe065a281c507032d14062828196886f10dc0cb44c18a06065a0dbc1b7032d06e60dc8196897f14240cb44298a7a065a213c4c1032d10962808196884712fc0cb42a18a362a5a002c65d12a224dc002407f878a0a82002c189120e197c48d893100fe122446980211042131403186c512521be45ea85f1000a17fc0058c5687bb02ec5f7418991a61b144a78197079a01fc4948515031224c436983c70b3506261ee84a70312246a1eec0a512860f7448787c10eaa1094211865d124616b41eb839b12c10f7633e86af0b5a10a449641898cbe243a03fc07f032e1d1435e892c80ff06242ab892311f606242ab8923117624a403f8953124a208203fc1890aae248c4158931117624a442189430abe195432b88eb00fe1fcc21384250846029402389070b4e219448f8ce512362afc25387c30f822a9c4d98755055a1c746de83dd00462cb2432c8a91546202a421c8db10ca2554421833311812556563892d064e234a45dc1890aae22ea46dc331118122ee4aa89229057243c3a2c1890aae10a632e89228313255c49480a511b6248c2d0842913461edc46982e70d7e1b1c35c867d125a)) (q (ReplayFast.packedGroup 6 0x201435c86c7177225a42aa895b002e197c49e802102ce20b424784c50976245467d8949073619f422687c30f72094c22d89b3131e27cc05d80d508be184442884db10e6025c0db8b2102ee1a7445786ff02aa033a0b3c26510a20c9400b85550d7225a45dc86c705ce008406a882d02ce025c4578373085a252424a82df0a760e8c06784850d390b7e04b88af002e1ae44b48bb905ce029433e87c30e4e26cc26d8b0d0d3a231c067836505bd0dce4ad80a5122a33ec253839b0cfa116c3e186591369059e010882d04ca214406a80170aaa256c35c896917721b1c17380a50492138c396897f0daa1ee40b3891519f6246a0b3c0a502ce19f424a89490a0a20341fd86a504fa2a7c04741678b3a059c1b984db090a36842dc83c512910dce34e85b506e615142a18523086f06ec04743738822110c306808f0ba2148c3524265802e15544ad86b912d22ee436382e70cbe12fc49e869d0042176441681b70a8e150c29185050a0e252406784950646075c298859d02ce33ec2da8443011d005e2aa895b0d7225a45dc86c705ce0c3c00b80bb04ca0dcc1a384bf068221cc46381d7052a0bf43928a9d0cbe24f4010882d036e151c28e8505129212545a58aa701f22f7467d4373802e2ee442880d51361099600b86c704ca214406a80c9127a109c4164265861e15544ad8bb9068e0d0443988c703ae0a541b940178aaa256c5dc86c705ce029400b843d0c4a25fc3dc867d19f609942aa8017087a0b9c5dc895b0c4a1b1c35c89690b2e14742828507129224ac21b89b08c4b2c3427188c7067e21ca21bc0a50e4a1cb44bf8a9d0daa1ee45fa8c2d13da19f41dd8915072e167421b83e48b2f1b1c5dc8017090a1ae44b485838fe6151c250c6a50d52122e43f887104fa232a21ec6c71772121435c8969091e10f424585470a8a128449589b10d7225a43638021092a20b44a481b3101a34bc13e808e894310dc32f85971229122e2828999129110f624787f30a0a141c4a4892b093e10f441681bb0a85121628084f51255005e2aa86b912d22ee436382e7014a005c124833f012e231c4578b0d12fe1ee41d1867d091e197c49e8021092a129c4168949122a10b628283fb10fe20321fdc1bb0886065a1d1c59d02ce33ec2dc859104120f142164017861e15544ad86b912d22ee436382e7014a0a8c43981d709c61c944bf86f513461ee400b885106920fec1a7899110e222bc149888105820dcc07c81f507462a9c2ce81670b220d121d1c0a50cf60e8c4a485050d4a1214309859107762ba21d1c8af0746125424d882d127a24540dd84250857110c2a143fb814a0fea00bc55512b60b9c43984e312fe1ee43928a9d0dea075c18786b912d22ee436380a50682231c14a8373002e0fee406848b1292059c4cc867c86e7155436382e7091e2a9c67d8265898a108c1fd4017852a1b1c5dc84bf07f2155435c896905ce02943128949135a151c2a1851d0a46005c221891519f60e0a00bc34f052a0b9c052887f0856023c45783cd04ca128444082c1105a03e4031813d148e0364072893d002e12545fa81bf154e160c1b949ad869e06e40db887f105a32dc45746258a0a151c3f986a5031e18940474999892a26c22aac65d17710b7e35c89690d8e141c4d6409785be21cc15b86b90d8e2ee44b4865f127a15544288347097e1a744cc8507012e30ec35c8969135a26fc35249b18cbe24f24d6c6b90d5225a24d3c33d01b22f64438836706d206d45b843fb905a008449e407f80fe0fec0fa80f9129d165e253893c85bf0b7c4a4897f0f721c9437a82e10ce21ae436386bf177225a4282880d0d4a0d3c13e87f501f2165c212893d004220b44cfc4bb090d165e4b48505143e165c33e848f0fe6151c4cdc18f011d165e0b38cfb0972165a16fc97f0f720b8433884770d8e1ae435f8bb90cbe24f424a844d004219f44168a1f19f613144cf867105c219f44b4899b0a8e148c16f499f85c2136c25f808b130d0b7e4b48a1f0a86059c67d844305be023a4cdc021105a19c4170867d12d206ec0d9808f143e059c16f453b92d213d428385470fe606cc29d808e933317d407880ce931715242a384410991262621184410a8525c62628b5092d7110431f495f83ae17a4372441f888e01740568647083e01ea1d9c43b0765253e0528b0a917b22f44724941888206dc2628542917b198402788969167032419980a509de12ac39388068eff0344502462f8b6e023a027c04f1569094e1de855707361edc3dc87c1153a268c4f987551b462cf457785870f5e02641eb818704da171c31782528bf7170422083ee8bb71bec08a829d13e9081e1038a3489db0824636874a86b717ac2ef85fa818b129c2d6839b0ada176c2ba835b0caa156c01180c508be1b7427084ed07e101c603888e48c2f145410486168efb263c4f9845f08ca113c22880d308b217ee0e8892487c7263c4f98bca86f71b1c2134117821a03646a48117011d009e0138025056508f607280d90ef9013e35f896b06f608f435f896b0d8e0b9c32f8941004220c40278919098a0f8a027c2e70d8e1afc4b5823d0cbe250405285ad073619f43e187b91366263c4f985fb0c2221dc300804f0d3a215419f80d5161a1f92308c1d7064630d22fdc4db199e035423243e39282158422085c100c628a41f78877072e) (ReplayFast.packedGroup 6 0x7742068417000e002412488d9042a08440f98647045a35ac4a486c909890026027839700ae25141bd88d905e221ac00487f91966346c45f820900ba0a2c2ab81dd082e103402281cd042a0794323888b16361faa0eec007076a2cfc1dc404587f2105c03987488013013c478886b06f61f1c24282f1051a01143af8008809f0dec178841d1746252428a85c1048e21ac0ee8009042a079c65987a280130dec0ee828d0d3e236417886bf12960f4c300804f050a1f1c3d18849044613c41a3800883bb077c0ee4247883a2e8c4a485c1121a015c4a285150aae16741bd88d905e21b1c35f894b0a76004410081dd0b7607346a588bf11160a543f582e7050a091c553839b0a7202ec2478475126914ee4a5890d06f6236429d83d305ce0a1450a88490a7224d4571842708e914ee0eb83d288a70dec1788cb30f8e346c63689bb06aa1e8a1d7c3af06f510761bd869f11b20bc42298d1b010a01742d8822d06aa0a2c63082310f46079420e422d8b620dec68d805710d608b429d837b1a3602145d18949113a017417887a313e204346b580db027606ec33384c6845b0dec68d805d00ae251446c82f1040228e411685bb0522222c45f8949052a0b9c2cf453b80ba021446c82f10d8a252444e82310a7616e636388d88b630f1c2d8445388a612165d1894888a70dec1788d1b04ae1fc4080820880af015c46c843780c60f3c08088ad0d8e131202bc37b05e2015c10081e30f8e0f644a486bb0cba252a02bc3c70f7a0dec34f88d900ae1e8c332841d809e222a1d7cae30c11015e02b8d1b06f501ae2de83ae80af016c1e387bd05e2021c02b841d109223cc5718d49028a0f1c3de841d109201ac04388f30cca222c0f7805b06f6236417884c7086e1fdc29f8b530d5110de14883af8d8a005a02bc66511160f1c3de837b11b212141d78057050a212220ec66511160dec14288d886f7236435c894c859701740474285808e0a1436384bb0df10a1602a841f05960c9402a824701aa0a12165c2e70cda0bc432b8295117e16ec0fa82cb0b12268c3db8abf050b0a1449a42cb8c262b9a142c6bf0cbe252a123c2e7055a25fc35f87b912962afc32f893482cb09b42ac404f82ca346c027424385e22aa41028116844b0a3c577855f0d9505960868055083e19b4178805d02ca013c3fc82d10cf60a8c51e82e70176037436386c5043a06ec00b84a7157e111c39387c309b626cc2a482250b7a15320b2c04f0516017408682f10ff20592112c0bb01b22c3416f88c282cb0b9c36386c50376005c09d8143088e02ec06e80d9016a123c0568b65043a33cc33e80730e4e004c26d850709b1015617888d100aa04340b28863044a220c35c86c70d7e1b140278917122a346c300828d088e0b4432186a30b91089608682f101b6198448b8cb305a202e41028195011e0174440416591a2059402e876a82cb015408688d1083e0bc412189110d72246468d82d10d8e1b140dd89150276036c44181650449090e46885610d72246468d86c5122a271435f86c70522245c22385f90c8d015646880551431088e1428d5480ab234411180550b9a18940eec6690522346a02ac22311a222bc441862d100a271431288d100aa218c14681dd061e0c941938841122e180459241dd91a20b9c178805b00aa218c1468227040a19b420f82470cfa1f0c4d98243121a07d42ab87b71346162430987b913e62a7420e890b01da0dec076890d0c26218c00c855711ce1fbc07c81110596023c0368039072e30d42b685c703a61ab428e847b08aa114c32f81dd122d107610288d105ce107407c82cb1a2a29c220ec8d105e21072121c8d105e2090c08a890b083b351c5258841197222e2123c05b05e2123c123890d0f52090c28284a31215091e24784950932242c076818d086e051202ac01911a20b9c3f7841f0cda0bc411282970532059468d8acb05a2243407c841d1216091c247849903760152123c1d706460b9c298867d0bd61f0c3dc8247136627cc308441d892a19f43db8a9d169614742e4422583ae0c8c1738aa70d7e1b1c48b85c90cbe14144d5422391a222bc4418805083e07341118215044a10742e681e70066218c19185b90e02246220ec1cd11a2107c0ef886306461074312870185e223441738d1b059e05943638aa703761c0220ec8d105e21ae436386bf009e245c68d8a0b0376111c0998543097e1072457c9a911a12206178813b0d7a06ea116c20103c208b2402c2f111a21dac02e8291046228e42e686c70a770a440dd84470a751dae68d86258d7224622d2c05b18bd107e178859d0b4a169c2d0891511a224442da8625083e17340f786df05222274088876b02761b1c0d9476b806a1ae42be86c71232175428486ff90fe1aa220fc5a70b4a24542d0891105e216743128a3111a2001c08686b91232289468d889d0cf6036436381bb083d19ee09d86c703750dee1bd81408c4b017468d89190b731ae446845b585e208040958c6d1139165e44588bf1092251443580d504c9155622380488a7700bc3fb4265852a0992245c41d0a850ac614a82b0890b037407687a2887b050c35b84ba885b224c2de888e87471974447437380c613140a142df8fca20e2132c3190ed505de06a823882cf12cc4ab4155837606cc04740978976203435287f30916151a00bc2e7014a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a42d088731a360a443ef40df81be0892097c65f025d064e35c8876830311042a24149841205220b8c4890405052635c86c510ee095c439414390ae198409741418d8a21ca097c85d02571afc43a4119800a12a208bc5c5124903b624b85e90f1902e60c984d88053170444e88cf011e00a44f840698b8201a2014c445005101c628384f50a9101162bf811f08260f1c1e54039811e33640dd884302860eec5c3402d85e21b1c02280b901da00b401c803a805b02e404280ed103a1b1c0dd805d008a01c435c889700122224447847705e21314441803902761b144498607088e00b4056403980ba0bc40428355103a06ec08680390f5a0824630806d02be02b2076c6c7017206ec02e8085008a01c435c889700122224226888f08ee0bc436288930c0e227422381010cea155c05681810fe2220c24985a3077a0374016813b01f211f43bc87770bb21d4c385402d80120bc405d8133005a322450587ad03ea32ca06ec1bb00ba02b40a2848b02e2150a038c0450d8e0bc403880ed01ba03a43d68117023204440978355017204ac0a4815f084e0504245415f888615520a4c0b9022e0bc403880ed01ba1eb4100822f02830a444eb412b822e0bc408c81110e96275a08cc1170d8e109c178803b13ea050a08bc05d0173346c02b40718d8e109c17880b900ba01c40478111036604fa038c07105e2318a05cc6c7084e0bc40a281bb1a3601c644b86b30cbe2252022c6c50089013e20384cd00931d5c6054045809207bc02d80070ac21b1c1788893085a013c0228111036604ec01a80570afa0db42c240498d720122034c063098a250a024c6c705e2225c03482010f5a04345128d1b00ba06ec02481630d8a224c223889d146201c403d80ac80e31584449842d113a085a034c2f1112e158465987ad00d21b14216406985e2078c6238d1a809f0bc436f812b0f590116178889d0b6a1b7c3d6403982220434178805d13760d543d6403385f2194c17f4009806600e4004811505e212ec5548205041200ec4fa808f06e606740238b8a807701740dd814280732aec00440338d8e002417881150c562b2c00480b909761af44718d09001202e425d8039017600ec17881151416013c3d880ed11ae01c443e80a500d2107c35e88e3069e123c46880e5107600cc016805b119a1f9c091839b15a6279c3b3876d0e7226743d78a030d8617640eb82a50d6e21744f088e504c6097419f822710fe08cc45a81f50122011417c40b980120bc408a8a0b009e1ec40348abb166e08240238ad6808b0524022406985e2016c37d8039097a00cc08a8acb05e22cdc448818f040a1d7c04788e10d8606ea027c009007202ec038887d014a23343f3803b022a0bc456d878f01b203740fa82091076235c02780630df612f42ed81a113ea22440878a4b012206ec05483bb116a139c25180b911ba16842ab858b0f3a1e5c4d9870f131e0ac44f181d703b6074c03440b98b7e08c42bd83ee809f0024038887d0072037446b80d910760bc456d8209040a07d43c780af119a1f9c08a812311a2011c56b848d091e12ec0ce808f083e024435e88e31a120116052839b15a6155c3b3876d13461bf44ce8589140615b412a86c30b8e075c0e980b70dba1b3c3d0874d0dda06b402883c280730bc408a8a0b00721ec456d878f1ac6081410484bd008e013a01cc11505e2016c0a084bb0072021c0468cf906d6282201cc2f1022a351c41d811505e2016c0a084b711ae01c443e80d5097a12ec09d803b15522b2c4fa820911220a7404e841f149600e436f85bd1a0100e645a829511ae234446e8557073610540e681d70072217402283b080e30bc408a8a0b1a6a358c25d80678cc2341a027c2f11ac612ec08a8117017231c40ca84d706b2292c0af403b85e20454505830f009e019c33088e31a6a00ec15a885d058e353419a81191075019e027811505e221f403388b51576292c1b0836311ca023c02e829d0879019e02782f1022a282c17b83191a0a21741218d570f61013e18782f1022a282c02782f706220c5418b831300ce356c51e82431aae1eb2033c66110ea364c01d404f822a0bc402786b900e2292c33080671191013e17881151416013c43d8a3d19e6090c6ab88b6809f0bc408a8a4b009e0c9402bc6b9112d013e178811515760d8c1b0808f00ba292c14e813b149e0bc408a8a0b0d7208f2024c8351a063522004c8d900120124191832b07a501261bd82f111b2002402788bf1496044402488270f46346c1b2830f10d607245a188e900da079c6ac826315c62234453841b19dd013e18883150626222c424834310d50126004837b11b20bc410085bb08a622fc189886a80130dec46c82f100ae251402783970012004410087c70b7622fc02485570b4212141ec81cd1a961fac4454049801208041bd82f118da23643038cca8013013c1bd88d905e2002465987c711e20f646654009809e07741c9803106f61f1c10480090492015c68d81df045a086c02489490422222c46c86611a2108461bd88d9050a16e442481b7088e02b2024c62d0091077e1bd8d1b010a013c0ee88f105e2231424241dd84120024124804f00ae0dec46c82f1000e04343fc83af1a36289402e81dd07ee057c0ef8211126a0edc46289490d821ecc2cb421181ba02e20efc04f05e2015c1bd8d1b00ba) (ReplayFast.packedGroup 6 0x175c13a824106dd089633a83bd153a268c5e68da281830304275839084372224010881283ef17c46a041c384de1a9a06fc2dd0083198441a401b9612347a000c3bd0936155c33685ad008200040ec822d048e2e4c0ff87890f26006c17089a30e42037c57785870d8a1c5c13686b907021e94125824f0b961852020c3bd0936155c33685ad0082091c2b881ff0f121e4c3c882e105d6268c3908755042a323c57785870d8a070c37581f70d720e041268747190501061de849b0aae19b42d681d1043601043bb8a9d0dfa1edc2a882e105d6085210dc3bd09361b1c2ab85ad0f2e1e6c4d189f30eaa1edc2b683d70132154436285eb05d6020621a8765191d01060e883bd0936155c33685ad15de161c136804101321d443aa89f30f8236242a886c50d720b8430a871b01bd010657783bd0b5a19b42ab858704da074424d86c700820b8433e87b9043627cc2f1856c80830ef4336858704da010424d80df044a1c641c782450102061c2a9421b877a126c2ab866d0b5a1edc3dc87c1153a268c4f987550082161c2b683d71b1217ac491821b0db5091e24d866d070a07fa121c5570f6e268c02086b904a508f62598482845b16b44b742258cda0ef42c3826d0082037c2ac871908aa020410dc47d030e22a210ac0df191e1bbc38c42118bd6177c4c785ad07362ed43be40ab823e02aa101c1b112f5072622083b2835b1f0c3dc8193936627cc3ca417f8cbe235a0b0c5ad0bc605060eb8574825712c42b58117838a1ee44c784b101a20ce2085c1d3022d033e31689e10c81000e001885c80d70d5c16140458f5e01da001c6bf10ea072435f88750d8e1b14001885b0d7221dc439806b10b20b8442f87d910220114419810b061e0cec6ba80d50e5a1cac36a899d02c21974437812b0bb2033c062850710c613140c0412b8d7e21d436288730d721b1c43b800310b62044022883302160cec035885905c20c3c6ba865d10de25fc3dc86710282047c2d0812b0cf9050635f88750d7221dc36288730d8e000c42d8811008a20cc085833b00d62164170830f1aea25fc3dc867112761a940a0867c82c3136c27a85011b42219c3a2886a8217000c42d86c70d8a1afc43a86b910e621dc4088045106601ac42c82e10216136c27a8501019e219c30c87450cc202ac43588570b3a30c2085c20303761172022c3410421000e362810b10e601ac42c800306a20a6c33882e10e821bd416081f50d8e1ae443b83a70a0a0112085c06b10b2000c35f88750e861eec17086710d8e1b1435c887310ee06b42d0867d0256033c27a810a8257123c32f8869092a129c43588630a0a2034220871d01a722440cb400382561b1c001407d800e0582001c17f04fe01f426d84f50a02109425f88670d7221dc00186c510e6033c30c84410c85000e43482f712061714419806b10b20d44170865d10c6129c0358859053619c442f87d910de35b42d6867d0f6e1ee437a8739131e27cc160845f08ca099c328845101a6116417d81c1000501f60c9817f0d8a21cc32e886f00fa033c085c5070216072632f886882170e9c2d0869f00d6216417086710fb2204404b886b0202125433e825300d2218a03ec8730cba21bc34f806b10b20d4414d82f705c219c442f87d90d3a197c187866110d2215c1a48021102225044318d6d094e16b4139867d154e1edc0ed81d3016e251c37a89a30dae1c8c2ab825304d20b0c381828300fa042a0bfc06b10b20d4414d82f705c219c442f87d90d7e21d436386c50d7221cc43b865f10d200844088215061e0e1c0d0869b0cba21bc0e480cf0cc2215c1a4894110c635b425385ad04e619f455387b703b6074c4a386f50dae094c161870302fe042a0e4c8770cba21bc408806b10b20b8433887d90a0e01c42a383a7012e110424785a110d60724431421580d6216435f88750d7221dc32f886910221b1443986c706a20bdc17082111066240c1c381a10406136c27a850110ce1d144358661092a11340458856842312fc0db82038d3a033c28380710c661a920ffc5a11822280a0c4c6f505ba0a4c0818af10312253c13581fe83bf0a7c49941c984a615420d6c65d10dd00e622684c5010e017c01c87c90289052628a86448287102420283de8283141424a886a825f07d4599820880d701ac408812f10d1037e2c3858b04da07f2035c0df05e2052443781ad040201ac0a0814310ee1fe468d873f05221b7a0a1c6b910b905060a0885c80d70524437885d00d6050a0d6c0df05e206b442e414985e221740e48863029221740ef8192804f0aac61a8bfb052e0a640138d6083bf002423b81010392218c031856105e221740a182a31a36318c04280290281072600482f101be21740a182e7039209dc0fa81ac83930bc40e441dd84ee059414041c9841206b62dd819281bf21740a182e7014a0a8c3ec885b147a04bc43486b9102221dc0048477092a037c0d68863078e16b433e8253030a05020d6c811001212540a18295089a21741738a37014a217c3ec8063035a19f455387b70f861ee40e681d31366263c4f985691b7a155c36e87690d121a1c1f8839f1b9d037e09788691022002423b885d10de10dc437812f10d22044004849508ee050c42d82950546217451e82e710be1f6443183c70f7a107c2a88aa70f6e1f0c4d189b3161a36f406b80de835b)) (q (ReplayFast.packedGroup 6 0x2a7422b86b9106e0084407866d05e2002423b84950202013c262806300d222b4428884d099e04240aa8c3f007300e4047410986c2088c0e68906809f20ec010880f106e0024226849510aa0b9c4c387b9131e1edc54e866d107a1f544208d43083e166c1128b3d030e157c2ae8109009d01260c3804881fb09f40aa40bd81fa02f409342178876085a2bfc9b313e6009a2b5c28d0e39041e45e8b3481db0cd4076406b820e01aa24ec5e90dc5102e4178021127d01661f683e500b2315a055c81f0042242a04cc8910c8502062d1839b0aae124c1de8559044a02ac205874f013202041eb4119893a113408c446f802a15aa01ac46f006a1bca2bdc0a5103221b40e2456f91362294010881484af095c49c456b8026002c3ff87b48ab311342ab839b044a35fa12bc25711b910c61cd8430845b11ac34e414f829e143a001c22d00050efe2d28002849309241df4029849200a206ec24901b9088e11180028aab254c001453b925a000a29cc9a7000514664b080028a1f3744001450d92c6000a278c9550005137e3b8800289bb207400144cd9702000a25bc629000512a63ae800289171784001438d84920e32242c50f00050d561aa800288a70924651435386a6000a163c249058d11163fe80028347068c001443d9926000a21bc50d000510b628c8002884b23b4001441d990a000a206cd7d0005102612484de880f2fc40014405849228f21f8c24914650f4e6bb80028797092466241cb8396000a1e1cc81000505ae0b58002877326ec0014287850e000a1dbcb4300050ece59080028763297c00143af9452000a1d1ca27000501be037800280db01b4001407b849201ea120c24100050e3e2fb8002870f092430743858492183203ac075000508fe11f8002868f0d1c0014079849201e212ec25d0005097e12f800280e701cc00141f3849207ca131c26300050e062f9800286f7180c00143638c02000a19fc33f00050cde19b800283cf079c001428b8516000a146c28d000507960f28002867b0cf4001434b84920d2a1aec3650edd0b162ab828084d3113424a867105c609a416287370f6e160433e435984fa100a1abc0a505d22c241a4c981100d0d0e470801711261afc47b423b8476000a12dc25b00050cee004889a86570d441ae431786ea20ec4a088d0862b0554487431389ea141c0c042ff8c36222217dc4ff12390a96363805f80be348c41640d380be23aa05bc5af123502ae2ab80aa811713742a7405f808a20c435c8818808b022c02282a51536149c5df40458cba20a402285d90bfe18042f880031a5a141c1d385570cbe198402f866d0b421a940eb86330ade034c4f9886d13bd02ae3d782250f11011632e882901161a7c32f869d0156208c330830f102619b42d082fb0882207c2538045102a2dbc16480b700061f0c6be89b31aea203a17dc08b0c8e227429186a911221522045c08b05f317c430c85d7177e1a9c13a8523030b023c44e89308117022c2ce82fb074e1a9433686390c4218c431b865f0d3a1524411866100be0c3c101886d05f2061440787c3102a26cc6ba42fb8a3a14142838523104a34b42ff865f1046198422688130286047c31c871d103e01145b7859a828710ec3e6408b8b82207c04580451029022e26d84bf101e109441182a50e8a20942e0881f1032124c226808b0285034e17d8822816f208c41880d3103e110405b859d0cfa0bee39788850e8a0a92069cabf128d02de41884410e0a191c069872f0cfa168405b40d38a0a203425c80d285f319f455f848f0302207a17bc3ef09720402152c4f505ed061638e881f008b29144178045028719844094045948a20bc02280b78cba20a2028c4a70e4e2afa022ca45105e01141cd865f10450116522882f10320b9c36383cd030a011c2d3862d0d3e0a943e8881b0cbe208c2538a15157e076c0e987b90f82094c4c789f30eaa209437b8045113e02dc36780910ec61bb402883df028610d20c2c185058729144174185879a0b0c1e3818485ef140469642c3823e34bc4a385f10bfe34b2158c4130c450a9633588310cda348c3f4882c853f17c42ff88fa853b123c430810112e620aa14cc5fd0005091e142887c83ef091c44a415d90fa057402fc6a50c420e9c345865f035222242d0887d0042204c0fb888300be123c251824483ef222425381f6849719b46c24245888209120fbc88900bf1b1c336869f0042204c14e87b9131e1f7414c84db09ea14040fb88870e8a222c080844d08be0e5c02f888304a60e8a02fc619043611041f3864300be25d4047815504950a76142829f00ae1afc44a829d0b420e8a14ec6bf112a1b1c14e89d6853f1ae435f86c70d8a225c44a8893053a19b433e428585d60a1440942998532197c4444299853a197444785a10cda1a7c3ee802110260a64220888304a6222c04bc505012d0a6601088130cba223c14e866d0d3e0a640aa86210d4a1a9c283889103ee190a14ec3a70a0e07dc4a342998b42225c3ee85490a86141410d888b04a6220a142c2e1050700b443c427389ee0932135c4d3032d04a60818497025109a6226810315e2125c4824267802a002c009839484af0084414424f904a008449a41e983d2000a126c24d0a0223e2126c91d097e2112125c523032d091e35f887c84371314211821a848b05540cb422d8bee) (ReplayFast.packedGroup 6 0x540058013072a01da026c2f90c5a013428285070cba01c42ff836317660054005801319de11bc1ca84c5084e33744a8808300ed01c602684290cba14fc282848f0cbe1a74330830f00e2011426482570e0a1dcc039802105d6086c0c28341067e168402081d70cfa032452a407390fa235c2d080d110da19f449781d70a3101c64a384c5009a10a4330869d0cbe1974282851d0d1601c419f80730102237449c891103520b9c226859a8103013428284290cba197c33084c50d3a01c419f8073061e1474247808111ae222448582e70b4e075c2cd8659154d020602685050852197432f8661098a1a74038833f00e60d04020877302461474247862d0046234444185a105ce075c06a80fe80e723644a2890d111624d417381d7142901c6262804d08521a7418786610cba14fc2a085070a46141424782f900e223644a2890d19de050c45f888b0b4e0b9c3108295154e023c0eb8073050e265a038c65f030a1314026865d0a3a1a2c226807111ba24440d482e70b3501c632f8185009a14143b984c5024610a434e830f0cc21474247862d004622e446888830b420b9c14a8aa70cfa075c3e18347136632e40204023857a368c3ba89f30102008c5c2404d85f20e9c026843b088e110429e865d0dfe01c425d85c90ee61aa435286130c42023c330819502ba136459c8cef1a4e0b9c162417f8aae168c1cd8b9081070874693407180e2184c3524071808a013429e865d074e1104023843b05f201c446e889b16722344339855705c60a044c188d880e30e9c0268441008e14f421d82f908de260c026853d0a56197c4c5404d8d520be4041808700e2158c2a481a10376080c0bf8041008a0e9c32e88dd0b42155c33688cd01220d3c2478457019615641b2856f05c619f43db87c30dea268c3738127025a040c0a188d90c2612e42c488d1057601340fc4559808201141d3865d11ba1684250c8b506ae088e330887c80e3020c1d3848f05f2088c010805f098a12ec0dd85c90a9201c426d85010abe09362d385590cba349a111c08305f2088c21381bb12ee1522111c083091e0be4126865f030a186c444897706ca19742a4869d114a095c448830f067e088c164424d8106021c1d382f90bb217e42ff836308de01c41018041065209341b2865f0c362224452800d04ad020e4388083049b197c0c2408390fe0e9c17c868b0b02008402f84c50976172425084db09ea1404126855f002a002c00988a30b4e020c400458185f2158c250c4a10a91158e27a8501167102ae05588d0843b0e6c0004185843a235a0a1c6a50a0e148c369818519de17fc0a141858a4617c42eb86a704ea06122afc4f50a0233ba2aec5ff0a02190c48781c30895156e35f882e8a5f0e54247849512ae1e8a28bc87d1956238a139c16304e5144e35c8106862f0c5c542425b89ba079c12d443d814a2ea221bc1e70879053e21b814e893b0ef447a42118422031216dc49505b5118e22085b2886324a408344158caa158c23143eb83ae127207bc1d7020e1ae447083eb01aa0cbc21880f7091e128c24a844111b20cec2e0806301be0a4c1f785a10aae0e5c20a44bd9302249a07bc6b901aa0cbc21880a500c603dc493872d12fe1b543dc867d0b421adc06f84c50bf62a1c46c40f782c6115c15182d705ba226c19d84770d6e018c2628069020208242b4861f196603da218c1d711a216b425382ef11360cec23b8431078e14da1f5c1070d7223841e8804107d6128c25388d1097e25021f5c1070d6e144a06fc4bd00c6170430e83c501be14bc1f5451380821ae447083d103ae029409181b7097e250446885ad0736144c33e82dd11360cec23b844d078e14dc2b884310f1202ec28b88b5068234ec5d9869c8a6f155c3c34513873616b43f388cd03ae1ee43e0898f13e61d5437b8b8502822b442b885d901ae156c34e86cf061e1bb41778c8f11360eec3c343d18d720f4222ec0d5124d10e60db804086c3150c29b819686bb03a402041a381e6068a1a6c32302fd0bbe2d682c885531304020414582aa051409f805d11f908962d085a9023e0d0a111c59d0b4216a41a18447023e1912075c5c106990126024847c808320ec02088470cbe03aa0c3c3c70f0d05c6178875881d71afc42940df8912018c0b88439113101060208a7e809f03ac28940419076013c06f88370082008440786b910aa0d9447f40df951220ec330883501be261c3e189b3008203c435c8855131a0d8c4a340df830e037c41b4187809e0b5c020835d1505013e41c80410cc2197441a884d014a0a5441d80210d720b9c4078855130e1edc3e186f513660bf453b81cd009e20dc1a882c103ea1f8c51d404f84120bc468d87c70516089a020ca7910a60104027866117c5013e41d804f147503360fa820f0fda0d3c182404f94f2214c41d86b910aa19744268661106a0b9c4c387b9131e0104066830f06c60a3434e845d09b620fc42084a7142a0e6c1548464808320ec3638a7910a6010453c88531076013c17089870f8626cc1498187109a26141118a3b06c615aa111c187109a168441d804f05c2261c35c88550042203c33687d51082011c253825311a621220c3ca791531013e027883514f21984429410985de1b32027c83b0d8e013a01cc7b9131e1edc54e8038809f20ec17389870f72263c3e189b30f6e))) (q (q (ReplayFast.packedGroup 6 0x1cca017c6610046041c03284f500221ae443e889b05260b7446b8521024a13646c8840d028e22d4342831917560cac3e740118046041c35c8023020e019427a865d0cbe04a402b848f02d2198443e88d711b200441b181c30d3a07e4020833f078e234406a82df07361a1414a86e90f0d00460b488d90cbe235c330887d0046041c03284f50cba04a402b821507ee18b407b80d30992061c22085d9009a167410685a10412014c28484d70a82023c0f885ed005e07cc03d80110d3203d422940538046041c03284f50cba197c094866110fa235c31680f701a605a446c81870bb201342d0821500ae1324220820d0b3a0f34068886d03ae11343f388cd091e19ac4c581a104fe080c020832f08ba2bac392872d1366012c54e87090daa02f44f58415072e0e841f483bb17ea1f5c350818f0cb6023c14b809100a5015e32f818502461984011810700ca13d432e812900b20d8c34e81f900ad01660c2812302d21984011810700ca13d432e81870bb206dc22085450a861474284821b008206f44b285d9036e04a4091866b0d7212ac43e88d910da117402687250b3a2a746118058830f05a4330865d03f2093c0c3421b80ca142401181070cba04a40c281690cc208540db844106c2080c35c88d9041a013443e420d8b3a168433b41b7825206dc4448935121616b402641b78252048c33586b910fa083446841858cc2008c03284f50cba18b402f8185043610320c2c1850a3a017c0b48661004619743168041036e07e41b1821b8cbe086c08341f98882198410a865d0cbe09542098646836f041c32e83c70cbe04a435c887d11ae236446880d5057a1e1a0c2c05f02d21984011810700ca13d432e862d0a8e15140db844100820f1c32f81290d7221f446b88d101ee16b41b1869d03f21e1a0b4c0650a4205a402f8115133d05a603284f50a4213643308023020e19ac32e8123024a10340ac8169096612e41508129030a0c3c202869d10fa23442ec820d90da045a0b4c06509ea148426c85470a8a120c10181690882011c2ca820d0d3a18ec1a241258246019427a852109b204942a3818b053d0496011810700ca13d432e865f02520104091866109720abc1b1869d00af259418786b900ae23444368124855f0a84194832f10f90a8625c81070252048c02b886d12ca1ae409288d0853f151c3f981bc80af015c43e427f989a1362138c4410c89093628a844100d2018c322858f045d0856330806509ea0854126827f0d390936011810700ca13d432e865f025209340918215061e144c43e88d710da0494468844104e109fe31e82718a92142444e424d8cbe017c01181070cba18b409486b910fa235c07b828c843704a435c887d01ee235a10ac06509ea22740c5819109b101960118107053e197c0324143884e0c52032c66100c9020621d8865121d0196011810712ca197401181070d7221f404084b50d3a0c3c47d843b025208543168515075e191c0a181d701ee09fc44e85ad01a621b446880d108f21cb439586d50e3e01944f588d9078a12e4292848280cb0e5c2b380650841020601181070cba085404089650d72234409485ad0a3618b4330821b09510846253898f13e6084210ac65d0cc2085210ec1d906b5085601181070c5a09342f8865f0252168410e824d0be215ac10a42558ad6093e011810702521684316821c849b08542208023020e23ec2ff85c104e108764b2821b820e04a435c814310f908560118107042a197c4b242158046041c10d88fb0bfe370435c82150251086e01181071b8217c432f812912ca1ae410ac8d10446008c08384a70736155c335862d0286070c02080d503f21a7426d84650ece1db44c789a30dfa26743dc8b8504aa15ec33e81d302460b7410a83bd067507e606a84a707360c3c19f80ab116a1a141ab829500be1ba419d41c3897e10320aec155097622820a1c1070cd603dc0eb80d310da01da094c6b911b903fe0eb8b6f0526034415789af025102ae06a82dd132a260455f408381962f22040c44108260a8203bc4ab100e034449740718cbe2cc2026c1d70cde127c1748531008b205c48f834c80470134038865f0046140432e843b121e02042ae80ff0322112c33085050c26047c0aa808f0c8e04040228d650b3a095c05585570ee61a7c03b87e711ae21f446c857b10c2094a03bc24f05d60a02011c07700e2197c02682f90c5a2ce400a800b002611bc38983930ffe0e54041851d0a0a148c677865d1a4e057466e80230285057622080ff18c9050e038894681ff18840e186428107020426d83a705f201dc32f8713001600540098395167211bc02686a50a5e120c310855f048a093466e4081809a160a03bc04d00ed01c602682f90bfe01c42b18b390a0e160a038c07105ce1984142407180e219b407f80810b420d8c2ff85d9009a0be404181d70cfa1ee44f9814302ba0054005801319ba197c3d787a682bb141c32f82ff0f5e17220a1c2f906260054005801308de0e5403440ff8bfe013417c80ff0286197c0c084f512ee005400580130a5d050e282850719de125432f871281ff17fc17c80ff0a0a141c677849b19b903fe17c865f1662017c2e4849b094e25dc04b8934810701c42ec808100e7168403940818bfe17e402682f91a4e01de28384f50b0501ce3368c1280e317fc17c83a70a0e) (ReplayFast.packedGroup 6 0x5460a8804082af055c02040898d3e0222121c69f06e1041e352810684831aa408342258d4e041a10fc6ab020d086e2918106842b1644083420d86ce041a105c369020d081e1b5810684070db408341ff8a5a041a0fcc593020d07ce310810683bb1864083411f823e041a0e5c365020d04ae052812a8073055401c401f8042007a03bc0a500ed033615b80cc835719d412141a58cea094a0d1c3350b8506862538338831719d424e4117814a045a0c4c6750501061e28a882082ff12c43724005892e00120bec29b03f101ae33c806a828b0bc40a2417b898a09120bcc2e9116505ce17684ec82d719bc454416789261de20a7c0d50ac904e61748710814f07c405340eb852203aa027c2f3009d04ce2de85b4812b13141fd404380860252093c515040d03ee00b821e81eb0a341a940f3852220fa074c56101e902a617580a880e312c403840e1813e0df205fc18511ad02b61cb85fb11c102a6171889a814f21f416e833a8147238c46c88dd11a211346e0849507360ef40bf83d70ea21a3c600404d90fa013446c40a180220d0a04bc6970011015e1018040802f00840c28663002d009e2838106802f00840c286bf0d8a005c3638011004e123c258849f122e025c289402780ea1b1400b86c70022015c0208021030a130435f82e5014a009c4bf87b9038a19f435c89170b3a041c220898914d2080a013c0750d8a005c36380110d7e0b940528027038a19f435c89170b3a16840d08106804f01bc05082e500ea261432b84e301761b1400b86c70022015c0208021030a13040eb86bf014a1ee44f98027129612cc23a83970ae207fc2d68251122d009e3dc89f300de02841728075130a195c36280170d8e004435f82fd119203c4458880903ae008405286b9020e0d943028ae70b42184c1408026814301d436386bf0a26028c02b80410042061426080a711920cf40e580a1042a143c3e2848b030e080a053c6bf0a26028c02b804100420614172806f014a0a545dc80a7122e0d7c0e281db03a61f0c4d980bf015224a41e184f08153202448086cf0e2a029448b81c50f6e155c0238167129606240ee40a78982108c22081811312148c2838203050e0f0c1f940a38042197c0c240758d7e1b14363895d0022256a02bc05700ea1b140be895a80eb01d402bc1a5019200840c282e500de029435f86c50d8e1ae400b81070022029c271897f0f72071448b8423012e127c051867d015222c411280571139029e36386c5002e004435c81070d7e06940648021030a0b9403780a5014e0a3405487b70f86268c4d986e7132a006c09388b101f22b9c67e8613044a04ba054c1c50cfa245c2d08462814f123c258849f00e2025e35f894b177214143a28181101613cc48e40758d7e2572037c07500de025a050c1cb090a038407983fc812f197c0c28021054901be03a832500820c44191830f05460284042806f014e025c120838f09ba097a04bc51300ea0a8c1918311064a010405080a7064e025c27c80e903e5025e192804100ea025c36384be812f0614151832306220c9402080750142029c29c81b500de32640e5830f014a07cc206820d017603940f886c7002e0fd41c98395012e16a434e8ae30a5e113422d839b085e018c46d40a7836a01bc0428087061e029c60f83b302f2039406c841916fa1b1c00886b9020e151c35286a9027204cc201820b06dd028603a8311064a0104050830f0646029c60f840d1879029e1c786c7097e1a72050c32500820c8c18780a102a6023c0c3851281430c94020807519ee21c42894075864a01041938323061e0c740e580a11692029c0548075084a1b1c13940758396055c0a987c5011e01d411d825a8153072c5a4806f00ba0ecc0da828b02e602b40ac840f1239029e18e832500820c9c19181cb061e0fe42008241083a0f4c0a980a681430c940208323063a072c193830f0816115c10a814f0f8a01d4050850b048202a4046808502a6298c184817310e20dda054c323063a0c9c2058457064a0284285824100820c3c0e58215029e029e3e2807504b50286191832500820c740e58327061e102c10a814f0f8a01d4245817b0316086c05080a9014e096c0e58215029e1f1403a81ab04820c0c48e80fb02d6068a10dc1cb081608540a787c500ea05ec245818b086e023a10ac0f301c21f1207dc445099a03ea107c43b13c900fe6e98dbd18b60aaa01ec03d007e253c3f041f3868e061c1d981f2841b0d1c32e88c30396061c32e88c304ae14e40f9878501ca0eca0fcc3510581079e04284dd03cd056e181815b00da096a0f3c06d03ce098a0f9c08f10e21bc20f8c2e70509070e107825c82d300440b441b7867a01020d0c605088215341d34187847629220c2c6bf127e05a40bec6c7002105a63628342824b141408341199922010207fc17d008103de2ca8279079103d62fa8c8b12cd034e27e8040817b09cc020407b8022245a038c0710f3d01963e1857f0f71016620588e280af148c1b686aa80a70d24552402f8a1226f2011c5ad0705004632f801100ca13d432e8023020e1984335862d02521ae443e88d711360b7401780f706c6070c34e81f900820c3c4688d750b5a129c484402f8022008c083865d0cc21ae444d88d710fa1f9c094821501a60bd401788d90206046446881f90b820d8c0eb80ff17f2)) (q (ReplayFast.packedGroup 6 0x1aec5de4237823e0982116c4b3024a121a0adc66110fa056c46e81d7067e08b20adc02709ea056c18084d882b7082c106808f004e13d400884010d3a092406c84d9096e056a119c6bd0d5e1104105828a831f1aec35788e1023e05e6209896a82bf123c24a8547024a23620a5c1cb0449051e1ae82a908e9046e0db823f09be056418540e5861e26e412d824f05fa22d2063c245018d036608383590481031e0698b3881230f1462983bb078a32a446c408b8a3a04946d188d8806716740048091091e048c46687e70866111c29e88e1005e03fc02088e3061e093c0a3865d0cc222d446e815f10fa022c1cd81d70bc623fc2a78239054e0d3c3c880c70e761d5401983df046e2cb2051c0e501b21ec204ec84f0137081c04740998406090201bc5470fe606c4047402f8d161aec35786bd11c2027405f8099020e09040f981dd023e00dc023809b086610ec2238b39011e0664017848d0a2e1994051409b813a02fc01b88d1094e1abc35d88e10132041c08f81f30c261af4345809b103205540cb85490976136c28b88d90cca11341de88dd04960e6c601409b8d5e1aec4708099020e047c01b804703ba07cc12086bd023623642468199011e026c0dc811d850e15241298b388137024435786bb11c20264083811f006e23442d3809d017e129c3368241069e184c35e88cd09de032c0bc887d0cca23741cd855708ca1d9c3b6898f0e72268c37e899d0f721624506856d157e07d40e685d90d2217a42f385dd05ae02a41ec89e10396012c04d88b507be097421a82330ec200cc0a587568237048c01b88d10d5e1aec4708099020e047c0f986130482027405f86bd0d1611dc1de84c90a8a065c28b818f0cca023c46e81b90236092a01bc6af0d76238404c8107023e07740f98241013a02fc35e868b088205ec40c84ab04d2023c1428b39050e13bc07980610bb200dc46c8101089a1fc41cb857711ba16842ab8be8806f170422084b9090e15141f785170aee1bcc003803711be0472143c1b904a21522142c6af0d7a027405f809904821aec4708107023e11040f9817b1032085c134c34f0406082c0c7889b116a065c14d8683097209a446c42178b821104047889d050a018410782f681331aec47086bd0d5e009c10d8099167210ec10b82870517047c13f4287842e1af435d88e10d5e009c04c8b390876086c13f86bd0d5e04940808217004e026459c821b0d7623840f9808f050b22742e0820f0fe1085e35e86bb11c21abc0138099167210ec04e80bf024a236422684950436147446882850aa60ef43ba877713e61d4c44e82870c26092c46e85bd042d0a1e64f86430b7a176414342858d7a1abc09283c70d7623840b5c11f04bd026604e80bf0d7a1abc09286bb11c207740b5828511a20f1c12f81dd024a23642268495043614742a9877513e6227414586430a7e0262145c5d90bde0a1e3d788dc850b1abc35d88e103ba1af410d844104fd05ae35d88e10d5e077404e80bf0d7a049446c821b0a3a1a2c26d85170a4e199446e816b11a209fe44e8c1484e722742f2416b889a12541e6839b078e117c3b38a9d02d6097e28a8234813b1aec47086bd0d5e199c331887d11ba097c0a1821b013a22742388467055213fc29383331672077411286430c8a17641c085c10a2a075c313827311a2226c0bf81451031050e12f866311ba199c43e81070c2607cc0ee811f1672155c27f880b0286108c259881905d223440c488d884bf198c46e866710fa13cc0138275020e108c21384b30c26047c468881905d209fc46c41ad83e6089204ec6bd0d5e049446c821b04be198c46e866710fa1aec470889d035a1c7404e88d1084e06f429f881905d21554140c613023e09fe2ab8188835b1af4357821b0d76238444e8125004e097c33188dd0cce21f413f8b3906f606b40de8d0c84ff176433188dd0cce21f435d88e10d7a1abc2e88381044a0cc40eb81bd04e6023c075844711a2150c0bf8155103109ce33188dd0cce21f435d88e10d5e16dc1038627113506b62ec825f0cc62374333887d0d76238435e86af06f60cc40eb8273044a327c2ce85c10a2a06b446886270af6226c103814284e707cc08f814310320ba414e8072813b086c0138099167210ec48784210c860274131c1f3011d097e33188dd0cce21f435d88e10d7a1abc234846d04e609d4013821b01322ce41d682630662075c2f4825e84eb041c3f982410a8e07cc4cd409983ba175c1128275011e111c04c854284e71abc35e86bb11c211b4234827f082e11cc33188dd0cce21f40c888d104e60ed213fc1070c661512139c6bb11c21af43578027024a002c46c85d10702126c112833112be0bbc40c889b040e05120c8c441131217042a28191004e227458883a884c72374470856b13c223441da820f0876202c28a8643024a155c30981f311b2050c1ea818884bf097c46884410e3a26242a282890895097e46e83cd02fe0ed440c843b1016050c10d81f30f9906f6198848f0846109c468895f103105d608f863e82c7058c0de404182ea010212dc347008106c60d88040837306e40204255897e0102129c5030081094627b8040835f06bc020416d82da0102072c0e5008106d60da8040849f0d0402040d981b20102073c0e700810916288804082b30564020416f82de01020a9c1530081) (ReplayFast.packedGroup 6 0x22426d81350cd605e448b80490b5a129c1cd867d0f72263c4f9845f08ca113c228821d08b104d60088129127e022426d8179122e16b4253839b002b0054009894a8253004427f84f3123a146c0b680b5802202c2044c01100160224058c6b911c50226357800a80a300840c2400b8022002c02881f30112134c279817b0426014404484f3002204d428b408980a204d431a85d10c62002c220841b002224742f2888708461314389846f06e901460058441025209fa012c2070449002e00585ef08360094008891d001617bc20d80b4804b07ac0058299011200443168135023e014401285ef0836066c27980be80a3245c074889504a20cbc0284025826a004422b86bf0a2d002e044841b0bb2136c008800b009200944888939094e02c42e88135023e349c4478abf04a2053c3dc40b1804a002c49c89110162129c0448013128a19bc33e87b7153a05b46d1851d020d01d603a88dc816337040b64025804a37040fe40258022002c20d821908022dac1c085c50112070409b813f00262434337867d0f721b443e087b709b6242c00a878b0bb2012401289b70af1009654e839f004a004c486844d0fde239c0e881070a3a11ec05889250dae1a04268870d0d2a060c18f814c8433070420d813f03d6337209fc00b0382242c00884db0bb20224024813511061afc1ba41378836242c24a8137121a004c31885d10c6a18cc0f9813e8383004426d85d90112002c02481c1094e02fa0e0c0890bb2136c082867d0f7207041cd80be83831b444f985d909b60f8c2b6857505fe193c0eb86950a760ccc12841058c92192c05282ff07362fa2024c91712ba24fc2d684a707360f8c3dc867d0c92192c5f440158cde11344ec867c80270494083400b855213cc044841b0bb2136c08283810786349c133800b002a004c66e81ed07121e8c2d6866f093619f43db87b9153a27cc36881c10d2a193c328867f0d0215b402481fd823e05b20e0c32d16710416008810512ba1afc46e41058022106c1c385d1020a07040b6804703da23620e0c2a90022106c1c385c50ba20704082816d066a004420d83870112136c6e081fd0aa223420fec5570b8a17643db87b9153a27cc368856d07161a54328868111a20126337849b077a0e64024859a838302242ec80110c5a2024480891702da011c2ab866d03da252c24d82770aa20ef40c4807303821edc136861503b22a743d28717134207f422a896c820b004420d83870ba2171404485d90c5a1afc4048901122e05b402385570cda07b44a5849b04ee154400083bd031201cc0e087b7073a0e641368615153a248c3d2847d0e2e268408281fc83db049411e405189b613cc128893f01aa01420cdc6630e2504de59884a7103d04d609a82f3026d04fe0aa819a826f174420d801101ba13cc09f8058826b106c2e8801103da199c1428299026a04dc00886330c6a174431880890836176430d86b903e6047c0aa866d03361afc4ae83c30b42134c33e817b0f7229ac48b419b891e129c0cb84d30bca337209bc0110ba2022420d85d909b6037426984f304a2186c12b82131032238c357811f048219b42d081cb100e22d43dc83210d0631ca09ac2990c6a174431880890836004409a813703ea0374279861b0ade095c338819b04271afc205419b8c26206447186af023e155c2d088c10b1104d631a85d10c62106c008813504f604da09ac6350ba218c420d8011026a04de0f28228826b07d40aa82990c661744318841b002207941d1840700ba023c09b82b502ba0cdc5b981350852066c4774135802218cc30980890836065c247813504ba0d3c121811f1b8219f43db86f5134616242ab8ca7115504de07780e7026e09ac5b540898022022409f819e83db19941c341e583da0e1c0f241eb89a6041a0f0c19f0d7e306446e846111a1067e5c188e282df07c458e40a981522064170881482db145408382250a4e067429a415188620912094c21b020d02260088089025204fe35f802e8253366c47141118a2a082411440dd88de2ce2044c2d708360044088808901ba04a40f281e103d607b41c3838d07fe2dac06d810d087204fa044c1110112004433381f111c6038c0a286af040d04a608880890836136c00880bf01ba04a428685690c2e025c1c3412980121254337847705ae0044080806900aa0ef41e882070252051428e83dc82230224004847705ae106c26d8011091e10a421384c5017e03741e3844d0f0e015408883d10253081c101808f113a01741188631020d044605f81cd03ca07b43df83870252174408340dd83e2145a044c08900220f44120408985ae022444e841b09a6149c214811101ba213a088c381078602d635f8b38807700ec67c4089801219bc16b84db011a06cc08882cd0e0e0dcc4fc8055077a126c04482a9017e02d40cf851d08522fbc05d8144816b0b5c0b7816d02a204ec02d82130f620ad40f84089822206cc20d8011011210a42138249033d022616b811113f21c1c16681b3011a106c0088145187e15cc1108219016a02240cf40b589aa02d45b587b101de07c2044c08d0a4e086c32285d101110a160088269805e238a12ec197033e109c0b7824989aa2daa122c267046902e60cd80b8847f16542c78b27011d00ae1f2802b07d904c635b801081c7301c10082f101c6282c09883d911c2)))) (q (q (q (ReplayFast.packedGroup 6 0x3a024c0bf11a21aec470800d113601d401785e9009223641e3816b02ce0ae44d240878a2a047c3ed8c9f16710126006889b05ba21f40738439017e234435d88e1094e01d42d6802f0d160b5c09284bb1142151c0d684db058e0782006c0bf049200bc03a800d0012125402488e30022021c1a185a90cfa1f0c4d9845d0445012605f800d001212541788249005e01d405b84c500c601241f586bb10fa23846b5817b1a9a2312024c3cd009202fa05bc49508ee01d43f388d1078e16b435d867d11c20694140803584120982006c89b017e09240178075119a1f9c01a88e300220d0c2f185a9010e02dc468800d044501fe0928013048209f4465836f03320dca006c32f08ba30ac0068725092a122437a807f11b102de05b87b9131e27cc062408780220d0c017807502be075c1114035849200bc46687e700ea1a2c01a84ef0252234435d84c500c623842e0844102f617ec13f889d041e07741c3871c806b00d44688049847a0c5c43e403580ea17a412487e70b5a1aec1cd84a70126238433e81cd03ae07643db87b90f82274c37a898f13e60f8c3aa81a117761ebc2b684eb0a2a0e443cc81f503bd00be01788e3006a00e632f80be806b00bc471866110fa00e40b7886d02260b5c03a804911a200d412080950406026a01ac02f11c6198443e803910da01d416b816f0226012446884c501c6035424a80a5043600d404e81bb085500d628e8063098a136c294852717de25c41dd803507cd0126330887d01c6035461782db0ece082454e8cb30092041c12081f90406023c02e83b906aa1ec2024c495089a198443e80a50a3a11ec07c82d2807300bc471865f005e238c330887d014a01d400883430b5223343f380bf00722064255867d0f6e1f0c3dc86f5134626cc4c7804900360cfc125856f052603fc09588d911a2049425c82411226121a024c66110fa034425580a500220d0c2d4825b04aa1a742ec846b071e045c650802709b2036446881cd020e09040ac8195091207e430984dd011e17b4097836e807300bc471866110fa029403a8011068616a407180d50092226c19d844d092a116c33e839b11a213140318039036630fa01cc2f1013a021c01c4049805e238c330887d01c6029403a8011068616a407f88d9024a12ec009824101fa184c13e8563042a155c02488d1012a023c077820b07761f942c38b95078101261e6804881ff00bc471866110fa0354052807500220d0c2d48495186219f426d87c3136628146ba83c1061e1f9434e815b08d6009c12040e38022096c12a84390d3a11ac1c7802709b2036408382410a8e15240ac819503f21314070836f01fe08240b8408d81c60514043808d0139093e2ce85a10b5a047c13888d0840b05140cdc2050335050e09281428497052c1d881eb0396100c3eb8241060e049462642498cde19c419d4245841208da121c11f095108f621c80e705e625c211dc5cf0c29053e00881dd03e60a040aa8917029e262211ac14b0462212c3f242318022004c4a5849b122e11040bd82298aaa002e00583c3004e1512110c107048202540fc821d8406023a0c2c14b03960614186417f83e605fa007c5e90736003c2d540b9824a08b4259880b0432037427980b90a8e1fcc0b1421983ba004a0bdc08d02f503f609280130a8e03f4120405f80be20ba109c817123d05fe103821e827f150c2a38447043606b404740718546206446880710af605fc03987b7063a047c37a82250296004c1a7889b04b204fa0e8c0a501a212ac0298807123e1ee440b869315e9057e330887d087209540af80750bc602942678093063223440e888b4802b136c00a407d884e051c1ae82a9087226244878547010635cc1da821b004e06dc03e804082a713a408a843c816b02d40a9808e842309f4105808e835b08340d64191832217ea0bdc21b02f5045608a822c8317072c0d482cf01f207d40c541fd87c2152a0f5c1cb076d020e154842706ba020a0e8c255049e1a7421c8011098a151c2a1821b0822110c1c2808f041a174a03fc4b9024a01fa0e0c0d10381014e0528052838300145e441a983960b420cdc207059d061620482ce82a7082c0a940b5841a02d20a9c1b702a60c1a098c13111c5044e053886c81b7044c06d88e2822719bc33880091161036e35c82f30d8e036c5dc40ef8976086c08940db81de24fc07380bb0546036c44e8289043606cc0bd89170352129c480880902520e6c2d684db08b6151c22684bb1295036e06d8da901de24fc07380bb120220243af8665122e25742538129073616b427086e10cfa116c3dc8451131e08740d04183824a07b410f83bb0c26092c08f41798d760d0a0b6c0890c15053e27982fa829b2484464413f91b2005c4454137846a004c1e34135823e089205ac23b060902c636288e28107051c6b980fe8093011c241402b8022115c01584c500b100ae008845701060fe42008b6b088201242b085c10056040400888e300b21ae421c8125032d020e22b8441009200442d0866d0ac2022426d80bd016a02c433e87b70f72268c4c781350c26092c1dd80830b8200aa041c4c5097220bc041894a80572d540154135811211046ca40b1888200442558495105e252c092817b03e6190c137821e8093004402480b1023d04a62d684a70422277a024c011025224fc2b089011012) (ReplayFast.packedGroup 6 0x1b141a1844103e609fa026c94b079a0e6c1e380010d8a0d0c140825e808322c40fb83f10d8a0bbc1648343122e168402440378d7e0012013c4410081008608f8148801f001405f8021004e01d4002800f0d7e12ec09286c50686002c009803703e6047c047804701dd00de0dd8936801f003c01740338c2604ba017c0bf0042009e35f805e801f02fc01382f100121afc3628343051a002c48b800f03e2066c0aa802f011e0174223899702120d5403687c4801f16b424a866f001d00be10d8098804f2dcc35f819f129612543628343004e002e14684c50882002c38e4027922e16b4007c67d092a0a040d584a908620f0a006c1b701690016007865f001e009c00688e3000a02e40bc4005801e003440c88d9093e0254017802711c60cd403a85e9001e0014006881903ae06f4436895f0d7614c403988d111c216741278617088205d41448387011a0202007c027000a003440c802f00ea02fc00788e300220d0c2d48033024a09040e584a0806701d4017800d000a009c05f800f11c600441a185a90bc62064330804c801f206425583eb10fa0bb435d88e10066049403f889d049e003c46884b911be365c6a64033903223640768683116a061462681a8804f009c32f8027001a206401982e9012900ce4718027055200140198125096600dc103821f03e605e2019c075005e009c006881911b2127c1bc88e1012a238c2f482a903ae01c4039808a804f003440c802f00ea02fc255802700220d0c33085e30b5221f405281d710da084a013c00506f2238401982d7004e049410c819b00ae01fc0478447023901fe1018728804f003440c803305d221f416b80bf06f2238403a802f11c617a400288d900fe1704220809b004e227413f88df0e3a07740f9811f042e0792019c37911c2238c002800d103200bc03a8087024a00cc46885c1088212e404d8544806704942f480bf09561f9c2d68033027219b4082887d04121cc43e9811f09b609842408207006d021e05f837911c2238c002800d005e236433780b70b82110404d8027113a09fc38e81dd03e6047c10b8386804f06c410d898a800b001432f8087000a0034054889b103201d447186bb11c202e401384230b82110404689890a8a086c0b18061032203ca046c02f09fe13cc0494087800a197c002800d0152226c017807506f223840468094804f2364081849f0ce223441e381c505021edc37a8a9d004e087c1a78979057e0ef40fa8260804f147410d802708fe22741de8086811b238c2f482a903ae189c038808b823e262422081b104fd001644d8671001a02a440c802f00ea02fc0028011068616a440387c31366088c01dc1d70efd001603a802f001a2064054889b0ce202fc01d88d10956238c2f4800501961b6435d87750f72238440385c1088216840c78091023e0e343ed818707d2105c59c400580ea00bc00688190152226c33880bf0076234425587e7011a022c43e88d903ae0a4c0e080d10e7a1a34226800503a21c9420a8768811b198403a802f001a2064054889b0ce202fc01d88d111c6022c46c86bb11c21704220808d0136262c0d881b904c609fa04dc02f04a2094c049c16d1672077431f408d8ce2147410d87cb113a2a7412788ba8117049425c86bb11c2170422081970a8a06c4128827280771f9c1cd81c50f7227cc01988e3002219841a1816110f900ce0e287b913e6263c1cd85ad095617a45dd809303420f8c2b681d9018100360068427011a00340178075006600ec04580958cce21f2045c89b0cbe238c35d862711c205ec44e824c80f316a41a1403b806601d401d85a90b420d0c024c441023e01060bd827e807701d416b89d3005e0034019803b08ee010444d829312b21cac4ce8063084e2ef42f486bb015a0502020c063084e0aa421c835d028e130c09e83a50242010403c809f0a8500ee019889b001a00bc03a88d9024a07b401d8427055210e40fe81468067226c006802f00ea23442d680330936022c615804910f9022e46880750872020c187866705de21f2019c03311b100ee01d80498cce003201dc8d9045a03e4092887d02260a4c4ac87250dea1fd41a782408067003432f814302f2238a006c04911c6088c05f809500121254226803300ea01244718011068616a401785e3001a0b5c12481d701160cbc06a809b00760884120826503961f9201dc009098a147410d847b01f20dcc01d820702a9026e3bd81930ee9022e04a803300c6131402488e304aa10e42a18c3f08860272019c0750092238c0088343005e003416b80bf11a2025400480330446075c0bb4033801202fc468839b00220d0c2d4824904aa10e4330887d03ae058411c87890176035c54e89a30116041c12085470a92184c101820701c204bc04780331981022e004844d094e092428e808b08f6082407c8cb3141604ec02d87b0812b0124471800d11360b74111404980ea00bc2f4868b001a0b5c05f80490012125403f84c500c602541f5887d1ad61aec6a688e102f6237a04ac063098a10e411e8971187e145c05185430eb6110c04d407f892a113423b807511a20f1c2d686bb0736238429b856d0f1213ec1224049801a0b5c024807f0d7623842208069020205ec11f827e80ff049404a807f024a004c1088240809302fc017807511a216b42538049001f13bc19a81a30ca2)) (q (ReplayFast.packedGroup 6 0x23640088342809f013c026c0490099013e00580590d760d0c1198134809b0d0c35d80b08097002c35e8058808b003c6854043872e006a009c0130685000607480008083025c000403b83d2000201cc133000100de0218000806b0f3c00040338dbe0002017c4e5000100b62ea8000805703d4000402986fe0002013c42d000100960f18000804707bc00040218756000200dc57d0001005614c8000802716f4000400f8cba0002006c6650001002e3318000800b028444a400380f62452000c0030d6a0002001c0010d5e0d0c00086b90261000600086c3005601d4001800500162344006800f10fa019c000400f903221b406484bd0af500361a180010056002c46884ad00ea16b400280030d7a238c00681350a2a047c083819d113a008464f844900ba1f7c44d8c2b0445003601c802b0492002c46888cd0fce0014001800100ea139c094866105ae21f405380d505b605ba005c0010d8601d40158005000600041a1800d1032003c009800b1a0e0d0c08f813501d6041c1a7819d0a3a023c103820d04f2226c45a85990cbe0a6c46c8735017d004e08f8819095e21f40eb82e9065e1634025813501d6041c0ce808f040e0bd4093400f80560004683802b00ea000c00287e7079a003440c8001095e088c33685a103ae0ba4197867d00a60192006c02b0002341c330802b0002341c1a1800d023e04d40758107033a18ba006c343005621f40318003001a0b5c089816f08ee0404017822503e600a4042884e801b00ac03a85a1000a000c43e832f03ae09241e687e70002003419d84991a8a019433e400d80ea0004001802b10fa00142d08c2b094600e2005c2d70152066c0054005804e00ac1118001001e00ac40c84af004e000c03a80a503ae0ba400688e1000a178c02284ce801b00e440c82e903ae12bc3f380b311a2003444d8013023e04d407580250439004e17485a100e6176403b400d90320ba40eb87e70166234406884af00760034252811f00262364083861d0029003e0138661004e197c01580011a0202fc03a8003005621f40eb80270002003c44d833b05e211dc00d88d1078e131c613824480370bc4015800300c6006c0518023020200bc11281f3005a25f4014402f8006080c1038028804704d4101874a8037080463688d4801f128c0eb82490fce0b7405988d10b82003408f813501be03ac08388d90a3a0674047820d01ee10fc45a400d85ba075c2d08073175e176418783190d3a03cc45a80c7035a0774047820b0449002e0b987d300c20872001c0010d8e009c0008075001e0d0c330836310fa090c05285a10016206443684af038e1edc3e189a313661b9c001889b001a006c40181cb029603e4309812f05a9003640c85a1014a21b40e387b913e6263c25788cd0fce096c006865f0d3a22d405f84db01f6031c14a891f005e2e7c4f18b450215000e0008075004e003c005881906860d8c12185a10cc221f4052886d038e1f0c37389b30f6e1bd425789e1056e0a4c17a800301ca069c064801b025a2bec02581cd019a089a005c3430cc221f41b189e10046226c19d8477001600e417882430b42029424880d50ece0b6c4d188d100c617040678033045d002e1b1825b0d3a031c069800a80470d0c1b182430cc221f44f082b7000600e416e85a1014a128c27380d50cfa279c393892f0f6e0e6c187831b039a1bd446888b500c61704066822a80070d8c12d869d018e0774001400f8d860002006c25b0236072c00781eb001a0c1c235802301b900be1d081db140500b60da81af011d009e013802b8d8e0002013cd070001008e0ab81e707e900560ff80dc8027047c2098cda8023047c158400f83960462001c225020e0674001400b83ba089408382030a65001603c8074800300140b480050016005c00080370cce2252005c0050ab600040028075002607c40a9800f0506002c362834300221afc4588009029e052c3f282fd12fe1ee4011801480170014009800f050601bc000815303e2109c03a8037120222c41788009022a009c3628343051a002c0a78917078e08c40a585ad0a6e1f9433e82350f6e1f0c0e681d303b6268c4d98111161a0a3c0c480c302c9009e178842706ba0812009c6670001003e00282e1056e000403a800f03ee1b14078829306861c9437a89a30d7e0104009894b0936053c00ac027122d004e338822d1326060a008c001084e10e41548989027e0d2c041400f8002109c0028075006e225400786c50686002c00881ed0026011c08f4011922e16b440489010d8a0d0c149806f05c219c415b894b078e126c140867d175e1edc3e181d303b61bd439c89b3055a030c36e87ab002223240a6817d03ea08dc2ab81fb0312185411d8b2e80230894106820b011e111c114400f800a000403e8bb88003000400883430d8a0012000c005005e003c05f800500ea000423b81250976002401b819f002a245c5dc802b0301005623b8009033e12ec09285ad0736129c02082f301b60574362834303e6005413a400180ea001401b894b009a0bc4016819b02aa000448b84c500c6013c6b58c3f0f8a23545dc4001879a0e6c1e380010f0e2ee2016c2f1129600b40f886c503ae0d0c01a891700c601a40bd81010e9500d61e68a1505020f1c01a404d929612540cf804105e6036c0268917098a018c4b8818d02aa) (ReplayFast.packedGroup 4 0x147c37584cb002e0004021401d800a05ec010889d01121c7200cc011009e004c35c83cb068619b400e802f0d7e000c48088b10f8a169c2538abf01560a4c00c8023175e1edc3e187c1039e2a744d98755007e36f43c18b1f0dd600c44a583bd002e007c1cb84cb005a006a018c005087212ec0928219017a151a017c011009e00f43f786f51819007600284c500c6007444c4021800a004422084c500d215140928100803b001402d84c5004217ea00ac343002a0014009828d004e0bc401c83bf07250056007800b06860054009828d004e342c00e802b839200aa00ec005002200ec02d8031038608aa00bc01707b6323c0ea801d0565005e0918005801a00bc35f8045005e017c00b86c5000900be0078268803f00d45fa4011801e0044017801e806b193459e402f8082018c01a401f801601641e8804b003d00a60b782468023003c008401f803e05e2008c00d0021007e08f8515009a1104014803702a100461e881f7003e01140088051005e002c026804900b101460588342802301140b780110d7e226a008c02f0526013c16c86bf0d760d0c026801111b1013e00580be803f0114017801f07a2013c471804d1771013e0bc804d823e04da00fc04507a207dc0b7804f009a0c7400580bf0ade0164161805101a21f9c45a801f0d76))) (q (q (ReplayFast.packedGroup 3 0x1ae4004c0050022013c336800905e2007424a841f00aa19f43db87c3031626cc35f8b0d119100660078343002a0064008804f000a1b1c35c81f10cda00241788039003a113424a841f00aa19f42cd83bd0f6e147454e817f167a055407c813b00b61fea00cc01506860064002801305e200e43d8805b00660a2444e815512f9006600288e3002a0d0c00982f100721ac43d88033113a0a44101884e802b005401481f704d21b1c02780110d720f2c1a18013003206fc012801d005e1afc48088b100060a4c2d384a7157e02ac5d787b70f861f0401881d50dea2a744d98755129600fc6de844d077a01ac2a98783163e) (ReplayFast.packedGroup 2 0x1ae405783430cda004c00e80470d7e00bc00c89011162000c4a582930b4e129c55f83bd154e1edc3e187c1039a073c0ea8a9d13661d5458f86cf0dd61e0400b801f072e132c000801a800f09a43638015000e002c1a14019800a12ec087400b801600ac0134015801e006405d834304d207c4363801503ee)) (q (ReplayFast.packedGroup 1 0x1400a834304d207c43638001021a07dc35c804f000a002417880bb01aa066c168843904060b2c09d400184d21b1c0f88015000e0fc40fb8011009e) (ReplayFast.packedGroup 0 0x680010d8a003c1bc8001801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479660 : (runProg 6 (evenMask 217) (s2479660,get4 s2479660 0) p2479660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h58 h60 h64 h84 h96 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479660 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3928,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z945 84),(R u101 Z1901 101),Z2794⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4021,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1184,Z2205,(R u57 Z3111 57)⟩,⟨⟨Z500,Z4099,Z500,Z500⟩,Z1476,Z2367,Z3424⟩,⟨(R u7 Z713 7),(R u64 Z1619 64),Z2597,Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3949,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1006 84),Z1957,Z2841⟩,⟨⟨(R u71 Z365 71),Z4039,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1253 57),Z2234,(R u64 Z3214 64)⟩,⟨⟨Z545,Z4118,Z545,Z545⟩,Z1510,Z2409,Z3534⟩,⟨Z758,Z1732,(R u60 Z2649 60),Z3813⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3968,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1058,Z2054,(R Z2907 u128 128)⟩,⟨⟨Z444,Z4058,Z444,Z444⟩,Z1363,Z2262,(R u64 Z3279 64)⟩,⟨⟨Z596,Z4139,Z596,Z596⟩,Z1536,Z2465,Z3614⟩,⟨(R u1 Z814 1),Z1788,(R u84 Z2692 84),Z3863⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4004,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1127,(R Z2140 u58 58),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z473,(R Z4075 u96 96),Z473,Z473⟩,(R u60 Z1401 60),Z2336,Z3331⟩,⟨⟨(R Z651 u69 69),Z4158,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1590,Z2541,Z3690⟩,⟨(R u84 Z892 84),Z1845,Z2765,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3935,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z952 84),(R u37 Z1911 37),Z2800⟩,⟨⟨(R u71 Z327 71),Z4025,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1215 84),(R (R Z2220 u105 105) u123 123),(R u57 Z3124 57)⟩,⟨⟨Z514,Z4104,Z514,Z514⟩,(R Z1497 u125 125),Z2371,Z3437⟩,⟨(R u7 Z725 7),Z1659,Z2616,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1018 84),(R u37 (R u7 Z1974 7) 37),Z2855⟩,⟨⟨(R u71 Z369 71),Z4043,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1305,Z2238,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z570,Z4124,Z570,Z570⟩,Z1514,Z2415,Z3566⟩,⟨Z775,Z1753,(R u60 Z2658 60),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3972,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1076,Z2059,(R u57 Z2920 57)⟩,⟨⟨Z452,Z4063,Z452,Z452⟩,Z1373,(R Z2273 u124 124),(R u64 Z3284 64)⟩,⟨⟨Z605,Z4143,Z605,Z605⟩,(R Z1547 u96 96),Z2479,Z3632⟩,⟨(R u65 Z849 65),Z1814,(R u37 Z2708 37),Z3874⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4008,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1139 7),(R u122 Z2157 122),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z479,Z4080,Z479,Z479⟩,(R u60 Z1410 60),Z2345,Z3341⟩,⟨⟨Z681,Z4164,Z681,Z681⟩,Z1595,Z2557,Z3708⟩,⟨(R u84 Z903 84),Z1867,Z2771,(R Z3910 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z997 84),(R u101 Z1934 101),Z2805⟩,⟨⟨Z334,Z4029,Z334,Z334⟩,(R u84 Z1227 84),Z2224,(R u64 Z3173 64)⟩,⟨⟨Z525,Z4108,Z525,Z525⟩,Z1501,Z2375,Z3469⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1678 1) 37),(R (R Z2641 u113 113) u123 123),Z3782⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3959,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1022 84),(R u101 (R u71 Z2000 71) 101),Z2886⟩,⟨⟨(R u1 Z389 1),Z4048,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1313 u58 58),(R u60 Z2243 60),(R u64 Z3267 64)⟩,⟨⟨Z574,Z4130,Z574,Z574⟩,Z1518,Z2427,Z3572⟩,⟨Z788,Z1759,Z2674,Z3835⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3976,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1103,(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨Z456,(R Z4067 u96 96),Z456,Z456⟩,(R (R Z1390 u89 89) u123 123),Z2299,Z3320⟩,⟨⟨Z626,Z4148,Z626,Z626⟩,Z1554,(R Z2485 u128 128),Z3653⟩,⟨Z871,Z1822,(R u101 Z2729 101),Z3895⟩⟩,⟨⟨⟨Z288,Z4012,Z288,Z288⟩,(R u71 Z1165 71),(R u122 Z2162 122),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z483,Z4087,Z483,Z483⟩,(R u84 Z1428 84),Z2353,Z3359⟩,⟨Z696,(R Z1601 u96 96),(R Z2565 u58 58),Z3715⟩,⟨Z907,(R u37 (R Z1888 u5 5) 37),Z2781,Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3945 u96 96),Z35,Z35⟩,(R u84 Z1002 84),(R u101 Z1938 101),Z2834⟩,⟨⟨(R u7 Z341 7),Z4034,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1245 57),(R u60 Z2229 60),(R u122 Z3202 122)⟩,⟨⟨Z535,Z4113,Z535,Z535⟩,Z1505,Z2380,Z3505⟩,⟨(R u71 Z748 71),Z1724,(R Z2645 u123 123),Z3789⟩⟩,⟨⟨⟨Z87,Z3964,Z87,Z87⟩,(R Z1046 u5 5),Z2049,Z2892⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4053,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1349,Z2254,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z588,Z4134,Z588,Z588⟩,Z1532,Z2435,Z3589⟩,⟨Z799,Z1763,(R u84 Z2683 84),Z3859⟩⟩,⟨⟨⟨Z180,Z4000,Z180,Z180⟩,Z1121,Z2126,(R u57 Z2928 57)⟩,⟨⟨Z467,(R Z4071 u96 96),Z467,Z467⟩,Z1395,(R (R Z2325 u105 105) u125 125),Z3324⟩,⟨⟨Z635,Z4153,Z635,Z635⟩,Z1564,(R u57 Z2493 57),Z3665⟩,⟨Z883,Z1840,Z2753,Z3901⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4017,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1172 71),Z2191,(R u57 Z3015 57)⟩,⟨⟨Z493,Z4092,Z493,Z493⟩,Z1468,Z2361,Z3384⟩,⟨Z702,(R u64 Z1610 64),Z2586,Z3722⟩,⟨Z932,(R u101 Z1892 101),Z2790,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3930,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z947 84),(R u101 (R Z1904 u69 69) 101),Z2795⟩,⟨⟨(R u71 Z319 71),Z4022,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1205 u20 20),(R (R Z2217 u105 105) u123 123),(R u57 Z3112 57)⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,Z1487,Z2368,Z3427⟩,⟨(R u7 Z716 7),(R u64 Z1622 64),Z2604,Z3753⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1009 84),(R u37 (R u7 Z1962 7) 37),Z2843⟩,⟨⟨(R u71 Z366 71),Z4040,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1288,(R u60 Z2235 60),Z3257⟩,⟨⟨Z546,Z4120,Z546,Z546⟩,Z1511,Z2411,Z3547⟩,⟨Z764,Z1734,Z2650,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3969,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1067,Z2055,(R Z2909 u128 128)⟩,⟨⟨Z446,Z4059,Z446,Z446⟩,Z1364,Z2264,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z597,Z4140,Z597,Z597⟩,Z1543,Z2466,Z3616⟩,⟨(R u1 Z823 1),Z1791,(R Z2694 u124 124),Z3864⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4005,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1128,(R Z2141 u58 58),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z476,(R Z4077 u96 96),Z476,Z476⟩,(R u60 Z1404 60),Z2340,Z3333⟩,⟨⟨Z652,Z4160,Z652,Z652⟩,Z1591,Z2544,Z3691⟩,⟨(R u84 Z894 84),Z1852,Z2766,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,(R u37 Z1913 37),Z2801⟩,⟨⟨(R u71 Z328 71),Z4026,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1220 84),(R Z2221 u123 123),Z3158⟩,⟨⟨Z515,Z4105,Z515,Z515⟩,(R (R Z1498 u89 89) u125 125),Z2372,Z3439⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1666 1) 37),Z2618,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3955,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1019 84),(R u101 (R u71 Z1988 71) 101),Z2858⟩,⟨⟨(R u71 Z370 71),Z4044,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1310 u58 58),(R u60 Z2239 60),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z571,Z4125,Z571,Z571⟩,Z1515,Z2418,Z3568⟩,⟨Z777,Z1754,Z2659,Z3825⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,Z1097,Z2060,(R u57 Z2921 57)⟩,⟨⟨Z453,Z4064,Z453,Z453⟩,Z1384,Z2276,Z3317⟩,⟨⟨Z609,Z4145,Z609,Z609⟩,(R Z1548 u96 96),(R Z2482 u128 128),Z3649⟩,⟨(R (R Z859 u89 89) u113 113),Z1817,(R u37 Z2710 37),Z3875⟩⟩,⟨⟨⟨Z284,Z4009,Z284,Z284⟩,(R u7 Z1146 7),(R u122 Z2159 122),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z480,Z4081,Z480,Z480⟩,(R u60 Z1413 60),Z2346,Z3351⟩,⟨⟨Z682,Z4167,Z682,Z682⟩,Z1597,Z2560,Z3710⟩,⟨(R u84 Z904 84),Z1868,Z2772,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z999 84),(R u101 Z1935 101),Z2806⟩,⟨⟨(R u7 Z335 7),Z4030,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1239 57),Z2225,Z3178⟩,⟨⟨Z526,Z4109,Z526,Z526⟩,Z1502,Z2376,Z3488⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1692 65) 101),(R (R Z2642 u113 113) u123 123),Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3961,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,Z2011,Z2888⟩,⟨⟨(R u65 Z415 65),Z4049,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1314 u58 58),Z2250,(R u64 Z3268 64)⟩,⟨⟨Z576,Z4131,Z576,Z576⟩,Z1519,Z2430,Z3574⟩,⟨Z791,Z1760,(R u84 Z2677 84),Z3841⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3978,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1107,(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨Z458,(R Z4068 u96 96),Z458,Z458⟩,(R (R Z1391 u89 89) u123 123),(R u101 Z2304 101),Z3321⟩,⟨⟨Z628,Z4149,Z628,Z628⟩,Z1555,(R Z2486 u128 128),Z3656⟩,⟨Z873,Z1828,(R u101 Z2736 101),Z3896⟩⟩,⟨⟨⟨Z289,Z4013,Z289,Z289⟩,(R u71 Z1167 71),(R u122 Z2163 122),(R u57 Z3011 57)⟩,⟨⟨Z484,Z4088,Z484,Z484⟩,(R u84 Z1434 84),Z2356,Z3372⟩,⟨Z699,(R Z1602 u96 96),(R Z2566 u58 58),Z3716⟩,⟨Z915,(R u101 Z1889 101),Z2783,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3946,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z1003 84),(R u101 Z1939 101),Z2836⟩,⟨⟨(R u71 Z361 71),(R Z4035 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1248 57),(R u60 Z2231 60),(R u122 Z3203 122)⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,Z1506,Z2381,Z3506⟩,⟨(R u71 Z749 71),Z1726,(R (R Z2646 u113 113) u123 123),Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3965 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1051,Z2051,Z2897⟩,⟨⟨Z440,Z4055,Z440,Z440⟩,Z1355,Z2256,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z593,Z4135,Z593,Z593⟩,Z1533,Z2439,Z3593⟩,⟨Z802,Z1765,Z2685,Z3860⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4001,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1123,Z2132,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z469,(R Z4072 u96 96),Z469,Z469⟩,Z1397,Z2329,Z3325⟩,⟨⟨Z644,Z4154,Z644,Z644⟩,Z1565,(R u57 Z2497 57),Z3666⟩,⟨Z884,Z1842,Z2754,Z3902⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4018,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1174 71),Z2193,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z496,Z4093,Z496,Z496⟩,Z1469,Z2362,Z3386⟩,⟨Z703,(R u64 Z1613 64),(R u122 Z2587 122),Z3724⟩,⟨Z935,(R u101 Z1895 101),Z2791,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3931,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z948 84),(R u37 Z1908 37),Z2796⟩,⟨⟨(R u71 Z320 71),Z4023,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1209 84),(R Z2218 u105 105),(R u57 Z3118 57)⟩,⟨⟨Z509,Z4102,Z509,Z509⟩,(R (R Z1495 u89 89) u125 125),Z2369,Z3432⟩,⟨(R u7 Z722 7),(R u64 Z1624 64),Z2610,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1012 84),(R u37 (R u7 Z1971 7) 37),Z2847⟩,⟨⟨(R u71 Z367 71),Z4041,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1290,Z2236,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z547,Z4121,Z547,Z547⟩,Z1512,Z2412,Z3563⟩,⟨Z770,Z1749,(R u60 Z2652 60),Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3970,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1072 u69 69),Z2056,(R Z2910 u128 128)⟩,⟨⟨Z447,Z4060,Z447,Z447⟩,Z1365,Z2267,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z598,Z4141,Z598,Z598⟩,Z1545,Z2468,Z3619⟩,⟨(R u65 Z840 65),Z1799,Z2700,Z3866⟩⟩,⟨⟨⟨Z247,Z4006,Z247,Z247⟩,Z1129,(R Z2143 u58 58),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z477,(R Z4078 u96 96),Z477,Z477⟩,Z1406,Z2341,Z3337⟩,⟨⟨Z675,Z4161,Z675,Z675⟩,Z1592,Z2548,Z3696⟩,⟨(R u84 Z901 84),Z1865,Z2768,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R u101 Z1932 101),Z2802⟩,⟨⟨(R u71 Z330 71),Z4027,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1221 84),(R (R Z2222 u105 105) u123 123),(R u64 Z3161 64)⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,(R (R Z1499 u89 89) u125 125),Z2373,Z3446⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1672 1) 37),Z2620,Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3956,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1020 84),(R u101 (R u71 Z1997 71) 101),Z2859⟩,⟨⟨Z386,Z4045,Z386,Z386⟩,(R Z1311 u58 58),(R u60 Z2240 60),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z572,Z4128,Z572,Z572⟩,Z1516,Z2420,Z3569⟩,⟨Z782,Z1756,(R u60 Z2661 60),Z3830⟩⟩,⟨⟨⟨Z156,Z3974,Z156,Z156⟩,Z1098,(R u57 Z2067 57),(R u57 Z2922 57)⟩,⟨⟨Z454,(R Z4065 u96 96),Z454,Z454⟩,(R Z1388 u89 89),(R u37 Z2278 37),Z3318⟩,⟨⟨(R Z620 u5 5),Z4146,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1552 u96 96),Z2483,Z3651⟩,⟨Z864,Z1818,(R u37 Z2712 37),Z3876⟩⟩,⟨⟨⟨Z285,Z4010,Z285,Z285⟩,(R u7 Z1148 7),(R u122 Z2160 122),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z481,Z4085,Z481,Z481⟩,(R u84 Z1422 84),Z2347,Z3352⟩,⟨Z685,Z1598,(R Z2562 u58 58),Z3712⟩,⟨(R u84 Z905 84),Z1869,Z2777,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3943,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1000 84),(R u101 Z1936 101),Z2830⟩,⟨⟨(R u7 Z339 7),Z4032,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1242 57),(R u60 Z2226 60),(R Z3183 u58 58)⟩,⟨⟨Z529,Z4110,Z529,Z529⟩,Z1503,Z2377,Z3500⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1698 65) 101),(R Z2643 u113 113),Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3962,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1025,Z2035,Z2889⟩,⟨⟨(R u65 Z418 65),(R Z4050 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1335 u89 89),Z2251,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z581,Z4132,Z581,Z581⟩,Z1520,Z2432,Z3578⟩,⟨Z795,Z1761,Z2679,Z3854⟩⟩,⟨⟨⟨Z178,Z3979,Z178,Z178⟩,Z1109,(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨Z459,(R Z4069 u96 96),Z459,Z459⟩,(R (R Z1393 u89 89) u123 123),(R u101 Z2311 101),Z3322⟩,⟨⟨Z629,Z4151,Z629,Z629⟩,Z1558,(R Z2487 u128 128),Z3658⟩,⟨Z881,Z1834,(R u101 Z2742 101),Z3897⟩⟩,⟨⟨⟨Z290,Z4015,Z290,Z290⟩,(R u71 Z1169 71),(R Z2165 u105 105),(R u57 Z3013 57)⟩,⟨⟨Z490,Z4089,Z490,Z490⟩,(R (R Z1443 u96 96) u124 124),Z2358,Z3375⟩,⟨Z700,(R Z1603 u96 96),(R Z2567 u58 58),Z3718⟩,⟨Z917,(R u101 Z1890 101),Z2784,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3947,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1004 84),(R u101 Z1940 101),Z2837⟩,⟨⟨(R u71 Z362 71),Z4037,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1250 57),Z2232,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z540,Z4115,Z540,Z540⟩,Z1507,Z2382,Z3524⟩,⟨(R u71 Z751 71),Z1728,Z2647,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3966,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1053,Z2052,Z2901⟩,⟨⟨Z441,Z4056,Z441,Z441⟩,Z1358,Z2258,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z594,Z4136,Z594,Z594⟩,Z1534,Z2462,Z3610⟩,⟨(R Z805 u96 96),Z1773,(R u84 Z2686 84),Z3861⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4002 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1125,Z2135,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z470,(R Z4073 u96 96),Z470,Z470⟩,(R u60 Z1398 60),Z2330,Z3327⟩,⟨⟨(R Z647 u69 69),Z4156,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1566,(R u57 Z2499 57),Z3670⟩,⟨(R Z887 u20 20),Z1843,Z2758,Z3903⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4019 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1175 71),Z2194,(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨Z497,Z4094,Z497,Z497⟩,Z1470,Z2365,Z3388⟩,⟨Z704,(R u64 Z1615 64),(R Z2590 u113 113),Z3739⟩,⟨(R Z938 u20 20),(R u101 Z1898 101),Z2792,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3932,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z950 84),(R u37 Z1910 37),Z2799⟩,⟨⟨(R u71 Z321 71),Z4024,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1212,(R (R Z2219 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,(R (R Z1496 u89 89) u125 125),Z2370,Z3433⟩,⟨(R u7 Z723 7),Z1627,Z2615,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1017 84),(R u37 (R u7 Z1973 7) 37),Z2850⟩,⟨⟨(R u71 Z368 71),Z4042,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1302,(R u60 Z2237 60),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z569,Z4122,Z569,Z569⟩,Z1513,Z2414,Z3564⟩,⟨Z771,Z1751,(R u60 Z2655 60),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3971,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1075 u69 69),Z2057,(R Z2911 u128 128)⟩,⟨⟨Z450,Z4061,Z450,Z450⟩,Z1366,(R Z2270 u124 124),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,Z1546,Z2472,Z3620⟩,⟨(R u65 Z843 65),Z1813,(R u37 Z2703 37),Z3868⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4007,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1135 7),(R u122 Z2155 122),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z478,Z4079,Z478,Z478⟩,(R u60 Z1407 60),Z2342,Z3339⟩,⟨⟨Z678,Z4163,Z678,Z678⟩,Z1594,Z2553,Z3707⟩,⟨(R u84 Z902 84),Z1866,Z2770,(R Z3909 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R u101 Z1933 101),Z2804⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4028,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1224,Z2223,(R u64 Z3172 64)⟩,⟨⟨Z523,Z4107,Z523,Z523⟩,Z1500,Z2374,Z3458⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1677 1) 37),Z2639,Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3958,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1021 84),(R u101 (R u71 Z1999 71) 101),Z2862⟩,⟨⟨Z387,Z4046,Z387,Z387⟩,(R Z1312 u58 58),(R u60 Z2242 60),(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z573,Z4129,Z573,Z573⟩,Z1517,Z2424,Z3570⟩,⟨Z785,Z1758,(R u60 Z2664 60),Z3833⟩⟩,⟨⟨⟨Z159,Z3975,Z159,Z159⟩,Z1102,(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨Z455,(R Z4066 u96 96),Z455,Z455⟩,(R (R Z1389 u89 89) u123 123),(R u37 Z2285 37),Z3319⟩,⟨⟨(R Z621 u5 5),Z4147,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1553,(R Z2484 u128 128),Z3652⟩,⟨Z869,Z1820,(R u37 Z2716 37),Z3881⟩⟩,⟨⟨⟨Z287,Z4011,Z287,Z287⟩,(R u71 Z1163 71),Z2161,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z482,Z4086,Z482,Z482⟩,Z1423,Z2348,Z3357⟩,⟨Z688,(R Z1600 u96 96),(R Z2563 u58 58),Z3713⟩,⟨(R u84 Z906 84),Z1870,Z2780,Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1001 84),(R u101 Z1937 101),Z2833⟩,⟨⟨(R u7 Z340 7),Z4033,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1244 57),Z2227,(R u122 Z3201 122)⟩,⟨⟨Z531,Z4112,Z531,Z531⟩,Z1504,Z2378,Z3501⟩,⟨(R u71 Z746 71),Z1712,(R (R Z2644 u113 113) u123 123),Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3963,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1028,Z2048,Z2891⟩,⟨⟨(R u65 Z424 65),Z4052,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1341,Z2253,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z587,Z4133,Z587,Z587⟩,Z1531,Z2434,Z3579⟩,⟨Z797,Z1762,(R u84 Z2680 84),Z3858⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3999,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1113,Z2117,(R u57 Z2927 57)⟩,⟨⟨Z460,(R Z4070 u96 96),Z460,Z460⟩,Z1394,(R u101 Z2317 101),Z3323⟩,⟨⟨Z631,Z4152,Z631,Z631⟩,Z1559,(R u57 Z2490 57),Z3663⟩,⟨Z882,Z1839,(R (R Z2748 u113 113) u125 125),Z3898⟩⟩,⟨⟨⟨Z293,Z4016,Z293,Z293⟩,(R u71 Z1171 71),Z2170,(R u57 Z3014 57)⟩,⟨⟨Z491,Z4090,Z491,Z491⟩,Z1447,Z2359,Z3382⟩,⟨Z701,(R Z1604 u96 96),(R u122 Z2584 122),Z3721⟩,⟨Z930,(R u101 Z1891 101),Z2788,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3948,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1005 84),(R u101 Z1941 101),Z2839⟩,⟨⟨(R u71 Z364 71),Z4038,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1251 57),(R u60 Z2233 60),Z3211⟩,⟨⟨Z541,Z4116,Z541,Z541⟩,Z1509,Z2406,Z3531⟩,⟨Z754,Z1729,Z2648,Z3810⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1054,Z2053,(R Z2906 u128 128)⟩,⟨⟨Z443,Z4057,Z443,Z443⟩,Z1362,Z2260,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z595,Z4138,Z595,Z595⟩,Z1535,Z2463,Z3613⟩,⟨Z811,Z1787,(R u84 Z2689 84),Z3862⟩⟩,⟨⟨⟨Z185,Z4003,Z185,Z185⟩,Z1126,(R Z2138 u58 58),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z472,(R Z4074 u96 96),Z472,Z472⟩,Z1400,Z2335,Z3328⟩,⟨⟨(R Z649 u69 69),Z4157,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1579,(R u57 Z2503 57),Z3689⟩,⟨(R u84 Z891 84),Z1844,Z2760,Z3904⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4020,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1182,Z2195,(R u57 Z3110 57)⟩,⟨⟨Z499,Z4096,Z499,Z499⟩,Z1471,Z2366,Z3390⟩,⟨(R u7 Z710 7),(R u64 Z1616 64),Z2594,Z3746⟩,⟨(R Z940 u20 20),(R u101 Z1899 101),Z2793,Z3926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479660 ok2479660)
