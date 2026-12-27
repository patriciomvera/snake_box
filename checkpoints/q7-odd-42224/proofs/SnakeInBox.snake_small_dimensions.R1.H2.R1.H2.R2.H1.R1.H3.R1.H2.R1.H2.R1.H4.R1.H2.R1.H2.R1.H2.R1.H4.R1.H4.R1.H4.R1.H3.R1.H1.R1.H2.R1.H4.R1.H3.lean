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
private def s2216689 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 114912791199944) (lf 3473785) (lf 9518817198302440767492)) (node (lf 84628054252200188107210772) (lf 1826911) (lf 17046683692) (lf 84628054252200188107210772)) (node (lf 15503515811) (lf 130307833233612) (lf 16912449648) (lf 15503515811)) (node (lf 12685058205) (lf 3162383) (lf 12685058205) (lf 12685058205))) (node (node (lf 581639) (lf 103367511405016791359471638) (lf 13422878792) (lf 581639)) (node (lf 1286173) (lf 1013430876934635680) (lf 139650191573046) (lf 1286173)) (node (lf 33538661720085) (lf 679987) (lf 33538661720085) (lf 33538661720085)) (node (lf 140200551866527) (lf 3473717) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 10403111059) (lf 6510288969) (lf 123155503644696) (lf 10403111059)) (node (lf 12819095703) (lf 57731273252903) (lf 13422690376) (lf 12819095703)) (node (lf 1515577) (lf 8389615675) (lf 1515577) (lf 1515577)) (node (lf 56630687899719) (lf 3260747) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 7822230218758660702340) (lf 53332555817045) (lf 10469900316) (lf 7822230218758660702340)) (node (lf 2617548835) (lf 7584161865) (lf 139652204838996) (lf 2617548835)) (node (lf 104466222637210) (lf 1024113) (lf 104466222637210) (lf 104466222637210)) (node (lf 1053962173398220994) (lf 3514795) (lf 1053962173398220994) (lf 1053962173398220994)))) (node (node (node (lf 1204359) (lf 1744981) (lf 3391869) (lf 1204359)) (node (lf 7969822190145161576596) (lf 140202833862815) (lf 123157382692916) (lf 7969822190145161576596)) (node (lf 1515685) (lf 69826572574823) (lf 1515685) (lf 1515685)) (node (lf 1564735) (lf 3358995) (lf 1564735) (lf 1564735))) (node (node (lf 1630343) (lf 118761685827734) (lf 15301927012) (lf 1630343)) (node (lf 6936696433977169445004) (lf 106993846205060452603936802) (lf 12483166266) (lf 6936696433977169445004)) (node (lf 11363464596172608667668) (lf 2072757) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 565315) (lf 3408183) (lf 565315) (lf 565315))) (node (node (lf 29139004497941) (lf 123709622509721) (lf 10469343260) (lf 29139004497941)) (node (lf 1318945) (lf 130857454854342) (lf 15301640271) (lf 1318945)) (node (lf 3825639449) (lf 2072701) (lf 3825639449) (lf 3825639449)) (node (lf 7896134315035445444742) (lf 3424597) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 47832447000599) (lf 53332555767837) (lf 12214255660) (lf 47832447000599)) (node (lf 55528894275619) (lf 16040960235) (lf 139652339056726) (lf 55528894275619)) (node (lf 33539064504349) (lf 3162371) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906513101) (lf 3457381) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1597603) (lf 12544200349672429731860) (lf 3383707) (lf 1597603)) (node (lf 32437673631771) (lf 53332690051105) (lf 13087719478) (lf 32437673631771)) (node (lf 15704875170) (lf 139654017663182) (lf 15704875170) (lf 15704875170)) (node (lf 11732696719070832476190) (lf 3490073) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 13691363460) (lf 48934106603545) (lf 16912539772) (lf 13691363460)) (node (lf 8117414157133615890572) (lf 13134568226422340206660) (lf 15436636262) (lf 8117414157133615890572)) (node (lf 93696104730989123407855654) (lf 138553767657652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1614019) (lf 3244349) (lf 1614019) (lf 1614019))) (node (node (lf 46732801187861) (lf 119311307448473) (lf 10469531676) (lf 46732801187861)) (node (lf 10625756950164884652048) (lf 1908841) (lf 17046683727) (lf 10625756950164884652048)) (node (lf 12416639129) (lf 115457101795695841518534718) (lf 12416639129) (lf 12416639129)) (node (lf 57729259986953) (lf 3359063) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 87421443301523) (lf 139103322218715) (lf 647212) (lf 87421443301523)) (node (lf 12148056197) (lf 62129722712165) (lf 138553498501216) (lf 12148056197)) (node (lf 68723570810925) (lf 3318163) (lf 68723570810925) (lf 68723570810925)) (node (lf 647239) (lf 3285391) (lf 647239) (lf 647239)))) (node (node (node (lf 10000375941) (lf 1761367) (lf 1105964) (lf 10000375941)) (node (lf 102814874558611) (lf 123709890896033) (lf 123157516910646) (lf 102814874558611)) (node (lf 3959857203) (lf 1007699) (lf 3959857203) (lf 3959857203)) (node (lf 12819292319) (lf 3309863) (lf 12819292319) (lf 12819292319))) (node (node (lf 1140957193) (lf 6510288981) (lf 100065759117336) (lf 1140957193)) (node (lf 10805829787) (lf 1062977070777794724) (lf 13422420040) (lf 10805829787)) (node (lf 104465954168998) (lf 974903) (lf 104465954168998) (lf 104465954168998)) (node (lf 55531042086981) (lf 3342663) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 86321931657349) (lf 104576584825608357357961242) (lf 117658213859356) (lf 86321931657349)) (node (lf 10805813401) (lf 7047274569) (lf 125358553464916) (lf 10805813401)) (node (lf 1531963) (lf 140203706269886) (lf 1531963) (lf 1531963)) (node (lf 8560262142083443769480) (lf 3277149) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 118209782210711) (lf 123709890928797) (lf 15301640236) (lf 118209782210711)) (node (lf 30239724199971) (lf 68727060930605) (lf 139653278580836) (lf 30239724199971)) (node (lf 12685107381) (lf 3514795) (lf 12685107381) (lf 12685107381)) (node (lf 1695943) (lf 3252619) (lf 1695943) (lf 1695943))))) (node (node (node (node (lf 1106053) (lf 5839167571) (lf 3539321) (lf 1106053)) (node (lf 84628054252196339615170568) (lf 105784551419033653416149022) (lf 100067638165556) (lf 84628054252196339615170568)) (node (lf 15503646887) (lf 138554371768524) (lf 17046683760) (lf 15503646887)) (node (lf 16980091061) (lf 3260687) (lf 16980091061) (lf 16980091061))) (node (node (lf 1122439) (lf 103367511432038939215052822) (lf 14228185172) (lf 1122439)) (node (lf 85837127663781805736230924) (lf 6913040483) (lf 13087752250) (lf 85837127663781805736230924)) (node (lf 11363464596172608782372) (lf 13651140118577370775602) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 140200551833759) (lf 3506485) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 1220629) (lf 5973286937) (lf 126454038577176) (lf 1220629)) (node (lf 14966579351) (lf 56631493189671) (lf 139651399532616) (lf 14966579351)) (node (lf 31339772813337) (lf 8523833403) (lf 31339772813337) (lf 31339772813337)) (node (lf 98530627489893313900199942) (lf 3342667) (lf 98530627489893313900199942) (lf 98530627489893313900199942))) (node (node (lf 1237015) (lf 51133398294557) (lf 138548935098396) (lf 1237015)) (node (lf 2886000675) (lf 15638257893) (lf 123159664394326) (lf 2886000675)) (node (lf 104466155389082) (lf 1024097) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241755205) (lf 3228003) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 1335431) (lf 46734814781461) (lf 3416479) (lf 1335431)) (node (lf 7969822190145161576584) (lf 140202699612375) (lf 126455917625396) (lf 7969822190145161576584)) (node (lf 1351817) (lf 110620845065368920025317422) (lf 1351817) (lf 1351817)) (node (lf 34638576148527) (lf 3227927) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 9740205138888510980100) (lf 1777753) (lf 15436144742) (lf 9740205138888510980100)) (node (lf 8117288054694580748428) (lf 1876069) (lf 139650460008506) (lf 8117288054694580748428)) (node (lf 846777897163456660) (lf 1876181) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 581699) (lf 3506487) (lf 581699) (lf 581699))) (node (node (lf 46731190542357) (lf 119311441666201) (lf 98966515908636) (lf 46731190542357)) (node (lf 18144022470681) (lf 130857454854310) (lf 917583) (lf 18144022470681)) (node (lf 12416639157) (lf 14020088513050138345532) (lf 12416639157) (lf 12416639157)) (node (lf 8486430125394151096454) (lf 3473749) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 47832447049751) (lf 68725718556701) (lf 12482723884) (lf 47832447049751)) (node (lf 55528894341157) (lf 15906726059) (lf 125359358771296) (lf 55528894341157)) (node (lf 68723570860085) (lf 3227907) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832738445) (lf 3359079) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 873787397950718084) (lf 12544182333624451366932) (lf 3277185) (lf 873787397950718084)) (node (lf 32437539397651) (lf 123710025212121) (lf 13893025846) (lf 32437539397651)) (node (lf 3154468903) (lf 974947) (lf 3154468903) (lf 3154468903)) (node (lf 12819325111) (lf 3522841) (lf 12819325111) (lf 12819325111))) (node (node (lf 9961593105864873607174) (lf 6510288983) (lf 17046757502) (lf 9961593105864873607174)) (node (lf 2214846487) (lf 13134568226422340206628) (lf 917571) (lf 2214846487)) (node (lf 93696104730989123407855638) (lf 1040503) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1630403) (lf 3277119) (lf 1630403) (lf 1630403))) (node (node (lf 46732801122309) (lf 123709622395033) (lf 13087506460) (lf 46732801122309)) (node (lf 10805829789) (lf 62129454243941) (lf 17047347326) (lf 10805829789)) (node (lf 1515701) (lf 17114710238) (lf 1515701) (lf 1515701)) (node (lf 57729259970569) (lf 3408215) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 100615985504407) (lf 139103053766813) (lf 14227767340) (lf 100615985504407)) (node (lf 15369412773) (lf 68726792478765) (lf 139653010145376) (lf 15369412773)) (node (lf 68723570810909) (lf 3326211) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 3482023) (lf 778319) (lf 778319)))) (node (node (node (lf 73735) (lf 52232641470487) (lf 12080701492) (lf 73735)) (node (lf 120409073885339) (lf 1013431976714764448) (lf 126456051843126) (lf 120409073885339)) (node (lf 3959873587) (lf 1007667) (lf 3959873587) (lf 3959873587)) (node (lf 17114325175) (lf 3375413) (lf 17114325175) (lf 17114325175))) (node (node (lf 2214731785) (lf 53332287332377) (lf 10201194520) (lf 2214731785)) (node (lf 10805829783) (lf 1892455) (lf 116561655005256) (lf 10805829783)) (node (lf 104465954168982) (lf 8523800631) (lf 104465954168982) (lf 104465954168982)) (node (lf 55531042021381) (lf 3408201) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 99516339658901) (lf 14832853147) (lf 123155772080156) (lf 99516339658901)) (node (lf 123705863938201) (lf 7584161893) (lf 126458065109076) (lf 123705863938201)) (node (lf 94905178124558541550665770) (lf 1040509) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12175328519692063703106) (lf 3277151) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 7895918115861830975622) (lf 139103322218701) (lf 15435874348) (lf 7895918115861830975622)) (node (lf 56628540137507) (lf 68726792429613) (lf 15435956326) (lf 56628540137507)) (node (lf 12685107357) (lf 3547567) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 3375481) (lf 1827023) (lf 1827023))))) (node (node (node (node (lf 1204357) (lf 6107603027) (lf 3187075) (lf 1204357)) (node (lf 84628054252200188107194376) (lf 140202833862871) (lf 12080242740) (lf 84628054252200188107194376)) (node (lf 1368229) (lf 1957999) (lf 139654889193596) (lf 1368229)) (node (lf 16980091037) (lf 3293455) (lf 16980091037) (lf 16980091037))) (node (node (lf 1237127) (lf 122060287959238) (lf 14362402902) (lf 1237127)) (node (lf 103914386186389) (lf 7181475939) (lf 116560715481146) (lf 103914386186389)) (node (lf 11363464596172608782356) (lf 2072805) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1564861) (lf 3522869) (lf 1564861) (lf 1564861))) (node (node (lf 46730922074131) (lf 123709622509781) (lf 10201464856) (lf 46730922074131)) (node (lf 14966841503) (lf 108203214782563847118798918) (lf 14227767375) (lf 14966841503)) (node (lf 3825655861) (lf 8255266875) (lf 3825655861) (lf 3825655861)) (node (lf 98531217785703672605851654) (lf 3375445) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 30238247673875) (lf 53332555767885) (lf 139648446742556) (lf 30238247673875)) (node (lf 11476983971) (lf 15638257865) (lf 126458199326806) (lf 11476983971)) (node (lf 1548349) (lf 925793) (lf 1548349) (lf 1548349)) (node (lf 14027432133) (lf 3391845) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 1335443) (lf 51132995510293) (lf 3441021) (lf 1335443)) (node (lf 7969822190145161560200) (lf 140202699579551) (lf 12080513076) (lf 7969822190145161560200)) (node (lf 1908921) (lf 140203773485287) (lf 1908921) (lf 1908921)) (node (lf 34638576148511) (lf 3293463) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 10268778629) (lf 53332287348821) (lf 917511) (lf 10268778629)) (node (lf 8117414157133615939732) (lf 57731139264581) (lf 14228676692) (lf 8117414157133615939732)) (node (lf 1499191) (lf 1876149) (lf 1499191) (lf 1499191)) (node (lf 680003) (lf 3522871) (lf 680003) (lf 680003))) (node (node (lf 46730922074117) (lf 123709622493385) (lf 100066027552796) (lf 46730922074117)) (node (lf 18143888220177) (lf 127558852591782) (lf 1695856) (lf 18143888220177)) (node (lf 1515703) (lf 139104060407996) (lf 1515703) (lf 1515703)) (node (lf 8486466157489704943750) (lf 3490133) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 84023517438318590189256710) (lf 105181121531399715726917660) (lf 1597484) (lf 84023517438318590189256710)) (node (lf 55528894275589) (lf 16040943787) (lf 126458870415456) (lf 55528894275589)) (node (lf 68723570860061) (lf 3252619) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906480269) (lf 3408231) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 2483101701) (lf 12544200349672429617172) (lf 10469212167) (lf 2483101701)) (node (lf 50031738724379) (lf 123710025212113) (lf 116560447045686) (lf 50031738724379)) (node (lf 4228243495) (lf 974931) (lf 4228243495) (lf 4228243495)) (node (lf 12819325087) (lf 3490077) (lf 12819325087) (lf 12819325087))) (node (node (lf 1302663) (lf 5973401625) (lf 85772107743256) (lf 1302663)) (node (lf 4228128799) (lf 13134550210374361710628) (lf 1597552) (lf 4228128799)) (node (lf 93696104703966975552176150) (lf 974951) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 55531042054213) (lf 3547567) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 86321931657363) (lf 6376104027) (lf 13892812828) (lf 86321931657363)) (node (lf 10805829785) (lf 7047274597) (lf 117661971955796) (lf 10805829785)) (node (lf 12416622745) (lf 17114710206) (lf 12416622745) (lf 12416622745)) (node (lf 99135754527527676485877828) (lf 3490135) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 118208171548823) (lf 123709890928845) (lf 14362001452) (lf 118208171548823)) (node (lf 1026919682161262724) (lf 62129722662989) (lf 126459138850916) (lf 1026919682161262724)) (node (lf 68723570745373) (lf 3350935) (lf 68723570745373) (lf 68723570745373)) (node (lf 909391) (lf 3359091) (lf 909391) (lf 909391)))) (node (node (node (lf 188423) (lf 103367511432038939215151174) (lf 12214919222) (lf 188423)) (node (lf 981871590655615122) (lf 1013431976714698912) (lf 12214730806) (lf 981871590655615122)) (node (lf 3691405331) (lf 811091) (lf 3691405331) (lf 3691405331)) (node (lf 17114325151) (lf 3391797) (lf 17114325151) (lf 17114325151))) (node (node (lf 82814444134824463330082835) (lf 5973385289) (lf 116558433779736) (lf 82814444134824463330082835)) (node (lf 12819095707) (lf 57731273482311) (lf 125357748158536) (lf 12819095707)) (node (lf 101167352037526) (lf 7986667575) (lf 101167352037526) (lf 101167352037526)) (node (lf 97926681079912863791333380) (lf 3195211) (lf 97926681079912863791333380) (lf 97926681079912863791333380))) (node (node (lf 117108525703317) (lf 14967070875) (lf 125354795368476) (lf 117108525703317)) (node (lf 15100813469) (lf 62129454227529) (lf 14227996756) (lf 15100813469)) (node (lf 94905178124558541550665754) (lf 1040497) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925325) (lf 3293535) (lf 1925325) (lf 1925325))) (node (node (lf 7896026202252887867526) (lf 139103322218653) (lf 917548) (lf 7896026202252887867526)) (node (lf 10847144907794593103878) (lf 68726792233005) (lf 138553901154406) (lf 10847144907794593103878)) (node (lf 16980091067) (lf 3178761) (lf 16980091067) (lf 16980091067)) (node (lf 1958095) (lf 3408249) (lf 1958095) (lf 1958095))))) (node (node (node (node (lf 1597573) (lf 5704933395) (lf 3219847) (lf 1597573)) (node (lf 6789122479188201341064) (lf 123710025162911) (lf 116560312827956) (lf 6789122479188201341064)) (node (lf 1515687) (lf 62129856929895) (lf 1515687) (lf 1515687)) (node (lf 1135011022429913244) (lf 3326223) (lf 1135011022429913244) (lf 1135011022429913244))) (node (node (lf 1368199) (lf 122060287959190) (lf 15033491552) (lf 1368199)) (node (lf 121508719730837) (lf 6778806307) (lf 123157785346106) (lf 121508719730837)) (node (lf 11363446580124630417428) (lf 2072789) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 104466222612640) (lf 3359031) (lf 104466222612640) (lf 104466222612640))) (node (node (lf 46732801122323) (lf 123709622509769) (lf 139648178307096) (lf 46732801122323)) (node (lf 8191210140627843104918) (lf 108203214782563847118798886) (lf 14362001487) (lf 8191210140627843104918)) (node (lf 3825655833) (lf 8255135803) (lf 3825655833) (lf 3825655833)) (node (lf 127008023060679) (lf 3391829) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 30238650343447) (lf 68725987057749) (lf 12080021548) (lf 30238650343447)) (node (lf 1351717) (lf 7181459499) (lf 14362214486) (lf 1351717)) (node (lf 33539064504365) (lf 1729451534465237088) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832771277) (lf 3424613) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 1597587) (lf 12544200349672429731908) (lf 3359103) (lf 1597587)) (node (lf 1269787) (lf 9371950412022486253726) (lf 139650057355316) (lf 1269787)) (node (lf 1044936279761125512) (lf 131407344877774) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 69823216705591) (lf 3408153) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 13490135177) (lf 5973401685) (lf 1106032) (lf 13490135177)) (node (lf 8117414157133615939724) (lf 59930162274341) (lf 15033983072) (lf 8117414157133615939724)) (node (lf 34638307581975) (lf 1745077) (lf 34638307581975) (lf 34638307581975)) (node (lf 811075) (lf 3359035) (lf 811075) (lf 811075))) (node (node (lf 46732801155093) (lf 123709622493337) (lf 102265050841116) (lf 46732801155093)) (node (lf 53328528777241) (lf 130857387475110) (lf 16912449615) (lf 53328528777241)) (node (lf 12416639129) (lf 2089087) (lf 12416639129) (lf 12416639129)) (node (lf 1646665) (lf 3539285) (lf 1646665) (lf 1646665))) (node (node (lf 84023517546408279781031942) (lf 123709890978005) (lf 13422362668) (lf 84023517546408279781031942)) (node (lf 12148056227) (lf 1941613) (lf 15033303136) (lf 12148056227)) (node (lf 33538661785629) (lf 3285391) (lf 33538661785629) (lf 33538661785629)) (node (lf 663631) (lf 3211631) (lf 663631) (lf 663631)))) (node (node (node (lf 4630585349) (lf 990910679573102740) (lf 10470088732) (lf 4630585349)) (node (lf 102815008792731) (lf 123709890961617) (lf 117659958689846) (lf 102815008792731)) (node (lf 3691421747) (lf 974899) (lf 3691421747) (lf 3691421747)) (node (lf 17114325179) (lf 3178785) (lf 17114325179) (lf 17114325179))) (node (node (lf 13825720454) (lf 53332287332425) (lf 10200907800) (lf 13825720454)) (node (lf 4228112407) (lf 13134568226422339960868) (lf 17047249022) (lf 4228112407)) (node (lf 855785096552431766) (lf 974935) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 46734143692805) (lf 3227973) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 99516071190675) (lf 6376087579) (lf 116558702215196) (lf 99516071190675)) (node (lf 15100813471) (lf 7584161895) (lf 123159530176596) (lf 15100813471)) (node (lf 1515673) (lf 17114579134) (lf 1515673) (lf 1515673)) (node (lf 8560262138234951729288) (lf 3359067) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 118209782161559) (lf 139103322218709) (lf 15033172012) (lf 118209782161559)) (node (lf 1368103) (lf 62129722662957) (lf 15301738596) (lf 1368103)) (node (lf 11658900734477227884572) (lf 3416479) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1712335) (lf 3539315) (lf 1712335) (lf 1712335)))) (node (node (node (lf 319495) (lf 103367511432038939215151126) (lf 12483354682) (lf 319495)) (node (lf 981886983952621714) (lf 1013431976446263456) (lf 138550679928886) (lf 981886983952621714)) (node (lf 1482805) (lf 811059) (lf 1482805) (lf 1482805)) (node (lf 140200551866551) (lf 3424565) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 10134659219) (lf 5973385241) (lf 117657945423896) (lf 10134659219)) (node (lf 14966579355) (lf 61029942616103) (lf 126457259802696) (lf 14966579355)) (node (lf 104465886920854) (lf 1693418338057388088) (lf 104465886920854) (lf 104465886920854)) (node (lf 8412634141899923931268) (lf 3244363) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 99516071190661) (lf 1810525) (lf 126454307012636) (lf 99516071190661)) (node (lf 15100813465) (lf 7047258185) (lf 138552693194836) (lf 15100813465)) (node (lf 104466222637226) (lf 1040481) (lf 104466222637226) (lf 104466222637226)) (node (lf 1925339) (lf 3318163) (lf 1925339) (lf 1925339))) (node (node (lf 7896026205551422750854) (lf 9298154428528259072156) (lf 16912449580) (lf 7896026205551422750854)) (node (lf 12282290339) (lf 138554371817700) (lf 139653412798566) (lf 12282290339)) (node (lf 139100906021021) (lf 3227913) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709085556937) (lf 3449251) (lf 123709085556937) (lf 123709085556937))))))
set_option maxRecDepth 524288 in
private def p2216689 : Prog := (q (q (ReplayFast.packedGroup 6 0x6b40d4821284ab081412a821081a30e0406843958a5e0eea148c4930022001c0078394847701a4101823b07360e8c2a683910a320a0c1488210807b081c032803c87bb013c09243d785ee0b721eac393050606241408356878f0eac1bb822086770cec09842c9861a0b221d4c117078e049428483a887a3067c0b143cd833e057a1e3c11702650efe08b813085070cf41414013885e004a1dac427078d0e5620e83be8713108c251438788560ed20fcc417072907862198388839710641c341b383f206ca0e4c1f9039106ae0fc81ca804307c4010406d83e201b2010c1ab004101b60d5806c802300440f04007800e0782007c00f03c1004e25a8012878f12bc00943bf8922004a1dac4b100250e562298012871312dc009438788da004a019c3df00650e161ef83dc838b0fe40e2437787c20f5212cc41104b100f6208803c86470fdc19141c587c6071212cc3d704b100f61c4803c80670e14019436b83f6068a188c025018102ce0a880b283b707d40ed430f845e0dda154c1fd0621006e00d8386850708c41da41cd85aa15220d9c1b3039903f608d8394803f007c07e41c5835e0aa20e1c1f3050500ae00d802a804300840e2406d8042070a00ec01d00d908060fe803683ef07dc100407b804a01ea03fc02500fd08ce0fe830e837f0dac11941b1836206fa147c1fb051d07260d981c8839706cc0e5407d804a01f21dec2a3058d0ede142829a876b080c034821e83af071c0eb42b78802144c15b43af88220eba185c41107e9076e0ed830b077a101c1f7407980f204ea1d2c40307fa0ed420583a5078e0e9e2b38124873f0d8c277439d86c211f21cbc2df067d082e105820e870300cc1c08405072d0e3e1868354870707ec0fb829e832306441c1803287170ccc2b1436b847208bc27142fd866e0ce424b400186c2000423e420b863a082c15a42f984060842000c00105e70d841ad850285330ccc2ac4297805e0232060c1a7018200da0ccc199006d0a4e142822483470a2401b4085834600da000c08500020a4c2988295052e0a640ab82f903ee154a149c0010a62021406f815705fa0a4c18d82f30aa50c862a683fa86370d8421742fd853e07ec144803705f30094011808a85e70d84266427f83ba09fa0dec203044106de17d82f909ed02ce01b807302750006000808586c60d84277406f862e0c5428f40018292013c11f817104be0c6c1cd839d073e0e8c208840b07fe0f841d383af071e0ff420683cd042a084419083150632080c1038205067e0d2c1b0835b05f60bf417985030292013c11f81a907a2132c27381db077e0fe41b5838b076e00040de84c1002e091c0418063044d00062168149009e08fc0d481b703a600040428083016601bc1ab8189032e04c425480e302b50f4614284e6863705c412f81250a2e0c5c18d8321022e150c10882f9078a10441e8835b095212742818193029a0d5c09d8281050a018c2a384e68af30bb40884369880a0da4000457780ca020a1bfc3f906fd15d6101851f824a147c108457382a604aa1e1c3c303b515c611d804f010b021429081248adf045c09a456d809205a4092456b830204aa0ebc02f03ad15a618c82108767045c1d9451782d6145a2b3c3210421150e1a5854304210e4e034833d02650dee1bd83928aa3154419f4565820604e2256c50306ca13ca1f2c31d05650dde19b8203067e12b4108431387ca0ddc1fe833f06260c5415a83cb0425158e19c84a08ac30efc0ed455f85de085412f834c87cb0f1c1f2855c85230a4404042dd836a0b7415b455d856a0c74109455b846e06d410a4559866a13fa2abc335047a0b6419f453b82a204ea1e0c2530a7503fe07f813886df076c1b783c087230f841c8424186720514120833e8aa3142c091454d88220f421f8c19302c10ece0b8812287070e0c1f883b28a9706741ab445588aa118416d845d06c20c94231445588aa116c1b2846088ab11542a8846088ab1154232835d08c11166231836108c1115619f845508b21534230445588aa116c11c83630a951556193846288ab115420b82850aa714dc1ab455186ba119419b833908b211342a7c2850a35153619b833f06c208bc2a5c463064e115a2a4c2a3056507360e682e503910c4617483108a8f080c10f45458686056a2a1c40d07930ffc1e443958676063c099437986f20e522a0c097018d06860d080368a7f0a141ab453d833e04ea29dc1ff054114e60d38537833a00da29ac51f042514ce0d1813a8a630d8422243f38a4a049a1f4c19b06a906560ca803687970fa41f983ca8a1b14341f2452f88160f92294c2390a5214aa1c6c19702c10dc61b8838c8a5b08bc10182128a5709a411c82148a5312b419f4527842612b628783fc894712b400943e787fe0f9a20fc4a3083e004a26fc329065e137a04ec0bf01390eb61bd83ac881f1044207452586f60e92291c0830a430e74205838e8a3f14641d143f587ea0c8a1c3c03300560e04202837c86eb00cc1ba8386811f023c063451d81ae00da28dc19b06ad14661bc83cc8a2f04640924409881610221f5c41107d5145620883a686db00041b6836a8a270fcc1f44511822e0492287c40b078d09fe0ef827e86e700041ba83728a1b102c1fe450b87fa1426205839c8467135411984d68a0f141c27a82d709ed141e16d82d509f5) (q (ReplayFast.packedGroup 6 0x20211bc1970a7d06f60de8183038302d427e41af850a10ac06f829f07be06ba03bc07707ad06f60de811f06e210ac1ef82f2837b10ac0d3803701ae13b4087c36509f503860cc81a6816b0d8427d4033805e0b94087401580d2013c08b806f078a0f3c28a854d0a4a0dec1b98135037a049c0418081016a045400a803b003600cc0e0839901c10806037811906860c2a0d1c3d9034506be1ab82950345048e1dd8069059103d616d8322810f04640758167024501c61218396800b0014006807101ea015c043407787960802029c2df0292090c148404780de06d411b82df067e0c4c1fe804700a614bc0d7807684c30b4c1e8425d86fa1442106c25d0a2103b60768306835f0994130820d035d0dc627e83290915098e0258262867b0b0419f42dd81d60b7219bc32509f10bfe16f833f0a1a0bfa191c0eb062e0a4218ac2ed04650bf628080b78652123205ac0b5016d0bc6027827304620976034837c843b07c410e84c6813b097404e42d38af20d520d7c1af0569084e15b812104250b260248298803b0e641b8801c81e3046c1a180f1067501b6101806c80ef08dc03b42b785be0ada0f3c1e703d20d32036c31500d9096619e8322835f06bc12c429980de0ea2148c06f0aa1026e0bf809a851b01bc1df415582aa0eb2139c11707b903c60ad801f81c6007a077c0f101de004a04dc27301350a2e11c82df00ed0386070801e8497014c178420b80a214420ebc1ed006104de23c81b508dd02161b684ee80f3142428783a680ef06d4297850f0416156a037c07907f20cd419c849b00de110c03b8299033614ea03cc33900de01e409b808505fa10e4142824903ae037c1db829f03ce07da042c079026e153c03c833700de021421f4137867204dc1ff849883b30a341ab41d78496071c01782e503ae0b240ec81e505220a2c112413780f201bc1698381033604da1c0c33707c20d9427142d388820d94222407986660cdc274806f088e01e41c5413780ee054409b428d851a00da09bc103026d02ce06a803680f301dc03c408582a20e0404280b280f30544169406f829201bc19a833900f20e0c1fc854f09350e0e037833900f20fcc142851b083a0b3e1ef853e852714141b0850284cf0c9c270407986660e2c19b84e90866053403c41ab848e0a4a07fc2cf03560b2a037c3e707c60cd419c83ef09b6126c276804f047e066c0a680ff070e0fdc037826704d213f422f818507050fde0cd814d01fe0e1c0b28382870f0024001838687df0ce41f383f707ce0fbc19c83ff86ca12721fac18501d10f8e1fa8335064e0f8a1fcc335066e13921fac3e706720fd41fbc3ef09310fd61b1833907ea0c9c24f43f587de0f9a1f9c2fd07df040c0cd814d0271067e1f784f705be130209fc19f027d0fbe17082db09790f9e19984ac8527071c14943e389fa0d8c27643e1866e139a014c025005208a205dc3e9070202ea1c1c0bb07d107ee0fd8382804707ec01140b983f602e21d5c1fb075501e60fd807881d307ec07440d383f6034a0ccc1fb033102160fd8084834307ec0d043df83f614da188c1fb062102ce0fd80b287b307ec28e425b83f614e20cac1fb032900de0fd8036815302a4058825b013d0f0e29283dc83f70f0c0fd43d3828e0e4a1e1c35d09990ece0a283b2875b016c2b543a184fa05fc1a6433b82360cea181c18306990ade11e81b5056e0cfa0fec303074107ee0fe81fb06a6134a1c1c17b032a0eaa05bc0b701010df6290808086d30da41be4373822e0e4a19dc18f06750d1e18b8126801f013c178800f024d08460278210863f065c0af43038a26073217fc1b5047a084a175c3f30805026e04d80ae841f0bec10740c185d6057a011c02301810be61428249053508b61348051040608b428f41ad85d6058a0d4c1a9035904760a4811c807b011401e42a785fe077418141ad83e606b212ac053054d068e1c181a2812b0d1c04a40e9829a03a2103c145063d08160a182f8823b04642b6403d823a00f20d9c22f04a906ae01481b2826700a40d5406d840a081c1b983b9078601b4099432387260eb419143c983ca07da0c9c193027103a60cc83aa801f03a400741c98052072203cc19900f200da159c0eb05ee0aca1ddc149028e120a1d5c0d3034d083e0da820e872b080c135804b0a85083e1a5840d07920f9c1074381804a009c09e42d3820604f2159c2a305a60aca1bbc49d02861232163c2a305a60b1a131c26b04c50db61b2835d09e502e605c8036863f045c19c8550855f0144187421384260c74158400f855e003c1028212862f0c5c18f836d067d0966152825886db1434159430781d20db2100c1b50a59034e069803683d702b405481eb006102ee0cd81a70176080217cc23100d2045c027852307b907561ca81d4817702ec09d421d8406087217ac2030422087428783d2825303ac09440f381e615ca178c0ed024d0a9e00a8017054d026604c816084db0e4c136828281cb039408842a78a6a049a0d1c1a30535083e158831d041d09b61bb83aa84c708c417c40118236019c00842598ac20a9c1b6418d833604ea099c307058900460c68132801f0bd417882af07860dcc10380450425001e2668011000e003c0094255866e151a0d6c255042206b40f1c21103c6084a0d6c36f07b209b204ac205012a098c12a82588353) (ReplayFast.packedGroup 6 0xca4149420781d6081a0f0c03503c200da12bc35d09b9052e0bc819704e502e60a580b881e3046c1a180f102ba0e6412b8385038509ce0a980d7034d08960f7822484e303740f78084848b13741b084de81af035c01b423b81d60eca07fc1ef06ad03460378119024a0e6c28a801104760e4c1228205031600ec068401581fe0052036c0ff00d9003e07f800e832303fc0c840d181fe0342137c0ff06dd099607f837484c303fc2b0401b81fe006a12ec04f05d6044212dc23d067d094e1ae847c849f051c187424d88ae0f7421a42498a9a145419c823f040601a41858221058604d2106c1f9005e037c0458075006d07860f8835881ff03fc265414381be022207fc1e101fe0ca424240f1831e03c200ac1430029048e08f812283ab050c106404783aa011a123c14304b901ee0b9807a848b050c1784003829a000a11bc14304e5021614e808484670a6c04242298542021206bc0d7010908761388084841f09bc04240df81be02120ffc245010907ee124808483f3091c04241f584a602120f9c287010907c6144808483df0a1404241ed84ea02120efc27b010907660ff808483af09e404240db81b602120dfc27d0109068e1278084832b09dc04240dd81ba02120bac24d010903fe19280ff037e021207fc1d901fd04ce055802681ff0c9c2628133045e03fc26341338266132207fc1d5097213440ba80fe8267075425c8327098a13440ba81f300de132c16d81330876052408883fb0a9a03fc10e4133832a0c9c26284d103e607c40ab8253005e04cc0d1808d098e097c02182f483ab07c40f784cb05c207b4262823d03ea133c23881df03ae132416e81b503a9077e17b81de83eb0d8426541ed89960c9c0f041bf86ca132a0bac4cb02ea0a8c0df84c883c30d8426741df864a13220ecc35d099505d6265806f03ae132416a817507da14bc159847083af132c0dfc361064a133a0bac1f103ea0b12081c4090a1e05d413581028017002c114408589de0d84042416184d6083a09fc527067d0216278808506521222042c4f1064e021206ac14d01a9030e0a78160810b021426b84f109de030c24c836d0356052403781bd09c60c941ab84eb05020b6c14183210221030e0a684ef006e0db428d80c30a6503560be80b987e202e4001408589e211040ab84ef006e021424c80730a660db2042c477006e03540e384a702ce13bc0ab84d700de0514042817f038206140df845b041614241fe833f05b60c94275412982de04a2070c2f30a010036254800d027d000e00180e08397000c1fa41c780060c1a0e0c003053d068e00181a28167000c05941bd800607620d7c00303f502e600180b8835b000c1d540e9800603a2069c00301a5066600181988343000c0d041ab80060f7a0cac00307b105fe001825a829f000c0ca4037800600da09fc19706ae000c0d7838c827b0d8c280409d832e0b4a006c4a9032e003424e816502f205f40bd848d0a02118408b813d09ba051403d809d09cd04f6254817d06560a9a04ec237073d01ee028826b045e15d2006c13d001a02740d6400d82fa140404e83d101ca064c09f814f06ae09841b180c3001a13bc11b807a813b05ec0bf809d06ad05fe020814d0a7904f61e680c101ca05340c9413380060b3a088c23f067d043e0b38294820715a41a5407785760c52019c03300ed04062b2807681ff06ac03b40f5871e01da05ac0ff00ed02c608080768157071c03b40a9861a01da04fc10300ed026e171807680c30b9403b4035857608ca014c2cb00ed009e1668076804b0aec283400b857604ca004c19706a9000e04f80030012002c01381f9004a0ce42178329083605141938325071210a416d8029067e100c292820b02de072a014c22b045e00a421240278016000c0048027076a0d942174027804e09f404f4027813e10bc054834d05de002c0018009006a107c20c80dd004e00941ae81e1064e0ca41c4806108360c9417c814502ce10a4212822f01e900d620c80a901ba009c0128339006a002c0018009063610c41a6832706520bbc1c48061064a106c214814501d60adc21083c104a600c418080290536026c0608197051d02a60c2809f863610c2013c0350006002401381dd03be0c6c2188031016202ac0bf809e804f009c01a800300120c6c2188185069a075c054402780160444001817b016200c40f680b50742009c21940b582f60c7a013c35b0861009620e8027004a053409e407788f6070419284f5038206f424580eb00ee02d426d805108be010c08784ed0592037c037842b030a09f41a680ad05de099412984bf056e05040a281a70332126a132c10f09da0b2406f842b053606be05f803680ef06bc2728265016a136c0de848b09ea03ac08784ed085613ec283835d09fe01dc25f831304be0c3c0a2849b06d6146a189c10f09da0b2412984fb06ba13fc21581a2835f0b2408784ed049213ec1ae81af09fd0c1e0ab817d032a069a169c35506ae0b4c2bc815e85a7003404e816085930b2405ac0b5064e13f2164c4db0592099627d836104c90b2627a8443047e06f4245804f05a601bc27d8507067e100c292847b05ee0b22169c443037a0524245421f87ca087a164c0eb068d0a7e1ef81d880a7052416f831700a50a5608c80eb00a5099619284fc837b054c0de403d812600f2033c0670196))) (q (q (ReplayFast.packedGroup 6 0x574031808e800300042808185008212a40028445006a137411f8153091a01bc0a6849d0282028421681890356140c10e8343037e0d3419282ef09ee071c260801509ce07e414c4015809e045c101801504da096415281a8800301042548153091a0014222803509ba013c0a6849d00de0504050842d000205ac28b836301a2142406e82f309ce0ff413881ef022208cc16881f9033e04240fb83c903d20ae2020c17b012d00d60a68005008205ec193850106c60bcc0eb80dd032e026401a807c80830c9c2808363095214040a9848d02d6001422281d701ba03840a9848d006a06cc2738235024214042608053065613da01ac1ff03de08ca002c157000a0d8c2808185006a001602081ad0082001402d848d0006127408b814501b2017426e805900aa010c0b28185014e02940bd81250a0212a41cd8515008e130413d81f500c603f41428502808f000c24e8117028a049428483fd00de004c0e7823d0aae0cfc05882f305a2009c01b81c900ea07c40634041834a010428080b305e50106002805b091a000c24e814501b201bc02e84dd037e0c941a6831108fa13dc177827b01d60adc260400581b200142808185008206fc0d380ad017a00da020c0050a02061401ac0b3043900160908363000a12340b88003093a0d2406c80410456068c0fd819309ba13040e4800105e6011c19880b30326069401b81f1010a0d640fb83c903ba07a401a809b0571011e08b814501ce0a4416882d9020a009a002c0d903020554079800501dd010602084f7008e0226196848c808f010427b80d9064a0cac28084dd00020d8c13e82f28083010408f804701b6023401682ab0326022418881850662075c0854041808e036c046802d011212340c0812b03d601040774047808e137407481db865e1232074c04709ba000c24e82ab01b206440cf84c10482100c292812101d208ec280404781b2023401784c1008e000c24e4047885a070c0a28047038b03ac09041c386c60bf2045c4f7064a038201fc08b007e02320dcc19b02c506c6170825a81f3062c07c828c8343080c034839304620f1a0ccc40f04c2076c13781c506a20f6c100821b0385046608c81690459058e1148356817f046c0c7854480ef06841ab8355017e01dc0b140b382ae02cc0bf406d854606d40dc806c825f04bc1b08462827f05240a2843500061132097c45d027e04bc2268137031b051409fc329089504be09f844b030604ba09fc003086a052409bc45508061494043c087024103a6193813709ba061409f84bb01d212541ae832509b20b6c09082f709c20d940698185064a13640908245090e03ac03781bf052e0a141a684d5045607d40f3833f087a02141fd83fd00d20a042a6852f043d04fe0908327027e06340ab843d030a0c9426c810f012e12920c6c185035a06ac12b84e0826f04dc21e8149027f0ca4243413780060ca424a8145090d003e121800f038d04860d88287033204fc14184730652119c237823d053a05940c6846906720c9423c813705be0cfc1fe850f04260bbc1a6825f037e156c090828a842708f416f833f07fa14bc2878212838f01c41fe850f0486013c17f4199831a11a40a2828908cd04fe1ce847f054e06c414f8473073a11fc2248051053a05a4235813f086e071c14a8198838f0e7423f80df038d04fe02881b108de0e7423f823d053a05940c6846906720c9423c813705be01c409f83fd063a143c297855f056106ce0ba828483630a1c12981b103660a3c23a832708e608bc0c684690652119c0a28339067e0fec159825f037e0abc22442b38a9a14540d98481064e11cc0c684690652119c0a28117051e11d41ea843703ea0a12153c32908cd0a8605981c6853308cc0f98036851f0a6414b828e85330d7c14c429f88920a74197832708ce05cc23f429d88fa0d740c684690512119c0a2828308e60ce414c8475045e0e7423f829d0892082c28483fd067e06c60d88198853b0a24233828308e60a6423a822f031a11a41ce847f09020c9423c8185028a045c19c847d05b6034c0bf833f02ae100c1e18436853700dc0f8854a853312040d98297835603fa14ac2ab031a11a419c846f026e0b7c294428581ae09f6119822983e200da0d8c2db08f9042e0d88228800b00dc085800484e706ac139407d806e01f40f88540831b05340c64199864a11e20c6c199050a0a24233829504fa1124028818c84fb0614143418d8512119c13e829502ca0a5c2358119024a0e6c2a68253090206340d9c36508f9063628d8281050a03fc23a818d03650a5e0be8286852b02ec147c25309010a261948287873a11fa142c473050711f41b08282813f03dc1de809e85070c9c23f427d8292000c21b41438346050a0c6c0630319054611882fb072904ee0cc810080e7037c0d1808c800702cc03981510006069409d427b805e07d4045407380e600da13cc35d052508761b2821786be140a0f2c145053106c610b81e5065606c20f3c1e7060200dc17481f106a5077e0ef821d000d09de042823303ea07da128c0f705a20c1415f8028848f0cac012419383ea0a5a00cc0ad003202ba0c8c02f04a20232097c14d017611941af80d70005014e07582fb00a504560a6809f0325019e0978115009214441d1839100ce020c123803b0321030e037856e812f00dc04b80c284eb) (ReplayFast.packedGroup 6 0x130403080e500510056009844500221404002832709ba08fc0058115093a05f40008461069a0c940ef815f09ee0bb406b8121034e05bc1038107021a067c09980b4801b0014008850102fa002c0ac800d032e0d3407a81de8023004c222800b000a0004230836305e60d6c0cb8115029603fc246837709ce05cc0084013800a005428082f3032e0d8c0b1400b802614040058445002b0a84002401386b6140c0028077006d002e00b848d000211840058501002613dc00a8049024203ac09481b703f9005e00a8013004a002c280833500021184197812109ba06dc11f804b0222040c1fe4015800a05240a3848d093a05e405c401380260524044401380161404002800108c20d8c179835b0296065c07f848d09ce05cc0dc8011846a00042308049000a0564216849d0a22048c034806707361454061400b816e0c9c26e800501aa12740a38335022e0c9427b8025000f071412e4005800e0d8c28083270009001e003849d0372002c0024007800a076c0028007008600042308049088a037c0ab819100e600b40088143023e061c011401181be068c0ca810a800f00040028007088a002c08f80b301be068c01b818703e2065411940078952046c0a2800108c205a409283a307220e6c28a8339000a10b400880130a06005c00a84e707a601a40ea8189026a020c06480cd000e062c132400781ee139c28483fd067e140c1cd854d000a0ee40038281044607441608020800f0b441ac8007046605d426081c905b2009a003c20f03da001c12380a8802b07bc00a806303ca062407f4017846a014a009c005069e002e19380e0800b12a40008461096610b426e8019025a0ce408d8005001612340b48051028a04941cd83a30a2a0ebc2a6840f0a3200bc00e823f006a004404a80170036004c1a1818f0676048c078825106a1004e28183d50025006e08d818b0262044c05f815b06ce0c641a2841303c609ba00bc145023601440b481250736145419c8011007a00d41d1851906f209a429580cf0ae2028c0e980170072006c01580f906d10076005848d09ba12a400c814500021184222801d06be046428184e7016606940de401d888a002c24684dd0952006408d8145000211840288169024a14241fe83a30a320e6c002833909660074273822f040614b404a833f03c6007c28180b3034a058a00fc3af0a2a0d0c0c7833b01fa02fc100811301c601ac15682e703310076222800b091a1374254801902360514000846100a205a4092839b075e145400282190062140c1a1818f067603f405f815d0226007c0488093003900c605981a501fd00be005848d09ba12a400c811b028a0004230834901c201ec009c1c109cd002e1968019002611140a3800108c21374023800b000a0ce425484f7005e1304194850106820d6c281812102a2139c05581f9044900be0008461009608fc03881b507fa143c17f821505de097c13583030a01004e023800b02a6001426e84a9065214041a0803100ae017c077801301620cb4019802f024100c6194850101be054c26e819302420cb4017c4c1047a000423084f7033e0582005c03109510016017850306be00bc281835b0a0202dc26e802f0a0612a40008461000a11141ad8501007e00d2002c4a9003200bc281818f02361374000846101be055c002848d02d201440a281e5024a018c284827b07fa0102002c00509ce00bc02a81fb02ae037c188827b00150016017800509ba0064254811b005e140c1a1818f00b211140ab80df000211840b48051028a079402d806305b209ec260405b89ba0064254811b005e140c1a18203045e0ce419f83fb06160a8c0454059840608bc19c81470342092412c83fb057a0cfa02ac18301c101062ab84c0805f00bc02081c2808f0ca409e404189ba00bc11c800108c209a42548019067205a40288145074a0d8c19f8501007f0c94012402f80321374254800108c200bc01f8445047e051c023848d006a0b640208053852e139a023c18304e50106101804b023604b40b481d50246081406680cb0316095400d403f89ba00bc00c83390952000423080df02ae02cc0188183091a0514105839b0a1214542a683fd0aae130414b827b09ce018c117820301860cf4110402f8952006408d812d09ba000423085010682010416c84c1052e139c023844501be055c017827b03ea00fc02981f100fd014e06f81ab046609fc0f04047828e098c12483c48083137400084610a0209ac00c81ab01fe139c020844501be00dc0f081f103ba09fc13b40418096093a01ac06f0081006626e849d00320c94280836303720bca00cc4a9000611140008461003200d40dc850306660014020c149023a142c0884035803213dc254814d006200042308003088a012c11f8269043a0d8c1f4819b0176140418281010272060c19a809f091a0fb40a4807880630004230816902da0bf200cc14d004a04ea00ac1ff044d000600a8001000b123419480e0800300040028445006a14040c2804101ba06fc0d781ad064a12a427b803708fa043c05e80c5098202bc00c808503b200c2020c015042d00d617980158002034c0bf81850a020d8c14d400181a601042548153091a0014222803509ba013c0a6849d022e0504050842d000200dc23e8167046e03441cd84e70a2a0ebc0e08503043a0d0c0c780fd03e6)) (q (ReplayFast.packedGroup 4 0xd5c001400983e2000a003c19d000709d42478003022e01bc0a28009088e140c00582db000e140c13382788017140c19b827880130a4c000832709c20c9427c82db043a000c13a848f028a01bc0ab80090a120ff40d8833f098608bc10684e88013000c13a848f028a0a8404384aa800b0d9400040038012002c25584a104ea123c0e58003000a111c08e850907fa099c2508003088e09d4247814900020534037811105ae04ea005c4a101aa002613c8000800b1184002845706c21552002c4590012002c00281150899001600582a108c2002c194844b022e003422a84030a4a10d40278127047e0824126833907fa143c1bd81590692114420a832508ba03ac125800f02ee0ec41bf80ed00ca0014040803b00550036006818d0899003606a800b889e0ca4225832508ba04fc09b400988b20c94230845d066a04bc22782a101aa05f421a844d028e11541fd83fd07d6143c2978009058e03ec0058121065203ac225400b847e0a8c16a8451082a0ad40e6800b00da0bbc1a6832904be08442254009860a0c240048464801706ec026855c800b01142bb4001802214041948005002214040be80010016027410e400b800a00340a780110a02001419384dd091a004c222800b022a12740a3833902fa0054177832509ee057c15480c1038e) (ReplayFast.packedGroup 0 0x835d000a001c01b80090005001e00380368007))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2216689 : (runProg 5 (evenMask 217) (s2216689,get4 s2216689 0) p2216689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h88 h96 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s2216689 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2060 u72 72) u120 120),Z3862,(R (R u1 Z18 1) u5 5)⟩,⟨Z569,Z2382,(R Z4016 u86 86),Z569⟩,⟨(R u84 Z947 84),(R (R Z2802 u86 86) u120 120),(R Z4163 u120 120),(R u84 Z947 84)⟩,⟨(R u96 Z1538 96),Z3382,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z2194,Z3916,(R u7 (R u1 Z101 1) 7)⟩,⟨Z652,(R Z2487 u128 128),Z4049,Z652⟩,⟨Z1305,(R u57 Z2928 57),Z1305,Z1305⟩,⟨Z1595,Z3568,Z1595,Z1595⟩⟩,⟨⟨(R u65 Z424 65),(R u60 Z2240 60),Z3953,(R u65 Z424 65)⟩,⟨(R u71 Z748 71),Z2604,(R Z4110 u120 120),(R u71 Z748 71)⟩,⟨Z1394,(R u57 Z3112 57),Z1394,Z1394⟩,⟨Z1773,Z3666,Z1773,Z1773⟩⟩,⟨⟨Z490,Z2330,(R Z3976 u120 120),Z490⟩,⟨(R u1 Z814 1),(R u60 Z2664 60),Z4139,(R u1 Z814 1)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u64 (R u60 Z3275 60) 64),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3763,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2117,Z3874,(R u65 Z25 65)⟩,⟨Z595,Z2418,Z4027,Z595⟩,⟨(R u88 (R u84 Z1007 84) 88),Z2811,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1553,Z3401,Z1553,Z1553⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2220 u105 105) u123 123),Z3928,(R u71 (R u65 Z127 65) 71)⟩,⟨Z699,Z2511,(R Z4061 u120 120),Z699⟩,⟨(R Z1314 u58 58),(R u122 (R u121 Z2979 121) 122),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3574,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z452,Z2256,(R Z3961 u86 86),Z452⟩,⟨Z758,(R (R Z2641 u113 113) u123 123),Z4120,Z758⟩,⟨(R u60 Z1410 60),Z3158,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z1813,Z3710,Z1813,Z1813⟩⟩,⟨⟨Z503,Z2342,(R Z4000 u86 86),Z503⟩,⟨Z873,(R u101 Z2729 101),Z4146,Z873⟩,⟨Z1506,Z3317,Z1506,Z1506⟩,⟨(R u101 Z1934 101),Z3780,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2140 u58 58),Z3881,(R u65 Z33 65)⟩,⟨Z602,Z2439,Z4037,Z602⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R Z2856 u87 87) u120 120),(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,⟨(R Z1577 u32 32),Z3437,(R Z1577 u32 32),(R Z1577 u32 32)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z2227,Z3936,(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z704,(R Z2562 u58 58),Z4094,Z704⟩,⟨Z1363,(R (R u122 Z2998 122) u124 124),Z1363,Z1363⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3601,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z459,Z2264,Z3966,Z459⟩,⟨(R Z782 u32 32),Z2647,Z4130,(R Z782 u32 32)⟩,⟨(R u84 Z1428 84),Z3237,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z1828,Z3716,Z1828,Z1828⟩⟩,⟨⟨Z520,Z2358,(R Z4006 u86 86),Z520⟩,⟨(R u84 Z904 84),Z2754,Z4151,(R u84 Z904 84)⟩,⟨Z1518,Z3326,Z1518,Z1518⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3823,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2170,(R Z3902 u86 86),(R u65 Z66 65)⟩,⟨Z631,Z2476,Z4043,Z631⟩,⟨(R u57 Z1242 57),(R u57 Z2924 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u96 Z1585 96),Z3505,(R u96 Z1585 96),(R u96 Z1585 96)⟩⟩,⟨⟨(R u7 Z335 7),(R u60 Z2235 60),Z3943,(R u7 Z335 7)⟩,⟨(R u71 Z733 71),(R Z2590 u113 113),Z4103,(R u71 Z733 71)⟩,⟨(R (R Z1389 u89 89) u123 123),(R u60 (R u57 Z3003 57) 60),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z1729,Z3651,Z1729,Z1729⟩⟩,⟨⟨Z477,Z2299,Z3972,Z477⟩,⟨(R u96 Z796 96),(R u60 Z2655 60),Z4134,(R u96 Z796 96)⟩,⟨Z1447,(R (R Z3262 u123 123) u128 128),Z1447,Z1447⟩,⟨Z1869,Z3746,Z1869,Z1869⟩⟩,⟨⟨Z538,Z2368,(R Z4011 u86 86),Z538⟩,⟨Z928,Z2768,Z4157,Z928⟩,⟨(R u96 Z1527 96),Z3337,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3854,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z2067 57),Z3864,(R u65 Z19 65)⟩,⟨Z570,Z2404,Z4017,Z570⟩,⟨(R u84 Z952 84),(R (R Z2805 u86 86) u120 120),(R Z4164 u120 120),(R u84 Z952 84)⟩,⟨(R u96 Z1539 96),Z3386,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2195,Z3922,(R u71 (R u65 Z115 65) 71)⟩,⟨Z678,(R u57 Z2490 57),Z4052,Z678⟩,⟨(R Z1310 u58 58),(R (R u57 Z2929 57) u58 58),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z1598,Z3569,Z1598,Z1598⟩⟩,⟨⟨Z440,(R u60 Z2243 60),Z3955,Z440⟩,⟨(R u71 Z749 71),Z2610,Z4113,(R u71 Z749 71)⟩,⟨Z1397,(R u57 Z3118 57),Z1397,Z1397⟩,⟨Z1787,Z3670,Z1787,Z1787⟩⟩,⟨⟨Z493,Z2336,Z3978,Z493⟩,⟨(R u1 Z823 1),(R u84 Z2677 84),Z4140,(R u1 Z823 1)⟩,⟨(R (R Z1499 u89 89) u125 125),(R u64 (R u60 Z3276 60) 64),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u37 Z1910 37),Z3769,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2126,Z3875,(R u65 Z26 65)⟩,⟨Z597,Z2420,Z4029,Z597⟩,⟨(R u88 (R u84 Z1008 84) 88),Z2829,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1564,Z3425,Z1564,Z1564⟩⟩,⟨⟨(R Z164 u20 20),Z2223,Z3930,(R Z164 u20 20)⟩,⟨Z700,Z2541,Z4064,Z700⟩,⟨(R Z1335 u89 89),(R u122 (R u121 Z2980 121) 122),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3578,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z453,Z2258,Z3962,Z453⟩,⟨Z759,(R (R Z2642 u113 113) u123 123),(R Z4124 u120 120),Z759⟩,⟨(R u96 Z1421 96),(R Z3183 u58 58),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z1814,Z3712,Z1814,Z1814⟩⟩,⟨⟨Z512,Z2348,(R Z4001 u86 86),Z512⟩,⟨Z882,(R u101 Z2736 101),Z4147,Z882⟩,⟨Z1507,Z3321,Z1507,Z1507⟩,⟨(R u101 Z1940 101),Z3784,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2141 u58 58),Z3890,(R (R u65 Z34 65) u69 69)⟩,⟨Z605,Z2462,Z4040,Z605⟩,⟨(R u7 Z1141 7),(R u57 Z2920 57),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u96 Z1580 96),Z3439,(R u96 Z1580 96),(R u96 Z1580 96)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u60 Z2229 60),Z3938,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u7 Z710 7),(R Z2563 u58 58),(R Z4095 u120 120),(R u7 Z710 7)⟩,⟨Z1364,(R u60 (R u57 Z3000 57) 60),Z1364,Z1364⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3610,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z460,Z2267,Z3967,Z460⟩,⟨(R u96 Z787 96),Z2648,Z4131,(R u96 Z787 96)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z1834,Z3718,Z1834,Z1834⟩⟩,⟨⟨Z525,Z2365,(R Z4008 u86 86),Z525⟩,⟨(R u84 Z905 84),Z2762,Z4152,(R u84 Z905 84)⟩,⟨Z1519,Z3327,Z1519,Z1519⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3830,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2183,Z3904,(R u7 (R u1 Z89 1) 7)⟩,⟨Z635,(R Z2484 u128 128),Z4045,Z635⟩,⟨(R u57 Z1248 57),(R u57 Z2925 57),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u96 Z1586 96),Z3563,(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩,⟨⟨(R u7 Z339 7),Z2236,Z3949,(R u7 Z339 7)⟩,⟨(R u71 Z736 71),Z2594,Z4105,(R u71 Z736 71)⟩,⟨(R (R Z1390 u89 89) u123 123),(R u57 Z3012 57),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z1732,Z3653,Z1732,Z1732⟩⟩,⟨⟨Z478,(R u101 Z2311 101),Z3973,Z478⟩,⟨Z797,(R u60 Z2658 60),Z4135,Z797⟩,⟨Z1469,(R u64 (R u60 Z3265 60) 64),Z1469,Z1469⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3754,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z541,Z2369,(R Z4012 u86 86),Z541⟩,⟨Z932,Z2771,(R Z4158 u120 120),Z932⟩,⟨(R u96 Z1529 96),Z3339,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3858,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2070 57),Z3866,(R u65 Z21 65)⟩,⟨Z572,Z2414,Z4023,Z572⟩,⟨(R u88 (R u84 Z997 84) 88),Z2806,Z4167,(R u88 (R u84 Z997 84) 88)⟩,⟨(R u96 Z1542 96),Z3388,(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2217 u105 105) u123 123),Z3924,(R u71 (R u65 Z125 65) 71)⟩,⟨Z684,(R u57 Z2493 57),Z4056,Z684⟩,⟨(R Z1311 u58 58),(R u122 (R u121 Z2977 121) 122),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u96 (R u88 Z1634 88) 96),Z3570,(R u96 (R u88 Z1634 88) 96),(R u96 (R u88 Z1634 88) 96)⟩⟩,⟨⟨Z444,Z2250,(R Z3956 u120 120),Z444⟩,⟨(R u71 Z751 71),Z2615,Z4114,(R u71 Z751 71)⟩,⟨(R u60 Z1398 60),(R u57 Z3123 57),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z1788,Z3707,Z1788,Z1788⟩⟩,⟨⟨Z496,Z2340,Z3979,Z496⟩,⟨(R u65 Z849 65),(R u84 Z2683 84),Z4142,(R u65 Z849 65)⟩,⟨Z1500,(R u64 (R u60 Z3281 60) 64),Z1500,Z1500⟩,⟨(R u101 Z1932 101),Z3776,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2135,Z3876,(R u65 Z31 65)⟩,⟨Z598,Z2427,(R Z4030 u120 120),Z598⟩,⟨(R u88 (R u84 Z1014 84) 88),Z2843,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1565,Z3428,Z1565,Z1565⟩⟩,⟨⟨(R u84 Z181 84),Z2224,(R Z3931 u120 120),(R u84 Z181 84)⟩,⟨Z701,Z2544,Z4086,Z701⟩,⟨Z1341,(R u122 (R u121 Z2981 121) 122),Z1341,Z1341⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3579,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z455,Z2260,Z3963,Z455⟩,⟨Z769,(R (R Z2644 u113 113) u123 123),(R Z4125 u120 120),Z769⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z3208 u125 125) u128 128),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z1817,Z3713,Z1817,Z1817⟩⟩,⟨⟨Z515,Z2353,(R Z4004 u86 86),Z515⟩,⟨Z884,(R u101 Z2742 101),Z4148,Z884⟩,⟨Z1510,Z3322,Z1510,Z1510⟩,⟨(R u101 Z1941 101),Z3786,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2143 u58 58),Z3897,(R u1 Z38 1)⟩,⟨Z609,Z2463,Z4041,Z609⟩,⟨(R u7 Z1146 7),(R u57 Z2921 57),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u96 Z1582 96),Z3456,(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩,⟨⟨(R u71 Z327 71),(R u60 Z2233 60),Z3939,(R u71 Z327 71)⟩,⟨(R u7 Z713 7),(R Z2565 u58 58),(R Z4096 u120 120),(R u7 Z713 7)⟩,⟨Z1365,(R u60 (R u57 Z3001 57) 60),Z1365,Z1365⟩,⟨Z1726,Z3620,Z1726,Z1726⟩⟩,⟨⟨Z467,(R u37 Z2278 37),Z3970,Z467⟩,⟨(R u96 Z790 96),(R u60 Z2649 60),Z4132,(R u96 Z790 96)⟩,⟨(R u96 Z1432 96),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z1839,Z3722,Z1839,Z1839⟩⟩,⟨⟨Z526,Z2366,(R Z4009 u86 86),Z526⟩,⟨(R Z915 u86 86),Z2765,Z4153,(R Z915 u86 86)⟩,⟨Z1520,Z3328,Z1520,Z1520⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3833,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2191,Z3906,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z647 u69 69),(R Z2485 u128 128),(R Z4046 u120 120),(R Z647 u69 69)⟩,⟨(R u57 Z1251 57),(R u57 Z2926 57),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u96 Z1589 96),Z3564,(R u96 Z1589 96),(R u96 Z1589 96)⟩⟩,⟨⟨Z410,(R u60 Z2237 60),Z3951,Z410⟩,⟨(R u71 Z745 71),Z2597,Z4108,(R u71 Z745 71)⟩,⟨(R (R Z1391 u89 89) u123 123),(R u57 Z3015 57),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z1735,Z3663,Z1735,Z1735⟩⟩,⟨⟨Z479,(R u101 Z2317 101),Z3974,Z479⟩,⟨(R u96 Z800 96),Z2659,(R Z4136 u120 120),(R u96 Z800 96)⟩,⟨Z1470,(R u64 (R u60 Z3269 60) 64),Z1470,Z1470⟩,⟨(R u101 Z1892 101),Z3755,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z543,Z2371,(R (R Z4013 u86 86) u120 120),Z543⟩,⟨(R Z940 u20 20),Z2773,Z4160,(R Z940 u20 20)⟩,⟨(R u96 Z1530 96),Z3351,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3859,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2074 57),Z3868,(R u65 Z23 65)⟩,⟨Z593,Z2415,Z4025,Z593⟩,⟨(R u88 (R u84 Z1001 84) 88),Z2807,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1551 u86 86),Z3390,(R Z1551 u86 86),(R Z1551 u86 86)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2219 u105 105) u123 123),Z3926,(R u71 (R u65 Z126 65) 71)⟩,⟨Z697,(R u57 Z2497 57),Z4058,Z697⟩,⟨(R Z1312 u58 58),(R u122 (R u121 Z2978 121) 122),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R u96 Z1655 96) u128 128),Z3572,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩⟩,⟨⟨Z450,Z2254,Z3959,Z450⟩,⟨Z754,Z2616,Z4116,Z754⟩,⟨(R u60 Z1404 60),(R u57 Z3124 57),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z1799,Z3708,Z1799,Z1799⟩⟩,⟨⟨Z499,Z2341,(R Z3999 u86 86),Z499⟩,⟨Z864,(R u37 Z2719 37),(R Z4143 u120 120),Z864⟩,⟨Z1505,(R u64 (R Z3288 u32 32) 64),Z1505,Z1505⟩,⟨(R u101 Z1933 101),Z3778,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2138 u58 58),Z3880,(R u65 Z32 65)⟩,⟨Z599,Z2434,Z4033,Z599⟩,⟨(R u84 Z1020 84),(R (R Z2855 u87 87) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1566,Z3433,Z1566,Z1566⟩⟩,⟨⟨(R u84 Z187 84),(R u60 Z2226 60),(R Z3932 u120 120),(R u84 Z187 84)⟩,⟨Z702,Z2560,Z4090,Z702⟩,⟨Z1358,(R u122 (R u121 Z2982 121) 122),Z1358,Z1358⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3589,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z456,Z2262,Z3964,Z456⟩,⟨Z771,(R (R Z2646 u113 113) u123 123),Z4128,Z771⟩,⟨(R u96 Z1426 96),Z3211,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z1818,Z3715,Z1818,Z1818⟩⟩,⟨⟨Z519,Z2356,(R Z4005 u86 86),Z519⟩,⟨(R u84 Z892 84),Z2753,(R Z4149 u120 120),(R u84 Z892 84)⟩,⟨Z1517,Z3324,Z1517,Z1517⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3820,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2165 u105 105),Z3898,(R u1 Z39 1)⟩,⟨Z628,Z2472,Z4042,Z628⟩,⟨(R u57 Z1239 57),(R u57 Z2922 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u96 Z1583 96),Z3469,(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),Z2234,(R Z3941 u86 86),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87)⟩,⟨(R u7 Z722 7),(R Z2567 u58 58),Z4102,(R u7 Z722 7)⟩,⟨(R Z1388 u89 89),(R u60 (R u57 Z3002 57) 60),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z1727,Z3635,Z1727,Z1727⟩⟩,⟨⟨Z469,(R u37 Z2291 37),Z3971,Z469⟩,⟨(R u96 Z794 96),(R u60 Z2652 60),Z4133,(R u96 Z794 96)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z1868,Z3733,Z1868,Z1868⟩⟩,⟨⟨Z529,Z2367,(R Z4010 u86 86),Z529⟩,⟨Z917,Z2766,(R Z4154 u120 120),Z917⟩,⟨(R Z1524 u32 32),Z3331,(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3841,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2193,Z3908,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z651 u69 69),(R Z2486 u128 128),Z4048,(R Z651 u69 69)⟩,⟨Z1288,(R u57 Z2927 57),Z1288,Z1288⟩,⟨Z1592,Z3566,Z1592,Z1592⟩⟩,⟨⟨(R u65 Z415 65),(R u60 Z2239 60),Z3952,(R u65 Z415 65)⟩,⟨(R u71 Z746 71),Z2601,Z4109,(R u71 Z746 71)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u60 (R Z3076 u58 58) 60),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z1761,Z3665,Z1761,Z1761⟩⟩,⟨⟨Z480,Z2329,Z3975,Z480⟩,⟨(R u96 Z803 96),(R u60 Z2661 60),Z4138,(R u96 Z803 96)⟩,⟨(R (R Z1495 u89 89) u125 125),(R u64 (R u60 Z3270 60) 64),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u101 Z1901 101),Z3756,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z545,Z2380,(R Z4015 u86 86),Z545⟩,⟨(R u84 Z945 84),(R (R Z2801 u86 86) u120 120),Z4161,(R u84 Z945 84)⟩,⟨Z1536,Z3353,Z1536,Z1536⟩,⟨Z2048,Z3861,Z2048,Z2048⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2216689 ok2216689)
