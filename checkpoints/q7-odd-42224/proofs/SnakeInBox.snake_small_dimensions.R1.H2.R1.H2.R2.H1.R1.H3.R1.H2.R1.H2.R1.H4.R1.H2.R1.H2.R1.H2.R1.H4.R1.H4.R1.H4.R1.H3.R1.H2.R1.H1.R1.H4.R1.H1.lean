import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2472809 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15436144742) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11208532105) (lf 6241787981) (lf 141303419347121)) (node (node (lf 1187857) (lf 1695796) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 53332287234073) (lf 70926620958785)) (node (node (lf 84122774184073) (lf 123158724870216) (lf 84122774184073) (lf 84122774184073)) (lf 33539064504349) (lf 106390194929471084095537232) (lf 3211559)) (node (lf 18144022470681) (lf 96718788228421268288176160) (lf 1925227) (lf 3318163))) (node (node (node (lf 10000343173) (lf 13892780056) (lf 10000343173) (lf 10000343173)) (lf 58826892337187) (lf 909391) (lf 2039991)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 16174817457) (lf 136904298930329) (lf 141304224686273)) (node (node (lf 87421711769747) (lf 16643981391) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021021) (lf 1876069) (lf 3424565)) (node (lf 106113677910173) (lf 1614019) (lf 132507057873069) (lf 3441003))) (node (node (node (lf 1630343) (lf 10469629980) (lf 1630343) (lf 1630343)) (lf 90673421238059478307602444) (lf 132505178579089) (lf 14020102025498287898684)) (node (node (lf 86321931657349) (lf 136351925076026) (lf 86321931657349) (lf 86321931657349)) (lf 105015642742935) (lf 14832853149) (lf 3449251)) (node (node (lf 18143888236557) (lf 136354475212896) (lf 18143888236557) (lf 18143888236557)) (lf 69823350956087) (lf 1612349146718330950) (lf 3440961)) (node (lf 1335331) (lf 7896134315035445444742) (lf 1957999) (lf 3506553))) (node (node (node (lf 95117487743109) (lf 13892943916) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 120960776175764) (lf 140203773386943)) (node (node (lf 100615582834835) (lf 1695939) (lf 100615582834835) (lf 100615582834835)) (lf 1414164371881811994) (lf 69825498701855) (lf 3227927)) (node (node (lf 2214846491) (lf 139654620758136) (lf 2214846491) (lf 2214846491)) (lf 140200686117047) (lf 132506789404901) (lf 3195211)) (node (lf 15369281669) (lf 8560262138234951729288) (lf 8855513644349823500462) (lf 10470088732)))) (node (node (node (node (lf 1597573) (lf 16912449543) (lf 1597573) (lf 1597573)) (lf 11879620745) (lf 14027432133) (lf 8892402629997261095088)) (node (node (lf 5436088337) (lf 15435874356) (lf 5436088337) (lf 5436088337)) (lf 11216124826914795126800) (lf 14564384969) (lf 141304359002353)) (node (node (lf 88520954912905) (lf 136352864600136) (lf 88520954912905) (lf 88520954912905)) (lf 35738221977629) (lf 106390194929469984315408416) (lf 3326247)) (node (lf 53330676293663) (lf 141300197744829) (lf 16040960235) (lf 3440993))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 1958095) (lf 1892567)) (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (lf 31339638464533) (lf 6376104027) (lf 141303956119745)) (node (node (lf 120407060603027) (lf 17046683727) (lf 120407060603027) (lf 120407060603027)) (lf 139100905906333) (lf 130307766132901) (lf 3408183)) (node (lf 88521223381137) (lf 11953940561512599404548) (lf 139104396091621) (lf 3375473))) (node (node (node (lf 9739988966106397196292) (lf 125354795368476) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 130303739125925) (lf 8855446076609906966728) (lf 139104127525053)) (node (node (lf 702645114753925252) (lf 109964048269376) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737953558581) (lf 15101304989) (lf 3178761)) (node (node (lf 103914654638235) (lf 131956697071716) (lf 103914654638235) (lf 103914654638235)) (lf 34638576148511) (lf 16040911047) (lf 3547567)) (node (lf 11476967587) (lf 57729796874311) (lf 69826572574823) (lf 3391869))) (node (node (node (lf 918820095555379332) (lf 126455380754476) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040468655) (lf 1540279456911376406) (lf 70927023841377)) (node (node (lf 100615985488019) (lf 15033983072) (lf 100615985488019) (lf 100615985488019)) (lf 105015911211163) (lf 105785658223678075989245982) (lf 3424537)) (node (lf 86441664369572614550798358) (lf 105015911309471) (lf 132506789404873) (lf 3440973)) (node (lf 56628540137507) (lf 12175328519692063703106) (lf 62129856913489) (lf 12214255623)))) (node (node (node (node (lf 1597587) (lf 94568200896536) (lf 1597587) (lf 1597587)) (lf 127555161342116) (lf 15906480325) (lf 991333)) (node (node (lf 11879456909) (lf 17046683700) (lf 11879456909) (lf 11879456909)) (lf 16174686383) (lf 136903762043033) (lf 141304358969569)) (node (node (lf 972861642219094152) (lf 14362992726) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723839311901) (lf 141302345474257) (lf 3506477)) (node (lf 35736342732817) (lf 869299194305052832) (lf 1941613) (lf 3539297))) (node (node (node (lf 7231862348606289805445) (lf 139648178307096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167022243) (lf 62128917192781) (lf 2039929)) (node (node (lf 29138736029715) (lf 13087752250) (lf 29138736029715) (lf 29138736029715)) (lf 34638441930791) (lf 122060556427418) (lf 9482770504547611443392)) (node (node (lf 120409073901723) (lf 126458199326806) (lf 120409073901723) (lf 120409073901723)) (lf 1135012671898615964) (lf 129757943210148) (lf 3522871)) (node (lf 123708011454621) (lf 13490495621) (lf 139104396091565) (lf 3482023))) (node (node (node (lf 10268844169) (lf 138548935098396) (lf 10268844169) (lf 10268844169)) (lf 8707709976289488486540) (lf 14832836805) (lf 139104060407996)) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023607) (lf 14832738461) (lf 3244303)) (node (node (lf 103914654638229) (lf 131956831289446) (lf 103914654638229) (lf 103914654638229)) (lf 69823216672815) (lf 66527500755045) (lf 3227975)) (node (lf 29140078338083) (lf 114912455614661) (lf 69826438291503) (lf 3383707))) (node (node (node (lf 1187975) (lf 139649520484396) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 1777753) (lf 70927023808577)) (node (node (lf 7896026205551489900678) (lf 16643981379) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103366643761306) (lf 140202833862815) (lf 3244315)) (node (lf 14966595743) (lf 7084410014100092207262) (lf 16175145189) (lf 3424599)) (node (lf 11745419427) (lf 1925325) (lf 111225898279995991999184944) (lf 1597575)))) (node (node (node (node (lf 4630585349) (lf 105563317338136) (lf 4630585349) (lf 4630585349)) (lf 127555161325704) (lf 8707854109071898083468) (lf 827445)) (node (node (lf 11879587985) (lf 109963377180726) (lf 11879587985) (lf 11879587985)) (lf 16174686381) (lf 16711885001) (lf 141304224751857)) (node (node (lf 32437673631771) (lf 15302516836) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187741) (lf 9445746397716005191840) (lf 3522863)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 68727060930605) (lf 3424615))) (node (node (node (lf 581639) (lf 102265050841116) (lf 581639) (lf 581639)) (lf 1417261) (lf 62128917192721) (lf 17249018073)) (node (node (lf 29139004465157) (lf 123157785346106) (lf 29139004465157) (lf 29139004465157)) (lf 1396149973103861798) (lf 68725987057693) (lf 3293443)) (node (node (lf 981886983952629915) (lf 139652339056726) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738356244511) (lf 1892455) (lf 3522875)) (node (lf 123708011454609) (lf 8412634141899923931268) (lf 139104127393965) (lf 3375481))) (node (node (node (lf 1155085) (lf 102266124582956) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 14765719748) (lf 1720445434923434046)) (node (node (lf 47832447049751) (lf 136352327729216) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119897) (lf 53332690034775) (lf 3457297)) (node (node (lf 8117414157133615939724) (lf 136355548954736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691405471) (lf 66527500755017) (lf 3424585)) (node (lf 15369281699) (lf 119311039013001) (lf 132507192058031) (lf 3506559))) (node (node (node (lf 1433759) (lf 548916) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 66526426882121) (lf 70926889590849)) (node (node (lf 84628054252196339615170568) (lf 17047249022) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35738222026797) (lf 9371954918370892693662) (lf 3490077)) (node (lf 14966579351) (lf 1581121) (lf 16712081641) (lf 3391835)) (node (lf 15503581351) (lf 1925315) (lf 132507192107241) (lf 14362402902))))) (node (node (node (node (node (lf 1106053) (lf 16107233392) (lf 1106053) (lf 1106053)) (lf 11879637129) (lf 7315529805) (lf 132507057660081)) (node (node (lf 2214731785) (lf 14362001460) (lf 2214731785) (lf 2214731785)) (lf 62126769446957) (lf 66526963769369) (lf 70926084087873)) (node (node (lf 88520954929289) (lf 125357748158536) (lf 88520954929289) (lf 88520954929289)) (lf 68723570860085) (lf 106389051217826615441096736) (lf 3227943)) (node (lf 35736342749213) (lf 96718788228421268019740704) (lf 7315742763) (lf 3342687))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 58827831877675) (lf 1712335) (lf 2089191)) (node (node (lf 1234000593027235859) (lf 125356540198966) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 16174686353) (lf 136903761928345) (lf 141304224555201)) (node (node (lf 102815008792731) (lf 16644694136) (lf 102815008792731) (lf 102815008792731)) (lf 106115557073053) (lf 59930162274341) (lf 3506485)) (node (lf 106113677910169) (lf 1630403) (lf 139104127639781) (lf 3457387))) (node (node (node (lf 1122313) (lf 13892812828) (lf 1122313) (lf 1122313)) (lf 97318390292645) (lf 132506252353737) (lf 141304224653533)) (node (node (lf 10537345173) (lf 138550948364346) (lf 10537345173) (lf 10537345173)) (lf 12819292327) (lf 139103053766813) (lf 3514795)) (node (node (lf 85835946946058649289785356) (lf 138553498501216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 69823350956079) (lf 1612349146718330918) (lf 3473729)) (node (lf 2885984291) (lf 8486430125394151096454) (lf 62129856929895) (lf 3539321))) (node (node (node (lf 95118293082253) (lf 117659287601196) (lf 95118293082253) (lf 95118293082253)) (lf 91277957943850287122169894) (lf 1761367) (lf 1153061708313116862)) (node (node (lf 100615985504407) (lf 14362001475) (lf 100615985504407) (lf 100615985504407)) (lf 1414164371814563866) (lf 69825364451415) (lf 3293463)) (node (node (lf 4228128799) (lf 139654889193596) (lf 4228128799) (lf 4228128799)) (lf 140200686117039) (lf 136904835916005) (lf 3244363)) (node (lf 1026915284114751620) (lf 8560262142083443769480) (lf 9372026984762365821102) (lf 11543830572)))) (node (node (node (node (lf 1204359) (lf 16912539772) (lf 1204359) (lf 1204359)) (lf 15637815461) (lf 14832771277) (lf 9445818464106941382832)) (node (node (lf 82209907429036952849055752) (lf 16107044916) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702701) (lf 16711885015) (lf 141304359002337)) (node (node (lf 119307280490633) (lf 138551887888456) (lf 119307280490633) (lf 119307280490633)) (lf 68723839311925) (lf 123710025212121) (lf 3309867)) (node (lf 18143888220177) (lf 141300197744817) (lf 15906726059) (lf 3473761))) (node (node (node (lf 11074183301) (lf 131951596797976) (lf 11074183301) (lf 11074183301)) (lf 129205167038635) (lf 1712209) (lf 1892535)) (node (node (lf 84672462880915) (lf 138550679928886) (lf 84672462880915) (lf 84672462880915)) (lf 3825639445) (lf 6376087579) (lf 141303419248833)) (node (node (lf 120409073885339) (lf 17047347326) (lf 120409073885339) (lf 120409073885339)) (lf 864795044787617948) (lf 128108474179749) (lf 3424567)) (node (lf 106113677893785) (lf 13758963909) (lf 132507057823949) (lf 3408241))) (node (node (node (lf 9731907717) (lf 126454307012636) (lf 9731907717) (lf 9731907717)) (lf 6936768500368374268044) (lf 8265082710607389065360) (lf 140754468831452)) (node (node (lf 1237015) (lf 12885549120) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 139103322218701) (lf 3227913)) (node (node (lf 121506840682651) (lf 136354743648356) (lf 121506840682651) (lf 121506840682651)) (lf 69823216705591) (lf 1071984270166769830) (lf 3227973)) (node (lf 11476983971) (lf 99135754527527676485877828) (lf 62129856897071) (lf 3416479))) (node (node (node (lf 918828891648401540) (lf 131952938975276) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745452199) (lf 12617996333166656798742) (lf 70927023841345)) (node (node (lf 118209782210711) (lf 15302418532) (lf 118209782210711) (lf 118209782210711)) (lf 104466222637226) (lf 123710025195735) (lf 3490073)) (node (lf 10805829787) (lf 140200551866543) (lf 16175145191) (lf 3178833)) (node (lf 56628540203047) (lf 1695949) (lf 70926084202545) (lf 12214919222)))) (node (node (node (node (lf 1597603) (lf 10200973336) (lf 1597603) (lf 1597603)) (lf 1044931881714614408) (lf 13758931085) (lf 991285)) (node (node (lf 10805715081) (lf 102266795671606) (lf 10805715081) (lf 10805715081)) (lf 132504104607919) (lf 15101272265) (lf 141304358969537)) (node (node (lf 972865490711134344) (lf 15033172047) (lf 972865490711134344) (lf 972865490711134344)) (lf 33538661785629) (lf 123709622460577) (lf 3522861)) (node (lf 53328528777233) (lf 1153027620231151792) (lf 62129722712109) (lf 3375461))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (lf 837765199746654370) (lf 62128917192777) (lf 8121032761)) (node (node (lf 15944596496389) (lf 109963645616186) (lf 15944596496389) (lf 15944596496389)) (lf 34638441930775) (lf 1810525) (lf 3195139)) (node (node (lf 120409073868947) (lf 131955757547606) (lf 120409073868947) (lf 120409073868947)) (lf 1564735) (lf 127558718357668) (lf 3359035)) (node (lf 106113677861009) (lf 15369609413) (lf 132507057627309) (lf 3506545))) (node (node (node (lf 13490069641) (lf 139648446742556) (lf 13490069641) (lf 13490069641)) (lf 8707709974640019669132) (lf 14832836757) (lf 2089087)) (node (node (lf 47830836387863) (lf 125357211287616) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136281) (lf 16980353181) (lf 3260687)) (node (node (lf 6936696433977169445004) (lf 136354877866086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216672799) (lf 57731273498697) (lf 3342663)) (node (lf 29140078338053) (lf 119311039013063) (lf 110620845065368920025317422) (lf 3408255))) (node (node (node (lf 1302673) (lf 12214255668) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 53332287348809) (lf 70927023743073)) (node (node (lf 7896026205551422750854) (lf 16644595832) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104466155389082) (lf 122610245099679) (lf 3277083)) (node (lf 10671579287) (lf 9371810785588751483038) (lf 136904835899593) (lf 3473751)) (node (lf 12282290339) (lf 1794255) (lf 111225344864161882050265136) (lf 13422878792)))) (node (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (lf 1400875) (lf 663631) (lf 2089209)) (node (node (lf 14027071633) (lf 12214460470) (lf 14027071633) (lf 14027071633)) (lf 132504104607917) (lf 14564270233) (lf 141304224751841)) (node (node (lf 32437539397651) (lf 15436734566) (lf 32437539397651) (lf 32437539397651)) (lf 139101174472891) (lf 9445746397716005126304) (lf 3178801)) (node (lf 53330676293649) (lf 1153027620096835744) (lf 62129722466349) (lf 3457383))) (node (node (node (lf 1122439) (lf 105563585773596) (lf 1122439) (lf 1122439)) (lf 26941055131661) (lf 101553901283135817486237712) (lf 16712016089)) (node (node (lf 86321931657363) (lf 125356808634426) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973103861782) (lf 15101305051) (lf 3318163)) (node (node (lf 981886983952621714) (lf 125359358771296) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956091) (lf 61029942616103) (lf 3350935)) (node (lf 7084274890716363292816) (lf 1630279) (lf 9298240007368016167116) (lf 3424633))) (node (node (node (lf 24740957921293) (lf 105564659515436) (lf 24740957921293) (lf 24740957921293)) (lf 7449485359) (lf 14765719700) (lf 1720445434923302974)) (node (node (lf 84022336846697872777953286) (lf 138551351017536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524816023577) (lf 69825498701915) (lf 3490065)) (node (node (lf 8117414155484147122316) (lf 138554572243056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140200686117051) (lf 66527500738633) (lf 3457353)) (node (lf 125905692565667) (lf 128107668906121) (lf 140203907735727) (lf 3539327))) (node (node (node (lf 1695903) (lf 1597492) (lf 1695903) (lf 1695903)) (lf 35737416622125) (lf 48934106505241) (lf 70926889525345)) (node (node (lf 84628054252200188107210760) (lf 13422420040) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35738222026781) (lf 9371950412022486253726) (lf 3522845)) (node (lf 14966841503) (lf 96716463925156082222497824) (lf 16175145161) (lf 3211615)) (node (lf 15503646887) (lf 1925339) (lf 132507192107217) (lf 15033171975))))) (node (node (node (node (node (lf 1204357) (lf 16643981319) (lf 1204357) (lf 1204357)) (lf 15637815463) (lf 7315497029) (lf 9445818464107210014928)) (node (node (lf 5435957257) (lf 15033172020) (lf 5435957257) (lf 5435957257)) (lf 62125695672337) (lf 66526426767385) (lf 116061638510497148659695712)) (node (node (lf 119307817394327) (lf 126457259802696) (lf 119307817394327) (lf 119307817394327)) (lf 33539064438813) (lf 106390194929471084095537184) (lf 3260711)) (node (lf 53328528793629) (lf 96718788228420168508112928) (lf 7449960491) (lf 3375457))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 10994736874783114616866) (lf 1695943) (lf 2089175)) (node (node (lf 10134659219) (lf 126456051843126) (lf 10134659219) (lf 10134659219)) (lf 132504104607889) (lf 9150593986187843141784) (lf 141303956250849)) (node (node (lf 120407194837147) (lf 16912449615) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472877) (lf 13134568226422339960868) (lf 3522869)) (node (lf 123705863954585) (lf 1613893) (lf 130307900350637) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 117658213859356) (lf 40133852209157) (lf 40133852209157)) (lf 130304007577771) (lf 132505178546321) (lf 141304224653501)) (node (node (lf 10268876933) (lf 139650460008506) (lf 10268876933) (lf 10268876933)) (lf 12282290327) (lf 15101305037) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 139653010145376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956063) (lf 1612345848116068390) (lf 3506497)) (node (lf 2886000675) (lf 8486466157489704943750) (lf 69826572574827) (lf 3187075))) (node (node (node (lf 95118293049477) (lf 123156845821996) (lf 95118293049477) (lf 95118293049477)) (lf 11879702699) (lf 1540282755513507910) (lf 2105473)) (node (node (lf 118208171548823) (lf 14362894422) (lf 118208171548823) (lf 118208171548823)) (lf 105016045559979) (lf 69825364418591) (lf 3375385)) (node (lf 2080595991) (lf 140200686117023) (lf 128108608659657) (lf 3293515)) (node (lf 1368103) (lf 8560262142083443753096) (lf 9372022478413690945710) (lf 425991)))) (node (node (node (node (lf 1335431) (lf 17046757502) (lf 1335431) (lf 1335431)) (lf 15637815433) (lf 15906513101) (lf 9445818463007429755056)) (node (node (lf 9731940489) (lf 16643981364) (lf 9731940489) (lf 9731940489)) (lf 132503030849709) (lf 14564384921) (lf 141304359002305)) (node (node (lf 720660063086346376) (lf 139651399532616) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738221912093) (lf 123709890961617) (lf 3375405)) (node (lf 35736342732825) (lf 141300197728433) (lf 16040943787) (lf 3490145))) (node (node (node (lf 13221666949) (lf 136349643374616) (lf 13221666949) (lf 13221666949)) (lf 102816082649251) (lf 53331750395977) (lf 1761463)) (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (lf 11363464596172608667668) (lf 1558297154291458074) (lf 9482770506747171700960)) (node (node (lf 102815008776339) (lf 123159664394326) (lf 102815008776339) (lf 102815008776339)) (lf 1135012671898730652) (lf 130307497435301) (lf 3473719)) (node (lf 123705863938201) (lf 125907840344261) (lf 132507057823917) (lf 3441009))) (node (node (node (lf 10268778629) (lf 131951865233436) (lf 10268778629) (lf 10268778629)) (lf 8707709976289488486564) (lf 8855378520966094717072) (lf 140754468831420)) (node (node (lf 30238247673875) (lf 13893107776) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136309) (lf 139103322218653) (lf 3162383)) (node (node (lf 103914386186389) (lf 138553766936676) (lf 103914386186389) (lf 103914386186389)) (lf 69823216705583) (lf 1908841) (lf 3162439)) (node (lf 93469629776035) (lf 99135754527527676485877768) (lf 69826572574767) (lf 3441021))) (node (node (node (lf 918828892453707908) (lf 136350985551916) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226795) (lf 1540282755446259734) (lf 70927023808625)) (node (node (lf 6715326495144419672198) (lf 15436636262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104466222637210) (lf 140202833862875) (lf 3522841)) (node (lf 10805829783) (lf 140200551866527) (lf 136905372803301) (lf 3244369)) (node (lf 10846928735012479320070) (lf 1679555) (lf 62129722695761) (lf 12483354682)))) (node (node (node (node (lf 873787397950718084) (lf 100065759117336) (lf 873787397950718084) (lf 873787397950718084)) (lf 127554490237064) (lf 15906611405) (lf 1024101)) (node (node (lf 11879456905) (lf 105565330604086) (lf 11879456905) (lf 11879456905)) (lf 12953460909) (lf 16711950553) (lf 141304358904001)) (node (node (lf 972865490711117960) (lf 15034081376) (lf 972865490711117960) (lf 972865490711117960)) (lf 68723570810925) (lf 9445746397716005191888) (lf 3359023)) (node (lf 53330676293661) (lf 1153027620231151776) (lf 68727060930661) (lf 3359079))) (node (node (node (lf 188423) (lf 10469408796) (lf 188423) (lf 188423)) (lf 1053937981860438178) (lf 53331750363153) (lf 13872528070709319761976)) (node (node (lf 29139004497941) (lf 13893058618) (lf 29139004497941) (lf 29139004497941)) (lf 31339772698647) (lf 53332555816989) (lf 3227907)) (node (node (lf 837756402579759250) (lf 136353804124246) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356244535) (lf 129757741613220) (lf 3391803)) (node (lf 123705863905425) (lf 13758931077) (lf 139104127590605) (lf 3539313))) (node (node (node (lf 13490135177) (lf 11543150636) (lf 13490135177) (lf 13490135177)) (lf 8707709976289488437388) (lf 14564237461) (lf 70927023595583)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542169) (lf 139103053652125) (lf 3293455)) (node (node (lf 8117288054694580748428) (lf 138553901154406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691405495) (lf 66528037642343) (lf 3375433)) (node (lf 55528894341157) (lf 128107668906181) (lf 132507192090855) (lf 3441023))) (node (node (node (lf 1433745) (lf 12482723892) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 66526963769431) (lf 70927023743041)) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 140202699612319) (lf 3375389)) (node (lf 12819095707) (lf 9371810785588483047582) (lf 16712016101) (lf 3490135)) (node (lf 15503515811) (lf 1925327) (lf 111225898279995991730552880) (lf 1695879)))) (node (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (lf 32438747504683) (lf 647239) (lf 2040039)) (node (node (lf 14027202705) (lf 13893025846) (lf 14027202705) (lf 14027202705)) (lf 132503030833297) (lf 16711884953) (lf 141304224751809)) (node (node (lf 50031738724379) (lf 16107044943) (lf 50031738724379) (lf 50031738724379)) (lf 103916399599773) (lf 9445746397715736690848) (lf 3375413)) (node (lf 87045020344130017658339344) (lf 565315) (lf 132507057873125) (lf 3506535))) (node (node (node (lf 1237127) (lf 13087506460) (lf 1237127) (lf 1237127)) (lf 59926672416805) (lf 132505178579145) (lf 140754200363224)) (node (node (lf 10268876947) (lf 126456320278586) (lf 10268876947) (lf 10268876947)) (lf 1396146674501730326) (lf 139103322218715) (lf 3350935)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 35738356211759) (lf 57731273252903) (lf 3375425)) (node (lf 8264866511433774596240) (lf 56630687899719) (lf 8855504637150434525356) (lf 3449251))) (node (node (node (lf 24740957888517) (lf 13087637548) (lf 24740957888517) (lf 24740957888517)) (lf 3154468903) (lf 14497120404) (lf 14093889002892771967038)) (node (node (lf 84023517438318590189256710) (lf 139650862661696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11584834534455803985946) (lf 69825498701911) (lf 3522835)) (node (node (lf 8117414157133615890572) (lf 139654083887216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691372719) (lf 66528037642313) (lf 3490121)) (node (lf 11611185285) (lf 8560262142083443769540) (lf 140203773485231) (lf 3244417))) (node (node (node (lf 1695919) (lf 13422362676) (lf 1695919) (lf 1695919)) (lf 62125695688749) (lf 66526426882073) (lf 70926621089889)) (node (node (lf 84628054252200188107194376) (lf 13893173320) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723839311931) (lf 1843297) (lf 3440927)) (node (lf 8191210140627843104918) (lf 96718788228421268288241712) (lf 16712016073) (lf 3244383)) (node (lf 8486322024707295297670) (lf 1053962173398220994) (lf 141303419347177) (lf 15033491552))))) (node (node (node (node (node (lf 1335429) (lf 16644104312) (lf 1335429) (lf 1335429)) (lf 15637733513) (lf 100344827939109294114897932) (lf 9445818464107210014896)) (node (node (lf 3288604689) (lf 15301640244) (lf 3288604689) (lf 3288604689)) (lf 62126769446929) (lf 15101272279) (lf 141304359002361)) (node (node (lf 119307280507017) (lf 131954818023496) (lf 119307280507017) (lf 119307280507017)) (lf 35738221977645) (lf 106390194929471083827036192) (lf 3309863)) (node (lf 35736342749209) (lf 106115691421873) (lf 1630363545496281130) (lf 3408225))) (node (node (node (lf 10000375941) (lf 125354526933016) (lf 10000375941) (lf 10000375941)) (lf 102816082665643) (lf 1827023) (lf 2089143)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 1794139) (lf 141303956250817)) (node (node (lf 102814874558611) (lf 16913129596) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472861) (lf 130307766132933) (lf 3359031)) (node (lf 123708011454623) (lf 42336097181701) (lf 139104127639725) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 123155772080156) (lf 40133852274697) (lf 40133852274697)) (lf 103915460059301) (lf 132506252353681) (lf 141304224522429)) (node (node (lf 10537312389) (lf 13087801408) (lf 10537312389) (lf 10537312389)) (lf 104465886920854) (lf 16980386013) (lf 3383707)) (node (node (lf 85837127663781805736230924) (lf 126459138850916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 34638576148527) (lf 13208364209916567142438) (lf 3522881)) (node (lf 11208532131) (lf 1646665) (lf 62129856929839) (lf 3219847))) (node (node (node (lf 112711552966797) (lf 125355869110316) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 1540282755513507862) (lf 70927023841393)) (node (node (lf 118209782161559) (lf 15033172035) (lf 118209782161559) (lf 118209782161559)) (lf 105016045559963) (lf 105785658228184424664121374) (lf 3408153)) (node (lf 6375596055) (lf 105015911309487) (lf 15638257893) (lf 3342667)) (node (lf 30239724199971) (lf 745549) (lf 1974385) (lf 1105972)))) (node (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (lf 96768164659336) (lf 14832738501) (lf 1024121)) (node (node (lf 10805715085) (lf 16912449588) (lf 10805715085) (lf 10805715085)) (lf 12953460911) (lf 123709622509721) (lf 141304358969585)) (node (node (lf 972865490711134356) (lf 14362001487) (lf 972865490711134356) (lf 972865490711134356)) (lf 68723839311917) (lf 123709890961569) (lf 3391789)) (node (lf 53328528777241) (lf 141300197630113) (lf 130857723322538) (lf 3514795))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 129205167055019) (lf 62127843418185) (lf 1144050660230742198)) (node (node (lf 15944596496403) (lf 105565599039546) (lf 15944596496403) (lf 15944596496403)) (lf 1499191) (lf 14832853147) (lf 9482770506746634698944)) (node (node (lf 120407194820755) (lf 125358687682646) (lf 120407194820755) (lf 120407194820755)) (lf 1135011022429847708) (lf 129757943210180) (lf 3506487)) (node (lf 106113677893777) (lf 15369576645) (lf 139104396091597) (lf 3457393))) (node (node (node (lf 13490004101) (lf 136349911810076) (lf 13490004101) (lf 13490004101)) (lf 8707655931444491223180) (lf 8855446076609906966672) (lf 140754468700348)) (node (node (lf 47830433718291) (lf 117660629778496) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558553) (lf 16980353229) (lf 3211535)) (node (node (lf 121506572230805) (lf 139653278580836) (lf 121506572230805) (lf 121506572230805)) (lf 69823216705567) (lf 62129454243941) (lf 3211591)) (node (lf 1351717) (lf 99135754527527676485861384) (lf 69826438324327) (lf 3359103))) (node (node (node (lf 9961593105864873607174) (lf 138550008840236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 999917878962077846) (lf 70927023808609)) (node (node (lf 7895918115861830975622) (lf 16107724912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855787295844155546) (lf 123710025195679) (lf 3195163)) (node (lf 12819112095) (lf 140200551833775) (lf 132506789388489) (lf 3359063)) (node (lf 10847144907794593103878) (lf 1794253) (lf 111225898279995991999184976) (lf 12886007872)))) (node (node (node (node (lf 2483101701) (lf 102264782405656) (lf 2483101701) (lf 2483101701)) (lf 127555161342088) (lf 14832738445) (lf 1024053)) (node (node (lf 14026940553) (lf 13087719478) (lf 14026940553) (lf 14026940553)) (lf 11879686289) (lf 15101272217) (lf 141304358772929)) (node (node (lf 1269787) (lf 15301640271) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 8302034753247350751392) (lf 3457327)) (node (lf 53328528744465) (lf 9445602264933595480224) (lf 62129722662957) (lf 3408231))) (node (node (node (lf 319495) (lf 100066027552796) (lf 319495) (lf 319495)) (lf 1053944579064430763) (lf 62127843385361) (lf 17249018089)) (node (node (lf 29138736029701) (lf 117660227125306) (lf 29138736029701) (lf 29138736029701)) (lf 34638307581975) (lf 53332555702301) (lf 3252619)) (node (node (lf 981871590655615122) (lf 138552827412566) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356244527) (lf 1062977070777794724) (lf 3506491)) (node (lf 123708011454617) (lf 15369543813) (lf 139104127590573) (lf 3252619))) (node (node (node (lf 7379382255801213173892) (lf 100067101294636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 14832672917) (lf 1720445434923434078)) (node (node (lf 47832446984211) (lf 131954281152576) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023605) (lf 1826911) (lf 3326223)) (node (node (lf 8117414157133615939732) (lf 139653412798566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405487) (lf 62129454243913) (lf 3408201)) (node (lf 11611185315) (lf 128106595131529) (lf 140203907735787) (lf 3473791))) (node (node (node (lf 1302663) (lf 12885426228) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 53332287348761) (lf 70927023611969)) (node (node (lf 84628054252200188107210772) (lf 16913031292) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738222026805) (lf 9371954918371161129118) (lf 3391773)) (node (lf 12819095703) (lf 9371806279240076607646) (lf 15638241481) (lf 3539287)) (node (lf 12282355879) (lf 1794243) (lf 111225898279994892218925104) (lf 14362001415)))) (node (node (node (node (lf 78582687194285503361908741) (lf 10201194520) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 32438613270563) (lf 778319) (lf 2040023)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 136904298930377) (lf 141304224686305)) (node (node (lf 10404368998033204142098) (lf 16107823216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021037) (lf 9445746396616225063072) (lf 3391797)) (node (lf 88521357631641) (lf 581699) (lf 139104396091627) (lf 3178857))) (node (node (node (lf 1368199) (lf 109961632350236) (lf 1368199) (lf 1368199)) (lf 90673421238059478307651596) (lf 132506252353741) (lf 2072701)) (node (node (lf 10537312403) (lf 131953878499386) (lf 10537312403) (lf 10537312403)) (lf 11437260579666835849238) (lf 16980353243) (lf 3375365)) (node (node (lf 18143888236565) (lf 131956428636256) (lf 18143888236565) (lf 18143888236565)) (lf 35738356211743) (lf 61029808136231) (lf 3408193)) (node (lf 8265006124671624773776) (lf 98531217785703672605851654) (lf 9298240007368015970476) (lf 3473785))) (node (node (node (lf 42334217805837) (lf 109962706092076) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 14765555860) (lf 1720444884026638398)) (node (node (lf 87421443301523) (lf 13423370312) (lf 87421443301523) (lf 87421443301523)) (lf 1414164371881812010) (lf 53332690001951) (lf 3211543)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (lf 106115691372703) (lf 13282160193960349040712) (lf 3539273)) (node (lf 15369347237) (lf 8560226109437932765320) (lf 9372026984762366017742) (lf 10201653272))) (node (node (node (lf 927837191354318982) (lf 647220) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446959) (lf 66526963769417) (lf 70926621089857)) (node (node (lf 88520954929301) (lf 117661166649416) (lf 88520954929301) (lf 88520954929301)) (lf 33539064504365) (lf 70925010329693) (lf 3326241)) (node (lf 1318945) (lf 96718788228421268288241696) (lf 9150666052579048063176) (lf 3277151)) (node (lf 11879637157) (lf 1679437) (lf 132507057856721) (lf 15301927012))))))
set_option maxRecDepth 524288 in
private def p2472809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b6621985f695af0a841cc4ad58b1a08d2569c2a300a6085a568c4d908c92b3e334865a8f77018c0d4815c8e971edc3a547ad8f761ef43d646cb8f6e1b2a566c557077a0f2c3b8c46515121d52360c6c10ee12b2e2d7864a95930a541c94109812600840848056958f1b943b7c7d10ede11a24fbc57913ed1d9e3b383e8931f263c1bf4ac5956e258a561c5910ca12b0625f84b0940b19f42198635140a1eea55fc4a30afa01541f0437b859e0cd41bd898f15692af624f863c9577034406689869573185c4b14ab78c2e2242559c5790aea2acc4ae4ab581aa0aea559c595129d2ac62ba8532955f0ef42a24aad89022a6a374c7bd0dd11bb64bd89608d8b1b14376498b85060b6c4c54aab8aea2aa630c894e8d9f1b3c0374aa78c322242552c3bd0a812a8e19983989543184c4b0497b8c262242363c6c701aa25ea4c5c67f13152a7e1328236953b1a040ca898a953710cc2844a9985f62a623b1c76307d12a660c6837e952f159c29841038206083a54ac06704a91bae3c786ea931326243744a778ace29da4ccc1a513312a4e24286349523159c1084a8f806a00dc15e4991860e2642546c3410cea0df2545c4bf08bd2a263e8876e950f029c2578136950b06cc14f83989507026403f4a818c2620d253fc565141129f60f083b70a6529ee0bf837e94f30d041be4a7783b214c253ac29100fd14ee29d865894e7031422e42a5854a0a4c03f4a718b92137432e4a6f85760ae406b81eb03d2261a536c4390bed29ae1398269042d29a618482c9145d299e1a582ba94cb17242f7476194a620b237cc76107d11b0e36186f886db0dac1b6807e94c7183c4474a618186134c22d4a5f82460da41764a5d845a0baa1acc35706b1296e26e865a94870bb4178816f14852966312893494af0c8432747cf8d8e1f3c32d4a5583ee0d9c16349f98afa27e2529c6131025294626983270c9d293e18382f710b129361b1836500fd276e10b81c704311e564ed87949497252c524c6191119291e183830b10dd291614c81df0431290e136807e9483076410a4a3f808228aa51ec5b70a611bde3e586f694770ebc2d48536947316a42984a378b2212cc3254a35853216c43064a338a2a147c0b881ba94631044207864a945f27fc1c24a2d894227ca515c61d0c3e0f12514c3e307c20eac2274a2783e6083a512c01507420e8c1f04a238c22221a510c61912950d661ac807e942b07dc50a4a1f83e60b1a50ec61311b1286e133816f00fd286630c88d2942f18445084a1586ba0b1a509c28f03ee085a508c613110d283e211842507c5283625189ee8df71b1437d470f8e1e1eaa505c61910cd28261d78532940f0a3c03f46e38b62193235dc6bb0dc5281628486c18d821e22501c619104d1bbe24d81128dbf1b7c3e386ee8e1f1f2c3874a018b6e19324ffc2ad0e361cfa4fec49b017a04424fdc57d0c7927e6251863c93ef1a6431e49f5893e27ce34d863c93e312742ba89ef8d3a18f24f6c3af0a5d22c6221851e8fdb22c43f6801493d71a8c28f49e98c3e24ba4f3c2a10c0d2796150821693c721dc447869d11191c163d28704933f267c1be49e18aea18f24efc65713bb26f43c247318e62119c362877693b71f443d449d98696196a4ebc2bb01ee1c9e39387d10dc927562e585c313a701bc1f486cf0f8e1d824e8c9850709273e1bf89cd931e0aea4e5c4951393132422d49c7892a270a4e2c4d30c9d270e263845a80b30164485861710f926461a0899106f926ee3a2878d8f1e1e324d5c9bd0f51016602c887c933f1e6432c405980b22074332861312121a1c34d869d121a2404464861f0c4223fc44c84dd134d1e664cf87ce8e8f13743a389ab0cb501664e188c900b221f430989090d0e24341a0862111311bd63de879880b3270c46489bb1202016448686870de9270e34e86f493771a6c37ac97912110e0624b845a80b3016443e86130c3e2422155c6c50e6101664dd866511fe137432d87cf0d8e1bd439e887d0c26242434c849d120e270c22d84b30c8e190c269883f061206541c0837f04f20a0c155885f028e077c02c82549387030c41f8309032a0e04141885f138316dc0ef89bf8aea14c24dec7d10f9d26ee481861910f926e63cc87bd0fa9262e1c2898b0c6926de3de87ba936b1e542a149b38e7a1d0436386c10e4e1f3c3dd82b90cb214ec31a40ed82e602a407649b18d8e1dbc23349af89ba14124d6c18d070926ae36287da9353134c32849a7859e0d0406a865b057626963ea872b8f7a1caa4d1c7d513431ef43b8499f8fa21cf24cec47d11fd1c9636287248e3f1c7c3e586e6933702f422d4999836a01fa36bc2a103460e6235ec06f0d7a1b5a4cbc4b90a0926560e581fc8f931f2c3e449938fa21e524c8c2b9131f1cf44c6c7d10e4d262e3dd89898f7a1d024c3c00100de1acc3e386ce8d6f000435ac6b70d692616362874686e301cc03a8370930700041f486b50f6e1d8a4c0c5a912ff131c32547218d821c824bec4470546182a4bdc727057525e6309887c8e371f2c38f428980de0a2436687c50e350fe61fc801492ef07ac2e5854292eb10c425b850892e712d426c850492e325c423a847f11fd25c64968479120125be23a8483104525b61d7845892d72304436895905f20cd44b4c28306f9259e16482d11119259616482cf1025) (ReplayFast.packedGroup 6 0x30c22d4b758a8e2dce36e872c96e3116422d8b6f805a0ee25b6c2310399261e06980cf130d2dae38b846696d3195c4d5c9ab0bdd2d9e1a0865a96cb0c2c43a4b6389ba195a5b0c6a50886127c28f4abd8ae62af25afc8eb05792d7638b872e93bf277c28049d58bee17c421c843113a92d6e1a58a5b134a2ad25acc7350f990d1e1a483470d71058619c837f02c20b82181c2fd060621da3f4ca8f0fd12d5e4938013001200443d14b5589ae196a5a9c19906fd2d462d4864a96072c0c5a7c5a90b6a2d3648f80130012004400a4b03929224642d7801300122c0a5a5c88b0b52221a5a4c35306a21b3a5a3c1930a112d1617d8b43832a0dfa5a0c41b084217d259fc41b083e141a380c6b30e012cf61998b0a8e0b22443468876830f16dc3284167830e059c07b434f82ce0d3a379c4e1069d0d361a685cd0cb1034619a837f0e7a263439989bd14ce0ae416f82e11676196c32c80cd01a209840e284ab023e07bc38286f296770cec5854b398b92195a1a7c34f0cb52cde1d685650a5d2cd62e48b0b166726ac2f84b318b461942597c33b15312cb63108856947f233451f48f9801223e2595c61b0c4222b2594c343068a1ae2593c5b50b462b52592c33b14b52b564408ad4964716242f04b21814a03ba58fc199031a211a58ec89d00260024008878e96372a2437245638ac614c258cca5b113d2c5e193815c962b195c589c9a308c92c4619d837d161f1e645854b0d886a10b45824b0b8b921962584c6b90e9a0efa4c8c00913212c1e0ba817b096123de00488f6960b136c27089d28eb300243ac4b0380221d72572c69d0d0e237256ac013002200243bc4a3f802600440048780940b10c44e9400180021c2c112499d956a220a3acc01100261d624cac9bd0cb1264600980110fd923e600980110ec923de00980110f3523ce34e869b11a123be10e898691db03e43938a6691d71cbc38b846891d3187430f893091cb262407e48e180b610d436648df82e602a407948c7863a018c12548978d7a1e0a43dc4ed0961217611481d703e6073241ec0bd01c2037c0868a5500a201fa2ddc3b7005e16ec12a481b95ea00423ffc13309d612c23fec7fd133a20723fec479090a208a3fac46f0c520f0a3f8c41308bd1f8e20a841108bd1f463e882ec87b70f6c22e40df81be04b405547e1822a043424680f28fa304cc1fb47cb8742117a3e3c8cd045600244668229045600443c047c5859226423dec47f14091ede2128a3e802b200c00a47af8ffa1eba3d1c80b0f451e863ef87a08f37201c3cd478f8fd61e3a3c0c7ef0f011de63f387788eeb1fe43ba476990021da23b2c7e10ec91d763ff875c8eb720343ad47598fc61d623a8c7f30ea10ff63fa83fc874701041d147b1884a2652135c03f04d50f1621283c4878310941e043c3884a0f0a39dc7f50e750efe20e839f077d0ff63f883fc8027004c1fe400980120ff2008c01107f9005647780148f5f23a400a47a391ee00523d0c81b00291e6e47980148f1f225c00a4781918e00523bcc87b00291dd647280148ed323b400a4765907a00523aec8eb00291d6e47c80148eb3217400a475191be005239dc8e100290fde1fb801487470e8c00a43ed87da00521d0c3a100291c2639d87088dff1cec37f43e98f020fa2037c78100dd00063c080008e071edc38146e18f6e1b823a6c7b70ea11be63e386f88d671f1c35946bf8f8a1afa3a4c7c50e99098e3a4826281471d2405147138e921c4a39ac7bd0eb112b63e584ac8e331f2c39a46cd8f1e1b3238bc78f0ee91c563c7875c8db31ec436c46d18f621b42045c7b101151bf63d887ae8dbb1ec43cd46db8f621d6a36ac7d10da9161e3d085868db31e8c2c344ad8ef212b2203c769080d0fa63b283e884c71c6413146d58e2a098a368c71704c505a637e816881471b74051408b8db2022a366c6db011501be36a806e8d7f1b3403746b98da201ba00fc6bf003d000635c8000957700d455d4a058aba2812538c67314e128fe1d18a3e95a715ec5694a458ae229120f6c03703d9036e01a80da83df00dc0f7443b883610ea2e9c4210ba513a620f84e889cf107c27343a9873a0ea2024c03300910efe01c83be81bb00d406e4a2b88462b924cac3a31455015e01d8056889b108c226444b8846112a227c423089d1126211844881df00f407740f3807a03ca078c03d01e109ae13589948bc310a42f041fd807e07f227bc42709ed0ee61d083b88bbf10a42ef45e38852178a27dc42709f513e621384f8878b0e8c1e243c187460f022f2c4290bc90f0e1d183c2950f09bc56a4109807604220a7c14f150d03b601e80ec960317242a14aff81aa119a369c6d300dd1ace359800094371cd43e587d28e731d2439c47338fa21cca3e7c09914350a7626b87ce851b0a74146807e95fb08a41754afb81be02aa378c29700fd1ad608f80010d6a1bc257cc9bd0f71105e0268112804f014456d8115082e009c0364af7863a2bd611582ea95e716b429b4af18b160baa577c05102192bb609b82ec89cb15c430644e389ca138c4e94aeb83ca085a574c5ad15cf077c29b47a580ea01cc1bb46d38f4a1b4a572c40b089d12be25782ec95c722e446284dd116d2b8616682d9102926d63e889b495bf032c2334add881e102c1ee435d86be0d7403f4a07853e281a56dc051013d)) (q (ReplayFast.packedGroup 6 0x26c22545138542144c10882170046015c03a897d088e17942c4860c8a270a846008513088e0e6413881fd000e015c4ed4c498562151261dc899059621f22c3c88905962292111c5c30446161a60bc61910e5300e1de80d517121502207c45d08b6103c1dc4bfb91560b3c46d42a7842202541534b8d971a11a25fcc2110046085a599c1dd04311fae052845e8fbf221416a88d08b2b18842ca87df0c3622b22cac7df182e30ec3108bfd16660b2c2ca861f113d165616587eb0afa12643d8863d13de187433286a711562fec4528c030b2a228a599c7df0c422ff45fc8c3b182e15f431887e70c3e302c24c87b10c7a187433286a713c62fec4448c03110e16562ca8b32988f018c0ac4c458856010c1ef4bef81522fba61dc6211875310e44482d511a930ee3ef857d183230ec5fe4a039406204a599c54f0b922cca620c3430ba2196261fc617102530f60f082189877127c5da4c398696296a61bc6211145305e3108c16986b233c1418862986721bc34388709863234c1418866985f0c645e28390985b30b4353869d12b530b646b869911b530ae60788dd0d1e235a614c6a50d52235a613c9510d4e2352612c8cf0d4e24ca611c6171155305e3ef8c1717f218c46128c2313c530963ef8c1717fa1a7416588ab1847126461148ad91220b2c4564c238fbe305c5fe857d04f225943d88bfb1843185c30a888697f715f45fd4c1f89662eba60ec34b1615306e479894284db09b411a4c19910a0b2c4504965807600fc10b47df893215f43ef87b1182e188440a8c19105e259440c8615104e2fee1d789ed07ba0f84206809717f5306634e89651031305e2be8c04982b085c609c9db03f930464b28814981f1a4c353895c981b2344353893e9817227c165888298132204165889c97fb2fe45fe4c0796560b2c4484bf985aa2fe2602c4990c79300e45382cb11153006306860b04e616242f24bff8c2a234a5fecbfd11292dae26e85c917fe2dac3ce4bff8a9e150a5fec877059620625fdcbb50d4e113a5fcc96510e52fde2be805504312fd6029821897e719dc52d4bf18c4e18b44b084dd12692fbe0b980ee97db030c24d8460816f02dc02280fc9387121c4e140958422025410a4beb92862fa630b888497cf221c5f2c615111d2f8e18b830911b52f8630a88da91f30b541bf4843908623e2460c3bd08e613744604b71890e131c5b84b118cea2c425efc9230b4616d447b4a8382d62a0a5eec9230b5e167c47b4bdb84da09c40e64bd9860a0b825ebc0a7096122c624988b097ab12d426d850497a710cc28049fd81c227f25e8c4b509b614025e7c0e302252f3608a816d02212f2e38186b884b7096c12c8542979301541f14a358d3e28d25e3c5610a5d2f160d781a100fd2f0e2cf864c810b00641d44083810a020c2834125824a12c25e0c48b08b52bae57582bc94f319ac53c4bbf82fe0e625dec02300ad2eee35481b107352ee603a8056976f1e645a94bb58d5218f25d9c0d508f60ef45af4bb18d8a1f6a5d7c65b13ba14125d6c0af0d6d2eae4de8b6293a315e4353863c937317244dc475f93a21d7a5d4c4df09b2274a5d3c3bd08d12e9626485188db71b6c5cc4ba38af218f25d0c34513a5173654484648b8b17342e289d2954b155c5524b9f8aea077c1084b9d8866155c45c4997831e265a5cdc1e50a8d26e658589b90a8d2e662ab83bd07991b063608464972f153c5cac5c90a812c062a78b00954b17245524b938ada14ca5c4cb8d08d52e0e219850696bb26f45854b1b96ba11aa1f2c3af07c926ee4dd85068ac716dc2b14aff86820ae22b1c1df0ac52b8e1de8b12958f12fc22d4a0588722812532c56d0a5e1024306860504d21792527c47716a626c439e49918b2e17c2461c4bf0c9d1e563ca8540918315043ce871708c922e63398a64916f06bc14f839a90b3119c58d80f68fdb1fb45c188c08fdb1fb42ba8b888fdb1fb45c44817958e03da3f6c8590c3e22dc31088930c7a11c430d8991015a125422a849d14fa22e4299881703b2035457f88750fda1ddc16580bf0d8a20e4459c18f01ed21664c8866510ea185c461869d0d361a6445788b9117e216429988b9074a0ebc459861d0c3e22f445b847315c5216605681cf0056077c0ec8859149e1fb414180bd102e0b540cc8a2e972326f452d4b8f8b5219325c6c7170f392e2e263869b0c9d2cce5998b62932326445c4c8bb0c3221d25c3c8e5070926465c188c110ea185c4618b89074a0ebc4598991097e271c22d84710916187445e8ae3117e1a645a84ae3916e22e42198acd0c362b8a4c8c8750c2e230c5c38b83118226fc5c188c110ea185c46189c717122e1c4c884d308b62d9e31c864a932314ac45a83b3132221d430b88c3170e20e45b384511662192c34e81df06552d9e45c8617118618f4332869d0d3222bc45f81950612077c42c828317160e1439e89bd16cd2e2e164862111252e2643a861711862e0c4608a8b170e15d42974b87916a168c2da8990970b032c26b87f49707184c43a4a9d88fe2a7257fc8b715c62bfa5c0c45f0a5a194251cc57114712dfe24d845c96cf186c310861f118a224c5718b6696cb0cfc0c4c18906fd0bf617e8b6491cb1bf43a14017816e28bc1c2801711c929d61518a7496a719dc5a94b7d86820aea5bdc4d702fe14625bcc4c916ef) (q (ReplayFast.packedGroup 6 0x25740aa80bf11221d6c0ec8a391571055618b89cb0c3625742ba83170c3e24e4406892b165618743108945083218e424c849d0f2e2ef4418889111ba09e41518299052229d40cc805710e20c1c1bd87ed024605dc0ec8b93042a11441d9826b00d60bcc3e7815482ef1d6c055817705e62a1c11a83f10b3a112c30244198c360c5c22d84d315890c5e30d88531902251444884b9062e25744628b2b0c36224430f89390c3a255c4188c0101aa063c05a8817121a126422e8619075e253a18bc4b91656186c4488853062e32044a2861f127218744ab8621083220c406a88ad031e02d440b8523121a073c2be8a09155110662f384b90c36214c18b8c81128a20343d8861f127218744ab892b093a117422d83a509661bac486840f077a11cc2ba8c910eae1cd43e487890ebe258c20c867a8dd715f402a81151452026c1f145238c36224430f89391656188430b89630a461c8c375878d0e4220c424e845d08b612cc554875f8aea27bc31e83af11ba1994486819508e62a6a390c8ad1925148e595861b11220ab41648c070c32237441889f1129d12e6595861b112212e41648c0711ba20c424e8aab13de2ae225cc61b0c421874595861f1272214c6408317112202b4291894515be0ab439186eb192620c424e875f11ba12e44b18aab13dd12e639087cd0c3612e430a867b129e2acc20c475f8c362cac30f893910a632044a280ad11220c5c29182ad0e461bac6498831017a1d6c310861d15be06543418a69050621c40eb875e95bf25744a2879711ba0b2415687230dd6324c41888c5893a27dc55c479792ba303c3cb45238c3622446408b2b0c3a188464a82c911ba148c4ae8c2b0f2f0a845de45238c3632546038831093a2cac44882c911ba073c42983171902251430f89390c3a255c291887103aa253c2ba85310a6628244f78591074a24344b183bd08e612e46488b590cf5148e30d8c95180e20c405e875b093a2cac44882c911ba073c42983171902251430f89390c3a255c14a8bf7121a11cc2198557118a148c4a78575156e27bc4b145238c3618744ab855719022514219861f127211cc1de8295039e214c18b85450f2e1e743e48715079a324402183a50a46086422c8637096619ec4b184bf099e0c9456f8c978b4e193233dc67b0c81231630d861d12ae187c49c829517ee24341de8b2b03ca0ac410781cd0086086c11483cd118a1d5439982de992b073c30d889110a60c5c640875f1289324e06a847711652ef62bc863d093212745de4c918866155c1e5475f8c36187c49c861d12ae185c30c8963129e15d451c85310a6628244ae85b7074a1154486843310e227bc1de84730aae23741e5819505061a0c3af498f931e0ae24c4c98901ed0c5e30d889105ea186c18483170626258c4388ae50c9e19342d384bf099e2b7a647c175029d322e2bc86a50c79321e039805101e6044a640c61b1902320e553894e902f0ef423d88169903186c24a857513e62b1261dc0f50aea29f430d861f127218744ab8b2b141224345d981e501292b7e495801300221d6a55bc61b156d10662c885990a62077c438424790fa3164441424392063164497414b88121132030c061000a00bc011824704860924176809f0832052c09b49df86ae0bc40e482348fa311cc316893484db04cc007800507f61f4413682f08edf0bb417883570469161e1de876e87bf0e441cc831b0d5905c661d817105b2161c30c894b100e19cc2f38c81190624d423b8c870aee18ac4a983c50b922ce43ec87170f1a32340ec81e10f360ebc56f805307be10ac4ef85070966063c22f80bf109d2b7e16c880705aa236431583c50aee24d423b892309fa0d7463b8c8b089e0f7c1008adf058d32362bb8a08991716d4644c61712bd321e49a890918b232163158952990718b42c34bf5853e2fd2640c17118760b645f8858698f716dc12a4c71818e1e6a62ac9ab0cb92fbe37a87d50cad298e3168bee82e330ec2c3888d05b621dc638887d111a1844443888d01ea31ec53183af09fa194c59384bf151632044b684890aee282453e81d90ef22f5c62a84f906be05c416381ff0721320659384bf12da12241d78a8b0b6a15dc3f384fd0bce194c3228a0914fa07643bc8bd718aa13e4315807306be05c41e2844f07320b1c10183de98ff31e44434c7d899e2b5263dc88d144631e61d78c778aee14ba63aca63111931ce06380bf0ef131c62c38c710c562222638cc590c5a220a637c3b70a6931b60f0877898d7168c3264c65942607dc1478c6500460842634c619128d319e30c892e878301041e04c6580ea015c5094c638c2e255204ac09500ae0852630c78d1705317e26e8b82987718842c34ac9864a2b222c3c0f518ba16542c38c3a98bb317416582d91151317644682d310e5316e30c88a298170e4c1ca828f1789161e30e861f0b0e302c62cc5570b92230262bc61710ed31565f780e909f212c2629c3b908bd314621a8506989f0c74093815a955f154c5574c4d819602aa625c61d10513006600862117f9305624a8824982313742324bfd97fa304440c4c018af2186c2ca86a7054218f430e86210a262ef65de86070c161034225807518292ef6600860d189601d41398bbc989717941f8844b182b025c60a4c018b1217ec2f28c0100ea2ef65358bbd042125f6303860b081a) (ReplayFast.packedGroup 6 0x22d429289270d3a187448d81550852179c1fa83eb00f62b242de85750c4227bc30f889d12220d2c03e8821048a1cac3ea8495167501f629289270d3a187c48885750c3a246c0aa8429145a27e4378891480f702a40aa865300fa01ec310837681531494493869d0c3a246c0aa842900f60fd418d8b670c9e08a4054872d0e561b743ea8b350c3e16dc48889190ede0bac0a7833314e2271c48a40a984521494493869d063618845b3815500fa0fd430f891102122cd42ba85b7046a1dbc17580a9066609144108a2d09222452122cb2b1139042629289270d3a18745b383790c6e08a418d862116f20fcc03d83f50e7604dc178876f04920914108839b041e15f431d8109004a1172595cc091569246629289270d3a187418d862116f22d9c48d8155085201f41fa8235049209145008919042108a629289270d3a0c6c1f5864f16ce10a42f383f300f60fd400781c9165604dc17882290b7a15d42998b9388a227ba5bcc52508520fcc03e807b03fa09ac00781c9026e0bc25b3c69d16b30c6c3264b4f97561ee248cc9190afa2e5c47e83bd168f187c4884b4585a20cd41be4b438332262a5a0c3bd192125a61838968967729c448a4aff83360a1c1c24afd88722d1a531c2d31569277e30e891a92470ef423244918852109421389f90c3a23f448d8c5912221244237491f93be0bb2472ca63058d22060d583908de3316447e459791ca17d2214c2a7123e15e43788919054e165c48f84230852181434c8615124d1bc6440891f054e10a421185970ada181434c86f0854f0a9c4914a5d866a2d12295c30916850f5622f845b0a5600bc1ea83b8941f07a435949bf898e1452463c055141d21861648afe8de3185c493437b831a0dea2cbc3f307ea165c58186191101165e49385258c2e2202153c613110107262cb85250bce0034310861b0c6e1bc443b81c90c32234c0ec89bf17b616d42d18375054e28fa378c69d116d18de19088cd0d3a2712292c59706422c9430e837902aa194c310861f0a4a01ec03e88811236245444e891106ea0d041648a7115fa1f6c430898505060c1c54645258c42194c1bc85e7039214940ec89bf17b616d42d1837500260a9e0bd81cb898625120e4c26706420bb4175812b0392072c118822d00262b1431b82a68a4b099c31086750ca60de419085e70666134c328864f0b2218e422c83a5082216f411882f102460dd45ed81cf118e29742e4854f0de2149259ac8810c322462595c1d903ae16f2592c69b099a193a463c67506f2219c6188887128e228c18385c9118d2c6630c88848487251c121893a94bb18644444597924e099c44785970632236c0aa886f0506179c33a8619129a07642ba85310a6610442df8b6d03ca07cc3e288aa933f18644a64597924e099c2f3899f129a07642ba85310a6610442df823115e20bc45b68bdb024607cc2cb861b06e9267e30c888e8b2f249c133886f0b2e18744aa800d0632223c45b86650d521a4c4a18963164a2c6413c8a5d06b2267c3eb86fd0c3222e44a6843303b215d45fa890a94bb0c640068a5c964b249c2f3800d0a9a153c2ab894d121607642998bf5075a14c41ac8af10b7d22de18c88b706b2302a58cc88f10de165c2f38619129a07642ba85330a6210442df8af106662cd22cbc5910b2e25344dfc1d9137d267e18c8927001a09e45dd8943133e297652e8c2e933f0ccc1ad892b12c5265633a88c78592267a3c9c4330bdd1bc64ca879284cf0c7457e800d118e099c58c81750de12c66114831d05e1231e114800d063a075c46382f117b605d403f4b0d91a2235c46488dd18b22352582c88b1616222256fcb19114128be05a818d145d267e1a0899e958b193420a864e9573055c0ad808f00d52ade1a582b8956712fc2678b1c8e3f1c7c1564ab1893225b2555c61311511036305840d0c0d293e3538a4e940b28144554aa984620bc2543c12b02b129a63098872845f0d5c11782ea94cb128431e4a4f85420e6a514c59d0a61281630b887293e3089c12549d782560bb24eac59f163916ce2d5859d16ad16862d985a116ad272e095815a930f12846454945825612c2167c4bf0c95034616780d08b7716ac53243b5876a16ea41ec00b107909b6005826c8a271aac289492b8ce62c2a486cb4113a9034633a80d091ef137452745bb805216ea470c47b1805231620f8b0c8b8b10842e248ad8836281243dc2cb13ad20c620f8ba88f9f00d44c3401785aa005a271c41f09c51f3620f8b048f93283c51447b1832623823cbc0f517f91d7e33b8b248eb319d459d4721897621ea375c49716f119ee3108bf08c8330a460645238b522f1a25cc5a3169d10664308758878b248c47b40df817a037a1e1c04107890c5e02083c285e71a6437142a392ba30ac5d141558c3605546414291979a03ca0aac15503c205541db8ab082ef08ac17841558c36320c30d817702aa243424c83af08b905560bb83170c3605541488ab712c50a46269845f08b614b45b3415582ee055418b861b052221c4179896309a6116c24e82a310610bce2ba8533074a14c42c8861b0c3a255c30f8939077a224418a82a31062127422d89c90c7a12cc4a286650c8211cc5ac8c908547188430d88ad18750a462ba85310c3616dc5624177862e186c31080c3017e20c43ad88ad03b230ea0aac3170c36)))) (q (q (ReplayFast.packedGroup 6 0x196a1bac07506e92b2625f8a4c951f185c61d895e936b17244da410982120aea53ac5c50cb104de0ba8136934b2adc4d2865a9347268c32e4a1194221fda0bbc12702ee004215fc699171d066e0cd8281070500de25f8a74806b00d401b82be805300a41dc4a11806a0424547497182de0dd2449c5b716f11f461a0833b112500f6310803c8ddb103c017845c807b00f4376473b8c3224ea01ec6210079047e2bc8c8a807b2b2401e811f037f3224446411f987600f60cf862b007a2924308803d992218b41e1803d12e2254c4a5893514e6047c484816580aa325208fc84f100e201447889210fa2316408f816512b21fb406585710b5228e429781d9074202f439d80df022201440df4971992218b41e1803d12e201545088c95875e15dc1f049718c5a184c4b88882992300f45304c8b9036085a435c57b10d53106062879a92e3137433b888d0fca21e443f888910fa20d44b88559077a2b8c0ca88c10b9a173c2e887850cb6301c1a28c40990728444a54b89959e2222557caaf08e60ef45c44c81863e2152638c84b109a316441f486b888a0f8a42fc86310be316443548cd897e2332636c21b0399318643a875f110531061bb897313a530ae17d8c2a981b0ebc2b783dc97c72be443a4ba189a60ca43284af98cee11d43af8af90c69291e17a830d0c9e19445238854807b127401e8891154200f624e803c972b155c5ca4acf848e222a121c243129100f601e8ac9981a250206dcba901b51b7e30a895e8c0326f45678bf3126d17f63078611129900f601e819f943a21da060c04d01822b2206dc19f00fd00f63158471007a223449088f1100a254c24d848d121230441de84dd01b6032c23589a10faa1d7c3f68165109e2f8c6444165877a137423589a10faa2a243c28677032a2f54603837716c6196c62085cf1741036e644848d182213743158953093624241de880511e2248433b847101b630c40ca8465162a2a244d085cf0ba21e143ea8bd5180e0ddc5d0865a823f137430040db89ba11c415780f5027a17f43f6833b0ebe0bdc3ed87d90e721c5c170846b15a202840b2811f0dbe036a01ec03d1877183c309888e807b18ac61d803d01ce038407181070936184c3088889048e221c4458571103608645208c6c9877126c61d84dd0c2612344414c518c26220a61dc6770c5611c430987e510f221fc444887d0ab212344418965077a23042fe8b1308ca173c2e888350cb62a240ca83450f0a0ddc5ea8c0713a517f60618ba90bf9259643e8875110618061de8b130ebd17f62698a550642271452f86510d6201fc30085fd12c92ea602881a902192b26086819f1751246e48d8ac9058d30c624e884e97c70c845f14c11893a24d21cfc39f1822238a617c6510c9e16a43584c2b907221d2607c61310ed30363098884827f04fc1704c0b81821de2604c3291389301e0c98c508307060c0c886b898070c7c0c34b09883a2c225fbc9bd17e6238a5fac64f0ca2291e2d886b0861f291c447830f10a92f4e3398bd297e302ec06087a297c7134c4e286b114be194427c894517b92f6e26084d115a92f361928a00963b0bd4500864d0c9e168c42b8b1d062620da5e3c0970c112f1621583ca94e70edc53941fb83f60b1a5e0c1b3034601fa2cec5ab0b3a0f125dec1e103b21e6a51ec1df14792eee2468a609763043c08a80e500a201fa5d5c33d04fe0df25d4c1a900fd2e5e004801100261d725bcc31f0c992dbe04e8606968f16dc29a4a4183e6290259dc0bf18e12cd62d383c490732cd418482f710712c7626184d516392cd6457830110752cae2d1853485c70b8c10d824a94eb133c53a4b25848a0a9a564c1f700fd2a6e19082ec9507002400880130ee929d6008800900261eba526c3b707660ff400880130741290e008801300121da2503c68d14a111be237893481f302b407c49df897e2f7a4dfc4c109a20f124ddc64f158a12fc1e2499987621182493c68916a10fd631f830907d60fd221ec5af087a181248dc03d007e0b1a48cc6831535245619982c6879f0e941e7491185060664341838491fb0ca450048cd899e28fa463c19913760dfa45bc5270c9522b62c088ac916b142425484e8913b1324200407b80f622da421c07b140d099e03d8266907b01ec541482180f62f1240dc07b14e9002603d8008802301ec008476f80f6206a39dc07b1079004e03d801286bb01ec1ae436d80f60db2398c07b14990a3603d828c854b01ec15246f180f6266231dc07b14850d6603d835880ff01ec03f43038fda0bdc18188da8c6f291c46d831510b5165e5f18851061620ea292c64f158a193459284bd1086169c419449186422712214cc610e4500b622c802d08b5109e25f84cf0789109622c845b14622dba211c097013a085a200c48912d90fd617a8307030e21b21f9cbc112610fae42784d312bd0dde28284010a0d0a9e42884d109822d5a122c4d3097e133c421414f8676053a11ac2f506160c244af8229938a213a0a7c2f706fd01ee1538525124e108c213807b122a1a6c24a89be80f701ec4ef410989ba1cc203dcb4700f623340aa8429084a108c62c88fd0afa04244108595033211dc24c83e30c42010c44e80d5068203ec5d88a70821315f425188c68153165c1c1407b80f62cd429289270d3a15d44f7864b00fb1144297407b8152) (q (ReplayFast.packedGroup 6 0xbe01783a089c7194c1bc880f14062adc30e85750f6e00f44c38a2d0dd605942718b7598c62222271c5750c7a1994310861f06f230fc2cb84e316ea2e7e30b895a96eb15d431e86650c42187c2e486171156242c49b83410aae0ef45ae873d12d22a344378279173e07945ba82b889c7185c2714c3f910621cc43e8341160a1f5c36e8aa5111530c6263869b16a130ae2638ab0956f0de4329880f140600f46158ab713ea253255bc80f0c322ada4eac5af13a930ae4078617156d00560628014956f0de43298a03110e00f430a888f13eb1a6c26389f50849280e250803c901f0de44098c3f105e18845fe8a031896187c4118621102a0d0455b8825185620ac34c8b5109a62fc44074c2b8cee3164538881d0fb60ebc4c28aab12d2204255bc5750c4220541a0869b098e28f44088b51105619d4587896889a3134426081768f4f18544a5470997ba192a2e9c621190909864c68733137a2adc16f865904c216145f985d30e121e9a611cb0b12a5307e26686bb93ae2a1c59883c4869f299c1a68bf3069e1c1c35d82e1014203725f9cbf3156d2df62b38a3c968f172456185f080c30fbc030498f8592263a571c47915c528be16a8a2e8447164c1114aef86f22bba0edc1db168d0186039806094df00d453749a586962692517c309145d2bfe34f8b7c8183000c060437b8d062bfa17dc2fb06f51d1e194874690170c844054965863e2592584c039161121ae029886a95df04f46154177863a05da334c66914b529960d98aee806f131c01b45a18b6216822d9c5a90b65104e3548a648053104c0144287964e19420c8c28703220e12608c67512d126e62ab83bd137116ee64085ba93eb15f44fa4c0b8b6a1062292c69b05ea0c2418385248b7721545bc864f158a169c2dd4a57899a295a2ddc4bd15a90fc61f885ba97e70b7c0e2c1c503dd2f8e305860d0b3e1792090c0e9024202aa5bec64f097a2f7432644e3911e0b24455442f885e138a5bbc051022926461418990817702ec6054aed87f62bb257cc81315f20b6c4464b0d819a1ad257cc81302e230044454ae78b5a1832543c4d5150d26264c483828c1316a42b88608955715d42db8ae6950f16d43284a7b8aea328a53ac08301f5291e06a810892cb169c115824c9017130c543476f8cee29d23a3c4d50c6f16e432840db82aa258201ec03d112200f40aa8aa1007b036c44280db007a185c4a1453b94360b7a1d5c341131a26f429d8860807b036c44280db11a200f4450834105920eac24e861d13ee24f449f867516ba1cf44b4886513821cea1d5c0db024f184c4a040db81b621dc64d80db007a18dc4678127093a18744fb87b707562c3231bc61f024f287406dc127007a1d1c24e861d0c3e0f0c06d888f10e60d0431b8055192a308231bc6771106296c3ec871709ba1874444887d0c0311cc49140db8e8e049c30f803d0ede036c30b861d078612743008055192a267a300c93709ba0b241a08677121611cc5f881090c022144065873d018629ec08740db85920d0430e83c3093a0bd418585970c6e0c0c06d880b126e030c06588df021211cc4858055075621ac31d81148edf049c01e8c228e8f049c63a8127151d0dd65478c74824f00f40938375093a18744fb87b70c3e0eac5c4455b98e221121bac03d024e156c1ba867710e622344b383410ede20d40ca874706fe220c3a089b712ca21f43088887075e100463b8a23897e2c9a4b2c67708fe18d42ac862911111dbe2ad8a6086eb0bd43f38a61106a30ac1868855148e12fc2678ad50b4e08ac5bc86b10532094412681d703ba0fe403480df06ea1dba2adc127007a123443988830ab606544b2874792ce1d1a4b2c55b024e123401e847110e6220c0ca84dd068219dc60f8a468ab7049c5118835007a049c43989670186049c246849b007a11c44398883111a21f42ad86b1111627142ae832117c5156e43e888d09ba0d042f38aab064221d4630896515f21f6c3ec88890a9a156c39c8717110e2d2c23382e114fa29dc08b8c4d0ef12aae2698c2f14211d1e1a086770e8e0dfa511c127106a0bd42698c2f024e2846511888c824f19dc01e8127093a18744fb87b70c3e0eac4ef834105922aac508852b0e7a26f45f9867706820b24295873d137a27dc4988b0b1265284624e89f70c3a31c45084aab893a2982508c49d14c221124efc8a511fb229c44f8c5911310eae24e819b80aa15f455f83e30756329a093c19b024e0b241a0867711fa184c49a8ca90c7e213c1f58b7691fb0b241a0867714c2184c403884f0a561cf44c689bd16fa032c30c865b1296135c3fa83af12da277c63b419b824e0b241a0863f0cee11c4246849b14222aac30989211822242426e810901b22fc461883eb0c32296c4a587db0fb223f4617898505561ce438b886d06420df40cd886108ca1fb412c806f077a0b7c383821f03dd2fc633b82c9068232a2555c63f05ea0c24183861307d62fd44364127807a2aaa06dc80b04ce2fc4088810f009a036c3d18227024e0bc2654c52b0e7a26f45f94ca7889e01d404e8c130845329630f88829947168c298465d8b92197247ec1df11fa28e43584ca183be14c24f8c28b13e1327e0ca830d06fd32762a586290781326e30b88da993313742398bd2826f0bac09b82f099231cf44de8ade991715cc4f64b85970a) (ReplayFast.packedGroup 6 0x1a6c3108c3114ae090c33a89071266222c51a88a68487131c24a869b12fe168c2ba8459149a271c07a8a7d14ae03245eb84d7015a2e2c17a83790c421e5c51e861d1862090c13089a706f224cc4988c350a7509861bc86210f2e149444c424394ae21f4441888b10e616ec41a847b01aa0a0c38140d18d4a0bf406e896b04861fb431080d104c219dc49d42618bce1f7c09f8a8d15f20bdc552813d0e7606645a9873d0e82263439989bd17ee1ba43f482e115be1bcc32d80b70956263c1308a6703d22c3257cc883110a2d6c43940d18fbe04fc41b89b9156e0bdc552813d0e7606645a980d119212ade09f887d110a066463089dd101d090e09f82430d3218842488aa505e5211633b892d114221144234aa58fbe262452080d5148e27fc42342f38fbe20d41a6830d05ea0bcc42a42438c3a090a49fc93f148e229a546ca8d113124ee58c893a951b04fc47f8a471201090e1218b190c322e223efc0f506f20b5457c87de92d725ac17e4a799292292630c888a829f1a6c0a78ab51481053e4c6872b0e7a1f54582865b16f6053a520c92f0c32220a51ac84d08f6211606a89fe8e0324bc4418701130e21124ffc18d016a21ea4efc9bd16aa1fd24e4c8b708b126e64458933127e0bdc47b49a5963e0dfc3a087450dd21e3407e89a5016a21144d78846934b220c4d788849347277c45048f7976e1d7a42bc43309ba231a41bc6770cea24fa407c88318be2212352c2fd01ba0cec1a087ed0d4a23dc30f880f0c42226444f847b0a4a22840cc867709ba215c34c849116a22c7441b84b3156602d4282899994f61e440e787250559215e30e89de8a4b1a6c263852514ae25fc30e889316a220dc2c888a510ae229c0c685570b9219d41418b870be126560e782ac9313305c451498785060754517496b892a27d247bc34110bb217440748eb8c42229a42ec62118b5203e31088728e03218c496831f17151a96310870085fb06fc30f82fd01ba24dc30e895506f218845fd890b08f622ac1a083bd01aa23ac15d42fd81ba0bf430f83790c421e5c09f8be90c2e0d3e43988830682291a187c5ab0a5d04fe09f8901027e11dc47f42fd8c2e03741bc86210f2e0c3c3f682fd0fa221cc30e84950cd60d3c4c6872b0e7a1f54597837f160a196c41a817f0d4a135c5d2434f956a3292188c9a51132229445389b9113d0c3e4078311069e0c3a407c80f0c3a2222407c4950c4221cc1a083790f2e19ac3e2888b0c3e1a9444186c70e7a0dfc0bf818d106a132428c84d7134d1f161a0866b16161f6c4c28a7906fe0a0c0c68855069f0d3c41a4703831a2622380c3790f2d1bc65f385d38ba6267a370c0c702b9174e30b8be6807300e401983cc8a2f0d0c16a87cf102d138e16a818d016a27fc1bf446d937a26345c28a6687032a24491434f84ce1f9c24a84c91392116401680bf07410d364418873110a09fe1a080d511ed04fe240847b12590376329837909c62234416803d027e03744ac880f05ca252c13f81d5088621b42bd8a3485cb131c501427f892e261a0f6c0bd1881037609f81cf09c6223406e8183991a288206ec67509c620b4446865306f200f424b8921100a242455b880f098e0fd428b81ed0fda11b419d88a912ce0b945be85b712a62e843ac8b11109e1f6c3eb827f130a0aac39c86dd06fe058453382e10306046c3708aa501b90b96271888d156e203c1fa882d0ca60de401e8497098e145c0f6846d1152259c3f6833b038219d42f3813f100a23c4436896b03a60a0c39e8b11131a1ccc4de834f14ce0d341c041ed89c62adc416888d0ca60de401e8497101e131c28b83f50cea179c09f81cf180621b414181ed05ca22a44b387c503ca2db40e6822d0bc614ec4a98567193914ee546873d0cea2d72172c4c7092e145c48488070c5a07cc49a81cd0c5608b44a986f10b92155c1de8b5d0f520b920f6c4e3156e20b43298379007a125c40784c70a2e242409f81cf068222a431681f3126a07342e983bd0aae07b2236c7ed067604fc0e781f3039a086c23685d28a2f1bac4cd879a87032fcc06b8700827f138c4468a2109c622341c088a912ce0d04416865306f200f440784c7092e266c1fa86eb0f36076451c89590cea145c4368b7d0b6e300c4a98ba10fda1d6442787db130a1c9439c837f027e0ab228bc4e3101e22343298379105a00f4263849713361bac3cd81d91472256433a83f5070222a44b3834112d20a0c39f89950e3617241568953015a29dc5638bde8703138c416865306f200f440784c7092e266c1c0899900aa1e6c28b894b0aee290228bc4e314910e06271882d111a194c1bc803d101e131c24b899b121218b449a8ab707ea1bac315879b12a607cc0ec83bd147207344ac821b0aae07b41c087ed08db14ec3ac438189c6203c3298379105a00f455b84c7092e266c375879b03b228e44ac8675121218b449a862b12a60ef42ab81f3039a07b45ae87a90b92201c42e822d10da1bc414182e5968e17d4172842b143e145c06584d7134611b20f6c5c90cea07cc0e084e3105a0abc3298379007a131c24b880712422014199833b06860e0450f87ed01c6040407f822d041e01fc04e80810a2e2ca426b870303da2fbc2a34ab789c6292a4ccc0c51331280e34f8b508dd70edc3754987898e1a7c212480f89c606fa375c0c508c1))) (q (ReplayFast.packedGroup 6 0x27434d84c701a2222c22187b7116221ac5198151138d0346000809d0c3a22246158887098e127c06e80f50bce19d42e4854f0c3e1654310888310e60d040a786c70fda1ea44c88c80813b000424f8be7013a222c054c4430f6e303204ec2f517ce223c335800101ba03d41bc85e70b2a188443983410c3a222458287c50fb60cb4155889d133900ce30a8866802f2c2c4a3400181ba194c1bc82fd006623c44028909111a0b5400080a90fda0cec17b80171282066433b848116a61cf43a28733137a1e3416f86590cb6161412f88c50a1212cc30c8c2f1295005e17e80010066131c00b886d030e027200bc03305fa000457f89590cea005c243888d01521fb417b833b028a0372045c08b12a502a6329803306f2037407a82fd002e000405480d110da2fd421385a716f21ac42f3888d0c7e0fac184822b09a6133c4a086771242201414c824d04a2073c0ee806909c628bc040834506860a22068c03301ba03d417e8017000202a44a08677111a18fc3298379060e027461784bf07d62f7c32686b11472073c06884e28153131c24389c30ca21164016841116e22f7c27587ff03960322050caff12b1000606e8033111a0b54484880511e20bf41bc82f501521fb419d82351282066433b848116a61cf43a08733137a1ba417082df0de6196432d80b70b0a097c26d80a1048a21b400083290386138c42742458472087c195813d0d69028605880a101ed08d605487ed0676005c17e80dd0066223416a880701ea131c24389c3005a027450189590cea08d44368329109e032459780a513be1cf211ac03305fa02742638017090e280c4ac867501521fb419d82f501ba22340a2c2d5100e0a0c6088b11028a1cf2054c2fd05ea0374019888d0642213c04e8235128219dc12284e3039e02a451c8958815300cc48480dd05fa0c84427818d111a02d416a82351282120417a824516a61d0437480fd008e19dc3a2878d17aa1cf44de880511e2194c054897509c21dba122c033002e03461a080d0846b027406e803305fa0c84427818d063e21b400b82f5111a0b5440380f5098e121c4e18a03005a032405289590fea19d414184d7070a18b4314873d1152254c4de83410cb905164a9862b08da22a2068c62d1151005e01982fd01ba24d404e80170fda034444682f70486250411a8aff12b2051443684c7030d090e19d88f6846b00cc44680d1002e1fb417e809d126a242449088f101ba08d443685b70652213c121866512fd090e05a818d05ee0cec23d84e315321cf43a08733137a1ba416f8659016e03f407b825f0386011c3e74235802e0bf41bc82390656133404e803305fa05145018958828b005c3f68033111a0bdc068833b126a0374608828316221cf44a986c7011718ac4544017813a00cc48480dd126a11ec32982fd0c7e0de406880171282066433b84dd011630bc259842707d614143c88985028a14ac446414581ba066426e86770a0a1e4437d833315ea0bb44368117061a051405a888c811700cc00b89410cee03740688909126a248447882fd05ea0c7c190888d10da213c5f888a90c56254c654847b0cee137404583bd016a066411a82ad03a6074428b408b8332011c140843500b6301c045878a846b13742e6871c802f00cc06882fd013a223411a8aff12b219d41fa84c7180619444368bdf002e0914608884f0e7a0a744a2401780660bf404e823515fe25642638c0310da22341fa867501a224d4484892111e2037419983411152307c427862b002e254a11ac03301a20bf404e82f50642213c11a8243048b00cc44680dd031a027449a82fd11f2138c39e81cf137a1b1c51c88a912b218ac611423580660bf404e82350487199433a898112b108d601983411152223406e82fd0642213c18f886d05ea034404e893512122484478862b12a6005c1728958802f02d40c6847b050628bc1c2801703a21d1428b8047086e016c36640d18066037416a888c8153250416a83790bce10cc3588235118d027652580338c3e1a9417e80dd01a2027409f87df00661fb405482bf0c3a188417a834d048a23fc49686770485091615f82f511ee1a6445080d516a227fc26988468487243c47187f7125a227c498819916a6263c39e874103d207ac4c689bd07561ba439a8a670cb2196c05b85cf0a7e231455d8047079902a601987df027e20dc4dc8ab705ee188454680a910ae228455a898d0e561cf43ea8c110eb221942b1893c81530bdc30e892d12622d4c3cc8758806704fc31080a90d320afc30e8b5109220bd425984cf097e0bcc4228b1f0fbe04fc54688f9134a1cf43a280330f1a090c4d786c71141090e471892d113e24c454185050a12263c2c081eb118902a631087df027e0984054893f0c3a02a441b813f1346090c52380d510ca27fc0ef8c0314f60912054c8370622187405443119556077c60183b314f612fc54142618fbe20dc546813f1106222c442887303321b1c3c2880e8487304439e8745137a1e34121819909ba29c45c1890484872d7449e40a986f223fc4968933126230d40cc84330aae1724054409d81a215d435282fd01ba0de434d84951862131c30e8a3d0c421e5c5c5897f138e11642da852d04861fb419581510a32147c26b844d012e027410981e5062219d448389331116229c4a8847b01aa21841de8b1a8487) (q (ReplayFast.packedGroup 6 0x1c721fac5750c3e233c30e863d11aa055424c84950b922324468855711810c5650c88768493076450c41c990ee00ac124885b05fe0c5418988af107602fc3c081d903920ed6469861111b1092643b802b03ae1e0405380bf0b2e20e417882490ca212fc26787c687630fbc1fd85bc869f131c22c433f88ce119406c8b08867b232462c861d11a90c764688653007a20640c787910ce612cc122830f8c3e233a17dc57115cd0bce000886d0d3a216a148c29102210b760b680ee84f701dc09083a0844306d45e0803c843f0ef42ac854483cf16ac30640a187560282092c0d5102d03c626089ca80630c740328031076a08ac12540a1814203d40f38665037e18fc3458941033222343128221015a02d442783eb0652194410f8125158e2a2c25283b10c4e24d440380f5115203c406a827b0fda0bdc19a89ce84f7099c09580ab07ed088605081e70cca06fc34589410d1225644468625126a088431388a8844311dc0cc863f11e2201406a834d01ee0cf419f83350dd21fb43c4822109660fac213850912e622b211ac1df165508866018a20843f16e459a41e78c4e028445481bf1812213c0c68235063e22343f680b5066a29641a6847b0c3224244a581678aee28f20a1c57b03be0ebc57940a18c4e0282066ca4d061d02861d583f50956194c402892111e221b4454884f061a0284141814312821a0c48887410dd2223405a8a2f130e324c0e7894b126a03340b38908819b0c3448887410dd2324c3a2878d0e861a0c0c68481123225d425a80cc82cf10041d7827a819b1a0c2408b83050603f407b816705e6011406684e9067a1df43bd86b70df2079c11085c70da1050e14185e7031a22a41a78143111a189405a8935043e288434584c70c9e25fc5ef85a309da1c8417381330cc6188c2f08a7d04e609a43cd823b83b2084210fca210aee159c484881712a5050e45487ed0c4a0bec49a40a1909e063418688a912b2028444680b50286189449a80d519261b9c311871b12a6186415688171296073c51d8908828715c451040b3978626ea050c9590d12063445488f1100a18fc329894101420d3c4bf84c70c4a2f7449a84ed0962045c05987ed05ce22343118663016a254c2fd88170a2a124c48440b3831a0c3417d833505761ca44c686f70e321cf416e837f043e08ec34281430fba02cc5d644c9906a186442444ab8c4e0eac1fa886d0992250409e863f07d622a444686191296138449389590d060d3c25544e186660cd43f683210d751326454868b138a12444bf862505ea1fb44468935066a2ad439487190c320b844a5811717be13b456044b9897221ba019c575006512e630b8854895727344b444418aea267a21ac717174d0fd630d81be8757194c0aa434f81aa2962092c4f50249023e0ad808f02ad0d3606a887a868b184c44543438c262562196c4b91606167c4a443118c26213a17eca310b6a14ba179cb83008e0bca146c2ed02460bac113807f13ae1684146844100c22a52050c0a112810bce44b84e885cb275c004428181aa216213fc21f05bd09860f881cc82ef056c0ab80630c75019e627806702ed097e30980008487074c15641c385720aec0f581e91575037616f81e518d900060e180170002194c1bc826104fe097c43685b701ba28044f6856f0d61037600b8261038600041d7825f10da22341fa80dd04fe1f7c4a0867706520c7c42787ed0676090c2718935039e100413dcb2b084d097e00b80010386098412f82e5097e2f7c63c425f8002070c130825f0802192463c425f802e223418380dd0002070c130827f0fbe250433b8199075e248440283c7126a11dc26e82430fda0c8442780b50aee0bcc4ac85a90a6e073c51782ad09c60a0413d8723068a1afc3c6825e85e702d41838199075e0a0c4888a2f0e821d140e786e90f1a29fc07e850707863112172c01706f200040e1826104fe194c617429d8b520a262b789ec84ff131c249896c84c3005c525425f8ed611dc26e850706ee10ea122c477135d08d63278c97084d072e1d785771412076459d845e8387005c4468a8f002f187c30e80010afa005c1e1849903862e2c0e583af057e32541ee805314562ac20e5c85d0682072c00080dd01ea16540848a408397005c0e18b8b110a005c5c5873a8387000431080dd01ea16540e18beb140a0d040e589370213035423b81088397185c4418477069d070e0008499078615f437883af07ba2ac4288863c82a3256c0a7c6171115051630b888881a3253430b8886813b18543d140178c3e027400b82f50002037407a85950c420d34068873b18ce09fc62d40d1893215f431e86471561027600b82f50002037407a8595013a250c31088ab04fe02a630f8936813b187c000862101ba03d42ca801705ea185c1a64017800202a434d8abd002e000424f80a90d36187404e861f0786131c4e3814502a22d8406841458002037407a837901a2110c4358a3281a318644a44017800202a461586750bce000424f80a90c3a037404e82d5098e187c31080170fda1f440a78c5a802f19d416a84fd064226243808341156a1cac3ea8619002d02a6000849f028a03440e180a912b5070e33a80d1000202740a2861d12aa1884455834105ea03740e18851031a2c3c47c41c389922ac20a2c09d133e034630b809d8002127c06e80f506f2) (ReplayFast.packedGroup 6 0x94444861303e2222413b8952804b23542f0802483e322243098161028a255426784bf148609cc425818f111202d40f884b3000e25444a98619128e168c645890513322ab2139c14512aa134c0b041f1828a25540b0888903e2235418484d3109507c60a28955111207c44258313060221a445e889318d107c60a28955111220040f8886905fe01ec45e41f182c213542618a4305ea325a0b0cb750bc2254c0f8869d0d0e05820f8c5e112a6001c4a883570cea20a40f885e112a619dc24c83df004a2354528884b0bbe22f448283f304e6196a33bc1f108b519d60f885e112a6127422d42738cea09cc41446758bc2254c0f8847707e519ae30d8a0d0079168600389510ce61682139c5e104e619d448284710bc2254c0f8800709fa19aa33ac5e112a607c423983f28cd715f402a861f022a0f0c0d987c88cd3076451341059782041450a416589360592300c325030d17160958ab88a77171432b41f1911207c429d86010bc2254c27e888918c6197e34e8687007918060f885e112a6197c30f893108e6180232fc1f1111214ee4148477090224c4482840118d107c62f08953000e25440f883578ce605520f8c5e112a607c4474427384e623520f8c5e112a607c445e835710520f7c31088a516b605521abc5e112a60d5c48284630786001c27e819a86af222463485e112a607c445e853b1052196c42583df028a25540e2832706ad0f7e414800707be254232dc9531052063c00389510cb62e0c3c289bd02aa276432ec6211149196e26e81548a7717844a9849d111209cc2ba88d513de318a0f8c88903e2318a1efc1710b4107c60f888291112190c31885df0a7507c644480c3017a03141ef85e112a6185c0f889548bbf0c6c1abc69d0c9d07c63b484fd1002186c01e831b06ae07c21efc0c5017a1da400384fd1002189c01e862106aa287c07180ff10860f7a0f8c889000e20040f8884303460e5413bc69d18c507c61c88bc1034607c41168aed0bbe09da1abc49d06ae0d645e0861f190d14ee46a8c4300490f660918a9a823f0a842bc863d149e0e4c32d816f0e620d6403f827104ea047c30583d90a75196e03a80730126304c08f4007911218640034655809a30f211dc1f3047516ae246845a800f251c4448643000e24142b786410bce309c6024007878e16ac2b88655000e18f232ac8890c87184c4a945ab8c82235435386a10b5519062f082728c0327e448245e18c2622222e6c6890c95171e47489528b770e6c1ca835f108516ae4a9860f12a9168630d8956838b009446a416192ae000446a4087866a0b444c282ab0e722d141bf82b905be058412c8087179607122cbc0650dc116161d784d317d914ae59883b715160022289c0c3162d09ce4a9804b80020552012c0010142255a010c5ad065d005e350864c800f179c318863902aa186c31088e9002e229424882a10a2624f40108007093a179c31880170b0a1242010c2a113b6085c0fe8a6b04e225f41cc4007800e0084012804b17f207f422f82730a56182a289c4130a25161615088291802015c0848093154515ee1cd839303660d622b1c2e105be046408d88ee8a57102c2254291881e1174002829085470de4295861d0ac6309c3538c2d18521904151861f18490a8e1bc849d0c360a8c30e846309ba19a41e187d90e2e066c30089068337187424e86210335158e24e863d0af215d4610895a8a7f2c4c32f453b881a25f430583990f4a112a295c49d13de27dc2ba8a7882ef04ac0bb45258c32184c4a545178c26215216ac2d501411446141867f0c6a1eb42fb44e18c261f9a230c61111a50ff61fe8013001200441d08458861f17243ca85f0814f15d405388c90c36124431088950c3a23541878557138e131c30f869b145a2ff405688cf10320ef406a847b0b0e205c1a7875502fe0e945e2851e814f0ebc4f68a090b46029c4668460861f232446e88d10922235462c830e88db0d2c236449189c212421fac5e709fa1abc1fa4047808e065c07d44918c3e144440c86210921144646b84f58af2137e24e863c8923233c44a879701aa21dc26f88c911ae15e431e8471092a186c30e88d111ba235426e83bd08d61ddc36282ab14ce22bc30b88db092220ec274c0b51925137e46b8579180905a626f811908d626840b444e3951211ec06a86c70caa11aa270cc571859130618788950f2e2d6a148c02505211116222860a8957137423540dd8e720aac06e82b8866308f42fa431d8b861502124c195061a0e12118c23105d5029e43b824910ee00ac3c080bd1032029c16c8bfd057f188446c40a780561e0405f80a7057e236c19881df17fd0afe2558c0f11b202b405382f510ee073c156872500561e0405f883b03c615d415f88d7063a2ac4260864b15ca23cc19e830e898314b422c848b092a0554467833d11a10c76263831d02a90afe2d486990c96115c29740a790ee286405388d710ee184c46c82bf193512ae0ef8314814f21dc05381df1431072662c88ce814f07242f388770056073c18a81d90f0202f440c861311b215d41fa87b7014e12ac464849913da2ac456e858b0c8616fa255c61f119e02b423d861d0c42235444a879701aa0ab42c3871c814f073c0568877039200ac18a81d90f0202f440c861311b2187c46780a702aa188417888950f2e22bc156834b0d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x248401b84730839107e3098921124a106c20f44e18002232a20fc11f08e2184c4908925103e107c4f986130afa248220fc11f0c26248401b8477083b187c487441b8afa28b4335411f823e184c0aa89208757186448b411f924a0eac332841b006e184c490841d0ca619cc06d891d083e127424c848b103e23ec4878621023e226c19380d509c62104210c6e500ed107e30989210af227ba20dc613083624821d5c613124224941d580370837055449084950002232c4f783f58aea27d21d5c61312420eac1fa878487570eac49243f5937a107c210865702a90eae20f841b0a0212cc59f8613124213f41fa8619122e0eac420818f0c82207a1fac69d0d0e036a1d5c4fd0c26248452883ab01b50cf624d84e081b7184c19e800101b50cf6309803711b2124419e86a507ea234a352c33d17c107260e488c8867b00dc46e861311b20cf42458698867b1a64467849109320cf2260c4910ce618842604699814e286216cc2d905ae2062145c297051601fa081c61d03ee040c50a45a5811e0d640ab4253845616941294037806e2212342c1b316ed13861d78055191a07640f084e1017a117201bc617006d19de37280fa824f0c344c54037910a00dc09345c5851e17122c7c5650b1d15262d18c7884ff152435082a10b3e1594303427384fe09ca323c3910c8e0e6233ac6a11595197e19089a88cbb126c4b6465b84ee0bb22bdc31b0af5190e1ae83988c770e2c13a862f81c60b1a01dc9930b9215541de8b9b0075151e071807e827f0ad42a340378c62250c0aa8001183618c400088d10c5e00dc39d8641104a18ec43285df0fda1fec47389130c420b2430f8ab114a2228460c892d120204fc423834b01aa0ef405a8ab5069a2d7c4768729031607a4022871904e5190624e89c909bd18ee192864e8c5f18bc32585a30e7518be318800111a21cec2d18575172614ba130c04b11ad08b611682608c570a7c56d415182a216ee45f88d70b760fec0a88a4906590a8e4ac82a3105516ee2dd85df0c530d144ac45bb899e12fc5a64003800616ea0b0c00302c1041600181048af7000c2bd411f8006047a110c003044105de001817688db000c236402f800600ba146c0030519188e00187ca8c3b000c5e045e580062ec203dc00300f51716001883c8ac7000c41045398006206a1d0c00307410fde00183f689c3000c51243f980061fd21aec00306b90db6001836c87db000c39842a580060a921acc0030c7509de001835880ff000c03f42758006210a139c3050ac507c60fa840881430c842e2409d8932117203bc0b5116500fe00183f90eca2c9406187ca807b000c1bc80410f42194c01e83ed07ee0fe401f404180060fb41fb83f9008202743188076813b0b6c139879a80ef0004050875a80e313943c74041801a0f1201fc4fd092e00dc1fe403b8b0e032c336891516b9003630987788017176c1b1866280070034001800b007607c43ad403b801a000c0058539007615f43a8827504ee02743d78c590c3e1dd201dc00d0006002c04e87af04ee07c43ad803b0a7209d403b8071007e113c020861f0eea31643a8849907c509d61648538813b14e424a853909c20034001800b04ea14e4006800300162ed42ba875d13ea027229cc4e1100d04de29c8136823f14e408f4007952e001a2f0c5391645176629c8be28bab2df4003455b8a72156a0fdc1fb000d171e29c8b048a47148c00343f18a720fc22d0cb37000d15fe53b80068ad729fc00345699522001a0fcc1f9000d07d60fa80068acf176400345658baa001a2b0c623000d152e31480068a9315ac00344fb8ace001a272c62b000d13562b28006898b15a4003426b8a7209aa0fec53903f910262a5800687e7152400343c38a720f0a1efc5390bc90d5e29c857e862f14e418b434f8ac2001a164c61d000d0a4629c862e84ef00fc401407780ee00fc270880700e2010401d82770fe615f424c87c884ef01dc13b87f909c2201c006800300161ebc01f861b10061384403880d18b21874400427789c2187c403407789c2201c30f84e1100e0034001800b00ee09d63c0827380020eac3ad407789c2201c24a84c507de01dc35483ab09f611642048514807f13840f8880d000200fc3f741f189c2186c403403f89c2201c2bc803f007627920e2c2a109c9065e0cb8a74828b1a8437140258c2e31d2003c007127a2dd40e284c708b62dd44448025028a31a2012c025018a001c49e81c50c8223545ba81b7098e27ac444827303e2104c321427396ea001c49e81c5069d07c6003893d0c8223543518409116e0ee20e2c025000e125c49e4161863615ec1ca829f06b10516003893d098e009424b896c804b22240128642826f09d42f240259112318c318802510520714003893d0d36222424a834f12fe18644a3852717690096414888905b20b2c32e8952800f2224012800710520f7c16c8952800f009400384fd111207c445282cd12a6066c4828889004a07c445282c911aa0b344a981610966001c4a8849d0c3616844ab827308c6137464c81450f0a25544de89ef09a6133c25f89d90aea290c45e829116ce0c6c05e858b026d09ce012888903e2229416685c683e322243108642804b2224634814512aa009441484fd0bc2254c32f857509bd066e3db819a804b001c4a880250cfa19cc0aa8952804b) (ReplayFast.packedGroup 6 0x82103c389020a0cfc1cf82c70a6a081c22a810c873f0e3408382c5041d0cfe2b88645065718c4313866b092d0ace159867d0ce62582159c9590cde2572148c20f02060144321426d880a100c1e5425d836a069403f41658c5a05941e184e484b308e419541ef892e19742268514802b02f400a41c1883a199a0cbc497098e266a044c0d708cd021e01a8c3a80df0a3c30e4035806a0d441a9834b0682137423a866f010e184430987ed04b221dc18d87e5142e022416980d508ce1ddc54489a10d8a0aac3c287b90faa065c15e863516c601bc2ae85e90e0e21f4280850703de15ac259818f03822e046398a808113285c309803506961fb41a0866f010e184412c8877063613742318813011212cc328828718061644136865d078221f42ae843316d2170412bc4fb14fa07c41fb40898c26204c50b803506961fb41a0866f08ea021c308825910ee0c6c1a8835309ba13ec04482570c6a0acc2338a890f0a14045e9842b10fa015424d83e484af095c2ae887c811313743dc87c115121e34232808917a62c2212cc8770636005e4458b4b002d095e443854d0e06288c4f640898112141211fc6a1171d021e3298631055e118c148403589ba19bc2318035059a0b4c04383c30c22296c571819d9026050643e8165110d021e01a82d3059a0b4404340cd80aa126c08a408789ba11d4337860f0c2218cc52d87d90fae1c5438b878d0dfa119c23280cb0776223c443881310ee13ec0b28a7d10fa021c3bc80bd10fa221c27d8a650282222c5a5827f019a1a84150844b0c19050626e8b83193210cc0bf84b3021a117c02183ce810f221c27d857f03e216445a585c10f2500d626e84750cde042437c87850f72183c31a86110c26296c3ed87d905561c5c01a82b908ca14f444781410dee12cc0438193180e141c1df84390e921c020a0c66f02121be43dc84750c1e18443098a5b0fb60aac15c863509ba1f6438b84650a7a223c01a839f028212cc25a80879502021c3814141873e0f9c33781090df21ee423a860f0c26296c3ed82ab0572079431a84dd0fb21c5c23283bb0a7a223c2a684090576036401a87390fa61e1438686530c622ebc28084ad07920cfc1df825704ba09643a9874d0dfe1db421d85e70bda178c2c4858d033a0bd404382df15021fb40a0823f1901067608b864d05e214743f68379023a06721cfc66f08ea1be43dc8a5b0fb60aac15c81e50c6a153426e87d90e2e119429e83bb08121704231839f0fae18443c2872b0a020f2419f83bf04ba1d3c3a4879f0abe17b421886d90d711cae33781090df21ee423a860f0c22184c52d87db05560ae431a84dd0fb21c5c232853d111e1cf4259872b0e07221c409865d10fa1c0c2ae888a8e570aac01a86130c2219bc0438a81110e204c32e85d510fa21542ae8c9f111621dc390c6a116a1021e17a8613064e0c843f6808710ed1c0e2d486508e031e7c2af46f98cde2e4237bcbaf0113022428046f38c8206dc1cc4339883a000c19c81a704ea0e4a07dc65b025a01fa00ec0fb00862baa00dc01d00360ab2378c4c70c951ba61af80e9058d070e04081c28dcf132c32546e38b9226ac585419b8afa066c31e433986ba06e400142f985f22d0a0c4c33903111b860d381b900fd169609585a48da712ec4b643f5875e0fd454580108d9f023410746cd8e961aa2139c68315b1047e08f8272810f047c04346bf823e260a0e1c11f03850d1e08f83468d7b047c5a446bb823e274a1f4c11f07d11ae608f86f88d6b047c3b346b1823e1af2357c11f0da51ab608f86ce80df047c03746ab823e1afa354c11f0ec51a9608f86b88d47047c537403d947e004400980090079032609e80c88d3f172c13e85f48d37069c03f43ed888e0fb234bc49513c1135626a89ec8887131c28a84430b52109208fc11f10fd199e263864e84e70c14139430f8cce0c3a0b4c18502d102861f780a0819b0fbc06641cb8932072a274c2cb09d1144e0d58512808f1204023462b836618aa348c2cb1569002e34a800a844301d4110468b8ae22ba206dc6a101b5009631f802489fb13f4357466b89fa1ab20dec4fd0379129627e84a48a3b13f4358444b89fa112a227c4fd089d112627e844889ef13f427b44f989fa13e201bc51d006d146e28d80368a33146401b45158a2a00da28fc51f006d06d60da8036837306e401b41a5834a00da0d3c1a7006d13ae2758036897b12f401b44bb897600da287c50f006d06de0db8036890f121c01b448f891e00da286c50d006d111e22380368887110c01b44f189e200da277c4ef006d13b62768036887f10fc01b44cb899600da0d6c1ad006d133626680368a17142c01b46418d5600da24bc497006d131e26380368943128401b45a18d3e00da271c68b006d13863548036893f1a5c01b4495892a00da0d8c1b1006d124e34d8036883f1a4401b441d8d4600da209c493006d036e344869f01b50fd62d189ec875716d42d0411f823e184c490419b893e00da08fc2c90756047c30989210336207c16586211135066e30989210336012c465419b8c26248430f8575121e066c35384de83372474209861b006e24a462c819b11f5047e30b86131242047c20f88fb07ea207c23d841c87eb184c49084e307ea055420984e087eb2494309892109c6047c23883f489c7107c47d811f0c26)) (q (ReplayFast.packedGroup 6 0x146c4848471090e135c49a80e112b22d4451040e1877a172429f40cd8c1618342c4813681570ccc1b08b0b12c1013e01380ab1212013c0ff81831119013e0558909019a09d41af8295053e1ba4163817902e6223430c894b0aee2ef410a8531009e2f7c2d1879b09620734324865b153d033613a835f019a0b1c0ff86df191a252a066c2a1052a09d416280e912be18544a58bbd0aee085402785310f3614cc0e683ad0b1616fa055c27909ca0f1c01382a1052a09d414f895910da0d7c2ab888d019a1ba416380eb02f205b449a83bd0c4e258462c861912962ef4055841d0176052c22685b50a690336150829f04ea07fc1028959078e18b449a8a8f0c4e258462c8339083a069c30c894b019a052c22685b50a6d0336298864917be13bc28d40bb898e146a055c95f0b320c3a015c5a919110086010802791b2000431389608047184c3cd400d819a00ac006849714e50036290800d01c2038c011888b01ce0402011c00d01960414000802702ca21f42728479077a2e345ca400d820a000433885210056009c23180f509ca0f0c006819d077a30ec5ca81970dea1de43ea8b3d143d003605d85210056222c073800d0ef2125c05e80ab021e116c01181ad034a12ec09c40bb8056125c05d402b804e118c01580e101c603340b284e5022215c40854111804e118c272810102172b3c082c6271121040629c800d0caa1de2066ca110c620004060c61b112100ae0808a1f058e07dc0158027020207ec50f80c10ef202f405586210c4e223444884dd020a246c011816b10ea03343af8ae310f904160288221021903060ca8027020207ec16381e5009a0314086811108e2126c24e887d111a156434081050f12189c013897303f61f9443c889104421374460891b06ee301c2e885cf02be1aea015c83500560304639807f02421de2083c11d02321aea082c6f5043d0406013846301ea04041b3836f10ea22443af84dd000213941e18ae30c220672080c333004e13943108627111a224434084dd02020da403f80510442044c24d887d15c6296a080c02711221374001887506e61d7c0b78ae312f2015437740278c5a009a05dc051036a044a015c83501762ea2013c6271106000c467825f1271008e055812d14aa01fa00ac04d166500360f981d9039a08ec13285390532038c1638369145208da001c00d00aa005408080030046076408386ec8047000c00680150202041c070802f08b90036013810500060034015802301c609d41628216820b000c0e389db04ea0d7c317400d8402003401040278042042c10081e1004e0414313875a820b008400181d9142d009e0f0862d020a008462882010042081c24b8203018600340db80030416008431884e503ae07641ab86f30c820d7422380270a3d081e01084e518b2184430980e683c3008400181e1142d080e0db849702290416082887c8403038405e8022820b184c010c621000600840814023942a187408640218042242402a89fc804318b4001802101c2008c081c88d177a2882011c49d0c42008a07fc94f18b22522011c02302061874509802101fe06dc00184e5126a0f1c313896118b225642b886ec8047008407083c70006008c08086210f360764207410380060454015802101c609d407083c709ca0414310879b0206276a082c11513a2000c015802101c21e6c44681d91441040e3cd81d906ad008650a861d002a044c24b849d0006285430e8015021a189c4b0893509ca316422981ed018602f44ac81d9143e252c1af83550c2a13e409a895f15821a84384401580060804028835d058d000e00a820702060084086800303e618b405e833e81cf222c2b88886802b008408182070226005424b40218006040c01080510406190a00ac0e7040e000c00a8104840f000c0fb802104f5005600181f302060084103839906ba014453282190ae20052103c2a10406005408640038042040c001829104ea0e1c31741058042188408181f703e60414103804d021a09ee07182c1150a01fa103c0e70206008450b89590f3603841508a650c85041650b81ec81cf18840818021020a0a441cc81f306ba0b040738a65018a02f400641058042040c0018275070e038c163820504062f3c0868207020609d4071802100060e1c1638203021a287c0f6410380de040a073c4e50c4e258462c890900aa00840d9829f150a083c16086ee8043008408281f703e60cac073827b0d2607b213dc021020a07cc0fb832b01ce09ec27081ec84f7008408281f303ee0cac073827b0d3a07b213dc021020a07cc0fb832b01ce09ec0f686a7002909ee2f386210cd5039e073862712f5039e08282c5020a07dc30e802102260154073846304f61392073c021020a07dc195861d03e6039c20b862d017a1dd2073c021020a07dc19581f301c2039c19fc0c50ee90cae30e86850a8e043a082c4e50c5a18ec10780550c4e04144bd827b98761a8420e8613159d041631d820f0c421394316862700aa242449a8961004a257c350841d18b22562010c49b0c5a125c01084e50c4e18844b08909126a31644ac888d0d422a3a010c105004209d431d80e3040a080c086820788aa14cc50b4021804204141c8835d00a20b0c107410b8aee285a010ca17071a081c108823b043219540fb8051021601fc29885330c8a0e8413d832b01be) (q (ReplayFast.packedGroup 6 0x134c200858512de1a8453484e50c26204c3828171010502560ec8c8c809b00a426982af012a10040264095942e00a2035c06b18ba204a041c6650c26220c44587050aaa17245a78634809b184c4418705010e21ca014c0210052013448484d30c32252c1d781cb08b1013601480210106232424c8698805318fc43b89e314a1008601080950052020c026806b0c26003a035cc5d15c220b2026c32709a62eec28981ab0186000c0ab88df14ca043402687f100d500a619381c1140e00a40418891111622340b8881300062eec077c873010e220a04ac877004203bc04a8bfd05b20afa04acbbb119e025446c82cd112a139407f8c590c4e237207fc49714c103be2488a1c80430084077832710ee03fc080c4950d3103fe193819e81df0c9c43b8a1d10ee124430c88d3014e122c16488cf014331640aa4095893a1a62010c3c701de040450380210052020c04a8bbb111a22445678883010e13944394095820200840148a0701de0acc01589a90b222234448888b0aba18d43df86fd173a1394048c873010e02362a588828057120423f882c8053134c350864e8043040407780211352134c3f18029166214ac55c8095149a14b405081290c4602345dd851300d601d411b802b11be2992015c02b05860732046c4d3078e294434e87e3005214ac55c8b31012a29340948623158e028429685270d42199425280ff02ba01ac048808d0c5a1644503821303ea0d0c21985570fda184c4b088a906961b8a07fc4d3078e29443f180950a5614b429381af071e015c10c409589a6117a014ca510d420ec426985bd08be0f1c2698029077205740ad80050342158c117813a8043040401080838d3a2942011c0ff125d008605f80c70046040450380ef09a6186401089a9138a1a842dd87ed0c26252c0418b3117be155c09589d7123e0e2c0fa85688107134c041894b12c21fb41598959150e2cc432f8433002616444a289d709ae05ec1998c5509f217242a54021818e030c50386130106258441680950566256421989a90b220084454834b02121b8c085c54b126902562a683c70106252c4ac855703ea076404a4105801e22a2080c8771432134c3278a1d0c72029a07eca87166228fa077c1c1138a124c0cf40ed886e17da037c06f02c103ae169818f0f7903a620986d281cf264c4bb40d381da0fe2027c49708b500ce06d8b508057134c193851301862204048852b00d5002e34a800b0dc2146a013c51710aa009c30b886e804f00ac42a8a0b0c7e013c4368033004e034c419818f0aea05544f78b2d0c3e11c4431885501aa02d443d833306961fb42ef831b16ce12bc07340d3864e193432784c301cd00ce43684950066282c42a4033805621b4019886f01d2034c4f740e9806621bc436802b09c21bc2073c5a31815034e2da80d2806721b401584e101ce00cc31e40e7892a21b2015c02b10b5009e013881081a7168c2938419011f12fc22c404f90da21bc1798c32804f21b4013804f10da023c2ba857d0af2000442d80d309c21284433861510de038e263842481a7187c42f408f90da12e430d887105e6137a027c2c910d900ae4368001004f186c438400f8c4e13940278027001e22340fb8021149615c401582c3011e034c54780db16a21764267844a81a715c454780db0732026c2ec402b911a00ac144408f8c821b841cc408381b602ca010c961004213940278027001e22340fb81e5105a20144788959004a257c07183250672023c1598171072205fc2b1884f016a18b449a8c5909ba11dc48481671296153c5808b6b136a1bd406986e50f0a1f5407e8bd506ee020c29d40e383ee00944af895912c220b4071808f0566039c19385630721039e436888d109e0c4c41680b502e218644a5862d0cf624d459c8c590fb6242439289951919038e0fb82c3083a039c34d839881c3077c36780ab864a31ea007c027009e1394010882d004a257c07080ab058e032c416862d126a038c0b682dd00fe2c84002800f18ca015c10780e9083a131c37887eb08220f52074c16d037a03a419385291351038e3138961111a0e641c880db083a0c9c4ac867b08ee05c442789b10841003e16380a5001e084410783d707b5003e16380a50dd2003c002862d126a032c41680e3042e010c07581e313da16d41fa40eb8c4e2584192814507220ce44ac817f0cf611dc0b889b10ced038e2bb81e3064a0e4419c81bd09a61d1c1ea40ab905a038416380cb12be223403980e70156014c569820f042e25642bb88e50c5a189c33d893501de258423b8005001e05c44d881e30dca038c03b884e8157257c48480ab144103a631684a5164203bc002840e8157039c05589590c5a189c49a8c5912c1039e0dc841d073102ae06d80aa81c3257c446835d01c2023c06d8619129602ae2b885a908461832047c88d06aa1fb41b0896106ba0ccc4af8959056605c405587db0e4a1ce4047886d064a039c180884f07d606bc031815d01c62cec08b81d705c5039e19282df05c2086c08b80e3109e02d41568619039e252c2db824c81c70c9426981af188d023e1aa87ed06ba0204199895f100a23c417f861905c2252c08b80e3109e0fac19381af02b2023c04686691675038e17f80b50486047a070c36106ba0ccc0dc841d01c2083c10b8619129614a437840e1898e258404b80530a3e) (ReplayFast.packedGroup 6 0x179c09484910d4e2e8c24a85e70252124414882c902aa1a9c10b861b0c3e01d4417894d101223d449b856d0c4211dc31e88ab09320fc406a890b077a12ac60082a1012e1ddc00e80cd0d8a0aac15d817f008e03dc15e86bd016e02c450740758bce04a424882c90d4e085c30d857917460a84310849914a204dc04b80cd00ea1762148c6190039085e10b86a709e9085e31885e7009612420b0c2cf02c201020f9c1f30de103060608216819b03341cc404180260102146c57114510a2e2da86e6850312f451f40418022002402087a080cf16940334027979a009a0afc15f004d005600a802681c30384013423984720ec2014c2390051008611c8020815702ac013427b8c6e009a033c067004d094e129802684cf0a2c013426595ee009a130c597004d05de0bb802684bf0bec013425b851a009a018c031004d09564f8802684a313440134235846a009a127c68b004d050e0a18026849b300c013424b9126009a11dc5d5004d08de3a380268467259401341db83b6009a115c267004d01860308026844f1eec0134221948a009a031c063004d01b611c806c843708ac01342198b4e009a032c065004d08561948026840f0a540134205847208ca101c24f004d0806128802683ff16e401341fd849a009a0fdc255004d07de11c832e83e716c401341e38b6e009a0f0c31f004d07760ee802683bf0a5c01341c38532009a0a8c323004d046e19981c304ed02be247851880fb18a403e863104c101f603e87ed11160de40a88b67173d01f603e88ea8147046c05780a30eee11a203ec07d02a9053e1a381690d4901f60ef884d0c620d2c151814f0c3e24cc1bc895b185a0b2444586910e4e13a42638495033601f421241df86f2222c30b895b185a294201bc0370a32102c22641d780f2068c2f241c7891a071a0e5c227004d071e22c899b005a0e82037c06f0af506f62bb833c835f092c013411580f6204a052c113014a04520d6c8b50a0d069e0bc881883431804013407580ea01e40de419d833a1d82076c28501d9067660a8493102618644f08826830f16845a8417b830e009a0bcca53000105ce2d6802680fb270430d817b0aea00a40ce89ef02aa187c238869d093212540d081730ab616a403e8b5082e712541a584710d3a02d40c78173034e12fc267845102f214ba0d3c64b16a2164449986730866155c37141a1907e23fc05a818f02e5067646e80a7098212520bdc613009505e60c780b502e62a0c2d18c6682e70b2c26e828082170b24085408d8826131c629403582e605e400e888d1122183c4478a1702f6222c2ae855510fa13540468b2709ca03a401a887282f700744468a170b5205ec0c1c5a10de105ee00e888d142e224414e887d0ab213944398035011905e600e888d0c1e223c2b085550ab215445a58c7f10f905ce0b3801d111a18d433286790d0219fc44784c7111605b65a88a1682cf007444682db1026007444682d102cb00344394161899e17320afc571194102161e68085079505162918ac916a103e6009800900220e8a04ec6310c3e055400088ce80ab13a405a871e8087118c1e1862111560de435384e10d2630b44b18c5909ba242c0a28055105e165406a847713621b9424c8c95075e010c07c809c80ab15f42518abf00aa0eb41f1844f02bb06cc64380bd0d0905162e9801c825b185c00e411983be009a04bc44b084601d404b80c193b607f203dc01d111a120c23e8485110621f403d84c70802285a03dcc75003b0b24060888b0af203044458145003a137c409401d8182222c0a2812d194a030444581450c62186c448800110ee1884439801d110e04642a983c709ba03544708aaf0b820a840f2860b081a108c225401d8182222c0a281190c62186c448800110ee15b4310887302ba057c23882c90542187c44183bd02c2204c60080d509561ddc36282ab14ce1fb403d8835031e00720b0c0c1111605142b684de82bf0304445814517450576060888b028a04b624a8ba2818304b40ae80c1110d0576318861b1122000443b812d02b3138434b412d8bce04641e3861b112204b4164411990fa126408c414181aa10d209dc3bd063a096c418892282730a6c0134137899e19d2060c4950a42030408c88870bce04dc164861f027504de3188141110e051409c88770d26224409b82c8827304e40a2863f06f2186c27e414189c2107c0a041458c621a9c347814190ee0004448413b97ca0f1c56780e28273223c318868713c60004553413782320f1c096c61f159d046608c812910ed039e5d580e70e7904a6318804a82430dac175411993a20b2444581190d2622442e483790c62278c27086650c4221cc43e8ca508c62d8c09083c30fb621d4155834b0c2a050440985951569048644581190d2622442e483790c62278c27086650c4221cc43e846316c60f0c3ed87d905561e342be861509c21a4c44884dd06f218c44f1866510fa221c0a088130b2a11dc55a8997066620d455889ed06322bc45ed411993f621f2088c325004d043e1ce86cd075103f607e8508821b136c32b40fd8952141a041c68105a22d9202cc3bd15a101365b7844a805300a40268327181d0136010804d11920164528404d938a00a402681c108c2070426980e901f9013602688770c2600a2026c029009a020c50b40ff850a29b2041c6a1068a)))) (q (q (ReplayFast.packedGroup 6 0x126c5e440798a96139403887210166099c08882f50016037c30980470bce252c49a808b00f2075402a40df801603bc0ee407181660a7426286a10c9201c4149816080e3002c25f854b099e02cc088831b008e09fc10280df084e2a0c0048011010e01c213fc4bf099e09fc00940b380161a8405988c30c9e133c326859f0a962a0c04384e515650a7614e81dd0d42051450b429d8d4205140238524828b002c0a285a9069e0bf42b2804c835706ac1cd429b898a111214cc1dd0cde0a5c390888b0aaa05c431a4297942e0772132c2710ca1049e03d860f0506049c44785f104f609c4561424b800218c41bc824b049a099426340a78bbe029a0e4c2170b5504060538c5711b5014e1f083dd00a6113a053c49102aa0b2408080a70932122c0e440a7814e0c52080c10110ed0a2e54480d509ba11dc23341f784f6193a0abc5c1036104f609e81f680db04f40364069827a01a209ac13d0269012e0ab804a842b08540254281899a012a031c0630095031e063804a835706ac025427b89a6012a138c3210095099e193804a817f02fc025412b8256012a132c6530a39098632984f684bf194c27c425d8ca60f7a12dc6530bc506c633181b084b313c40d84255893e06c211bc5dd036108ae1b281b0844f0d8c0d8422586b606c210dc5d70361080633081b083971a240d841af8d1a06c20d4c687036106362b081b0830718940d841778c4e06c2060c3050181033e3368b5c807711e401d405585960152051c0cf0145038610380e082d7120c17c4127831a049a0afc031131d056e2ca8c5c82a7070c12f40b3808e02ca091c52103050486023859c81e305cc0af40df8b3e163a061c04717b9026e33880008133002c03e409389da06c2020c6130081019e309806680f320b4023882a80cf000402081551059018623989188083000416a81b0807f133c13d4031807e00c4184804b05ee0c1c17a89a9043207fc02084c30fda08ac0bb80bf018e0fda01fc0310612012c17b830705ea00fc03980630fda018410d821904ce0802030c309009600fc0d4830700c600c417b87ed10160de40308031060e0bdc184804b0fda0c2c59280c3044900fe17b803f0fd9019627181b0807f00c4184804b060e0bd401f8219135100fe184804b00620c1c17a8379007e04ac091807f024201860d88237007900fe184804b060e08ac18582f505e20d640e5807f01be2c94130803e80630c24025830706f20c0c115830b05ea096403387a300ca00c4153821b00c201e4039812314be0bbc0a9836d12e10186183837906060c2c1848031054e086c02582f50456096403387a300ca06ba018c3070612012c1bc830304560c2c17a825900ce1e8c032826102b605ac12a8093013602640d7822b04b2019c3d1806501e2086c1748b57044e018401842558456096403387a300ca056c130816b04aa01fa12cc0c7017e1e8a113c25b04ca0b92112c2150242089c03f836d07b1080e16b816683f309ac1014121839604820a4c2a10c820522010c0b50042012a026c04d0c0907ce4eb804a81f708bc07d41bb937e012a0c3c4bf0065060e19685b312b505d6261804a82df1bc42da85a30051034e27580d3096105b62758bd6825b03d43098114823b0b7c1708225023a04b2057c4eb015d05862b38606816307e4204400b8016168425e804716a202c4525414d8696298a058c5a1001612f40b6400b8162002c0d8814d007a16bc0c1414d8b42167c37840b18162167c05b4149836e0e6a058c04701620f1402385a109962d4452541078c320772060c2df17b2087408340bb84f22efa058c5a10162132c0b640b18c262b52014c4c7092e0ff2005c047016216a400584ed142e2f72005c4c70052168400583ed017500a605881490052168402380c117b9052630885af0b5200a414b85a1172e0306276844280530a5c2d08047005213b42858b51029216bc06041498052142c2e64029892e00a2060c3c50c222e5a05dc663011b17ec32540298b4200a42868b51008e0ed4014843f052e01042d0850d16a2111c33380b103e62b042fd86030bfe198c1b6817500fe09c412c814d17f20232014c2970b4200a433185db0292030403f80bb0a1e09740b58acb0962010205dc5a1017503062d080bb0052168433185db0c4e158428780990126192c2fc80c0805300a40a4c04711b2061c2304029892e0a5c2d081610052168414b85af0082052433382e715810526313837080530a5c2d08667098e02c424b81f30a3616bc0b781bb029200a45608040830f0a5c2d0818705160a0214bc59f0161077600e888c8047186c01141af84ce07740d742958866144212ac1dd04a9094600088d880cf09440334291850a1aea096c3e90e1502a6270819a813b01440528c868087242c62c89368047011c03e812d036218c4000849d0046236c05382c90836027424e849301c5008e00e8043093a0b2434e861f008e106c4f080e30c32008c4814043825a007416480430882137a021c0430151027631880011192316404e42178186012a018c0c7006105460a8804a83cf0c1c1898029009506c64488155154103de2398b40819b06c4025c04b106902de20e86f08163138c378404b8622132431880b1009620ea058c5750c36214c096885113de125402382c90c3e27bc24c855a80eb10fc0f34047825a) (q (ReplayFast.packedGroup 6 0x7c410481cc805f24d41fd83ef03da1e6c059825f1582045c09987ed06960342003c4e5000e0632004c27b0391001e004816101220b842a583c10002131c24b82d50016065c16e809d007a001c16c802f052d027616e83fb07ee095c0fa81d902b900f614e82a70079023e096816e801306340b0800900020244263849705c210740db816f0a3e02bc047809d0295057612d8269042103ee16e82b30636000416c8651052e12fc22883a1059a057407d4107820e05820a2c27b042a05ea06dc0db028904b604984bb0a31047e0de800185921394000410b84f6099c3284001831a000447882f1025a23d2000c001031904260d7802680030584083819d115220140008251105a042426382e1016e07041138909058a0c6c03581dd0042034c3f689350696035423d8691069a23b4394818b008a1c6408f4109833a058441680011152041c03581dd03ce0b5c48480210212073c156871d0516042a084c48104a200244ac8673000e0b142a58935051603540848b5b0dca01dc19987ed04e207ca16bc10703ba079c035882d115209bc17482d70a960b140e7893515160a2c056871d055906760b0812d8122152c0ce806b14d20b84005812d00f90b8626382e901d2104c170814d854e0ff2096c66d025a25e42ae86350f72263462886c7029a0d04309887510ee0c6c0e040d3890e034a048c61301210bc631f816084ff09fc03e42ef905a010446c402b825a00ac40e4161951e0b2463a40a182c202820a2c14501410bae39080a08497092c050416f82de02820c3c187014107160e280a082b30564050428d851a028211fc23f014101d603a80a0846b08d405041198232028211dc5490141078e0f180a0820f08ec0504027804e0282042c107010903c607880a0849b093405041a1834202820bdc17b014100ce01980a081c303840504095812a0282055c0ab01410ba626a80a0821f041c08742e798d60282074c0e90141095e12b80a0802f041c00b42e5991a02820f7c1ef0141094e12980a085c7195405041bd837a0282144c28901410b861d580a085bb13ec0504007800e028216cc57f01410b5e2b580a082a7054c050424f849e02820a1c14301410b5637580a0850f0a1c05042d38c120282168cb2b0141076e0ed80a0859f29cc05042cd949a0282165c40101410b1e63780a0858b2f7c05042c396620282160cb5101410afe59380a0857b041c5a542b394fa0282110c22101410a9e2d180a0854b149c05041d983b20282151c56f01410a762da80a085370ecc0504299876e028214bc52f01410a4e29a80a0851f14dc050417382e6028213fc571014109de2d480a084df0ebc05042658aee028212cc573014108e6274828b0dc903461708a1b1871026604c888e818f000406840bf817e031a118c31b1552323c1184227883a08661338228841b19cc52d89dd19310826137825a818f031c3cd4205817a03143bc41ab82a2081c0d54005800a03143f041ff84461bd418e41d58c0e0b3c10d8ad482bb000c0ae41b980be10b420341a9902a010443940619212018405341a580ce204a0cdc1a903962562083c611020d033610380cc826b06e424b809c819b03340a8839681e70354053c183126902860508611014d00a603286f103fe08640798028814f041c05040298052024c0538ac081af035c0f486be814f131c24b8197014d03ce0f0866681c7067441740d182022362061c25901e502860688a170141029e28c81a50269028605081d511a50286050869d1905028650b894b186e221c050831b1176038c102882704ce063c05a894b0c3e24bc23b80a68143252c61b80a11176221c0718205104e252c30f892f08ee193c13d80b5031e029e1a6834b02a902860718205104e252c30f892f08ee0284023820904720de444380a70186105405a818f172e0d342c58333072a0e4c2e282ee81c7252c0cd849501c508260508111043207fc4618b96840b008c4a5415b897a06dc05740a1942e252c011882712962d9c45d8047129202dc05089030c42228c0ad81550ce62d6c4f440a1808e2524164861f014224ba100c2010a3507560008155129505e60ee81d502f230ea0eac1dd022a11e40b3c16710f905e60ee8179001601f433685c90cb21f544db87d70dba155414b803510ee150405b83bd164e03a443e417983ba11d433784dd14b62b8c3ec87d510fa1e344db8167006a204c43b8299096614140c7827a82cf07740de8a1682c309540db805100260e641508275051e0834104825903621784298413d9182220a097c6ad0b36164c35c407b808201ec01a87c3130a059c18689ac8247233c020888282430004101827b039205e406f8b530676099443a40df85ea1942061c27b04e2193a043c883010e0592058c30d193e0df4005828300f9026e1a08001013626ca046c34b018101e609e806d04ee111c315407180e2179c03c84bb024501e630780788117002c61d407180e201e6005804712be12ec09087a680e3002c2fe40138456089c03f40118fda0bfc0ee4009831a1a8414e84c5011610f403884e513ce002c2cf80c313aa00240088013010e152c3ba407181160a7426286a100e20a9414d860b00fe0234058407180e22c1c03c408d87a20f4c04740798d421b5c03c408b8d4201c4046808a816700440978afa81170a7426283f300f2) (ReplayFast.packedGroup 6 0x29a03fc4b5096e1aea039c0ff146e2bf2037c0010aae0ef40ff84330e2a1c5c5cc80f715a2006408784b712ea2bf40c280490d921b2c355834704fa08742e5869f03d6098c3da402180a600f448481dd000e0de4416803f021204cc010818f001e041403580a7024a000202bc1af063608945ac864f095e0b1201fc1bf007b00f40038176807b184c0008007187604240d780390aaa19f402987e510fa21cc01e847f086600fc07a806f10ea015c03f80130102060c44183bd00e61d543d480f717321a7c00c808d80921b2436586ab01b2053a03fc001035e01bc43a805310fa10cc23f803d0212155433e818311060ef40ff80730eaa1e143d480f717320e9400c807f073205fc4ba80fd021d01fe13c85f70b220a4c105829680e700041de8a89132611a415a821e80af00044398007187606bc01c805310fa00fc037887508fe04242aa867d0c6a1ee44db898d0446015c199822b00260ae415d827500a20794065820f14ca0764102405780021f0438a87b91512014c43e843308fe06bc01e8183110603dc5cc83bd00322b4408780010f7e1bf43e0878d0e2a10cc23f85550cfa09b44ba80bb0bed00fe000847f10e6155433e806b10262a4c3e081410306220a01cc375007225641758007035e09dc13f82a10c0e086c21340398c2601f41ba82eb000e06bc13b827f0542071420581d4805f00042ab86730eae1e1c3d587d3000217240868433173a00e42fa869f0b36164c142892b0d761f340b18b82800f001c1578105005e001c309800100a621f42ac803f0c5a091a01fc00100a621f403e827f057a1a8415086070b8218b409e402f817e001a015c0010232093c1108173051a0a6402b825d178d001e1ba800700e60004029802b0b92184c339880511e22424454855718b210cc01f8935001200bc3f6834b01f61b8c3ed87d70b36164c39c86fd011a0a142fa402f80fe02f40f68103005e08c4213402f8636123432882c3005e116414f8051054a276a03fc31b091a16ac0eb8685084e08bc03f402b8002014c03e827f0d4209dc015403f8002078c0a28111007e081c08c80ab058e07f4034826b01c101ce000805303ba21e43f2887310fa03bc337847f0ab2002403985c90866025c05780e90f0a1ea45e88b9d0bea1a7c2cd8593050a1f3435d8185170503a600085c90bce07742ac866f132626f42e382b10a8502be00084330b92156423f866f0c6a1ee43df89bd019e1bf4086835306a22e742fa859b0b260a4204bc48d059e00240f18111034200fc103811901560a4c03484570d0901ce0008053057a01f413f86a100570a8409b80970389001e000806b06ea014c0158007015e2014478882d121222a424080b5031e01cc2e486730866155c07481e700ee22e42fa869f0b36164c142823d0f9a10a4156407780021ea43da8993137a1b142a18659056e01da074c00100a6242462c89350ce6068410381190966109c5568233046a1e143f6845108d901ce00080531212120418b807d026209fc350827705d60a840c38137063604b430687ed08a2112c1a5807310f60d3413080cb08dd02be1ba806b0056184c003401786622e72003c00100a60774439887d10260454077866f0ab218d43dc87bf137a1bf400380eb01f62e74259887506362b0a003c053002e01f413f831b05d604b4228800680570004035837500a60de413381310ce600ac478882d03ba242445485570866051408581e70042164416288b90f521ed44c689bd0e4a03ec15687ed03a604ac08d402b800219cc1ba826700d6014c01585550c6a1efc37e8613000221f413d8ac3173900be24681c708b208b4166802f00fd02a61de808480c70004150805302a205cc127811903f60a640fe806304d6015c109405380a602a4000810700a5015613781db023d014e0de805300a9025632780af0c99015608b841d01a203a420984c7029a02da029c117012a04cc0848053105a07740c18935020a0c4c02a81cf05c9014e529809502ee00040298483022e025409980f900fa19f42aa806b0c6a1f0c362861304de21cc649823b015a2a2c63e80e480a7045c07c805318a104ce0d78267007a184c1144131847e01f208dc11b05d903e61378117054604b204ac26f022e099411d812d00fa014c04a80f902e2294a07cc00112de155433985c90c6a1ee44de861316c6220a04ac935105a077408282390129014e11d826504de0b2c24484bf099e03e4029412d84ee0a5a08bc11701520dd208fc1ed16fd045e0008375020f041c30f83c2820f12641378259008e014c56e845881f7307400040bf9876003a04ac095017e06ec072c26f08bd036e326864f097a0b12068c29d0dcd02ce20e831b16b2193c057c4bd057d027620e828104ce193a048c41d004d01e632082a100ea052437982e300f100f61338ac504ce0b9c327817515a900be58381a301ca13cc098817c800f21cc236887480030b24272818d0002058401784c7092e0b54003811f03ba036c0cb8251083a05bc0ad83c1013900be0c68007115200bc0b0800704a20b14085811f03ba036c4ac8673121223c4402810705ba0a5c166854b0b0224d407d84dd08e61fb41a58c39041a1f6c3ec84b70e721e3460380c0805f001c454854b05ba0acc08f83c107f6001c0b081dd01b62564339810703ce000401781f503b2))) (q (ReplayFast.packedGroup 6 0x20ba00bc003002204a417781dc8023000c080819e800b000c0d380050022007400180c7068a19b400b828300f50076002807d000600040d38017018e01040028115006a1ee44de875910ea092c61d401180060004063800500fa155433685c90022069c00b804105b6045431a87b90f7e26f437e8759024e21d2008c003028a30ec06340058006069c0638005001e002c2418017008200d43e0878d0f8626143dc89bd05b606643378277002218b409184dd048a141c259842b01be0e1413c86570b820b4a00bc003181e031a008c003034e0014007800b0002000c06381a7000a003c00981a90682010413b87970cde120c04d80ef0242327c00840138006303a008c5e704fe093c0e1822102860a645dc802a801f000c447804111b5001e001887d00822322002c0030c1e031a001c00302aa000c011800302b2000c31080010006007402380530c3e23f403e85c90ce6001c00780050626316421985571046238c2408171016a00bc38d8077002e0ab2007c00100a6000c023861f00fa007430b804304ce1a740fb40078002014c00180470c3e01f400e861700861a740134005903a08e447f40038006003c0098007000a000402980110bce06dc12a8183092e028409a8113014a030c01b40138006003c000800303ba20b401080b5115201ac02989090026155c00388f1100a00140c180f3126a0ef423d8bb303d607a401688170302062c35886ad0f0600944af8057016e1fb416280a303fe129c35986b509ce074c022805d074e11ac544801e805b042454740218006001404e81be8027000c0ee800512b2002c54740078006003c00280030026001c012895f0bce107406881b700a6125c01684c7026a113428f4007800a000c0ee8013007225640108006807302745474007800e2562009c003001e0004001882d03ba014c4848005115200944af800b083a036c4ac831b0b92155c3f6834b098e02dc16280d3126a0ef43488b730a81000e30980050006004c01281b704aa223c00cc497011d00460db825504fe01f40088ad68027000c0bb8613000221cc0028025111e014c43e803b0aaa01ac0718003002609540c180b711060afc1de80d5012611a43bb877305561b7455a8541002b0ccc0ab401383061ff2008c2a104aa004c22381c50c1601c41004003800a004400c80250006184c000888f10e602cc43a834b02f1001e000813902e6190413f8153000e000c08c801500ea111c108806903f100660088005003200ec0128613000219b42aa85c900a6118c3fe88790fca21f44478039077a02cc3d4887503fe02dc58a85910be217bc076827d085d00ee03e8005011500e6000805308c61ff443e88130b0e035401d88728023184c0084021801609fc03c4011800a220c0088021187600b620e815b02dd008644180051876121c26380b7005a116c15f816d0191006600280911875004604e8c3a800f19040a9844704fe06ac066835d00c5001601e803f000e077401c805702120044010806f012e000402b87ed0212014c4848557077a07fc2398105001e06bc10c843311e220140398085000a02040c9801300321b0428140198002155c1de81ff09ae13640d885c1015600040c9805b050a10cc2ab86c30e2a1ec40a380f700320aa4087859b04821c3c2f940058002155c21983bd03fe0214239808901ea179c02980af017e1e743d9871107fe017c2cd8449018201fc1d380490456004c13a80510366027c002806c80ff00042cd80f70e6a06e2039c00100ae1fb408480531212155c1de81ff08e604140d7821901ea10cc478880500e602e404687850f221e2454487250df61c4c39a8ad1173203dc1d2801b00fe043c142805b03260ffc2cd8241028e073c05682d115160f1205cc00108e60ef4044833300260204057872f0e461a8c05c824281130d2405d404980021aac35286c900922e643aa8a89019617042f581b10482135c0e880890d6d032e00083bd0aae04fc2c340c1800209f42e585f2817f000405787370f3a155c1de81ff18920302057c0010aae0ef40ff847308661c5438b8b9901ee2b4400c8049021e1b24365859b068e02ec355827d043a172c0f586d50f5217ca042c001077a11cc25a84b709fe1aa43a587710109023600080570fda042402989090aae0ef40ff8473020a06bc10c80f5086623c44028073011a1e7439185410b8206c426b850312462b340c98773003601fc36d408d8002015c3f6810900a624242ab83bd03fe11cc08281af043203d421988f1100a1b0c38a8717173203dc5688019074a043c1ff805f00fe064c281814709ae02b40d88a8b058a0f14149829708be08dc105861d0c8d01fe00080490d960d1c05d86a50d4609f410e85cb03d61b44396407380020ef423988f1096a12dc27f86a90e9602141c0875480df00f401f80070072008404b800100ae1fb408480531212155c1de81ff08e6041400781af043203d421988f1100a01bc3c287890f162a2439a86fd15a22e6407b869f0032043c2cd80ff011901be00081090aae0ef40ff8473035e03d421985e700a601bc3d9869f00e602bc199822b002609d402881b3000a02ec03f850110620ffc224806d013d02ee06c8168815f00042ab84330f661a7c0ff80af0b8206c426b8501170612d425b81850d7502be00080ab8f3a150204bc03d000e) (q (ReplayFast.packedGroup 5 0x131c005824d00521f4443a85c701ba1f6a004cc3b000a001c263804e800f00140008003002a001c46c8009032a004400b82830d0623c40638105037a259c48482490aae10cc3a087430e8a1cd437e878d0bea09cc03085c30b3612d4354874b003611cc007401b8006031c00a80a6801300540038105000600140008011002a001c01283eb042e0394484855712be002449a83bd08e6236400b82830d06077401888f1100a259c00e873d0e7e1d043a18a8913261c6c39a86fd15a20c7407b82730a8a11a400d859b01ad00760018005042e005446c8283006225a41c2833502fe1fb41388651009604ac1624017800600140008011002a001c012895f00aa2424219855711b205140ca868303ba00c447880c7020a259c07380170fda0cd452e815f0e7a1d0c3a281e90e661bf43c682df00c212dc08e85c30b0617ba00bc11903c6051400a824d03c2109c26782c704a608cc0ef80688023000c00a8025000e257c06389590336007c13b8427099e086c144827f0099001e0008005000e00442aa80130406005c141830d153a184c0b340178c26001461d80070026065410180110cfa00840de887d08fe1ef401a84b30f8609344c28a5d10e90046309800500020d1461d8277000e009c008830d04061a0401081bd04fe21f42ac847f153a18d413c87c3130a327c1a0802a800f000400282170026080c00b8555003a30ec004827b01ca001c17a8031158621f423f8294800f001c309802182ca0012003c61310fa001c23f8034800f00043df86fd0f8626143dc8a890406155434080e710f21f9443e8883000e11fc02c4017868a30ec0028013001209ec0198087003d00560018631018e0552007c001086602a2003c00105061554340808306f604bc48640058022005c1018011025200940008021000e005c008800501c6003c0208065012a045401a80990de20bd43e187bf0aaa0a0c33f8591057e261437e837d0be2024c00a4021800e005c00886810046003c0108a53002e0044002804100f609e41418345057a09fc015c1cb003e133c0ea40218046003c0088017000e001413d801f068a294c00082830aaa1a040208483033200d43e1898502d624441c1887505ea0ccc0f98286803f072c1604007800a001c011800f00ca078c3784007803e0044011800f03c6019c0d2802b005a001c08c8020805b000400880170d0204540ca80350f821e344ba85550f8626143dc899315121f9443c8005155a10cc259824d15de21d40c8837f070a062419b86af0efe04ec0d6402184de0082015c017004f03c41a24023802204a4012402184ca0a3a00fc017003b051461d400f801e) (ReplayFast.packedGroup 2 0x480030002031c0038004801300541ba400580ca034400740018c2600140008013000e30ec00583450cfe131c00480bd018a085c101849700421de422c829b001e0d04067873d01620934577800c801f001400384c7001601940b78019012606d40f7400d800200140ec800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472809 : (runProg 6 (evenMask 217) (s2472809,get4 s2472809 0) p2472809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h58 h84 h90 h92 h106 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472809 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3930,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z999 84),(R u37 Z1907 37),Z2900⟩,⟨⟨Z334,(R Z4024 u90 90),Z334,Z334⟩,Z1196,Z2241,Z3283⟩,⟨⟨Z574,Z4107,Z574,Z574⟩,Z1506,Z2456,Z3500⟩,⟨Z759,Z1630,Z2700,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3950,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1030,(R u37 (R u7 Z1974 7) 37),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u1 Z398 1),Z4043,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1226 84),Z2268,Z3305⟩,⟨⟨Z626,Z4126,Z626,Z626⟩,Z1536,Z2541,Z3566⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z2783,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3969,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1102,Z2053,(R Z3182 u61 61)⟩,⟨⟨Z477,Z4062,Z477,Z477⟩,Z1384,(R u106 Z2362 106),Z3333⟩,⟨⟨Z654,Z4150,Z654,Z654⟩,Z1560,(R (R Z2615 u49 49) u59 59),Z3616⟩,⟨Z811,Z1813,Z2806,Z3863⟩⟩,⟨⟨⟨Z285,Z4007,Z285,Z285⟩,(R u7 Z1148 7),(R (R u106 Z2169 106) u122 122),Z3257⟩,⟨⟨Z522,Z4084,Z522,Z522⟩,(R (R Z1470 u25 25) u61 61),Z2392,Z3425⟩,⟨⟨(R u7 Z707 7),Z4166,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1586,Z2674,Z3663⟩,⟨(R u84 Z906 84),Z1868,Z2855,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1008 84),(R u101 Z1932 101),Z2908⟩,⟨⟨(R u7 Z343 7),(R Z4029 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1205 u20 20),(R u106 Z2251 106),Z3292⟩,⟨⟨Z583,Z4111,Z583,Z583⟩,Z1512,Z2461,Z3506⟩,⟨Z768,Z1636,(R u101 Z2729 101),Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,(R u101 (R u71 Z2000 71) 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u65 Z424 65),Z4047,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1302,(R u37 Z2278 37),Z3309⟩,⟨⟨Z632,Z4130,Z632,Z632⟩,Z1546,Z2580,Z3574⟩,⟨Z795,(R Z1737 u42 42),Z2790,Z3826⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3974,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1109,Z2058,Z3204⟩,⟨⟨(R Z487 u90 90),Z4067,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1395,(R u106 Z2368 106),Z3351⟩,⟨⟨Z681,Z4154,Z681,Z681⟩,Z1565,(R u123 Z2637 123),Z3620⟩,⟨(R u65 Z843 65),Z1824,Z2811,Z3874⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4012,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1165 71),(R (R Z2194 u41 41) u59 59),Z3267⟩,⟨⟨Z531,Z4090,Z531,Z531⟩,Z1487,Z2408,Z3434⟩,⟨Z728,Z1591,Z2679,Z3674⟩,⟨Z932,(R u37 (R Z1888 u5 5) 37),Z2865,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1937 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u71 Z363 71),(R Z4033 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1215 84),Z2259,Z3296⟩,⟨⟨(R Z596 u92 92),Z4117,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1516,Z2475,Z3533⟩,⟨Z772,(R Z1653 u92 92),Z2753,Z3764⟩⟩,⟨⟨⟨Z87,Z3959,Z87,Z87⟩,Z1067,Z2025,Z3052⟩,⟨⟨Z443,Z4052,Z443,Z443⟩,Z1346,(R (R Z2325 u105 105) u125 125),Z3315⟩,⟨⟨Z641,Z4142,Z641,Z641⟩,(R Z1552 u90 90),(R (R Z2589 u113 113) u122 122),Z3579⟩,⟨Z800,(R u106 Z1753 106),Z2794,Z3830⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3978,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1126,(R u106 Z2154 106),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z499,Z4072,Z499,Z499⟩,Z1401,(R u106 Z2373 106),Z3385⟩,⟨⟨Z690,Z4158,Z690,Z690⟩,Z1571,Z2649,Z3645⟩,⟨Z869,Z1845,Z2824,Z3881⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4016,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),Z2223,Z3271⟩,⟨⟨Z544,Z4097,Z544,Z544⟩,(R (R Z1498 u89 89) u125 125),Z2418,Z3445⟩,⟨(R u71 Z740 71),Z1600,(R u84 Z2686 84),Z3719⟩,⟨(R u84 Z944 84),(R u101 Z1892 101),Z2881,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u84 Z1022 84) u92 92),Z1957,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u71 Z368 71),Z4038,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1221 84),(R u106 Z2263 106),Z3301⟩,⟨⟨Z602,Z4121,Z602,Z602⟩,Z1529,Z2484,Z3543⟩,⟨Z777,(R Z1657 u92 92),Z2768,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3964,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,Z2031,(R u123 Z3084 123)⟩,⟨⟨Z457,Z4058,Z457,Z457⟩,(R (R Z1363 u25 25) u59 59),Z2345,Z3325⟩,⟨⟨(R Z649 u69 69),Z4146,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1556,Z2594,Z3596⟩,⟨Z804,Z1761,Z2799,Z3858⟩⟩,⟨⟨⟨Z247,Z4001,Z247,Z247⟩,(R u7 Z1135 7),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z512,Z4076,Z512,Z512⟩,Z1410,Z2383,Z3395⟩,⟨⟨Z702,Z4162,Z702,Z702⟩,Z1582,Z2655,Z3654⟩,⟨(R u84 Z894 84),Z1862,Z2839,Z3885⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4020 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,Z2231,Z3277⟩,⟨⟨Z570,Z4102,Z570,Z570⟩,Z1502,Z2433,Z3456⟩,⟨(R u71 Z749 71),Z1606,(R u84 Z2691 84),Z3735⟩,⟨(R u84 Z950 84),(R u101 Z1899 101),Z2886,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z1002 84),(R u37 Z1908 37),Z2901⟩,⟨⟨(R u7 Z339 7),(R Z4026 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1197,Z2242,Z3284⟩,⟨⟨Z577,Z4108,Z577,Z577⟩,Z1507,Z2457,Z3501⟩,⟨Z761,Z1631,(R u37 Z2710 37),Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3952,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1032,(R u101 (R u71 Z1988 71) 101),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4044,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u84 Z1227 84),Z2269,Z3306⟩,⟨⟨Z628,Z4127,Z628,Z628⟩,Z1540,Z2560,Z3569⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),Z2784,Z3806⟩⟩,⟨⟨⟨Z141,Z3970,Z141,Z141⟩,Z1103,Z2054,Z3198⟩,⟨⟨(R u106 Z479 106),Z4063,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u123 Z1385 123),Z2365,Z3337⟩,⟨⟨Z673,Z4151,Z673,Z673⟩,Z1562,(R (R Z2616 u49 49) u59 59),Z3617⟩,⟨(R u1 Z817 1),Z1814,Z2807,Z3864⟩⟩,⟨⟨⟨Z287,Z4009,Z287,Z287⟩,Z1151,Z2170,(R Z3261 u125 125)⟩,⟨⟨Z525,Z4087,Z525,Z525⟩,(R (R Z1473 u25 25) u61 61),Z2394,Z3428⟩,⟨⟨(R u7 Z713 7),Z4167,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1588,Z2675,Z3665⟩,⟨(R Z915 u90 90),Z1869,Z2856,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1009 84),(R u101 Z1933 101),Z2910⟩,⟨⟨Z360,(R Z4030 u90 90),Z360,Z360⟩,(R u84 Z1209 84),(R u106 Z2252 106),Z3293⟩,⟨⟨Z587,Z4112,Z587,Z587⟩,Z1513,Z2462,Z3524⟩,⟨Z769,Z1641,(R u101 Z2736 101),Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3956,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1058,Z2011,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4048,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u58 Z1304 58),(R u37 Z2291 37),Z3310⟩,⟨⟨Z635,Z4131,Z635,Z635⟩,(R Z1547 u90 90),Z2583,Z3575⟩,⟨Z796,(R u106 Z1749 106),Z2791,Z3827⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3975,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1123,Z2059,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z493,Z4068,Z493,Z493⟩,Z1397,Z2369,Z3353⟩,⟨⟨Z682,Z4155,Z682,Z682⟩,Z1566,(R Z2643 u113 113),Z3635⟩,⟨(R u65 Z849 65),Z1839,Z2813,Z3875⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4013,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1167 71),(R Z2195 u59 59),Z3268⟩,⟨⟨Z538,Z4092,Z538,Z538⟩,(R (R Z1495 u89 89) u125 125),Z2409,Z3437⟩,⟨(R u71 Z733 71),Z1594,(R u84 Z2680 84),Z3689⟩,⟨Z935,(R u101 Z1889 101),Z2868,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3942 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1019 84),(R u101 Z1938 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u71 Z365 71),Z4034,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1217,(R u106 Z2260 106),Z3297⟩,⟨⟨(R Z597 u92 92),Z4118,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1517,Z2479,Z3534⟩,⟨Z773,(R Z1654 u92 92),Z2757,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1070 u69 69),Z2028,(R u58 Z3067 58)⟩,⟨⟨Z451,Z4053,Z451,Z451⟩,Z1347,Z2329,Z3319⟩,⟨⟨Z644,Z4143,Z644,Z644⟩,Z1553,(R (R Z2591 u113 113) u122 122),Z3589⟩,⟨Z801,(R u106 Z1755 106),Z2795,Z3831⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3979,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1127,(R u106 Z2156 106),Z3211⟩,⟨⟨Z500,Z4073,Z500,Z500⟩,Z1404,(R u106 Z2374 106),Z3386⟩,⟨⟨Z699,Z4159,Z699,Z699⟩,Z1572,Z2650,Z3651⟩,⟨Z881,Z1849,Z2829,Z3882⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4017 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),Z2228,Z3272⟩,⟨⟨Z545,Z4098,Z545,Z545⟩,(R (R Z1499 u89 89) u125 125),Z2421,Z3446⟩,⟨(R u71 Z742 71),Z1603,Z2687,Z3721⟩,⟨(R u84 Z945 84),(R u101 Z1895 101),Z2882,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3947,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1023,(R u37 (R u7 Z1962 7) 37),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u71 Z369 71),Z4039,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1223,(R u106 Z2264 106),Z3302⟩,⟨⟨Z605,Z4123,Z605,Z605⟩,Z1530,Z2485,Z3545⟩,⟨Z778,(R Z1658 u92 92),Z2769,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3965,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1079,Z2034,(R u123 Z3086 123)⟩,⟨⟨Z467,Z4059,Z467,Z467⟩,(R (R Z1364 u25 25) u59 59),(R u106 Z2356 106),Z3326⟩,⟨⟨(R Z651 u69 69),Z4147,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1557,Z2601,Z3613⟩,⟨Z805,Z1765,Z2800,Z3860⟩⟩,⟨⟨⟨Z261,Z4002,Z261,Z261⟩,(R u7 Z1139 7),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z514,Z4077,Z514,Z514⟩,Z1413,Z2385,Z3397⟩,⟨⟨Z703,Z4163,Z703,Z703⟩,Z1583,Z2661,Z3656⟩,⟨Z897,Z1864,Z2841,Z3886⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4021 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1184,Z2232,Z3278⟩,⟨⟨Z571,Z4103,Z571,Z571⟩,Z1503,Z2434,Z3458⟩,⟨(R u71 Z751 71),Z1627,(R u84 Z2692 84),Z3752⟩,⟨(R u84 Z952 84),(R u101 Z1901 101),Z2888,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1003 84),(R u37 Z1911 37),Z2906⟩,⟨⟨(R u7 Z341 7),(R Z4027 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1198,Z2243,Z3285⟩,⟨⟨Z579,Z4109,Z579,Z579⟩,Z1508,Z2458,Z3503⟩,⟨Z762,Z1632,(R u37 Z2716 37),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3953,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u65 Z415 65),Z4045,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1228,Z2274,Z3307⟩,⟨⟨Z629,Z4128,Z629,Z629⟩,Z1541,(R Z2564 u49 49),Z3570⟩,⟨Z791,Z1712,Z2786,Z3823⟩⟩,⟨⟨⟨Z156,Z3972,Z156,Z156⟩,Z1106,Z2056,Z3199⟩,⟨⟨(R u106 Z481 106),Z4064,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u123 Z1387 123),(R u106 Z2366 106),Z3339⟩,⟨⟨Z675,Z4152,Z675,Z675⟩,Z1563,(R (R Z2618 u49 49) u59 59),Z3618⟩,⟨(R u1 Z823 1),Z1817,Z2808,Z3866⟩⟩,⟨⟨⟨Z290,Z4010,Z290,Z290⟩,(R u71 Z1158 71),(R (R Z2191 u41 41) u59 59),Z3264⟩,⟨⟨Z526,Z4088,Z526,Z526⟩,Z1475,Z2401,Z3432⟩,⟨(R u7 Z716 7),Z1589,Z2676,Z3668⟩,⟨Z917,Z1870,Z2858,(R Z3903 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1015 84),(R u101 Z1934 101),Z2911⟩,⟨⟨(R u71 Z361 71),(R Z4031 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1212,(R u106 Z2253 106),Z3294⟩,⟨⟨(R Z593 u92 92),Z4113,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1514,Z2472,Z3527⟩,⟨Z770,Z1647,(R u101 Z2742 101),Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3957,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1060,Z2022,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z440,Z4049,Z440,Z440⟩,(R Z1309 u25 25),(R (R Z2299 u41 41) u61 61),Z3311⟩,⟨⟨Z637,Z4140,Z637,Z637⟩,(R Z1549 u90 90),Z2586,Z3577⟩,⟨Z797,Z1750,Z2792,Z3828⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3976,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1124,Z2060,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z496,Z4069,Z496,Z496⟩,Z1398,Z2371,Z3382⟩,⟨⟨Z684,Z4156,Z684,Z684⟩,Z1568,Z2647,Z3642⟩,⟨(R (R Z859 u89 89) u113 113),Z1843,Z2815,Z3876⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4014,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1169 71),(R (R Z2196 u41 41) u59 59),Z3269⟩,⟨⟨Z540,Z4094,Z540,Z540⟩,(R (R Z1496 u89 89) u125 125),Z2411,Z3439⟩,⟨(R u71 Z736 71),Z1595,Z2684,Z3691⟩,⟨(R Z938 u20 20),(R u101 Z1890 101),Z2871,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3943,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1939 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u71 Z366 71),Z4035,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1219 84),(R u106 Z2261 106),Z3299⟩,⟨⟨(R Z598 u92 92),Z4119,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1518,Z2482,Z3536⟩,⟨Z774,(R Z1655 u92 92),Z2764,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3962 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1072 u69 69),Z2029,(R Z3077 u59 59)⟩,⟨⟨Z452,Z4055,Z452,Z452⟩,Z1349,Z2333,Z3321⟩,⟨⟨(R Z646 u69 69),Z4144,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1554,(R (R Z2592 u113 113) u122 122),Z3591⟩,⟨Z802,(R u106 Z1756 106),Z2796,Z3832⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3999 u90 90),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1128,(R u106 Z2158 106),Z3221⟩,⟨⟨Z503,Z4074,Z503,Z503⟩,Z1406,Z2375,Z3388⟩,⟨⟨Z700,Z4160,Z700,Z700⟩,Z1580,Z2652,Z3652⟩,⟨Z882,Z1858,Z2833,Z3883⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4018 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),Z2229,Z3273⟩,⟨⟨Z546,Z4099,Z546,Z546⟩,Z1500,Z2424,Z3451⟩,⟨(R u71 Z745 71),Z1604,(R u84 Z2688 84),Z3722⟩,⟨(R u84 Z947 84),(R u101 Z1896 101),Z2884,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3948,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1025,(R u37 (R u7 Z1971 7) 37),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u71 Z370 71),Z4040,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1224,(R u106 Z2265 106),Z3303⟩,⟨⟨Z609,Z4124,Z609,Z609⟩,Z1534,Z2486,Z3563⟩,⟨Z779,(R u37 (R u1 Z1666 1) 37),Z2780,Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1089,Z2049,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u106 Z470 106),Z4060,(R u106 Z470 106),(R u106 Z470 106)⟩,(R (R Z1365 u25 25) u59 59),Z2358,Z3328⟩,⟨⟨Z652,Z4148,Z652,Z652⟩,Z1558,Z2604,Z3614⟩,⟨Z806,Z1773,Z2802,Z3861⟩⟩,⟨⟨⟨Z264,Z4004,Z264,Z264⟩,(R u7 Z1141 7),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R Z3236 u59 59)⟩,⟨⟨Z515,Z4078,Z515,Z515⟩,(R Z1468 u25 25),Z2388,Z3410⟩,⟨⟨Z704,Z4164,Z704,Z704⟩,Z1584,Z2664,Z3658⟩,⟨(R u84 Z902 84),Z1865,Z2847,Z3889⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4022 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1186,Z2233,Z3281⟩,⟨⟨Z572,Z4104,Z572,Z572⟩,Z1504,Z2435,Z3463⟩,⟨Z754,Z1628,(R u84 Z2693 84),Z3753⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),Z2896,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3934,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1006 84),Z1931,Z2907⟩,⟨⟨(R u7 Z342 7),(R Z4028 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1202,(R u106 Z2250 106),Z3291⟩,⟨⟨Z581,Z4110,Z581,Z581⟩,Z1511,Z2460,Z3505⟩,⟨Z764,Z1634,(R (R Z2722 u49 49) u61 61),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3954,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1051,(R u101 (R u71 Z1999 71) 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u65 Z418 65),Z4046,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1232,Z2276,Z3308⟩,⟨⟨Z631,Z4129,Z631,Z631⟩,Z1542,Z2579,Z3572⟩,⟨Z794,Z1725,Z2788,Z3825⟩⟩,⟨⟨⟨Z159,Z3973,Z159,Z159⟩,Z1107,Z2057,Z3200⟩,⟨⟨(R u106 Z484 106),Z4066,(R u106 Z484 106),(R u106 Z484 106)⟩,(R (R Z1388 u89 89) u92 92),(R u106 Z2367 106),Z3341⟩,⟨⟨Z678,Z4153,Z678,Z678⟩,Z1564,(R Z2619 u59 59),Z3619⟩,⟨(R u65 Z840 65),Z1818,Z2810,Z3868⟩⟩,⟨⟨⟨Z293,Z4011,Z293,Z293⟩,(R u71 Z1163 71),(R (R Z2193 u41 41) u59 59),Z3266⟩,⟨⟨Z529,Z4089,Z529,Z529⟩,Z1476,Z2406,Z3433⟩,⟨(R u7 Z723 7),Z1590,(R u84 Z2677 84),Z3670⟩,⟨Z928,(R u37 Z1875 37),Z2859,(R Z3904 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3939,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1936 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u71 Z362 71),(R Z4032 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1213 84),Z2256,Z3295⟩,⟨⟨(R Z595 u92 92),Z4116,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1515,Z2474,Z3528⟩,⟨Z771,Z1652,(R (R Z2748 u113 113) u125 125),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1064,Z2023,(R u123 Z3050 123)⟩,⟨⟨Z441,Z4050,Z441,Z441⟩,Z1341,(R u101 Z2311 101),Z3314⟩,⟨⟨Z638,Z4141,Z638,Z638⟩,(R Z1551 u90 90),(R (R Z2588 u113 113) u122 122),Z3578⟩,⟨Z798,(R u106 Z1752 106),Z2793,Z3829⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3977,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1125,Z2061,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,Z1400,(R u106 Z2372 106),Z3384⟩,⟨⟨Z685,Z4157,Z685,Z685⟩,Z1569,Z2648,Z3644⟩,⟨Z864,Z1844,Z2817,Z3880⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4015,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),(R Z2218 u105 105),Z3270⟩,⟨⟨Z541,Z4096,Z541,Z541⟩,(R Z1497 u125 125),Z2412,Z3443⟩,⟨(R u71 Z739 71),Z1597,Z2685,Z3716⟩,⟨(R Z940 u20 20),(R u101 Z1891 101),Z2880,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1940 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u71 Z367 71),Z4037,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1220 84),(R u106 Z2262 106),Z3300⟩,⟨⟨Z599,Z4120,Z599,Z599⟩,Z1519,Z2483,Z3540⟩,⟨Z776,Z1656,Z2766,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3963,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1073 u69 69),Z2030,(R u123 Z3083 123)⟩,⟨⟨Z454,Z4057,Z454,Z454⟩,Z1358,Z2344,Z3322⟩,⟨⟨(R Z647 u69 69),Z4145,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1555,(R Z2593 u122 122),Z3595⟩,⟨Z803,(R u106 Z1758 106),Z2797,Z3854⟩⟩,⟨⟨⟨Z189,Z4000,Z189,Z189⟩,Z1129,(R u106 Z2161 106),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z509,Z4075,Z509,Z509⟩,Z1407,Z2382,Z3390⟩,⟨⟨Z701,Z4161,Z701,Z701⟩,Z1581,Z2653,Z3653⟩,⟨(R u84 Z891 84),Z1860,Z2834,Z3884⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4019 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1177,Z2230,Z3274⟩,⟨⟨Z569,Z4100,Z569,Z569⟩,Z1501,Z2432,Z3452⟩,⟨(R u71 Z748 71),Z1605,(R u84 Z2689 84),Z3724⟩,⟨(R u84 Z948 84),(R u101 Z1898 101),Z2885,Z3923⟩⟩⟩,⟨⟨⟨⟨Z61,Z3949,Z61,Z61⟩,Z1028,(R u37 (R u7 Z1973 7) 37),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z386,Z4042,Z386,Z386⟩,(R u84 Z1225 84),Z2266,Z3304⟩,⟨⟨(R Z621 u5 5),Z4125,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1535,Z2487,Z3564⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),Z2781,Z3793⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3968,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1100,Z2051,Z3158⟩,⟨⟨(R u106 Z473 106),Z4061,(R u106 Z473 106),(R u106 Z473 106)⟩,(R Z1366 u59 59),(R u106 Z2361 106),Z3329⟩,⟨⟨Z653,Z4149,Z653,Z653⟩,Z1559,Z2613,Z3615⟩,⟨Z808,Z1788,Z2803,Z3862⟩⟩,⟨⟨⟨Z267,Z4005,Z267,Z267⟩,(R u7 Z1145 7),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z520,Z4080,Z520,Z520⟩,(R (R Z1469 u25 25) u61 61),Z2389,Z3424⟩,⟨⟨Z705,Z4165,Z705,Z705⟩,Z1585,(R Z2670 u20 20),Z3660⟩,⟨(R u84 Z903 84),Z1867,Z2853,Z3896⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4023 u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1191,Z2240,Z3282⟩,⟨⟨Z573,Z4106,Z573,Z573⟩,Z1505,Z2438,Z3475⟩,⟨Z758,Z1629,Z2694,Z3754⟩,⟨(R u84 Z997 84),Z1905,Z2897,Z3928⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472809 ok2472809)
