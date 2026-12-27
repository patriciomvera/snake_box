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
private def s2465494 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125354795368476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438613270563) (lf 132506252353681) (lf 2089143)) (node (node (lf 3288604689) (lf 13423370312) (lf 3288604689) (lf 3288604689)) (lf 1343636) (lf 16980353243) (lf 141304224686305)) (node (node (lf 972865490711134344) (lf 138553901154406) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823350956063) (lf 129757943210180) (lf 3227975)) (node (lf 87045020344130017658339344) (lf 8486430125394151096454) (lf 139104127639781) (lf 3441023))) (node (node (node (lf 13221568645) (lf 126455380754476) (lf 13221568645) (lf 13221568645)) (lf 90673421238059478307651620) (lf 1540279456911376406) (lf 140754468831452)) (node (node (lf 84672462880915) (lf 17046683715) (lf 84672462880915) (lf 84672462880915)) (lf 66524816023577) (lf 69825498701915) (lf 3449251)) (node (lf 981871590655615122) (lf 140200551866527) (lf 66527500755045) (lf 3539287)) (node (lf 7084274890716363292816) (lf 8560262142083443753096) (lf 9298226494919463764140) (lf 1597575))) (node (node (node (lf 40133852274697) (lf 131953610063926) (lf 40133852274697) (lf 40133852274697)) (lf 12819243183) (lf 15101272279) (lf 2105473)) (node (node (lf 1220741) (lf 15301640271) (lf 1220741) (lf 1220741)) (lf 33539064438813) (lf 9371954918371161129118) (lf 3195163)) (node (lf 8117414157133615890572) (lf 96718788228420168508112928) (lf 15638257865) (lf 3539303)) (node (lf 15369281699) (lf 1679437) (lf 140203907735727) (lf 16912539772))) (node (node (node (lf 647185) (lf 138550948364346) (lf 647185) (lf 647185)) (lf 11879702701) (lf 1794139) (lf 70926620958785)) (node (node (lf 7896026205551489900678) (lf 136353804124246) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16980123837) (lf 123709890961617) (lf 3506487)) (node (lf 12819095703) (lf 55530505183301) (lf 15906726059) (lf 3424633)) (node (lf 15503515811) (lf 1712335) (lf 141303419347121) (lf 126454038577176)))) (node (node (node (node (lf 1597573) (lf 138548935098396) (lf 1597573) (lf 1597573)) (lf 129205167038635) (lf 14832836757) (lf 1144050660230742198)) (node (node (lf 10805715081) (lf 14362894422) (lf 10805715081) (lf 10805715081)) (lf 34638441930791) (lf 16980386013) (lf 141303956250817)) (node (node (lf 32437539397651) (lf 139654083887216) (lf 32437539397651) (lf 32437539397651)) (lf 69823216705583) (lf 1062977070777794724) (lf 3457353)) (node (lf 123705863954589) (lf 44535120453641) (lf 132507057823949) (lf 3244417))) (node (node (node (lf 13221798021) (lf 139649520484396) (lf 13221798021) (lf 13221798021)) (lf 6936768500368374268044) (lf 1777753) (lf 1153060608667254972)) (node (node (lf 10268876947) (lf 117661166649416) (lf 10268876947) (lf 10268876947)) (lf 1414164371881811994) (lf 69825364451415) (lf 3178761)) (node (lf 51129505521691) (lf 9371806279240076607646) (lf 66527500755017) (lf 3318163)) (node (lf 1335331) (lf 876623) (lf 69826572574827) (lf 14362001415))) (node (node (node (lf 13490004101) (lf 105565599039546) (lf 13490004101) (lf 13490004101)) (lf 16040452267) (lf 123709622509769) (lf 70927023808625)) (node (node (lf 30238650343447) (lf 16107044943) (lf 30238650343447) (lf 30238650343447)) (lf 68723839311901) (lf 53332690051161) (lf 3490079)) (node (lf 4228128799) (lf 141300197728433) (lf 136904835899593) (lf 3539307)) (node (lf 1351813) (lf 14027432133) (lf 1974385) (lf 94568200896536))) (node (node (node (lf 1187975) (lf 109964048269376) (lf 1187975) (lf 1187975)) (lf 12953460909) (lf 1558297154291458074) (lf 141304359002353)) (node (node (lf 84628054144109948558278664) (lf 126458870415456) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12684992669) (lf 141302345375905) (lf 3440955)) (node (lf 53328528793629) (lf 125907840344261) (lf 68727060930667) (lf 3539321)) (node (lf 11879637157) (lf 1712209) (lf 9445818464107209818288) (lf 139648178307096)))) (node (node (node (node (lf 1597587) (lf 105564659515436) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 14765719700) (lf 16712016089)) (node (node (lf 14027071633) (lf 15302418532) (lf 14027071633) (lf 14027071633)) (lf 1396146674501730326) (lf 139103322218653) (lf 9482770506747171569856)) (node (lf 102815008792731) (lf 106115691405487) (lf 61029808136231) (lf 3260747)) (node (lf 88521223381137) (lf 119310502109321) (lf 132507057627309) (lf 10470088732))) (node (node (node (lf 319495) (lf 13087719478) (lf 319495) (lf 319495)) (lf 1433647) (lf 66526426882121) (lf 1720445434923434046)) (node (node (lf 1220755) (lf 131954818023496) (lf 1220755) (lf 1220755)) (lf 104466222637226) (lf 123710025195735) (lf 3293455)) (node (lf 85837127663781805736280076) (lf 35738222010417) (lf 66528037642313) (lf 3490145)) (node (lf 11476967587) (lf 1794253) (lf 69826572574767) (lf 15301640199))) (node (node (node (lf 7379382255801213173892) (lf 12482895930) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 16711885001) (lf 70927023743041)) (node (node (lf 47832447049751) (lf 16912449615) (lf 47832447049751) (lf 47832447049751)) (lf 12685107373) (lf 106390194929471084095471648) (lf 3260711)) (node (lf 6375858207) (lf 1153027620231151776) (lf 16712081641) (lf 3342703)) (node (lf 15369347237) (lf 15906480325) (lf 111225898279995991999184944) (lf 10201096216))) (node (node (node (lf 1302663) (lf 123158187999296) (lf 1302663) (lf 1302663)) (lf 12953460881) (lf 1810525) (lf 141304358969569)) (node (node (lf 88520954929301) (lf 139653010145376) (lf 88520954929301) (lf 88520954929301)) (lf 1564735) (lf 9445746397716005126304) (lf 3408193)) (node (lf 35736342732825) (lf 15369543813) (lf 62129722662957) (lf 3391869)) (node (lf 96768164659336) (lf 62128917192777) (lf 991333) (lf 105563585773596)))) (node (node (node (node (lf 1409359877) (lf 13892943916) (lf 1409359877) (lf 1409359877)) (lf 26941055131685) (lf 1761367) (lf 141304224653533)) (node (node (lf 1812127763) (lf 16643981379) (lf 1812127763) (lf 1812127763)) (lf 104465886920854) (lf 139103053652125) (lf 3227907)) (node (lf 120409073885339) (lf 106115691372703) (lf 13208364209916567142438) (lf 3408215)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 139104127393965) (lf 12483354682))) (node (node (node (lf 1368199) (lf 117659958689846) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 53332287234073) (lf 17114718399)) (node (node (lf 10268876933) (lf 14362001487) (lf 10268876933) (lf 10268876933)) (lf 1548349) (lf 123710025162911) (lf 3424537)) (node (lf 121508719763613) (lf 96718788228421268288241712) (lf 128108608659657) (lf 3408231)) (node (lf 11611185315) (lf 1794243) (lf 132507192090855) (lf 16107233392))) (node (node (node (lf 112710479126669) (lf 125356808634426) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605713) (lf 123709622395033) (lf 70926889525313)) (node (node (lf 100615985504407) (lf 123159664394326) (lf 100615985504407) (lf 100615985504407)) (lf 139100906021037) (lf 141302345490653) (lf 3359031)) (node (lf 12819112095) (lf 581699) (lf 1925227) (lf 3482023)) (node (lf 56628540203047) (lf 663631) (lf 132507192107241) (lf 13892780056))) (node (node (node (lf 1695919) (lf 136352327729216) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 68725987057693) (lf 141304358772929)) (node (node (lf 119307280490633) (lf 138553766936676) (lf 119307280490633) (lf 119307280490633)) (lf 35738356211759) (lf 13134568226422339960868) (lf 3522881)) (node (lf 53330676293661) (lf 98530627489893313900199942) (lf 68726792429613) (lf 3539325)) (node (lf 127555161342088) (lf 101553901283135817486237712) (lf 2040023) (lf 10469629980))))) (node (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 58827831877675) (lf 8265082710607389065360) (lf 1892567)) (node (node (lf 5436088337) (lf 1597519) (lf 5436088337) (lf 5436088337)) (lf 12617810068) (lf 14832853149) (lf 141304224686273)) (node (node (lf 972865490711117960) (lf 139653412798566) (lf 972865490711117960) (lf 972865490711117960)) (lf 34638576148527) (lf 129757943210148) (lf 3342663)) (node (lf 87046200935750735069642768) (lf 8486466157489704943750) (lf 130307900350637) (lf 3473791))) (node (node (node (lf 11074117765) (lf 131952938975276) (lf 11074117765) (lf 11074117765)) (lf 90673421238059478307602444) (lf 12617996333166656798742) (lf 140754468831420)) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 69825498701911) (lf 3522821)) (node (lf 981886983952621714) (lf 7084410014100092207262) (lf 57731273498697) (lf 3227993)) (node (lf 8264866511433774596240) (lf 647245) (lf 9298240007367613317292) (lf 13422878792))) (node (node (node (lf 9740205138888510980100) (lf 136351656640566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040468655) (lf 14564384969) (lf 70927023841393)) (node (node (lf 1237015) (lf 15302516836) (lf 1237015) (lf 1237015)) (lf 68723570860061) (lf 9371954918370892693662) (lf 3277083)) (node (lf 1302559) (lf 106115691421873) (lf 136905372803301) (lf 3178857)) (node (lf 1417381) (lf 6241787981) (lf 8855513644349823500462) (lf 17046683655))) (node (node (node (lf 647199) (lf 139650460008506) (lf 647199) (lf 647199)) (lf 12953460911) (lf 6376104027) (lf 70926084087873)) (node (node (lf 7896026205551422750854) (lf 138552827412566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115557073053) (lf 123709890961569) (lf 3522871)) (node (lf 14966841503) (lf 42336097181701) (lf 16040943787) (lf 3449251)) (node (lf 12282355879) (lf 1695943) (lf 9445818464107210014928) (lf 131951596797976)))) (node (node (node (node (lf 1204359) (lf 139648446742556) (lf 1204359) (lf 1204359)) (lf 102816082649251) (lf 14564237461) (lf 2039929)) (node (node (lf 11879456905) (lf 15033172035) (lf 11879456905) (lf 11879456905)) (lf 34638307581975) (lf 15101304989) (lf 141303956119745)) (node (node (lf 50031738724379) (lf 138555109113976) (lf 50031738724379) (lf 50031738724379)) (lf 69823216672815) (lf 1892455) (lf 3490121)) (node (lf 106113677910169) (lf 99135754527527676485877828) (lf 132507057823917) (lf 10200743943))) (node (node (node (lf 1105927) (lf 102266795671606) (lf 1105927) (lf 1105927)) (lf 8707709976289488486564) (lf 53332287348809) (lf 2089087)) (node (node (lf 10268876947) (lf 123158724870216) (lf 10268876947) (lf 10268876947)) (lf 1414163272302936090) (lf 69825364418591) (lf 3162383)) (node (lf 51129237020685) (lf 1581121) (lf 66528037642341) (lf 3375457)) (node (lf 2617548835) (lf 12175328519692063703106) (lf 62129856929839) (lf 14362402902))) (node (node (node (lf 10268844169) (lf 12482797626) (lf 10268844169) (lf 10268844169)) (lf 12819226791) (lf 15101272265) (lf 70927023808609)) (node (node (lf 47830836387863) (lf 16107823216) (lf 47830836387863) (lf 47830836387863)) (lf 68723570745373) (lf 106390194929471084095537232) (lf 3178785)) (node (lf 6375612447) (lf 141300197728417) (lf 16712016101) (lf 3211631)) (node (lf 1876133) (lf 14832771277) (lf 62129856913489) (lf 100065759117336))) (node (node (node (lf 1302673) (lf 12885549120) (lf 1302673) (lf 1302673)) (lf 11879686289) (lf 14967087323) (lf 141304359002337)) (node (node (lf 84628054252200188107210772) (lf 131956428636256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16980091053) (lf 9445746397716005191888) (lf 3522875)) (node (lf 35736342749209) (lf 15369576645) (lf 62129722712109) (lf 3187075)) (node (lf 11208532105) (lf 53331750395977) (lf 9445818464106941382832) (lf 94568469331996)))) (node (node (node (node (lf 1597603) (lf 13087637548) (lf 1597603) (lf 1597603)) (lf 1053944579064430763) (lf 14497120404) (lf 140754200363224)) (node (node (lf 14027202705) (lf 15435874371) (lf 14027202705) (lf 14027202705)) (lf 11437260579666835849238) (lf 16980353229) (lf 9482770506746634698944)) (node (lf 120407194837147) (lf 106115691405471) (lf 1612349146718330950) (lf 3211601)) (node (lf 106113677893785) (lf 128106595131529) (lf 139104127590605) (lf 11543830572))) (node (node (node (lf 581639) (lf 109963377180726) (lf 581639) (lf 581639)) (lf 3288719399) (lf 48934106505241) (lf 1720445434923302974)) (node (node (lf 86321931657349) (lf 136352864600136) (lf 86321931657349) (lf 86321931657349)) (lf 104466222637210) (lf 140202833862875) (lf 3326223)) (node (lf 85837127663781805736230924) (lf 35737953509409) (lf 13282160193960349040712) (lf 3514795)) (node (lf 11476983971) (lf 1925325) (lf 69826438324327) (lf 15301927012))) (node (node (node (lf 24740957921293) (lf 13893058618) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622125) (lf 14564270233) (lf 70927023611969)) (node (node (lf 87421443301523) (lf 16913129596) (lf 87421443301523) (lf 87421443301523)) (lf 12685107357) (lf 106390194929471083827036192) (lf 3326247)) (node (lf 86441664369572614550798358) (lf 1153027620231053472) (lf 16175145161) (lf 3375473)) (node (lf 15369281669) (lf 13758931085) (lf 111225898279995991998988336) (lf 13087473688))) (node (node (node (lf 1433735) (lf 125357211287616) (lf 1433735) (lf 1433735)) (lf 16174817457) (lf 53332555816989) (lf 141304358969537)) (node (node (lf 84122774184073) (lf 126459138850916) (lf 84122774184073) (lf 84122774184073)) (lf 35738356244535) (lf 9445746397715736690848) (lf 3440961)) (node (lf 53328528777241) (lf 8412634141899923931268) (lf 68727060930637) (lf 3416479)) (node (lf 127555161342116) (lf 53331750363153) (lf 1024101) (lf 10469531676)))) (node (node (node (node (lf 78582687194285503361908741) (lf 117659287601196) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26941055131661) (lf 52232775720983) (lf 141304224653501)) (node (node (lf 10134659219) (lf 16644595832) (lf 10134659219) (lf 10134659219)) (lf 35737953558553) (lf 9298167940976811278492) (lf 3252619)) (node (lf 120409073901723) (lf 140200686117039) (lf 1071984270166769830) (lf 3424599)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 9298240007368016167084) (lf 12885426183))) (node (node (node (lf 1630343) (lf 123157516910646) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 66526963769369) (lf 17114587327)) (node (node (lf 1253525) (lf 14362992726) (lf 1253525) (lf 1253525)) (lf 35738222026797) (lf 140202833862815) (lf 3473689)) (node (lf 8117288054694580748428) (lf 96718788228421268288241696) (lf 15638257893) (lf 3424615)) (node (lf 1351843) (lf 1925315) (lf 140203907735787) (lf 16643981319))) (node (node (node (lf 95118293049477) (lf 126456320278586) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446957) (lf 136904298930329) (lf 70926889394241)) (node (node (lf 100615985488019) (lf 125358687682646) (lf 100615985488019) (lf 100615985488019)) (lf 139100906021021) (lf 123710025212065) (lf 3408183)) (node (lf 14966595743) (lf 1614019) (lf 7449960491) (lf 3539313)) (node (lf 10847144907794593103878) (lf 647239) (lf 132507192107217) (lf 117657945423896))) (node (node (node (lf 927837191354318982) (lf 138551351017536) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684927125) (lf 68725718491165) (lf 141304224751857)) (node (node (lf 720660063086346376) (lf 139653278580836) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738356211743) (lf 130307766132933) (lf 3547567)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 132507057873125) (lf 3359103)) (node (lf 127555161325704) (lf 132506252353741) (lf 2039991) (lf 13892812828))))) (node (node (node (node (node (lf 1204357) (lf 131951865233436) (lf 1204357) (lf 1204357)) (lf 96218878664867) (lf 8855446076609906966672) (lf 1892535)) (node (node (lf 5436219409) (lf 1695939) (lf 5436219409) (lf 5436219409)) (lf 12617810068) (lf 139103053766813) (lf 141304224555201)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 34638576148511) (lf 127558718357668) (lf 3375433)) (node (lf 88521357631641) (lf 1646665) (lf 139104127639725) (lf 3506559))) (node (node (node (lf 11074183301) (lf 136350985551916) (lf 11074183301) (lf 11074183301)) (lf 130304812884139) (lf 14967054551) (lf 140754468700348)) (node (node (lf 15944596496403) (lf 13422420040) (lf 15944596496403) (lf 15944596496403)) (lf 11584834534455803985946) (lf 53332690001951) (lf 3547567)) (node (lf 1286173) (lf 9371810785588751483038) (lf 66528037642343) (lf 3391835)) (node (lf 8265006124671624773776) (lf 745549) (lf 1957999) (lf 1105999))) (node (node (node (lf 9731907717) (lf 138550679928886) (lf 9731907717) (lf 9731907717)) (lf 11745452199) (lf 16711885015) (lf 70927023841377)) (node (node (lf 30238247673875) (lf 15435874383) (lf 30238247673875) (lf 30238247673875)) (lf 35738221912093) (lf 9371950412022486253726) (lf 3391773)) (node (lf 2214846491) (lf 106115691421857) (lf 132506789388489) (lf 3441003)) (node (lf 11611185285) (lf 7315529805) (lf 9372026984762365821102) (lf 17046757502))) (node (node (node (lf 647215) (lf 12885450816) (lf 647215) (lf 647215)) (lf 16174686383) (lf 6241869851) (lf 116061638510497148659695712)) (node (node (lf 1253401) (lf 139652339056726) (lf 1253401) (lf 1253401)) (lf 139101174472877) (lf 141302345474257) (lf 3359035)) (node (lf 1318945) (lf 55530236715013) (lf 130857723322538) (lf 3473785)) (node (lf 15503646887) (lf 1827023) (lf 9445818464107210014896) (lf 136349643374616)))) (node (node (node (node (lf 1335431) (lf 100067101294636) (lf 1335431) (lf 1335431)) (lf 129204361715875) (lf 14832672917) (lf 13872528070709319761976)) (node (node (lf 14026940553) (lf 15033983072) (lf 14026940553) (lf 14026940553)) (lf 1396149973103861798) (lf 139103322218701) (lf 141303419248833)) (node (node (lf 10404368998033204142098) (lf 139654620758136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216672799) (lf 61029942616103) (lf 3195211)) (node (lf 123705863954585) (lf 99135754527523827993837576) (lf 139104396091597) (lf 10201653272))) (node (node (node (lf 73735) (lf 105565330604086) (lf 73735) (lf 73735)) (lf 8707709976289488486540) (lf 66526963769431) (lf 70927023726687)) (node (node (lf 10537312403) (lf 125357748158536) (lf 10537312403) (lf 10537312403)) (lf 105016045559963) (lf 105784551419033653416149022) (lf 3211535)) (node (lf 85835946946058649289785356) (lf 35738356228145) (lf 62129454227529) (lf 3408225)) (node (lf 2886000675) (lf 1695949) (lf 69826572574823) (lf 15033171975))) (node (node (node (lf 13490069641) (lf 13087752250) (lf 13490069641) (lf 13490069641)) (lf 16040452263) (lf 16711950553) (lf 70927023808577)) (node (node (lf 47832447000599) (lf 16643981391) (lf 47832447000599) (lf 47832447000599)) (lf 12953559227) (lf 106389051217826615441096736) (lf 3326241)) (node (lf 6375596059) (lf 869299194305052832) (lf 15638241481) (lf 3285391)) (node (lf 15369281669) (lf 15906513101) (lf 62129722695761) (lf 102264782405656))) (node (node (node (lf 1433745) (lf 13893107776) (lf 1433745) (lf 1433745)) (lf 16174686381) (lf 14832853147) (lf 141304359002305)) (node (node (lf 84628054252200188107210760) (lf 136354475212896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16980091037) (lf 8302034753247350751392) (lf 3350935)) (node (lf 53330676293663) (lf 13490495621) (lf 59930565189677) (lf 3219847)) (node (lf 15637815463) (lf 62127843418185) (lf 9445818463007429755056) (lf 100066027552796)))) (node (node (node (node (lf 873787397950718084) (lf 109962706092076) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064422562) (lf 14765555860) (lf 2072701)) (node (node (lf 1204243) (lf 15436636262) (lf 1204243) (lf 1204243)) (lf 1396149973036613654) (lf 14832738461) (lf 9482770504547611443392)) (node (lf 102814874558611) (lf 140200686117051) (lf 1612349146718330918) (lf 3244369)) (node (lf 106113677893777) (lf 119311039013001) (lf 139104127590573) (lf 12214255623))) (node (node (node (lf 1122439) (lf 12214460470) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 66526426882073) (lf 14093889002892771967038)) (node (node (lf 10537345173) (lf 138551887888456) (lf 10537345173) (lf 10537345173)) (lf 103366643761306) (lf 123710025195679) (lf 3375385)) (node (lf 103914654638235) (lf 70922862534705) (lf 132506789404901) (lf 3391845)) (node (lf 93469629776035) (lf 1794255) (lf 69826438291503) (lf 15435874311))) (node (node (node (lf 24740957888517) (lf 117660227125306) (lf 24740957888517) (lf 24740957888517)) (lf 62125695688749) (lf 16711884953) (lf 70926889590849)) (node (node (lf 100615582834835) (lf 17046683727) (lf 100615582834835) (lf 100615582834835)) (lf 16980091067) (lf 106390194929469984315408416) (lf 3391789)) (node (lf 10805829787) (lf 1153027620096835744) (lf 16712016073) (lf 3441009)) (node (lf 1368103) (lf 15906611405) (lf 111225898279995991730552880) (lf 109961363914776))) (node (node (node (lf 1433759) (lf 126456722931776) (lf 1433759) (lf 1433759)) (lf 16174686353) (lf 68725718605853) (lf 141304358904033)) (node (node (lf 119307280507017) (lf 131956697071716) (lf 119307280507017) (lf 119307280507017)) (lf 35738356244511) (lf 9445746396616225063072) (lf 3473729)) (node (lf 35736342732817) (lf 1630279) (lf 68727060930605) (lf 3473789)) (node (lf 1044931881714614408) (lf 62127843385361) (lf 2089209) (lf 13087506460)))) (node (node (node (node (lf 10000343173) (lf 123156845821996) (lf 10000343173) (lf 10000343173)) (lf 59926672416811) (lf 1540282755513507910) (lf 141304224522429)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 66524816023607) (lf 1826911) (lf 3285391)) (node (lf 120409073868947) (lf 140200686117023) (lf 1908841) (lf 3473751)) (node (lf 123708011454617) (lf 8560262138234951729288) (lf 8855504637150434525356) (lf 12886007872))) (node (node (node (lf 1122313) (lf 125356540198966) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 66526426767385) (lf 140203773386943)) (node (node (lf 10537312389) (lf 15033172047) (lf 10537312389) (lf 10537312389)) (lf 35738222026781) (lf 140202699612375) (lf 3490073)) (node (lf 8117414157133615939732) (lf 96718788228421268288176160) (lf 16175145191) (lf 3457383)) (node (lf 15369281699) (lf 1925339) (lf 140203907735783) (lf 16644104312))) (node (node (node (lf 918820095555379332) (lf 131953878499386) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695672337) (lf 136903761928345) (lf 70926621089889)) (node (node (lf 6715326495144419672198) (lf 126458199326806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953559213) (lf 141302345490649) (lf 3424567)) (node (lf 10671579287) (lf 1630403) (lf 1630363545496281130) (lf 3252619)) (node (lf 11745419427) (lf 778319) (lf 141303419347177) (lf 123155503644696))) (node (node (node (lf 3288473609) (lf 139650862661696) (lf 3288473609) (lf 3288473609)) (lf 1540260) (lf 15101305051) (lf 141304224751841)) (node (node (lf 972865490711134356) (lf 131956831289446) (lf 972865490711134356) (lf 972865490711134356)) (lf 69823350956087) (lf 128108474179749) (lf 3162439)) (node (lf 53328528744465) (lf 98531217821735768159698950) (lf 139104396091627) (lf 3383707)) (node (lf 1400875) (lf 132506252353737) (lf 2089191) (lf 117658213859356))))) (node (node (node (node (node (lf 1335429) (lf 136349911810076) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 14832836805) (lf 1761463)) (node (node (lf 10805715085) (lf 14362001475) (lf 10805715085) (lf 10805715085)) (lf 1499191) (lf 15101305037) (lf 141303956250849)) (node (node (lf 32437673631771) (lf 138554572243056) (lf 32437673631771) (lf 32437673631771)) (lf 69823216705591) (lf 129757741613220) (lf 3424585)) (node (lf 106113677910173) (lf 57729796874311) (lf 139104396091621) (lf 3539327))) (node (node (node (lf 13221666949) (lf 138550008840236) (lf 13221666949) (lf 13221666949)) (lf 130304812916909) (lf 999917878962077846) (lf 139104060407996)) (node (node (lf 15944596496389) (lf 13893173320) (lf 15944596496389) (lf 15944596496389)) (lf 1414164371881812010) (lf 69825498701855) (lf 3383707)) (node (lf 18143888236565) (lf 9371810785588483047582) (lf 62129454243913) (lf 3277151)) (node (lf 8265006124671624741008) (lf 745551) (lf 62129856929895) (lf 1695879))) (node (node (node (lf 10268778629) (lf 139650191573046) (lf 10268778629) (lf 10268778629)) (lf 12819226795) (lf 14564384921) (lf 70927023841345)) (node (node (lf 47830433718291) (lf 15436734566) (lf 47830433718291) (lf 47830433718291)) (lf 68723839311917) (lf 1843297) (lf 3522845)) (node (lf 2214846487) (lf 141300197744829) (lf 16175145189) (lf 3457387)) (node (lf 15369347237) (lf 7315628109) (lf 9372022478413690945710) (lf 85772107743256))) (node (node (node (lf 9961593105864873607174) (lf 13087801408) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607919) (lf 6376087579) (lf 141304359002361)) (node (node (lf 31337759301641) (lf 125359358771296) (lf 31337759301641) (lf 31337759301641)) (lf 139101174472861) (lf 123709622460577) (lf 3391803)) (node (lf 35736342749213) (lf 13758963909) (lf 1941613) (lf 3506553)) (node (lf 8486322024707295297670) (lf 1958095) (lf 8892402629997261095088) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 102266124582956) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 14765719748) (lf 17249018073)) (node (node (lf 11879587985) (lf 15301640259) (lf 11879587985) (lf 11879587985)) (lf 1396149973103861782) (lf 123709890863261) (lf 9482770506747171700960)) (node (node (lf 10404369013426501148690) (lf 139654889193596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115691405495) (lf 57731273252903) (lf 3244363)) (node (lf 123708011454623) (lf 99135754527527676485877768) (lf 139104396091565) (lf 10469212167))) (node (node (node (lf 188423) (lf 12214362166) (lf 188423) (lf 188423)) (lf 8707709976289488437388) (lf 53332287348761) (lf 1720445434923434078)) (node (node (lf 10537312403) (lf 126457259802696) (lf 10537312403) (lf 10537312403)) (lf 103916399583387) (lf 105785658223678075989245982) (lf 3244303)) (node (lf 85837127663781805736280084) (lf 70922862583841) (lf 66527500738633) (lf 3440993)) (node (lf 11208532131) (lf 1679555) (lf 62129856897071) (lf 15033491552))) (node (node (node (lf 13490135177) (lf 109963645616186) (lf 13490135177) (lf 13490135177)) (lf 16040583343) (lf 15101272217) (lf 70927023743073)) (node (node (lf 47832446984211) (lf 16644694136) (lf 47832446984211) (lf 47832446984211)) (lf 139101174472891) (lf 106390194929471084095537184) (lf 3227943)) (node (lf 6375596055) (lf 1153027620231151792) (lf 136905372803273) (lf 3309935)) (node (lf 11611185285) (lf 14832738501) (lf 111225898279995991999184976) (lf 105563317338136))) (node (node (node (lf 1695889) (lf 117660629778496) (lf 1695889) (lf 1695889)) (lf 132504104607917) (lf 122060556427418) (lf 141304358969585)) (node (node (lf 84628054252200188107194376) (lf 138553498501216) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9298023808194401632412) (lf 9445746397716005191840) (lf 3375425)) (node (lf 18143888220177) (lf 15369609413) (lf 68727060930661) (lf 3375485)) (node (lf 11879620745) (lf 62128917192781) (lf 1024121) (lf 102265050841116)))) (node (node (node (node (lf 1089541) (lf 11543371820) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 120960776175764) (lf 14020102025498287898684)) (node (node (lf 1812111379) (lf 16107724912) (lf 1812111379) (lf 1812111379)) (lf 12282290327) (lf 16980353181) (lf 3195139)) (node (lf 120407060603027) (lf 106115691372719) (lf 1612345848116068390) (lf 3359063)) (node (lf 123705863938193) (lf 128107668906121) (lf 130307497500845) (lf 12214919222))) (node (node (node (lf 1237127) (lf 13893025846) (lf 1237127) (lf 1237127)) (lf 3154468903) (lf 66526963769417) (lf 1720444884026638398)) (node (node (lf 10537345173) (lf 139651399532616) (lf 10537345173) (lf 10537345173)) (lf 104466155389082) (lf 140202833862871) (lf 3408153)) (node (lf 121506572230805) (lf 96716463925156082222497824) (lf 136904835916005) (lf 3359079)) (node (lf 1351717) (lf 1925327) (lf 110620845065368920025317422) (lf 15436144742))) (node (node (node (lf 95118293082253) (lf 123157785346106) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 136904298930377) (lf 70926889525345)) (node (node (lf 118207768879251) (lf 17047347326) (lf 118207768879251) (lf 118207768879251)) (lf 103916399599773) (lf 123710025212121) (lf 3522861)) (node (lf 10805829783) (lf 565315) (lf 9150666052579048063176) (lf 3457393)) (node (lf 56628540137507) (lf 15906480269) (lf 111225898279994892218925104) (lf 10201194520))) (node (node (node (lf 1695903) (lf 131954281152576) (lf 1695903) (lf 1695903)) (lf 132504104607889) (lf 53332555702301) (lf 141304358904001)) (node (node (lf 88520954912905) (lf 136354743648356) (lf 88520954912905) (lf 88520954912905)) (lf 69823350956091) (lf 1876069) (lf 3506497)) (node (lf 53328528777233) (lf 56630687899719) (lf 62129722466349) (lf 3506557)) (node (lf 127554490237064) (lf 62128917192721) (lf 2040039) (lf 109961632350236)))) (node (node (node (node (lf 11074084997) (lf 125355869110316) (lf 11074084997) (lf 11074084997)) (lf 59926672416781) (lf 1540282755513507862) (lf 139104127525053)) (node (node (lf 10403111059) (lf 16913031292) (lf 10403111059) (lf 10403111059)) (lf 66524279136281) (lf 53332690034775) (lf 3350935)) (node (lf 837756402579759250) (lf 140200551866543) (lf 62129454243941) (lf 3490135)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 9298240007368015970476) (lf 1597447))) (node (node (node (lf 40133852209157) (lf 126456051843126) (lf 40133852209157) (lf 40133852209157)) (lf 11879702695) (lf 12691900407449987383320) (lf 1153061708313116862)) (node (node (lf 1286293) (lf 15034081376) (lf 1286293) (lf 1286293)) (lf 68723839311931) (lf 8265145767599913156766) (lf 3522841)) (node (lf 8117414155484147122316) (lf 96718788228421268019740704) (lf 16712016103) (lf 3506535)) (node (lf 11611185315) (lf 1053962173398220994) (lf 132507192058031) (lf 16912449543))) (node (node (node (lf 918828891648401540) (lf 136351925076026) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446929) (lf 9150593986187843141784) (lf 70926621089857)) (node (node (lf 7895918115861830975622) (lf 131955757547606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953559197) (lf 123710025179297) (lf 3473719)) (node (lf 12819095707) (lf 1613893) (lf 16040960235) (lf 3375481)) (node (lf 12282290339) (lf 909391) (lf 132507057856689) (lf 125354526933016))) (node (node (node (lf 5435957257) (lf 13422362691) (lf 5435957257) (lf 5435957257)) (lf 1540244) (lf 139103322218715) (lf 141304224751809)) (node (node (lf 972861642219094152) (lf 136354877866086) (lf 972861642219094152) (lf 972861642219094152)) (lf 69823350956079) (lf 130307497435301) (lf 3211591)) (node (lf 53330676293657) (lf 7896134315035445444742) (lf 132507057873069) (lf 3408255)) (node (lf 32438747504683) (lf 132505178546321) (lf 2089175) (lf 123155772080156))))))
set_option maxRecDepth 524288 in
private def p2465494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28d62ff88e093b715544ed4a07940e21c2519c2f106790b9e24b82e70c4926ee4c8876e835f07e40d781fa8e6f26ec39b4a31840e08aa517c26d038e07ea516c24700f528ae01d8a0e94530bac513c1bf050528960e885950a05288e0df8a128d8b1dcc3624a2183960dac2c38508943f0bac2c78628943b161c2814a1b86d6283250cc1fd0ac9285e27584f502b6068250ac3d1079e1882509c2eb04f928461798336941f17dc2fc838289d313a40d24a0d8be21f7a505c5ef0fcd28261cf839d06ce1012503c9d110f50f5e114822b07ae0172502c31300f527f60f189fc9407077c14c4a018e661dda4ffc24102b201ea4fec3170531098e13181e303f127ee1f083e3073d27e622e89ce8d8f1a9436349f786d614124fac26300f51cd63b9873493e707f415a49f1837609f24f7c2cb058221824f6c4d50d431a8439746c18eda1b024f5c6f10dab1dcc36a49e9816202824f3c0a904fd255e4ab873493cb09a40e181f093c7114c05580fe93c312d423749df8a3a07da4eec1c3103d276e22e861293b311442aa89d78cf6184a4eac1cb0a11274e22b89d18cfa184a4e7c67f0c2527361b5850093970ff427a484d909a1e6400a49c98cd621c24e3c2e1017627160e58284938723dc2fc88da938309cc0fc49bf8176114c07f474d84e617aa368c74d0da126a64d48338937b152c30949a392ca0cf24c5c62f12cf2644395492b817609fa36cc6d90f4622044c546e38dc6107c35287208db31dec49580a3017602fc3ea87f70bea17e42fd88b7115220cc06689a311561134309896710d205c436c496785c2259c45a49bb8efa1d4a36cc2b905fa0a6c14786d90d4e1bbc19d86510aa222c24d1c0cd02e6128c217841f0e2e1c6c35386a10d6a1e04075829b10d20b8416688b5109e268c4dcc3070c6526de07589b58db21df435a49678be6259a4bbc06707561ab43b6870c925725dc3d1888112560a024d9c33b129a0a3a4d7c48b0821269e22689a49343125c31249778162267c140897710d20b844d088b4934719142fa88b692ef02c414080051102268c45a89a70912124c45585f5116e194c4bb87d5039611541b98412934f02c44d188b5050200143bd8881082a269c1b983d10c41269e20a84ff0c4126962448410934702c414089a18be625b60e588ac8ef725b445a85f3115a072c3bd49798dee1cc639987308ee31dc43b9872c8ef725b445a85ef116617cc4568641050209f405d80bf05721f543fb89790a06159c2fa85f70bf622dc457883313461a9c3bd89a10b5a22c434486871349268e32086ef0ede185c23c88ab0d1621a40b8829b05fa0cea4d0c96d116a17bc45985fb106617e445485f5116e1904318862f05fa128c434868b115525e64b688b50be622b42f789a292e726443a9496d8f4622044b6897310d20b844cf897904f9267e058827e92e725b40e5899f116e199c45989a10faa0a8433588ab087605fc33488b112da19044b9851d0c1a1d8435086f304fa0ae4175834104b620524cfc96d134e267c4b949a792da269c2a388b0934f26843ea89a702e21fdc17680bf133e0a124d3c9a10faa26bc45982a112da269c32081cb0a7622bc2d686310ef61a9c377833b13630ae413e49af92da152c4b689ad839625ca4d5c5ad067a26a64b28630934f1e8c44082f105ee213c16a827f04fa0acc04e8978934b22ac43489778bf217ec4548833094625c24b2c9650ef51be625186f912ee18ca4d1c54b11651cee3b1873a934302ec140899f839625b24cec0bb13370b8413f4999817612242278410932f1a9437149958a96140a4c9c61d04fd26463be877a92db22b42f888b30cfe21a433e88ab0cce22dc33d88b10c8222044c887d50bee17e42fd88af115220cc2d6842f0946033417e896d0c61264622a80bb0822104c30e849306e6263e0148284931b0304142498b84fa09fc058892a93131cec3b18780930f0d044c2c9470c19260e3b1876093030ae419d897f8dde1bcc35386a10db21dec3b0828d0c62143430640dd82ba027c06e497d8d4e1c5c20f497b8946133a4bcc1c103a600524bbc6a50f0d25d624b862692e7140c30d827c92e30a6c17e80cd0c660a3c4b7c7810dbb1d8c36e496d883e25ae3c089698ec61c6a4b3c54b115925963be86ee92c710d44544961815610424afc1650d5300f4076404380ce010c355876b0d511ace05f82828d3f019c34f86b292bb11e4267495b8366079a4acc58b03a2140a116c22f045a06c410a49578ee61bc24aac6f112a71dcc3b8495183960a024a7c77d0e6d2536377894b8efa1b624a4c33b128f1d844a2c7630de5250e099812f00aa0424083869b8002019c34b876d0d591a66000869b0d31250635286f8927f120424983be927b030c147493b80d601b4191493980020eac34c875d0e1d24de2448620926b0b843114933880209d42f549318be222b2497c6d9051d24b62f788b4832f0b740e1827c8313065c0c4807a925706ec0e4801483cb14f40f281f8925306c410883bb87760052493c1d90b5e1452492c0d1094a107a491c3ef08ee1352490c473093e133a48fc91f085a10dc454491f91b210c4455491d885a10ec3ed491b86d6103a48cc839085a20ea48bc91711e6149447a49178a56148447e491590be209448282bb05e6244e12d833892231e5c3ce829d0f79) (q (ReplayFast.packedGroup 6 0xd6c20a47a5886e27b23d0c07114591e7e1f18a2a802b1ee400a47918f5e1f4a3b9c7c10f3d1db63c687728ed71ef43b647638f2e1daa3aec79d0ec51d663d5875c8eaf1edc3ac47498f221d5a3a3c7b30e911d163e287468e7b1e4c3a247298f461cf21dfc7a7077d1bb63d28728805700ac376435d80760d723bec3e30ef91a5e01c869687070f8c1c1437f87c60dfa1c0c3e307011cce3d3873286fb0f6c1be437b87b60dea1bcc3db06f10df61ac837c86f70d641bd437986b20de21dfc7a1077d004e00983be801300241df401180220efa00ac89700291f4e44680148f3f227c00a47738fa600523b6c89b00291dae41880148ec7219c00a475d911200523acc89500291d5e3fa80148e93224400a4747914600523a2c81300291cf644080148e67221400a472991060052376c79f00290ee61dc801486bb0d7400a43af875e00521adc35b00291b4e37686d28d9b1bb436640678e52019a391c75d0e451b3e3ae86ce8e031d7438046fd8eda2912000c76d00011bee3b586fc80371bec00d46d78df61b5a383c7630e0d11a63b984688dcf1dcc37341538e66054a38fc7330e3d1c2e399870a8d5f1d6435747258eb21d5a384c7590e791b263ac87088abb1d142ae46b18e921572357c7470ab911a6392846882a71b240a940678d62019a351c6af00cd006e351801a92870b044a14a6b805e2a721d5c3df075527b629889ec94b70b1454a4a4f87ce293a516c0771459010e016804294a7193c5294a2b86ba28aa517c66914b513a604884e8941f151c51741db8062076a1fcc3d907f116de1ef85b6895f0f7425744ad87ba12b21bec03306f90dee019837a86f300cc1bc49ff87c22b424adc687153d090e1f382428efb0d745074051806a0142201c3e1080510161f0840481bf00dc06f40e3806e038a070c03701c11a5e122895a8b870f9c2e141e78072079a260c3e509810dce1ad83728b8b0f9c2e244c587ca131225fc3e5097d130e1f284c287070d741c1437f86ba0dfa2e3c3e70b8d0e061ae838081ef00d407b4137826e29aa06ec03701b9000634b80008dd71bec37546e58efa1b923a5c08f13fd1c3610382b084d709ac03d43ab875616dc386876d0e952b764c8875e8f33214c3cc4adb8b16142256cc56105612b5e2a385ec8d9712ac25489768d57019c355876b0d952b562c581c70a112b4e1f283e109e52b461e58404959f11b41594acd90ae218c25188549597080c1534ac983aa07ca563c5250a6222ba562c0c3083d0c5e18c831700f527d613889f495871084536875e95830f9c1f085ea957f15e42ba88f4957b0fc42eb47998f3201ea55dc6450c651d863b087630ea91c6e29383770716107453687048d431a8438d4ab98b1a188255bc269069d03de044801d01ee014238bc77d0e2e10824ebc55113ad2ad62f7890c9567072c558c5f311f5253654d894d06752abe1688282955b03b44a283409557159c3134aa988861042553c48108dd2a960e5892e93db19741f8860d13da1d82551c2d304f92a8622e8555009e0e7219bc29b05e60cdc4a68a9a953f153c22b8612953b0324062869a953703341474a9986ee145a54bc17309a9280616e827c8d7b280435e46b98ec61ae235fc5f112191a9635286be9517096c1508a8a8d5b1ab40334a9588760a8412d8a8695270ddc2894a9185e20d4a547c2ed151b02fc13f492f8be223ea353c6a7019a24ba545c65f130d2a2611e8212950f19840bc8986950b072c13e4a8383a20a0a540c2bd14fd1c3e38783aa94ff05c419d47118a76140a34ec3ab0d3a1c4253ec2450366085253dc60d01d61d9c53cc7330d7925164a286b894ef10f43064a75805e00c41484a71929a0ce2537c481082929b63be871694d70274236812094cf0b3413e4a658a9607340fb493f86de103a29ac5f11002072c29a88030be220042f78809127e0dac3fb852914da29ac2c3880514ce2992536c535100617c4400893f06d61fdc29485ef1012122420687ff050610dc170860d0cc21fc2535c5ef101217c4400853510060dac3fb85290c4219043068a67885210f420880bb0f8d24fe2f888010a0e14d440185f1100217bc40487fb0fea161c2c08805127e1494207842914cb18343208a6c8a6b14d42f881cb100114d62f888010bde20243fd87f514d62994533860d14e214d4281858714dd14d62f888010bde202429a84fb100a197c32487f1101629ce1708a4694e317c440085ef10121fec3fa85050a0e14d4537c581100a24fc536c65f0fe229a6170862494cb17c44008a6b0c8229a43ff860d086e2992535c5f1100217bc404851d0a0a140c1b585870fee14c44024a698c8217c440085ef10121a044028a670c1a1474298850506d61fda533c5f11002180c3fe843114cb1fdc531c53913ed29860e68a5f86e2141252dc5bb14b529761a2862494b715f42f14a5984ca01ea52bc57b0a0129562a985ec84cf09dc133807a8487023c121807a94a716b4251863494a3057c08f4a4f8abe17141278249056101fe1c6807f07152936126824303f113a60ab84e894970c1c1474a11853a2842524c5ad0b9d291e3368622948b1c341d54a4385762182190c31f064201ea520c8730b0e21da51fc1d5036928f6183887c947702dc51cc497082128161888a04946f128c3194a2d82aa0acc15a81591459) (ReplayFast.packedGroup 6 0x2e2c2114bab87e2134a5d4c99115d92e9e4bc84d2974b070c5094ba38b5a2d825d0c96709a52e7e01e825103e12e761bb896a973712042084b99885e2cec4be86ee92e725cc5294b978902189239bc7370a252e462898b878e7e2e0638f841c9493193c5244b7f84e20d525a1c55506e52b360ad84c490970f144bb453f91462d0a203c4070a7e217c2f785f110c221640e580bf01761fbc3e68b7910ba215442481710542197c4258a250a0a203c451836b04b6213c5bf843d130d212e29f885f0be221640e585ef10c2101c05880c1109a2de442e88551092197c05d87cd054202fc3f781710352028c42588510a3a153429d884f10b610f453d860d01861d7c3b4894f13221a940778041007e2b344158a030c020bc45768862959b249c535485585c22a1229fc407159a147429f854b0aa2155442d885910ba213c2f98861017e02ec05880c10fde1f345c0884d144609f440782b905c221240b8825b080e028c2fa85fb0bf2218c41588550ca216b414d82fd08660e2419e4acd880e2e4442c85f310c202ec05887cd170209f41708849170e184c2fd89d10bea17e4320882b10c62b344b88854970f2e4442c8407017602c45c085f310c209f417088490f9a111422688550bea215c4318acd0ca625c45c34b919722184c203840b172b072c2824b9382e603aa5c8c641080e072c13e82b91722218405f80bb0fde1f3428185050ace0dac2fd884f0bea17dc2fc882b10c6216c42a80cd06ee10cc210871912d2254c3c0861708f2215c34586871092217417e8aec9723186c2814b8f932228da5c6c5870c452e2e38f873e9713122433e8624970307240dd884c880f2e0442f84070826111442a84550f9a254442c85f310c2269c42b85f50bf6266c4318acd105621243298970880f2e0442f895110b217cc430840708a210444c9c5551326184a203cb8110be17dc203471b848a0d02203cb8110be254442c85f310c2269c42d8b890bf22154427895110b20d7c42b85f310c22e0442f8853083210ac38d885d0cf6285454a857d0c42101c4eb4b8992a20ec41b9802905011c6e42a885707e21c6c2fa8acc970f17ec4154b8590a616042c98a949707030c24e8830970317c44a8885896ff213c2988b7910b92df621b8a8696f7105427f862696f3151c50e4b7788a6104a0b6c2fb02da0cea597c2bf165d2dd619e85d7048b1c9437a41b3848a06cc1084a5984ea296259dc65316751a6e01f869a96e7070c168827c87131bbc37986f5129e1ae4392851301de0e242ea4b718e121b7a5b7c40f08222db6013837296d7121c1fd84f496d3083c0da4b678e3e107a5b2c62f16c725cc2e74b2f85720b1c164880f0fde09f40df8b2f04fd2d86251862e96bf27b4148498b9316132a5aec1d30e792d6e3f58a9f0e790bd640180bd05e92d663f680bd0ec52d5e3fb80bd0e512d5617480ad05052d4e1838a37060b25bc54d42f5900602b43ab414585ea0cec0a282a8819303241824b518f1e1fcc4bb46d18dfa0c2c3688976969f07445004b4d860e18c25a5c80505d2208a5a4c2df05ba1faa5a3c3d907ba132a5a2c8c1111e1ec44bb4b4382e22a2a5a0c04101dd2cfe0b98a7a860b0c141474b3d91a6004c00480110ee52cee0bf833a9673161c3104ae796662b9a59bcae30b1a21da59ac58f0b322cc2599c5870b262cc646580130012004400a4ae791ea230c2c6801300122b9a590c58f16410c364118587103d0c2e186830b0d592cbe05680bd10992cb615e817906752cae05680bd0ed916ae00086990d5a16ac3874b2985c20bb43f84b278cda1a1447849c9939221f2592cb2512121a044784b258cd619a44754b2385d60bb43f54b218b2a23d258fc3d907ba134a58ec8d50cda21aa58dc8bd0d02232258ccb1910fa19a443b4b198cda1a0c4844b178b2a189a58ac3df07ba18ba368c5b10c611b0e0e78284821b0bcc19d86ef12961b944c88a4b051a0a9c1548b110c6618c406280c9047606b4233810d03b61b443614b1385ee18ca588c2f715d9039e0738420961f16b43174b0d818603aa29cc3690a721402585c5ad15da2c264b985d0960f16043134b0585ee2a02581c2ed0c492b8e4368ae2948b00245224b018bea17ec4234aff840625da57ec2f7146d2bee2af85c28137026c06f4af982fe05c43ff45378a6e140a57bca3710712bd6317896b92d61072579c2f706722bc64b28aec95df0fcc1f584a695db16b43184aeb8d461c041bd4a9580122a52516c0091459129e25084a712ed2ba640c88230b1a2a760048a9c95cf00443a34ae58cfe199c43e4ae380260044004875c95c302f4056876a95bf06fc13e46bb8d921aea568c791153f02b413f4a9d8022004c39e4a95802600444264a45802600443a444ad8e4e12b2516c01300221daa515c67f0cfa21c24f6c6e10e3e10824f0c25b0bad228e45187eb05761fba4b1c5f70bf22372451c2bd058a203a44fc15d013e038a44dc2d700ae08a244bc88b117a1eb434d456984ae15a44bb4895896611ba1a6c2690699224608a82b2911b1db421a875891131e4421d876c910b247446c84350fb9220e3f4843d116d220644089630fa92206218843d0fb5219e43387dd087a22aa433c43b086e1f52418c4270c060e02409c3d507a210523fac7d30565046e08d847d13c11f4e08e83b88f4f))) (q (ReplayFast.packedGroup 6 0x10fa074c5150c8215541288bb50e4603a40dd81c9038630cc195832d06660a6c611895b0bea114441d8c39183a310421784a308e22f5a619c0e9039607240dd85150aaa09445da8723188a1144619875d0cfe1dca619c5f90bea190462080b1133e11c44c988e3108a21ec487868b05be0b3461d8809080e10bc2518c32988b31143458a12988b17d42fb85f9187e31142f988da988b2ac421786410be61d1c41e88f310e6267c34482df059a23d44008407181a310e1838aec9883104420780b106b530fe2f988e6987b19ec4224c3b945623ba611c29b184530e643e829b108d30de1238210985f0b2c13f80ad0fe12ed601a803903f125f64be872a8e4703a428a8bb50e461f9a21fc36b139a0e641ce83cd011a10fa391c1cb0e452ed633f867b0f9e1f8c12d81c30f9114562aa8c30872b07e4198c1af03cd03a62aa8c3108a203a42fc864106621f8c128855503e607541ca87cf04b61f245b985f50bee101c3f487e1162216b43c187090a2a27dc3ef4395865619cc2fb855513ee1e52198c0e90662155412881fb03e6256c3ee83950c8219bc344867b0fd21f3c3f3832d066630742518bd708e211e42288bb50f8d0e562aa8613072a17d42fb8c2c905f19cc34489088d7b21c434488ea866b03341838c2512de28da074c3310aaa09440fd803d0bea17e419a8b0111ca0a6c066887d04fa0a0415c82e105ba0b7c051890f1052202c41785751862190434588f108f205cc30b86bd01d120be2fa8b01053621f4484868918610cd62fb85fb0bea0cc42aa825103f607cc0ea882f066a0cb4199829b183a0a0461b8841185e184c1ca8c2c986f17dc2fd883f0aaa096c2d6880d16e6101c58887830e12145461ac9f7107930be2fd895b0cf620ec42284a317ae11e405f87ec905f17e42fd83310aaa09444178c2f18621904345867f0d12241c42088df11d6128c13e82df059a20142038479186705cc1838bd6986311443094c2f8bee17d42aa81fb03e621dc61483950c1e30b62f685eb049a157c2e34c298aaa275c6144c2b93ee284e2f98872905f17e42fd833104a215540f981d503f620bc416886f04fa0334509845713a230a660889f710e5284e2fc886f0bee21d42e485f510e22d9c43985050a060e44309861b0d2520be198855504a207cc0ea8451105d270e473827d05c2284a417c55517c627dc2b4c6130c8217e42fb85fb105e20fc41c883b0ad220f2417c6130c82273c2fc85f70c16270c4178c29142520be2fc882e985317dc0668b670be624025b3c4a30b5a14545b3873e938723e44e188f311ce16b413e8b6105be3034400433184a215540f981d50c1610a419885f50bee17e44fb8795183621cc4e18be3085e239a60dc4290bf230846088be31835309e2fb8963085e23a2612c307052930862148613139e28ac217886e983720bc2178a138be623ba417c5f311c51e5630986410f9e1fa43ed87e10fbe2f8c34487dd0fc615a62d68b611312145628f8514887f2f8c34484048663155421486130c8209440fd804903e600e460d832d06620ccc2fa85fb0bee307413e828101463084203843f053610bc41a8b01106e1e54417883f107602fc05886870cfa1fb43b18841108a0774576807b0f0e1dfc0a186c712a615a4238891b12b317cc41e456984be04bc30b810b0ad110fe19585550852184c12881fb009207cc01c8c1b070a182c3eb878b0fb202fc058876d03ba01ec0a18a130fce0bbc21f87e312b21c8e2f987de887f0cac2e4825f04ae1a4c35184c70e4610fa509c9d714261f8c12d87c8984317ec13e8c2105aa1f9c14d884498430ccc198832d0852184c2fd8c1d18420a6c217883b16e61a1c611c80d04b62102610c5f50c821fa45b98aa305021f243e380a304b61f8c34387dd182e11e43c3877f0d8e254c099821f843e185a60fcb73080d30762fd85f910720a6c3ed4c1b8aaa306602681fa982f194c51b485f85aa0b8442f82f710f105760ae80de982b11044d2408b83e6022c0fb4c138be61f9a608c5f310f5303e2f9890e981b1e1439885f30fbe239c46d817309462572605c801181317cc4044a458ff629125c8c3770856128c5c8474d8d061d325b7c44109122dba579c65115e5301e46785810b2628b2602c8cf0b1a15f45164c03848e092c0da4c01838209f25ffc2c10551272e22589ca97fb0ba43594bfb88e6128426749e381aa278a5fcc10302ae03fa367c6cf0d452fde13981f297eb07ac1cd4bf38afa188a5f8c281003a01425f7c44508212fb60bf865b06812fae28f8b0a97d3007c0284be780da01425f2c965167515a62b9856897c71a2c3094be186ee108a4dac9b515352f7e536842297bb0d7c2074bdb819a10cc1bb8b5e96e32dc428b4bd98d4a1e1a5ebc63312ce133a584cb090c612f560528698935f02fc4d74bd393222d825e8c5510d12184a5e7c193016e03f25ddc5ad1775127e252849f12ed2f361bb84209797154430944a9895216b45e4c37715e92f1e536841c8b6316c42d48976978b264455d4bc3803a00940fb4bc18a96071c0f94a4987e2149c52441c5838a016c11782290ac208525dfc17312b92ef60ea851897772bb44c485188d431a8420e4bb98b5a144a5dbc0bb03a20a02549c5ad15252ed605f84109767150c2824bb1858e0ce22eec6250bba189a5d7c517175b) (q (ReplayFast.packedGroup 6 0x313c2a585f90bee30ec2d3843306ee14142d6852706be1cd42894289853609940dd81cb03861d8c6278c23101a14b42b8828917d230bc33e8c5297d3099461c84c716ea1a4c17b872d880e0b544cf426590820a6c43b40958bea03a42a88be9012a19ec34382650bf62ac461c8b67185e10e42fc8c3b09461cb45d780bf17d60a02396c64117d626c43964baf8fda0a6c3f8472d88f22efc39689530c2e17cc2b38503189d2e06291851695930ddc5c04abb86be141254cc3f309a5212e2918a9884cb17ec1324719839215be060828084cb09942fb87e084cb17d43f487cb17d21f3c17e80950d0e1f7407487d50bf21f6c21584a3173a305a0a1c1fb0bc2140a04acbe90aa217d40748613185a094413a85fb0bf2303462b8a59028609940ea8baf036e06ec0e481cb012a1fa43e7876d0fbe11343ed87dd133e194c2b78c12812b15442fc85f70c262ac461d8c390b4e313c04a882d0ec6113438c899e8e6b1cfc385871f01cf039c1c6471998aa30ba144c2b9058a2b2204ac52306ee00c4214829b019a07640eb828910ca21ac3ae8095089a267c61782b90946108c5d687210e321c744b485b30dd61cd43648781157621ec16a8b29080e0aa4085836509f201fc425838a86cb0d841b2893898af1e743cb829b0f19303643687d9053620da132c55117d217ec2fc85f7185a09d430985f501d209945d781cb181a1f7c3ea87e90fb61f843e787cb0a460ddc17e85170e761e0460b844d0fb930362148ab1187630e42d38377189e148c28b873f089a1c7c6178bf1894610725d7cbf103ed09962a88be90bf617e42fb8c2d04ca094430985f501d2079c0f489f1050230345588c3b1872169c1bb8429089a102c617850509463154439882d0a4603345d74c55853605fc329883d1346314e2f98b66981b184c21487e90fb61f3c3e582fd089a102c05f87dd0a0a1f1c25186530ade1f9c6068aba985b17dc2a88613089a30b2627c873053620f2616c5510bea03a42fd839497d315442fa80e90d1209cc30985f70bf6139c1cacbe90bca17ac1e6840300da0e525f4cc2d0bda313c036824d17d1313e2e383b308060e560468394985b157c2ed85c7185a01b45f4ca4d17d207ca625c5e50bd60f34048840289cf09cc27381f303f2007c028806d126610042e3855f0bd9139e1398c2d09ce10041a9824b03ce001c02881ae8b4f21d414d883e8abb169c101855c987721bc14d8838985f20ec14d887096eb198c0bf83f116e92dc65b88294975b0ddc0668bad0a2530ae21c8c1b87e2195c60d477188f205e43b84c21882610441e78372983b0b0c3f84c1b82e611e43b8c4d50ee2185a5f5c1cb12b325645094b8b857230ba4acc29b12b12d9e422829b10f52ac6434829b1065281e6108772938707cc04582788f2b2e2c210472383e6007c0fc415d85ee05fc19e409f813e05722dac2ff0b6a18c2196c3cd080903a62aa8723069203a4320861308ae17d43ee864f0fd103a62fc83490fb603a42aa85f50fd20cb43f389d30fba15bc13f89f104fa07243bec0b10ed915be17087cf05da268c0bc87c6865b0d242fa87e90e4603a42aa832d0fba115c5f185fb0f9e1f2c2fb82fd0fc2313c2b78bea865b0d242fa87e90c2a17e43c687230b9203a42aa84c708a2184c2fd877d0bee1a4c3e5832d0fc20cac3ef85ad0a3e1e542b7828916110d262fd8555069219046184349983a15541a489c3140e17d4625890e940f17d443e49c3869217e42aa84510c2617d42fb8c390f8a0e0c1968ab092e7267c2b4c1bb03921d121a4cc1d0aaa25cc1a4882d0f2e1144309877d065a25621a4c973183a1c8c2fc8555140e2d9c61384510c2627dc13e834903e607542b489c3085e306c46d4c278aaa31525b3c1cb039206ec5b3827f016230862f9874696cf17e42aa82df059a101c18384510bee072c5f18c3f16ce309c4b18803181a28da5b3c5f315da236c400842f1819281e2aa8c2b0396284a4d6c0bd16b125ce3918c1d18a603a461d8c5718762e942aa85f9184217dc43788751022033422885ad0c26281c4d688730a3e2d9c2b8828912e6174262bc555189530ee2fb85f90aaa238c43d87c112020334228877d0b5a184c5f1832d187623e4217851f16ce0a2452987830e4a17442b88197832e209a62ac45717c5314e2aa882d108a312e22889ce983b1c8c0748555053630742fd8b010ca211443098c4b13ee09f4140883d017e1fb40b885f3108a19f44d1883a989711443cb81bb0392072c6208763107a02c44c98c4a98a30b4c13f4c4b8be621124d1c2b905aa101c57e82f7134530d616a82b298531fb41768ac896b307241424ac98fda2a7c13e827f03762d62391c5550e4630c250ec1cb14391c8e61a8c4515921a242288c29039617cc3914ac9986a2ed435e8c33188a18543158c4b0fc61a4c6288a67080e19042aa85fb108209f419a83491591314662281cb187b17cc47a4c35986a30f43f1867b0fcd30f661a829b0bf630f44204c358be6155461a8c4f8fbe31360e589f6986b0a6c61a81cb0bf620f261ac29b0aaa17ec61a4c4b8bf2307419940e98bf603a2624c2df04fd311e43a825b1041311662286890cfe241a622c8770cf621ea619c82f10fa19bc43b4bb58d0e1a2c43b472390e61a2447a443f91fa1a2443a433390de1a2446f432d8aaa) (ReplayFast.packedGroup 6 0x210a5a7c8fb05fa20f259ecb3b178a1bba355c47902f2128c2158bd68b2316242bd8b3c83071aac0c1457f8b2215fc59e4b4388b6297a59ac4810c41043614d810c8a7f085c29f417d808205f23b8c65b0ee11ce60058738966700e401d851a8b470f8c1f3851a8b37166c1d985a28713149c1c444e78d1a139a595c64f15d90436328810c8b570f7c2d549a38ca6268a0a1c54702852c9e2518b988a7f049429f417d887205f21b2c35706c92c862198bac95df0f7457745b187be16c224fc3dd093d1b2e1ee86ca894f0f742534a0993f62822588c2c717151dc61648770838b001c0e24b018ff22d4257ec54d18992a4e28f8a9280ff039403f4ae98ca62bf2572c65116212ade5588ae88f4301ac3d046bd976a1af2559c0b516552ac62c28b34953b160459949c9964e2722186cb2106192a5640c8a9c94cb214c54a4a2d919e28b21c1c03b07050e0601d8380936b235c0048ab092870b845c646bb936a03aa11fc04714ca07ec11f81e68adf02e40e482808a9324246198bca82fb0fcc0be838f0d7603b21a4cbf901c502be1a4856f015d0d260e480ae82bb15244fb40af82ba17d405782d30fe902be2fa815d10c61cb42fa815d12862acc1c28ab70fd206ec3a280af1842113447887f503860ae416f882910fa05fc1a44ab788aa02dc6104ab382ba02fc2fa88b708a2250c47d815d0822125c60749d188a2264e1b584129287072c14080bf02b922862bd87c38396140a274c04f02060e7c27480fe8c23161431143958cae185a181c0cd085e2e4a10fc3f10a4e0e2a0aecab70bea202c4e8815d11e217e44728b01043e243c17582e105aa20a443e886302f20d244eb890904b60cdc3f480bb0502072c18143498bea17e44728b010bee17ec308860f08a211543f4833704a2096c1ca8908860710444c98c20843f17d458085f911ca202c0ae88f113a22adc5728829043e2acc140421f814602c405d87450fd206a4066842f043e02541a48909116e15d460d421f82e611e446a87c3114203ac35a86b70d72252c36289530de604cc029821f10fa0b34431894306060a3a10fc65b043e2fb2572c5f50bf2239458082dd05a221f4431865b02f20bcc0e18281014602ec3f480cd085e0a6c5408945928a03aa55bc9f10bea2ada4e8c5f50572274455bc99f0e89274615c85f504fe09f40df81b110520b2c16282c1121e21f42038ae50c4a0ad41588313026d05760ae85f513a2070414080bb156e1fa24e8c44d0bea23ec2f9890f0cfa122431089d1081e0f445a14a5f8aa21a1c3094a198ace185a36bc06b0096038c080415d82ba17d447d844d0f8a31042448c0e82bb17d43a285f5089a152c5f1887d101617dc48188d713a2184c48786410d0e0574164890910522adc52f825b0fd202ac209841106d60dbc238847d116e185c00885270ef21dd436b87250ba2169414081b709fe28641104ab78a9611345f185fb01ca01fc0e580e50a9629842fa85f911ca17dc4818b0113ee22dc5ed81d5011505762a585f50bf223942fb8903160217ec0e385050a06162c5a7827d050221f411380271782075422689f7176e184c45b87e902ba2f6a558c8d7002600443a24a5f8ace15d428181c71051256645684a911b51fd654f89f1135a1d12188c311056a06c4108473b8c0e238239cc11d001e00141de87f5186e0ad239ac3770e2d1b462a689f68b4f181447f437f86d6153428042658b02188a112c03b06fd022e045805103ed039e1728ab680ff02542fa80e9156230e4132807f0bee169c14a8c4f01ce30bc254822481cf149c2fc8c3b15261cfc385871f0da211345ee80e68da3122462940e786ee10cc29380e68953149c2d68b90852b152c4de81cb05132544205850480ff01fc0e48289189e152c52f428980fe0a5420385f705110a560e4827d05aa314a144c5a701d22ac404a82650a5a19042fa8c39052a20b41448b10852b17d461c85a7012a09940748ab10a5a19041838aed05131e0c3848a93044b17e461d407f8c8202542fa80e902ba0a245b389590bea30e404a826501d22ac42a581cb0e5a08945b98281016209945b388110aea2ebc4d8882d10d61e6c432875d0bf2140c28285f718760f441af85a70866167c2d6852709520ddc2ac8b6903aa146439c873f0e762e1c4a9870b0f0212ac30b807f08f61b42112c72d105a101c14080b104fa1d7417783070a0608942fc85f7036a30ec2d381d5019a2bb44b782948e5b02fc140428981d217d404a815d0c82099461c8ab114562e94408828904aa0974396875d13e206ec30d82d51652101c39a882d060e05cc21c886b0f3621942b88ba112462eac25385a9040618c4357878297431cac4c88bea8e5b03a4558809504ca28ac1f884390bea30e44168641133e187416a8b29080e05cc18380b117de30ec2518ba1146d0a260748ab1012a09942fa815d14560fc461c882d0c820a243ae8be9189e14b42b885d70ea626443968beb905a0c1c5768a3712c52fa60e580b105010a2632089f10376186c16a8407060e0a2439ac995189d0a262968571161617dc2d3415d84ca30e4558829b05121cd43498c2f18520574627852d174a308c4068571058a2dd45f482f70ec6101c29bc2d513e10576320826504fa0ae430d82eb05aa14dc61184070b4e2c444b2815c8e6b2ac433e8b670be6)))) (q (q (ReplayFast.packedGroup 6 0x39c1d6c9950b41085603b8215119d039e03b88cf01ce1f6410ac5f1189a230a073c077119e050c45f865d00ba039c45d8443114e14c453b829f0c0e20da073c0e5085201dc4678143117e197402e826b11a610642f8845f1186168c30682a101cd048e13588d300ee233c0a183e107ca122427884eb089e112c3ec88a701f2192432f88d710da29741f340f980ee233c0a1853100ba09ac4698a770be20a8446180e790aa21b203bc26b11a60f841f28077117e19f422689fa80ef01dc4e1407989461b8a03bc12300ee21b4057814307c60f8425488a70aaa01e43ec80e902fe10bc228839f0bf600f441b80cd05fa03b45ec8a5280f3155422e89a280ef01dc13588d30cfe24d203bc26b11a619fc0a185c9076e0eb403b80e710aa167203bc0f9015e18ac03c80770bf60ca207cc26b11a6231c10a405d80ba233c4e1805d119e03e409142158cfe0716167862281f3017446780af028603e445f864f0b5a2f4c3af40f9838a20dc02e88cf04d6234c3af867d0bf222ec10a8c270afe03e4453421580ba233c0e28837028602bc2d6875f132221b432882fd0c61071602e85fb119d048e2fc88ba81f31f641bb8433019a1c5a02ec76912821d7c4a5826b11a6050c1f083e5178221b432f805d042a20dc14e88cb10a60bcc14681d51422206417581c3024609440e287fb057a2cb419d88bf02ca13b407c8284838b070c13588d305d601e45aa81c517ba1cca091c1430ed225045e0886d00ba085441b88cb10a6284440c81c304d6234c17582f3053a197c1da807700de0cfc15e81650ff62d5409180bf0279284632f825b057601ba465c26b11a60b5431388c784d6234c16a81430b920edc1d68b73118d085613588d3028617241db83ad174a085442982d50c4e231e13e81cb0b3908563af8991054608545fa422d85da232a10ac85310da050c5728bec80df0a74179833880bb2f043b4894104d6234c0a1886d0cbe125c24487fb117e05e4519805d05aa231a02ec7fb04d6234c0a1807900de0edc1d68853057a2844128825b10320bac0e1822d045601740038214946709ac46984970ff621b424488bf02f2050c32f8a3310a60af4508825b174a2062508c1430cbe284419e8c0d106d28ce13588d30c3e125c3fd886d091222fc0bc8143118f2dcc40c8beb04b60b1451945a38286149429588c70b46230a60dc1430b920f8c1f28427088217fc34a4c0d85ee2fd630088d6872f0a7c54d40f980de07c40f9801d072e03e40284bed8c0a231a5e0cbc1150a1682586cb0d084d2f0613582e111a5226e061829887cf09ac46983e507ce226a1a6c19306991f0e0e487c284d709ac5f6499587c60f842a68c1a8b4714ec2d183e307c20dac5fa8a6284d709ac43680af178222fc2268be30a9626525e0c14313860f8c1f085f9117612a4453855508a20e641b58994938717dc463426b932a2fb40e58c3b106e050c32c832b0c2a152c2fb8281015e140c46382fd15da09ac13e8787044e265c5e081d5051a02ec606426b8bee152c0a185c900f20edc1d6859f138609ac0f34c3b8bf62fb22b9c05103e10a461bb841c835706ac148447b8ae611ec30b431186220aca465c0b504fd1f0e05c82848aff116c2bf41439876232c2a887c3118630ec0a188cb07c20f9c2f1867b0be6234a3e1c8cb1876050c2a187c298a71f64626c0bb12a130ee0a188cf0be2230c4658c3b1893151c2814c3b919e17c40e588c2985f072c5bc4c2d83862aba611c1c30455304e1798b2c97d701e403b83b705620acc108813703620a0a5f0c2d504fd2ece0e88aae9687128c5f04ad383860a12560c0bf189127ee24484ea8aff0674569414391960ed40a1858b156226542bf49a3809e27ea3a6c0bb050116862f888c28287232c0a188cf076a0edc2f888c315ce17bc2c84143968620645f588cb076a0edc1f083e70aa2050c4698ae70cf61d34560886d03d230b442982bb134609f20a1c3b7075a18542d085f700f2072c2fd81e7000e2ecc1408c130286102c4de4c13839601bc0ae80bb00a12d0e40c88cb1686234c1db83ad182616825fbc54703962fda609cc1317d9306e1b583989827072c6094b4391962fac1da83b715ce30b45a18c2f0c4a17c446789d7081209fa5a1c853184621b415d861b1836268e1d683b5076e0bb452280af0aa217ec56088370bf2094445d8c370fb22d0c45f8179134530de0b8833698470f841f38c230e9930b603b82d5056a30b43418a69026e09fa616c2b10be230b44674c2f8cf6306a616c07900ee02bc2fd862b064d2fae1da8079076e2fac55882130a6e0842611c551183717c44674beb91960edc1d688d317d616845f683b700f208440d981b11827150c0f985e10529303e1668c0097db17bc4674beb9196162c46989958be6230a4acc6e70db5226e336863e85af23cc4ac88e684d706f44ca424192960a4a0dcc2d70e1a00340dc82411136057c135489b840e0b5c15a41b9840e003416b81b911360ad4601815f00f52fa6438887710d221f4254887497bb06fc5fe4af795ee20ea1eac62307aa18925e2c87d0ce221c233ac90d11da19d44824bb7827a04fc043805e975f0c1c14643cd8bd60f342f24bad8a7a171a5d0c24b03e12d465a88844973307243b14b9388b6184a5c6c57b0a052e2e08c82b296d302fc20a4b518bde) (q (ReplayFast.packedGroup 6 0x154c06181f903aa309248fc0bb0a5e25b462a80d705fa194c48f804f137e040c5e0c0c302ca26ca48fc0bb17c214bc562896d18aa035c17e822d1782247c4708bd3080d247e32982fd02f20cec37989830dde26444a58225123e1834613851d115218c414685290b4a075428d88dc97832fb44034ac581761044240882b158a2bde57b8aff990e321257bc00b193d2b160ad84c092930a040e58bc09233201c14e89490a6920ae05d8c870205035e3298843193a322406b883912322bdc251882b0f0a013c4df871f1589035e57f804f137e035c6424aff817610442388c9d185205e464487970ca620cc21b8bd7093a327c5cc874c943b15bc1b9452f8ca625b4214844708a620ac17e852f094628740bc8c55184e0a7446688990f7622cc65382eb05aa20942038ae917ae1e1c3c2847708e625043758731067a2ffc1538a9904a6041c57f4c2782f21be250ec96d0852111c229882b045a30ec14e80bb17c22fb237cc2fd0ca61be419d452f8852309c454829d194a1ff40bc8c5506761bcc4c1860d0a3a14bc29888db143a237a415c653108620e44198c9d094630a4415817915d21e145ce8731107e2eac4208cb7197317c441e4cb78a7a287265ac2a7080d32ce41f8841107212a44194cb188aa024e027855515420e7c1b38092866317bc4034093880a01b4049833104d532be2b88b0a93c314b42b883f113c132b62fc87fc995727c44f387c30eb932a61018aee994f27c45ec827e994b0bb405a8a9f1947305c1424ca1978a0a1264fc0a901ae03fc0278830993b0b544f88be10ade02a43b14b9983762e6264dc17918370b1419d4a2985d628a4142899f183532461588c910569326654a8b07103d325e0bc82c906752f4e3298bd2992b252c4c8828f17072e0c3194a5394a61792649c827057e203a03cc079051d2bc63298af1165932460af8120991f06c43b1496f975e25bc3194c51816a3142518c1bf146132360e081d30ead234e24088d2805f00bc01882929917194c325887893eb16544fa4c73810231ca541c2eb1505322617e82f7105525b64b68c81990e32046424c87809e011c05d828103963082364c6c90ec9321605d80ff050215bc01b81bb06b6104a44dc1df05e2226a641c5f11209320605480d501fd31fe01a80fe98fb31e44104c7b9006201425487f698f3206c40a84a91045168624085a098ef07f40da492185a2209a073c0e7124225da1ccc36b0a8a0e6263ac2d504f92b76329842d15d22b743064c73810a134a638c3e909a925b622a896d18df2434552c0bb154a0a024b6c45512d92ee62938bb898d70b5c47a496d92da31aa636c1bb03921e42635c8ed01760a04634c1cb18cf17c44734c6186760ce40408253030525b64b68c6110f131960dd81c90eb931862f88c4d10e5305e0dd81c90eb125b6302896d08a623fc32984291166318440381790c0e238425183770176107413f8a6d12d21cac3c0895d182e318e42f890a98c302ec14081cb11ee08b462fc5f3121525b622984470c0a02ec14081cb18b625b42518c5d8be2236a62dc5f111e525b622380bb0502072c13f84290be231644b688db05aa2e74574840698b317bc62bc5f111f1061605c82808167011c0598184832317bc404418581f606140c84bed8a6a2b745f64c55857224aa629c3eb099530ee22a8806984f11544704bf186b22fc44434c1b839e1e42606cae910b12a660bb8a9897eb0b6458b4aeb87b62baa5f6c7fd15d21fba5eecbdd0c492fae4718ae910c12f76313858f0d292f6605480b90ed52f4e596896592ca2ba25e2c1bb03921daa5e0c281174f07246104a5d93e209fc52e827c947302fc51c4b6d8926281202cc05902812816004801314092d563b4860c966f02342f345838b06141a52ec0250ed5062e0cc818b00f529662c4857b1459294e0498402946707340de876a942b111c51d4a0580221db212bc2f904ae0ce20c8c19100f527ee004801100261d1a4fac2d90c45270e04985e4936b121c51649a38a7629824d0c659120926562c0850691af19a431248d38926230a467c52b11ea14bc458452b8a6214ac45648cb827a04fc0ab8087034d231e24984811369230e008800900261e4245fc37106de22ee1df801100260d6a453c011002600243ab486d8926164c31044958906125451648538c4a0f542408a2c88931124244891a906f21dc2be8b36903319a459c47fb806e00e414c47d9978a1a2c33988f08e97030c0ea873385e20a62371c25b0b4705fc33183408b43124c571457f915e10cc46e44af82fe2e9c19d445d89aa118c257405d80ba27d20dcc05d03710f9e02e8a5880130174004401180ba0042009c05d00250c5e02e831687cb01743a5432180ba0c82133c05d04cd0f8e02e8a0480f7017403d418980ba06221f0c2db13410ede207802708210ed6240849314590eb62078411142a2db2135c08d012607e210ac4431235050e2a7861282470dac20b40f9900e125c48540e7899e0f0c2694077892e12042498a4480bb01dc46780e700ba229c22583ac80bb09ac46980e702461a142448077119e050c1f083e50a620174214843d086213b43ec88bb183603c460a405d84d6234c07381230d0a21b43208077119e017430685f10542314c46140e780ee233c0a188bf0cba08543ec80e701f2229a073c077119e) (ReplayFast.packedGroup 6 0x3316060874899870bf40668b26991f0bf464487ed18a30b4c5464beb818202c400a4add89462cf24e9c439086623624dac47d136926962a983e7035d25b63408b3892af00a41ad46f98cfa12244e983ac89f32e6c3408c05126d13a64ab84f8839b18ac19581cd09d202ec00d844f0df2269448546f9839a13a405d86f88f3f17cc47b44e9839a0cac22a80bb0f3e13a24b3c04f008e30823cdcc8f15b907364b687e50f960bf40e685f70fc2259c3f389d70f3633143f187c70f9a194462887dd0bf2247c3ed80e917d5314665589d30bf21f7c3ea89890fb5259e0e687cb05fa259c3f18c5114be17e43ee87db197a1e1c4a08c371985259e32385f70fc217cc3ef81cb0a9617e4140815d0fb62f0c3ea81d5193d07363e582fd0852113422284510fba1f6c3ea8653094607343f3879b0f8e05e466287cd17a62ba44b38c50998b31d45f080b10f59073622687dd08a21f5422287db039a330e3e380bf0be625443ef496d8c560cac6618c81089e25b2661c5fb0fc932be6028620990f1944657477d81821df25f5c4a90fa9169e2fd85a6922714a429088ac8ea307245f54031806600c428b46d392961b944c88baf054e18c411d855b190e16dc369875083670ae44898b22813b0b541588c35036609f413f89f10ff6009404e83ba83672e940d98298837320940dc8c2c99832bb447f4cbf85da325e54f8a5c991f0bc417e8c89186a0b5463a8be10562009404e8c8e990f321c5d746ab994e1f920a5c33b067202040a541cd8c8a1aaa093c1cd024d2e762188b9c8abb15ac2ae49438d06250a073cb1f01cd247e17b891e92df0c1c4b74c538d02314a61bc65b192d2f4e17b8bd28167000c05942d9857a30da11fc2d9047d2bae0198aea94630b445184cbd8c8a28da469c48911a532ee17089f08b23161c2c84b938d162e4a5d9c2c9104a101c0dc8bb299631a1c14a4cab8cfa0a52182c30515d932962a581cb17860a0264fc52706ee2eea4e9c55513a5327661e8906991717cc400498995da26245494a958b262a520a5c14b0305321e15381db835a076a642c17b00822ab263dc5eb0bda15f42e349ab8ca20bdc15e89aa83c7154c1f38c1903c607ca60cc55307ce306403d489191222f12638c1df03e531be3238651120d2f0e5e1808a98a7189423f8c050c45314604a87e2829b2c2437786f50dca26443928bff0c66175c085814d07ea0fb42d84c3b855204142374c1b907e0a7447f4bed8096040a5f5c1bb0ee505d6162817504b20cf20e9c1c103a600525f4c3590a252f7e0e4874892430b544904bc1838606ec0e4873c973f1ffc57c8c1a96b707545d74b518382140a4b3c967175502f64f880bd10112bde57b8c75080d2bde3f382a112152b865708806837320940dc880695bb0bf44224ad185a2074413e488b85720b1c164846b11162cba562c9f116b52ace2c585ec837306e457040bd817a1dca514cc710bd12616176849993e226b456843cf89320f3a4a2c945067d22f60e481bb0029225e17b8406911727c45b9827d004a2d6a42bcba510491eb60dd81c90ed91e6e176827f05da27c4559470f8b521c3a1e7c5930c4d0d8e37786f312961ae414680ef03aa00f40fa423f8b0a082411542198b32189a0b4c0ef173e0cfa09cc4a10c6504a6057890c8037006c057801b18dd035e0b680d1094a2f7c377401b81ae006c47780bb079e17bc47684550bee04a409c8410824f001c11f401b81ae25b400d8bed11d9006e4b680d7107605a43cd8871017628a445182fd0c9a0a7400d8c8702062f0407f40cf818626ca00dc29d0c9a1e6c0b480bb1452228c40e87ff10ae10a4223845311b222ac00d88e9019e23ac50885311309033e65b8c6680370a7432682fd0f5a222c45e85290c1a1d7c3b4894b0dca26444a08baf14960a9c5ff81450b6a18c419c833b03ae030c067855b04360864085812704b2059407d889712ee00f41b1801a8f3702d417689e718da0a121f5c0a9050108fe2a5823e82d30b54094c9f113ce15bc3c840d781ae02ec655812910f60f3c0b484110bde21e42fb8139870604e44a4416988aa17bc43c412981ae32ac15c80bb12da20b45948be105d62124408830702522b145cd841110de11c42498ae30ab205a42fb89d70f3e04e45f4416989461e6c432886b191621e451b842d0f0e1e145eb86eb0e6205940b4817717fe0a9c2658103021607fc027897707d621a2094c79b10ca21ac2148455088e114c645886f10d2128c51b87870f0a1bac3988bff054e2a64083810b03fe080c07389770252314a415c5ef10f5126e16c8bdc81af25b406b80bb079e126c22a85f7070613a613f8949082204e64ed804f0aaa13a409c8102893702ec2358b51093617bc37cc5f312a223da24dc2fd0ca6242c471829d09461be40bc880918a22fac430878715ba25bc4a0851d03aa01bc62c8251039607ca235c2b904fd0f3e05d84470826104441583cf04fe04e424d846b15ed309e215829081af25b406b8bed88aa17dc4eb879f196228ee05d8948923f194c5968bd30dde23745d488de8a5f31ec3fe40d78ca625b42978c550176035c17e8ac517c2247c14e88cd11321eec51d88e1100e329c20384a302f20bac57488250f0e1e144a089970dd61cc419e82a70552094412c825b04a6080c083890501ce10ac459804f137e))) (q (q (ReplayFast.packedGroup 6 0x19c30a809711da05fc32982050572318c16a82eb05da101c412880715d22f4c3c387850536250438f8731108605d419e82530b4e128c219852306ee2e4421185b30196039a04bc067013622cc0e688e1086623343dd889901ca089c20382f7091205343408c53143e0ae41768825100e05c41be88430536033419b8a9b04a6096436e86e10dd229e415382a901da03ac1008107012e1a6a1bec68109120df4140841503922ae41b9437d89121a0450f8c53018202c413d876b03be06d404589370ac2177c1098be703e10536113840701362414102809b05ee22cc47b852d0ca2019c3dd8899039a0ae417582ed104a201c12d857102e2053419e422780ce026c16a8204836702fc551813d022a2f1204dc5f900ce16dc11381cd01ca0cac04d8295194a072c320867b03aa31d435b84070bf601fc2fb888b175e252c3778a810a5e1ffa04dc1cd00ce16dc1c4822701ca0cac04d89d7012a19ec2fd85f7174a0434203837d115222ac32981b286fb0df432988d911ce20ec47480cd0a460ddc54d86df0dc21c2438f85130c5a108a1bec37d09322d4c5e98c28893322e444387a911b620e446e881b0a460aec59d86ef0de6252c37289910e0e2ebc52582a70b6a18cc31881d7018a080c250851106cb2bbc1b2838a86fb236441d881d0d4e1bbc4c28b9e821b0b545f084090c49026e0e680670b6e043416b84070136251216bc53717d62f82086c0670b6e191c11381cd12e2101c08688a911562ba40bf878712822e9440a82bb04b60cf20d9c07f16a620ca086c5b70c8e0e2419589d300fe0b5c28581b3021a2f4c1be88da821b05fc195807f185204345a982b9151a1ff21bec3f102fe2f4c15e8a811172221c3d48839095e1bbc37b85a909422644398837d0c62248c380870e83670cac03f88d910761a9c3778a810ffe06cc24c42d78c8e0b5c25582eb0386288c4cf828501821d644c4875693a72e9430284ab85ae12ac29682bb0ae2096c6438b7511d125c62db838906560b545b98537151a31d42fd899f039201fc6368c1717be1cf439484a307e20b1425745b7995616da2d4c52d07e210e454082bd0dde1bcc257894b0dca264438384a1175e292c1538631071603140d685a906c925be2b082b4928b237c4758bd3151e2012445ccb310751d3e5f28ae88d6f0bb435946478ca619444754227844e019a2dbc44d0df115fe2fd8840895731f440e42278c2a17ec3cd409b8bf600ca033c57f044e22cc04d884300ce0bf40e6829b12161adc32387bd0f7622640e584ab0dde1bcc4a589910e0e18cc3188c95051a10a4220823b11da180c47f85b315da14442868aef120a0e2c2a38aba8957073459d833b11da05c44038441135d019e113809b10860bf40e6829b121615fc35b8647116623840e58067104a1a9c377833b02e22ff44034067839a233417e86b7053603340e584330c8e1eec4b88a9b09561b6c370894b0dba1b9c38f86ef0f02108419d83390c620ddc0b8817b04b6094c403806715461d3c2038acb0b6d026e113890b0afe1adc303809a8e5b0304058876a8d6f0afc35b409b8afe089c396862b0c0a23fc4858647039a039419581cb0502030405880bf0ed6201c0ef81711786151c4828ba90dde0cf4128825b104a2b4404d472d8c0e0bdc20382f10afe089c0e680e50656072c5688281018202c43b581df14062f0c0da80df0a8e082c035805104f207c235bc2c71765162606080b10e1a1daa2bfc227060b1e7c4854205933e297204dc1c305020304058876b03be07c40da8051040a01ac192809b1405089e2fc8227039a238c2fb8901065617ec5b388b50866211417e824186ee03344f6828e844f0c140e682270482101c59785fb0bf20cac03f82f701ca15fc59d8b3d0dde128c4a5883916b632922bfc32b00fe0bdc32388d910762a6c4a581cb0dde2c1439687fe848317e419585fb00fe152c323862b071209040bf82950396222c34982810146140c2b385e103f600f407786b70d72254c3798617167611e46474241865601fc32380e511b220ec17e80cd194a15fc0ea82410ddd15fe0e58b7304fa20741698b9e8a031624280438f818202c43c8438993a622ac4e9842f1151089e3238305039a0cac2fd8389080e3224226854b0bf601fc0728ca51962072c0ea8039050217dc2fc80c1016202fc281850504fa10341ad82ef044e06bc07b8051011a13b424e896f106620fc4208c9f10710e2619585fb00fe03946528cb103962dcc0ea82810bee26c42fc80a3017e0e2442088b111be201417e8433019a05c44db82928713191c1958389107e311c4b1857f10060bf4066817112890e26323838905fa2bb43c3899705190e262d686471066203441c87ed04b610cc0b88389068100ce195807e805b00cc016838e860b17e4182446b9322252c5c18a4a860b0c1445a88f9039a0cac47185fb108a2d9c3cd80cd18d623bc59382b908d6313e4f88c4e98d7113452f85f718de241c4c48900983f2b9460f8826989f267c0608772860b17cc2fc888b11b6073418288e7094618ac1958c6b169e313c59e4c6b91b6073418288e7094622b40728cc910022a34169840705ee2cf404a85f718d5332625184330c8e2efc302872b11e629b4148430591b6191c315832b089a297c2fb88f511e617ec41e8b4f189e0c12663c3b71881) (ReplayFast.packedGroup 6 0x1854315832b02b6019c1da848901f2015441285850c461a5409982bd080e08241368c22826703140e681e310860bf42578067091223b414d862b0656056c1da8055104a1614311869516761bbc372858504da070c115823f03fa32d202ac0c5039a078c421829b05fa12bc033848911da194c24b8af90c2a03e4238815b058a326c37786f112961b1402a81330262028c0828283178a24f40504055818a078c42181cd05360bf4257848911da194c03c861501f2326c377894b09f223fc466889900a60154146828f03b2075c5354067895e056c0628067039a078c421829b05fa0984476865300f2238422186270c4a18ac19586950bc217746028bdd104a1044051817f147202c440382c519362f1437886c50dde26443198363093a13245538105025d0986257815b00ce0314313844b03c618ac195856d135e201c16282bd104a101c2c28599145a12ac08d8007037e081c386832700da09841eb456d895e056c03380c50c4a190462989050896078c42182fd039a0a6c4d7880702e20cec37789910d4e330427cc60311c1056e15c80c503c6210c17e81cd053612bc16a840702b60ed4244861f11da194c59d86ef0dca2644153863103fa16942b2415b818a078c42184af05aa101c15c82fd039a0a6c3de806702b623b46618b3b11c21bbc2218411198e252c372827b175e126615381d518ed056e0e680c5095e0bb43de806701ca0cac22584990c82194448284f907fa272c05880c109d6285c0ad8089134a1daa24cc067089603140f18843095e0b5420382ed100e0ae417e81cd05361ef458286ef12961b945d78a9b054e075447081fd182a331c13d81b484b3187c1bf41e3818a081403380c5095e078c12c82b905da201c2bd85870a8a273212cc4890896246a0f2c105093a2a9a0f1c0c5095e078c65f880683c7031447b81e3018a12bc42b85a7018a23b40e68171058a079412c4391885e25ea12cc653095e03143de8067039a081442f85530c0e238421784a30b462f5c1288471093206ec66341e5818a019c22188e1094610a416285c90ca607340b884af119a22641c2820510be0b542d18553080e094412c8ae909322f5c3c2878304f611c423b84730e62134c20a83f907221c4c0f286fd11fe15b410185b30d5d169e25780c50c560cac34a85a7104a0bac31286110769169e06282c5040a15ee06288ed120a12bc2bd81cd02e21cec2d1c653095e031442f82d5067a259420341e3818a12bc03384890896168c48284f90d020ff462989cb09d6056c06287bd00ce09ec0f145a3895e07340b880c50af6081416a84071356169a2bdc25b10ad14de16a86268a5b01f41298042895f12bc57e80668a23112c2a289cd123615ec4da44af818a0c12255c7bd198d126614081f3018202c40ef876a818b17e403380c509322e2422885fb039a039407489f1133e28e413e8c6d17322f0460b8bdf058a330a03cc0cd085e01e224cc067018a27c44cf822704fa072450343d18be61dca1d9c5a313d608821c4c3b7081e0d9c45d40e7802a06fc41140c58bf2019c0e680e501d20e2415c82d505da101c06280e7195a11444eb85f7123d03160e680c507120bb457c82d5080e0bac2fd806701ca03a415c88d910762074228833713ae096c4a24389818a0ae403381cd01ca03a41c488ef0bf6211466185f911c50e262fc8067044e019c2fd81cd01ca03a415c83b30be60e221d9c0c5187d0e263158b4f15ba236a1bec5f3118103162db806708ae03141b5815d04f6104a113c1cb02b903160e6806712b631bc0628227080e0bdc1be838916962c14377894b0bf617e44208a9b11bd0e261be8227080e0734033895b018a31bc1c4882705d2202458286ef13222b942fb89008713019c22b81cd0bee26bc1c48b0519150e26377899115ca17cc479437d844e019c22b832b042e26bc177422785a6302c16882b9039a05c4113892106cb17cc40f422780ce256c64e81cd00ce256c0628c6f04b60d0437789910bf617e42fb82270f36211435388e2844f18ac2f98b4f15da23ca062c067039a0394074409b98a6241204bc40d1329019e04d8205039a026c1d988ed00ce025c16a885f05da101c40380c506fa180c47f8af1044d031604d806705da201c175882505aa101c42f82b9039a22cc1d988ed0872194c0bf8097119a1eec44c88f70712326c37786f30dea1bdc38387250e622fec4f086071086264432986310c66252c21c86d3175e292c29185b50a2216cc0eb80c506c90ece033809701361ef40e680e507661224220840f07a22c1c45f860709622a9c06e883087a3025c03383b3088212242078b6f07a2189a1d9c067013612643288905185e026c24c8651120a19040e6806705da025c072862b065612242208c1516de103c5b5827b07660fec1e880f7142e01b413a81fb175a17a224cc09b00ce0bb440382d5080e217c04b87bd039a0e2454086ef0882181c23588428713025c04d81cd06fb0a6c303884281cf0bdc3a740978136081403380970136039c3288227985e2412073c1cd0136019c176880702e20ae41be8227080e0bdc04b88e106761bbc4c886a7185e039a1bec227080e019c04b809b039a0a6c42181cb0c0a2e9465f88ff104a201c0b88b79120a053612d89aa81cf210c48286051981025e04d88f71166073447087bb1132)) (q (ReplayFast.packedGroup 6 0x1f3c280c223105a01fc5a944f982e60334266c97d072112966268873094a3042264c02101fd129605d85f5134e006a24fc5750596185a24cc055085217c43ef86031102264c53181c10ef911962518422876717bc02a4365933e1eb21b0c6eb132e1264146435989022db2184c179058a0d0211cc309054e08e43184357860621ba1a4c873065f17c443c43278882103a190c0b118c902a606980a901f50c16244840e854b107c20e80d115d50a4e5158622851712a42fb8874844717e443742218a8e2aca10fc055104a19fc40841ef83de09f207fc34901fd00de01b8c7e843b17bc3b9413d910a238409e87e48437072c2a381fa84030ddc294851683eb0bcc1cb40a7819a029a0f7c99f1781010e2da80428367070c14040a785e626ca021c043174a1804053413d885e23b2053c0430bfe029c4858569108623840e181b917fa201c0b8894d05e20bcc20382d10b122aba08dc553038e0dac56d40a78086242c3cf807d8386162c62440438c02010a02cc8bf0a01010e2da811b00b22094403807d058a04f447686e30dea1c9437986b90de21b543778a6d1296198c12d8171108623342ff88e1019a10bc1818337124a2ab405180a7080e0b5414181b7039623dc2b889e10766088c0fe80530562010c1788292827f0bec147413d84b619ac244862505aa210c20385ff025b0b64470409b85162e0203ec9050cd205f4403809b098e210c46680e5025a0b542ff813f080e238409e838500f905f65f9885280fb10bc066817105b20bcc129828f0dc229e418180ed014e01f40a9c4a5020e054a09ec669027a124c24083b5180a28bc2dd8a52827f072c40c8b8d076904b62638669100e05c442188990f76039428e85470a7a154c47b88ff116610e42ff88e1019a2f6c1bb81d902fa04f42388481076a30142ac85bb0c460b5420382d905e6094435385e90e0a1cac1f484cd07160d8424f409b920a19a442188990f76185431588ed013604fc49b84890bfe301447084b308de041409681ab85aa101a096c171058a0b64179828f0db6252c36286e70dde0a9419d8201043619940968789014e2f5208dc62b015e046a0d3c5750dc625541ca416d888a236208dc90b02361e7a095c1ef0501046e02c8825100e242c0e5811b0ace15d462489048237209416281711086226446687bb0236196412d83410dde1bc44a589530c2e04fc14782f905f62bf4459812b086628d2095c171058a0d0437986b90de21b54377894b155a03ac642803f014a04ac35680010356088a08dc1cb104a0b140b88843119a24142a3811b0cb611e430b877912821a9461b834102da0be412881a70bfe17f447088ff019a0c0c07680a7007a07d40ea8bdb00f9069e21c8afd1165046e482862b11da19d428888b30396151c5c689b5108604fc3de85fd11fe17fc281850511c222fc2198377096611bc082811b080e0bcc15489591535046e259811b034e24cc190863e834f0f9c2e085db00f613c404481f502f707545af416b86b20d5c43f821f112501663008058827b117c1d640598b6a016207cc4971605016602c8615024a0cac072882501f205ac0bd82b90576101c05f81b319421e8409e81a682f705ac476817f024a185407c884316060bb43348627120a159c371825b0de21b541108407066e28d20b5c1250c2a03e43358b0280b316d402c88251086242c32d817f098e03940b5840705e60b1c32d817f0bb905ae05f82c7024a0cac1698aa3178a072c27c8115014223dc17888cb0af20cec23885a280b316d402c41118a960d9202cc059104a23b410e890b060a122c3cf890b080e210c32081650ad2272c459832f027e0b1c0bd816b09922a6c21986db0dc217f4373871f11fe0a9c1548377040607fc082842308ce0442182c48b0609087642188ed027e242c41282c7091601640bd816b064e101c179828f0db6252c37389530dde0a9c1548339122a080c0ff821d020a185c23285f311ee04460e58547171a2254088432791da122c02c830582ca06ce16981b280b317d4193882500b2242c2b488ed0b320b1c182840710860bcc245813f0ad2072c5c68505051e22fc36d84b30dce30ea2e1c71f17990c9e2e18407064e16d42ef45e183aa32922efc84305e6177609f89b28b8717d402c45b58c5602ba110c2d3154606dc5e28221022a27ca159c54703ed04fe0668a3480b318ac476848b0f7a0b4c05f8aa300b22f14190813d822a04f204fc2b30c0e027a09ec13f010e04f22d4cab1156e15f441145a7992e201a0dcc2c9058e0afc0dc8406871b1c141c645a392aa185a1ffc3ff14a916662a3879e8af72a74573857d11e915b62f888008ad319544d04293846e0a4a264c5ff11c6195447044ab85da1fd2247c56904f9026e04d88ec84930bcc422407d80fa010a105c5630492170a04fc09f0139062645c84c8822322643dd88cd145a0f044bb405985a60acc08882b11716049447687bd0956082c1078013031201ec24780588993221c3d4897680670a8414d8033108512ae26484ab015e13e6448880689930b4c40585f5100d12ae14180af15c10f5e4d687ea86c706ec141432799260b1c52142618016000c3b641e38be201520adc7fb045a0b545f08c3513ce27c405c87d3013a0364090413398b20152033c0c503c6210c17e81cd053601e202ac0c5095e) (ReplayFast.packedGroup 6 0x17c43d981b1007200d417e86310b4a083c00b8aed03960acc3dc420f8a762cca0d8c07300e21e5c0d882a30c02083c19287fa841f1e5c2fd87bd035a1e5c2fd87bd041321540df420789260efa0d8c79700e201a403987990bf61ef40d881ac837f17c43d941b18f7a31d42f881cb0f6506b62f787c082d3093c2e3411585ca2c5a084c2cf0cfe1892014c35106aa09dc1f14021888e104200bc115002e06b448082d5004221d40b48109183623fc41f82090c4a190401488e9037e19ac340890311fa0bf4623833903c61bcc479898313320c443f083cb0c1900a600b81ad12020b540108875005205e454688028053005c0d68901041214dc08488ff0052164c62d4029835a240400b82090a6e092c0848169114e00a405f81b1100500a629b82d50c4a0a0c2088a6f16f600a4569859d06e619a42218608836306b44808017041214dc12582d50c4a190408a8169107e0424010887518360304058875703620ac4178833b0dde252c14681bb147d06c608488ff01761f8406080b10eae06b44808017041214dc10381b1041e161c62d420f904206b44808017041214dc08488ff004221d447e859d14b614744fb8ac68413005c0d6890105aa12042498497114e082406080b11922083c3ab424b835a240408488ff0b02316a104c017035a240416a8283021218b208ac017035a240416a802110ea04542408493092e229c40182c51042082464880b115a5045600b81ad120214dc1258803017e183c40981c9002e06b448082d50496200c17a80bf0c1e2edc08a8610849706b44808017004221d408488ff058a20845fa8c5a837f005c0d6890105aa06fa0d6c6370213008443a860b0495005e0108875002e092a022c6690c41005e42d801711d2008443a8169107e17bc480829d091217c4479810913321f8402281ad0c1a0c46188844b158e30bc47e4311891225b447e891b158d076e05d8410835b1da44a0875f1296008443a8169107e17bc480829d05e60e5c54088dd1006110451c41098c82197c59c88fc802f008443a866102d220fc42d85ef12020a7417988c511261ed40ed82bd165a1bbc4a586e5051e0a3406181d50be20a9c15488f303fa06b40828109021627a41888c8d05d6208410181b50eae005c1b880c11272265453783c1114d076e2f7880312020bb40ed42f59202200c17682f480430084323890280430c4c01088fd03b60b7441082e112020b7c40182cd10b605a441f83070ca223a426489bb19790e4e01484fd07263082328c1db05c224042f788ff0d16113430985f30a9623ca323c1db05c224042fa86368627076c17089010bde258c47f402183b60b8448086370d121544309845100410c46600899f191a191a09bcbe118ea0c4c09b896f062106fe4cf81bf15be191e328828485eb0bd4401415b8392263204fc15b013d05a60b4864712020b840ed465181821d5a0b4c60102d202c432841698bf623fc43a89030c9a194405180c1017e02ec3ab88030fc205c40dd81df02d22bf462d41698fc20a84457808b087a147453d8a7701861da414c89410d4a0bc40b446518bf623fc4a88c5a8c8f17ec31bc5ef11fd18b647f81cb18b5076e13e827f004a267c0ed461183761d5a0edc9f10ead0206179829d1282265c375806f06760a3415381450466020436781da8c1f1adc48041bf839e06fc3ab42f5953e2b7c17a86c30ead139e3af860c879724040228c5a849723fc062c055015d011621d8435087a23a446e8449115d00862e4860b0c1e02bc2fa85fb12c6031441f846504e6139c4748045004211542e4860b018a1844232404584e606bc0fc81e7149a092c62583528043001c00e8021008a1c8c0f38415049a0f2c2f544e79726139a308c2730fc20254028807901122a422eec1bb0d6515262328878899311e432b849e87970f2c201443f9842104c00284c886670cac2fb85dd087e1a246228bb50d7a15242fc83328a930cac22a85f50a9217dc20c84a3197a0e0c3c2871f0126309c45840938bee11542fd80928bbf25ac31b45dd93b6115451d449989321f822dbc0b11291168e2f8881e8b33096c32f860d0ec2175a2c4c5f110e515e61df8013001200441ad840e8ad3010c47285f912190a2e145886e8ab316b439b85d08a23152c2ac85f50bee16dc288455986d627344fb85810642168420b451190d221f4438846510ea12a4111446b860e11aa232c5110bf211922a7c5510a871154309446590de153c43488770aa2184c2148543094a17ec2fb87cf012a02bc4168875019a0ddc2268871094611943908a6d132e1cac525884918a22f843f8887b0c8a2efa2a7c8770aa230c22a1c51110ee150c434854f0c26150c22888688a87150c2ac85f50bf6006c03f87ce8ab317ec2a18871014620b425287cf087217e443780cd017e1fc418186b514da17dc0578b4310e9150e43b844d14bd14465da88770cde006c3e785fb0a2230cc35e86410a861404424454385a215642a180c10d8515661688ade8a870b444cf875c8a233114408851105961fc415c89f1135a2c443ae4511976a21dc337801b0f9e17ec416807f188a284c5da88770cde006c3e785110d7a3114320854318a21fc44a880a30ab21de42fc86a506ad156605f80c101621fc43ae847914322d4228bc27d064209fa288c8490bf6190435e8c33094a))))) (q (q (q (ReplayFast.packedGroup 6 0x73c072823512560c1c166885c839f210446f87e30396329453381d5066a2172084c9e70029039e42e8109039e09f44cf81d301ce085c2cd410990ba21dc10e810910aa23d2084c1d1021108762b083bd133e2a3464841cf843a001c0028beb0506074c0e7859a846b241419987e2843b03045f041098212320a103c5f111e907462498481166100a62f789048007000c01441bf800611aa0d6c00312ad062e0018c1882a3000c663412f80061e9a090c0030315043e0018c40813b000c1f3409980060d6a042c003077101ee001883080ef000c18b406980060f9202ec0030485010e00182668077000c03d403980060172015c5ef120d006e0f082f4801b000c195800b0eda18ac00d83af07720eec034400b80060ebc1dc83bb01ca00ec3b98039005628b4005800d013a0742015c0390c1600aa01cc2a1007100ee2f78039837e1daa015c05500861d12006c74500ee03940058745014600ac00682a3007200ea006c00b035a00343c8407780060ebc1dc83bb0f4e125c01c8a6505aa32441418ad3125201d418f8121186900e600182a30776234c330807701ca002c10386010ed21d8c4a08c128057000c37683bb0ed21a9404e830511a619840bf84710ece1cc426789410e8a087419d815100560d0411a84d5010a1ab436080770d8e04bc075809908ce00e4087430580061d1401d87a70546180405181ad017e17fc3b187910e920c0c3ac421d80060ae41dd88d300ee0b1439e86010bfe1d8c569875901460c0a04ec60b0c9a087404e832708e20c12193c0030c561da435289410ebe253c19583af06b60ee41dd8cc70f4e028c05f874902e22c1416280eb14ca1cf429b849b17ea16a4193844b0e8e1d643948a93019a0c443b1430580060ae43b387310ed21a941dd835d11a601dc0bf84cf07220b1424e87590e7a2b4c051840916190276001821d0c9a1d9c398876912820eec04e83050f4e234c0bf8b3b07220bf43ac86070ec50c1600186c712820ebc1dc83bb014602fc3a48171160a04bc19d8a65020a0bc461a409d800619343528941075e0ee41dd84710f4e028c05f874902e22c1419d80eb14ca0bc417e80c3013a1d8a103c00305420eec0e887450076234c006c66100190746326800c835b000c2638745075e0ee41dd8a65015e28b42f787730cd6234c038c2d50c4901a6263844f11a615e201dc003109a0ebc1dc83bb00e61d7462087a70852028c05f874902e217d401c8a2c801b00343064039854218042ff87630eb207d406689b6806f1cd406186490e662ea201ac2e106a90036001851d06b617c45ca87468017000c1ad8429060a2222001c00d0006002c01a81ad0e8900d600680030016142c01a85550e52074410380370f2212a42fc8758806b0034001800b006e1e4410381ad0e8a00d428581d100e201a401c8405007617e43ac84a90e5211441cf41d18496142a01bc50b089a142c01b800d0006002c0e8850b001a000c0058be30a961d1c37c83d08a1700dc3de41698a1605a2105c50b0415005e38880168a37142c57d416b8a1605aa27ec50b18f51126285852e888f32dc00b41278a16049a1f1c9a3002d0f2e29c80168793298c00b41e183c2005a1dfc5bf002d0e762dc8016870717f400b43818c06005a196c53d002d0c9629d80168627150400b43118c0a005a184c50b0d2d079e28581e685eb146c00b42e58a16245a159c5bd002d0ac6285838284ef142c2e342618a16155a127c50b0701092e2fb8016841f142c304420780721ee2038c071007200dc3de8069007600d410387a30aaa1144504420780e2081c3d580370f7a0034001800b0f2200e42fa87b9006e1ef43e284a90bee1eda103c0370bf21ef2038c0370f7a17e401b87bd001a000c005807103a31d740dfc0550b6a1d12038c0370f7a113424383b100e21a2c2da84c5081e0f242754039806e06b43e2805500721e720d6c0370bea1ef201cc0370f7a154401c8035138100de0d680370c82081c0e88207037e00dc320865f0f7208262be8620840f081c24487ae840f06fc01b800d0006002c330865d0c961e743dc87450afa29ca0dfc1bf0902081a0dfc0370c8206fc3e2864d03a106fe01b8641037e1ee432f81d194d21e720dfc819037d06c61398ad6823307442c140738cda29a201bc20f023201cc104860d085206c405d8036841301a42f787c10be21ecc01d80350a3a08241b5839b073a112c12589ff065a189a125c51d0b0e2752104c5ef0f8217c43d987a30a6214a43dc8cb70f6d06c600682610bde1f042f887b30006002c444888d087a11243d140738bde1f04170806900e60bac0d882790be21ecc01c8035039607c20d8c5f10f6600e401a81cb056504662f787c10be21ecc0d8800d0006002c3b489410412092c3ae811905aa0bac4268793142230bc3dc4119801a002c00185f10f6617bc3e0806900e601c4107820904961d743a28769128206c412788d7162e2c1c31386250f721e4c10885930cd6284412d83bf0f221e6418482b502321d22127c20f0bde1f042f887b3001a000c0058471092e124c24484810e921e441df81790b02188c33487b90f4a0dfc3d1424b801a000c005874505c219b4523862507aa160424083be841f17bc3e085f10f66182c0d88287053e24444e3878c8413083c3ce85ef04121f02107c75f1322) (q (ReplayFast.packedGroup 6 0x250c5a241239172048c189886b07bf14ec1ddc48914d10c4e304818907be0f642448313077613bc0b1816509b217dc15c82eb102e18842b384c11192149412d871b0b9d130624484c109d5136624484eb0cbe232431084c187fa161c1d643bb862612240c483a9074e0e8c032806300c210a4225844f114a1f5c29482a10522197c46485f10c42161c5a24313891206243208b1b0a4a0c4c214844f05220a843eb4123917206241dd81230c8214ec26c8b1b09ba21ac292831382c60a4421a81db0fad0a4629784e682c70a74150831282470eec14888d51172058c43585f70c9a06241d483a707460194031806107ba0f7c17682d51602214424482f70c6a1e1c5ce8941114a112c09180bb0fae0a8458241238246180a0b1c29102c50eee14888d5119a01542a0886b02c70b84312847f09b6058c26242918c560eec25984bb0b06062445c83dd07b60a4445284c10a020ee2297c3dd07b62f1a280c429086a1f5c24481da8983062428e85250a4223242bd809d07fa17b2148c1890a520a4438e849b8e120d82148c189117210c41ee82908313062424d4313906a32043eb41898bc217c41d483a7074601940318061168a062445281cb088e005c46485670bc20f741ef83d90c9214c45b24189862606221e5c0bb00422e6c2608488845b08b43fc41898312183c280886b0c2202ec4c9860283131404435860f0c220ea41d383a300ca018c03087d7031212242f885c683131404435860f08760ebc3958a6d0c1e0ea41d383a300ca018c03083dd07b617c420e8b4503120f2c10a85390a5d18461ee83db0852114c221844b0fae22e435083ae8c1f14044358609919a0154302c5f511a9140628085e184962332280c2e10bc2190428085f68bc30b842f0862507aa14bc17085e10c461604301c5f1118117f631283d508fe142a2fbc4890c49178629d85e1087626743eb45e186562c7429d83dd07be0f644c584710a760cac58e83a9074e0e8c032806300c20f741ef83db0be22d1410a88b9085a2bd22e3c91b16891566321855880b30ec402c41a7858e069a182c44b060916fe33189e08b7b151c56a44c7898e1a4a2dcc4c70d1d16d626386908347131c0d141a5898e069222fc4c708bd13ce26386948807131c2014405898e1012260c4c7098112fe26384be8987131c261413d89e604f2276c4ed027913c6278813c89df13bc09e44eb89d604f227ac4f50279066e0cd813c833f067c09e418d831a04f20c7c18f027912c6258813c88ff11fc09e447d88fa04f2271c4e3027906760ce813c89bf137c09e4441888204f222cc45902791396272813c89c3138409e4401880204f21fec3fd0279136e26d813c897312e409e44bb897604f225ac4b5027912ce259813c896f12dc09e44d989b204f21fdc3fb0279121e243813c891b123409e448b891604f2248c4910279135e26b813c89bb137409e45a98d1a04f22cec6870279113e227813c8913122409e445b88b604f22cdc6810279160e335813c8acb1a2c09e45578cf204f2226c44d0279150633e813c8a7b19c409e453b8d0a04f2225c44b027914e62c089cc8a5f120428543cb8b260f2a285c0130022002437645018c96126e1c188d488d71b241c5445788ae04f21f2c60b07ca04f43208a6d12d21cac3c08b1f162a05fc46a867310d50f9e2f988d087cb2334338868b11aa015443543d18a460d821ddc0af11990ee65c38360875f10ec0bf8661163d0e3e218829086c30f6c1ef8512865b1a94181431f88ca193c2fd8500862f0c1c1b041cf84d20b741a7416d83760a0209ec16d027906160cc8bec82db05b42f788ec82db05b43ee8185001e31b43a6418582da1f740e783eb030a1e420e7c13d039630fa0b6c13d187e092c0e7816d08a222ac1bb80e5052a072c2fd8ca50c8220ec0ea831710e21f6435e8a670a4e101c1838bba862f182c02a85f511e1073e11381cf071e25420e7c5f50bf2236430588f100aa21c412588ab06ee039460784070a9617ec309883b0c821a240e783070a4e17845dd413d827a23b418b80c510e1058e0b18350827b31a43a68c67063e0c5c43887dd11de072c09e832d11a6085445588670a620e2440e86b70ffe2be41ad438985d62c5a1adc2c515150cb618b88710fba072c18f88ef132a16041b5801710ce14941ad413d83960c5c438831f0fba182c477813d065a14742a6845f071226542c0835b86b610344a843898a3a23bc469835b09f6103a1adc8ef0c4e14dc17582ed103a14fc3ff432d8c161f7409e865f054223bc28289f7144a140c1b788ab08be20742c088c30a62096c5cd80bf0ffe2be41628986864f0cb417a431f91d623bc2f88c2f11cd0c5e47782e11976267c3c88c6d13190c16469838885b70e742b242678d062ae2121c2db12e90876229891a829f053c3194037929e16b42928377177a00da0e9c0cd1495026e05d80208127024c22a809b0fc503f62898ac90e7d026e2fc88df019a15fa049c0c30bf2237c195824b015e17ec42080cd0fc62f3c402809b0a862f8c62280930d79026e2aa8a3a81271064158809b012617ec3f180cd1081026e25184190c82030c4588377085603f44a789910c66073c2fd88f50136210207ec72b177e25743f1816508aa02ec07e41cf8bf6182c0e781d1818a21da0e7c8410c82182c195882f0d7a) (ReplayFast.packedGroup 6 0xefe3f38c4d11f108ce216860d083a143c1ba81d50a3a17c42f783c108ee0f1c1e18535046614c405982ed0fce23e405b8950873b0bb448340b3816624ac3f140b385ea0efc1ce8a85016512b62c38626816717c447c87df13f627c44cf80bb14de02cc04c423383aa1474287837505ea1694152837b04661bec2e984ab8e8614ca24dc64b171d020e5eb80830995123e32584a318e508b63e3844f190107d611684ac831708b439341298cae2af2086c9f517ea13cc244409782521fa404b81f50316243c5d284ab021a20a4405848f11f630bc1888909015e181c48688e50a4a10d429f4005800a003c0588151082a112c1b941f583ea0f8e0c5890e83eb07d443e40978316025a07cc44d0821025e48781290fd207d461c887d012e190442380f9021a0bb430e861b10c6202c1798a810dde1bcc4a5898307c623ec247c0af0d7d0f8e42381290fd22a6c47280970c82072c00b8215116e17e448683058a5229da0fac2e101f1025e04b80f903160b84487418b815e2ad207cc99f091d025e057890d156a243c07c88c70be223ec0e58097050103e643e80f9015e2ad448786250c4228e440583e310c6243442381290822028c13d81f50cbe242459c857d075a198418283fd09d613d425a81a100da062a0fac7e902e20bcc14f8a810dde1bcc4a586b9130607d414688e503aa126c077860d007a277a24dc883042a24ba1f1c10d156a243a086c2d512e631d207cc0af121a03e4086886281f304a43f4884707c6110447280cd085202bc486829f05e607d4370894b14f21bbc2f7890f01f2202c0b88a8105b203b432f8251007a242410d892e87c710a442381290fd202bc486829f0cc205fc086886305e6126c37786f31296260c0fa828d0c1a23940ea85f10a3a110c47d88b7039614a41f1808a821b17bc086890e89370bcc609833b10160afc07c890e82532a94094446b8912188222bc5ad129e1c5c5d4874b0a3110ae2428b0287cf0c6406d829887cb123431043dd858a29fa1edc5ad16c62bb21ecc55508ae184a1e8c5bf048a0cf21e5c34f06a2063c01c43b985d6188a123c22f0456021c0ac8246875f03dc1aa43a9831e067c01d40438b0617da001c2cd00060d3c3d08042848f091c01d43a788fe123403243a388fa246a1bec52514b50596170828481031a640b24021804202021b0c0210a59052e010814a8627008463041838042060a185c02106150a460108976845b008434e422780421bf2104c0210d3d062601086ac82cb00843514163804229aa0a6c53b05210246170827c80cb2b8c008801300120032031c1cb13b901862d782550ba9008e0e583ea80430244466814d00420ea41d383a300ca018c03083dd07b6008c45280af049617e425788b910d610ac5c384a907a223245a286890529008e04888cd0042234401187d706fa02ec4e8402381222334125814d004622e42178091119a11441ee83db02c620d406684230e3a0f9438481650a3a0d820b1c0910bf62332011c0910045053601088d1029a17bc01088cd0aca14f40b141658c2623320b1c86b095e23520abc3fb090e13aa0a6c02111a205340a085ef11990536460802107cd050622689bc8247072c1e44091804217bc468406789de0244275402182820084244812310d600840338157096e235432684b10972053458d88c902ca0624207816307960d7c3eb8209114a14a4113420984120c12113c3db07b229dc21e846a82af00840a68b1b119205940918067031213bc275809107fa093c21381571472104405d81a082cb00842208066829b019c0b2802100ce1224220815113e2048c43583a900c2019403183a3074e06240108067088228e45808489082202ec3eb817105d60b5440b814d10a1048e0c4822d1192089c03385f9119a192418983dd02462c3a148c48d0c5108b6010853b05c22fcc2fe422780ce05962ff88d4804300844358cbb05c205944cf86ec82cb008443582e102b500860a086610041050603380238bf22332010c06700420a74303883480430084113822d0ece1cc458f83af02ca05e43eb87f905da02d454f814113e20a1401186ec845b089c010818900ce0ea41d383a300ca018c030860d0be214a45a282151149089e010818907520e9c1d1806500c601842388b470e5e260c24984810c1a17c4285851d0a522d1429c88a48043019c1d483a707460194031806107ba0f64214843b0fae285405d860702c62c04010883517c205e4238885109a225e460941238312126c3c14067917206240918067044e232411688cd0aaa2294254860480cf22e409182910fae10bc297872b044e232411688cd07ba0f642fa88d500ce193c43584cb0cfe11c45344291844e232411688cd024622e40c485f511aa019c254886b13f22292113c22d119a154411688cd0cf6089c2148612844f22e40c4822706c21cfc38f83dd07b61072113c22d119a06241d483a707460194031806105222324293851f114a089c5a24291845a23340c482911182148c4ec88a4852308b44668123117202bc4a1806710d508b60c483a9074e0e8c032806300c208b428e85290a4a148445288c914422d12116c123077221ac33088b9085a14bc148872b05422c7c3eb817904590ee645c8123085a06241ee83db07720c4e0c48525119206241d483a70746019403180610a42))) (q (ReplayFast.packedGroup 6 0xc0888091098e01e45a483d680f301e44068829000607dc0888641104e036423c81730426206c21780cd0946133203cc5fb1049000e093882303ee209c08880d901ca2094109881b01be17ec04a8811101a02bc3228b5300f2101c1788002842717e44124127824e205428a8824824f20941c285c90222092c09380ae83ef036c1708cbb03e709fc4cf80c10e7904460888827104a036c0f5c565077505a62c08a948223209406d856502d204443094169889a209206dc0df1021036606c87c88123024441240d9904a036c0b4882501b2152c2aa855100aa2044093856508b6207c2f9882703d312241d641278bf231e206cc82501b217d4414821f0a85036641385f3104a05a440f80d9018a204206cc023004a049c06c873c82d3092c41240df904a015406dc5f510510246337868910520154408400f8b66080c35886eb054d001e00381df03d6003c11940778742110c158404d86ee16b42ef40498a4e0ddc22b838c803f17ac2f6855f02d1001e0f58007001f072c11888f6800f08cc0f580910c02007c0078607036a28041408a6704fa001c109807501be27f2003c60711c2001c00780db03d607c40f9890d06220ef42b085630092280c18c8077068a0d1c262804d011a22cc2f4890504c212a4283840b0279012630380db03e207cc00f80df00d601442a9804881b707ac11b88b301b607dc0f4809083ef08dc45980db00720f9c5e2809081b700e418c80db053207a462f86d111ed036e139826900720a5c024c0db121617cc47b8a330a9a07dc02485030ed614140da83690ac2167a11dc48909e108de18881eb04e62414293803904d22094128860711c20ddc11b831107ce18045e2890d0122242c2ba8558846f077c0f482338e5a0a02118c20505c2317a00fc01f03d721e402a8601121906b63068769128201bc54387ee833b2c8c40441218be23164175881e820f113c0bb8489035a105a07ac10b020e0a42079c6070c02009443788e500aa313462e40d581aa008c49840d581b215bc394404b83be06ec0fb4025804a013c02580f30e9a03540de80f5174d03563a68025009603cc07a80d5035a104a080c453190103ee26284ec804b009400f874d0bde26743a840f1833a113c08140d983761d32012c0d50156009200fc5fb0e9a007c5e2402593fa048407d401f803e22cc02789e2803f181c3a6810101aa2f1422a85fb003e00940908263020203c40ce874d062223841c28601121a12a44828547174d007e08080d5070a1d3400f80f30bf61dac0de8c20804b1d3408180250202036401c80d5070a0c4411885fb0ed607ac0d7423197a21d3408080d5178907ae3b581bd04c104064fe81210096040422784550e9a27f4090804b01f6180448688e1062212a42048bd9016e02ac48281bd140623dc18c830f0be6130c08f890b154e1a0c657404b8e9a07ac0258077053106ae224880a8337066c0c6803a8303147454e8502829719341c18908828b14341c040e788960ff427a40b9832202e43e380cd053e14d43af894b14961fbc01082d501ce1fc429d85f681cf02e43e3829f0a6a1d7c17e86a681730084072819101ce1fc4326829d0a6a1d7c3b4894b0dca26444a08145017205dc5ef40b985fa03943c78c7507d61fbc0068baf13722d3405c823b050a0ae40a5414585fa1e3c0dd89f118ea0ae459187ef028a0c4a0bbc44f09122582073c19105c2279c65d874917be02e40b24021816a008418382fd0bde101c62c887b010b0b34542401b864a298400d8084816b008418384070c1618ac17882fd0c9610b405a85f101ce17240bb84a3133a21543ef829f019a107c53689690e561d7c3c0860d16c2172c2698ac102e620020bbc4f3005e18943118ad90b41039e0738877088e21ca073c4a3059e05dc34180e7133a189c12187e308e213e44024177859e18940e28acf0af504be1928872816b18ac30582870832083a059c57d06b100be16a82e110910086010829f053a00ba041c04f08a6040a017c5ef0be20efc0178873189a1f3a017c2e110aa27c43ef89e701761d1c0e481648043128c216864b00f2126c39587530ebe17bc30685f10a3a28dc3c38785132e1c7c146828f083a075406183750a1e0efc0108083091e11c4059853505da00ba059c1771532134c1bd83f70df612aa017c5f1077e0bd42d280b5079e189c059856707ee174a010c07909361d7c2f785f1077e18ac010818108e211cc29a82ed005e02d63ef80b5133e17740978284830300841d2864b00f2126c3af842d0bde17c451b8787132e0a340ea860d09461e1438f841d06ea143c1df851d05ea0a3c06886eb0efe1cac315860b17ae132c2348387054a0dec11882370e061c04366871507f217242e2855f0ac6060415c82a7035506060828623056a13cc203832b02160602010c64b085a126c3af8a370f0e265c14681d50c1a147425187850e3e1074287837505ea169420c8bf10f0617c4395802109960e1c152837b046e1bfc37d87430a6617341f786af044d0086325807909361d7c21685ef0be228dc3c38997051a183425187850e3e107428783bf051e0344061841917e21d4c31584710466008401787df0176267c14289f1025f0724097402f8c1612b4312885509e500864cb802f0c960ae437582eb05c20b542038021054e204410181ff0521) (q (ReplayFast.packedGroup 6 0x17e422887db0faa0a543ef85231722098e2d282618bd60f340f3c40304d601b404681af835e079a12bc4a50f9d090e18382a6847b11345e541418aca050211bc0cd0b8508ce13780028463124c133421d84ae018c37741f78c1603120a1c6890285026604c850483e720040f98c0883b727c40ed41f3865632ec59481db933e2f7c4c68748837b0b542fb409f85aa027a093c12709a904be250862e824f118c26940fb8496242a06ec441037d009e01380dd004e187407d40dd8c420bac024402789ee187c2c0859314822a3c57187f1024e009c1b58215079201cc10e8a6f10de2474292865d0f9e028c066829f167d009e30f85810b262b8c013840f024e0a044348a8f09ee29042c3861b0ace182c15c802f05aa02ec05880c10f9e1d7414f8505025e0e042ff80dc825f1f3c14f8869050e182c27b886f08be06f4107812e837b0e0c2598bdb08de075452881b5041618fa013c61f0b02164c5718127050213dc52088690ace182c15c840b004e13ec0de802f021e02ec3e7829f01ba17fc4378bdb03aa2f0a06ec28710fa037418b875a837b21a429882b9005e043c1c080bb07061f3c440887d053e192418b8b5482d31e542894127864213fc20a40fb81f6072c28340fb839603ea090c9c3080503ee310840d0501012654787f10be221cc30d861d0c820ae401782d512a2028c05d80b101820c843e7875d16a2141c28e835f08160dac434843d024220b418886010c0e21f44378377024e166c43b80370092077c382803d036a07c41c5823d04f2023c54483e900d60ef407d41278c1630bc27941218c820a7c53b87690d4a0c5c43e89c90bfe0d5a088c1bd0da1041e21c84370fc9036e003884281b30fd42eb40038006036c4084095853e05cc3d2407988f22a5a00dc36d0182104a001c003003601e2048c441082101ce22583a280c7253c493401b8006168c093801b101e024416a80630c4e2c1c0b480730e7220540f986d080c702543e4806302422034001829d08e2122430c817f0221025600d880f05aa04844068003053a02ec04a82830fd60704083817916f611c43d2881508a6264a031c0030b46006c40780d908d604844068003053a018c1f087eb02f2188423881118f4a0dfc40a40d9800603640b485a281b3006c407848100e1018e00180630be20c32031c01b101e0b54311401b800617bc41382a300c6006c451406382220484406800301b217c440f85ef104e0bcc14e86ef12960a3c06186e503b6000c2f8881f0222018a0edc1690b020aa408289e9090201cc0f983c91029044600185ef104e044432086610cbe000c2f8830d08d50446090880d00060a7406c85ef104e1bcc4c185f1103e07dc292860d03b604420fbc81f024f30bc41140838176020a06cc00300f204844068003053a036406f87eb0037125c1768091160e006c088cafd1029025624b809481b3122406c88230b362ce404840d98006044406c8627102a112c2f8881f074605a2088c0030cbe048440682f3053a2c8c54087c9017608da06cc073160e024204ac095102a114c06c800281bf198460940b5807e01040b140738006168c00dc121101a02d43e4801b01be203c0398829060e07dc40d8127082a000c3258121101a0a7c08882330ed2250405f87eb160a215440840738242203406f880f0036000c05a87c9053e044440c80731046204432f82f304661da44a08a8116d21faa10fc58310d9037e54280df05aa209a00dc003117e01e41188829016a1f241c281210006182c12182330eca1c9410f880f05aa12b431387391046159c52780dd0702089400d40dd870a083c524844109622a9c03dc0dd00f5087e05a87c9048608cc3af89910ed20484406830703ee206c1c0821f15da0ae425688228487090c001421f816a1f24090880d060e07dc40d838100060a7c1c286eb0552041410f8aa70ebe1094258864b037d090e32086491672208a119c121101a000c14f8a770a6214a4223882283ef04844068003053e2a6c4a5875f0bde209c0fb88230a62192453b4231816a1f240ed8121101a0e0c2ff881b019a0ddc561821f800614a4090880d053e29dc2f78641104e2ce442a88230cbe204205ac00300f2025604a80bb0829025604a881f0006087c41185310136206c0ed8121101a0d7c1b780b50c4a3264320823100420fc4414866d10220a74119860c8463113c05d8b9a816b000c04d881b0242203405d8231105202d411bc44f082108c605d835f0006087c41185310136206c0ed8411089e0fc432e823104671d9c385838b06ee0e0a118c121101a000c306829d05c2204210fc09b1036044404881f7824220340018b391032166c010882883b707dc001843d0f9210a40ed41f7800610dc244811080c7018c00b41218242036e00180db05c201e2093c441081d048600180791022049c40a80030c0220a432683110c0e14a440d81210f920a8453b875f0ed226444a081f7101e0b5406d4121800602ec090827e84271224225815083ef000c32682a115ca2c1457488230fd612242cd8b0283e707045ae41278006036c093812192a20482093c00301b609ec36881208223209c06fc5ef0005036e4f881f281b302fc4c985a2812b17c400140918b46000a03cc5ef104d000e412800300f219cc06d407983ee000c0488111098e01e45a48ac503ee) (ReplayFast.packedGroup 6 0x2c3b64217857e029a0f7c0bb0ef903e62fa80f9031b024c0f740f981f207dc10b887d031a304210bc0f90c16085c14a8278842f024c13f80f907b203e40498145079609a41aa83a901ee2e820c6c14f0c4a0e9c15e829281f303e4187840681f3182c2a083470aca03e42fd882c81f315042b2887b10fa06cc2ce860b052e1904143818d046a03e405880c10642085c3ae83170f0e2bb4125434780aa0f8a11ac07f04ad085e15f8c1c81f3122c05f80f8800708d40014049842e0122199cc2d0005086610c8002848f091c001407d80fa000a0e7c1cf00050c6656f8002826f085c09b42218442000a189ca2700050c165698002836706cc00142ef8b7a000a08dc11b00050bae568800285d32a0c001423f847e000a171c70d00050b765d2800285af283c00142d193ca000a02bc05700050af62c2800280b7016c001426984d2000a02fc21700bd084610b8210850b165c001422b8456000a117c22f000509b610b82ee842b163c00142078b2a000a0e1c2d1000506061368002828b070c001410985d2000a049c2dd000500a606684350d75005600a8029120e0b54084402b812624140a2802a829728c4001414585ae005600a8093120a0c6401540158126241410388770396052c42e8145002a1d343f14015802a2014300884101262414330829d18261bcc4c186ef0dca0bcc0e58179057a10ec2f780a70c1a241c46f8181055212f40e8c105154d0516049890510ee072c0a5885d002a2014484814510820a0405d87e30c0e0a845e988de828b0bdc04989050cc2005440282bd053a008460988df0dde1bcc4a586e51322260c147828d055218c40618105028a27a4306842908762bfc3f1414b829627c44cf8beb03a104263e181088297024c48282150fc6052c175802a842b024c482844f01761044244802a829721dc00a880502e2217415e8093120a0bbc24482e3108208544848b2502960a1447a414b8912188442e884105e60a8454e8073116210f42ff88df014e09040a5421585e6024c4828015100a05c415082bd0be2193447a8a81014e1bbc46f821501b90b8e171860112110b8e43b8015100a024c48282a110ba193417b8a810de6260c171827b0622081c368830511610b8e049890512a2081a00ac093120a0b8c00a4029812600a2171c5ef07390a160498c82846b0b8c1a6410993e204220e8c8bd0509024e049860b03a1024e049840714ce0b344cf88bc812715fc0578313100a17e446f80930c160c1c11a8333068e0b0c1ab8a9b184a03a40ea8ca518790d5e18385f911be1b6c36f86dd0dce1c243c08243197a07f42b2844d07b2092c2db89bd1162252445e88f5109628fc5f54347920e0c6665d82e1133e2fac45e816486270b7c00aca9f13e226b400a430f96e6000a106c1dd041a06d2114c22900050bd63e380cd0ff9024605d8090831b0bcc51e40e787fa11642cd84890176039c2758b9b031a131212cc45d09a502ce1708a690166188a0f5c2e11976267c3be87ad02c906b608687ce829f0bac0014115822a000a085c06d00ea068a00bc1eb0fca005c3f4810b0fc6053c00181ad05720b843e782d50f9a096c32f85ff0706180429287cb053a01bc37989830c1a17c44408afd0fbd06b60f587e504b206b20a7c25907720bac2c2814f0c49005e0f587e504b2005c3e782e1035b06b450642598b0614ec3f480170f9d036612e80d883d707ac3e7810d015d06b63128265029d042e08587e9002e1f3c0bac4890b3629a2085c48902ea18ac2e480af02161f920bac59b0c41059e15c87690ece2504398834104a20c3a085c10b0fc5053e23f848d140904361d987e7002e18ac18987df185e06b2085c5871419005e02a8a0b0912078c3ef830d0fc6043402a864d06561e2c3e880170ace16042ca85930006019412d846100e61f54298810b06221f2c14e82fd0c1a1664584875f07da0fd44a589910b62053c147410b8c2a043402a864d0b5a2c2c2e882f70eaa1f344c182d504b2183200bc48903c61f7c18687e300aa19343c587d1054a14dc15c82eb05da1f3400187c705ee096c17a87870f06072c4a086eb0e4a005c19e817505520a9c2d6852502ce042c10181ff0baa2c241e28290861b166c59c425980aa182c1b28af6821b015408687e304b20c341ac857d091210dc3ea837f14190c362148055061a10dc2078a1b0fa90c3612c810d0fc601542cd8b391419046608c8002821b043412cca0b00a9043602a84990b92193408687cd05ee2bb43c3894103c61f7c0d6848904b21f2c50883890005096657e830c821b01545068055093214942e4860b0c9a18ac19581ad021a1224001825b05aa096455587cb05fa2c2a12cc4890852246c18641ad80aa282c02a860b0c560cac2798319035a10a421b87d504b2246a18cc62504ca0d620d6c1ad05da1f1a0d6c7e302f2049415c80550c9a0bac16a81cb00061f3412d89ab06220f243e587d5053a14c40d6431383c61fa2187c4710c3a28a2186c60711010bd602a864d0396005c5768c2f0fc50ad62c58002854b122431342a38b3611aa14cc49300890a5e484805508c909e647d805510e509be009800900220d72135c60b0bf202bc02a886e83332d4c20340ab88a21554550804f06ce0e7c20281990dae02ac0c241c7838e000a133c6890aa209cc12585fb1796)))) (q (q (ReplayFast.packedGroup 6 0x48609085e2827702ec0d9412998060c8a08fca33036a1daa03bc0770735042e24a803c820707044fb40fb958200f207ac57b0b22241a078c4850079039e00f88b481c7120c01e40c785a209a453e822881230244496407b896201ec23740b383be2f0a048c0e5110202443038832812310ec0728881085212240488151053e00f4244801f11620e042ff80970c9232ec434817105fa2ea4377833b05721dec3124091885228e2047c487127d010e05880c10eb1007e0ba8005811e166c00f847f0c4a10ac01e8071000a2ce415c8097002602fc021887310b2193415082f7160a1bbc372899105520794589408f8b36007c23f8b39000a005c227809101ce02ca00fc01f000a025c04780650b1a0a8a047c59b0afa11aa021c097002617c405f401f803e15f4021401f8026007c6028a2d05c20532022c2a717fe07fc07a401f803e166c17084890c51007e2e485f115cd00162cd83bb028e0114002859b0026007c60240458be216342c38005018e166c4fd801f89661302002c0c70b36004c00284b309ae2ce4022858d003d011600284d7008900162278004803f28b42f889fa800b166c00f84e11672004c1a4801f07f6031c004859b09c22ce40a38aa70bb618fc0af85f71606001200fc0c70b3603c431f85c101c6007c01d808f09c6066c0aa8ab908de0022047c59b0475007e2cd823b01e2166c31f85c10c020e0c271808f011218842ec801e800b0b54002811e81e303c4071c01310f2038c2c440f1889e031c2cd81af01e2166c063858d001203ec2fb82ad154d03ee300893a81e3166c244844f09e2056454781a081c7031c2cd830d052609e2063c57d028d031614e8cb8800717d400140bf80aa21e205cc0bf007902de2218992815715941ec4015916a12a44714003812e000c22a80130056182c02a80e50022095c49580bb002a02ac17084070c9e03ec0128951108a23e44b383070ae2147c08183db06960fc44ed88b48007115400180970c1601542524003800602ae2b28613017603c414083930825011e009802a8007011c001405f8c16015443484a904d5000e04b860b00aa000c30985f30a9621ca023c6150026000c2634015859a24aa001c013012e005400180470aea0042023c013002a011c62a8394808f092c009801501f21dbc3ba89910e4a2e8c52485f90496009400982b1015622a2001c02508e211e405c8961007a02dc0c98bcf17de061407f80e3113e011c0b0813b00060f4c02f40b988e211e420b80b7007901be122812880c715d41658c2a80971f9c54d88e2807b0314403856d021600f440440438a7611aa01ec03d05c2266c60080b1198900f606288070ada0314403803d0086081c0c84043807a010c17587ee8087018c06288070fe2012c3f6829d0a6a1d7c4a5804305e60a3c05d85ff05e9018e06288070fe2012c3f6829d0a6a1d7c021803d02ae202c05c87fd038e141c175836b081606fc3f7404b807a1fc4062880700de180440580c70a6a1d7c4c882eb0fde2b9403e8804808700f406288070bde0ba4404403d92a200f43f680c5100e1fc406385350ed21a943af804300de1fcc05180bb02861f1c0d481c102fe10ec2f786d101de03ac40487f7185e14a401f8041100a018c0b1403d818a201c3f880c70a6a1da4352804300de254405180bb02861f1c0e0817f087603bc01e86d10096151c30086070355031e0628807054231343e34043827e1fc40ab806f018a201c244830d100a149412d8043101616b406387ed02ba14d43af876513221c9457285d10fde0b54555415d818a201c150822c818f01bc3f880c5100e0a7417e853517521d7a021c0c5100e01bc244830d100a14943f88157028e087c2c180430b0229140de82b900e61fbc3fb85ff0ffa10c430087ed053a0bcc10e8241018d055e06288070c821954330865f101220142448b38828f160c2354143817602c4060800b0ef901be062880703b6050c0ed806f028e201413680c5100e111c2b64147818a201c2f7819c80df0314403856d0fe20314403865f03b60ae40e5810b1012067463a825b0fde0c443f6829d00de251c29a414385aa064209fc8090217031419840c7818a201c32f829d0a6a1da44a0875f12961e3c179806f051e246412f81470305031630580c503e6031c0a085f50396004c2fc824b02ba06aa063c60b018b03143f840a5818e029407540b38216103a009c5c903ee119400981f9015e099c09f4013802617cc12585fb015e004c0a18645016610e41c285c903ee119434485510bf20a54139826111b616942518bc8828717240fb8465027f1a2411e410b876e0dcc1d883fb02ae2b3427a40b38b9207dc23286d908a2050a009c5c903ee11943448bcb089a17240fb846501661a24009829511f102ce05980138b9207dc232824b0d1207e42fa8551179609cc2fd845105ce08c40f38013021613f2059c5c903ee119412586890bf202cc05788e30aa209cc2fd85150946211445a852304c62c82059c5c903ee11940fc87e703f21a2405940d181a204fa0fcc1f90d12153a0fcc60b0b92031423241af966a0a64004401f835e07e2009c01f06a500260098008852f151c5c642938b260f92132c62507aa099413cc47f15c503e632b802a802317d40a2830f002207dc07c8257080e0c7c43e4011812609f2004c0110012) (q (ReplayFast.packedGroup 6 0xb1416a8859014e04ce0ff88da817f17bc05d803311f200345f0885903f220f414e82f301be02fc3778429086e252c4b388ad051e030c4df40bf91f2120424989fb001a02ec0198179000a043c16280bf11ea096c4c381218a4a084205fc493044215f411e862302ce183428e81210bca013c2298bf9013900ce01980bf00aa07e205fc0b90bde04ca019c0b9050204e405f87df006620f419580b9021e04cc13f8b11028e216417985ef11ee17e402388db0cb2096c5388a9a827307240dd8746826723e4151827e817f02e413f82a311f202fc057809e817f0cac05c827f054603940ce8c59017d00a61788028821f004447b85ef021e23e40a783190285043e47c814f0609043608681cb18ad043645a86d118b1041601481f9020100a60e180288203092443040f39216069c48240d58056033e0f2825b05b10316009890b08be007a04fc5ef11ed01be12d806f0dc500860fc86070029006e1668c4e801b0154195813300360a7415081ad001a040465c400d80aa0cac15081ad053a00346408cb8801b015400682a305aa027c244817908e20cac15081ad033610a401080f30946133c39589910be2303204fc05506560a840d680bb0822113c01080f309460c4406a85f1173a3032010c0c500a9006e099801b00420a8c156862705460ab405c84151026263c1b940218042006c09980cf03360154195810d013e1bcc4c18105003e1224467860d03c6024445681ad0862026c46d41058336043404f86f313061bbc4c886e500aa0cac0828429012210dc21681ad109e22a464081bf1065041602a819b02720b14195860d0be2101c2958913119e18c431982a9111e0a9c11c849d020a07f42ad83ab154e06bc1e08064821b053c00640cf8042006c09982dd00aa066c04f86ef0de626444c18be101760434048860d1226233c2f8801f146e05da04fc2c519360ce400f825b0055008617e813300aa008465c4029857e0cca010c2f705e2027c203401b826600a400d800d05720b5444b8055020204340cd8b3b0dde17c44c88a370c0e236a00dc13300aa17c4109802900aa066c41e82fd0042236c221801b0526043c0bc804f001a26fc15c80ce821f20f417e80550c16066c195810d087605fc10a8257021e2cec19f885904a20b140a28163060a08fc0a180650296076c5cb4293855a02e4554425785fa01540cd897e842b0bf402a819b1301084e01480550622078c41e802102ef0e0446d400d93e2267c0a18b59001900a602a801f03c6095c17283110702236c10a819b00aa20f417e80ff021a05c401480a304260ae416a80a710b103fe22580bb009e05dc07f425783c6007c01580550336095c15c82d5029e216412d82f715e60ce41c086ef0de6236c4a58991130618cc30684350836005c52581011079095e15e8212842b0a8c05c821386c6084a0edc2150525043e17b81db04ae0ab408742bf85c6050a05ac0a3028603bc07581a901690af64f88142857706ec63842b7828e0a0a12fc5f11215091e07a85e509ca179a022c307008903d612385c904be11f407a425f8bde097a123c24704bf007c009890b08fa06cc3cf4247803e316201dc25f048e00ea159c07f0f9e1f2c14e87e483f717ac0fd840100a100260048ae28517242c20388e10306191419a426b85c21aaa12bc19b15022cec05c82b905760c4a11dc873046b017c197422384760c9a0e9c0e30821017e2fd84a50bf221bc12b807f105a092c02f887315fa329443481d517b5017e60880af08ca017c2888451088a1134145886880bf11940e9854104460e1402f824a844721a40e985410c82095c25280af04d617ec07482b31059074e0e98869044617ec11a882d04ae02bc23283d90c9e0ace5a982b283a721cc12b80af08ca092c2fc886f09522a4c0de87410bf621244cb882d046a074a159c02f0a2d09b61c880ae834b08f42f44125824a09b20d1c1250345068609281a4821304940d0403d821200f2158c4910079061e0c3803c80af015c01e405b80b600f20cac19500790ab624b803c85470bb401e429985be00f2056c0ad007904d609a803c8227044c01e4117822e00f2149c62b09e50a3631585b884f318ac2da42778c560ca2107c62b041d09d63158276812f18fc04b426f8976025a133c557012d098e29e809684bf0c7404b42478636025a122c315012d090631d8096847b16ec04b423b8566025a118c639012d08b631e8096845319dc04b42218cd2025a10fc66d012d08663338096842f19cc04b42118706025a0ffc5ff012d07e63008096808b0b04022416782ce007a014c29f005104de1678136806f10c401b41f78536085a053c29b014d07ce0b8835a83cf066c4d4405f80be02ba06fc29d01bd079602a856883b7066c582413f828a04fa0e6c547114101a60348246838f0604110417d802605f20e0c27507fd057623f815c81eb13dc07a41b3802629620d7c57d05b506ae0098c0480ff00cc03f4091887a024207cc01301f1067630581cc8337193402a407f905a01fc14f88788327007c01541919166004c45841858966025a002c32b0caa197c33088f9000a23d20c1c7e500261f8a0bac0af0fc9058e249821882bf160c04b415d8a7629a20abc211056d0536179828c828f0b4c01e405980e6112c1b583fd0a8a0e6452b805904dd04fe04982690451) (ReplayFast.packedGroup 6 0xa08fc11f0005040e0818002833306c400141418282000a0cac29700050216042800283270994001418f8512000a05bc0b70005061e0d9800282fb081c001407d80fa000a08cc1190005045608a8002822304440014027804e000a0bbc943000501ce039800282db0734001416794ae000a0b2c9510005058e10d800282b7071c001415985de000a08dc11b0005054e57e800282a32d44001414d917e000a0a5cbf7000504fe6038002827730bc0014137852a000a098cb85000504ae4e280028247215400141219672000a087c2d7000503fe2c0800281f3141400140f18a8a000a074c2850005039e2c9800281cb0dbc00140dd86e2000a069c5030005033e2838002815714240014099856a000a045c5470005020e2c3800280ab072c001404b86d6000a011c54d0005005e00b804b000602ec1928a610396008c0b680988097000c0918003064a29840e5808b03c207bc140401781ca000c1928a61039614141e4808b05020a240f0840d02a100162ba8c2a8007005c00280030be200ca001c0050be2000c00d404381ce22c2019c0550065003e007884480370044090401382861d72007c86112961f9c14f830701ba012a006ccbb05c2267c5cc800d0ec5000e00285f1000a17cc00b80550066020c009800f000a010c2b285f90006092c053851f089a02242fd85b7129207a462780c1003609ec471884505721dcc2038a9306ee0334183874116e21bac0ea8c770485010e041824b002e015401980130106003c2fc8089095200541708cbb133e010c6514089916a0b8465d899f02b61ca2009c0050be6020c00b8055006602ac00b80550066020c2288003001e193c2aa80e90bf2273c2fd801311c61f9c0cc8844810703fc485801700aa00cc1708204806b0a642d3400f800a17cc07c800f032602a2009c2cd003609fa007c0f9005603fc0448017015201542a482e10d06020c009800704e600d41a7800f02b209dc03681a2811300ac044801301ca005c02a826b0a91031e113830a811303fc054408783fe117a034c14504d2024c0e78355048a00ec0348087011204fc2b080c6818b085c10f890a8153242c009890680a7014c098401781f2005c087409d8532027413880390076061c1a8409d85320d3c04e8354802f00142f88016813b065401d4017802e0b8405782048107188c31280f10355005e002823501f2005a027c60b03f20aca00bc10f0296005c09b804f00d602bc041840717c2005c0a58137009e01ac05787e501b60a6c16286e30de61ae4051830303c9020e3f280db0536033a035c615058a05e401580470276060c06d8007053605f40f282d5083210bc0668407066e0bcc1288a9b0dc229e407683030032028c0a98361070a03140358b9b0355013e09b814b058a005c0bc8005009e198c12d80830176000c5f080db1166101c17983d08107052c027825b002e198c0028571026e0b140bc80bb00062f8406d8b77080e0d7c14082f3036e084419e851f09d1013e0158047009e02ec0a6809d02560a045e280a901a60554050404f827600ac09b8017009e114c05d808317362fe40d581c10341053605d8017005604ec0238007194e0b54035858d03562874537406b8c422cd40b183b500d624ec11e814c82c7188424983b50806069209bc137029f0a8c05c827e82970b740a5414d812e07fc25f414b800a03fc008825e80b7196c23c82c90c2d015e117822b00ae016c1848572827b188c5cb88368277086411089048273210c0098840802f005c09b805d85c2099c026803b04ce0d4402e809709b6189209bc00501fe17c4057890a80bb0d441a7818f00b904ce09e85b7011a2f140f841218126081207fc5f30009037e06680d583fe238204dc01102761f9200bc0050be2005c05780da802f08ec08780df003e057c04d801700e20a6c06a81bd080d026e143810f0912113c05d809b01fe10fa06fc61501bd043e00280af18bd00a621980cd00520ccc05186ba807b00f405c830481f317c400240df8022242c0af814f0bed02fe1318674814f005c3f3407182be0ac415186248067017c43c400f80e204dc0e24005800a21cc007803311f1027e11684f0801f003c04f404d833e2dfa007c0a711f200144398011001e02fc14c800301be1f7a007c00f0026004405388f9157e23d400288730bf215941ec88db049622b429383770ab202ba007c0130022029c47c8abf11ea0014439888f0f62095412e80bf05720b3414c885900061f7c06f85f90aca0f6446d824b0bf622b40578527107a10cc321830707b601341f6800f0d95037e00988f501f2132423c81730eee1cc42fc826d11b502fe4f8899f027226343a340a7800a21cc019c2e11976267c09c8747001b03040b24005800a015405788f6800b043c019800d01be1f7c0998005024207ca002cc59029a236c01980df0fbe05c400680bf000a043c16288f5044201c442c80a70295053600681fe8267037c3ef800d086a04ca06fc0bf013602ec0b1800d000a00cc208842908a6113c11281f9107a17bc47c8be110b2037c37786f31296260c0a6860d03aa244c11188ce82c7003414e814b83f220f205fc0bf0912316205fc10f006602fc3ef85ef087623e40068481092627ec0fc883d029608440b1822117e5058e47a82e503e5052e01985ef001a23e40bc8005021e))) (q (q (ReplayFast.packedGroup 6 0x540cd8033054200340158525000a006c30681530121006e00b82dd0ebe264460f4015800600cc16e882a801f000c00b803d001a06b4019802b00aa003c150825b0172008414182b9054617bc5798860801f000c02a80b9000a067443d400d802e000c00d819b006606b4150801500b2024400f85c900aa03a400280430a5218343af87691282003400e8003033600cc0d682a1108a003c17e83dd004302e415b401d82ca02cc0094015800606b4002801b0b9203a400a813b0006005c01982a102fe10ec325889d02ca028c00980b902060b1445a85290c1a29ec5be87690186094c4a086a5193602d41788a031089005600180330c160b7413c80148037000c002813b10f5005600b85c901d202640ad8159028a060408d80e5032a1794201806d04e900362e480e902b20604087811b01ba2f9c0d34005800617bc01940038006009400e8017003600340538003031a054c2fd83df01f6242c45a80910e3200544838055010a059443089ef01621dcc0ef81b503fa0014471837717721d0439f86eb0e3e0a9c44d8420802b003400a401b800617ec00d40158b520052006c00d003b07e4001401b80060a1c2f780da801b01e400685fb000500360018007001a17bc00a802b002e000c0a98123004100560a98055032a052c139808b02c6059405d801d0bd60234028400d8bde0034091828c801b005c2e48177008e001447184a3071e1c74384820103aa052a002c607000701e40068015000602bc4214003802a02bc00b8153001a22cc00d89050a4e1f9400a800504ce0154026804511c20ddc066828100060bc401d8343068a090401c81d5026607c4204808d09e100e65b88016806b11f42374003801a0154140872d018202c400a8267006a025c0c2826f00720d4c1d484db09be08340018578806b005c02a820b023e07741d4851b06a607b4069401b802a00142e48034800b00140068015018a04dc091890a800b003400a8153010a101c07d82c3003604dc03487e51166001401580e9002e00540a9827304c2058c02a828101ee08c41a94045802a07fa00dc00d010a101c161801502a6085c11487e5120a22cc61585750035003603c85ef001a0054022805d002a17bc022808900ae029c0a980f503fe005c292829f11c60ddc0668bdb03aa025417880930b4a05a204ac0cd13da0e5a049c05504ce025c24e826f084600e439081f106a61a944af404d84ce0f2c026803a8113054c02e88b480af00d401540458bde01140f587e6808b17bc0228089002a015c10f8a6908e2025404e4057802e011432e81530c16033c292829f0c1a1d9c2f7808907e21c2c0b582370e621d7c4a58983002a021443080c9032e157402b8173024e248c0c5825880af0a6405680bd0255011600b85ef002a011c01581770fce0a7c0a581d517b607fc47140358452054c02a80e904e6058c01a835301ee0a0201ac22904e6058c01a8345013d00d60a983af0255005603c8045006a00540a081a1121500560918035008a054c48585f9002901160228035001b00344224045802e01142928649006a054c02b80a701220a7c306875f1322068c05480930a76057449a8085026102a60a98085109d015e02280350112015c04980170a4a19242d681eb053e29dc3af87651296253c4c8872514ea2fa40634093802e149432487e7010a0a7c53b88610ebe26440d14057806a011404480a9002e0454238817d012605140a9826900ae02540f540a9806a065a044c1530111011603c803501b2011405481770055036642081771089011601a8044808f054c45a81771161011600b8153005605dc45a87e70a52015404280e9032a052c1398091053e21840ea80bb175e2f6c4a588e30ebe1834320864b088207ec12383b6806b01e400b8035008e054c08386430bde02140a084071166210c3dd88990586068c29387870efe1e0c37589530e4a090c23d801b0aea080c06c8044820f011c0a9802b0b5201540748195029609cc0b180bb03f600740b240bb834a005a01ac0470bde050401a4047808e01e605d8164808f005c0c3864501f611e40238199093e15d40b7404781f6061c023802b032217bc09c8183002e17bc44c87bb02e6041c23c86450c2a054c1278055010a03a40a581d5080e0a2c1838bd7093a01e461280c3031e109a03cc1730c8a11e41838bd705961b6c37086dd0dce1cc43c08243047232a403c4191802e05140498099046608ac184814a830f054c41981530322061c0a98085109e19140d1877f12a613240ccc5ef003506462f78190830f0a640a9812b13e202b45ab40fd802e0ddc07e4015802e0054054416f8eea1c94524414d91c6007c46f40f583fe220204fc27304ce00ec20081990bd603d404f414982de2d02097c18700c30534055402d802e16b409783f1149200b42ea80610aee15ac12e8b2b0522129c0a48baa834f005c0a28159021e02640ca80dd00a209d459b40c7802e16b409783f1149217542bb856b04ba031c59541a5849a09d203bc6a900ed068e621801682170444570810b00961052056c0ad04fd068629d815d027e24d2073c0e707c9019607380ff00c9067e0c2847d09dd0676151828280f7110403d4027804e20b2074c08b0055033e04881070fa9004e0608012811f053400480e9019d004e05880128007023c001405980b2) (ReplayFast.packedGroup 5 0x340788103028602dc47085c90096004c00a817f0022001402a800f00d6036c2b3890b019a016c3b8877907d21a9403b4013802e005400680110012053c00981531216241445981b90aea149c03740158006002400382b28027004c05c800900aa05b4045801b025e038c20a40138012012c078816702150046001800901360044003807f001a00f40b880db05ba242c00281531166004c0ff865911c207dc014840680270044004807d120900260018009000a013a004c015001217bc05340098006005400285ef0026024421a80730032238c0af80e708d603fc0044019800a07fa009c017001a007400980250bde05c400a800502a607fc0fc802b0086053400f83770f7e227442280cd17b610840eb81d90e421a944cb80a501da03ac06880410031009600b852503e5008e052801980320202009c01705ba005400985ef116a00140ff88e306ee03d4006801d02e207e44228029108a040404a4015802e008c2f787e7001a007401282c5000a054c3ea852916fa096c3f1816d06b20052012c02305ba282a011c01d001a0014011802500560154074816d005a08840418b3500c100b600b800d003a10ec01180250bde03a40a982c502f2198444e88b50a5229dc5be876904a2094c3528165028602d415d8844804f00140438410804b0df400b4023828a26c400b800d0cc20b7400e85ef004622d42948a770ed225040bc800506760bc4082402385ba17bc1c2810c803b02e40b2401b8006001407280b902da002404381d2802b0884090400f8096008c055400d800600343e7807f000a07e2006c003001e017c43c800d1055004e0018145009601cc08c808e801b000c00289c900be21e40068192801f000c3e7800f000a07e400b800300be21e40a988690876149432e860d0ece20b411b81ff10dd003e001805f10f20014415800300be21e458c813d001b07e401340058006005c01981ad001a003c00a80050542066c0b882c5005616b4292825b1516296c1a0843d086a079c37786f10dea0bfc180894f13221b143928be90062144c58785d50ba20de41e2856b0e0607d4104846308ce014a002c017000606b4006801500aa00cc43b85250b5a001403f815302ca09f4048886900260ae40ef8607036a21bc0fe84a906ee17bc07e851310f612743a08049005e1bac23582ab03a20192002c017000600cc00688770a4a19240d681530122183400b80030066003443b815310d21d7c00280370c0e21ba002c003002e00540068877000a21ec01986490ece1cc4385875f13221d9439288650a4a06b40a9809110d200b4244860b004e0a94032807b041d00560018017035a)) (q (ReplayFast.packedGroup 4 0x2ab41a08041007e1bcc0c486b9014a0002003c011001a1a9c3778bb08007005c0048153116600140ff88e106ee1854001800b000a002405f8905002a036c02a80e902da037c097818508fa00d400380b901f2102c0cf806702aa0422003c00300120154074890502da04bc0058005030a00d423e80db00220a0c20a80dd000e049408e82af02f6047a003c00300120154074890502da04bc005847d082a03741418005030a00d400380bf0042045c08981350ed613c406981290bb6025a005c0090016003c3f2400b801e002c2178009000a0352005c00b001f0014057400b8006005c004800f116600340088013058a005400280db0016242c03586e30dee08dc06a400b8012036c00788b300260054008800d000a018c074800b01461cb40a8856703fe016c470832d0ef1002e001801700aa002400680150c2a0044009847901e605b400788b300c603a409780050cb6036c00382c511321eec0bf8283024a009c236801901ba07fc4708377019a035c00581a902a2159c02d87710ede1de41f986a70d4a03b417c80230605002e006801100160284070807502c2055a00cc05500120044459806301d203e2007c00d0022004c16280150012006448286e30de2254c264890b009600240068055001e044409f814314dd006600180170012) (ReplayFast.packedGroup 3 0x3c8005015e002c00080a70022002400680051216057c00f81bd00e22414203825b03f207fc09688428003000c00280af000200240028153116607fc21988e080030024002800102e9000e002800902e9000600280af002e004400682c7001200143dd8899002a054c45981ff11c2000c12d86590aea149c00080a30e5a02e40d4817106821bc437986f512a61ae4392847b093e03ac052814901de174423a80cb007e16aa000c0170012054c45980030a4e003432c801104b600140ff88e1002a22643dd82c701b6015406f8bdb043a0a0c0eb800705f60bcc203814702e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465494 : (runProg 6 (evenMask 217) (s2465494,get4 s2465494 0) p2465494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have good : Claims4 f s2465494 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3974,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,Z2057,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u7 Z342 7),Z4080,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u106 Z2361 106),Z3304⟩,⟨⟨(R Z597 u92 92),Z4160,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1563,(R (R Z2588 u113 113) u122 122),Z3645⟩,⟨Z779,Z1814,Z2784,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1098,(R (R Z2194 u41 41) u59 59),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4101,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1413,Z2385,Z3333⟩,⟨(R Z647 u69 69),Z1595,Z2649,Z3724⟩,⟨Z805,Z1870,Z2804,Z3914⟩⟩,⟨⟨⟨Z159,Z4046,Z159,Z159⟩,(R u71 Z1163 71),(R u106 Z2250 106),Z3264⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z4120,(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,Z1508,Z2432,Z3443⟩,⟨Z704,Z1632,(R u84 Z2683 84),Z3792⟩,⟨(R u90 Z899 90),Z1905,Z2841,Z3936⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4063,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1209 84),Z2276,Z3283⟩,⟨⟨Z544,Z4144,Z544,Z544⟩,(R u90 Z1539 90),Z2472,Z3578⟩,⟨(R u71 Z748 71),Z1724,(R u101 Z2736 101),Z3860⟩,⟨(R u84 Z947 84),(R u101 (R u71 Z1988 71) 101),Z2900,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3978,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1058,(R u106 Z2156 106),(R u123 Z3050 123)⟩,⟨⟨(R u71 Z365 71),Z4088,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1346,(R u106 Z2367 106),Z3308⟩,⟨⟨Z605,Z4164,Z605,Z605⟩,Z1568,(R Z2593 u122 122),Z3656⟩,⟨Z788,Z1825,Z2791,Z3889⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1123,Z2223,(R Z3210 u122 122)⟩,⟨⟨(R u90 Z469 90),Z4106,(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R Z1470 u25 25) u61 61),Z2394,Z3351⟩,⟨Z656,Z1605,Z2655,Z3756⟩,⟨Z811,(R u37 Z1880 37),Z2808,Z3923⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4050,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u71 Z1171 71),Z2254,Z3269⟩,⟨⟨Z499,Z4124,Z499,Z499⟩,Z1516,Z2436,Z3465⟩,⟨(R u7 Z713 7),Z1647,Z2687,Z3809⟩,⟨(R u90 (R u84 Z904 84) 90),(R u101 Z1932 101),Z2859,Z3941⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4067,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1219 84),(R (R Z2299 u41 41) u61 61),Z3292⟩,⟨⟨Z568,Z4148,Z568,Z568⟩,(R u90 Z1543 90),Z2481,Z3593⟩,⟨Z762,Z1750,Z2755,Z3864⟩,⟨(R u84 Z997 84),Z2011,Z2909,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1072 u69 69),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u123 Z3086 123)⟩,⟨⟨(R u71 Z369 71),Z4092,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1365 u25 25) u59 59),Z2371,Z3313⟩,⟨Z628,Z1581,Z2613,Z3666⟩,⟨Z795,Z1859,Z2795,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4037,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1129,Z2231,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4110,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,(R (R Z1495 u89 89) u125 125),Z2409,Z3388⟩,⟨Z676,Z1617,Z2664,Z3762⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),Z2815,Z3927⟩⟩,⟨⟨⟨Z189,Z4054,Z189,Z189⟩,Z1182,(R u106 Z2263 106),Z3273⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,(R u90 Z1531 90),Z2459,Z3503⟩,⟨(R u7 Z725 7),(R Z1655 u92 92),(R u84 Z2691 84),Z3825⟩,⟨(R u90 Z908 90),(R u101 Z1937 101),Z2881,Z3946⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4072,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1225 84),Z2329,Z3296⟩,⟨⟨Z573,Z4152,Z573,Z573⟩,Z1553,Z2485,Z3615⟩,⟨Z770,(R u106 Z1758 106),Z2766,Z3874⟩,⟨(R (R u84 Z1017 84) u92 92),Z2028,(R u58 (R u57 Z2948 57) 58),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1077,Z2170,Z3198⟩,⟨⟨(R u1 Z398 1),Z4097,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1388 u89 89) u92 92),Z2375,Z3321⟩,⟨Z635,Z1585,(R Z2619 u59 59),Z3718⟩,⟨Z801,Z1865,Z2799,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4042,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1145 7),Z2241,(R u123 Z3255 123)⟩,⟨⟨(R u90 Z480 90),Z4116,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1500,Z2415,Z3434⟩,⟨Z694,Z1628,Z2676,Z3786⟩,⟨(R u84 Z891 84),(R u101 Z1898 101),Z2833,Z3932⟩⟩,⟨⟨⟨Z288,Z4059,Z288,Z288⟩,Z1196,Z2267,Z3279⟩,⟨⟨Z525,Z4140,Z525,Z525⟩,Z1535,Z2464,Z3572⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1672 1) 37),Z2700,Z3830⟩,⟨Z935,(R u37 (R u7 Z1962 7) 37),Z2886,Z3950⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4076,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1232,Z2345,Z3300⟩,⟨⟨Z587,Z4156,Z587,Z587⟩,Z1558,(R Z2564 u49 49),Z3619⟩,⟨Z774,Z1787,Z2771,Z3879⟩,⟨(R (R u84 Z1021 84) u92 92),Z2034,(R u123 (R u121 Z3028 121) 123),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3975,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1032,Z2059,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u7 Z343 7),Z4083,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u106 Z2362 106),Z3305⟩,⟨⟨(R Z598 u92 92),Z4161,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1564,(R (R Z2589 u113 113) u122 122),Z3651⟩,⟨Z780,Z1817,Z2786,Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4013,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1102,(R Z2195 u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z440,Z4102,Z440,Z440⟩,Z1447,Z2388,Z3338⟩,⟨(R Z651 u69 69),Z1600,Z2650,Z3727⟩,⟨Z806,(R u37 Z1873 37),Z2805,Z3916⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4047,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1165 71),(R u106 Z2251 106),Z3266⟩,⟨⟨Z493,Z4121,Z493,Z493⟩,Z1510,Z2433,Z3446⟩,⟨Z705,Z1634,Z2684,Z3793⟩,⟨(R u90 (R u84 Z901 84) 90),(R u37 Z1907 37),Z2855,Z3937⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4064,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1213 84),(R u37 Z2278 37),Z3284⟩,⟨⟨Z545,Z4145,Z545,Z545⟩,Z1540,Z2474,Z3579⟩,⟨(R u71 Z751 71),Z1725,(R u101 Z2742 101),Z3861⟩,⟨(R u84 Z948 84),(R u101 (R u71 Z1997 71) 101),Z2906,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3979,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1060,(R u106 Z2158 106),Z3052⟩,⟨⟨(R u71 Z366 71),Z4089,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1358,(R u106 Z2368 106),Z3309⟩,⟨⟨Z609,Z4165,Z609,Z609⟩,Z1571,Z2594,Z3658⟩,⟨Z790,Z1839,Z2792,Z3895⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,Z1124,Z2228,Z3211⟩,⟨⟨(R u106 Z470 106),Z4107,(R u106 Z470 106),(R u106 Z470 106)⟩,(R (R Z1472 u25 25) u61 61),Z2401,Z3382⟩,⟨Z670,Z1606,Z2658,Z3758⟩,⟨(R u1 Z814 1),(R u37 (R Z1888 u5 5) 37),Z2810,Z3924⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4051,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1172 71),(R u106 Z2260 106),Z3270⟩,⟨⟨Z500,Z4125,Z500,Z500⟩,Z1520,Z2456,Z3469⟩,⟨(R u7 Z714 7),Z1648,(R u84 Z2688 84),Z3820⟩,⟨(R u90 (R u84 Z905 84) 90),(R u101 Z1933 101),Z2865,Z3943⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4068,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1220 84),(R u101 Z2304 101),Z3293⟩,⟨⟨Z569,Z4149,Z569,Z569⟩,(R u90 Z1544 90),Z2482,Z3596⟩,⟨Z764,(R u106 Z1752 106),Z2757,Z3866⟩,⟨(R u84 Z999 84),Z2022,Z2910,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4004,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1073 u69 69),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u71 Z370 71),Z4093,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1366 u59 59),(R u106 Z2372 106),Z3314⟩,⟨Z629,Z1582,(R (R Z2615 u49 49) u59 59),Z3690⟩,⟨Z796,Z1860,Z2796,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4038,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),Z2232,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z477,Z4111,Z477,Z477⟩,(R (R Z1496 u89 89) u125 125),Z2411,Z3390⟩,⟨Z678,Z1623,(R Z2670 u20 20),Z3763⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),Z2817,Z3928⟩⟩,⟨⟨⟨Z261,Z4055,Z261,Z261⟩,Z1184,(R u106 Z2264 106),Z3274⟩,⟨⟨Z520,Z4129,Z520,Z520⟩,(R u90 Z1532 90),Z2460,Z3506⟩,⟨Z728,(R Z1657 u92 92),(R u84 Z2692 84),Z3826⟩,⟨(R u90 Z910 90),(R u101 Z1938 101),Z2883,Z3947⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4073,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1226 84),Z2333,Z3297⟩,⟨⟨Z574,Z4153,Z574,Z574⟩,Z1554,Z2486,Z3616⟩,⟨Z771,Z1761,Z2767,Z3875⟩,⟨(R (R u84 Z1018 84) u92 92),Z2029,(R u58 (R u57 Z2951 57) 58),Z3966⟩⟩⟩,⟨⟨⟨⟨Z61,Z4009,Z61,Z61⟩,Z1079,Z2177,Z3199⟩,⟨⟨(R u65 Z415 65),Z4098,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1400,Z2379,Z3322⟩,⟨Z641,Z1588,(R Z2643 u113 113),Z3719⟩,⟨Z802,Z1867,Z2801,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4043,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1148 7),Z2242,(R u123 Z3256 123)⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4117,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,Z1502,Z2418,Z3436⟩,⟨Z700,Z1629,(R u84 Z2677 84),Z3787⟩,⟨(R u90 (R u84 Z892 84) 90),(R u101 Z1899 101),Z2834,Z3933⟩⟩,⟨⟨⟨Z290,Z4060,Z290,Z290⟩,Z1197,Z2268,Z3280⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,Z1536,Z2465,Z3574⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1692 65) 101),(R u37 Z2716 37),Z3832⟩,⟨(R Z940 u20 20),(R u37 (R u7 Z1971 7) 37),Z2888,Z3952⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4077,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u90 Z1331 90),Z2349,Z3301⟩,⟨⟨(R Z593 u92 92),Z4157,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1559,Z2579,Z3620⟩,⟨Z775,Z1788,Z2780,Z3880⟩,⟨(R (R u84 Z1022 84) u92 92),Z2051,(R u123 (R u121 Z3029 121) 123),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1050,Z2061,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u7 Z344 7),Z4084,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),Z2365,Z3306⟩,⟨⟨Z599,Z4162,Z599,Z599⟩,Z1565,(R (R Z2591 u113 113) u122 122),Z3652⟩,⟨Z785,Z1818,Z2788,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4014,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1111,(R u123 Z2202 123),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z441,Z4103,Z441,Z441⟩,(R Z1468 u25 25),Z2389,Z3339⟩,⟨Z652,Z1603,Z2652,Z3735⟩,⟨Z808,(R u37 Z1875 37),Z2806,Z3919⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4048,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1167 71),(R u106 Z2252 106),Z3267⟩,⟨⟨Z496,Z4122,Z496,Z496⟩,Z1514,Z2434,Z3452⟩,⟨(R u7 Z707 7),Z1635,Z2685,Z3805⟩,⟨(R u84 Z902 84),(R u37 Z1908 37),Z2856,Z3938⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4065,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1215 84),(R u37 Z2285 37),Z3285⟩,⟨⟨Z546,Z4146,Z546,Z546⟩,Z1541,Z2475,Z3589⟩,⟨Z758,Z1728,(R (R Z2748 u113 113) u125 125),Z3862⟩,⟨(R u84 Z952 84),(R u101 (R u71 Z1999 71) 101),Z2907,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1062,(R u106 Z2161 106),(R Z3077 u59 59)⟩,⟨⟨(R u71 Z367 71),Z4090,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1363 u25 25) u59 59),Z2369,Z3310⟩,⟨⟨(R Z621 u5 5),Z4166,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1572,Z2601,Z3663⟩,⟨Z791,Z1842,Z2793,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4035,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1126,Z2229,Z3219⟩,⟨⟨(R u90 Z472 90),Z4108,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1476,Z2404,Z3384⟩,⟨Z673,Z1611,Z2659,Z3759⟩,⟨(R u1 Z823 1),(R u101 Z1889 101),Z2811,Z3925⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4052,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1174 71),(R u106 Z2261 106),Z3271⟩,⟨⟨Z503,Z4126,Z503,Z503⟩,(R u90 Z1527 90),Z2457,Z3475⟩,⟨(R u7 Z720 7),(R Z1653 u92 92),(R u84 Z2689 84),Z3823⟩,⟨(R u84 Z906 84),(R u101 Z1934 101),Z2871,Z3944⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4069,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1221 84),(R u101 Z2311 101),Z3294⟩,⟨⟨Z571,Z4150,Z571,Z571⟩,(R u90 Z1545 90),Z2483,Z3613⟩,⟨Z768,(R u106 Z1753 106),Z2760,Z3868⟩,⟨(R u84 Z1003 84),Z2023,Z2911,Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4005,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1075 u69 69),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3158⟩,⟨⟨Z387,Z4094,Z387,Z387⟩,(R (R Z1367 u25 25) u59 59),(R u106 Z2373 106),Z3315⟩,⟨Z631,Z1583,(R (R Z2616 u49 49) u59 59),Z3691⟩,⟨Z798,Z1862,Z2797,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4039,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1137 7),Z2233,(R Z3236 u59 59)⟩,⟨⟨(R u90 Z478 90),Z4112,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R Z1498 u89 89) u125 125),Z2412,Z3432⟩,⟨Z681,Z1624,Z2674,Z3776⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1895 101),Z2824,Z3929⟩⟩,⟨⟨⟨Z264,Z4057,Z264,Z264⟩,Z1186,(R u106 Z2265 106),Z3277⟩,⟨⟨Z522,Z4130,Z522,Z522⟩,(R u90 Z1533 90),Z2461,Z3528⟩,⟨(R u71 Z733 71),(R Z1658 u92 92),(R u84 Z2693 84),Z3828⟩,⟨Z917,(R u101 Z1939 101),Z2884,Z3948⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4074,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1227 84),Z2339,Z3298⟩,⟨⟨Z581,Z4154,Z581,Z581⟩,Z1556,Z2487,Z3617⟩,⟨Z772,Z1765,Z2768,Z3877⟩,⟨(R u84 Z1019 84),Z2030,(R u123 (R u121 Z3026 121) 123),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4010,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1080,(R (R Z2191 u41 41) u59 59),Z3200⟩,⟨⟨(R u65 Z418 65),Z4099,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1401,Z2382,Z3324⟩,⟨Z644,Z1589,Z2647,Z3721⟩,⟨Z803,Z1868,Z2802,Z3910⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,(R u71 Z1158 71),Z2243,Z3257⟩,⟨⟨(R u90 Z483 90),Z4118,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1503,Z2420,Z3437⟩,⟨Z701,Z1630,(R u84 Z2680 84),Z3789⟩,⟨(R u84 Z894 84),(R u101 Z1901 101),Z2837,Z3934⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4061,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1198,Z2269,Z3281⟩,⟨⟨Z540,Z4142,Z540,Z540⟩,(R u90 Z1537 90),Z2467,Z3575⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),(R (R Z2722 u49 49) u61 61),Z3854⟩,⟨(R u84 Z944 84),(R u37 (R u7 Z1973 7) 37),Z2896,Z3953⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4078,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u106 Z2356 106),Z3302⟩,⟨⟨(R Z595 u92 92),Z4158,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1560,Z2583,Z3642⟩,⟨Z776,Z1791,Z2781,Z3881⟩,⟨Z1023,Z2054,(R u123 (R u121 Z3036 121) 123),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3977,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1054,(R u106 Z2154 106),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u71 Z362 71),Z4087,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1341,(R u106 Z2366 106),Z3307⟩,⟨⟨Z602,Z4163,Z602,Z602⟩,Z1566,(R (R Z2592 u113 113) u122 122),Z3654⟩,⟨Z787,Z1824,Z2790,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4015,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1117,(R Z2218 u105 105),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z451,Z4104,Z451,Z451⟩,(R (R Z1469 u25 25) u61 61),Z2392,Z3341⟩,⟨Z653,Z1604,Z2653,Z3754⟩,⟨Z809,(R u37 Z1879 37),Z2807,Z3920⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4049,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1169 71),(R u106 Z2253 106),Z3268⟩,⟨⟨Z497,Z4123,Z497,Z497⟩,Z1515,Z2435,Z3458⟩,⟨(R u7 Z710 7),Z1636,(R u84 Z2686 84),Z3806⟩,⟨(R u84 Z903 84),(R u37 Z1913 37),Z2858,Z3939⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4066,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1217,(R u37 Z2291 37),Z3291⟩,⟨⟨Z554,Z4147,Z554,Z554⟩,Z1542,Z2479,Z3591⟩,⟨Z761,(R u106 Z1749 106),Z2753,Z3863⟩,⟨Z969,(R u101 (R u71 Z2000 71) 101),Z2908,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1067,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u123 Z3084 123)⟩,⟨⟨(R u71 Z368 71),Z4091,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1364 u25 25) u59 59),Z2370,Z3311⟩,⟨⟨(R Z625 u5 5),Z4167,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1580,Z2604,Z3665⟩,⟨Z794,Z1843,Z2794,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4036,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1128,Z2230,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u106 Z473 106),Z4109,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1481,Z2408,Z3385⟩,⟨Z675,Z1616,Z2661,Z3760⟩,⟨(R u65 Z840 65),(R u101 Z1890 101),Z2813,Z3926⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4053,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1175 71),(R u106 Z2262 106),Z3272⟩,⟨⟨Z509,Z4127,Z509,Z509⟩,Z1530,Z2458,Z3501⟩,⟨(R u7 Z723 7),(R Z1654 u92 92),Z2690,Z3824⟩,⟨(R u90 Z907 90),(R u101 Z1936 101),Z2880,Z3945⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4071,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1223,(R (R Z2325 u105 105) u125 125),Z3295⟩,⟨⟨Z572,Z4151,Z572,Z572⟩,Z1550,Z2484,Z3614⟩,⟨Z769,(R u106 Z1755 106),Z2764,Z3873⟩,⟨(R u84 Z1008 84),Z2025,(R u58 (R u57 Z2947 57) 58),Z3964⟩⟩⟩,⟨⟨⟨⟨Z35,Z4006,Z35,Z35⟩,Z1076,(R (R u106 Z2169 106) u122 122),(R Z3182 u61 61)⟩,⟨⟨(R u1 Z392 1),Z4096,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u123 Z1387 123),(R u106 Z2374 106),Z3319⟩,⟨Z632,Z1584,(R (R Z2618 u49 49) u59 59),Z3716⟩,⟨Z799,Z1864,Z2798,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4040,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1141 7),Z2240,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u106 Z479 106),Z4113,(R u106 Z479 106),(R u106 Z479 106)⟩,(R (R Z1499 u89 89) u125 125),Z2414,Z3433⟩,⟨Z685,Z1627,Z2675,Z3784⟩,⟨Z864,(R u101 Z1896 101),Z2829,Z3930⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,Z1191,Z2266,Z3278⟩,⟨⟨Z523,Z4131,Z523,Z523⟩,Z1534,Z2462,Z3534⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1666 1) 37),Z2694,Z3829⟩,⟨Z932,(R u101 Z1941 101),Z2885,Z3949⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4075,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1228,Z2344,Z3299⟩,⟨⟨Z583,Z4155,Z583,Z583⟩,Z1557,Z2541,Z3618⟩,⟨Z773,Z1773,Z2769,Z3878⟩,⟨(R (R u84 Z1020 84) u92 92),Z2031,(R u123 (R u121 Z3027 121) 123),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4011,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1092,(R (R Z2193 u41 41) u59 59),Z3204⟩,⟨⟨(R u65 Z424 65),Z4100,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1404,Z2383,Z3328⟩,⟨(R Z646 u69 69),Z1594,Z2648,Z3722⟩,⟨Z804,Z1869,Z2803,Z3912⟩⟩,⟨⟨⟨Z156,Z4045,Z156,Z156⟩,(R u71 Z1161 71),(R Z2249 u42 42),(R Z3261 u125 125)⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z4119,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,Z1504,Z2430,Z3439⟩,⟨Z703,Z1631,(R u84 Z2682 84),Z3791⟩,⟨(R u90 Z895 90),(R u101 (R Z1904 u69 69) 101),Z2839,Z3935⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4062,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1202,Z2274,Z3282⟩,⟨⟨Z541,Z4143,Z541,Z541⟩,(R u90 Z1538 90),Z2468,Z3577⟩,⟨(R u71 Z745 71),Z1712,(R u101 Z2729 101),Z3858⟩,⟨(R u84 Z945 84),(R u37 (R u7 Z1974 7) 37),Z2898,Z3954⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4079,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2358,Z3303⟩,⟨⟨(R Z596 u92 92),Z4159,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1562,Z2586,Z3644⟩,⟨Z777,Z1813,Z2783,Z3882⟩,⟨Z1025,Z2056,(R u123 (R u121 Z3037 121) 123),Z3973⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465494 ok2465494)
