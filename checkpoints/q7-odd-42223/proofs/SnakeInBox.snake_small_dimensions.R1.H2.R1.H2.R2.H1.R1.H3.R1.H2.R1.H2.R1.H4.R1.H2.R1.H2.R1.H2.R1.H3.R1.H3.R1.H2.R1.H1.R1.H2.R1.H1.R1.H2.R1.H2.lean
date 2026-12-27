import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2076657 : Store4 := (node (node (node (node (node (lf 155653) (lf 16040468655) (lf 12986944728738600517712) (lf 3539325)) (node (lf 10403094675) (lf 4362543129) (lf 140203907735727) (lf 10403094675)) (node (lf 8117414157133615939724) (lf 141300197630113) (lf 141304358756543) (lf 8117414157133615939724)) (node (lf 95119098552453) (lf 103367511432038939215151174) (lf 3408183) (lf 95119098552453))) (node (node (lf 13221666949) (lf 35737416572945) (lf 61029808365607) (lf 92369446043676)) (node (lf 85771907383428) (lf 106115557073053) (lf 141303419314353) (lf 85771907383428)) (node (lf 12819095703) (lf 15638077639) (lf 1157564758318907584) (lf 12819095703)) (node (lf 127005875364007) (lf 1777879) (lf 3227975) (lf 127005875364007))) (node (node (lf 9887797112474236461060) (lf 132503030800529) (lf 1908967) (lf 117659287601196)) (node (lf 963857191877664914) (lf 69823216705583) (lf 8523800679) (lf 963857191877664914)) (node (lf 87046201075363972919820304) (lf 5436448837) (lf 3244301) (lf 87046201075363972919820304)) (node (lf 1044931881915957412) (lf 6241869853) (lf 3408215) (lf 1044931881915957412))) (node (node (lf 2214731789) (lf 93694038668630720082395158) (lf 7584194637) (lf 139650862661696)) (node (lf 972865490711117960) (lf 105015911309471) (lf 208915397443676) (lf 972865490711117960)) (node (lf 123708011454609) (lf 1513271052884082704) (lf 3178785) (lf 123708011454609)) (node (lf 130303739125925) (lf 69825364451415) (lf 3441009) (lf 130303739125925)))) (node (node (node (lf 1335443) (lf 12819226791) (lf 123710025212121) (lf 3441023)) (node (lf 1946329107) (lf 11585104751532957909034) (lf 1080995317913796782) (lf 1946329107)) (node (lf 4228128799) (lf 9445602264933595480224) (lf 1153061708313116862) (lf 4228128799)) (node (lf 1368103) (lf 122060287959238) (lf 3359035) (lf 1368103))) (node (node (lf 22541666230281) (lf 97318524526761) (lf 108203214782563297027211302) (lf 123155772080156)) (node (lf 47832447000599) (lf 35738356244535) (lf 9445818464106941382832) (lf 47832447000599)) (node (lf 35736342749213) (lf 1044953874766020804) (lf 3227907) (lf 35736342749213)) (node (lf 1384489) (lf 15101272217) (lf 3244363) (lf 1384489))) (node (node (lf 95118293049477) (lf 450611) (lf 16175145129) (lf 117659958689846)) (node (lf 31338296188951) (lf 96111964126363120197550110) (lf 7986798647) (lf 31338296188951)) (node (lf 106113677910169) (lf 14832771277) (lf 3260687) (lf 106113677910169)) (node (lf 1400875) (lf 6510321741) (lf 3408225) (lf 1400875))) (node (node (lf 5436219409) (lf 93696104730989123407757334) (lf 132507057873069) (lf 131955757547606)) (node (lf 102814874558611) (lf 140200551833775) (lf 208915397443676) (lf 102814874558611)) (node (lf 2885984291) (lf 16174948497) (lf 3522857) (lf 2885984291)) (node (lf 8707709974640019669132) (lf 140202833862871) (lf 3359091) (lf 8707709974640019669132)))) (node (node (node (lf 1409392645) (lf 1450033) (lf 9445746397716005191888) (lf 92369177608216)) (node (lf 1677893637) (lf 104466222637226) (lf 1974385) (lf 1677893637)) (node (lf 4228112407) (lf 13758931077) (lf 17249067201) (lf 4228112407)) (node (lf 30239724199971) (lf 122060220711062) (lf 3309887) (lf 30239724199971))) (node (node (lf 92919001325701) (lf 132503030849705) (lf 130857454854310) (lf 100066832859176)) (node (lf 118207768879251) (lf 35738356211759) (lf 974899) (lf 118207768879251)) (node (lf 53328528777241) (lf 1044953874766020744) (lf 3293443) (lf 53328528777241)) (node (lf 26940786647049) (lf 6241869851) (lf 3178833) (lf 26940786647049))) (node (node (lf 385055) (lf 3959873587) (lf 7449960491) (lf 131953610063926)) (node (lf 84628054252200188107210772) (lf 106115691405471) (lf 1040507) (lf 84628054252200188107210772)) (node (lf 106113677893785) (lf 15906611405) (lf 3408153) (lf 106113677893785)) (node (lf 102815948431523) (lf 6241755165) (lf 3408231) (lf 102815948431523))) (node (node (lf 11879587985) (lf 12282282134) (lf 69826572574827) (lf 131956428636256)) (node (lf 10478164982626875818004) (lf 1581121) (lf 69826975096895) (lf 10478164982626875818004)) (node (lf 1351717) (lf 679955) (lf 3522861) (lf 1351717)) (node (lf 3288719399) (lf 140202699579551) (lf 3187075) (lf 3288719399)))) (node (node (node (lf 10000343173) (lf 62126769446959) (lf 9445746396616225063072) (lf 123155503644696)) (node (lf 172037) (lf 104466155389082) (lf 13577312605488242360368) (lf 172037)) (node (lf 12819112095) (lf 21878325319) (lf 17248952545) (lf 12819112095)) (node (lf 127005338443943) (lf 53332287348761) (lf 3440961) (lf 127005338443943))) (node (node (lf 10268844169) (lf 106114751766673) (lf 62129454243881) (lf 1376296)) (node (lf 100615985488019) (lf 69823350956063) (lf 811091) (lf 100615985488019)) (node (lf 53328528744465) (lf 1794253) (lf 3482023) (lf 53328528744465)) (node (lf 128104447402149) (lf 1810525) (lf 3424597) (lf 128104447402149))) (node (node (lf 1433759) (lf 1387139474911428628) (lf 130857723322538) (lf 123158187999296)) (node (lf 720660063086346376) (lf 140200686117047) (lf 8523833451) (lf 720660063086346376)) (node (lf 123708011454621) (lf 62128917192781) (lf 3244315) (lf 123708011454621)) (node (lf 11068532859376786243596) (lf 69825498701915) (lf 3309933) (lf 11068532859376786243596))) (node (node (lf 1543675923) (lf 3825655833) (lf 69826438324327) (lf 2080894)) (node (lf 121508719730837) (lf 11806208975238511067168) (lf 14093884496544365527102) (lf 121508719730837)) (node (lf 2751766533) (lf 1531274456344330260) (lf 3473717) (lf 2751766533)) (node (lf 7449600047) (lf 1843297) (lf 3416479) (lf 7449600047))))) (node (node (node (node (lf 141839281831940) (lf 11745452199) (lf 12986944728738600517664) (lf 3359103)) (node (lf 10403111059) (lf 3825541145) (lf 140203773485287) (lf 10403111059)) (node (lf 8117414157133615890572) (lf 869299194305052832) (lf 140754603065566) (lf 8117414157133615890572)) (node (lf 94569275629730) (lf 103367511432038939215151126) (lf 3424567) (lf 94569275629730))) (node (node (lf 13221798021) (lf 62126769446953) (lf 108203214782563847118798918) (lf 100066027552796)) (node (lf 1237015) (lf 103916332482716) (lf 9445818464107210014928) (lf 1237015)) (node (lf 14966579351) (lf 15638143175) (lf 3162371) (lf 14966579351)) (node (lf 1035923583082487970) (lf 14564384921) (lf 3342663) (lf 1035923583082487970))) (node (node (lf 95117487743109) (lf 132504104607889) (lf 15638257833) (lf 1409068)) (node (lf 963870386419851410) (lf 69823216705567) (lf 8523800663) (lf 963870386419851410)) (node (lf 88521357631641) (lf 6241787981) (lf 3162383) (lf 88521357631641)) (node (lf 1044928033423917192) (lf 6510321741) (lf 3318163) (lf 1044928033423917192))) (node (node (lf 2214731785) (lf 93696104730989123407855654) (lf 7584194605) (lf 123159664394326)) (node (lf 10404368998033204142098) (lf 140200551866551) (lf 25502367852) (lf 10404368998033204142098)) (node (lf 8264866511433774596240) (lf 16174948557) (lf 3178789) (lf 8264866511433774596240)) (node (lf 130303739076749) (lf 69825364418591) (lf 3457393) (lf 130303739076749)))) (node (node (node (lf 10872832132) (lf 16040452263) (lf 123710025179297) (lf 3473791)) (node (lf 172051) (lf 11585104751532957909018) (lf 1144046262788374702) (lf 172051)) (node (lf 6375612447) (lf 1153027620231053472) (lf 140203706269886) (lf 6375612447)) (node (lf 30239724216359) (lf 122060287959190) (lf 3440955) (lf 30239724216359))) (node (node (lf 1188963496839159812) (lf 106114751783085) (lf 131407277777063) (lf 1277980)) (node (lf 10256777031044749778962) (lf 35738356244527) (lf 9445818463007429755056) (lf 10256777031044749778962)) (node (lf 35736342749209) (lf 972891882010476680) (lf 3252619) (lf 35736342749209)) (node (lf 26940786663461) (lf 15101272217) (lf 3260747) (lf 26940786663461))) (node (node (lf 112711552966797) (lf 483379) (lf 16175145129) (lf 123157516910646)) (node (lf 31338296188949) (lf 96114251522628260181950494) (lf 7986667575) (lf 31338296188949)) (node (lf 123705863954585) (lf 15906513101) (lf 3326223) (lf 123705863954585)) (node (lf 10994520702001000833058) (lf 6510321693) (lf 3490145) (lf 10994520702001000833058))) (node (node (lf 10805715081) (lf 105015642742935) (lf 132507057627309) (lf 139652339056726)) (node (lf 120409073885339) (lf 140200551833759) (lf 25502253148) (lf 120409073885339)) (node (lf 11208532131) (lf 1080987069898653840) (lf 3195179) (lf 11208532131)) (node (lf 8707709976289488437388) (lf 123710025162911) (lf 3539315) (lf 8707709976289488437388)))) (node (node (node (lf 2483134469) (lf 35737416622125) (lf 8302034753247350751392) (lf 100065759117336)) (node (lf 204821) (lf 104466222637210) (lf 13577312605488510992464) (lf 204821)) (node (lf 6375596055) (lf 13691822212) (lf 141304358904033) (lf 6375596055)) (node (lf 100616656707747) (lf 1777753) (lf 3350935) (lf 100616656707747))) (node (node (lf 10268778629) (lf 132504104607919) (lf 127558852591782) (lf 105564391079976)) (node (lf 100615985504407) (lf 35738356211743) (lf 1007715) (lf 100615985504407)) (node (lf 35736342732817) (lf 1044953874766004360) (lf 3326211) (lf 35736342732817)) (node (lf 89462576903014139050622984) (lf 6376087579) (lf 3342673) (lf 89462576903014139050622984))) (node (node (lf 148437157003280) (lf 3825508373) (lf 109412288176133265261609002) (lf 139650191573046)) (node (lf 84628054252196339615170568) (lf 140200686117051) (lf 1007723) (lf 84628054252196339615170568)) (node (lf 123705863938201) (lf 14832738445) (lf 3424537) (lf 123705863938201)) (node (lf 1417261) (lf 123160135155916) (lf 3424615) (lf 1417261))) (node (node (lf 14027071633) (lf 104465886920854) (lf 69826572574823) (lf 139653010145376)) (node (lf 88521223397517) (lf 35738356162593) (lf 14093884496544902529118) (lf 88521223397517)) (node (lf 2751766563) (lf 6241804309) (lf 3375413) (lf 2751766563)) (node (lf 4228259887) (lf 1008928926708973726) (lf 3219847) (lf 4228259887)))) (node (node (node (lf 11074084997) (lf 35737416605737) (lf 7181492323) (lf 1245208)) (node (lf 86321931657363) (lf 106115557187757) (lf 141303419363565) (lf 86321931657363)) (node (lf 14966595743) (lf 15503909063) (lf 17248952513) (lf 14966595743)) (node (lf 127005875314855) (lf 6510288921) (lf 3473729) (lf 127005875314855))) (node (node (lf 11342585993) (lf 132503030833297) (lf 16175145191) (lf 126455112319016)) (node (lf 118209782145171) (lf 34638576148527) (lf 811059) (lf 118209782145171)) (node (lf 53330676293657) (lf 1925325) (lf 3514795) (lf 53330676293657)) (node (lf 128104984289447) (lf 6510321755) (lf 3490133) (lf 128104984289447))) (node (node (lf 11678236816) (lf 169328146415636) (lf 1941613) (lf 1572928)) (node (lf 972865490711134356) (lf 140200686117039) (lf 8523833435) (lf 972865490711134356)) (node (lf 106113677861009) (lf 62127843418129) (lf 3293467) (lf 106113677861009)) (node (lf 97318390292645) (lf 69825498701911) (lf 3285391) (lf 97318390292645))) (node (node (lf 3422724115) (lf 35737953558569) (lf 140203907735787) (lf 131956831289446)) (node (lf 6936696433977169445004) (lf 1441187618644951072) (lf 14093884494345342271550) (lf 6936696433977169445004)) (node (lf 3020201989) (lf 1531274456746983444) (lf 3506485) (lf 3020201989)) (node (lf 11879702699) (lf 53332690051105) (lf 3441021) (lf 11879702699))))) (node (node (node (node (lf 1204357) (lf 12819226795) (lf 12986944728738332016672) (lf 3383707)) (node (lf 1220629) (lf 35737953443865) (lf 140203773452463) (lf 1220629)) (node (lf 2214846491) (lf 1153027620231151792) (lf 140754603065534) (lf 2214846491)) (node (lf 94569074278532) (lf 122610110881943) (lf 3473719) (lf 94569074278532))) (node (node (lf 7231862348606289805445) (lf 62125695639569) (lf 108203214782563847118798886) (lf 105563585773596)) (node (lf 30238247673875) (lf 105565801250972) (lf 9445818464107210014896) (lf 30238247673875)) (node (lf 14966841503) (lf 14564253833) (lf 3187075) (lf 14966841503)) (node (lf 1035927981531660455) (lf 14564384921) (lf 3162443) (lf 1035927981531660455))) (node (node (lf 95118293082253) (lf 8855234388183685070992) (lf 15638257833) (lf 126455380754476)) (node (lf 1253401) (lf 69823216672815) (lf 8523800631) (lf 1253401)) (node (lf 106113677910173) (lf 7315628109) (lf 3211535) (lf 106113677910173)) (node (lf 1044931881915957384) (lf 794717) (lf 3342687) (lf 1044931881915957384))) (node (node (lf 3288604689) (lf 93696104730989123407855638) (lf 7315497005) (lf 1753174)) (node (lf 10404369013426501148690) (lf 140200551866543) (lf 25502367836) (lf 10404369013426501148690)) (node (lf 8265006124671624773776) (lf 16175079633) (lf 3408169) (lf 8265006124671624773776)) (node (lf 6936768500368374268044) (lf 12913153249393756520478) (lf 3482023) (lf 6936768500368374268044)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 141302345490641) (lf 3539327)) (node (lf 1946361877) (lf 105015911211163) (lf 1144046262788341934) (lf 1946361877)) (node (lf 2080595991) (lf 1153027620096835744) (lf 17249067249) (lf 2080595991)) (node (lf 56628003282983) (lf 118761685827734) (lf 3522875) (lf 56628003282983))) (node (node (lf 84122371432581) (lf 132503030849709) (lf 128108608413863) (lf 126454307012636)) (node (lf 10256777044239291965458) (lf 35738356244511) (lf 1007735) (lf 10256777044239291965458)) (node (lf 53330676293663) (lf 1044949476048404616) (lf 3260675) (lf 53330676293663)) (node (lf 31338833174565) (lf 1777817) (lf 3293515) (lf 31338833174565))) (node (node (lf 253969) (lf 417827) (lf 1908905) (lf 1490998)) (node (lf 84626873552489231146975240) (lf 106115691405495) (lf 2105577) (lf 84626873552489231146975240)) (node (lf 123708011454623) (lf 14832738501) (lf 3277079) (lf 123708011454623)) (node (lf 10994736874783114616866) (lf 761933) (lf 3514795) (lf 10994736874783114616866))) (node (node (lf 11879456905) (lf 12752183462) (lf 130307833036972) (lf 1835104)) (node (lf 981871590655615122) (lf 9371810785588751483038) (lf 2089087) (lf 981871590655615122)) (node (lf 11476983971) (lf 712787) (lf 3309867) (lf 11476983971)) (node (lf 1433647) (lf 140202833862815) (lf 3252619) (lf 1433647)))) (node (node (node (lf 2483200005) (lf 35737416622121) (lf 9445746397716005191840) (lf 105563317338136)) (node (lf 1946329093) (lf 855787295844155546) (lf 13577312605488510992432) (lf 1946329093)) (node (lf 6375858207) (lf 1630279) (lf 141304358904001) (lf 6375858207)) (node (lf 127004935774371) (lf 6510288983) (lf 3375425) (lf 127004935774371))) (node (node (lf 11342520453) (lf 106114751766697) (lf 130857387475110) (lf 117659019165736)) (node (lf 118208171548823) (lf 69823350956087) (lf 1007699) (lf 118208171548823)) (node (lf 53330676293661) (lf 745549) (lf 3350935) (lf 53330676293661)) (node (lf 89464347826477860678582308) (lf 14967087323) (lf 3375445) (lf 89464347826477860678582308))) (node (node (lf 1302673) (lf 169328549183524) (lf 16040960235) (lf 1523770)) (node (lf 84628054252200188107194376) (lf 106115691372719) (lf 1007707) (lf 84628054252200188107194376)) (node (lf 106113677893777) (lf 8707854109071898083468) (lf 3490073) (lf 106113677893777)) (node (lf 11068532859376786292772) (lf 121510666272924) (lf 3457383) (lf 11068532859376786292772))) (node (node (lf 14027202705) (lf 4362543159) (lf 62129856897071) (lf 1884262)) (node (lf 121506840682651) (lf 1441187619047669808) (lf 14093884496544902529086) (lf 121506840682651)) (node (lf 3020202019) (lf 1531274456747098180) (lf 3391797) (lf 3020202019)) (node (lf 4228243499) (lf 1144037465621479582) (lf 3375485) (lf 4228243499)))) (node (node (node (lf 13221568645) (lf 62125695672361) (lf 6913024035) (lf 126454038577176)) (node (lf 86321931657349) (lf 106115557187741) (lf 132507192074417) (lf 86321931657349)) (node (lf 10671579287) (lf 15436792007) (lf 17248821441) (lf 10671579287)) (node (lf 127005338427555) (lf 15101272279) (lf 3522881) (lf 127005338427555))) (node (node (lf 11342651529) (lf 106114751733905) (lf 16175145191) (lf 131952670539816)) (node (lf 118209782210711) (lf 34638576148511) (lf 679987) (lf 118209782210711)) (node (lf 53330676293649) (lf 1925339) (lf 3547567) (lf 53330676293649)) (node (lf 128104984289417) (lf 6510321755) (lf 3539285) (lf 128104984289417))) (node (node (lf 1187857) (lf 169328549068820) (lf 7584194667) (lf 126456722931776)) (node (lf 972861642219094152) (lf 140200686117023) (lf 8523833403) (lf 972861642219094152)) (node (lf 123705863905425) (lf 62128917192721) (lf 3326235) (lf 123705863905425)) (node (lf 97318390292621) (lf 53332690001951) (lf 3375473) (lf 97318390292621))) (node (node (lf 1812127763) (lf 31339772715033) (lf 140203907735783) (lf 139653412798566)) (node (lf 8117288054694580748428) (lf 141300197744817) (lf 141304358887647) (lf 8117288054694580748428)) (node (lf 10773096719422698307588) (lf 1761367) (lf 3522869) (lf 10773096719422698307588)) (node (lf 11879702695) (lf 53332690018385) (lf 3473789) (lf 11879702695))))) (node (node (node (node (lf 1335429) (lf 16040452267) (lf 12986944727638820388896) (lf 3408255)) (node (lf 1677893651) (lf 1531963) (lf 1144046262788374758) (lf 1677893651)) (node (lf 2214846487) (lf 1153027620231151776) (lf 140754602934462) (lf 2214846487)) (node (lf 94569275629700) (lf 119311441649815) (lf 3522871) (lf 94569275629700))) (node (node (lf 1122313) (lf 62126769446929) (lf 108203214782563847118569510) (lf 117658213859356)) (node (lf 30238650343447) (lf 1564735) (lf 8892402629997261095088) (lf 30238650343447)) (node (lf 1318945) (lf 15637995657) (lf 3195139) (lf 1318945)) (node (lf 1035927981531652258) (lf 1843417) (lf 3195211) (lf 1035927981531652258))) (node (node (lf 112710479126669) (lf 8855301943827497287824) (lf 1974505) (lf 105565330604086)) (node (lf 31337759301653) (lf 69823216672799) (lf 7986798679) (lf 31337759301653)) (node (lf 123705863954589) (lf 14027432133) (lf 3244303) (lf 123705863954589)) (node (lf 1044931881915941000) (lf 6510321693) (lf 3375457) (lf 1044931881915941000))) (node (node (lf 5436088337) (lf 93696104703966975552176150) (lf 13429734148749316948012) (lf 126458199326806)) (node (lf 102815008792731) (lf 140200551866527) (lf 208915397443676) (lf 102815008792731)) (node (lf 2617548835) (lf 15101206673) (lf 3457321) (lf 2617548835)) (node (lf 8707709976289488486540) (lf 140202833862875) (lf 3539313) (lf 8707709976289488486540)))) (node (node (node (lf 2483101701) (lf 8781505959783715651750) (lf 141302345375905) (lf 85772107743256)) (node (lf 1946361877) (lf 855787295844155546) (lf 1144045712696983726) (lf 1946361877)) (node (lf 6375596059) (lf 1613893) (lf 17249067233) (lf 6375596059)) (node (lf 56628540153895) (lf 999917878962077846) (lf 3277119) (lf 56628540153895))) (node (node (lf 9731907717) (lf 106114751783081) (lf 130857454854342) (lf 139648446742556)) (node (lf 100615582834835) (lf 69823350956091) (lf 974931) (lf 100615582834835)) (node (lf 35736342732825) (lf 1044953874094915720) (lf 3285391) (lf 35736342732825)) (node (lf 31339370061861) (lf 6376104027) (lf 3342667) (lf 31339370061861))) (node (node (lf 385041) (lf 417811) (lf 7315742763) (lf 126456051843126)) (node (lf 84628054144109948558278664) (lf 106115691405487) (lf 17181769944) (lf 84628054144109948558278664)) (node (lf 88521223381137) (lf 15906480325) (lf 3375385) (lf 88521223381137)) (node (lf 102816082665643) (lf 761885) (lf 3359079) (lf 102816082665643))) (node (node (lf 14026940553) (lf 12752183446) (lf 1957999) (lf 126458870415456)) (node (lf 1286173) (lf 9371810785588483047582) (lf 69827243663455) (lf 1286173)) (node (lf 93469629776035) (lf 745555) (lf 3457325) (lf 93469629776035)) (node (lf 3288719403) (lf 140202699612375) (lf 3449251) (lf 3288719403)))) (node (node (node (lf 4630814725) (lf 62125695688745) (lf 9445746397715736690848) (lf 117657945423896)) (node (lf 237589) (lf 103366643761306) (lf 13577312605488510795824) (lf 237589)) (node (lf 10805829783) (lf 21878194247) (lf 141304358772929) (lf 10805829783)) (node (lf 100617059377319) (lf 5973401625) (lf 3408193) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 1908841) (lf 123156577386536)) (node (lf 118209782161559) (lf 69823350956079) (lf 1007667) (lf 118209782161559)) (node (lf 35736342700049) (lf 181426532859980) (lf 3449251) (lf 35736342700049)) (node (lf 89464347826477860678565896) (lf 14832853147) (lf 3391829) (lf 89464347826477860678565896))) (node (node (lf 1433745) (lf 169328549183508) (lf 16040943787) (lf 117660629778496)) (node (lf 84122774184073) (lf 106115691372703) (lf 1007675) (lf 84122774184073)) (node (lf 123705863938193) (lf 1712209) (lf 3522841) (lf 123705863938193)) (node (lf 11068532859376786292748) (lf 1826911) (lf 3359083) (lf 11068532859376786292748))) (node (node (lf 7674638256168252833928) (lf 3825655849) (lf 69826572574767) (lf 1966192)) (node (lf 121506572230797) (lf 1441187619047669792) (lf 14093884496544902398014) (lf 121506572230797)) (node (lf 3020234789) (lf 1531274456747098132) (lf 3424565) (lf 3020234789)) (node (lf 7449468971) (lf 1144036915530088606) (lf 3391869) (lf 7449468971)))) (node (node (node (lf 11074183301) (lf 62126769446957) (lf 1892455) (lf 139648178307096)) (node (lf 83572884127876) (lf 103916399599773) (lf 141303419363505) (lf 83572884127876)) (node (lf 12819095707) (lf 14564335815) (lf 141303419248833) (lf 12819095707)) (node (lf 127005875298467) (lf 15101272279) (lf 3547567) (lf 127005875298467))) (node (node (lf 756688309946753156) (lf 132504104607913) (lf 132506789404841) (lf 139649252048936)) (node (lf 819742003801809042) (lf 69823216705591) (lf 13651140118577370775602) (lf 819742003801809042)) (node (lf 87046200935750735069642768) (lf 15705260236) (lf 3211529) (lf 87046200935750735069642768)) (node (lf 792726454291169416) (lf 761947) (lf 3359063) (lf 792726454291169416))) (node (node (lf 1140957193) (lf 1499191) (lf 7315742765) (lf 131954281152576)) (node (lf 972865490711134344) (lf 105015911309487) (lf 8255283293) (lf 972865490711134344)) (node (lf 123708011454617) (lf 1513262256791060496) (lf 3522845) (lf 123708011454617)) (node (lf 103915460059301) (lf 69825498701855) (lf 3408241) (lf 103915460059301))) (node (node (lf 10134659219) (lf 4362543145) (lf 132507192058031) (lf 139654083887216)) (node (lf 8117414157133615939732) (lf 141300197744801) (lf 141304358887615) (lf 8117414157133615939732)) (node (lf 95119098552483) (lf 52232775721031) (lf 3359031) (lf 95119098552483)) (node (lf 12819243183) (lf 53332690018337) (lf 3506557) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98a340c21f05e9 0x63c13d84250976 0x10fc0cd81c48d07 0x55c0a3805a8d0b) (w 0x1a1e2fc8574828f 0x15da344c4d709c5 0xcf41ea45378a6e 0x14a42f685a887ab)) (q (w 0x16da345c003066e 0x14f42ce45b78bf2 0x1a3612482568b3b 0xc294c52b0a51) (w 0x149c2f985448a57 0x1662347c00300a6 0x18142bf46918bde 0x173a349c5950aff))) (q (q (w 0x17e42fb45cf8c0a 0xbdc34ac5970bef 0x1a6612582568d2f 0x17ea29dc53b0b75) (w 0x13a412b869b8a6e 0x58402d469d8496 0x11403b469f829a 0x1a8e0bb82548d43)) (q (w 0x14d602985350a95 0x12ec133454b8b46 0x12fa2d1c4c9084a 0x57402d45e98bd2) (w 0x1a9e1e784e48d4b 0x17d2354c53b0af5 0x17e42a846ab8c0a 0x17e606985758aea)))) (q (q (q (w 0x16522bec53d0af9 0x17bc2c146ad8c0a 0xbea357c6090b07 0x17bc304412f825e) (w 0x181430145d38ba6 0x161e29e85868d63 0x13d4356c6ad0c05 0x1ad635885dc8d67)) (q (w 0xbea35bc5f70bbd 0x17342e546b98b2e 0x1aee34a82fa8b97 0x9b413881210181) (w 0x15142f985a68d7b 0x19b235fc053066e 0x1b0e32d86c182be 0x165a2b5c5f30ad5))) (q (q (w 0xc6c21946c58d0e 0xcbc1a383128d8f 0x8bc02d43478662 0x15be2f2856e8d93) (w 0x14f42af46cb8bfa 0x1b3629c85788abf 0x7fc08cc11900b5 0x65c16a82728d9f)) (q (w 0xb46168805a8da3 0x9c2369c2d90a09 0x1b2c27146d58326 0x103c0b246cb83b2) (w 0x103e26b84e482cb 0x70a36bc31b0719 0x1b1412e46d98336 0x1b1417d46db85f6))))) (q (q (q (q (w 0x1b7e1d684ce8dbb 0x101a370c19700b5 0x5ac0e346e3878a 0xb7402d46e5838a) (w 0x1ac42fa46e785b6 0x1b7a375c4f70dd3 0x8a402d46ed889a 0x1bbe1ed84f68453)) (q (w 0xa5a168c2cf05a1 0xfa428346f183a2 0xb94173805a8de7 0x1bde16f82908deb) (w 0x1be612882a90515 0x124a2d3c5a7066d 0xefc1bc449388e6 0x73c37b436f86de))) (q (q (w 0x39c170829286f3 0x139237bc37900b6 0xafc13246fb896e 0x45c0b246fd898a) (w 0x16e62f785b882cb 0x137414446ff8bf6 0x13ec25684f88e03 0x13ee1b6838289f3)) (q (w 0xad423984390d05 0x81c1484683898a 0x1c0e22a848b041a 0x138a382c5ef0bf5) (w 0x111418e470789a2 0x1c2e12582548e13 0xcda386c0b70dad 0x16a292c5250b4a)))) (q (q (q (w 0x16a2d2c0710402 0x8cc02d470f86d2 0x66c21947118486 0x8c6118805a8e27) (w 0x180e30186050ae5 0xbd2355c6ab0b11 0x2cc02d4715856a 0x15242ed858e8e2f)) (q (w 0x61a165c0530596 0xa4a0c1c183000e 0x18142df4187859a 0x16fe049825c8b1f) (w 0xaa4271869505e9 0x1bac271471989ae 0x1bae26b82bf098a 0x1c6e10f84630e31))) (q (q (w 0x1c76264818f04c5 0x1a9238fc0b704e1 0x92c35146a58296 0x1a4634885528e43) (w 0x16aa2aac5cd0aa9 0x12aa297c3370a5e 0x2dc13745ab8896 0xfee1fd80d08e47)) (q (w 0xcda392c0b70719 0x14e42b345a98b52 0x16642c1871c8a73 0x15162a280528e4f) (w 0x154a29ec53d0aad 0x8ac02d45538bde 0x39c14745578472 0x2a42658264851f)))))) (q (q (q (q (q (w 0x1ca60c986bc8bdf 0x13a4395c6ff06ed 0x159e36685668e5b 0x964366c4bd06ed) (w 0x1cc6140825c8e5f 0xdda399c24904a9 0xe9c2674735896a 0xdda39cc4470e6f)) (q (w 0x1074345473b878a 0xf4197441d8836 0x1392345c3ad089a 0x1cf639d86ff8dfe) (w 0x9c413782090231 0x3542ba82568233 0x16be2d783368e7f 0x135c3a0c3cb09c9))) (q (q (w 0x1d1629084ce8e87 0x95c3a3c6a906ed 0x1d2e1cf838a8e93 0x1d3633584cb0ca5) (w 0x1d3e33e84c90ca5 0x13aa3a8c47d085d 0x16ee2dd85cd0bfe 0xeb4226803d0665)) (q (w 0x16ee2dd873a8b9b 0x66c21884ff04d9 0x1d5626884f68ea7 0x7123abc24b04b5) (w 0x1d6e12087598076 0x6660cc847f0861 0x79223fc1d102dd 0xe2a3aec17f03a2)))) (q (q (q (w 0x13923afc0a307ae 0x95c2bbc5770e0a 0x12c425787488e0b 0x1d8e23186768ec3) (w 0xf523b2c29d060d 0x2dc06f43d58676 0xba4175805a8ecf 0x1dae059826e8ed3)) (q (w 0x1422364c23d0d91 0x1a8a3b6c6e707da 0x5dc31c476f8492 0xb5c16a805a8ee3) (w 0x1dce051838285ab 0x16a3bac03d01bd 0x7c05047778242 0xd4422a833e8ef3))) (q (q (w 0x15da3bdc4a90956 0xb54136457789a2 0x1dfe05b80da8efb 0x9bc13680b30dc1) (w 0x1e061b683768dc3 0xe223c1c0b10715 0x11f425447858636 0xda4350443d887a)) (q (w 0x1e1e124871c8d43 0xe3a2a4c5db0a91 0x1344272438f8636 0x1c1604b87048f13) (w 0x14c2a185f10ac1 0xf8c1f086be8ac3 0xf8e23d850487c3 0x13923c5c03d01c1))))) (q (q (q (q (w 0x1a6c12e472b8e56 0x79a3c7c4e50f1b 0x95a1a9c35106a6 0x2f413746cd8d9a) (w 0xc29485588f23 0xe4350452981c6 0x1a860e882908ab3 0x8b611d822d00b5)) (q (w 0x158a2f4c6050bd1 0xc0be85230be2 0x2ee05d826e82fb 0x1622291c0710d9d) (w 0x167c2c645638c0a 0x149e29380028b13 0x93c12681790a55 0x1b3e1e787048b1b))) (q (q (w 0x15262a6854900a5 0x1c161b680a90705 0xc2a3c9c31b085d 0x139228bc2d90a2e) (w 0x145418547958e6a 0xd9c02d479785b2 0x1ce628c87388f33 0x1bf20ccc43f0331)) (q (w 0x1cc0b2443f84a2 0x1bf6225875a82cb 0x122a382c3970e09 0x126e27f84550936) (w 0xa299c5330005 0x14c4001452d8a5a 0x14c62a380528007 0xcda029c54300a5)))) (q (q (q (w 0x175c22943378b5a 0x12fe2f584be88a7 0x1752229c60508a5 0x17942f145438bca) (w 0x15c62cf85708a8f 0x14a2b4c59f0ad1 0x17cc29340538be2 0x167e2f985a68a4f)) (q (w 0x14b22d0c5ed0b41 0x170c2ad452d8bb6 0xe2e180028ab7 0x157219bc5c3066d) (w 0x164c299455d8b26 0x126e106849a8a67 0x1bda2c9c4cb0e09 0x11a419f45a7853e))) (q (q (w 0x92413145ad83ce 0x175612482648b87 0xa3e168828f00b5 0x175e14d822b0472) (w 0xa522edc2e30521 0x14aa170c0e705c2 0x16022f1c24d049e 0x175412b85e58d0e)) (q (w 0x1dac2ab45eb8492 0x17b6166829b0606 0x16c01b8237037d 0x9c413680b305be) (w 0x8a22f8c17f0326 0x120c22c4229846e 0x17ce29a85c48907 0x181610c845d0d7d))))))) (q (q (q (q (q (q (w 0x1bde14f804503c9 0x1c1608e80830185 0x9123adc4c504c5 0x1a4406a424580aa) (w 0xc2b681cc8d23 0xd6435f400388a2 0x11462208430839b 0x10ba2b6c09304ad)) (q (w 0x1afa3b5c31b0882 0x9623cdc3d907be 0xfec1bb45e58bca 0x163c2aa853b0b26) (w 0xdb41cd85730af6 0x11cc27a43fb8152 0x130c377479d8982 0xbd4356879c8ddf))) (q (q (w 0x16ba356c4dd055e 0x122a1ddc3bb0786 0xf0e21784330416 0xdda3cfc4dd0f39) (w 0xf1e1cd808f078e 0x2f605e83f50711 0x133a2a7c58f0a9d 0x3023d0c3a10882)) (q (w 0x28c06947a380fe 0x1e961d3841881a7 0x1e9e15b82b90a61 0x6da05ec0bd0719) (w 0xb5c2ab47a98ace 0x9523d5c30d060e 0x1ad424a47ad8d8a 0xb0e16184f68d6b)))) (q (q (q (w 0x1ebe23984c109e5 0x1ec612582830ad9 0x3023d9c18904d9 0x11dc27a47b58012) (w 0xb0a3dbc4dd0582 0x502161c4dd07be 0x42c27b41418ac2 0x24c34c410b8212)) (q (w 0x85415582f48f73 0xa409b80d48557 0x3562f185a88053 0xb1616382c50a89) (w 0xbd2163c3570825 0x1eee15784138446 0x9923dec13b05ed 0x118427042bd857a))) (q (q (w 0x43414547bf879a 0x1f0616c826e821b 0x8843e1c13705f5 0x119c19b85d88f8b) (w 0x119e15f84f4866f 0x15142ecc1730a4d 0x85415b82f48f8f 0x1ece3d981b48f93)) (q (w 0xaf612880a70579 0x1a9a3e5c1050515 0x1f2c17b47cd89ae 0x44c20142ad855a) (w 0x16e41bd4113820e 0x1abc3cf437b8bf6 0x1f2e12882bf0e3a 0x122a3e7c39b0e75))))) (q (q (q (q (w 0x10cc05e820b067a 0x1b8a05ec31b085e 0x4e61cd835d0272 0x4ba3c0c3970f01) (w 0xdec270412f8446 0x16ba1bdc39b078a 0xa2c22780e30aba 0xa2c03e80e38512)) (q (w 0x14641b287a4889f 0x1e9634d840e8abb 0x1a6c12a47b18f62 0xf6c27947d189c6) (w 0xac42a247d38986 0x1c1c35b84948fab 0x1aee35d84ea8faf 0x12041f4869f082d))) (q (q (w 0x9bc0d087168d3f 0x1f6e16a87d984da 0x105420c83ed0f31 0x152e2a583168f33) (w 0x1f762128423031a 0xc5e18b85a10b51 0xe223e3c1790f8d 0x9923efc39f07d2)) (q (w 0x8c23f0c249056a 0x3c34842318482 0x24604886db05f6 0x906104820b0a09) (w 0x1a4639d86a904ad 0x1f8e124809304f2 0x37c06e814f0141 0x1f8e1cd87e28fcb)))) (q (q (q (w 0x1f9e159812d05ed 0x139e27386b7092d 0x34235bc6af0f39 0x1c522a7c3830a9e) (w 0x1c9e11182b50e4e 0x17023f4c0930bd5 0x8f418647eb8b6e 0xfec2b647ed82aa)) (q (w 0x1b7a3f7c2490126 0xd740e647f1888e 0x136e26d84f2839b 0x2fa3f9c3a10639) (w 0xe341c4812300fe 0xc9c0ad80de817f 0x1fde01c80de8feb 0xe2a3fcc3c509d5))) (q (q (w 0x2dc3fdc26f0a02 0x13fc10682ec8ffb 0x6400f81c285db 0xdb4049873a8033) (w 0x1cf61e2873c89ff 0x163412b47ff86da 0x134c271458d84ba 0x86430286bf1003)) (q (w 0x200622e88009007 0x201621c84750931 0x201e15b82b90d7d 0x9ba404c447099d) (w 0xb641c2c507070a 0x15b425a87469017 0x1d1e04986fb09ca 0x17ec2be85b90d99)))))) (q (q (q (q (q (w 0x1d1e04987470c02 0x9ba406c4430e25 0x1274369480f822e 0x178c04382569023) (w 0x21e2a285310a4e 0xb64369842b04d9 0x88409e82fa9027 0xac409e86be902b)) (q (w 0x205e17a82fb0fce 0x6ae13181ab04a9 0x133a40cc4d509c9 0x2076223881b8a1a) (w 0x15f42c381ab05e9 0x6ae124827b0b3a 0xd1423c83af066d 0x139427a87550d46))) (q (q (w 0x1804306868709c6 0x170c39381ab0b02 0x1314268827b0492 0x1ad219bc18f056a) (w 0x1afa1a2c79d08e6 0x143c2674479877e 0x105c1da877a8d47 0xfc035806d0aba)) (q (w 0xd941948331003a 0x1a8a00ec3a70a32 0x1464267403f874e 0x157621d875086cb) (w 0x1812351c51d099d 0x15b2302c22708c2 0x2a412480930bf2 0xe6c3a345f9872e)))) (q (q (q (w 0xe8426746b5878a 0x207e1e287468e4f 0x208622683a70d45 0x208e269845f09c5) (w 0x90c388849d0ed9 0x63c25d8424893b 0x49428244bb8e3a 0x1c3c3b6c47d0a06)) (q (w 0x51402d470f887a 0x22412b482582aa 0x38408b80dc8113 0x20a605980de904f) (w 0x9ca1e0c3c11031 0xb5402d82738166 0x138240cc23d045e 0x8240b7482b8e6a))) (q (q (w 0x9fc17a4205840a 0x12dc274482d8446 0x20be34385f704aa 0x20c60cd84430861) (w 0x1d0a3a0c4d10e81 0x25c12d85370bf6 0xbb417e87588e87 0x834138812100b6)) (q (w 0x66c13684430862 0x8dc0c24287850e 0x70c0e280050012 0x9c41c383250d7a) (w 0xa5c04180ec864b 0x122a1c3c33d08ae 0xa9615283870dfa 0xb3415282370eb1))))) (q (q (q (q (w 0x133c3a982870caa 0x9c4090805b064a 0x1c4c1368431041a 0x70a143c4430336) (w 0x382152c1c100da 0x7141d685230ef2 0xa9414380af006e 0x9b4106812100b6)) (q (w 0x110c0cd843104e2 0x189c27f860e850f 0xe1e1258742864b 0x1e5227fc3cf0f01) (w 0x15ec29b853b0bf6 0xca401783128c1f 0x103419d805b0662 0x10cc1e1820b07d6))) (q (q (w 0xbe18d87930712 0xfae13f82770c8d 0xfac31982750c61 0x9fc1418614881b) (w 0x18cc14086108e27 0xf1427246118e26 0x2d419e83f48c67 0xc6c36b83c30712)) (q (w 0x1c4e1f385068787 0x1a3a3a1c11d0181 0xbcc144816903de 0xec0e34169827a) (w 0x71a179c44d03df 0x186a3acc44d007a 0x2e413747938502 0x20ce13c86148173)))) (q (q (q (w 0x123a41ac2790c35 0x46c283445588aa 0x46e02d86e70616 0x16a41bc2810cb5) (w 0x20cc32340b98172 0xa0433046478502 0xb5405c800a9067 0x20ee0c981971073)) (q (w 0x2e60cb82d50171 0x2e441ec2790c99 0x20f205cc0350016 0x70417980b90326) (w 0x2e62268211038e 0x20da41fc2810cad 0x146c33840b98172 0x146c33f46718cb2))) (q (q (w 0x2e430d467f8a22 0x210626b87fe8173 0x12aa421c2750c25 0xf7c27b484588b6) (w 0xb1626282c50a8a 0x141c13783d70ee5 0x1204282484785b2 0x65c412484985b6)) (q (w 0xb64425c26d0616 0x5c437d825a909b 0x15f404783c50172 0xf1c2dc85fb0b7a) (w 0x186c1d0864906da 0x113426783a70c96 0x96a41ac8350c46 0x15f42fd8633096e)))))))) (q (q (q (q (q (q (q (w 0x23c1e385bd0b72 0xf6c3b9826e878f 0x211c32a862f059a 0x163c2be86250eae) (w 0x16f41408093098e 0xc9431686270b6a 0xc962678393078e 0x30414d80050309)) (q (w 0xc2c182816b022e 0xf1e166826d04de 0x189a192c1710649 0x133c1d0836d070e) (w 0xf1c1b6883e870f 0x84419283870caa 0xc9626783a102e2 0x19541c3c57d0ead))) (q (q (w 0x19641bb83c70b7a 0xdb41408093079e 0xa1c19286630c52 0x2e40b88211106a) (w 0xe841d383930c36 0x183a192c44d099e 0x24c3ab866d078a 0xe4c30d80b902e2)) (q (w 0xdde22684cf074e 0xddc32a83c7106d 0xe8430d80b90422 0xc121bbc44d099e) (w 0x191c14e87ed05a2 0x16d63078756878f 0x192a2dec3c50126 0x19541c985bd04f2)))) (q (q (q (w 0xe9c1928377078e 0x186c05c8171099e 0x2092192c44d0422 0x186a107c303041e) (w 0x146c3344377907a 0x1fac27d43c78cae 0x18a6307825a8c4b 0xe6c04987cf097a)) (q (w 0x13440b886ff078a 0x18b61408671078a 0x18ce33d851b0cb9 0x19c632d851b0ced) (w 0x18b428c851d0cbd 0x143432f462d8502 0xa04316867f0cc2 0x71401d877c8c5b))) (q (q (w 0x144433c465f8336 0x1bfe0cd86748cff 0x16d432a82cd04da 0x5c4049839b078a) (w 0x16d432f866e8b6b 0x16d6108851d089a 0x1e7432a83870c19 0xe1e26882a7059a)) (q (w 0x197e14e88250605 0x394164855b0b21 0x7cc08a83d9049e 0x1e74279825b01e2) (w 0x1804358857d0abe 0x4c41e584e50bea 0x39623984c109a2 0x65c072865f0c55))))) (q (q (q (q (w 0x19b412f865504da 0x3960b883870422 0x17ec078c3c5081d 0x5c407287570a6e) (w 0x19fc2da80930cda 0x39631682810a3a 0xb2629d85fb1055 0x2e414080e50cb5)) (q (w 0x2e61bb83250c36 0x39632d821f0c85 0x1e02192c34f0625 0x163c2db84fb018e) (w 0xf1420185c70b92 0x189439d40c78732 0xdb406380cb0192 0x23c1e7872a818f))) (q (q (w 0x130c1ed80c68193 0xf1412985ba8197 0xe1e18d880c84a7 0x11341d386a3106d) (w 0x16c08e81868733 0x9b40cb865f047a 0x476166829d04de 0xe6630d83990cd9)) (q (w 0x9b4138812105d9 0x1972176c19b0862 0xf14314455b8502 0x1ffc332455f8126) (w 0x8f416a45918126 0xe642c8861a8b6b 0x113426783a10726 0x20e04187428b23)))) (q (q (q (w 0x61e166826f030e 0xc3c1ab80270659 0x14f41bd84e7019e 0x24c23984630262) (w 0x199c32086270c02 0xf1406584e5078e 0xc740c3829d0536 0xbc41cc861b0172)) (q (w 0x9b40cd8591089a 0x2e6166826f0146 0x3240b884bd0abd 0x47402d862b05e6) (w 0x326166826d032e 0x3240cb823d00b5 0xe6430d80b90f22 0xe6c32a82cd04da))) (q (q (w 0x1c1a05cc3990c36 0x5d429540c988c6 0x66c3228531019f 0xdc40e182c30f6e) (w 0x157c3958171095e 0x17d4358824b0126 0x17fc2e581390736 0xd400683c509ca)) (q (w 0x6242a58428801b 0x1cac0b884b90386 0x1edc12580930abe 0x3426084730586) (w 0x173c06580350272 0x17fc2e585f50d62 0x19c41cd83c509ca 0x64c41c400d889a)))))) (q (q (q (q (q (w 0x34117823d04da 0x36178823505fa 0x5c4065c39b0b79 0xd62268035038e) (w 0x5c40e082f31075 0x3422680350196 0x16441cc861b0172 0x186c41e861b106e)) (q (w 0x115c14c400d89a2 0x66c0cb80830912 0x142c32a826d04de 0xda4196403589ae) (w 0xce419e83130912 0x3041f9803b000a 0x66c091805b063a 0x9b413785050482))) (q (q (w 0x195404988408173 0x2e428340c185c6 0xb6432d40b9889a 0x186c14083770172) (w 0xd2065c3a107f2 0x131c06387ff07ae 0x304136819b0ab6 0x1444286883f0126)) (q (w 0xe4c30d83770196 0xd600686790742 0x133c33c8511106d 0x186c006844d006a) (w 0xfc2888658806b 0x20cc41086728183 0xb641d080b8818f 0xfc0608659099e)))) (q (q (q (w 0x11341408035018e 0x361bb800d0c36 0x185201ac4d109e5 0x9b205cc6471086) (w 0x1ca2060c2710242 0x1ba43cf40c78012 0x18e413b864c8197 0x9e41418630823b)) (q (w 0x4e6062800c8263 0x2f20c3c2830c71 0x4e40c340bd8742 0x65c16f826c8273) (w 0xf6c1ec8316846b 0xe44191838a847b 0xb0e166826c8483 0x1dc1aa80f501d9))) (q (q (w 0x77c0ed81e10526 0x10c00280230036 0x10440ab83d481eb 0x55e2448367082e) (w 0x207a097c285025d 0x76e1cd80c5001a 0xd920efc69b09d5 0x59406e41e18892)) (q (w 0x59601e80e10662 0x133a16fc2a90bd5 0x159c12a42f38892 0xc5e1da83f6861f) (w 0x92404985e504cd 0x10e411181b484cf 0xd560b681a28647 0xa21b2c5151091))))) (q (q (q (q (w 0xa143e24029850a 0x76223801c850b 0x17e21bbc2eb101d 0x85c402437b84f2) (w 0xe661d1870c8723 0x1272147c29d051d 0xe543ff43b58942 0xb7e13a82de878f)) (q (w 0x242133c27904cd 0x132425d40918502 0xfde28f869e87ab 0xba208c4a11021) (w 0x89c401402f873a 0x16c42398360893b 0x168418c834100a6 0x100c20080670a62))) (q (q (w 0x1bbc0fc84fb0222 0x16e41ba85ff0b96 0x130c1ed83810bf6 0x1f4c1ca858f06da) (w 0x134427285f50d62 0xa043dc4319878a 0xdd613f87ba8683 0x1fa21c0c2790fdd)) (q (w 0x15c0ab440184f2 0x7861d581e082af 0x11fa250c4c50fc1 0xa9c283447f82fe) (w 0x4fe2b0813e8977 0x17ac13181070316 0x1a342b9857f0492 0x5e40b9852a8317)))) (q (q (q (w 0xf261e484ea89f7 0x14f633c82b50c99 0x1dda056c54d0159 0xc3418381ff00da) (w 0x1d5c34d84e88a97 0xeac26744e989ae 0x12a41a584a48ab7 0x157e1698290894b)) (q (w 0x158614f80eb0de1 0x95a04ac0950bc5 0x159e34385f70df6 0x19da2c8c2bf0eb5) (w 0x192a2d0c6790a1a 0x19622ddc6530a1e 0x138a2dec6610a1e 0x1bdc14745c7895a))) (q (q (w 0x5b60b5816d033a 0x19da147c5d705dd 0x179631c86750872 0x16b2147c1ff051d) (w 0x11622d6c1e708d6 0xbbc102820d03c6 0x1bd414b811f0b4e 0x12c022833f05a2)) (q (w 0x12e0e88561053e 0x12c2b0822d0b59 0xa7c1488297023e 0x92432641e383a2) (w 0x18042be82ef84aa 0x13443ce45eb89d6 0x20b42ca86b10cf2 0xcac220831c8bf3))))))) (q (q (q (q (q (q (w 0xcdc32846258666 0x88c32d43378cf6 0x19821a2c4d1068a 0x1d721a2c3450bf2) (w 0x65423f462d8452 0xa7c02586a0832b 0x11fe100848a8097 0x128427bc75f09ed)) (q (w 0x1af2322c57f0d62 0xcec1898333075a 0x1c004828f08fe 0xcce0e8829f0522) (w 0x402323c2a70d41 0x1c0c228410186a2 0x120c147464b8bb6 0x79c2b0833f0d42))) (q (q (w 0xa3e0e8804b053e 0x1cba068c57501a1 0x18042fd857d0b72 0x24c1e2839b09c2) (w 0x209416786a08907 0x126c2284575853e 0x79c0b6830d0606 0x74414f804b0bae)) (q (w 0x192c0f3416d8aea 0x7440cf804b0b5a 0x20b224dc29f0ac2 0x18922bac4d10d66) (w 0x1d419945ad8626 0x10cc123831b00da 0x8b422884410402 0x176c170819f0936)))) (q (q (q (w 0x5b40ca829f03a2 0x17dc2e38262833f 0xbd42ca85970afe 0x7940b782110312) (w 0xcce0ca8638848f 0x20b224dc16d0cb5 0x95429b85990c8e 0x126c33b864d0492)) (q (w 0x6540cf840d053e 0xcce0f1833302da 0x116c1248647048d 0x5c40f4865b0c9a) (w 0x744025840d0666 0x67c0b68195053e 0x9a42588260832b 0xf140a3866c848f))) (q (q (w 0x176c1f585eb05ca 0x7940b88675068a 0x116c35082a70a46 0x11a40ca85e505e2) (w 0xcfc14b80e70c5a 0xa7c02581d10ac2 0x1b6c264818a828f 0xbc41f5864d078a)) (q (w 0x40c042809f018a 0xfac02e85eb0772 0x19d41a285db0dea 0xa9c00480ef02e2) (w 0x88c178845b0d42 0x18b423481950bca 0x158419f829701ce 0xa7c02581d1000e))))) (q (q (q (q (w 0xd1433a4147828e 0x17e433a418b85e2 0x6942ed818a84c3 0x17940a3816f040a) (w 0x18b435082a7032a 0x12c0e8829701ce 0xcfc234845b053e 0x39c31686390ac2)) (q (w 0xa7c02581d1052e 0x158419f84690cee 0xcfc2348676828f 0x134435b418b8ac2) (w 0x193433a86790f0e 0x157c0b682cd023a 0x39c31686a1054e 0xa7c02581d1052e))) (q (q (w 0x51e0a3865b0316 0x5c40f285d70cb5 0x51c31c416d853e 0x74414b80e70c5a) (w 0x18e20a3c29f0096 0xa5c073804b0c5a 0xa3a0c5c1d1053e 0xa7c14b80e7033e)) (q (w 0xbba0cfc14703a2 0x196c41685970d0e 0x12342ed83eb0cee 0x8b40ff818b033e) (w 0x79c22c81710bae 0xa9c073814703d2 0x12c19f86a1052e 0x51e14f856103a2)))) (q (q (q (w 0x63c124830f0645 0xfac32d864d0cea 0x20b434987868317 0xfac3268291054e) (w 0x12c0c5816d0cea 0x19da0b6c29f03a2 0x1a820b6c16d03c6 0x1d7431c418b853e)) (q (w 0x6960b68638833f 0x18b40f480e70201 0x67c29181a502fe 0x744025816d0316) (w 0x83a080c147053e 0x12c2eb81e502d6 0x27a0b5c1d1053e 0x55403b81030072))) (q (q (w 0xd2c243816b05a2 0x157c0f3835308d6 0x12c00481010bae 0xcec14f800703a2) (w 0xb340b5409f828e 0x196c13086768203 0xcec24381010c72 0xb8431685db028e)) (q (w 0xa7c02581d1013e 0x8b423581e68203 0x5b6049861a82d7 0xb840b586470201) (w 0x7440258147013e 0x16a025c195053e 0x95204fc0c1046a 0x1dba080c24904ea)))))) (q (q (q (q (q (w 0x1a54383414784ee 0x5dc0ea416b8e2a 0xad43ad418b8436 0x1e1a0cac2750492) (w 0x8c196419f84ee 0x9442c841a58036 0x7fe09e853483c7 0x1392102c17704b9)) (q (w 0x1ac42fb84f3075e 0x83e26885dd0bbe 0x38211ac4fb0b51 0x67a130c09d0066) (w 0x25412e419f8d6e 0x9a623184e2812b 0xa3e23083d109d5 0x1a3a170c46109d5))) (q (q (w 0x118c3eb42ef82ce 0xc4c2e6430f843e 0xcce28886ec8647 0xd1609e822705f5) (w 0x14c20285b106c1 0x16643de82b909e2 0x9542bd85370b96 0x85409d82830962)) (q (w 0x1012029c2210446 0x1ef427884030686 0x15ec29b85cb0b32 0xa0c09d84b104aa) (w 0x1104363405380a6 0xd0e3d682fa842b 0x4ec14180530962 0x4ec258873e80a7)))) (q (q (q (w 0xa0c06281b102da 0x5b412b405380a6 0x14c17d85970d0e 0x4ec14180c50962) (w 0xc6c00e40538736 0x133c220802e8277 0x4ec0d8c441073e 0x6a427680c50277)) (q (w 0x130c33280530cda 0x962029c4c10cea 0xe8433242598d52 0x146c21d84cf0697) (w 0x20221b0c6770986 0x18cc333867b0742 0x14c26184c106c2 0x2f2029c0530cb6))) (q (q (w 0x199432680bd8882 0x130c26284ed07f2 0x19b2029c0530922 0x31402986650276) (w 0x19d40d484c309da 0xbfc13740538982 0xebe2bb825486c3 0x110c31c43d18962)) (q (w 0x61411b81c487d7 0x83402d82a50076 0x114413680c1000a 0x110c0cd80c70d7a) (w 0x1d40e240058c6a 0xe6c39e406f80de 0x12bc25686370126 0x14c002838700a6))))) (q (q (q (q (w 0x4ea063c0c50986 0x130c029800509da 0x141c380c7018a 0x19d402984c3018a) (w 0x16262864d0982 0x199a029c4c70c91 0x14a063c64f0996 0x131c33a40538992)) (q (w 0x131c331413b8cca 0x131c31a41858cde 0x131c33444038c76 0x132c33244058cf6) (w 0x14c06344598c9a 0x19d4264864c80a7 0xe841d38184818f 0x121e263866a88d3))) (q (q (w 0x123628e85110ce5 0x19b2243c4870cf9 0x16f224dc6790a1e 0xf143b044c9891a) (w 0x1433c44cb8126 0x1435a849a89e3 0x1844288863e89e7 0x15140f687988abf)) (q (w 0x20042cf8109024e 0xefc014882d05f6 0x16642fd83b9079a 0x15ec29b860f0aaa) (w 0x5b43328257072e 0xa606284b10446 0xfa2aac6b50cd9 0x8b423645618882)))) (q (q (q (w 0x10f42518339067a 0x140c18f83a707e6 0x11f43a8876d099e 0xf1c332422d8876) (w 0x31433684ad02da 0x1e8418fc4f10ac2 0x202c267446d89e6 0x18442af863f1026)) (q (w 0x31423682830262 0x1482098c31f000a 0x1dac1c484fd005e 0x133c18f802f8636) (w 0x19ca1c4c1310886 0xe2428c850d0d6a 0x4c42218005099e 0x314006831f0742))) (q (q (w 0x76c24643898262 0x1c9c0988389000a 0x4c618f81310886 0x4c420180290809) (w 0x16a014c5550a1e 0x140c090820d02ae 0xa437983e90e96 0x13c409885550a1e)) (q (w 0x4ec2aa839f0cb6 0x1ad40c240298262 0x4c4062831d003a 0x120402d41db8052) (w 0x111c40d84f0863f 0xa60ed83a10052 0x121c35a803f0309 0xa42268131000a))))))))) (q (q (q (q (q (q (q (q (w 0x113427984ce800b 0x1600283a10052 0x14014c00d0c21 0xe6c3484005818a) (w 0x19b425784b10126 0x76e098813a830b 0x140c1b383f702ad 0x76c37983e90dce)) (q (w 0x13c42888131030a 0x132c2344005800a 0x1609880050726 0x314002800d030e) (w 0x4c61ce8784800b 0x61621a87090861 0x18720c3c08b09f5 0x199a0edc61f0982))) (q (q (w 0xe2624384c10986 0xf421cec0050c35 0x130c33243d182e2 0x16841ce839907ef) (w 0x1f92201c5210922 0x101600480070072 0x82409281a300b6 0x2dc38f826f0716)) (q (w 0x76c1c483a5086b 0xe32201c0050806 0x2dc38f84cf085a 0xfdc33c4469874a) (w 0x1f9402d43f788d2 0x68c0928009000e 0x9bc12083270412 0x2dc267838d0e3e)))) (q (q (q (w 0xe741fb8389074a 0x130c30b42418806 0x6c433243278c3e 0x19d412085190986) (w 0x1c920d8c6790982 0x19d4332871f085a 0x19e41d584c10986 0xe741d581b1099e)) (q (w 0x1bf402d41b18482 0x110c3a281990182 0xc9c1d681998336 0xf141e842418712) (w 0x1d14006849f0382 0x66c30f8619099e 0x140ed84431062 0x70600282410742))) (q (q (w 0x17340118325094d 0xcf41b48759091e 0x4941fa805b0462 0x9bc1c581970336) (w 0x2dc22687450e3e 0x1412081c1074a 0x76c1c38326824b 0xcec19141c1800a)) (q (w 0x122c037801f0483 0x83402d86d901c2 0x61413680c1007a 0x110c0cd828702a6) (w 0x1be1d581e10712 0x1c7c0cb86a50ee9 0xeac0378323816e 0x1be0d881250382))))) (q (q (q (q (w 0x49630f84c50c25 0x1d3426284c30c91 0x19e4262864c8363 0x1304262864e8383) (w 0x1bc0e043878e9e 0x7060a780e080df 0x2cc1e8c03900b5 0x9bc07081a107ef)) (q (w 0xbec153812704da 0x214300859d105a 0x19941e283c709ca 0x100e25682230cda) (w 0x18e20b4c12d02d1 0x100e33b83ad0806 0x1f620e0c0390381 0x704310442d8ed2))) (q (q (w 0x18dc1e38097010a 0xeb4201827f0c6a 0x1bc1ce842d095a 0x100c286822c8807) (w 0x1762116c65b00de 0x95c12a80150116 0x1fec26744038962 0x8b41ce83a5016e)) (q (w 0x1872116c44100de 0x68a216c617098e 0x9bc1748769080a 0xe7405b83a50e3e) (w 0x8b6037822d0276 0x4ee09d806f0ac2 0xe7c1f480b70715 0x8b409d839d080b)))) (q (q (q (w 0x110c3a9413b80de 0xdaa116c39d0dda 0x8418881650382 0xf43458331068e) (w 0x14216844d063a 0x10b41d6822d0a1a 0x10b4376822d000a 0x1bb20e0c005045a)) (q (w 0x8b421681c10a1e 0xe943fe41c1800a 0x1c9a116c1c1073a 0x4ec0e0822d089a) (w 0x53c2ac413b80de 0x100c3ea41c18476 0x15f412383450fce 0x17d4300857f0b3a))) (q (q (w 0x1b5c05183c509ca 0x133a116c3a5095a 0x19da11dc441074a 0x15743268639045a) (w 0x8ec24d81890636 0x11641ce840d09da 0x85432d806f0276 0x4ec063813b08b2)) (q (w 0xe84221802e842b 0x133c22c831b0aba 0xbe22c84430742 0x8b6158821905e9) (w 0x1bc09d802f0429 0xc9a017c13b018e 0xe4070406f875a 0x12b433283c7010a)))))) (q (q (q (q (q (w 0x4ee002832702b6 0x85633984c30cc5 0xc9c0d8813b0fb5 0x14742888215000a) (w 0x2f605e81248277 0x146c28e84cd0786 0xbc09d80050a22 0x1bc1d280bc824b)) (q (w 0x144428d851d024a 0xb52037c005005e 0x2dc13783610fee 0x76c1c48387074a) (w 0xbc002851100de 0x110436f839c80df 0x1c943fa82d4817b 0xe9405b84cf04de))) (q (q (w 0x4960ed8389070e 0x56c24484110615 0x82c1f9805b067a 0x9b428380b70166) (w 0x31c16c826f0da6 0x1405e8125099e 0x1bc1ce83ad073a 0xe42d640c7805e)) (q (w 0x16c1b3833b000e 0x80405984890346 0x1b4c13681bb076a 0xb64202851704de) (w 0x1e1d5815f0ab6 0xfa43ef8321082d 0x156c0af800700a6 0x4941ce80c70756)))) (q (q (q (w 0xbc002806f017a 0x56c0a4805a800b 0x66c40c81c4800f 0x14e1f8805a805f) (w 0x141a037c3690879 0x434227405380a6 0x31e0458168817b 0x15143d383df0ea9)) (q (w 0x93404c85270a56 0x1ac412a825d00f6 0x1394300857d0bea 0x1caa03dc4d1078a) (w 0x25c26886cf097a 0x49604e800a821b 0x9fc1ba86c50e15 0x57e18c86348277))) (q (q (w 0x1a6417a8179018d 0x25412a40c78e16 0x19a40e085a6812b 0x6c60c3869882d3) (w 0x14c204ac4fb0129 0x1e9a0ddc1290266 0x86c17d41c18442 0x80e101835483b7)) (q (w 0x1b3210ac29104da 0x43211dc6870b6e 0x13bc212410d879e 0x84c09f42478966) (w 0xc4617b82f500ca 0x9ac0d283690dc1 0xf411881c5038e 0x8a40df41a58166))))) (q (q (q (q (w 0xffc17b417f82fe 0x162406382f684d7 0x31e125859d0afa 0x5dc0ed813d00f5) (w 0xf1427286010b3a 0x884298407b89a2 0x36c035811883b7 0xbea110c0b701ba)) (q (w 0x1f240dd82f70382 0x25412780888383 0x169a04ac1c10113 0x5a432041c180ba) (w 0x9fc15780c682d3 0x16742be8094818f 0x9fc3a08601012b 0xc9e08883828643))) (q (q (w 0x19920b7c1c902dd 0xd561d684350632 0x5a21b0c3ad0e1a 0x31c3e4865500f6) (w 0xc8430086270b3a 0x134418c83c50f12 0x11043a2849104fe 0x57c1b083ad06aa)) (q (w 0xc6432b407b86c2 0x1ec1d68435018f 0x5a41cc80c682d3 0x9fc04a407b80f6) (w 0x2543008788812b 0x1ec3364095879e 0x2bc04d80dc80f7 0x49636a8124818f)))) (q (q (q (w 0x88404d80b70442 0x6960d2834682d3 0x3720c2c46f0309 0x1d12063c0c7024a) (w 0xc74063844d034a 0xf41d6807b02d2 0x8c18940c780f6 0xfd40e385cd0672)) (q (w 0xe2c02a807100e6 0x2dc06f844d0232 0x594010834680e3 0xc74376844d0d16) (w 0x31c03d83ad00e2 0x1ec0cc807b007a 0xaac3e34071875a 0x1c6038867880f7))) (q (q (w 0x7fa063c067027d 0x25c34640dd825a 0xd1c011832e824b 0x5a61b8874882cb) (w 0x19320ccc1cd0931 0x150c341407180e2 0x13e4306860b0b0e 0x1e720d2c2b508e6)) (q (w 0x150c0c78439048e 0x7362c186090b0a 0x1e740e685d307a9 0x1c720ffc4730872) (w 0x7360e681ff096e 0x191208fc11f01d9 0x47c14b41ff856a 0x13dc2ea411f8522))))))) (q (q (q (q (q (q (w 0x692123c57f0d62 0x69613d82b5039a 0x44c16284d90775 0x15340558051009a) (w 0x136299852d0a4e 0x4f417c8069080d 0x2ac0c8854880a3 0x22c0b4404d809a)) (q (w 0x1a3404c804c80d3 0x12840ca80510fce 0x1ac42ce857d0b96 0x17d430085ff0afe) (w 0x9d418c80690f12 0x3141e282b50492 0x9ac3aa404d80e2 0x17d430086b10b3a))) (q (q (w 0xad413a83c50f12 0x13632d8071009a 0x41c08586af0941 0x14615a82f70622) (w 0x17a40ca842109e9 0x92415a857f0d62 0x12fc2c3819480e3 0xf340be841d02ce)) (q (w 0x1e2400a808b077e 0x17d4080868d00a2 0x1b3c03885730b2a 0x14613a84d10492) (w 0x65427a81890309 0x1c615a857f0d62 0x1c540b882110eb1 0x2ae2b985950202)))) (q (q (q (w 0x76a026c04d0cd9 0x16742be82fb0112 0x1940f882ee8227 0x9d417a82f70b86) (w 0x19600a85d500f2 0x952026c04d0cf1 0x93c034413d8bc6 0x5a6026861a80d3)) (q (w 0x5a40c2c2810d69 0x1efc400847882d3 0x14dc09b85fb0f12 0x24c14085bf0db6) (w 0xefc06a419189a2 0x356343856704ae 0x14dc1df85fb0f11 0x165c14280870d7e))) (q (q (w 0xa04230845d01aa 0xa1404341958126 0x1c1c300859d0afa 0x6440b98179032a) (w 0x5a60b4866c810f 0x19641cd8029103d 0xa602681690c2a 0xa20b4c5f307c9)) (q (w 0x1f5a014c4ed05e2 0x18e20e6c46308e6 0xee416341db84fe 0x13920f8c49907ae) (w 0xfdc070426b877e 0x9ee1d486a501b6 0x9ea142c3ab0645 0x1d640e1802103fa))))) (q (q (q (q (w 0xf43458165068e 0xa1418e83ab089a 0x76c3c980290043 0x27c03a82408387) (w 0xbb40e2847f0032 0x1b7c01e845101c2 0x784143844302a6 0x70c00cc19b0756)) (q (w 0x1e4c01484ed05e2 0xdc070409f83b6 0x27c13a864c8387 0x76e189832a813f) (w 0x112c11881ef00b5 0x2c0a9826083c3 0x190c04a862b0096 0x1f5c1378463015e))) (q (q (w 0x186c1d585f9054e 0x88c23986ad0caa 0x19dc04f802909da 0x7be31c86750bca) (w 0x20b417d82b9027d 0x1a9a0fec2230f92 0x852097c12f0d2a 0x190c2fc829f054e)) (q (w 0x134409784ed0c56 0x4be21c8473061e 0x6440bc81730329 0x1ab4097865482e7) (w 0x19dc0f7809f0446 0x17dc40080d4825f 0x18e40978674832b 0x13ec0458194825f)))) (q (q (q (w 0x15a42d481b702f2 0x12642f385df041e 0xbec0fe806700c6 0x25404f802907f2) (w 0x88c3eb846108ba 0x1ebc0f884e480cf 0x166c35885f70a8e 0x54c03385950b2e)) (q (w 0x134401486130756 0x188c23984390446 0xae40b981a5012a 0x11cc2ba87d7056e) (w 0x16a2033c2230872 0xefc0808257030e 0x11c423084e50d0e 0x15d40b586010b2e))) (q (q (w 0xad412481ab105a 0x27c11180670c9e 0x19e097833709a2 0xbdc346810700c9) (w 0x15f42c381010baa 0xad43ce860d0b3a 0x19c318863d0c76 0x196097809f09a2)) (q (w 0x88c15b82b9010d 0x165c0bc80d480cf 0x1392043c2fb0db6 0x15f42fb868d06e6) (w 0x1443ce860d0c0e 0xdbc00b85e280a3 0x17ec2be85b90ada 0x24c1df84e50c02)))))) (q (q (q (q (q (w 0x3561af8496802f 0x117440085fd0a8e 0x14d42d98017100e 0x64423984d10f4e) (w 0x332097c2b9056e 0xefc2978397015a 0x20040008091001e 0x17dc0ca85670aa6)) (q (w 0x4dc17d85970b32 0xadc0c88093025e 0x5a43d740018572 0x139c1cb860706b6) (w 0xf3423087470ace 0x11cc2688001066a 0x615c82b70126 0x24c1df80170f1d))) (q (q (w 0x72c126856c801f 0x180420d84530afa 0x87c24e859f0bea 0x181411385450ad6) (w 0xe5c1f287ae802f 0xf342fa87470d62 0x3c30280170e0e 0x89c3d385350b8a)) (q (w 0xabc15b82b90002 0x5a000c47309a2 0x1efc1df82190256 0x20041df8806801f) (w 0x7f42cb85f709ca 0x1aea00bc09509a2 0x5c09f83cd08c2 0x2cc02d805d012a)))) (q (q (q (w 0x9bc13681a10c36 0xadc153822307f2 0x19404f80290572 0x88200bc2b50c9a) (w 0x42c3328087010a 0x134404f853507c2 0x6c409d40658382 0xa41d58064810f)) (q (w 0x1a340c3810080cb 0x21c32a80650c9a 0x18ac32185af0b52 0x13944008477077e) (w 0x1d5406486a70f7e 0x1ac434385f709ea 0x27c17a85950b2e 0x5c30d822309a2))) (q (q (w 0x93c11a40178c72 0x15b42df87bf077e 0x165c34385f70ace 0x19c2ba882d08e2) (w 0x5c268809f0126 0x16fa00bc6770c72 0xa2032c82d0d8a 0x5e00b80678e72)) (q (w 0xbda043c2490ad9 0x17dc2b382f5001e 0x1e7430686070b3a 0x3e04984d108e6) (w 0x82038c1ff00e1 0x14f40284021883e 0xfe427680210c9a 0x5c0d4809f0052))))) (q (q (q (q (w 0x2aa010c61b09a2 0x19d400c864d00e2 0xbc430d83ab0042 0x5c04f802909da) (w 0x180c3dc401989a2 0x3e268800f0f3a 0x600782b50001 0x18340b8857d0e61)) (q (w 0x16c23784f5054a 0x30421882a7041a 0x3e221819b04da 0x1a341d380710ae5) (w 0x433a800f0c9a 0xfe426880190126 0x19dc00b809f0052 0x4cc17d400180ce))) (q (q (w 0x22c1278256801f 0x660028400802f 0xb7a010c00504cd 0x140d54029800a) (w 0x19e02a80f480a3 0x19a038c005048d 0x9fc08940678672 0x27e1d28220812b)) (q (w 0x222000c0050001 0x117c2d740ab8d8a 0x3061de80ad88ca 0x952064c04b0ca9) (w 0x33629585e302ea 0x3d604c817b04b9 0x1354135410b819a 0x4ae1e682e08227)))) (q (q (q (w 0x13aa097c50f0de5 0x7e406a413388ca 0x4c020404f809e 0x4ca009c1d703aa) (w 0x12743e14041879a 0x200409580d58d7e 0x14141f6831e8267 0x21a09dc5130a0e)) (q (w 0x164a0b4c6010afa 0x1a341eb85730b1e 0x143c04984bb0cd2 0x2e41538651025e) (w 0x5ae39c82f1018a 0x21c1cb80a901a1 0x4dc36e40d18126 0x138c35f8605010e))) (q (q (w 0x5a4400812b0226 0x165a0b4c2b10566 0x24604882fb032a 0xf340498137044e) (w 0x4442a741378e8e 0x24c04841098212 0x1932048c747079a 0xbc406280b902d2)) (q (w 0x4dc35f411182d6 0x3520b4c4d509a6 0x17ec09584d509a6 0xacc04385370b32) (w 0xbc406280b90562 0x12742d8804e81ab 0x42426f81690a4a 0x17ec1cb87810256)))))))) (q (q (q (q (q (q (q (w 0x19241eb853b0a8e 0x141c2bd85790a6e 0x16ec049856d025e 0x2e4153800101aa) (w 0x12dc1fc82f1018a 0x135426984b5095a 0x19b2027c16b0222 0x13e02780b9830a)) (q (w 0x11c04187a301f9 0x133c205813b04de 0x141c1f686f30892 0x31400e40478a26) (w 0x1bcc282847d063a 0xf3c31340838a26 0xe4c2048747008e 0xcfc0418449099e))) (q (q (w 0x141c3798713018a 0x20e289850508f6 0x1c4c19f80470c55 0x74289850508f6) (w 0xe5c3a383b9079e 0x141423e831d0106 0xa9c06285130de6 0xfa023c281009e)) (q (w 0x11c33b403f889a 0x16642fd8132808f 0x4bc33240838502 0x14dc1a040d5854e) (w 0x20e00082cb0106 0x20a07ec1150211 0xa043a383bf026e 0x24c1b6839701fa)))) (q (q (q (w 0x1e62041c0050502 0x7cc0488127074e 0xee4287808303da 0x11c06a83970e8e) (w 0x2e4140804f04be 0x13e0008678808f 0x81c2444047808e 0x92c3a4408388ae)) (q (w 0x35634b84e28123 0x16aa07ec03b0659 0x23c27f410986d2 0x44639c80b8811f) (w 0x83402d813102ad 0xe7c3a581210a06 0x4441f4812f0a1e 0xfc00e41118172))) (q (q (w 0x76088831d018a 0x144c00e843b0e6d 0x5e40ca401d8172 0x18e420980650b2e) (w 0x19dc3a383cd007e 0x4443328397008e 0xa0405c801d0126 0x118c24a401d809e)) (q (w 0x59c0be403f843e 0x103c34d8698808f 0xac410982f4809f 0x574003804c80cb) (w 0x2e60c9817e809b 0x168a088c2490d9d 0x15fc2398439031e 0x7dc27a41158b9e))))) (q (q (q (q (w 0x187a090c2c10512 0xbea097c001003a 0x4a424e4131826a 0x4a61e082f505ee) (w 0x4ce1138219027d 0x1e5209bc18902dd 0x1afa09dc5b70bee 0xa4a0abc225042e)) (q (w 0x5dc0da40818102 0x5ae26e846682d3 0x5be23a818d084d 0xa3c35f849d001d) (w 0xa007c8010782 0x1c0427a807902ce 0x5415f843f03c6 0x146c3f840038242))) (q (q (w 0xc140ad82d0802b 0x44c2d44079861a 0x138a020c8230082 0x138a060c4e50182) (w 0xc1a090c28b0d56 0xc120b3c30d0b6a 0x6c03b41738466 0x1ee40a807a80ef)) (q (w 0x112c25484550211 0x14a0bcc36900ae 0x90c16840538dce 0x5ca0bec307061a) (w 0x5f40aa882505a2 0x8e41684173853a 0x1d9a0bec30d060e 0x88c098417f8746)))) (q (q (q (w 0xf41d180e08263 0x80c148418582a2 0x61e16182cd0536 0x1a038c2a700e1) (w 0xf405b817f0da2 0x64604485a8831b 0x6420c9c4d704d1 0xf04400828f0d0e)) (q (w 0x14441686010b2e 0x64621d867480a3 0xc720cac6850ce9 0x11f433a419b883e) (w 0x69621786748343 0x69a0d5c4330ce9 0x107c24441a7883e 0x68e20f81a28363))) (q (q (w 0x19d20dac4410ce9 0x121433a41b7888a 0x72e21586748383 0x19d20ebc31b0ce9) (w 0x1b5c33a419d833a 0x7b63b6867483c7 0x1fca0f7c70f0ce9 0xa1c33a41f1883e)) (q (w 0x7de20f85e483e7 0x80a0fec38f0ce9 0xfac33a41ff883e 0xbe01786748407) (w 0x20a037c06f0ce9 0x107c0bc4083883e 0x61e20f818682f3 0x81e25b84bd0e59)))))) (q (q (q (q (q (w 0x96c2bd85370591 0x8361e78097040e 0x83e24082db0a11 0x3f2046c08d0d19) (w 0x1a3207ec44b06d2 0x12c08f421384ee 0x155a004c00903a2 0x12e0be80790292)) (q (w 0x15f404a80890375 0x3c05585a880f3 0x180440083c1051e 0x14415982b100f2) (w 0xbf413986c880a3 0x25610e816880f3 0x654138802701a5 0xc5421140ab8dfe))) (q (q (w 0x48c1d280c281a7 0x13aa061c0e101b2 0xdf40cd411f879e 0x6dc01e802e82d3) (w 0x65638881ee805f 0x4ca0adc15b0385 0x1c6409080d5020a 0x1ac400140d589ae)) (q (w 0xebc2fa857f0ac6 0x135c002840f009e 0x75c05f40038496 0x14e1b28052817f) (w 0x163427d80990279 0x4ac4008234820b 0x17dc00b81010226 0xa6c025413d8d0e)))) (q (q (q (w 0x6ee1d3866c8097 0x70e28881b50dbd 0x19b20acc1590cd9 0x147433641ef873e) (w 0x85e1d5866c842b 0x19b210cc51f0cd9 0xfa4336415382a6 0x89e1f3866c844b)) (q (w 0x19b2118c3ed0cd9 0x102c336423386ce 0x5360a6866c846b 0x19b20a5c14b0cd9) (w 0x574336416182c2 0x8e620c866c82bb 0x19b2120c4150cd9 0xfe41f94247882e))) (q (q (w 0x99e1fc83d284bb 0x1320b1c3f902c5 0x1454107404d80ae 0x21e13c808680af) (w 0x3420b5c4c502d5 0x10e40b740d184f2 0x49613a812482df 0x482098c27f0261)) (q (w 0x164122412189ae 0x83e0b082d480b3 0xdec15d80630281 0xaf41fd85ef01a2) (w 0x92c12b85730afe 0xb40124063800a 0xe416a8722804b 0x2dc360802d81be))))) (q (q (q (q (w 0x50626b869c81a3 0x16a122c7b50345 0x133a0a6c14d02c2 0xf220b0c44d0376) (w 0x5c08540ad815a 0x2dc02681188217 0x8540b0404d82fe 0x95e14186b48233)) (q (w 0x120c25b82590e69 0x9661cd83c50126 0x9a62648217099d 0x91a135c2170f15) (w 0x16a123c15d0466 0x42c02042718466 0x52c02d40418bee 0xf40df410b82ba))) (q (q (w 0x20a4364407980f2 0x65c003803d0eb2 0x1e637683ad00f2 0x11341d6819b02c9) (w 0x1e4017803d031a 0x189c18c862e805f 0xe2c28086ec80f3 0x2ec01e83a3009a)) (q (w 0x2ee3328005016e 0x7c39185230eb1 0x2c018817f013e 0x199405b86d50176) (w 0x3f401181e0803f 0xc140ac82a28047 0x32c0c940318616 0x6e4422820c813f)))) (q (q (q (w 0xcf40d840bb82e2 0x8640a6830a8197 0x1c4411885068297 0x57610a82d90f2e) (w 0x16a20b2c1390d69 0xa3c1e080891002 0x91c18b82388113 0xb6416b82d500ea)) (q (w 0x85c0688307061a 0x8c4138418d8d82 0x64e0a682410472 0x65e10b86c101c1) (w 0x1b220dcc3d909b5 0x786183830d05ba 0x1c16d822f0609 0x146c404400783c2))) (q (q (w 0xf5c1dc824083c3 0x131415f875509c2 0x190a10cc6090bf6 0x7b40ca422f8536) (w 0x9720cac50d06ca 0x48c3e040cb8196 0x7b61e284e08247 0x1f04026803905a9)) (q (w 0xc9a01cc0b704de 0x1b940d3424787ba 0x73610e81cc84bb 0x30426a80ad102d) (w 0x1c840a382ca815b 0x4b440a82f50afa 0x30610d859d05f6 0x186a056c8230159))))))) (q (q (q (q (q (q (w 0x1e94385412d803a 0x118c0ef87328437 0x9c623187d083bf 0x19e4139c0010cb5) (w 0xa06062816c84f7 0x55e22e81570331 0x106c3cd823d02dd 0xd641ed83df0fba)) (q (w 0x5be21c847306ba 0xc120ccc1bb03c1 0x17dc044423d85aa 0x37c03f80e08113) (w 0x7960f2864280ff 0x36a0e7c1cf0c85 0x54404d83a50162 0x32606486428163))) (q (q (w 0x190a142c29f0c85 0x8dc32142878542 0x6060c08642846f 0xa8a144c46b0c85) (w 0x7ac321428b83a6 0x60e0e9818283d7 0x190a0f3c1e70c85 0x74432141e983d2)) (q (w 0x126024864283a3 0x190a115c22b0c85 0x10c32141dd83ba 0x11602286428087) (w 0x190a14dc3790c85 0x17b4321429f8eba 0xa8e1a986428543 0x190a152c5f10c85)))) (q (q (q (w 0x1eac32142ab8aae 0x3960e980e4855f 0x190a033c0670c85 0x5f432140b98172) (w 0x61e0c3864282fb 0x190a114c2290c85 0x12c32140098012 0x1660e980588097)) (q (w 0x196a018c1d30061 0x8c192412d825a 0x8e02a810901fa 0x21340f8837702c6) (w 0xbc0ca879706ca 0x58a02ac2f3047e 0x9bc425830b022e 0x2ac0bc802f05aa))) (q (q (w 0x187c049823b0aa2 0x341c983c500aa 0x1934017823f05e6 0xd9412240558cb6) (w 0xe140ca812304da 0x1fc40f0826f0a0e 0x193402a867905b2 0xe0430d40558cb6)) (q (w 0x5b434c40ab8cca 0x9f438e85810d0e 0x195412882a70c36 0x1bc16c864d05a6) (w 0x1be37380150a1a 0xbcc0ca81f10045 0x1b9c16d806f0c72 0x2ec0e240238a1a))))) (q (q (q (q (w 0x1ac039862b038e 0xd9408d8393104a 0x143417984490616 0xe84055406b8046) (w 0x1434276814b00aa 0x1be00a802305e2 0x1dc401080a90695 0x1992010c639031e)) (q (w 0x141c11383ef0702 0x6840c884a480e7 0xd8c25540a98a1a 0x8422382890a1a) (w 0x2a400a806b0c36 0x1bc11a80568043 0x13b402a864d02ba 0xcfa02bc2f10a1a))) (q (q (w 0x186c02b80730042 0x143401183e3002a 0x174425c84288043 0xf1441787e3062a) (w 0xd3c0c987710652 0x11bc240845b0512 0xd8c3bd84a50956 0xcfc054818f088e)) (q (w 0x143401183e300e6 0x8430d8283000a 0x8600a806b0c72 0x8402a83650295) (w 0x8c178850d09da 0x8e1d081e08043 0x15202bc25d0389 0x54055850d09da)))) (q (q (q (w 0x1b9c02985070462 0x143401082430e22 0x20741d6812d05e2 0x15f403d870a8043) (w 0x13c300808b0b3a 0x19e2029c3c501e2 0x8433c406b8632 0x400a865a80df)) (q (w 0x7d40c5401580de 0x1ce06e80ac80df 0x1ee00a8021025d 0x22e03d81990cb5) (w 0x8c00a83190c2d 0x2a603d865b0116 0x1ec4027800d02bd 0x2ae04983c5002a))) (q (q (w 0x57a03cc17300f1 0x1e4086800d0506 0x8405480ab0caa 0xe4c011851b002a) (w 0x1ec32d81e10116 0x19ac1c0805480f3 0x8c04580790c3e 0x196c28d80150042)) (q (w 0x9e4031401580f6 0x8240d340218126 0x200408285a88047 0x15600b81130256) (w 0x222031c1590c55 0x17dc02a40798d0e 0x92c26b827080ab 0x36c01b871680f7)))))) (q (q (q (q (q (w 0x18aa044c10b01c2 0xacc094408b850e 0x17ec116828f001e 0x11840ab400f8b32) (w 0x1d9432a40a98722 0x4443e582a70c56 0x2ae2688277033e 0x34a056c0150ced)) (q (w 0x78c1c6847303ee 0xf4042873b0972 0x69205dc0df01b6 0xd40da81d708de) (w 0x6aa01ac4d10f5e 0x34e0da81d7033a 0x34c08a85f50f11 0xf4431c811d0c9a))) (q (q (w 0x61405180b7016a 0x98400580db01c2 0x322051c0b102a2 0xf140f6840f08c6) (w 0x6e405484928193 0xff40fe847303ee 0xf406b86390176 0xd1a054c3df07ae)) (q (w 0x18e205dc1b503ae 0xa7418186c90426 0x1e740b582a70caa 0x193405a80bb08e6) (w 0xd4054817f01be 0x1ac42be85b90a8e 0x18042fd85fd0b9e 0x28c04280c90bea)))) (q (q (q (w 0x2c40a882610016 0xf142688005002a 0x1b243ac40a3815a 0x2d4088811d0153) (w 0x38406f864d0ef2 0x2a2058c62b02fe 0x44412d811d02e2 0x13404b864d0492)) (q (w 0x134400280b10292 0x1363c1862b0cf2 0x28410982210c99 0x13401e80330c72) (w 0x15f401a83d70f06 0x1d042fa86010d62 0x1994051862b012e 0x19e4056800500d6))) (q (q (w 0xdfc0d68426806b 0x1ac42be87af0eae 0x17d4300872b0b9e 0x1f3404b83cf0d9e) (w 0xa1c32a862b0496 0x19941b681cd0096 0x2ac326818d01a2 0x18e421b86c109a2)) (q (w 0x6d423984c102c2 0x13605682150dbe 0xeb413d8679006a 0x1ae0a9862a806b) (w 0x1ae2050c4ed0069 0x19dc3268223027a 0xdb410387488147 0xbd2049c093072e))))) (w 0x165c2b880c100de 0xf14275882f0c02 0x1be0bb8463043e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1040449),(1,4685887358327295762476),(2,119),(3,9445881489759759835289),(4,981888085410471980),(6,11342643257),(7,15495773964411802673181),(9,6085386449600359341903236829511696),(10,241),(11,20669988883),(12,34088551653398),(14,532505),(15,100616656592982),(16,3210021731640897929241),(17,860287595594399847),(18,59243416382305122873606277),(20,292766415063269396),(22,65289927228437014676447382),(23,106115154387097),(24,77378373754334914661842989),(26,2080921),(28,968380035038912630),(31,13577312605488242237485),(32,229268844380205),(33,79724056453164),(34,86321394720812),(35,1623493643914495279108),(36,86321126219820),(37,1153027620029538348),(38,972883632652804192),(39,50581494759444),(40,4169256925424154648605),(41,3578961116714783547422),(42,1878170376987934761),(43,70124412945220525681082471),(44,1080961228623568941),(49,106113677393948),(50,11806208971939909066797),(51,4219248810406530738278445800792108),(52,50583440916499),(53,88520954478620),(55,38085332718906379103215657),(56,1022603762376943506093221806135),(57,63144820411036687229682070164588568609),(59,62870636617056572025176197),(60,1878063170778898461),(61,508939197244350500),(63,972865490711109768),(64,855787295843983507),(65,131957435752551),(67,20669980697),(68,65288746551240207293907040),(69,106115556016156),(70,1387139475246915609),(71,186922815430681),(72,3394597271413702721556),(73,486439343129821209),(74,89464680084048367879266342),(79,4685981958109129039917),(80,1253503),(81,8855256846250652540960),(86,112),(92,6752269528935523483692),(94,52174673558427725714604732584797896727),(95,7969961813828170850406),(97,67404329779018469718769800),(99,29017208250474767954706456),(101,594283460402916228907601289313),(102,14648101933999959719940),(103,1787953793560887300),(106,153825576373479554745924156148415019057176),(113,427414925790639929054041969334664504246290),(114,105560699969581),(120,25502163003),(122,169328549142533),(128,169329153204260),(136,67073967841309),(140,12953395296),(142,12215189561),(143,25502253085),(144,486422848576307226),(146,169329153204253),(150,1573016),(152,11806425167262682259485),(153,279803465496464117335333240856),(155,90170892574759),(156,466969),(157,229254349127700),(158,15385093499969545363497),(159,29015916919841163728584720),(160,486439341250773012),(163,169328482033705),(166,106114550341728),(173,7969862727489610219665),(176,17181253728),(178,794649),(179,9445602263833748250784),(180,13355507799),(182,1245205),(183,7261417110544757605079253659557929),(190,9445602263834016612396),(192,92919806599212),(193,11275640877),(195,7121285486198794281004),(203,869278850655256672),(205,14362927207),(207,38387896287281848330412073),(209,783718705347706983),(216,1080995317913337959),(218,1908838),(219,15637749862),(221,1777760),(224,140203772993638),(225,140200685805670),(229,131407277252710),(230,4685981958661636202537),(231,102816082649132),(232,102815814148140),(237,7969930300728494063748),(238,97318255829036),(239,4169378522614093684772),(242,6936768498718703976492),(243,8707709976289286914092),(244,8707709972990349377580),(245,8707709976288884260908),(247,14564384864),(249,100616656617574),(251,131952670482535),(255,94019519832167),(257,15637200936),(258,1387139474575925268),(259,486439343196889108),(262,59379533774877),(263,869299743725199456),(266,17248559200),(267,14563876960),(268,69789662610405076845169758341293367351),(269,50581494759460),(274,140202699579488),(275,140202699612256),(276,97318121750572),(277,106114751782956),(278,11806425149669892349999),(279,106115557187628),(280,140202699120736),(281,14026940512),(283,97318121644076),(284,9445723876418527690848),(286,9445602263833748308112),(288,9445732885817342558304),(291,846786653761943454492775669791),(297,3984933617469133103141),(299,6509895705),(300,486442089828352025),(307,121510666272865),(308,1044919234645983296),(309,761196308224704608),(312,4501514491532704849956),(313,1572991),(320,204821),(322,103916399468588),(325,103916332351533),(333,846779546565206060),(335,56826413396897592673140780),(336,7121285486198257819692),(337,8154384221869138329644),(338,6899906535218853650476),(341,106114751643692),(342,792376530320781444725915140127),(343,9445602263833748176940),(353,106115422937254),(360,106115691405456),(396,8523620439),(409,140200685936793),(417,2398328958652386672672),(418,11806425167262682382353),(448,53332152868889),(483,67076719566868),(488,95668116070537),(519,25502122043),(521,11806425149670295011369),(582,141300197212256),(589,17248010336),(628,486439341250609172),(659,216056316706820),(660,27202085455049552476389380),(664,217706389553168),(667,3449141),(668,3481897),(669,3514709),(675,3481969),(677,9445602263832204599433),(689,3383611),(692,3547433),(694,169328549183513),(695,3481901),(696,3547437),(702,3547445),(703,3383607),(705,3449143),(718,3547457),(722,131403519107230),(743,3383655),(770,4169455102500127776798),(775,169880721227796),(788,414379547585445908),(831,17248559230),(832,11806425149670295011373),(835,3416373),(836,25502253115),(838,169328549224468),(844,169328750559252),(856,3383679),(858,6510018585),(865,88520954478656),(868,106114751733918),(869,4501491969136185868300),(880,855784545856987280),(881,1585320401054597152),(885,572016532612669495),(886,17181253785),(892,11585104753182225391642),(898,117659959255191),(899,25502408812),(909,4169256927073489313837),(912,1387141124581597225),(913,118210252169369),(928,208915732897821),(939,169328750395412),(940,96768365985945),(945,16107020333),(952,11274657829),(959,7969961814378463568020),(966,209460723482644),(974,14093884496544566927422),(980,93393356740225405496360968),(983,14093884496544566927454),(984,50581494636569),(985,732917933985353553754569646116),(988,169328750559257),(998,25501851677),(1020,25502253153),(1043,972864940955304072),(1047,1878060424415871012),(1051,12885368857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076657,get4 s2076657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x125a020c6870081 0x7d40fc801306b2 0x5dc13840138a62 0x1e3438340a989a2) (w 0x40c31540ab88c6 0x19e428880068163 0xccc01a40078142 0xf40b483308143)) (q (w 0xeb4226801f03e6 0x494098864d0c72 0x1724371835701de 0x19dc09d860f0b2e) (w 0x196c09a812d0796 0x4cc1de8604816b 0xbdc17a84e50d12 0x2ee26b85950bea))) (q (q (w 0x6da060c2250cf1 0x8e0e381bf0046 0x9fc09880790b2d 0x194063849680f3) (w 0x16642f0800f05f6 0xa14315406588c6 0x34615482628193 0x3d400b80cf04a9)) (q (w 0x14dc2fd8072819f 0xacc1a28531019e 0x87c17d82b10492 0x19da067c0150cee) (w 0x33e06780150d02 0x33e06780410b2d 0x152069c2270cf1 0x9d406740558d0e)))) (q (q (q (w 0x49429b800e819f 0x34438d8046801f 0xec423080bc808f 0x86c37c868904ca) (w 0x92400282a909ae 0x17ec2b985630afe 0x4fa068c1010a6e 0xd0c159806100e6)) (q (w 0x7410f868103b2 0x17ec2bc856f0492 0x40429b8599045a 0x99403e86f880c3) (w 0x142bf8563008e 0x11e26b82a90492 0x41c2c5858304c9 0x165405d82f7055a))) (q (q (w 0x1415484d7008e 0xd2023c249003a 0x8bc0be40358386 0x1f613c808c80e7) (w 0x732046c02f030d 0x7401040bb8872 0x35e13b813c8043 0x86206ec4c102dd)) (q (w 0xb8c33c40df89ae 0x40616c867881fb 0x19e2081c2d30cf1 0xfc433c41058382) (w 0x4261758678820f 0x19e2085c2e90cf1 0xb7433c410d85b6 0x45617386788227))))) (q (q (q (q (w 0x19e208bc2e50cf1 0x141433c411b8462 0x49628386788247 0x18aa094c50b0cf1) (w 0x3cc31540e981d2 0x39e073862a81e7 0x18aa07bc0f70c55 0x26c31540eb81d6)) (q (w 0x4ae14e862a8137 0x18aa097c1510c55 0x5543154131829e 0x3e607c862a8267) (w 0x18aa04ec09d0c55 0x11431540498092 0x4d60a2862a808b 0x18aa09dc1430c55))) (q (q (w 0x3ec31540ff81fe 0x3b607780ec81f7 0x16a077c0ef0515 0x27a09ec6e10216) (w 0x274070409f857e 0x3ac14b40338066 0x2606481d10012 0x48a0a1c0830521)) (q (w 0x3b414c414581fa 0x52e06082408293 0x16a0a7c1010249 0xa42086c113021a) (w 0x12341854151839e 0x1dc0f541538202 0x10e02183510692 0x38441381310279)))) (q (q (q (w 0x4f6041814880ef 0xa4a0a4c1010245 0x55e064815581ce 0x196a0a8c11702a1) (w 0x8ac0a641598232 0x8f20a6c305060e 0xabc09a81330556 0x57e07480fa82bb)) (q (w 0x532024c0490015 0x53a0b1c2af041e 0xbc006416981a6 0x5be081812482d7) (w 0x1ca0b9c1030245 0x165a0bbc65b00c6 0x5e613a841301ae 0x1fc0bec09d0015))) (q (q (w 0x8a401b829f01c2 0x16c02281790c72 0x19dc1538115022e 0x85c03580c9002a) (w 0x80a03fc01d0c36 0x85c00a84cf0286 0x16c0fb81048287 0x4fc063805d0932)) (q (w 0x5e42ef82b30562 0x6a411180a301ae 0x494237811b0286 0x19dc064807f0246) (w 0x97c00e861b002a 0x72a02ec17704ea 0x133c148826d0106 0x174326814501fa)))))) (q (q (q (q (q (w 0x74000861b042e 0x17600a80c902ee 0x18c08982ab0619 0x85c026407f8116) (w 0x158c07180de8107 0x29c1df83cd03de 0x19942b98537014a 0x840438019009e)) (q (w 0x20c30d816d04f2 0x135c12582a700fe 0x22c03182af0c9a 0x6632a808b029a) (w 0x15cc1df85630179 0x26434c8029009e 0x34406a804708c2 0x135c125827502f2))) (q (q (w 0x1542cb4029803a 0x2e400540478826 0x22401b809d0136 0x11a03fc05b042e) (w 0x42c03f863904fe 0xa9c014864d0212 0x7430d80150cee 0xa6154802880ff)) (q (w 0x8cc01983d103b5 0x6c402d819b0676 0x48c059820b0396 0x1c8c267826f04da) (w 0x19dc03f80290c9a 0x186c10b806b002a 0x6432d8001003a 0x9ca00cc05d0caa)))) (q (q (q (w 0x6600c849b042a 0x3fc05880e90091 0x2040be40298192 0xe0408386648067) (w 0xabc184864d0556 0x12c30d8103024a 0x169418240498cfe 0x40c0b98049026a)) (q (w 0x12633f80190116 0xc3418381130555 0x17633f808b025e 0x186c043815d0c99) (w 0x103c300857d00ba 0x22c33f80490caa 0x12632d8019078a 0x96202ec0730cb5))) (q (q (w 0xc12039c45b02e2 0x4cc09a82d10556 0x17632d808b00ba 0xc1c08e80710c99) (w 0x4bc00383a5055e 0x186a038c4d10116 0x17d4332807102ca 0x17432a840f0632)) (q (w 0x6402483c50cb6 0x1c60e8800a80bb 0x19dc268819f0069 0x4bc150864d002a) (w 0x26c0af407f854e 0xdc01181810016 0x11403f8639053e 0xa8404582fd05a2))))) (q (q (q (q (w 0x26c0054023825e 0x77407d8037813a 0xaac073829503a2 0x8c097808b0606) (w 0x2143bf864c8047 0xb2001c04f0006 0xe94001811d016e 0x195418c80070cca)) (q (w 0xf14045812f0046 0xa8c13340038032 0x2c407d83b7051a 0x67c1d080be8047) (w 0x199400a867709a2 0xb630d864d0702 0xe8401d8057017d 0x8c0168639089a))) (q (q (w 0x11432683810cca 0xbf416882cf059a 0x186c0458019054e 0x10c03840238006) (w 0x3ac07482670546 0xb602280b101f6 0x22c18181550555 0x1cc0f340238046)) (q (w 0x73c14a80f303ca 0xc04099813500b6 0x13c32a802305fe 0xc30d816d0272) (w 0xf1432d808b00ba 0x186a001c0190092 0x8dc0164023800e 0x45c023805b0c72)))) (q (q (q (w 0xc00c82a7022a 0xe94382403b8192 0x3ec03680e101b2 0x10e0648045005a) (w 0x99c02d81cf0545 0x11606480eb01ce 0x30a024c0c90525 0x7ec09481e90036)) (q (w 0x10c022805b0402 0x3dc07380e90192 0x124075826706a2 0x16c03380248037) (w 0xd2400d829b0522 0x3dc133800b069a 0x12407580e901ce 0x7430d803b0052))) (q (q (w 0x6400180150cee 0x2401b80090192 0x26001801d0c36 0xab401e80530c71) (w 0xeb42b1859d01c2 0x13c2fa8601010a 0x195412584d701e2 0x186c00c83c50012)) (q (w 0x542004c003003a 0x4c409d805b0192 0xc00e861b0012 0x8443ac86388037) (w 0x167415682fb00a6 0x17d430081710ac6 0x641e280f10436 0x49c001801d0c36))))))) (q (q (q (q (q (q (w 0x195426b824b0012 0x2600180010036 0x1b8411481310059 0xa9407e81570066) (w 0x7430d80190192 0x9d4326827f0c72 0x6e00180090002 0x2141d6803d00ed)) (q (w 0x6c32a84d7078e 0x193400f80010032 0x18e400e861b04ea 0xe001800904fe) (w 0x1dc40a3821d0f51 0x43401840098c72 0x4ac004815b037a 0x36c21b80270a96))) (q (q (w 0xc10b826901c2 0x19dc32d867f025e 0x1dc40ef4009802a 0x241e280a10033) (w 0x196c00180150cee 0x4dc0ea40098c9a 0x1dc40c1821d012a 0x1bb400dc4630c72)) (q (w 0x2c0018269086e 0x196c246809d0136 0x1a342bc856f0a72 0x1d8a005c0ad010a) (w 0x2c1e284eb002a 0x21434685370bf6 0x2632680030012 0x1d8c030826b0ee1)))) (q (q (q (w 0x1ac00180150cee 0x1932005c0090c9a 0x11bc0324025819e 0x1a0415382b30246) (w 0x5424d8677043e 0x21434685370b32 0xc00480250016 0xa42004c0c50c9a)) (q (w 0x1992005c1030256 0x50401083b90296 0x7240dd800b0caa 0x18e43b8821d03aa) (w 0x7432d8063091a 0x15b42bc856f02da 0x1d8c33b861b0492 0xc1a005c003002a))) (q (q (w 0x18c24681030256 0x12340b0800a8043 0x1ad430d801d0cb6 0x2632680090c36) (w 0x9e432d80a10c35 0x24005c275023a 0x2a405640098c9a 0x1934012c2490c72)) (q (w 0x15f400b8528804f 0x5d430083b3021e 0x1c1c375812102f6 0xc33b876300f6) (w 0x193400482bf0492 0x9cc0958655002a 0x9cc00380178012 0x9e0048003004e))))) (q (q (q (q (w 0x133c32a809f036d 0x85405682170256 0x9d408e865b000e 0x243268003004e) (w 0x9e3b18706800f 0x15b429b85fb002a 0x2432682790492 0x1e003861b0006)) (q (w 0x9cc00b86b50045 0x19340048007004a 0x1e326800b0006 0x177c01f846f0289) (w 0x1ec02a84370caa 0x126c10b8677099e 0x1dc431c8007002a 0x196c00e861b0006))) (q (q (w 0x133c21b87b28013 0x1c842bc85390376 0x19dc010821d0caa 0xc3b88639002a) (w 0x1c0048101091a 0x2424d86ec8013 0x46c092400b825a 0x18c080830b0d92)) (q (w 0x1c004800b091a 0x4ac33f83068013 0x19dc037865b025e 0x186c32a80fd002a) (w 0x1c1e282570436 0xc3b886390012 0x3342a080128017 0x91c2be857101ea)))) (q (q (q (w 0x1a041a280690c02 0xe543b180e509d6 0x54056865b06da 0x177c30d802f003e) (w 0x10435a85970b82 0x1c0018005078a 0x2600580090027 0x17c015400b84e6)) (q (w 0x62429f81b30502 0x442b482c30a4e 0x1804126824f0caa 0x874055807b0d96) (w 0x19dc3b180270152 0x242688007002a 0x2c00187710c72 0x4ac3dc86548017))) (q (q (w 0x180430d81670afa 0x9c031802f042a 0xc00080150cb6 0x260058009000e) (w 0x2a008c6b50c35 0x65a004c0090026 0x1d4036823901f2 0x164183820100b6)) (q (w 0x4bc0a981010292 0x1c10a8217009a 0x9fc32d82830c36 0xc31c8009002a) (w 0x125423781488017 0xd405d84390cfe 0x2c3fc85fd0a8e 0x5433b8763043a)))))) (q (q (q (q (q (w 0x9fc141865b0c36 0x2400380030c72 0x4e24d81608017 0x5ac32d40178016) (w 0x1c00b80218002 0x18a200bc00b0012 0xdb4042820704a6 0xf403b83c5072a)) (q (w 0x7c00a8763075a 0x1c00188370c36 0x5ac00b800b0012 0x840058009000e) (w 0xe00380090016 0x1934056827f00a1 0x1e32d86390006 0x34c057813d0395))) (q (q (w 0x494137826d0236 0x13c15386550246 0x133c1e78097008e 0x5424d82170cee) (w 0x7430d827f0006 0x1e31c865b000e 0x12c32a84d70221 0x3040b740098006)) (q (w 0x23c3e686650caa 0x17ec2bd853b091a 0x186c001807d0a6e 0x1934003848d0012) (w 0x17ec08f400b823a 0x2c0a387630a6e 0x5432686390006 0x1234060814e8017)))) (q (q (q (w 0x54c05982aa802f 0xe5c30d86c304de 0x58c11786550122 0x25c1e7810105e2) (w 0x5c332836d0006 0x860058007091a 0x524105801b0345 0x133c1618035086e)) (q (w 0x195430d85650ade 0x24c41785790726 0x1d8c102820d09d2 0x19dc31c80210ee2) (w 0x123404b83cf002a 0x2c00b86650006 0xa640774017800e 0x72c15580ed03fe))) (q (q (w 0x5a40a480b3015e 0x54c183826d04de 0xa0c30d86c304d2 0xbc431c8003002e) (w 0x1c0058101091a 0x44400140078026 0x193408e800709a2 0x2e00382730232)) (q (w 0x1952009c273000d 0x186c0b187b1045e 0x6d41e7804d0176 0x8540dd8677099e) (w 0x2c0038003002a 0x562005c6390026 0x600580070002 0x18e432d80790159))))) (q (q (q (q (w 0x62003c0030002 0x193400180010796 0x24008400b823a 0x4326811d0016) (w 0x2600a8677000e 0x53c059820b0195 0xe4137826d0292 0x40433f8015006a)) (q (w 0x2c12b861a8017 0x4002867f0012 0x1932002c0070c72 0x44415386650e46) (w 0x1c01a879d0632 0x1d042fa86b109a2 0x19dc0018001000a 0x260008011002a))) (q (q (w 0x195424c81af0ead 0x1ebc046809701ba 0xd405d843908e6 0x2408e82830c36) (w 0x1c31c80150cee 0x17d435885cf09a2 0x17f42a386010afa 0xc00080050e82)) (q (w 0x193413a800e800b 0x25c05a8395003e 0x40018015015a 0x196c00e861b000a) (w 0x4405080048007 0xa000c0030002 0x400680050142 0xa)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h30 h50 h62 h64 h92 h100 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u42 := (R (R (R Z4134 u50 50) u106 106) u114 114)
  have good : Claims4 f s2076657 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u71 Z1165 71),(R Z2456 u64 64),Z3879⟩,⟨(R u65 Z418 65),(R u26 Z1406 26),Z2841,(R u65 Z418 65)⟩,⟨Z702,Z1652,Z3247,Z702⟩,⟨Z902,Z2191,Z3574,Z902⟩⟩,⟨⟨(R u65 Z70 65),Z1199,Z2607,Z3960⟩,⟨(R (R Z491 u90 90) u106 106),Z1540,Z2903,(R (R Z491 u90 90) u106 106)⟩,⟨(R u71 Z748 71),(R u100 Z1850 100),(R Z3314 u126 126),(R u71 Z748 71)⟩,⟨Z961,(R u124 (R u100 Z2257 100) 124),Z3645,Z961⟩⟩,⟨⟨(R Z269 u5 5),Z1227,(R u124 (R u100 Z2681 100) 124),Z4009⟩,⟨(R Z541 u67 67),Z1568,(R u57 Z3010 57),(R Z541 u67 67)⟩,⟨Z782,(R u37 Z1906 37),Z3375,Z782⟩,⟨(R Z1018 u92 92),(R u62 Z2339 62),Z3718,(R Z1018 u92 92)⟩⟩,⟨⟨(R u7 Z336 7),Z1362,(R u62 Z2767 62),Z4078⟩,⟨(R Z598 u92 92),Z1591,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z598 u92 92)⟩,⟨Z804,(R (R Z2034 u36 36) u39 39),Z3469,Z804⟩,⟨Z1109,Z2394,Z3828,Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1172 71),Z2462,Z3883⟩,⟨(R u26 Z446 26),(R Z1469 u30 30),(R Z2855 u103 103),(R u26 Z446 26)⟩,⟨(R u7 Z713 7),Z1656,(R Z3262 u123 123),(R u7 Z713 7)⟩,⟨Z917,(R (R Z2217 u105 105) u123 123),Z3589,Z917⟩⟩,⟨⟨Z158,Z1209,Z2620,Z3973⟩,⟨Z503,Z1554,Z2910,Z503⟩,⟨Z761,(R u100 Z1865 100),Z3321,Z761⟩,⟨Z970,(R u100 Z2267 100),Z3665,Z970⟩⟩,⟨⟨Z290,(R u57 (R u26 Z1239 26) 57),(R u124 Z2691 124),Z4042⟩,⟨Z552,Z1574,(R u57 Z3014 57),Z552⟩,⟨Z790,(R u101 Z1933 101),Z3386,Z790⟩,⟨Z1023,(R u62 Z2343 62),Z3759,Z1023⟩⟩,⟨⟨(R u7 Z344 7),Z1366,Z2783,Z4143⟩,⟨Z631,Z1597,(R u62 (R (R Z3183 u30 30) u58 58) 62),Z631⟩,⟨(R u1 Z817 1),(R u100 Z2056 100),Z3515,(R u1 Z817 1)⟩,⟨Z1127,Z2414,Z3833,Z1127⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1182,Z2482,Z3940⟩,⟨(R u26 Z454 26),(R (R Z1495 u89 89) u125 125),Z2859,(R u26 Z454 26)⟩,⟨(R u7 Z722 7),(R u100 Z1751 100),(R u124 Z3297 124),(R u7 Z722 7)⟩,⟨Z928,(R (R Z2222 u105 105) u123 123),Z3611,Z928⟩⟩,⟨⟨Z181,Z1215,(R (R Z2642 u113 113) u123 123),Z3982⟩,⟨Z523,Z1558,(R u57 Z2922 57),Z523⟩,⟨Z771,(R u100 Z1869 100),Z3325,Z771⟩,⟨Z982,(R u37 Z2285 37),Z3689,Z982⟩⟩,⟨⟨(R u7 Z314 7),(R u57 Z1248 57),(R u37 Z2716 37),Z4046⟩,⟨Z569,Z1582,(R u62 (R u57 Z3106 57) 62),Z569⟩,⟨Z796,(R u101 Z1939 101),Z3433,Z796⟩,⟨Z1054,(R u62 Z2349 62),Z3786,Z1054⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2808,Z4149⟩,⟨(R Z675 u30 30),Z1606,Z3230,(R Z675 u30 30)⟩,⟨Z864,(R u57 (R u42 Z2074 42) 57),Z3534,Z864⟩,⟨(R u7 Z1135 7),Z2427,Z3866,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1191,Z2487,Z3953⟩,⟨(R u42 (R u26 Z460 26) 42),(R (R Z1499 u89 89) u125 125),(R Z2884 u64 64),(R u42 (R u26 Z460 26) 42)⟩,⟨(R u71 Z739 71),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u124 Z3307 124),(R u71 Z739 71)⟩,⟨Z950,Z2230,Z3616,Z950⟩⟩,⟨⟨(R u100 Z185 100),Z1222,Z2654,(R (R Z3993 u50 50) u114 114)⟩,⟨Z531,Z1563,(R u57 Z2926 57),Z531⟩,⟨Z776,(R u101 Z1891 101),Z3335,Z776⟩,⟨Z1000,Z2329,Z3710,Z1000⟩⟩,⟨⟨(R u71 Z330 71),(R (R u26 Z1312 26) u58 58),(R (R Z2748 u113 113) u125 125),Z4072⟩,⟨(R Z593 u92 92),Z1586,(R u57 Z3116 57),(R Z593 u92 92)⟩,⟨Z800,Z2025,Z3445,Z800⟩,⟨(R Z1102 u30 30),Z2385,Z3816,(R Z1102 u30 30)⟩⟩,⟨⟨(R u1 Z389 1),(R u26 Z1397 26),Z2817,(R (R Z4157 u50 50) u114 114)⟩,⟨Z697,(R Z1631 u64 64),(R Z3235 u64 64),Z697⟩,⟨(R u26 Z878 26),(R (R u42 Z2142 42) u58 58),Z3568,(R u26 Z878 26)⟩,⟨(R u7 Z1149 7),Z2435,Z3875,(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1167 71),(R Z2458 u64 64),Z3880⟩,⟨(R u65 Z424 65),(R u26 Z1408 26),Z2843,(R u65 Z424 65)⟩,⟨Z704,(R Z1653 u92 92),(R (R Z3258 u123 123) u125 125),Z704⟩,⟨(R (R Z912 u90 90) u114 114),Z2193,Z3575,(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z71 65),Z1200,Z2615,Z3963⟩,⟨Z493,(R (R Z1551 u90 90) u126 126),Z2906,Z493⟩,⟨(R u71 Z749 71),(R u100 Z1852 100),Z3317,(R u71 Z749 71)⟩,⟨(R Z966 u67 67),(R u100 Z2258 100),Z3651,(R Z966 u67 67)⟩⟩,⟨⟨Z285,Z1228,(R u124 Z2682 124),(R (R Z4011 u50 50) u114 114)⟩,⟨(R Z545 u67 67),Z1569,(R u57 Z3011 57),(R Z545 u67 67)⟩,⟨Z785,(R u37 Z1907 37),Z3382,Z785⟩,⟨(R Z1020 u92 92),(R u42 Z2340 42),Z3756,(R Z1020 u92 92)⟩⟩,⟨⟨(R u7 Z339 7),Z1363,(R u62 Z2768 62),Z4140⟩,⟨(R Z621 u5 5),Z1592,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),(R Z621 u5 5)⟩,⟨Z806,(R u100 Z2049 100),Z3488,Z806⟩,⟨Z1121,Z2401,Z3829,Z1121⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1174 71),Z2468,Z3884⟩,⟨(R u42 (R u26 Z450 26) 42),(R Z1470 u30 30),(R Z2856 u103 103),(R u42 (R u26 Z450 26) 42)⟩,⟨(R u7 Z714 7),(R Z1657 u92 92),(R (R Z3263 u123 123) u125 125),(R u7 Z714 7)⟩,⟨Z922,(R (R Z2219 u105 105) u123 123),Z3593,Z922⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),Z1210,Z2627,(R (R Z3974 u50 50) u114 114)⟩,⟨(R Z515 u3 3),Z1555,Z2911,(R Z515 u3 3)⟩,⟨Z764,(R u100 Z1866 100),Z3322,Z764⟩,⟨Z971,(R u124 Z2268 124),Z3666,Z971⟩⟩,⟨⟨Z293,(R u57 (R u26 Z1242 26) 57),(R u100 Z2692 100),Z4043⟩,⟨Z558,Z1579,(R u57 Z3015 57),Z558⟩,⟨Z791,(R u101 Z1934 101),Z3390,Z791⟩,⟨(R Z1044 u5 5),(R u62 Z2345 62),Z3762,(R Z1044 u5 5)⟩⟩,⟨⟨(R u71 Z365 71),Z1384,Z2795,Z4146⟩,⟨Z635,Z1598,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z635⟩,⟨(R u65 Z840 65),(R Z2061 u103 103),Z3519,(R u65 Z840 65)⟩,⟨Z1128,Z2415,Z3841,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1184,Z2483,Z3943⟩,⟨(R u42 (R u26 Z456 26) 42),(R (R Z1496 u89 89) u125 125),(R Z2880 u64 64),(R u42 (R u26 Z456 26) 42)⟩,⟨(R u7 Z723 7),(R (R (R Z1763 u97 97) u106 106) u114 114),Z3298,(R u7 Z723 7)⟩,⟨Z945,Z2223,Z3613,Z945⟩⟩,⟨⟨(R u100 Z182 100),Z1217,(R (R Z2644 u113 113) u123 123),Z3984⟩,⟨Z525,Z1559,(R u57 Z2923 57),Z525⟩,⟨Z772,(R u100 Z1870 100),Z3327,Z772⟩,⟨Z991,(R u37 Z2291 37),Z3696,Z991⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u26 Z1302 26),Z2722,Z4049⟩,⟨Z570,Z1583,(R u62 (R u57 Z3110 57) 62),Z570⟩,⟨Z797,(R u101 Z1940 101),Z3434,Z797⟩,⟨Z1076,(R (R Z2376 u106 106) u126 126),Z3787,Z1076⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1392 u92 92) u123 123),Z2811,Z4152⟩,⟨Z680,Z1614,(R Z3232 u64 64),Z680⟩,⟨(R u26 Z866 26),(R u42 Z2124 42),Z3563,(R u26 Z866 26)⟩,⟨(R u7 Z1137 7),(R Z2430 u103 103),Z3868,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1193,(R u57 Z2499 57),(R (R Z3954 u50 50) u114 114)⟩,⟨Z467,Z1528,Z2887,Z467⟩,⟨(R u71 Z740 71),(R u100 Z1799 100),(R u124 Z3308 124),(R u71 Z740 71)⟩,⟨Z952,(R u42 Z2236 42),Z3617,Z952⟩⟩,⟨⟨(R u100 Z186 100),Z1224,(R u124 Z2678 124),Z3994⟩,⟨Z535,Z1564,(R u57 Z2927 57),Z535⟩,⟨Z777,(R u101 Z1892 101),Z3337,Z777⟩,⟨Z1003,(R u42 Z2330 42),Z3713,Z1003⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R u26 Z1313 26) u30 30) u58 58),Z2753,(R (R Z4073 u50 50) u114 114)⟩,⟨(R Z595 u92 92),Z1588,(R u57 Z3117 57),(R Z595 u92 92)⟩,⟨Z801,Z2027,Z3447,Z801⟩,⟨Z1103,Z2388,Z3823,Z1103⟩⟩,⟨⟨(R u1 Z395 1),Z1399,Z2834,Z4158⟩,⟨Z699,(R (R Z1632 u30 30) u64 64),(R Z3236 u64 64),Z699⟩,⟨(R u26 Z881 26),(R (R u42 Z2143 42) u58 58),Z3569,(R u26 Z881 26)⟩,⟨(R u71 Z1158 71),Z2439,Z3876,(R u71 Z1158 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1169 71),(R Z2460 u64 64),Z3881⟩,⟨Z440,Z1411,Z2850,Z440⟩,⟨(R u7 Z707 7),(R Z1654 u92 92),(R (R Z3259 u123 123) u125 125),(R u7 Z707 7)⟩,⟨(R (R Z915 u90 90) u114 114),Z2203,Z3577,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨Z87,Z1201,Z2616,Z3965⟩,⟨Z496,(R (R Z1552 u90 90) u126 126),Z2907,Z496⟩,⟨(R u71 Z751 71),(R u100 Z1853 100),Z3318,(R u71 Z751 71)⟩,⟨(R Z968 u67 67),(R u124 Z2259 124),Z3661,(R Z968 u67 67)⟩⟩,⟨⟨Z287,Z1231,(R u100 Z2683 100),Z4012⟩,⟨Z546,Z1571,(R u57 Z3012 57),Z546⟩,⟨Z787,(R u37 Z1913 37),Z3384,Z787⟩,⟨(R Z1021 u92 92),(R u62 (R u42 Z2341 42) 62),Z3757,(R Z1021 u92 92)⟩⟩,⟨⟨(R u7 Z342 7),Z1364,(R u62 Z2773 62),(R (R Z4141 u50 50) u114 114)⟩,⟨(R Z625 u5 5),Z1594,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),(R Z625 u5 5)⟩,⟨Z808,(R u100 Z2054 100),Z3509,Z808⟩,⟨Z1123,(R Z2404 u39 39),Z3830,Z1123⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1175 71),Z2469,Z3886⟩,⟨(R u26 Z452 26),Z1487,(R Z2857 u103 103),(R u26 Z452 26)⟩,⟨(R u7 Z716 7),(R Z1658 u92 92),(R u124 Z3295 124),(R u7 Z716 7)⟩,⟨Z924,(R (R Z2220 u105 105) u123 123),Z3596,Z924⟩⟩,⟨⟨Z178,Z1212,Z2630,Z3975⟩,⟨(R Z519 u3 3),Z1556,(R u57 Z2919 57),(R Z519 u3 3)⟩,⟨Z768,(R u100 Z1867 100),Z3323,Z768⟩,⟨Z972,(R u124 (R u100 Z2269 100) 124),Z3668,Z972⟩⟩,⟨⟨(R u7 Z304 7),(R u57 (R u26 Z1244 26) 57),(R u124 (R u100 Z2693 100) 124),(R (R Z4044 u50 50) u114 114)⟩,⟨Z567,Z1580,(R u124 (R u122 Z3089 122) 124),Z567⟩,⟨Z794,(R u101 Z1936 101),Z3427,Z794⟩,⟨(R Z1046 u5 5),(R u62 (R u42 Z2346 42) 62),Z3763,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2804 u114 114) u126 126),(R (R Z4147 u50 50) u114 114)⟩,⟨(R Z647 u69 69),Z1603,Z3211,(R Z647 u69 69)⟩,⟨(R u65 Z849 65),(R u57 (R u42 Z2067 42) 57),Z3524,(R u65 Z849 65)⟩,⟨Z1129,Z2418,Z3854,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1187,Z2484,Z3945⟩,⟨(R u26 Z457 26),(R Z1497 u125 125),(R Z2881 u64 64),(R u26 Z457 26)⟩,⟨(R u7 Z725 7),Z1765,Z3299,(R u7 Z725 7)⟩,⟨Z947,(R u42 Z2224 42),Z3614,Z947⟩⟩,⟨⟨(R u100 Z183 100),Z1219,(R (R Z2646 u113 113) u123 123),Z3991⟩,⟨Z526,Z1560,(R u57 Z2924 57),Z526⟩,⟨Z774,(R u37 Z1875 37),Z3328,Z774⟩,⟨Z992,(R u101 Z2304 101),Z3707,Z992⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u26 Z1310 26) u30 30) u58 58),(R u101 Z2729 101),(R (R Z4059 u50 50) u114 114)⟩,⟨Z572,Z1584,(R u62 (R u57 Z3111 57) 62),Z572⟩,⟨Z798,Z1957,Z3437,Z798⟩,⟨(R Z1098 u30 30),(R (R Z2380 u106 106) u126 126),Z3789,(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 Z370 71),(R u26 Z1395 26),Z2813,(R (R Z4153 u50 50) u114 114)⟩,⟨Z682,(R (R Z1628 u30 30) u64 64),(R Z3233 u64 64),Z682⟩,⟨(R u26 Z869 26),(R (R u42 Z2138 42) u58 58),Z3564,(R u26 Z869 26)⟩,⟨(R u7 Z1143 7),(R Z2432 u103 103),Z3873,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1195,(R u57 Z2503 57),Z3955⟩,⟨Z477,Z1529,Z2892,Z477⟩,⟨(R u71 Z742 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u124 Z3309 124),(R u71 Z742 71)⟩,⟨Z956,(R u100 Z2254 100),Z3619,Z956⟩⟩,⟨⟨(R u100 Z187 100),Z1225,(R u100 Z2679 100),Z3995⟩,⟨Z538,Z1565,(R u57 Z2928 57),Z538⟩,⟨Z778,(R u101 Z1901 101),Z3339,Z778⟩,⟨Z1015,(R u62 Z2332 62),Z3715,Z1015⟩⟩,⟨⟨Z334,(R (R (R u26 Z1314 26) u30 30) u58 58),(R u62 Z2755 62),Z4074⟩,⟨(R Z596 u92 92),Z1589,(R u57 Z3118 57),(R Z596 u92 92)⟩,⟨Z802,Z2031,Z3449,Z802⟩,⟨Z1105,Z2389,Z3826,Z1105⟩⟩,⟨⟨(R u1 Z398 1),Z1402,Z2837,Z4161⟩,⟨Z700,Z1641,Z3245,Z700⟩,⟨(R Z887 u50 50),Z2170,Z3570,(R Z887 u50 50)⟩,⟨(R u71 Z1161 71),Z2440,Z3877,(R u71 Z1161 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1171 71),(R Z2461 u64 64),Z3882⟩,⟨(R u26 Z443 26),Z1447,(R Z2853 u103 103),(R u26 Z443 26)⟩,⟨(R u7 Z710 7),(R Z1655 u92 92),(R (R Z3260 u123 123) u125 125),(R u7 Z710 7)⟩,⟨(R (R Z916 u90 90) u114 114),Z2205,Z3579,(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z141,Z1202,Z2619,Z3972⟩,⟨Z499,Z1553,Z2908,Z499⟩,⟨Z758,(R u100 Z1854 100),Z3319,Z758⟩,⟨(R Z969 u67 67),(R u124 (R u100 Z2266 100) 124),Z3663,(R Z969 u67 67)⟩⟩,⟨⟨Z288,Z1233,(R u124 (R u100 Z2690 100) 124),Z4035⟩,⟨Z549,Z1572,(R u57 Z3013 57),Z549⟩,⟨Z788,(R u101 Z1932 101),Z3385,Z788⟩,⟨(R Z1022 u92 92),(R u42 Z2342 42),Z3758,(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 Z343 7),Z1365,(R Z2776 u50 50),Z4142⟩,⟨Z628,Z1595,(R (R u62 (R Z3182 u30 30) 62) u64 64),Z628⟩,⟨(R u1 Z814 1),(R u100 Z2055 100),Z3512,(R u1 Z814 1)⟩,⟨Z1126,Z2411,Z3832,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1177,Z2481,Z3939⟩,⟨(R u42 Z453 42),(R Z1494 u89 89),(R Z2858 u103 103),(R u42 Z453 42)⟩,⟨(R u7 Z720 7),Z1712,(R u124 Z3296 124),(R u7 Z720 7)⟩,⟨Z926,(R Z2221 u123 123),Z3610,Z926⟩⟩,⟨⟨(R u100 Z180 100),Z1213,(R (R Z2641 u113 113) u123 123),Z3979⟩,⟨Z522,Z1557,(R u57 Z2921 57),Z522⟩,⟨Z770,(R u100 Z1868 100),Z3324,Z770⟩,⟨Z981,(R u37 Z2278 37),Z3670,Z981⟩⟩,⟨⟨(R u7 Z305 7),(R u57 (R u26 Z1245 26) 57),(R u37 Z2710 37),Z4045⟩,⟨Z568,Z1581,(R u124 (R (R Z3103 u92 92) u123 123) 124),Z568⟩,⟨Z795,(R u101 Z1937 101),Z3432,Z795⟩,⟨Z1051,(R u62 (R u42 Z2348 42) 62),Z3784,Z1051⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2806,Z4148⟩,⟨Z652,Z1604,Z3225,Z652⟩,⟨(R (R Z859 u89 89) u113 113),(R u57 (R u42 Z2070 42) 57),Z3531,(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1132 7),Z2420,Z3861,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1189,Z2486,Z3952⟩,⟨(R u42 (R u26 Z459 26) 42),(R (R Z1498 u89 89) u125 125),(R Z2883 u64 64),(R u42 (R u26 Z459 26) 42)⟩,⟨(R u71 Z736 71),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z3300,(R u71 Z736 71)⟩,⟨Z948,(R u42 Z2227 42),Z3615,Z948⟩⟩,⟨⟨Z184,Z1220,Z2647,Z3992⟩,⟨Z529,Z1562,(R u57 Z2925 57),Z529⟩,⟨Z775,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3333,Z775⟩,⟨Z996,(R u101 Z2311 101),Z3708,Z996⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u26 Z1311 26) u30 30) u58 58),(R u101 Z2742 101),Z4071⟩,⟨Z574,Z1585,(R u62 (R u57 Z3112 57) 62),Z574⟩,⟨Z799,Z2011,Z3439,Z799⟩,⟨(R Z1100 u30 30),Z2382,Z3801,(R Z1100 u30 30)⟩⟩,⟨⟨Z386,(R u26 Z1396 26),Z2815,(R (R Z4154 u50 50) u114 114)⟩,⟨Z687,(R (R Z1629 u30 30) u64 64),(R Z3234 u64 64),Z687⟩,⟨(R u26 Z875 26),(R (R u42 Z2140 42) u58 58),Z3566,(R u26 Z875 26)⟩,⟨(R u7 Z1145 7),(R Z2434 u103 103),Z3874,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1197,Z2594,Z3959⟩,⟨(R (R Z490 u90 90) u106 106),Z1534,Z2894,(R (R Z490 u90 90) u106 106)⟩,⟨(R u71 Z745 71),(R u100 Z1849 100),Z3310,(R u71 Z745 71)⟩,⟨Z958,(R u124 Z2255 124),Z3620,Z958⟩⟩,⟨⟨(R Z188 u67 67),Z1226,Z2680,Z3998⟩,⟨(R Z540 u67 67),Z1566,(R (R u57 Z2929 57) u58 58),(R Z540 u67 67)⟩,⟨Z780,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3352,Z780⟩,⟨(R Z1017 u92 92),(R u62 (R u42 Z2335 42) 62),Z3716,(R Z1017 u92 92)⟩⟩,⟨⟨(R u7 Z335 7),Z1341,(R u62 Z2762 62),Z4075⟩,⟨(R Z597 u92 92),Z1590,(R u62 Z3166 62),(R Z597 u92 92)⟩,⟨Z803,(R (R Z2033 u36 36) u39 39),Z3458,Z803⟩,⟨Z1107,Z2392,Z3827,Z1107⟩⟩,⟨⟨(R u65 Z415 65),(R u26 Z1405 26),Z2839,Z4164⟩,⟨Z701,Z1642,Z3246,Z701⟩,⟨Z891,Z2175,Z3572,Z891⟩,⟨(R u71 Z1163 71),Z2442,Z3878,(R u71 Z1163 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
