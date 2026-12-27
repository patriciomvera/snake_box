import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2486094 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1597504) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1564735) (lf 7181492323) (lf 3326223)) (node (node (lf 84022336846697872777953286) (lf 131955623329876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 119310502125705) (lf 136905372803273) (lf 3359067)) (node (lf 2886000675) (lf 1744981) (lf 16175194289) (lf 11274616839)) (node (lf 16040583343) (lf 8265118743802991411352) (lf 8389615707) (lf 100066832859176))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 140200551833759) (lf 9003074085041039229124) (lf 3326251)) (node (node (lf 119307280507017) (lf 139653010145376) (lf 119307280507017) (lf 119307280507017)) (lf 1925315) (lf 68726792478765) (lf 3359079)) (node (lf 56628540153895) (lf 103367511432038939215052822) (lf 811059) (lf 15033171975)) (node (lf 132503030800529) (lf 68725987057749) (lf 1711436586065690716) (lf 139649252048936))) (node (node (node (lf 1433735) (lf 13893173320) (lf 1433735) (lf 1433735)) (lf 55530505183301) (lf 1071984270166769830) (lf 3506497)) (node (lf 4228128799) (lf 909391) (lf 132507057627309) (lf 3539313)) (node (lf 15637749927) (lf 66526963769431) (lf 991349) (lf 102264782405656)) (node (lf 4228309015) (lf 53332690034719) (lf 1148555359906676926) (lf 102266795671606))) (node (node (node (lf 1237139) (lf 15301640271) (lf 1237139) (lf 1237139)) (lf 98530627489893313900199942) (lf 66528037642313) (lf 3342667)) (node (lf 53328528777241) (lf 123709085524113) (lf 140203773452463) (lf 3391869)) (node (lf 1351139265060642828) (lf 123709622509769) (lf 8121147447) (lf 92369446043676)) (node (lf 335897) (lf 53332690018337) (lf 3187075) (lf 12482773050)))) (node (node (node (node (lf 1597587) (lf 14227767360) (lf 1597587) (lf 1597587)) (lf 69823350956063) (lf 15369789603) (lf 3326231)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 8560226109437932765320) (lf 8855486620552901755048) (lf 3408225)) (node (lf 1859747) (lf 12544200349672429731908) (lf 1007733) (lf 12214919222)) (node (lf 62126769446959) (lf 104576584825608357357961242) (lf 8523833403) (lf 13087604776))) (node (node (node (lf 110512261177481) (lf 15033983072) (lf 110512261177481) (lf 110512261177481)) (lf 4362477601) (lf 61029942616135) (lf 3391797)) (node (node (lf 10404368998033204142098) (lf 138553766936676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6241787981) (lf 68727060930637) (lf 3506535)) (node (lf 127004935774371) (lf 122609976533143) (lf 2007267) (lf 15435874311)) (node (lf 483379) (lf 68725987057693) (lf 2089087) (lf 11543273516))) (node (node (node (lf 5435957261) (lf 125357748158536) (lf 5435957261) (lf 5435957261)) (lf 55531042086981) (lf 66527500755045) (lf 3227973)) (node (lf 6375596055) (lf 1958095) (lf 1957999) (lf 3539315)) (node (lf 15637749897) (lf 53332287332425) (lf 7852564565) (lf 109961363914776)) (node (lf 104465887019158) (lf 69825364451415) (lf 17114800369) (lf 109963377180726))) (node (node (node (lf 10403111059) (lf 16107044943) (lf 10403111059) (lf 10403111059)) (lf 8486430125394151096454) (lf 128108608659657) (lf 3391829)) (node (lf 53330676293649) (lf 1728595) (lf 1974385) (lf 3506557)) (node (lf 3288719399) (lf 119311441666201) (lf 7986798679) (lf 13087506460)) (node (lf 1531963) (lf 12986944728738600517712) (lf 3326211) (lf 12482895930)))) (node (node (node (node (lf 4630618117) (lf 15435874368) (lf 4630618117) (lf 4630618117)) (lf 69823216672815) (lf 107598678076773038304280644) (lf 3522845)) (node (node (lf 7895918115861830975622) (lf 136353804124246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12175328519692063703106) (lf 16040960235) (lf 3514795)) (node (lf 15369314467) (lf 12544308438262711230532) (lf 1007735) (lf 1105984)) (node (lf 62126769446953) (lf 14698569883) (lf 16980598971) (lf 116559507521576))) (node (node (node (lf 253969) (lf 15436636262) (lf 253969) (lf 253969)) (lf 680003) (lf 108203214782563847118569510) (lf 3522869)) (node (node (lf 981871590655615122) (lf 138553901154406) (lf 981871590655615122) (lf 981871590655615122)) (lf 5167947789) (lf 68726792233005) (lf 3285391)) (node (lf 127005875298467) (lf 999917878962077846) (lf 2056403) (lf 16643981319)) (node (lf 3959840787) (lf 123709890978005) (lf 14093884496544902529086) (lf 117659287601196))) (node (node (node (lf 5436219409) (lf 138551887888456) (lf 5436219409) (lf 5436219409)) (lf 117111747322053) (lf 62129454243881) (lf 3375433)) (node (lf 10671579287) (lf 62128917192781) (lf 62129856897071) (lf 3424633)) (node (lf 32438747488291) (lf 48933972287513) (lf 16712114405) (lf 117657945423896)) (node (lf 532535) (lf 123710025162911) (lf 16980582625) (lf 117659958689846))) (node (node (node (lf 14295441555) (lf 16912449615) (lf 14295441555) (lf 14295441555)) (lf 48933703852101) (lf 136904835915977) (lf 3539285)) (node (lf 123705863954589) (lf 6107619411) (lf 62129856716849) (lf 3408255)) (node (lf 4228243495) (lf 136903762026697) (lf 13872496543863466164312) (lf 123155772080156)) (node (lf 12550774941) (lf 12986944727638820388896) (lf 3482023) (lf 123157785346106)))) (node (node (node (node (lf 1122439) (lf 17046683712) (lf 1122439) (lf 1122439)) (lf 140200551866551) (lf 13134604257418583777348) (lf 3227943)) (node (node (lf 10330573015638421454856) (lf 126458870415456) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1925325) (lf 1941613) (lf 3424613)) (node (lf 15302230178) (lf 52232775721031) (lf 1007715) (lf 14227767303)) (node (lf 97318524526761) (lf 53332555816989) (lf 2072701) (lf 126455112319016))) (node (node (node (lf 1187975) (lf 16644595832) (lf 1187975) (lf 1187975)) (lf 1728707) (lf 131407143526599) (lf 3350935)) (node (node (lf 1279072873855819788) (lf 139654083887216) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 15906480325) (lf 139104396091621) (lf 3441009)) (node (lf 1384489) (lf 48934106603593) (lf 2007157) (lf 85772107743256)) (node (lf 12550824099) (lf 9298167940976811278492) (lf 17114816703) (lf 131952938975276))) (node (node (node (lf 14027202705) (lf 14362001487) (lf 14027202705) (lf 14027202705)) (lf 1026932878649893058) (lf 62129454227497) (lf 3490121)) (node (lf 14966841503) (lf 62128917192721) (lf 110621361578709332567638062) (lf 3539321)) (node (lf 10994736874783114616866) (lf 103972048137830297584173080) (lf 16443547861) (lf 131951596797976)) (node (lf 4362526745) (lf 9371950412022486253726) (lf 139654890193120) (lf 131953610063926))) (node (node (node (lf 14228357272) (lf 117661971955796) (lf 14228357272) (lf 14228357272)) (lf 99135754527523827993837576) (lf 132506789388457) (lf 3473751)) (node (lf 123705863938193) (lf 14295916691) (lf 13577312605488242360368) (lf 3539327)) (node (lf 16040468655) (lf 123709622395033) (lf 136905574121688) (lf 136349911810076)) (node (lf 12483657884) (lf 1859683) (lf 3211535) (lf 136351925076026))))) (node (node (node (node (node (lf 1204359) (lf 13422362688) (lf 1204359) (lf 1204359)) (lf 69823350956091) (lf 6913024035) (lf 3211543)) (node (node (lf 100615582834835) (lf 136353669906516) (lf 100615582834835) (lf 100615582834835)) (lf 128106595147913) (lf 136905372803241) (lf 3211615)) (node (lf 1368227) (lf 48933972369477) (lf 16174948529) (lf 11275395112)) (node (lf 1450033) (lf 8255152219) (lf 8389615675) (lf 102265856147496))) (node (node (node (lf 40134926016521) (lf 14362001475) (lf 40134926016521) (lf 40134926016521)) (lf 1144019321196232862) (lf 1892455) (lf 3522861)) (node (node (lf 972865490711134344) (lf 126459138850916) (lf 972865490711134344) (lf 972865490711134344)) (lf 1925339) (lf 68727060930661) (lf 3408231)) (node (lf 56628540203047) (lf 103367511432038389123694614) (lf 679987) (lf 15033491552)) (node (lf 1080961229026328720) (lf 53332555767837) (lf 14020088513050675347548) (lf 100067101294636))) (node (node (node (lf 927837191354318982) (lf 116561655005256) (lf 927837191354318982) (lf 927837191354318982)) (lf 55531042054213) (lf 1071983720075411622) (lf 3522881)) (node (lf 6375612447) (lf 1712335) (lf 139104127590605) (lf 3359091)) (node (lf 97318121824393) (lf 53332287348761) (lf 8389566565) (lf 10201071640)) (node (lf 105015642742935) (lf 69825498701911) (lf 17114833145) (lf 12214337590))) (node (node (node (lf 1269907) (lf 15302516836) (lf 1269907) (lf 1269907)) (lf 98531217785703672605851654) (lf 66528037642281) (lf 3178833)) (node (lf 35736342732817) (lf 132505178546321) (lf 8855513644349823500462) (lf 3416479)) (node (lf 1417387) (lf 136904298930391) (lf 8523800679) (lf 100066027552796)) (node (lf 991273) (lf 53332555800657) (lf 3195139) (lf 12482797626)))) (node (node (node (node (lf 1597603) (lf 14362001472) (lf 1597603) (lf 1597603)) (lf 69823216705591) (lf 15772475619) (lf 3408153)) (node (node (lf 100615985488019) (lf 125358687682646) (lf 100615985488019) (lf 100615985488019)) (lf 8560262138234951729288) (lf 1925227) (lf 3440993)) (node (lf 11476983971) (lf 12544308438262711230546) (lf 958563) (lf 12482723847)) (node (lf 62125695672361) (lf 14967087323) (lf 8255266875) (lf 109962437656616))) (node (node (node (lf 110512261243017) (lf 15301640259) (lf 110512261243017) (lf 110512261243017)) (lf 1441187619047604256) (lf 108203214782563847118798918) (lf 3424565)) (node (node (lf 10404369013426501148690) (lf 139653278580836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7315529805) (lf 68727060930605) (lf 3539303)) (node (lf 100617059377319) (lf 999917878962176198) (lf 2007251) (lf 15436144742)) (node (lf 417827) (lf 68725718556749) (lf 69827243663455) (lf 109962706092076))) (node (node (node (lf 3288473609) (lf 126457259802696) (lf 3288473609) (lf 3288473609)) (lf 55531042021381) (lf 57731273498697) (lf 3211591)) (node (lf 6375858207) (lf 1712209) (lf 62129856929895) (lf 3252619)) (node (lf 1044931881915957384) (lf 66526963769429) (lf 958565) (lf 10201194520)) (node (lf 100617260679318) (lf 69825364418591) (lf 17114800353) (lf 12214460470))) (node (node (node (lf 14161207443) (lf 16107823216) (lf 14161207443) (lf 14161207443)) (lf 8486466157489704943750) (lf 128108608659625) (lf 3424597)) (node (lf 87045020344130017658339344) (lf 5839167571) (lf 62129856946257) (lf 3539325)) (node (lf 4228259887) (lf 136903762043033) (lf 7986798647) (lf 109961632350236)) (node (lf 11585104751532957909034) (lf 12986944728738600517664) (lf 3350935) (lf 13893058618)))) (node (node (node (node (lf 188423) (lf 16107044928) (lf 188423) (lf 188423)) (lf 96111964126363120197550110) (lf 13134604257418583777378) (lf 3178785)) (node (node (lf 7896026205551422750854) (lf 138552827412566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1695949) (lf 16040943843) (lf 3539297)) (node (lf 15369347235) (lf 119311307530437) (lf 974947) (lf 1597575)) (node (lf 62125695639569) (lf 1810525) (lf 17114816699) (lf 117659019165736))) (node (node (node (lf 385041) (lf 16107044931) (lf 385041) (lf 385041)) (lf 811075) (lf 108203214782563297027211302) (lf 3359035)) (node (node (lf 1286173) (lf 139653412798566) (lf 1286173) (lf 1286173)) (lf 7315628109) (lf 132507057873069) (lf 3309935)) (node (lf 127005875364007) (lf 999917328870719638) (lf 1859763) (lf 16644104312)) (node (lf 12550856883) (lf 139103053766869) (lf 14093884496544902398014) (lf 123156845821996))) (node (node (node (lf 14026940553) (lf 139651399532616) (lf 14026940553) (lf 14026940553)) (lf 125908377215173) (lf 66527500755017) (lf 3408201)) (node (lf 14966579355) (lf 62128917192777) (lf 69826572574767) (lf 3449251)) (node (lf 58827831894059) (lf 66526963769417) (lf 16712114389) (lf 123155503644696)) (node (lf 450601) (lf 140202699579551) (lf 16980517089) (lf 123157516910646))) (node (node (node (lf 14295474323) (lf 16913129596) (lf 14295474323) (lf 14295474323)) (lf 57729796874309) (lf 136904835915945) (lf 3359063)) (node (lf 123705863954585) (lf 5839151123) (lf 13577312605488510992464) (lf 3441023)) (node (lf 7449468967) (lf 119311307448473) (lf 16712114409) (lf 125354795368476)) (node (lf 16980074669) (lf 15101321425) (lf 3514795) (lf 125356808634426)))) (node (node (node (node (lf 1237127) (lf 13423370312) (lf 1237127) (lf 1237127)) (lf 140200551866543) (lf 128108474425541) (lf 3408169)) (node (node (lf 10805780631) (lf 131956428636256) (lf 10805780631) (lf 10805780631)) (lf 1794255) (lf 62129722712165) (lf 3457381)) (node (lf 15302230184) (lf 103367511432038939215151174) (lf 1007699) (lf 14228185172)) (node (lf 132503030849705) (lf 68725718605909) (lf 14020088513050675347548) (lf 131952670539816))) (node (node (node (lf 1302673) (lf 16913031292) (lf 1302673) (lf 1302673)) (lf 1859779) (lf 1071984270166999238) (lf 3375425)) (node (node (lf 1286299) (lf 138555109113976) (lf 1286299) (lf 1286299)) (lf 663631) (lf 132507057823949) (lf 3457393)) (node (lf 10920940892388331929608) (lf 66526426882133) (lf 8389599349) (lf 92369177608216)) (node (lf 12550824083) (lf 1826911) (lf 17114718431) (lf 136350985551916))) (node (node (node (lf 7674638256168252833928) (lf 14362992726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1026937276964839618) (lf 66527500738633) (lf 3162443)) (node (lf 1318945) (lf 101553901283135817486237712) (lf 140203907735783) (lf 3187075)) (node (lf 1053937981860438178) (lf 123709622509781) (lf 8523817079) (lf 136349643374616)) (node (lf 532521) (lf 1843297) (lf 139654890127584) (lf 136351656640566))) (node (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 99135754527527676485877768) (lf 136904835899593) (lf 3490135)) (node (lf 123705863905425) (lf 14698602707) (lf 13577312604388730732592) (lf 10200743943)) (node (lf 11745452199) (lf 136904298930329) (lf 2056315) (lf 138548935098396)) (node (lf 16912957612) (lf 6913040483) (lf 3244303) (lf 138550948364346))))) (node (node (node (node (node (lf 1335431) (lf 647232) (lf 1335431) (lf 1335431)) (lf 69823350956087) (lf 15504023779) (lf 3227927)) (node (node (lf 118207768879251) (lf 138552693194836) (lf 118207768879251) (lf 118207768879251)) (lf 8560262142083443769540) (lf 132506789159081) (lf 3318163)) (node (lf 1400995) (lf 51133264076869) (lf 8892402629997261095088) (lf 11543085063)) (node (lf 62125695688749) (lf 6241869851) (lf 8523833451) (lf 11274813480))) (node (node (node (lf 92919001391241) (lf 14362894422) (lf 92919001391241) (lf 92919001391241)) (lf 4362592305) (lf 61029942616163) (lf 3178801)) (node (node (lf 32437673631771) (lf 131956697071716) (lf 32437673631771) (lf 32437673631771)) (lf 1053962173398220994) (lf 62129722662989) (lf 3424615)) (node (lf 88858040197222780681601030) (lf 119311441748119) (lf 111830139851395718072385586) (lf 15301640199)) (node (lf 1466419) (lf 68725987057741) (lf 1711436585663037532) (lf 102266124582956))) (node (node (node (lf 1187857) (lf 117661166649416) (lf 1187857) (lf 1187857)) (lf 46734143692805) (lf 1908841) (lf 3547567)) (node (lf 4228112411) (lf 1695943) (lf 139104127393965) (lf 3391859)) (node (lf 128104447402121) (lf 66526426882121) (lf 8389566549) (lf 10201096216)) (node (lf 855784546461073558) (lf 53332690001951) (lf 17114833137) (lf 12214362166))) (node (node (node (lf 1466515) (lf 15435874383) (lf 1466515) (lf 1466515)) (lf 127008023060679) (lf 62129453998121) (lf 3211601)) (node (lf 53328528777233) (lf 132506252353681) (lf 9372026984762365821102) (lf 3441021)) (node (lf 1450157) (lf 123709622509721) (lf 8523800663) (lf 102265050841116)) (node (lf 991257) (lf 53332555735073) (lf 3227907) (lf 13087752250)))) (node (node (node (node (lf 106663500726406) (lf 15033172032) (lf 106663500726406) (lf 106663500726406)) (lf 69823216705583) (lf 15504007331) (lf 3195163)) (node (node (lf 118209782145171) (lf 126458199326806) (lf 118209782145171) (lf 118209782145171)) (lf 8560262142083443769480) (lf 7449960491) (lf 3473761)) (node (lf 15235080355) (lf 12544308436063486623812) (lf 958547) (lf 12483354682)) (node (lf 62126769446957) (lf 16846151899) (lf 17114833147) (lf 11274936360))) (node (node (node (lf 900812294115631238) (lf 15302418532) (lf 900812294115631238) (lf 900812294115631238)) (lf 565315) (lf 108203214782563847118798886) (lf 3473717)) (node (node (lf 102815008792731) (lf 131956831289446) (lf 102815008792731) (lf 102815008792731)) (lf 6241755205) (lf 68726792429645) (lf 3359083)) (node (lf 127005338443943) (lf 999917878962176150) (lf 2007219) (lf 16107044871)) (node (lf 417811) (lf 68725718556701) (lf 69826438225983) (lf 13892943916))) (node (node (node (lf 5435957257) (lf 131954818023496) (lf 5435957257) (lf 5435957257)) (lf 97926681079912863791333380) (lf 66528037642343) (lf 3227975)) (node (lf 10805829783) (lf 53331750395977) (lf 69826572574827) (lf 3375481)) (node (lf 1400875) (lf 53332287332377) (lf 958549) (lf 13892780056)) (node (lf 104465886920854) (lf 105785658228184424664121374) (lf 17114734817) (lf 13893025846))) (node (node (node (lf 14161240211) (lf 16643981391) (lf 14161240211) (lf 14161240211)) (lf 1646665) (lf 136905372803303) (lf 3473749)) (node (lf 87046200935750735069642768) (lf 6107603027) (lf 62129856946225) (lf 3359103)) (node (lf 7449485359) (lf 136904298930389) (lf 7986667575) (lf 116558702215196)) (node (lf 11585104751532957909018) (lf 12986944728738600452128) (lf 3416479) (lf 116560715481146)))) (node (node (node (node (lf 319495) (lf 16643981376) (lf 319495) (lf 319495)) (lf 105015911309487) (lf 13134604255219359170628) (lf 3211553)) (node (node (lf 1253401) (lf 139652339056726) (lf 1253401) (lf 1253401)) (lf 1679555) (lf 16846282987) (lf 3375461)) (node (lf 15369347241) (lf 9003002018649834406084) (lf 974931) (lf 13422878792)) (node (lf 62126769446929) (lf 53332555817045) (lf 16846250171) (lf 123156577386536))) (node (node (node (lf 385055) (lf 16107724912) (lf 385055) (lf 385055)) (lf 1614019) (lf 128108608643239) (lf 3522875)) (node (node (lf 51129505521677) (lf 136355548954736) (lf 51129505521677) (lf 51129505521677)) (lf 7315496973) (lf 139104127639781) (lf 3375473)) (node (lf 8486285992611741450374) (lf 1777753) (lf 1728691) (lf 16912539772)) (node (lf 12282388643) (lf 123709890928845) (lf 14093884496544365527102) (lf 125355869110316))) (node (node (node (lf 11879587985) (lf 14227767375) (lf 11879587985) (lf 11879587985)) (lf 125908377247941) (lf 66528037642341) (lf 3424585)) (node (lf 12819095703) (lf 53331750363153) (lf 69826438324327) (lf 3473785)) (node (lf 58827831861283) (lf 53332287234073) (lf 16980549861) (lf 125354526933016)) (node (lf 450585) (lf 8265145767599913156766) (lf 16712081633) (lf 125356540198966))) (node (node (node (lf 14295474329) (lf 17046683727) (lf 14295474329) (lf 14295474329)) (lf 44535120437257) (lf 128108608430249) (lf 3408215)) (node (lf 88521223381137) (lf 14430150867) (lf 13577312605488510992432) (lf 3473791)) (node (lf 7449600047) (lf 136903762026649) (lf 16712114393) (lf 126454307012636)) (node (lf 16980074653) (lf 15101321377) (lf 3547567) (lf 126456320278586)))) (node (node (node (node (lf 1368199) (lf 1695939) (lf 1368199) (lf 1368199)) (lf 140200551866527) (lf 15369789637) (lf 3195179)) (node (node (lf 10268893321) (lf 136354475212896) (lf 10268893321) (lf 10268893321)) (lf 1925327) (lf 68727060930667) (lf 3506533)) (node (lf 1368103) (lf 103367511432038939215151126) (lf 1007667) (lf 14362001415)) (node (lf 97318390276241) (lf 68725718605853) (lf 1711436586065756268) (lf 136350717116456))) (node (node (node (lf 1433745) (lf 17046683715) (lf 1433745) (lf 1433745)) (lf 1613893) (lf 1071984270166999206) (lf 3408193)) (node (node (lf 14832345243) (lf 139654620758136) (lf 14832345243) (lf 14832345243)) (lf 647239) (lf 132507057823917) (lf 3482023)) (node (lf 11879653543) (lf 48934106603545) (lf 8121131109) (lf 94568200896536)) (node (lf 20670480434) (lf 53332690034775) (lf 17114718399) (lf 138550008840236))) (node (node (node (lf 1204243) (lf 15033172047) (lf 1204243) (lf 1204243)) (lf 1630279) (lf 66527500738601) (lf 3195211)) (node (lf 53328528793629) (lf 101553901350691461298487312) (lf 132507192058031) (lf 3219847)) (node (lf 1417261) (lf 136903762043093) (lf 8121147495) (lf 138548666662936)) (node (lf 532505) (lf 53332690051153) (lf 138555110064352) (lf 138550679928886))) (node (node (node (lf 47830836387863) (lf 125358553464916) (lf 47830836387863) (lf 47830836387863)) (lf 99135754527527676485861384) (lf 136904835899561) (lf 3539287)) (node (lf 1008894837821505680) (lf 14430134419) (lf 16175194349) (lf 10201653272)) (node (lf 12819226791) (lf 136903761928345) (lf 8523849851) (lf 139648446742556)) (node (lf 16912957596) (lf 7181475939) (lf 3260687) (lf 139650460008506))))) (node (node (node (node (node (lf 1335443) (lf 1695808) (lf 1335443) (lf 1335443)) (lf 69823350956079) (lf 15772459235) (lf 3277079)) (node (node (lf 100615985504407) (lf 139652204838996) (lf 100615985504407) (lf 100615985504407)) (lf 7969930299079227113608) (lf 136904835670185) (lf 3375457)) (node (lf 1466531) (lf 102762974726248130400632900) (lf 974965) (lf 12214255623)) (node (lf 62125695688745) (lf 6376087579) (lf 8523833435) (lf 11274838056))) (node (node (node (lf 110511187435657) (lf 15033172035) (lf 110511187435657) (lf 110511187435657)) (lf 4362592289) (lf 57731273482311) (lf 3375413)) (node (node (lf 50031738724379) (lf 136354743648356) (lf 50031738724379) (lf 50031738724379)) (lf 5436448837) (lf 62129722662957) (lf 3457383)) (node (lf 100616656707747) (lf 119311441649815) (lf 2056437) (lf 15301927012)) (node (lf 450611) (lf 53332555702301) (lf 2072813) (lf 11543248940))) (node (node (node (lf 3288473613) (lf 123158724870216) (lf 3288473613) (lf 3288473613)) (lf 55530236715013) (lf 62129454243941) (lf 3178821)) (node (lf 4228112407) (lf 1827023) (lf 9298226494919463764140) (lf 3424627)) (node (lf 11879653513) (lf 48934106505241) (lf 1024117) (lf 13087473688)) (node (lf 104465887019174) (lf 69825498701855) (lf 17114833121) (lf 13087719478))) (node (node (node (lf 1728659) (lf 15436734566) (lf 1728659) (lf 1728659)) (lf 7896134315035445444742) (lf 136904835916005) (lf 3375445)) (node (lf 53330676293661) (lf 8855446076609906966672) (lf 9372022478413690945710) (lf 3473789)) (node (lf 3288719403) (lf 136903762043081) (lf 8523800631) (lf 10469507100)) (node (lf 4362412057) (lf 53332287299617) (lf 3252619) (lf 109963645616186)))) (node (node (node (node (lf 4630585349) (lf 15301640256) (lf 4630585349) (lf 4630585349)) (lf 69823216705567) (lf 1876069) (lf 3490077)) (node (node (lf 118209782210711) (lf 131955757547606) (lf 118209782210711) (lf 118209782210711)) (lf 8560262142083443753096) (lf 109412288176133265261609002) (lf 3490145)) (node (lf 11611218083) (lf 12544308438262509879364) (lf 958515) (lf 524295)) (node (lf 62125695672337) (lf 14967070875) (lf 16980599019) (lf 13892911144))) (node (node (node (lf 112161730035853) (lf 15435874371) (lf 112161730035853) (lf 112161730035853)) (lf 581699) (lf 108203214755541699262988326) (lf 3506485)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (lf 7315497029) (lf 68726792429613) (lf 3211631)) (node (lf 127005875314855) (lf 972895731106496662) (lf 2056419) (lf 16107233392)) (node (lf 3959840803) (lf 68725718491165) (lf 14093884496544902529118) (lf 116559775957036))) (node (node (node (lf 5436088337) (lf 136352864600136) (lf 5436088337) (lf 5436088337)) (lf 97926681115943859833552900) (lf 62129454243913) (lf 3342663)) (node (lf 12819112095) (lf 62127843418185) (lf 69826572574823) (lf 3408249)) (node (lf 58827831877675) (lf 66526426865737) (lf 16980582645) (lf 116558433779736)) (node (lf 855784546461073558) (lf 105785658223678075989245982) (lf 16980582641) (lf 116560447045686))) (node (node (node (lf 10537345171) (lf 16644694136) (lf 10537345171) (lf 10537345171)) (lf 44535120453701) (lf 132506789404841) (lf 3490133)) (node (lf 88521357631641) (lf 5704933395) (lf 62129856913489) (lf 3383707)) (node (lf 3154468903) (lf 123709622493337) (lf 2039929) (lf 117658213859356)) (node (lf 9224227823600260169882) (lf 12986944728738332016672) (lf 3449251) (lf 117660227125306)))) (node (node (node (node (lf 581639) (lf 16912449600) (lf 581639) (lf 581639)) (lf 105015911309471) (lf 13134604257418382426180) (lf 3211559)) (node (node (lf 2214797335) (lf 125359358771296) (lf 2214797335) (lf 2214797335)) (lf 1794253) (lf 16040943787) (lf 3391845)) (node (lf 15302197410) (lf 1761367) (lf 974899) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 68725987057755) (lf 16846119099) (lf 125355600674856))) (node (node (node (lf 9961593105864873607174) (lf 16643981379) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1630403) (lf 128108608413863) (lf 3277119)) (node (node (lf 1279072873855819802) (lf 138554572243056) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 14027432133) (lf 139104127639725) (lf 3408241)) (node (lf 8486322024707295297670) (lf 53332287348821) (lf 1126034062429536434) (lf 17046757502)) (node (lf 12282388627) (lf 139103322218709) (lf 14093884494345342271550) (lf 126455380754476))) (node (node (node (lf 14027071633) (lf 14228774996) (lf 14027071633) (lf 14027071633)) (lf 954875284611965122) (lf 62129454227529) (lf 3457353)) (node (lf 14966579351) (lf 62127843385361) (lf 69826438291503) (lf 3506553)) (node (lf 10994520702001000833058) (lf 66526963769369) (lf 16980549845) (lf 126454038577176)) (node (lf 991287) (lf 9371954918371161129118) (lf 139654890193136) (lf 126456051843126))) (node (node (node (lf 14228357266) (lf 17047347326) (lf 14228357266) (lf 14228357266)) (lf 99135754527527676485877828) (lf 136905372803301) (lf 3424599)) (node (lf 123705863938201) (lf 14698586323) (lf 13577312605488510795824) (lf 3506559)) (node (lf 12819243183) (lf 136904298930377) (lf 16712016089) (lf 131951865233436)) (node (lf 16979959965) (lf 8302034753247350751392) (lf 3162383) (lf 131953878499386)))) (node (node (node (node (lf 1630343) (lf 14227767363) (lf 1630343) (lf 1630343)) (lf 140200551833775) (lf 15906676933) (lf 3244331)) (node (node (lf 14563877015) (lf 138553498501216) (lf 14563877015) (lf 14563877015)) (lf 1794243) (lf 68726792478821) (lf 3539301)) (node (lf 56628003282983) (lf 103367511405016791359471638) (lf 811091) (lf 14362402902)) (node (lf 132503030833321) (lf 53332555767885) (lf 1711436586065756252) (lf 138549740404776))) (node (node (node (lf 1302663) (lf 17047249022) (lf 1302663) (lf 1302663)) (lf 46734412161093) (lf 1044962122311188646) (lf 3440961)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 778319) (lf 139104396091565) (lf 3506545)) (node (lf 11342766217) (lf 53332287348809) (lf 8121131093) (lf 100065759117336)) (node (lf 1499191) (lf 69825498701915) (lf 17114587327) (lf 139649520484396))) (node (node (node (lf 1812127763) (lf 15034081376) (lf 1812127763) (lf 1812127763)) (lf 56630687899719) (lf 57731139051561) (lf 3244363)) (node (lf 53330676293663) (lf 132506252353737) (lf 140203773485287) (lf 3375485)) (node (lf 1351139265060642858) (lf 119311441764505) (lf 8121147479) (lf 139648178307096)) (node (lf 991297) (lf 53332690018385) (lf 3162371) (lf 139650191573046))) (node (node (node (lf 47832447049751) (lf 126458065109076) (lf 47832447049751) (lf 47832447049751)) (lf 119310502125765) (lf 128108474212521) (lf 3227993)) (node (lf 1335331) (lf 8043744303020015894674) (lf 16175194321) (lf 10470088732)) (node (lf 16040452263) (lf 9150593986187843240136) (lf 8389615723) (lf 94569274638376)) (node (lf 16912842908) (lf 6778806307) (lf 3293455) (lf 548928))))))
set_option maxRecDepth 524288 in
private def p2486094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c520c6e3148517762cc8a41101e15442ee493f895624fa524c1e3102929060c1880d102614e42518a41047a29244048553102a0d042af84550ae21b4436986b909f60b2c16988031496293e0f187849497154c40a83170e22201c4008a4b149b07943a14a4b80560dcc14389bd051d292617583370742128c29c8a3f1439291e1be8487148b00ac1474a438cd22872520c4a30a7229044048553102a0d042af84550ae21b3c371869708312906251853905d60cdc1d08307147f19bc34886e90b49251e19a836b06be2054404853f0ae119de4a3867685f70cbc19882fb07ad28f6459856b0fbd28ee44a856d0fbd28e62f386de946f090c4d84a359302176a519c58314630ea42cf46618cc20a42517c2eb143926ae28789aa93a71b8c4e94a2d85aa09ea4aac1cb039205f44aa4a2b943a28a64d6859e944f150c28e85210b461a6c2094a2585d60ce4511c243061a256c2084a2186fa121c50fc02b0515100e2008403119d28762a283a1061518ae121862a9437148c1854a198a8a168c50bc9ad061528562ce8a13921e13ea508c1271235065e12f842e81f3065c07c8036941f1a6c208496d8b361a6e4b6869a941b150c505c4a30b3928260ee8818940f097c502c3fb0855280e0ed87a09403077c45e49ff80ea221a4fec643045527ee09781c6918715c446189be926724cc18549f9840207224fbc5d1114127d616983f093e7097421f49f1882a256c18649ef811a072a32fc65f052118ae1fd84108b1f1534186458d8b1e1634297843b087e173c31549ed874623d418549eb81120cba4f4c48713cf0df42bc49e58486115c20c49e3874627724f0c4150a3e0c324eec34913b9277e121894293bb090c18449db8402071a4ecc089039118ae0bf84e48c5318a436745f1824e071a2f7c62b0c5a17bc2f886e50d36168c28c841291df03cc47749039206072a4ebc089039527562228418932715942a2857d07860e842d989930b3d274e2a186970dc2274620985190b3925d62a18974939f14dc0f782f701a202c24e6c569099e0f0c27c831b0d6a19ce37786728c6f17f43588636939711542518571118a167224ac4950a6d066e0cd8042939304bc21f49c780aa05e402149c58b36196e28d830a8bc3178432d8290938702244bb49c1899e0f0c2da49bf8a7a23424dec26b08ea099a4ddc57d0b3926e60d489b7837a237c2ce49b581a60e3c1eb427985d60c72026c279009a09da2dbc523061916d62db85110b6926ce28b851d0b6526c61d085f28a4f149c2bc49af82fe05e40a545f38a8e17cc0de851d0a46167c18789ad8dca25be369866a8be718ac31785ef0be61b94337896e935714742cf49a984a610824d3c4cf09e526964a784fa8cbb1974148460f8be6183a2f6c5ed0cd20c324d1c1a90379086e10d821d0085268647c81bc933f07d440b499d901e1154409494180de2502304c609052217ae2f5866093370f0c2d94999843207224cbc2150085071609582150389259e4b3880c932b01d440449938dda1b7a4c8c1030295247e1d083f08d43247c350498f824e072a4c6c12b0085262e2a68547110923d647a81bc931315344414987880a10824c2c5530af1260e2a885789303153c2bc497f8a96153443e497d8bda25ee367857092f3164c0f7497784ca0cba4bac57d095e16724b9c127001925c62c1859e92df0c3c28d859e92db1af4373496b824e25a60da81ca92cf174440b496587f6112420a4963882a254e4a9869a92c300344afc235046e0a2a4aec66f0ae217cc36b495b8d361af43364959824e06d40e2495782ee255606780428c5317b431481bc92a706f42f8862c8c230b0c162828c8beb17d430848c391861a5a4a8c4fb0832253e35b894d8dc61a5a4a5c14b020604624a4c28d05160adc12d49478bde1a2a4a2c33b12870bac1864941821e003249fc1150f4d183636e860c927b0cd42bc493b87e2244e489866891b7236c34b49398f4e067c409493788f615e249ac73d022a1d5230ec6dd0c3924ce46986ce90432084006493185be0a32497c37d06e6220a496c71b10ae010a495c37305151a6636986988fcb1f94386800c9253171c406492790f6221c2e58882924b0df41b48890924716bc490c6ed0d0d247e37786b4923b134426585f9806e0a442fc86dd0cb9246e0e381cb01aa0242320c6410d1f1a44347491986ea15e248bc3eb122b1b84489c6e30d11244617a832e921f236435b490d8dda1ad2352c6d30d49242e04181c88ddb1bbc37649098d4a1b4c37949078da61b42482c5e70d99240e08381b70019240618e88ff8de623f6369867691f70bdc29b48f98bea18c247bc2f506551b0e292859f0d861bbc36f48f591ba18ba479c1df100523c61d6859e91df03ec02148ed8d861492475c64f0c0300dc2f5860091d30ea41f548e7821604da472c23d0619238e0d08025029523860ee874891bf233437248dd8be619ba46dc6e30c79236637186e091af1a542f3c6ef0d41179600085e70bc9235635e869a8c8717d432148d38dc619a2468c3fb0825233e00082910bca1b2c32f48cd8bde18aa465c5830b39232636788c78bda1a5c20948c58dc2230e37186ce8c4b1b8c31440f98bee1b6c31240f181f203c4021431188de04bc0a542a185420032184c3090a1a0c42091c12309a210b2460c2530629) (q (ReplayFast.packedGroup 6 0x13ea26fc4df08751cae0c4849d0bf1101e2ac84070a6d1c7e0d9821912f11c6e2ac88c08e2f06ac0d685e48e2b0ff447643ff87fe23b2389c79709461e6a1d7c5a50b3a0e741d7857f0cbd1a5e29d8696801b1cbc00646dd8e461b7236dc7350db51b4e37e86d28d971ccc36546c98e121b22363c7110d8d1bfe38d88208d8b1c7c36246bd8e561af235dc6ff0d751ab639386ac8d231cdc34846858e061a1233fc7150cfd1bbe16289bc854b1c5c1524237803e08da371c18113c118e600e88e684d70b141354267858a099a134c2c504d1098e38b8638845f0af41174261857a0982117c22f04c509861178260854b1c4c152400b80160a92004c0090549003641a800c8dbb20a400646db90760032369c74700191b2e41c800c8d931f1c00646c790020032362c82500191af6418800c8d771da400646ad905a0032348c83f00191a163c4800c8cff206c0064639903a003214fc29f001908de11b800c847308e40064295852a003211ac235001908ee11d800c800318e400040378d0a00da32ec6cb0cfd186636586188c0b1b2c302464d8d961932322c6dd0cb9178e36e85e28bef1b6c2fb46238c8a188a2ffc6d30bfd195636986548bf71b8c2fd467b8d2219ea32cc6910cb11a9e35e86ba8d031af435346578d7a195a247c6ef091d0e2637783888a4b1b2429245ff8d8e14922fdc6c50a49123e356848e87131a041c440378bfe00da2fbc5f7006d17a62fd8036800317a400049e18b7a124427e84e48c270cfc30949cb8a86272a4eac54913c1100e2a28a6a846708cc201495f8a9228924a4c54b13a916de4af89488a1f143c2db469786821a5a4f2c54913c9294629e8a50824715ac0914a59890a296252ec54712e126fe22489be937b08dc4de41c5836607124a2c53f1289259629e8964824b005409240818026020226cc2c109b10b6e15d82da849b08b412643cf857e0f3a1e6c2bf0799093e116824e84c7005c1314261802e098216ec2bb05b9296e2378a5a938f0b2452e4635843218d24dac2c9138d095e11a8256805b006401642e785860b9a048c01b0121024e00d809291cf05ec4734135803a04d2271c2c909c504de00e813687af0b1c1eb42ff84720bfa12cc23504b1139616484e487b30b1c1ec43d5858e0f52135c23704d5099e11b826689cf0b242734269846e09a24b9c2c71369255e16584f8928f133c1fd842c9283099421d463784ca287a2fec5fd006d18d62c985c0819716c427a81870b5e13d40658193042718dc10945e38bc60002231c45d08c62292319c6450c69175e377863280ab01544ab416582ca175c5264933811a0722481c02b1005175e2eb87e10a8e240c3b383ad152d240e0f187850e2220044a046318dd6191431886e18a8e268a2ebca5303661c4440385d703c61e1437080fb11de085454246e183661b8404d81c88dc315bc2cc82190bb1175e52981b30e22201c2a386e1102607c43b383ad03c61e142eb81c9150a071c0448025025e202c54e881105d624cc54c45d78b3215bc10c85d68dc3294c0d987111002151c0f88767075a078c3c28947101a25cc4818767075a1c4440383010432085410b8819008615f4012859f153a0c4454f86e110220de437188030d9e114c2b8494783661c4440089730e22201c1008219042a085c40c80430afa156c4c980250b3e202c18886e10112204437180a30d9e0da44a3845310052aa60ce804291db1bbc4764aa7847a0c1a310c6ed0d9917ae0c080428523056414885eb0c412a9619d8a9895470eec1954aa1811e072254fc0250146020c03b4a9d866a0cec051808910152a6e044833094c31fac5304a998aba11342b84a978352290c4b848cf85da233a54ac3cb079217e2309c3e904de0c6a075c03701d617dc36d86128243048426784308d63000c03b46378c6e00da2fec6b10bf92a4e3f887fd07861fba548c1d703ca1cfa12dc23504b529de53b825b051d2a3e2be859e951b02141964a8b81120cb20a7c14f03d5286e50d81bc9513151c0de46d185920b1422046698ae21b4436786d30dc61b943348a878cb6167a4bec97d0dc12a160e481c7010e263250bca170b3d2a0e175830a9503080426485b094ff00ac0514a7d85d60cec1854a7b83ae078c3c04a79803a007c2204a77846a08dc1424a7583ca078c39d49738392071c041897294e7087c110804294e3022405149038e2220042af855d1016240c4084a6f8ce61b324dcc547137129b62558a3e94d71b4436786d30dc61b943348a698b3e146c1834a6785d60c7a513c4af095622922f7c5ef144d299616984fa94c704b4270843c944f289c0de4903811204bc4814a618e1a010a52fc3bb06592976202840709cd296e294812d09ba10f252cc1a10052052a4e4c5291391295e17883bd063529562be85b28d2f157c2b845dd901a295429c88130bba128c52b881508aa294436886cf0da61b8c372869713a1177e36d85df0001192636586488cdf1a443378a1c94af154c40483a10946295429c85a505d61b94335c6d30cd6287252ac337068220242a9881494a7075c3e14a518abe11542b84a4b825e10f42de81c69373160c4dc4a4391be06f22eec5dd101a204c29c880f0aa2156440a88090682157c521857103ae078c0f2844508c211343e187850e86200c408812f0056052a521c2eb0682) (ReplayFast.packedGroup 6 0x10841ba810306261d043f2853703b206dc3e040bf8e1a099c1b58b4a80ff10142a78299096a01f612b8420806b1f842a78b910af100c62e187fd0b9e1fdc3f085d10fe2153c01a803104120f1c06f84ef0d0e1a4c34586730dda190c32a85b5099e1fd403e807f0af211cc5ca407f85a61ff41e387e1041216d426787f509920cd42bb807f171610f422b84050fe501fe19a826d0ffa0f1c3f082090b6a133c3fa84c9017e1fbc2b288c10a3601fa05fc36b0e82079c0ec8783025e1f0203fc0bf0e1a1fbc133831d087601ec03f85330f8204cc11181c880fb1fd43fe87e708e228d419a807c89df170c3f085cf0fee17442a784ef171a2dca5c9c7ef0fe20cfc5bf4b738fe2037c3fe83c7041215e45c887f5099e158c2da86f90dea190c3408b73172e1f9c1698b9307dd2e5e2438b958f0606441154b938fe21ff41e382090b6a1bd435380df017e0fb427c839303221e0c243847d0fce0cfc1a487ef0fda0bd459e831507ae0a5c12c4b9188e62e3e0ed8782971b1f842e887f101be170c3fe83c70b9e1fdc19a83ef05a61f9c558c37d169513be3f085d10fe2037c2e187fd078e082401880350b9e1fdc2a7844509de16d437b867b0af20cd41f782d30fce01f41be836706e2158c3a087ef15621fb249ec1d10f8113be22284ef127a0fba5c4c327087d2c2e10384d303122c2c2da4ae7873e08fc57388eb92260c1a03ec7e706ce1fbc2b283710fda0df43a0870b0fd22e2413c822f00fa23aa5c0c58517012e2e386843d0882101412e87f317121f9c133827706ba090c3f64b8986ce0dc43f787ed0aca2e1e175831a953f0b640748195153e0fba5c2c2f506292e0e267883f0b6a16144124b818b0e17e25adcb5b0de12dfe3fe84cf0fe21fbc54989c104be1bdc37a867b0d020c6c5bec51f08552dee0e58b79836e2dde0da823696eb0cd41aa83490e822cb43f64b738fea1114386825d04d210ac23d83fb0fe52dc619a84710fce0d541a487410fda0224596843703992dbe0db81b50fc92db628f841696d70c7428d88c096d3039c1f64b6783ba1f825b2c6a109f12d8e169846509f12d8625384f48ecb01d43b24b5f91a60c2a350c6a108552d7628e81bc96b7253420a4b5988561aa4352867b0de60c6c5abc51b163d2d565a6841289db13b42094b5387462d46175830b06362d3e4698674969b2d3c5a68740969f2d3c2a687ed00e21f925a7cb4d0e822d3c03a854b0fe6044c0fc4b4d969a1e0c0f387e0969b2d342a587f2969f15343f64b4d8a9a1fb43f081110fca01c45a5c1dd0e812d2633d86a8968f2b0c58f4b4582260a825a1c405087d2d062d0890f09ed2cfe05180f500ed2cf61ae88f69677076c56b4b3982f62ce247dc55311f52ce6085815a833706840cd4b378ac6097c1e1842b07de1a3c3544b3583ba205a599c11d13b52cc60ea87dc965f096418a4b2d81122442595c1b5036e08d2594c57d160d243648684f2964f1a642094b2593762c8e48784f496272c4c2578b2191aa1b9c2ce4b1f8aca0f0c2d74b1d8b3a2c6e48784f29577159433986ed06362aec2d74b1986920c24563823f0bf12c5e1d08545162b167c372896f13b92c4e25784129623104428f8306961f1514176839b161b0bbc2cf4b0b921a13e2491c92307d12c2604682fd12ed250e19e8942960715141a683a11606166a48ec6570cd90b4627d84f505b20b4448e4b078a8a128c121859d0dca1a6420c4b05869a2872581c6e512de0c22177c6e512de0c1a0d8c1b105de17ea580c4d508552bfe28f842e95fb1034098843c95f71cb441985f895f3060c27a4af7875612a42cd4231846208b41834ae387fa2b8c252864495eb21cc00580090db52bce1dd85b2898b0b2c1fb44bf897e1314435800b00120032578c55f04f12bbe03d81c895db062c0c887a695d71c5c32f492981ca0fc21ffc929103106be11c823b0a6d000633085e10002191c0d783ff04992ba6156864495cf0b441cf83e8855b0c2c156830c818720642e288128183030406185b295cb0b0415f85ae841f16241e3820e841b162410684d30b612b8e1fe84190492191256bc78f15ad2b86264843c95bf1bd4340842a95bb17fc3794adb83ba1e1256cc1dd0e752b5e00580090d09278610189e095ab268437c4ad38ad2162426789bc953f2a7c27c4acf86ee2b3a568c47106ce15e2567c4710af12b3623d836713052b2e26785630b5d2b2616583ee89e30fbc27885b487fb126c1fe8412958f0bb41ca830a841f083c2d94ac5918e1bc2561c90d09e92b060c084e4957f20341b1880a95572aac1974abd8ce61bb44768811063616bc1fc8abb84ba2ae6264843a956f081c10485e88bdb17b43294ab58cda235420a4ab391a62772558c07d04f12abe2c4820311812ab64a784f49557023c1eb832a953f1a3c35f4a9d869a2a5e1d1830a94d705f409a4a258b12230213fc27f084127862c4883e93ab10ec21f817f09c926f62d7899b91fe0c6a4a8c18b094e0b4c4a84979872a0e7c33048e785aa0b3441248c18aca266a41fc563099e16c241dc6550d7120e61fd842e906b117c418c24313a920b632a86f2905311c421e4825877e0f1c2fc482185de0c2a40ec5c31031206e25389e490031bb42d847c78016002436547898ba220323b4c30907e208f4165828e8e8f062c27d4737831a))) (q (q (ReplayFast.packedGroup 6 0x13e2335c4cf040e047c330c83f121210c21f1c4a3140e28e44dd431385a2172c3fe85650fc217543fb837b0af20e0c3f3844500621fec2be8271169a1c2c3f187e908ce11cc3f98783094606444dd8b25142a1b7c37284d3099a0b5c16786730dda1a6454a8a55041217e4178831b04de1062168c7e100621fec3f882d106ea1fb41d0836b0fde1c341be82670fce15dc1388b4d0e161f8c3f483130b921fdc16983e30a2214642bf85810cd61b9434586b90b4a0fa41f884a3095212ac1e280e90fe619843d286010e561d943fa8405087604542648b630f051d96227825f09a22d92335c2eb0cd50f8e17583a1169a28aa13dc44f04be09ea189c7ef05d61fc41d08b4d0ffa2a4c2be85650b3e1b7c37286e90ce625bc3478613060d0b463f887eb0e1a15e416880890fc20f8c18987f70b92120413482fa86271fc42bc82d10fc20f8c018870d09d2176c33b831304d119de04489eb066214d4292c5bf03910f8e22280310ff62d34236847108ce11cc3fb87e70fe61e0c16984a303220f8c50a42d18af211143f880310ff60b443fa846d08e2119c23987f70fce1fcc3c182d309460f8c29246558b3624541f445258fe20b4c01887fb169a28540c887e087c700c43fd84a3169a14643f08191118e13ea168c7ef16161fdc2bc84450fe200c43fd8b4d05a2146428d857f0b021f841f187e708f6121c3f9878309462b9a1f1c7e10ad215e4222827100621fec38587e30fd20b4c12f83e30fda14941d0827704f6090c11f87f308fa1e0c0c8802316ca13442fc80df078a0fb4278c67706350f8e12f82d30ad215e4222827100621fec5a684f112020f8c2d244f1806213c43fd42d18fee15a42bc84450fe209c401887fb169a0b443f382d304be1f8432a87ed1202167c374868f07e2039c3b2465587420bac2cf83e38dbe1b9437486730caa1a3c18f827b07e201ec01083e285a3111401887fb169a1f8423d84870fe61e0c251859d121e0b42585c7ef0af21fc413880310ff6172424084770fc21ff454987e70fe615f458b87ed120215f45a6859f0dbe1ba4376868f11822a7e11383ea92030ea43b246058c0a0202138c70d066a2d9c3a082710fee17543f88a9f120215e424087e704d20cfc5ba87ee920309c43fb85d50fe217245b38741066a14b429585530fda0cdc3f7808912022b0619681cb02fa03641114a9f866a11b42bc852b0aa61fb419b83490fde270c3f3427180621fec3f08b670e820cd45a68a9f0fe2172c3fe82710a5214b42a885730fe6128c4dd86df0bce251c12e89690fea28140978b8e940b10f40e581c70302021c1114969888e158c2678a04928f2d3425189bb0dbe1bb42f3852b0a5a14a42be89eb0fde15944b48201038e047456087f5088e251a560c4a30a522d344e4843b0f061324558c45903222c924b4c83f0b622ae43fa4271953e1fc42e587e116ce1d0419a857907061f9c13887ed06721f963f780890fca0cbc198853507a207240e5817d04451f963868b9104d109c63f08a9f0fe20cd42bc838316ce1d0438682710fde01c40448b2d04d21f9421b896884e31f8454f87f1066a15e41c187e700621fec2e587fd16ce1d0413884f1894612ac3f987a500e213c2138c44500621fec5a682710fe611f423387830fea06441ee427180621fec5a689bb0dca1a6436f85e7088a15f450387f508e61e0c0c88a1504e21062503c565099e281a1c1c0310ff62b3c23d84870fea1fcc3c184a307052a7e27480310ff61f845b38741066a2d341ed85db153e15e42228ab10fda2b043f7833f0fce11ec24384710fe61e0c3fa84a307f62b9e16888c7918e1ada560c08905ea0cb42df8b6f03912ac622280310ff62d341d083490fce11ec23887f30fea128c1fd85a50dca1a645aa4a9f96ce1d0419a852d0a56154c3f683370fde0224520c1c9139b16fc196493d852e0e2c59749238a261042480c3350fe200c43f5870d0112072417d852d0af22dc4134863f8902176a1f2c07b07c7036c051438387f606442228b4d164e0e0a1eec4cf16490e0e35c84f5099e172c3fe42d183220fec5aa86950d3219cc27d8569169a1c2c3f187e90c7e1b942d2859d07ba0e0c1f183e50a360c7416880c7045516365a685530fda0e842d2452580621fec3f682eb1482194a278c1130fc913be37888d91375122e4d08524872b0b4c1f74257907e146421540bf8ce623f434386f309e100c63f0893d0ba21f842e185cf0fee00c43fa80bf088a0e543f382570e1a09a42bb87eb05f602245a542fb86620cbc17d853501b22a821cac0bf0fc20c4e2438b8e84af1fbc3fe85630fe22e4c19f8256817f170c3fe80310fea158c2e787f70fc2174451a8335017e1f9c22781dd0e820dac5bf8257844e113c3f882d30ffa158c26787ef16fe097c59b82250a3e273205fcab10fc101fe0e381cb040201ec48085b4806b09ac1b382688063170c2e787e10ba200c43f38471156228d2018c0310b861ff42e787f70fc217443f88b4d0fd61c2c3f187e904da0b4c01a83350aee02fc2c6807f0fe6115c0ee874106d60dd43f78a930fda15941758b0b15ce095c21d89d50992122c54f85f90b0e0e5449142578fc2173c2e180350aee09b405f8533081607440ed87c10f0604bc2208ac1038d01fe20285770b86173c3f0854f087e10ec4ea849100fe) (ReplayFast.packedGroup 6 0x26ec4dc86df0dd61b9437386ed11f2188c34c86a7037a14840d581ad082e0c1412582490e2e178c30f8603018a197c26685b1091e08941038ab702ae13dc0248160818b1bb4339857d0aca0f241c4832314aa031404044c583b6203c40b8819102615f425184590b3a1bac37288f9017b1a645b840b18b9617542bc854f0a5a14a429387fd15b22efc0df843f0876275400e82c9099205fc151849711de02c40ed870f100a203c40b880b1032204c2b2857d094611642ce89b90dbe1b9c37686a7019502c656c8bbf0f0a1e7c3c987a10f361c4c2b2857d137626e436f86e703221bb435385b10b5e080411283bb039207bc27b8087010602c405e84c495b32f0456c87849783076c0f08742977f0fcc3c281d10f010fce0ed81d30f850a16132832b13aa0fcc14c828492ef2ef4132897712820cac2dd80d707ae176c14b84ff050b096c1424bbd9776076c404880d066e202a5ddc7910f2a0cdc3c94bb18f16076c4014ab18c5e233446e86e5150d1b8e3a7832783ba202213fc405087e10f419386e304fe099a51bc4c9013228dc3b687730ec21dec3be876717621dc42ea8ab10eed2ec62be8b1713261dac132876e946f00e45d883db146a13fc51b8809176f076c3c84a37976e26c411e828f04ce022451b8bb983ba2ece0f08784976313242b78bb10baa2ecc5dbc79f03b6205a5d9cbb3124e21f4404879111022ac62518ab0976700e41d685f3047a2ecc5dac2e1051d2ece13380891766090c3aa81e10f2d2ece3c5880303ce1d225d8ca3510f6225c44f84ff075a17cc11e8243051e211a5d2c533174a072a5d7c03b0fd211022eec80b0bba205a5d6c3d907ed2e96030891a973b10fc220850117452e6e00381168133026429684730a5204bc4e481c7087a0604368801f03960354021854f03fe0674087814b005208dc0468266946f1d3c3a48755146e1d725cac01f03960c9c5ca891b0296001c0ce811896ef072c06a87e8955312ac4dc4099825e11cc5cd80991552071c29981b517392a0e1d18a82955311cc2bc8a79025e060421c843f003e099c1be8b77123510e6097847308722e8c5cb8501029529e60978473107610f453c82670a660df448d4099973611cc2bc812f0da2000c00381b70396071c06a8099107610f45ca8405029604640bb8aa8813304bc0db81c70396020c06a807b00062e6c2398579066a1b442de806b0baa173c0cd831100422e5421f8405174a02645d5c75317530774406409981321d443af87550e861d741e1854301ce15f4305c3a9122d026607080990c1623640ee880f1032205c2a18ba78afa28c25d2c739092b07743b3406b836e071c0c085bd039601ac5d1849509c92e6e0978b9b13df06dc4f74b9b88e615e45d0812f1736052c4d78501025e2e8c5cc843e974714cc20581c70b7a13925d0c12f08e620ec21e83270a66072a5cfc40502222e7611b843e973711cc2bc812f172e2e661938b7703952e5e00c812f08e610fc2978533081a06ba5cac28104cd2e4e2be85650946115c56184cd09a6150c2ce83830dbe0b3c16b86ed152a16ca5acc473139215e23e3c6a50de61aa433d85650636146c2d744c384be159419f83c316b2146428f89bc896b21bc25a84c30f8d2e462bf849f0b392e3e186851f08212e361cc83bf07d52e2e16983e896ff26a43f04b75810e07325b9c08906be24425b8c41316df14840de4b27936606f2474c3bb11d10e761ce8b26935306440ef87f8849f021c051400f801e093a2acc55913512d9e1ae8578894315fc250859c96bf111c5af472b832a12a43954b63869a0e841f549218b6624841f54ac3958616c25afc83f099e2b0a5aac375166d2d363398a66928f154c48c41918322251c3e047fb8b02295c3fd859e9697169428f8a0e966f11f44c14b2f8742167a593c5810b3d2c562cf859d05660e5c32f4a138afa166c48789a6928f07443f047fd88ce260a330c4cf0cc11fee46c867489e313c41f447ed878a0ef42fc47e78d0219b22c6c07b039515ce50985a484e31a6437289ba83231f845c780310ff62d340c885530fda15cc3fb85d50fe20e842e487fd0afa167c2a887f30aea14b4138858d0fce251c3f782eb165d251e5a5802b011207240e580a302fa033c111458d969a1fc41d087fd0afa2c522b9c0310ff606442a887f3094613a42b985750a5a14a44a383db0b1a28d43728699164d2cbe372896f00621fec1d08b4d06152c9e2518b4d03b61e0c52587f511a3111c468494780621fec0c885510fe6128c2b985750a5a14a45a687f10b961ff44dd86df0bce07740ed87410f06251c12e89690fea04bc50242f185e20f242b284cf04be26f2585c2090bf12c0e2438a9295bf127456f4ae783121cac2fc8adf8afe1672549c3710af128e626984cd0bf128ae17583a11455245e48b859e923b24542cf490181c223a246dc8db045520ee23984408fd316f43f2c181044506460c88b670e811f8e08e84308f4b247413e470b8946090c581466b96be1a221c1c4a308ae2852189c36705a3121c2bc419185a2172c2ea837b0fc21fdc2bc83830fca0b443f085d50fee0dec2bc83830fce111401887fb0b961ff42be8271169a1c2c3f187e90aca0c4c3fa825f099e0f8c3f9847d0f060644592849d0cd612a43868a95137a16bc28f8ade8e1b008c16b827b1076)) (q (ReplayFast.packedGroup 6 0x1d4456683130eaa14a429684a314962fda5ffcb030e9e2ff62a6830a975f04bc3a686fd038e292c10c8a730a522ebc5ca857897f72c0c3a7854d17f3169449ac4ab094624d25fbc8d10ead19ae07383a30cd52d7e2be84a316bd13ae19b83a10a8a0f0c2be86e50d161bcc2cd83e909d62c7a5fac5650786025a5f9c54309462c925a7c4c909ed28fe51f830a86871b9434c8416812f0bac1a18097169e28725f8c7590baa1d4a5b1c993044e245a1a1c34316c5285e2a28a1697df22dc2e188b885730ae412d4bed910a173c4404beb901606343d8497785d625da5efcbd7031a20725ebc7bd0b861efa4bbc569078625dc267811d00fd2f0e404818d0f5d29b6408818d0f6d250e407818d0f6902fe5eb8b03017e060c0ee8bdf1246151c5e08809178620642e5880d069a0e844a18191036608640e3812f10222f444078acd022a2f143d38a6d145d2f4625185eb0d3a1a645e5c8dd0dca27125e1c59909d22c0c24388010b52176c5e183770a5214b42958551101e09c4408812f050a10f40a581cb038e246c0c08029179509c62a384a304e217aa564c115112d250e2a38bd092470774491881d903a205a491c1dd160620242a684e9090e20045e488170af20c4c3c48923178a0f0c2b282eb0502204401a84cf17d626443638bed0402270437886f711a619ec347894304f208f404b8ac905112fb60db8565078615340e4807b04f219f447e88f90de62d765ae8b1e92ef133c2b2861f12ee1a9403d86f3039208044e04beb8aca04fc03f8be9836a2f9e0db86c68503121c2bc812f02960a04220806b172d2f7e0ee8be317be2f9640985cf102d2f8e40c85c910252f7e0ee8bdf17c317544094bdf96060774404880d074215f42a68a2907420d345828bdd8a462ac62a68ab103792f6e2be8a28969f2d3c13c4b63945e244c5b14bd98a4606f25ebcbbd017d2f563c4889e97a707543e94bd195621b82400c019003a052a05fc0bf0ebe20042e1875c95d7128c3aa4801817e1d7c40085c90eb1200605f875f0e9a1bf40c1848710021d5c3a181d1031a1cfc39e812f021e052c3698029036e29cc0e3480196061d3c40087428cdf19bc34e48018a9a063439e81150eaa128c2f586990dca16742d28583075a06442f9c1f10e7117ae2a184a311a102fe05f830397a21cfa0b6c1a7037902fe0b680bf0ea905b6581874f090e260c08a8bd30e7a1d742e78743031a1d6205fcb030e9e121c0b6875d0a9e173c2e8857906261d0c3ac8753066a1d441128229031a159417583c3017e1cf418e810f00f61b4c0db81cb023a04bc3ab84cf100227020b6cb030e9e15343a686fd0306121c2be8bd30af214a4296816d0eb2128c3a1822513761b7c376883f0eae04bc0e581c7029610f406a80290bd505b65e985790a5614a42be85d50ea61d0c1d082250452264c2cf87510dbe1bb40b68303091729542da8563099225043ab43038afa0e842cf86df0dda264c3a887450df61d2c1dd83bf065609943ab856307f616c426a85f30606092c1248aeb091505b62be859f0dd21a3c37286990dbe1bb43a286fb0e96060c48b83f107760efc1e382cb00a20cac13287570ac60fec2d884c902da135428285f909320a9c20b4bd386ee0d9c3a987510e8608944c94bd183a21d0a335c66b07d504de4c88136979f160c515c54514552f360ee88129797022c0214bc98a9e2cd25e1cbc30af12f1e22380b0978b07744054b038aa62c0a5e1c3770bb52f060ee8806977b077406887c296af077436349858bce187a4bbc3c3099e187c35486a50cf61bcc5ab831c92471e241a1880a9003242430fc3fb088e10b2262c4c5067a21ec1a18878867b0d3419e8888898b1d3c3a983370ea103460ea87428123034404841538cbe054c2f44389836a0c8e09881ca805b00b405142838a8e26ea024c547148500c619a8785177e2b640ef80890f3a00c45d8804905060cd4182c535036a06dc11b89ea85072efc56c80890e06072c0ab832f05fa040c3424157886e09a2024c3350af2260c29c852d0a56153c2a9879703920cb43cf8791048608041dd85bf06921e843ca857d0baa1e6c389845713761b7c37286ed0d32248c2d94031866a1e145df8ad903be1e74018879f159a1e5c2a58048818b073429a89cc816315f42b184cf13762c9436f8225100100c6566879701121c0c3c7854f0ba2173c2e1857915a20bec3cd87a10f32097414184cf12d2028c35286f313c200c40d981cb0392255410082150b6a04d41dd800702ad01265df8ad9009203145668089016217542e484810f2a1e844c2857d165e1e42058c0b10e2615e44dd89b90a5a1e844cc8190818b012406280b10af2260c2a98713177626ec2e587a08163111423d87970e2627442ce869f0a3a2682024cbbf00922b6436f86eb0dca179c37688f90d3206f437081a50a2e1474290819101621e842e582190b9207240448bbd0aa615e4222847b0f2e1c4c20940b18f321c0c3c78bbf15b202c404481cb0392080410a821714aa04d402183bb000e009c0abc32d05ea2cfa058cbbf0f2603143cd84cf107e2ccc05840c58baa12044c28bbc816316bc18c843280932b6404a8bbf037e1ff423885790a5214ac2a7855312ee17542e5828501620974262878d0f0e1c043c887850f2e1e7c3c987a10f361c4c2b282eb0afa) (ReplayFast.packedGroup 6 0x2fc1008217042a010c014892300b204f40978b9d039609fc5ca413d978a077438883db067a27e413589c105121bc411e88d30b1d02fe0d983db067a072403d82790cea07d44698a9d0ecd023e5e48312811703445de80bf01a217fc5818327011e0d345e0848703ba1c444cb8bc917ca0c4c2bc8bc507860bac0458191036604f40a18977102204bc48781c70992085c10a8441172a010a09ecbc505d60f0c2b2834d035604f44fc408b96060c9c047899717920c4c5e282eb078615940ee8be50a9a0d3424381a90116203c0d589f9099e2b4c58f86f10dea234c2fd86a70b1e0fe4213823d09ea126421041ab825e1014570890e811706a45818327011e265c5e48313178a0bac1e181dd17ca1c44402870f0ffe15341a68bc1090e09b42ef87a7033206740218a790cce163c1258a3f035606dc0458811025e072a53cc56511da0fe41fd8abb1021177e0d483c30aca129c0de85df157a189a4cbc1dd0e222c0c1938997143b28740c84a3f83ba201438787ff16060c9c1a6848704da2f245f283130af22f141e182eb035620440978a790992243a0d5c2eb0aca15341a684cf163e1bc437988d30bf6163c1568ac707f606aa4cbcb03064e0d345e083db0b5216645fa85db178a265c0cd408f890e2c0c1ed85a9069a2a7c0c889230b322fd42ed8bc506ce2b34189852b011d265e10b8a3e90032f7450b408f836620045e08ab7011a023c5ab8991024e00a44cb81c6956f06cc0e2832d0392085c02183d700520b8c14b8a76953f2874491c1dd12462f9250ec34d143928fe189852d1541024625589ba80d301a40484a1d83520e8455845ff93b62c0c2d480d1090e17fc5d485d506ee260c2bc8bc10a5214b44fc812f16b227cc21e81c70396007c10a84e501aa0a64021825b00522ed24fcc1dd102127ce097843d16ee071a4dcc4a31371276e5de80d08bff034405f85ff17512636267844717e517fe2438377130615e42968bc902860a041f3c1dd17c10a062b184cf0946111c5af84f504021ad40e385e7023a187a0a1c1dd101d034624380d117e21d4c27483770ba21d0c3ae85cb03a2151c3af873f0afa2c0c4c185790eaa14a4296852b094626ec36f86ed02862f1c3ab41438ebe0a140978751038e10f42b28a8081a302fc1ed81430ebe03443aa83e70eb20c0c581874f050215f42c4875d0322153c0d983130ea213144bb875703ea0262140cb030e9e1d643aa854b07b6121c2ff8757025e0a04294852d139210f413284c90ea213142b283c305d601fa140c12f16061d3c1ed874d0dfa121c189857905021d4426283c305d6243c264843d14f211042998b950396071c04581770085243e2b2807f137a14cc4f945ff96061d3c1ed856307f6111c26785ff0eba153c1898751098a0bac58f89770de206942fd45ff89460e8427a890f0b35177e22384cf168d122e2fd86f1163d0f9e18183e70b9e1d721f3c74316061d3c06887550a96050c3af83db0e9a1bf437d874b017e0f9c19a84c509161d5c1328b5889170e842be859f0dd6190c24383350af214b424583370dd21a3c37286990dbe1bb42f384e904da158c1fd8647131a177c2ff498d94aa0f8411545ff8ac608041138209156e071c2fb864d023a198c130843305b616b41f6448b808a03a41158201038e2a844c643e796061d3c1d080d10eaa152c0a1875f0afa167c374868f0dd6190c36f86ed0dca06fc3a2874d0dfa1bec3a580bf090e04e41f3875106ce0c4c294852d0a56122c1dd83bf078e0cac196825d04ca023c3ab83fb0bfe191c247804501d2010c115812b13b5123e1fd85630bce15f42fc85e9093e135424786190866264e08081248c8f158c10384d70b6117fe34c854b0bbf12b4124841689170fac113848a87cf0e841e18a9f132503460a1875f07b62b343a883c307ce034439f8b030e9e13142a685ff0bbe1d642e787430eba0e845b145df890e1544068873f13f2050c3af83e716061d3c2ff8acd0ea20bac1ed84c513060f0c323812f0eae133c58f86f90de223e446985de93f306d44fc46478aca1bf403f81cb038e133c13f87568bff0f6c5668b03098a1d3c24389830aa21bf42be85890eba06442e781b30bfe04bc0e5827f038d17fe3ac81b30ea20bac1e185650eae04f6267813d00fd178631381bc87cf2b343a883db16061d3c26282eb07ce189c33385df943a1d74566875116061d3c1ed84c505d615345fe83a30e7206f40d4824d83ea06420d5c24d0c8e178420085ff035a06ac2ef43e787b62b3458184c50e9e050c3af87510786159433986ed01a209e439f807b07ce1d7452a8201039225644fcc1b70da50f9e2a88acd0ea2173c3a1875905022abc3ab8191138206cc4fc40d183a203420a1cb030e9e15342e487590b861d741d081430d321b945fc414396061d3c2e1875d074217243ac854d07b6050c5668751098a0bac08a873d095628fa0a1c1430e86074439f8b030e9e170c3ae85c90eb215343aa84a307ce14b41408bf687cf17243ac874303a21cfc2e1875d16061d3c2a687550946121c5d78bf682871d0c0e8873f16061d3c2e1875d074217243ac854d017e121c5fd86eb0dca190c4b78c0117fe0cd42bc8b370a5214b43aa8a4b09461d5c1fd8447082215cc11e82cb07ce0a3c115814313b530062e1875d16061d3c2a6848705d6)))) (q (q (ReplayFast.packedGroup 6 0x99e00f826693b706cc0958215038d271e206823a92cf259c5dc49978aa62a4a4b3c09500d204f249ec54b094e234249dc95305ea0d7423e847304d2245659e893d155507560ea81e50fb5243e04a83029203128c209483987f62d6a385c57d0e150b5622784cf0985038607083a31276278a039c30305aa17542e7800f00d21bf42bd8ba9178a282459a813d06aa03445ab8bf5064e15f41e181b700e601840e4820111821bdc347890109292076225883881a3001c06846fd85aa120c4a9832705aa173c59a82d5001e282416a8069027a0b542ea86fd175120062b189f88dfb0e8416a857d06a2200227ec2fd011a0cca16ac5d50b9e120c00780690e921d7c3a1875d0ea615f41818547103a1b7c37286e90dda25bc34782d507861d4437e89530e9e24542d88563121e1d5c27e8922922b1d244b383c30ea2254c3a783a1122a0f1c2a3857d0e8a1bec3a584c912461d5c32384d51631254e2a98b66921f120c4b383a1121d1bf61008203017e06440d981c9011a1b4a16ac9c7090601a43a485d50ea60c0c4b3881d0dd21a3c36f86ed001e1d7c2e7875d0afa1d0c3a286fb0e96254c4cb820104060824113820703220fac1f781b3074a0b540e385f9025e1bf24cbc9530992265a4e3c48300d21d242ea87530606259c40e86df0dda173c3ae85470e86003c3af857d072e0efc4a984c9122e089c4cbc8c10b661d442b189230ead259e19a83490af2154c3a749538b6a16bc10082030ac606443ab81b313f5243e28a890f060e15441218754924704bc5d0843d0a5215e248ac2d501d20fc2487c4830af21d7c28a8563060e1d5c11e8243174213743aa89c7084123de16a83ee903b003c3af85cf0eba17543a985470afa167c1d0874f07521ce440e875502221e9240ec00f0ebe151c2be859f07421d3c1d4873912ea1cf408787a580e61b4a0cbc44b07f6065a37ec4d50ead1a861218549082919be1e188c10a360c6a06ac1cb01aa071a2bdc57b0df919265e0874c86072ef4181462b8afa16ba2ffc07b169917c612182d30f4a27722efc1f70f4d16e62a589a28b4b0bfc29b433d8a9606a4253833c8b43006c00e81cc8aef115c121896f0d322e3a24bc6a109e5109e2a4862a867b254c468427b8dca1a642f541ab8752039c19e400f80d2003c3a485cb0ea617243ac82d30e86170c3ae854703561d3c1a48427088a11f4575827a884f172c00787530b861d740d5874f074201a43a483490e86074439f85470b921d641698427025e24d404586e9092e1a3c114891e892f022c37386a70ae6115c3aa840515c213da213c5cb001e1d4c2e1875d03561d3c034874906921d0c2a385c90eb20b4c3ab844f126a09ea13fc8d311b229a213dc3a10ae6022c11486e90d1e247a0d5c00f0e86074439f85cb0ea617243ac85c30eba01a43a486fd0aa609fc2bc835d04ce24d40d58757089e09ec1d4873900e60344369427f80d2003c3a181d10e7e172c3a985c90eb2170c3ae87490dfa11142bb847d08e61d5413484a304f60ea439c80730da606d409380bf092e246a13dc54705a615cc04582290dd21a3c1f883ed067e0eec59e8750801f172c5d48069027a003c23e85c3166a151c0a1847313f216a413f827b064e128c16983550b4201cc0ee84270ecd16862e18b35001e11cc034857b04d204f42e58ba906aa2ef42bb8b57036a049c05f891b043216fc0c8832b167a0ba419385830b1f0e8450b457b800600145ab44e3803600740e544978b7e23da213c0e107520cf61f889150115003e2e585a900d22ef45d4800f0a7214a429685530aa22f245258327028627e409e827b04ff07745f1427b869a128c223870b0c56146c337413d83ba200a007c5cb17522ef42d480690af20cd40ee881d0ffe2014388880317c6151c09e8267178a0e0418081ab13f215a4227825f04fe0474093833d0b2608640d981c900f6109c249800f085e0fe429b82f916ad003e12f844f05a61a8c35488d90cb2167456f8b1504f609dc2548649001d124e2b485190a3610bc5a4831e884f15a425183fb085e1a8c35488d90cf6167428d831e867b151c0c88583067a0c940a1433d822a2aa43d3427f977a07743888069100604f45d2827e864b128c59085ea84ff01a42bc85cb177a0774401813d070209fc0db82f9038e16e429b427f8e222ef448d81b516ad06ae2e4812f088210fc03584e1087104f62bc85cb175217241ae8327027a20440978ba10b7a13840e68ba3171104f62bc83350b5220741d08be305a6151c09e868907d20eec2e48423143a164c10c81b30c6a071c0e4812b064a138c2498536827b0e8446988d913ba271449f880e81a306d450840bf836a17c204bcaff063d022e2d285090b4101a6068808b00d2170c5044069811603440ee80691412023e2e5880c80d3276c581898b01a20774045848700d2260c2bc8be30a5214b45048a4b064e2f240a189f9069a0e845e8406981a2022c5048367066a03440ee89db160617241938817178a28bc1d0808f12de1b9452e81910366071c09789f90ad2025c51583bb00d1023e10c8327179e0642034c57b0b0617040c881b3038e0724097812b00d2138c24b81ee8117022c2be80d103ba276c581880912ce034404585090afa16240c8808f03ba146c288848703662f045e488170e222f142bc83c317ca) (q (ReplayFast.packedGroup 6 0x2cd442b42638a86172443b880713761b7c37685d510be2c5416282c7021e098c27e8b3096871b9434c89be966b109c42044c78f1e131c577c86f0c23077c40345a780561842263c5a710d6131c2e78872898f201c14e82930b32131c2e488770906175442f84990a8e26ec36f86ed0ce60b1416182c7020604fc20f81d104c60a243e68841025e13f40db8867166e216c2b18335078628dc12f820115de0c822d3c49910d60a7414985a710e6131c403811104c6151c0ef886f0baa172442f887713761b7c37681d10f9a27bc598c1b710b6071c1008a36965b077c4374b1988de1b4258ac1d10f9902b60fa80ac934b115c16989a4955b133c55687b3151b06345464aad899e2c545468aad0f612c560c68beb155b0b543d54a9f91462a7c44b4aab8b8621da546c4a7155902b640b80ad116207c43de81b903a21f7409381c70432205c0c68aab117e133c5468aad927a111c5564aab894e2a3608888a8815b10340948473087e265c0fa80ac932f254c4cb8266815b13a440b8129081a11cc21e843f0372221405681d90ffa15e455585cb007a13940e882990fba096c0e58a8d17921d72546c40d025211cc21f802501122644133805915192aae40b81290da206e400289b514c707443ee49b581aa276c02141d986ee0d8c13340ad89d2043c3de840d025211cc21f81b9113e07644da89770eba02b403c88be815b04a4368840d037200142c98a63043602b24dac129081a11cc21e86d1037200142938a350b7a298c056c043015a04140f741d9913e04a42068473087a132421f84e9000a001c01d81111152129c589885104ca00a44c889b503b22c541be8a4b15552c563ae84911661076640b8a3512ee2e543ae81d90fb92c4e4f284570d321ae416984f2928311c44a044638f36118c45a46b38d662342587c62d119a235437289d095ff04c40e34aa38bce1bb44b48acb04ba2a8a0bcc17909c92bd645388b5094622ea572c6ed146d2a36147828708e209aa51bc57d118128b6274845f08ae1e5a502c80d1026200c40c82d510211c363ca878b0f261c343cc445f88be1164232884888bf229422f884c9337128c20c497786d60df413349518a0e14442ce408f811e2062496c7df0b961f4a491c8bd113a173445a48df804628b2386c79b05aa1e82359c4cf1559198e4cd88c08c9b152412189508c2723144ba4037806e1aca2fbc4af0b47160c2a386e111be168a2f8c2fd1519140609881b5038e21f428084e917da150c2368afd0b9e202426e84db0262042421f81b5040217c43a780d503962814496808904ce0df4013811b03e228da2f8c1e70f2114062368afd0a02202426e8131036a0c4406a892d004a07743a745e9875a0bac19c8a16898312044cb44b3898212cc57a42db866e25da153c1930e1908be1a485f0845b11cc49140c7874215142be859f0dbe1bb458f83370ce60bac2b283c306361b944b783070dd21a3c30988c102ea09e406382c100260fac1f4804f0bd2193411782a70bee198c26782da800308b400040cb95ca032a573c19515cd0a161b0828480ff159403f407d8aa201f2386c4650e1928be19b8a2e95c71524571495188ca25422f8c4570be1239e15f88e68cdf15943374afb8a922e3a2bbc54b0aed27162a289c494730b0451c43838a860e0a3f6c2bf0fd91d962b48764952b0afc54a4a2b8a862c4a4dec5651379209615f8824943b15a450e43258a860c9213fc54504fd161e19b8a2a85e3161c1784af790d22bea4aac4e312a9270e1b489c281a300140684a07888e281a578c581161d2bae2a28af695c3150c5c844278896109a569c33b15e112fe5f0880c896f12dc25f44df8816137a0abc01d02ad00d600f80348ddf007c377426b803e09aa134c01f04d11fe60c887f8957b042c09a4abb80c2028a55bc9f111551f9e1fd854905d6097c19c8243085e1f9c18649f186720bac2a483fb0896090c4f84aab8076009404980a2848f152c12384149553074440c4a9f90920b544454a9d91060bd44484a9387f6112c2094a69866a0d5419f83490eb622445968882947f113c12f8a1d8ce6179c5be831e811b072404686ca93ab01e449d4967825e0e3249dc1e5121b077440a48fb88d61eea418c1270d951c2e0e58495836a12522bdc90d0b6912560db86ca88d7043c365438d88d62d0a1c5c46b173d01e604a807915b1038659e80e107162aaa070c55112a60d7417a8b3d15560c541c6841b165623ea03cc1dd12ce01e453485530aa2050c5e4870b101101e603c896705aa113c0ee82d306aa09b448783db0b5202542bd81431016287451f881717921e9c49d880901c207dc24a407980f2243c2a889d513de04445ab407983ba2a4c40b8095121e20c42d483db12ce09b400e855113aa24ec0978269024e04ac5ab81b7011a13f40e480d9044607d403c483183ba203c4b384571526243c097801d023a07741aa826d07b616a44fc8bc90ac6133c4ea861f12761a8c40488d3129a20c2549c5a90b320f6c53cc4e90bb529a64fc89d5121e13a4239812f124615e40358b99087e2e5c4d78ba293ab259c136890f09d20254534826713a929a60ee896710160b544fc4a3f894e24f44a789a6943b152c267857d1423128c58e49d588e604bc48dc43f088214cc035849189c6246a03ec4050876275414c849100f9) (ReplayFast.packedGroup 6 0x1444283891d13e90a9611e898684ab0edc17a835b0a6e2cac5c2400b85fa08e2004c255054a002400582349203144c28389008e3704c40d745598366266225ac593036614da234c469080a156425a82f707661c6a2ddc01b003e0cba078cbb901e202540078a08850b09944a0832b0b760a142ed4a0b8a22141c5054b2d90f215b43e74b2590a6121c3d04b158f9a200a584c095001d2a1654288b2960b01ec577c11d155708040e64a858ad222524fbca8513ee22fa542c5c30b96227a539c8870b862212518c87f0ad221e2516c8b10ad61f7248dc8a30ad61f5243bc8771235288e40585691021284e4258569108928463e4856d108927e63ea856d111526d645689978ad2223a4b6c7990ad21e4a4aac8990ad22222494c88b0ad2228a43bc56b10ed246e3eb856d111924663ec856d111d23be3ec856b115921ce43988928f6f1ec42b487b690ef15a43e848738ad222c2437c5110a0e28c203cc07913690bee03c82fa833701e40cd400980f20022005c0790015015603c805490cf01e4539421b80f2086a42fc0791509216e03c895490af01e4477404380f2010a400c7a30ada1ec23e6c5150a220e8425e46fd8f8615ac40845018f8615b440543e78fba15b4449436188ea09944e4434d825e11d41b08b0904ca10fc193c40d0d9503c62ad890d01e2243a09ec8d5082103c62b189f901e207842b28095027a0d8c0ec879308e604bc2ba85d5123504f609e834d064e16a404a83e70dfa176a1f3c0f1066a159428a85111112163c449413d869a04bc23980f10aca04f4294852d0aa61e3c43c413d869a04bc19380f1012a04f41f3835d13de22041c585010dfd0f9e2b28bc4827b04bc23985650a22141c274813d110a21e443d8367045a27bc42184c907160b4c43e845714210d3619380f1066a07842b285150a221e4c3ca879f06ba0ca62c78790864f166419381dd17c90c9e0ee89d510190b0e09789ef045a11cc0d989db08721e3a09ec35d132e246a078c0950606200407883e7012a158c2b281e10f9a16a442f854f027a176c04a86fc827b078442b885f0a9e145428887910f2a1e7c1a6858e81e301e404a85630aca07843e688570b52145428884e90586169c42f85290a5a153c2a8885b16b208b4239812f0132138c0e381cb13e6060419489b501e2014c1fb8393027a2f240a1832706a212f2029c05300b2052a42dc4e90a2a144c28387910f161e7c3cb8351145a1c4c51142c389d2215c2d4885b0a9e1544161886388e628d2161c4e903c2145428885070f221e543cf83a1160a1c4c16147cd80f21e4c3e68b5908e604bc294852d0aa2034400f82671052071c06a8181008600a408c819d0295217e04a87ad15b1216e3d681e113aa1e5242bc56313f202542b181e10aca154c3e68ad908e6254a420c47308ce1e5a41cc7991606212a403c799166e228a3f5c47308e21e2a3e6c793111a1eb623985788bbf205c2ef87668f1f2e240e546d188b2104a31ac1ed0ff1169e238836312a61ff42bc85290a560a12154c3eb05520fba1dcc07b058f06cc0e542c5915e120c4564293869e15c203ccaef052621cc03c85d110bd098e239891880f318d403c878f0772098c16a884100d20ee4243837d0b4d01e63c78263100e0a4c439854f07720b14163885b167a215c03c836b06262cdc2bc88410ba2218c222847310be1524121886705a6133c41c89e10fd61b443a6c427129e13ca03cc29310e6174442f874d0f1e01e4131463590ce18d43e681d1100d1e3e1498aab10e51b4625387ac8c9306cc4ec42d985b224a225bc2d3089e0e842a28a1285270a4c40343b9896e1e3a164c18d09562c92149c29316290a6e12f831a85271b4416487eb0352160c2a382630b320a6c14981df03a2192443787cd12da216c2b4887710c6128c22383fb0b3a1b7c37288ed0d320ba4175841110ae08f42a983750b960c5403a83b890ef077c43781d10f9a19244b6885b0da20b243f58583096e1e3c59b85cb06ea217c2c388568da30b243f5826310ee1b444f042c984c6166425b878f09d20b2443b8b4d040a1f340d98b2d10ce077c3248225168e21ba5a6c2c910ee15f413186d1107e2c564338b15165b18d459646d190ee15f42a382630b3212dc3c784e90de223642ce81df0c92128c368886e968f0a04368c863166e0dec2ed4635896e1e3c09784730da10b2616382c90c6a2c5259ac4ab0b392cc60fa87f896330ba418e496d858a0b1c1b58a9a8f5b07cc3d6486b85d60f0c33544bd8a8a090c2518307058726b42cd426384c6201a14ec07b0641098e577886b05360a74149826309062cea131c4bd10c62bbc131886b05360a741618293059214142e785c910e621dc2a18649167607440cf87cd0f5a25b4257897510ce1b941fd8699082e2a4c11e8a47108112f614d829d0526201c59d886b15de11dc2e788730b9221dc2ea885f00e6260c1ba84bc92db04bc58c48c98106072a308c0e90c01131e464857084c7098c25bc4b7100d12f61b58857018e216a25bc13905360a741498b3a8967150c1d0896d084d098e24c886b05361e3c26384bd096e12cc431861110de120c2ea85c910be21dc40382630a8626ec37286990dbe179c16282c7023a07443e6812f10ce2cd442d8b310a5615d41954b358ac6031c42b8b03032e2102598c9530626))) (q (q (ReplayFast.packedGroup 6 0x115c253832690e711d424a86cb081a292a270c12f1202010c29984e116ad0c9e5a685130a0e104c34c86b909e613241938b568d3b02fc365458f825e072c0e685330b7a2d5a2bac0c5164111a603a888286b704c421f42a586e611a2062c167018a0a94007836b01121494161835a854b172c15243298a22141c1d08a290d390a96194895501e215d428a85110b8621cc152833506ea163c518490189c6219c42f42a58652170c43985c9136a03c42ba85130a0e2cdc4948a0b09461b9434c82a5088a104a152cb37125226d44aa826b128e28c41528a130f9b00ac2db4329801e04bc23985c906521eb44bb883b087e13845d143298a5214b452540c582ce172c0b385a901e2144406287cd06521d0c40885c30a4a205c1348acd101e0c945f1432986521962292c36b0ced0ca62e187cd15b2149428a851103b600c4194879e81fb00f407e452581120dac17a8b73065a2de429247cd92da076c51145758ea215a43ab443790060a961a487cc818b0a940b3857515b202241b58677086e03144eb457582ce0a9456c836b01120d6e2bc852d0a562902152c167054a1114233846d06b6203c40985c3102e240425186990dca25421adc2a508ce11b41ad8ad908e215d45b181db0f2a1e7c3cd878b0e260cfc16981ab10df01d43b045dd80ea1dda1adc5c302cd0a960b382a50f0a1724406880b01e21d0c4a38809066e204c1ad880f10de153c2ee486f928e20242bc85c306fa2c5440b435b901603c43a1894710120cdc28a85110a0e154420287fd0b860df44bb8817100610ec1d0846505a613242cf8b1d0dca12644b78aa7130d0a960b385c902ce0a942a9835a8cb3076c3ca45759762076c3ca879f0f361e5c3c88bbb0f99139e273833706922112273c879067e210a1adc5c30a22076c3c987950f3e161c3c842b9804e010a152c1670b860ae41528ad90af2251c19a8bb103b61e543cf879b0f2e1f343c842a58b860ae413385150a22141c202843b09922b643fe8947066a2ec40ed87950f3e1e6c3c882d30742167c1ad86e5045225bc5a0830709320a92177cb230b390ae64f38ad882cf059c15c88bd0ace1f6a15cc65909ce03c417785130a0e0dac5df8473166e15e44a985290a56153c2ba83db0baa0a143c785671156221c4fb8853057222e23c7c5130a0e1f543e787dd0f920ae43ec45758cb22efc23980f105de139c1b585790a9e14a44a98b37146a13fc3c788a11156221c45f8853074215d44d6869c8f1f141c2b387d30faa1f3c3ee87c907422f6c34e44ff88e60dac132802b128213fc146469d8a2a141c1218349060d196651e85630ace1f5a2bac5110a0e21bc2cf877d074227fa2b2c0750ec5139e51d85670aca1f42177c75f0ace1cfa0b3c0f105de059c45e875b0ac615944578891087304bc1b0c0890e15059e07881670e8620642b185651022202c1b5848082cf059c1b0837b0872022424083310a5a14ac27189d713d61376095826910ae29fa198c37b09020224189857904d227ac198853507ea275c0a280a2890304bc3d6852d13ad10e61bd8b370baa2a14239812f0f5a2d644a385290a5a007c1338b57038e03540c0804309ca014c20ac29904b6291a1b0c16701e2144c283893b090211cc1b189530ba215e459b85d50e9e1d741b087550eb21d2415cc4a3141d059e0788b8902ce0dac0448b3705f6007c16189530af228d4296852b13ae0724196812b025e036413483d70086066c15182e309ce291c15c8504858711cc243826882cf03c45c4875f127611cc097822d13de2e5c2ba82c30322080c0b384dd08722d1c3c7416781e224ec5c48b9708e60d9c2ba82c3032204bc4f7838b0eaa1d2419a89530e9e08b4264875f0ea61bec3a2875905a6115c12185130a22145c2838b13082a129424d86950d3a1a642eb86ed0cb21ae40f585b504fa13e40b3804b809620925cbc0f1127611cc0398a3497132a14239812f0902296c4bb8b5b939210fc22085330396071c04181810871296e09784730f5a2d6451a852d14b6007c13380d514b2010a177c2ef164320542d3c1db0f39117e03786ca85df0bbc5ad8ad906f6144428385d5171220643c28be1102e158c2b2881110161ff42d3880f08be128c5908900972b01bc3634b899406158c5c48b9183b61e625c4cb5b05de2b641bd85d50aca2e243fe85a716be2ec40ed879b0f221e5c018879f0e26282c5c7c5770dc9283e1218457141e282a5afcb5f12a52d6e2e882ee89031d7c2b2875085df03c45ad85db05de24ec542836b01120bec00f82690982120459fc5790a5a14ac4eb81c9065a05f406c81350086001c0138b3e85df2d9c5ad85db08da2b644a384e90a222e3c1b580890ffa0bec13282ef101a2f944048803162e203a177c1db0a2a141c3ca87910f161e5c3cf83a10692090c1778a8e971f15945b14b8983b61e4a5adcb5b16ee158c5b34b778f32076c4084b5b8b9e2b645bb836b011228d45ad82fa96fb1e144048bd517ca200c407864d0f4d2dde5b1856516cf280c40c4b638f26076c4054b5f96e62d6e21b8b7913ad2a1654285630aca223249dc75f0ac61d5a078c0f11275023624a808c96af110c377843c969b2d342ae855f11192d364488569115d2d1e299812f16f210fa0e7c2190366073a4ccc12f16f20e321e9c3d306592476095804286b7) (ReplayFast.packedGroup 6 0x1bdc379867b120e0c6c28685708dfb0c8c4a886fd102a2064406881106d60df41ba880b1006202416a89188dfb19644a889990dfa280a4dbc5830b0d26d60d982c714d6072237ec6fd03b61e741ba87908dfb0c040ed879d0f3e0dac37e499992a20c8c0ed879d06d60df42e7870c931f1de41ba876c8cd71534335495d91220dd443c417b82f62af24a8c1df149d0ae600c82b88c17039c305492d8dfa1e7a191c323066a2544097892d103220342a0898f0ece257440583b90cce1b342b8838d06e62a0c40443b990160f0c09786730dda230428d8589063a0ee43f0495d8a8204bc19a808906be0da40e58809100626641d1880f13ba116c4ae498f864624b440688190a8225440978335136a202c4c787e10352162446086f10dee1bcc33d89070ae211141c6837310120bac49485fb04ba0fe421f498f925a203440c832312a215044da880b078604bc19a81b3058e138c0e380d500f6020c05082011276204c4c7837310122b4c1c58673101e1b34528498f9016203419a838d0ae207d44c749b5825e02244f783890d8d0e36401826708b60e34407498f902e2b94366496d8d9a15c2460c3c3025e23042d78201099225560e3853316ad2546191892d149d250607288f6925b077c191492987862e1a009c013002e299c38e491b835a020247fc0750b1d20d64a688d310691c6e0d982c70b22138c38d48ef81be0faa475c3c305d6031c3bd88511152039c1d18549048623ac1f543618786289447f827886b70f0c55786f10dee236433d8279110a1ebc4ba887c86470cd41ad812f0c9a1ccc44e8815117a0c8c1af83731122099c42783c306c222d403a877901ce0e5434386730dda2abc3fc81b3058e071c03d820116d50d86097846f087e14cc0e580d5014224ea191c64d117a227419a83230ef20d8449283c30ad90d86326812f06c20dfa275c96f0d1627d2191c64d09d6022419144eb8c9a220c44e8733025e0dfc0158475029613ac49d8087064513ae326889105d622f41e1812f066a22d4477825d063623f437984eb155e2cc445d48ef887e110420581788c9b04bc4bb847316b50d6e1ad8b210c9a0dd41be833511de2064405880d1012200c3b383c30a9a0bac1d1830b12de1a2c5c589199026173c063881691df280c47786588bd315f42f4491781ce15d2477c33506ea076c3c7486b9316224c442886b0ef521de422886b0ed52006445886b0ee51e3e3c987910ec219de1e1856b8a9a15aa326c37512ee0df433b881910161e1440688091006031c40b81f70b9e1e9c409807d0c9a203a33bca030cb219dc0ed86fd8f26031c3c8467783b618c63c9878b0f221e7c0fb81f50b9e1dfc0c8879b00fa2abc3cb86f1129a206a03ec46700f9183e03786da8bcb01bc362458f80de1bfa2bac57d0752151c48b456d910626242b5c2eb0cd50d6e1b58b20864701bc24a83230d9503c6206835a80230044078855d0a2f077c408451581122dcc0388b79131e1af2289c10f0d91141e08886c889c3077c3e1443983be1d0a078c0110ac203c427087c281e303c42838089087204bc4f781cb036a13843634439887213843c245078022157c280c1df101503c6078874309c3077c00842dd84ee013416e443983c60042053c0a716e510de0ef881887cf04bc5bd838c87a704bc0e6436793221b2a194c49515fe1b2a193c6311465029e03882368023029c00882858fb6059e0e8881482ab194c13b40c582221b2a053c01102ce055405386fd0b8628b42e488ef01e2031443b836b166e246c50586e50d32128c28381d111a21f5a062c73f0ad61d5a053c1550022059c2d480f108e6029c3a1850106d6254c2e187fd0af2202440b880f0a5214ac2e4808f17c60a1421b40a782aa00440b380c5014e11cc2e485c3064e254c0e8878e864f029c18182b186d62cda062c0a70b92170c566836708e62c0c56885290a560a12053c47301e20ac44a38b2d064e099c50885c307ce16a42e485cb1232029c19484e713f215442028ab90a2a144428382d3018a0e84372896f060e08f44c38115093220040c68b40864f170c1f385111606172c59681d10fa2161c3e942b18e7e15b43a8415580222efa0a9c5c90b96226a0a8c1f30efd03162888507165d029e496856d111100460b380f1018a1d6c2ba832701121c2c008812701e21d6c193833506be0d94441889d01e21d6c28a85170a0e117c4f68778802304ac078875b064e022439980a7004a028c00880fb1139004639980f10eb60c9c09580a7087200441348676814f022448080430a6a0f4a008c0f10eb60c9c04485590ff203c43ad80890056028c07a8779008a036c0938731106e21b428a85110a2e141c0de86270c5e175c30788dd0d96023402e80710402220c0f681eb0746029c052830f01720ac400881530bca05440aa85f8864f03c43ad87330a22145c2838b4d064e22ec494808701061384012846b12761eec45a84ab136d0c9e19385c711390d0e253895e864f03c43ad8b4d025e224439985111252163c043808311761384012846b0f7624ec45a83270686161c4974343825e009423587bb0a261444283847514b2014c45a838b051e12ac453823d0686167249dc19b062124a65a68873825e1c2a2c7c0f10eb62d3409785c5116a163c041846b0f7621cc193cb4d109e099c169838d114e)) (q (ReplayFast.packedGroup 6 0x29544ee88dd0ded18fe0d2858f008e007c318c1db125917d6171828c803f022417d801f04d22cfc17d863f04d106962c780470b32153c2bc85cf03b61e443cd854d034a11c442087eb04860d24169815704ce18c43c74157888a022417d825d02ae09dc0e681cb058e1944100853503221bb4196858915e506962a785cf0f361e442bc87990bea1e4c38682eb08f61e5c1fd82db034a06cc0c8858915ba27822fac7990a9e173c3cd857904e60bec0c8825d04d2278423d86f50f2e1a044b442fb81120bea2d3c1f30f4d0e461c882fe8b1f0ad42b6ca490f090ef604482f5060a2b040e443238b22155c0d9808905ea0b1c27181af021a02aa15ac1df0b4d09ce04489b502060b1a05bc07501ce1d82055c5910aae14da050c56d0ef1011e19186fd008e228440c88b301422254139881906fa214c12f8375110e0cd40df809501561df404f806f12d61a42055c54d05d6039c1d1866b06160ef41e286670ce225bc33985f50dca1a2c53380b713ea017c45c80810b9e180c45f860d14ba02aa156c97d0b3d09ce023816994022062050c36b1401011e37e8169008e0c8c44c880d014225ac1b5888906ea21ec175837d108e097c413885d066a06fc04a854d074e1dc42f4889f0b9e226c22784cf05e201dc02e81b70396072408e820108621a8c35486a50f8e234c33d86f307960ab453385b10102161430440a186d622241be884704be0dd443d87230e42209c19a807b0106021c0508a670cf223f434086a70de6067413981830336226c22784cf085613e428c840105ae0b3c3238a95159509ce4c886dc833b11f42418897140e226a023c16906ea0df41b586fd06460cd404f896b008e2044405880310120f0c05c825f103e1d9a023c37506d60cd4023887f111a0bac1e1866b0eea01bc35e404786ea0df41b58335008e0f0c05c819d10861db416a891711ee220205cc3c30b1e01bc33f854d05aa097c0068b510b9e0e84307404786ea0df41b5856f066a257442c871d104621142f2876f01ce0e8c137886b0b9e223c22782d3099e27d434386930d1a1bb42fa86a70172269c27c8047056a08940c48b8284df0e8c073854d0afa245c5478a170dbe1b94374851f0bce1bb44b7868f0c8e0c241f888e704e609bc580419d8a9a031c0ce88f78b9e21aa43bc47d090625fc48c819d87860bac43b866b05aa1dda0bbc01b0386052c0bb819b0086067430381110d89207e2a68b528e33080409581bf012a009402188f7042e210c42a8719103e1db405281909233210c16a888089d70e8c27589e291ef0f0c063854d140621ac43b82d511ed19de36286ff0cee1aea07ec0cf01fa088a475c3c301b623ac3b6857517d923ae1e188eb140623de2e78776900325fc400887c8d632abc12f86f70cf624a2337c2d5001918ae54f88a48c0f222c556888e82d305a42f1c80d09fb077c44e44298bc6185c092431b8dda0c6a1d3c06f0db90e6634786d682d31bf419181690e220e641dd83c3101602241b4896b04d213f21ccc169102a150419188110dfa0cd41cc807b0112020c40583a710120dcc5078802874f202c40a833515a619cc36685710892203c08886c6873305a440a85410646204419a83a70ece0e64405842910120dcc401845304be24642b886cd063719cc2f3831b0a36147c2d98aef085d10a640588150a820cd41d182eb16a20c2c333867111a61bb447c86cf0ae210a45ae439986be0e6440443a782d226540b488150a820c8c40886fd066a0e6440586070d9a1bb41d3820112b22e52303c5710892203c0888b94874f289452a899f0fc10e662a0832310221bf419a836912d6200c22985710d9a1b3c37688d3073208045f381c887330c8c1b482690dfa0cd450582b3152e1d9a159c96b172905a619183350d62077c43688370e6222bc441892f06be213c4ae825f078605a403d83210cea19cc47e88d90d0e1bcc55787f905521de40fa88bb0afa151c4dd8a8f14aa18ac32382b3072e082447b42a984be0f0c19088fd0de619cc34380e714222e344a082a90a122c7c2d9864709aa2c2a0b4c88306be25741e18323115e24bc427825f0e6220dc43686fd066a01d44c780e70bfa1424286831b137a19cc47e84d509ae1a1c3798b8d12820aa458585b2814b039c1e1825f0b12080c55781a912421be437b86f5074e0e6432186330cf61a3c340822b03da0c8418d8941014a017c28f81688bfb0f0c12f866f0df21bdc47c867b17b20c6a0b4c0810c06181c32285fd09aa05a4219466f8cde08044ac89a180e21b2a337c3c304be26cc33789a10cf9284607383c304be0c8433e86730d0e2e344a082a9142608245084a1391f22c9a508c2070bf22e0426a8b1e941f114c12f857114de0c8247bc4d50bf203a447b491988a6097c48c49ff8402080c32487f88d63027c3584367805612140cd8366924b06a456a8aae8d631bf43588301066a077c49283c30ada1de424a81cb024e117a48ec5a1123a0732358c30106fe022419182690dfa0cd44ff86b10a6a06cc19983bb03be1de43fc820314051ac618083230dfa27fc358837f011209a419a81c90396080409381df0ef2280c1dd84fd866613f411c4a0b85d2146c579833294070e8c07389210a3619aa4ffc30106fe022403789ff03be12524ffc1cb13f3049c4f6c1df0d9526660ef88ae9233) (ReplayFast.packedGroup 6 0xf0c1a080a110061c4410982b3101e01ec22485710d9a19cc56989948143114c12f80e480cf20442a0804701120bec0d282690ece00ac05180db00ce14ac2ab8555065a202440783bb06960e8c22483eb073215c2033c089008e00ac05181e9023a0bec12e896b0a82019c053880f04e6202203fc07f008e007c052815702c204bc0ef870b11221de404183c301ce0284147833f109e00ac23a82a50d3a052c45382010306152c115863b0c7a1bb43128b26851f22441e1812f0e16020c03d828f0c761a1c194812f0e16021c100822b03060274097893b029622d423a8395109d0a3e1e186730dda0c7428d88c0841f04bc1c5407f808e007c052815702c204bc0ef870b112201ec0418469078604bc1758337063a23f43798aaf0ff206cc03f84c9138e2d5a0b0c12f01120bec4f78160814b007c02380a50a7214b429585570aaa077c16d8779051e220c1d180e7115e229c1fd84e301120bec19689ff0392072c12e8269077603641eb8a03023a04ac0158043052e028c0228057041e29da16dc5571106155445388af0a5a0694135889105b622d420e802b090a16da20ec88313e2213a0d2c06f03490a76015829c855f133c546425384a611fc14541598336052a07ec733114e11fc1458111046902de190825f10850296023801f016e0294015815901fa0a3c135815703be22bc44882af0106021c2a5841d124a2dfa20ec1b313b6010c18d88b50c7e1a541efc46b127a1eea18dc4850be90abe4b589a0853b12140cd899112c10a3e05a83c303be02864418337014109ce1fd8449069610bc482857081fb007c0ac8089008e029401580a3016e103c4b581df04e603f40464273811225ac0f98118841f1cc441b8445090a10bc45a86ab0d46179c35284cf0c86234c35a86f30b6216d4115851b0b0a0f7c0c4830f104a0abc4d341e9858e03f40e64159803e02dc023806f034a01d4207897f03be22bc448888307f60bac0fa87f90b1206a456e8aae814b007c02381bf012a09a417d81e902b2029405a41e9816e011c13482fb00ea07a2072c0e50ae107a60ef88af109e22444f88882816f007c0ab8047016e07a4107826b024a084e015847f02220a3414589611656020c051805710b5083e023812500cf00ac04480a3041a03f403380710645083604483050391019e23f802b0112028c0d9859110b6015c1478077083a019c29b41e9803e011c13482fb016a056413481bf012a02960f481df10da20dc39888af109e1fe43bc8a69014907a61e182690366077c43688370e6222bc427877914d2097c154807b0bfa0724284850d0402198a0acc4e7016a0f0c0ef80a0816f007c0ab8047016e056409241a581120bec0b0c96b046d0566015806f08fe04444b041578036007401f80410b420b1c111412583be229a072c0dd0d9902de023826905f607d403a8999016a139c0ef884f11061ac43fc40b583be224200fc01f00471e540ed880c803f163c05b8023102e151c00f89470bb6111423684c1102209a44018b7310160f0c19f825f016a1f8403a876714661b7c06ec673053a0c6a05ac94708da204422288170982200c1348b731016130c26b833f0786151c3878805037e07a403a8767174e15d436f80e501ba1bb41098a54803f02dc01188170b1e011c404801f0ffa203c092880308e215e429589c30169049640b857d162d007e05b8023102e20242c78047003e02d6063880a804702dc3c2858f008e008c318880b024a1ff4407854b016a1f840d48ad517d2289410081c9038e020c09886c6816b18c4405854f0af211c4401833f0ffa203c1e184450b322f940fa876703e60b4c3d38aed094e13ec36086bf0c461a3c0b08b8b016a0e52092c0b7008e163c011863110160f0c2a785790b9e16645f2881102a211ec407854b024a1f842c481a915aa2b2a092c811036618fc34a893d0b4d008e2c780470a9e15e42228599016e2f943c2870f100a0254404854d024a1f842c481a902b21ff4238880f1006090c1a482d3106a055c32986890de2202c13e820f041a0f0c011839507d20e8c0754159808e153c2e7859917ca15e440884cf02a211ec40783fb02b2202c175848a82b30fec04482fb04ba25a435186a50bf61bcc1748a5f159505461348a0505f6202a092c0b70b1e011c2a785790b3204943fe847103e62df2092c1b31012153c2e7859917ca15e440882731016281416d847b101d02de2c781a5128e02dc2ed846d098209a45b981db0f3e1e4c3c583c3067e245c43740b78b1e06944a380470b9e18c40ed87930f360f0c09287eb067e05440c88203144a1bdc34780b707290546023858f0c621e4c1e18947088a173c3cd87eb067e21042a981b30b2207d43b080e7072a1a1c34986890ce61bb4321894d02a208040e381c9086a01ec58c853682a3152c2da85b30456146427641258b1e06942e781db0f36011c3188793128e11140df870d0f3211ec26787970a9605440c88589040606a451286f90de21bd4319894d0d0207ac49e861f02de040409286170c3a0ff40ac41518f32163c4a385cf008e18c4386847b0f2e1e4c3cd81b30c7e1a5449e81508c7f133c2f386ed0c3e2ccc4e0463180e20c8c1de41a5834a18c4023858f0c7e1ff40d2808905f6176c132846d0af214b429581c9065a08041dd81db0f221e7c3cb878b0742))))) (q (q (q (ReplayFast.packedGroup 6 0x1f843d3820b0b9e204c50284730172203c253836080970bec09e831d003e173c431804b101609ac502802b090e288414682b701ff0b9c01e8059026e014a025c2fb027a0c742e7881310c62044267870f0ffe153c05b83130af22cdc4018445101e0b4c3a683fb0936129407f87670746278c11786670cda25bc2f386a70d16048c27c804b02ed03fe09e85cf10c6204459b880f07f6153c2bc84450626200c15288130a9a069c38787ff100a07d43f086c70b12082c07f883f0de225340d8827c86c30f0c16984570af6132421d83f912bd0d6e22b84a705a61cda18ec2fb102a075c05b42fb83a202da16dc3c711dd0b160c689f50c8208aa14ec2c1057e16d2139c1d7102902de139854f027a007c3e187cf053a1e8c05b8b370faa0b1416887c8816f1f3c19a836b06fa25dc3e887c905521d8c05b82c50fa902de3e487cf017202dc3eb42c58566173c3ec42b3894e06344d2881a853b09cc2a7813d003e1f3c3e185cf0fb204543ea829d0ec6039c1d182a90fa20c4c3e489e312260522154c3c3066e15aa152c2fd010a15e4161832e853b007c09e828f80de144a13ec5fb048e233a139c01f04df13843ed425b87860cfc5c5424d8a9610620f4c0710d7502ae20681b9015506962a38541117506763f081f50ecd05de1a48b8a82c328e45c085b082a315344104149869227d20a2c0df0c2104f600f8bbe8173173c03e40b784be24a447e86f3155e0932056c66d0a3204f2033c20504061f02023c24312c9007e023801f1142206405680b700ce251c59b80b9090622ac45988b90bb6166403a877d01ce01c434880bf0402043c3df8bdf11b624f2067c8df0fd902b600f8047110e019c05b80b911662cdc45580ad0056214c13489f105f62252056c047003e019c05b80b9166e04e4056826b019e214c59285b6819f007c4438047016e019c05c80ad112a22cc59b8ab6816f007c5b34067803e05a2010c54913bd007e00f804700ce2cdc05c80211022203c0678809016e00ac134880305f627c440540cf8172251c581848302a102de05c8b37015a09ac05b80b9015a202c4048b37101e20444f888028043011c00f80670172055c59b8021112e22640a48889019e0094015884713e221ec4a38483028a067444d86a50de627843f881b300f1033e023801f00ce02e40108149166e225c44c8161128e2c0c241889b155a043c0674161817205241358b3710f6058405b884682c302e40a48889166e225c4f8889882930bec13980ad005609a205cc16114b5008600f8067017200840a489468043011c033801f017200ac13482fb004a00840ab8b3709ce20040bb807b0106021c33b8043017e276c1478201032228d4137887706c221fa0bbc02b09ce00944b58677036e072c0e4812b028a010c2bc82170a9e0644435858904b6161c38c887e8173007c0338047166e02e40bb89471606029c241862b034a020c0f4833f109609f442641e9966e2c0c4a38483053905de59b80ad04d605da05cc021003e019c0238b370ade04e405c89471606029c241862b034a01ec041829d078607a441c82c50eea1af416980e7017e0fbc08782010d2629b44fe41e983d20b5413ecaad021e19fa0f4c777109a1cb44198869055106964b580710d8a19fc33786bc8173007c0338047166e02b413580b7003e019c0238b37004202b440081570172020c04381e9146a0694137c76f10f2211444780e709d507a60ac81270ced02e600f8067008e2cdc01080ad014607a408e80b909d2173c241886b0af214b40e4820111d6096e3b7871d1046223443c826f108902e659b8801146a02e40d2c3c310ee21fc2b5877481731dbc4468879108a223c4f184cf130a199a056cb3701120bec05182c304d215e4296852b10b60cb401d805707ae291c14b825a8043007c02381a5015a0084012802b00ea139c023801f034a019c0ab8b37017201ec04180870086276c0c88203051e28d43158445054a223443c8845111e090c16989e1105a09f2147c9db0322080c2c48b370b9e0a3c1b0835b021e1bfa147c88d111621e442286c51126043c25984af0f6102e64b5806f0bca02e435e40ad808e007c0d2826b00ce02b403a8b3702ef02dc27340ad80ea011c00f81a504d6019c59b80ad016f121c2db40ad808e007c0338157034a0a3c043807b00de2cdc1598177016e1af443f8127017e031c0ac8223015a22b205bc3c312fe02e405b80bf0cfa23f410088f90de62c9a159c12b13b606441018159053a0a961e18aaf06c21bdc43f867b016d0a764468607021e1b120acc48302b102de13c80b682ef021c44685e5017e043c0bb84830c0d0a3e037826b12d6179435e8235144202e2033c0670bc507a60f480a284e702244b580cf80e21b72053c08912d6029a052cba70ecd01fe2b886211595019e2ec801f008e01fc40a87110a82019c097816110160f0c1a083b90d9a15c41c6802b019e1d9c152880904e6020c05240cf8e220acc03780a5810e083c49d899c80cf1504388801f008e2044033826b10160f0c1a080a1100600ac0528767054a2024129880f089215c436686730dda0a3c0158711014601c436389590402033c4e0829d10250a961a0854107462a0c333896f0ce61a2c56983e507d50a3e03d8083010e0c7414e851b1596204a139c96b01cb01c436340a58a82) (q (ReplayFast.packedGroup 6 0x18c10483db03b61c043c3878d0f261e6c11782eb0672097c26780b1107e0bc430a80a5137a12a437a863b0d6a1b7c1e5868104fa2b9c129822b006603b214fc26d04d20ad4104837b053e14ac4f581db0f2e27c43c9429f8af21754244429b86f61ff214bc37b166d0a562d5842a851f121449842818a8a16743728699120e109c14988a684b7111c12d427d8a8a23c2139c2eb06720a6a12dc4a3016105de0bb81df0eb505de03182090a9a05dc2e8875c82ef2b64039875900d215f412d875708e609cc2a889c90eaa099c25184ef02ed09ce09784730f5a0d8c0ec883b00d62d1c248425b80d21d240398759089e24d4058422f8afa1514227883f01621bc4254849d11b2191409fc39b0b3d018e104820500c604fc3ee81df0ba21f6a09fc063027e08ba0e6c1cd01060ad408789ec84a7097c267844f05e213e427a842b05560b5c20085f8827f080c4d482010366071c1008203135206cc12982b50b420824093812b10ae096c09f80a3010627b212dc1b3013e072212cc44b0fcd095e42b82b506f200ac051806113d9094e10481c90ba2020c0ed879f017e1b6a117c2090eba077c2e8875a80c7080c4d48225040a0824117830303be2efc3ed85d506f61f6403182530a8a166412b87d5094626344dd87d70dd61b9437388f90d321a9c2bc81bd13ca14a429087c9087a105c264823d09ee0b2c52242578a0e045403781fe84a711f41294063840a0dec2ea87d904ae08040a08527027e040c09686c90c72018c0f742578a5a2cdc2bc82538faa11cc4c687d6825b1c24096812910ae2aec364422f840626a410081b3045e071a128c1df115e213c3dd88a712ea12bc34d8a92845f08bc1288203135208041048649016a16841294251840626a40d982010b42089410481c9038e020c081837b05420a5414f8b3b0baa2cdc097800d04a21ab2129c2eb056a15f4095885704a6020c03781df0ef20eb42f48a17109e0cd453f425393f20ad2128c2810d7908be1128203040208243a081df15b206cc3ad807300d21d640e481c70e9201ec08e812f0eae0a04267844f0eaa08bc59b83630ea108be19c825f14ce2d24218420b92ea12bc5a142098b520c0407242078a12196a072c01f01ca03fc406417182e210b207fc74303ca275456c8bcd00e62052072c0e501fe077400f81c18eb201cc56c40ff94f2007c07f86e28247231c27940ff803e03fc0ee812283230924184412381ca007c3a587450df6048c100820504060824103873f032206cc56c807300d2089411385a1038e276c3ac8749023a04bc1698757099e0b54227875109f22a8435a86bf0086179c3478045085a0524300840112f1048e072801f02460c0c56c807300d21d643a481f70692153439c809901ce0e8c3ab81490d0e1a2437688d30cb620fa091c0e5003e1cf4091873903ea1d040ed873b060601cc03487590e9215340ed873b035216241598755166e0e0456a8177907e16c43ab84c90459048e2a780e705520e8c0ed87510e76173c18987590e920d2416240ff83ba1d4a072c01f03be07743ad40b98a822622025c3fd0bf1007e00f804b15521f7a052c4cf0bce1bb412b404b8096203400f81d10fa5012e00f81230f86012c09e80b903ae20541ba855304c608bc13580a50056121c07f828d0a06264407240a5824604f402580b9003e1f0c0eb8815045e202c1e1855304c6204440b854710060cfc12f8177146e070419080a50ce905de40b85470de2029646c8075014902e6091804b027a007c2ab820b101605dc1ba82630b9e02e407f8a048417012c09e835f01ae05de00f817702470744105801f0fba151c02581230aa604f4131801f041608bc13583750bb6120c128802b051a094c281894b00e2144a128c7d107861f742be87c9067e182c2b2422f845e254a105c04b0aae04f400f812306ea098c2e780b901ae03fc0e887d70fb21f4416a87c881ff0dd4015848714420a3412880fe81af02e42ab8313167a244459b80d707ae0a5c1d982591709048e0e8801f03be1f6a025c04b1012007c033c1d10f9d012e0258067102e15141d08a8f0dd623e400f80b782da1f0a033c20b0246012c00f8067016e031c0e887d0816f012c00f8a6280cf074400f813d06fa298c2a683a1151e1ba434786e512de1bac32186df0dda176c189852909fe14b456684870a4e1f543eb80b704b6080403382730f46144c0b185f112e607ba139c3fb0a9a0e8454786e90d1e1b9434c86df0bce121c01584af082e08f45238a210596140c12e822702960fb408e85ad0865096e1be8487005629541dd83e10be208ac0c189910d9102de09e848700560df400f80b70ec6039c3b441238096082c0e8801f0fba031c3e8836b024508be24185da8417007c0d8c13702ef09cc3e1413783be03a60e887da816f007c09e80b70fba15141d08a8f0dbe1b94374868f01d20a3c3d14123803e04f42a283a1151e1b944b78b370faa27743e440e987420b6c3768b370faa15142be87cb0f8a1c1c09c84af024608f412482430f92121c5238a210c6e0b2c12e87d70caa0fc432383bf01d2123a091c69912de2db418340b78fba031c3e8404b816e012c0e8880881730b0c4c0404b80960bec09e831d016e0cd41b5837d12ee202c40185990a9a02e43b383a3150625bc345825b17c902e640181f503ee) (ReplayFast.packedGroup 6 0x1eb4241875704e21d62035c1db0e760044096874f063a1d74181837106ba099c1b687530aa6173c068875906361d5c097883b00d61b4a18ec011025a1d3c1b6875306ba1d441e1833503b61cec48b8739060603443d242d585aa1d4218dc35d06e21d4416a8748802f08f44a24015802e00542174313895a1042036c06d0721094e2518252861b004409642f18c9a1eb2150c54305e101e60d98078853f0cdc150429d88ea0a7a0b0c29d02c10bee1cb87fa85e3113c1f142dd8ac6198216dc4470d6509562ab8254858b150c4e840a58ac6029206bc35d01ad01e627180788553150c58742a58ad228fa149c53f05250a862a68a82853f0da431b42598ad2096214cc54313350a5629f8a7c84e715a4139428180520c6a0cbc569032d09f60da8afe84c70d4c534425b8aa6098a12bc07b14cd094e1a8824308ae2bea11dc37705a108ce41f8909140d08ae041800c83b31ff409b81d900f908260d981c9038e020c0988684826f0ddc23d8982825b077400540ed8a8a128c121859d0dca25bc34c8afa80b304bc39984950396035404e893a8017002c02c813680c7115c58340598412018c00580ed06060dec14d85d50ba2016423985790a7214a407e817714c608ac0bc802b03a204b2117c2cb148d04b62be84a3041226ec36f86ed0b621324096843c8457082414d80fd0baa05dc22b85d11652298a076c00b01da04da0d6c26b051d03b600582090baa05dc076817d83a21f5a0bbc1d10fb103b6005805901da08241bd8b3702ed05e60e887c882ef0c044bf80fd04b6298c2e8820881fb07443ea402186720082076c00b060501665df800b83be002a02ac3d300aa028a019c18d16c1002e019817700c608242d48301001604bc0ab804f00b2213c1bc847500560d34385814b0106021c1c5819b010226bc272804305320b8453b4081825e11d404040e3825e16a40ab857d094626ec36f86ed0b621324040cb5715fa08ea02cc3010b52082402780b9025e09b43858089010602d413382eb0672259c453824301c622d422b808100b2146423583430f75038e23780f113d90206136826712ce06b445340598dda16c42648b5707f223b455a850e809f055c097837b0baa0a5c2408b5908e61eb413385290a5a00ac41489f3029605e403c80590829002e019817700c60824180800b009e213c015820906f222bc39980810112020c13580fd051e22d407185890ff2276c12b810f055e1eea071c83f0de225341ef40b180560de44578089010609ac07e828f04b622d2040c7330e16028c0958856809f16a42ea82970ba2055c4bf804f04d60204424884d10a2096c4254081852e0dec02fc4870f99013e1bd8331011202c429684dd0395002e019817704120c041368269009e22bc05c80811176038c076800b016a0ce412f817d060202e4031833905d6017c10441ad8cce0082076c20902ee0d9405a825f066a22ec18080b901da05f628e85e10a32179c14a80dc81c722bc22780e281db08240bb8365016a0bac19a83010172018c02fc0ed0cce0c3412f886d0e62091411f85d3116a0bc4267883f0df21bdc37a86330cf61a04533842b086201ec2908233023a017c163863481db097c05280e38ba622d2040c04f115e21b441b826d04d200cc0bb857d01c6002c05a833913e2229c040804f106e1cc443688af02ee00cc136826901c6002c05a83390afa27c40be88a680171ccc04489eb12d6002a071c04f0afa22bc4368837006605dc104833506ca02d4076822b010306b412f82eb0afa0c0402780b9006606fc03186730dda09cc53385b107920f2c26a842501c60202115c04f115e03b401988370e6221b419a820902ee0d9405a857d02fb05f40d6c6df04fa1de4088806f13d905f612f82eb0afa0c0402780b9006606fc03186730dda037453386470b620f241e584d501c605f41d58b0c82fb0bac54a85ed0099038e11f8645022205f2040c8ed01c606b44d58081075618220bec60313da017404040ed841205dc1b280b504be0cd42be8301017221b441b83db114e0fec12d844b04860a04578849f095a1914301866501da194416e40ed85d606fc33980dd11da299c1e5891a81c71b7c37288ed12de143a027c26d04d200cc0bb8209052e1744058804f115222c44f8889281630dec198852b13d5013e180820902ee00cc14b897f0baa0dec09c804f100e22b444684a306722e3c4dd404f8afa0c04104817700660a5c4bf85d500c60f6c07187251056218444588a505d60ce412f84cf089e02c4178822f014a26f425486150c761ad436f83cb04fa2b9c11584f9009e03b2071c25b13e2223a019c17700c6082415a85d100ee15142be8033053617540be81db0f161c043c387970e261fac3cd8acf137614a429586df0dd61b944e186ed0c8625bc3c985b114aa132426684d315fa10ec071876100de08da071c2eb0a8a0eb41878249152a038c0ca822a82fb082415a85d50536174403b854503b61e5c389879b13761b942bb833900621e4a019cb91056a08240bb837b0ba201dc2a2803302fa260c23d8bb082fb0ad40ed87970baa096c3cd407783b61e7a019c2b5041205dc1bd829f130611142ea826d04d216a403183010a8a00cc0448a9b13d60eec1e8853505fa29544eb81c90de201dc0be88d9044607c40ed879b01221dfa019c57d0a8a))) (q (q (ReplayFast.packedGroup 6 0x15142c0813e82c314f422d83450ae104b600186d28247077c00541018be61cf2074c57d141903963fe826881c30bd42dd80e081c7100421540d781ae1e64232884a81af113c228878a81630044072400b83ba002a046c19505ae0e0a040c55306ba0bd448a405986aa0d1c444400b80160024074400b80121d6c00580110b52007c02c836f00e21ccc06b808d00561b2c055809b116a020408888a6813712140cd8990810300243ad802b001600442d4801f06de01c436580ab021e1eec399809b055e0ef445780810fca0ca2055c0f3049d026e004875b001600442d4801f076e0dbc03886cb024e12543998323021e1eec15788af0156276c06a807905ee215c1708bac811b035c004875b001601c4062805900121d6c2d4809b011a22d204dc0110ba6007a046c05901ae023400488a70eb6002c2d4822b04ce2244427807101361fe42c48233115e04bc38580870d960ca420682230302110a04dc1b30012213c453845700b2035c046854b0eb6002c00885a9003e0dbc1158267076e155c03886cb024e043c3dd84a7031a0abc457840d01561c6c22180d505ee026c26483d915860fdc28c82cb0245023600488a70eb6002c00885a9003e01c410082030ff206cc2e989fb116a22bc15788fa80b3002407480090eb6035c005812d00121d6c06b8101005622ec0d280110b52007c005836f114e016404687f9035205bc141897515ea1eec147819f06220ef4135408d82c200243ad802b002216a400f800b06de1ccc10b821510ae01c40518367011202c445a847501c5016600488bb0202035c453875b005600442d4801f00160dbc02c87f9035205bc141897515ea1eec242828f033e2644188808d04d505be00481a514850166004875b002216a402c801e82c300243ad80110b52007c10082030ff201660d9805913f622d413888ae8203002c08080d7001205843ad412d822206b2080c00901d200243ad800b01ae229c45d816f040a00243ad800b0022035c1158267112206fc45381010272213c45d857d034a21b439888370dbe1b9437686990b62132411d87f9039a22bc027812f088222d4222812c847700243ad800b002216a400f836f01ae08ac45d81a50e66085c10a8857008601c401280a3038611ac3658251081a2d5a115cb73011221cc134416f8012229c06b88bb0eb6002c0b7820592ea1eec08781ad80e227b20b7c0090eb6035c0df88a7020204e442788bb0afa069400885a9003e002c1b783010e6220dc36f86ed14aa16c41dd84c902de0c5c0d687f9039a22bc0978954839b112c11541ad80121d6c0058301002216a400f836f117604043768a55077605bc2f380d7114e213c0d281b313f622bc1288197023a07320b7c0b5153a2a2a080c00901ae1d6c005810102c304444d041018402035c10187f9001208143ed81b30eb627ec45d81a50016094408789a081af002415a406b85d60ce4185405986f200ac32489fb0359013e02c88ae80170024008800b110500262d4806b01a2035c59b80d700d6002400885a9003e0a6c5c8400980d600442d4801f0ba201dc035804f01ae16a406881db177e1e1c3c687030a8e108c00885a9003e154c09b85d5128e09a43c5879b088a2dcc26787930592097c3bf81010f0606cc00483b1076a2b5c2ca840705f22d12080c547099e0b242be82030352278405282dd0df21b7c319828315be2a3c0f681eb09520e14080816f0521002603881b300120584089823882c30c5420d8536801314c42ca859700120c5206bc16100d600442d4801f01ae1744454416181ae01ac0278161002216a400f85d504b6174445888b7055e08263de810f00e21b6a0b0c06b01ae00442d4801f0ba201da06bc06b009e16a406880d702c2096c45180110b52007c2ea88a5099e151c2a98579088a0b243da8071021e1ab20b0c06b009e035c12d816102fa013c035825b002216a400f85d5115a128c14186e50d321b7c376882f10ca1ca42a980d104760cc42bc884b111a11140968201017e01c435e4161802216a400f85d501a209c40bb80110b52007c2ea813904e21cb441988690aa606fc11d83310af22134447844502c208243fc85dd0a8e15f41158283095a2b840d4839d0cbe186412086270dc109062eb85e70dda07ac0cb8647132508ae0d483fb00221b7c37285d70bce1bb4476869903d6065c32382f3048e040421442098022151c138816100e208244ba87b9021e0032104c25f07f615f436f86e50bce1bb434c81970856191c52a811d09aa0f2c1e48079008a2bdc120831282c3080410180bf0fee06cc11581c881af035c0ed879681af01ac02780110b52007c06b85d503b61e6c389879905061b7c37286ed0d322efc3c387010f1a00442d4801f0aa62d7c56789470f261e2c222812d0402080c1048782825b15f40088a550b622e4c1e583c909a606540b082410531035e03580110b52007c2ea827103b61e6a027c06b002204b40338011025a16a400f804f10fa0a5c5db404f802204b42d4801f01ae013c5db40d7802204b42d4801f0ba2221443f85d504e22202068c37b0022007a035c011025a1d3c0ed873b00d603443ae85530b520b442bc87ad0ba21d2424187570ea6035c16a875881a301ac0ed873b002204b43a7855301a21d5423e857881a301ac0ed8011025a1d3c2a9873b0af2) (ReplayFast.packedGroup 6 0x4d6211813484d7110c0be4269888205f20d2c43d02f9068e21f817c82af10ec0be412d89b605f2056c40b02f90106202817c807f108c1354039884609a200ec31102f90066236817c800b090c2a48349074212f4056830680070064002800303a21b1a00dc39b0349006638480190b52055a00cc00500061b1c0ef800500061a4400c85c30e6500663888005025a1cd401f85830e12010401c801d0032001400d800303be002c3998691039614b40ed870305e217240be872f064a1c9c23e814b022a068a01fc709008200fc01c801d00360b1c530412d83ba04b2164c0ab15290b1625185a282fb05f440842b58d3628320bec1df02fa22ba13fc583166905f62b7817d1132172c13f40d7888a279c06b42af874225c214cc01105350a5e00885410ae21b3c46c88d30742128c4e2422b81ce08aa0bec17d0a2e22ba148c36914e1094e0d488f5053d05f614b887f07b60044129829b11620a641be8b77090e00ac0be826b166e16da0bec3db0562228c14887f50022204400f818302f90a4614889b911590a66425834900220f6c14d88b107420a6428e8ab085330e844258349052222b416980e30d120fa41dd82690b0e285c44682e906d60caa14bc299115e094c14c88af052e1fd41ed801100ea1dd414d88b10a8e0c9a14dc5c3003d094e3ab829104a622b214cc2970fea06a414881e50eae01c435e81e303ae1e643eb8515111a0d040888541115a228c3148a50852f0a5c3ab81e5052e1d5c14888ad115e094e4ea81e104a622ca14bc0710d7a0f6c14b87d716ee06e400881270406007a14bc1d110210a4640881df115e002c2e488b2851f12ac3a3427f9166002c4084253801e1e620c3c94d11b2094a0b1c16d0fa504de2a184a308ae1042030c819102e15f40898547027200440c584ab0b3a2b64373801f0d4e04dc407845900c104de08984e902c604dc40880d7030e200a13ec8c50115095622d845702df044c40a413f894205bc09f865e849b00440d4858911d907662378b4713f5021617e8085065d07561ba855305a1073e0cb88d7152506660ea8a910eb5064e1b589d70a6a27aa08fc4d1023e10c20c3c4f509f6133c169808e830702242ac40b18ba2170c05841638ffa172c1b681d882ab003c56c4147808e02c208bc243022d04f60238808822f152c4b140b181622062089c81317c22f8c2e480470161041e13f8154820b064c0c385f881ff15fc24f859a81c7151446988d9150d02f62ca85368157132c071409d838e29644334065801607743af4047808e1e145248065101e011c008809d00e201d4363811303fe17442e1813c813b011c56c4065808e1e14008809d0b522b6400f8065102e02ac0308be0815711645f0409d9032170c04e804700ea2b6204ec819008e103c08b81070212040c08d8163173606640fe8593013a2efa032c3db0f1101862a5857d0946283415480bd0dc9011e0cc80610222040c08781050212041c407804700ca02ac3a181e5102a11cc24185cb1022204c40c85d104e2205a055c445101e152c3d3800700221c4403a836f03fe07e42e883b70b22205407f88190156075c0de87c30a3a148412a880b028e20440e781831279073e2e988128307253436786950dda179c4b48acb063215c20a3c44508de09f45ab8813040213242538ac50b6102ae22280110c5a189446a86cf0156204c253893d049a204411e8475170a200c0b0880a815702ac237881081ff164404e8a5280cb01840838109020a043c081800703320044406806500ea007c0ff85c3028e2052032c06501fe2062032c74303ca003c40a404780c2041c0848105021e040c003819900ca205402383db028f00440f281d70e861f0c03a801f03f2164c04ec1cf0432273a023c065102a0184088880f0a96042408780110e22203404e869f0d32253447c86b90d9e075c0de87c303ca06a43a187e100ea07fc2c882551016043c3d38111101e174c2e381611026200c22a84a7005626440c1804709ea132457e409d901a203c2a587a70022293403a81ff03ae1f0c2e983ff10261154253893d0826204428c8afd071209f42648201158602740c1899080cb0184083810f0206001c008895300ca01d40a381fe80cb1244181406183321b1c030807100ca1d0c0f28303102a003c0e58819028203fc2bc836d101906662a9881503321b1c0388a4c833306642a988150aae043c0ff8075149906662a9856c828f170c2e8801e815726fc25785d3102d011e0a3880f103220442b18711003e011c055800700c20464051819910ad011e224856306de0de44048803008e0a0e4a686cf052502ae40c8811028e203c0c187110d8e043c3d382831026066c40788191022158c526801f03ae1f0c055836506de0de440588091006011c4ad8020850714f425382da84f3002c3d3421781ce0e8c10b814884b3203c40b87a70fc212bc4654253895e0b12128c0fb003d091e2e085cb07a900de160803709b10906239823b825e27ec299843e8467151c2a588a884570ea44fa4223836e24ca10bcab30d1108162518204806b14ac19680350665081612184570822146450689ad04a506461cf8190805300a414442038432071a0e6c3cd15d21a0a0d6c06d0e3d043608680070b490696176830a833f047412c416f875605ba0c0c3bb04f105be258808a827f)) (q (ReplayFast.packedGroup 6 0x158c05040ed88ae03b2098c50902610b7e49f8112823f114408f42d186d20e4207fc54301fd0b361ed85da85930f6c1bf42c587b60b9a160c3db07a9003e1fb800e81f703ec00740f381e6003a15fc365001d0af61bc800e85770b9400742a185c2003a14dc2df001d0a661fa800e851f173400740f781ee003a132c5d5001d08161b7800e83c30dec00741d58ba6003a0d1c5c7001d061e1b1800e82c70db4007413b8b96003a039c5c50ba601ca00fc01f027621b20b0c2650345056e0088570826f0ddc007401f900a007c0ed878c803f007c0a38870803f061c2b7801102b6007c0b182d7002220140b08579071204da0b1c2c1057a0aec008813b10da058c43083fb100a002c43a81d510e2172443484470946125a0eac13b10da051e2e88146839b1744007416382c6061e3a581dd1009058e09d886d0022201400581db10ea1e342e58b37053621c40b0c2bf057a0aec19a837506d60dec42a8859001e0e8417584f082b721b42e58875001620120a9c5d10531051e2e180728277077c402413783a21f2a070cbc31101020616683a507e101ce03981470022007c03240738022007c02cc1e50871008e2d885af04222a52007c00f0045006e03e897705f1003e5d5800f02c21dc2007c38d113a003c039801b021e045436e8897036e020c0e58141128e21ec0a9838500b2128c1ae407385de1f4a007c75317a61d4c0598385071622740348073001e0264423803911362284070887b0276225c04082a1111103861c2801b040a2b2202cc13710f6016444e81e50ea601c400d810f0db9016609b887b066a154c18d8163108e00e40ad8753001e01645e980e10101056e0a98335030e025409b887b0aa60c6c2b783850a8e2174413815b11120d6405382f5056219743e98897075e074436f808f0afa2a8a0adc15b0aa6058c423831b030e0e142a382a11142023c0e8828f0fa5061e00d81cd0709058e0ea81e0826f0e1419a80b306020eb41c6889d026e22242628339108e054c0b1818709462cdc44b416391120bac1c285470dd61b9447c896f061e08f4510803f0132058a09bc385075a0b143f88b37112e0e142a3815309d2128c04586e512de1a6409b884703c2121c4068a3503a2060c3e942c5966e225c1c283ad058a054a09bc243061e147c09b41cd89462b220d6c0830ab1062e0db88c882c3006c08783a682b7225c09dc115003504c62888519098d018e30981608037178c0a98bab05de1f4c1c287b30a8e0044413872109d2018c44b80e5108e006c2d48131066a25dc1b5837500fa037444441318aa20e1425585470af22cdc17c84450f2a062c1ee40e58aa20df449b401b85de1f4c5d58063112e228413680c9003621ec4a3880d08fa1962064c36b01ca149200dc30104da22840318897070a1ecc25582ef0fa6151c008885d104e2224133833905d604c42ce86df0dca19cc2f3896f0276113c12f827301560c7c064801b039904ee1a6879503b6023a098c26d04ce22242a883850b061fc40d98559040601ec08e813b00820b741798133026212d40ad81ac8277113c12f849280c70e143d984ab17560bbc3e9854705a2211c22b82a90276228440681db0f2a0a3c43d82c900c50a3e1c2825b014e0c944448583039e1fc408e82758366080a09dc7b305de1f4c5d582d1108e115c1c284ab0a8e15f413889bb00c61b94373887b0d321a9c4a3825b064625243ca8267051e09d409d42d186fa0e142558011101a007c0ed879505a20e2422382cf864a0aa4164c51d1511037612f844f095615f44dd84cf07ba1b7c58e8185031e179c06e82cf05910e5e18b803e85df0744406426b8a8e232a0c3c3ad0115054e2b784bf02a6002c450413b8316128c2a1818705de28ac30d84c907f209ac09d439184ca0212134c2db04d10a96152896c871b077c406426b823a09aa1c5c1e50ea50e161c2880c854b179c267844d04be1f8c1524385870a13f21c4c52d0a5204bc0e581c7011216f419343858ade27dc0058bd483c31d4c0f080690f290bde09882f71502071a102c543040a1a6c074409d8a962a4a04bc6730bce025a001c0030139015600180548137000c04d42138006084a0acc00302b10cbe001832e8703000c595419b8006066a0d7c003035d08d6001823486e3000c4b04239800608e21b3c00310cd086e001821a86c3000c42f40438006010a081c103026903061e380c107d500a624282e300510a9612f8453099e0a9403d8aab01490d7e16d812f03450d761d681d98a8a06f60ec81bd0c5e23345e541d98a3a148c50c40058742151422b824309462d2c00240d78846035a0bec1d902f900d62118034847708ec0be4241848205f202ac05502f90bc6178817c86ab27ec0be434d92ce05f21a3c38d02f9083e107817c80fb01f40be434388462d32198c4230f6d0cbe49d817c8657261c0be40f181e205f214ec29d02f90ca61f3817c864f2d5c0be432396be05f218ec7eb02f9096e12d817c82f7108c0bd431b8f5a05f218cc9c302f90c564f9817c845b08b40be431396b205f204cc09902f90c4641d817c85f31ff40be42f795fa05f2179c4df02f90bb64e4817c826704cc0be4129825205f2098c13102f90996132817c85d310340be412f825e05f216ec46702f90b6e237817c85af11cc0be42d588ea05f2163c47102f9) (ReplayFast.packedGroup 6 0x13c3d48705128e03944c187af0f56139c1d082eb04be1e9c06885c905f61ee4169844f09e20eec1e28107047a091411f80b509321274177842105e60fe42978717071a2d9436187ed0992160c02285c104361fe205ac08b0ae61b7c0ca85e7031202ac1b1405b8f76016c3da855105e202d202dc7bb00b61eac1be831b04f21efc1c480b58f4e07443d1405b8f76096c3d7804f016a1ef4002805b0f71013e3dd813b009d02d63dd80a78b86013a04ec7bb00162c243df405b8b92013e13c87be804b0094017c90d0eb500963ce80bf116a013c05a879d102a02fc05c88b5001622f40018317007e0094017884f0056015c01d811680af1214130402f8f3a02d405f88b50172000c18b803f004a229c3fc802f023a065c35588f90b7100be24a879d102a002c45e8003062e00fc05a80bf005e098c45a80b9004a229c1a187bb0ff21cc448081cb038e011403d820100ae12bc2e288ba80af152c0d4844b04be073c04e86950bae19cc50e831f064205cc28d83c5029e00da017c8150016248a014c485014d0096062802900ae1254062812b073e11e40888815001622f448080fb004a068415d836f00b6117c25d802e805311e440a800b117a125448080fb007600a2062c18b0189015e23c81110ff2205400588bd00060c5c24a890101f600940d081c300ae2684164405788be1de40518057074e0dbc1d184990972168c45d40fb8392020c06240bf8f3a02e405a80bf000e117c0fc40bf8f3a02d436587bb018a229c3fc833d0212205400588bd024e000c18b83270b7a02fa05cc495102a002c45e81ad1062080a05ac79d01f6205400588bd00061b2c0db81ad12021fe4012845f0ef201c41d380b50172094a07dc00708d503ce12e858d14cd036602182b901f60a1c051825d04ad02d606c80fb01e6077c021812b021e002c05a891d06ce062c34840d981b2077c00580b50146078445e8117892a240205ac083021e02d436540d981b2077c0f08117025e062c235411783c20af442782051106043c0018115114e1b2c0cf818a81b30514041810f13da05142b7800b0106043c05ac13b0d2100ce25388d1129e00ca053c02b057a0a6a014c02905c6066c1e34003800602244b5808506d2029c01c812f13de08da053c0a7000602141b58141016a022419981170016088a053c003011225ac29a852b0a620bf40d74085800602244b580a713d6021411c40a7816a077c001808912d608dc2f880d9041a275c0978039014e216c02b814102b202d40058223148e121c4c085bf047a22fc4d88886844716fc45e420d860a000a06cc14100060224051802b004a0c144eb812b025e036402141598282000c04482bf060a275c095812f028a216c02183b101b3036401c8a9a828b009407d80a28283000c044822312d6045c106836b0d95045e0ef80b5800602244b586c70006004404481b705fa088c05a802b06d2273412840b5800601c4404854d00de1d9c4f7812f05fa200c01c89eb066a0dac15f881507460edc05a86d90d9e23e44698a1a816b00441c84003877e202c11580030282001c0da81270772080c06a87ef028a02d411e888b02b2223c08b85c3112505160a081b5024e0efc10180d5017e0ba43f483268233057408c4141877e202c0a081ad0bca07f42e180b4828308d40014117888e0fec2a184a30b060ad420840038a02000a029c35b129e24f2001c0031122120c44786ef1442211416b822b11160efc40580530f62129c04e86990d720d6c09d4053821e1b140a0818a800708ac44583bf1016000c42283bd00a60fec2258145021e1b140d687ef03be06a44488947022e21e20a2c3bf1202009401d88450456222c2808891028a223c130c19b129505162e18947112621e4002813a80a7099c40582ed05e202d2001c3bf00060ef448040038006223c115888b101605140978053148e02d20a2c045005609b4411871d007e0fec2238a2105160a244488343066a0dcc15e82cb00a614f454c8879023a1b3436786d70bce2534347842d085e1344130864b0c9e0d64187814507820fba001c3bf077a24040018029079300fc09743bd836e06d4362422b877a08aa1e3c41f06dd0ef640580e5016908ae0888845077a1fbc1df880b03be22445aa8b3706f6172443c83350b86223c2a68893055e1ba4347822b0bca1dba1dec3bf043206b41de43bf9016048c44a43bd817e1b121dcc0250d8a06d448043b788a623ca1dac03f0b6d0ece1fd844b0d410ec601582bd01450ebe2b8862114490e9e4d08882874b0eb4071439f81f603cc021439d807e0ca20b0c15d03fd04a6174812902c10e66038800c87230d4c2b8438d83121d921c5c94d11a611542518afa84a30a44044825110b50e16469894d16210dfe372896f00d50dee0f08b36856f0a3415b828a814b133c2f38a1d014a2c1421843298652020c107437982ba07e21bbc3450786028214dc29b05190dbe2de850486db15bc493800b1011061e09b818704cd0d960ed88088097002c058401f803e012a09fc01f027d041600f8104828b007c0a240eb803e03aa07cc01f01f10d8e00f85f88003007c0004359803e2b8a191c01f0c890c3e00f860085e7007c32f42ef803e1caa173c34d025e27bc13342e583be1e12143c2a1050d0b861a5853f074219a2163c2c70af1008e2b380228143)))) (q (q (q (ReplayFast.packedGroup 6 0x9142a4840f0ade002c0f0800307f6111c2678acb107e0bac12683cb00a100b6007816901d21bac47c82450a9205b2011c00f02d2093c12280e90dd623e41388549081e15bc00580610f0a078405b400f81a2003a00dc8d3074a0a7c449400f8ade003c0728196801f05a42b7800b047212fc12283010ade0054007801b032d003e0b4804b047215bc005880f007209140b4856f0016008c007833910162cdc5df802d05322a6a011c1690ade002c401400f848a008c1d6809d01ee0e6c1d58393089e05a426785630a8a15f42b7800b0ffe1c3c59b8785177e00b440582eb04be02944de86b50dbe0eec1e58adf001e04144ab402d966e00e40448193005a00f4081402380722cdc0b482450ade002c3c2802310160fcc2be8a9b07762b2c07186f0804715bc00587850e1e1ffc22784cf0ac6151412f82a700461f0c052804e80470bac26785630a8a15f40d3805b0d461a9446c85fb0de62bac2008022847308e4025c24f0ade0914180804b02d1093e2b781690016205a122c1690ade002c40481690ade002c02342398b32088a117c4a30a8617ba0b5c16b167905a6554816884570ea4109420f86d2029a0e6c173013905a60b481cd041e1f7c21b8025044700541664169828e05a2109c075013901be037809c839b084c0e6816884370af4015824f0169084e10d816882b3056418b82bd073a084a10dc8bf14121d7c10787a10fbe0dec45581e1002a05c410ac44709460b3a0f0c159062e078400a825b063604bc18982d70a5214b40e3832704ce0c5410a807909ca0a8420a420f83b620620c3c547075a17ba0bac54106962b1a0b1c175013904de2c58714816b1b3c46986cd0ce602d204ec09d0ef2077c3b340b5816a010a03ec015027604dc0b1818700f907fe1d081e985a604a20cdc06505522dba04ec09d0ec2076c3b3409d8ece066c04c809c833707fc00a87770ece083c581876b03361dcc02987670ade002c3be8b090e7207e40f4420f802a1ddc0cd87730ece07fc2b7800b0efa1db42e1877b09460e8407d41ff8ece15bc005813b0ef904a60c684ab011615cc373844f0d4e2d3c094419b88fa154400a87770ade044408a86bb0ece002c0c6877d16121ce41bd89e9128e170c3b5876d13161dec16983a1095615cc22782e7013b07443b140658a86128c506869b0da1006615182ff0139005627481130b9200542b78064802b172400a847701a2260a00ac56f09d2066c2748be303a209942e4856f09d20054089800b0fbe172400c856f09d2044c00580d10af214a429681db0f4204bc18a88e300f100560ff85c90ade13a40898197001620f43ef87a10906000c2e780d1128e0c5c45f8887007e00543e6885283ff13a40ff420d83521534008858307421b0a102c0030fa107fe0ed811282e3043c3cd40158ad200520aec171101d015e0ae805681c3057407041fb82ba09620cfc15d128505960ae8b38808b0594022411b82ba046a0bbc15d03f505161a7845b0486100c149410f809a22d407fc1df1025013602685510aa62204102856f033e07fc3bb88a516121d64037800d021e1f6407f83a10275043e0e88812809b0814409856f033e2c243ac804d1102251c09d847d114a0e6403a8777075205dc07fc127036a080c3fc810f0bee0112026c04d0ade067c4098b090eb20bc40bb404d8ade067c4098b090eb227a401c804d0a4a05da026c56f033e04ec447833705d608141d08545061615bc0cf813b111e265c426825f066e0bac333896f0ce61b9418f807b0ade0814409819f02760e840a285830ff215640bb401584be0cdc17583a10a8a090c22583070cce19b44b786730bce195c46a86e504e6013413b842701fe0aac00a4205902615bc0058bee83ff204c0ee8759060202cc0ff866d03a21f640018099062e00fc102805f86fa017a102c8a511aa0ecc42641ff83ba1d6409d829f000605da053c2d100560b54053837083e70d040eb81df03c6073c0f941f9821e01120fbc513008907ce0ef83570e85073e3e180030f0905fe21c875b0b86073a09ac17f026901fe22683c30b1201fa0f8c4550506206a0e7c75f0397048c3a141c388c2150400882a48357034c2b841a185a6128c0d5419f9172066e0058112832f22ac0cac00b101d05d60fb804482e707c4022417183ba1d5208ac115008905ae1618952829f11841c841458a8a167a0a0c2e7041d04c626481288257128c532412980820b740ab412187522da208bc1f3008900d6295852d063202244ec85bf006904261758337060e0fc411e822e81f709ec04540f9866e0c1a06cc15300d100de0ba8170802b0fec00a881d085605cc41284d9006e1abc1e0832281a71b6436788f9129a2dc2066c0250fb5032e1c780d3058103162648af8817f10240dc8536817b04c44e540b985720a4205ac2eb057a00f447280d8815b03340214051819613d4279816b00a203e2022c7a703be0112053c2d50251027605680bc80b71144090404580b60112035c2dd0655016e3d3809d03ce1dfa027c66700d5011639e80450efe076c3d340458f760114241848708fa1ee43d587b504f21efc09d8bd70b8600143d7807503fd01163dd80a70f4e1ef4022854300b61eec027800b0f7e17244a387b90f5e128c1d0808b0dca1a6446840458f6a1ef42a3805b0f760ac419887b10aa2) (ReplayFast.packedGroup 6 0x8ba047c0270f0a044c22c83010162205c251808f0afa15340cd40d99766009e013880301ba203c180811301b21d0c024800501490366013880301ba203c180811301b202c41a888170afa03b206cc0271006037440783010226023c00280498162205a013c3010266012403487c3090e04e44f481cf0a5214b40138317007e0c5405f83548093044c06e880f01b2205c251812d0742069c024808a826704cc09680150b320432096c0a500d103ae0fc86c681bb0454075847d0a9a004408987ff0e1e051c40b84ab025a200c09f874306a204d425b83031306037455f413f8a9a029415883a100960dfc4054135828e205c1a8808f07420762096c551025903ae2a880eb025b27a403440eb88fa051c40b82df0082044c401812d0e86029459b82b106920b4c4bb880b02ae132440b83a10e1e04541ae804b0dce1ba4353868f09ee247c1f48185031e0f14075412d8282243a095c06f0d8d009e01580150aa20df424382b7051a023c01382c4816702cc0b040ef81660de204ec0ef013903d607a809c821b16a4166410b8b8205a206fc21d02d1035e10f816881a708840b440cb825a05a2064c5bd02d102fe10c8168816f17140b440af8b2605a200fc54b003d00062a48000815306d417b40a1868a028203fc56300fd009e01385b68067111c019409f8a760ab2028c56900a100f62af803c80ef152c06940638abe018a03ac34b052d01b62a2813e80d7115c095400d83be0032007c0c9001d019e2a8806a809b043c2314035802a013200cc103101100360f181d7039d00262a8816d00ce064c05b800d013a039c004801908fa0ac459b89e9128e0cd401a83a300361a240a4817880332efc004c16d001a07742b7800902d2019c0fe80e5019215442c981b3043209d42ac81ad035e102405f810b139e01b40f7400d80ce07742b7800902d201dc03a8559001a027c59b400d83ba15bc004816900ce064c03b807502e606b400682030432060c2a880a906ea02bc0208019096a01b40b240af8b2605ec0f780af0196043409a85c0815302dc0ee856f001205a40b68067032601dc03a8173031a1564043800d0406047407282190306164c2a8801105f2035c0bd81ef015e091c26480a90d6a1adc2f388d9085a142c28c81db166a1e7a054c4f909ea0b4c255885080eb019c03a8bbf022a019c59b89770aa227a40c9803502da262c05b81d10fba07fc3e44077816e064c033855100ee02a42a380df032e00d41d08bbf166e27a44bb81d103d21f2206fc0770ade1fe40548547016e064c13f81db0dce1a9c255818d00ce039406f8b55128e1e2c2228a6481bf019c0ee856f001205a407280c904ce01dc0548547016e064c0ed80350742037c0f4878a81bf02a40c980350ade019c3fc85830b0e000a054c16d00ce076c3cf81110c1d01de033816d015201dc0fc860e815315bc3fc80b3016e064c03381dd0012065c01a80a901ca04545d840a98a8e0abc374868f0dca25bc36f85d70742160c0d482d3069205241f4815101be089c0f68387015218343418587079d065e03a8066816f005405b419383ba15bc00480e082db07742b7800902cf170c0b440bb817602720aac1c10eb504ee19f89f48263068c0b44103820600d6091803501c304ec0b44035976e038408a803481c3048c5398bb7002a220425580e1024605a401a8b090e9e2cdc1be897710860b4c0aa86b709f613dc227813082ab00d409181690ade2c243a78b37066a005444084ab06fa210c2a38977056221e446c826b0b3a1fe40e887cf069a09d42ac844f04be047403d8492806b21f40ef8883002a220401a8215032500d60ef8883024605a42e1803480cf048c0aa8168806b00d443e81df11060054440812302d222141b2879116121d3c1b6815d00ce210a0aec4a706b6115c0ae403583be00d2033c16713d100d6441812302d207743a7816d10860d943c889e902ce220c0ee874f02da210c1b28791024605a44f4848700560df403380350769064e0918a7282db220c00a8881024605a40ee874f10fa29cc09d83650f22019c001833f03f2068447f809c82cf0e24033415d93a61ada04cc28f02d1021640780e702ba21f41d480e30d12247c16580b303be07440ed88a70faa1e5c1be8487010a026401583970519029e1b980a682cb09d40b2871e8267051c40b412990261194401411b82462932056c1c7039204cc05641058246203a000c2430492092c000410383be220a07bc1e5102903a600a826f002a075c0b340d183b60c340b4815500b2009418140b783b605c2006c1b90376003405b86ca801b0034052c13b001d00360dd81b9046a08dc06886cb11fe153436380e90d0a288433f80a5002a00341698237074200143568129022903a60dc81bb0366074c36440d1837606e405bc1b303ae1b22052c1f50db5025e3e187cf03be07443ed87d513d20acc3e4406582e21e7c2f5879680c305c43cf87970f2200143c5405b802a05c2028c25f012d013e29d827f08c225f2025c3a1011500f61a083ae80730a743e8402d8272046a011c3f907f60d7a007c169001e00542b7800b1025003e122830102d215bc00580b1044605a42b7800b102e05a4122800f004615f42a4856f00161c3c07486df0dd61b9c47c86a7005a1f0c01c878516de019201cc6ed001e128c0b4857d0022)) (q (ReplayFast.packedGroup 6 0x33402480850a96004400c80d102ee007400181b3017e0cdc0e4835500f624f40198695099219cc0c08040803b02bc00a80010032034402480870566152c0c684a70fba025c3e4804b074214b4015837d0dd61b94374862312de1a64347815f127a053400e80db01462aec05d820f0126037c0f7401d8212083c3e8401383a20212000c0130002005400e81df027200c60b380cc803b0744009401b862e0c9a009c001018604f40558087010a0d2c02484550a7a005409c8743020615c436788d3020e073c14f81f90255000600e81dd0002077c00e400180021d7400a8209002a00043ae88bb003a07443ee8003062e004404380350092006419b801301ce0e8c10b801b10a219d434489e90056121c1be83f10a5a0b2c14683c901e5004e00c801500021d7445d801d03a21f74001831700920734009803f13e2017c428401385ae0bc4294852d0629000600e80150002077c01a8139000b07440664001803a077c00a8049000a115c000875b00d21d22000c049000a111c22b801d0946005409c808703a2033412d801900961b944b78001053e000c102820f0f9100060e680010ff1001600e80490946005409c8087000a07440668b0300260c0c3a482d300621fe408083a90342022c19f86e90ea21a3c0b583bb024100c616986fb0e8a128c2a181a90b06232c0468b1d07061b7c37386e90992062411282290bae1a9c34781eb00c21d44192822c802704e40e880cd0946096c03e8212800b128c00c81870032001409c81cd0ff207440668031000304e406685830352128c02586e512de1b7c33983a10022150c0218003062e0cdc175806702a2004c106813700020fec52b82d705e20974176404380de07da018c06911c1007600a8087009202140f287430062006440b80850086043c49c805b0752039407881f3003a0c5c09c8103010a1a5c04f86cd0b061f8405f81b302fa03841b0803f10060dcc140405b808624e40878743102e02140e687e103520394078805b003b112412a89030039016e042853d0c521a5a021c7430062006409c8103102e021429e8043075203f41a081048087084c3a14031902e00c449c810f010a0e8409c8103028a0b840728803089200ac00e4031810a115403a401581ee1e140ef80f7002a059c3ce4015802a2b6c00a81e701d9005607681df01f203b4043879f0e76010c3ce801506ea1c4c03283a901ce022c37286e70dd2074434c86a70d1e1e044a3805b01120bd401888e90659016e02d879280cb03e402182130e750186169833f072a0204279848d0fd9016e02d80150f3e0124032831d00d60cfc115822913e9010e00c80b101f21e1439d8bbf0f3e021c0ef8025002a016c030871300961b944b7869901720df4163852d0a560c643c9829f013a010a05cc5eb009102c600c8087177e03b40ef80f90f3e1cec012801500c21c4c1be804b0dca25bc0588a2f0f2502c618289d90162035c05c40f983b603b2026c56f0092115402640e1836601441aa4087810e077c07c8139021a0384012410d81c20a12085c39f0436000a082c4550946038a07ec0f10109021e04380b581561d0a058c0d31541021e0238105003203e409c810301fa0124042853d0b32026408780b11006041c3e181cf0676294436788d903f606cc4ed80ad010e02d2083c1d70109008e042833b062e012429e880304ce116c05882431026008c208894d12f503f607e81058262205a075c12f031603aa07ec04701f9040e042855f0ac2073a052c12f014903f600c80fb808a021207cc0f701c20b943ce40f783c6076c042c00f10290126082880f024a203c0ee8755020e03e407b88a901f60124581887d010a0cdc00180fc8093203c0ee8755020e00d407d80f901ce03dc45483a9046621240e887d500060c5c19f813b04ce1a1c344804911b2113c02889710fe503ee08280f9020e040c07b88a901f608cc407814303be1d544538003002a289c0858b0310fa0e8419b81bc821703ec083880f03be229c01a819f01ee22a400a8a270206050c3aa8003062e03e4119884904ce0b4c19f8049089e299450a86b50b0601443f941078f2e076c4074051836602fc05681c700f6047402841038faa074440740fb901e07743aa8213101e076c3cb81dd0eaa07443ea800301f203dc4548103039a26dc3f940f9901e077c453819501c103de40781df101e048c0b388a681eb0bac19d8a16815b02fc0e4404381ea010c06b80ac81e3003402c40ed811e1e12072c1df14a5038e13e857081bb077c02340d98ab615f404f40cf83b62052065c8130193075440b40b1901e003c40a845b0a7a0d3c05886cf02b502c6121800f102a0d3c1c540ab801e03da052c0cb04d1023e0078a4880fb0ea407d4049802a04bc120810d01920c42020c0af017e042a013c2130031003e09e83010162009c3c283f3102e01f44018113004e1e1402084510092203c00887ff0e1e023c1d0834905a603643a1800f10160bac12f84f1020e08fc071825f08a21a8c32980ab023e033a047c027014a2b6203ec049101e009c0728ad880cf0bac07c4041802a012440782dd028e0be403e810d102e0104013878502262b645df80e512ee200c094815705a61324064806709322c6c025406785ba0be44bb80f100ce08d41c0890a80930c04024808f004e1e1408984590742) (ReplayFast.packedGroup 5 0x12429e81cf057a00ac19d85b7029615c412e80550bfe1b32009c049002200542538013067603c2011c4e1002900160088001002a13a4026855b0092129c29e8004803b00e43c0401b83ae0056000800b80160212008c01100b2004400a81e3003605c200ac0150002048c0654015802a00440f181e502e210e40f981e30002048c024855b0a7a003407280230f0a007418b83770ae200fc40186cf090a00ac469894d053e259400c823d1255008e024844908ba007200ac0010022156c2b78049002a15f410589750dbe1bb40f181710036066453a82db0152046200dc0010092048c074800d01da018c00d8802802b00b4008805902e2000409180c9002200540b8801d8002048c024853d0f0a0b6c0eb87c3039e04bc18b88e300f21f8400d8267068e08ec100803c803700ac00e8118802b05c40008123102e009c00081d5009211241fd855b0a7a0d2c2b886cd03ae073c175824d03390046000800b02dd00160f981aa8003021c0248015000200140118803002200c40428a4d05a60214253845b0a7a04e4081814f0d9e1b544a686a709e61324042853d0272075c20987c3039e0fe4097801a8063200c0428049094e0d4c0094011800a02d400a810f010e0014042802310060d4c024845b0022000409c8103006202dc40b40318a7a00c2011c0050022000400a80870092008c0428a4d0066021422a84a7006a0064053880b068229440428455094e01da01ac1390206021429e83a3069615c436788d3070a08f414e8295101500ce04284a703e6004a018c4af0752038a011c005010a293400a810f000a00ac042801100020394011805700760d840d980ee802714f4224855d118500160ef8001002a021c02481dd000a1d6c0aa817f01a21d740208018800b000400a8011016604e40a98004802300440188013149900c610980490002004c00a81390206004429e808700320d2c0188813009a129c0f8857110061b3c36a802b129a1a9c49e841305aa0fe40eb87c3025e052c06281a48063006402480130022005409c81d70f86073c18b80311006099c4f880a480630054009802b003a04aa011c001002a034c02b401d824e06d406a809a8027077c008c015027200440098030802300740ef801d149a005400e88170022043c01380150272040c0438049000212bc29e834b074203c407280e300461124015832f025e034c5ba4011803a077c00e8049010e000440b801108aa129c0f980bc803b005409c8085003a00d4002401d810a000400a8139010e01240ee8013019a0074019875d0083057458187488067154c12d89e900a60854428401d802a04e404380010026))) (q (q (ReplayFast.packedGroup 4 0x4c0108001009214f400e81bf000a112400d8599005a078c3f081cf068201fc008881280370084000801b00660ea40f980d8800b004c00e800501d603b200ec01303ae29ec00280308037000400580150032084c02c401580460054015801a802b00540f28001002a156c024854900420d2c22a8571006a1b3c4698123053e00ac00e81bf039e072a00ec0150092115401a802b004200042ad8549069615c436686ed07461b5c34786cf11a6081c0608309047a0c2c28f8191053e278c0ba82d9046225342f381230e1e28e400f85b1006e084439f801d0f9100d60028163004600ce0008123102d00ae0008123011d00860008123010a00ac00c80010246001407d80010246008400285de8043078c009802b0032000409187850042032c2be800d875a03d400640218002004c01580190ab6012429e8123000a0394006833b14a21b6436788f911a60084401810b03f2268c36387e101060712015c02b000100c603881f6805b001408b402b8246011a013c1230001008e00a800102460014022401b8002048c00881708027046c000401180e6205a002c0050092004400080150ab607c40094005802a078c00280138002048c09e4005800a006c00081231006000409180230026005402c878505aa04bc180801100020054274804d0ab6) (ReplayFast.packedGroup 3 0x293c00a800f0012017407f800714a6000c18b803f00520edc40180050132005400c802104be0cec0df88170ffe14fc2ae80a10ae20f2c36686cf0ce62364533860500d9001e00c800f102e002400380e5010606dc00180c7015a1f842c1800d025500260ef800912a1006600c800101ba007a011c1d103b60332010c095001d00460088a1e803b0054226801c802b000400a801f8362033c01240158362016400a8950803b12ac071400f8002016401740018002003a004c0130d8d0006004800080370564000401586520002009c1110001004623f80008017200c3f0804f1025001608a80018002002c01380150032)) (q (ReplayFast.packedGroup 2 0x5c0084007802a0064001853f06962a6436788d301e20a7c0098006800b0064007801500061134274853f0aba205c0028009001a03c4072833b1532006c366880300a2002a006c019002a000c29f80910dca03c44838aa48013005400c853f0aba0d2c1d0801c8007000c03980fe800f04ac007400383be) (ReplayFast.packedGroup 1 0xc002800100450016042800383be293c0018005000e03c40728131002a003c00c8317007e0cec29f81c31532200c36782bd11a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486094 : (runProg 6 (evenMask 217) (s2486094,get4 s2486094 0) p2486094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h26 h28 h74 h82 h94 h96 h123 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486094 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4066 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1553,(R u57 Z2499 57),Z3390⟩,⟨⟨Z514,Z4136,Z514,Z514⟩,Z1853,Z2690,Z3733⟩,⟨(R u1 Z823 1),Z2117,(R u128 Z2894 128),Z3899⟩,⟨(R u71 Z1175 71),Z2271,(R u57 Z3111 57),Z3982⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,Z1598,Z2588,Z3525⟩,⟨⟨Z581,Z4152,Z581,Z581⟩,(R u101 Z1899 101),Z2762,Z3784⟩,⟨Z926,Z2195,(R u57 Z2927 57),Z3925⟩,⟨Z1227,Z2341,(R (R Z3182 u30 30) u64 64),Z3998⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4104,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1724,(R Z2645 u123 123),Z3618⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1974 7) 37),Z2795,Z3832⟩,⟨(R u82 Z1000 82),Z2229,(R u57 (R u26 Z2950 26) 57),Z3944⟩,⟨(R u28 Z1347 28),Z2386,(R Z3263 u123 123),Z4034⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z4120,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1787,Z2664,Z3670⟩,⟨Z771,Z2055,Z2850,Z3874⟩,⟨(R (R Z1102 u18 18) u30 30),Z2254,(R u57 Z3003 57),Z3960⟩,⟨(R u28 (R u26 Z1408 26) 28),Z2442,Z3318,(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4070 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1563,(R u121 Z2523 121),Z3430⟩,⟨⟨Z529,Z4140,Z529,Z529⟩,Z1867,Z2696,Z3759⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z2139 u10 10),(R u57 Z2915 57),Z3906⟩,⟨Z1191,Z2299,(R u57 Z3118 57),Z3986⟩⟩,⟨⟨⟨Z186,Z4090,Z186,Z186⟩,(R u28 Z1623 28),Z2600,Z3564⟩,⟨⟨(R Z621 u5 5),Z4156,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u37 Z1907 37),Z2767,Z3791⟩,⟨Z947,Z2214,(R u121 Z2932 121),Z3929⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2345,Z3211,Z4003⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4108,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1729,Z2649,Z3635⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z2000 71) 101),Z2806,Z3841⟩,⟨(R u82 Z1012 82),Z2234,(R u57 Z2954 57),Z3948⟩,⟨(R (R Z1390 u92 92) u123 123),Z2394,(R u128 Z3295 128),Z4038⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4124,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1814,Z2676,Z3708⟩,⟨Z778,Z2064,Z2859,Z3878⟩,⟨(R u7 Z1135 7),Z2258,(R u57 Z3013 57),Z3967⟩,⟨Z1447,(R Z2456 u64 64),Z3327,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4074 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1571,Z2562,Z3458⟩,⟨⟨Z541,Z4144,Z541,Z541⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2729 101),Z3763⟩,⟨(R u82 Z894 82),(R Z2143 u10 10),(R u57 Z2919 57),(R Z3910 u96 96)⟩,⟨Z1200,(R u101 Z2320 101),(R u121 Z3138 121),Z3990⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4094,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2619,Z3570⟩,⟨⟨(R Z647 u69 69),Z4160,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u37 Z1912 37),Z2773,Z3823⟩,⟨Z958,(R Z2221 u123 123),(R u121 Z2940 121),Z3933⟩,⟨(R u57 Z1254 57),Z2356,(R Z3233 u64 64),Z4009⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4112,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1749,Z2654,Z3652⟩,⟨(R u71 Z742 71),Z2025,Z2813,Z3860⟩,⟨Z1034,Z2238,(R u121 Z2974 121),Z3952⟩,⟨(R u28 (R u26 Z1395 26) 28),Z2415,(R u128 Z3302 128),Z4042⟩⟩,⟨⟨⟨(R u74 Z470 74),Z4128,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1829,Z2681,Z3715⟩,⟨Z788,(R u57 Z2076 57),Z2869,Z3882⟩,⟨(R u7 Z1146 7),Z2263,(R Z3073 u64 64),Z3973⟩,⟨(R u94 Z1534 94),(R Z2461 u64 64),Z3335,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4078 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1592,(R Z2567 u18 18),Z3501⟩,⟨⟨(R Z568 u10 10),Z4148,(R Z568 u10 10),(R Z568 u10 10)⟩,(R u101 Z1892 101),Z2753,Z3778⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2175,(R u57 Z2923 57),Z3921⟩,⟨Z1209,Z2333,Z3158,Z3994⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4098,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2632,Z3613⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4164,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,(R u101 Z1937 101),Z2790,Z3828⟩,⟨Z970,Z2225,Z2946,Z3939⟩,⟨(R u121 Z1279 121),Z2379,(R u128 Z3241 128),Z4013⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4116,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1761 u66 66),Z2660,Z3658⟩,⟨(R u71 Z751 71),Z2031,Z2830,Z3864⟩,⟨(R Z1046 u5 5),Z2246,(R u121 Z2980 121),Z3956⟩,⟨(R u28 Z1400 28),Z2434,(R u128 (R Z3313 u96 96) 128),Z4046⟩⟩,⟨⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z4132,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,Z1842,Z2686,Z3721⟩,⟨Z799,(R u121 Z2100 121),(R Z2884 u64 64),Z3886⟩,⟨(R u71 Z1165 71),Z2267,(R (R Z3102 u92 92) u123 123),Z3977⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),Z2488,Z3384,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4067 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1557,(R u57 Z2503 57),Z3424⟩,⟨⟨Z522,Z4137,Z522,Z522⟩,Z1854,Z2691,Z3752⟩,⟨(R u82 (R u65 Z840 65) 82),Z2119,(R u128 Z2905 128),Z3900⟩,⟨Z1182,(R u37 Z2284 37),(R u57 Z3112 57),Z3983⟩⟩,⟨⟨⟨Z160,Z4087,Z160,Z160⟩,(R Z1603 u96 96),Z2594,Z3534⟩,⟨⟨(R Z597 u92 92),Z4153,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u101 Z1901 101),Z2764,Z3786⟩,⟨Z935,Z2196,(R u57 Z2928 57),Z3926⟩,⟨(R Z1232 u96 96),Z2342,(R Z3183 u30 30),Z4000⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4105,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1726,(R Z2646 u123 123),Z3619⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1988 71) 101),Z2796,Z3833⟩,⟨Z1002,Z2230,(R u57 Z2951 57),(R Z3945 u96 96)⟩,⟨Z1384,Z2388,(R u128 Z3291 128),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z4121,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1788,Z2665,Z3689⟩,⟨Z772,Z2056,Z2855,Z3875⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2255,(R u57 Z3010 57),Z3963⟩,⟨(R u28 (R u26 Z1409 26) 28),Z2446,Z3319,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4071 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1566,(R u121 Z2525 121),Z3433⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,Z1868,Z2700,Z3760⟩,⟨(R u65 Z849 65),(R Z2140 u10 10),(R u57 Z2916 57),Z3907⟩,⟨Z1195,(R u101 Z2304 101),(R u57 Z3123 57),Z3987⟩⟩,⟨⟨⟨Z187,Z4091,Z187,Z187⟩,(R (R Z1630 u30 30) u64 64),Z2615,Z3566⟩,⟨⟨(R Z625 u5 5),Z4157,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u37 Z1908 37),Z2768,Z3792⟩,⟨Z948,(R Z2217 u123 123),(R u121 Z2933 121),Z3930⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2346,Z3225,Z4005⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4109,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1732,Z2650,Z3644⟩,⟨(R u7 Z725 7),Z2011,Z2807,Z3854⟩,⟨(R Z1021 u92 92),Z2235,(R u57 (R u26 Z2955 26) 57),Z3949⟩,⟨(R (R Z1391 u92 92) u123 123),Z2401,(R u128 Z3296 128),Z4039⟩⟩,⟨⟨⟨(R u65 Z428 65),Z4125,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1817,Z2677,Z3710⟩,⟨Z779,(R u57 Z2067 57),Z2862,Z3879⟩,⟨(R u7 Z1137 7),Z2259,(R u57 Z3014 57),Z3968⟩,⟨(R Z1469 u30 30),(R Z2458 u64 64),Z3328,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4075 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1574,(R Z2563 u18 18),Z3469⟩,⟨⟨Z545,Z4145,Z545,Z545⟩,(R u101 Z1889 101),(R u101 Z2738 101),Z3764⟩,⟨(R u82 Z897 82),Z2145,(R u57 Z2920 57),Z3914⟩,⟨Z1201,Z2329,(R u121 Z3144 121),Z3991⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4095,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2620,Z3589⟩,⟨⟨Z652,Z4161,Z652,Z652⟩,(R u37 Z1913 37),Z2783,Z3824⟩,⟨Z961,(R Z2222 u123 123),(R u121 Z2943 121),Z3934⟩,⟨(R u121 Z1274 121),Z2361,(R Z3234 u64 64),Z4010⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4113,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1752,Z2655,Z3653⟩,⟨(R u71 Z746 71),Z2028,Z2815,Z3861⟩,⟨Z1038,Z2240,(R u121 Z2975 121),Z3953⟩,⟨(R u28 (R u26 Z1396 26) 28),Z2427,(R u128 Z3304 128),Z4043⟩⟩,⟨⟨⟨(R u74 Z473 74),Z4129,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1830,Z2682,Z3716⟩,⟨Z791,(R u57 Z2080 57),(R Z2880 u64 64),Z3883⟩,⟨(R u7 Z1148 7),Z2264,(R u128 Z3089 128),Z3974⟩,⟨(R u94 Z1535 94),(R u128 Z2469 128),Z3337,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4080,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1594,Z2570,Z3509⟩,⟨⟨(R u74 Z573 74),Z4149,(R u74 Z573 74),(R u74 Z573 74)⟩,(R u101 Z1895 101),Z2754,Z3780⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2191,(R u57 Z2924 57),Z3922⟩,⟨Z1215,Z2335,(R Z3179 u64 64),Z3995⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4100,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2641 u123 123),Z3614⟩,⟨⟨(R u94 (R u74 Z684 74) 94),Z4165,(R u94 (R u74 Z684 74) 94),(R u94 (R u74 Z684 74) 94)⟩,(R u37 (R u7 Z1962 7) 37),Z2791,Z3829⟩,⟨(R Z993 u18 18),Z2226,(R u57 Z2947 57),Z3940⟩,⟨(R u121 Z1280 121),Z2382,(R u128 Z3245 128),Z4014⟩⟩,⟨⟨⟨Z386,Z4117,Z386,Z386⟩,(R Z1763 u66 66),Z2661,Z3661⟩,⟨Z758,Z2034,Z2837,Z3866⟩,⟨(R Z1072 u69 69),Z2250,(R u57 Z3000 57),Z3957⟩,⟨(R u28 (R u26 Z1405 26) 28),Z2435,(R u128 (R Z3314 u96 96) 128),Z4047⟩⟩,⟨⟨⟨Z493,Z4133,Z493,Z493⟩,Z1843,Z2687,Z3722⟩,⟨Z802,(R u121 Z2102 121),(R Z2885 u64 64),Z3895⟩,⟨(R u71 Z1167 71),Z2268,Z3105,Z3978⟩,⟨(R (R u94 (R Z1548 u90 90) 94) u96 96),(R u57 Z2490 57),Z3385,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4068 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1560,(R u121 Z2516 121),Z3425⟩,⟨⟨Z523,Z4138,Z523,Z523⟩,Z1865,Z2692,Z3756⟩,⟨(R u82 (R u65 Z843 65) 82),Z2128,Z2908,Z3901⟩,⟨Z1186,(R u37 Z2285 37),(R u57 Z3116 57),(R Z3984 u96 96)⟩⟩,⟨⟨⟨Z184,Z4088,Z184,Z184⟩,(R u28 Z1611 28),Z2595,Z3545⟩,⟨⟨Z602,Z4154,Z602,Z602⟩,(R u101 (R Z1904 u69 69) 101),Z2765,Z3787⟩,⟨Z938,Z2200,(R u57 Z2929 57),Z3927⟩,⟨Z1235,Z2343,(R (R Z3184 u30 30) u64 64),Z4001⟩⟩,⟨⟨⟨Z334,Z4106,Z334,Z334⟩,Z1727,Z2647,Z3620⟩,⟨(R u7 Z719 7),(R u101 (R u71 Z1997 71) 101),Z2799,Z3835⟩,⟨Z1006,Z2231,(R u57 Z2952 57),Z3946⟩,⟨(R Z1388 u92 92),Z2389,(R u128 Z3292 128),Z4036⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),Z4122,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1799,Z2666,Z3690⟩,⟨Z773,Z2057,Z2856,Z3876⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2256,(R u57 Z3011 57),Z3964⟩,⟨(R u28 (R u26 Z1410 26) 28),Z2450,Z3321,Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4072 u96 96),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1568,(R u121 Z2529 121),Z3443⟩,⟨⟨Z535,Z4142,Z535,Z535⟩,Z1869,(R u37 Z2716 37),Z3761⟩,⟨(R u65 Z853 65),(R Z2141 u10 10),(R u57 Z2917 57),Z3908⟩,⟨Z1197,(R u101 Z2316 101),(R u121 Z3132 121),Z3988⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4092,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u37 (R u1 Z1666 1) 37),Z2616,Z3568⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,(R u37 Z1910 37),Z2770,Z3801⟩,⟨Z950,(R Z2219 u123 123),(R u121 Z2934 121),Z3931⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2348,Z3231,Z4007⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4110,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1735,Z2652,Z3645⟩,⟨(R u71 Z736 71),Z2022,Z2808,Z3858⟩,⟨Z1023,Z2236,(R u57 (R u26 Z2956 26) 57),Z3950⟩,⟨(R (R Z1392 u92 92) u123 123),Z2406,(R u128 Z3298 128),Z4040⟩⟩,⟨⟨⟨(R u65 Z431 65),Z4126,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1818,Z2678,Z3712⟩,⟨Z780,(R u57 Z2070 57),Z2863,Z3880⟩,⟨(R u7 Z1139 7),Z2261,(R u57 Z3015 57),Z3971⟩,⟨(R Z1470 u30 30),(R Z2459 u64 64),Z3331,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4076 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1590,(R Z2565 u18 18),Z3470⟩,⟨⟨Z546,Z4146,Z546,Z546⟩,(R u101 Z1890 101),(R u101 Z2740 101),Z3775⟩,⟨(R u82 Z903 82),Z2164,(R u57 Z2921 57),Z3916⟩,⟨Z1202,Z2330,(R u121 Z3149 121),Z3992⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4096,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2624,Z3596⟩,⟨⟨Z667,Z4162,Z667,Z667⟩,(R u37 Z1915 37),Z2784,Z3826⟩,⟨Z966,Z2223,(R u121 Z2944 121),Z3936⟩,⟨(R u121 Z1276 121),Z2366,(R Z3235 u64 64),Z4011⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4114,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1755,Z2658,Z3654⟩,⟨(R u71 Z748 71),Z2029,Z2817,Z3862⟩,⟨Z1041,Z2241,(R u121 Z2977 121),Z3954⟩,⟨(R u28 (R u26 Z1397 26) 28),Z2430,(R u128 Z3307 128),Z4044⟩⟩,⟨⟨⟨(R u74 Z479 74),Z4130,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1831,Z2683,Z3718⟩,⟨Z795,(R u121 Z2093 121),(R Z2881 u64 64),Z3884⟩,⟨(R u7 Z1149 7),Z2265,(R u128 Z3090 128),Z3975⟩,⟨(R u94 Z1536 94),(R u128 Z2471 128),Z3339,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1595,(R u82 Z2577 82),Z3519⟩,⟨⟨(R u74 Z574 74),Z4150,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u101 Z1896 101),Z2755,Z3782⟩,⟨Z917,Z2193,(R u57 Z2925 57),Z3923⟩,⟨Z1220,Z2339,(R (R Z3180 u30 30) u64 64),Z3996⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4101,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1712,(R Z2642 u123 123),Z3615⟩,⟨⟨(R u94 Z688 94),Z4166,(R u94 Z688 94),(R u94 Z688 94)⟩,(R u37 (R u7 Z1971 7) 37),Z2792,Z3830⟩,⟨(R u82 Z997 82),Z2227,(R u57 Z2948 57),Z3941⟩,⟨(R (R u26 (R (R Z1313 u10 10) u18 18) 26) u30 30),Z2383,(R u128 Z3246 128),Z4015⟩⟩,⟨⟨⟨Z387,Z4118,Z387,Z387⟩,Z1765,Z2662,Z3663⟩,⟨Z762,Z2035,Z2839,Z3868⟩,⟨Z1076,Z2252,(R u57 Z3001 57),Z3958⟩,⟨(R u28 (R u26 Z1406 26) 28),Z2437,(R u128 (R Z3316 u96 96) 128),Z4048⟩⟩,⟨⟨⟨Z500,Z4134,Z500,Z500⟩,Z1844,Z2688,Z3724⟩,⟨(R Z808 u96 96),(R u121 Z2106 121),(R u128 Z2887 128),Z3896⟩,⟨(R u71 Z1172 71),Z2269,(R u57 Z3106 57),Z3979⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),(R u57 Z2493 57),Z3386,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z4069 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1562,(R u121 Z2519 121),Z3427⟩,⟨⟨Z525,Z4139,Z525,Z525⟩,Z1866,Z2693,Z3758⟩,⟨(R u82 (R u65 Z845 65) 82),Z2138,(R u57 Z2914 57),Z3905⟩,⟨Z1189,(R u37 Z2291 37),(R u57 Z3117 57),Z3985⟩⟩,⟨⟨⟨Z185,Z4089,Z185,Z185⟩,(R u28 Z1612 28),Z2597,Z3563⟩,⟨⟨Z609,Z4155,Z609,Z609⟩,(R u37 Z1906 37),Z2766,Z3789⟩,⟨Z945,Z2205,(R u121 Z2931 121),Z3928⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2344,(R u128 (R u94 Z3199 94) 128),(R Z4002 u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4107,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1728,Z2648,Z3632⟩,⟨(R u7 Z722 7),(R u101 (R u71 Z1999 71) 101),Z2804,Z3837⟩,⟨(R u82 Z1008 82),Z2232,(R u57 (R u26 Z2953 26) 57),Z3947⟩,⟨(R (R Z1389 u92 92) u123 123),Z2392,(R u128 Z3293 128),Z4037⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),Z4123,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1813,Z2675,Z3707⟩,⟨Z774,Z2061,Z2858,Z3877⟩,⟨(R u7 Z1132 7),Z2257,(R u57 Z3012 57),(R Z3965 u96 96)⟩,⟨(R u28 Z1411 28),Z2453,Z3322,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4073 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1569,Z2541,Z3456⟩,⟨⟨Z538,Z4143,Z538,Z538⟩,Z1870,Z2722,Z3762⟩,⟨(R u82 Z891 82),(R Z2142 u10 10),(R u57 Z2918 57),(R Z3909 u96 96)⟩,⟨Z1198,(R u101 Z2317 101),(R u121 Z3136 121),Z3989⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4093,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2618,Z3569⟩,⟨⟨Z635,Z4159,Z635,Z635⟩,(R u37 Z1911 37),Z2771,Z3820⟩,⟨Z952,(R Z2220 u123 123),(R u121 Z2939 121),Z3932⟩,⟨(R u57 Z1253 57),Z2349,(R Z3232 u64 64),Z4008⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4111,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1737,Z2653,Z3651⟩,⟨(R u71 Z739 71),Z2023,Z2811,Z3859⟩,⟨Z1032,Z2237,(R u121 Z2973 121),Z3951⟩,⟨(R Z1393 u123 123),Z2408,(R u128 Z3301 128),Z4041⟩⟩,⟨⟨⟨(R u74 Z467 74),Z4127,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1819,Z2680,Z3713⟩,⟨Z785,(R u57 Z2074 57),Z2865,Z3881⟩,⟨(R u7 Z1141 7),Z2262,Z3052,Z3972⟩,⟨Z1499,(R Z2460 u64 64),Z3333,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4077 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1591,(R Z2566 u18 18),Z3500⟩,⟨⟨(R u28 Z552 28),Z4147,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u101 Z1891 101),(R u101 Z2742 101),Z3776⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),Z2170,(R u57 Z2922 57),Z3920⟩,⟨Z1203,Z2332,(R u121 Z3150 121),Z3993⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4097,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2630,Z3610⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4163,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,(R u101 Z1932 101),Z2788,Z3827⟩,⟨Z969,Z2224,(R (R u121 Z2945 121) u123 123),Z3938⟩,⟨(R u121 Z1277 121),Z2367,(R Z3236 u64 64),Z4012⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4115,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1760 u66 66),Z2659,Z3656⟩,⟨(R u71 Z749 71),Z2030,Z2824,Z3863⟩,⟨(R Z1044 u5 5),Z2242,(R u121 Z2978 121),Z3955⟩,⟨(R u28 (R u26 Z1398 26) 28),Z2432,(R u128 (R Z3312 u96 96) 128),Z4045⟩⟩,⟨⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4131,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,Z1839,Z2684,Z3719⟩,⟨Z797,(R u121 Z2096 121),(R Z2883 u64 64),Z3885⟩,⟨(R u71 Z1163 71),Z2266,(R u128 Z3095 128),Z3976⟩,⟨(R u94 Z1546 94),Z2483,Z3382,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4085,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1597,(R u82 Z2586 82),Z3521⟩,⟨⟨(R u74 Z576 74),Z4151,(R u74 Z576 74),(R u74 Z576 74)⟩,(R u101 Z1898 101),Z2758,Z3783⟩,⟨Z924,Z2194,(R u57 Z2926 57),Z3924⟩,⟨Z1221,Z2340,(R (R Z3181 u30 30) u64 64),Z3997⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4102,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1723,(R Z2644 u123 123),Z3616⟩,⟨⟨Z705,Z4167,Z705,Z705⟩,(R u37 (R u7 Z1973 7) 37),Z2794,Z3831⟩,⟨(R u82 Z999 82),Z2228,(R u57 Z2949 57),Z3943⟩,⟨Z1341,Z2385,(R u128 Z3247 128),Z4016⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4119,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1773,Z2663,Z3665⟩,⟨Z768,Z2054,Z2843,Z3873⟩,⟨(R (R Z1098 u18 18) u30 30),Z2253,(R u57 Z3002 57),Z3959⟩,⟨(R u28 (R u26 Z1407 26) 28),Z2440,Z3317,Z4049⟩⟩,⟨⟨⟨Z512,Z4135,Z512,Z512⟩,Z1846,Z2689,Z3727⟩,⟨Z811,Z2112,(R u128 Z2893 128),Z3898⟩,⟨(R u71 Z1174 71),Z2270,(R u57 Z3110 57),Z3980⟩,⟨(R (R u94 (R Z1552 u90 90) 94) u96 96),(R u57 Z2497 57),Z3388,(R Z4065 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486094 ok2486094)
