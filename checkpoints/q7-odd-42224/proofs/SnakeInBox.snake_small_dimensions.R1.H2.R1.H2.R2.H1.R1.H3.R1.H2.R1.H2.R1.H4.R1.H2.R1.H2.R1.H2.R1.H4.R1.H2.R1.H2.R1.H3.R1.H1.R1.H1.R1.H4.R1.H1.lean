import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2439668 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123155772080156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226795) (lf 14832803989) (lf 8389615675)) (node (node (lf 10805715081) (lf 12885450816) (lf 10805715081) (lf 10805715081)) (lf 94905178115550791936065562) (lf 53332690051105) (lf 3547567)) (node (node (lf 35736342749213) (lf 139653010145376) (lf 35736342749213) (lf 35736342749213)) (lf 1581121) (lf 128108608659625) (lf 3227975)) (node (lf 26940786663461) (lf 12175328519692063703106) (lf 69826438291503) (lf 3539313))) (node (node (node (lf 11074117765) (lf 116559507521576) (lf 11074117765) (lf 11074117765)) (lf 91882494649641645491191848) (lf 16711950553) (lf 14093884496544902529086)) (node (node (lf 29138736029701) (lf 15301640259) (lf 29138736029701) (lf 29138736029701)) (lf 68723570860061) (lf 9445746397716005191840) (lf 3293467)) (node (lf 1335331) (lf 1153027620231053472) (lf 9150666052579048063176) (lf 3244369)) (node (lf 1044931881915957384) (lf 5167947789) (lf 13577312605488510992432) (lf 3383707))) (node (node (node (lf 110512261177481) (lf 125355869110316) (lf 110512261177481) (lf 110512261177481)) (lf 106114751733905) (lf 68725718605853) (lf 141304358969585)) (node (node (lf 1269787) (lf 126457259802696) (lf 1269787) (lf 1269787)) (lf 103916399599773) (lf 13134550210374361710628) (lf 3326251)) (node (lf 29140078338053) (lf 97926090784102505085681668) (lf 62129722662957) (lf 3318163)) (node (lf 26941055131685) (lf 1827023) (lf 9445818463007429755056) (lf 16107044871))) (node (node (node (lf 9961593105864873607174) (lf 126455917625396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11363464594523139899412) (lf 9298167940976811344028) (lf 9482770506746634698944)) (node (node (lf 85837127663781805736230924) (lf 16912449615) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956063) (lf 128108608413863) (lf 3440955)) (node (lf 99517413499013) (lf 1646665) (lf 132507057627309) (lf 3424615)) (node (lf 8707709976289488486540) (lf 8855446076609906966672) (lf 2072805) (lf 15033171992)))) (node (node (node (node (lf 13020446852) (lf 16644276252) (lf 13020446852) (lf 13020446852)) (lf 16040583343) (lf 1777863) (lf 2072701)) (node (node (lf 14027071633) (lf 13893107776) (lf 14027071633) (lf 14027071633)) (lf 104466222637210) (lf 12986944728738600517712) (lf 3326221)) (node (node (lf 53328528777241) (lf 138553766936676) (lf 53328528777241) (lf 53328528777241)) (lf 4362575921) (lf 136904835915977) (lf 3408201)) (node (lf 7046766601) (lf 1925325) (lf 140203907735787) (lf 3252619))) (node (node (node (lf 73735) (lf 131952670539816) (lf 73735) (lf 73735)) (lf 97318524526761) (lf 1117015867454554312) (lf 115457101795695841518534718)) (node (node (lf 46732801187861) (lf 16107724912) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311901) (lf 6913040483) (lf 3522845)) (node (lf 11208532131) (lf 680003) (lf 16040960235) (lf 3342675)) (node (lf 32438613270563) (lf 14832738501) (lf 132507192107241) (lf 3506559))) (node (node (node (lf 24740957888517) (lf 138550008840236) (lf 24740957888517) (lf 24740957888517)) (lf 8855234388183685070992) (lf 68725987057741) (lf 141304358904001)) (node (node (lf 50029859659795) (lf 139651399532616) (lf 50029859659795) (lf 50029859659795)) (lf 106115557073053) (lf 1892455) (lf 3178801)) (node (lf 88253503491431971867082756) (lf 117111478853765) (lf 68726792429613) (lf 3440993)) (node (lf 90673421238057828838834188) (lf 62128917192781) (lf 974899) (lf 10469212184))) (node (node (node (lf 1140957193) (lf 139650057355316) (lf 1140957193) (lf 1140957193)) (lf 1556646) (lf 69825498701915) (lf 3195139)) (node (node (lf 6936696433977169445004) (lf 123159530176596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11732696719620923834398) (lf 1071984270166769830) (lf 3211583)) (node (lf 1368103) (lf 99135754527527676485877828) (lf 9298240007368016167116) (lf 3359083)) (node (lf 3288719399) (lf 1744981) (lf 1876149) (lf 2031640)))) (node (node (node (node (lf 4630618117) (lf 98967321215016) (lf 4630618117) (lf 4630618117)) (lf 62125695688749) (lf 53332287332425) (lf 14020088513050138345532)) (node (node (lf 15944596496403) (lf 126456722931776) (lf 15944596496403) (lf 15944596496403)) (lf 1548349) (lf 12986944727638820388896) (lf 3260687)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 141300197744829) (lf 132506789388457) (lf 3539273)) (node (lf 128104447402149) (lf 1925315) (lf 140203773452463) (lf 3375485))) (node (node (node (lf 40133852209157) (lf 98967589650476) (lf 40133852209157) (lf 40133852209157)) (lf 132503030849705) (lf 6107586587) (lf 140754603065566)) (node (node (lf 116558702747780) (lf 16913031292) (lf 116558702747780) (lf 116558702747780)) (lf 68723570745373) (lf 6913024035) (lf 3211559)) (node (lf 55528088969251) (lf 1613893) (lf 1941613) (lf 3473749)) (node (lf 102816082665643) (lf 15906480269) (lf 132507192074417) (lf 11274616839))) (node (node (node (lf 86321394720901) (lf 12080144436) (lf 86321394720901) (lf 86321394720901)) (lf 3959840803) (lf 68725718556701) (lf 141304224686305)) (node (node (lf 120409073885339) (lf 15034081376) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808194401697964) (lf 65427854647335) (lf 3424565)) (node (lf 99517413499043) (lf 8412670172896167502018) (lf 139104396091627) (lf 3375461)) (node (lf 95119232770189) (lf 101553310987325458780586000) (lf 811091) (lf 12482723864))) (node (node (node (lf 5435957257) (lf 116560715481146) (lf 5435957257) (lf 5435957257)) (lf 4362412057) (lf 12913153249393756454942) (lf 3293443)) (node (node (lf 2214846491) (lf 16644735060) (lf 2214846491) (lf 2214846491)) (lf 140200686117051) (lf 57731273498697) (lf 3350935)) (node (lf 127004935774371) (lf 99135754527527676485861384) (lf 9298240007367613317292) (lf 3211631)) (node (lf 7449468971) (lf 46734814781461) (lf 17249018089) (lf 94568469331996)))) (node (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 62125695672337) (lf 15101272277) (lf 1153060608667254972)) (node (node (lf 46732801122323) (lf 139650862661696) (lf 46732801122323) (lf 46732801122323)) (lf 33539064504349) (lf 123710025113761) (lf 3473689)) (node (node (lf 123705863938193) (lf 139654083887216) (lf 123705863938193) (lf 123705863938193)) (lf 869299194305052832) (lf 136905372803273) (lf 3260747)) (node (lf 792726454291169416) (lf 5436448837) (lf 9372026984762097385646) (lf 3473789))) (node (node (node (lf 79791760605864921497911300) (lf 109962706092076) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030833321) (lf 1810525) (lf 140203706269886)) (node (node (lf 1677893641) (lf 13893173320) (lf 1677893641) (lf 1677893641)) (lf 106115557187741) (lf 59930162274341) (lf 3162411)) (node (lf 29140078370853) (lf 46734143692805) (lf 59930565189677) (lf 3162463)) (node (lf 837765199746654370) (lf 778319) (lf 9445818464107210014896) (lf 14227767303))) (node (node (node (lf 95118293049477) (lf 13893009460) (lf 95118293049477) (lf 95118293049477)) (lf 3557187605) (lf 123709890928797) (lf 141303956250817)) (node (node (lf 15944730714125) (lf 16107044943) (lf 15944730714125) (lf 15944730714125)) (lf 35738356244527) (lf 108203214755541699262988326) (lf 3227961)) (node (lf 125905692598437) (lf 12027628456416746422278) (lf 139104396091621) (lf 3506533)) (node (lf 130304812884133) (lf 123709085524113) (lf 2072825) (lf 13422362648))) (node (node (node (lf 9731940489) (lf 131953878499386) (lf 9731940489) (lf 9731940489)) (lf 94902964506261946789871642) (lf 17114587355) (lf 3482023)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (lf 12819325103) (lf 62129454227529) (lf 3547567)) (node (lf 15503515811) (lf 8560226109437932765320) (lf 69826572574823) (lf 3408241)) (node (lf 11879702695) (lf 12544200349672429731860) (lf 140754200363224) (lf 13087506460))))) (node (node (node (node (node (lf 1335429) (lf 125354795368476) (lf 1335429) (lf 1335429)) (lf 16040452267) (lf 990910679573102740) (lf 8523833451)) (node (node (lf 11879456905) (lf 13087801408) (lf 11879456905) (lf 11879456905)) (lf 94905178124557991190806554) (lf 53332690018337) (lf 3178761)) (node (node (lf 35736342749209) (lf 126459138850916) (lf 35736342749209) (lf 35736342749209)) (lf 4362592317) (lf 136905372803303) (lf 3260743)) (node (lf 3288670247) (lf 1695949) (lf 110620845065368920025317422) (lf 3359091))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 91882494582086001678942224) (lf 16711885001) (lf 14093884496544902398014)) (node (node (lf 46730922074117) (lf 15302418532) (lf 46730922074117) (lf 46730922074117)) (lf 35738221977629) (lf 9445746397716005126304) (lf 3326235)) (node (lf 2617548835) (lf 1153027620096835744) (lf 8855486620552901755048) (lf 3293521)) (node (lf 1044931881915941000) (lf 7315628109) (lf 111225344864161882050265136) (lf 3408255))) (node (node (node (lf 109960827576452) (lf 126455380754476) (lf 109960827576452) (lf 109960827576452)) (lf 132504104607913) (lf 53332555767885) (lf 141304358969569)) (node (node (lf 32437673631771) (lf 131954818023496) (lf 32437673631771) (lf 32437673631771)) (lf 106115557138605) (lf 13134568224772871192612) (lf 3440941)) (node (lf 55528894341157) (lf 97926681079912863791333380) (lf 68727060930637) (lf 3342687)) (node (lf 26941055131661) (lf 1958095) (lf 1007735) (lf 2031623))) (node (node (node (lf 1433745) (lf 131953475846196) (lf 1433745) (lf 1433745)) (lf 12685058197) (lf 9298154428528259072156) (lf 9482761497348356702400)) (node (node (lf 88521223397525) (lf 16913129596) (lf 88521223397525) (lf 88521223397525)) (lf 69823216705583) (lf 130857454854342) (lf 3522875)) (node (lf 8412490009117514285188) (lf 40136939708425) (lf 139104127590573) (lf 3457383)) (node (lf 8707709974640019669132) (lf 6107603027) (lf 2072789) (lf 15301640216)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (lf 8781505959783715651750) (lf 1827015) (lf 1711436586065690716)) (node (node (lf 14027202705) (lf 116561118134336) (lf 14027202705) (lf 14027202705)) (lf 855787295844155546) (lf 12986944728738600517664) (lf 3162383)) (node (node (lf 35736342732817) (lf 139653278580836) (lf 35736342732817) (lf 35736342732817)) (lf 4362477601) (lf 136904835915945) (lf 3424585)) (node (lf 89464347790445215167578120) (lf 1794255) (lf 140203907735783) (lf 3449251))) (node (node (node (lf 319495) (lf 16644374568) (lf 319495) (lf 319495)) (lf 106114751783085) (lf 6376104027) (lf 141304358887647)) (node (node (lf 46732801122309) (lf 2031683) (lf 46732801122309) (lf 46732801122309)) (lf 33538661785629) (lf 7181475939) (lf 3359011)) (node (lf 11476983971) (lf 811075) (lf 15906726059) (lf 3375445)) (node (lf 58827831877675) (lf 15906480325) (lf 141303419363565) (lf 3539327))) (node (node (node (lf 42334217805837) (lf 139649520484396) (lf 42334217805837) (lf 42334217805837)) (lf 3959857203) (lf 53332555702301) (lf 141304358772929)) (node (node (lf 50031738740763) (lf 14227767375) (lf 50031738740763) (lf 50031738740763)) (lf 139101174472877) (lf 61029942616135) (lf 3211569)) (node (lf 95119098552483) (lf 125907571875973) (lf 59930162339885) (lf 3490145)) (node (lf 90673421238059478307602444) (lf 62128917192777) (lf 1007715) (lf 11274616856))) (node (node (node (lf 3288473613) (lf 105565599039546) (lf 3288473613) (lf 3288473613)) (lf 4362510377) (lf 53332690034719) (lf 3227907)) (node (node (lf 8117414157133615939732) (lf 125358553464916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11732696719070832476190) (lf 130857387475110) (lf 3277119)) (node (lf 56628003282983) (lf 99135164195684672269221896) (lf 9298240007368016167084) (lf 3457387)) (node (lf 4228259887) (lf 48933972369477) (lf 1745077) (lf 16912449560)))) (node (node (node (node (lf 4630814725) (lf 102265856147496) (lf 4630814725) (lf 4630814725)) (lf 26941055115281) (lf 53332287332377) (lf 1711436585126035516)) (node (node (lf 29138736029715) (lf 131954281152576) (lf 29138736029715) (lf 29138736029715)) (lf 35738222026805) (lf 141302345490653) (lf 3293455)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 141300197744817) (lf 136904835899593) (lf 3162443)) (node (lf 97318121824393) (lf 1925339) (lf 9372026984762366017742) (lf 3391869))) (node (node (node (lf 40133852274697) (lf 102266124582956) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607919) (lf 104576584825608357357961242) (lf 140754603065534)) (node (node (lf 116560313417877) (lf 17046683715) (lf 116560313417877) (lf 116560313417877)) (lf 95507501207548606221221916) (lf 1876069) (lf 3227943)) (node (lf 29140078338083) (lf 46734412161093) (lf 62129722712165) (lf 3490133)) (node (lf 102815948431523) (lf 8707854109071898083468) (lf 141303419363505) (lf 12080021511))) (node (node (node (lf 95117487743109) (lf 13087703092) (lf 95117487743109) (lf 95117487743109)) (lf 3959840787) (lf 68725718491165) (lf 141304224686273)) (node (node (lf 14631010459) (lf 15301640271) (lf 14631010459) (lf 14631010459)) (lf 9298010295745849426076) (lf 108203214782563847118798918) (lf 3473717)) (node (lf 125905692565667) (lf 8412670170696942895236) (lf 132507057873069) (lf 3391845)) (node (lf 130303739125925) (lf 101553901283135817486237712) (lf 811059) (lf 12885426200))) (node (node (node (lf 3288604689) (lf 123157785346106) (lf 3288604689) (lf 3288604689)) (lf 171528109326376) (lf 12913288357382577569822) (lf 3326211)) (node (node (lf 4228128799) (lf 138552693194836) (lf 4228128799) (lf 4228128799)) (lf 12953575599) (lf 57731273498665) (lf 3408193)) (node (lf 11745435815) (lf 128107132035271) (lf 1957999) (lf 3285391)) (node (lf 4228243495) (lf 48933972254741) (lf 17249018073) (lf 98966515908636)))) (node (node (node (node (lf 11074084997) (lf 109962437656616) (lf 11074084997) (lf 11074084997)) (lf 62126769446953) (lf 14564368585) (lf 2089087)) (node (node (lf 15944596496389) (lf 13422362691) (lf 15944596496389) (lf 15944596496389)) (lf 68723570860085) (lf 141302345474265) (lf 3490073)) (node (node (lf 123708011454621) (lf 16913465468) (lf 123708011454621) (lf 123708011454621)) (lf 1153027620231151792) (lf 136905372803241) (lf 3293515)) (node (lf 1044931881915957412) (lf 6241787981) (lf 9372022478413690945710) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 13892943916) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766673) (lf 53332555817045) (lf 141304359002361)) (node (node (lf 2214797321) (lf 116561655005256) (lf 2214797321) (lf 2214797321)) (lf 139101174472891) (lf 13134568226422340206660) (lf 3195179)) (node (lf 55528357437477) (lf 55530236715013) (lf 68726792478765) (lf 3211615)) (node (lf 1053937981860438178) (lf 909391) (lf 8892402629997261095088) (lf 15033171975))) (node (node (node (lf 112711552966797) (lf 116560312827956) (lf 112711552966797) (lf 112711552966797)) (lf 4094074917) (lf 123709890863261) (lf 141303956119745)) (node (node (lf 85835946946058649289785356) (lf 16107823216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738356244511) (lf 108203214782563297027211302) (lf 3277113)) (node (lf 99517145063557) (lf 12027736546106338197510) (lf 132507057823917) (lf 3539301)) (node (lf 6936768500368374268044) (lf 132505178546321) (lf 2040037) (lf 647192))) (node (node (node (lf 10805715085) (lf 16644522042) (lf 10805715085) (lf 10805715085)) (lf 94905178124558541550665770) (lf 1144037465621479630) (lf 3490053)) (node (node (lf 6375858207) (lf 131956428636256) (lf 6375858207) (lf 6375858207)) (lf 17114325179) (lf 62129454227497) (lf 3227973)) (node (lf 15503581351) (lf 8560262138234951729288) (lf 62129856897071) (lf 3441009)) (node (lf 12819243183) (lf 12544182333624451366932) (lf 8523849851) (lf 109961632350236))))) (node (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 14967054535) (lf 8523833435)) (node (node (lf 14026940553) (lf 109964048269376) (lf 14026940553) (lf 14026940553)) (lf 105015911211163) (lf 53332689952801) (lf 3178765)) (node (node (lf 53328528793625) (lf 131956697071716) (lf 53328528793625) (lf 53328528793625)) (lf 4362592305) (lf 132506789404873) (lf 3342663)) (node (lf 57727649128487) (lf 1679555) (lf 110621361574202983892762670) (lf 3424627))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 91882494649641645491159056) (lf 123709622493385) (lf 14093884496544365527102)) (node (node (lf 46732801155093) (lf 15436636262) (lf 46732801155093) (lf 46732801155093)) (lf 68723839311925) (lf 9445746397715736690848) (lf 3440925)) (node (lf 2886000675) (lf 565315) (lf 9150666052578913616040) (lf 3342673)) (node (lf 1400875) (lf 14832771277) (lf 13577312605488242360368) (lf 3441023))) (node (node (node (lf 1155085) (lf 131952938975276) (lf 1155085) (lf 1155085)) (lf 132503030800529) (lf 68725987057749) (lf 141304358969537)) (node (node (lf 32437539397651) (lf 16644636744) (lf 32437539397651) (lf 32437539397651)) (lf 106115557138589) (lf 13134568226422339960868) (lf 3457325)) (node (lf 55528357404677) (lf 117111747322053) (lf 68727060930605) (lf 3375457)) (node (lf 59926403964941) (lf 1712209) (lf 974947) (lf 16912449543))) (node (node (node (lf 13825851536) (lf 16644472884) (lf 13825851536) (lf 13825851536)) (lf 103366241058964) (lf 9298167940976408625308) (lf 3162371)) (node (node (lf 88521223397517) (lf 17046683727) (lf 88521223397517) (lf 88521223397517)) (lf 69823216705567) (lf 130857454854310) (lf 3326269)) (node (lf 8412526037914533249156) (lf 44535120453641) (lf 130307497500845) (lf 3506535)) (node (lf 8707709976289488437388) (lf 5704933395) (lf 2072757) (lf 15435874328)))) (node (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (lf 1450033) (lf 14899937478) (lf 1711436586065690684)) (node (node (lf 7674638256168252833928) (lf 123158187999296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103366643761306) (lf 12986944728738600452128) (lf 3211535)) (node (node (lf 53328528777233) (lf 131956831289446) (lf 53328528777233) (lf 53328528777233)) (lf 11806208975238779502624) (lf 128108608430249) (lf 3457353)) (node (lf 97318121824421) (lf 1925327) (lf 132507192058031) (lf 3187075))) (node (node (node (lf 581639) (lf 138549740404776) (lf 581639) (lf 581639)) (lf 132503030849709) (lf 6241869907) (lf 141304358887615)) (node (node (lf 99516339626117) (lf 2031811) (lf 99516339626117) (lf 99516339626117)) (lf 68723570810925) (lf 6778806307) (lf 3522851)) (node (lf 93469629776035) (lf 1614019) (lf 16040943787) (lf 3391829)) (node (lf 10994736874783114616866) (lf 15906611405) (lf 132507192107217) (lf 196615))) (node (node (node (lf 9887797112474236461060) (lf 102266661453876) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3557187619) (lf 68725987057693) (lf 141304224751857)) (node (node (lf 10404368998033204142098) (lf 14228774996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472861) (lf 65428391780423) (lf 3326257)) (node (lf 99517145063587) (lf 117111747289221) (lf 68726792233005) (lf 3514795)) (node (lf 97318390292645) (lf 53331750363153) (lf 1007699) (lf 11543085080))) (node (node (node (lf 5435957261) (lf 109963645616186) (lf 5435957261) (lf 5435957261)) (lf 4362510361) (lf 69825498701855) (lf 3252619)) (node (node (lf 8117414157133615939724) (lf 126458065109076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953575611) (lf 1908841) (lf 3309887)) (node (lf 10846892702916925472774) (lf 99135754527523827993837576) (lf 8855504637150434525356) (lf 3309933)) (node (lf 7449485359) (lf 48933972369429) (lf 1135043460841767092) (lf 17046683672)))) (node (node (node (node (lf 78582687194285503361908741) (lf 105564391079976) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62125695672361) (lf 48933972287513) (lf 17249050861)) (node (node (lf 46730922074131) (lf 16644571200) (lf 46730922074131) (lf 46730922074131)) (lf 68723839311931) (lf 123710025179297) (lf 3326223)) (node (node (lf 53330676293649) (lf 16644964464) (lf 53330676293649) (lf 53330676293649)) (lf 141300197744801) (lf 136904835899561) (lf 3195211)) (node (lf 128104984289447) (lf 1053962173398220994) (lf 8855513644349823500462) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 105564659515436) (lf 40134926082057) (lf 40134926082057)) (lf 106114751766697) (lf 14967070875) (lf 140754602934462)) (node (node (lf 116560313360516) (lf 17047249022) (lf 116560313360516) (lf 116560313360516)) (lf 106115557187765) (lf 59930162520101) (lf 3408169)) (node (lf 55528357404707) (lf 55530505183301) (lf 68727060930667) (lf 3539285)) (node (lf 129204227498147) (lf 663631) (lf 141303419347177) (lf 12885426183))) (node (node (node (lf 95118293082253) (lf 109963242962996) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 123709890977949) (lf 141304224555201)) (node (node (lf 14631256219) (lf 15302516836) (lf 14631256219) (lf 14631256219)) (lf 9298023808193998979228) (lf 108203214782563847118798886) (lf 3506485)) (node (lf 99517413531813) (lf 8412670172895966150788) (lf 130307900350637) (lf 3424613)) (node (lf 130304812884139) (lf 114912724066449) (lf 679987) (lf 548888))) (node (node (node (lf 5436088337) (lf 125356808634426) (lf 5436088337) (lf 5436088337)) (lf 171528109228056) (lf 15101321435) (lf 3350935)) (node (node (lf 6375612447) (lf 139652204838996) (lf 6375612447) (lf 6375612447)) (lf 17114341567) (lf 62129454243913) (lf 3440961)) (node (lf 15503532199) (lf 8560262142083443769540) (lf 62129856929895) (lf 3342703)) (node (lf 7449600047) (lf 51132995510293) (lf 16712016089) (lf 102265050841116)))) (node (node (node (node (lf 13221568645) (lf 11274936360) (lf 13221568645) (lf 13221568645)) (lf 62125695639569) (lf 16711885013) (lf 69826438225983)) (node (node (lf 29139004497941) (lf 1695939) (lf 29139004497941) (lf 29139004497941)) (lf 33539064438813) (lf 123709622460577) (lf 3522841)) (node (node (lf 123708011454609) (lf 17047683198) (lf 123708011454609) (lf 123708011454609)) (lf 1153027620231151776) (lf 132506789159081) (lf 3342667)) (node (lf 8560081976655523119240) (lf 5436448781) (lf 1974385) (lf 3539325))) (node (node (node (lf 110510650499205) (lf 116559775957036) (lf 110510650499205) (lf 110510650499205)) (lf 132504104607917) (lf 68725987057755) (lf 141304359002353)) (node (node (lf 5972959257) (lf 123158724870216) (lf 5972959257) (lf 5972959257)) (lf 103916399665325) (lf 13134568226422340206628) (lf 3244331)) (node (lf 55528894308389) (lf 55531042086981) (lf 68727060930661) (lf 3244383)) (node (lf 1053944579064422562) (lf 1712335) (lf 9445818464107209818288) (lf 15301640199))) (node (node (node (lf 918828892453707908) (lf 123157382692916) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094074901) (lf 139103322218653) (lf 141303419248833)) (node (node (lf 85837127663781805736280084) (lf 2031695) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956091) (lf 131407277777095) (lf 3359035)) (node (lf 125906229469349) (lf 15503794375) (lf 139104396091597) (lf 3359079)) (node (lf 8707709976289488486564) (lf 132506252353681) (lf 2040021) (lf 1695768))) (node (node (node (lf 11879456909) (lf 138550948364346) (lf 11879456909) (lf 11879456909)) (lf 94905178124558541550665754) (lf 1843297) (lf 3514795)) (node (node (lf 1318945) (lf 16644833376) (lf 1318945) (lf 1318945)) (lf 17114325167) (lf 57731139051561) (lf 3342661)) (node (lf 1035923583082487970) (lf 8560262142083443769480) (lf 69826572574767) (lf 3457393)) (node (lf 16040468655) (lf 12544200348022960848916) (lf 8389615723) (lf 13892812828))))) (node (node (node (node (node (lf 1597603) (lf 131951865233436) (lf 1597603) (lf 1597603)) (lf 16040452263) (lf 1827033) (lf 8523833403)) (node (node (lf 11879587985) (lf 12885549120) (lf 11879587985) (lf 11879587985)) (lf 104466222637226) (lf 53332287299617) (lf 3244301)) (node (node (lf 35736342732825) (lf 16644866148) (lf 35736342732825) (lf 35736342732825)) (lf 4362592289) (lf 132506789404841) (lf 3375433)) (node (lf 3288670217) (lf 1794253) (lf 132507192090855) (lf 3539315))) (node (node (node (lf 7231862348606289805445) (lf 126455112319016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 91882494649641645356941328) (lf 136904298930377) (lf 14093884494345342271550)) (node (node (lf 46731190509573) (lf 16107044931) (lf 46731190509573) (lf 46731190509573)) (lf 68723839311917) (lf 9445746396616225063072) (lf 3490077)) (node (lf 87650737709102135901454371) (lf 581699) (lf 109412288176133265261609002) (lf 3227987)) (node (lf 32438747504683) (lf 15906513101) (lf 13577312604388730732592) (lf 3473791))) (node (node (node (lf 24740957921293) (lf 16644407340) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 53332555767837) (lf 141304358904033)) (node (node (lf 50031738724379) (lf 138551887888456) (lf 50031738724379) (lf 50031738724379)) (lf 139101174472885) (lf 1062977070777794724) (lf 3522861)) (node (lf 55528894275589) (lf 112713432342661) (lf 68726792429645) (lf 3408225)) (node (lf 90673421238059478307651620) (lf 53331750395977) (lf 974931) (lf 17046683655))) (node (node (node (lf 1187857) (lf 138550545711156) (lf 1187857) (lf 1187857)) (lf 1564839) (lf 1826911) (lf 3187075)) (node (node (lf 121506840682651) (lf 17047347326) (lf 121506840682651) (lf 121506840682651)) (lf 11732417495893935505438) (lf 127558852591782) (lf 3162431)) (node (lf 8412526040113556504708) (lf 44535120437257) (lf 139104127393965) (lf 3539303)) (node (lf 3288719403) (lf 12470404363979179180050) (lf 1876181) (lf 16107044888)))) (node (node (node (node (lf 1409392645) (lf 94569274638376) (lf 1409392645) (lf 1409392645)) (lf 26941189365801) (lf 1777753) (lf 1711436586065559612)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 104466155389082) (lf 12986944728738332016672) (lf 3244303)) (node (node (lf 53330676293661) (lf 16644882534) (lf 53330676293661) (lf 53330676293661)) (lf 106115691421857) (lf 136905372803301) (lf 3490121)) (node (lf 92919941079177) (lf 1794243) (lf 140203907735727) (lf 3219847))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 6376087579) (lf 141304358756543)) (node (node (lf 117108525670533) (lf 16912449603) (lf 117108525670533) (lf 117108525670533)) (lf 68723570810909) (lf 7181492323) (lf 3309861)) (node (lf 1351717) (lf 1630403) (lf 130857723322538) (lf 3424597)) (node (lf 10994736881380318601250) (lf 14832738445) (lf 141303419363561) (lf 10469212167))) (node (node (node (lf 9887797121270329483268) (lf 105565196386356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3557187603) (lf 68725718556749) (lf 141304224751809)) (node (node (lf 10404369013426501148690) (lf 15033172047) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996946589) (lf 61029808136231) (lf 3375413)) (node (lf 125905424130211) (lf 125908377182341) (lf 110016382146554406048989228) (lf 3539297)) (node (lf 103915460059301) (lf 62128917192721) (lf 1007667) (lf 12080021528))) (node (node (node (lf 3288473609) (lf 13893058618) (lf 3288473609) (lf 3288473609)) (lf 3557105689) (lf 69825364451359) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 131955623329876) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691405487) (lf 62129454243941) (lf 3326271)) (node (lf 11342766243) (lf 99135754527527676485877768) (lf 9298226494919463764140) (lf 3162479)) (node (lf 4228243499) (lf 51132995624981) (lf 8523800679) (lf 92369446043676)))) (node (node (node (node (lf 9463472261) (lf 11274838056) (lf 9463472261) (lf 9463472261)) (lf 62126769446957) (lf 53332287234073) (lf 141304224653533)) (node (node (lf 46731190509587) (lf 138551351017536) (lf 46731190509587) (lf 46731190509587)) (lf 33539064504365) (lf 141302345490641) (lf 3408153)) (node (node (lf 106113677893777) (lf 138554572243056) (lf 106113677893777) (lf 106113677893777)) (lf 141300197728417) (lf 128108474212521) (lf 3244363)) (node (lf 128104447402121) (lf 1679437) (lf 9372026984762365821102) (lf 3441021))) (node (node (node (lf 79790579942186610048679940) (lf 13087637548) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318390276241) (lf 122060556427418) (lf 1153061708313116862)) (node (node (lf 2214797333) (lf 13422420040) (lf 2214797333) (lf 2214797333)) (lf 106115557187757) (lf 57731139018789) (lf 3522857)) (node (lf 55528894275619) (lf 55531042054213) (lf 68726792478821) (lf 3359067)) (node (lf 129205167038635) (lf 647239) (lf 9445818464107210014928) (lf 13422362631))) (node (node (node (lf 112711552868493) (lf 12080242740) (lf 112711552868493) (lf 112711552868493)) (lf 4094074931) (lf 139103053766869) (lf 141303956250849)) (node (node (lf 1286173) (lf 15436734566) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 108202919607636519910162470) (lf 3522869)) (node (lf 95119098552453) (lf 1630279) (lf 139104127639725) (lf 3457381)) (node (lf 130304812916909) (lf 132506252353737) (lf 13651140118577370775602) (lf 1597464))) (node (node (node (lf 5436219409) (lf 126456320278586) (lf 5436219409) (lf 5436219409)) (lf 1531963) (lf 17114603743) (lf 3449251)) (node (node (lf 4228112411) (lf 125359358771296) (lf 4228112411) (lf 4228112411)) (lf 140200686117039) (lf 62129454243881) (lf 3522881)) (node (lf 11745419427) (lf 7969930299079227113608) (lf 69826572574827) (lf 3375473)) (node (lf 11879702699) (lf 12544200349672429731908) (lf 141303956185305) (lf 105563585773596)))) (node (node (node (node (lf 10000375941) (lf 13892911144) (lf 10000375941) (lf 10000375941)) (lf 91880723694654925561987088) (lf 15101272265) (lf 14093884496544902529118)) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (lf 68723570860077) (lf 8302034753247350751392) (lf 3244315)) (node (node (lf 123156108116112) (lf 139654889193596) (lf 123156108116112) (lf 123156108116112)) (lf 9445602264933595480224) (lf 136904835670185) (lf 3178833)) (node (lf 1044928033423917192) (lf 7315497029) (lf 13577312605488510992464) (lf 3359103))) (node (node (node (lf 110512261111941) (lf 123156845821996) (lf 110512261111941) (lf 110512261111941)) (lf 132503030833297) (lf 68725718605909) (lf 141304359002305)) (node (node (lf 10330573015638421438472) (lf 125357748158536) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 103916399665309) (lf 107598382910851810972958756) (lf 3309867)) (node (lf 55528088969221) (lf 55531042021381) (lf 62129722662989) (lf 3277151)) (node (lf 1417261) (lf 1695943) (lf 9445818464106941382832) (lf 15435874311))) (node (node (node (lf 385055) (lf 125356405981236) (lf 385055) (lf 385055)) (lf 3557072917) (lf 9298167940976811344076) (lf 9482770506747171700960)) (node (node (lf 85837127663781805736280076) (lf 2031823) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 69823350956079) (lf 131407277777063) (lf 3391803)) (node (lf 125905424130181) (lf 1035941177416278210) (lf 139104396091565) (lf 3408231)) (node (lf 8707655931444491223180) (lf 8265082710607389065360) (lf 2039989) (lf 14227767320))) (node (node (node (lf 14026940557) (lf 139650460008506) (lf 14026940557) (lf 14026940557)) (lf 94905178124558541550600218) (lf 53332690051153) (lf 3522821)) (node (node (lf 18144022470681) (lf 138553498501216) (lf 18144022470681) (lf 18144022470681)) (lf 1144019871287689390) (lf 62129453998121) (lf 3211591)) (node (lf 1384489) (lf 8560262142083443753096) (lf 69826438324327) (lf 3482023)) (node (lf 11745452199) (lf 12544200349672429617172) (lf 8389615707) (lf 116558702215196))))))
set_option maxRecDepth 524288 in
private def p2439668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbd43248320958715e4560c4a909a92afe51a860e957b0bd432583209577192c250c47709412ae621a80d492d70e044b5873a8cd319a40004ab78076066255ac33706d9264652580c10f3a09f4371c6f90dc51b763d086dc810f021c4c847838f421e0a559c1b3050d2ac60da812c955f08240324aad88ce1032555c26902e6251a1d7c3ad075e0782554c4770c712a9e32389c6954b055c0cc4aa39462183a550c7cb027a1f8a54fc13d120908a6114823f846e0192116c23f045a019254ec55b098d2a6e157829b0fe92a660698288952f05642634a958bf6183a4a5c23d022e0f6c4a54355865a0d524afc7a112bd2a4e2e6860a87e317441f884c095230f0c1df84e8951f0104546ca8104d12a2e0b9826895130b5c2b98620950f1434542c35d12b10ea61d483a506e9256e2b9895a95070d742064a8185e6019253fc477081929f605487c894f709044c54a7984ce066253bc2fd00c9118e1c4846294eb0f0c1de85be94e7171425e4a7184be0ffa4c9c2b905111cce39989930c2529be30785cd07ed29b6120806494d715242a2890488cb0e4c22f446188ca0e1c23049ef807e27ba534c5d504b20fea533c52d037529960a581b303b5298e0a58171036604b2530c24514bf01040d04a5d84960a6c1304a5b8bf6188a332c78d0cca000237dc7890df529660ba84e50c5a09a252bc0fd09211cb63ca83310e5a0fda52ac58b09c5294e11a831a93b70cdc4ed4a518bf217643304a4f8c022936226860e8e3b0a9444c44578e3a0e0221bc457086d292e14d89a294930b141324a47805e04bc0cc4a4585da09a2521c5cf0ba61844520c757097928fe4ca84ba947b15d44954a3b888a0fe251cc519084e17e251bc35d09c528d62e683f894170cdc5054a338c2228c64d083f8945f1834516c9650b4d28ae18c8a29847608ac0324a27843e24964928060944b1d5c25d499d821212423abc99d0ead288e20b8a0e8d37264c34d4a218a7a183234ec271105d1a06340869c943f09b444c468d8d1a018250ec26f0fd9286e25484d2943324c41304a1785ae0c8250ac0d501d9284e030871f0f1a1a2a508c17504d1283e1e584908e2f1c5c1c04a0d92ce27ea505c4a90975282644c826d0fd9281e3f68a0584de20ba501c33709f21312500c0a913ff111c4fd49fd898217441fd49fb88220cdc1ff49f985ae09a24fbc51d0b811c660b782688cdf0e04337871893eb07fc09581bc8da31d3434d467983f6020c03246778da21b4c33b86790f2e1d5c30885cb097927ce280819a93e312f43b9c5cb0c191bae4f483208d230bb414442eb80c20bac34887730dd527be0af819e93db021c032495593c2255436e4231846201924f5c17509c927a6123823300c91c4e1ed806483fb021c0fe80648ccf199c389838093cf12a425e49e5879e169a4f1c289086a18e24f0c5fb0c19189e125829b04c22514306419d82d205d448784a90bde135200bc19d002e01e402146258c4e170c31249df8c0e09ea4eec865027a241a4edc4450cf9276610381fd0341275e3078941061919f633e82610b9e175430783fd13431e5c397c78b0e5d19f636886d50cee19f43cb87331341275611a89c093a7173c30749d180ca272e0d889ca939f15e42cf47158e2a0e024e6c2bd0511272e17c82868d4f19f435349c98dae09824e3c4770c6927160a5812c93870d7443049c1829606624dfc1b3051926f617780649377179448d49b985f201924dbc2d7061926d63cf879093670bdc03249b1834204a40d14971888a12423aec9710eb926be0b98064935b0a943f549ab836607724d4c23902b2068a4a9c95304c1269e0a7819e8e071dcc38149a58bf6152430649a38c02183a4d0c3fd133f173430746c583961b14306499d8efe1e624cdc2f50c652666004832d065e0dea4cbc931098126563ab877f0e61264e3a6879a932307ec032498f845e05cc0d0498d877a0efc1be46a98d021aa2362c7990efe1b124c5c22f00c926263bc87538f2a1d4a4c3c1a3034204a40b3498585e20a224c1c2af089a03824c0c2af08a21842361c6d10f161b0a4b3c49112ce1cb24bfc23502aa06624bec97d046a08e4449497d906a090c422497b82b2066235dc78f0d7525e646680648eab1e2c3aa4977902a20a432c882a92eb213c433864f10c925ce30f879f0e8925c63d0877692df15ec2ba896d80c20e04346896b8f1e1c523a5c74d0e9525a624587938f26259e3ca874692cb24fc3bc49638f3e1dda3b0c78b0ec125863a8879f8f421e7a4afc75d09a9257628084e492b7119c30f495982ea139a36bc6810dad255e17a863492ab1e843c8495392861b524a8c4510c1d1e0e3c185d68073018401c868b0f1a1a0a4a7c05503c91a56382867580c219d434a494d889a122a4a5c0550119252608b8064928f0474032494592521e5a4a1c67d0e652506379893f8f2a1e4a49ec3dd094524ee3a889398f421d7249bc0850b8124d607080dd00920314061893380020184334878f0d1919b607080dd009e0314343866b800219b433549318da624be3bf87568def1a0437b492d8f2a1cb2495c001070219ac3c4871688c70e4c23149298cee1b42493c6010c192496345878d0d910a16160828503c1046608c80649247141c0ba81a0924321b443a8871066e0fda1c8c3910011112e1e4844b0921) (q (ReplayFast.packedGroup 6 0x17bc3af87a309aa05a413482d705da18a4303887c95572aac1904b91884210325c7c42114fd2e362bc8a7f123d2e2e0b489f8970f2e1c48b8b858a362e125c3cb871713176c4844b8791fe111c0848413013e2834463851f170b2c2c416416b89aa134c0b586958d2a0d625a8c53916a12e0e4f08b8192ca16825bfcb770a922df649787990c192dee30689650b3d2c5e20883ff15ea0ccc4b643f18822111430787970eaa1cbc3c8833709fa27ec5ba8b7107ee151c29b85d50b8e0f941f88457162e04fc3394b79813e11445ab8b4e96ef152456f4b75866e13f45b9c4bb0ba20fda5b8c3e3087e2d5430744a18c8610842504b6f8a8a0854517497392e612225b6c83f059220025b5c7f3059220c25b4c413088a2d5c3054b678d5a1cc25b2cb4f0f262d825b1c413079e04444b840ff818603fc06e4b61882a0f2c084897092df169c2d083cf079225ba56bc35d09c6139c56b82070726165a5afc4450796182c1b8870b0f2d2d7642a850910c12d6e3978755098a12ec09785d104ca023c1fd4b59882628ea1a5c34b06592d5e3cb872f07fd2d563cb872f07ed253e11d894e96a70f941fd4b5189562b7a5a7c601054225425a6c5890c612d2e38b84ad0cd52d260bc84e496772cec18c476d8ea624b419f813f13f9153e14a829b109d03de2a783810ed90336140827b01ee03325a3c3e307ed2d162bb862096870b1416187f096830ed41dc8488967f0ca419283f6964f12b45934b3d8aea134a59dc94f15012ce64f48322966f0bd41344b358a7e14cc25c84570ce60f94599c09507f52cc64718007000a1dfa597c55f0ace236c003800500112cb60b484d49657119c3184b29849a1c5a593c131097904360868490964b016439c4b23876a0eec2d2439b87360e641ff4b218792110c2444b1f8cd21ac2215c42b08e12c76194832507f510ae1f1842b07f103d61f1843b08d210ca079c0f301ea188a58dc3bb0772187a58cc32906561e0a579c60708da2bca58bc131095a0fc43c14b158c0e0b8c2be8620962717644154b1181c20ffc0228331004d1cde40f8736961f14fc38b4737800a001c39b4b0d85962bc2585c26f10312c2628c8b07884617e2582c42111fd2c0e16b8620941b0f2c5064b018fd609bc4334aff84de219257ec46715f715e42f7861e95f302d40774af78a6612ac25e4af587c610ec1fc4af385ca188a4b1c9630b41199e333868495e328a41914aef8a1212a443b46878df61a1a3a6c0050e992bb616f82e10cf52bae25484f309792ba61e986670e3d2b9e339872495cb1d6c2604ae38d0202fa570c42310d92b7e09d84bc95bb14a42ca4adb925a0ffa56cc9890b412b5e23d840c95ab104c04f844707f12b4e3038aba95a3108c5284acf89c6139c1038596959b0cdc2604acb879a0f1c2584abb8bde15e43104ab5895213624e8c50909c9264e2f0890692670b2c2af86189107001444144b188d211b44b64213835212c434540478426011c0e548b588422aea458c3e507f122b6327863b113122a6056876e914b150450146998d5a1a62451c4fd156922763cf86208e9b001c3a64883800e1dba429c1a7126520de395874507fe124419883c506fd20662ec87f98bbe219a3ebc2150b4d1e861db869506b5043e226810f01b91e56160805503b51e3e33a87428f1b0bec147478b81a2264a126c24d049e19aa3c4c2fb050d1e1e01d808c8ab7209429e882882cb07840ed85530ab6001c00281648f0b0b044e846278c02189a1cac20915950d7e1df835e86b70edc1ad4359876e0d621adc32706b50d661938358800f001c1ca4005800a0e52004c8a900111dfe45880088efb1f5c004476f915a00223b5c88300111da642980088ec72294004474d8ff200223a0c8a300111ce645a80088e6f20640044729906e0022378c89d00110e3e1c78008865f0cbc0044385870a0022196c32d001119ce37886728ddf1bc437746e58de21b92366c6f10d991b0637886c08d471bc435146898de21a221c0c741070101863a0806080031d0400046a18e821a82391c7410e450f9e3c483e68db31e2436c46b38f121aca380c7890e011c563c787148cd31e3c334467f8f1a19fa393c78d0edd1b9e3c686e68d731e3435c46f98f1a1ce2093c6f9024d005637c80148d6f1be435b46c78df21b1a355c78b0d551c2e3c5870a8dbf1e5436f46718e9a19c2387c74d0e1d1a4e3bf86928e371dfc3be470d8efe1d8a356c77f0e19149e3d0852688671e84219468b8f421a2a2ebc7870bad1aae3c285d68a4f1da429346938ed6149a219c73708650f9e39383e68d1f1ca41f343818e360e02093c6ad024d1a2e355812680c31a4c030467f8d16018233dc68f00c1005633f80148ce319ec00a40018ce20002339c67300012b2e31685290b56165a49ac29d126900e6014803893270bb44c94a618a3a29824d4c511135105b6015816c87cf0ca41f343d3876a0f4a1a1c3250685160e1dd85828b0b0eec2c24473877211ca238c3b908e10d061928340806f00a401b435b805a0d6a1acc02d06b10f461da83d095930bec31c4a398cae28e20fec3c303f92b1e1e089ec87bf0ef41ef43e1877a0f822cac3c30b2911ee1e0847a86a30cb41a84353865a0d4a2c9c3c30b25165e1e185968b330f0c2cc459b8786166a1afc32f06bd299e1018a66958b) (ReplayFast.packedGroup 6 0x301c13086d51252250c3cb8a4f11e6242450088c68fe31f243ff87f3100e1fc440580a50a8a189a603c0a9013a1f7a602c7e1107e23fc47b885d11f602742a08626847f07ec11f4c038546042404e80bf0d2e24fc60142a3855e0a8c44b4c0384da226444b8a4d8bf629323fec15f029e0cbc273474d8ffa1d322aec8df0aba154444144e98a1a13a2102c201040a04b2600c29d04f92ffe51a860a97fb19245fdc2f506352fe62fe85370c192fde1fd8b358ba212ea25cc4b9166a0f8c1fd4b4b89562d2a5fac49d10f5290652089a497e707b40f484d497e304dc3354bef827a13122c3c587146d2fb6121819a89d30d742744beb85ea07f618e81fd06352f9e49f892d07ee1734308473f8a16147c1af466f8cde1cfc2394bcf81fa0c825e6c241045e19144d9831d158e18d25e5c4ef14592f2600d8042978b196c08d832297871d5c4f0499f927e24b4222899f16b12f0632d85f8977f0bdc4a34bbd82262ee62098445091504c629b81311255258e4b1862097431e8c3a984ba95c302540518668945b2aec2bc896293cf04bc0cd43a38c1e18341d1843d0e2d21e62fd860b12ca273a24ec49d177d137e17a899b09be09a243bc53d027a279a24ec49d179521ce08b8a811779127624e8bce8fa328b430946f58a8a184a24ec6f515c2176443e849d10f214f437a840f066e10843e88873014a21dc2e68b689243142c4ac4877866e13e41b0853d09660fa422289210e621cbc497879710db12ec419c5cb0c1512763e88ba1178a1bd45dc85d910fa21bc2ed8875093a20cc2a4814310da184c4f0844510fe1bac439486d814a103c3ce87970dae1cbc1308bc30baa0cdc1fc887710d912762ed8875178a2f2405286f51772176443e886f047a12745e082f510fe17ec5f38af105921fd4228860f0f2e1cbc5e68bc297cf176443e85fb023a022443985c10a622da45e6c423066e21b25e0c23d06420c6c04080890b8207640d18bc0893b08f4540832104d20c6c1648065023e081c24e85be978b2ee42ec887d10de0a445e28a9b055a21ac419823d15e20c6c08b8a809787103c2ec887d07fe11145e14bc98a362f025e1c42110e51bae17a8635092a1baa5d2c2f515df101c31a48778bb221f42228a3910e51bd65dc85f9174a1bd4285826b10251bd65e48877174a2ee42ed88750bf2176443e88790a7a2f344098523027a1bd457788730eaa1e5c5e14bcd8bb221f45dc85db10ea14f443b8bc50bf213b428f886d06be282c3aa8797178627844398a7f10fd2e965dc85db10ea17e427685d910fa21ac5d2887f05ea266c4e3826910e6137c3e888771792104c43c8bc10a3e0654436832101fa2f5a5e0c26f10252e964358bb90bb621d42fc85d910fa21bc2fd8ba50a06142c43c88130a7a04f457787550f2e2784305829115360ab4222883310e6046c5784ba59772176c43a85f909da176443e887709522f2443c853d174a1d445e08a0b1026147c4364bc9977217e428d881304de1f425d2c79f127221dc2f785d910fa17ec2bc861f174a2ab2596c2f5133609a42b98b2c9773176443e8bcd0bba177c2ed85f30be221c44268875177221ac32286590cb621e4439853d088a2f9c3c887970f3224e4397871b10e621e443f8bc907fe27ec198886d15ae21dc50d84ef139e0d5c1e2837497d305a45c34bb98bbe2ee25f3c5d910fa182c30985fb178a21fc322886a97cb15f42bb896c92d325a430747938f26183a5f1c01d004a067a5f0c3cb09ea273a5efc109129918b6316820905fd0f1e1e3896c96cf2d9c1b84bdd879611142fd860b0f2e1e643cd872f0e361d2c2cf8b63092215f42bb80b7020a2c5a5afc53d066e13e45b480b916bd2f6e29e84f9145d2f663c9861297af14f41e58a0b12e21d2c3ac4bd5927e27825e9c9b513c12f46305879309112f365e687d0943713bc2f7857914352b0e2778ac2979f176c43a4bcd979a21ac1368bbe979b196c43987d108262f2e2ee8870979302943e84bc78eae184a37ac4270952086c27686f50eaa2f024dbc57917051bd65e286f50f2e1dec2d085a70ae615e41e2887f0c86184c21c84a70c6603f44db4bc58bbe2e625e1c5dd0bbe21c45cc84450c252f0625e813d177f177c42640178472005c2dd81dd02e605d4296859a802f08e400b81e48baf175c3c186d70e561e4413083fd097218425deca2906352eee1e5848e9773213413687d0976f19fc342804c976b10242734baf8c062eba5d9c36909a624e43834b0f8a662c3a5d8c3cb095214fc19a89cf131212ea5d7c60512d92eb625887a1066a0da25d5c02f06dd2ea63d187a90f4e1d4c387871b09820dc42d2812f005e08340cc4ba78c0a187a5d2c87709da0d5c1af84d30a2612a443a4ba38ba2130a575c13d15d52e86136886a973f15042d0498b973a2a044c5831a973b045c120832295df13b450184bd15de21b25cdc28f050e0ae40694b99854a0a544264b97813e11445188b4e9283085c2a2830d128218325cac86b0bbe153a5c9c41d08192e3610282070c652e1e2e383e509b219a437f8358970b07fc09581ba8463091411847c589da238445787c5013e2e1c5c28917161620b428f850b0a2a231c488835f12121054254833708422e345c7891f1722119c40c826d112e2e4c496875307f60ffc4fe84bb085a04dc0a38b349727))) (q (ReplayFast.packedGroup 6 0x414039806f077211a40f6872b0e5e1e5c305860f0a9214dc2a38257044e2c6411041ed8bde111420985fb014a2cfc5ac83ff0baa0cf40f6822505360ab411386cb0d921c54373857f0c4207ac1734225872a09820f6c7ab0f461b5c49f82610c160ab429b8221044d01be2f784450bf608340378b3f15ea0ffc19e81ed0f461ea449f874b0c162d04244853715d107b62f78b1b0c3e07b42bf822504431b3422b406f8bf61cac397879f0f2e1d2430f8a5b0c16183c244857305ae14c414883c50b760c6444940398bba09b460e8c21088a104c052851f084600e43d5879f0d0220dc01780be8073108c25485ef0bba09b460e8c21088a104c2fd80a50a3e05fc58d80390c3e188423382d7081a09a41ab8169031e136c49c8836807312a42f7826d1842111420985fb014a15cc0f6857f00722ee44b487450e8e095c1568783163224b449f822107c62ffc36585470e2900e62118c21088a104c2fd861b014a08341b0846708d211b420683bf0072182c30785310a92151c157822100de1b2c32c88a70e2901be3048661172a16ec41a8c3b0fed00e63ce87970d021cbc05f83ff00de0cfc01c46db8bba04bc106851f10a21ecc42b885b0db6218c51c864d0c82196442e886710d2213c20984450bf60c14184830b0c1e25a43c887970f36119c234846d0846176c3cf87550e96217c248840d078a01dc1ae8c3110c11b6e40c86db10d2191442782171062055c0a587688db71774304859d0a3e186c2fd86db06020c141848661084e176c42f853d13c21e443cf8abb092e218236dc5fb0c36177442d859d0a3e0d840bf884f04e6196c36d885d0e0611141ac84230bb6217c29e8ad70c1621843c889391435302e28f837b06ea01046054c499116193c47940098ed619640044c478dae2972622c26d1115310e2338bbc98830bb418d4c3f92a62b5261ec53d0fc530ee1ed878496530bd4134832102e6252212cc2590fda147c59487e7187319045834c3785ee163c3194c3585220abc5ce87c8986711146194b2994fe09643f6851f16521f4c3228b0698671d643aa89430f2e28ec12e86129653085c3e6815702961df2557c53d0cfb12a427784bc84b3176c3f1825907e7177c3e7425984b209d62ec87ea84b329fc2ee87df182e1f74097820d0a3e17ec21182590fce14f413a87e117821f4c182830913c21e443cf8abb0fca05d413481a109ca010455742758fce14f428f85dd0fbe108c2fd861b06c205fc23e844514a2182c180879104ea24e436d870315ae0d6450d87e484b3108c2fd8a390cb21f843e98445060a0c24185860f0f221e7c619825907d7296c31285ef0ae628dc3f242598bf6111430787910f3e1f543d687db08ce11a4206835d0fca17bc25486210afe0fac33e83ed04b21e0a1f5c3f307d60cfc19e8b290bad30ce2fd860f0f361d2c3cb87550f221e7c3ea87ad0fb608344b4849108ce11a423683c500ee10341ae87e5186317bc25486210ae607b42bf85bb12da14c41cc84c294fb29f41304c298a621702568ca3b04ba183a53fc51f160e2b4461487e70a3e08340cd81690bb617742ec87e30fbe1fac0ba87e514fe1f4c322865b0fda1f842228c1e94ff2b442ef87cf0a3e08340d18a7f0335307e29e85fb183d2b0e2f78ac298532b4428f820d0346066c60b86590fa6177c53f87ce95a3147c10681a303362b446148b06985f224c616c26d10c530a62ef803f185205bc60c4a1f943e21a2615c6450cb22462614c65902de0022610c88d0cb223ea60ec88b0cb223ba568c51f041a068c0cd8a01183a30845684c278bb22064612c26d112d2b4630d859d15a13026277889c95a3177428f8ad1084e176c6044ad18a3e2b42611c5d91845308628f8c21160d308e0b7877e9843147c10681a3033628040b7865b0b3a00fc28f832f065a0e141f0842306e9307e3058c0f8bde303a60ec51f041a068c01f819b182e30740b78738983b147c106819b140219142ef89af18372164136888898331da4136876a982f147c5834c1587860f04318469b8d3602fa609c5c10b7e081c608c5290b35303e2bc87911272303625484ef09a9302e5e0865907c130260b9806507060ef41df835506e930162ee8c038bbe216a5b2c16f0ed129fe01f826d02de1df2518c40f0fb20d7c5c98a7f0fbe10443f04a018a3e276e02081a289c313841af489d8bf617bc2bc89e117061e44182889c93a725d440a826d0f9525d6135826f0fa50d5600e8354892f0d7451b840d09ce2b3c1e18207092e0e24032837d06ea00f41aa495984c2175451889d2872b1b5449489430f2e2afa16ac26f10450a36285817515221394134820900ca0a8c097828c8547066c041819e851b142c0ba85df0bb6256413484e504122a4403284090bf229642ee85d9072a1274176828d046e298c0cd81a100360cba146c2d5051a165c32b85b314c2068401782a30f921fcc13687f685470a8c42e88691062217c42d87cf10aa219c2a48337013e17ec5b442a38546301c4ba89db180609b4209888a93b71f7c3ec87e313b61faa4bac7e10fe309b4446428d872614b4069828c872b09dc0ba82690a1613941048a9100ca176c2ef85dd0bb229641ca862d0602196c32c83110626165c0d0852d008201e40f087f1180a25d41258a0092eb216c4ba87cf10aa2d944314a018532) (q (ReplayFast.packedGroup 6 0x23ac3d18159127e20f42a289e0849f17642ee88f304d205d44768487049d26362ec8301182e17740f6812500721274176826902ea263420985db11e626bc60e498d893a0bb41348c170cb2147c2ec83010bba07b409285df0072108c2ed898d147223cc3bf8c1d090e23aa4c6c1730482064c4c680649473095c176826902e629fc568848710c6236c4ad80651472201a568c2ed04d205cc0ba886111ae256c0328a39100929fe176826902e6217c46a895b00ca200c51cca01055e097409785d50449095e176826902e605d42ec88e3122e24440328257048228024f3cc4510b526be475848711d90896052844504491c7e0208a8083db177430d81250bbe147c0f6871f1472109c5e085f90bb6125c4b2c861115b09b4448462d82ea139431682688e3f177428f885d11d2234447c826d014a05d4146888d12b61274211888d0bb223fc2fc85db184223dc29e82690c4e0c4c4f341ed824a177c01c81ed10ba1c7c456495b85da09a40b98a6d107d1c7e2ec88ff090e09b428f8c21160d07b628f8a39084e2f042fc85db184e0964243886304da07b2243c5ef0af214f427787330b420b5c3bb82691272120e0b48c0c84b3217c136888e824b177c28f87cf024a09643f0859d084e2f042ec85f90fa61fac32182a50fda17742ed87e30a7a125c60487e4824b00e424387ed0bb6049424185fb04e9120e3f387e30a3e120c54287e4890717743ef84ef0af209d41f5c53d088a16844b2860a84430d7451b895b0819049613a851f024a1f4c32c8b06824b17743ef85df0f9e176c3f184870fda1f743d687db00720a9409283eb04421f921f5c4450bf6183c3ce86f714fe1e6c3a587970eaa1e443cf89390b3a0d842f784a914e2120c16b83eb04d2151c19e81730462130c032812f1401120e52d848306190fae2f782d7060e0b8457682690cfe1c040b4871f06b2136c1e9861d091904962ee87df088a177c3e785db0fc6121c3f685fb054a183c3cd874b0f3a1bdc3c8879f0f2e1f543ee87ad0fb600e428f817f08460fac233846908da10341ab835d0fca12a44d78a71024a29fe033811500ca0c340b989f8824b12a42f789390bf625b433d85370afe149c35984db024a05b2538c5ef05be160431049af8eaa1cbc2a3833d14e2130a1f5c48b060e0faa3b1c5fb088a2b42243c5df0f9e17743ef87630fce305c322863b0fa61fac1528445090e1d543cb861314fe151429e87cd0fc605644d744878bb6121a4d7c7dd0a3e26ba547c03f02be068a243c7630fce305c31d87eb0fc614f424387dd0a3e29643f2867d025e26be0cd8a01135d121e2ef8c170c8a1f4c2ee87df0c761fac22287cf054a1d8c3f380390a3e29fc3ce87970f321bdc397871b15d22a3c20785db0fc6296429e87e5095213bc25d87d106620f14243837f061a064c4fc4ae98c761fac2ee87df0faa1eb43ed851f0ba20f8c1f285db0fc614f452c87e509de19f425d85a1026e051c19e8a3c951f177c31d87eb0fce1f3c2ee87df0a3e0fe412f85db0fc62abc52c87e494ff1f74309854504521f3241bc44504b6097c30989a114751d8e28f8c388e6717ec29e8bca8ddb147c2138bc08dcf14f45c146db813e114439983f884bb027c2288aa284b31f9c51c87e083d70a9c4d240398bbe177460b825914fe04bc10686db04da00e42dd81eb1836222c052825d1132190c4468413088a1bd424e82fb04d205d444886cd0bb6223a366c53d155e1d643aa89430f2e2ffa12ec6090b3a177428f861b0cc2109c2ed888f0a7a189c24e825d092e224212ec5ef0af22abc3508751055e0ab449c87f7106a30343c2816914bd07ae36d820d007216ec13685dd025e196c37386cd03d6029412e824f0d4314f45e18aae83d7083441b85dd025e07ac3138a5d0a7a24a43cb8a4b088a093e2ed88ea83d704bc3b1820d106e177428f849d04d205a40c7817303d6093c41f84231319093e3ff8445183e176c40141eb8af217bc2fd8109089a0abc30787910f3a1e7c36b86a91576187c13080dd03d603ec234824f019e0b9c35086ec906f177409788d111d202943b188370c4e1274134816902e620fc4008451183e22b62ed88f6907f0ae44a48318906f151429e883f02b223da3b1c5fb05ae0bb455d849d188e1eaa366c20d0dce196c28f877f0ec6234436688f88eff177428f88cd0d9a23b23b1c5fb025e029420984450dea12741768269025205d42ed89030ec614f40ab8843055a28cc381c5d504491bd652e829b07291b9e32d86450bba147c47a88e712021b9c36689128dcf111420980a5025e1b9c2ed890b0a7a2abc3ab8bfe8dcf04bc398872f125e1e5c557890b02b2212c15686f48b7709b42dd88ad112e191448f45bb84da309c2ee8c490a3e193c47185bb12221b360ba86cb951e06822ddc8e3014a147c09785ef0af2095c16b82ed15021274020824b15a606843d587a702d21b5c3868261181a0a5c48481591091095e2bc85ef025e09a40b481290efe057c0ab8909109230342a0875f0ea619f201cc6db04da01bc01c8227844e19643278916844f224c326889680df30ac44c8641112500e636d826d03da088403780390bb601ca110c35d124107b632b865b112501ce4478659120901be4868659112100e62ee826d183a308422284130bf60294097851f06c205fc2f7803901fa) (ReplayFast.packedGroup 6 0x1d545b94773882a0cdc2ef80d7013e11441ff8731125e282c146886089bb0cdc168841509f214f43ae87970942280c25d825b0ee5128616880a504da095c60a80390eb61d6436b894314d20ffc21c844508a2128426e87028fe30ab43f844dd852213743f8c14304c1128612b8c15111a1fdc17e8119094113765b68421171e11dc2fc835f09ba18c23aec4f9066e1cbc3aa875d17ed1cb652a858b080a18c2197c2b909390b462ec87eb04ae176c3f180390bba177c19782d10fce14f43ec84f905221f7c396850b0fca0d7c2548a0b0ea21d5449c87970efe2cb43e985bb171e1f82396c5f915de1f7417e80650bf2176c3f182fb04ce127420482a30c02248409781ed0fc90b4617e87dd0a3608c4032884305ea0bec13382d1033606840ec8936865f095c01c87d90bba1f7c2ef85d90fd60cbc3f387dd0a360bf4032872d0fa61f3c15282310fe217e42ed87e3066e210c16b82fb04ce1274204819b034218041258921025e01e404287e50b8213c4254853109821d443ad87550dba1b5c3cb827d14ba184406080a9087203b43e4484395de17e23f8c5db0fc61f74032851b011202042df85c10342248c2b9853102d21f9427884a914161d443aa89390f2e13543bfc5c30c191cb65e68bfc865f1f7412b8039065e1f843bf872d0fa62f3418d8bbf06451dfe20785f90a1611dc518472d8bbe0bf43e785d90fd60a9419787e10bb61f8c29e80390fb217743ef83370fba1cb43e481190efe1efe21c84a08eff0a9429e83370c261e5c397875507fe1d7612f8a028e5b11446038b570c250cbe2ec87eb04ae176c3f1853d00721f6427c85dd0fbe0cdc2ef87cf0796104419787d3054a16ea197c4450bb61f8c29e87dd179a0c6c19189b301fa30d4197471385f60c6a185c3cb0eb21d543a5877b0b4e167c185857316562eea381cbcd17f51bc62ee87de8c7711145e38a0a84af177c12b45bb879610442dd42578072095c3ec86430fc219043f383cb0c8a1f4c31d87eb0f9e0a942ee87df08221bc42768515187a16ea378ca590c86095c3f0863b0fd617743ef80390fb2104432287d30f9e0a9432087e707961f9427a85bb0a7a1b662ed87e28d9724b449f8a6e8b7711143e8861306161e6c3a5897084af17c412b44db89b6213c3f982a90625136e13687f7055e0c4a1f0cc2510cd0e161e5841706250cbe4b88be70e8d0c4e084844d17b2124217ec17305fa09a212bc5df0c861904322861b007201cc2ee85db184e29644f3825912ca093c12b8c2d00dd095e209853d09de2d7c5eb8a0b0b9a044c619884e849f2214136885483db14f45be8aae8327066c00d81a0824b08dc01d8157034501ce3f8885c8073176403981250bbe147c0c9826d0072093c0f68b06849f287c376890083db07b4322888c807317740c9812504da01cc2ef80390a3e108c2fc85db00de095c3228a5913ce309c44087b5110e09644b280a50826111429e824e84af09b428f85f900de16742ed847d0bba239445987c711ea247c48580a50826111429e8ad71226093e27786cd04b620dc09b81470fa217341f183e5079228f41f5419380e6177c28f886710d207b442e8c39032507b621386430bf1064e2ef88630bba216c039886910b2049401c851f088a108c2ed85f910be191429e8a59109e259408984a909de064c134816902e6019402081ed0c160fac3cd85730e96310c31c41ed8b8617340f6840d0c720d5c2b984db0eba16820f6c413088a119c2058bbd06f61cb43a3419385ae0bec24e8b990c02275a039c12500e617ec303849d0a3e108c2fc8c270cb2095a039c0390bbe04940f68c1700e617744f38193184e306c23e861b0c1208c433041938a3e306c23e861b0326127461386090cc2108c127803f0346068401281730e260dfa16ec26d014a20d415682738e062a8a127cc1b183226c40b78041137209a20c9cc2704ee104c28f8361088a153c30785db0f221e743cb825912721bdc397862d167e25942f784a90326213c3da824b014a08942eb83ff025e04dc25b814717d2066a0c9c2dd02260c32039cc1703da04942ef80390a3e176432c898d049e01cc13981930626052c19786f10d950cbe0a5851f031e108c4cc43138a3e066c0b7832f070a0cb41f041938bb219641398193033e0c4a0c9c6590a3e1764611819303350c4e28f85d90cb209cc20984450c1e1e5c3978313014a08941ff812f0662066c0b7832f070a0f862118c0a8627147c42c8b650d9509ce28f803f151e068c0d0812f02ae05d40c98445033e183c3cb8755044a218c4308aaf10bd0896209824b0449064e43385bb122d01ce32c85d9060208d4120822f0626064c039819f10ce0a5c424419f85360a7c41841938482147c23e826902de064c1978385065a0f841bc407380e6238c03240738826147c0cf886312fa176c1258225028601ca0cfc413088a183c3cd874b16821e443cf8939007e0d840bf8b630efe17bc2bc8af3162a09cc12580a5044a2a8c09785d1033e05a426d802d0d2909ce3d982730db219ea3bfc03f00161dfc54288608eff1114307879b0e962d8c2098b410f2e1cbc59f87910f3e092c0528225154604bc2e383e5033e2bcc58a81750f7e210c33d81330cd5093e2ec85dd10b623cc14d85d90bba0c0460e88cd11e6093c16b831315021dfc50084871576)))) (q (q (ReplayFast.packedGroup 6 0x10541ef8231033604bc0a7814b04b20b74418833709e2152442782a71085007622284150bf6195c326851b0bbe306408a826d022621443d98acb017212440af8747127e183c30582a70a6220c4263801d135104560058469088a10542fd859d11021ed4427811512fa20d456581570172068c00e8a9c822b029420a81bf055a0b743078aa302661e5c1f2866b0e5e1c5c19983fe815700dc12b80aa801300dc2fd807f04ae146c31085ef001227ac05540098bde16cc00480ab8bbe2592004c5fb082a171c2f780ab0a3616740ba89230336006c00485df082a1da43fe814b04b220c419b82a716aa2692004c84f029a0022055c51b0b3a095413680a512ca2a8c0ba89eb04b616cc16e819b02ae052c004403780fe195c32682570a36065401c87d90fda1f4c3f587e10bf6177c3e784dd0f221e5c3cd879f0e161cbc3aa874b126e0b7c23383cd0bba1f7c01b84490c4100de3ec87bf0bba1f7c222811508da119c2fd87d50f5a1f6c0bf857313d61f941e38a710afe121433f896d162e1a0c19980ab006e0dac265837088931efc22285ac878f17ec3ec87d50f5a1f6c3f2835f0bde29c45c986210fbe15fc2228115078e12421e6c7d90fba146c16b871904d205d40b9823100ca1f941af877d172600ec3ef81a3025e057c3f182e189e212a456642df926e146c01c87d900fe195c3f087bf09ba1e6c3a587910f3e06543f6864d0fd617ec12b87d30faa1eb43ed85b9116a0b5c170830705be122c2478449079a09a44b6817509b522d62dc8573116924de28d80390fb201fc32b87e10f7e13743c8879f0c9a1fac2ef87cf04ae1f4c15281950fda17ec21e84690b7215cc4b48307116b188c2f789eb0fc91efe20886f08b73189430f82d70bde28443f245ad8b8e0fdc2ed83370fc504561e681150921137603f864d0fd6177c3e782570fa60a940ca87ed0bf6195c3f0860f088a1bc21d1cbf90745136e2bf87e487c30cd419d892a80ff01fc12b85df04620f7e60d87dc80ff146c2fc807f05a31024490407f8a3617e4210851b0bf2103c12b81950072177c2ed85dd0bb201fc2dc85c10ae60f1416880b90fd61f3c15287d281730f84127825900e625944f38337088a13c41ef84910e8e1d24496870b13f602e41b843df866e02ec05b84dc85a30b441f0824f04b201cc4b289e7066e111427886cb0e121d1c1b880bb09210b463ec87ed0fbe1fac3f187e10fca1f4c2fd8337088a17bc36587470f461244183862080ff00e428d85f9032a17742ec85db0bbe103c12b85310b5a16fc16883c5074e0f7c042807f0346068409787bf024a008c2b783930a56117c13384db0522238c3ec87ed0fbe1fac3f187e1116a1f92471ca1f07c2093c12c807312ca279c45ac5fb066e1114278884289b703bc143849d116a0f8426d8072916b1fac3e787c9180e189a3dfc9b118321df22d6c5290b5a166c609806313b22f240cd47738bf6187a12bc19504ad1c0e14883c514ae0c8a168c5b90b7e0e9c04483de84af146c121865914ea17e4204825712420c841348c1302e602240324257848629d41798a8104ce068427380850b8230442df419584ae0b440ca87030a3617e45d28c268e07065418583918bb2245a0cac30b05a20e440ca85df185d065612b85db05a20e4438181950072146c2ef85f91836093c03985dd081e1cb417e80650462279c4b28445066e13c425487730a6216e42e08573010a068c0d0812f02d213043a887591272250c26a85c707ed1dce12b85db05a20e4438185df0072146c2fc872d12ca12a412784f10bba279c19b819500e6111420784bb0eb21d544a1879715260fda1c8c25707221bae28d84a1974a17e21c8c2570bb6177c0ca830b05a200e447d88db1186241443182f5082e177417e8269133623bc0ba8595066e0194486852d0a52128412084f10952282c260832114d604bc03d81df108906563b9830b04ae1bac46d82f505fa09a45558391032a17e2375c51b0bf23054375477386160b4412b85df185e146c21085f88e07177c12c45bb86460c6c17b894889bb2d9c4fd44958a82050c50c867c87230bd431a83c1092a29b455e432f83be0b4a185c59d05a2095c01c85dd0bb23054197830b1032309c46388f3014a105417e82f500ca09041908aab165203f447f880b088e2832197c257182a177c2ee82d10bb600e412c82fd05ea266c31a871904d205d4032859504820e241908b2906a201ec04080b3080e17e41c88191004d0c2e12b8c150bbe177416880390a7a0c2c12788bb05fa0bd44cd863517d6119c148806504820c845558b2901fa22f43fd8445082625a42e686da861714f412b8c150bbe1774168830b13ce0bf417a899b17d60a444bc824115562ca447483850ffd0c2e12b8c15065e1c0c2ef84dd066e0b4420a82570072213c1858b5f10ba10845c785f90a160d7a185c4f90a7a177c2e586010976127418582fb138e2172197c4dd066e0b4420a84f90a7a177c12b8291065e1fcc22886db0b9a210a197c5df05220cbc427853d09f216ec42e82fd066e105460a81190ee61efc42147738bbe0a44197884f0a7a13e42dd885d0c02127417d89c6865f0a4420a853d0bbe1dcc1e58b5f0626180419787f28ee714f420a83370522177c27c885d0ee61fcc08d82b9093a180442184391169210e30887970e5e) (q (ReplayFast.packedGroup 6 0x20245ef891a8247243c2f788df022a05bc0ce87610f4a1dcc312891b05ae0b2c1f5876f0c2a048a0f4c9390f3e06744fc86248307231446e87c308da060c0f48115108e087c12bca87121d087e2bc84ef09061d8c3a88755079e24e43bd8a1b01561a520f4c8df02d205d40b7890f0bde15e42778c0d0ebe24e43a9893f0eee19f4241859f0b42096c423847f041a184c48d82cb0ede048c13386150635060e46288df0a6214f42a0891b108e0b2c08a816f0ede048e0b9823502ae07940298064822b08d446f81150ede00fc55241158e321c7c4ea41118326066c0a5876e820b00cc43240eb8e32053c1518a80816b145c4f740ab8a8208442d0407f8bc6197a019c183078e00cc2ed88250bba208405584da80670b7c13681830bba176c0198259184e02ac44540338bea00cc13485db0bb217740c1847d0b3a186c179807f0a160a3454884e7129201941208193051a142c17982ed13d6165c2048389072617e422f80d5062202d4075407f91da01fc48140338bea0b7c1e381830bee176c36685dd09ea132413683cb082e0d8401988eb0efa3124479883706be1d8c084883d0f7e0fac3a282d705da1e7c12b4033805613d42bc85ef04da0f2c20b80a5020a2c7408884a917620cdc25c89fb022a0fec5d989cf0b4a17341db853303d2187c258848100660dc434c80be8223029427a85790bde0f2c20b88d511a624dc2e685d107ca0444484844910060424223849107fe1d143a789390d02134c1b180be8223105c0528b1d15ea00ac27a85790bde09b41e5844505ba2f7429a854307fe25cc0f9871508ae0ce423686e90ce60b9c09186f4820b00ac27a85790796105c398872f0d5a24bc38d8749139e169410681e90e8223544698765020a0424088867f10061b24224821f0a8a24223b2c8d512e21244484844711c51d0625483370e811b362ed818309ea0b7c1e582590d9a309a3a0c371148e130225cc7790ef624b43a9870b09721d722fbc5f503060b7c45a85db09ea09b420b87650bee22843de88d3111e17742ec88eb12120b745ee82d70a8a1c644208741046a064a3dac7610f4a2b4a2fbc4f504da0f2c20b83610eca23544478a7b0bed1d96264836106be13d41e586cd1102309a2fbc4c906be223c2ee88d50af217bc47580a5126e17342e884d50eca1d843a587a50c3e188423382d7081a17dc19080fd12e21ed4491493791aa2d6456a89239212238e2248802916b060c27a85790bde17d439589390f3e13542e589f90c411ed62238ad5092217444af87448beb176c2fa87b50bb224223dac8b50bea05d40c1836106be05a416f88810f6922d62fa817511371764488488189f20f2c20b85ef0af230343af8765127224b43a9870f0e961ddc4e784b90f7e04242ee883791e6233422487fe8f7f2eec2338b930bb223ca25cc4a909f2029419b8b1d17660dc44fe802d076e12e23dac5f5184d12e60188137097117d62ed82df0bf605d40c1836106be05bc0b983cb082e17743be80ab088a240c2f7857909ea25cc43c84670a8a210446a840d0e8217d43c9c12500c91df61e588ed11d613d4366464d931e05cc117864d0036066a03fc8d70796105c055807f1222112440247638a82120c4c489ce8d9b15e42fd853d139e2dec3bc825b0ea62aba341c44d055e1e4c248464d80c6010c4c745b98bb6217a17cc17305f209a22d6c5dd10b50b7e2ec886705be060a1e3c26f03062c2c16fc5db10be02ac6024183878e123c21183c7091e0b7c60283c7091e0b7c40885ad0a262d7442f8819090e11140c18c1e8b5b0f1c24782df102211f42ce861b0bb2176c433885f088a2b5c4308c1f09bb060c24342df88fa167430d826f05be209c265c50908462b5a16fc26f05be176c41242df8af217bc13782df12721e7c60681690996136e2ec882c899717ec4fc8aba85bf12cc137859d0ea21e442ec882d0ab60b7c557448f903609bc42a43c7807221541e384858bb2231a241c1430a8219f2224c64f059a262a1f5c2cb14a50f1e01c889b0f6e05fc2fd85dd0bb622ec45f8413014a111429e83c70c1623043c887970a1605d43cf872f13d609a41fc857305ae171c31043df84820f3601d81a2878f15e422285fb09de14f460f86cd07d607a40918147106e05b41f28b1e837b07940ef82b703790b7e12d89e085bb11142fd83cb082e17bc2bc84f5157621e44b987a30f521e9c29a8543125a24fc3a5870d0e361d8c5b185a50ba22fcc258425795a6127208ac4a90f4e2ea4386848281730c6c18e822f129102ae20b85fb16bd01fe084844712ce00de04f89fe803b26d4569401789e22ad2004c03704ae177400485df13cd002601b8257184e00dc12b81950012177c50f40098a36177401b807f0cae193412b8195007217ec00482d70e32177c1ef8c1900e61114127841705ae09a40ba81730462019401d8125034604bc0af82dd04b2213c41885490606238a004c03704ae00e400485df049d002601b807f0cae095c00485df00e5002601b84150bf6095c28d81950072111400487a30f5224b449f874b0c1e182c29885df002e213c052825b07fe27ec16e8331152e223a00bc291088a146c1368113054e124441883c5002e055c0a58c188013146c22280090ae627ac1dd80370bf6177403f8257007202ac2f785810afe188c00e816f0bbe) (ReplayFast.packedGroup 6 0x177449b886504d60bb444a493782ca05e4134423f8bba20aa0b2c2c102ca2aca114c22914c905962b382c102ca08fc53241658bd6159c16088770366054c2ee816513ba20aa471c829153e218a0b2c5eb0ace0b042f1816510ee06cc0a985dd11c6177416088770366159c0a985eb02ca24ce48389150a7a246a471c5e305da238a491c92310c609ac44949238f2a218413588908f2b1e5449148e385f60b5c2aa891b11c6248e44c826b10d1238e2aa88b511c61e5448748e393a6218a3cac5fb157628b43d1821b0ea62abc4474555902220944168829105e209c4718814840b2094414882f0e66209a0a9c1530aaa078a0b2c1b305820a1c2b38877045a08140b245658b3a13fc27c88248aab15542b2456780aa1e12102c1b302961e5410280648aaf159c2ab800682cb07842b081648acb159400348e3854a1a8245ac8b511c6240c27b890491c713cc27d890c916b209441484ef104d13fe45a84fb09fe22fa45ac90509fa230a458c53d098922364e9884e9107009419648819132190c446487b923a23f4323891488cb0e242324877858203444df4873814a0fe23b6c0a30ed920de04a88b08ffb0bc414342ef85de0a2a3dfc57915b11ef622287928f53092c3f847a78a9204ec362461f8c4607d430f437386e610323d2c549066e210a3d0c92d127e2ffa3c9c2ad0a92050c3c0c60114ba2514308477d8362076a3b2c52b050d19e6191867906391d7613888208e9f09a4096820105fd1d06388882c8e3f1774479471184de1faa386c5610aa62cc2366c3290d991c1e15389408ae3142c4f5456b8ad60e242b84497883e125a374cb2312dd1b362e88b868d93305403243e1864a0f82356c3b9159518ee278863a8d330b24439469587762f92258c3b909611a0e27b88768cff14043fe46178542293a302c5ff16e1084e1288212821f0aa40874183846e060a2fbc4f1141517d628b8a8e8b4b192461b40f58c0a03d22c3c2c9129d158e01687a08a872bfc41545358a0a161a299cb4316d5149e2ab8b2e89c3194c49944c791be220a25fc2c1164a03ba0e9c8e7000a074a240c3e307ca19cc24044b9825605f2240c70508ae0d6459e447f8f061d4222fc51b0bf10fee3ab8610878f146c0f4c6570bf1074e47380070e71073e25484f10979073602980250036073c0e681d3051202341d980e701a50416205840706ed03ae1648b3a81770a6c05d82ed10f502ee14882ad063208d4423407f80662bfc415810504da225446f807f120e02ec43d82ed0e32256c17c88090ede04240af836f118a105c1e585e1123617ec34140b5816a1dba05dc1e90c0e00cc0828aff105601fc483826d112a167430d80bb121e03ac2f7857915f605a40b9816f0f461ea43d3892d0e961c34141836f118a105c27a8bbb09aa02dc2e885e70bc223c45ac891a86df237c28b806505bf09044ed41e9820a00cc57f882b00fe241c13688950b3a186c05d80eb02de07a4141c15f0edd07a60198aff10560414136889500fe241c30d859d017603ac0b988df00ca00cc0828aff105601fc48385e700662bfc415847d020a09b444a807f120e186c2ce80bb01d605bc2338241033a068c28b84e1085210320cec03b0edd03ae487824b11be03ac38c814f05ae2a040968ad3048206943d581990dc601e44ef829105360a5c48d88470247158c0f240eb91be1dbc0af8a8d04822ada05dc8df02ea2a1c28080eb0c9a13943b787fd0b2e2f8c29484c680ff23743e188ab04da22540918361079613e403f80bb099205d4522887b03d2211c11a819c83d315040a1846d08d213e41e5841704960a5c14182df0b3e169c2be8219175a12c438481e9066a1d4c25684be85bf1e043bc86d70ea6098425e84c5012612b41f042838c0e15042bb84ab15ee06ac293875083d315040a184f90e221c2436b875304c22bdc262809307c106761b083cb09f202ec0ba84170966237c2ce861b05be21ec303824b033a1dbc38c814b13aa0b5c54082f3025a00bc03c8081034a06d42cb84eb06ae0dbc38386dd0506277c060829105360a640f283231236202430b80ec833b05d446f8183151902ee25988df0b3a243c29087630c9a211c11a811102de1e4c3b7407f8246186c0ce841709f21ea438783cb0e962eec05d8371066e23c4084880911be09b444a847d0b3a256c43d824b03d201fc4c5421f815e1dba0f4c4170f521d2c5dd8109101209b444a8291059207a40a18846833b048c27c83cb082e0d8425988df04da22542ce821f108e08d416f887b0c0e092c57d890f02ea0f1c16b8a810c4a15cc0c1876f02962754275812d005e01e40408357034a0dbc383870b0dba1d244ef82830912067414c80c1087203b440443c78b3a12cc1b082df10f6181c57d8a11121d0d8e05282e7866e0fea16fc8df05da0adc14389cb036601943b7812504d205d4290421f824613e41e5826d112a1d8c4878175043e291443d421f8a82050c27c83cb082e181c125829705be2eec05b821f04c20b5c3698623125e29ca16fc2970a821d1c3a4893f0eba269416ec8f104b7178c48d421f849609b444a80fd021202dc404862704c2246c36982cd0e360c6410685a683d3105c3d587a90dae1d2c13080b71775060e0ab8ab6824709b444a88c503062a1c487857909de07a43a884830246211a0cec2c90596))) (q (q (ReplayFast.packedGroup 6 0x23e4052889b006617bc2e385c3088a2a8c15282af05362244402895b17e9093e10d842104360b441274555948a2fd2127c0330bb2086c207826f0b8e170c411882d083a2084052844515460a4415282af05360ab440a87ef1026203c52282ed02f62524515421b8bba09bc2f785c70b8a086c41388ed0aaa093c1e3890d0bb2244429e85650dda2f0446084ed082a159a2b2c5ef1159093e2f7826f0436209c127800912190e0e1c18b58849f17bc10d855711f1086e12a821b049e15942858bc1078e30ba2b2c24f043609bc41481e98a0607a2127c0330436177430d85d9049e15c428581750bf209a41048065054604bc00488ef122e23ec33080a5088a104c52286f517e90f0e20984151179093e13785dd043617642e385c310522084411882d0a060294209844515460a944bb85f8843700cc12a826f0bba186c2e385c30b3a086c1e185d90bb6159449085710a1605d41468bc1077e09a43168209081608a408c808b093e10e41278c2704b2279c20a838c849f0954127408b810a022c0d045658b3a171c2e28821103620b441284150aca156c2b3c363066e28fa10dc0330b3a09542ee861b0bb2176c2b385710a1605d414684cb0bf229441348a7b0c9a0c4418a8a810342064c10d85968acf167413785c70b862084411882d014a11145ac855b0705155e12a807e8aab176c48145278a16142440d44d18a3217e224bc5c5092d133e27d84bc892f150427d8ade88cb00cc51443c38a1210842fc85090bba176c24b43c1960a246a1dfc2d10bf100ce01988de86db15dc349410d879e0432185c093014219ca11fc93b0bed075e1e584f5088a21e2019c5df006505265c58aba806708fc0eb80330616239a019c1d70fba00cc1b6400180021abc0a4423f903e08fc46f43bd8a8a183211fc789047d0e3619b853d07ee0e0e4d0860a83af237c0eb836d91a20efc1e08b9083af236c46f83c3077a075c23288890cb216dc28d881f071a23542de823d107604ec28188d70952146445c820d09da0efc1e087dd082e00d45c988cd066e13043a8875b0eb21e7c35b870f03160db40b484d1099e0e0c52288e704d221bc16b86070c41119646f88db0b26002440f438d8bb6237a00fc157003e07921c5c15504c90e0e1e083c30705075e0eb88de870719242aa41d783ae176c46a41d7871a0e0c25981d70bb215ba0ebc46511b60efc1c583c30a4e1c340eb855711ae140c27145578a6208fc2b385fb077e0e2c1c683c107062bac3aa87970b32222411e8733055e1d345e288d10c1611142ab4599854a27822b3c3c10786239c32086370bbe1efc42c41d787161c3429883c10786075c2b388e70c8218dc3df8859058616623dfc26b05ea22223c4c26f0fb91cce2fd8b7d15d5159e14889e10f2e1d542b38a750cb21666444859384e21f722b3c3bf0782140c28c88d7117217dc2abcb931199155617a863688cb207c46f800911b508fe2ef8858845b150424184ef15b102e615c8b9d137a02e2114c2f900c9086e232807915f1082e50184f90eaa1dec1e5859e82cb142451b41538aae0b040d98567043605940a982d7156508163df867c83c723ac05287e282cb08b42b081e082a70b042b381b304521e2410d8389047e21dc0a988b50b260594105815103b6078c2ef820d040a14c4399896f123a17ec516890e8417182416085990aaa082c29881e1041a1fe4399c88f1122226439988928ff325bc29e826b10bd1666160812f11c6076c106820512e22622105c8b50c12248c2aa416585da06cc16085671452076c0a8812904360ebc0b280030416252457c4205841a08b4102421b858221dc0d98567000e2acc10d81e10a5e08b40fd85570b31086e16085670452086c4bc87f9102925e62b381b3058225e40a881db145206cc43b897902a204b4160856703b6083410d897d02a608fc447878902f22264243889092f30b042b381b310ee086c4be898d02a626244bc498d858221dc0d9856702a613ec3fc888e93130b0409781db1452223c09e884e92f325f410d8531058221dc55982d7047e06cc2b381530ff2155c4bc889092fb086c43b80070aa60b0455982ed1125086e43b80070aa60b042b38229043620a44b7c26b122a1e562ef8862843721dc00385530582159c0d982291566054c11f821b0aae0c0430481b30f2a04bc0a887890aa91e5616b81b303b608343c48204843708fc43b80070aa614c41608567036608a455982d702a6086c2ab88b512de1e242ef879512e325c4135885f0e6621a24b8c903027a21823cac3010f2a25c24bcc7890f2925c6135886092df155c43b82c10ace06cc11f8153043606cc1608789120e2474243890e92cf13ec09f833f1161257e3698929125e1e5c4f84945911e223613687e28aaf298c3fc89d3036605e4096815114c6155c40847f985820bb4559474180fe1f2a2abca4512ea2514427423f90ee22342ab81b30582159c11f81db02a2219c5328740847f0b0443b8567111a155c48d8a29047e225c13587f8928324e43cf8a1b15f60d5c55645998f121662446c88d0582159c0d981e3029620b40a88b00911b06cc2b382c103c228a40f1814b02a22504446494f84de1f9a4a0c2c10366159c0f1814b02a225024a2c2710f9d25062ec886504d620aa49bc0a50fd108fe114882c82cb0594531823f0bd6) (ReplayFast.packedGroup 6 0x97e5c0860c8197171c19b841107ed02d601e89d30fd2097c01e85c5015e10842ee85d90bb60f1c3ef87eb016a2a1c3f187e70fb214f40654283866e289212fc03d015e142c12f85f3077d097e01e80af0a16002452841158b8a13f456640cb866e13e4512883a816b26b43e940af8fda17bc3f2403d81960f84136891d112a0bd401e864b138d00f61f082550a86032c48e826d112a02ec17a87190ede002c45588dd0b8e170c47e80af016a241c01e88f1014a104c08a891b088a2d6451987351266151c29b85490d52090c5628847063603f416482b71012047c5fa898301ba019c02780c70ccd04561f0803d11e2029405a8907015e23f412a854301962474136889501760bd42e385c9103e0fac16688471012050c61f40bb852202ec40f891a807b0f84136889504aa150c2a780cb123a243c47e80af016a04542f1803d118a105c2668243158a241c278891b05ea1c643b785c90c6a266c2d2886f08f21624357807b0112131c404809d089a097c097815704c2211c2a4867684bf0d3401d83df004e16a420083b2807b0bd438c876f08360d2417a87190ede00fc31a899b08f215cc168825f10de162428e803d098d097e48d89070b8a170c48a893309de2dec3bf81ed078a1e440978377127206641ab84d6816b0f8447e825501962474136889505ea150c2e385c3016a231420b85e711e202942f0891b01760a0a08ac0bb04b502be1f088fd0a9e243c13688950196247412a85430b8e17142e186490c7e245448d80bb10b2241c49984ef03da183412f879d0f2e1aa4397875516b212ec05788c5082e1332057c33107c2153c478826d112a09542a180cb123a18fc48d85c30176192448a890f03da050c423825f025e0bd438c876f00160d8401f811502e601940338053004e02bc404810913060e840278687068121661f082550a8609b444a80cb123a18fc48d80bb11fa0bd42e385c3016a231420b85e711e20294141c445154502d638c80b502e60a0c1b7454f81960f8448e826d112a095417a8a110a850a4e12a82930a9e0a9443542938526225a40fc63f0ff11c2e479829b10e10a4e149887c8acf0b3438644d782d2135a266c90f120e2314278891b0b8624544998521079607b43bf8bdb16f604bc3cb820d099a068c3858baa81770abc05d8567101205cc35747dd9262130a2aec4790ab9116611d84588e6f0a64405432d87a61222003c00706590ebe2e283ae8b630b34404455b883e2a0a1f0c0cb0b8e17642ed85dd07c2156c00481950072246448f890b119214f43ee455b81960f8413788590bba176c2ec85c70b8620bc40f8821105a20945d282f5133602942fc89c70c6a09a45f5882308f22e340be84b90522104c2228065025228cc298855b0a9216242d8880f0e6e015c0ef48598196095442c89d2870711141c1486f8b3220fe319858f00c91e161af840c87c320fc28583bf107e21bc2ee85db0bb2032c61586450f0a247c47a841307c121be41f80cb04aa21660ca8a1e907f032c13789d3103e20bc26f84a09077170c510481f93a6191441747f997d6266a34cc6990cc11f76489890b11ea1efe2fb899501711e263c2888087c3032c2e385c311ea00e448583e111911e1632d864512010d8e1378820817310541b14033806602e2114c0330451054e01981528cf300cc33c45bb806616ea075c03301d51d36019883e8e6700cc4f644498066112238ec03312b51c36019898a8deb00cc594469980661a62376c03317991abe01989488cc300cc5784231806608c2326c033145518de0198b388bdb00cc586400580660012003c033000d16de0198a80810f00cc0434599806629da2c9c033136515be01989e888b300cc3c2441d806626f2032c03300c9046601981188807171c2e183e1888a0e321eac84b055a247a1d7c13d0a7a12f21a3c05b03b60ebc01180ee807b00f41a383d506fd086e38e891e819700cc12a85c50b9217bc137821b1056243c0ba8269019609b444a8a45150229ec5fa841d1236159c1f089070bda10642c98599108e1fc42b785490286023c04e879710121d5422c84c30662100a2ccc5ef121e05d41f0891b04d20b5c2e481110aca141c0d2893312aa277a2c9c5ef121e05d413482d70b86172436789290dba1e5c13d856f034a1594423456f8bce26944834565830627143b7441d8066086c1368895019617bc487826f105605d413482f3128e29ec54388c50b8e17242f185e10caa23c44838323161a029420a83630522211c39a81431391032e019821b0bde243c137882b02ea09b444a8a7b0196241c1f0c67f13e5032e019821b0bde243c137882b02ea09a447e826d112a2a040338a4517ea15bc48d856705ae2a1c46287c31156237430d85c50b8617242c987910f3a1e5c36e86d70eaa09ec13e841d0142027404988090aca211c2a481430352069c0d584c30cd21a3406583e08b2723f448d861b0c2e26944048565108d15be019821b04de20ac2f7890f150e231420b817504d209542e385c90bc617844788907014a0d8c39a86d704da22545228a8114f62fd403f89150a0e04441518847025e0a5c1304567854a0a6c2aa88948acb00cc0ba82c9046a04444c585070cbd107612a8a5d00fe04bc48a850717d90b460198a7a849f24bc25d421b8436103c13785ef049e209c20e842111da)) (q (ReplayFast.packedGroup 6 0x175c408850b03f618b437c40958a7a10541c6844f012907ee0ba828d0a16167417c82290546022c33f8bb509ce217c2f9835d0816046442a849f082a10e41c640af8b3a007c2f785c70b8a170c2e4861b0602177c48d890f0bae20ac0ba826901960a9c5fa80af05fe0a543b7820903f625742748193120e24cc46284ed05050a9e0ba8229054614042868907118a10541c6845110120a9c42c45d784e2172600f803d07e61fa229fc33d0a7e237a0e6c387039906360c8818c802b026c00a4205842a0812196cb41065912062e3848089c71724271433b807a175a0c6c1750319005619d801486f717bc1bd45b986562d2a25fc153097d15462778762844b0a6c11244f785361e0222cc04108b1137e15e84de87170b0c1c544e58ba20ff2243cabb09522e821dfc809057e211c435838a8147177c430851b0cae0efa04ac415066e13e45fb84bb012a028c5a54325825e2352152c325065612ea102c4f7040906360b9818d028b16fc2e085510b35025e2f28864803f0a94272826d10ca179400f401580920514018801515c9007e15284e504da21942f484e5054a025c48a826d10ca09c4415801f0613141c0ba82638462204c0cd401f803e0a942728097122a2314138882b04da219440982578a3a08c40f58173033507ae28e823113b601920d9c17300c902de38c876e803f0a94272890f120e025c48a891b04e220ac1368865082a0cdc0f5884702aa08e400f8265057a02da00fc2a509ca241c0f5826d10ca007c14a82a910ed007e15284e504da21944838271105607ac42385fb04c6055430d830111a214c40ee801f04ae05bc0d9874e84af13943b740b7859e2fd45bc8808812f0a94272809704da17a4432409789ca0a9404b88c50b3a246c138882b120e24cc12b84ef090e0c0c44e4097854a139413688650bd20a9427285b9121e09b44328271105605d413482d7082a167448d85fb11ba1f0c455861b120e24cc47184f9061215f404b8809054e099414882cf0202211c05b8706854f202427c8301011e22a408080af054e21aa2dcc2a509ca09b443285e90b3a139448d85fb120e24cc243830311a11396152826d060b206418085df054a09c41368811001230bc01c8855060a142c0ba85db09ca09a412c857305ae14f427c8308860b0c0415285df12ca09b41388811001230bc2dc84ef0609235627c88d4820314f419b860d0f2e1cbc3aa8bf6812f13e429e83370d621144154879711aa1cbc3aa84bb0ba212b41fe80a7012e000433581010e0d238e27c812f02aa2354153884691bf2cd41fe43098bf618844b187a306122f520f5c1eb0a921e5c3aa85f691b7085c5cf48d782c205443b748d5866e14f45be88b091a318343cb87550bee241a243c4ef0a7a121a358c2a912a1121e2fd889d061228b2193c3270656134a182c4870a7a0c2444e42a58fd209d618285df0f9e09d418089d300121f9c2fd82a50bb61f8c29e8bd30d61233621f860e860b0c1445cc7eb116b17643f446e78af213bc37348ad970a1b661c98a98860b228418282d706021f3c4e987e900121f9c13481750fca121c36c4205827615041024813819620aa218c813057e1fba067c43107ca033a394c155029a056c39448a18bbe1fa2437c86f10c922262ef888891232b6c34b488984e21fa2440c009105921e6454880890ef2fd4435c84710d62022437c7cf00fe09c44318009102121ae0a988a890b30afc132464f866e193c305483b803202c23bfc32b064a130c450432d8cea12c4392832c8e871f4c12a807f13a630bc1f3c0091129093612683e70f051be628583be8ae315cc3f285710f95088e49282228887110c1e484908d632aec31087e50ae615c2343c5d904da1fa2339c6730e85199e3f28a870fb1193e3cb87550e5e2e8c1fb4625811e09922f9c50b14a1178604c8b528b930eec1dc8624845b15e411645198a7a13ec305875717dd0dee2bc837a89c71a545d7862089bf05444d544cb86ae136225cc60717e90f8609f83e0849f1cc42e5824e87c30cfc260437b92721e7c26a85cb15f50d2e483851706f60f841a544598a3a0f6c1be43af895213cc5bb43798cd21ac40b6434d8afe12c208ac28704d2042e0ff84b882030404085867a819705340ad876e815f05d40a6874e8037006c0128378807b00f405787e8816b0ae45fa40af816a132c01e83af015e0bd44e3803d075e02bc3f08ba5007a0ebc2ee87df0fca02bc2e185d90bf21fac2ed84450fc61fe414884590fb20d3406587e70e62146c497811488b31f8c28f8519154207b43f343af8bb60ebc01e87e309be17743ef85c70b8617642fc87eb081e108421184e30fc21f642c58445071a1f9a1d7c03d0bb617741d7842108461f843f187df0fb217643f58445069a032c3f387310a0624bc1df81158f962a8408a43af8bb617e42ec84ed0a16140c01e87e70fd60ebc148829b055a0abc24e87cd0f92116462044cb816a00f432280af016a00f432c87e70bb600f4322864f0cb2196c2ee85c90fc61f843ef84cb069a1f621d7c03d0fda1f8c1d787ca8b9300f43f543af875e153e29e8bc289c718c420284e2829f057c0a7876e89af190432188fa816b00f405a87e8899b060c11b89c10edd100e0bc84e6816b02d4200c19513a50f860b789a6878f1be43424283850620ea1a6c4110805) (ReplayFast.packedGroup 6 0x1c600f830100e2032e3588a1e815b14f40f3407180e2007c180827104da0b6430482830bbe17a441580ad12662454065843511fa198c08984450c261e743cd86f70e960c345de8a0f041a085c23388c50ec618d40aa8599008229e2065c47d0506177c05689150bd209b416c8609126622ac138882b05fa23743e181ef00e2007c03280670196046417d8bf50c02288408387970f3223143aa871b150e01044878267095213bc26684bb0ec610c419e870711b6169c1e881030af6284a08cc91505fa216450880b70ae607d42ca8add02b60e4c296811917ea180412f820d03be10c208cc78d050e0afc06940cb88ee09c414185df10560bf403280ad122a17a413682d90c1224cc45588dd0f8607bc00f89c70c620bec5fa860114421e6438d80cb121e156c4628107882a13e419b8a210f2e1d5439781010c0a210c1f78094819715cc48a882b099213bc2ca88db0a5a099c2b28762815b09b416c82830bbe041c47e827110560bf40f78609003e0fa403284e9048a243c08c81c3101202b431780ca815b20ac19480ad0a3a0b3c462876307f3152431d41198506177c138882b05fa13a413682d9020e23f42228113086a0fa408c82fb17ea18044b484670197032c11bc4290f09046613882830bbe20ac17e806504da0b6408388fd088a10d40f7863515de102c2338459177a23143a383370d95041e138828304da177c4158237048a191c17e81ef05b22a9c23b8b4d0232099c404881314c2041c04f8451033223140178415066e224405f428384da0a0a0f7c5df03dd0e5e1e2859e85b30b6440c89ba85f30be4181c5d913250be65c4891a85b32064432422387b60c0a0f3c415066e13e430284bb0b96174451089a10129046608c82d905f224f20e1c8fd088e10d413888dd0f86027c083807106020e5c33183f90cfe1674379874708ce0c34248807703862fd417d8ac90b5e16ca0e1c09f169e18045cb87910f3a175436e86a904f6038407f81e70386088a2d9c20d04e220ac136886505fa0ca22a6c3db13ed08de2cc82368a77050c501445b87b6019221ac41311f910c6423821710f50fe648d899f11f901c600f807107f2247c18085e5143d0fe6136828300e209c41e6c5e5072f246c0ca882c840714b41018594860f0f8c1fc41df80a6077a175c44701b901c600f830100e2287c13682ea860b13e420a87bf0b9a0402175c07105070a0c0ca886485b722ac3e188dd098e0e5c4b642d98232116c49e42378c8e20fa038c071003e1ac2038c07117ea0b6c16c82d70bbe2fd43008295003e1f0c46e83051012041c04f8b4f08a21e743cd86a90e96038406e8045018e08dc47e84130cfe1244239806d0f1d08de23e878105d621642ce82711056055450882fd00ca165411b85290a5a077a182cbf50c020a543048301060e23f40898413088a25a423386350c72198c2d785b30b1e0c14194c0b700ca056c1e6430797ea0c1c167827101590c1e3008295003e0baa181c2310b890bae423847d10b21e042b98545042e18343cc871b0b420c140faca11121e13bc0f7c5e9120d02b6415881304ca02b405b407180e2177c46e410f886a034a038c30300e1033e4f180d280e30c1c13b82d7003e1a94138812b013e11442188413133e19fc34b874701f6124405f802900e20bac0fa81ef019e22ac40b81951165033e2288413013e267c3a384910cfe104c04f801f0652153429d80cf0be619ba067c79d0f2e1aa4397810f14762bd458e80cf0d4609d2194c451013e184c36d87970f32173419485d107c61cbc3498473073625aa218c01f05ae1a9413884310255135e53386328863114404f80d7037e0b5c21885450c261e7435480dd01820a3c2ef885b10561c6453344318d6209a4218874f051e034c21a863509ae21ea3a7c52d170910c63a78858825710c4143886b04d204ac2ef8878886309dc15f8431101a0654404486b84ca177c409485b8d62177c42ccaa911f91e0643d89c68e9f135c31946b18bbe2472352c2d7003e1d3c04f845104e21d8c352879d0d52037406089cc8d4b17a415e8451013e18243588613139a0a1c06081b101ba1a943978a350bbe105441588c51266032e06581ea8ec7212c4238195101d1d3e13883bf0c5919fe4cf87471771195e2ef886a877f177c1df462d8bbe20aa2f9c5ff1199175e58d85fb11c1172612881a913bd1716020808c8403080403244c180a60192098c5c50b72130409884ba8b8b10fc5a344c38ba6130a1a2c1ab0afe1a4a003c345000d134e2fd8a20890f13bc243430984de217213ac54d0a76115a057c43f07c62a8a051c4d910c9007e05184d3003e23c413a826d0bd6219200fc0a3015e24540bf827504da007c43285ef0612243a2e1c14308a913a60bf81750a0e019440982a289b317ac47844d384ea028c182c271105507ee25784d283d305a456140a38bba028c13682748147028c2ef81fa814707a41828c03003e17bc05144558a922902182c5df10b602bc43141e984ea115418285ef0bbe218421081e888ab1154138882888ab02bc3ae427584ea1fa217fc24b17e909d645087cf007a09d2016c02d0056136217cc455098d0a9e2a384ba83f721bc42e40af83f602bc2e4826d0bb22192141c27104da20420fdc5e5015f172430d8301003e170c2e3803d0bde02bc433886510c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca20fc41f00e50f761ee80728933126403943d987b201ca1ebc3d700e511de23b80728927124c039445d88ba01ca2ebc65d00e5126e24d80728b8b196c03944598c9601ca08dc11b00e5109e3218072884b19540394421884a01ca089c63d0ca2044a1ddc35d09cd0ede2138072876b0ed440e826f0fb50ed61da85d911c10ed61db850b007a1f6c2ed88d308b217e42ee88cb076a0ee62108072876b01c444380a50bf20edc1dc83bb007a11141da88b7049e27ec46c872b0e0e1e7c3b988e488b3116403985dd1196104c22c80730c1201c42228887168219143a288e50f3e175a1dbc5c511a6237401e87db04de207401c88b70bba0edc46545c58bb623721dac3b907760ed401e8413088a108c2fc864511ca17ec4b943b7882a0eda22cc8dd0c86196c472801f110d0ede1dd83b7076a12a427883371765044e089801f1411044e22c807281ef044c07b41b7836e1b0a296c2b70d5e11943be44c98a061c1c2fc447f948619da21ac5b501d50ff619b83fd0ba217121e1c23505860c6a1d2c2c302aa02c21a0c15903b90c26125829b0c0203bc07484391321049e2548549053e1804228830910861e94519861109921d7c19f879d0d9a06a409a8126861324fc49682b108a214b216ac399068210d41e8407380e621742ef88fc8163000c13285eb0161073e45686c2815b12a423f81ce80e723f418482d5117a1f5c47b88fb0fc20f0c12a8073074a240405685dd11d10b5616a88fc8faf176c47e430991fa1f84184800910450c2612a83088f7705d4530878f8b6e1d0a3c2c29b124d19de33b82608e6711443d2466382762292117c2bb0cc60bb418e822f0e6517262e481cc83d31d0c0f4826887870f0c47e45af883a0a222a7c29904c10f0e2ec88fe874b1f84137819510450b563f0826f0072208a160c1790de60a16544826884431e7c21189410a120882056c361078617ec29e83370af620043dd88cf113e02b42ef885d05aa0a6c38e8bf4815b153c05641f9855e29320fac31d03f21cca0e6c29d0b5d039e0fa88ee80b30b041d283ad00b2039c232834703ca0a140d881cd00c903ce23680f309151e0620d840c8ec7114405482af0992098436a892912861e5c296ca350c2113262e785d51465093e22284f9066e14f412785cd0ba214b2104c4c9041119be264866e820f132408342038992080a0a2c4c9028904562648114837725740dd4743942206ea201c4030375149e29381ba82cb05940dd410b8992042a39bc9d103751be637c81ba8e5b2a1c0dd472194c606ea110c22103751c1e39681ba851b0a340dd46fd946e06ea37bcacf037514d629a81ba8de72d240dd417b82f606ea0b8c171037505e60bc81ba86bb0d740dd458d8b1a06ea2c8c591037505d60ba81ba8a47132429145078a0e06ea280c5010375142e28581ba8a1b14340dd45098a1206ea282c505037505f6264817c8b2b13242ca44eb89d606ea273c4e70375162e2c581ba8b3713242cd4521899214821afc4c906bd140e28181ba849f0cdc2088445071a093c1fb46d9856a26122f9c6490c690ef630083bc841308242cd41bb8fca17cc47c81bb10c22594137890f0cb6209c01c85dd0bb600240ca88c111da240c4868913113613e419b841503762184052853d0bf615ec080880505221c322f9c5f3121d1b2e17a863f0c691b0e1768286843b0f3c10e85a68d4b11144d146a385a20c62089c1130e2d038e07182ee8c8f0c8c18e823b083902be2ff80ae8be71f94323890d0376218403f826f0be6244a33fc2ed0e3108ce15c8247022e1abc20e8232848f0c7412383228c8f191c33f8826848f091c20e467f8376218413787e4880b10141bf466f87b6018c28e85bf18221532331c2bb1881078635782ef036203940f0424d807a093221ec5ff087a182a327c5450fad0ef614f83bc8c8f0024487423384660c6a31dc447133908de16883228377177c487410780ca0b4418c811d0e321a4414386d901a6043c0dd8387046e041c0f2463187be0192107c13b041d18be3aa85c48c0b191431a45fd85820bbc07645f3832a209a154c93f0ea604ec15445c58a7a13e425d45b3861a22521b6c60703560db20e5c15f07bd04e609c821504c21b0c0e544e9889a13a21fdc3fb075d16be303827d13be030c0628852857f0afc1fdc54907f5001e1a480068b33166454d87368b33219c15087f28a970d040d786c10df90e862a581cb074213122bdc4510c161e6c04f894307fd15d630087a48adb265c130455b8bb2225a186c5df061a224a2a9c757075d14b6512860a89d31514158861289af17f429b860a88b3274c3a18895032a226221ac6fb0e4110c6496893f157d0f9e1ed85be879b0b9413e80f90c450ca62a4864e83f715d40fd42ef85821abc0d882ee861b0c341f38814861b25d442742fd85c609ec0f88620859f0e1c1c9856c841f0424226829d0a921804308879d0d521b1c0238935034e083c0e3414992721e7c0a48ac2857f13f45bb42a98a9227c214ac15d0a22068a138c12904d1085e26b878c800b154c00241f58a7a23aa0efc15703bd079e29e83848387177441e412b8a9204660a181ce8197050c0f640718602007c03880ca8227051c5f8407180e2007c138828302260aa41e6411382262fd414a83cc82270bec095410783d615a2081c8330979) (q (ReplayFast.packedGroup 6 0x7942da80ea814720ac1688097812e1fa2031c7e900c6025e44a807104da028a031c0f10b3a20ac031872d118a053c0d089070ad6178c04b41ab8b6e0b4452f41a1905603c40a78907012e17ac0318847029e241c3f4886502861d0c0468bf505ea24742db806705ae241c27c854110ca00f4125829701ca06ac0d086ce8357219414b824b04c201fc04e85b101c5068630386dd0f3e09ec13e82fd06f2188431181a5035603042b98467085e10dc29782da81cb241c4328bf5049600f448e859d0f8622ac48d823113c2039425687910142024c36e879f0cd60bf41bc865a829f05d43a185010b6e053c15140978fd223c420a882b01e2018c423808d17ea0684432874305ea2474303823903aa023c04f8809012e2924192891a84730a7c13f41d590ca07543aa879709a60b620eac33709f215045fb872f0bca1e5c269891a834323c41258143052e05f450c853a80c7018c3c7412d8c7e01fc48e40638b3a068428688c50a0208d40ba87e900c6060c13482f50ede13340a58ab1010201e4042812d0b2e13ac20584090472075433c86150ad211f41d6849e847316742c381e510120a441658311123624cc1c280728463241c2ce891b126612f43ab8784834308d40ba811081e320ac0ba89150a0e03c411c811081e320ac48a850702ea098c423882b122a141c0ba87e90f8622ac432803d01e209b444a808d0f76090c5fa88c50342066c0c98743049600bc02182d705ea019c48e8607052e04bc118814f0ede105c483812108061bcc1ab8573061e098405080930cd6178c48d83a3136a0b02187c6070d9e1b5436e879f0e1e277c31481a7035612c4356833506d508c620c850702ea090c2eb80d103261d0c187876f0c6e100c045840b00e503c6432803d122a141c0ba87e90f8623c40be8071112a02343dd824317ea23140d0819b03261d0c14b824b082a00bc097804305ae0bd41308067123a1b3c36a86070dba1e7c368827d04f602fc07881a7035619d43ba85830c4107ae28e823103d601944c383db003509fe04b891a83a70f640e9415f869e057c013427984f2173c13f42ef826e19b2145c2fb050e0a240878273840618e20f0c5b707ba129a0e9c3dd0a410086010878683a317ec13940e9849603a20dbc24b0a9d05862eb891482a7114421840e9852e1252072c86517ea246c499862680eb122c03a848881c710943b9874481a3090c06885d7063503462eb8772814f0a44191831d0b260bc411d819f17e902360ba8a4480bb02342e083b100b90066304829b055e0f5443f80191019016e2e283a880b3029c19f84e507c1008e26b8b270c16172c25d83e1067a1bf200cc2b7036e0adc02c846501ca038c00c81d301a217f402a85ae8033054c02d873900460d1c00c81e503620e9c046806481cb01640a984bf05de03943f6852d0e7205840ab8a0510d1016602c83ad0f16074a02cc059056e11943ed405985da016415b828b03a203a202cc0d100b2074a074c2b708ca0784074405982a6016439c40e982a603a401187388fb7054c59281e48faf28744344781889a0abc5ec894c82e305c41dd468d88ee169e1dc840c85ab1c6c49784c505aa169a30ec5df11e10916122866e839b147c1db85f880231e7c36e829f0bf6150409d821509f62dbc5bf87a7092e2d4459383a1098a2e0c2e985d100da2c5400883790d2a1a340e680c508821874219477d85a20c823b9c5b7023a08da3aec6dd0799031606280c70df91d16168831a840307940ee807b04011c5e38b88f10fbe06543ae473b870e0e4c2b442bd85da0af4232831a8e3304740324717803e23d21b1c3631809191e2b7831a8b3716fc2e085290b350ece32c8b0886a70b2434c41bd8ade0ad4620405780ae0ecc1a98025000606f22c6c47705ea181229ac26f0fbd0d8e3ef800906c50f5e23b863487530adc323831b023a10721bec60107f50d561eb8505083e0d742c68535094e0df41d483548b1b175c2c6400786ba001c3c04091818a024406e471580f20662006c00d073a013a1dac59b0b7903de1da80f6879b0ed41e64707876a2c3a107c3b5041d07361da81cc82630ed40984275876a09d237ec3b5125502561da80948b730ed42dc4481876a1202366c3b5144d0e8e1da83a28d1b0ed45db416b876a05aa1f8c3b507e119ee1da896c87030ed41c04677876a1c5222bc3b508ad19d61da86748cbf0ed43464061876a018232ec3b50e2d196e1da867a82fb24dc4784129825205f20ddc1750375195608e85b68ca309bc3e4464b84de1fa20dac5430fd103ae0a980eb063216dc02a81db036a15a41c383ad1429190e3e68071106918f63248243063507ee23983b50e7a1cec380871506b207ea1dac3b511b918de03285b7151505360a6816f0e3216dc1688041033114d61ae841f06e90ed61da85df10ad108628286fc800f14141eb842108ea0d7429a800706e9172631b811d0ade170e2db831a8b1b0474032856f0b1a16fa1e6c29d0b91040627c810085fb181c17e43798c0e0f32067c2fb019d00ae01583788b330ab42e1453b8a8214ea10bc2fb042d09de13b85988227194c08944a58bde247223ec47d0cbd10a623e8428823f11f408f447b88fa11ea230c47d08c101ce2528072893f127c03944a3894601ca253c4a700e5047608e807288eb11d403944198832) (ReplayFast.packedGroup 6 0x12bc1b640cd906e19cc21540b38bf615e4052803d08a2054c12e8c1f03a21d7c2e88907025e135427a836f1189028604983190ee60b5c1768bf504960074050884681270a4414d805f86320bb45fa40578062246c3f48865014a05cc05d805708b2104c222839500be04bc4ac405f8062246c3f4817310ca029401380bb00ae1164222841305ea24541f4805f0d5e1d3418c8bf50592180442387bd0a8a241c1b788c506be10a41e5840d08ce2f4202fc86501761fa420980a5088a10c43a382f5122a0fa40b98809016604245b08bdf118a119c139805f17ea2b24042cb9b0726165202fc44514961e743cb86a90e5e02dc01f8b1080af0bd431a832108ce03f435787191012104c22284310e8e2532013c03112361fa443283e902de05cc02f82f5158a1924357871900ca202405984130112015c01380b680af04bc0c88c290ec5009e562864900ca020403d80890e321abc23082f50c7a095c0d180270a220d441c383890756034c02b821705a5017e1338031123621940b9805f05220abc18c86af1011017e018891b00be175c22287e90826247443280a502e62a540e8879d0f2e04bc05b86a90e5e024c40486af0e9a0c645fa82c9108e02143184093888a104c05283e901ae04240598b11007618da02fc91d0062246c3f48865014a0fa40b9805f08261114133831b06420a4407e86af152a10c40e8880901661e743cb8747025e02dc354872f0c762c441e281970b35017e48e85fb014a03441488719064216dc17680cd048a0f745fa8907118a092c254841509e20cdc02f814d08a201e60c9884680bf241c462833709e2092c07b8c29108500c643287e900620294089822f17ea017c423808502e601e456286cb0d9202242ae85c080f30294089822f17ea017c423808502e601e40a28321011702240324085849613b428e8511118a241c2548337029901e648e8113045e2fd42b38809053218243e188ab05ae16dc0338245118a044417c405f85960fac2af85ed103e16dc1008089031900c63f48173122a017c5fa82ed045e04b4018405f922a18243f48865014a017c17a863f07d6211c07482f880bf1fa40b98267122a247403f803182960192015c5f50edd000e04b80a300c61fa4415800310ca024c478817d04d20bd41768bf501ca022c0cd89070056231428b81aa805720ac051809700c6000c04988f110ca05f413485b70fd2039416b82f505da2fd4045819b120e017c4238067005600c202fc1590e2a048a018c91510ca092c48e87c311560a5c03f826101c61b3c36a82cd0dba20241e68049067200c4338402b9056018c05180970006219404988f102fa09a43f480e50116245427a841505ae0bd41768bf50336241c48e85790c0e092c2db8067007a1f0c455812f0332020403c80850246211c0a0813300fe038c21282cd10120f3437086df0e5e1e8c3148467094600ac21c85d110e500ae3b086ab09aa0f8c1f2866b00561cf402f847082470b2c091419b922a247443280e9108e0b2c03f80e281170bb45fa824b0b6e022c0898a61120e159c46284a909e20cdc404814d0532211c2b685ed0596157c097820081cb21941768bf504960bd42db82d712360a6c07288c5082a074c0ea8907095213c419b856d025e066c0d0843901ed075628880cd033604bc11241d3923624743038915003a2b4c08088470f46241c49f815302b2183440485310b0d03961768bf510ca246c14d85b700ce0bd40d58a61008213b428b8915033224cc09780e4834b13c42cc41a1918a13b4483852109520cdc0a6884709c2246c07b844508a203440c9c2c91011053614b81430ad903de14d8601118a13b43e188ab120e14842548793066e167419d88430ada0f8c1f285370a8e03da049c09304b5052e08e84250641022e08985110ab2022c2e04111813a092c254814309e2098400a875d0d9d03c648e807f1229024e00188651056025c05180630126211c13482d70b6e0bd41768bf504960a6c0a680f1023a02840888419094d0446045808512f6074a050c2f5123a17ec1768bf505ae182418885d7122a02843d587a30dc624fc13d860d034a14c41a0893281e3211c30480f1089a20241648699022e015423e80ef043e04440a5843481e324745fa829b049617ec0788846829b0bb45fa829b04960bd448e85fb108e16dc16b843901e3292c3c886dd04f606942b240938126179c48340cd8bae033200ec01d0779033628883dd0b7e1704294820881430b5c17a8ad31239024e43282ad07d200f43f487c3115612a42a48a4517ea092c30080f10ea21d6c3aa86dd0f061b5c3cb87a90c2202740508093085a0934347869f061606a406640f190ca050c25484b3037e046425e88c509da066c0c981ab04e2059a075c4590bae2474350891481630c8418d811b05a5000e40980028087246c16380e28007025c59b891d1056028c3f4819b0bca0664276891b0bf6000c2f588f100860e2c1328a49108e0a440f7880904d203c42db80411189010e2f588a91075000e04b882b0146018c00181990bca246c0cd8b370fd20534522804317ea020403c80eb108e0a7c05882c5101217a442388c5123624742fd84ed120e03c426c414f82121a6c52640f1882a1cca058c8c50bca246c2f480b1173a17ac48385210bae0fe447840eb8bca0b0c1d285e9173a))) (q (q (ReplayFast.packedGroup 6 0x176c42340418bb2211a010c847004217644244021908e005c2e287cd008617e402088390a3e008440740418082211c00b85c5008617e401d880f0a2a210429e850b0e7e1f342ef85dd106220f43df85f70b9a1d4434689411095010e1dc88468083211442380170b8a0ee422f803f901e00ee42387cd0043177c1378830802f211c32181c2802b211c32086591096007c41a4011853e134c3c8879d0f2e1b1c3aa8010800720ac03180a3012e000c0b9800b002e247400a8719004204bc0aa818f032205740ad8907007e00ec021403f801620ac0108155108e025c0018173002a1c6412a80a3052208e402f403b81d61a841908237122a16dc16283dd00b9008604b882b000605cc00a8017123a002c0b7816900c61fa42f2891b00422fd4028803b0bd203444838031122900ee2f2891b00a218dc033891d0bf617ac47884a50f8622ac16182c5108e202404f8451169e1e443ce87970f321b743cf86a90eaa03fc01d890706de231420a825d16f202bc2ea85d106660bf433a867b04ea0d1201dc0310a9224542fb82571189005600580151375009e3298144802b005c48e802117ea002c415809700c61294001816f02d21fa440986370bd623c43b78051088a2a543cd874b0f2e1cbc3c8879f12721b74209860700ce1f0c455803b07be0054276808f10f22a8c5ef863b0baa17441cd82fd069a1352010c00b1056025c31b800302e6028c03182ed056a1d342f485eb0bca0c64409807b020d005e005882b000605bc0b98169012e028c03187e90c360bd42f280211236010401f80b7102600ec1ef85eb09da23c401386490c56245400b8bf5056a1d3406786d8802f014400b86a480a30a44150887904c9009e17a85e5123617ac47880210826186c3e183c306361bd44238291056a20245fa81b9013e009c0938295120d010641581b3000500fe04b82f50be6025c005806310560bd42f2891b0146000c0b980210c3605bc3f48273016e067440983df09da009c14882650ffa21e41508bf4804f246c2f588f1122a005c3528bf5004b0ad41434017888a104c45587910f3a1e5c3cd89390d521cbc3a58015011e21e451d830702122f7c5b085c705d6112c07c81fa802b1e5c397879d0d52104c5248809013e0424588400b9056000c04b80a300c61fa401388f1002a005c005402188b20102005c17300ca0bd405b891510ca00f40b981690076002c40f8319123603f4357871901122024145844d013a2fd452587910f3a1e6c49c86d70e9606dc511812f118a0b7c2fa841b069213b448383770952132a005c06705ea02dc005891510ca02ec3e188ab004206fc16582c9056e0494029891b10122fd404e8601004a18d4190846708ee03f4226861712d21e743cd84170dae1aa43a588c5036e12342fa83c905de241a012c459062e185c084844d0f0e1e6c1e2874b0922288c246840f118a119c1b9402185ea02dc01d891510ca02ec0b78173108e008431f8459123600fc1698025159209cc042403f8076087c3a6805102be2fd4483860101950096423891b0a8a219440484e9070a1e5c462840b080e1d54241834a80430bd431a832108f21abc06982170bc60b4a00bc2f5004e23c40b78173158a192431e8065011202042f380170a3a153412b81d902ce00940f584050041005e432802711e2192417a863d02e62b1435780650bce241c25487e91012027401e816f02d2231427880b7004211e4087899b0ae6162426a84c70ece1b5c00b8847042e050c0db8bf4802f0adc00b40218c92255a00bc9f50ac2077a00ac82b00c6028c04b8003004e05bc3f4802b002a18dc28881cb0edd005648e886502e605a43e188ab120e00fc14880171236044c16682cb057620244238bf5013a050c30381b70d9e084c00a88c50cde019200ac09d028606dc369892f0daa1a9c36786dd049612a42788119002a053429c839f018a0a0460081c505ae2f3c06d4017895224740b98169004223140458017034a01e2045c5d70e32099c19040578bae010638c8320804300842db83110489008628e8637048a0b7c1ed80b7062e008201fc865120e2474478816f02e605a406885e31236015c049851d0082202404e82af021229343ce841b0d52260c02280a1063202dc01f834901160dfa050c5b7062a088a020c6af063216dc12b804107b600844a58166812712a447888c5034a211c00b88090d5e087c18c82d70b6e0bb402a830917e9005e4628417007a0274157844d021229343c8879d0f3624e4340874b002e02fc1b2849080af099c18d402b9056018c0518097000605a40b9816f004e0b7448a891d10ca1fa4304805705da1d3440482af0062241c04982b7108e028401588c4814317ec2a2860d0f2223c41b084f506be0e1420c8aad06f5024e18c831b08fa1c6202bc86517ea0a6c48e89150062241c2f388f08063303c269402790ca05cc0b487e9014a00c448d8027122a015c48e80f10e32024c05080b3082a231405a8bf5019a0b24423854501d2189c483812f06dd033648d880905a6114460f890702b20dba05ac2ed0e9a02dc40485f508a2307c48340b3814a1f0c45580af016620241648847016a15142fd8579014a007407483bd05c60b9431387910f2e1e640a081330f3e1cbc38d8afb019a113c072865d0cf61bf437d82190bc20d0c27a85a081cb) (ReplayFast.packedGroup 6 0x245c16580e28147180422883ff0e6a1cbc36b8797014606da056c0330532092c0888107039a230c2ec8917077202b2019c111014a201c08985c5039a00cc5fa88c30222176c37c8353120a0054254833709e2036a089c111014a1c745fa80390892230c48b844505361a943cb872f13f6176c48241118bba032a056c601007a176c2fc890514d613b42858143066e12a405680db07da0fbc3d24107922a1e543f3809f122a01c444985c5044e30ac0fc879700721cbc461810713fe2412051c0a3096a2602037c301046a0adc02d8a4d00de1c4c48c40a38e5e1e5c3958137028e00f4300824b13021e0c29b85470145041e2ed891481f31ed456140f783b60052078c603168900663048019043503ae10a8b9e80a30aec02840e586ba13aa06dc24b0299034615882a8819f001443240cb86c623ba053c919003e0c32044c01f111d01d626f82b711ae07940ee876f0362130201bc6f10027004c00487e6802711142fd80130522183c3c8879f0bbe001401b87c90592005403a80390fb101d601e85450bf6093c0eb80750fc5004e18083f307d21f4c01b80130f9100de01e844507d217ec60382af0c1e1e443cb872f0bb61f8c4fd87d9084600dc11087e680271f7c3e985db019e09543f1871d0e1a127432c87e7049e004c333408585621b6a03ac1bb02ea0a12015c61f00ea197a00ec4450c150016044803f10d2007c427801d0b8a0014408808510c600ac22f4085800a204401f8869003e213c00e85c5180a1f3c20a85db10be0cdc16c85fb0a7a15ec3f98033109a004c37c4005807e21a400f884f00561f3c2ed885f09fa05fc01f8869003e213c00e85c5180a105416c85f9010a029c43180050a05029e19b85fb0a7a0e3430585d10c5e1e5a042c03509fa105419b88510f6610e422784510fe6046c25383c506e21c2449687530eda02145998130803b00fc434801f003a213a01fc7cf019600fc053801d0b1a029a065c3b90196108c42a40cb803a029e141884e811708f400a408990aa108c01f4057856e0052020c65f027e19a201fc03f109e301403887ce807f215401b803e804711144968753127e20dc21e8022807f218c42a85d910ce01042768b5d0a3e144c408885f0a7a17c4602803f10d217ec1028941002a1e441a9860b08a21fca01fc4a910c614f417a899b0ff20f5c30282030522111423384790f9e00fc3098413109a1e6c300874b16fe2f7c29940418bb2219c43185f90bb6301432285c510be21a4222853d0bf6182c3c889411386103437b839308f500de32c84d0800b177c6028071109e176c42f82d90bb20d8420a801d06be1714346840d0bf221a423a85230bf615bc01b832104d2015c24c810b040e05dc5cd85bd0ed202c42b08004806f171419b85d90bba177c17985b70e320f7419184a7052210e401b884306a614c423183b480570ee400ec041005600743f940778bf61044222813b0651007600e80418082204200ec2d9180a176c42f824f10c6104422284fd00ee15bc00e407785b221a42fd88510bb6217c60287b3008220441f8824f10c6196401587f304660d4c0cf884c80830b6460285db10be093c0048862806f005402087a4805730142ed885f0f9e104401a8036803b16942ed885f180a191406b82330d5e16ec42680a70aea14ca009c53d0c021824180817f095213bc00e802b04ee28843c8879912721e7c38d80130af217bc3108b15005a0b9402140138c021824015827703da13bc29e84a914421e5c3aa84bb00260a943c889390f8e21a401e824b026e1e0c05d808a805705fc00e8015046a13bc254853d0c020c0406b82c90112018c01e824b0f0a01dc3c887970f3204dc0a389390f3e2c643c187550e3600b425d80bb0056022e2ee88f4805713bc015408982fe00740448015059208d4031853d0c02022c3c8860b088a16b2045c14910d101de277853d0c0207b4557829b0ea21d54428886912721e7c3bd802b97c200aa031c5c500c500c61dc85f8803b13bc254853d0c020a7c06585790b32007422a86e700622dec3d981f305ca04d403b808b02d9032e14f8601019621a2067c6450dda16ea062c8090bbe20240628802819b0b2c00a40c581121764405408981121fca05dc4a9066e0cf42404089811213bc14640898a7a1e143cb875501120054241828c81130c0404480b7832a2032044c1bf0a7a1e143cc871b0f221e7c36e829b049600f43d7817f06f22c540218579051900ae2f784a9005a2bcc2bc8b15143602d402183590e021c1a013c81f02fe00ac3298243046e0c6c17985b70112009c28d80028057207c358817f0bb200aa028c2ed0d2209a40b9822f00a219fc03282410632034c0e7807b071e055c30a81e4816b11a45d340b388760fda051c3e507c61bf2050c21913c9014602882ed0d45025e12a81b48127050c262408b8d66196a042c5d107ca01e6153813080871684021859e80c7046c191405f883e129a02ec5d70c8d014e0fa831a80a31b0c35781ff1489010e03b86cc807f0bd45cd403b82d22b040ba402182f214141dd40178a1a05c200ac0170076211c322884b0bbe00ec00a8845004201fc3e6403b908e00fc422803b0012203a020c291033e31045fa40378212027c01b8ae30e6900fe01f80411072305c42340418082212401088470086210412781c28087)) (q (ReplayFast.packedGroup 6 0x2a44ff82ab12a507a62f280ce83cb076c30c41e18a0a0f9a05cc0b9112905d602a805c82af15cc2bc814b8346074205cc0b90bba06ca05cc7d3017220542ef826f109d047e23381d2820315cc0b240b98fa6177c4278039110a176c447830d023e078416b85d9082a029419b8897017214f42fd8487020205d4149822902ae052a0f0c11f007222142ed888f061a176444b853d0e8608fc0f4411f807222142ed888f061a047c127855a8297052c3b5411f8772063c3c485f90e7e1032076c18f0b4d035e06b811e81a7035c069405d81da01720efc45d00b9015602a805c822f045c02e41dd857201720edc2cd00b90766162805c83af186c23e41d58c36165a005c6390015074e31a800a83a318cc00541cf88b2002a0e5c4270015071617b800a8387164400541bf85e2002a0ddc2f5001506e62c5800a836f192400541b58c7e002a0cdc645001500ae079802a82d700b40b540158bbe0052070c44701c1001e003819a81d713ec07540b387c602ca0cfc4130c75056e137806e82a31ca40cf4087810e056a034c5df02a10036034800c8067002401941b38e2e222a0d8c8c50012230a0d5c7c300121f020d4c7e900121f9a0d2c8ab0012229a029c05304d1038604f810901c1068e17d800a834300f4300824b1631067e083812b01ed061609d84ad03520944593868b030a071a0cec35d06ed03be077805c8337175c1aa41998fc613ec3f341978bae17220cac64b019d064e14f8bf4832313fc00488c509fa241a098c131025627d407b410f84f609f40d680c7021d063e23b800a831b09a40bd8064830700240014173895614e425e4171803e22520b6c82b02cf002403740fd81fa288a0afc5dd1041044619b82610ada1b542e8894305cd043e1c086be8063176438f401982220172005c15f0032043c018806f02ce232448e800b123e23d412785db1215059e48e810f007220ba0afc5dd1239006600c800b821e1ac42ec800a803324743f686b1123e287c087800900de20bc3588869003217142ed85dd039a242c47a88c90df214f4052830482370abc22880a908fd043e35887d6818b046c02e40b78542268a058c08f07ea099409788b0814724fc3a98b770a9220ca031c2b30dca115a02ec8090176017432887ee80bb01742ed88030012201c06287f500c617140e687fb00b6177c2ee85d9000a1ffc40580b90f91016e095805a80c7176c0048807018a1fd403180511015018e01c87fb0bb600244038803049e17743ff405d8fee007c05b403f80121fa201bc53d14421d5c2674031923a00262ce803f061a19640b8860902e6043c2fd80090bba176c06587e3006201741dc845f0bf21f2c28185df0952001409e856f05c21d543cb80370a920afc4c084390f9208cc08d81e1016100de0b980090b3a00fc18685db0fc619642ee80cb00620ee42fc850308be1f2c2ef8005027a0b843ad86d700ba057c0318a7c806300242ce803f061a176c3f186590bba032c3ea87ad02e2043c2fd8173006e1f2c1f881670bbe12740028233055e1f22004c16d014605c4004810f006205cc2ce803f061a196405d8337088a17ec05280b913f62da404587310e5e14c4497879705c22a5409782910646056c18d40a382e20024087803102e6105c2fd859d007e0c3432c85030bbe177400280cb014a02e4222833713f6022c5b4872f0a621e5c3a485c10e062a52004c16f0bb60024412403182da167401f830d0cb2028c01840b98a920cdc0528143030602e42ea85d10fba1fc20c1c1430a921cd439886d7125e130c3f840a38a1e146c051816f1049028e281851b09da05cc20a805d02e2167401f830d066e02ec13780a5102e1ec40c1808b00c6016c3f780a317e9060e05284a9066e050c2a4856d0baa1efa02ec1710b3a00fc18686590522059c02e849d083a0474123410f8b3a00fc18681710cb2177c087800482e7167401f830d0766177c3ec8009091d018e2ce803f061a022c088806282bf167401f830d0cb2177c045815f05fe00120b8c1710bb222020b8c8b902df09bc05d416d8bba0d8a01fc03f003e1fb4004869c82cf0a6c05dc5df000900fe05d85df080200fa094c7d900e222ea05dc0bb0bbe00fa05dc1290c82059c12a85d90175059e32086ea82531904264410f84aa16cc3048009140e128428180bb894215bc5628bfd1336163c2d480650d5e01ec17a8635021e09a408581290f1a0cba037c06f105101d619f80ba802b01d400a4163837e0b3a058c1bf0161016e02d801482bf0ea400a415d857a00520adc201002905661e1801482af1c8400a4155837e1d3a0a8c8d7002905361c580148297060c00a4145939a00520a0c1bf170904fe3308014826b193400a413388ca0052098c97f0029015602a8014825b08ac00a412b846a0052093c1bf02c504960df82488247079400a411982a20052089c23b002904461648014820f0b0c00a40db8bbe2452056c2ed148a0ad402940a796ae1842037c915006700cc0ca80a680671f9c3ca83910bb6241403781110066041c05280ad13fe305c46140ad8066176c482806f0e5e1e5c0fc8195123101be0568bf5022200cc08381cd1186105405283370bb2245c22882af07fe1cc4397892f0f2e01bc00a812b011902b60888033020e07344618415014a229c3e080ad002a176c48283370146) (ReplayFast.packedGroup 6 0x9c47980890fd6246c3e2809b043617e2013c00b0112033c0288027019a06d40dd813f03a6070c10f4027819a009c58940378016022404d8228801702340258215006613ec2a0813b007602241808071022a002c158844d09d2034452187d10f221e743cb877907921b74363875501d6071c15284cf15ee2c9c0f885cb0ba216143b887750d7619dc37781af018e09f4219846b05d1002e03785eb00de02240ec804b00e20454019808d042a13ec09d803b006e066c4788445049e028c46286b50ef2193c0e883c5037609a40bc816910f2062c132802f110604140054037809601c408a8033011a085427d8541027601bc01d80890c3a111405187790c9e028407581d10792085c5fa829f0c020ef401b87a70f3a1e5c25586c70eaa071c4b381a7009a161439386848137066c0da891a809701bc06d8033022a152430481a903560694046813b007602240388009036e06e410b8bf50326180408f8129089a04243088a430f221e743cb86dd0d521b1c3aa8091008e061456f820f0ba2026c06c866b034e196c061827d01be03ec02584330b7104a604481b7039601ba08fc03b03720224046811f0321045603780b784aa0b62046c1b300df00cc067806f022a023405b826f0fd6073c378411580de033c044864b0336055c0448033019e01bc05b864b03360a5c08a8541042a13ec388860103e6097a08fc56f03c102de2ec808d832a01be01980cf02860224038812900de0aac046882b02da20b40cd8541089a13a43e5879d0212027435484f701ba2fd406080b6811b01bc0948033019e050c01d808900e2000c0cd81670a1617e42a085dd081e301c04680310fbe113427b81090f02047c5fa408d881e050c3b1808d0846050c0f58763118d01be0948033019e050c0448071039220ac416819b00de2fd43e5822502bd072601d80890006066c37c41298bb2000a01dc1c9007602240198129036605fc0fe819b123624541d787550f2e0ef45fa81bf004a042c13441fd806601c401d81290366095406d81fd05b2154c27441fd8112072c01d41bd8336000a094c1c9007602240388033001206dc48d818303fa04a40de8bf483fb06dc0e541c9807603a61038088807702240388033019e00ec07481c90c96045424187550f2e09bc27487ea8393192c08a854109061d543cb826f03361fac3c2815780de2fd208ac009129d03a601d80cf00a309bc45a403b8066033c0448071007605b42a084830eaa1e5c028882d09d21e145fa81bf03ba0452028cb13007700cc067803d011201c402881c90006066c0b384ef09061d443aa89390f2e13a43f5809d01d22fd452281570075072606780030336059c2a084830eaa1e5c0378bf50f0a03a43f580a50e3d01be0df81dd03fa085a028c0cf011200cc0e4818300de22d4028809d01d22fd20e4c08903b6009a094c29d089a0df206cc1c901b20a02044c0b9025202240bf80030bbe1a1c0024129817204a4044826d02fe033c0d9c5df000504a63f581a9017200cc044817f00e205540d9824f02fe000c01c812883a315cc0dc80eb01b5070e0e181d082eb2ae40ba40a7813e114420a8337014d078e06281dd063d063e083820080e3063c03841cf8352046e09e84fb0a7a046a0e5c1d90401068e28485f880e301c4044817f02ab1774001414b8bba1fa2076c573001501c605c8089036601c43f481cb077217e439f80ec81fb178c2ee891a816f052c0d18155051d0226044882b0bbe274c0674089817209ac44480ce80c724fc031861280f31d4c49685d107ca0f8403c4063927e1d4c436860b09ae0cf42ff860100c500ce10181cf042603f41098303121202240e7844d0406217c1578227120e0024019819b0fc600e408488bf070a288c0dd8a6b0e8e04ac49f831b016e08220f0c1b703c207fa0e7c21303c6073c483801f039a223a104c05710e9078e48380890406217c1098223111e1f8c04e88bf060624240e785fb055e00cc2e285dd0df223ac1af841502a60ee420687a315f907362e281cc839f089c0c7c1cf031d022610182130412022407ec9070fc601fc01940898412084c04483031212080c42f82270376241c3f18039001200cc0cd85dd117e29ac37c88eb03c6105c1e584f5088a1e84118874701f90826109820310be0c0c4848089055a08ac2fd801f111e03144838039001200cc2e288bf0df229ac10484f50f2226dc3cf820d142e2aea115c213040608ac12c87e28427080c109885e8463080c42f83031212022415682370642077410688750c0228ba115c1cf018a06ec3be42098406217c1818909055a29ac4f040898406217c446808904060824115422f8b6e04d2115c88f0456066c483422b911e08a600c81168113241c11481cb0b8a0222114c20310be251400c80c5027d089e44782238406223442f421f958e0c6a10dc40703a5085e0df81d083e715cc0f941e583be079208fc1bf023d063e0c781d28427209413787e28413217c4838009120a155c3f1412d827e19540964207858e06d410042038bbe241a100c1bb00a5045e09f81170266170a096c31b063a04b438c415582aa09a20ffc1c5037206dc0e8408d8496023443e41fb87f6000a0cbc107032d07160e2806483a706ec0e941f983b2065a0fac5eb019d064e0c9891a83e706ec0e841ef97ea0a5c06741eb8286)))) (q (q (ReplayFast.packedGroup 6 0xa4415887970ef6031430580eb087215cc52282ed0de605ec18c887900ca01f4077401782860ab446a400d86b6158c37f846d164219da005c03f002e00cc00385410002002c2fd82b114421e443ce87970f321e6c3cf86c70d6e1d5438d874b001a1424013813b042a13ec5b78047092e2c9c5a880eb038e1dfc1d084c5078a15cc2be83310e6e05a40c58029005e00441bf81af081e0ee435d844d096200aa013c0070002002c2fd803f003e02e401980270b8a07341db803a804f009c01f400d800217ec0038033002e0ac451087990e361e5c3aa87910f3e24e401f801f017215042bc84a909de17bc1d781ed0dce2bec016848316f60c9c05584bb0432070406783990d2618b425881cc8017002c006804584de22e2006c0bb007d002e01f8001003e02e400581cd09b5002e01f800b0bb20032005c2d9000217bc019800709de12a42bc83610906002c2a8403f802e0d8401980070a82000445587c3007217ec1588a210f3a1e5c3cc86c70eaa1c6c01f83e9000604ec10a84fb00222c9c07587a7038e2d4426283a10afa01242a5403f807200042fd80070066005c1588a210f321c6c3cb87550f3a1b1c3c887c311560d842a088f1000604ec10a84fb00222dbc0238967164e03ac0e383a102e615f40d786bd0d7e19ac39180610702032407a83d08073246c2f2801b832a000a00bc001003e02e40038033002e17ec00d80390b8a07341db803b040a068a01dc62d019e050c15681ed034500e601287c31156000400f80b90036031400b80070b3a00cc478803903b2000c0bf820500222fd40568a4505da05e40bd831910f2049403e808304ca0f6407788830936067201cc7c31156000400380170bf600cc2a080cf02860ab4510879d0f2e1e6436387550e36000c10a84fb12ce2c9c5a8864f01d6004436281c7074215f4036804d035e1ae4342401b8036005c01c80bb000e00cc27d8215000208142a082ad02022e0a01cc01b004f177c003800100721d0200dc01b004b000c32581f48037001c00b80010f8622ac2fd80330a8223c4222801d0f221e5c3cc879b0f3e1d5438d874b000604ec27d864f092e2ddc593821d01d605cc1e485d10afa12c43f4841307062b84015401781fa000400f80b9002e031400d85d901760edc000801f017207342e281a3007a001c019882d09f60854000801f017217142a0857915d61d443aa89390f3e1dec56185a302d20f14522826900e62fd416b84670c0e18a200dc0171236000c2f2800700661674000801f017210940f2816303be076c0628541019e006c0be802517ea07bc1258139008a035402e402583b6001c2ce842503ca000417686c303c61d940fb814103aa039200dc007006613ec10a80010a8215e457587550ef6168c1e2805e802f02dc003800100fe22e2006c72d1059002e11683cf07921d4410889390f3e286c0168327016a0d6437f87050cee19d4301846d15f5001e00580db0016002426c8007036200fc000800d0bf600cc2a480270562029a003c009000e006c4784007802e00940048001001a17ec0198027056211440fd8006804f005c01281f90015009600481710001006e2f5800a802f002c06d81a9001600240068017030613640198001056226943cb87550a92104c04f80850ba22ddc0c4814e802f002400584d9030605fc0058001003e16cc0ec800d0bf600cc2a48009003a01dc3cb88c50eaa0ebc282835d080621e413284e7024e05ec22d801a801b02dc005c00b019e00240ad81a8801706540284001800201bc044800b001a041c01380710066005c0128109006e06ec27d853d0bbe1f0c455808f0bd623c420980230d2e1d1c3bc80bf1772061c23380ed0b41009600b800100de0224005800d020e177c0138071006600940dd826902f221e401bc06904c900962ef87c3115605fc0838301037609a4085802517ea180426c84fb0a7a09542228413003a00ec3cb875f0eaa2d6c593867d00ea04bc3128382802f0224006800b0bbe01ac48a400180de0224005800d0bbe009c3048071006618b42f5812b029a00dc478808f036e1114209891512661e843a38b6300020424221801717ea06fc0a280150e76034a00bc44508261e843a38bdf0542185c5bc80af0f3a0cfc35480ff01c211cc1e3804e8003177c12788c5088a023c3e188ab0c5a09541df887917ea0484300860b16d20e0c3cb833f07ca1d540008aaf002d01be450800c80d706dc0c7403b8ea60a94031400d819e00ec037802700e200cc044800b04de02741578109089a014429e81e70c261e7435480dd000603040cd81bb00d600345fa80570511003622682af0a7a184c3ce86d70006027408486a9130603743c8803d0c02068452e809101fe031c0a3813701020032035c7b100721eda006c44d0a7a184c3cc871b0f3a1a043c8893903ce042418086650d0a01ac29385f9081e0c4c00680be80d712a43748bf300d61b32040c53d09de12dc5b485dd0e862082037c03b04de002c0448019037604cc0de831a80a3059c001404b927e1d4c081403b807600cc013800b0112033c3f481a90096046c378404b8fd2066c114403b8076052c3ef403b8112009c03880330f961fa40d4819b049e305c3ec4027804e177c074891a806f1ca4095810702b20c8c0df81c5010e01ec04081510a5604c2013c0fd006e) (q (ReplayFast.packedGroup 5 0x10446280270936124c1ae840c808310545ba403588722fd43f486090002007c05c80c5000e00640198197122a24cc27d80350e561d443bb80b10076009c4628337082a2fda01dc03309f600042bc8aaf0b4208340c0831905ae03e201ac0070002007c05c8197122a10e45fa87e90f3e00ec01388c5082a00d201dc79f127200040198ad317162b0a013c0c50032009c00b40358066000400f80b9000e065c48a843f087205fc3e188ab0fd217ec0628019118a149401a803b0e12228c1ab804115a60b5c09a40418032100c43c80ef00aa08ba01fc0190cae00da01dc415066e13ec496875300f2025201cc5c50451004e000801f01720bb4228800700ae00cc0ae8013148a05a460f8016805f1714096402d8f8a0f042fc402b800200cc26e8ac2804f16dc1ec8175083e127a012c0270002001c089831905ae03c452d8067162a0a842fd8033004a043c23782530082290a013c2a108a61104012c001162a001c033811306320b5c07884e308ae030c36081ad04f1005e09a811d0319004600881f4802717140b0401182aa05fc2ee8096801f0334071400d800200340b6862d0e8100360058001003e02e400185df02ce003403f87de801b177c000807f0025002e00185df0002059c01380010bbe005a003c0250176000400f80b9004a00b40068007006600ac2fd84fb042a04ec00585410b320ab42e9832b095a27843d38b6f0552257c2ee82610f2e1e641ce806d0d6a003c3aa8093005e14ec1b387b9031600440b48554805f1edc16a83d101322b9a016c0250bbe001c000802b0bf600cc00684fb0016033c156807f16de0f2c3ec402b804a02ec022800c804f01fc3f5401780fe22d2006c00d0bbe0092006c0250016000400f80b90066001c067800d0bf6009c2ee85c502860ab40f68029002e1be441040298df2206a013c0250066000400685fb019e050c156800703da002c2a0802709f20f2c5bd807f0ae1009e03f87d8801b00942ee80070002007c05c800b004a033c01380330286150400685c5005623cc41688c70df222e43df80a5082a175401482ab02210036067800b00560034463402b8bb20092014c001003e02e406280250b8a00cc0a1803d00160d7c1e0840d08ce0b443be832305ae077425c8028801b00cc0038001079615440058025004e050c2a088af11e60cdc29d820b08221d643aa857d0aee1c3c4a1874b0ef60da405980a10019009e01984f9090900960128026805300cc0038541000215e433e89610c51009e00588c5000e16743e188ab0002007c05c80330a8223c401c85fb049e005c067800302fe081409d86630022149446a875517ea) (ReplayFast.packedGroup 4 0x4c06740278c96003a012c59d0f8622ac00180010066231401084a90bde03cc0b5857f0b020cb200bc003000217ec0198547067a2da2009c007003200da007c3e9001a000e008800311e200c40018011000e23c42ef8005007a000400f80b90b8a032c00487b900661824073800f1042073402d88bb10e21c2c27c824b0f0a1e443cc86dd0f3e1c6c17e8379008615e437c400f8022000c478816f0fbd000e000801f0172001c00185c5001e22e401c802f019a00b2007c0070006177c0028001003e02e42e280330bf6003c0b3853d007202a422889810f221e5c397875507fa004c0e681490051004e001800f02ce001c000801f017200e422880330bbe0014054853d0bf626043cb872f0eaa0ff43c8803d0442206a007c0070006177c0028001003e02e42e2803304de073c11440038002007c05c800700060b6448d800f012d000e00180010bf618243f487c3115600cc00f80b9000e05fc2a18107032e04b448a893309f6009c228809f0026182c5fa87910f3a1e5c15086dd12721e7c354872f0eaa00ac02c8b270a7e005c2db831500ce009433685c7017a2e5a013c7e902fe150c000801f0172001c01f803517ea22ac3f480010bf6182400f80b9018a001c00c803304aa065c48a8933025a13ec30580630f2e1de439787550076))) (q (q (ReplayFast.packedGroup 3 0x1b41e987250d120cfc0274015800e006404587e900060004009809f0066003c0bf85fb05220abc15080cf17ea05741768a450632035c034801500f614c42d580f716d2042c19b8421118900663f480030002004c04f84450066005c20987c31156003c2fd8609000e24540eb893304de13ec1c18023019e171c1f187470f46041c079810d00a61a545814013800e006408b80070032000c3f484130f8622ac007817f088a00042fd86090066075c04580210a86004c0478879002e0464014806700aa048c298802316d21d7c3a383370f460092014c5b700ca05dc1344021801e00cc0c884f3004e033c0108879004e) (ReplayFast.packedGroup 2 0x9bc019800f000e177c002813d0012000c22280010bf606a40cc824f0a7a14643ec801d00960cc43cb87790eaa1a0c284842302ca0d742b9839706e9001e000801f112a003c0018445000217ec019800711561f0c3f484130026027c00b80190b3a00541f8860f02a61e743cb87470d521cbc0cf80e107fe)) (q (ReplayFast.packedGroup 1 0xe2f480018002004447885df000a000c29a800c8003000c000800b000e177c002826f116a00043f540078002246c01381e88003003c00385df000a) (ReplayFast.packedGroup 0 0xc00d85db0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439668 : (runProg 6 (evenMask 217) (s2439668,get4 s2439668 0) p2439668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h58 h60 h64 h75 h91 h107 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2439668 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3973,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1169 71),(R u122 Z2162 122),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z365 71),Z4065,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1472,Z2439,Z3339⟩,⟨⟨Z761,Z4152,Z761,Z761⟩,Z1606,Z2677,Z3645⟩,⟨Z971,(R u37 (R Z1888 u5 5) 37),Z2824,Z3832⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1204,(R u107 Z2255 107),(R Z3233 u64 64)⟩,⟨⟨Z454,Z4091,Z454,Z454⟩,Z1510,Z2484,Z3447⟩,⟨Z811,(R Z1657 u92 92),Z2694,Z3691⟩,⟨(R Z1021 u92 92),(R u37 Z1912 37),(R Z2881 u64 64),Z3881⟩⟩,⟨⟨⟨Z186,Z4011,Z186,Z186⟩,Z1225,Z2339,Z3295⟩,⟨⟨Z599,Z4109,Z599,Z599⟩,Z1534,(R Z2565 u58 58),Z3525⟩,⟨Z881,Z1734,Z2766,Z3756⟩,⟨Z1077,(R u101 (R u71 Z1999 71) 101),Z2911,Z3931⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4029,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1313 u58 58),Z2378,Z3314⟩,⟨⟨Z678,Z4128,Z678,Z678⟩,Z1563,Z2630,Z3593⟩,⟨Z907,Z1818,Z2795,Z3787⟩,⟨Z1126,Z2061,(R u122 (R u121 Z2977 121) 122),(R Z3953 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z3977 u60 60),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u71 Z1175 71),(R u107 (R u75 Z2205 75) 107),Z3158⟩,⟨⟨(R u71 Z369 71),Z4069,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1496 u89 89) u125 125),(R Z2456 u64 64),Z3380⟩,⟨⟨Z771,Z4156,Z771,Z771⟩,(R u28 Z1617 28),Z2681,Z3653⟩,⟨(R u28 Z990 28),(R u101 Z1892 101),Z2834,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3995,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1209,(R Z2275 u76 76),Z3237⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,Z1516,(R u57 Z2490 57),Z3458⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101),Z3706⟩,⟨Z1028,(R u101 Z1936 101),Z2886,Z3885⟩⟩,⟨⟨⟨Z264,Z4015,Z264,Z264⟩,Z1231,Z2343,Z3299⟩,⟨⟨Z612,Z4113,Z612,Z612⟩,Z1540,Z2594,Z3545⟩,⟨Z885,Z1753,Z2771,Z3760⟩,⟨Z1101,Z2025,(R u57 Z2922 57),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4033,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2385,Z3319⟩,⟨⟨Z699,Z4133,Z699,Z699⟩,(R Z1578 u27 27),(R Z2645 u123 123),Z3608⟩,⟨Z917,Z1839,Z2800,Z3801⟩,⟨(R u7 Z1135 7),Z2117,(R u122 (R u121 Z2981 121) 122),(R (R Z3957 u60 60) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3981,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1186,Z2234,(R Z3183 u58 58)⟩,⟨⟨Z441,Z4074,Z441,Z441⟩,Z1500,(R Z2461 u64 64),Z3386⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,Z1636,Z2686,Z3660⟩,⟨Z1000,(R u101 Z1899 101),Z2850,Z3873⟩⟩,⟨⟨⟨Z156,Z3999,Z156,Z156⟩,Z1215,(R u37 Z2294 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4100,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,Z1520,(R u57 Z2503 57),Z3500⟩,⟨Z868,Z1712,Z2753,Z3712⟩,⟨Z1051,(R u101 Z1941 101),Z2892,Z3899⟩⟩,⟨⟨⟨Z284,Z4020,Z284,Z284⟩,(R u57 Z1253 57),Z2348,Z3304⟩,⟨⟨Z635,Z4119,Z635,Z635⟩,Z1548,Z2614,Z3566⟩,⟨Z895,Z1759,Z2781,Z3775⟩,⟨Z1108,Z2033,(R u57 Z2926 57),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4056,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u28 Z1411 28),(R Z2404 u43 43),Z3325⟩,⟨⟨(R u7 Z707 7),(R Z4137 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1583,Z2650,Z3613⟩,⟨Z947,Z1844,Z2805,Z3820⟩,⟨(R u7 Z1145 7),Z2126,(R u122 Z3089 122),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3986,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1198,(R u107 Z2250 107),(R Z3208 u125 125)⟩,⟨⟨Z450,Z4078,Z450,Z450⟩,Z1506,Z2470,Z3436⟩,⟨⟨Z799,Z4164,Z799,Z799⟩,(R Z1653 u92 92),Z2690,Z3666⟩,⟨(R Z1017 u92 92),(R u37 Z1906 37),Z2857,Z3877⟩⟩,⟨⟨⟨Z164,Z4005,Z164,Z164⟩,Z1221,Z2329,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u28 Z560 28),Z4104,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1529,Z2560,Z3517⟩,⟨Z875,Z1727,Z2760,Z3750⟩,⟨(R Z1070 u69 69),(R u37 (R u7 Z1973 7) 37),Z2907,Z3921⟩⟩,⟨⟨⟨Z290,Z4024,Z290,Z290⟩,(R u28 Z1291 28),Z2368,Z3308⟩,⟨⟨Z657,Z4124,Z657,Z657⟩,Z1555,Z2618,Z3583⟩,⟨Z903,(R Z1787 u43 43),Z2790,Z3782⟩,⟨Z1120,Z2055,(R u122 (R u121 Z2973 121) 122),(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4061,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1468,(R u107 Z2420 107),Z3335⟩,⟨⟨(R u7 Z720 7),Z4148,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u91 Z1590 91),Z2659,Z3620⟩,⟨(R u91 Z958 91),Z1867,Z2811,Z3827⟩,⟨(R u71 Z1161 71),(R Z2140 u58 58),(R (R Z3103 u92 92) u123 123),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3974,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1171 71),(R Z2165 u105 105),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z366 71),Z4066,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1473,Z2442,Z3351⟩,⟨⟨Z764,Z4153,Z764,Z764⟩,(R u28 Z1607 28),Z2678,Z3647⟩,⟨(R u28 Z975 28),(R u101 Z1889 101),Z2829,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1205,(R u107 Z2257 107),(R Z3234 u64 64)⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,Z1512,Z2485,Z3449⟩,⟨(R u1 Z814 1),(R Z1658 u92 92),Z2696,Z3694⟩,⟨(R Z1022 u92 92),(R u37 Z1913 37),Z2882,Z3882⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4012,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1226,Z2340,Z3296⟩,⟨⟨Z602,Z4110,Z602,Z602⟩,Z1537,(R Z2566 u58 58),Z3530⟩,⟨Z882,Z1735,Z2767,Z3757⟩,⟨Z1079,(R u101 (R u71 Z2000 71) 101),(R u57 Z2919 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4030,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u122 Z1333 122),Z2380,Z3316⟩,⟨⟨Z679,Z4129,Z679,Z679⟩,Z1568,(R (R Z2641 u113 113) u123 123),Z3596⟩,⟨Z913,Z1822,Z2797,Z3789⟩,⟨Z1127,(R u57 Z2070 57),(R u122 (R u121 Z2978 121) 122),(R Z3954 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,Z1177,(R u107 (R u75 Z2214 75) 107),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4070,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1497 u125 125),(R Z2458 u64 64),Z3382⟩,⟨⟨Z772,Z4157,Z772,Z772⟩,(R u28 Z1623 28),Z2682,Z3654⟩,⟨Z993,(R u101 Z1895 101),Z2837,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3996 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1210,(R u37 Z2278 37),Z3245⟩,⟨⟨Z460,(R Z4097 u60 60),Z460,Z460⟩,Z1517,(R u57 Z2493 57),Z3477⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1678 1) 37),(R u101 Z2736 101),Z3707⟩,⟨Z1032,(R u101 Z1937 101),Z2887,Z3886⟩⟩,⟨⟨⟨Z267,Z4016,Z267,Z267⟩,(R u57 Z1242 57),Z2344,Z3300⟩,⟨⟨Z615,Z4114,Z615,Z615⟩,Z1541,Z2600,Z3546⟩,⟨Z891,Z1754,Z2772,Z3762⟩,⟨Z1102,Z2028,(R u57 Z2923 57),(R Z3940 u76 76)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4050,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u28 Z1405 28),Z2386,Z3321⟩,⟨⟨Z701,Z4134,Z701,Z701⟩,(R Z1579 u27 27),(R (R Z2646 u113 113) u123 123),Z3610⟩,⟨Z924,Z1840,Z2801,Z3806⟩,⟨(R u7 Z1137 7),Z2119,(R u122 (R u121 Z2982 121) 122),(R Z3958 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1194,Z2236,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z443,Z4075,Z443,Z443⟩,Z1501,Z2464,Z3388⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,Z1641,Z2687,Z3661⟩,⟨Z1002,(R u101 Z1901 101),Z2853,Z3874⟩⟩,⟨⟨⟨Z159,Z4001,Z159,Z159⟩,Z1217,Z2299,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4101,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,Z1521,Z2541,Z3501⟩,⟨Z869,Z1723,Z2754,Z3713⟩,⟨Z1054,Z1957,Z2894,Z3903⟩⟩,⟨⟨⟨Z285,Z4021,Z285,Z285⟩,(R u57 Z1254 57),Z2349,Z3305⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4120,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1551,Z2615,Z3568⟩,⟨Z897,Z1762,Z2783,Z3776⟩,⟨Z1109,Z2034,(R u57 Z2927 57),(R Z3945 u76 76)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4058,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R u28 (R Z1416 u27 27) 28) u60 60),(R Z2408 u43 43),Z3327⟩,⟨⟨(R u7 Z713 7),Z4138,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u91 Z1584 91),Z2651,Z3615⟩,⟨(R u91 Z948 91),Z1850,Z2806,Z3823⟩,⟨(R u7 Z1146 7),Z2132,(R u122 Z3090 122),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3987,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1200,(R u107 Z2251 107),Z3211⟩,⟨⟨Z451,Z4079,Z451,Z451⟩,Z1507,Z2473,Z3437⟩,⟨⟨Z800,(R Z4165 u60 60),Z800,Z800⟩,(R Z1654 u92 92),Z2691,Z3668⟩,⟨(R Z1018 u92 92),(R u37 Z1907 37),Z2858,Z3878⟩⟩,⟨⟨⟨Z179,Z4007,Z179,Z179⟩,Z1222,Z2330,Z3291⟩,⟨⟨(R u28 Z563 28),Z4105,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1530,(R Z2562 u58 58),Z3519⟩,⟨Z877,Z1728,Z2762,Z3752⟩,⟨(R Z1072 u69 69),(R u37 (R u7 Z1974 7) 37),Z2908,Z3925⟩⟩,⟨⟨⟨Z293,Z4025,Z293,Z293⟩,(R u28 Z1299 28),Z2370,Z3309⟩,⟨⟨Z673,Z4125,Z673,Z673⟩,Z1556,Z2620,Z3585⟩,⟨Z904,(R Z1791 u43 43),Z2792,Z3783⟩,⟨Z1123,Z2056,(R u122 (R u121 Z2974 121) 122),(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4062 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1469,(R Z2432 u79 79),Z3336⟩,⟨⟨(R u7 Z725 7),Z4149,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u91 Z1592 91),Z2660,Z3635⟩,⟨(R u91 Z961 91),Z1868,Z2813,Z3828⟩,⟨(R u71 Z1163 71),(R Z2141 u58 58),(R u57 Z3106 57),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1172 71),(R u107 Z2201 107),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z367 71),Z4067,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1487,Z2444,Z3372⟩,⟨⟨Z765,Z4154,Z765,Z765⟩,(R u28 Z1611 28),Z2679,Z3651⟩,⟨Z977,(R u101 Z1890 101),Z2832,Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3993,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1207,Z2260,(R Z3235 u64 64)⟩,⟨⟨Z456,Z4094,Z456,Z456⟩,Z1513,Z2486,Z3454⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1666 1) 37),Z2699,Z3696⟩,⟨Z1023,(R u101 Z1933 101),(R Z2884 u64 64),Z3883⟩⟩,⟨⟨⟨Z247,Z4013,Z247,Z247⟩,Z1227,Z2341,Z3297⟩,⟨⟨Z605,(R Z4111 u60 60),Z605,Z605⟩,Z1538,(R Z2567 u58 58),Z3531⟩,⟨Z883,Z1749,Z2768,Z3758⟩,⟨Z1086,Z2011,(R u57 Z2920 57),Z3935⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z4031 u60 60),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R (R Z1335 u89 89) u92 92),Z2381,Z3317⟩,⟨⟨Z680,Z4130,Z680,Z680⟩,Z1569,(R (R Z2642 u113 113) u123 123),Z3604⟩,⟨Z914,Z1825,Z2798,Z3791⟩,⟨Z1128,(R u57 Z2074 57),(R u122 (R u121 Z2979 121) 122),(R Z3955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3979,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1182,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z386,Z4072,Z386,Z386⟩,(R (R Z1498 u89 89) u125 125),(R Z2459 u64 64),Z3384⟩,⟨⟨Z773,Z4158,Z773,Z773⟩,(R Z1630 u64 64),Z2683,Z3656⟩,⟨Z997,(R u101 Z1896 101),Z2839,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3997,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1212,(R u37 Z2281 37),Z3246⟩,⟨⟨Z483,(R Z4098 u60 60),Z483,Z483⟩,Z1518,(R u57 Z2497 57),Z3486⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3708⟩,⟨(R Z1046 u5 5),(R u101 Z1939 101),Z2888,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4018,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1244 57),Z2345,Z3301⟩,⟨⟨(R Z621 u5 5),Z4115,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1542,Z2611,Z3551⟩,⟨Z892,Z1756,Z2773,Z3763⟩,⟨Z1103,Z2029,(R u57 Z2924 57),(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4053,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u28 Z1406 28),Z2392,Z3322⟩,⟨⟨Z702,Z4135,Z702,Z702⟩,(R u91 Z1580 91),Z2647,Z3611⟩,⟨(R Z938 u27 27),Z1842,Z2802,Z3816⟩,⟨(R u7 Z1139 7),Z2121,(R u122 Z2998 122),(R Z3959 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z61,Z3984,Z61,Z61⟩,Z1195,Z2238,(R u122 Z3195 122)⟩,⟨⟨Z444,(R Z4076 u60 60),Z444,Z444⟩,Z1504,Z2468,Z3390⟩,⟨⟨Z778,(R Z4162 u60 60),Z778,Z778⟩,Z1642,Z2688,Z3663⟩,⟨Z1003,(R u101 (R Z1904 u69 69) 101),Z2855,Z3875⟩⟩,⟨⟨⟨Z161,Z4002,Z161,Z161⟩,Z1219,(R u101 Z2317 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4102,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,Z1527,Z2548,Z3509⟩,⟨Z871,Z1724,Z2755,Z3715⟩,⟨Z1056,(R u37 (R u7 Z1962 7) 37),Z2896,Z3909⟩⟩,⟨⟨⟨Z287,Z4022,Z287,Z287⟩,Z1288,Z2359,Z3306⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4121,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1552,Z2616,Z3569⟩,⟨Z901,Z1763,Z2786,Z3778⟩,⟨Z1111,Z2050,(R u57 Z2928 57),(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4059,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R u28 (R Z1419 u27 27) 28) u60 60),(R u107 Z2409 107),Z3328⟩,⟨⟨(R u7 Z714 7),Z4139,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u91 Z1586 91),Z2653,Z3616⟩,⟨(R u91 Z952 91),Z1865,Z2807,Z3825⟩,⟨(R u7 Z1149 7),Z2135,(R u122 Z3092 122),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3988,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1201,(R u107 Z2252 107),Z3231⟩,⟨⟨Z452,Z4084,Z452,Z452⟩,Z1508,Z2479,Z3439⟩,⟨⟨Z804,(R Z4166 u60 60),Z804,Z804⟩,(R Z1655 u92 92),Z2692,Z3670⟩,⟨Z1019,(R u37 Z1909 37),Z2859,Z3879⟩⟩,⟨⟨⟨Z180,Z4008,Z180,Z180⟩,Z1223,Z2332,Z3292⟩,⟨⟨(R u28 Z565 28),Z4107,(R u28 Z565 28),(R u28 Z565 28)⟩,Z1531,(R Z2563 u58 58),Z3521⟩,⟨Z879,Z1729,Z2764,Z3753⟩,⟨(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),Z2909,Z3927⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4027,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 Z1300 28),Z2371,Z3310⟩,⟨⟨Z675,(R Z4126 u60 60),Z675,Z675⟩,Z1557,Z2626,Z3589⟩,⟨Z905,(R u107 Z1799 107),Z2793,Z3784⟩,⟨Z1124,Z2057,(R u122 (R u121 Z2975 121) 122),(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4063,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1470,Z2435,Z3337⟩,⟨⟨Z758,(R Z4150 u60 60),Z758,Z758⟩,(R u91 Z1597 91),Z2663,Z3641⟩,⟨(R Z966 u67 67),Z1869,Z2815,Z3829⟩,⟨(R u71 Z1165 71),(R Z2142 u58 58),(R u57 Z3110 57),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3976,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1174 71),(R u107 (R u75 Z2203 75) 107),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z368 71),Z4068,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1495 u89 89) u125 125),Z2453,Z3375⟩,⟨⟨Z770,(R Z4155 u60 60),Z770,Z770⟩,(R u28 Z1612 28),Z2680,Z3652⟩,⟨(R u28 Z987 28),(R u101 Z1891 101),Z2833,Z3841⟩⟩,⟨⟨⟨Z87,Z3994,Z87,Z87⟩,Z1208,Z2266,(R Z3236 u64 64)⟩,⟨⟨Z458,Z4095,Z458,Z458⟩,Z1515,Z2487,Z3456⟩,⟨Z833,(R u37 (R u1 Z1672 1) 37),Z2722,Z3701⟩,⟨Z1025,(R u101 Z1934 101),(R Z2885 u64 64),Z3884⟩⟩,⟨⟨⟨Z261,(R Z4014 u60 60),Z261,Z261⟩,Z1228,Z2342,Z3298⟩,⟨⟨Z609,Z4112,Z609,Z609⟩,Z1539,(R Z2590 u113 113),Z3534⟩,⟨Z884,Z1751,Z2770,Z3759⟩,⟨Z1098,Z2022,(R u57 Z2921 57),Z3937⟩⟩,⟨⟨⟨Z334,Z4032,Z334,Z334⟩,(R u91 (R u75 Z1384 75) 91),Z2382,Z3318⟩,⟨⟨Z682,Z4131,Z682,Z682⟩,(R Z1574 u27 27),(R (R Z2644 u113 113) u123 123),Z3606⟩,⟨Z915,Z1831,Z2799,Z3792⟩,⟨(R u7 Z1132 7),(R Z2086 u43 43),(R u122 (R u121 Z2980 121) 122),(R Z3956 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3980,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1183,Z2223,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z440,Z4073,Z440,Z440⟩,(R (R Z1499 u89 89) u125 125),(R Z2460 u64 64),Z3385⟩,⟨⟨Z774,(R Z4159 u60 60),Z774,Z774⟩,Z1635,Z2684,Z3658⟩,⟨Z999,(R u101 Z1898 101),Z2841,Z3868⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,Z1213,(R u37 Z2291 37),Z3247⟩,⟨⟨Z484,Z4099,Z484,Z484⟩,Z1519,(R u57 Z2499 57),Z3495⟩,⟨Z864,(R u101 (R u65 Z1698 65) 101),(R (R Z2748 u113 113) u125 125),Z3710⟩,⟨(R Z1049 u5 5),(R u101 Z1940 101),Z2890,Z3897⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4019,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1245 57),Z2346,Z3303⟩,⟨⟨(R Z625 u5 5),Z4118,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1543,Z2613,Z3563⟩,⟨Z894,Z1758,Z2776,Z3764⟩,⟨Z1107,Z2031,(R u57 Z2925 57),(R Z3942 u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4055,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u28 Z1408 28),Z2398,Z3324⟩,⟨⟨Z704,Z4136,Z704,Z704⟩,Z1581,Z2648,Z3612⟩,⟨(R u91 Z945 91),Z1843,Z2804,Z3818⟩,⟨(R u7 Z1143 7),Z2124,(R u57 Z3010 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3985,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1197,Z2241,Z3198⟩,⟨⟨Z447,Z4077,Z447,Z447⟩,Z1505,Z2469,Z3433⟩,⟨⟨Z798,Z4163,Z798,Z798⟩,Z1648,Z2689,Z3665⟩,⟨Z1006,Z1905,Z2856,Z3876⟩⟩,⟨⟨⟨Z162,Z4004,Z162,Z162⟩,Z1220,(R (R Z2325 u105 105) u125 125),(R Z3262 u123 123)⟩,⟨⟨(R u28 Z558 28),Z4103,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1528,Z2557,Z3515⟩,⟨Z873,Z1726,Z2758,Z3733⟩,⟨Z1058,(R u37 (R u7 Z1971 7) 37),Z2906,Z3915⟩⟩,⟨⟨⟨Z289,Z4023,Z289,Z289⟩,(R u28 Z1289 28),Z2361,Z3307⟩,⟨⟨Z652,Z4123,Z652,Z652⟩,Z1553,Z2617,Z3570⟩,⟨Z902,Z1765,Z2788,Z3780⟩,⟨Z1117,Z2054,(R (R u57 Z2929 57) u58 58),(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4060,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1447,(R u107 Z2414 107),Z3333⟩,⟨⟨(R u7 Z719 7),Z4147,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1588,Z2654,Z3619⟩,⟨(R u91 Z954 91),Z1866,Z2808,Z3826⟩,⟨(R u71 Z1158 71),(R Z2138 u58 58),Z3095,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3989,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1203,(R u107 Z2254 107),(R Z3232 u64 64)⟩,⟨⟨Z453,Z4089,Z453,Z453⟩,Z1509,Z2483,Z3445⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4167,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,Z1656,Z2693,Z3689⟩,⟨(R Z1020 u92 92),(R u37 Z1911 37),(R Z2880 u64 64),Z3880⟩⟩,⟨⟨⟨Z183,Z4010,Z183,Z183⟩,Z1224,Z2335,Z3294⟩,⟨⟨(R Z568 u11 11),Z4108,(R Z568 u11 11),(R Z568 u11 11)⟩,Z1532,Z2564,Z3524⟩,⟨Z880,Z1732,Z2765,Z3754⟩,⟨Z1076,(R u101 (R u71 Z1997 71) 101),Z2910,Z3929⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4028,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u28 Z1302 28),Z2376,Z3311⟩,⟨⟨Z676,(R Z4127 u60 60),Z676,Z676⟩,Z1562,Z2627,Z3591⟩,⟨Z906,(R Z1814 u67 67),Z2794,Z3786⟩,⟨Z1125,Z2059,(R u122 (R u121 Z2976 121) 122),(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4064,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1471,Z2437,Z3338⟩,⟨⟨Z759,Z4151,Z759,Z759⟩,(R Z1603 u79 79),Z2666,Z3644⟩,⟨Z970,Z1870,Z2817,Z3830⟩,⟨(R u71 Z1167 71),(R Z2143 u58 58),(R u57 Z3111 57),Z3971⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439668 ok2439668)
