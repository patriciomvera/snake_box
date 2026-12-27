import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 2080894) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 120960574849172) (lf 140754468831452)) (node (lf 46732801155093) (lf 106114751733905) (lf 123710025162911) (lf 3309873)) (node (lf 121506572181645) (lf 68723570860085) (lf 7047258185) (lf 3375485)) (node (lf 125905692598437) (lf 1153027620231119024) (lf 140203773485231) (lf 1409068))) (node (node (node (lf 1188989885655154697) (lf 123159664394326) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 1062944631225090188) (lf 712777) (lf 141304359002353)) (node (lf 1237015) (lf 11363464594523139899412) (lf 123710025113761) (lf 3277119)) (node (lf 12819112095) (lf 35738356244527) (lf 132506789159081) (lf 100065759117336)) (node (lf 1324114369164197927) (lf 14362935495) (lf 132507192107241) (lf 117659824472116))) (node (node (node (lf 112710479093893) (lf 138553901154406) (lf 112710479093893) (lf 112710479093893)) (lf 12819226795) (lf 1810525) (lf 3416479)) (node (lf 2214797333) (lf 101167352037526) (lf 195720049893412) (lf 3514795)) (node (lf 106113677910173) (lf 106115691405471) (lf 139104396091627) (lf 100066027552796)) (node (lf 26940786663461) (lf 1794253) (lf 974899) (lf 131953610063926))) (node (node (lf 5436219409) (lf 62126769446953) (lf 139103053717709) (lf 3178785)) (node (lf 120407194837147) (lf 1531963) (lf 130857454854342) (lf 3441009)) (node (lf 11476967587) (lf 9371810785588483047582) (lf 9298226494919463764140) (lf 102265856147496)) (node (lf 6789194545579406164104) (lf 132505178579145) (lf 8523800631) (lf 116561118134336)))) (node (node (node (node (lf 10000343173) (lf 125357748158536) (lf 10000343173) (lf 10000343173)) (lf 59926672416811) (lf 14899929286) (lf 14093884496544902529086)) (node (lf 117108257235091) (lf 7084346957107568115856) (lf 1144036915530088606) (lf 3473717)) (node (lf 990879889489035404) (lf 35738221977645) (lf 7584161833) (lf 3473789)) (node (lf 99517413499013) (lf 1153027619828400288) (lf 1144046262788341934) (lf 123156845821996))) (node (node (node (lf 110511187370117) (lf 138552827412566) (lf 110511187370117) (lf 110511187370117)) (lf 3288719399) (lf 6510256153) (lf 141304358904001)) (node (lf 118207768879251) (lf 11437260579116744491030) (lf 141302345474209) (lf 3440961)) (node (lf 14966579355) (lf 35738356211743) (lf 16040960235) (lf 109961363914776)) (node (lf 100617059377319) (lf 1477237857751474184) (lf 141303419363505) (lf 131953475846196))) (node (node (node (lf 918828892453707908) (lf 139654889193596) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 123709890978005) (lf 3547567)) (node (lf 101715631349911) (lf 101717107974313) (lf 15906676933) (lf 3457381)) (node (lf 123708011454623) (lf 140200686117047) (lf 139104127639725) (lf 109961632350236)) (node (lf 10920940892388331929608) (lf 14027432133) (lf 2072789) (lf 1523770))) (node (node (lf 11879456905) (lf 97318524526761) (lf 9298167940976811344076) (lf 3309861)) (node (lf 102815008776339) (lf 104466155389082) (lf 130857387475110) (lf 3391859)) (node (lf 29140078370853) (lf 11806208975238779502624) (lf 62129856897071) (lf 116559507521576)) (node (lf 8560118009301034123400) (lf 132506252353737) (lf 8523849851) (lf 126456722931776)))) (node (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (lf 95119232770189) (lf 122060220711062) (lf 141304358887615)) (node (lf 117108525703317) (lf 3691421747) (lf 6510338081) (lf 3408183)) (node (lf 4228128799) (lf 68723839311917) (lf 128108608659657) (lf 3408255)) (node (lf 8412526040113556504708) (lf 125908377215173) (lf 62129856946225) (lf 138550008840236))) (node (node (node (lf 110512261243017) (lf 131956428636256) (lf 110512261243017) (lf 110512261243017)) (lf 7449468971) (lf 794697) (lf 141304224555201)) (node (lf 100615985488019) (lf 11437512784544503480342) (lf 9445746397716005126304) (lf 3490121)) (node (lf 1318945) (lf 34638576148527) (lf 1941613) (lf 125354526933016)) (node (lf 127005338427555) (lf 114912455598217) (lf 132507057660081) (lf 105565330604086))) (node (node (lf 1433745) (lf 62125695688749) (lf 121510733455517) (lf 3244303)) (node (lf 720660063086346376) (lf 101717107875993) (lf 61029942616103) (lf 3457383)) (node (lf 106113677893777) (lf 105015911309471) (lf 139104396091565) (lf 125354795368476)) (node (lf 128104447402149) (lf 15906480325) (lf 1745077) (lf 123157785346106))) (node (node (lf 14027202705) (lf 132503030849705) (lf 9298167940976408625308) (lf 3326247)) (node (lf 1286173) (lf 12550750362) (lf 57731273498665) (lf 3408249)) (node (lf 1315106069726691365) (lf 1441187619047604256) (lf 132507192090855) (lf 126455112319016)) (node (lf 102816082665643) (lf 1080987069898653896) (lf 68727732019293) (lf 1638472)))) (node (node (node (node (lf 7231862348606289805445) (lf 126458065109076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 792728653582860428) (lf 712789) (lf 140754603065534)) (node (lf 99516339626117) (lf 33538661720085) (lf 53332555735073) (lf 3359035)) (node (lf 6375596055) (lf 68723570810909) (lf 128108608430249) (lf 85772107743256)) (node (lf 56628540153895) (lf 1026932878649892996) (lf 13577312605488510992432) (lf 105565196386356))) (node (node (node (lf 86321394720901) (lf 131956697071716) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 14967087323) (lf 1157564759124213952)) (node (lf 963870386419851410) (lf 105015642742935) (lf 59930430971941) (lf 3227993)) (node (lf 53330676293661) (lf 69823216705567) (lf 68726792429613) (lf 139648178307096)) (node (lf 1035923583082487970) (lf 8560226109437932765320) (lf 9445818464107209818288) (lf 117659958689846))) (node (node (lf 2214731785) (lf 62125695672361) (lf 123709890928797) (lf 3162391)) (node (lf 828750302635262088) (lf 106115288604825) (lf 13208400242012188368934) (lf 3309935)) (node (lf 123705863905425) (lf 140200551833775) (lf 139104127393965) (lf 139648446742556)) (node (lf 128105521160359) (lf 15906480269) (lf 974935) (lf 138550948364346))) (node (node (lf 10403111059) (lf 132503030833321) (lf 123710025195735) (lf 3522857)) (node (lf 88521223397517) (lf 35738222026781) (lf 7047274537) (lf 3506553)) (node (lf 99517413499043) (lf 141300197744825) (lf 132507192058031) (lf 98967589650476)) (node (lf 129205167038635) (lf 1744981) (lf 1711436586065559612) (lf 1867876))))) (node (node (node (node (node (lf 1335429) (lf 116561655005256) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 1761367) (lf 2089087)) (node (lf 46732801187861) (lf 132504104607913) (lf 140202833862815) (lf 3375413)) (node (lf 720662262378037388) (lf 33539064438813) (lf 7047258153) (lf 3391869)) (node (lf 99517145063557) (lf 1153027620231119008) (lf 140203773452463) (lf 109962706092076))) (node (node (node (lf 84122371432581) (lf 125358687682646) (lf 84122371432581) (lf 84122371432581)) (lf 1062946280693858444) (lf 712729) (lf 141304359002337)) (node (lf 1252047977422454807) (lf 1387141674136010772) (lf 141302345490593) (lf 3350935)) (node (lf 14966595743) (lf 35738356244511) (lf 1080992019110461640) (lf 102264782405656)) (node (lf 96218610196643) (lf 15436677319) (lf 141303419363565) (lf 123157382692916))) (node (node (node (lf 112711552966797) (lf 139653412798566) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 68725987057749) (lf 3449251)) (node (lf 84122774184073) (lf 855785096552431766) (lf 195720318328868) (lf 3375461)) (node (lf 123705863954589) (lf 140200686117051) (lf 132507057873069) (lf 102265050841116)) (node (lf 10920688686960707141640) (lf 1925325) (lf 1007667) (lf 138550679928886))) (node (node (lf 9731940489) (lf 62126769446929) (lf 121510330736797) (lf 3277089)) (node (lf 102814874558611) (lf 94905178124558541550665770) (lf 130857454854310) (lf 3457393)) (node (lf 11476983971) (lf 9371806279240076607646) (lf 9298240007367613317292) (lf 105564391079976)) (node (lf 8560118009301034123428) (lf 132506252353741) (lf 7986798647) (lf 117660629778496)))) (node (node (node (node (lf 11074084997) (lf 126457259802696) (lf 11074084997) (lf 11074084997)) (lf 59926403964965) (lf 122060220711062) (lf 14093884496544902398014)) (node (lf 99516339626131) (lf 8855234388183685070992) (lf 1843297) (lf 3506485)) (node (lf 1302559) (lf 35738221977629) (lf 62129453998121) (lf 3539325)) (node (lf 125905692565637) (lf 117111747322053) (lf 1144045712696983726) (lf 125355869110316))) (node (node (node (lf 92919001391241) (lf 139652339056726) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 696393) (lf 141304358772929)) (node (lf 100615985504407) (lf 11437512784544503578662) (lf 1153045214564942032) (lf 3473729)) (node (lf 12819095703) (lf 69823350956087) (lf 15906726059) (lf 116558433779736)) (node (lf 127005338443943) (lf 128107132035271) (lf 132507191877809) (lf 138550545711156))) (node (node (lf 385055) (lf 8781505959783715651750) (lf 139103322218715) (lf 3383707)) (node (lf 101715094462601) (lf 101717107974297) (lf 130307497435301) (lf 3539301)) (node (lf 88521223381137) (lf 140200686117039) (lf 132507057823949) (lf 116558702215196)) (node (lf 10920940892388331913224) (lf 14832771277) (lf 2072757) (lf 109963645616186))) (node (node (lf 14026940553) (lf 106114751783085) (lf 8265136760400524181660) (lf 3211559)) (node (lf 120407194820755) (lf 12752216234) (lf 1908841) (lf 3424627)) (node (lf 55528357437477) (lf 1441187619047702576) (lf 69826572574767) (lf 117659019165736)) (node (lf 8560118009301034107016) (lf 123709085524113) (lf 8389615675) (lf 131954281152576)))) (node (node (node (node (lf 11074183301) (lf 117661971955796) (lf 11074183301) (lf 11074183301)) (lf 130303739125901) (lf 122060220711062) (lf 141304358756543)) (node (lf 99516071190661) (lf 3959857203) (lf 53332689952801) (lf 3424567)) (node (lf 6375612447) (lf 68723839311901) (lf 128108608659625) (lf 3441023)) (node (lf 8412526040113757855876) (lf 117111478853765) (lf 62129856913457) (lf 139649520484396))) (node (node (node (lf 756688309946753156) (lf 138553498501216) (lf 756688309946753156) (lf 756688309946753156)) (lf 4228243495) (lf 794649) (lf 141303419248833)) (node (lf 118209782145171) (lf 105015777091751) (lf 1153045214564843680) (lf 3178833)) (node (lf 35736342749213) (lf 34638576148511) (lf 68727060930661) (lf 126454038577176)) (node (lf 127005875298467) (lf 128107132035209) (lf 9445818464107210014928) (lf 1490998))) (node (node (lf 1433759) (lf 35737416622121) (lf 139103053766813) (lf 3260687)) (node (lf 828750302635278484) (lf 106115288703145) (lf 1612353545167503463) (lf 3195245)) (node (lf 123705863938193) (lf 140200551866551) (lf 132507057627309) (lf 126454307012636)) (node (lf 101716705222823) (lf 13758931085) (lf 138553767657652) (lf 125356808634426))) (node (node (lf 7674638256168252833928) (lf 132504104607919) (lf 1826911) (lf 3375401)) (node (lf 51129237069845) (lf 104466155389082) (lf 7584161895) (lf 3424633)) (node (lf 95119098552483) (lf 1441187618913386528) (lf 140203907735787) (lf 131952670539816)) (node (lf 129204361732267) (lf 1008921229187940496) (lf 68727732019261) (lf 1736788)))) (node (node (node (node (lf 1122313) (lf 131955623329876) (lf 1122313) (lf 1122313)) (lf 1062946280693907620) (lf 5839167513) (lf 140754602934462)) (node (lf 117108525670533) (lf 1387141674136125476) (lf 123710025212113) (lf 3391803)) (node (lf 6375858207) (lf 68723570745373) (lf 132506789388489) (lf 92369177608216)) (node (lf 56628540203047) (lf 1026937276696404100) (lf 13577312605488510795824) (lf 1474612))) (node (node (node (lf 95117487743109) (lf 138553766936676) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 14832853147) (lf 1157563658807279808)) (node (lf 1253401) (lf 855785096552431766) (lf 195720318353509) (lf 3293535)) (node (lf 53330676293657) (lf 96114251522628260181950494) (lf 1639378441600868396) (lf 92369446043676)) (node (lf 1035927981531660455) (lf 1044945627757707400) (lf 9445818464106941382832) (lf 123157516910646))) (node (node (lf 3288473609) (lf 35737416605713) (lf 139103322218701) (lf 3227927)) (node (lf 1269787) (lf 864792845495992488) (lf 1612353545167495206) (lf 3342703)) (node (lf 123708011454617) (lf 140200551833759) (lf 9298240007368016167116) (lf 94569274638376)) (node (lf 128104984289445) (lf 8707854109071898083468) (lf 974903) (lf 139650460008506))) (node (node (lf 84672462880915) (lf 106114751766673) (lf 140202833862875) (lf 3178801)) (node (lf 121506572230805) (lf 68723839311931) (lf 7584161893) (lf 3539321)) (node (lf 125905692565667) (lf 141300197744817) (lf 140203907735727) (lf 100067101294636)) (node (lf 102816082649251) (lf 6241820693) (lf 14020088513050138345532) (lf 1884262))))) (node (node (node (node (node (lf 1335443) (lf 117661166649416) (lf 1335443) (lf 1335443)) (lf 1053944579064422562) (lf 6376054807) (lf 69827243663455)) (node (lf 86321931657363) (lf 132503030800529) (lf 140202699612375) (lf 3391797)) (node (lf 990879889489084564) (lf 68723570860077) (lf 57731139051561) (lf 3416479)) (node (lf 125906229469349) (lf 1153027620231053472) (lf 1144046262788374758) (lf 116559775957036))) (node (node (node (lf 92918464454789) (lf 126458199326806) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 6510256201) (lf 141304359002305)) (node (lf 87421443301523) (lf 101167217803412) (lf 141302345474257) (lf 3375425)) (node (lf 10671579287) (lf 69823350956091) (lf 1049465172316979368) (lf 105563317338136)) (node (lf 100616656707747) (lf 15436792007) (lf 132507192107217) (lf 125356405981236))) (node (node (node (lf 918820095555379332) (lf 138554572243056) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226791) (lf 68725987057693) (lf 3482023)) (node (lf 101715094462613) (lf 104465886920854) (lf 1603340847951945764) (lf 3391845)) (node (lf 106113677910169) (lf 106115691372719) (lf 139104127639781) (lf 105563585773596)) (node (lf 10920940892388331929636) (lf 1925339) (lf 203417839386674) (lf 139650191573046))) (node (node (lf 14026940557) (lf 91882494582086001678942224) (lf 139103053717661) (lf 3293473)) (node (lf 120407060603027) (lf 94905178124558541550665754) (lf 1071984270166769830) (lf 3482023)) (node (lf 93469629776035) (lf 1581121) (lf 1957999) (lf 1376296)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 974953) (lf 123158187999296)))) (node (node (node (node (lf 13221568645) (lf 131954818023496) (lf 13221568645) (lf 13221568645)) (lf 59927477723173) (lf 14899929238) (lf 14093884496544365527102)) (node (lf 86321931657349) (lf 8855301943827497320592) (lf 6510338141) (lf 3522869)) (node (lf 2214846491) (lf 68723839311925) (lf 7047028777) (lf 3359103)) (node (lf 8412526040113757855906) (lf 125907840344261) (lf 1974385) (lf 126455380754476))) (node (node (node (lf 110511187435657) (lf 125359358771296) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 5704851481) (lf 141304224686305)) (node (lf 118208171548823) (lf 11437512784544503578646) (lf 1013431976714698912) (lf 3522881)) (node (lf 14966841503) (lf 69823350956079) (lf 16040943787) (lf 117657945423896)) (node (lf 127005875314855) (lf 114912455614601) (lf 132507057856689) (lf 139650057355316))) (node (node (lf 148437157003280) (lf 1450033) (lf 123709890977949) (lf 3227913)) (node (lf 101715094446217) (lf 106115288719529) (lf 1062977070777794724) (lf 3359079)) (node (lf 106113677893785) (lf 140200686117023) (lf 132507057823917) (lf 117658213859356)) (node (lf 97318121824421) (lf 15906513101) (lf 1876181) (lf 116560715481146))) (node (node (lf 11879587985) (lf 132503030849709) (lf 9298167940976811344028) (lf 3227943)) (node (lf 981871590655615122) (lf 12752216218) (lf 62129454243941) (lf 3252619)) (node (lf 55528894308389) (lf 1441187619047702560) (lf 69826438291503) (lf 123156577386536)) (node (lf 1400875) (lf 132505178546321) (lf 8523833403) (lf 138551351017536)))) (node (node (node (node (lf 13221666949) (lf 123159530176596) (lf 13221666949) (lf 13221666949)) (lf 130304007577765) (lf 6510272597) (lf 140203773386943)) (node (lf 117108257235077) (lf 3959873587) (lf 6510321745) (lf 3473719)) (node (lf 6375596059) (lf 33538661785629) (lf 132506789404873) (lf 3473791)) (node (lf 1368103) (lf 125907571875973) (lf 62129722695729) (lf 100067638165556))) (node (node (node (lf 900812294115631236) (lf 139653010145376) (lf 900812294115631236) (lf 900812294115631236)) (lf 7449468967) (lf 598041) (lf 1157564759124345056)) (node (lf 118209782210711) (lf 105015777091735) (lf 1153045214430625952) (lf 3424597)) (node (lf 35736342732825) (lf 69823216705591) (lf 62129722662957) (lf 131951596797976)) (node (lf 127005875364007) (lf 1044949476249747652) (lf 9445818464107210014896) (lf 109963377180726))) (node (node (lf 11678236816) (lf 62126769446959) (lf 123709890928845) (lf 3293455)) (node (lf 828746454143238280) (lf 106115288703129) (lf 13208400242012188368934) (lf 3309933)) (node (lf 123708011454621) (lf 140200551866543) (lf 139104127590605) (lf 131951865233436)) (node (lf 97318121824393) (lf 15906611405) (lf 1040503) (lf 126456320278586))) (node (node (lf 10134659219) (lf 106114751766697) (lf 69825498701911) (lf 3408169)) (node (lf 51129505521685) (lf 35738222026805) (lf 62129454243881) (lf 3449251)) (node (lf 99517145063587) (lf 106115691389105) (lf 132507192090799) (lf 138549740404776)) (node (lf 102815948431523) (lf 1080978823225868432) (lf 1711436586065690716) (lf 1753174)))) (node (node (node (node (lf 22541666230281) (lf 138552693194836) (lf 22541666230281) (lf 22541666230281)) (lf 8707655931444491223180) (lf 6510272585) (lf 1153061708313116862)) (node (lf 7822230218758660702340) (lf 1387141674136125460) (lf 141302345490653) (lf 3522875)) (node (lf 10805829787) (lf 95509714816837451367415836) (lf 132506789388457) (lf 94568200896536)) (node (lf 1324087980348211239) (lf 1026937276964839556) (lf 13577312605488242360368) (lf 109963242962996))) (node (node (node (lf 95118293082253) (lf 139653278580836) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 14967070875) (lf 3318163)) (node (lf 18143619768329) (lf 104465954168998) (lf 1603340847951945764) (lf 3318163)) (node (lf 87046200935750735069642768) (lf 106115691405495) (lf 1639378441399468076) (lf 94568469331996)) (node (lf 1035927981531652258) (lf 1044949476249747592) (lf 9445818463007429755056) (lf 125356540198966))) (node (node (lf 3288604689) (lf 62126769446957) (lf 123709890863261) (lf 3293463)) (node (lf 87421711769747) (lf 833265998702641304) (lf 131407277777095) (lf 3375473)) (node (lf 123708011454609) (lf 7084410014100092207262) (lf 9298240007368016167084) (lf 98967321215016)) (node (lf 128104447385737) (lf 1712209) (lf 8523800679) (lf 1572928))) (node (node (lf 1220629) (lf 132504104607917) (lf 123710025195679) (lf 3244337)) (node (lf 121506572230797) (lf 33539064504365) (lf 62129454227529) (lf 3187075)) (node (lf 99517413531813) (lf 141300197695665) (lf 140203773485287) (lf 102266124582956)) (node (lf 129205167055019) (lf 186923151433748) (lf 1711436585126035516) (lf 1966192))))) (node (node (node (node (node (lf 10872832132) (lf 123158724870216) (lf 10872832132) (lf 10872832132)) (lf 1417261) (lf 122609976533143) (lf 14093884496544902529118)) (node (lf 99516071190675) (lf 132504104607889) (lf 1144037465621479582) (lf 3424565)) (node (lf 990879889489084556) (lf 68723570860061) (lf 7584161865) (lf 3441021)) (node (lf 125905424130181) (lf 9445602264933327044768) (lf 1144046262788374702) (lf 117659287601196))) (node (node (node (lf 92919001325701) (lf 131955757547606) (lf 92919001325701) (lf 92919001325701)) (lf 3288719403) (lf 794709) (lf 141304358904033)) (node (lf 100615582834835) (lf 1499191) (lf 123709890896033) (lf 3408193)) (node (lf 12819095707) (lf 35738356211759) (lf 1080992018976014504) (lf 1245208)) (node (lf 127004935774371) (lf 1646665) (lf 132507192107185) (lf 126455917625396))) (node (node (node (lf 918828891648401540) (lf 139654083887216) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 68725718556701) (lf 3514795)) (node (lf 88520954929289) (lf 106115288719541) (lf 15906709733) (lf 3424613)) (node (lf 123705863954585) (lf 106115691372703) (lf 130307900350637) (lf 1277980)) (node (lf 10920940888539839889416) (lf 15705260236) (lf 2072805) (lf 105565599039546))) (node (node (lf 10805715081) (lf 91882494649641645491191824) (lf 139103053652125) (lf 3195173)) (node (lf 120409073885339) (lf 105015911211163) (lf 127558852591782) (lf 3359091)) (node (lf 1351717) (lf 35738356260913) (lf 69826572574823) (lf 109962437656616)) (node (lf 8560118005452542083208) (lf 132505178579089) (lf 25233899624) (lf 125357211287616)))) (node (node (node (node (lf 10000375941) (lf 138551887888456) (lf 10000375941) (lf 10000375941)) (lf 97318390292621) (lf 14430027926) (lf 14093884494345342271550)) (node (lf 99516339658901) (lf 8855301943827497287824) (lf 53332690051105) (lf 3359031)) (node (lf 2214846487) (lf 35738221912093) (lf 132506789404901) (lf 3383707)) (node (lf 8412526037914533249156) (lf 112713432342661) (lf 62129856946281) (lf 131952938975276))) (node (node (node (lf 110512261177481) (lf 126458870415456) (lf 110512261177481) (lf 110512261177481)) (lf 3154468903) (lf 696345) (lf 141304224686273)) (node (lf 118209782161559) (lf 11437512780695877238806) (lf 1153045214564941984) (lf 3547567)) (node (lf 8191210140627843104918) (lf 69823350956063) (lf 130857723322538) (lf 123155503644696)) (node (lf 100617059360931) (lf 128107132035269) (lf 141303419347121) (lf 102266795671606))) (node (node (lf 1302673) (lf 35737416622125) (lf 139103053766869) (lf 3162383)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 1892455) (lf 3424615)) (node (lf 123705863938201) (lf 105015911309487) (lf 139104396091597) (lf 123155772080156)) (node (lf 92919941079177) (lf 14832738501) (lf 1876149) (lf 117660227125306))) (node (node (lf 14027071633) (lf 106114751783081) (lf 9298154428528259072156) (lf 3309863)) (node (lf 981886983952621714) (lf 104466155389082) (lf 7047274597) (lf 3375481)) (node (lf 55528894341157) (lf 11806208975238779502624) (lf 1648379043718676526) (lf 125355600674856)) (node (lf 96218878664867) (lf 132506252353681) (lf 2072701) (lf 139650862661696)))) (node (node (node (node (lf 13221798021) (lf 125358553464916) (lf 13221798021) (lf 13221798021)) (lf 130303739076749) (lf 5839167561) (lf 140754603065566)) (node (lf 117110136316053) (lf 1482805) (lf 6510321697) (lf 3522871)) (node (lf 4228112407) (lf 68723570810925) (lf 132506789404841) (lf 3539327)) (node (lf 30239724216359) (lf 954875284611965060) (lf 13577312605488510992464) (lf 102266661453876))) (node (node (node (lf 1155085) (lf 126459138850916) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 12691792315561036808216) (lf 1157564759124345024)) (node (lf 963857191877664914) (lf 101717107859607) (lf 1876069) (lf 3490133)) (node (lf 35736342732817) (lf 69823216705583) (lf 68727060930605) (lf 138548666662936)) (node (lf 819750800968704162) (lf 936859236700815496) (lf 8892402629997261095088) (lf 116560447045686))) (node (node (lf 1187857) (lf 35737416605737) (lf 139103322218709) (lf 3326223)) (node (lf 828750302635278472) (lf 101716973658265) (lf 1612353544764842022) (lf 3285391)) (node (lf 106113677861009) (lf 140200551866527) (lf 130307497500845) (lf 138548935098396)) (node (lf 101716168335497) (lf 14832738445) (lf 974951) (lf 131953878499386))) (node (node (lf 10403094675) (lf 97318390276241) (lf 1576312652513853470) (lf 3457321)) (node (lf 85837127663781805736230924) (lf 35738222026797) (lf 7047274569) (lf 3473785)) (node (lf 125905424130211) (lf 106115691389089) (lf 140203907735783) (lf 139649252048936)) (node (lf 129204227498147) (lf 1080987069898653840) (lf 1711436586065690684) (lf 1835104)))) (node (node (node (node (lf 40134926082057) (lf 139652204838996) (lf 40134926082057) (lf 40134926082057)) (lf 1062946280693907596) (lf 794711) (lf 140203706269886)) (node (lf 7822230220957683957892) (lf 1387137825643986964) (lf 123710025212065) (lf 3277117)) (node (lf 10805829783) (lf 1564735) (lf 128108474212521) (lf 98966247473176)) (node (lf 1324114368627277863) (lf 127008023060679) (lf 13577312604388730732592) (lf 116560312827956))) (node (node (node (lf 95118293049477) (lf 131956831289446) (lf 95118293049477) (lf 95118293049477)) (lf 11745452199) (lf 122060556427418) (lf 3350935)) (node (lf 1677910025) (lf 104465954168982) (lf 1603340847951945764) (lf 3342687)) (node (lf 87046201075363972919787536) (lf 106115691405487) (lf 132507057873125) (lf 98966515908636)) (node (lf 1384489) (lf 1044949476249731208) (lf 1007735) (lf 126456051843126))) (node (node (lf 5436088337) (lf 35737416572945) (lf 139103322218653) (lf 3490077)) (node (lf 102815008792731) (lf 864792845361676440) (lf 131407143297191) (lf 3408241)) (node (lf 11208532131) (lf 9371810785588751483038) (lf 8855504637150434525356) (lf 100066832859176)) (node (lf 128105521160329) (lf 1513262256791027728) (lf 8523800663) (lf 109964048269376))) (node (node (lf 29139004497941) (lf 132503030833297) (lf 140202833862871) (lf 3260721)) (node (lf 121506840682637) (lf 33539064504349) (lf 62129454227497) (lf 3219847)) (node (lf 95119098552453) (lf 869299194036617376) (lf 131407411994799) (lf 105564659515436)) (node (lf 129205167022243) (lf 121510330671253) (lf 16980484317) (lf 2064508))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6b40d381ab09be1d04003808903a617242e885bb0b6e1d5c39f86270c6626b429887590e8a0cac18684c9119a26aa203c571080e02242718195035a06ac3a081d30b76189c31989ad0eb21d1419584c90b6e18b432585310a861d5c380873d062217da264c68f0e1a23d415841d3850a074c02a814701b1128e195836a880f15c400381a709c503263a784eb0ea613cc27787550ea20fa4064874d074a10641da83910e950326279875509de1d4427c873b0bca17343a5842f0e3213ac3a783e900620efc1c683bd0b9a171c2e784c90eae1cfc064847308fe120423c84070eb2128c23785e9096a035c068863305a201f43a28741061a0cac148860b053a1c34387868281930fa420680a1015e02b43a08291019212cc25686270c6626b422087590e8a0c3419585f9055a223c38040c98062056406484ca8947128c0ac85bd139b09c402a49cb89a218224e3c9b508621d242138433083e1d2c38c874d138e1d4c27789c98b9a1d424e3c4eb073e24f405489bd000e139c0d3873b0b9a140c3a849bd80520e4c1dd49b5937a26d43a749bd937a179a4e2c28704e601524e1c5411383153c1e349bd93721d642eb85d90bb61d4c3a6874108fe26f438c89bf815e10324dec4350e9226ee1cf8408937317542f349b780da08f402a49b5936a10cc38c49b58bce175c2ec85db08621d4c3a687410e9226ce057893c93630a4c17a829a935f0e9428c83a0935b18b431387570bd21d624d5c5e90bed26a61498301054222b42fb49a78dea1c1a308c5a30c22161a4d2c5e11347159c27a885a9343016c02c83708c1f04a421e84868c1b183c2df860c933f17b4171499d8b82170c305499b807a261a4ccc5c3132f1304443829a932b15ec13885ba932705340a787e4932317e435bc3fd0e0e1bd435a46478d16191c35b83fc931f09d44b8498d8bc20cd4156498b8b8617e24c4c48100a9261e4be8055130b037c1a882ec92fb07c44be497383e225ca4c1c5670b2d104e1cf84129303038c03d497f83ea0ba24bec34f05d5197e323865e92f70bdc3ec497986aa0d5c02a497788fe186a4bac2ed12e7037c02a497182e607824b7c1f505e125b60a780d092570cfc495447588ea182a08ec11d12ab0bb4178812112a909a6134805492d7117c0a788fc92d324fc497496786120bd43be496586960d3402a496383d2057c0f54961867a0afa4afc1a900a92576186873692b709c40f4495986120c343c8495784f206040f54955848201524a9c17703cd253e2ed894e92a321b42f3494f8bce21b4498494d8bae17643b8839f0ed5252e29885b6929309e42a885bc928f05f413c81ea928b0d6c15f4943835a079a4a0c5770c31132e02a827103d207ac12384ca927f1b242f386450ded24f61cf840e927717a429c85f6912b225426b49398d5a0dca265c3e90b6e132c1df49378bd617e249ac6e50e11068e0d181e492670694160493185220a7a497c4ef098124b61a4861892570d0402a492583522492494c23b124f048402a4925868a0aea491c26f035207a2490c6450d1121c643886c4923f09bc02a491d898a246e36f89198e0a1b1248bc177000d197618d83030fb118f631e865c922b0ef41dd83c90739244e2a6827d07d218cc2de4911873e0ef2458c4fb0bce22341b846ad8d5a22c42f3490f873e139a486c90d04ea09e43f5490d8efe0a0c3c7490b8302147c0f2490990d61a9a483c08901a9241616b82d90f31240e27785e692030fa41de48ff89e6179a47ec3e9096923ee37a86c691f31f9c0ad882c91ef056c06b48f5880a182a479c76302b61db2478c2d505ae1d8a477c51f05ae06140f348ed850616ea2a2c5450aa9196637e86588ce7223c33948eb866a182a474c2bd058204ac05b48e7913e0dca472c89d0dbd235647186dc8d2f235438646498c921a5a471c70f0e191b3e36788e18dea1c4a46fc6f50de5237636684d491b7144c27148d988e6181a46bc7130d271bd434945558aaa0f1a46ac70f0d49234e22e844d078d23462118804919f192434648cd8e1e1c02465c4470bf123260ac8054918f13e440548c58dce1c02461c03d044518fe026863f0cad23060a2815700a922fe0b4829a917b00f403948bb862e22e60b7829a916f058c0de48b582a20152373c64b0dce1712459c14902ba0152458c6490df522be0b6829a915b190c38348ab85260a72454c223043e058410248a78892229622a83c69147227c1b648a18bf2227e353889d8e0a1c0a44dc18902f2001a44cc88f0ddd225e1698380912b1b0c449c70f0d99224615586a5111f1c3c347488d8de61bd4354488b8536222625e88878d12221637286c891070a4414e44618c921ab2227c44f08c20f1a440c0a1055921fe027805106b921f637886410d8a12ea43dc3c508dd190e321868690f317ac2fb48778bee21d62f388738e0621c638286f090df112c1e3486d8de221ae382868490d3020c14e467b809a099432786fd0cf5219e173821e90cb054c0a1805490c705541c2486189de140c40581ad0ecd217e0ba8183000d217628b81ad03d1216e0cc84d490b3114c23383c68337066c2b484d490af215c20f84311009215e4108421100d2156409841f1029214e3df84f30f81214641784f31061213e427883709e620e2427c4fb09de20fa426c7bd09f61f02425c25d06d5) (ReplayFast.packedGroup 6 0x18ac5544aab89d618ac38d850d09f21ca439983e911992aa61f489d9096616f421c8aa787aa0f1a463c8c70ecd229e31588a7154b0fbc24d89650c39229e275862b114d27660ad862b13b212ca543c4a903b229e421787250ec61ec40b485db143e1a1438286f114de2a1c3f54a9d88720f1a543c627085610643ef87e307d211fc30d84b30c2e092446444a983b229e418b8441150e2a743b184a90c4e1fac551c5370a1217f4381870b0e0a1abc378868d0bce170445f44a983b229e45438a9d0ec60c5c2208aa306a61f1c2f584a8954729e45438a9d0c3611fc550c4190fc52a76315815b059e0d241c14a8794f210bc392862b06922a1c30d44a994d227aa0ecca79085e07642548a9d0e4a0d24166861b093e120c1c38a9f8502247a54ec2d1151a056c1a486a1070e09bc54dc61b09362a3a1adc35906b6015254ac3eb09652a3620c87e3137f11fc4df44a98c5612a439282d1085610643ef87e300622a2e05780d694ff06b44f441d994f210bc22081d914fe18ac2528a8d0e4929fe5458a790936129c0ec842f0856106454a8a7f0fc6201416c83eb12ca0e0a53fc49b094e0c5c2208a7f0fd61ec43ef8537052200c41f5861b0c2e17f4124870b00aa1abc056868d01a201f414e4a7f894e0b6453f8a9985020e2253fc2d90796129c53f83f504de00c447b8a97815a015254ac7250e522a4e1f589650c352a2e0ec8a79085e0c5c2208a8b0e4a1cd43908537052217f4381870b08321c14357872d0de21a3423f829d0966020c0aa85a89517076453c8441151a056c545828104de2a3a548c57d078d2a3e259848300a92a3618b87eb0f6214dc2ed85fd0e061c1437885e70856106427584f30fbe1f8c3f48031122129ee439893683b329e4217862714f60a0c0ec8a8b82b62a2616c8388950700ac03941d99506189c54381d906962a120ecc62703b205742594a8788fe1064396499587aa15cc1e341d98506189c543849f0872120c1c380550af626542dc81d913a6092a543c6270c3a15ec3138a85916612ca541c2830c4e0fbc1f484a714fe2a06215872894ff0b644b2838694f729e4217872514f60fa453ec42b0fbd29ee313842b08321f7c3f1852108fe265446484b290f70f0c43d4a79884e1fda53bc963000d1b1e38386f50d8e130a53ac5370ff929ce29c8537107129c6015805494df14242f344718036071a1f9c0550af616d42dc851b07960fca236c471078211b2536ca69053929ae27c876a94d31a1c4d385f894cf0284532c4730819080e296820294c705cc0fa821894c307d40b24a5f81c6041252ec1ab0af2138a52dc2b903d1296638385f494af17a43054a55807a29524cdc987133629560a5810894a708a41554a51835a293e01881e8949b1bcc37a86e094970edc4d783be8c9b1bb43264a498aee1382492c2cd1249291e2f58a45888a17e2521c30d0fdd290629485ba947f05b427f81ca947b06541624a3b89e2281c4ee4a3985260bd414e4a3785220aba51ac2bf03ae0b12493c2c1057e09144934a33868e015249bc301126d28c617d8878945f0c7c1624a2d8062053406c896314570234514c085000d289e2e185fb144b1b2425e4a2380620eea50ec01b143928861cf84e0943f0a444ea492182da24c2455c301115519de4908676943b06540e44a1b8bee23942cf4a1986820ba606f82e8942f05444954a1584f609ac02a493589761b2649a86c8942714cc2fb46458c8a1b2426042a1910e0a82094c12901dd2846322867693bf06b415e46418c82277a507c8710979283618f82be941702cc1604a098bb61f12503c4c5123219d2502c0af081d280e00d81ca93df01e44f74a01815e0afa4ffc31f057927f62eb884293f702bc16882be93f30a0c2de40c7818e07824fbc0a7000d27d60d282bc93e7065426b49f18086088a198c19706620aaa4f7c12501dd27ae17e89ea93db07e411049eb852622fa48bc187122d23260a388c893d302bc16049e7873e144427349e58bc6066415549e390da0a724f0c89f06d5277e36284bc93bb13c44edc1990389276624189c493af21b414d4193867a0bb20c6c18d0006064a4eac3170535274e1ea852b078d274603b843b01d91a860ab828105b20e1a19dc04d0676194c36b86a0939f21cc2fb49c98246271e0368054936b062c0bd80068b5326d42d487490a021d4421585cd0e9526b62bb84e10c2e11fc1d048f5815a1032466c577114f16ec4e2834d090618722d4c9b5138e0322203c57303a715042d940c98e9e13ac06481d30e9a0e7c203875507d20ed41de84cb0b520f1c2f2c57109c116a61c5838d0e961d4421785030e3200c439d44cb88f21022203c39f09d613ec28487510e76139c0d585cd0e9610bc38c8031077a0fac02a84810811074e20c874b03a61d5427d89c883a710643a580c90bca13ac2e687510a061cec20c874b0e9e0fa4211871900620efc1c58393077a101c1e381d30b521d64265874105a2138c0f482c10af20a14325c0ab00a916a62bb862708f6185a265c74f08461c641f484190e9600c41de83bf0726101c45388cd0e8a074c325832b09961c3c2d448cd8c66056c25a464b8bd217243ab44cb8d061a942e485d10eae1cfc265830d096a04c41b645a98e1a18242b284e289971744271873f0b520a4418681e50993059c14d41d3832a)) (q (ReplayFast.packedGroup 6 0xc041778ac2922718cc1f4827d0a4216ec4898ab702fe292c0f28439048e2a1255bc3e90a4216f41ea83f9156d2afe4698abb8106020438c4ab7873a0efa1f9c63307e62adc4ed88dd88321e1a1f9c60307d218cc24583f90bde09f41f98abf0bb62b0420c88dd15762adc27784b308fe2092562c34307092b0e4698742958314542bb85ba957f18cc55b89db11f12ae6078846e91bb09f41f48ab911a60a4455b89db09661d3421c83190106292c1e3829d0a4214542a986830ed620942dc870f0332159446e4abb90462adc4ed4ab98ae6150c2dc4ab7893e057445989650af61872559c3f9083210bc413873513b2276a1f9c27d0a9a146c2de891307da11b441a896507e605041c24881863e2202551c29f0cee0712264c0fd05e10946054840c83b309444794061885e076403087dd062e11042648aa30bd217e438586af0d1a2acc55b831707f217bc21584190e521d9c40289d9059e05a405782a300fa034a55bc317156d2ace1fc85ef050610ac2138729100e276416c8aa98c660e22551c4c9085620424fec2bf057a02ac4af44c98bde0fe420884c913f910462ea85d90bb612a439c882b0f8a1454479839f015e094416789e9082200b40da898889930c5c22086f30df61bd435787070d1a262c2fc85fd0bd214e439c883d0a3622fc3bb82d900620a0c26481ea9527029c06749fd862e110454987390bd217e438586af0d1a2a8c554871b02d2179c15189fd0106055438c4aa987d218cc22085e90bf21c2c357868d0e021c3c3868521050616ec5258565089a182438c831f01060e04166829d05221c82551ca93084e1cba54bc1a905792a4e1fc85ef13b2179c2758427083227f441088f3150f20bc27c8a8705b21db24fec41909d60c5c31983e9096610e452589fd02d2140c27c843907d218cc20c84eb14962a5c55183c70ae216cc29f8a9310452a8e20c842709d6110422e88d901920e7c041882b054629a62f48a68952f2094549c48113892a1e236876d0a420a0c5164a4b8b7616f450cc3d50a520f1a4fec28304e60a1c4c4876a93b305340ad846c8aff004c04f406183b210bc18b844100c21fac39a88470bd217542fc87030e161c1435786f10d1a10ac406857f135b20fc21384191062209c0ad85e709f21dcc16c803101ae0364057807d1106214a2bfc3f9084e106441888270bce0e7c26585ef09d6094446c8031005a11bc51083c70ee615fc29689eb00aa28643eb406180c2244248fc4f30a0e202a488c42b0fe1018620c8060823704ac02a40618882076408d85ef07f2018418b85370bfa1c0c38286f1084e20d441085d511e629bc28c876c91e70e7c46c84690d7f10e4204459b835a279c3984061862e14dc2fe87030e0a1b7c380870f0e1a10642138537106a20bc2f48060895317544fe411b88820c5c29b85fd0e061c1436f87010e1e1c340ec842f0916046c25487ef0bd2166c3f4841900c1166e21781d9023612a422083170a6e17f438187050de21fbc2ea8a6f0ec600c428c8aa104a30e7c26588d9077a28841e3849b07d615fc54b84108237122c22083170a6e17f438187050de21b7c380870f0e1a1a3c39c85e90baa29bc38d84190e5a01843998519073e23cc050859b144101862ea856709e6181c30485970b32046c03082510caf013432b86a30d7e11da479c519073e139c0ca81ad146e1c8246cc3cf07960ed2466c39f09c2166e208856511b112a60ec83f90952106422083170a6e17f438187050de2056c38586af0d1a0a5c41585d514de1dac01882d901b2035c03a859b013e005452584a507d60e0c1c4812b123d166e018815b05b2035c06c807500fa117422680fb011a0f1c00388ab0f9e07fc17844a982b6110418b85370bfa1c2c357868d0e061c1436f87010e1e1c340ec84a900620b6406c807d11060b6401888f7015e056c29b87c50bd21754466860911e616642cd84eb10a60f7448848f3863e09341bf48cd8aca159c3df85191441229e15f8685868e0d1402a44a982b6110418b85370bfa1c2c357868d0952233416780af01a601f445582a3057e05a419e87608953110418b85370bfa1c0c38286f10bb629bc3b241d9885e110453c848b03b212a454388a7119a1a1438d88f3085610643b389db0ed51a1614885db0c560c5c45f86850e0a1bc4537873502b610ac40689ad07d625944ec49db8c5611fc54984b293b326b424d861a935b12cc23f89958832209a466c3170ebe2a8c3e048a794f22a1c31584a903b210bc4d683e9119a229c148872102b612cc23f88f988321ee2466c3e90c56122c0b48aa50e3623cc28d89d9096616ec2de84391329229e53c8a87085e076425489ad119a0fa418b88a70c56122c14b829b0d061a1438787050d1e19d44ed851b15721cc447c84b308fe1064411485b8bb6216a4edc62b07d2276c2dd857b15521c6c16e87210e6622cc559838693b70fa412689d90e361c844ed873295670c7c4f248cd8a2a23324d6c317114e110455989ad154a2aec3de8539157b289c4454abb943e10ac4048ab98a722222552c16f02d21dba466c5770c562a9446649ad8c56143c4d64ab788561d9c3da8ab5852222fa559c42b074610644028ab188fe1022557c5db0f7d2ab622e83c69557234c39d48a789d62aac45385771552231e463850d09ee1dc2554c57302b6) (ReplayFast.packedGroup 6 0x4061f5802f150903263c085ef07f2276406480cb9552276c50440c9819609ec0808a2d0bde0fe422083f313b209d413583b301922b821d9c62b15350326148841915ba2b7c2f483ad00aa1d34245848101910eb618c808314d903262d4873b01921d3437780ad0e1e102c3668ad6820311041f985ef07f22764065827504f609ac12680f102020eb44798419076618ac5598a8f07ba126c30e88f70e0a1c0c49b84a491ef159436f86f10b3a29bc2798aab0afa1dc21d9c4190522110456c8adb126e1d843e787db14de142402a80ad09021bbc205870f073e1b341d9468f8aca16721d9cad50fa90eb61f980cb04ea09ac13d81010bde0fe44ec8ad283b302b4240840a820317bc1fc89d908820c7c1bd8375125601544b288f3025a04ac25988f7075a0ecc080840b0bce10644d685090ed5040614884410dde1bcc38786f50d1e1c34383893715961f6c15585e90c1206542b284e48197076408080ca95c724dc381870b0e0a1abc378868d0b52020c45544a593b61f3a065c5ef07f227641f9844106fe0e1416c862b094a12740658ae18f821d043e2875f063217a4537886990e617e2065c4190bde0fe443d844105222b7456f80cb0e061c2c38286af0de21a342d4831910d1032e2f48291091611042fc85f5063214cc2d480c915561d343a886ef0e1e1a3c36680ca95bf1d643bb831913c7020c4f18a6e95bb1d544238319010617a453640cb95ae102c05080cb055e0ef40cc85110ea52b5e1cf875315ab0664568c56709b1040656a85ef07f227640ec837f05b2218c24e862b07e6110408088f38f821ebc479875e8203106416c844105222b6456d893715ae1f6c3b0807d020217a42848ad1129d2b6e38087030e1e1c14347870d0de2179c53784eb09e61dac3b087770ee217ac4c680a111992b5e14889370fb61d843e785e914de17d437785330e1e1f4c3478ad70196103256cc7d7135a0cd44234ad792da0284157819503321f544f38aba95ab0764561c8d3157f07e417541d98bde0fe414b837903b228b62f783f910f6259449586670e061c2c38286af0de21a342d4831901060a7445582910f5d199e220893715861f6c18c822f8bd217e20ecc3f308320a5c2f783f906f20c7c2208abf03b21ee43d789650bd624dc3e287010e061c3c382870d0de218242f3856509d6288442941d988320c7c1f9844107f217bc14889ad145a1c04381870b0e1e1c14357868f0d321bc434682ab0bce29bc27584fb09e607642f5830105c60a6c117819f02e219ac37f866683b31f3c3b087d500620762516c291063e24dc3e789650fb617a42fa85330fa628b43b08a6f0dde2b2c38789e70d1e06541554a2d85b2147c51649ad8522106422085ef0fae2acc41385eb060224dc42387010e061c2c38787050d5e1a3c38686f10d1a0ab430589ad014211cc2094abf852e17bc1bc892a92ff0284069437993b20fac0168073150a00f401d843909660de447b80d900ea027a208cacf00c210443c0485180360342208c5ef07f21f744ec806107e61044428897f04ea09ac55f85db13752b4e53d8054957f17bc1fc846d0882109c3b6883100aa29bc53d86f3134e1f4253dc0df05de07d41078a2b020525fe4dd85db12fd194e36b86529377109c3dd497f8bde0fe43ee806107e6104442889d912fe0dfc16c8441084e1db441887d111e729ec5374851882217bc1fc846d13b209ec016803d00e60dfc1e58469087610e408180c5081a2082208c31f082217bc1fc8441125625945048abf0bce109c41084eb11e62142208c5ef07f211b44ec805104f600b401e8073079611a421d843902060214046800708222b4c2ed85d7155226ec3df4ad380fa109c41087bb0eda20c41488a6f0a121bbc4a7870f02ce05b43478219105a27940b189e7105d104616c817312c6263c10c8519116d0fce1f98411159d2b462fa81670a62088a504c5d514112b3e213842f0e5d2a1e0b381e4882310443c0491382da1e2a208c3f3122600b40188ad30bde0fe44ec80bb04fa0e144bf8629082220845688acf084e1eec41a83350fa1244e3c083f907e6244c2f783f910422b442f783f913b209f423688bd15a625fc05d83850c5210445438441157f1bcc37a8707126e109c3e8497f88da2afc04280fb011a25fc0034abf956e2afc1ea846895a702ec2f783f9063e2594495841110422b3c568c51511e52b3e22083f90bde2b2c543c5e7084e2a1a565c6ef0de61c3c37a868f0e0e24dc3d787610faa2b1e14889e49043109c20c8820934f269c49b4abf88da2adc23483d7020625ce4b9821e957710643e74ab788760bb2554c5d90bb61ee245ec3ed1179244e2f7846d0506148416c8a2c87e711041fc85ef0c660fa41f9878104fa244c55480bb13b22afc20884b3005a11cc21c8ab6955309f43198441052e0b745638aa902aa2b2c55d8acd885e1ce439085e9052229b2565c31906020e044958742955309f45544ac98aa616e2563c15d07112afe13e83e90c6611042f780bb13b21044259847308722a1455bca4b09d6179c37786f30e1e1bd43868707126e0e1418f8a5712561f6a542c07307ae00f423749138c6609f41f485210b7a150c4898031157e0fa431985bd0a6216ec2208a4b087610e425988b30492090c54285fd085e1c2c39086af05221a3414e4a858632))) (q (q (ReplayFast.packedGroup 6 0x1f404280db01de10f421386990c5612ba34cc7bb0fa20a442f5830111560b94236c68305cf1c3c34c40fd868624ac504803d14aa03f4083807d010a02344338531150a109c54682e70c6611b2173c03d01fa2b4c1738a6f0bce140c4da883885cf00f407e81670df61bc435787050d1a1b1417387c1136a142425e87bc95a7059c3af8773129e26d4561c4fb0edd2a360b387bb0eda253c4da850310592a165318006925301b44944a6d88f6186a519c27700a9276e13f826d00a925ce042808d1263001c462c1f505d50846462893112e60844175497392e6041a498c03d14aa087c042808d14d9243610982ea918b088c01e8223043600fc0f881f500aa001c06f8085117b029403d46d7805a22f233fc5570a8e0f1a236c3ef09690df61f484ac86f3238c37742e7807a295407e807d02ce24c207ec10705ce0862064c67f0dae198a030c0610f02032422080fd0fba231435a8379118a17bc1fc846d04d609ec51989db121a0df402a898913b1276e0a4805493b31064217872c931302d415f490d8bde0fe4236837904d609ec4628a33156e11bc1e58419085e12cc4c4872c918b0de4135827b1466199e569805487fb0b3c15f43d787aa0f5c10f437986f2110435a86670bd20de41fe85ef07f2110455b846f07aa0f5c1118167085e1c6418c80830bf222b4151466786f2110433386b595c62432333c37907fa17bc1fc846d156e11bc1ea83d7043e07c445983850c5610bc39c43fd867a0d242f783f910f611b422086670e0e1bd435a842f0e32020c1fe43798bde0fe44ec82cf06f20dfa431cae30bce1f5c284876086f30a5c1fc85ef08da110419e868506f22b8c26446cd8af616e224ec16704310ece38786cd09a503f606489db01fa218c13e827504d609ec51983b308821274462862b1509231646289370e061c2c38286af0de21a3445580810e36142453789b90bb21ce4501c9770e5923162178734893b05541678383093a231402a49af815e102a14cc07d0532280c06c43b390c60ecc3e448c5815604bc07d80d290c7055422088c510c60dfc3158633059a0b3c4d78a85926e1c0c38587050d5e1bc434688ab01021cd439c871b14ff14244dc49af95861f22462c31f02aa110446282930bd60c0449b87010e161c3c35786990d1a0b9445580db00fa040c01e8684918b0cf4462890d885e1c8a462c33d0d0a0fe42f7829706f21322386c42b101903f606489db11a6231455f87c70bd603f4030844114fe1fac486827f04da1d8c49b80550e021c0c385870f0e0a1abc38686f10d1a22ac0408725015626bc2ea85e70856106427584f90fbe1f8c46687e8918b276c07e823b10ca234c0648441118a09fc01e827700d21fac3b18509150a1f1c49b84190e161f8c357868d115601f42178725015e0342542c1f906a60bc43f780e315ae14c42998221136a1f9a462c0c908820d6c02a87ef06a217a42ea87c7126e0a4c46249d3806203624d7c7ef0c4e274a0f6c9af09c503f64ed88d303da03f43f58a7f157e1f1a53fc0c9088224dc381870b0e0a1abc378868d115602043928a7f151a1fba53fc0c90baa26e453784f308321d8c3f487e3134f0b4453f40fd83da276c06488d30a86110454280fd0f8e1a1e4d3868693a715cc30c40fd91a6150c54287c706020a4c455829b0102059c39282230436053c01e80fd03e614b402a80ab025e127424d85b883db276c0648ad50fd60c7c469844d088207b429889d30a8e1f9c27d8ad70fde0d4c1ad87c7007a0a4c180821902ce222a56bc5e9137221cc2fa4ad5863e234c2a181ed88822a143e382930bd60c0449b87010e161c3c35786990d1a0b8c14d81ed02ce086a4edc0c90fba276c13d826b00aa1a145678ad3859e2b3605582be95971c6c0b68730956706cc00349db81921f744c9c42710422b3c4ed80af13260b3c1bf8a9b81ae00b43424a7b82da20e2536c1f5000d29662a684cc81930184064878091e70c641808742899310ac3e540c989920324215842f0e51132606484c908561ed2264ca6d14b2032422085db052210ac26487cb0bd6231449b44c98856106440282910bde0fe44ec844109921d241d685e911e62042264c4c904d609ec53d44c98856234c0fc84c90bb62a1410c85310a86151c0b3880d10122a3e27d8a0f941e179a53dc055125629ea542c8d303f2132410f4a6d819229f252cc0c913b50fce1f9804c945b05fc00349db8856109c40349ad8aca13a2208c5010ecd0fce32786fd0cc104062a681810999032e2b285b4819301843ee83f30822032406581010f01032e22085c10b7e176c06583ad02aa1d02080c44102022b8c217872311ef1064217872d0e320c640418acd11e718ac1a1897682030404217872082030a5c080827505ba110413a827b052205541d988f3070618ac20c842f0e6a1c8c56d8936876709ec13580551256037c17781f911a504060aa8441052e040416e838906fe18ac1d988f3094b0144027836287671104495803d085e1cd439c871b0bd2234c53781f90de6087c37a853114b104060aa844d08820fe42f78101076623cc431862b083210bc39a87390e5a1c8c2f48937066a1292479c31f12ca106421787350e721cb439185e9126e129638087030e1e1c1438686f10c12179c2b2856709d6288439943b3889a0554080892b1585) (ReplayFast.packedGroup 6 0xc8e2ba85b8821b0c8c086836c966f17ac18388ca821b04341724331852a0cc259ac5db0f652cce0e2819505792cc613e800e84a7094c196836a965f001c01f8108965b06cc2714b2b85f60c043cc4b29864a295a319c6330fed2c9e19a860884cf01343408266964b09342cc4b23886a200a590c5db141218ac3dd4b1f885e1fca58ec34912ed2c6e446836a96330b1c57cc38915f20e0a58bc03f00312c562e7883a9627010c1ed4b11807e001a587c1a103892c362b2852e961708443f94b09864a098417a836a960f05ac4e0c509097915562aa89c1107128f654287788d67176c3ca464f82da12f204cc31f1479022e0458099000d18c631887f687bf193c35983de960b1b9c14a87b28643094c190836a95e717b408c8af296070444089860a960317b419b856b0c112ba617a8ae895ff0c943054afd864a2b6a57dc1c109811a5e34b836c95f30d1c4e24af78ace17743034af580ee0272249c59d09261832579c3390c152bc6029804f051d2bbe46a859895db0e241c1834714292ba651c832515d1244e0b4891287930f241e34aeb8cee072a574c90906d9121e243840e95cf1b443444ae5865a0cbc3284ae389e212f2570c5ed064a11d248dc91b0b31121e05a848708112b7e12281b895bb208c0b5878695b717b45694ad986d61a5c5694ad587ba12c223ac5df08e92b4e2ee85670c112b362f1819909e2135a562c50509812ace2a88600953714c43004a8f803e142c0e54a8d93821e3a542c5590a920f1a52ec8d70c1103f606d80fc8db3013436c856e9447238c30449fd82d612f24f6c2590b3d278e2f082aa93a320b4281876c9353049403c80b8932700f410c499183ca03340f141d7832a0abc05080d103ae034a4c7c57d0a5d184e25a86130959263613b826892af07d40b981a502c9248e19e82cf06fe2b3450a490384ea0b641bf48f7957e0f1a479c2910da60a74477c86b0d2123863da84350e411ce639c84351021234647088d10e51238621084350e59201e470872f086a201a470c4330e0b10c439446ff81ce064a37ecab309511bd606f835105dd1bb61a982ea8dd7009403946e984d609ec17440e98ede14cc3b940a5814a03a403d42e992560ba402a46e58e7605b43a846d385220ab2360c29105551af62a183c68d4717ac4d446718d4619c2026c6bd0099199635e86648d771af435d46b98dda1ae2336c6ed0cd9196e376865a8d5f1bfc369464f8dfa193a33cc6af0cf1171637a85c48cab1c1432a469b8e0a1a6a358c6c10d611b8e37286e28da31b9436845c58dd6171232ac6e90b89013632a804c8c9f193c02646518ca20132466c511119922de16889fc90d3175c47f48678bae240a0cdc5e30335218e2a489ec880f1884203486189de12f242ac2951319208628e89568e9f0b34491470f806223ba381c50110c11bce28b8a5c875b08fc45b42039042215207dc2430405038607d89d0801f1f7403080e1001e0eb235aca9b140118461f58054875b23cc215842708320eb42238ae30d6a1f2c3e887cf0c221a343ed85e90baa03942fc82910e061ebc38282cf015e1bc415f80d710c61b1601586848d1b18ac329c47f095d0eb62d487430df62b8c35783fb0d1a22aa007c7dd01c2003c1d6833d070a0dfc166842f159e1c6438d86330c560c6422387350e7214242f485d510d2179a1d6c00f01c21f742178acf0e32111c47b400f8fba003c167833d06fd003e07083ad001e17a432987410632111c04189908d330e7c51146538bd20a440728746898f194c02643ad8b8216fc2ed874101cb111c1d6400f8fba038403083f90bde0a5c263842b084e106400780e5158a18ac3a787bb10621db418c829113c503963e2884705222b7a007c2d906fe039449583430056204441580d701b20fac054809f001e01ca263c4c70856109c40888350c2318cc47e44c78c522b12070c0e1042310bc39341f7804a0782097c69b0e0a1c4207ec07d020903961c4837f068618d2070c7dd00c217bc07082cf07120dfc18f8349067a0d141a38685007a29540838085011a03bc1e083c51152001c298861101ca18cc2ad89b50432058c07e812f09522a143b087db0fae1f5453785e90ace07be37988e10c1104be26384e281fb00ac4c740e58fba264c070c7dd00c203f41c2837f05b229e4315863304221ecc34c8a090522038436283351001038620c842b0ec21f5c3e587cf0a1229bc54686fb01ca1abc4a7870f0cf201f40848105008600fc070821b136a01e4068893d00361f540cc81c681cb059c0b6822313e2086c3e9803f01c2041404280c5000e07bc0fb8055025e0f1a070c0e101ca015234cca090a621a6450487c50f821d7c3d785e910ce29ba34cc531085610645478ad30d321f22569c2910fb620442f5830115b617da547c8470d321f5a097c47d025d1a6619a8a8484231a641084a8d807a2954111807d02ce253a4b9c5030a1220e2070c0e101ba0f1c00389b5121b07dc10d40e583e607bc1e380e5000d219e18089ce8d3325cc486810881fb1f74030831f0d32259450480fd05261b162f588670bd60a4c36240fd81fa1f22542c2930bd60c042fb870b0d5e1a344558867860201f41fd8105126e036c38582e50d3b1abc34e470f8fae1f4c2998a8e8d8b22ac37386828d3303f418f8051009e00f452a8363020e)) (q (ReplayFast.packedGroup 6 0x1e643f387b115d6193a628c7ed108a09846284c5f906e1e9c49087be98bb1dbc3b9877717321dc21d5c3ab09c60e9262dc17b0cfe088262ccbcd0d4a1a9c47189190c9e20f462bc5e915a5314e5b68c5318aa315c3ba82611089315e18685fd0e16233c14d8291144e1ef262ac7a904c21d72629cc51179e1e943ca875d14761e9a5e7c30d06d62f3c3534c518eea1f0c41d8a3b1081312e0fa82eb05e2049c10b8c4113b630ea23ac5e908e904ee09d837092bb20cc416876d0f461eec3f2830d189504ee09d836b12ba1c7a10bc1f51882010c01e83c7125625e41788127130e0d845e48249042e14ba4c9c1f502e6264c1788bc9189f049c02a4c2784c228ea5d7c7a915a61e9a5cbc30d172d142e11d850a96db2db45d7883709ea20e25d7c4f109fe20fa5b6c76f0ee613b43b844c5898a2bae1488c2713c9142e37483608a0b2ebc33a44fd8a0a1d743b3876f0ee60c3427e8c4d110e0a8a282caeb0a0a13fc28588088a0b20e4282880c95d72bac38f8731181e1cd2575cb6d0f522034186801f15d60a8a5b6cc4f0cea2db43ce8c0f1011313e4358919189a1e9418682a2989b14cc2624a8f8fd61c943ef87ed0fce1d8c2828533140e2a3a625c36b121222ba624c5bf0bed311e5b586ee988b0cd44f14c4390d622744c5829c9883039c4b74c3f8a1223ec25e4c3d86860baa48dc567123530ee35e821e987322144304c3781ce041a61ac5410c0130ce19f81fd05d530c607382ec8073054401c810882370e241c1823b00d2046a52fc087029e297a617c32b0f6530b641e832b0f7930ae60182bd02ca09041af43f387e604f2614c17314c11916278816d0c89309e32486ca98330bc40968c188d7b154c35e4c2583f2150c2b8852e887f039c21f456385b200ac067455d8aba0f0c2b14bb38a2e2eca607c30d181d193e27a864e8a57000c2954a47860e291a611c5db0bcd2d0e2888b4296b30a4c5ac490d8a8e24320fbc27703ed2fbe3148bee951b2a1454646fd8dfa282208ec04f02392eb628a8bac814b0224052490d82f62432610c109020a00fc0718006983f058c0dc4c1d89ea306e13081c4983309041b04c178872122233bc6770535305637386c2982707e417846c98d9217ea608c0b901ad303e2998b8e981b0cf415e41f782fe07da605c1ad1813146448749898d0a262402a4c0783520d3c15e4c0582de14d45f54be797ce1cda601c2c102560af2600c7370e3e0c3439242a18a6a05bc1508bea97ff118c22883c697fb12ec5fdc6c90bf90a360f18bd905191c26299870917d92f960d682c0816f14dc4d5407980f202da36ec5dd0ace14cc2768b990b320c7c36e82bd112606545f2456d8bba0cb42b6860897f3061c0f54b998bd214cc5cc4bf78a6623925fac31112750f461e8839c972f14cc5cb8bec97e70dfc12588b497e30cf41c04bef869615ec30c4bed8a662fae27684bc97d3227459b4be7913a24ea5f2c4ed09a9049601881ea805f00bc0f540b7824a02da5f1c57109d12f860d982c097bf034c00480d697bb110c2fc4bdb801a0e720c7c001000a063a5ecc1e300d2079a5ebc3c50a5a0bc403c80ec97ab020c03f872a946708ec5194bd386320c2c3f64bd18bd229125e7c86b113a0a6c2e185fa979b0c345e5c26106d52f26120824502c92f1e0ca81e0978b0b645e1c28104de1a1402a82c381560b0a5e0c0a7120d2efe0ab8684977b21cc4d54bbb93160a6a4a1c2d112852ac61cf8ab0977302540034bb785a202ac06b4bb581b2047c06a4bb385a206b40f480d901aa047c4e64bb18de22ebe48c84c0928306b416882bc8c4318844a049498c5a2522102c2230432150c1024bad8ae228825d5c57109c52ce62848b39035a1d825d4c9e70f9d22d60a088b49673141c27d8b389687279c5a18a20974f0d241c18381172226da5d2c47f0c4e185a5d1c5d709f2179a5d0c19909ad0ece1d986ee973f1bc45cec91916892e6e13c85b4973313b45774b978d9226aa46bc60911ae0ac25afc53316bd2bbe569856715dd07061488461119e19240e0836a94bb178427384e1032a159452e86c0972b02442004b9391c62b4a0e0c2ab03820a6a26cc56709b1193e299864e9723047c15f4b8f82da266626289990e112e3627f816d03892e2e004801303cd14ae0bf803f04460864295820489b32b4c36784d8971310341608245025a0d7a5c3c4ed0bba2e12568c4ed15a12e162b384d2970706240034b8193560cac4514b7f86220daa5bec1b305892dee1e7839c96f3024c0034369863e0da25bbc3b30d852b8e0b68ae296eb14d42cc48af852222ba5b9c16d09812dc622983c695470a440cc8aa296df235c5694b6d84c22a3a5b5c89309ad2da63d785eb0f852d9e18682fb0f2d2d9637186aa926324c45b1c0e305d92d862f0808316c1273614289cc96c30c2c19588f296bf246c25d4b5d87d20efa4a8c95105392d6e224847b095d2d6603f82ff05392d5e2e1860896ab0b3c34282bd057e06d43254b5385960b025a8c1ff02c92b260b582590a6a28ea1f3c27f07ce2b22473c8e70bf916062c0861891cb26ac4728598969f15942694b4d968a14e4384c8850e1217da5a5c53302da17dc5a4c8ad05352d1e13e8388968b14e44fe4b43848e06da5a0c0b312792cfe2a58b3d8a7e0f1a59dc5650c0d2ce63e989e70f95) (ReplayFast.packedGroup 6 0x274491807d177a059c1b28c5b11d21e8c4b7c7690a06205a474c8e90f47109c00787a291d31e7c4a787b688d30f5c234433f916a0cfc46244298e4e10a43f948a1984e223618f88c48a1707d410b821f18820f1c462898f0a1519ce1ea81068c77224c5c3461394ce182a1edc9dd0ce62b1a14cc29918961ff214ccc4103ea085c62d87f907b607d41758979042e0d5c50b831f0dda30f409d8c4109f61ffc5428221043e059c0bc824d125201a403882db05321d743b4875f189e176c611807d01021bbc38d888f019e028436942998fba13ec14c86fb18461edc21387bb08be184a14cc4fb063e1184467867906d6124c48c86f11846179c3db87950b8210bc14f82990e41124e27d84c087b731040fa821718b61fe440084930a120f6c0b384fd976226e2249c3db02e61d921edcc4103ea085c1108a850ffd04ee2e487ff188207d410b813b18761ff42e8879b188207d410b8c5b0c762ef4590813b18762314637816502ce087c298897307b631a44dc8ad70de2110448c87dd067a24ac0a8810900fa253c4ae87bc87b718ec5de8217164207d46208c5b118a31bc0b28167027630ec10f853112e60c7c1ed84930dda13f43f387bd179a223461144fd984e1f72249c83d184e1fba1edcc3d067a24ac50487c502a2264c4a7821580fa1104084413b83ea18ec6378165118a2ef410b8b210b9217446208c5b049a1ba410a8929047625bc093805513b601c409d897302ca059c18f83db021211042318493131e0f1a249c493114213f43d2883d179a22344dc48a18f52211c18685e911420daa27ec53315ae2f3c3d644938fde1f9c3f584878a662b5a1edc12702ca059c002807d01220384243898f078e0f6c1c584fd151d121e16f83610c6e23a425a8487073e201a09dc8c50476085c494896f024e015403889db03ea18ec6378165042a1ba4126831f177a2c842e485d11882316c41d87ed108a140c63886ed0c6e21242ea89b911621bbc37d86f711c6118437184930212024409d84b51065124e22c846310660f1c586849298e317240fa88c5042e24a44b781270c762ef45908c4118b620ec28185d10f5631bc0b2821502ce142c3e1898f129e0f1c03e8463021131be462831f0c762ef410b8b210b92174462081f518b606540af81b103660864110824d0dd214c44b7812700aa276c63787ab10761f0c42285db171a19cc3604c6f98de31c43f388390f7a0c3428485db1846070437d4c718a0605b4503ca07038931be3d287950f321ea428185db0bce22c437786fb0de2223c33c889d05560ac40e485c3017a17d438f844101222952636c4b10fed31ae18687b0842f085c4624bbd834e30a2590cc4103ea316c2e485d10eba1dd45de8b2101be25ba5dec5d10eba17243ba8c4103ea316c3b782191876059c3b984fb177a1ddc4dc86f112322572634c30d14652ef661e86ed0ec61d7c18689d798460a444eb4b218ede093437489db0ec61dcc074830d09f628cc3bb86ed05d61d7c18f8b1b184528ce5de89b88c7718ec4624a17931a298a4aec21f043214c40b384bc8c77085c2e4895d1466285c62081f518b6174431d821f043230ec298816716da314419e8c3d0c6a122c22c810900fa313c5908c6b18da1f0c3e087bd18d229ba636c94f0f4a1ea43d58ba318d321c45f64c4f8eba253c3af463b942e07d42e4892904761ba44b7812718960154038863b0c6e11643094a33842e298c13b823b189e25ba50bc21712de049c50b8a3314c5285e2e882170b92312c62081f518b62db450b8167043209343748a7b0d5b0c7c629875d0eea1dc43b1830d0bae1ab41b54c53863e1e6c0b68c69107529ee3b98a7b0f51285e2e882170b9225744b78c4b024e31040fa8c5b063e285c298821f049a1ba46298773108a1ea43f5883f061a2c6c5d14c53988207d410b8c5b0ba214c410f86e9063e314c3d2883b0ede31a63f38837061a2e8c633c88d1795314e62081f5042e316c6258b6d0a661dd44208bb11745285e2e48c51142a285a628c31f18ce0d4c5b68c510ede1dcc3b8875f17d621c46114c5198a2314c5b287ea98a72db46298441021201f46358c690f52253c3e04c6b8f4e253c3df4c6997461bec378846112322f345f587a498a331443ba4c6796da2e5c2548c63108a20ec420893f17d5318e2548c63107220fc632c5e710e22182631caeb106e1e9c3f48c27979a30fc3544aeb98c61fbc62c87ac942f2db42e4833d187a24ac1c482dd0122295422084a91326211441d884110d221c45f549938bce1bc448c889d0bea17a425e883c92bb31040fa821718b617444948993043e086461d853102ce1db650b8131063e309c1aa897906a621940a5895d0eda10cc38d495d92ba20c4219873492bb257441b87e90f7e176c632495d98d62db43278aeb04c2314c24a895c984f2db4098831f172e31a4432834f18a21ff463387c5107a1fbc613884298d32e5c5b6812102620c7c634814b00aa0d3c6288c6d0ffa318c3d387e90f7e0c345c04c6d908e31b44244c69972e31ac634884718db1fbc3d68c59108531ae41984330e6d31a65cb8b6d0ffa319e63188370fd212a4632c2611161318e2f48ad315de1c44130891917da1f9a5cbc75d0ede1dd43b987770ee22e5c3b14c6188b212b25b2c64f0fd12bae327826112ba167c5b2813a8c9f)))) (q (q (q (ReplayFast.packedGroup 6 0x206c41f88470bba179c21386fb1062118425a813106e1085610a883d103e12a44588131021212d40478ace842b17a45778837103212a44588427026212d441741bb8bde08545cb81bb0a62087c12682e907af1f9c3f487ef17321faa174c7fd0a6612643d2421582ce29ec10c824d042a127442141bb96da17bc6318b96813b0cf404e40cd85660f0c14c8c4103ea085c62d81bb0dd230f4531821f04320f5c298855302ce05e42c2809d063e24ac0a8810900fa03343e087c50f7903361ed8b6d019a1e9441c883705220a7c3b68682819b03343d487a70f5a159c5f585e30bd2288c36140cd9112248204ec1f5042e1ba410c817902be0acc10f83cd07ae04ec001800517e6092c17488b500e60424066809c87b71ddc3b787710ebe1dcc3ae85e90bba2fac1488c1483770acc14c8c4103ea085c62d81bb118a142c49483db02e6285c11080df0ce50f6e4628217188207d462d8299056606ec2858929049a0c7c3b1875f07b6276c2a980df0442040c0bc807d0c9e1d721edc3db0ec5193e186836b0b132424441450b83ea298c10f87630aa60f6e37e8772842b09344ed8c5c837707d40dd83db042a0bbc06f89db0ff90f6e0dd82b3053231040fa821718b6087c10c855302ce05e43f58bb10f5108560dd81bf056631040fa821718b60934494821507b6088429883d50aa6042441c883f0f82023c53d8a3a87b7093418f81bb188207d410b8c5b02ce05e462583da842b24a4126831f03760acc09d8003188207d410b8c5b000a0854110816702f202741ed84c58206037c4ed4215849a0c7c0df855316da1fac41f87c10e6a066405e41bb837e07d410b821502f208640b282390375085662081f5042e316c10a8299108606fc2c6826116da17bc35682ea842b31040fa821718b60a6410a821f0a621314130864f11420c343de883703320a4433b8c1c898b22345b24215988207d410b8c5b053208544624499837e16345b68c59093214cc41b4215849a193c18f892916ca0c345e686a710d6227414d82a3042a262a159c299188207d410b8c5b078e2314178831f01be285c1598221043e14bc0b38179049a1ba44ed823b0aca13142858b6d0b121bb41ed88e916c90f6e41f87c110720f6c3d448e98c9e0c345e686a70d5621ac371829b0b320a4429987bc8c9f1e943d387950a6628ea285c2b303ea0bc406f898f0a1513160fa8c4105e2037c10b82b3043e276c374822102f2285c462829918b61d8c3b986fd151e1d72159c21703ea310417880df142e231418f829918b60acc262864f0ede1d8c3748c3d067e08643bb877102ce23a2327c21703ea193c0bc82190dd20acc3ee464f842e07d462083c705e2037c50b8543056613144ae8c5b1086193a4aecc4103ea085c62d8b6d09fe0cfc3f3484382ce086437487e702da1e62327c4c5056614c462088c5063e0a640fa821718b6210c3cc8a8f0fd22bac376864e90871314620821703ea231418f829918b61ba461e833f067a210c49547c58f7e1f14474cbed0bd22e4c361484390861e943de8837107a2b1c2f48b6e908705444ae86c311c6210c3d38c570f59210e36588cf0d861db44218c5f0bd223a23b6c8e3111e2b1c62b87c4898b0acc62083c70a8614c410b81f505e2037c50b88c5063e316c41c87eb0ee61ba419f833d04322db441f87c102ce05e426287a8856731041e3854305661ff205ecc230dde1bec44784610cf202f2159c21703ea0bc406f8a1705661d9237ec76f0ee21bf40b3817917da1d74365830d119e1c242e1829a8dfb0c7c0fa821902ca2f2412681bb0dda317224ec49d18b21e945cc87ac893b20dc0b687a689330d945758837184e1e9a159c2b106ca31041e385430a62085c0fa82f101be285c46282990bde04ec62d82b3181e1db4494849c8567150c5b683650a6207d417880df063e17bc0bc821902ca0a3c5e4806d00e206ec37682b30c6e0a9407082610006001437e85e70df61bdc23086e306e2167c25a8c4f15ae12643fb4c4f903e109c41a4c0f98a63142158c299161a312460740bd86e20aa405e81c885530ac42e082a8989314cc27f887d1845303e4c787b294cf0cfc5de821703ea303c533828f8432059411c828e94cf2a3c5334c0f931e0cfc028804f179f0d844624b7d895a1fda586cc4103ea085c62d87f8951f263c19f8299188207d410b8c5b161a2df40b3816d04421f9c3de8531061a0a444468a8e96fb07d4620821718b60a644c78b0d18962df45d8c30d12e6275c3e08c0f0f792df619f87dc964301843f04b0d977a1d92547c21902ca09340ca836b0d4a1a9c447889d18920aaa533c1790f35263e62081f5036605940bc8217053217bc09d8c5b0ba51e8e0d98b7d018a0af219fc33f067a231219fc1f5042e04ec14c8bbd0dd208640bc833f06ca1e8c3b4800f0eb91e8e3d181f5042e310462d813b05321ba410c817918760cfc0b383650f36263c00787b6931f25cc4a747a383ea085c6208c5b02760a645de86e9043205e461d87a3067e0d9403e8109131e299c474881b00c21ea2533c36513271da4030875c931f0d9440b80610f4923a627f807d0212110410c8167043e14c42fa870711f631323d1cc3d0b7e17a4423883d0eee13fc4ae89190de229ba234c33f0276000c00281f5042e1ba410c817918820a642f784690212) (ReplayFast.packedGroup 6 0x284c299893483db07b427443e58fc6302c21a87de856b10d4407429f810206b42e4807980f23024059c42f164501e62ec829e801b003403c85d7155d01e600684a9152a201c2eb87e9142e0bd431187d506a625da006c00d00f2176c4f14079801a282440380810176188c2ed80790f6211fc185830905ea185c3a0877b0f5e15f422f850b0ab22d92006c8070102175405d83e5123601e401283530019009614b802516560c343e3402597621fb2006c95d131e00345c9847f052e187c2be858310ca0094595830d001e299c3e34025931e25743f682f50fb224c44c382ed007e009413b80e7158601ca006c47f081206b420680b3016a003430f835906b60ad4432827703ee3184003806b12e1003622c858309ba0154432827718c20034035800702e607921f2c8070102175405d82970dd6188c03c847f0b9225dc30b83530afa15dc2af835906a6188c1f2835a8abf1d14295c30b05ea1d0a1f2c45f10ca18042e384b107ca01c4032855f0212041c2958af48dd7122c3f7830b06120bd43ac88350f261f6c5de898702a609dc01e810701ce038c003817f0dd6218c561c3e5078d18963128ac2979b20a418087ce9187261c0bf88c3078d2ec617a87d897271f84186881c8e8b1f1c17f874480f3176403c87e2918709dc2ac88c296b3175c3fd4a958bae176441248078bae1fec2ed87b3085a020405d8c0b100d2a4644384c280f317642eb8aa9104a06b403c488d911a20e4280880c94db17243e1492d86a60b12446c50709f62022227c3f9089e211a424caef076901e617a87cf06a60bb403c82c48073026c2318038810302043b2465396b21f22040c88d06ca2e4c0408aeb0c56194c2eb85db00c221241a48aa90f7e1edc23f8449114b22942be86168ca722345c98aeb0c5624b41a4834b0ca62aa2496c88d1726212457548b3885e2062329c8b30ca521263158977085b17643fa429f885e204a040cb93111a29b4424862b0bb2176c5f585db0c56020423f85c912ee0d241a6834b0f6e10b44598055152a1ed2040c5d90c561704411892d02da140c22d85c91026020414f8689110a2a6c25e48498baa21242e48bb094db2f342178bce925b18ac2ec85d7155220941a4892d14da2a425e7c62b0bb617645e78beb8f862c744144bcf8c56176c5e785c912ee0d243db4bcf8bb22faa5e6c5d50b8e21225d8c42f103d2b06378891916e52ac62868503101129262ec8aa9104e18a42bb892c929b0e7c524488d911a2e4c57585d90ed611fc204894d086a1d9a446c5d90bae2e4c5758435111a1fa43f18ab10fbd223621a842f0bb2175c5c98aeb17622b0440188051016223440685771749223644685cd10112b065758b9317620c3421785d90bae16fc2e08bcf08fe2fcc5e6862707d212ac2598441026217e4385870708c2233c46f8373053a093403f8ac10b52116440c4bf3911a2ac45f6c8190b9a20da5e7c30d0bb2204c5e785cd111a208a5d8c435085e2ec440185c9101d2ec621785d90bae2ec45f58ab10b9220625f5c5c910252f4e2e387bc979f175c2ec8bcd07d2189c2e08825174e2e64411853102da140c4454bcd904e2ac441f4bb190822ac44144ba78b9a204a5ccc5770a2a16ca524c51514912e5e1c98400972710cc3fb4b6f85ea1d825b2c43f078d2c1e286850910192bc62a783e10b652bbe1c583c695d717544004a138b7e284a561cba7125929ee2df85c1169529a60b689978b82265a41ac83508be1d62533c277130d298e2bb84e294872a94489875a947716fc5224a1790820c343f449e398d61f0a4e7c60f0819263e4ac87ed062e1dfa4aecbd30eae0c343a2491b94862122006c17f03ca00340048400921329a414d42b7873e103c15b84e691d3113421f48e58a6a2c1a458c395000d228628a83e9076922362df85c1061a2d2a425c3910801211e40e8bff0ead210e19282f506d920c63368ae4905f020c51c47eb8612212a3e2c275001d16562ca836a8f5b13ec611477784ba14dc472476d8bae21da37ec5370bed1bd6167814d06fd1bb601f808d02111ba60b181b68d5b238c52b467786222d32339c8df0bcd193e05382c08c9b05a4151450b88be1802010c0210c9a194224ec2951889126619e838287b705b40e343d7861a26aa19fc4ef18c90ace148832b13c50ac661c86888433180c1b041bb939e2e8a0b2c4f30bae24fc60240cd85220a6a05ecc03180e015204ec31116fe227c49d406d813a2a3c4c7833f177a07d410b82b300da0bac18f835703760f5c3b282b10f821fac3d48179043208840b2824d12520f540ca80bd01990ac604e8bbd05621d921ebc1f5042e0acc1758357037602745de8c4118b60f345618c4103ea085c62d809d177a0acc175835703760ac41e6406d813a2a3c4c7833f177a0acc62081f5042e316c036828f02f2086411081650aa608e45788bce879b25cc3b9428f8f4a140c3ae406d80da1634533809c80db0274547898f067e2ef40fa821705661e6c0bc82190442059412683d50aa606543e08773108e1fac147832b017a01b4066c735011e042204ec1f5042e0acc06686f50376223404e42e9949a166210ac91b17d506ee4ed8553043d027610b81f5019a1bd450b86ed05660f0c14c85ef0276310462d8b6d0b0a02740dd817904320884126853107aa0f3431b83d7042a)) (q (ReplayFast.packedGroup 6 0x118433c8217084e1194312c41f0fe91196267878112fa06e418f8351081e0e8c1e880d102620db4185813b8b921d2a023c4f917461bec2308679042e1bc444e86ef1126133c023841f08ca080c42b87871052189409d830d045e001c22083931729119626789bf11c2280a10bc25702d2278c0e5813110a1011e37d8461083e285c1018a0910ae189436b846501a20e4c1c58109005a001c10b8046942f26fc47081b894271bbc37d88e308c2182c248c49106d923861a8834f00aa0f444704a098262052c4f188430f0e261c3e74a0393e60b124ffc4f909ad278e184884693a3159c1d949bf874628124ddc7a106161d324cbc36d06d6017412783f28c0b181426a4971832a2daa4b3c74b0f0a2566047899a891f123c1b647e58b520de43f2495385822b7c15f494d85d60af411f8c1e925b07e4297491b94aa0152459c36b06da097c1f9488b8612095c4458169108e094c19781cb00b301641f941b9916606e245ac3250f9122ce162816305d522962af879691170c2412b836a83730b14175823f037121962f483131489211e12b8372907f021c5bc447588ea109c409403985a206b418782f90ef21e5c1608c29007202f2416c2d1035a00c428c81e9049a27fc1b54039814e00e2328c133026e194240ac30d0ffd1f963a68ae10e851f463e487bb864a210c2478a568f1320a457087d88e5f0bd43e4470597c2001a37fc9590f560c443bc46eb8eba0c343ba42f792ce1e5c17b87788083010408446e596ce00943d5468d96de1d7201ac04f0242033c00580348c4b029c4c0442d836a0d3c16243fd86160a8a15ac2c9035a05d4615400d801a2d620c9c90701aa02544998006801b176c3d98865085a02bc060800c807307dc003400d801a1d92011c4310ecd003615a819300462bac01c862b06ca176c0068aa90e421f0c23f815b0d1a01843db8b5b11490ad60118aeb069200342ec80390c560ad4167815b07050ad631583491405064e0118aeb007218ac2ed800d03262aa4390847f02b60ad425984af0afa0f2c4374193804600e4575862b0bb200341a489770c4a1cb201ccb350072008c575834907fa080c2ec86eb105216fc0c985c100462bac5248b4b08d3173441141938072176401186eb15d60d241fe8829179a0c6418b874d0f0e053449140398dd6008c57585db0bb2003439687210e5e1cdc01c81930e6229ec39a894d0e09064e00685cd0dc900e61a4836506020c6418b87230e321c7437f819308d22afc5b1897d078e037c0038987116a285400780390e550ff605783fc8dd72bac01185db0dd618943dd85c9084e1eda312c2cf0c491bae00685c90dcb2b3c39540238bb6219401187b315d626fc216462188562012295c16d1115008e4328aeb0bb61764459852b0fc61ec43f380af0a0605b431089970f622574012898f06a62a3c01146218a5617243f087e50a5722cc2ed85c1102a14ac31087bd0f76278c3e1816d16921baa310c52b102a254c4598865037e2bac057891b0c4114ae40a8953116621942ed89bb037e14ac310c427105914ae0578aeb0bde0c2417a852b084e1e2441f87d08a570c2c0df852b0b521d443728353125a1bec2818621032a19e460d8754907f0d4c14c802396c6008c003481592a622cc4328aeb0bb620544238971107e1ef24b8c7f7136610c45588a691011211e186830b1726278c4ae8025131e02441a98abf108e266a416c9d114d220b240ac5ef12a6176c40a897114da1eda40ac5c9102925c643289b3086217244014953916621942ec8823040605b428185d912a620a4186899692a705b42818aa90bb2265c185830905ea1d343c387cf012211944cd493188621f7a3f2c4270fc922ce53c88b2923700944ae898f06a624c4011c987011a008c470c14b01a122ce43285db116617343db8815136610c440148b38bb22e9a432c00d0e4d20fe2818a68895312a44c34835835a2f12403c2870b791fbe0d68bc503d11fa60b68ac48fb700b406c47938a2e2e6a3acc31f06d91d160468b168e73034c06c80ad14e10c9e193825506d51bae2df8bdc8daf11945ca44a984fe052c36b4425811a001a20ec35b116d10560d2895287cb0f9420a842510090f96409841d10050f46016805481830b445f240b587a216da04cc56509be28bc306408186d602640e14079913a08ba006c807001a175c2ed83e50c5601e454a8b1d0f7d01e62ed8081001a0f94403862b017602d423f8079018102d605a8aa887cb176404085d501762824254882b18161ce205ac1ad06920b3415e40798692186a006c0790bae22cc03c85d70bb61efc40384a9152a11fc0408409081a0e8c05a800d0c4e14841f489cd09561124525400d80f2175c2e4884107ca20dc006883f109e1baa1f2c0790bae173445942b58c46185a03cc079141202ec40385db1552030623f8409073e238203cc0c1010206b403c8080853f276440940c18bb202041f285cd15d60a7c04081ad001a1d1460580c10aee223415a87930dd61d62060c08115d600340d6829f0b9a1d146058807174a03043acc43510190306006829f15d602040d685cd0e8a201c23f861f063e1d642e087db14261c2c23088cf06da030414e47db95d6003404081ad053e17343a28c0b0f2710d440447598102302c15a47458bb20204414882303da15dc41384fb0dd7) (ReplayFast.packedGroup 6 0x94048806d1162001c013817f007e00641c98a6888eb17a450984910bce26ac11784b9092e123423a4697892217e424684970d2e295a248c7010e16238c230849114ad2b1614880e48133260404c4ac389de134a557c2910dcd2a562f7829910ca001a547c83f05492a1e0c2818702ee1e5c4c0800694f70cac37786fb111e118446782b306d603340ca824d150d26962e587948c0b0cac302465b8cb6028a302c6051349214642887f694f329e45d14613911e238c30986d290a321443ee4a7991322b1a53bc7ff0bd21b9a367c2eb0d9e0bc2538c5c70f1529b600b800690a3280c4288a4894d310c44074139827211144514a498ba21e6a4d3c93d073e269a42dc79105f61df2428c0471492085c42d88509493011c14b8a03042e216c3af86eb0eea0cac2f485cd0ede292443385e70ee210c42758767073e2972524c5e90656284a42dc7b310b61ffa516c5030bcd216e195830d145a0704385848d045d1b3e09380ec8c0b181436785c313c91b3e2b384f515a61b3c42d4a45815a102a516c32b03821c5c52b46058d261c4c34a86d1033213d43028ad2934b0cac2b3860d0e2a1b444d24865810a038c5b182f103f207c44328103020a010c5b84a1d8a822a3250bc0e318260f1a48dc2eb05da07e40f880df10b2246a4e7c229045a26ee5ab82aa8b130c2c041858906d926b6471888f073e104c4d3c0a105520ab40ca85c3135a1822101c0290405260604288b084bf097c09b837092a7095c187836a91470c4c45149158106220a451c8a3045d238618987fe873300441cc409d84ae02720e0c30d038122c6054898090cb04841b0485784ae2dfa3f2c05f07e51eee0b584c08e8b13e43a2474b86560c943d747458dde224c5d0462582de130215bc1731459011e023880084070e540c58744808f0adc02382d10406009c01585d10c4a06b45a980bd0daf029c15a80068c4b011c101803107461b5a101c2b70ba2080a1c8c2d107220eec48a82d10e95080e02382d1056e0e4410182d1015e189403346d7940a080a312c93316f10e4604380a701a90ade3fb8047056e238402388b1015e28141d188650dad0ade0238625056e011c3f283a50f76080c20f885713762094524803107221c1c41188df10cd1eee15b87e5074a011c168841f0406215c41487a1104a024401883910bd20c343228bb510461eec2778827122f14cc43b47e5808e0b440578067140a24cc1d180310fca280a470c9a71163107c3f1486580620b440c947e5920e2ee236bc4270fc10ade36b82b68a27144c48b89428daf011c312c9a70c490ade2e385c9008e0b4436b8203015e0b040ca82b68f7700c429089cd137a29da1c8c3910a3e0eea3d1c9cd03d11e2641b851f07761d2e20a88b0856f0adc2778c470bcd1c160b7892e8daf109c40b4645814e021406a448f883e208a23ac36d0d4a1a9c471886b133a0a6a232c2610db906be50e80d6813301b400340478fee1f743b281af008e026416580870126025c15b8203015e1c1204cc1af008e085c23284270862107c2f384eb0a0611d404885a901321e9c3d089b30f39026609c809112ba1fec2348089012a02bc2078007081a11cc59687a301320c7c34b447584061f9440c44658df61bc436b8461113a280c048809501121d5c3fd873f000e0c3411787a3063e123c23242b7884e20620d7c765035e0adc101841f0bce140c23442b7835e10c42138047015e19142f382b7127a200a0d7c1af0e960b2c03385cb0dde238c3c484270ba211d419287cc8e971bc444e86fb08c21bbc47181af0e96219447086e50f7523863a585c9040521963cb8ae10f411d2e37788e3035e02bc10b86e5084e1fcc20684730e961e5c59487aa8fa310c43f8474b8df6118446786ef11c61d2c2e687d111c11d2e378889d045e1ffa0d7c1af0596019c2e88202835f011c0d7874b084e107c2f386450a061fcc23482b789d60adc03347e59366200a3a5c2170daf1bc444e86d710ca1eaa36bc6f1113a0c2c36b42b7856e173455846458bce140c2138bec835f107c3a387f5130a02bc50b842d00aa052c0688063139e040a023c7f70fba06bc50180470c8a01f404b80910e961f9409c841f0f9e2ba43d048a585f222923a5c0af17120afa322c1af14060fe4023821700ce17443cd864510a1183e20f87a0835f280c5228091012e011c2678217035e1d2c20f876b149221cc5d141af815e0b044a9840d035e307c3074a6789e22d12522c047148929264148bd10e9929160338624945f0c243264a09883e204a501c4270fe5019e05780d501a6019c4934047808e1f724dfca390f91011e0238427059626fc3ae879f0f2e0c9420f87a1015e10342e4847317461eac1bc8a56937f011c21382170eca191601286450fe51eee3c487d1045d19165d186f1113a1bec46784610dde238c37b85cd11c208bc3dd86450fa523863ec883b02da26c2428c41f0ed5085e213813b8b921fca023c2cb0f361d942138ba30de2227402380c5042e21442678ba30df6085c230813b0c491d2e20f89ba82771d2c09d813906da0c7c0dc474b86120c2c39e874b012a0224003840d03ea183e30782f0842f02443f94047808e02bc312404797461bc444e8047042e21464ae87470daf2f443ff44658df6118437788e314ae0db409c8756842f011c27c8ba30df6))) (q (q (ReplayFast.packedGroup 6 0xb5c2e784a3171126862f386fb08c2303c43b46dd8bd20c4c46587010e161c1c471846111be18241b586738b26179a31bc0e9063e0c9419586730c6e1b723bbc03117d51b7646b85e70de2227405b87771062179c378889d135614cc36e483186ca073437287230e86216c1648b7e839b06fc41882d112b21cfc3bc814f1862255c55f8a2b039925665998b2b166920c638f87190e3a0b240be8ade8eef1c843ca82d717b91b763fc85cf0f3519ce074832b063e17a4465870711be179c31bc4f309f6181423287bc8c0b106426c82d113f60af42cdc1ad10491366215873313b2166c39440e98ffe03a43fe84d90c0a1d922c7c6a50d52238c46f86090b1e179a302c30d17961aa446f8a6e89b313643b244f5815e233226cc42f04c20cbc196832b064a0c342f488d7091629bc2848a330df61bc429b8461113a0dcc46583f300ae1ecc3a38781130e1f22074c0e90ffd083610681ca81d303a43fe41bb8dde1bec47184611812182a074c42f11ae06ec3ae871b0b9e17a43b780e909f621dc56b831105f60c4c220875b0ec21cec52f8ae1029e0eae0368b2e837717a430183650c6e235c13081bb096e29bc28486ef0df61bc437b88e308c2227437188cb016e0eac304860b06d60dc42b2847305f604c427a85310b9e1c7c3cb87790e7e2c3451583df089a117449683c6875702dc2f488cb096e0c7c19285cf0e3e1e5c3bc873f161a2afc0a78a2b1862073655683de837709842f481bb12e629bc37d86f108c2246444e88cb039a0eac25187a4875717a453786f1113a232c37b86e312321bec33c84610dde238c13089730c060d9431b88d709161364304860b06e215942b5847302622c0c27a8533106e0fcc4d081c9032a13a42718527073e0eac25944f595ae167c2208ad489b30bec30184a30e621f4c61684b1863e0b2c5998167131d128e29984ba839b02dc2f48877094608bc1b585330f7a110419287a50e621d443c589590fa506ee21787ff0376180c1b28637039a1ff2232c5cf0f2907360e682e98b9e1d720e6c5670bd2235c27a82610eee179c37786f10dee238c44e86e315fa2b4c57b88cb0b3a0c7c23983dd0b9e1c7c3cb87790e7e2afc0a78c31155a12c20ddc42f037607343ba8605108907362678b6d0ff21ff42f48567106207341b386090ce61c4a0e6c5330ace166433986e08377133c5b681bb107621142f3863b0ddd06ee46b81bb062611940e687a90e6a1d5416580af029e023c06941cd899e2db42b384d9039a1e9462a82e8839b0b2c0e644d98e36098436e41cd8bd2133c5b681cd015e0b0415f8195063e1362232c9950832119236ec73105d3179c29982e8839b073438d44658ed6208c3d0872d04c20b2c36e41bb8bd2133c5b681bb08ca1dcc3d4873517460b2c03386f1011e2274465875488cb17a4418876f0f4a1cc423282cb015e2832418c56717ee098441841bb8bd210643b58823104e14cc0dd4ad18386001a418c5670a6617a44d58b6f0e02098c12a889311c62b44304832b10612b8e2988ae296cf116c2ac86008a0b095c0b5850513b90e6e1cd8143002e276c4f844c586262d9c39f806d029e28ac1ef844d08ba302c1e3800703f200fc2628c3a9837044c1f94c158e021c2c47184611812295a607c59106d50f7e0368c208387038c6058104803f06540e1401d803a007c1ef4c0b889a117450b46058c0a1f0a604c25306da044c459421589ea08523bbc3110eed2ffe130825317960dcc19783f295b302bc20b8828906320c40ce446584c22b620e6c7370e6a1ccc232873081bb06a40e685bb0b7a15042c5402f8a42273401781a903c502c605880dd00f500be29089cd005e01525f9c03117652fb6018890101aa02bc1d24beb829e023c06c4bdd8bd202dc465877b16fe1d025e7c3a5120102b6290803103ce07ac11c89cd119202b406b4bcd805603625dcc25d16e92ed606b81a911912ec646480d6974f06d41af483f8b962d6212dc30f026e096a1b7c0af00ce24cc41f425b84b60dba5d2c8090e922fd45bf878297430e9441389018a4224025cdc823172b24bc0b388ba97131d443c58b7f82fa22ea05bc311016d232e18988ca96e3004c0034b6f8ace13b45fb4b65804e03625adc77513f62d6620c8828842b05ac29a821496af00c42908b5c969710643b544f189e227f25a4c2bf015e1dac5a2c9f5000d0026004801516b92cd642f889b0eb52cce59582a501260af41758163000d2cae05382be965317a434d889d133e08242fb4b238b8e1e9258ec011072d2b3e61883c691af0d943018019159d08a6114822d11ad2c5e2a685bc929715944a54adf95be0a9257ac01f0a1a072a575c24311512ba61cf87b895c31cec3ad8adf80da022a261c4c30ff1135611984d49147111c4514a698a9207e410d445388a630da509ca17000d272e0d688da931f0c7c1b38b329177023c152401980322002458c5e9155d2146341870111061a5e1fd822e8cb70cac44788e313960aca307c36d00ba08b458183f2892f05cc0d381e488eb0dac1148474803300643fb44758cb61942234c08307e5011e45d88ad127500663ee8a030ba2085c50180470032183c3d9832b092e107c414847508d1125e1868491883e20a200cc79b1406011c10b88510f66006419587ff0bd21a5a246ca770ddd0066186895d131e) (ReplayFast.packedGroup 6 0xe437280410ce60dac35286a911c6237c2f38419155a10ac28484f309f61dac2f687670ee213d43b746738b1a02dc13086d30ec21a0c43585ed11c61bc433986088dcb172c2fb46d38b1a09843b085cb105e3152360c36d06d6017460d40dd83a203721c8c03107211abe2998c3e8cd30c4433446998a321a622fbc3650bed184e00686128d3f17844d640dd835a03721c8c5d10721196e006865a838300340e0466b859a1fba334c31314190dbe165836e8bbf177c4584035825600d231bc00d11e518461658b32867f175c19f460585962caa2fbc0f11149158e1898a3a8a7b055c2b144d9801a1b4a212c00d0d810e660068a6e86cf06fc46342b986ca1b9214cc3d30731073611f86e8833b00e405b85ef11ae1c9c2f386f11232163c0ce828d16e6073439d428d8bde07f40e6c45f05320d9a0cec0b70082179c37d84610b1e1fac3c0417194560f7a01cc0b702e206741858adf0c22172c27980390f4d06760b884eb008202dc46b81c9033a0b4427984fb0342020c146836b0d4e18144358351069e0a8c02a88c902ce00ac0e68bd8851b093413bc5c705a213ac4278a51111908561688365040e1fac353860510d60d441a782a300aa23240b3802b051a073615c80d683430b4446b84190c0a0d441a78055119200ac06b80af0b961e820cec4f309f613620b8c0b700821c9c0ce81710616172c01c85e713a21e9a0b8c0b7008206742f386ef0df61bc44718461119e24641b5858f01060a742e186090b22233c04182a308c20db4099836b04aa098c12e81bf009a19a425d8170833b02dc0ce830b0b1d06762f386fb08c20dac1308764808302dc46b848b0c060c7c192832b065a0cbc0ce80410e421ebc3a0845f029e06843af81ef0b961bec37b879508c21b8c062877b039a171c42640c596c6231406241cd861209741b987e50b3e14d42e38c2c834314242f386fb08c219e43a08b630e42122c2e5879511161dec46284251235010645a8041033a0c7c05b81a109e613ec0e682d113f6277c1d2891f0ea600c45b18788839b171c39841a1863e068446b85e70dde224c0e68309042a09dc16f853d063e10642fb42df85a2277c3a98b8703f909de38c871d16c630c44628abf1186001a0e6c5e70dee1b8c37d8461063e0cbc19688d70916073413b825d042a1d1c16f853d92ae0d9e4c3831d9456295216fc25d0f0109de24581cd06e60fcc02b88b683f710643a641cd8e322d8c6188985039a1c744be88c5157e001c1e3817f0ab2015413b89f0839b09741b987e50b3a167c2b285670a6a18da0d0c8d70c220b444fd85cb13be1e9c568856709e61bdc0e686e317722c8a020c0411169031637680068083067418f80b711ae07242f386fb0cf206840208309042a031438d873b0eb62d8c29e40c591ae0c7c0e485e70df619e4020836706ca07ec46b831f0612031410ac45f08b6112c47b873c818b0c2418f80c503fa2d8c29e8a7083fb171c3a840c58612179c1b386fb0cf20c7c0b68b8d032a1d1c3c0898f058a03144cd41fb852e0b7c15e85c7032a2e343984041863e0bac2f786110b961cfc3ae845f029e30c45b189850b8e1e9410a805700aa07ec0fe8a2b000e01041e3421586ce0cbc196832b064a2b94263866d0d3e0c7410a816b161d068646b80b7063e06740e485e70df619e437b86e308c20cbc196832b09162a3c0d08af68393142427d85c70edd06862f7848b03421cec22f82ed01c6072412e875b0a7b2314003808d1335072639d837307e61f9402b859f0b8e1dbc29a89870eb50686130837311161f9402c859d0b3e28fc0e48567034219ac357853c95ef0a5c1b287190e360b7c1768509057a037c17585e7047e1bec02a846100ae2ffa547c19d065e0cb405b88d70916184454786fb0dee118437185cb18aa1d741b985090e7e0fcc3f280570b3e261c3bc853516452b7e2848ad58b961d72429c7e50b3d06760ce8c2e83df235c2f3841909d6141c42688530f7207bc3da4aad8bce106427987cf16721f520cec5950e4e0c2c18f8aad05a227ec4ef8ad10df61184234831f0e4e0b444ef8ad10dde224c0df832d06562b94336819d15aa13cc3994ad589ae1cca568c5e7083213cc4124aad816e2a3c37d830b0106233c151876502da171c3fc4a8f8bce106428484f30a0e272e3b5877113661d9a308c5cb0e3d165605b858f8b961e6a234c263026e0dca0f7c03113ce0e7c1de81ab03b21842089c8d70916159c27985e70dde1bec4718461119e1824306836b06da170c089826304aa11a414e40b7816e1ffa0bec19f093903a63c8817d05ae2ef454740b78ffa17a405b830d01d207bc556858f07ad03a6217832b01d21ecc18f85950e671c9c36ec9410ff518de39989cb0e6117de38e89fb0f0d16562b384f307670ecc2f3420382fa1e0205bc42f0bd203a431b86dd0e4e02dc1018a0d03de2ab42fb858f8b1e1652556c7010e16238c23089a18c12164c1b541ef8bd2179c4d081ee941b0d9417d86e510b61d0c16b8b7e840702dc46b86dd141a13ec28389e10e7e1de43d2879d029e01b41018a2b15a102de18880b693c30b5c2e78b88816f09744f080b6941b235c36e85e90bce1bbc37888e3113a182405b8565141a1cfc3bc814f00da28ac1ef8441089a11742fa83c70a6224b2506c6dd0bce1bc444e80b71232)) (q (ReplayFast.packedGroup 6 0x20dc4118809015e019c5a08be116f107f619282fb0375002639381fd04ee1c9c2e781fd0072175446b80b7063a098c267876506de0e94004849309b313dc277880889271d942ea85e70de2246444e8ba50e8e105c5cd43918e761dbc047814f17ea0a943ad81c316690c7626785ed0bd20c743ec400997da1484004839084c7098c13bc2770ee9098e2e78262863b1064215831d015e0dbc5008767069e0d441e88bb0863b1dac4028031174109de1b7883e84c7175446587070832237c2f384ef0ede0dbc41141fd83fa2e8c378891911c2173c0df82630ffe0bec3e98b950e85098e13b84cf0baa235c188894d069e232413187510f16023c45d82c980da0a760e18b8284c72e543a341fd8b9e2e8c378891904c607f42f4827790762e543ab41fd84c617545d184f911ae122c13b81fd0fa60a3619281ba83fb06ec18f83250fb21d0c33b877d03fa22ea13bc5d51746098c0df84cf11ae122c0dd831f1299098e2ea8ba30dde098c2e18a7684c72e8c378889d11961ffa106c61103fb181444d41f7911e238c24e8609046a05f42b786710db507be41480af0e6d00e6217803883931f242f68b04833b124c3fc412f8592277a089c2c917c900e62ea80388083280415e859b0ed500e62c6804103de083401c86a50d52223c47188df0832179c0ce842b09e609da07ec7d50fa62ea43e54039841a04bc46b848b0b1a010405b81fd08be1c9c0a780390b9607240fb8291022617b417a828d064e098c38b86830d3a03f2146c5ed05ea26820e4c20d13721bbc47181c916021f220e4c8d70b1a01041068039091604bc4dc86ef03921cbc131c8e3111e0dac1b6826304ab0b7c1f940398b1a02dc02088d7091600e4097820d033a1ebc37785ed11c62c0430586c105ea26920fec3650b521d0c37785ed11c6182c58086c10b9607f2106c1ef025e00e42c68041016e235c3018365041a1c9c14686a50d4e1aa444788e310d6237c2d484190bce1eb40a7845f0856172c279825509b2028414e83090ad6157c538429d85220d9414e807d01a6034416d80310b8e2232146c7270c06235c2c680b7008200e41b2831d029e117c14684fb09ea0f7c53844f58fd61322146c58d016e0c7446b845f0e4e053c1068603008200e409781ef09160d944dc86ef111e0a3427a84d9014215ac3c0855f90ca01b42af456b87be1d6a27ac14f0b9613d22afc007004e02344b6428d93721bbc37b86e311c609743f583710abe0a342b585988abf14d4264c5c70b961e9218ec12f0e8d0a364dc86ef0dee223c37182df10a5083630188d70b1a02dc0208039025e0d943a08721033a053c22f86fb134a11843f583df0ef507be2c680b703de14244dc86fb0de2118448c85cb0f362c242c841fd8abe1cfa0f7c261037e04bc01c88d70916163402080b70c060d94146850913721bbc37d86f10dee223c47181ef08c219e448c86e306d60dc409882df00b208340e585cb063a13d45b98a71099207f227ac73f0ef2132622f83df952a02341ef431d8e3e171c56542df821e2c0c2e182ac841b1f9402c820d0b3d0a362c680b70072067428486f11232172c3ca8b7317a509de1468855160205f45798276851b1f3c3e589a70fa909de337863d014504be2c68041016e04bc35286a70d52223c471886b11be10642f3842b09e606742e58255042b020c10a42558f421e744d387a6833b179c28480390b1a067210ac30b110507be471888f0ad6065c4dd412f8072163402081c901060c2c1b5836d179604cc09787170e26233c46f8883033b1c840f7875e825f095413188d709161634020812f0b26183420c8656825f0c2c041803913721bec46788830f6500e62c680410e4e067401c86a50d52238c46f812f11be2ab42f682930b8904be2c680b7155a10642e585ed15fa10ac30584730dc900e60ce81c90e5e00e2089c4fb09e900e62c680410e4e04bc05b836b049a09dc2c6804111ae122c01c819d03920dac12a836d02621c9c09780b70226179c37786fb05ce238c467821508be068441684c90bda0a4c07eca3901fa0b920d0c1a10fa908560d0874283ef13ec59141a18bda1b04305419d8e4e04bc16880390b1a010405b88d7033a1aa446f85a91372053c4c284eb09e613ec0fb81a106120854603807d179a01520cec8d70b1a02dc3938039025e01040e487eb033a07de16884f309f6141c146878b0f061cf43c680310c8a144a0cec5e70dde224c5c2819d08be26143c0806d12fa0c7402a419d85a21cf416f8753177a25f41a88055035a07dc4fb82c0822716340208112825f1634020819d025e1a9435488e311be2ab420c89b90bda2bf421584eb0a1218243b887670ed61594510412f833a00e446b848b0b1a010405b81c9052e04bc17a868d155a142437889190b232dcc27ac5c70fa504be1b5836d1796098c12a876107e61b042f682930c1604bc08641c98b1a16520cec58d016e07240ce40398e4e1634020803909ea164435286a70d52238c43588df1372106455684f309f6141c2f6860b08e619cc41786e58f421e9c3ce86d3815e104a339c36f0ff6201441181ad0e1d164639384f50b1a02dc01c86e500820dac126827713721bec4678591010626fa2c8c9b90dde238c37889190b1a02dc2e587970bda18245d785650b2206b446d84bb0f4913d62c680b70e4e) (ReplayFast.packedGroup 6 0x2d9c20bc86f0c010dbe18f85cb00721ea4131875d051e0dbc1cdc62d0735022e3d4808b0e7d0e6e3bc839b16ce2afc437439b95661de21b7c5d50bce1bc448c87ba811718b42858c310a9e0f1c22f8c34803f0cac18f81a10baa0d9404584410e4e007c40b87b7103a17a41cd879f172617e438388df0bce0dbc338439b8656007c3db83250f9a207440b87270342022c220831f0baa0b2c20b85e70df61bc433c889d17ea08bc2588958803f1c9c0d0808b08820cac2ea8603016e007c61687c30bd20e6c3ca830d075617e43a08707083210ac226845d11be1ee43da83c70bce2eb427787be87371d2c220832b063e10ac3da839b06220c4c55b877b0e82117447b439b8bd217542fc85950e0e1dec46f86c70bcd007e2ea80b70e4e06840458441064a0c7c00f883b0fa617a41cd87a5061a17e438384190856237c41188090bce27ec05783e909d61dbc5d18837018a104a1cdc31f059602c400487fb025e1dba00fc325003e1f22106c325063e0b2c05880090b35007e39381a101160c7c106801f0ffe175405b826308820e6c38388df0bce13bc281828f08321dc41d5876b175a2aaa106c7270342022c220831f0baa19c42f386f1113a08343ff839b8baa02dc11786ff061a1312106c1a10baa0c7c39386710bce1bc444e80b70c0a164c16580b1062600240c4c1890ff506862ea860306ca006446b872a8117022c3fc40c5815e12041cf842d07a20ef2058c2cb001202c2045c31f06ca1c9c0d0808b0572184437f80c512b9022e0d0808b0e4e08343f9436f89f625bc131881a841b0cac18f85d5016e08343ca874b0f8616543bd83ab0e8203160a780c4841b175405b820d0ffe0c943e4831f04c60e6c1d5836f0a061d6c254873a86df0eac18f82630baa179c37889190f022afc5b9873b029e01b461883c700860dbc084838f14510eae2f488cb088e020c35b439b8bd2175433b828f10ea232a106c5d5016e0c7c3ff85d50bd214e40b8887704c60a3a0d0c727064a1814106831106260eac0d0839a87570cac33941a1852e0c9418f82cb10620682106c6050bd2022c393832b064a0c7c2ea83ab0f9a1edc20b88770a72083220bc4ef12de04bc40c43ab8bd20cac2ea80b7082e1d2c2ca877b0d8e179c378889d11960eaa363c4eb0a061d7c16b863d8062251a2cac5e90baa14e443b84ef0a061efc3af803108322ba44804417863e0b2c2ca80090c7905c629c893b02de1b1a045c7f906ca022c20b82b90dfe3004308817112b91b5e08481c31621184637f820705721eac1898676882f0cac2e287f30116184419287270f921ffc2ea831f0ce2179c378889d123217a446586770dae105c3f846d78ce21b5c3998b730ec91b5e497816d0eca1a364fd87f48cef1de439f8171829e01b40b8461186560c7c30886250a0219c43da46258baa179c3788919113a2fd431287aa8ce313bc2818501101625043b3408b865619c430283110626022c39086738e960eac3bd408b8c0a0c4c1888297064a0c7c418808b0e560e6e4b387cc81170c9418f85d5016e022c16581a1801202c44ac876081171c8c38e871900da0684045804306de154c1cd81088c0b0cac18f8737103a1f0c165800901621812338c32b0b2617163da842b0f6d0eae3a0814f011e297c1d545938b260c9418f801f0e561f34106c20d0f09007e20c801e8b371f540978760803f0c7c39382cb0b2a002400f4593865617542e286110b261ed42cd87c28b270c7c2c985950c7b106400f4605908204bc3ba401f864a0c7c00f86048c23175439b859b0e51007e39688290596007c02046058e4616543e745c58baa2074401859b8bd214e428088768b2b0b2c50045938baa13bc00485e705962f9c378456b8ad61e322c8c77b0ad701b4509455f8b9e1e8204dc09b021113d6003806d0f19124e44d879082730cac09c436f87c6154c589431d8a422522164c521139a258a15ac147176d0a7604a8b96851b0b441a8834f139a232402a802b14b6035a13bc03112020b444a180ad0749098e168803113f6277c5e741fd8a3600a41ca8b5c83f7154428541b3915e23bc56341a1957e2b3a033c3650c06019c3b281131766009c36b418986ca180c03380bd0b9e0e4205ec1ad176600ac05e4067811e021c049873b000e145c0d682b502ea2f6405e402f8b521064215808f029e034c03380a701561dac402885f005d05e62f485d511961c0438384190856238c46f85e709d61fec0bc80670ed62fcc4024179810e024c5a4831f0c121594596800681631ffc2e785d50e4e09dc2f488d70916007c05887d3064a0bec0dd8262816317a42ea860306ca140c2f386f1113a2fd40d081b303f607f445d81790312001c30280a701622e9c5a941fd8bd207f43a141fb90b60a343be41b3811e021c049873d000e06cc0bc8c2a83431bec23086ef11c61f5419282fb0642068200fc2770baa235c24581fb0ea2023c0a782a502ce0b243c5801f0df6098e2f3850d0832098a00fc67908c20c4412b8857108e094c18f832f00b2007c15e41fb84ee175446b85030bce1bc444e8bf5053a0c7403385d50a06179c378889d17ea0c7446b81fb029e0a9416488dc863b023c04380930e7a001c0d9817914c10a763c68753117601b4047814f053909de2f485d511961c1c20c842b11be179c28185cf04c7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10439385d5034202dc03387ff0096175405b831105f60c3405184ef0a02070c05e875d0eb61dc43b0873b184a2b840a7806d15561b5a05ec30d062219a406e873f0ef218443d3844d08ba30941e340a380960c3417d83110bd2175405b85e70dde238c52b860908e6159405e842b0386028c3cd80dd8062148416b8777128e1cf205ec5650baa179c378889d12321bbc449830d05f60c4421580a3017a148401884d7125e06540b381e703ca0b5c13c8778817b1e7416b8ba481471d6c3b387610e760fa40a784ad05922aaa025c5d5016e1ffc2ea8039091617a405a85e70b5213bc280814f00961a9435388e303ee21ac44e8a5717ea08bc239844107f60df444181c28097175405a84190bce13bc2f4803906d60db402e80bd01921c5c32480dd009608a409e80a30cb2198206ec05d04ca19f4340866d0cca067c09e810f0551032602e8609160608b406440bd86d60db402e85d51276093c380888f11c6095205ac5e90baa1bbc37d88e308c2295c30480bd06d5019e03384eb09de140405a80dd05f20c4c18587d90eea210407487aa81bb060c245836b06da04dc09981190baa17a401780dd0e0208b451140b583060c3c05a81710231060e353889d005e04663ba8841101e1064018836f105102d6187848b04b60dac1b6824d049e04cc06e87751082203c3d583e900620b5c48081e903d62d7426f8183016903762ea802f08321c04471865714ad02762ea836b06da04dc09989cf0cf5019e2ea8066809b00243d940418e4e175401c81a10916140c2f386ef0df6223c47184610cf20274020804d01ba1ff43a387810c5a07ea06ec5030baa05ac12b81c506e2072c0cb82df00b101362ea85030bce1bc448c80390f821d0426287b50fd22692020c1a10e4e02742f785d50a06179c37788e30de2246437d84611126223c01c895304be1ecc56680410c1218342e182ad055604640cb804d0daa14ec25d40418382010418580dc8383175428185e70dde223c37d846104be1bc448c80390b860aac0cb856f0db618fc0998afb06e101062b285d50a06179c377842b0df611844a988e30072182c23987fd0c5a06241f484b3095604c42258371049a01020c4c5cb0f3903762ea85030bce1bec230825f0072094c1b681330db1027606e87b30baa02dc3ff85d50a06179c377889311c6223c566848b0df611840c4809d0382295c17d84730856070c3fd869f06a310643fa42c98a8624b20e1c7490f3a1f2c3c1880b029e023c03681c3184a001c01f88d3021106262ea825306da0b7c45940dd8baa140c033c5e70de222743ff802f8bd2232a004c7f90e4e00242ea8039003e0684301802f0dde1bec37888e308c2233c48c84b101ba03140c4819100ce0c240bc83e9098a1cec18e873c80cf00e4164806702f10b261b5848b02de093c14d86c113390646280862d032207ec3a3427796ce29a420b4191898205bc3c0418980720c2c089842b02de019c3f841798c5a1d240fd87828227020c1fe40dd81ba172c3ae82d108561e741f48521006209dc4a482b516ba0b2400b819081bb18b437889190a0603742e5873f08be2acc3bc816b097e14c428540dd837e18b437d84610dde238c01c80f112a6172c3bc855101ba019c2fb8b670c020e6c1a8844b13b60f1c0fc8a69031e1b3a06ec42b0f39019e1f4862d06d60db4126813111fa12cc22584730c1a1594020ca1d0b7100be2f384ef0a06140420c802f139618b427582d100820fa40188277056a03743d1402f89d60f34427888d104e06b448740258a4216ea004c7f902261c9c2ea80b7003e06842458365005e002401280670dde1bec37888e308c224641b580c502f21f642f6860f0c1102f611686c080cf17542f385a909de140c2808419139613ac1688041006209dc15a8b5d0c8a0b24536404185a2140438189e9100900262ea80b70f360b2c05880090596019c3fd402f82261c9c2ea80b7003e0684245802f052e010437786fb0de2238c2308919018a05e43ab8775029e0b440c486ff00da28ac0e180bd17da001c407802715b2033a0c4c77506d609340c484ef0a022104416880e83131dd40a782970baa02dc5ad834f06a201541f78a83007a18943c841798baa00e42f4830d02e204be304836b06da08b402e8b0301930994064813c818b140c5b940418bce13ac27785030a02106406282d1008103163b887670ed60e7c1f480c5135d00be017879a80830a34020402f82261c9c2ea80b703420b2c0588009025e1c1c46f802e825f02c416585d5016e04bc0bc87571082023c05e417985960622097c3910ee9044e39385d5003e0684089883b0bd2232c20c87011046238c0578a650c15044e2c985950baa044c3d587970bd213f459b41138baa02dc3018365059602c4004817910821dd4089812f01561bcc1af45938b2616561d587fe8b27175421687ab0bd2232c27ec41908561c0438388e311be182c2f3847309de1b92216c5d5016e0b2c058800902f21dd44208517051a04ba00fc7f30656007c3d9436f873e240200fc3250f921fe40d0831f003e1c9c2e5803912220dbc04584b104c610b4262873b0a0613f2262c62d12d512c601c87fc86df175401c831f06de020c18587fd07d2098c21682a310d61bc42f384eb09de140c20c87710ed612a606286d2885b18b45218551157e) (ReplayFast.packedGroup 6 0x10643b580990ec20a4c03c822f0e021c2c17388e308c2267c52b836b044e1b0203cc5d508820fec1be8a3908e61ab434140678012007c39381a1065601e40518067005e106404040a3864a1d2c106879680f30eac033c32b064a0c7c0258727034200242ea80b7003e106403387c9065607f43fa80790b5202741cf84cb114226cc1c6859080f301e4377409d8b522e8c4c084f480f3224c471832b063e17a43fa80790ef602643a040798baa02bc46682c5032a27fc3fd40678ebe019c3b0404b8baa02dc00f87270342012c20c809d00f21d9204ec5e90916175401788a302661c04385813711c6118452b860906d608b432b407990ae1a9435386a911c6227446f8a57045e16a42398441029e0df2025c3250f92106403c804a81031c1c46f8465085a1d743d08ba313661e9a025c32b0012119418f8727003e019c058804b0f4101e600f8079005e020c38588cf054605a43b2407986561ecc20c832d065e0c7c00f87270342122c033816906a202bc03c886b113a1a5c151407982d2095c353867513c6016404040678ed6012e4d980af037101164f387fa803f1ffc488801f01d2175405b80090a3a1c9c25b81a109160e9c1f4803101461064022804b00f2019c16b8041030a02b43c340678a3a1de43cb818104f20a540f28067032a19241554079883217a40df80390baa29ec42885e7111e196c15981f7032a03f2025c5e90baa1ebc3bd82790082019c3ca84610d3a0a4c1b5836d021a267c072805d044e0fca022c1a10baa1c9c00480b701d2106428e803116ba0e3448081fd0bd2007c0df80390c060d940228351073e01e4025802f0e020274385404b837e1c9c01c8009096e068424589e1009616a404c877880f317a42ea8a7b158a21442f385a911c6196c52b856b08e623a2022c031120214745ae838d014607f43bd87b90a9a060413c813d073e079412283ad037a0d8410e806d009e011200fc7ff0baa02dc0048179085603740d0848b01d2175405b872700f206440c18031120210640c4848b0baa02f42d485e7003e1e5c08c8295032e1c5c388846116520daa0cbc5e90baa295c304856d09a2224436041918f6605e6393800903422444051c2d10a3a07f401882b5082a273400381e9014e2ed203cc5d5016e002428e8727034205e421580dd0342175405b80e90916028c20c81890342122c39380090a3a05e40c8818305c20d440fe860306ca02f42d4814f13022a1c0038bc906c2042c240899706fa1a9c22080788323068439380090a3a05e43d940a383421c9c2ea80b7001214740bc842b014603763da81830193173c3ce40a38342122c07487270baa02dc00484190bd200c448080dd06a20e7c0c180a30192062601788a302661c04385813711c6118452b836b049e195a064c0bd0b51028e28e803116ba0e340fe83e905c2053c00f8981150e1e9c00380c906fa11e424080a3078e273438a853f16a216dc36881950aca136a0c1c5e90baa0a44373885082f30a344fd8263025d04f613c854d0a3a0fa401885b71202242c12384df119206f42c583a5075a001403683c510f60bcc1be848101d904be20c862081d3175405b832b063e1c9c0d080dd883210ac06e87b513f6201206ec2630f65032622683c703fe0baa051c51d08e611e42408607078e27342b2853f0b6d022e1b285cf1801019e2f4870b0e2e26ac4a58608809b12e44d5404b8baa1bbc37d88e308c204ba020c2d70a4218f2004c0090fe5007e16b877680131fe400480390342180c1b287270096019c026808b019218b42e580dd05ea007c22f8ab3186a18043be8a8d01ce10fc60c8c30803f01340d0804b00ce180c01c8009003e1c9c020808b0192028c31685cb01ba0bd42d4873d0e861bc42a8827916ce246413b819102fe05e41ce8b5681bb18b439f81fb0ef1032604583650eaa1e3c0a7845f0b961ea417a83df0fad028e074877281170d941038309014618b42e5873f05ee117c2858c350a9e022c1e380e7183210fa026c0670096013400f800900821c9c2ea81a10916037425880c90bce16a428084c502f103262ea80390dde1bec44788e308c20dac1b6805d01920b7c2e18a5307e503a6316875b03f61cea06ec0670096013400f800900821c9c2ea81a1091612c431680dd017a179c2d484eb09de140420c814f08be131440584af096a201423c848107de0f8c02a81ab17560f1a06ec5d509161cec05e84c50822179a05ec5d50dde1bec44788e308c20db416f899680cf012c00f8009008200e40d0806706160c3c0518ad50b961de4215879d07d20c72051c5cb0f51019e025804d003e002402087270baa00e40d084b1017a03742f384eb09de140420c80a300ce24540c483e9006225241de878d073e1e1a051c7710ece028c3b540dd8dde1bec04ec88f11c6118404e40bd8962012c026801f0012010439381a10eca10ac05e80e907d2148401883bd0b960374353886b083204640b7811282331e9c1cf87a081bb0fa431680dc81d317542e5879d0522020c2c48b61110604cc34186430832223c3548475055502f631685d509de179c37d846106d60db412681310fe20fa429080bc81bb0dac1b6824d026202f647e844b1495028e1f4862d175a0e7c0ec84cb077a0f1c1e8854f0af216ca033c6830c86223c47186a90139012e026801f0012)) (q (ReplayFast.packedGroup 6 0x127c3fb449b89361fda240c4810fed120e24187f688fb11f43fb447b88f61fda23fc47f0fed0f8e1f187f688ab11543fb445d88ba1fda22dc45b0fed189e31387f688b311643fb414f829e1fda0a9c1530fed117e22f87f688af115c3fb462d8c5a1fda311c6230fed18ae31587f682ab05543fb41d38a16074a243c261090d0e6e31782830735195e1cf84da8c170a0c305464d88661c9a324c5d70461133e29984ff171d031e46081a9018e2492258c4cf0961191613a8896824b1484092422183f2151c110463f82ae2f3231ec02b03d518ee0ab85248a7b0b2c29e88a68c4b13f4018856e8c230c5c29c816f09de2662307c3cf07960efa306cbef00a90ac618b85390561182e16c8a4e8c0b003447f459b8b3605160a289c481530e7c05445f9898a185a2fbc50b0a5d01ae282862f0506150428585b480c70b640d289f5178a0d1434289631182018c0358a828bcb230406b45c383260e8c50245a985260bfc14d459d92560bb22cdc3db177e0e02267c6c5099d0e461a4839087b70b3c57c437b85b20dec1618a9e86f3159c0068265055f0de447f4059861211841b9816900b108ae1ee836e823f0c645e84117870608e408f89c680430664148800d055e2b1c08b89dd07b608ac02d80208b2b0ff4162814514290a061408a828b2700140fa806d0d9d1576103855c8b230c5432640a38f5e028c3a0458b8af60d2c30e418d831a1fea267c9df0ff509a626782688b13298c3fd45858bca1fea24bc4970ff50d9e26783668a27144c3fd41b9899e06e22c1cbe10ff515f641a87fa8af31e4c3fd457797321fea2b8c6990ff515be33587fa818303043fd441388261fea2b5c9b30ff515a65f187fa8aab29743fd455194421fea2a5cb430ff515165d687fa8a772eac3fd452596aa1fea291c6f30ff5146626788c68a2f24f43fd41b183621fea0dac1b50ff506ae0d587fa89bf137c3fd41a7834e1fea1cfc39f0ff514562bc87fa8a23160c3fd450f8afa1fea285c5710ff506b60d687fa89bb13743fd45058a2e1fea27ec5190ff513d6267852489d314443fd44e78a2a1fea1d6c4cf075906f626781bc89cb13a43fd44e389ca1fea270c4e30ff5136e27387fa899713843fd44c9899e1612262c5770ff50e9626783a48983133c2c544b9899e148a1d1c4cf074512c642e87fa895b143c3fd42b1852222e40b782b0895314fc2d94499870a0e0c13a82dc890f13ec2ce4485852211d223bc077025111d6006895085bf0e6443682de88cb0b3c24c443f8a72222451388be885b118402c837286bf17ac1af4417806202bc5458925118110561ff80d8882300c416c81ea87fb0e241c1827b12550fee149830105350f7e1c183ab07110f4e4958974879b037c17643ab850e24aa1cdc2d90589013600686ef009a179a1c8c6290d4210721bec33d0de90dc60138bf8832306940c8436f8a6e27b21b0c5ed11d50d7e18286fc86731aec23b4337809e01a4608432f888e121a196c5db10ed0c761c48383068e2a7a067c9251182033a17bc53910ed0bce49a893a85d3021c549409b807e026a119c5331331007e217801e80b319e4230836b038a072c088823300b10b8643985fc85bf1424006831702d214dc4ea85c310ed064e01882d1015e064a00cc00d0812132c2428018825310f409442c980220f4c1ce40a98152103a15ac2b514cd0b161c4838102ae24aa15ec15707110ad629c86c8855b0a4c00682f512a10aae00685d90f4107b643e85e6831b06340af81ec848b30144438244851b2a143bf4277949a167a134c8230ed6209428287b884cb17b45934263848214ba12fc5eb0dcd011e18b804684b714dc18d85fc84ab0fb42dd404d8d061c04026829a84a7044402c411586720b9408a860a849f16642cf85690fc90916149816f05fa0a6a118c4ef12d108b6602863b0d8508a619b82e304621822106c4fb0bcd07fe47d88e483fb0f041e2856083f7147458b41f78a7212f20f3c7e70efe05ac3b141d988461f3a0e1c5031699020604087ed0efe0c143e341c189f631320ddc2c7057906860b681ca833f152c2de419797b209a40f1419182ee078a0c4c16f0199060e17a87d682f30c4c3a3413d89922c543d54137913e17f2099c29105261eba07ec5450aaa150441c40e982420d72072c54b0a3616ca06ec9290b7102f64bb87f6816f0a443d940b58dc22ee2058c53513f902b63ab845d106502764ed85b8813310ac407408190b60c444bd40798dd61bfc28e854d030209e41118a5900cf0f4c58e401f803e012e2e38008803f007c3ff402f93b61e0200fc9110bd2007c2ea80b7001206841f4851b0096019c20c8079005e1c04385870711c6118446f860906d6159412685b70a9a1d6c3c38ba314421e3203cc1a10baa1c9c05b80670832002428d83e9003e122c03c82e901320a9c05a8ba30abe173c3d381190102279a04cc0090e4e1194058879a81032d0c0ec83bd03620f4203cc1a10baa1c9c05b8067009600240fe801f091602040c1809d00f23054117407983421c9c20c80990b522e8c0a780790f9e1ebc4d987d4813b17540d08727016e019c00f800903fa012c040818308321fd40d085d50e4e02dc033804b001207f428d83e9003e02642d4809d09522d0c051c06d0ef502662f485d50342122c0dd40818baa122c39d875b029e) (ReplayFast.packedGroup 6 0xb441bf42a180a2105c1d283b705a22f041f5824b8d0a2d120e8c2d1054105861688349168901261688bc10a3e148420b80c303a2076c2758a6d075e0e2c0b081730592105c02880c302ce01240ab88c10d0a092c2b2848f0bae2ddc497404985a2274c048804905020bf2043c7870f9e0a4c04342c980a20b440ad82c1176e105404884b516fa0124315848905020f1434280550992092a116c2d100a2030c29284170a42147c00b8813083e056c063822d01560ebc164839d05020f041e7841d053b12245be422d85a201440618525082e148428f8017074a056c06380a7076e217c00383eb02e61074116881e802f0e9400b8013053a204c20f815b13a50a7614e82c10c6a0edc1e583f6845b206c40b879f045a1e122b7c4211025149602883a3140a12c63f884210fe90dee0ad87510c661b6c34242c182b60362150c9250bc9033e16880ce84df030c16881cf00561a1415d40c78062035a061c0c3063a09bc06340c3858210841bd81a905420f9405381a5000e02541bd81a907ca0a8406180ab00aa029c02882c108060e940d284191006001c00a83b7083e0faa150c2c106f606a41f288c1034a0b4406b8bdf006212c40038089054112c621082c185820dec0d483e51182069402882d10962035c5db80a7015e01541d28805000e025400a8813076e109c1f544b185a200c4015873b10090b061bd81a911820b4416080d700561cec3fa42c186f606a41f281a5014e02bc003809505810f9646082d10c6a192c069437b85a20dec06381e100560bf6342837e858310ac40942a18832200a0c6c02b178d0306413882b15b61f3a043c2fd0541014616881ad0afa014404381e080a30144043c02b0a490146028808710bd0146292815700a215bc27580c102ce15f4258874b035a189416880bb0dba27a416083490f22000c0b9818d0aca161c1e183e50b92036403e809100922a0c1ee878f0ba61a8c0f78421101d1a8e299891d0b2d174e3d2883b0fa61e2c53986a287cb18942e983e506711e460d682d10582029c292815716e203623c7c57d096218943c6c80d0842209a3c4c431083e203420b8826828f05640a380548eff24fc5b9477d885e012a3bdc0bd0c2e01bc257835b12f20924074477982b20fac25941a7834e195a3bbc65708260654050873e80971724025477387d212d23b8c71f06021cda3adc63512551d5e1f485b28eab0b64141837e84df09bc460472591e21c94169871a8ea70e6c3fe47518c66056c1c34339859a18c418e83390e9b052454f83808e8314e43a0474b859a06b460643d987de00ac03985bd07b201223a4c3e3072d1d0e18c8bba8e8305bc4cc473f801a28da39ec3e9029e12d2119c4fb04651cee3428a9713111cce11c81bc8e5f18cc5a3471d8a420fa41df453d8356256a289c505035a14ea043c087014e14f2060c0c1014e144a38cc45d078d04861638b1917e204844e2471787d21c5440945f988f617e231ec63d00a90bde2ea82f68e2b052424084b28b0308ec2c0470f8a420a0c52546ff860a21e237ec4af079612ca37ac98311aa2b6a08ec2d307020e0c08e8a9e8cdf14d443e43398d0a057418e417d82fa0ce433740b189f602c42f3432d860a17ac19640b18de2246405846f38742132a237c3cf08dd1bb6575821e8ab70f041e2855a8d7f0e7c35f46eb8baa295a374c14902ba01522dfc5330d5e1c1c2fa85bf041a21c44e0446b8a720cfa1e9cc3508d630cc1e946e587d20ef236dc3ef09651b6643a8a46879314841e446d7939a16ea066ca9101990ff61fe838102ba24aa157c5e9055e2b4a36ac423102519f6225845b078d157e0e9844b078d102e186855e836b2a742594045815e01141cf840b036a19f235ac0af059e056c35a46d3812e0b5406946998bd60ad20d8c4e707d215141cf8681008a152c1de838d03620f1c1e886bf028e1a62368c3e90cc11b3e1f484e7073e198434084b5077a23645ed46618c6605740a486608cef0e7c20484e70ced12a628584a88d931154363c449078d0dce13083728d8b11ec1e346c1803e1fca35dc86b0de22e8a35bc5e70d5b072437746a588321e82350c3e30969141e28387668cd718c4335469f82ba1a120c1c01f0072060c3d4459b81661c9a1edc59b07b51a6623e8b7c8d2f0fac0ae84b28d030e7c1da467d890201541e883eb077919de1f48479073e15144244675938a292a339c3e308aa12aa338c3ef12c919b61cf840880df12bc03784aa8cd7116c30043c987d216f21ddc3bd07920eea334c47f0c2d199625584b502460574330c055138a14542dd465b82b612d221fc169087d19661b28b3085ef17a417b4171862e05c2114c5ed045104562f681148c7f0d943e240c785b2031a258c2d90961166e167859a8c171484305412182422e4231ac2d90c7d0a060ab828084cb178413243618bc20d8220bc2cf082d0c76166831c81cb0f840724189861206222c5c6290b15040628e81008917122c31a4639891618e2235c48b08d50fde24583f687e3122c1f844b389661fda257c4af0fed12ae25587f6896b12d43fb415982b21fda0aec15d0fed050e0a187f6828f051c3fb414982921fda23cc4790fed113622687f68897112c3fb444988921fda0adc15b0fed129e25387f687df0fbc3fb44a189421fda1f5c3eb0fed0fa61f487f6893f))) (q (q (ReplayFast.packedGroup 6 0x18cc1be467f863e1b8c592837e8c7709240a344dd8c76161a0cfc3e3033d0f7e2b284dc875724ac0ae83de858b19fc1d582c4897312e41e3467f8706051416243ff80c61ee20f4c737085e20720dec1bd03d100561ff801516f506060c0878084fb09f43c04087810e1e0204ec09d0f010ff61fe87808cf71bb43c0422184421e022cac5950f01164e2c987808cc726343c046458c8a1e0232ccabf0f01125e24b87808af319643c044998af21e02103c4990f01026e04d878083fb081c0fe41fb83f61e02040c2070101079e10381e6832f065c3c0410182021e0232acc130f0101060208780856f0adc3c0464b942e1e02036c06d0f0118fe35e87808c6b2a143c046258cfe1e02307c90d0f0117964628780840b08143c045e3936a1e022e9c20715b9170e10389128b17240c3c04589942a1e022c3c9230f01003e007878081f7081c07d457f94aa1e022bec8630f0100f601e8780807700ec3c041f383e61e02109c2130f01083e107878084ff09fc3c0426d84da1e02135c26b0f0107e60fc87808a9315243c045478a8e1e022b0c2070ac100fe01f878083eb07d43c0427584ea1e02144c20705110a2e103828a8403081c100455991521e0210ec21d0f01087e10f87808087010c3c045578aae1e022a9c5590f01086e10d87808447088c3c045438a861e0225cc5530f0105fe0bf87808317062c3c0427984f21e0213dc27b0f010c1619e8c0d022e2582171c3f509650b8617085e6852b18fc3c041f183e21e020f0c1e103c600c425c420b873e13f406780a9137a001a104c4f90bb6179c2ed874481af0c142f582950332279434886950d36227450882e30bf6082c10481c480eb035c03a80d88adf17ac32a455f82b60b542a6c72f0f01149e1f4851b0b7914963c086bd013902f621780bd0b921f8205ec42f0b92204c40f80bd016502fe05f81c6876713e42ed83b289c70e7c26d8551032a15944dd44dd832a138a26ac25916e9132629a89ec898f1a141c044a588f212ba247c3e909ce198223ecae7082d089e113867a845b08b443343e787ce1e02236c62708fe187205ac1ff016910762a68780882f175c56142c987d20b22208c47f0ef5060628f8181082104fe2638663027d0e4628183910ff1105622d855e84fb09f41c240ad889a02b21fbc43909650e461c883e58b9a0f6620c87f2875f140c3fc43918a1a1fc42758199032a195c3fa437d87d2196a1bdc5e90a7217ea0bdc17b0f010d6e34383fa84bf003412f434f8bc62daa1a4c1810f0106f64b181bc863b0f3c30784dd076d02b61e3845b01590bf61f4862709550b260a384b285871e94280879c85772bb43c042a184fa1e02142c24d070909be1aa82ea847708ec30c424b87d2139c340423787060e24252812b04760152116c6f112321c12015c7650f6600ac39341dd846e13520edc3e90e91075627d853502de003450741d18de226e20e7c4330e6106b60e682ea8353176c53f86ef1126268a05ec47f017a1a5c4b241a78c5e115c3688772834b083429984fb10f9066e449819a8323025c16b89d281870b5c01880c2830f10bc00441758c6218020b9c1991746226439f416187d212ca0afc6330706057c1c04117822e0e020afc1491389055e31983c8824f149c37940d58c52162c3748c6c819f13f40d340c38a3e07aa04ac6330dd20e1a03cc52100f1021e13c812480f713ac27c858912e501e601886e480c71fd416889e9035a170c501802b8d1a1fd405782d113d206a40d6802b124e0154063812d074626ba015c02b02b2035a028c01f1025004e00582d109d613cc27b84ef101a1f7c404801300a220843c18079000e061c1b885cf050a27343ce80ab0612035404a80151006018c266842710222cfc2d7847d06b6186a03cc4f709e62034277880905a213ac02888210f06002c3ef80010b9e029c3ce830900f2200c0318811128a10744e680d5010a109c313815907b101e627b84ef1012029c27584f3101a0144168890680a3004c00587df05a2009c01580070b9e029c3ce841d102201440b38181039e1e0c15d8309063e018c044807b01b6049c02a834f0f960a4c2f682e508da26c2028c02b004e004c003841d1022173c00587df037e014403185c700f10146053808900f628d401582d100a2049c4af81e280c7007c401405185a227340ea8c0280270b440d2819118062732005c0130186002c0ee8062802f15bc401400b8186004c13780a70016001a009c0c305a2055c00980af1416033c4998b708027005c213815705a2012454f81e9018601440ad801302ee021c25c839106f61d44319848908721a141f784b4810f0b440ab8049153e030c0ad80d903a2029c00b83f9002605d42bf837d02ee05cc03e81e902ce014429081610c62057c2e987a1010e209a0b0c15b0639057e20c80168027030c168815b01b2004c4fb81d082af030c0d48157034a029c5b883e482af06a446082d101ad03061a48800802f0b4400b874f118203040ab8007014e035a0abc0170e9e030c00983e48183030c168815f1786258a024c3470585005e02880c305a213ac0ed8525082e148428f83a5002e08b45e08049076e0f7415081610496001c061816700a205cc0ab831f067a0304164848f0f1214d420f87868593218441e88390dea1f4a060c6c311c6107c060415782ae) (ReplayFast.packedGroup 6 0x134c4a584ba85fb11fc40042c5850618cc19c429d8c460a72132c5a50b420ed2084c1090e8d092e16a82c4845318cc3674105820a1d1a0e6c479096506b6163863316321a7c0af40e587da201a050c1cd0a5d007e1d785cd003e1f740d6879b0a1202843fe40ad8106111c18c8c42814313ac400850d09f214241d781ad1406039400f80a1039e1fc2050c63309f213ac03080a1091e0fa41fb863307d212a4056802108de092c5ac40e58f3e200c40d83e90c6612a407287470e32073e319869481cb008440e863307d212a42478319096a008440e85e907d21754220822f0e0212cc47184730872181c1e3856501c906c620f8118835b173c1d7417d89c6195c18f81ac8143143458380518042203a00fc01f07ca0eba00fc8010a0613e42868365003e05f41c8832b00a206c403588090a2e19b4050847305521a4c38986eb0b9220ea0d8c5090ffa200400f80510b9a13e428681bf0fe610bc39387f1084e06c2028c5090a06209c41185cd0fe6014420588290193109c010401f803e1fd2045c4510e8d007e2818365003e171c40085c900d5007e40084f90a12140c2868365003e01ac40488390ad6073c33b401f9002173427c850d0fe6007c217808b0ad6203c18680c882fb200428184f90a1a06fc3da87b90f7a152c2e387c30b9a1fcc00f82fb06220c4c051411590aa127408a822904ca0d8420284d102f909a618b8ab484c717a42ea8aff0526238c026423b886a1fc211bc1a50ff107ce27d8916834f0b541c1418783e614ba010c5c900422c2a065c0e10e4d008631680210896032c2e4815b06fa15c400bc12f002d044e21187b88197172406540fd830e1fca070c0bb05f9008631689c30042115c30040218042032e2e380ca81ab1bcc3f940cb81aa200403583bb0fe501ae3f38187102d0086010862d0b1a01ac07080cb09de13e428c80d901fa1da41f48527138a106438a876a8197171c03580210226116c0d385030a020f1c0658766834f13ac31684150ede0fa4558411380d60084070896f0c5a069c3b78ab10d9e0df40898822834f01ac01080e112de18b428185010ece1b3c1be81130ed5038627585c701b2069c55887670a021dba06cc4ef09f21dba035c9c301b201ac141802109d618b42de83e3078d0366010862d0b1a13dc27780fd0476171c404402180420362065c62d04d100b60ca847080430da431685410b96172406a85c70c0208dc070802106460e141c48263067a0d0439383db005a0d8c09682c907420edc065840791f21eda1dbc5410bee07342b440cb876613d4065434181aa18b405d82dd0d0a0d1c1f786dc867b008431685410c020c8c1c48385046e171c1b487470b9617241a0872705ba1a1419e83ef0b721594285842f0f3e205c23e865286831504316860106460e1413185c706d203541ed802d07360d8a010c0e10c5a171c1b487470b92172c4e282a106821c9c1ed813b00420e6c35240218e4e020c20c85910d061a244478a1108560e6c40287b90042208a1cdc48111e90d064e282a1049a02ec217879f17aa170c2c8868914222bd440184230e2d038611b85c90ed218b421787050e4d00b6191838512560d041f785b90b7a142c2968bd709ea0bc401680e101a108de2e487f30c5a1504035823b074608da131c57504c50c8e37484a706450ce60ad8a88846f0ce406a862d0856106421788050e4e103c0ad839b05b208da1b4c62d08be30d2010c16d0c5a0e9c010826987d2139c0e9423b85060f2206cc9c30cd60f1a06ac0d904d2153c3628369047618b406a86710c350da606c867c84d308ec316826907de259430d84830c1909a611d80d90c5a09a4374867d09690bf610886d484d309cc366423b8c5a0bf42e4826908b60f8c350823b028e2c2a11dc57b047616e217ec54f04d3036413486c50cfa0bf2134c0d90c5a17243f88421085619f420888128227106c39340d98ae617243f984190c5a19a4310862d0cd20fe41f483690a82101c2bb85b909d6146c29083a50b021dac3218483139202744e280550ba61f8c034829f096a0edc00a826901b2044c16587a08c871874236c92909650da633e82fd07d211ec23683c6822718b43be88010cd210bc393842b0832201437a874702261a24442861707d218b4334847b08da0da41e3446d8c5a153c22d85b90d4208ec4e4436987d218b42a084070aee146c4978822829f0fa418483f9003e2004313877504ae05a40a787470226190c3548419105211fc16484b30af604c41b4846c829f0fa40a7872f08fe2d623a5c7c307661dd238cc44d0e3102b607880ac8e93011c0308816891b12342f347458f322c843f645e1801a17843ca473f81322072359c00d0d651cf632b876a8e77106435a876a8e6327143a8472f8c4e12ca2fcc5f910011c1621587f1084e056c1be83e9096610e438787648deb117c39e43bb8dea200200cc0310a4215141cf801907751bd625b83f90de7061c3ee433780ea0cda376c14f0e8d034e08d80d28dcb09d41c446dd896a305c25946d18882111420086bd81221d1a2b8c44b0949068e1ca857082ef05dc0d146a388b21d1a34ac48f0ee505560aa87468b531f240b685a88d1b0d9416c88f10eb90eae1838878830318cc1d5815e819f09d40c040a9819e02a4003409381262d92343c27907910ba616582e88d03)) (q (ReplayFast.packedGroup 6 0x14a42d183d507c112762d285a3060e0c4c3e382ed0c7612ca229c5a50a52168c1ea853108820c4c2fe870b08c206d40988759082110a636387f2830b0f542948021030a173c2b043e18a2a0f820c2c185035a17443ee841d048e169429485a307aa03f4209c3cd07c3051c0da42478a520f5412341858a520f540c28247878e078e2248b0a830b10742d385290b4215941ea8531088200841f082470a2a0f340c280d915ae1d2a0c2c18503c50f860a385a50a52168c1ea81b4879f04b42594185830a158410143bf82aa0e221dec34d069601521dcc0fd14f90ed629083e90c6623b200ac03113a6005438e438f8a0a1054207849b025a1b5a1bec6e90a990c5622683c6861317e41e3427384761c9a132c633096508fe1e6840a8403106403141d388421fc20ddc503097900d60ad815f071209cc01a89c4836f030420841b187d2139c1df416381ca057c31987f302aa0e241418273138a276401ac12d0592023c01a82a481cb03943f940eb92221fca072c2d513b100ce10b802080530f1c07588bc803f128c00f839f0b9208fc010401f803e0f042e484a30c5e171c27380210b96136c2658515040200cc0d882d9036e000c1ce826501ca180402a843902c616ac014812b084e107c20988128363128c27384cb0a2a00cc460801f078218bc2e385c9071216ac0b1c3b517b60ef2019c5c908520082014c381070a230416e401f8946139c317801f005200040e98585078e0f842a78af101ca180424e8515079e0ee401983db036e136a00fc4a30c5e171c27380210612058c29d83c707c2153c229849d0b7a172c1508201003e02dc0d8401f8bc206c418a8aa5053621ac37885e7083e007a0b1c4e702c6137c0dd8af1078d0c2625184e70996128c273862f0a160f1c2a788d90c01074e2e484a300420e7c11f40298b92128c273800703a614ec01483c6847f109c504402989460f84273862f0a9e18042d985c9004210a40148308840318bc01083db0c99074e273862f03a60fb41f083c70a1615040dd837d0b6a08fc10082a083a7139c31781d3078e153c1c785b309be0ed2254c42b0fe5128e3f884310041127628289f888a7114c300425589ce095200fc4eb003e1cf2245c6f11232128a244c2fd0819120e01e810688ff139c3ab447d820e083c177447b883212bc17e87e288f30d541a981b688e30d4c20744018d7a1a8c20042f183ea164c07382f088df038c32a41ab87ca105427282fd0741065e0b3816f032e198c0d5863c88cf00f40394143811a0214003406f895e01bc0a1805488c711641e3415382a611346364025939a009222fc543013909062a183c682470f3420740dd879614bc207824100aa0fbc06e84b481e30fa43b985210956048c03689cd14822bba04fc0f1013d03b607880ec8207040c3a34107820e1d1a0a1c1430e8d054e0a9874688bb117c3a3445988ba1d1a226c44d0e8d05060a08746807b00f43a340ff81fe1d1a01fc03f0e8d0236046874682a305443a3414b82961d1a0a6c14d0e8d02160428746811f023c3a3404380861d1a22bc4630e8d114e233874681cf039c3a340df81be1d1a07cc0f90e8d038e071874688a3180c245444f8c0618e221fc603098110d630184888837187c40044158c2e2002208c61b1001103e30c8800881718744004405890620021fbc62b10010f96287880086ab0d54400435786ae20021a6c34d10010d2e1a5880086b30d6440043d38a2220021a1c34310010f362bd8800879715cc40043bb898a20021dbc61510010d4e1a98800872318a4400437d87a6008202cc04b00b10a7614e84b4817b108c05e40cd80120332196c50906590dee18b843e845319dc114431d8a061d92186c4ff09910c2e27f84d486130f2c18e404589d20112182c5e90c110bd618b8740857f00244eb429780122f2a049c2d70125055e16383048027004c28c40c3830a030a03dc28302ad007e03d801e84df002426742318a0a14f20fdc27903f501261678048837715042fb418381221fb20bcc44108b205e42fe417f88421ed204dc25d16361eb2048c0210ff901b623d8800809710bc3f985cd0ff2012c217813a809708c43ff4009902a00242e48b0a80132054185874706120a5c05d809b007a052c0c1806d08a6012c1e1857d0c9617242f1800700120234400826f02fd012e40a80bb0096205414b830906161d1c04d8183061a06ec227809102fd06ee1858747102a06ec137ca0308bd06ee14b830906161d1c40a809b030601b4515817e8307052c01e80bb030621642bf8107010a02440948a030b8e00244008623095d026e17a809b0f91060e2a485c90fe6280c010845f03061804052c6231001026e05d88150612026c32c89790095026e1858747102a02ec184809b01be0154137804b8096200204dc30b0e8e2054184806d01760c3417682f112aa25e40f888010b8e015400480a5089e026a08bc2c70376045c15f436982de0c5c50f88ad06f505fe137857f06d100ee003804f0cc600ec0bf822286d301544bc83cc86c70eb410e405984ae0162137c1f104dd0d0637d870b0ac6179a0fcc1f90a5d0cf631388008137026c003425f8526097a118c433085e108c118823a864700342f486e7009908c600687f30fea06943fe867707d2184427782310bce05b437786f10eca224c48c82790a42) (ReplayFast.packedGroup 6 0x1fc428087f881330f540598b3c80d701ac35180810a6211042f485f50e0e237c4dc870111c602cc1ea85cd0132030c27780d90fce15b407281378e4e012e0258a4881cb0c4c2e683a707f202ec03c83a50806064c21b87bd0d7219445c040c38b9a14c42f485f50e0e237c4dc8677018603941e387e70fc6150c28984230f621c9c1b480d70f35039633b85cd0a620f1c2a1851301ca1c9c06b879b026b05c43fc40e5862604d42118b810f71035e01882d7032208c40a340c38b9a0ebc18e876e813301ac2e683e9010214c422085e90bea1c1c46f89b909d623ec05986330ba2292c387828f05422a94261406b810214c422085e90bea1c1c46f89b909d602cc1ea8021157201ac1b2863302aa02641f48a4b167a1c3c25989c512de0364240841900c2057c3d0409987aa02040598531088217a42fa870711be26e4035836501320f1c29f854309b20b0c3a48061016e144c4b7406b8fe610ac20c806b0fbe0f1c29f80fc80d72cf407e806b078e1f8c27785448167020429884410042112422683e1016618cc2d787f30fda1d1410885e90bea10ac20c87070fbe1f8c46f86bf137213bc27c806b01861d8a059c4490166035c3f940b383c60204224844d07c210e4010881d0fda02cc0ad816081af078c059843907d212cc0ad82c900a6113422480810a62110401085e90bea106438388df137202fc3f187450d7e061427c80250ec502ce0f1844d089210e404080b30bd210ac20c8805081a02bc3da8ac50f3a02643ef80bf86261b02059c44900421cfa040c021067a02cc04083cd017e10e4224844d0592035c22981e881af0cf404080b3017e10e42248021030a0fa406b8744817f2864040c33d036a02cc19e80810872112422685f908160f6405f40d781ca12ca05fc53108820084414881301ae1f8c03080bf0f41035e01088290bae0e9414f831300f229ac170408181660fa419e83d50a62110401080d7010220a41e388230a8604dc3f183110bfa1c2c383846111f605e4012876b063a13c411f4179867a014c202840b05920c7c396829f06da04d4351413787aa02041e3854301ae208c010882901660cf422083b50ed6140c1bd87a1017e05e420584051389020606b80b307d20cf455382410b76020414389c5077a101420540818a86176401085310512020409b81fd107504de27c85d90a6211043ee831105c1020605983e9067a16ec12685430a62110401084e1081e065418f80810a0620ec3f38311026e215a040c5430a620084040883b02d6281a040c1bf0a860084059833d07aa14c422082e1062e0c4404081ad0f310a262ec833d0a6211040108289071e1dd43b7876306220c74170428981660fa419e85bb074a0a2403c876485130fa419e8289004a1014236840a8513108c38d42418166139c2908aa70a86035c29887650ff207f60b5833e839b0d6420740e58dd20d2c072417981660cf405f80e5070902ce0bc83f9085602ca0bcc3d502f214fc214417982f21fc2059c3d510060cf420c80b3100a06d429485a5082505e62548021067a0f542248179101e0f1c29481b5093905e60bc8ab10d46073418d81fd047e0e8c0d885d308d6208a11fc02107aa1584294833d0a62110420a840f05fa0c7c2e98823157a19043d086a702be215c3f141fd839a05e4558844103fa0dec21085d10f3907f62108808839b11241ea824082f3112431f802107aa1584294817903fa07341d181b10fc61dac16288d0847305bc55e41fd82f2100c21088d10fbe0b143b3417980420f542b081790ffd06c617e840882f314a429881790e0e237c0d881cd0bae13642f341cd867a0e3c3b581b585fa10520d8c529067a176421085e70ece13641c741ad87d2139c2dd840f09c208e423c8289000601a40d885d107390396319849f047e1ba206bc53f154d02fe31983e9030a02fc28d85bb138a24a41e740bf830a0ed40af81ad01b211042988185076a03943b285d1063e1fcc01080bf0abe0df41a58ad7085e1cda05fc1810c6617440c283b502be0f5401081fd157200d406b80be81cb0c7c0c283b506ee03941a1876505aa0b1c31985d10fe60fa40af8021036a02fc0e68b58836b18cc1f482c702be0f5406b85430369035e22087b301ae1f22072c2d5058e17440c283b507d2057c3198531088200840728367039a2b5c05fc5310e6e20ec31f87c302d613c40cc86c30d96223c33c80bf05510d9e56b87748133057c3198531004210ec16a855f04960b143b2803506ce197425184490fe628cc04c44a388760b5431982c5006a0f5401085d115711276210882882c717443f9415f8c660f5401085d10fe6058c0af85ad093a0f1455c83bf05aa02ca24ec5d10fe6058c0af84ad00420f542b0855f0165058e2e88633030a0f5401083e909ce16ec15085cf045207f455c816282bf057c16a843b8ba2166a059c0b31501057e3198185087616ec33089c5079e057a21dc6330b62129c1c4424785aa1d420c2c5290d921fcc0c2824705aa0b1c1b28565087610bc39283b30e4110ee2d285290b4616841ea866103690c5601087fe848f0614294856507aa008412382cb05ae1b1c18a87ed078e1d2c22683bb07c303f4360830f08390c5629483d5062a091c2d183e1030a169429483d50a62008455c8439087612742098a330d8213e447843e18b4a)))) (q (q (q (ReplayFast.packedGroup 6 0xda2146c87d041907ae1e585b28257014c01240e98042029417e81cb036a104422d824901d221fc17140a985fa06d41aa8410812700c427e80a9073e15440f5809306da26da063c2fd036a104412480e906ba04ac0634277852615ba137c00d0349098621a823a8037006c3b2406b8846209a00dc06b003604da107c4050965006e00d80af00d5034619e802107960f342108147101e1b243b940af8b921ffa00dc06b0ba21f74035801b0ff2017c0d287fd067a1fe4281805f0bce1bec467820f01a21ecc2388123028e0f2c36480ae841f16a43cd40d18626140c02f85e70df6233c457879a80d71fcc21787270ff21fcc3ee801b00d6029419e87fd041e1ffa035c10d0fe61f7400d806b01a204c604887fe81a31fe4130883f05fa04c420a8411063e09241b581470d561b8c0684131861e0be42e582fd0fb2078c208814706a603443e186e111be1eb2035c7f90fe61f7400d8313088e140c10787fd12220fa4029806b0bae2e8c17086ef0a6214e44498b4f013901ae1f483bb09ce11fc2dd853100d6093447381310ee5083e18984470a0614cc5fe41f7879606d20b8c45f02e107be1e584050936117a029c053041d072e05282fd036a12bc31d8410837710bc02587f28037006c096c211026e1fca05ac1e300a902be19e84b5095e0fbc202812300a900be1e6852480371fe401780af00361dd401087fd0b9607543ae401b805e0c54057801b0276029422e87f90a061bb43fe81bb016a07fc2b286e1036a103c20a830d025a01b41ee829c83771bb4052845d08f5006e3fc80af005e1bb43f6884503aa1eac04781630ff214d40b5801b037502be01786ed03961dd4052845d0c0215242a980af078d072e01783150ff200bc0fb85030dda1ff413087ff014a117430085310a92154c2e583c700da129463682ab07ba09dc53740d185fa12cc0da83dd0aca121a00dc2610a0602ec36589190cf21bc40e587ad0832006c3e181ef01a107de37687ed014a1174300828d015f01b4257402f8ff202ec3ee802f063a1d94188816b04ae10b436581f6805f1fe401787f30ba2017c1ac86a30dda0cf43b980e480bf0aac05786b2805f1d94376805f067a24441f484b509660264202802f013a0f341e8846700a905c61f383c6821b1fe43cd80c58a0600343bf40b98de22464062405f8ff2140c3ee85ef0dda1ff41308533122209bc047849902ce0a941658c4900be042401e84810f5e2da417d8a1b10ee0f7455482fd16f9017e04782a5059614cc13085030bde02ec220844d08b20f1c05c87af16d228c417d8a1b0e021c2c43b88e705ce11842e0805f064204341f940b9811e0a9416586ed03c605c423783d101a202e417e8409073e21f443444998a66098428185bf0d5e110438386e1021228c42cf803d07ba2df420282fd00aa078c55d426f8ffa1f743fc826f0f3512060f1817100a901760b881e300ba042223ec4af01a20bf44d443578aca06d21aac24906ae0152091c355024509561c8825506e1005600a868088f303041668a970dd111b603584aa81e31a1c018806b01e21c721d7c3e909ce11fc035866481eb095c18c800d0bce24e437d86f1119e227451780f50e8509b6136802f041f101416440af815e12220fac00d0bce016437d4143850614141fb83ae81bf05341bf858901be0bbc0fa820f0286040a22bc38908a70e0c227c34d0b1110ee0048c670731084e06f847c81cb1a8c35e80e4820f10441c284050b11039e0738483020e24ac10982ee886f0bf43bb4435873e06c2214c44b02b61292209c3bd08210af64e282bc81a7056c06982c08187030c25a440d87220b540a6838307120d344e243ed8722102c202873087c331b403585b887b30bf420543d7870a12842dc43d58aca0ecc1dd404388ae010c08443cf807e001a1d7c3bb0b760fbc1b841178182045a1d3c2bb028205442c484c684d70e041c1826b0dd10e760ae8a9882e30d5c0b841e386aa078a0b8c0df05d9017601e8054808f011c3ee818500ba1fe2023c0470fce003428585e709d6140428187df0ec615143f1841f004205c43f64047801a061400485e70bd213ac3fc8a2d0a020e74023853b100a1c0c3da81f985220cac309804c808f17bc28585450ed607e4289844f0f660a44023854309310e7600687f9145a06142f38403083e07e427583a10b0907e6275850b0eca05c61f481710a8609e42db405d8de222741eb853112321bec2858bf503f203142c6805d0f910e3e23984ae84cb056c132437d87da16e21bdc0c1081d0dc61de828886db10145224369811e0a921b3c33d05fa102c2b2841707750d660d287fc864b101454f42c781321572154c2fd08210a7e2ed81a48533132c0da83a0851f0a1c1c8838685130eec1c8840e848300342d4886d145908fe24982a4846303041fb8386844f001c0f4c03f011a04220f1c1f105d506b60018b8b0e660dc20d1c1a30151064e01e803f1256179400380e30b3906160c287fe80bb0a4c2f6832500121184467869d10860dac08688b9133e017411340e581ca10020c8c1d50ff106162e480fc82f3219c516841f0ad61daa0afc41f00c504f627d87fc81cb0a6408440d981fa1b0425b80090279030e04c84b30b7210e421a83b681670bf4259409980421ffc035c0810a6211042f485f50e0e237c4dc806b0132) (ReplayFast.packedGroup 6 0x31e02d80c70e4d03a607481ef078d04660aa838481bb05b418c8232818f006c1fb80b104d60b3c3d940b181821eca04dc30103e5016e3ff87650ff2016c2ed801b07ee046404d80c701ba1cac058873507aa102c20282fd138a04a42e8871e82530ac412a88d081bb05ac22385bf0e6a0f541ec89d8818f1fe42ed801b018e02c406e812b07aa0fb416a879a81bb0c6c2818539052214aa063c01b02b61fe40b583f701ba1fcc16a844708560e1c2df87f10ffa014c4e2409b82321fe402d853900360fdc1a1834d077a057404d8723065a1cd41ea89c507de16e416384b481371fe42ed85030036031c09480b1013604ae2e887a881370d344e2809a8253140c18f83bd063605ac29c83f70fe6111c2158b9d0b7e289c3f886910ef227941db83af0ff9046602d872700361fe40b585030a720fdc02f84bf0d96233c134879a81bb1fe400d83f701ba1fcc215879d02321ea41ea805307d227143b982c70b7104660b585030b7e1abc22086e10456196a06ec503018f14e414883170a55016e02d87fe81530f94207405b80361fe4054805b0126031c39183070bd61c6c2ed83f703e61cd41ea82a101a61ba41a5840b07ae01b431f40d385420fdc1c2834d01a60ef2063c3f702b60b5422b405b80360fdc3fc80c700b61d7438d826f02b61ff4150809b01d2037420584af07961b1a06ec01b07ee03a4202806d078e07bc2a180dc81d31154350409b82b60fdc1a6812b0779016e06380a900360fdc3fc80e90252016c2c48149080a062202dc7f90152006c28180e9054e1e6c18c88af0d1228443418893111e0a440b683f706ca04640ad86e905ba1cd411283fd01361f24468805b0332123a08cc0e90252046202dc425038a071c199805a8313102c257856508aa11241d9815987ca0f1a094c3f706860d341de858902ba04a42d487c904be1a0a074c503054e176c1fb8a6f0a661bc437b889d0dc60eac074834304d60b740ad8285070a167c2c483dd041d03a61208796818f006c1b287f9018e1da43ae871b00c209bc21587fd0d021d9a063c0a900361fe40748c4902b2031c08c415987ee056c374872b0e6a0f3420c840b05fa1cb208cc3f7070903a63fc85db00360fdc18f8343069a0ef42c4815d01d204a418c81b302321cac40d812b87de056417e80c28233106421581190e5a1ca4114873482531ea41ea80d282330d94030842b0fe203c61f5865a81d329bc12086f10fe62fa43cb40a9803602a41fb80f101d209aa078c3f7069a16241df80e985aa1c9a069c3ef07ce117c1f0806d078d02a600d82a700561fe40aa85db07ee0d9405487690eba1c6c03080d3070a0a841ac40d382aa0fdc1a183bd069601ba054c15507ee312405480d1870a031e15087fc8153055415383f706860d341de834b0b120e2416e806f089a11643fe83d507de117c1e3406f807a04242418085025201ba052c3f702b60b3c060838280b7016c133409387ee0d0c0f186e9020d01a61a181a680bf023c16a80d280970eec1d7403b80d20cda015c01b02aa17441fb802b05ba081c227838880571a8c00d815507ee1af40728401096a04141d8847c804b0b3c1d3401b804a172400d804b0049006e393802500361fe4049803b0f3600ac0ea87fd067a017c3e180a500c5017e0ea87fd067a05bc17a846b0a020aaa015c0930076017c3ff8025003606fc3fc81a50ffa0cf407880a9080600aa054c1d307fd024e2e8802480771f74012801b0ff200ec3cd81d503120a443fe8683067a223c4498093013620a4052c42101a204ac407409b8bb61224440836681271fe40c48689110a05bc29c84c280771ffc2ed87f900760cf41ac403b804a006c3fc829f0ffa03c425882fd036207dc33983a3061100963ee801b0ff21fcc2178025014a008439387fd00760754049840305fa018c20881cb063e1174187809b1349024e00d80250ff200ec3f9842f0e4e024c20c83fe8127008412d403b80361fcc21787270402006c01280210ffa1f743fc87f3085e1c9c04981cb08ba09c401d87ad134900ee05282fd036a1044124814709660f742b2840300421ff427d86ef0dee224c37185970a6200ec3bc80a900aa031c1b682d7082e046201dc0a505fa06d42088249028e12cc0e5845b0896094401080e907ea164c01d427189f6002404184850f65024e3fc87dd0fe6009401087fd0b1e2aa405287b309f6179c37889190df6233c10a845d153612ea012cb0b056e1fcc00d87f9004a100c03180930f860c5412dc7fd09f619bc3d640938036009417e842b01261ff419e87f1061a09c416440938ff210ac00d802505f60b5c17e82510fe204bc42f825b01250bee3cd81d50c2210ac3fe80190fe1096e22387f90a7213b449a825a825f1bb404789d2804b1ffc3ee801b0ff2080409787fd067a009448842ab87761fc4095c3e9025504be0ea879b05ae0aac376808f13a604ba012c3e900a601e401283a507750ade58587f900361f743ff82e30806018c3f982b7067a1ff427d853305f60c4c2238bfc856f0bf43f982b70ffa09e4186891082b3056436d430d87d211b41e442b78fe610ac29982fd04a2100c03182fb0626111c2fe870711be1eb415b87b5041a21a4359809385ae024a17dc20305f31acc0d242e386a21fca155c44706262aa4152c4fb0a660b82101c20305ae)) (q (ReplayFast.packedGroup 6 0x174400d402b8296120200ec2cb02ce124c174802d0c9d006e5018005800a006c00e83f700be103a00ec01b07ee00741de815d000a0e2403880c10b9200ac05980e0805701c400d815d07ee02cc393801b02ba001401d401787ee016c1928118800b007400d800507ee0b6439383650179001600d8005059e007400d83f70e4e172406082a901c1001600e801b07ee005c15480050b960b72002c01700360fdc208801d0b92101c00d801707ee103c03684050036005c00e802102b600ac1fb87f9070a08f41458071005e001402580a90cfa0a72002c2ed05d603b400280fa805f117414e402b80360fdc0834017803a1724585801d00360fdc2e48377077a0d0c3fc802b005e1de400b8429036a1bf42e2804b02b1005e00d83bd07ee00bc3bc8017003900be015801b05aa00741fb85c906ea0ddc1a583bd069a0d0c18f83650ff20bf403683b700ae00bc22e40578b9200843fc80f1024e1714025c0210096024456482450d19012e3eb8ac90ec100ae00d82d5003a0fdc1ba837706960ef41a6834306ca1fe4015804b0ef2005c0da81cb096601942ff84090cf60e8c26f81aa802f172400b404b8b920c7c17e806d005f00bc2034037827a1fe2017c5c90fe610643e486b30176015c3b587a10b520bfc04186830d1610ac31b888f0cbe201419883d107d601cc14e8037088203dc087813e80571174037401d8ffe007400d87f9005600bc166847904620a0c03b87fc805f00ac00e801b07ee00bc3fe828300d202543a8804a80d3006c00e802f0ffa00ac1fb82d900d21ba4025c3cd009602c4205406985b2050c1fb8129013201ec1d181b111a100be015801d00360fdc3fc802f00d201ac3a6802b00360fdc1c1407787ee13ec1268a9f080a102c2b28b5e80d30fdc08e82f8805f0fdc0aa811904ea01a41c1402b8056006c1de815d07ee1b6c017801b077a03041a1801d07ee1fe43fe839d00d70b4c3e486b30bd60c1c0f9402f8056006c1de815d003a0d3454f83f70ff200bc03587fd07de0f8463681530796118a035c39d00d313ec16982f50f3500be015801b077a057400e834d153e0d2c060834307ee00f4017806907de07dc63680990ab101a600d83f7003a0d0c060834d077a0d2c015802f073a0b4c359815d0ff21ff427d8533041a1bdc37184b307ba0d5c2cb402f873a0b4c54f833902ba0c7c03486b3007a2a7c3fc87fd0a660834378889d005e01ac2fa84410906042403b80ef078a156c2ac402f8e3e1c8c099802e80d717ac0ec402b80360ef41fb801d00560e72034c3ef018500ae00d80c105fa2aa41de815d003a0d3454f83430ff20fdc034806b0f9217ac18381f3005501ae3fc801b003a01a4211806a80ff00f42418477021101ae16980c105fa2aa41db83bd02ba0d3454f834307ee1ee43e787a10bd60c040f987fd02860fbc2dd82b103be119a034c2d905a6030417e8aa9076e0ef40ae83430e421c8c38f87710bd607cc3fe81430562034a02fc383070205244db405b87ee1042025c3cd076900be18085eb10d61a6c44e88ab05ca17ec03e80db01e61104082401d8ffe1d9400e805b00360fdc02f81b700b602ec00e87f90036017c01782fd00d601a4211823b01c21f3c0258a670d96233c4f58a4880970fdc02540698ff2140c29c801b07ee0484091879b0dd20c5c11c84410251017e3fc801b00be00bc1fb80690816024c374807f02c208ea03fc01b0ff200bc3fe40698ff2006c01782fd00d6044c00d87f900be0fdc1ea840e80bf0fdc1de805f069a00bc17e8069138a01aa034c2fd077a05741a6802f07ee00aa017c16b07ee1abc370830b0aca103c29c816b0d5e1c1c37f83430f9100763b2805b003a01a400d83f7036e00ba034c01b07ee016c00e802f022e1e6c3fc801b00b60074017806909421ba41fb80c1080a162408c82fd017605b418c807f05461a2444288d10846209c1e6848f15c60272034c3f700da0bf4211823b01c2209c0748772805f006c1fb8069005e102c04986e901a1024e2b283cd07a60ecc3e0402f87ee10140368589070a1ba42508093005e1f02049c3f7080a16241c284a1080a162403682fd07ee108c41383d507ae117c25c406980360fdc1a683bd00d21f0402f83ef00da0edc0b84069877a05741a6858907ee01a43fe83d507de0f82034c2fd0057108c11d882707d2030a00ec05b0ff2006c1fb802b0182045c3cd85330a0605b41cc80dd0d5e1bec08c86e10cf209342c48b8d0342167c2cc810b046a0072015c7f90a66016c281801b0056312404987af16d20c1c0f9876d04c22aa2015c02b163d017e34b823a80b71ffc063805b00360fdc3fc805f0e4201a408b871e80d31c6c034873502d6140c29c83f7062e2af422081290dd20f340e64129896a12bc1f480b185fa2342034c16b0a0614e41fb82df0e3e055c3918a2506bd017e3b2801b018e016c3fc80b100be01a409480a50f2a1f0416a82470e620fb420285ab04c904a618d816b0a06056c29c83f7014a2af422084af05fa04a2034c16b0a0614e41fb82df04b22e7436f836f0b320f742b2840b05fa0dec18d815b07ee1e543dc8069083212d45b487f30d921c24054405f8162031c00d815b00b60fdc095805f059e0e0a095c7f902d6140c29c8317133104a63e087b90d0205fa02fc05f0f2902c602d80b10035) (ReplayFast.packedGroup 6 0x640ad82d5003624443f980970da6046c160401b8ff2006c002802d0032010c01d863305aa00d418d893b0e02238c0ad85d50bd20fa434084b3088211cc3038565075e0ad43b240438e4e00ec016801905a618cc14183bf0302002c00285d50ff2006c18d893b03921c0201dc7f9003600143938043063a00ec3b18b9d03a1010e00c804b0032010c002802d01ae01e43f980fd073e2a82021c01b0ff214e427780430076079c19f40438ff213bc00c80430097058c00283f90771010e00c82d70ff2006c29c802d000a04bc18d82f2807700143fc831105ed00be2818c22805b109c00fc1630031006e04a80198f36006c098879b003201cc3fc816f000a047c38588cf143e1c1c46f85d50bd210c400f84330f661c9c20f8063005705e43b340238eb61d5200cc0190f35007e18b81c28033006400dc1350009006600c87fd0036008c00f8004804702443fc401f803e1ffa00cc7fd062a19343fe831500461ff40028019029a007c3ba841f05b220a4213881d0d7a148c39c4019800a06143b1841f0fc600644984023845a1fe200dc005030a1f72002c02d0009003607c82ee800b0014219801b005e00ac00287f9004600ec3cd8503001a05b42f386fb0de2233c44e8043088a1d0a021c16d0a0600342f386f11232010c02581c10e69012e1c882a100e1010e0b68503001a179c37d88cf07f61bc448c81c101260e443eb834301bd00ee393879b0ff2008c281802b059e1acc2f380b70de2246425d87f90036008c0b685030bce1bec467829b0dde17cc3734023804602cc393801b005e00ac00287f900761d7402187c90686162c0f188c08087006c3fc8005005600bc01d875d00d21ff401b800b0d6609d418385eb148e109c2188701083e1e7c3ce88930f42082c384816700bd00ee222831900861ff401d876480870034152403b801a11141c885950f9200ec27786d88077013c1ad4023803600bc01580050ff2012c05980a907221ff4011871f0e3609d401d809b0e4500ee1a180b506fd008e3fe80570136053405d80430ec200ec0114043829a010a05dc7690f9a0d0c2c54057829a1d743cf80438b161af402b83bd00860fc401e8280813717ac006809a816702cc39340b58282054405a40b3805602c616c87648153024c03882750e35024e038814d08a5013e16c8505032e013c1b8407787ca138200dc0af003501be0b6819c805f01bc3fc8005012601dc01780958b961ffa049c7fd00e61fe4037802f00560e4404981170f65024e2818b9f184501ce3fe80330ffd01be3b2802f000a01cc03787f90126001404a87fd006e14d43ff831b088a2ff204ac02f00560b4c034c39100d101be017800500e600bc0028427012a10c40374095805e00ac169808f029a274a049c5cb005d01de281816b03fe16fc370849506dd00be3cd87f9005e001403b80930a060bd40ea8845077610c4407841f09ce1544414409380ee00bc01580050ff207543fe809501260bd204ac43107761dd4407828304a9024e28083bb05120d344e282550fe101de01987f903aa1ff2039c433084e1744395407187020e240a883bc805f00bc326800480df1744401406981260e040a28382805f00143e887f900d214d40fe802e80d301a401580050ff201c401785cb00de211429c831b088a2fec533406f8722092c0398077018201bc20740778f8602543d7407387220f54039853100ee103a039c19909de01cc278402f805e1d9204ac303088a1a62049c34d057a0ef2038c02b081a1ff2034c02f0ff201a43fc8071012305ac324406f879a01ba03bc34d077a27141be4073869e1b0a038c02b005e1ff41c883db0eba1fe4002875f0562085c3ba406f859e0304460828f0ccd01a629a816503fa1d72017c02d005d017e4f981e0805f1fe402f802f0ff9017e3fc802b00620b640058283072214843058125037a06540b383cd0b6a14c427785d7112a218202bc6bd13a500be0b2879a8057015c096802f0ff20014015805f0ffa1f74034842702c501a63cd806900de1e6c034822d02de0afc280880f00321242034c0650a7205bc066405f800a00ac3fc805f03aa1e6c2e8806880df057c3e140698ffe1fcc27d85350622110c5fe405f8ff21fb421387f300be17443cc405f89f60bd2015c057000a10cc3ff87dd005e00143fc8069140600ac393850109de017a032c41f00c61eca02fc41f00bb1fc410587f48057280c39387fd086200ac5248341119e0c4c222800d0bce1bc444e898b0536059c37788930ffa09e43f880310a42079420f81950fea135c00c402b80be09e4101879b001a179c377802b0be201c43f887b305a20172015c05f0a62080c3cd800d0bce1bc444e86fb119e002413c893713160a6c0b3802b00ca01bc11140658f5e1f2c16880868057017c29882030f3600342f386fb119e0024378889d13160a6c0b389370dde223c35e82790fe21f240188521044600ac0f280ff03ad017e393807300be1114189806505c101ce00681ec80e30034557406f807a1202035c2f1079e088a034c7dd000a00bc3fc872704de280c218805f088a0c4c15280658bae17642ed806307fe082c3da405f84061e6a015c6bd005501760188521024a2f04368805b92c629b202bc13b0097109c002402b80560172017c02f0ec900ee35e802b0fb61202017c10d005b))) (q (q (ReplayFast.packedGroup 6 0x28c096879b0ffe015c060815506ca003406187f3001e16241cd800d0fe61ff43568a7f1695030e0aa8365015e006e030800f04f624ac00d40c18c660fa415080250b7902ce02b800d01661eda043c087017502f61dd833d053102ee00680ea81730ae43604087825a021c00682e2816f1e6c3ee80b580121b02059c00d103a1f3439585e9066a108c409839f0aa9007600e802a81630eec12a828706e102be00687f2807b00f41e340a980ae05f2051c00d140501de0d5805700ed02463fe80910ffd026e377809784be1f2204ac3f70686041a049c7fd01230b7c3b2408f85be1ff2011c0230ff9022e18b8a75146502263fe8b070a0d00160d68004810f068c0024073833e0012038c177000901be0c5800480d30d240024065819e001202fc527000901760bd8004808b0114002405b8442001202bc4e9000901464258004809f12b4002404d8c4a0012025c1fb0009011e08080048083183c002403d8a7e001201dc547000900de28d800480670e54002402f8aae0012015c4cd0009009620e800480471474002401f8b8e001200ec38d0009006628f8004802f14dc18d89aa802b173c002400d8b9a0012005c343002d0016006801d00321fe400a87dd0fe600142e8879b006e1c9c005876502da090432484dc800b007400a87f30fba00142ea87f90f6600dc39385d10f360a4400f8765004a13bc2f386ef1126072453b8b870ea5007e2818ac1005d005600a80050baa1fe4006818508660c4c3938bd108621c1c46f801f0046018c516802a80471ecc0028185001a04e400a400d802a00143fc800d0fba061401180330f36002406283230eca0a440324033803a058a011c64d0029007e20f8014801b00743f985c9003a1fcc3fc87ff0ba21e6c00f800d0eca05b4324400d801a0054005864c803f00743f987ff001a005400f864c801b00142f487f900661d9401284ef00821fe400285e900661d9401284ef0baa14c429987fd0d6e00cc3b2801d0fe6006400680370e4e1af4011403788660052019c7b3000a17543fc801d0fe600bc37786e705222922012c015083e00743f9843308620174393400d828205442c4892b00aa07c4006821e803f006400a8005004a0534167800b0d7a13742e8845105420dfc1a28685068e00f40848103011627bc0778583031e081200ec4270029006e1098588802b007c3f98005003e03f43ee803700661fe400d8503000a00744dc86ef11c61ff4002801502aa175400c82a10c660e14023831f07de0c1452b856508e60f8201bc0330ff2006c2818005003a26e437d88cf002a055400c803702da15e41fd87d6806f006400a8155006600dc3cd82d50a9a1ff2019c01d000a1fe400d8503006500b635a86a4803b04c43fc801b000a29fc378891900de00540aa801b003200dc00e803b08ba172c016403b8f56064c16a808f0206038c11f401d800a29fc37788e3002a055400c801d0c62117401285cb0f2a00ec3cb401d8ff2001453f86fb0cf21bbc447850300321eac3ec82d5011e0da400e87c312fe215201bc01f1615006e025801b002a055401b876500320a543cd4037803200dc3fe8021054218cc3ba8339042100de00a815500321fe400f800509f626e437788e3006e1dd4318845d02ea18d40738b0b0ec2015c027803b871e0d8201bc01502aa006410882d900761ffa016c1550f5605d40738a3c8037012c00a802d0ffa006c3b24033891626e2016c005005a025200ac01f0fe6084402580050ff2006400a855f0ffa00dc1978095002b00543cd87f90a0600142ea85e70df6233c025815b0032020c12089210b0e1eca00ac04b006601340ad8019006e15e43ae801505850136019804b000a175400c80b1009a179c3fe86f10c6622742ca8b370f9100ce0258005003e03f400c87f900a2016c27d8501006e00a401980150ee9016e00c804b00ae013c041815b000a17542f38485129e1bbc17f8167111e1f243b282d904ea162c18f892b031a109202bc15b00160b3c3ba8631057501460ad875d0f56241401d404f82b61d7c3e182d900750136002832f0ff1012e002801f01a9011e495827c8087028c003401f8ba2007c3cd404190fa26e200fc7f9003e001428180b9137100a6028880c803f007c01480ae807718c437240298ff214cc27d80050baa0a3200fc76502621ff400c80050ff209e400f85d5026e010c01d83e90a4200c438e838b07261f740258497000e02240208009008e0f1c22485230052051c10c8b7d08e610f413182ed0f91010609b803b0ffa0064020879a809713bc32485e702ce1bbc4b881e48077010c09b87fd026200ec2e8804b000a17543fc804f0742015c282879b0f660cac148804d111e238c15983df0609015e00285d50ff213bc2f386ef0f361ecc2ef87f4809f001402585e90ff21e6c0fc87b280970c4c37680e4808704dc00c87fd04f20b4402185210062021c5e0805b0e39010e09b81d300c500ee3ee801f8ffa0b1400f401585b2056c00a401f8ffa18cc00c8279000a04c42f485d504e6007c03d83b5061a14c404c85430aca11cc0e7843f0c0e09243888645113a1e6c18c89aa806b090c21f402d8baa08da00cc005005a175411b8018805b1ffc2e5879b0322006600c87fc803f18cc0aa86a30ee5006e31982d305060efa00cc01f085e1c9c016803b0c66) (ReplayFast.packedGroup 6 0x1ff400d8a03001600a4006800b0036280c001807d0ffa1e6c05a802f0ffe0034096803b0026002405a85d70bce1bec46782a302ce0072005c00d0076006c501800300fa00443cd802700421f0c3ba84f904ae05a40054011801a00ec00d8a0300061ff40118011016a00bc1d18519003200ec057812d001201f42eb85e7090a11d43788293015a02340214011801a1ff400180230036280c3ca875d002e004401680068047008c096803b004a01a413c8991075a086a001c0af0ffa03240014029806200a43cd4031815e08040964003801a04b405780030ffa1e6c00d8a030057009c014c021029e10ac014402180421d92013c00d016a1ff405d812d067a014c01389cd0132017a013c12d00760cf41f4807909560bf41d24003815e1ff406487fd0006028c00d802b00ba00b43cd8027005f04b419e802504da017a016c005001a02d405c808105e100ae00d87fd0006028c003806f005600443cd80278ffe007609680af0076004c3fe85d70bce1bbc37880ad012e0094035827f09010046002800d025a01bc05a80b90102009a001c0af0ffa032401d80af0bae0044051801d000600b43b284f9002e1e543e185e70de202b413b8042802f1ff419e802507aa005c1f480370b6500b600680a3005a036405c80bf05e100b600280af007604b416d879903061d8c3d885e9158a05cc376897e803b00740378006803b004405187fd003a001c01587650f66005e01d87fd067a005c18f8a790f3500ae012803700550076002800d025a0044051801d016a02e40408007004f1bb401f81e900b602ca00ec03b000a1d8c10487b0802300343fe8025004601a413c80470146004400381db009616dc19e8027005a007402083c6805b003401d8067072e08741e18034804f003401d812d07820f141cb843f006201c2008c12d007601a4013801106c60792010c03b02d213e407a81f4803700143ee4019805210840d888290042209a002c005085602ba00bc03b07661594205806d05fa1014026878d013a0fbc1f18055030e0f1a002c0050fe1002e551803a800b007c3ff80150036005c01d800d005a13cc2eb80a30bce1bc4052800b000a1fcc0568044800b00ec051815b0016006416c8004805b00ec016803c802f006c051815b001600bc0068016800b00c44e9800500ad005e01d88690de2227400b80650092161c3f980ad0065012601d858d0bd2013c3ae81a90f2900be01d800d005e00f61d287fd0146002c34083e9006e23641328439157100be05187fd0d020fa4319802e8037005400d402f8e2a0264017401b80360034065802d814600b200dc049007a006c0054049807600f42f4800d0146002c3fe808707d218cc01b831b045e1c0438388e311be012404c807b00be27145d1871513b21da2024c03b0c66177425584b508e605244e28b3b0b7500f6006800b088e1fca017c9c500bd006e00d879a805b0fdc17e86970825006e01d8319045e1c1c46f8604801f06e401d400b802a1ffc051812d02aa0d94005800f003600b41fb8075005e1e6c16f8061095e0bf44ca402f87ee1a041f4803700a619d2016c01b001600bc047803b0f5206a401687b2805f0d9434083e90c6600dc2268061007a271438a86a48037002c0df8049005e1a041f48633006e006c04c81eb0165012635e86a300a1006e00581bf02aa003431980770f3e1194062400f8076028c096800b09f205541b2800d00360b3c3f9879b001e2e8c12685890df601240558679035d006e3d980a3025a002c104803a8017006c03987fd00fe002c01d88690de222741af87c88017002c3b2407f803601cc0aa803b0ffa159c29b84f30bae21a404582af0dee1a3433f401b807601cc3fe815506ca0194006875d0ed2006c030876100fe0de439d875e80e70d94006868107d218cc226870f132500f602f80730079021e01b80c080ef00ec3cf87cd0d7627aa017c0770f3d00760348019005e0072022c03b0f2a08243ae403b807604b400687f314062444022835081031eac05f879880672cdc3cb402b806601bc015407580da1134257403b803e00ea02bc075013d00ee00a879b00761ffc3d98319015e245422380830c8d013e3f980ad158a1bc43af83990f8100ee00680a3010e02a43cd803b0fe6015c21787270dda013c04883bb067a1dcc040847e80af015c027c04f0ffa022435985e70df61be423086b10eca1ecc00687f30fba10bc004843b06e60c9c19487f104a61f941d4405781421ff435987650f6629bc377888f00ae00343f9843706a100ee3cd80a9010e0034051803b0126013c39f80770eca0b7c38640938ffe02c404940778ed20b7c40d403b814605541fb8095007602cc03f403b87ca00ec03b407f82aa0fdc03f84ae809f013c05e40a187760cf4012847e80ff05541fb840500fe16241de811880ef028403b40a9801a02dc043879b01521ffc3d983170d660a443b288bf14ee1a0a054c7b3010e028c35980a90f3602bc3ff829102aa15e4044848c8153003405480b68167113423140a9810e1acc05180c30f3602cc3ff8365001a0c5c06280610d021ff429b82df146626ac3af84190e020a443b5888f05ce238c05481150ec1031618b87b70ed20a4416f816910362424220868081671e6c061808701460b743ff8211001a1da405982df0302206a061c0870d66)) (q (ReplayFast.packedGroup 4 0x443cd8009000609743f5893902220034002801908d20ab400e833a801b000c3cd801b0002001c00585e70df6028c02c87650002001c00d80a30016179c37786f70dc61e6c00186fb08c21fac004825d12720034088831f04ba004401180170a6e20a43e182fd0042106c009868e80070034000801b000e002c2f386fb00061e6c23086ef0022028c3b28297063e224c00787f50aca0bf420d40038002001c00585e70f361bc400180250ffd000e0068002804b02b4057402380c604b2010c19b007500760ee803a8033085405740178376093c01d401383761f92008c039015d003e269803a801b1064057400b8bae00ea003c4f30075001604180ae80071fd4057800d025a006c50186ed00d2000401c82fd04a20014178800308b21134003803f00b60f1a002c7ff00761e6c00084f30bae026c2f34003825a09441788226800302bc00080c90ff90006006812d015e1ff400d8a03002200a400680110036280c00180050f361ffc096803b0ffa00bc0098001067a002c05385d70bce1bbc04b8353001d004600680af025a006c50187fd002200ac3cd4011801a000c00d8a03000a1ff4000833d00161d9400b87b28017003402381db00950016002800d025a02d405c808101c611bc376808501660412001c0af0ffa0324006812d015e) (ReplayFast.packedGroup 0 0x5400f801b0002001c00585e70df6233c23086ef1126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h33 h44 h58 h64 h94 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R u33 Z4101 33),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1070 u69 69),(R (R Z2165 u105 105) u108 108),(R (R Z3208 u94 94) u125 125)⟩,⟨Z456,Z1225,Z2415,Z3550⟩,⟨Z696,Z1507,(R u60 Z2661 60),Z3873⟩,⟨Z903,(R Z1654 u94 94),Z2847,(R u33 Z4003 33)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4140,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R Z1127 u94 94),(R u60 (R u44 Z2231 44) 60),Z3292⟩,⟨Z493,(R Z1313 u58 58),Z2470,Z3610⟩,⟨(R u71 Z739 71),Z1555,Z2692,Z3943⟩,⟨(R (R Z943 u3 3) u17 17),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2886,Z4026⟩⟩,⟨⟨⟨Z291,Z4160,Z291,Z291⟩,(R u71 Z1169 71),Z2329,Z3331⟩,⟨(R u44 Z559 44),(R (R Z1391 u89 89) u123 123),(R (R (R Z2565 u34 34) u49 49) u58 58),Z3763⟩,⟨Z787,Z1582,Z2781,Z3963⟩,⟨Z971,(R u101 Z1891 101),(R u57 Z2922 57),Z4046⟩⟩,⟨⟨(R u7 Z344 7),Z1200,Z2372,Z3469⟩,⟨Z629,Z1447,(R (R Z2641 u113 113) u123 123),Z3828⟩,⟨(R u65 Z843 65),Z1604,Z2804,Z3983⟩,⟨Z1017,Z2049,(R u57 Z3012 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4108,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1080,(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z3233 u64 64)⟩,⟨Z470,Z1229,(R Z2434 u103 103),Z3568⟩,⟨(R Z704 u94 94),Z1511,(R u60 Z2665 60),Z3877⟩,⟨Z907,(R Z1658 u94 94),(R Z2857 u103 103),Z4010⟩⟩,⟨⟨⟨Z182,Z4145,Z182,Z182⟩,(R u7 Z1135 7),(R u44 Z2236 44),Z3299⟩,⟨Z523,(R Z1362 u28 28),Z2477,Z3616⟩,⟨(R u71 Z746 71),Z1559,(R u101 Z2729 101),Z3948⟩,⟨Z948,(R (R Z1841 u34 34) u35 35),Z2894,Z4030⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4167,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1175 71),Z2356,Z3339⟩,⟨Z578,Z1422,(R u122 Z2584 122),Z3780⟩,⟨Z794,Z1586,Z2788,Z3968⟩,⟨(R Z995 u28 28),(R u101 Z1932 101),(R u122 (R u121 Z2978 121) 122),(R u33 Z4051 33)⟩⟩,⟨⟨(R u71 Z366 71),Z1209,Z2376,Z3495⟩,⟨Z637,(R (R Z1494 u89 89) u94 94),(R (R Z2646 u113 113) u123 123),Z3835⟩,⟨Z875,(R Z1627 u28 28),Z2813,Z3990⟩,⟨Z1021,Z2054,(R u57 Z3106 57),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4113,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1108,(R (R Z2221 u108 108) u123 123),Z3246⟩,⟨Z479,(R u57 Z1239 57),(R u44 Z2442 44),Z3574⟩,⟨(R u7 Z713 7),Z1515,Z2676,Z3882⟩,⟨Z915,Z1752,Z2863,Z4015⟩⟩,⟨⟨⟨Z187,Z4149,Z187,Z187⟩,(R u7 Z1145 7),(R u60 (R u44 Z2240 44) 60),Z3306⟩,⟨Z531,(R Z1366 u28 28),Z2485,Z3658⟩,⟨Z758,Z1564,Z2753,Z3954⟩,⟨Z956,Z1857,Z2901,Z4035⟩⟩,⟨⟨(R u71 Z321 71),Z1186,Z2362,Z3385⟩,⟨(R Z594 u108 108),Z1428,Z2601,Z3789⟩,⟨Z798,Z1591,Z2794,Z3974⟩,⟨Z1000,(R u101 Z1937 101),(R u122 (R u121 Z2982 121) 122),Z4058⟩⟩,⟨⟨(R u71 Z370 71),Z1215,Z2381,Z3506⟩,⟨Z652,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2651,Z3859⟩,⟨(R (R Z887 u2 2) u17 17),(R (R Z1631 u28 28) u64 64),Z2833,Z3994⟩,⟨Z1051,(R Z2058 u103 103),Z3166,(R u33 Z4079 33)⟩⟩⟩,⟨⟨⟨⟨Z87,Z4135,Z87,Z87⟩,(R Z1123 u94 94),(R u60 (R u44 Z2226 44) 60),(R (R Z3259 u123 123) u125 125)⟩,⟨Z483,Z1305,Z2450,Z3589⟩,⟨(R u7 Z723 7),Z1519,Z2683,Z3939⟩,⟨Z926,(R Z1761 u97 97),(R Z2881 u64 64),Z4019⟩⟩,⟨⟨⟨Z284,Z4154,Z284,Z284⟩,(R u71 Z1161 71),(R u101 Z2304 101),(R Z3313 u124 124)⟩,⟨(R Z545 u67 67),Z1384,Z2554,Z3727⟩,⟨Z774,Z1569,Z2771,Z3959⟩,⟨(R Z966 u67 67),Z1867,Z2909,Z4042⟩⟩,⟨⟨(R u7 Z339 7),Z1195,Z2368,Z3422⟩,⟨(R Z598 u108 108),Z1437,(R Z2619 u35 35),Z3824⟩,⟨Z802,Z1597,Z2799,Z3979⟩,⟨Z1005,(R u101 Z1941 101),(R u60 (R u57 Z3002 57) 60),Z4063⟩⟩,⟨⟨(R u65 Z424 65),Z1221,Z2409,Z3515⟩,⟨Z680,Z1503,(R u60 Z2656 60),Z3863⟩,⟨Z895,Z1639,Z2839,Z3999⟩,⟨Z1058,Z2117,(R (R Z3181 u58 58) u64 64),(R u33 Z4091 33)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4105,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1072 u69 69),Z2170,Z3211⟩,⟨Z459,Z1226,Z2418,Z3563⟩,⟨(R Z699 u94 94),Z1508,(R u60 Z2662 60),Z3874⟩,⟨Z904,(R Z1655 u94 94),Z2850,Z4005⟩⟩,⟨⟨⟨Z178,Z4141,Z178,Z178⟩,(R Z1128 u94 94),(R u60 (R u44 Z2233 44) 60),Z3293⟩,⟨(R (R Z515 u3 3) u9 9),(R (R Z1314 u28 28) u58 58),Z2471,Z3613⟩,⟨(R u71 Z740 71),Z1556,(R Z2694 u124 124),Z3944⟩,⟨Z944,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2887,Z4027⟩⟩,⟨⟨⟨Z293,Z4161,Z293,Z293⟩,(R u71 Z1171 71),Z2341,Z3333⟩,⟨Z574,(R Z1392 u123 123),(R (R (R Z2566 u34 34) u49 49) u58 58),Z3775⟩,⟨Z788,Z1583,Z2783,Z3964⟩,⟨(R Z991 u28 28),(R u101 Z1892 101),(R u57 Z2925 57),Z4048⟩⟩,⟨⟨(R u71 Z361 71),Z1202,Z2373,Z3472⟩,⟨Z631,Z1469,(R (R Z2642 u113 113) u123 123),Z3829⟩,⟨(R u65 Z849 65),Z1605,Z2805,Z3984⟩,⟨Z1018,Z2051,(R u57 Z3014 57),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4109,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1083,(R (R Z2218 u105 105) u108 108),(R Z3234 u64 64)⟩,⟨Z472,Z1231,Z2435,Z3569⟩,⟨Z705,Z1512,Z2666,Z3879⟩,⟨Z909,Z1749,(R Z2858 u103 103),Z4011⟩⟩,⟨⟨⟨Z184,Z4146,Z184,Z184⟩,(R u7 Z1137 7),(R u60 (R u44 Z2237 44) 60),Z3300⟩,⟨Z525,(R Z1363 u28 28),(R Z2482 u108 108),Z3617⟩,⟨(R u71 Z748 71),Z1560,(R u101 Z2736 101),Z3951⟩,⟨Z950,Z1850,Z2895,Z4032⟩⟩,⟨⟨(R u7 Z314 7),Z1177,Z2358,Z3341⟩,⟨Z580,Z1423,Z2586,Z3783⟩,⟨Z795,Z1588,Z2791,Z3971⟩,⟨(R Z996 u28 28),(R u101 Z1933 101),(R u122 (R u121 Z2979 121) 122),Z4053⟩⟩,⟨⟨(R u71 Z367 71),Z1210,Z2377,Z3500⟩,⟨Z638,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2647,Z3837⟩,⟨Z877,(R (R Z1628 u28 28) u64 64),Z2815,Z3991⟩,⟨Z1022,Z2055,(R u57 Z3112 57),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1112,(R (R Z2222 u105 105) u123 123),Z3247⟩,⟨Z480,(R u57 Z1242 57),Z2444,Z3575⟩,⟨(R u7 Z714 7),Z1516,Z2677,Z3883⟩,⟨Z916,Z1753,Z2866,Z4016⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4151,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u7 Z1146 7),(R u60 (R u44 Z2242 44) 60),Z3310⟩,⟨Z535,Z1372,(R Z2486 u108 108),Z3689⟩,⟨Z761,Z1565,Z2764,Z3955⟩,⟨Z958,Z1863,Z2906,(R u33 Z4036 33)⟩⟩,⟨⟨(R u71 Z330 71),Z1187,Z2365,Z3386⟩,⟨(R Z595 u108 108),Z1431,(R (R Z2615 u35 35) u49 49),Z3811⟩,⟨Z799,Z1592,Z2795,Z3975⟩,⟨Z1001,(R u101 Z1938 101),(R (R u122 Z2998 122) u124 124),Z4059⟩⟩,⟨⟨Z386,Z1217,Z2382,Z3508⟩,⟨Z659,(R (R Z1499 u89 89) u125 125),(R u60 Z2652 60),Z3860⟩,⟨Z891,(R (R Z1632 u28 28) u64 64),Z2834,Z3995⟩,⟨Z1053,(R Z2059 u103 103),Z3167,(R u33 Z4085 33)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4136,Z141,Z141⟩,(R Z1124 u94 94),(R u44 Z2227 44),(R (R Z3260 u123 123) u125 125)⟩,⟨Z484,(R (R Z1310 u28 28) u58 58),Z2463,Z3591⟩,⟨(R u7 Z725 7),Z1520,Z2685,Z3940⟩,⟨Z935,(R Z1762 u97 97),(R Z2883 u64 64),(R u33 Z4020 33)⟩⟩,⟨⟨⟨Z285,Z4156,Z285,Z285⟩,(R u71 Z1163 71),(R u101 Z2311 101),(R Z3316 u124 124)⟩,⟨Z546,(R Z1388 u89 89),(R (R (R Z2562 u34 34) u49 49) u58 58),Z3755⟩,⟨Z777,Z1579,(R (R Z2777 u38 38) u53 53),Z3960⟩,⟨(R Z968 u67 67),(R Z1868 u108 108),Z2910,Z4043⟩⟩,⟨⟨(R u7 Z340 7),Z1196,Z2369,Z3425⟩,⟨Z599,(R Z1442 u124 124),(R (R Z2620 u35 35) u49 49),Z3825⟩,⟨Z803,Z1598,Z2800,Z3980⟩,⟨Z1009,Z1957,(R u60 (R u57 Z3003 57) 60),Z4064⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1222,Z2411,Z3545⟩,⟨Z685,Z1504,(R u60 Z2658 60),Z3864⟩,⟨Z897,Z1641,Z2841,Z4000⟩,⟨Z1060,(R u44 Z2130 44),(R Z3183 u58 58),(R u33 Z4093 33)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4106,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1075 u69 69),(R u44 Z2177 44),Z3225⟩,⟨Z467,Z1227,Z2420,Z3564⟩,⟨(R Z701 u94 94),Z1509,Z2663,Z3875⟩,⟨Z905,(R Z1656 u94 94),(R Z2853 u103 103),Z4008⟩⟩,⟨⟨⟨Z179,Z4142,Z179,Z179⟩,Z1129,(R u44 Z2234 44),Z3294⟩,⟨Z520,(R (R Z1335 u89 89) u94 94),Z2475,Z3614⟩,⟨(R u71 Z742 71),Z1557,(R Z2697 u124 124),Z3945⟩,⟨Z945,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2888,Z4028⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4163,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1172 71),Z2345,Z3335⟩,⟨Z575,(R (R Z1393 u89 89) u123 123),(R (R Z2567 u34 34) u58 58),Z3776⟩,⟨Z790,Z1584,Z2784,Z3965⟩,⟨(R Z992 u28 28),(R u101 Z1901 101),(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58),Z4049⟩⟩,⟨⟨(R u71 Z364 71),Z1205,Z2374,Z3473⟩,⟨Z632,Z1470,(R Z2643 u113 113),Z3830⟩,⟨(R (R Z859 u89 89) u113 113),Z1606,Z2806,(R u33 Z3985 33)⟩,⟨Z1019,Z2052,(R u60 (R u44 Z3060 44) 60),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4110,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1094,(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z3235 u64 64)⟩,⟨Z477,Z1232,(R u44 Z2436 44),Z3570⟩,⟨(R u7 Z707 7),Z1513,(R u60 Z2667 60),Z3880⟩,⟨Z912,Z1750,Z2859,Z4012⟩⟩,⟨⟨⟨Z185,Z4147,Z185,Z185⟩,(R u7 Z1139 7),(R u44 Z2238 44),Z3304⟩,⟨Z526,(R Z1364 u28 28),(R Z2483 u108 108),Z3619⟩,⟨(R u71 Z751 71),Z1562,(R u101 Z2742 101),Z3952⟩,⟨Z952,Z1851,Z2898,Z4033⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1182,Z2359,Z3353⟩,⟨Z586,Z1425,(R Z2590 u113 113),Z3784⟩,⟨Z796,Z1589,Z2792,Z3972⟩,⟨Z997,(R u101 Z1934 101),(R u122 (R u121 Z2980 121) 122),Z4056⟩⟩,⟨⟨(R u71 Z368 71),Z1212,Z2378,Z3501⟩,⟨(R Z647 u69 69),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2648,Z3854⟩,⟨Z879,(R (R Z1629 u28 28) u64 64),Z2824,Z3992⟩,⟨Z1023,Z2056,(R u57 Z3118 57),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4133,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1115,(R u44 Z2224 44),Z3257⟩,⟨Z481,(R u57 Z1248 57),(R u44 Z2446 44),Z3577⟩,⟨(R u7 Z720 7),Z1517,Z2679,Z3884⟩,⟨Z917,Z1754,Z2872,Z4017⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4152,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u7 Z1148 7),(R u60 (R u44 Z2243 44) 60),(R Z3311 u124 124)⟩,⟨Z538,Z1373,(R Z2487 u108 108),Z3710⟩,⟨Z770,Z1566,Z2766,Z3956⟩,⟨Z961,(R Z1865 u108 108),Z2907,Z4038⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1191,Z2366,Z3388⟩,⟨(R Z596 u108 108),Z1432,(R Z2616 u49 49),Z3816⟩,⟨Z800,Z1594,Z2796,Z3976⟩,⟨Z1002,(R u101 Z1939 101),(R u60 (R u57 Z3000 57) 60),Z4060⟩⟩,⟨⟨(R u65 Z415 65),Z1219,Z2388,Z3509⟩,⟨Z665,Z1501,Z2654,Z3861⟩,⟨Z892,Z1637,Z2836,Z3997⟩,⟨Z1054,(R Z2060 u103 103),(R (R Z3179 u58 58) u64 64),(R u33 Z4087 33)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4138,Z158,Z158⟩,Z1125,(R u44 Z2228 44),(R Z3262 u123 123)⟩,⟨Z490,(R (R Z1311 u28 28) u58 58),Z2464,Z3596⟩,⟨(R u71 Z733 71),Z1525,Z2686,Z3941⟩,⟨(R (R Z938 u3 3) u17 17),(R Z1763 u97 97),(R Z2884 u64 64),Z4022⟩⟩,⟨⟨⟨Z287,Z4157,Z287,Z287⟩,(R u71 Z1165 71),(R u101 Z2317 101),Z3326⟩,⟨Z551,(R (R Z1389 u89 89) u123 123),(R (R Z2563 u49 49) u58 58),Z3756⟩,⟨Z780,Z1580,(R (R Z2778 u38 38) u53 53),Z3961⟩,⟨(R Z969 u67 67),(R Z1869 u108 108),Z2911,Z4044⟩⟩,⟨⟨(R u7 Z342 7),Z1197,Z2370,Z3428⟩,⟨Z626,(R Z1444 u124 124),Z2626,Z3826⟩,⟨Z804,Z1600,Z2801,Z3981⟩,⟨Z1012,Z2011,(R u57 Z3010 57),(R u33 Z4065 33)⟩⟩,⟨⟨Z440,Z1223,Z2412,Z3547⟩,⟨Z687,Z1505,Z2659,Z3866⟩,⟨Z901,Z1650,Z2843,Z4001⟩,⟨Z1064,(R (R (R Z2142 u34 34) u41 41) u58 58),(R (R Z3184 u58 58) u64 64),(R u33 Z4095 33)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4107,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1076,Z2214,(R Z3232 u64 64)⟩,⟨Z469,Z1228,(R Z2432 u103 103),Z3566⟩,⟨(R Z702 u94 94),Z1510,(R u60 Z2664 60),Z3876⟩,⟨Z906,Z1657,(R Z2856 u103 103),Z4009⟩⟩,⟨⟨⟨Z181,Z4143,Z181,Z181⟩,(R u7 Z1132 7),(R u60 (R u44 Z2235 44) 60),Z3298⟩,⟨Z522,Z1341,Z2476,Z3615⟩,⟨(R u71 Z745 71),Z1558,(R Z2699 u124 124),(R u33 Z3946 33)⟩,⟨Z947,Z1818,Z2889,Z4029⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4164,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1174 71),Z2348,Z3337⟩,⟨Z577,Z1421,(R u122 Z2578 122),Z3778⟩,⟨Z791,Z1585,Z2786,(R u33 Z3966 33)⟩,⟨(R Z994 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u122 (R u121 Z2977 121) 122),Z4050⟩⟩,⟨⟨(R u71 Z365 71),Z1206,Z2375,Z3489⟩,⟨Z635,Z1487,(R (R Z2644 u113 113) u123 123),Z3833⟩,⟨Z864,Z1608,Z2811,Z3987⟩,⟨Z1020,Z2053,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4112,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1105,(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3236 u64 64)⟩,⟨Z478,Z1233,Z2439,Z3572⟩,⟨(R u7 Z710 7),Z1514,Z2674,Z3881⟩,⟨Z914,Z1751,Z2860,Z4013⟩⟩,⟨⟨⟨Z186,Z4148,Z186,Z186⟩,(R u7 Z1141 7),(R u60 (R u44 Z2239 44) 60),Z3305⟩,⟨Z529,(R Z1365 u28 28),(R Z2484 u108 108),Z3620⟩,⟨Z754,Z1563,(R (R Z2748 u113 113) u125 125),Z3953⟩,⟨Z954,Z1856,Z2900,Z4034⟩⟩,⟨⟨(R u71 Z320 71),Z1184,Z2361,Z3382⟩,⟨Z593,Z1426,Z2594,Z3787⟩,⟨Z797,Z1590,Z2793,Z3973⟩,⟨Z999,(R u101 Z1936 101),(R u122 (R u121 Z2981 121) 122),Z4057⟩⟩,⟨⟨(R u71 Z369 71),Z1213,Z2380,Z3505⟩,⟨(R Z651 u69 69),(R (R Z1497 u94 94) u125 125),(R u60 Z2649 60),Z3858⟩,⟨Z882,(R Z1630 u64 64),(R (R Z2829 u39 39) u53 53),Z3993⟩,⟨Z1050,Z2057,Z3158,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4134,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1121,(R u44 Z2225 44),(R (R Z3258 u123 123) u125 125)⟩,⟨Z482,Z1288,(R u44 Z2448 44),Z3579⟩,⟨(R u7 Z722 7),Z1518,Z2680,Z3886⟩,⟨Z922,(R Z1760 u97 97),(R Z2880 u64 64),Z4018⟩⟩,⟨⟨⟨Z247,Z4153,Z247,Z247⟩,(R u7 Z1149 7),(R u44 Z2245 44),(R Z3312 u124 124)⟩,⟨(R Z541 u67 67),Z1375,Z2541,Z3713⟩,⟨Z772,Z1568,Z2768,Z3958⟩,⟨(R Z964 u67 67),(R Z1866 u108 108),Z2908,Z4041⟩⟩,⟨⟨Z334,Z1193,Z2367,Z3390⟩,⟨(R Z597 u108 108),Z1434,(R (R Z2618 u35 35) u49 49),Z3823⟩,⟨Z801,Z1595,Z2798,Z3978⟩,⟨Z1004,(R u101 Z1940 101),(R u60 (R u57 Z3001 57) 60),Z4061⟩⟩,⟨⟨(R u65 Z418 65),Z1220,(R (R Z2404 u39 39) u45 45),Z3512⟩,⟨Z678,Z1502,(R u60 Z2655 60),Z3862⟩,⟨Z894,Z1638,Z2837,Z3998⟩,⟨Z1056,(R Z2061 u103 103),(R (R Z3180 u58 58) u64 64),(R u33 Z4089 33)⟩⟩⟩,⟨⟨⟨⟨Z161,Z4139,Z161,Z161⟩,(R Z1126 u94 94),(R u60 (R u44 Z2229 44) 60),(R (R Z3263 u123 123) u125 125)⟩,⟨Z491,(R (R Z1312 u28 28) u58 58),Z2465,Z3602⟩,⟨(R u71 Z736 71),Z1553,Z2689,Z3942⟩,⟨(R (R Z940 u3 3) u17 17),Z1799,(R Z2885 u64 64),Z4025⟩⟩,⟨⟨⟨Z290,Z4158,Z290,Z290⟩,(R u71 Z1167 71),(R (R Z2325 u105 105) u125 125),Z3328⟩,⟨(R u44 Z555 44),(R (R Z1390 u89 89) u123 123),(R (R Z2564 u34 34) u49 49),Z3757⟩,⟨Z783,Z1581,Z2780,Z3962⟩,⟨Z970,(R Z1870 u108 108),(R u57 Z2919 57),Z4045⟩⟩,⟨⟨(R u7 Z343 7),Z1199,Z2371,Z3456⟩,⟨Z628,(R Z1446 u124 124),Z2639,Z3827⟩,⟨(R u65 Z840 65),Z1603,Z2802,Z3982⟩,⟨Z1016,(R (R Z2033 u38 38) u39 39),(R u57 Z3011 57),Z4067⟩⟩,⟨⟨Z452,Z1224,Z2414,Z3548⟩,⟨Z693,Z1506,Z2660,Z3868⟩,⟨Z902,(R Z1653 u94 94),Z2845,Z4002⟩,⟨Z1067,Z2161,(R u122 Z3201 122),(R u33 Z4099 33)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
