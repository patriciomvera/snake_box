import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2486094 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (node (lf 3691307031) (lf 126458870415456) (lf 3691307031) (lf 3691307031)) (lf 136904298930389) (lf 62129856946257)) (node (node (lf 1466515) (lf 14228185172) (lf 1466515) (lf 1466515)) (lf 140200551833759) (lf 69825498701911) (lf 16443547861)) (node (node (lf 12819095707) (lf 14362001448) (lf 12819095707) (lf 12819095707)) (lf 8560262138234951729288) (lf 130307766132933) (lf 140203773386943)) (node (node (lf 1053937981860438178) (lf 136352327729216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5839151123) (lf 16846266603) (lf 3178801))) (node (node (node (lf 1368199) (lf 3506545) (lf 1368199) (lf 1368199)) (node (lf 532521) (lf 139654083887216) (lf 532521) (lf 532521)) (lf 14967087323) (lf 1085498367919587504)) (node (node (lf 47832447000599) (lf 10200875032) (lf 47832447000599) (lf 47832447000599)) (lf 811075) (lf 140202699579551) (lf 16712106216)) (node (node (lf 87045020344130017658339344) (lf 123156845821996) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 5436448837) (lf 131407143526599) (lf 70926889525345)) (node (node (lf 7449468967) (lf 16644595832) (lf 7449468967) (lf 7449468967)) (lf 14832836821) (lf 68727060930605) (lf 3162439))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (lf 12953542829) (lf 53332555767885) (lf 1007667)) (node (node (lf 10330573015638421454856) (lf 136349643374616) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 125908377215173) (lf 123710025212121) (lf 16980599019)) (node (node (lf 8264866511433774596240) (lf 123157516910646) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 909391) (lf 66527500754985) (lf 3490053)) (node (node (lf 35737416605737) (lf 14228774996) (lf 35737416605737) (lf 35737416605737)) (lf 999917878962176150) (lf 139104127590605) (lf 3375445))) (node (node (node (lf 3288473609) (lf 10201653272) (lf 3288473609) (lf 3288473609)) (lf 69823216705591) (lf 139103322218709) (lf 2007157)) (node (node (lf 1279072873855819788) (lf 125354795368476) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 57729259987013) (lf 6778806307) (lf 16980599005)) (node (node (lf 56627600613411) (lf 126456320278586) (lf 56627600613411) (lf 56627600613411)) (lf 132505178579145) (lf 136905372803303) (lf 3522841)) (node (node (lf 1080961229026328720) (lf 117661971955796) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 53332287332377) (lf 110620845065368920025317422) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (node (lf 104465887019174) (lf 139653010145376) (lf 104465887019174) (lf 104465887019174)) (lf 136903762026649) (lf 111225344864161882050265136)) (node (node (lf 14161240211) (lf 15033491552) (lf 14161240211) (lf 14161240211)) (lf 1581121) (lf 69825364418591) (lf 8121147447)) (node (node (lf 14966841503) (lf 16107044904) (lf 14966841503) (lf 14966841503)) (lf 12175328519692063703106) (lf 16443547845) (lf 140203706269886)) (node (node (lf 1351106279510458380) (lf 13423370312) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14430134419) (lf 16040943787) (lf 3473717))) (node (node (node (lf 40134925950981) (lf 3424627) (lf 40134925950981) (lf 40134925950981)) (lf 991273) (lf 14967070931) (lf 1085497268139327664)) (node (node (lf 118207768879251) (lf 105563317338136) (lf 118207768879251) (lf 118207768879251)) (lf 1859779) (lf 9371950412022486253726) (lf 136905574121688)) (node (node (lf 106113677910169) (lf 136350985551916) (lf 106113677910169) (lf 106113677910169)) (lf 5167947789) (lf 1044962122311188646) (lf 70926084087873)) (node (node (lf 16040468655) (lf 13422420040) (lf 16040468655) (lf 16040468655)) (lf 1761367) (lf 68726792233005) (lf 3375433))) (node (node (node (lf 9961593105864873607174) (lf 3441021) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16980074669) (lf 53332555702301) (lf 111830139851395718072385586)) (node (node (lf 14563877001) (lf 94568469331996) (lf 14563877001) (lf 14563877001)) (lf 1026937276964839618) (lf 123709890961617) (lf 17114816731)) (node (node (lf 1466531) (lf 136351656640566) (lf 1466531) (lf 1466531)) (lf 1958095) (lf 62129454227497) (lf 3178765)) (node (node (lf 62125695672337) (lf 15034081376) (lf 62125695672337) (lf 62125695672337)) (lf 1777753) (lf 8855504637150434525356) (lf 3490133))) (node (node (node (lf 5436219409) (lf 1105960) (lf 5436219409) (lf 5436219409)) (lf 106115691405495) (lf 139103322218653) (lf 991349)) (node (node (lf 2214846487) (lf 138548935098396) (lf 2214846487) (lf 2214846487)) (lf 99135754527527676485877768) (lf 15772459235) (lf 2089087)) (node (node (lf 100617059360931) (lf 139650460008506) (lf 100617059360931) (lf 100617059360931)) (lf 132505178579089) (lf 132506789388489) (lf 3178785)) (node (node (lf 3959873587) (lf 131955623329876) (lf 3959873587) (lf 3959873587)) (lf 53332287234073) (lf 140203907735787) (lf 3440993)))) (node (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (node (lf 855784546461073558) (lf 138553766936676) (lf 855784546461073558) (lf 855784546461073558)) (lf 136903761928345) (lf 132507192107217)) (node (node (lf 14295474329) (lf 16107044871) (lf 14295474329) (lf 14295474329)) (lf 11806492703664705503264) (lf 123710025195735) (lf 7986798679)) (node (node (lf 53328528793625) (lf 100067101294636) (lf 53328528793625) (lf 53328528793625)) (lf 1925325) (lf 61029808365639) (lf 70927023841377)) (node (node (lf 1450157) (lf 14362894422) (lf 1450157) (lf 1450157)) (lf 102762974726248130400632900) (lf 68727060930667) (lf 3522875))) (node (node (node (lf 110511187435657) (lf 3375481) (lf 110511187435657) (lf 110511187435657)) (lf 8120705049) (lf 9224371956933029675162) (lf 958547)) (node (node (lf 100615985488019) (lf 10201194520) (lf 100615985488019) (lf 100615985488019)) (lf 55531042054213) (lf 53332690018385) (lf 8389615707)) (node (node (lf 106113677893785) (lf 105565330604086) (lf 106113677893785) (lf 106113677893785)) (lf 14832738501) (lf 62129454243941) (lf 3252619)) (node (node (lf 12819226791) (lf 123158724870216) (lf 12819226791) (lf 12819226791)) (lf 103367511432038939215151126) (lf 139104127639781) (lf 3490121))) (node (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (lf 16980123805) (lf 68725718556701) (lf 2007219)) (node (node (lf 32437539397651) (lf 10469531676) (lf 32437539397651) (lf 32437539397651)) (lf 98531217785703672605851654) (lf 8302034753247350751392) (lf 2072701)) (node (node (lf 15235080355) (lf 12482797626) (lf 15235080355) (lf 15235080355)) (lf 62128917192781) (lf 66528037642313) (lf 3260687)) (node (node (lf 91880723694654925561987088) (lf 16107044943) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 48934106603545) (lf 1957999) (lf 3424599))) (node (node (node (lf 11879456905) (lf 12483354682) (lf 11879456905) (lf 11879456905)) (lf 106115691372719) (lf 8265136760400524181660) (lf 7852564565)) (node (node (lf 6375596059) (lf 12482723880) (lf 6375596059) (lf 6375596059)) (lf 110514274869385) (lf 1876069) (lf 115457138711704186634747998)) (node (node (lf 1035923583015338118) (lf 12885549120) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 132506252353681) (lf 1080992019110461640) (lf 3457315)) (node (node (lf 12282388643) (lf 123159664394326) (lf 12282388643) (lf 12282388643)) (lf 119311441764505) (lf 140203773485287) (lf 3539297)))) (node (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (node (lf 991287) (lf 138553901154406) (lf 991287) (lf 991287)) (lf 1794139) (lf 132507057856721)) (node (node (lf 14228357272) (lf 16912449543) (lf 14228357272) (lf 14228357272)) (lf 106115624206496) (lf 123710025162911) (lf 8121032793)) (node (node (lf 53328528777233) (lf 109962706092076) (lf 53328528777233) (lf 53328528777233)) (lf 1925315) (lf 108203214782563847118569510) (lf 70927023743073)) (node (node (lf 4228259887) (lf 15302418532) (lf 4228259887) (lf 4228259887)) (lf 12544308438262509879364) (lf 68727060930661) (lf 3375425))) (node (node (node (lf 24740957921293) (lf 3473785) (lf 24740957921293) (lf 24740957921293)) (lf 11585104749883086422042) (lf 53332555816989) (lf 974931)) (node (node (lf 7895918115861830975622) (lf 123155503644696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 55531042021381) (lf 106390194929471084095537184) (lf 8523833403)) (node (node (lf 106113677861009) (lf 12214460470) (lf 106113677861009) (lf 106113677861009)) (lf 8707854109071898083468) (lf 66528037642343) (lf 3350935)) (node (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (lf 122610110881943) (lf 132507057823917) (lf 3260747))) (node (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (lf 138550948757660) (lf 123709890977949) (lf 1859795)) (node (node (lf 981871590655615122) (lf 13892812828) (lf 981871590655615122) (lf 981871590655615122)) (lf 8486430125394151096454) (lf 1013430876934635680) (lf 14020102025499227553884)) (node (node (lf 15302230178) (lf 116560715481146) (lf 15302230178) (lf 15302230178)) (lf 62128917192721) (lf 108807751488355205487820872) (lf 3522835)) (node (node (lf 106114751766673) (lf 16912449615) (lf 106114751766673) (lf 106114751766673)) (lf 66526426882121) (lf 62129856897071) (lf 3359067))) (node (node (node (lf 1812127763) (lf 13422362631) (lf 1812127763) (lf 1812127763)) (lf 140200686117023) (lf 1826911) (lf 16712114405)) (node (node (lf 10805829783) (lf 13422362664) (lf 10805829783) (lf 10805829783)) (lf 128106595147913) (lf 13134604257418382426180) (lf 115457138711701987074490430)) (node (node (lf 32438747504683) (lf 123158187999296) (lf 32438747504683) (lf 32438747504683)) (lf 5839167571) (lf 7449960547) (lf 3391789)) (node (node (lf 837769598262853778) (lf 136353804124246) (lf 837769598262853778) (lf 837769598262853778)) (lf 136903762043081) (lf 8855513644349823500462) (lf 3457381))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 34638307581975) (lf 131956428636256) (lf 34638307581975) (lf 34638307581975)) (lf 123709622493337) (lf 62129722695761)) (node (node (lf 1728659) (lf 14362001415) (lf 1728659) (lf 1728659)) (lf 7084410014100092207262) (lf 53332690001951) (lf 8523817079)) (node (node (lf 14966579355) (lf 15033172008) (lf 14966579355) (lf 14966579355)) (lf 8560262142083443769480) (lf 15906709733) (lf 140204511707358)) (node (node (lf 1053944578930204834) (lf 138551351017536) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14430150867) (lf 15906726059) (lf 3375413))) (node (node (node (lf 1630343) (lf 3539313) (lf 1630343) (lf 1630343)) (node (lf 532505) (lf 138555109113976) (lf 532505) (lf 532505)) (lf 14832853203) (lf 8892402629997261095088)) (node (node (lf 47832446984211) (lf 94568200896536) (lf 47832446984211) (lf 47832446984211)) (lf 1614019) (lf 8265145767599913156766) (lf 16712106200)) (node (node (lf 87046200935750735069642768) (lf 125355869110316) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 7315529805) (lf 131407143297191) (lf 70926889525313)) (node (node (lf 7449600047) (lf 16912449603) (lf 7449600047) (lf 7449600047)) (lf 14564368581) (lf 62129722466349) (lf 3211591))) (node (node (node (lf 94568470151309) (lf 3375485) (lf 94568470151309) (lf 94568470151309)) (lf 12953542813) (lf 68725987057749) (lf 811091)) (node (node (lf 14563877015) (lf 138548666662936) (lf 14563877015) (lf 14563877015)) (lf 125908377247941) (lf 123710025212113) (lf 16980599003)) (node (node (lf 10699552943005631823907) (lf 125356540198966) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 1712335) (lf 57731273269289) (lf 3514795)) (node (node (lf 26941055115281) (lf 14362001487) (lf 26941055115281) (lf 26941055115281)) (lf 972895731106496662) (lf 139104127590573) (lf 3391829))) (node (node (node (lf 5435957257) (lf 10469212167) (lf 5435957257) (lf 5435957257)) (lf 69823216705583) (lf 123709890928797) (lf 8389599349)) (node (node (lf 1286299) (lf 126454307012636) (lf 1286299) (lf 1286299)) (lf 40136939708425) (lf 7181492323) (lf 16980549869)) (node (node (lf 56628003282983) (lf 131953878499386) (lf 56628003282983) (lf 56628003282983)) (lf 114912724066449) (lf 132506789404873) (lf 3195163)) (node (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (lf 66526426865737) (lf 110621361578709332567638062) (lf 3342687)))) (node (node (node (node (lf 1597587) (lf 3178857) (lf 1597587) (lf 1597587)) (node (lf 104465887019158) (lf 126459138850916) (lf 104465887019158) (lf 104465887019158)) (lf 136904298930377) (lf 111225898279995991730552880)) (node (node (lf 10537345171) (lf 15301640199) (lf 10537345171) (lf 10537345171)) (lf 4362592305) (lf 105784551419033653416149022) (lf 8523800679)) (node (node (lf 8191210140627843104918) (lf 16643981352) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1695949) (lf 9003074085041039229124) (lf 1148555359906676926)) (node (node (lf 1351139265060642858) (lf 14227767363) (lf 1351139265060642858) (lf 1351139265060642858)) (lf 14698569875) (lf 9224444023324234498218) (lf 3506485))) (node (node (node (lf 40133852274697) (lf 3506547) (lf 40133852274697) (lf 40133852274697)) (lf 991257) (lf 16846151899) (lf 974965)) (node (node (lf 100615985504407) (lf 10201096216) (lf 100615985504407) (lf 100615985504407)) (lf 1613893) (lf 1843297) (lf 2056315)) (node (node (lf 123705863954585) (lf 138550008840236) (lf 123705863954585) (lf 123705863954585)) (lf 14027432133) (lf 1071984270166769830) (lf 3187075)) (node (node (lf 11745452199) (lf 13893173320) (lf 11745452199) (lf 11745452199)) (lf 52232775721031) (lf 132507057873125) (lf 3408201))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (lf 16980074653) (lf 68725987057693) (lf 2056437)) (node (node (lf 972865490711134344) (lf 100066027552796) (lf 972865490711134344) (lf 972865490711134344)) (lf 1630279) (lf 123709890961569) (lf 17114816699)) (node (node (lf 1859747) (lf 138550679928886) (lf 1859747) (lf 1859747)) (lf 1712209) (lf 66527500738633) (lf 3162383)) (node (node (lf 62126769446953) (lf 15301640271) (lf 62126769446953) (lf 62126769446953)) (lf 53332287348821) (lf 9298240007368015970476) (lf 3539285))) (node (node (node (lf 82209907429036952849055752) (lf 11543085063) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106115691405487) (lf 139103053717709) (lf 8389566565)) (node (node (lf 4228128799) (lf 139648446742556) (lf 4228128799) (lf 4228128799)) (lf 99135754527527676485861384) (lf 15369789603) (lf 70927023595583)) (node (node (lf 127005875298467) (lf 12885450816) (lf 127005875298467) (lf 127005875298467)) (lf 132506252353737) (lf 136904835899593) (lf 3211553)) (node (node (lf 3959840803) (lf 136353669906516) (lf 3959840803) (lf 3959840803)) (lf 123709622509781) (lf 140203907735783) (lf 3473761)))) (node (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 532535) (lf 139653278580836) (lf 532535) (lf 532535)) (lf 8265118743802991411352) (lf 132507192107185)) (node (node (lf 10470228114) (lf 16107233392) (lf 10470228114) (lf 10470228114)) (lf 12953575601) (lf 140202833862875) (lf 7986798647)) (node (node (lf 53330676293663) (lf 102266124582956) (lf 53330676293663) (lf 53330676293663)) (lf 1794255) (lf 108203214782563847118798918) (lf 70927023841345)) (node (node (lf 15906250925) (lf 15033172035) (lf 15906250925) (lf 15906250925)) (lf 12544200349672429731908) (lf 62129722712109) (lf 3211583))) (node (node (node (lf 83572548509830) (lf 3408249) (lf 83572548509830) (lf 83572548509830)) (lf 1531963) (lf 1810525) (lf 958515)) (node (node (lf 118209782145171) (lf 13892780056) (lf 118209782145171) (lf 118209782145171)) (lf 46734143692805) (lf 70925010280529) (lf 8389615675)) (node (node (lf 123705863938201) (lf 12214362166) (lf 123705863938201) (lf 123705863938201)) (lf 15906480325) (lf 66527500755045) (lf 3260675)) (node (node (lf 16040452263) (lf 125357748158536) (lf 16040452263) (lf 16040452263)) (lf 103367511405016791359471638) (lf 130307900350637) (lf 3162443))) (node (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (lf 16979959965) (lf 68725718491165) (lf 2056419)) (node (node (lf 50031738724379) (lf 13087506460) (lf 50031738724379) (lf 50031738724379)) (lf 98531217821735768159698950) (lf 1013431976714764448) (lf 114852675792889672658419804)) (node (node (lf 15369347235) (lf 13087752250) (lf 15369347235) (lf 15369347235)) (lf 62128917192777) (lf 66528037642281) (lf 3293455)) (node (node (lf 106114751783085) (lf 16107823216) (lf 106114751783085) (lf 106114751783085)) (lf 53332287348809) (lf 62129856929895) (lf 3473751))) (node (node (node (lf 14026940553) (lf 12885426183) (lf 14026940553) (lf 14026940553)) (lf 106115691372703) (lf 9298167940976811344028) (lf 958565)) (node (node (lf 4228112407) (lf 12885426216) (lf 4228112407) (lf 4228112407)) (lf 119311039013063) (lf 107598678076773038304280644) (lf 115457138711704186634747966)) (node (node (lf 2751782921) (lf 13893107776) (lf 2751782921) (lf 2751782921)) (lf 8265082710607389065360) (lf 1117020816129425608) (lf 3211559)) (node (node (lf 12282388627) (lf 125358687682646) (lf 12282388627) (lf 12282388627)) (lf 123709622509769) (lf 131407411994799) (lf 3375461)))) (node (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (node (lf 4362526761) (lf 139653412798566) (lf 4362526761) (lf 4362526761)) (lf 6376104027) (lf 132507057660081)) (node (node (lf 1237015) (lf 16912539772) (lf 1237015) (lf 1237015)) (lf 565315) (lf 140202833862815) (lf 113643749955258445950943320)) (node (node (lf 53330676293661) (lf 13892943916) (lf 53330676293661) (lf 53330676293661)) (lf 1925339) (lf 131407277777095) (lf 70927023611969)) (node (node (lf 7449485359) (lf 15436636262) (lf 7449485359) (lf 7449485359)) (lf 12544308438262711230532) (lf 62129722662989) (lf 3522881))) (node (node (node (lf 24740957888517) (lf 3506553) (lf 24740957888517) (lf 24740957888517)) (lf 94905178124557991190806554) (lf 68725718605909) (lf 974899)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 97926681115943859833552900) (lf 106390194929471084095471648) (lf 8255266875)) (node (node (lf 123705863905425) (lf 13893025846) (lf 123705863905425) (lf 123705863905425)) (lf 663631) (lf 62129454243913) (lf 3416479)) (node (node (lf 62125695688749) (lf 138551887888456) (lf 62125695688749) (lf 62125695688749)) (lf 119311441649815) (lf 139104396091597) (lf 3342667))) (node (node (node (lf 2214731789) (lf 3506559) (lf 2214731789) (lf 2214731789)) (lf 138551351410844) (lf 139103053766869) (lf 1859763)) (node (node (lf 981886983818403986) (lf 116558702215196) (lf 981886983818403986) (lf 981886983818403986)) (lf 8486466157489704943750) (lf 1859683) (lf 14020088513050675347548)) (node (node (lf 1867948) (lf 117660227125306) (lf 1867948) (lf 1867948)) (lf 101553310987325458780586000) (lf 132506789404901) (lf 3211543)) (node (node (lf 132504104607917) (lf 16913129596) (lf 132504104607917) (lf 132504104607917)) (lf 48934106505241) (lf 69826572574767) (lf 3490139))) (node (node (node (lf 10109185075051814371347) (lf 13422878792) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 140200551866551) (lf 53332690034775) (lf 16712114389)) (node (node (lf 12819112095) (lf 647208) (lf 12819112095) (lf 12819112095)) (lf 8560262142083443769540) (lf 13134604257418583777348) (lf 115457101795695841518534718)) (node (node (lf 32438613270563) (lf 125357211287616) (lf 32438613270563) (lf 32438613270563)) (lf 6107603027) (lf 7449960491) (lf 3440941)) (node (node (lf 20670480434) (lf 138552827412566) (lf 20670480434) (lf 20670480434)) (lf 119311441666201) (lf 9372026984762365821102) (lf 3506533))))) (node (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 105015642841255) (lf 136354475212896) (lf 105015642841255) (lf 105015642841255)) (lf 136903762026697) (lf 111225898279995991999184976)) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (lf 9371810785588751483038) (lf 69825498701855) (lf 8121147495)) (node (node (lf 12819095703) (lf 15301640232) (lf 12819095703) (lf 12819095703)) (lf 8560262142083443753096) (lf 15638241477) (lf 140204511707326)) (node (node (lf 1417261) (lf 139650862661696) (lf 1417261) (lf 1417261)) (lf 14698586323) (lf 16040943843) (lf 3391797))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 991297) (lf 139654620758136) (lf 991297) (lf 991297)) (lf 16846135515) (lf 1085498367919390896)) (node (node (lf 84022336846697872777953286) (lf 100065759117336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1630403) (lf 9371954918371161129118) (lf 136905574121688)) (node (node (lf 88521357631641) (lf 126455380754476) (lf 88521357631641) (lf 88521357631641)) (lf 6241755205) (lf 1071984270166999238) (lf 70926889394241)) (node (node (lf 11879702695) (lf 16913031292) (lf 11879702695) (lf 11879702695)) (lf 14832804037) (lf 68726792429613) (lf 3227975))) (node (node (node (lf 112161730035853) (lf 3391869) (lf 112161730035853) (lf 112161730035853)) (lf 16980123835) (lf 53332555767837) (lf 811059)) (node (node (lf 119307817394327) (lf 139648178307096) (lf 119307817394327) (lf 119307817394327)) (lf 954875284611965122) (lf 123710025179297) (lf 16980598971)) (node (node (lf 1368227) (lf 126456051843126) (lf 1368227) (lf 1368227)) (lf 1695943) (lf 66528037642341) (lf 3522821)) (node (node (lf 62125695672361) (lf 14362992726) (lf 62125695672361) (lf 62125695672361)) (lf 999917878962077846) (lf 130307497500845) (lf 3424597))) (node (node (node (lf 3288604689) (lf 10470088732) (lf 3288604689) (lf 3288604689)) (lf 69823216705567) (lf 139103322218701) (lf 8121131109)) (node (node (lf 14832345243) (lf 131951865233436) (lf 14832345243) (lf 14832345243)) (lf 99135754527527676485877828) (lf 6913024035) (lf 16980484317)) (node (node (lf 56628540153895) (lf 136351925076026) (lf 56628540153895) (lf 56628540153895)) (lf 132506252353741) (lf 136904835915977) (lf 3490077)) (node (node (lf 450611) (lf 125358553464916) (lf 450611) (lf 450611)) (lf 48933972287513) (lf 110621361574202983892762670) (lf 3375457)))) (node (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (node (lf 100617260679318) (lf 131956697071716) (lf 100617260679318) (lf 100617260679318)) (lf 123709622395033) (lf 111225898279994892218925104)) (node (node (lf 14295441555) (lf 15301927012) (lf 14295441555) (lf 14295441555)) (lf 4362592289) (lf 105785658228184424664121374) (lf 8523800663)) (node (node (lf 1318945) (lf 16912449576) (lf 1318945) (lf 1318945)) (lf 1679555) (lf 1892455) (lf 70927023841401)) (node (node (lf 1351139265060642828) (lf 14228676692) (lf 1351139265060642828) (lf 1351139265060642828)) (lf 8043744303020015894674) (lf 1941613) (lf 3522869))) (node (node (node (lf 40134926016521) (lf 3539315) (lf 40134926016521) (lf 40134926016521)) (lf 4362412057) (lf 14967070875) (lf 1007733)) (node (node (lf 118208171548823) (lf 13087473688) (lf 118208171548823) (lf 118208171548823)) (lf 46734412161093) (lf 53332690051153) (lf 8523849851)) (node (node (lf 123708011454623) (lf 139649520484396) (lf 123708011454623) (lf 123708011454623)) (lf 14832771277) (lf 1071983720075411622) (lf 3195139)) (node (node (lf 12819226795) (lf 116561655005256) (lf 12819226795) (lf 12819226795)) (lf 65427317907527) (lf 139104396091627) (lf 3424585))) (node (node (node (lf 1302673) (lf 3506557) (lf 1302673) (lf 1302673)) (lf 12953428125) (lf 68725718556749) (lf 2007267)) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (lf 56630687899719) (lf 123709622460577) (lf 16846250171)) (node (node (lf 11476983971) (lf 139650191573046) (lf 11476983971) (lf 11476983971)) (lf 53331750395977) (lf 66527500738601) (lf 3211535)) (node (node (lf 62125695639569) (lf 15302516836) (lf 62125695639569) (lf 62125695639569)) (lf 48934106603593) (lf 9298226494919463764140) (lf 3359063))) (node (node (node (lf 11879456909) (lf 12214255623) (lf 11879456909) (lf 11879456909)) (lf 106115691405471) (lf 139103053652125) (lf 8389566549)) (node (node (lf 6375612447) (lf 11543085096) (lf 6375612447) (lf 6375612447)) (lf 114912455614661) (lf 15772475619) (lf 69827243663423)) (node (node (lf 127005875364007) (lf 13087801408) (lf 127005875364007) (lf 127005875364007)) (lf 123709085524113) (lf 136905372803273) (lf 3277089)) (node (node (lf 3959840787) (lf 138552693194836) (lf 3959840787) (lf 3959840787)) (lf 119311441764553) (lf 132507192058031) (lf 3490145)))) (node (node (node (node (lf 1170973287317045253) (lf 3309935) (lf 1170973287317045253) (lf 1170973287317045253)) (node (lf 450601) (lf 131956831289446) (lf 450601) (lf 450601)) (lf 9150593986187843240088) (lf 132507192074449)) (node (node (lf 14228324498) (lf 16643981319) (lf 14228324498) (lf 14228324498)) (lf 12953575585) (lf 123710025195679) (lf 7986667575)) (node (node (lf 53328528777241) (lf 105564659515436) (lf 53328528777241) (lf 53328528777241)) (lf 1925327) (lf 108203214782563847118798886) (lf 70927023808625)) (node (node (lf 1941677) (lf 15033983072) (lf 1941677) (lf 1941677)) (lf 12544308438262711230546) (lf 68726792478821) (lf 3277119))) (node (node (node (lf 109960827576454) (lf 3424633) (lf 109960827576454) (lf 109960827576454)) (lf 11585104751532957909034) (lf 53332555817045) (lf 1007735)) (node (node (lf 118209782210711) (lf 116558433779736) (lf 118209782210711) (lf 118209782210711)) (lf 55530236715013) (lf 70925010214945) (lf 8523833451)) (node (node (lf 123705863938193) (lf 13087719478) (lf 123705863938193) (lf 123705863938193)) (lf 13758931085) (lf 57731273498697) (lf 3285391)) (node (node (lf 16040583343) (lf 126457259802696) (lf 16040583343) (lf 16040583343)) (lf 103367511432038939215052822) (lf 139104396091621) (lf 3195211))) (node (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 105565599924380) (lf 123709890978005) (lf 2056403)) (node (node (lf 10404368998033204142098) (lf 109961632350236) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 127008023060679) (lf 1013431976714698912) (lf 14020102025499227619436)) (node (node (lf 1409186) (lf 109963645616186) (lf 1409186) (lf 1409186)) (lf 53331750363153) (lf 62129453998121) (lf 3326223)) (node (node (lf 132503030849709) (lf 16643981391) (lf 132503030849709) (lf 132503030849709)) (lf 66526963769431) (lf 69826572574827) (lf 3490135))) (node (node (node (lf 14027202705) (lf 12886007872) (lf 14027202705) (lf 14027202705)) (lf 140200686117047) (lf 9298154428528259072156) (lf 958549)) (node (node (lf 6375596055) (lf 548904) (lf 6375596055) (lf 6375596055)) (lf 128107132035271) (lf 13134604257418583777378) (lf 115457138711704186634616894)) (node (node (lf 10920940892388331929608) (lf 116561118134336) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8855378520966094717072) (lf 1117024664621465800) (lf 3457321)) (node (node (lf 12550824099) (lf 126458199326806) (lf 12550824099) (lf 12550824099)) (lf 136904298930391) (lf 140203773485231) (lf 3391845)))) (node (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (node (lf 8120705079) (lf 136355548954736) (lf 8120705079) (lf 8120705079)) (lf 6376087579) (lf 132506789224625)) (node (node (lf 47830433718291) (lf 17046757502) (lf 47830433718291) (lf 47830433718291)) (lf 581699) (lf 140202699612375) (lf 136905641238745)) (node (node (lf 53328528744465) (lf 116559775957036) (lf 53328528744465) (lf 53328528744465)) (lf 1053962173398220994) (lf 131407277777063) (lf 70926889590897)) (node (node (lf 7449468971) (lf 16107724912) (lf 7449468971) (lf 7449468971)) (lf 119311307530437) (lf 62129722662957) (lf 3547567))) (node (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (lf 12819325099) (lf 51133398294557) (lf 1007715)) (node (node (lf 2214797335) (lf 126454038577176) (lf 2214797335) (lf 2214797335)) (lf 117111747322053) (lf 106390194929471083827036192) (lf 8255135803)) (node (node (lf 123708011454617) (lf 116560447045686) (lf 123708011454617) (lf 123708011454617)) (lf 647239) (lf 62129454243881) (lf 3449251)) (node (node (lf 62125695688745) (lf 139651399532616) (lf 62125695688745) (lf 62125695688745)) (lf 122609976533143) (lf 139104396091565) (lf 3178833))) (node (node (node (lf 5435957261) (lf 3539327) (lf 5435957261) (lf 5435957261)) (lf 1564735) (lf 139103053766813) (lf 1728691)) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (lf 1646665) (lf 6913040483) (lf 14020102025498824900700)) (node (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (lf 101553901283135817486237712) (lf 136904835916005) (lf 3227927)) (node (node (lf 132503030833297) (lf 17046683727) (lf 132503030833297) (lf 132503030833297)) (lf 53332287332425) (lf 69826438324327) (lf 3211615))) (node (node (node (lf 1237139) (lf 1695879) (lf 1237139) (lf 1237139)) (lf 140200551866543) (lf 69825498701915) (lf 16980549861)) (node (node (lf 14966595743) (lf 1695784) (lf 14966595743) (lf 14966595743)) (lf 7969930299079227113608) (lf 130307766132963) (lf 140204578824415)) (node (node (lf 58827831877675) (lf 126456722931776) (lf 58827831877675) (lf 58827831877675)) (lf 5704933395) (lf 109412288176133265261609002) (lf 3457325)) (node (node (lf 1499191) (lf 139652339056726) (lf 1499191) (lf 1499191)) (lf 136903762043033) (lf 9372022478413690945710) (lf 3539301))))) (node (node (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (node (lf 105015642742935) (lf 138553498501216) (lf 105015642742935) (lf 105015642742935)) (lf 119311307448473) (lf 111225898279995991999184944)) (node (node (lf 12013723795) (lf 15033171975) (lf 12013723795) (lf 12013723795)) (lf 9371806279240076607646) (lf 69825364451415) (lf 8121147479)) (node (node (lf 14966579351) (lf 15435874344) (lf 14966579351) (lf 14966579351)) (lf 745549) (lf 15906676933) (lf 140204511576254)) (node (node (lf 59926672416811) (lf 13422362691) (lf 59926672416811) (lf 59926672416811)) (lf 14698602707) (lf 16846282987) (lf 3424565))) (node (node (node (lf 40133852209157) (lf 3391859) (lf 40133852209157) (lf 40133852209157)) (node (lf 335897) (lf 139654889193596) (lf 335897) (lf 335897)) (lf 14832853147) (lf 1085498367650955440)) (node (node (lf 100615582834835) (lf 102264782405656) (lf 100615582834835) (lf 100615582834835)) (lf 1728707) (lf 9371954918370892693662) (lf 16712007896)) (node (node (lf 123705863954589) (lf 131952938975276) (lf 123705863954589) (lf 123705863954589)) (lf 7315497029) (lf 1071984270166999206) (lf 70926621089889)) (node (node (lf 12819243183) (lf 17047249022) (lf 12819243183) (lf 12819243183)) (lf 9003002018649834406084) (lf 59930162339885) (lf 3342663))) (node (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (lf 12550774941) (lf 68725987057741) (lf 679987)) (node (node (lf 10805780617) (lf 10469310492) (lf 10805780617) (lf 10805780617)) (lf 1026932878649893058) (lf 123710025113761) (lf 17114816747)) (node (node (lf 1400995) (lf 131953610063926) (lf 1400995) (lf 1400995)) (lf 1827023) (lf 62129454227529) (lf 3547567)) (node (node (lf 62126769446957) (lf 15033172047) (lf 62126769446957) (lf 62126769446957)) (lf 999917328870719638) (lf 9298240007368016167084) (lf 3473749))) (node (node (node (lf 5436088337) (lf 327687) (lf 5436088337) (lf 5436088337)) (lf 96111964126363120197550110) (lf 123709890863261) (lf 8121131093)) (node (node (lf 1810589) (lf 136349911810076) (lf 1810589) (lf 1810589)) (lf 99135754527523827993837576) (lf 15504023779) (lf 1139548161054703836)) (node (node (lf 88858040197222780681601030) (lf 138550948364346) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 123709085556881) (lf 136905372803301) (lf 3522845)) (node (node (lf 483379) (lf 126458065109076) (lf 483379) (lf 483379)) (lf 66526963769417) (lf 132507192090855) (lf 3408225)))) (node (node (node (node (lf 106663500726406) (lf 3162479) (lf 106663500726406) (lf 106663500726406)) (node (lf 104465886920854) (lf 136354743648356) (lf 104465886920854) (lf 104465886920854)) (lf 136904298930329) (lf 132507192107241)) (node (node (lf 14295474323) (lf 15436144742) (lf 14295474323) (lf 14295474323)) (lf 4362477601) (lf 105785658223678075989245982) (lf 8523800631)) (node (node (lf 53328528793629) (lf 17046683688) (lf 53328528793629) (lf 53328528793629)) (lf 1794253) (lf 57731273482311) (lf 70927023841393)) (node (node (lf 1417387) (lf 14362001475) (lf 1417387) (lf 1417387)) (lf 1744981) (lf 62129722712165) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (lf 8120705065) (lf 14698569883) (lf 958563)) (node (node (lf 118209782161559) (lf 109961363914776) (lf 118209782161559) (lf 118209782161559)) (lf 55530505183301) (lf 53332690051105) (lf 8389615723)) (node (node (lf 88521223381137) (lf 102266795671606) (lf 88521223381137) (lf 88521223381137)) (lf 15906513101) (lf 1908841) (lf 3227907)) (node (node (lf 16040452267) (lf 117661166649416) (lf 16040452267) (lf 16040452267)) (lf 103367511432038939215151174) (lf 132507057873069) (lf 3457353))) (node (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (lf 16980123821) (lf 51132995575837) (lf 2007251)) (node (node (lf 32437673631771) (lf 105563585773596) (lf 32437673631771) (lf 32437673631771)) (lf 98530627489893313900199942) (lf 1013431976714764496) (lf 16846119099)) (node (node (lf 12013854883) (lf 105565599039546) (lf 12013854883) (lf 12013854883)) (lf 62127843418185) (lf 57731139051561) (lf 3244303)) (node (node (lf 62126769446929) (lf 15436734566) (lf 62126769446929) (lf 62126769446929)) (lf 66526426882133) (lf 9298240007367613317292) (lf 3408215))) (node (node (node (lf 10805715081) (lf 12214919222) (lf 10805715081) (lf 10805715081)) (lf 140200686117051) (lf 9298167940976811344076) (lf 1024117)) (node (node (lf 2080595991) (lf 12214255656) (lf 2080595991) (lf 2080595991)) (lf 119310502125765) (lf 15504007331) (lf 69826438225983)) (node (node (lf 819750800901554310) (lf 109964048269376) (lf 819750800901554310) (lf 819750800901554310)) (lf 132505178546321) (lf 1117024664621465828) (lf 3359011)) (node (node (lf 12550856883) (lf 139652204838996) (lf 12550856883) (lf 12550856883)) (lf 136903762043093) (lf 140203907735727) (lf 3514795)))) (node (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (node (lf 450585) (lf 136354877866086) (lf 450585) (lf 450585)) (lf 9150593986187843141784) (lf 132507192074417)) (node (node (lf 14228357266) (lf 16644104312) (lf 14228357266) (lf 14228357266)) (lf 12953460897) (lf 140202833862871) (lf 2039929)) (node (node (lf 35736342732817) (lf 11543273516) (lf 35736342732817) (lf 35736342732817)) (lf 1794243) (lf 108203214755541699262988326) (lf 70927023808609)) (node (node (lf 3288719399) (lf 15301640259) (lf 3288719399) (lf 3288719399)) (lf 12544308436063486623812) (lf 59930565189677) (lf 3350935))) (node (node (node (lf 109961364447366) (lf 3449251) (lf 109961364447366) (lf 109961364447366)) (lf 11585104751532957909018) (lf 68725987057755) (lf 974947)) (node (node (lf 6715326495144419672198) (lf 117657945423896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 55531042086981) (lf 106390194929471084095537232) (lf 8523833435)) (node (node (lf 123708011454621) (lf 109963377180726) (lf 123708011454621) (lf 123708011454621)) (lf 15906611405) (lf 57731273498665) (lf 3326211)) (node (node (lf 8781505959783715651750) (lf 131954818023496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 122610110881991) (lf 132507057823949) (lf 3244363))) (node (node (node (lf 927837191354318982) (lf 3441023) (lf 927837191354318982) (lf 927837191354318982)) (lf 138551351525532) (lf 139103322218715) (lf 2056371)) (node (node (lf 120409073885339) (lf 10469629980) (lf 120409073885339) (lf 120409073885339)) (lf 7896134315035445444742) (lf 1013431976446263456) (lf 14020102025499227619420)) (node (node (lf 1867938) (lf 13893058618) (lf 1867938) (lf 1867938)) (lf 62127843385361) (lf 66527500509225) (lf 3490065)) (node (node (lf 132504104607919) (lf 16644694136) (lf 132504104607919) (lf 132504104607919)) (lf 53332287348761) (lf 69826572574823) (lf 3539287))) (node (node (node (lf 7674638256168252833928) (lf 1597575) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140200686117039) (lf 9298167940976408625308) (lf 16980582645)) (node (node (lf 6375858207) (lf 1597480) (lf 6375858207) (lf 6375858207)) (lf 128107668906183) (lf 13134604255219359170628) (lf 115457138711704186097745982)) (node (node (lf 1400875) (lf 117660629778496) (lf 1400875) (lf 1400875)) (lf 1728595) (lf 7449976939) (lf 3522857)) (node (node (lf 12550824083) (lf 131955757547606) (lf 12550824083) (lf 12550824083)) (lf 123709622509721) (lf 140203773452463) (lf 3424613)))) (node (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 3691323417) (lf 138554572243056) (lf 3691323417) (lf 3691323417)) (lf 104576584825608357357961242) (lf 1085498367919587536)) (node (node (lf 47830836387863) (lf 85772107743256) (lf 47830836387863) (lf 47830836387863)) (lf 680003) (lf 122610245099679) (lf 136905574121688)) (node (node (lf 53330676293649) (lf 117659287601196) (lf 53330676293649) (lf 53330676293649)) (lf 1679437) (lf 128108608413863) (lf 70926889590881)) (node (node (lf 4228243495) (lf 16643981379) (lf 4228243495) (lf 4228243495)) (lf 14832804051) (lf 68727060930637) (lf 3227973))) (node (node (node (lf 9887797112474236461060) (lf 3187075) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 9224227823600260169882) (lf 68725718605853) (lf 1007699)) (node (node (lf 1677910025) (lf 131951596797976) (lf 1677910025) (lf 1677910025)) (lf 125907840344261) (lf 106390194929469984315408416) (lf 17114833147)) (node (node (lf 123708011454609) (lf 117659958689846) (lf 123708011454609) (lf 123708011454609)) (lf 778319) (lf 66527500755017) (lf 3482023)) (node (node (lf 62126769446959) (lf 14227767375) (lf 62126769446959) (lf 62126769446959)) (lf 999917878962176198) (lf 132507057627309) (lf 3342673))) (node (node (node (lf 2214731785) (lf 10200743943) (lf 2214731785) (lf 2214731785)) (lf 69823350956091) (lf 123709890928845) (lf 1126034062429536434)) (node (node (lf 1279072873855819802) (lf 123155772080156) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 44535120453701) (lf 7181475939) (lf 16980599021)) (node (node (lf 25841275035683) (lf 125356808634426) (lf 25841275035683) (lf 25841275035683)) (lf 123709085556937) (lf 128108608659657) (lf 3277079)) (node (node (lf 132504104607889) (lf 17047347326) (lf 132504104607889) (lf 132504104607889)) (lf 66526963769429) (lf 69826438291503) (lf 3277151))) (node (node (node (lf 1269907) (lf 14227767303) (lf 1269907) (lf 1269907)) (lf 140200551833775) (lf 53332690034719) (lf 16980549845)) (node (node (lf 10671579287) (lf 14227767336) (lf 10671579287) (lf 10671579287)) (lf 8560226109437932765320) (lf 128108474425541) (lf 140204578693311)) (node (node (lf 837765199746654370) (lf 131954281152576) (lf 837765199746654370) (lf 837765199746654370)) (lf 6107619411) (lf 16040960235) (lf 3522861)) (node (node (lf 3691405335) (lf 125359358771296) (lf 3691405335) (lf 3691405335)) (lf 123709622493385) (lf 1974385) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p2486094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e455f4bf586aa0ba207dc20d041606c407d4bf397ca2ce436b4bf184e6015a5f7c66b0c82191436d8bed8ff213d25f5c379079a2fa6158839715b613ca5f3c4e309ca28f25f2c66d08860e525f1c56d17c3102c3534bdf85aa2d8429284ed06392f760ae820c97030ac45c04bdb8c8e0e525ecc66d0db62f5e59c839497ab0fd43514bd38fee13ca5e8c6d5179f2a443064bcd859a145a3c0c1d903a6015a0e8c1d10f0201225e5c7f909e52b9636987f995ca1fe25e4c3e9175d2f1e20086a2978b19ac5dcc5990da91d865dc869a8e8f1d1c3b04bbf8d7e2efc487474d8e9a01225e1cad709e92efe35f8bbf1783089c4624bbf8d7e2aec4f78a550f7228925dec4dd0a252eee110890e977319a45dbc1e70f092ed612888ea976702444f74b4b8aca1a7a3bac4110d451cfe39f877494631a6c5188b4a9763026c12e820a975f0d4c25f4bad89ee2eae56d83968f6f1edc1844b8189ba13ca55dc6bf17022e72412c4dd06f21a441cb8abb104a1f023c3c2b10f0d2ea633a8396974b192c3504b818d7e2e045128ba507fa27f41bc840f14120f2436289690cea079c4878221130a09444758445174f2c041ca4ba58d7e2e045128ba38c961a8a412c85310492e8632a8b9f815e0f0a5cec8c51737089c4874b998562151c27d4b97888a2e3a5cac4dd0b3a13d25c9c4f70c860e5a5c7c3dd171d2e461588ac6971f0ac41c94b8d87fa1a8a5c5c64b1713103c3514b878d0a286a5c2c0af04152e0e128898497031afc3dcc229121d1e1e58083968f0b1e14419473586121cd43dc473d8f0e1e2439e873f10921fe436d863d09e92dfe0578a8304192df6057820c96f7139c16a855f0a512de629784fa96ef13d431e86d495d319ac5744b758cbe08fc1c280ff01b12dce33c8b718ace1a825b7c6910bae120430583af102e2db642987cc8f2b1d44409879496d715142cc869b14661b525b4c2c3074d2d9e2f48b658b5a187a5b1c5e709da14925b0c491070e0efa5afc0ab00ad2d7609e84d896b70e141d34b5990a2214c3c14b578b5613a42854b558ca61c125a9c1df03ae015a5a8c36f00ad1ece31f83948e571cac3d98308969f02bc5754b4d8bae120437b4b4b8cca28fa5a4c3590c192d1e35686d4968b079c0fd8a5b0da92d0e1bc83b096830b9c03182e48df3191c1cb46f78df218d437b4b3f8d7208d259ec63b0c821bd259dc131026625e259cc849166f20dc3e24b3583f62cce32086d69663126402b4b2f826e0a62596c2c10a152cae2eb860496530b541e347b595a218323b2c7b506111d0e3a18764964f079c0fd4b258a5e1a6a591c1e716012c8653c81fa963f125c383426d8d8a1b2c513426b84d609b258ec4810de92c6e13d820a963309444864b178ada1a7a58ac25d05212c4e1af84d896231bd4587ca8b10852c3613b827900ad2c2e26e84f695471c8422184be8fff2a8c3ff4b0984d2082a583c6750cde27b2582c09111cd2c0e20886a6960329cc0fd4aff8cea27aa560cac111d92bf612788ec95f7139c2854af98502082a57bc33306621b9a57ac6bf0dcd2bce33c86a495e319cc33a89e495df00240ac473b8e7620cc34d4aed8d9608fa575c2d507852ba635685a50da92b9e35986d695ab063456a86d495cb207c4254ae3827a103c0654ae189ee2b5e56b87f895bf09d4382430185460a94180426d84da015a354c6770d512b761ca8adb8ff2207c3e34ad984e2083a07dc0fb00ad1e1639d878503f52b5e0fd873f0f111d9e3a3876695ab212c3bec81f0ef928c651887f495a7183427d8ad190322b3e42387f4959b0c0c180832b05912b2e39e87e8956f13ac55b4ac9879e2b1e1bc8396958b114436d439b888a0f7c1cd476390821d8a3bcc8470ef11dee3c388370ef52b0e25f8a95952a1f0a560c24f12192afe2b586a4957b2904419498d931a003a55dc3790ce2192255cc8811382015a55bc08d001d1fde41b87f6956b254c438800e956725ec09e89fe9563103409e80ca955f23cc09e8902955b10441fd89f89557157434f4aa98de22a9e54587e4954b0fbc3514aa390a6205a550c04906121d3442087b4953f0824106810501712a762ae86a08fdb1fbc3f64a9b88121a9254cc4b9152f211454ac8470fcd2a4e1c183c29523295c40c4a8f9516205a401c83710052a36053820a9517214c4284a89900620dc42b4a87906e20d2042c0ff010a02da542c4790de12a0e0a481f3001d2a061d88a7f90ae29f641b87d094f70e1432f4a798e8e1e3253bc383077d29d62c686d494e729643c54a7188a21b5a537c6790d4129b6412864894d71e9c39cc0490e721d52531ca6314d324dc533c21511f12996155839694c71c1c13a8a6192de297e11088f894bb0ff44d74a5b9472212252cc7430f91295e423884494ab102433d86a294a70dc426a4a518a2a293e3f98a4d90a61ffa525c0e101be00ec06880cf0e63000c024872d10821d32397c0030e621cba524c81f0ff1291e35089b88f371d1c3cd4a45936a150447c4a4384ea09ec12a4a41908e1f0a51fc4dd09e928f600183090e5e20bc3db4a3b863611d251cc73d0f0d28de35986d4946b20cc39d87f509e928ce4228a31908e20ca517c8470f091e063a5883f0f0128b636386c9063928ae4aa895f12b20ac41c843198632003a1c9c3930c620e6a514c2c1074d) (ReplayFast.packedGroup 6 0x240462a88f89937311c0654c998bae31b626e8514966332642288c6d192a19bc598866f182625a2636c2190cde31b264cc229118d325e3378c12992b09d414c4c938482302a648c2d50a491d463a88048991f09346054c8d8d961c2a645c6f30c0e06f4378860701ee07343cac79504cd1cb63968002991315342a98a0c990f181430685d5039a2a823c8c79d0f211e3e429878e990b02cc1054c8388a2304a640c66f176d31fe427878d8f3a1e34615c66f164d29b64298a6c83bb136426a83f7095107560ee81d500ad05a65458830808305a40208851845223b2422c479077d010662880e70082302a0c8c0b5041501060c880408f9b195c38347c583660822020c04118891ee632b820a85c308ac43040418da20e3c6328299071e1b4461d8c2b08e610cc337825d04ea314c02087b90d5a1c3434186d710862114424822910a6211c41b88f90f9a214441987c507c62f6c1ca869b08f20ddc1bc82e112020fdc1e04c7d8e3a1c345104c7b8f3a1e345934c79815e0f12610c957184131de51986d298eb0cb419b862498e71a1429c869a98e3077c1b8862498df053c32f4c6d925e304e0f38c1315cd31ae244848715410b7e25b82df075d1da602481210e9620fc3b44c67809e01341434c618ba2182a621c3470686135a61eca330dad30ee002809698570c2c1898474808331941b6803100ee01046238ab08f2b1e54024475190261d425aac5eb16aa300a5f8c95d12d212044ad4bdb8d5a1bd2541cc3b15050b2615182c896ff158c2f58626966b037423a44778bd216bc31243078d5a1b5a0b4c47704560c1c0b48c0a86b702bc1e04169886619bc0b4835b0f721ab436b884f10921e7441b878d0f8a30f459a42e1813602bc480837907660b841c84b3597b607ea598c6ad0dae212441b87c517b6304a41ac66f03f51f0e34d8835106620dc42388490f861cee3d986d688df1cec422416982d20d6e38687b882d31b441c7835b166a05a21adc6830d0e1a245c389df134e227446289fd129a158c1fd846f05aa02bc1ad8b7f078a00c40b68b30966b10cc3378835107a20dc3ce88490f1a2cd20b4cc43030a05a2541c6270c520cdc2bf831c82d31b441c78c650cde08a46308a830d360f241ef890306d6135c63388f718a20a640b4826904b12a0e11486d118ca14bc6358473185605a6114886911fa240462883fb015e032c5bf803101162a0c007820b02d22fc2635c40d06d6135c1a3842118ce189c31483370afe31a647b831c98cf0d1c0eb81df10d22cc44804c65826204f42394c61879e08a4219866f06f231844874c638cde31863568bd797ae1b5a183c30716c1312e1bc839496c308a4484430788660c1c5b08c3d87c630c611488f896c319bc38e85a10dba212441b87c5186219bc38e85a10dba2114423883316c12f7e12e85d10de52d86114869b0eab154447c4307886619bc38e85a10dba212441b87c518b21d5418383df164b08a44814307886608ac23b87550da20e3c183866f0e3a168436e8845108e20cc1148c431202243c2378683164911be1fd82d518be11bc3dfc42308420efa183c2dd0cde1c742d086dd108a211c40c884310a621443df8b87060e0f7c5b043078b421c7444389c7141228043568306970f1a0c5c34b618cde1c742d086dd108a211c41982290d3614e448347bf8cde1c742d086dd109220dc3e28c588eab08ac6218c4b18150d6e20682d516c2317c1818bdf063a130c1b685f3187a0f12183c6830bae14e437886f30c0a181c07b8069037601243aa87970fc61efc245830706b5317e198832d05f5317616a84e70a4a0f14542c5d11509312e219866f0e3a168436e8849106e1f146258c5718b30de41e7839498af08a44804c4b98b631646258c5698b708a447e4c59803e00745584c57881a04f46288c55815e032c0188a830416314e139827100ad11de23b8c51843208a44774c4f8042008c2954c4d8986126c5a98624948b29142ab853f120d30ee15182a505f528b6586849b0e1111de23b8c4518160e3c13a8c3b145a0d241a38708945b06143688a2d189708a447b4c3b84ea04f414c87070e0a130c26081a9187601c40658c4981ce311e03e8096988b08ac621c2291141310613f828100ad30fe05780ca987b02b402b4c3b89ae0d1c24d8057003e00740654a2d8d9628b42338258987308644524a3b862228ea61bc3490686189a61ac66f168930ce36b863f072130c631c8394985f0de41d94c2d8b4a1684506473d8e7a2fba615c30d062e11ba614c3530c19309e2738524984b15a428544778da20e3c073847388ee0c3c2394bef97de07ea611c4e718053086438805692a71b2c4a98a2c983f16240c04c1d86fe11ec1d747f5906a20cc41b884710921fd45bb479f905e1e7a60dc849183320dc3e28be4982f1a1c2a2869a968b1acc5a24c1394b607ea602cc05182623ca60ac84b0db9304e4bd8679182308a44c04c0592f225fc6028975181f19ec606c981181708a44794c09845622a2602c37907963012603c09b0765301622185990e4219845f287c98f921fbc42686dc980717ac2924c018a760b34565c2e5075e2db43d447d195961f425ffc5bb0dcd2ff61e183c5070e1292063c06f018e00ca5fdca1b0d2625325fcc6b30f77112c36b43098f760c225fbc37917c92cce3198b32957f)) (q (ReplayFast.packedGroup 6 0x102c480890303f60de43c58a59197a33ee12888c696e32dc46794cf9801202e267bc40b169533d62b283f90d4933ce11388c299e3041c05c4cef8ad60fe45794b7196e233b611388c099d705746364ce988f2339e2eb868b0de133962c784df89be13d2671c37b086a0e52670c2650de9309615f8c2499bf0afc2af850a96e32dc466ec22711692dc610a822716e11cae0c6818b007e05f4395874899b713d42b284dd12c11d0e4b98742997f32fc1e14cd9859617442924cd789ba14dc27a4cd585620b9c27b8cd3959e1eaa668c2b1199f1f1c52484f6999b1ff427b4ccb94822e3a650c2cd0d22205c40d8b6d0f5a0ebc65082e899931ae412f8b1c998f15fc2fc4cc580fa02e2661c93b001a002c4094cc195a2181a65fc0b5094a0efa65ec3e1088a0e5265dc6b9163932e6177850a9967149429481b30bf532c629281b3178705140b74b718cee229c4528675196622dc5b888bb178622fc35186a1079214bc2b68561115e22f416682b10d22137427b87f30ff629343d8851702e60b9a5e1c1e70cea19dc2a482211152093c45186a10b3a32c44578565117a13745e14cb18b3a19d4655cad717312dc633b8cab16e222fa655c8b70cee17fc11088a9049e228c35186a1153a07141e4852f0ad622f44578413059a32c434883790d72175c655834b09aa11e465bc6f114ff29fc1d74cb38cea079c33b82211152093c45186a30d420fd41fc852f117222bc65988bb05622b4c45f8561117a32d626e8ae095a707142ce835315a532ce33b86a10a5e093c4518567153a22fc45e81c506a632ac658c8c5195f2aec13a86e70e0a0a642d88cad835217e2655c1e70cea175c3058ca99642208a653c2b109ed329621a84410611328e11088a8994311e41a584d4993f17543b24c9d89ce1dbc3d7860d0c1616342e8850b0a4a324e15582cb05c92c763468b1c991f1a2c2eb86f298bb1d043d282d0989b1eb440d4c3789ba145a5c9c54f05622e4a5cac5650a4d2dae33e8a0e82030404084843095db093c4944a4b88fa12145504a2982f613940a149a7888a12e24d2c1c3007206324d0c00b0fc126761be83948e870034005880e81c31e2c3a187830f1e037c07080cf01a600e401e873914960c240bd86bb0469266e2ce8b9893330d4455049958ac21a824c8c58d0c19263654586f2931300340058ab492db003400587ee905f0034417448b8fbe122a49ac00d00162072398c1790e6123de0e2860c91a70cf453582d2915b19c45ca489387122072446c5610d3d220602681e080d700e41aa806a90fb17c42924877837e164455048658be213b42c548538d0213a432f484783de09ec576484180620dbc03b483f8d0228a241bc9050b322422417c00b105520b638e8b6a801f224c0074829911220a2413c89b104d207e430881e903b225c40e481390de204a407c875101d20ae440898c901b22144064805911e20123f7c8650fdd1f8644687e08fb722743ed47d990d21f623cbc87b0f2d0c7643e831c854b008c15242db868a0b6a16bc34505ad0b661a282d885a70cf416942d1867a0b42167c33d059d0b4e14e82d285a30a7416842cf853a0b3a18ec87706390036006831c8017002c18e400f933a003a414c995001d209e4d2800e903f22b4007481d9342003a409c935001d203e4b6800e901b264400748059336003a3f7c8d3001d1f864cc800e8fb7269c00747d991ee003a3cbc989001d0c5e18b800e854b0a9400742a7854e003a186c30d001d0a8e151800e85530aa400747378f2e1cda024c7e10091000e40980028ebb20bc3ae47a5905e1e923b2c8410ec91cb6420872c8e8b20fc3a247a1907e203a3cec83f0f4101ee3ce807a802b1e7400a47778f3a1dda3bfc79d0efd1d5e41b87568f5b20dc3d64753908e1d4a3a7c7ef0e9d01ae3f7806a8e671fbc39947d58fde1f523d8c7ef0f611d2e40f874a8f5f207c40e4771903e20123b7c81f0f5d107e429841e8287214c0a14649905619223acc82d0c911d5e41486488ea7209c324457d901a15f220fc7d9083d1d3e3ed841e82871dbc0a1474b8ee2050a03dc75900f501ae3ab806a80931d4c02447458e9601223a0c74f009100563a280148e671d0400a40038e66000a39bc73700050b7e1e982de9803157c62e4b6f8e322dba5f5c34718992a0e61b8a8297cf1a4460048258ce220925b5c66b16d52e4e3388b9296f30a845f34acd8ce22faa55bc67316f11be61548ab686030c0456646338c661be25ccc6711731305e3328c16969b1c645a6439b8cce0e6a646c66f15cd2b263338ac882cf00640b340a5802e02922f1c3410bc50d7619d835c8bc30d042f045e586821792247c33f091d122e19f848a891b0cfc24642bb85360aea169c01b05a50b4600d82d0859f006c1674c5584f63232555c67915552a9633d8aa4858b0a8c1624035803a00d2019c01d00650dd61a1837486e70d0c1b940b9803e02e205bc01f016d05c601081708bf30d242fc416f804205ba252c34709490e36153838c858f0a8c16345fb869217ea254c3470951128e1a384a2894f0d1c25342db854a0b6a16bc2a505ad17f61a485fc85b30a9416c4a9d8cf22a7201bc01d006d307e0d78c1e818f00740634085803e0212598cc0b0cde323c649822b1662315444f8c83114d31561e783e3079208a462888fd11ee) (ReplayFast.packedGroup 6 0xe9a6efc5d7191e1bdc35a8a4a9bbb1adc5504ddb875e376632185129baf07cc0f882a49bab1adc3784dd392c214bc43882cb05b2144c2b584dd12bd26661ac89989ba3190c27c4dcf8c52187c0d485fc9b9b15b45814dcb89ce32c665885289b9314d426e8dbe83ff07fc4784dc7859a144a3ffc7ff0c15371623c87029b87104455f4dc186a615543054dbd8b3a181a6dac405169507fe0ff8d9a9b6303d45504da594820e525b7c481096d1ffe3ff851283ff23c46cb8db112b636742978da512ba14046d483c9081210444ac895506f223c46da895f153a159c4b089630d220b341a98251049e23344898445038a0e546d68b6f0f821f2c23c8bf115762db453c8707148630bc0fd81ff125d36d66d4840912b236746de89610ac2258c6e087c71492336c2ce8db49b8336a42048959082225541588db112b60de41e48501072d36f66d4840912b210444aa82b109e236c44ad83790792367429785010d220b3426e8dbd075e36fe3e78acf09ed36f66d484111b3a14342b88db112b625541668691081225641bc83c90a5e369433b850108f22fc435f87030ba2183c28986e7100210cc5208a2a9b77144c40388030faa215c1d78db98c7e35626dbc50109e936d612789129b6708544784db18cee36545c688a696571c645954daf888a36b61bc8395075e36ae52087ce9b5319dc3514da58cee36926d3cadb072136963518da391e2103c6cb4cdb8a5e14045cc8cdb12a9368653687829b3f0de41c7850112aa0f345154d9d8cee1a826cdc221129d365e11388a68a03140455acd95114d1406280867512b2023455a4d95844e23c2280cd9d0a02367a282c1f1041114066cb8d9b12c63654330867312be13ac2808505073e1b846c8c1490cbd14162b589550aba258433086310c5a18ac3738655177e1afc2eb8505074e0f241f7840112b625745f882cd0e3232da280cd950ce6257c00488f10cc21b942808d91070a0e9c20488a7012608b4128894e9b3736542b38d9a9b2b36546ce4d9f8cde259a6cec66912c9366e339895e9b1f255c22d8d8e9b331afc32f4d978cea25626cac6610d41364e3ea88069abf357c3814d9192ae16c42e089889b1f11ac4c44d8d847e090c06c4d8b819604bc04b4d8987de29da6c3c1b11b0b06cc3824d838c9e0efa6c0c7a3059d35fe1108c689afb0d8419c4d7b8ce20ac42a78b8f15b613ea6bcc1ab1af129ee33d8a7a9af305340c04d7587ea35d26bbc3f5092e35d61df864f17a92c260f78b089ae70b3c3d287b694d71454289816314d60b3a6b8c217129535be113890c96bf314c104820b02da2d7a26fc59709bd35b61bf8381147908ee0bd823a9ad702bc5494d6983e207cc1514a8f8de22a3c302495392ae21c424d849312a62c3461089891acf17d43824c158ad6257c2b2896109ba166429784f5149230526b2c6ad0a5e15ac2b2895f12c2166426e8bed0da5358e5a38d619522181a6afc5d10a2535766a685a51ab7292442586d49973139c65c8c229ab31a3424086f09aaf1b546aaca910c0933663468b6d15160ebc66c86f099c70f741c98ce3055a2a826a9c4430cda354636b8849166e2e3a6a7c6a10ca2082a6a6c5a509e9352e2798643072135262d081c517a12aa655484b69a8f248412688de958f0f445634d3b8cda0f842218d3b0da535161e88c4a9a870f841ac811d154535061f28353022a2a8a69fc2d50a4a14a465f81b3063617ea69ec66d0b320ac436a88490fee13ea682c0d31a0934ee4248b37072503a607480f5097134e63598a709a6f190c28b4d358bd21b1c3814d3382ba0822698c1db166134be3db87a5154212241674d2d8ac634ae277816b0a4d34a613a820a9a4f167c3694d25853e0a6c1c8423b81e603bc11d4d1186760d0430244e189c213d205fc0bf1a22348e11588a09a430e1c32f4d1f8ba6144a5b8cce516e2166c3b24d1d93b6003400588269a37093c48e482f938220ba68cc67d0b6a1b9a4d0c00f1341345e04d8bdc801f16d42e089d3001a002c00749a1941a27342dd800d134134560ae85149a2707140e589149a2308a405f4d0f823212fa64fc60d193e0d643a649339a0207a44994d0d886a12e2685c2a70552197a684c3250ec9341e1a88441096d0c961ca8325072d106e1bd80d3087a107c1bd841b072934161bd843508fa107a075c0eb01da1bd2681c341067e1bc2680c29f054229b2670c6b9090a338264fc60d0c0e0d4464f4cff8d72098c2ed86f296e3339427d82b70ec902fe5b8890d017e242a634c8fd18d102fe05f8cfd91de32f610b88a0996b21643b88512995f1d5c42b40bf91e223fc45080bf1943088c47940e18446228205fc1e70cea19dc350852f017e24245b9856d0ac2241447c8907056232d205fc24f11da19dc35183c90d4214bc0f386750bfe32f447c80e112060fd4480837919fe2a744838691059a32bc35c85d7194211e426a834b017e06e414c825d0de62c8442e40bf86f233fc54e8907017e33f2657ccaf121d328634886b90bae32da05fc2cd0d22205c6508b6d017e0eca67fc6750f0e2412070c1e7049e23b433a88f510ce23ec67f81b903760a64128825d118e111408a80e103f533fe0f386770d421a8c12788ed197a23e41a9852f0cea32a467ec6770c1a182c2c6859d0dce24145df8a9d0bae241a65ec67507f2))) (q (q (ReplayFast.packedGroup 6 0x2e5c4f748d991b225b26f3cde7096d36ee166868d07a612046dd863d0c8632da72ac9d70b62170449a4e5393ae16ec2d689349a431b2469041f9801a07e203fc38b00fe10c20fcc00b063a07e46854e518d7e393e1a483470e0539361cb864309e5392e1a984b69c93175c28a4e478156083a722c0af07e22a4a721c6bf0e0d390627a8e3f8c8a07ea71ecbed15d1366e21f8d9a9c7707fc4b28e39845223c271bc43908fa12da71aca33168d38ce2fb82770e0938c60cd81970a2938be2ad8e2d89ce38ae33e850a96a32dfc7138b5080c70184031860c9847156c6114e2985aa35aa596c6811659389e2f5870302121c12712c5ef0e0928b60ef8b530c2e28b2711ca5714820e4431f86da9c432c3c3794e1f87de1a925e3c67b178d387608682989bff16645a34dfd8fba12326f9c1db0b72142c314832b05892d562b08b549ba70f8422184b896ab17ac5aa8c030a5613bc6e5c1b102dd36de1c183ef1be5028634980a11b670b3461741ff83fe36cc4974da3951635626cfc3fd0d4d2a6e33d8a9a99a713cc66982e4982b1ac460e8c150dad2f2e36e86431795366e35886d69b2f200452083909b2b1ab4548c6d315222caa6b2c5610d4d357e2ae8dca9a770acc1568b7899b7159c3534a898bae2a22565c2b11595305652b87ce97e337fc25b447b890611ec5504bcf8ee21f1a585c4791abd2be613a8adf0a3a082255ac1c510e128fe2e88d5892c719ec2028b1692ab166451f41ff83fe256452a8ab4922709d45a98617119b2b7c3848657020e2be23e4c7090d92128a280ccc5041d07fe46688f103fe0ff46cb41ff919a368c4ad8c1512aa1f244af86791616258c46683c9071e07fc4b3895d0826110c3908a9d0d42258416688f117e214046cd4871979e1b72280c691079207fc4b3850112ae21c46fe8275013602ac0628c2f05321f3c3c08a571226168436e4c158f92257c515c6790ad61a823e4cb0b12c623341e481ff12ce14042cc8a2b12aa0fe4205895b12ba2fdc22187210f9128ae0ff89671616258c2cc88cd07920ac460a83fd07ea229c4ae8721145618fc69d4c159616258c0ff8967119a0f244ad83791456368c4ae4a2b8562151c16e859909e20e3c28084430e4228ac3e38b3714922124279863d0da52c2e46683c9071e07fc4b3850110e23654453841107fa103c4aa895b05ae25741bc844316e6257c51587c714922c2c4b085610d42193460a88f096170ac429a8b0a982b0ac4280854f09ee18f426e8d5312c21c446018968965f09d44a9c7070772082a466cdeb0d4619e432586510d4e07fc4b3894f119a256c4a9896904ea2b7c58f820912ba14742218b2f12c61c844b181ff12ce140460a857092a71a8c33c895f0d4e07fc4b3850112a615844b185990e1e336c68ac7f710922d1a4a9c8cd12b61a8c33c895f0c9e1a9c29781ff12ce258426e8b2f12c616644a987f31b6d2cbe351864f0d4e23c42b6887105b22e7c6cb4953951629344b0868b03fe259c356870f0bae1bc46e98844919b253c351867912be192c32886a70a5e07fc4b38501119a0f441e583cd114e25744aa813d0ada15944b189610b32137434884f50fe61fdc526884912a610cc59789690e1e3592597c27515be082456ec5d11a2923364a786a30cf21a9c0ff896712ae21c46cf895d15ba10cc22888cd026e136470e89630c3a0dc46298b2e9c3b2b7421981ff12ce1144466813706f21a8c33c895f0d4e14042cc8cdb0ff61fdc52c884912a62554589c2b1072d254e26c84d303fe259c2808b1306da254c4b48cd18e1e2d1a56ec3790d4619e44af86a703fe259c2808cd112c6166456e8cda99a3257c297850117c615846684d9f92be14bc0ff89670a02110c70e89630ac215b4668c96112aa367c26e8cd09c3b07fc4b3895f0b3238743e38a4919b538760ff8bf712cd35463568d509c3714c451f4e1986fe121c34685d7059a32da1cec39d1ad2197a70bc53d0bb2182a43bc5911c2d06fe0df88771542385e35786d49c2b10143524e138bb617545504bf386f2110c5f94a9995321b5a708ca970dad383e1a9853b165538360ae85189c170ddc5f24e0986a6110c35686d31092212c4268b370f5e1fb43028d43097e176c2ea811119c5381e2cc82b11a7536966d287e69c0b0ab41724c4d805a0d5c7018c4d0c152a266478a890a3130661bc8c189c0714ec16682e897e3256c1bc895d088614044b48bf10d5a1a3436b8843109221345b68b370fda0b7c1c84e018da62a5c25b4dff8fa20eba3aec3810eba02925dec5310d16175c5de4c998a62326263bcc770d3537f628685ff12ae21c46ff87750a1a37f44ad8955059a1a4443889570bfe37fc0ff89670a021a8c1e4840f081225744ac84431b5a11e45f882750f9b1f341054dff8ca219e434e820b18a604e406580310ae137f64ab887107fa2e34328864f04160f0c62982d91bf70be409c80ca9bf307c40b582109643215452b8b468eb32c843ac4df786a612f26f9c3c31be60efa6fac331059137ce083807d016d37c6647863d0a252ff61e283c317fa197408481909bdf0b3428c4a818412083412e809b15021bda3a4c2c50a1500fe3a28749007d37b618782c69bd708844784de98cb6082a6f3ca9507212f760f18bdc9bbb1ad46ee4de586f20eba6f1c2e50a2629343d44de18706) (ReplayFast.packedGroup 6 0x143476f82d912020b8c47f83ef070636243a38421197d1d1e33c8e1f07de0e0c6c48cbf074e10ac27f8d6914f50b8e2eb868b0176038408e80c1121a19bc35688f510ce23ec111835307d207f438c844317ca382455485910b42167c23e848511da1d943c982e31a82093446342e38cde1f943f387eb149a290452b87af072a323430586431c62099a060c86906a60fa416e8719017636742ae890705b23b7c4808aa511fe19d41718747021a09444638445018212fa3a3c6d1048a02fa171cedf12020d4c1f487190866030425f811519f503062eb868b06a60fa438c87e50fe21f9c3f58a4d15161d1c52087af07260e5430583770c7e190c0dc8c8f1552144c12e847905c60a6406083c687433674486411d920a2b0c33d811d07421a8a08ec90515860d4c1f487191632047425b848119272a944804b19920a19cc05d80e10e321fc43f38a7914ae2c646ff890c963324143398245164e07fa57ec59d15f904764828ac30a8e02ec07088f510ce23ec1a983e90e3212ac3748b190f5a324c480868d090212f4088811d1bda045477a4ded8e321ab42cc8447086e384c5474c938cf60b741f783831bda324c1d34b1986a60fa442b8aa511ea219c47d871912021a3424084bd0222045408e88c71632111c21b8e131da537b633d83ef070632fc6f683a6958702ec070835307d21c6447f8e0715863bd667d890c9de713746534ef184a22382776c6771431346e68d89ec9b2b093c48f4ad18b3a3ba45688b2a953f3aac54f43bb8a5e1a8216bc2d71c3e23fc221839d07762c246ca439d89ce149465983110afe1d2216bc4e708260b5c2928cb30b0e15fc1ce850a9c2b008c16b4dd398a6064402b4d3f80fa0aa205ecee71dd612ac2ff86e9044e02f448385651b3a243467788ff1ba624041fc8cf50c9a193c69f4cef8cf6385205ec2270e321a2c776890519de15ac57989011b3a0f242028481121a02f447f4eed8bae1a2c11387191dda29345458e83177a05741658ef1121a19dc35183c9080a0fe447f8901100e35640f786b903fd3bc62eb868b0e321ab47698d59191e11e4480825d07f23bbe104865d077d3bb611380bb01c21fcc77488ed049e3a2c4864eeb844e23e2774c6730b3a386a6cacb4d03fd350e2cc84f497cb110c33786ad06a60fa438c868b0bae14ec6478d951552215442d88590b22167c52087ed0ee21ebc5f28d430c16190c7188a4a9dcf085c772c22711dd381e38c86ad1c0d3b8e4828ee1842a250a76fc53b0bae1c646dd4193832615fc2e54ac3822a11145618b969dbb2b6c5cc4ae995d2215261bc535186d3b6e5b683ae9db30e2405983c69c3f19ec70f435586aa12f23e8c7d107692f3629a84dd179936fe26e8535056219c46df80a09daf0ac433884f69dab083408282089ae335c44614ed38d5a1c443784ed186f22f62767c70105313b3652785129d971b2c13d87048fab1c8439189788c931f54324457d8ba605f42be4ec986f211445ec4ec78ce62c9a762c38d0cbd33160838cc49d871f543fd4dc58ba2371275ac67303ce167475a4ec1803e00841074ebf83e602e2754c3e906a61c847544d4b8db6212459b87f71a953af6465824d12213aee28d87029d73151c1588b370fee3932711c35308861c843028e2310313ade60185eb05ae0edc3814b818ce22e0275acad71c353ace12788a29d631fdc7454a978896046c54b4c339482295c6194eaf8ff21b62756c44317ad3aae00f802104193aa608a844b152f12fc54b86d89ab71a4431e863f0a2e364c1d94d378b32356c74546dd9a6e0eca36cc6dd0c5a1b62753c6a10c961c1a6e9c3d70e22374a747ce8f17ad3a8e1f08ea29d4b16845a34ea383ce3a862218e68950b0b546488a85077d3a7e3c181fa9d3b09140ff4da5823611146d24e9b8796110c33684810d5a21243f488570da612dc3008d589ba71a3424080bc952b19ac2cc8d62817b0de454a80bd1ba62f9274cc44b113d2a561eb8a9497af19b45eb4a8186660b22403c3790d22120440385d702ba2a0274bc66f0b3234547454e8d8f1a21725a6c66f1d19201e2eb868d1d06201c401809b10ae082c12e8b4c9d2b07c40f9880e9d2707c40f988269d23090c0ff4e8f8c8e39a633a8e6903f5374e6d58b42952b2fdc54a8dd29d1b39a46154e2584ee3892745c66b0b32386a6d2cda509712fce3368bf29d131a2c64c4da39b461f0269cc66d1a7102c60f980b09b731a2c6dc40b198a602c402b4e8780ae2c3414c80fd0e0d030604d810d01813a1610b894695d3295c5744db98bae210c5268e82900f12042eb8e83100e200c3ea88571b720ec2741c4dd0a621452058c0b104153a0614f829b073139fe27685e70a5939f60f987d89cf709cc25244b190961ebc4218a8b0a62175c59584b10de139e60f8816b041900d601a80ca9cef19740f881f3054a2e7a4c6c51f05b10a2e356868b0bae2d1c6b188430516263273ac7f71c81038673a80e111e539d61108227115139ce73888f3042623ba738c2211cdf08544984e6d85920bea735c8ff12060f2c4804e698f1628e452c88490e75399e11088fe9ccb088c731c22711e5398645d8e5f844e24126a2c4511a8939765048a070e1e280a602c977180a260a72dc7250e52287a72cc00902ad395e2d08c349897111462547bb8d5a1eea4b6ca13137a)) (q (ReplayFast.packedGroup 6 0x2a4631b862b0b3a277e2a484f493af15941fa86a6939f335c50f49cd83de08324e4c01f1a7d27161588ba893832b3c77449ab859a33ea4b9c3591a1d255e38e86630b32151463b493b86a614ec221866d0d5a1c8454848fd859a0eba017c02f11f9246e2cf86d888a7167c22986d89167168436a434982ca3262017c02f13ad0d161ac811909790d0e1218736862b167c75c4313828a05c2185c66d056216641c88b390da500be0178313062a0c2c110897312ae089c10a88b312760d0c1a28a55139227144e0871913be12044d5867507960de41a98edf139e0d244e68e870562246c6f384451e4d0d1e0a6816e868b0d141a383fd1b061a8a4efca55138200bc2088b030d462afc2b28651139a201c4e749db83ce274e122873692af08844b989df1e4a3c8a1a4c55d184d00be62d8f2d12e6255c4e4802f11660d0e2078c42805f274c62d83490686315430f856d135615844e789571392276c4e282cd11fa3cac4e684dd0a5e00bc1ed8bc7138219c466a49db868a0d1c6ba495792ae23f411388b292af316c4e983490686315430f8561139e255c4ed8e5113be1a2c33b856d13563cac4e68a550d4627041e483fd0ce23cca798c3791e61255e47e8f231e56273462d89d306920d0c62a8f2d12e6187c2b089cf09ba18940ed891b0a5e3c944ab8d5d0e22277a799c9c505620de424082cd1e6337241d74f2f81360ed2796c313062a0c2c6bf4f2b98b631544e983430692159c30f4f29814e083208fc11f0e713c9e12688d893af08a44eb4a35946a1a6a792c34706923c823fac7f50d35315662a8c5b98b6275a621c13d188531564e98c5516e62732791c215127531560ca84f102b5255e1898315068e0c2c1a486b30d5a255c62a89de9e4309d43844c27868a0d246134f1f819200ca3dac54706a61ed2660c59d1dd214c46604f1d9732151c3fb881b06a61812644c9091912287278dc66d0cd62792788cf1114421c4c4bf4e979d2e386a780c5490cd60ae47804f198f1228e4524884916ed3c5e1648f0c9e2b05ac1044f1398a208544a44f118e461c3c4c24f0f949a2a2c5de8ce7059621126b9c4dd1ae53c3618282fd0aca0b6a785c6ad16393c262ff8f030a8e2412783c97912fe25bc4c28edf12f93bde48188f912023bdc4834f059e0a3c1c505853d14193c1e29b854914293c1648289090a62241a781cf030a9215544d94f03941a153c4db4f018b3213ea77fc5b902a93bf61fe84111c293bee31586350da93be60168bf49def242476f890e9d7307340de8a4a8c031adc23e86f10c0212da74bc5d719813a1e33882b115a53a06313832f0c4131de22183df18ed38ce2218e3295ab19ac2d28ad4902b1bd40d186f08093012440a4e4f881e1a9a726c5a50562352a719c5a514b71acc3378c2b14b61b6a661c5ad198538c62288379079a2f5a711c52b0a4a194c2778adf1c6605ba66bc90d19ae08544a580af19e5335e66b8d2f8ada1a9a66bccd70786340e32786a299af359416c4c4d977e2a5e33f845b0dcd06fe39181be900f0f2c40349558cda388a3dec29d1a5d12c634584b08e8b0734626411d853a04722e7c725152d0d763378954864319cc66b42df888619b438886ad0dae210c5458d5907962db41bc868d09020ebc4248b37072221343f682df163a068c5a180f30682005c25c84b700ce1d043d282d106421d143de85d706b9171e2e383110b9d322e6818c8a837f073c0df4c879a22321a671ce8119c5327e38c8c9e900f1c644034ddf8e32377a3acc66d0eb1388e1ee8e229a5f0cfc6974e2f9c9e3a1a145c70f051512c638c84b0873b19e41ce4d4b8cda352a70cc67503f531362aa8c4c97ef0f2c5fb4b718ce22dc2569c55515a5385e3388e4c9c2719cc75c4d638682384a4ccc33b133111ee19f847a98d70cfc6354d5d8cd6357235ec70f1ac5106e35e841a996f1a3465b4a4b867e292a3f8c6910fe1047619f811c952b1c3c54a4d378cd634da6dfc3db1b7d30ce3368c32816300140584bf387962fca4aac53d12a935b635b8e18853f0a7c6b64cb98ab632e2035c11900d503ee75580fa969f0fec5a74db58e1e3a5a6ccc1bd1c2d02861e680a0847707ac11d4d4d8cd63532682c6bd1a0928a60f58a288327184c0c94b818a6a2e0266fc6771b3133262738cde984b16dc612498d8e363322469c01b11a5262633d8db492cb16d4717400f8b62003a432c6c710c921f6276887c92af255c4c4493593ae24d23d3c02113190b6e01182da85b3008c16c473783fe25921bec37b06fa1cdc3d34d1f829a05c23d3c7a706120b3c68f4e0989ae381e21084a89bff01f40654ded975a284a6ecca13175a26f25e7c4dd0ce20de416683cd0562145c5e78396975b0f341bc867109ba14d41588bac9ae729b43f94d6b8e421b6267dc3530a760b9265fc7f90db52f9610a890e8fb7277c006800b0fb52c664f5838313f12bb626e853509e903fe11f80ff1b192b0e1e483e907a60f7446089f91ad627aa53dc53b059a1fc65b68a4d1bb20eca05ec0bd0fd7089c060474784d20eee0f7820885ef07c40f9881c85af0b5c1e342e395da288a16bc2f707810476240847d1ae50306115890a817b3b9c38c84ab0bfe1ba405d80bd05ba0fa4113886901c2047433c83bb0182243417189070aba0b5c55542e3823a21a416e84ab0dd2) (q (ReplayFast.packedGroup 6 0xf4c1a985cf0122231a147cc050aca15842ae852f05f2038452a86a307923ebc31b862b04422404484890511f223fc15884f705620d4c39487fb0fee1ec452c87ed10360b947d183ad086637dc57a828f1321313e4f48a0d1f1e26da602c2f9062632e44548c050bd61a843538b03189e19343258eb6980b1a8433b8c0499730be46ce8fab19721a84326864b05e532e62f58d2b0cf2308c5558e151dfe32e27d5cd9d0d4219e433d8fab1cd739ac72d8faf8442240a735ca610442240c4868909120a23fc7358d749f5b3eb41e583dd135d3eb64f083d313593eae58180e09f533aac6208209041605b405580569f4f00c402b4d619ac21b527d2c1cb1b810be617c8e729f4718e431582b107ba0e425fdcbfb0d161a3c4a242f985f23e864c08f9f8442242a7cec08b10393e3e31b862b1f1d3de633e84611ef2378436086c31ee13e6e22189eb08962c127c7c54f194d0be617c80e1081e1a8c35386510c9e3e3c4c2868b0d1a25f47cc89768f4f2df43d38b9e9f1f0be4070840f0d4e1a8c32786511776103c345868d1f263e3c7cccb7d0a3e2e7a7c9c221120d362e709884897fb231434688b685f3038417c8f951f323e4a17cca551ec60ff416bc0af0d461a9c5fe86510c9e008c16c8b7d04160b5c17c81b102e204240048d8b00ad3e667ca8bbb0d1a3e3a7cac3fd1f2a3e5e32886a29f2b0ff40578b7d0d4e147c5fe4f93930a1a344bb4f91801200c46c54f8f844224027c6c22112f93e2e5dd89849f13240411089769ec73d8c345868d13e93e1e462868b11790c4e18987ea9f0b2c34384408f811e20727c1cf830d0a1a1c4fa4f8393f21a4450b4f818e4230d2429c6c710a53dfe6eb865e842309ec0f782109efb1e2452484f89ef70bdc32f480d801600344064f7988c20e0c1f5865f1ad237827bbc00b001a20a27bac251144d155e2ab854d13653dce00681549ee30b0c7adc31d001600341514f57849a24927a2c00b001a20126a1c6370c56350a75dc4eb0cbd3a566128934963707bc58d4e658d9639923cbc00d0f2d39960f7865e965f3a5432f4afd8aae154c4db49d78b760d8430f431393ae2cbc1138e6515fa192c3288ee7121e09d41048d870625316e7a2890692a7192c3288952965f316c57e89d70176089c77380e1121e2be4353864b0ca22cba57cc64b0ca22be266bcd77092e3aea62dc22715fa19ec33c86770c9619344eb86390c6a243c48088ff121a0bcc1e88cd7106e2fa45ec844312052ee631a862b0e462ee2179c5610bd6300c71386a70e063854179840b09462dfc30f830f0636173462781d497d315945f04b9b93c21a5449e4afd93ae1a8c1118b9b15fa3d6c5f48bd512f228043498f6d12812fa657e82271e692bf65cd86a1153a15942b080bb044e03847758c5b120624245e38cd715fa2fa25cdc2230d462e6c1138f351eae23cc7b68ee69edf1c8469b4f6d84ea3dac32b820b04120ee438481b306253dae13a87070772082c1078f6983e23d9e6c381709df711141288f4097db2e0456d89c497371a842b08a9d0aca2fb45cd822719ad2e6e4eb86a117da2e6c3518565095602ec2098bbf1dce038413a8adf0e0e14741dc820e97db2a7435085610d4614bc31b862b07de3d9c1138c5b121a20dc484872117da3bea7b3c9d701762efc1138ee701c2243c13a8adf1ecb1c1c28e8ebf841e08240838ebe97d314bc31c86370c56316c5f488fe99af335c4844f5b9412286c1fa8f5a975f1ca45d74f4f88663d3a7b1cf5b14353d8604d8f5f82ba3d7612e820e9eb71a444fe4f59844e23fa7abc9d717353d5634989b49ea7280434989409ea32afc4dd4f4f8b1a2bd27a6c9e70d2227827a5c5eb0a4d3d2650c869312953d1e49e869313cd27161f289c49e8b1a4c4774f2b94161a4c4a14ead9d5a3caa7a1c9770d2225f27a0c8dd0d22238a79fc9b50d2226ba79ec9370d2a26ba79dc9430d2a27ca79ccf3911f214d44834f398a9e14dc4da4f37942a1a444fb4f35920e1a444804f3394021a444f84f2d93e61a445054ead8d263ab2795c9450d2a27d2793c9470d2a27da792c9470d262852613cc2713f53c8e48f869112493ab6348893e9ca327c434a8940984f1a4450c47e38fc6123a0fcc383184d00be01781f8816300bc0584dd3805e374a5a8c02f16a12ff60178bfc922700bc4894a2d805e28b25afc02f16bd002e017800a8f0300bc3c0400d805e0032629c02f18a5077601781dc988300bc6204b0d805e2c320eac02f03a903ee01780fa96a700bc5a9426b805e09aa02bc02f00ad360e27385b9165935d631c863508860c2a69fc94b0d2a27ea4ebc683044e275c4854d0f8446260266ac45b08d624d2163c3a715ee0b1a64cca4909e5275e34589d71927089c48349d793ae089c3468c9307ea2402649cc9313ae0f24113868d0c7218d44808903121a0fbc3888ead11fd324e33b8227120602f464c49d7844e1a2c4eb890697d30f945f449d793ae089c6b2890887c30f841f289b098ef1c4475649d78d1a089c4808c9318ee275c66a86770cf2335e2ff86390c6e18ac47f88f9121a24141f28f09106e2fa266ac68d044e24045ea8c76993326544844c938d1a089c6494c77844e02f44814c5b8aba241262ac56511f1310e215865e984f0fb441f4ba98d821b0c49a4b3984a2286255fc25111a9) (ReplayFast.packedGroup 6 0x1a3c4a4868d13f225b605785cf85ee082a17ac1390252015a179c28f06260bcc4b68af90b9e103c727813d145a3ab424b8d7709ae0bd416c4a2d881e1a8c33c864b0ca204f47278a5504ea2f8464a8eab04162b7c51681a9015615c42fc805706da0c440188f168b9f0a3c57c831305e625b452a86370c562b941e483fd08223ab47998f4d1e7e09d42e7852f163e309c2218bab05e62be452a8f4d088618e431a8b731e6e1c845eb4b1f95ca0bcc57c83fd1e660c4c4b68a551e9a3ab413a85cf0a5e104479f86370c561afc58f81f11df62e6c5d5cf2d05623e5a5cdc2750d7e1c1c6ba83fd16e62e6c0628f67041d2e6e13a8299049e06a42fc81e10636013425145cf87fa104479f8ead14de36746a78f2d184e007c06280ab0b9e0a645a98f3695cb2be418982f312da29546d486a30d4e19443258679163e3cac7a38f531e92110c5728d9f1f461f1c5248f8f18b52b9629786350c5615b45728f24963f09d4755820b15be082438380af015606cc2518057063604e42fc891305312be618982f312da3cd43d3827515f22f543258b1e95f30c4c17987a71e6a25b445c8f6d06260bcc3d38aa5116a22f431a8da90d461a9c4618679088622ec57c8d15115d2be645d856d1ede22fa4b6cf871ec62fec1fe80af0d461a9c328864f1d56082c5cf8c531bf60b62179c96d176a0bcc1fe86a30d4e192c66b8bb505e60ff435385650ac2295454e8b9b175632e46a18af91212280c62784431b292be65d5896d176a295417983fd0d4e2e6c65c8d4315f2173c4a08d8b842a240a2e7c7210b9d350e5da82f307fa25b457c8a551a7f24f4662c21511fd32e62b285610a5e18d431589ad136226dc2218ae58e422b925d5cbb505e60ff44b68af9153a3b8a5cdcbb505e60ff44b68af91b52255648683ad842a252a179c96d176a295454e86390c560bcc29785610aca25541e4840f075a2eac7938f3b1e7a2e6c1588d430ff629641c884431ca12eae20782751972195c3648fa90412013428e84a30e110eb65da82f30aca2eac52a8a9d0c7618ac4f68a1113760eb4486495585e615945da896d14aa2a7431d862b15f23cec79e8b9b075a362a179cbab176a25b452a8a9d0d421a9c7278b030c9a192c77e82f30a4a17446628f271a7e3cec79e8b9b0a8e166415889551ca1331635382750186353a5d5cbb512da295454e86390c5636746d485650792331479d8f3d1b162e6c1588bab1f1d331635f827519732b7c28e80c3041d2ed654e896d062622ec5da8aa5116a32e42b288a1115e3e3c3fe8a790c76386265ccaa5116a18e431a8d9d0d421a9c461864d0c960f241fa83f91f1222e445785eb088622fc390830a976b0c4c54e88bb12da18dc73588b7176a230c65c852f0ac2159445f88af0b32350c3fb8849198a2b3445a4cc5862618d43158bc711721c8436a4cb9862625b473582751a9e33147534af98d462be43534bb584ea367435f8f651ae925b61898a9d12da2a945da83f507fa0fe445c88bb116a22bc65c88c3088634567d187c714923e3c4504cb986262a744b68bb507fa22ec55288b507f222bc15888c507ea22e43158d9d0ac2228445f871915a63aca5dac96d153a1a8c35386510c9e19dc2978561176a3e6465c89470d1e288265cc6a30cee32e468a8be512993456353852f0c561a3c3878d15128532e6513868f12952ed618988c5117e230c3878fb292db0c4c54e86370c562ff452a896d1f222ed420784111f5632e450989bd13de243c15884430a9e3e5e27b8d9595b63e8a65cc6350d1a1c444f089f31aa626ba5dac96d06262ff452a8a9d0d4e14bc2b08565176a288434689f6976b3e4431b8bb50e1e32e44fe4bb59f2218dc5da868d1973284c4de8cb913dd2ed67cb8f9092db0c4c5fe8a55153a19dc6ce86a30a5e15842b2840f1f5625b434689f70e3236524b6c6370c56284c4de89ef056213dc3fd8a5912da2ed26cac9e113e626bc4808e871b293ece189862b118a345445d4ae58b322b946a14fb1815e2c227d5ca090d1a27c27cbc62b13fa27cc68acd430b3234527c8ca270d1a27ea7c4c703076e14927aac9290b7e16bc49a4f438b6e16ac49a45c58f560b922d9c5c50b6624d2582cb0513d53cd6452869311793bfe005881e9cd7229434a88b6851f0a3c7394d9f9eaa24da3f0c00b001a1f826c5c8ef0d2a24026bac6bf0e09340e30f8be980ea18824c8c3a916323dea147c28f1f410be60b58528851f0be4147899101c22f861fa8497177302bc5ea864f078126464c882f9051e0c4c31b8be1177225fc45488f312ee103c52a8be9153a36a44ba896f12f63c0c4c18cb98b322b325dcc2f9051e2f8465c80e114aa2fa454e8a61044224044868909120a23fc41b8bb9079a362a65cc0e11883103c6d44be18ac22f8470a8c030c9a1a825f0c56117c10a3e17c828f1322038465c8c4105b132e61fe8d03173d31064c880e107fa3e5c52a80af07fa2df4755820b04fe31047c88170980b0ff46d449919e6a08847a147a7916e1a4445e45cf87ba35d2147c28f0b9e159407083fd0d46194432787a68b9f0a3c6cf80e0851f30142ae8565051e23cc4bd896f062622a431d862b14aa25d41d6cad71f1d0a3e60285650ac2157414786770cf639aa147cc050aba158414780e10aca39ac7c482211206243448488f9106e))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc1e04dd185623744369417782ee062a3d9c62d0f651456150829b09f2265a0cfc19f0a293d7e78380e09ea7088c7a443319a320cc44b24f4d856e0e4a7a4c22111412bfe3348afe9be3175c5268a8b1be139ee73d88dc9e8f251c49f8edf126d374642487f7166e37441c84f3f85be24fa79ec7af0c151ed62ce81c70f6a266a79dc48107a61c6a79bc8430dad13ee33984fa9e6b116c7b84f3387ce23e2797c66f0cd2288a779c5d71de538164698e049e5b19d44ce4f2b8f820e425d7c3dd175d0c4e1ee83129abf38546af4f279332182a636c16518d93c960b28bcc823f044c08f4f079e0e39ca78bca45142e150c4dc4c998f8e18f464c4f1592460ac448c4bbb977627aa786cef908f53c1e16b8f8a9dff08844c24efb86963c3277bc3d5079627aa779ca4d1516145431e8ce6972319c45c84eb3975a25da73ec69b02d2339a725c53f059a392c34d40838106197a725c2f910610b5e16b8d43920608844bc4b9389d2162a16bcdaf14aa0b5a17ccb6d1e5e350a16bcb931c96260c6d782f912ea0b5c555897b1d6625bc2b286a50c9e2d3c73e4eb393061ab4756c7111aa50b5e5c98e4b130625d46d782f905ae39f616f8976972736bc52a8b929cf7238c4728edf11a92e4e7258b931b5e3e547258daf05f20b5c5c9c221172539ae1b783029ca319e43514e4b9b5e0be46d44e198cea279a6fdc91f12323b7c4934dc981e60ec2217c42f071936be6cf8c0c9b4f137429b8d4c9b4b0b042b482fa9b3f08947cf4d0d88fa34326cac46f0dad35de5108ee912591dce33a8dae82cf1cb43b981669a872a2c5b68a4d075e18fc32186f51ebe145a68fc08d103934561c7866715fd335e112881c98ef19c463b4c9d89ba0ac46d384f6977719c450742f985f20f246138bbb13022614479897912fa0ff4208840912ee25bc4ba848106f23c1c16683af0f9e0c4c5b9897a97772eec7d74c77856237225ddcc2718ee32745dd4cb98d662fca64ecc9d0442242c20488fe993b0e3c110890b121a0ff454c4c77984e0be41e482211216243c48383fd0822102433b89011dee23e447f848106f20b3433a83af16e61a843e789050a5e2b3c7794c5d91ce102446d4c5b93f210244f04c4f8356347a613c22518151d7e3af80a497f70b3446a4b9b803a3e9a5c9ca9912192e1e418869a85f30be45c38c0a86ab04641aa4b87844a0be25bfc4811bc92be619e8c5c931b005c00d8c2f11050cc619882c48d1f024434747e9894a0f1a189cacf14822e4a162c2c512c90be617c8fa1131a102420883c9062626144bb897912ea25bc46784810cea0de42228395166e1fa438d897f104e0b7c4c1471b8e32392a189cbbb1f5e0f2420482210e36240447f88c7090219d4189498d88123bf4208898d130a25dc479897912ea25bc16f898304a6209c48a897f073a1c64743897a931b2eec7d7898d04422a6648082df11fd2636110890111f223fc48682530496209c47681ff12120e744c6890510aa2b3c4cd4991830a05521cec55d0739209e33b8994900b022c413468f811620aa344c6ad089619bc54c431386f2369217cc3fd1f410bce27782f8830f061c34b82f31f061a143448945062622f40578b87132209d410581f303e22012179c1870d121a3c17988ee8d1f1a3c17981870d0e2be44c88275120202bc1058df91cf92c661528e4493230bcc4c888f295f30bcc18988a0932308940c3496d88d61cfa3c3cdd71c891cfe0068efe8d1f061c341890f05e708a40c3428f973639120c3c313051e0bcc46081871f06285c3458693144a252413a80af0416083c32b8f688c770dbc5bf44a185322d4c2508708830f0bcc0c38a250c760a3c18988c112da168a31dc28f05e6061c5fd8a248b9f1684438418785e6061c5118313118218e431a868d13f2173c1e483f107ee27ac63b8a048b9f0bcc0c38a23051e0c4c460868f12921a344fc8fb10e6e02bc44988970b9e032c629807100e60bdc106816b103a02341c4808b13d62e7c47385230a3e189c50e870f163d18ae10a890a830f061c17985a39e26242a0eec5a3007a06320c3c28f030e0c4c1798c271181061e18982f311820a3c31c863b0c562894347868d129227e40578893049e07744948a0f030e0f241f883fb13d61e1c4dc4187851e0c4c17988c10d1e252434689f91f621cdc0578893112e18dc31d862b0b9e032c12e8c53004a0bdc018890b041a07ec4dc815d0f061e242a7878f0e7e292427a8b3f030e05d2449c8970272314c2e741dd851e0bcc18988c1144a1a34347894913220e3c4fc81dd07ee0fec5028af9143a1c644494af9912e16d44b2855b05ee0b145af836915cb077c314489385e6242c17983131182289434689f9051e1a3c4a481dd07f626e42aa824f12520714572827307ee28141a983c90cfa18ec31581fb0f122be464e41dd8cfa139c05788970b9e032c1398c5305ee01cc106816b1126197c1e086c30dc2077425249918cfa139c4fc80af112e27ac58c899107e21b0c2e783c11ef239ea5fdc9f90d2a252413a831317f62302613c27517f7173c0538bb497c31b2424e870a92db09d44b64bd5827204a4062805702da083a5dac2f71e2a20725d5cc7f17f12e6e04682a4963f31fc69c4af985ee19f427380af041a147c0b588930cbe0f1c36184a495cb0bcc18988c1144a) (ReplayFast.packedGroup 6 0x96e2e98f188423002427782d51d89063e74b82231189055e11e81ad02fd052e4798c1101c2055c4c2814b12f6303c04680910812203c34f84eb02a60524281821104b5055e0a5897b02ae03840468091101e054c12d415781c21ba40a5897b181e061c2048f071f92140c34f414b981e061c0a586e901c22e24783414b981e13c40ad819502ae052c0a489850422063c04880e084232efc66f839f0dcd063e4c284f102ae05240a5814502b6063c72c8c0f04ae1b2c1088e729f9311847e186e69ceb17fc37486731e221ab42cc8bc514f639d44244fc7881236a2108c21104f62dd20cec263046a06743794fc583f61fdc32289de9f87310435f8f069f830c3c18d85c89f7f0fbc6f045cd861e0c6c2e64adb95b606fa777ca4d15163a245de8c8f19ce0574165825d08f23bba7dec6f10dee06646ee4d4d8a9e35327ddc44b0e3e3652665c11b088a332c5d74b778b4a2dda0e3c1c1038d302607c80b884633024117c231045e228261ec71d187a31ca282c1450a093ee609d82f51e0d01261a080490bc5376e3eb88091bb50c5e0f983169f6f19bc3398a109f6b1acc39b4c8583e632127d9c59913c93d7e2cc8ea8911b3dc47af443192c619ec1f7888d08613eae19b85ca9f531c045294ccb99961f9a349c5d10d252b3621584a884bf16642a38acd0c7a097a5b5cfa90cee2daa7d4ca230cf228427d3c9490cee252a0a1c161028535163368d4490cb16b44324fa5844e240a7a6c9b1173227fa4d0c4411e9924be0f281e7125d003e00789a10b5a2832456c53d11593e8e2b686a0891b03d42464f9984f60822716c5b70ad2187a684c48d1a121f7257bc089108d162657b85c11c5906be2c481af0bf134f618e8d3c82a305440048ec49f2f183c3734f9186f60e5269ec00b1a7928a60b08a289f1323a42338a069ef3254c35345858b12161442380891cc936ae0df8dab1799300e2b08c028b6716cc4944f6f8b1235e248dc44d123507ae0f5817b167d207e002881e9eb7191427c42bd857a3d6a0e3c1c712113db63568bc4967b1ae40678485167a08da70bc6550d821b0c70b4f69843e232a218c2d91b6d02161e3808508613d8e21d837b17ad3d7e2db850a9e4b1b3c32f4f1989c6144a785c53b0a7a23e2784c1871ebd3a5e1118e969de703740494e3d8cd6169471e4bb5976a285a74dcc2b0e6d3a5e0138d9e9c53139c2ad850b05e60a8a3afc379079a0e52001c0030ebd13fe1d384ff0cbd385e7b883a6998716ec6614df184422412013cf4914aa061c0138e669bd7103c0c38f069b073b7c45b442f8036006428b4089811210ba69ec00d1a1532760c3802686fb0de41be4c6d838a34f2344c7110d11312e29a8c9c8ee7061c3b9457d8b2615f2349c69318d92dfe1e58c4a8c730f2c5bf437d8c720df23acc1870eb1005615a80148c031c643004c15886e3052544c68b151134f629b8e96993b19c464e42c78cfe0b1a5bbc66b16ed1ef600d87bc99ef1a2c7794cdb8d1637c23dac7290f691dce1e58772999b0ff47cc4a7b8cd63c6235dc69114f515f635d857c95a314c45684c798cce3e22636c53718d9312e33a8c4a8f771c443dd4b7f8d1a2dfa62cc6951e49301e3948fa486931a2c1a44bcf8d222f3a5f1c70f1d352f763338c58979b1a447bc4af980362be25dcc69117992e461f68e2895e7156c6c14ac387ce2b0a538c7111e151e6616e8f08868f06ac1a347979182154c45047138c860e6205ac01f016a015a148c09b185d0a2e1bc867117221f04045c2cd16da301c045428580161e5a023c29b054213ca013c223008d005601d8027002a333212fc66d0b320ac436a8849166e1fdc70b40479b3e011c3898f63051237ac07041cf8a8e34f20dfc3cd1721011e0238123851239ca08bce3f0a25022e52684dd186e2f7453640479ea6097c7b18d9f081e36a454a866d0d5a011c7c88d650246088447c886711ea241441b8c55121233dc5a3864d0c9e210c4278849169e2a2c3cd8b3712021bcc5ed85d10baa176c6958525022e231c04582a4822f0de4336845107320adc6358117039e0a42091cf631b3e103c6b28f911b522a543368221120a20dc4848b47108621245458e1317b60f3423c8bb91201011e7c98d9f1ec63d4c2078da9152a19b4144804702462bcc2b58a608247367c144822114c224145f18f6f1211011e6cf8f631ea6103c7cb8af30a5e336c16e82d90dd20a2412f838f0cda011c0578c79173e11e424c865d07122f6c5be820b10aa025c0d88a57050a091c11089091d4a23b2023c6ad0cda097c7b184ab0442219c47a88fb120224247b68379079a0b342eb828b191e35b43b58df1196e167c42c8799102e210c244877114e206fc7b48291008e048a7cbc2dd05b2367c7b1840f0d46193c5cf8221120a3e565d689009f23103c5554f8f9492266a7c5c53f0a86242a7b7c5311edd29c63368a709f130f8c34d429d853a0a842894f7986f20f3447e4f6f8b320a2a7b6c6ad0cda14ec647828b10aa167c2c88a570eca10ec36b4f69859a175c29d8d6d0c16181c289832306ae138c5504bcf8a6a2f3a6f5c40f1b522a56110890c84bf0a2412f8e728633175c2988a9484bf3d4c12f8deb03de0974760820b0412029c0a28319061a0c5c6bf4f678b423d962eb86bc9d2f167474b4f638dd20a247af40b38712)) (q (ReplayFast.packedGroup 6 0x1c3c50d8a2d128927d645e8fdb142e311c5058dcd120e26d41588c93037e27d47628944992722f459c8a011fb6285c7278c4714161f1c5248ab70b4a31267768b88988f22f459c8a01188e26d47ed8a170ad6393a623c8bd167228046238e4f1925311e6238a150ace324a623c2dd0bfe369c2ba4945842a25122e7c8bd167228042e78fdb1fc92fbe15580251df5173e59c8a010b9e279c7ed8bc7142d173e2e78c929623041c01a45cf94322c442e7896117de1acc45e8b3914023e4c4be8e4f0cde1b5469c88e31e0e093450a89250ace16945054bef8b9e31fc4b045cf917a2ce45008f9312fa393c1c7813d111e090c12088e3124a11442e7829904d601cc6238ae28b9f0d2c297866f037218742e78a149623286445e8b3914023e4c4be838f1fce04f426c84d7086611e46248fe90486090451d8b1105322fbc0388055020e07846e68034962319bc7c9897d030e0974711826f0dae2c4450d4fe99672280445e8f9312fa04f47f384d9086628644b08c8d109e29e44b08c2b1431312659c8a01117a3e4c4be813d1fce13646248ae297df3e4c4be8241124a2ce450088bd027a3f9c26c84d7084210cc337888f05262d4c6568a150b422fbc1d484a90d961c127f3cb39140222f42078c929b4f22f459c8da71401097e1e6825e9fcb310450b4f078486093478389609fc31acc4594fdf836a17f27dec5a119a13e364248d6a9dbb1afc13a87069763029c07f4ae789022db454583b1176229c2224c44315cd0d561a98e371e76120422484bd06aa043c6b18fbd0c1539a61278a189c33358c7de8606987f0fec61f4b399672324e7ed8a16967322f46498e1913ce2ce450a8f8d14321c842218edd079639a45f94edd88862ce450a872117de166450586791db92fbe4fa83fd0db2213c53c8edd0d4e19e42978bef14153e3633b8edd120e3e346498e1913ce0914128896111c6079c7b1cb0116fd39a63208e688d631ac47b14ab58b422ad27eec66f1fa1324e7ee88bd992622f27eec9070452295450b4b399fc2258459c88e303ce3f744838673044e08a47ef88bd142e26d452a89e71fc72c045cb4f57972e29ce5398c2a9673241c59c8229142d2ce67c9897d16723f8c4f384431fc2258435989071fba3e4c4be8fdf136a3ce41ee8e4d1ead3f8e483822714aa22f27f0cf9312fa090c7c9897d11c609141208a19124a3f742d2844b0ce63f8479c873c9fc3241c7efc227045222f46e68a169fbb282c7ed8b73142d3f6e11489069fb3079c11c4fd78ad22cb2783c6b31166249276ecb8d13e92b6e56d899a9d830fe43514e759dba2e5a711c6b30d5a25841378a1a97bb11445ee4b3d84ca2cf25bbcacf14ae2dda279c66b09e538261e4839289e716642a384f29ba326144c1869d030e03847838da712f6152473a4da78cf22e226b2c51d0ae134fe51986d8997f1a744c04335866a0b2265ac18703ce1ae4536477b838a07ec3bd818c81530e2405483c298cb112c3908dd094ff19ac65f8da68f9332d437d864314fd1cc635c8237167e033c068873082873f4c52a814316e627920a1cdcd028627bc69f82751d8a3b0470a8ae9145a2d744898c9502520bd471285ef0f912d7676086a71a9e03140558b5305312ba62b085eb1c45050e47f8dcd028611ce10a893c82873b144f088ff135a153c2398677104e310435189e713c60f24166848115d2093c4f385dd13c612044d688ff09e22bc443f89bf123a09140a1895895d313740c38cb50d7209144ac414383ce0b3426e854f030e07ec15a878302f6050a239c54f1d8a27842788af113da1ab4239891d15d2278c2078d6513ce13745ae84331a992d7609e8b890ca23aac727840f16ba319430e8c5305312ba63888ae914e13196353856113ce137471e871113c60dc45ae447393da1ba40ed8473049a3b144f088db1fa2278c207813d16ba0a6461d837118a511ce0ed8ec518ca0a64126827104e611cc55c840f06e238226a6cd4d197f169465f4fd5842a24327e9ca5513d13f46538885514ae1eea76dc2151211293e5dc8a4f15d932d665a86fa856b19cc57081fb055e0ad43c1829f1db53ea65868fa918e13f3e12087369acf1b1c6b34fcd842a251a18ec31d001a002c15182a7074d3c661148a248653169c0c6832909f53c261fe8b7d0cba2e7a766c5d902c61462759c0af163506b638281ad0b1532ae2cc866f19552d665ac8d589b570de42218c4a999f061c26e85371d9a0c8234ec97f0d3a25bc2b686a70d3a25bc20880e08d3b25fc78c8b7312f63acc0a589750d3a1a84297856112fa137407082b10ce20ff44bb8b8f999e06fa34ec97512fe2dcc4bd897905ba21d4326864b0cee1a744c18443030e03847848b8f07fa3adc3e0897712fa29346d582cd09ba14d45854eb392fe2dcc4bd86a70d46158433d897d12ea39cc759897f1d8a398c4544fc985622b8278ccfc912f603847398a551e3225d27e5c14b12e93f2633c8b8901c13c664bf88f3044e22a47278ec50ac225dc5d6897c95c319cc5704ec587fa1a8c353864f0ac215b416c8b9e9867045434445c5986617120dec1cd037a2a826e8c5a10db1165635785950da51cee3368a4114ae1cea66fc36f0c4d303e366865e95df002404943b589020ed237acaef012503c6132823701e21bd24b6c45b12d9140e33685a51ba1) (ReplayFast.packedGroup 6 0x2f341c88f2d090e34ea61dc9790cea19dc4438993048a07fc0f38c3b0dce346412782510b1a280c49088df145626c46ce855d120607143bd81fb044e00f401c87830f1222e45b6877d03162e340bc817d13e231ac5e642018402146261dc9790cee09140ff86530d861b047bb831f0b82308c619c2bf0ad638aa611c1e70cea240c0fd878b0f621e0c5268b6d030e221c4c989b11f4a22e45c6804b0d462dcc4f88543059a0f245018bcd04b63b34635802d06ae380a610ca55044e22e24e0c9c11001300e52a8c019f4a22e25efc16b0fde2f7c104488595160fe4787856512c219344424bf5859a1a446178ec317011f2635c82630bbe1f22015c02b17e92fae33d86a097b719bc3dd46dd96da293436e4bd9890230ca2e3c1850b8d2f561c1865e800b00146984bcb800a3ee218bc005062d2b8e0028ae285eb001417a44a1800a12824fac00513e9241e0028906978f00146e94b95800a38ba44dc0051135244e0028912972300146b4482b800a20aa5bdc0051a151e0600287808547001415142a9800a0aa2153c005054d0c36002830c966300145984b63800a314a586c0051619075600281d496a700145a9426b800a09aa37cc0050df1015e002805696bf05140b84b559f6627a2075c48501d612e25a8c3ed077d2d3e0e286068fd32e7c05783f70fd114fe166853f0bae1aec04d87151eba336a5a5c5ef04ee1c2259cc4510cda2ce40fd878b1472296442487b30db52ce6320864717b1008e22187210cda151c15885991796008a45ec71d117914362868fde932b143465641af8a1a06ba23bc99508ed0846108847695d32ba423b4b299e9611da57dc50d198d219643284768b13162423b4af3980611da575cb6308ed2b8e714847695732d2c23b4331866211da558c50d1cf52aae2868f16953b32c423b4a939abe11da1cec39d08ed0b161628476950b2e4423b4827904e11da529ce7908ed29162868f82945b143479c47a78a1a1e9a50dc50d1e4518ee31d8476943314347a04a178a1a3e1a50ac50d1ed5282e57d84769403333423b49f597aa11da179c2f308ed279e62a8476939b143462749b5972a11da4c4caf308ed25f62868f0492cb2ca423b4961950a11da4a2cb4f08ed249673f8476920f3adc23b489d8a1a373a44dcb5108ed225e6488476911f32cc23b48899bf211da442ccf508ed21f64c4847690f7259423b48759c4e11da437cb5508ed21a6611847690c3336423b482b96be11da40fccc908ed203e69684768fdf34ac23b468f90fa11da2fec50d148917e660084768bef2dec23b45f395d611da2f8caab08ed05b60b684768a47148c23b451f8a3e11da0b5c16b08ed0b5616a84768bdb17b423b451d8a3a11da2f5c5f708ed179e2f884768aeb179c23b45218a4211da2b9c5f308ed13be27784768ae314342b8451b8a3611da2aec55d08ed15be28685728acb159423b455f8abe11da2b1c56308ed05c628681708ac314342fc452d8a5a11da295c52b08ed149e29384768a5314a423b45258a4a11da2adc5eb08ed13b6276847689cf139c23b42db8a1a0b6a1e3c50d0bf90c2e286856e85b3143416c42e18ab611da029c56108ed0146286857480972a7423b4023856219c41ee872108860c2c64c83908043295c668400590d20854002401f8b56187a00ec43b1f21001e2e88708800b001444b822910d10016002800714aa012a002c005003e0072002c007000a2184407401f84a230ea00ec86f1136218443a802300a2008400e801f041e09d444e870d0e220b8444b4051800e012e4a2881e8047241c44d886110ea0f1c442886f0042007c492865b041e097413a889d0046225c43a886f003e00841078275113a097448386b300a601440258007000a1a3c55c8bc710523a3458e468f803a007c002838f17e60254170cae31111008e0c388850046008400e8007003e0014170896101961a3c4448ab1080621ec4158c8118f214bc29f8529111d1a3e3378007000a0b7c7e8868f0fdd25863378007000a04f409888291fa21fba492ceab10dd21861108868878f226c43780230042001c00283c7101e088c4308f0919ad0f1e0038005124a20ac483866f030e21bc0118021003e25144308f09041a083c44b865d1cee097413a83c707ee227423c88290e1a2f6c5878448928b089c434492590de008c003801f152639141f7881f0456225a483c86f00a601440258021003e273461048e384b631aa45ec55118f1173e74288be88ef3e4c4be8907124a39a44718a17120e24942e78f9312fa2ce4500888f0e1a1c7450d8a1508ee01044f3845508be3d142f485af17d631c47c244779f2625f4483892511c6285c2e7871d142a076c3868a1b1672280445e813d111e11dc586829888ef3e4c4be8907124a238c50b85cf0e3a28540ed870d14362ce450088bd027a223c1b88a5308ee124c7a285bf1f520a62471c907124a22f47c9897d049e093450c88e312c211444a249619b4e282c7c9897d120e249459c8a01117a09044b081e7049e28643378e4f0a5e04f44fa85ff1b9a076c4da829904ba050c1588c2b15c21e2c3218a59073127d66d38a0b1f2625f44838925049e28641208961142a166452d4907917a3f6c50b8907128b29544f34907917a2ce45008fdb142e31244fa8a151fb6285c59c8a011f2625f448388bd0b9e))) (q (q (ReplayFast.packedGroup 6 0x8a44ea433d8816007219dc8fb0676089c458433b91720cfc19e833b030e0d044ec86771b3a14bc2b2855d1b5226a44e58a55171a0f244df88d713850d0645c834113a2014c54d89bf089e277472786a7003a0b7c1fe89c2889f014c2278efd0d4d0d0647d88b9030e238c4b8804b139616642a4834113ba29544df82151272248400e8023135225762b28b02924309d47278b8917161944481cadf0a3a08221a0c33f06820cec356870f151d237e2ae86a091af0de456548b99242235c4e584dd0ce6237c4ea818714aa26fc47d85371172200456784f7056226a42088b031b52240c4ec49419882007246bc8d7124322c411388fa91af235c4b888e3844223ea46bc8df13aa19e40c38dc31352235c4ec8a550d46238c4df48d791be275419f833d188200740c08a55138626fc3b9825111ad238e19f833d06760f241fe840f11c6270c00e89cb06f2110c5b98bf10e422742481c8df13aa0d0419e856d0ad627444e58599199d238e1a0833d0676137429a82b11bc5237e11488fa91730cf41a0851291671494447857f141518ce1a68447097d0f86029864d0c96241c353401d920600741f08a05042a089c1108941117225e43198b7313fe29546e68ec513c626c412089f112ba20a653981be8c67281448186331842278a319c3e11206089c45c822110522cec46f8a030cde114431989ff0b3222b62a4873c8c67240c5028215128208844bc8227117220a409c8b630c6627d42f84633940a240c10a8941044e22e46e189b1044220a459d88df07c211444bc866f030e0074368824112ba1acc0c089f1079a0de471883951cba1f045b686329053240c110897907c21b4410a89411052325472e88ac873b0e7477e85f0915b2814481822112f20f8411388b9003a09044ae818514aa278c58f8d469053240c10a8941044225e411388b9003a1e040ec81d3015609cc058820f0416053c41444f385620e6432184f29137029c58d488783e63ca23eac171041118d631a863d14691f3635986630e3a22cc51988bc8f1b2d4c44d468f834a2f0a16bcb771065022e0048154803b28146008d8b12820f843378187124200745018b7314aa3b146e689ff13c627c470a89b10b4a0f341bc82d71412113c5768bf50fe6026c0458b1b18a9113e23b864d15e50b5e52a89e307c22dcc4ff85a51d8a27c46e689b1079a2ce446f82b1030e1ba416b824312ba240c2a784fb05f31e343fe401d9802362c4a083e1124219bc0c38993110e17fc22789ff1b8626c400e86e90e1e1a3c1e48efd07fa10241ce82f913e11a3e33c83e10b4219bc35285f10a5e240c0e28f64803b282422789ff0cf20f8449085a11802362c4a08187030227c400e87d514aa012c35189e307922ce446f824312ba18cc3c687d68c670b3413a8bcd185e11e404d87cc803b300422789ff0302007452a89e2830319e45c6401d871e282422789ff07c224842d08d8b128219bc0c389c7132627c41e6837903021b54421884916da293459b804b0a760b345e6825b076603d400e8d0883030b7470a89f10cf20f84359895d03de2c6c7cc809b02ba18cc273855d0d1e05b40b58e6503022bda319c53b059a356a227c44f1a8516160f78f98889f18cc4908d8b1282300445689b109e217fc1f0818714aa278c22781cf0fe61aac35986ad16da257450488e31d961d1c7d885850d4214746c385608c6724846c58941180222b44d884f10bfe0f840c386d11cba1f5452a89e3089e0ac43f987fb16da296447186a3079218cc65548e394aa278c13a86510c96082c5c28707013627c423c83cd168522b62ff83e1030e1b444718e5d0faa29543ba8b0304ea278c328864b120614bc2b28705041222b426e85d102ba2942471c8e31a8531c669b8a7b0c8220d2471c41111c628243ba8b030c96240c2b28adf038a174466048e387c236d41a7c5650d4d0be6166853b0b421ab466885d71eca210c6ab81bb0392293417c834f11c531ae386830698ab1acc4ae4c539c4a015a627c4e70cbd28de3378a36958b19bc5624c49815600d2412c2b11049311e2288e4c81530b540544c3b8ab61c0a592c3ed0be528165928a0498070b0443d4b878d8213b42ba858a890f121c5c34b0183d61cc256bc4ef03e2197a1f0c3e112052ade26e8fc894572d8c14c43e187c208a45024a078cfa16c457a453f961a1c1a243ca4d0bae14e41668e0d0a7d113e4ff89210b3a3d321f0cfaf07c110f62088ab887c3300c4f18a0712f20f845048c01049e248451589ff16e6240c5018677171a27c46d484111362012c16689e306f20f24350852f0cea061c4438993138e091412881ff11be079c24381fb0866113c21e87830f122bd45b68a4d0efa16341d783b304b63b344d28db0945724846d48411136219dc3508675056228ac219824515ea07fc2c681e715ae2ada1f0c97913c60f845808c009847079c5704b0193fe19d433b8b8d13e209140ff81e7174e26c458081be974f19dc3ba4a2b8cee2e344f883790cea1dd44d882b1079a312c1c888270f8e3e3c50143e192f21a5c1f089d2890f278c1bc8675079a2e9a1f0c9e3187610cc33a867703ce28ac24389b111720f840fd878b14b20e4c1568c22890f19dc4f18b8d13e2012c0f384330cea221c4e38a2b136207ec1e683790d72079c33a81870f061e2c5b68a6d14b2) (ReplayFast.packedGroup 6 0x19d415f86c503fe079c36086c31ee62c04045867d167609445b288d503f61e2c52c82270d4622bc5c6840f16fe26ba5b2c2bf177e094436281ff028a19d40f3818716021aac32b867d044e08540258b730d460f245a88b8d081e3d1c5588445041209745b181fb00b21e0c3c5878f16da340452c898d07260acc19d4b518a8619d445f88a5038a175c54f81fb07ea1e241a987191e792cee15f8bbf1d2e061c1138fc311512c0615f86df0ca630ca15fc155057e23cc0aa82bf18210cee19d8b0086ab0cec1aa41bd867606f2398c33b0e6128f619d8a3c963f0cec6ee411f8676047a3cac33b0f291da619d876886fb0cec1be41d186760742566c33b19492a8619d8dde807f0cec01f429f86760a7a535c33b19c51fa619d8a6a8f6f0cec64f476586762a823a8c33b16e11cae19d872a8e6b0cec39a474d86761d92184c33b06111ce619d87388e830cec3a8451f86761d321cbc33b0f6d0d9e19d874086c70cec5bc42bf9d2e2efa106c20d041609c45af415582aa3c4c0618aff16761b1439b81e704a2239c4f581fb0f16296412786c10d8605547b986e10dbe1afc32a86570ca619f415f8ced103e26e4415804d02720d8c1ee844516fe0e4c4fc82ab0a3e142a1b1c04d06ce135426c83f709510afe0618aff16761b1439b81e704a2239c4f581fb0f1629643c18a4d16da1b04361824f1ee61b8436f8bbf0d7e195432b86530cfa2d4415f89b905b22c7c4fc8379079a2dfc5e68397027a11e415584d50a160d9402842bf830e195432982bf184a142c50e852f0bae0d8c0ae8b5f0a32015413881a505961fa414c89f916fe04f21b1c6571daa2df410489f9159a2d8c14a8b7f06c613525a8cb3b19da055259dc22902a92c7e5c282730fd12bde166863895db0d9426c415581862bfc36f8bbf0d8a1aac329867d15da1b8448588f111fe061c0f381fb0f0628bc545883302aa0d0415f8c250a16242429787150d36339c62283c907be11e409e84d282ab093c04586c511e2079c0fd8a2f10661e0c5b6815518a2051447c86df0ca62bdc29785511c56242419586290526141257bc0c311fe23e41f181870dbe2efc32b867d18f2311438a8b7d1212083470a8901013636cc5714aef8432251a576c6c30d8231a2565cb63041528265c686a314122402077c20b014e2ed200bccff19c20d4c17282eb005a234a001c01701de000a28fcb7d0a3e1fa2440c05511012ad610c893c94a3089447940c3977e3a5c061814a8b87089c45740c3956a1b043618f710b86294457680c2956b094436086c31ee2170c528896d918e08a447340c38d821b0c7b885c312da0b8455a80dd1596030c48482291439030e36086c31ee2170c2978bbf0d8a061c38c80c3121623c433483e70ec12b2e33e84611596100c70b40c38d8219f457782291e26335470b80c314a6347a577c22911812bb606e80bb1597093c577815494a32ad436086c31ee22efc33e85670aba29444b68227121231a476f846b1f7e240255acab50ad6295455fceeb115d2ad655a80dd157e024c05d896d0abe30c44dc4abf811a2b2c4dc822b115d2ad655a8abf1597157c3f5896c956b15ac55f4a518cfa11842008e16946b3d644b688b513fe2efc33e85670ad628ce5c689e9135a1a8c4f08a099dbe103a4b6cbbf0d861b0433e8f710b8628242b3856b14aa22fc4b688af1c2e3efc6c184009413280c32b867d049e1b8470b80c302aa05141068a0598a2168a501cc451181170e36186c10ca638ac2e085c31ee527fe4f589f5845223fa4f8c36d05f91f0e2148c428ccf0f7c333871f08861f0a4f1c12d00ad27761b6813f003927665a9827909361c224eac2d507e60bea181c3fb0932015c5cd836d060527465a98a829397108421483a6938f0dc458649c38abe139c59649bf85aa2d424d8c4971a6926a61fa86a2932718443814979899e136407e813f12e3015c5a985ed0c4d24e6206813d09b10ad619d82b49243344470c428b8d220a2a47ec68b1c951f2634887c8800b0a2400248fb8cde2ad20cec6b9033903c635c80f08c6b19ac6a6462d8c5a18d20b3c01902cd2236187888c87d31a446ed402b87d200aa471c69111f9235e29e8ecc876b1a341da40a987f602a22cac66b0b2922e61b08e2c89af1c3c7b644ab809e2f2a20ac4ab08290506255814088e312ac23844178956105a209c4ab08250dce2558372894b12ac25244a38956128a253c4ab094d007626b801c89a3134400e44d589aa0072269c4d30039133e267801c89b3136400e413b8276007209fc13f0039049e093801c825704ac00e412d825a0072248c4910039116622c801c88af115c00e445588aa0072265c4cb003904f609e801c898b131400e43eb87d600721fbc3f700390fce1f9801c881b103400e44c989920072266c4cd00390d9e1b3801c86e30dc400e44c7898e00721b6c36d00390dae1b5801c8987130c00e44998932007224dc49b0039125624a801c8927124c00e4497892e00721b2c3650039117e22f801c88cf119c00e446588ca00721afc35f0039118e231801c826704cc00e4135826a0072234c46900391306260801c8807100c00e446188c20072207c40f00390fd61fa801c8803100400e4137826e00721ffc3ff003922c62ba8b64881716c459643418cfa170440f433f85aa14a219dc8fb0676)) (q (ReplayFast.packedGroup 6 0x24a46c18737048a362e11089149b07079c4918673044e1a8c45183fd081e102448f8f63123935a605783f11c8a0e0c16c83c11bae2e145be8c01036204245cd40138cd6135c421884f10921dfc3fb80129acf09d456f87091ac71b242514d5f860a0fb416d4d5d9b72135a6adc31b0ac1353622189e38e22342a09fc13f13c60a626a3c5351c7931ee63d87369a8730d439b413f827e0a62265c4cb05312f661eb8bd89a1f0a6409b82589773343c46042a989de0aa2404cbb9101229e47634d3b8fce29045bf49f18926115c26a42919c2a14b209dc057173604ec4f880cb05960a4269cc74d1bf934de06980cf0ec905660c281589a6331944fd4d2d881e1a8a695c3730c49298e3808a62957b2af45bf4d1796c634461b884d89a171ab47474cd384e6391a2d3c2af0b4e334a684c9bb05be26f267cc7cb14f233d659389d2840f081c14c4ce389ba14d476b4cd994263b7c5064cd785be284265dc4810ee52ab655888ea94bb2ab452e89b882d31a6c0b48cba999b0b7c6634cc98842128a663cd1f13d51cee228873a98fb31f4512870f144531f638a8c7d144d32ce65987270e322892659ca1d0e2e2882095c13b0256015a658c36d00ad32b609d836d003932ae1b684d899530ffc652c36b09b1327e187836509aa042425446ed86d615e64b884d48a230dac30f44b980ce1da425c439795160e5c1688d590f461ad43a643978dda29b4288857905a21e941cb4c99880e20fa033c067097117861aa87691bed15de2bb85e08a232a2c5b684810c860ebc31e85111ab1324e0508d18992305f40bc876480cf019c25b4735827a0a62245c73509151f7e39a87de99030f9c34d4c7995b627f2614c721185131561b58133081a1362624c90f04a23bfa621cdeb0d45310638f83e70a963652619c1e7048a25a2610c36b1505300661f80af095603ea56ec849166e1d7a56ac67f08c21b9a548c4970fe30fd41df47319d962b743a344df8bae29343f88cdb1ec2146212ac18504a904d609a80568657142c195861e825b04b424c801c834f069c6b3443f89a60cb400e441f88ca1b9a02ec3d90e2e120447e403f867a1a9a009ca8b0f1e1ab4387859d038a15246a48d5d15aa2a4426f84e1065213ec35e86450c86017467f801301e2358c01f873117ea10fc377841e87630a7c1d84bf581a2034c51e4bcb863611c25bcc70d0de528fe1f984ce83ab07543124959825a04fc02b45bf82d21bc215fc2bf1a3111ce0278372828311cc029814116ca2de20a0c47308ee193441389ed00962bc402986a7028227bc2ff85bf11b6090c4ac8b79028609741308b5d127916fe38886ad00a61eec4218a8b16f20ff477e89e1147e1492239c8ff08e62de42ff814304ba16fc5c5cb5303ae02ac1058a4f841e07c40b845bf96f22dcc4f28ec513c22bc46e689ad0bfe050c12e8187028227bc14c810d027a12ac17a81311f5a120446d868913da19dc35180c50416083c32b815d0366293c2c686250dce31d41b944cd86e21334515414191fe050466e44a199f205c20a0c8ff028217fc0a1825d16ba11ca0a0c56713ca23fc0a0891d0ada26b402985ff0b7e2de417a814304ba0a6430b8913094235d449e89e113da059478d85a5149d2e264898c948b7f23fc2df80551696389432b864b0d921a8c25183b907fa34a445a821f1279050647f85bf03b609345c5804f00aa2d2c7128b890282192c3648b8d09452e2e5c482f519b92e2664a84728b7f16fc3258b8b0d4116fe7128c211712124c2df891d171630025c4ce2518421c1c5fa8b0d179604fc5c44c218bfe3084383825d04ea050c49e88b5043e23fa610c49b16a6015c09f83711d9e1892600ce25030a2f2c5fa849b16a6015c09f83711d9e189a5fac7071a6a1c0c586882f0c2204fc19b84d497972f2c5b985cc979736745c5c8ff042a089c49e88b5122604f464a4b8983b617fc14c825d13ea27ac0a18b799eb222d25b8c13708b213522dfc5bf0b5e20ba5b2c40f0d4d2d4609e82990e0a09640d481e100ea039c26c433181420cc22fbc22112e90c0e20680af0bee0b541e2816d06052cee0268c48960302bc09e80cb1cee2a7e0188b63170927561b5897085930dac2b183f305aa25c44ea84d918be0b224b8c13f025a25c251ac38508aa20fa00fc575003d26fe1c189be8f3f1e7c1cb4a098e5230a2362c16308f5030e1668657149a1aec68b851881430afc5df8e97018602844ba86c5146a1572362cba5057d02865df8e9701422cec47940a1849e1b043618f7301161b7c329867d153e0a8c2858b01057e15742b3852f177e1b140ff86ab0cae19f450480a095ef08544524a098cea079c3518227141207ec3c18b710d462db45a888bf171a103c57b89f696a3079c33a8a4d038a175c5a88ca916b12d460c3840f07ea22dc10a82cd1c1a2d425acc7191b81282633a81e7136e22bc2eb8b8d081e07ec4d7871916b102862ae85670a5e19d40f3818711f224242eb8a09114207ec05e878316da293435180a107ea05746f78900953f0afc5df86c10d863dcc580808b0cae19f40a28b6516f223e2050c04b16e61a8c4848a09114202f41fa8901153e02844774b7980962dcc35189091412228477380bd07ea2a7a5b2c2bf177e1b043618f73160219f45b2822700962dcc3518b719146103c5c68dfa96cb) (q (ReplayFast.packedGroup 6 0x79c34b8227115e297452a8f631359178e2f180a299530b7c45b48d991b211947c448d99a3a11a446c4c9b881a04f45cd8c9a8afb138c2be4c8b8aa232021cbc4831b910ba6095801c857702bc328820b1a5230040188b6280c312045458b6d1ab210d437b86410c7e0e5c1d7405f888e349a008c3530e9a1d943d182d316820ba4030801100be241c55182ba98b32054033851e989f13940b08e48896b043425a829904ba2c7234fc3f50d3d30de74387e29167139c4594c1f911e15fc2924c1d888619b43694c0797e212dc3188e1096171afc40b8b0b1e9e2822585c3530e521f9440b84b71b8a301a430c16510c1281e188831b140e094423846fd8d220b345b68a4d16162f32043c2750f8a1bf460784a3063615846c38ad90412021c05c4c0f84ea01540838a4f949e34a25ffc7091ac61c123e8c7d11bed2fa607e829896a3356c25149078b3230a243acfcf01451e3623b80530c9a192c71288750f1a241a362c4e30d89076e0ed80a2969311ac5ff4b118482028a579c04d02522c42573c59d0493092405147a58f4a0d9a29fc9dd0a7d2b3638c8d5895270c6c2524a778e221ab41ee84430a0529d61ee844305620e4c3e38a4919c529960fe8ee6946b2bfc47389eb1ec627e250dc6751ec5093612680a28357307c0bf81ab0a4d27562ce87e292cf0fd46d4492d8cf60d8a442c64f11091f8e12780a28f3f35dc50945e38482093c4b342bb85361e7c15d447f9c8a240221ac47d1ba907ae39c87e2834310d41c8419f8346067a024c4dd085e30dc28981a11496178c024881108fe1d3209ac6b9046e07ac5fa4127824e04d2495cbe906e50a46277816b101e0a42494c83d106629e45678e40924f07245a4414b829609444ba49238fd6280a0a5c2510295247e23c8cf6885b10b408184a2923b0b042af8a0a9233256426984d9093632c248bc46113aa32a248ac3ff146908f62f4858b047a1c12488ca5714e923b627581f50cbd232609c81df00ed214630388510c09228e1598a3c8a2f028428b486f85ea21ae5cd8c3e82770de4206804f14ca04ea07cc0f900ad12b61c183ed09590c9e193832305d5214603481d08f5307c475d47319696256426a46af8dfa126c5a9862487d70fac6f0433f82d613bc2b1833e8d2b11e4240846107fe0dac26745d388fa1adc686881500ce03ac3b440a390a2028a28bc67d189d12b616a85f3095a29da25ec4ed181d12b608384a48147028c11388ec86c71004351434f84ea32544898b5309363a9a08fc6af0ba63582051cdb3069e24a405186771b72247445188ed0d461a845c683c90822247c48c8379023e014c025892712463c541a9867106c63a5c38c8481122a379c222825111910d8e6dc891d114624a447680a3069e047c02589230ce219dc35184111e2a1a845c6891f06f214bc1e4836307221f1c52484f70c8a3d8c6d3411b82362eba1b1c0a3125a24a433b88ed0866360c57a411f8cee2e3448f83790d46104448c86a10a5e0f2450d82cd06c624b455d811f16e6248c78a867109ba31dc5e684790e0617446f18513095a365a08fc927023e2f3423c8edd1b15047e1a982cd122e21ac3e98b6d0ede1dc43f28cfb1df2235c12d82ad08f6145c48a8729096e12f408f8acc8a2f09443b988c886c7246448f82cd1bf618e45b98c7712450d3e4518929081e36a4051cdb9123a228c4768929125619b41b185ff0146103c28b89230a9216641a789150d2a1a9c2b28f1509f61fdc424873119a224b2398c929081e1a8c32586a711da0854488827515be2d4428e83ba8d2b145c49184dd06c624ac2cc88a311da152449480a3081e17fc6dc891d0cda21ac14486a70ae208544888b01123e286c1bc835d0fe61fdc5268a8b10361a5449686ad0e1e175c65a8c8a8d2b103c351864b04ea1cc45a84517914624a4051840f1ca10d3e11088ec814736e448e8929069e248c28b856b12320f741b183530aba14bc33c892b08861c842ff866d114623b448b886b171a247c6fd8a1b06f20b344968bf108f2120c34a82890f8a24440b28a9305660ab405187a90f821f9440b8ef916fe12fc6cc876890c30b341ee84430cda171415982ad01463cda3e2c2750e0e1c2432b86c70f8a158234acd8b11d9145e494834f14de248a1a7c92b06c636e448e88a31252008c48c8411069e0d8c4958db9123a110c476892b0b320c843fb8f8c86c736e448e892b114624a44938dcf0792103c1fe84110886247c48c837906c624445b989230a2e312c0294517881e110c33683fd123e0de41e4841116e63c541c887c11246246477e86a10c9a19440c38c4b15e62b9c49643639252228c6e7841107fa247c4958db9123a103c2218efd0792249c33688ed03fa21845b9886e81471a545b68a4d0dba307428b80a306c52a4e2a182cd02ca1a541bc83910f821f1c5b68a4d0dba1dbc60e851701460b9417384e509c60d340148a3c90df0de448c89231e2a365c62c48619b72247448f8379088619b44948053152621bc78a892d07221ab438884810f82218432684769b9f249c6dc891d114623b44948dcf0cf2248c6e982151221374e762891f0d4e37340298bad1231373e35189289b83116c3618385058d2d6e22d8b5a9b73228c52a89289b67244410a88ec9b630de41e5848110c1360e3718d831b4f23241288d8a9b07) (ReplayFast.packedGroup 6 0xcb41ba4241969625fc3ac8a1d0482283433c89c11b861f044db8b6d00962e344fb8bcd08f212043e28a20848325fc2788759143a19d450b87cb14f22c9c39b8fb1048227dc05182450796287c6168b388eb3287433a80dd081e1a9c2978b4b0d4636a448489d90cf2287c3e587c7141a114453c8a490eb207ec4db8645194d2d2e76d894693b3242450e89c1141a03744ec8a1f08a2285c20786a30d4e19443278759136e15c40df8a0113ed1d6650e840f0d4e0e3c580856513ee13741bc8a8f14421ab453f8759163f028c0f38fce951f103c35385650d46194409e82750f8a3254104849b034a326a50bc187172e2dfc4db89f705761dd24ecc6771b521dd42078b97136d270650e867912b622fc5c689f716fe34b24c9ca790cea33d24adc2271211204611388be8bcb270474440638c0a1d343b2881100c6380c2f248df87aa0f9c1ef83c9030e08941148c4511e63144357c8ff120223e40578a851ad239dc694460f92023ec4478460d86d615a431445a785ea0a622cbc24512b5131e4ac8e251696131c35743298e4e2d3a193c2d5111d0a7e1a98ef9039a0c9c306424f8e320d4c2ce88f7151e205c41188210baa176c3c78a8b0efe1fb459e89a50e81000607a8c451182000433b829f08ee22fc6d486a10b2e231438c8565115e0d4c46f88bb0a5e0f2414488a110be22ac4ea85a7116a052c552889f116e09145fe8481114e1ae454785d50bb6093c05181c511ee205c411881910421e3c545877f159e1fb459e89a506521d022d3cc3701e9165e35f8edd04ea2b7c28e8209041e07cc1dc8cf0853f3d2445440019326311446086771e9222a4350856d115e2dcc45d80f500022a9445a860f0ff629641288b97113d000662288c11e9222a44c9824f014603d433b8da90d42276450b88c516e622ec26e856d115e14bc1e488a110be22dc12282cd0902229c35c867303ce19244048161056a00042cb85dd199d0006000829e856b0d342d3400180020ad2324c649075d276635f8edd15be28546078cc91f2d264e4508c45118219dc35186a1132622ec050856b13b2328a525c1b302e1290e1668d750e0e174423c87ff0c86238a4ecc8af117e228407a8245049e229c05181c513b22a9445b8edf118a280e0438ade93b322bc45088b5082619d450a8b27118a1e242eb87af16b1264e45f8f491152091412788a71d6a028a4b8c1c51b7923de2ce88f68edb14e439384810d7239f23a0c3530e82292c3b2876d1bee38dc09049298922134a3d3c4931db9121e2a88669030e1c54243473f92521a6a07ac0f5140516f624b8edc845f13742de40f581c219dc6d4833d07ea100445788b7116a1e9c45d80a1048a229c33a80f50dce10cc591875e81eb1e9c45d8245114e079c6d48401116a19d40c38251113e093c05183f5116e0cf445783c9045e22fc2c685c10b621cfc20c88a10ef607ec01e803b0f0628e407a48258f062c9a07acb6d0f1e0de442f88ab009614ec1668bcd0afa0ecc07a8d39026a1bac13084df11491e9e3f18da908020fd445b833d115e08bc45f8adb11691bd610a88a0845f049c4628e97115208bc34f88af0cee091445381e70d7211dc6d483c907ea100445b88b516e6209445d46a995ee228234fc33d1a5d13261b5856312e108be09388c51d2e22a4117824f057e094437a422f924608bc58f8461116a049c4628e97115219dc12288a7099219d459387891492183e3508b730ada22ec67188ae8993014c458422f899231146d488c0824f08bc0938b1f0b5a17a45b386211a06130c26481a700ae1c24354827905021e9a093c6bf1a3222ec30785bb0b5a1cfc2498c3b09ba163411786e31326133c09388c1067a1a7c20088af116e22d429a85bd9702087637e87f2824f183c2dd85ad0e7e124c4c98731115227c435f85bd043a229438187070bde049c52149938b7616b439f84930d7e264a3d3c8c1114a0874454460f95ea19dc491422f924608bc35f867715ea16ec2d6860f0e7e124c381422f88c22c7c45a89b1116e08bc45783cd188a23042b380531a6a22ec3d382cd08f219c41588f30845f2c7c2f485ad06d615b431288c1045e27644544b1f88ae2c7a16bc6630e3e0b5c640432b85c216dc1954b1f88ca1cfa3f4c2ab16b51b1628c86c50a2516e62dc80a2833718340cd86048def0dbc018830485d30dac17445bf8b7e1a6a1cbc53d0bae0d4c1ac83510e322db45268a8b086a138c67b86f70de2058c31e863f0d6a2c7c289874d072e3602271c53d0bae0d4c1ac8351090212143f484e31496047446b48d3937227e452e82d5057602bc73b80a91742294c5bd432785a6234c3d1802d064e1d326edc591037a3c9a6eac4651162115c3f048d988b223626e9c36b081a25c46c584210039373e73580569b930afc43d8f35066137160ef86229b7305044f44db39426369e74b897a9b2f0de4356871109020f2c65b4d8b86d624e24e4c4ef0cb227245924d8788ae119449a4d8392e218a426a849516a5024e04080929aef0e1441f425384a6028a6b1c9e90aaa26b20a9c1530145356e4578555117d349e006800b0549347618789eb0d0224742e58153198d14fe36484930a7d239e7ce88e6848f091c0514caf89ba32bc6734d0d935a110c4dd4cfb838a3d9a658c251048a23540ff8cb10cea26b420485c29963)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34241288f6311a9084e66b8a12800f17fc003869d04261284218821d11f22dcc26283e11f2a0d9476288ee898f27ec1fe89ce898b17fc0038df10d3912861b28a550bfe001c733869c87c310c41f08476889f000445244319a5e10441b2c00701c10c862a18dc6850b05440b8421d800e17fc110869c800f0c8435f800705121ba434b85ff0862087431f844f094226ea10ec3210d921b1c3258007098a0a1449b86a106ca09d4351891309960872262c33d162d10c60038a670642192c7d143218512131419081df16a6185c58687070936041c6a784311b9a36745d0844f8dd21a5c2ff863f129510c600384c50642185c0ef8b0d16a61c1c0838d4f14d10c86003832111f20c846e684a119f90d3e10b88ee86430d3c7128431094215b4262855b05121ba434b85ff16e63e8c5ca875706de18a42c683210fe62934313863f1f4d10c62b6833d123214fc610434f800e0d3c218844f126e131c10f88ae898f13140038a630db5113e13a86db149d10c65b984c50ab638940038431089e24da1a7c0071c4a25641a78937000e299a262c705161a09e45a984c7000e23e43828b0d04f22d4c26284c78ada337a262cadf000e08be10a8936843b1cc437f84c50531001e0038b730f1a1d5c0ef8b53161a241410e8707181e3b8210ecb730eae241432586a112263b82003c2dd045e385457484c7000e29540a08bad127e09d410e86da800f18ec26382dd045e38540038ae909ba153c45b88a5149e24b459881408c7708bc1138006898f08bc10a8006845f0b741448aa50f1a050426e82d9145a2e8c5ff822e889f28544a9422f8dd21a5c2ff88ef044e22945c6864f1f4e18fc548400785ba38544808ae9000e23bc11788a1149e24b41a78141098e0de42c68bec845f001c4778275045e08764898b5c800f0b7470a8ae9145a137448082cd0ce6079453288a114aa08bc0a081df06f20f34586800719c61aac10e422f920219cc16e8e1515d228b452a86db02820f3411786a3081e18ec48686bf04a21bf422288c6845f0f3416e8a2d0c9619dc37e822f121a11442d2824d118d10c63ab86970bfe10c46e68a55089e1b6c5c683fd02820b64516826f0c9e19dc39b8a91139e0854359844311f20ac41ee8e4d049a0344463443183fa10c40a087570f1a13741fc8a2d14ce2ffe0f28fc887f30fe4697478d80a61e343534b89844e22ea3abce610db609d477146db8b4e1cd402a8e250bde192c5c68bfe8c7717fc34b86e9051218fc10a85ff0d2e1ba4144863f0c76373465e463b8c762dcc482463b91f223d44808697161a18ec13b825d0bfe1ba4144863f09e2299445086db028616945c480488c772ba431d8e148db719bc52a844f05ea050414c844304de1cdc35986db10921d5c10a837912012e2639287210e3e32fc5ad8711171218fa5e7c2170c7d2e265c48ba1842a32f25c4c24d14aa396404b475783ca061c3ab821509ba241231fccbf16e618fc5d082751746233452785ef16ba0bd45c44ba3979e014c13a8a151a52083c4a986571b0928565d185ef14292e8e7908adf07722e8a50ac275186e28543518651181130de32b8c0996be08225e7c2751ef21a82527c4a104ea38544668ae90bde1f544a98c090172325460789131d4d254e13a8a4e8fab00240f987d4894309d46e6856d1f4634bc6a78ea70ca2192c4a9878d181e082471284a09743243c5098b8f1b9a2f025c7c66f137a153c5d0847700a619ec35381410792110c11388c51d8a2d744fe826912d21acc0f38e4d1ec62e3a5d0c9bd044e231452a8ec5028227f47d68daa971f0934475463f96e6250c4a68cbf0c7e2e3c6dc463f91de110c77288a51b9a113c49b853719c60f7462587fb0c7e29647268b971d792e3e4778a551703089c4524b5b8e221c94390871f197e28845c08db9171e251c5d0867900961a8c3e28bcf16b60ee450a86571a512f3e65f804b181e09040c088e5119a128c098831b132a32525d0ccbf1b72110c4848a0d1742256c45f824111ca093453f86b31d212e8665f8db9121220445068cbf08862424120895d11ca26dc781824d04860f747da8e4c971f1c8476d4b818e421c4451087250e3e32fc33d8a55117e2a945ad8e8504ea1a84466851d041e082432b81f319e21c1a466c275119a359a5adc5cf010f1f140438c0f1acd0e961d28df48d2734043e08d2480931a4402446278ada0dbc31d86930c4d2d3e74c88c28ea719ac27b46fd86f2137415886fd1e55001e34887530c92200423c80070a252d060b28bce966319c41588b8e83571a8c207818e830b06140d54b23830a3f023cfc1851a1d07560c2879e814707540514881830a220250bc1851ee5022e0c2808a800b001405149899312028a4ecc1851f55055e0c281568b9b06142e649c1830a3dba3c0cdf301451d660c28d788b97061468945c98f02028a2d7cb310145074e0e980a2808b06140224595830a172a29ac1850b91010e0c2804283c306140f0417f830a05fa0adc18502b5060e0c2818284b3061412c43b38b5e028a0cac195014507660ec80a286470fdc26941ed836a1582024c2cd07960de4221866d056214d41c887c10f8e2cdc5b68a4d0ede29244248bcd16820b945c0859506460122068c67508a22c8c1c9407b83da03441c0807b0fae0eca1bac2b109ba308a196c01d09a6) (ReplayFast.packedGroup 6 0x2b14219889f048604dc68b879e8057059c06881050bfe063c34e800716e622ec5528db900920fd4353805319c61ff453c80151e3600ac0fd404981a204142ff818f0d3a001c5b988bb154a36e400a81e90d5a3ab40b34007820a034445581e902ce0b7400a85ff116e05043888007071e104c353856700a6012445d400782ce041406888b702820f4c0f48481002a1c44450800717fa1ab436885ff031e1a7445a867b08ee0b342a18b73117619ac26e8e3d03b6093444f8b4f0f761a244218c07151612d20a0c0d1020a050449688b48283034408288a1116e00540f486ad02ce0f340a0821b16e622ea10dc3cd16820a2c4524141820a03440b380150bfe063c34e8697009622ec158854f0282086c588826b113d05060b382b1002a041406881e90d5a17fc0c7869d0d2e169462384fb113e1ff41218a791d3503460f480150bfe063c34e80d1074205045528227056a2f6448042b5856a089c46342b58bfe063c34e836502ce00540f482b509ba03443888d4704990e861b28015056a034453a816686cb005415a866b03d2034438881670bfe063c34e84770cf636e42218d5081a317fc0c7869d01a224b40a040d1802a059c15a80d104c31694158866d04c2271432386431efa20d2130c5a50f961f1c53c8a491eb620d2068c167056a0ac42ff818f0d3a098435383f507ca005434b821b16221cdc41480d111b90ad65b98e5e84c3159c72f80530a5e059c1f280150bfe063c34e86970562089c130821b1622231c135c0d10e6d098626e82b10b4a2b843238bec82cf00542ff818f020a001c34b81670d3e09845e788c484c300540b38d2f080a1a7c1fc8261044e2a62130c5ff031e1a7469784051b721a7c1fc8015020a32a211dc217115d059e0828abe805717fc0c7869d0d2e2c7a00ac02b002a1a7c0b389bb104e137433b8007137a17fc0c7869d0d2e1a8c49683f51b7226bc122867106f21cdc65a882482cf04140b3821d9ade230a0b3cda9005600542ff818f0d3a041420083f51b7208740b38d7101ea209c4808dbf11dd059e10e890d043a17fc0c7869d002a10046dc83f5079200ac0038697104e091448789010e6e1ae4145402b96e6059c4824015802a2dcc48280150055059e0828b88805704145b98b88802b07a42ff818f0d3a0874130826b02820d944b185ff031e1a740a08aa5120219ec23b869711f228b410b824502961cdc46383d7059a12043e486b910ce23d434584dd0fc619cc0f382b50c920054593838106fe1e0c3c58a7910121e3c5b687b107d2059c1da802b0bba08ec3b24365843a2432135c21d121a087441384dd0bfe063c34e826b1b3a14bc47c82b119c6308c3fd81ff14b2090c1f0426b8cee3e8a130c21d020a228210ec105044e230c0008af6843717fc0c7824d0d3907a608280071739063e0038105031d050e2dc86f90a1504165b98dcd020a07f4771869704d61cdc10e821b03d2041400385ff1f6e3f541d0824d028626f44758f5706c9050e1308711028611244248b37042a23e41f0cb97118d0e862ff85a50d660e8413087110286085422188f907ba140a1d0c007137a243c1b282b107ba153c2218d4a84d7087410d81e9020a17fc1218b1104d636e40fe8ee3042a23e448688c707ba0a1e2d28b3884d7086c588821d020a19ec54d84770a5e07947db81fb0f12292413584dd09ea16947ea421d94aa041410e826b842a241210ec5ff043636e433b8b8d104e041410a853e8437041400385ff043507a608280070bfe07a410dc69d1d2e086c48741e9881e04140fe8007027a1a9c02984310e6a29540f4837118ce007426c8243048a108451d84750a1a31d20f4c40f0d4e10c439a825d00a614bc08281fd04d63b8c34b873703d217fc0a184dd042a3f2447c41058bfe08742078dcd07421a9c297805308621cd412e8143094208742078dcd074204f435384310e6a04141f08053000e1a5c0278371003a1364219842109522e347628fa7128624dc47782870d5a137431a8b1089432d8c1358943126e24bc55b4105809a041401a4431827a2d4c30e8af300390f8610e840f0d4e131402943a19b9a001c2ff869d1b663a5c21889bd09420f845d68052843b08741d0800700a60f866f586a68743087402980070d2e37341b286a708ee209c1fe8efd0c9a061c29285d109962d7412e82690e6e0f8410983a1121e2e3c51343e18d2e08741b2847700a61a9c1fe84cb16ba09a439b88270bfe0f8426343a18d72001c24082131a120b7c37d83a106262152265c0070d2e253479f8fa6843b087426588ef1b9a3b141b289050a7f3e5447c44cb843a001c2ff869d1d2e243a10ec5ff043a07fc2628e970d3a09142ff84c51d2e1a741b2821d03fe2c446e684cb04d214fa265c4cb128514fe5888dcd03de1d1c58489cd0156029c5a985a70532013c0d980c50d46192c07f830f0b9a34aa265c93714ee252a262c0071b9a10c46ec84a0843b0874250c0070bfe0d9434e8e9706eb29544f7436594aa050210ec5ff043a150c1b283e1098e19dc5c6837513e510c6003894d1d8a27f21f0c21d0d2e17fc35983e10e4a1c4431f43e187c23b146a9894287c3354c4f94365800e0b346f6863906ca31dc1094365859a17fc64e84810c721a743b98c771de1087633a81e71b9a001c2ff89bd126e3274762869d135e)) (q (ReplayFast.packedGroup 6 0xabe5b586a2849f26ec76f89fa8283093c2048141056a1a8a127c141056a1dd40a082b500563a5c4ba8b8d13c2061c00389ed07ca02ec4d68d6308020e743518af10792103c24087e3000e27a438c89e50d2e3a5c4ba898b10fe052c5698087048a0abc39b86b9049d10060038a3287cb23fc2048da90282243215ac6770cf627b20a0c2b5081223fc01586971d2e0ad42048975081e001c20889ad13d20ff462d8edf073a27940038b5b00561ab434b84d7020a0f940a0873687f33a5c47942b594aa23fc33786a70a5e00ac1fc870f0d5a001c52a8401080a17c44f28b550569104e26c8e070039101635380071ca215c2200c02b0aca15ac6da89e487f3001c7e943e590961ebc0e58b1087c316641ebc66b0e790e861a6876480572f940154375849a021a150c59904d5092e22b89288487090c04341e98122021a0eac24b010d06ae231808682ef14c42cc8c708057243c4a681771e32075401580070356289c788824d010e24b44f7845103d219bc0038a210d461a9c33c852f1426166439e41e9881e2f020d5c1d5005619dc3f181ab1309075601581d5000e2d6c5108a270e521f8c4c241d5944a089438f81e9130900ae150808703aa0dd4512871f00550dd6110898503aa0a84043800716b63dd20eacbc10542021c5d982a1044226140ea836584a2021a0eac2210542021c0ea8365137a288463e840f16ca1a8c328864f0cf2284c2b88a0118f107565138675130a061c2068243160225a44fe81e70d660de41ba8a2118fa2d942b28dc303aa35cc5094375800e31540208a2485430a845108365800e3c62150c221130a089c46285ff05420d94659867714aa2e344f789fd0cea30cc7b1436592823c62150c5ff144e31f42d08b5b14aa103c5b289ef0d4614bc33c826b142505de1108f1905422f04043898502ee0932076ce01097e03b43b44177930a04c45c18a27000e28842d081c506ca1934325867b0cf227bc50985c70a922ddc40c897111ee17441a58375081e1364219846708b21b643ed884f0b161dfc0bb4375800e288450985490b4219bc221873c86cb2e0c1b28a26839707142d081ca86cb001c51086a30d4229543ba840f0a5e27bc4de8443063f0d4c47d42a1845228941508a270cee08844c282451b5207fc0f38227118a103c2048b8d13de286c4fe42a1845228941508a130cf20c7c225845106c627ba18fc31f044208a451280071442168433789851622304c0ff431f845228941508a130cf219bc36c8849166e089c4628dc3137a0c7c4f7875f171a27f218fc22714aa2312150c007144215242cc8227118a0dd4135c66f08a21cf210fc3d3135507a63f18a2683bb07140ee41cd84a6021a09bc137010d072e2aa8c28836b0e0c592418f8d061ab42e885ed16f2097409f41678552149209dc04d0275021e4b6800711ca231c0b388e90cee07a404388eb1d2e1a2c46781b50e32063c46d86a1039623842b886711d821dd446e889f09020de410f88cb100e09140f181ff0d7232ba0e5c16711d219dc35186a1000e239404388eb036a07a42b58aad07fa02f444f41b582ce23a433b8d2d0399021e0b388e91b52021c20781cc810f059c47486bf1b5207a433b88c7000e021c46a84111d82227c11188cf042a280c465408782ce23a46d488c703d21a5c0da88db18ba2a9444f8087045a233a0dac00702ce23a46ce81e905ba15c44638677071e06d44678a07044e227c5c681cb119a0a820e5c16711d236a400388c703d215844ca827703660a640628ad9054106d61c7800711ca0d4c16e816711d236a41e486bf118e07a429e867711a2218c0e587291616088c5b68a4d113e2e3446e8a1917f62f3452184790e0617440da87450d8a2bec2b0831f17961b9a0f4c8c703d2059c47486770d46063c46d88c700962384350852f04d6159446a8227113e2e3420783131032001c472835311d627543f181c50c1208542e888cd11950c5638c8e8684d73a5c467816711d219dc350856511aa012c470818f11b60ac433886a3118e001c4728227113e103c38c8ad30fc5063e4638a55031d059e463818f118e0a8418a826b11c2059c52a88db000e23942cc88c706ca2574547835d16b6110c757436584d623840b3831504ea295446d800711ca23540118d2d16ca1944325857112050c5600388e504d623842cc88c70a9219bc47586ad0e1e0ad60828a7b1c7d09ae33c81cd04d62e3446e428b87860f141c38af3094909ae025826b11d607341d4828a85430854465428b8cf2001c6e18ab11a5909ae0e68dc311aa001c47286791a5a0d4c5ad88c7009614f40c3869710c62e3435188dd079231745fd844306f223ec5f8847902ce2c443e281ff11961acc4304087913e231c00380871ed1086e2c8831483d3088446741cd918e063e113889e82cf233c11088c682831acc0a08d53137a0b7c4d7414189e23c0c7d682a10c6e1914359866b13d221fc4d689e113de2d5426b83530902210c4258bd11c021e3c54587af039a111c21b80f1124104163358599178a1fe44ef40d186360e3425e40538a8e23e2024c4730c4500ae6248a26802b03543b1851e800f04142ff818f0d3a0054368816705ba07a435680d1000e2a945b98db9117601241fa86a70d462284029864f05b213741df8499042a2d4c67188a50fee212401585a50c6a) (ReplayFast.packedGroup 6 0x205425c40138056050400881050e32005c35680230b3230744218061015a004c352864d1b6224042a4826b06e902b60a0802b1d2e37ac4b78977157215943268db080c300ac08287190022005c2cc81410d5a30744218a8b0046110c03083fd0b321ab40c386710d4a19343278961115a23e2030c599088619c40e740138056041438c8011002e16640a086ad183a21243fb88431516008c221867109e21a5c28a82df14ba01840568013039f14bc39e40ad80563a5c10d40138d5a061c34b86a50c9a193c4b0887914d223e47d880130e6d018634b82df0b3219c438c86ad183a21243fb84f10a2a0e3c54c88831d2e25dc2cc8549002609ac0cc40178056041438c81410022061c00389a3002e16740e7890d062a07142a489bb0822159455c864d0c9e02b44fd80610ba226d4292815d059618e43eb87cf0fa61ddc56787af02ea13ec5f788f680c30f2c2408549062a1c643388971102e208403087ed1a0d02b616a85f3111e0efc0568a92839f1c643388c6d1219005e01586971d2e260c0828719028200440c384f1071e084c00b841112aa0f04352837909020f2c328880710562c44018873706021ae41658773196e021c2e887ef1009005e48683ad020a00ac0a080111132268c48689bb06261eac2a482b107ba0d4c17282cb10aa20643f38e971306061c00b824f07fa02bc145401786a60bac01687190d2e3a5c05d8b110e6e005c67f8ce1039d084e01581410022084c08243c193f60e7673b8349953e3002109c90d0d2e3a5c4c1818709e2001c05d8b110e6e084c2b88411042a252c35186510576201c4fd42138a92268c44c8719030e3a5c2b289bb06260f741a982b10f561f9c40c885505d6005c67f8ce1005a073e24085e0820b00ac0a080110d2e3a5c003840f039e04144c186a716221cdc48682130d46194432782af8aca26ec3388b270f1629640df89fb14020eb2109c90d03ce1ae40c3867109e213742b8821512962c044fd83791b422c9a082c1cf020a004420786a702820dd429782a0820b00ac0a080110e1e1ab43388e9709ae213c53c88f31c7e04120e7c0110056084c0a0840f1d2e073c10dcdd111e504ce0998086839f167433884f109ae21243fb85151b6a1ab438781cf0d2e1a9c297856513ce09ac43c80130331084e0088141081e1a5c35382130aca1a8c4dd890d0ca2193c10a8fa714022b6c4fd4213881e1a9c00884f1000e15c4207802b0d2e3a5c4c180110b3a1a9c29785d70d463ba43fb881b0fe629342f2815d027a24340e283490c123e9c1a58b010e8e334c00e84d904b211642544011802237ac20783fd08220f240a0838f00561a5c74b80070176061c1098891136e28344fb8241073a0b3424080870c722db453e87e510ae094450f86ad16b6110c40a80eb0971084e157814100220ff46f5840f0d2e084c10d89f30687091439b81e70cea0b4e7b18364843737ac207802b028210441c780070d2e0e743f185d7038a086c52e8b591326208a10dcedf1961084e15781410cea00441fe840f08220e3c00386970056084c1ce824f0886175c38c83c9060e0b7c425884d14ba263c44187af0fda383c5ac821b0e35084e008840f02820ff410989f2855f0044482840f0056001c484814107fa10441c7840107390a7e520873b16fe27ea008c011053e370c6d9429f8022050434b802b055e081e1038b030aca15ac482852f0d2e19b43878cfb1622093439b8c83010d081e0038dc31419004600380111ca22832008c141071e001c2028011073a36ca008c40500560f9438780110d5a05041c78007027a0e7435386a313661934328864f1dc620ac59d8a01009e38544f98379079a0a7c254831b084217ec26c852d00e601d410380ca853f134c2198bd683330d0c0434165810e091c4a74011802239446d94065842a23ca008c14107ca110c0038b5b0cda00ac35680650c9e19e450689b3030e0d4c1ee843100221b4c700884f08f2120453c89f3078202bc4a181e50cda07ea008c679000e28342c889b307ba061c4cb888b08862d6c33680bb120a1e6418381651096176c008406582820f94221800716b619b41c780bb005601941ce8a0d1366222c4cb8799120a0f740b285db0baa06640c38307109600463d7859f0d5a210c424884d15161eb43f68f3b01d61804008419987ba0d4c221866d0d5a1b4c700884910961214240847d0f5a1ebc643829f1c0905961a98443000e2d6c33686ad02ca3554369416587ba0d4c221800716b619b43568e970b3e16440c38aa9090a120423e8eb90e9a182c3d1876b1032206c41082d314ae1eb43f68ef90f760484551406582820f94221800716b619b4015868b05b20194352852f0332175c231898710f223e414580af126e05941838843109629345458cf70f5e10d424284e30c0a36642cf8dda88c7175c3458443000e2d6c35683dd06a62aa423c83bf06ee318a0ccc2d9005605041f28065000e242414580af1f9901960038437000e2d6c231838f1f5a1a2c221866d0d5a3a5c2eb893b06a63b7c29d85a10b3e1644554898f110612142398aa308ea210c4258a8b0f5e323c30581991d7201940e84475800e2d6c18344738d5a3842231c38f1f5a26dc4d78c1917c510de16f89f6886328344d9835300560b6466c85d713e62114554440191f23b7c48043e58d2e))) (q (q (ReplayFast.packedGroup 6 0xb0e114852f000e2aac511800f10f616d46e482c30aea24ac00f434f8432252a19fc44506c90cc61b78dc48647117404342e59d2e00aa169c2d3010d0a9e0f78f2481530cfc05482a71289030656a85c10b6203020acc71702b10a3e0578a53051d0b2624c805684971a0422f8b68847b05b429341b78cc631aa0c1c0090172222208ec491064502662f68620802f060c0db400f802e0474007809882fb124451f401784a2005a007c01704a205f41fb800f08ae005c6c58007023a2bfc15f824b141e27e44dc89eb037e1f2c11e8c7a849704740078457002e1f8c00382bf0452021c48280f311fd08f6122801682fb001c0078457057e005c3f1811d027a362c12584d3092a2d4c26c837104a205ec02b873504e2021c10c82e5127905ee57f8a0f13f226e44f58cf9037d047600b8007001e115c15f81791b16100c6e040f982f605f451e40958412082c0b680f8801f003c00bc0950056001c00b829a801f001c0078e53023a14bc04a890b06620d3c507854f13720dac48b84c9047a0b24314893516a611946c5812709aa327c07a8107042e082c4a4434f801e04742978007057e19f40aa858908c224d411e82c4866314bc04a86d1000e14dc5558b6b141e0dac3068245057e22745a98737086611845ab81e713d62bfc15581fb0f1629641c9839907920de409689f8801f04742978095000e17fc1f283310a6615042fe83c1001e23fc1b5860d057e19f457f889d048a2d4c2198b5711e20aac0f381fb0f162964564839312020f240964331823a0f942978007069e19f43f181550b120cc411e8a16869f04741a78465080a15342a58c69047a23e2202c52f1baa24141b58556869f04741f280950bfe0d3c0078905024e155c1b584c9047a0b246c584d50fc2327c07a84a9020e085c1058942869f04741f280950a9a152c47c836b099208f41648d8b09aa31a464f80f50952041c2dd812704160d3a1f2c52f000e118415f83c1122e155c47c854b12090f06299854112090e9673b882a823b094408e8086850b08141424347843223ba172c0f312850a0e2d68b87068e249208ec11d01ba16b43608ad50fc6022c04b423d86d6158c458411d800e047449a8465057e0914507873703ce05e409e8d8b15da26e41e48403020a27aa0d6c227121505e6003892282af08d411b81791a6d051e0dc8e1c823b08a408e41278ca2195c373411d800e31a423282bf048a241447881e7024e0f244918d8b0806047447f412788ca2bb409e822b01e9030623084030cfe0c7204ac007028e0254060849b09262d4c729822b01ea04f464a82191985030606081470e62271c72140c18dca02560ab8147018204f4003809513e2049c23281a7926a08a46344127828e030435f80071a321cc46c5849b16a61894314856f0ab503060038127034e03020abc14706e22c3435f8156834f089c09341579c86126c6294147800e30340038d9e812b1afc2f487030d7e16b42f489b1000e126c0d68b670c4a069c02b8071012a13040a388650b160b6c274823c828f126c2f485ad035a1afc0518705028e055a11ec2e50add02562f485ad035a189424d86bf034e2d4c0518b6715aa26c40038d1915ea19342c58705047a055c141825500120a442b78c55012906b624d85ad0d7e130c1b88af500ae19340d64315828e05fa172c3a505f90a76110890883ef089414e41f583ee07d43ec81f503ee07bc10a881285a7037446c429d943e01044f441c18382172c4bf40239212243448288ff004623e214dce9713010a2e4858249800e242210dc2cd0db9084e331871d1fc2154423741d18ba214920e7cb530e6906f63d78c6082d3110c6b5415987aa05a20a0c55b082501b60368042823b23e42a5810481e70e3c0794105856219cc0fd8ae10f16190c52c8b1281e703742788097015b00240ac406189e2056a00bce971815004e114890c80230044278815b0056050400980070d2e3a5c4bf824106e9004e0098061048a05040088013002e250433b843d00c22e3405689af0d2e19c439b81e705a502b6030802b0282004400980ad12820c543f140ad8cee25045c6869706862402030c0130cee310a00bc013128200ac008801302821a5c00b86b50d721adc39b8ae704921c642eb85310d163ba42f28cc115a23c743f98019037607241a88b6d149a2a2c5de829d0f7a1d344cc8aa10f4603cc16783cb1685005e74b801710aa29045678ee900c22dfc0e640618cee2e343f18976802f175c33b8acd002e2e3444140178e32175c34586f1090a10d434b8e970ce2005c2c7859b15ce167439b81e719fe011c03087f30fee2934680881b177a06f45ac811c80c3121438c85d70a621374345867109ee338c14d811d037a26643ff40478fc623ca00bc7190bae1a2c37884850de62b3400b853109ba1a2c3f987f7149a206c5de819f1c1e2cac16783590f49005e3388e1a802700440a0802b1d2e061c0828719002e1ab42cc8c1d108621244258a4d15161fdc3d7801309ba14c42eb8ee906ba10bc6738c8f1656181c242819f06b20742009c02b020a1c6400880170b3205043568c1d109a1fb442487f7166e210c5458b6d0046110c0c38671071e1a5c03080ad002614bc2b289e7008e21e44d78fad1e0213842408f2d01d61cb462c40ad830e3a5c05d83c914ba2634075848116fe) (ReplayFast.packedGroup 6 0x21c368858d0b722ce412c83cd1f6227e209fc6d1137209340aa813f03270f746a641838886342a0aaca0b01162b8c1518e15015e294a09fc13109ce16dc2d58f430152047470a85250a5217b40c98611027e2dc410287c2821307f478940a988b2119c49a408387323c4c114806d073227ac1728981021213c4041865116d605544918187005602a441589f9009a0dbc25582df0585055611484f101062dac3278651021201b41cc89eb05ca2604273802b0a5e28740aa8945105627e4018839d081a0db4284830482ab0e64202409386da0c12041c10905ca08a41cc898100da14bc041815501260c9c50582f705460bcc3f781830bf60c6c2c3821081270e6411480830a5e0424049852f0212139c0aa8c1f073208a4041832705ca26042bf85fb103a060e1388055009e11d40c14155810614bc114810907320c9c172898105ba13c4036802b0bfe1564405879d0f420b440aa82f3103905562738c2513f227ac0d18155084610a414885b514460b7c264836b09a90a4650582a305da203c6c182bf0ba2365c51141a39e86349c505857505220a8a0aac9eb02aa068c32b82f08347139c7bd41558bfe139c0aa8f7a81070e64114852f02120c9c4fc806d13d60b944c084e705ba13c401581f307960b2c04185ff0ab2202c3d081a30716197c0aa82f08347139c6128f43001615d420583310161055631c8a7d10ae1f3c52b86ab02aa288c3368d9708861c4453881a30aee1b4a178c4e7184a0dac00f89350f8610942bc408383e60e64114852f02120c9c4fc806d13d60b944c084e700562874041838b0cbe0554511839d044e1e5c415813d081a00c46ff4083873208a400481090106207c177c9910b65020e1cc8229143a0f2c2978109064e27e403689eb05ca2604273802b0016102c04181550d9a1604511873714160e7415582ef05e225646ff89eb0cda23045398ac68107042427381f30105102e0b685730a4d0f2e0f98399045214bc084832713f201b44f582e51302139c01585250796223c2c38082879714bc27385250ba20b7427885ff184a2bac2ac893510160e2c3e1879d0cbe0b440aa84251446365c376432789ce0b5444b82f3103a0bdc1c48ed90cbe1f0c2c38e95064d0e7622186ad0e3214bc1e584811b621f9442184b70c0630721ccc52f14dd042629e8109000e004440842c3881a104a0a5c36f15c90426114806d0a7a28744f582e5197e14bc0a58405021200ac34582dd05be27e452e839d1e2504261b5813d081a362c00e842115062d4c0968109020e0b6c17d8f131722082a0a5c02b0d16288c007824504a21cdc0f38a351e260bdc1a4892280db08a4172852f05860e644c0806d0a6e14f45078a1d08160b0422e82c10d02118c019814b0285118e34082c116ae013c1e38331029616e222ecd5f05fd052e0a58f431fae1be4491440b873208a40368537141e14bc161853d143a1a041608b5706c224d40a585b91fae1be41f5414b870a1a043f588c10df2118c64c406d873208a467683991e2601b417282290732260409e82c307fe2a1417b882b009a0db4209406d84520e64161802b00da288c0a5840b08ba12b44fc846508ee1a042374477873208a40368a2308ca00ac161840b08ba12b44fc814b08ee11be507846f199911de7a1891c88cb0e64114806d1446052c1618989141e19ac22e8f5505ca260401584ad13f2102c38886ad0a5e119404387bb10862a2c6ac82150ba22524198847385ee20aa232c2e504520e64126898088bb0b0c1728229073226040a5840b08ca14bc015806d08ba11cc23b800913f2288c12680871fba09745da8f1288ef0e64114852f0586052c205845d13f201b45118ccd005511ce507845d13f2288c2398ccc88eb375c415447393f211be2d2866b0e221ab436a88431516356410a85d1101e2522232c385080e1a0427389891aee118e4c884251b21117620382d5137e272444b849f0bda2e6c6e7440b873210161148cec829700ac1cc8229058628742a48a0f0d0214bc16088b305aa27e448e858d00da288c38886ad029616cc337808b168e210c5458acd042a17444a480938fde2072047c149011e024a0a5c38f063634741f5406d87320b0c1c7822905ca14bc33f806d143a152450784e7123a02842058e5519aa052c1c28c990126197a036c39904520b0c601806d042a0bdc4a4406d85ca08a41cc89810586091439b8a0f0ce608544a48b270a5e1f8c128806d0cfe09145a4840509da3354373858d126a136c50786730f12292449184f9080e1fa2202c67f080a197a036c6c10d861b7c3708ba9057a0d846be806d0c5110161c28e531a7a15d45c387ef03090fae3f588c087330b0c2978cee858708a41e082c30732012c1f2c9b90aaa2872161c22907821a04297800715560b0c50583e517220fac0a982a3011a248a1f5c0070116264457181451c2a2df449143e5800e3c4a024c68f00922f0a161c2290782001c7a183850b722aac27382e50bfe32fc16186810a5e101470a84310cbe1b3c21287370b1a1a04015850707ca0faa218c149132100f60c6818b007a3242202c0071e860e142c684e70d0200ac2928611153a0a9c39b82f7070a197c3e184250af20f963888c3487833c0c00389b90a9e283a1ccc5431e1626da161c2c30d0208a429783990aaa291a1ccc6a11439)) (q (ReplayFast.packedGroup 6 0xe440e681d5088216740e0872b129d041615885490cea13dc322810487c3038c479869d0a92110c1f0435d81c623cc34e8431130616640b487f906b910c673188a909e2001c33b86a31b3a10442b840e39cc622a420788f30d3a152421889830b3209ac224835d0ffa29e473786a30ca2192c6da8c2b129e09ec10480e3139a08fa224ce63115223cc34e84311306166420786a70d461594328864f12de2e643fd8a591cde28040df89768863398c4a088a88603293433a8cb5040a0c02216c27b072d109610583b9072d07b61cc81ed072d108e08487f086470c8c3a143558c960a041cb419b865e0e2a031c19b00c5095638c835481bb037412a441d81ba11c204bc0dd012d011606e80448087037402140d981ba036206dc0dd01b5021e23480868827119c043440b88b2021a092c125010d039e0738086825f04bc04341318262021a204c46d010d0396072808687cb1ba425243cb8dd2129a1e3c6e9078d0f0637485fa873b1ba4254402b8e1600aa1ccc70300550e5e383802a87171c14015437d8e1200aa1bdc49b00550dbe2f3802a869317d4015427d84fa00aa13cc279005509de13b802a84ff09fc0154281850200aa19ac49d00550cc62f5802a84df09bc015427584ea00aa197c5ef00550cae2ad802a86531c04015427b84f600aa193c6c900550c86363802a86071b2c01543018c860df2061c69101850bc634684de85df07c45ef42ed8d160e5a174c3d911f9050630a814085cb1a0c2df42d18d161db2162c0310601047e2c8811e8587199462042bf8cda13ca14ec6631b290a4e3318fba85231a0427f421b8d22086a0acc53d19f50276343815880f7027403d428d8aa60ca212cc3d11d91095e3318c3c8183028406042538d220c82128c547120d092e273832a848f103417442058d16313a02fc72100bd07d63938c8a838f001c6e441a186f606820dec55f060501e63568b78800701e400141518cfa16220a6c67f1691048e2068b0082371034656401f85c2007a041c6c10105044e0038f5481af001c7a140d58b5a2e1a068c557078102460038b5a811336e40c940838b622e4a013c12302360a240418223004e00ac7a98257030219e436581ef04f6161458d889b16f613ac476814d16ea022411f40838446009c0158f53037a02440918247113607d47cc827b1d6619e4728840901aa139c0688e650112020a06ac6cb139a08fc06b842d02a2292c385409182362a5434b873701ba071c08d8007037a396c7a98223004e024473380d51b86297a06ac66f089221343f68849166e210c3c784430d66079c1a983dd175e12dc7968113051a08dc20e80d50ec61f745f9848e812302447a941c7800e0a720dec6791a5a3d4a08dc28901c208147338223004e00ac35f8679000e061c1448dc3009608845308d9d1b522e3469689090a5e0f24480872906a60b341bc811b010e094c0e3825117e2092c23c87c7037a1c0a128c3530e52088c013802b0d7e061c2198af50b1a282440b882316da1e6c5e68a43095e2c52125c6750ebd046e2228d3b0235081611082231f8e2282071c0e3010d053e4dc8007136d0526249802a828b230400388be8287037412a86750e6e2c9c3c58a590056031c3688abb0b7a1e9c00789f9143a2b6c3af8a0f16d610cc72a86e6818f037412c4049888a0f7411381c50cea061c0f38b270f061e2c3c4878f151634143f6877d0f5e2cf40ce87b712e607742c98740802300443408049143a14f427380c7070a1b2432f808f82920e3c663808e818f01241f28a1d0a7a1a0448e801109ce0b042978e550b66050c0a285270bce16544ec832f029e0ffc18280c709b1053e02483e50d02287429e891d1caa00440a18145144616343908c350e6e1614789414380920f943408a1d0a7a0bbc48e404982f21a04297804905822d5c00886f90346050c49a86c9070a10c432f40498d0200442978aab09ce2ca42ad8869034638541c1814f126a3d0c42989b11bae01220a7cd2117c2053c1028dca83471a04188888c832717dc47f41558d0224541ff82c106d615a46d28b571a4e223432c824a827f19bc0c386b303ce3402084c497005500560ce8015046d02a6495861e810716143ac884680db0cd417f40118212004411480a91182020c5078549191214dc0368bbb13d60b944c083c10a5e3c4c0c3802b02aa27e4043819306d6003c2068d8b1ba6288c541813f03b5064e16f8f6313b6288a0aac3490cba251209fc6d104b209a47d88b0913f202ac16f81ce8213004411480a91182020c5078549191214dc03689eb05ca26041e082dd005609445118187042a252446982df01ce3152054c0bb1246004604180070022089c45d8549117d020e04180a9000e00441138d5a815308a409f84f116d6194433081091292020c555806d07ca0b944c0802b0a5e0554114813f005613c45b5806d13d6020c4dc8193045204fc04183e51e8616ac2788b6b155604244a4806d13d60b944c089b90a5e089c46081a3027a02a408e8e1505e63e720aac18713d60554491424d96c60a4c1b8862882ab1ab4415813903be340c14c86290ba2097413483710e6e1c447108448827f08a404183e5155601b4297813f144602842c482c4827f08a4084894901062aac273806d13d60f941728981137200ac2978923027e068c0aa87808347) (q (ReplayFast.packedGroup 6 0x2d8c1b8801d0842039c59a839f080604f413a8b6304e60dc400e839d02461e1c5cf8b7d011a0b640b582a480871a0c38686ad053900de613802f800e242c017803384422602017c007121605e410a813d000e003c511858d08662524017827516c61ab41b88033003a0f2420183f713d63b444fc4033801e00bc13484210226031c073402f827a003c0038a23066e10cc39a81cf03b6077c30d80ab005e10841bd80d70d5a283c53f8472805f0074085840301ca109c59a401784ea0e5a006c653064e0c8469385248017002c1958bbf071609e45a9827700ae09d41cc800f052a00342518017000e17fc0d385ad050618941db83bd00e6032c62880f2802f16ec1b48624801b00340058bbf06560e2c14a83650fc609e45a9827700ae0754054839904ea001c187842108520cd470a8017001201140b7852d0c9a1b9c30c8077006e0234628817a802f0c3c5df800f000e025c1638c4d082e18640648045119100360058bbf06560e2c13c8b5304ee015c0ea827504de0e643108e810b5a1b8c0178429066a3854295806b02dd002e0e38563048a1f8c00689d7002e010c2b1880f0066349c0058166806713b40c280d4802f00343f18245038e0c6c0198b5303aa015c00b8043800e281200bc16d101e09c400b4033800e00cc50280ab010900ce026800700662d8c5024033801a071c2b18007006628146f485248067001c5028dd7000e082c502400d801a00cc30881c706c215d464983650fc6010c0568096808719fc37386c300160c742038ef2806715d40068365038e158c00780430b761b7c371861300ca01bc03e806d07da0e8c77982ff001601fc019804d079501b603283650aea010c2dd86df0dc601bc6938521070a01b203ec31d070a3bcc03f807d036a0f2c0808be880df019402186130dc61b7c2dd85ed0aea00341b287e3038e101c17a8045063a21041c2805702020a62036c65f01023bca032c0070086184c36f85bb0bda15d40068c93048a071c2b1800f0da2069c032809900da02d438b80bf00de2a0417f40b5800e17fc079406d809a0bd45cd806d00ed0266003800f038e0d9400682cb05aa02644f58cbb13f102666498284810b0c4c502406580ae01942918a0519a60c4a032ce6d00ca0bd45158a0480cb015c20a8387093e02d404240438bda15d40068c9306ca1f8c12281c70ac6003c36880070296049c3148057052e010c04c80651cda05fc20a80bf178e1c5c2d1417f9056281204cc1c70ac600340a585ed00ae049c0038065013103ce48582270289026650280b105e60c32032c523043d010e33f86e70caa1b0c15e83a71e3e0bfc69380430671003612281c70ac6003c00386e501e6300c235845b00ca026400688b10c3e1f846c78cd5101a174463486650d721c5c34a83d50a9a0b9204cc1d7013100361a5800f038e03cc22d806508d6158c21987e3048a001c006817f01aa363c66a880d1a4e002c35c86830e2e1a541ea82a903a22aa2006c1c701e6116c2358007001a15d440782ab18a22522155c007043218aa079c1c70ac61b940a58365048a003c00380f3068221ec20e82ab071a0e4411588b5156a2e444154391801e001c0e3824506ca03cc1a0841d10f60aac1c68aff0ac61b940a5822b07361f2c53c81fb164e078c497882b114d0e3657f843313d61cdc0f38b2714361e2c4fc8a5905aa38243df40f386ca071c2b1800f01e60b541c683fb02f10e363df8c5f083903ce1b287e3000e0e344fc80f313c10e361b28245001e001c14289eb06bb1cdc191c1e714350c4e3f58000850b27d41b287e301e708a40798904843f3b5450240b5816a25920e1c3df07aa2782035c4ef18dd01960da8065137d00b601681c300d5071e054815b0fc505460b6817e8153003c05081c70b6a0b840a88575015107b65938e3a83ab158c66f41c18ac614420d0c2e11fae02a20b9c04b18210596225831e82230c0c13d838a813f027c088402b860609ec01541118222120c3e841078ba211e41cc41059f8e0382071c3c300cb041c1f2404b9f96038c4bd804b020a25ba025c69d11e6012c29e80e312f619e40c3896b10e60384696818106a625dc10f8a4114ae2dfc03289830122110c0b98c8d02c90196071897b00ca13a432986791b3a13f43738409064505ce048844311f50196071897b0cf2075418981a112de012c071897b11e6061c34e896b10e603840c08977043e29045bf81cd01c625ec0328931034203840c0897710e625ac34e818711e6012c4b7821f14822dfc3bc82cd1dbe0de41a983dd071e0c4c050853d0cf2001c0e081ed08f22f345f387d3055a0acc3b787711c063be40b985190ba20e2c13d8281129e128c66484190dce163439541ed81420e5c0f6827f06360a14443838d165d087e1ee87cf0f562f3410f82ad05d50c4e4798e7101c625ec33c81d51306012c0d0896f0d3a23cc071897b01220c4c0c080e086270d4c1ee8983088614f433a818712d621cc4bb83791dbe0b345f885c508f20ab41758a570dae3234355842d129d0bae166853d10021eac12d88d71e19075669680e08343038c4bd81059b860382025c0e3009625ea071c8f30cea1a74003896b0a92398c45480e306ba0f844c18677087a25bc158831307ba0d4c3d582eb005200b408287fd0ff61dfc52c8b9703421a8c1fe897706f2) (ReplayFast.packedGroup 6 0x2144a4406b803a01ac0bf890d035e06fe1138206835f038469686510c963f544a58275041605ac0808209014e270407f80c682ff01ac00e80e102de05fc0d7822711fe23bc143826f07a224020d7c01d00d605fc0b785a5000e038414481af04d609844be805312ba22820d7c007116a24f46968b6504ea194432582090716082c0b580c70a3a06bc5d8417f842e05bc2d2821511fe2284135852f16c901ae578801d01c205bc03589ed1faa252c13a826f13f6178c593878b14b206fc4dd833d0d461944325825f1ade082408085c9118606cc2d3406b800e03840b7817f00d6089c00382890436098612382410289091e2a482a0843722d449e813d1a5a021412f85c882ff001c070821500d723fc41b806a82cf0c0c0bf406b88a22c4452d8736803b007403581e9124501ae496801d80d60a0c10d8a231292248c070827513d6242c09b808502ce007420682f70416082405580a7034a2d4c5da805706160b6c162416781c2090c39b827502de16940c389b901a20ac415e84fb143a1fcc0b38073149a091a10dc28301c205bc003821b058e243447f890904c223e4121833d0e6e1a9c75a89e6858f089c10dc06b050603840b782cb05aa086c163833d0d4e090c2b28eb50e6d086e00380e1116a086c49e42d5800e0384103821b12950b2e00380e1028a086c4a342c7800e03840b782430e6e0af445789370437103c696864b04350af617c899a80d701ac31541c186560702035c21705063f5403586f502de16940038af101c2257412184dd12fa1cdc17c84f480d705bc00386f500d62d942b88cc5000e0854484890115b6279a141c37501c10076084813707e6277400e84d300ca0d7c205839705030c8449a427d8b920dec269412b977e0e5c1c5837b025509de2a28599006d097e1bd835483230a040c840e184420384528890a81c30384496819281c3088447982231142038412f89411219097e11188a1081e05bc00388370d4e14bc13542478ba233ac195412b881a0cc41b7812b00ae361c655423f82de19c4068814f05621c4c3a9412f8606044413d812f047d04ce02a824681c308844798225121624b4739819301c204cc0738225121609244a0890d0e4634b4325840f02de1364269837b02120524480825f11f20d7c1b68d7f00db015c1a4806c844308a40e8421f881a3292103c0f51185074611081c780962602029c16f01a2014c484419b860609f40cd416f920a0a0c0e8816f1422081c13b8bdb109e29e40e389051f6e001c506821f1366089c45d895d02b22c44593895e843f07440b78a11040e09dc482844b043e089c45d8a5513ca0f7468541d58ac6075474080e484ef241413b8282857704343194277838e2414103818704ee3b8c5c482ab84ea001c4ae87750ca2192c15d820b0412040400b80ab03662d4213bc9051712081c10f8007141a2414068816f1422074422589b306a623ec0e38a55162227944af83dd1699081e4828283057a0aac13b816f142224b44f2820717110af66d38276855724145c48905050605bc50881d104ee3b8c4d986ad000e295420786a3141a279435386510c9e1c3c7188571140227ca154c27b07750a963e08dad018711e400b837d0ba2030a14ac331025509de4828277050708a45074279839e031c0558b0884ef071c7718275051224140e8816f044e22ec559840f0d462d9404286510c960824105816b020202ac053851d0b9203644e6823f018d09be08489a90c96005a0e0c36b0ac60704017897880d7001c5c68b650c96193c2b8806b0a36108a123c37b048d0746771816f142207447db8905044208a4113897b141e22ec0038a55141a30b44f281c504de087c0b4884b0f5e072c4d9895d0822056429e86070d461744325810084df07444828229141e001c50681c5044225ec11388bb14aa27940b78a11185a04c47718fb7081e34b435386510c96193c297821b0d5a1c3c0ac820717a2280459d834b09b20074205839c843704c40428101110206a402b807501ce13620a0c1ef04f60504104809b02ba086a0e8cdf103a1087e0b78a110e3e024450741d186ea25ea0b7c16f038f37c44bd407b87b60b340c3807b06f21e0c3c58a39196a29642be84e508362b1c19288a2836b09bc1c5416f920a2e24482822902dd06c630481a78ba204020b7c6d1141e2dac5c68a551a5a27cc4f2816f06c9047622b813d02390616032839682ff09bc1cb417b8d862a5a0b7c2450646257a0b5c149002d01fe03f84d882cf0df41bd81ce828309ec105412f9382082204ac12f00ae09fc04a4113827a0072081c71707aa2dba080c275071503961958065001b003405640d582120e5a064c1df053102fe52a89ec816b02b41c5829906620782056c32b071502a6749882a81330a6432b81390129021613a8298810308ac461407d827a00bc0578e7716fa2cec01a807d170a06c45a98371008a09d4126862506220f1c170407f805e00743128421073a0ca203ec13d005e001c59d8b53039e01141268c750ade14745be814080ef093414c407399a6073a037c17311e501b613f838a80d704241cc406584f209dc02b40379a7e1a6a017c337001e05e40178225006e04f4032890d18a2010447f84550356100c63480450b020ecc2c18735039e031c30d81ef047e040c00e4065845200ba022c13d001e))))) (q (q (q (ReplayFast.packedGroup 6 0x91471d81e701be26e47f189eb0cfe33543738b230a6a0ccc25183f11bc1037e04a8081177e09d415e82f5002e002c0c3801d05ba30fc46984a314362c8c0bd89ea815302540cc809502de007404080cd04fe02a42028673044616740e2854919e602443598bd11ac2089c10a83530ba2229445781010aca2e92054c27f019a05bc0408095003a037c0038a5512ba090c029873701c216740548091186902a60e2859d13da26ec1ee8e1306a6085440d86091296174413a80a902020df402681258cae0c9c5c284a281c303840a740df812a037c0cc402b8946270401540df84fe288c0b7801d1c662c12066c16f0ce6020400e81250382242c145890d02ee16742258c651142213c08a8a790ece296c10b81fb01be1cdc47781e3019a04ba0e0c12502de025400e890b051624342ce80910486350a0bbc007003a29544ae8022824b05bc0408095003a2efc00589090b3a049413f890b0cee228435089e71cea23fc552821711de09d408080170a3a3afa092c09513a609fc368801d02de079c339890b0542295447c8fe311fd026e2be880304b5020604d801d02de05dc0e0808111be04920e0c177013606a61158001187105de04d8095003a05bc0d481c102ee10141118ee90fee21241138c65118505de20282230b3a3ba43fb8849044e05dc4614223800e20420e0c1a9013606c610a8227089d06a60b78095003a242c145859d1dd21fdc4248285121a31940bbc199012228da05fc0071215026e04d801d02de02fc0bb81a8824b169438f8124835308a4342853311f20b5c48641058b4a1c7c0824177817e05bc00e81a9017e08a40bb41a7977e07020bbc0bf012a24245df8219038223ba05fc09b012a00740b780bf0a6e05dc0d885ff0b3a3ba40e285710fee212440d828314aa1a84325822306a6094430481a712a9088e4dd8169135906c629b814f01c228740d8813103363c4a070c00714aa022450f844305620f742d2809101c106c61118a1c82ef05bc05f85370136025400e8bbf02ee0a1c4dc859d1dd2071410a83530fee252440d81b0850f2efc50e8215129207060c6810082ef001c0bb40bf813600740b7828b1dd21fec3fb8a591092070463282851376288c5cb80be850b0254145816f048a3ad471d41c182de070404a42839372094451141778ae236720b0c44b07ad026e04a801d02de05dc04d81a902de007404a817702c208a404d419b845a066c063418d865e08b20b0c16f003a02540bb809b12120a14628409b89ba061c143859d0a623ba43f987fd0fee2db4526877f1092206c2178c650542071410a81dd031a00ec14182750556288c5df8101002e174423c8cc11d0618240ae816109661d1c1078e3b013602bc2be83b113f10a0e14189548543242c5d3890c850f061c145821501ea0aac50e8285845a0cbc0cd8101177e031a116c27505ea0324143805682ef025400e816f045a06a40c3828505560d940bb8a22850b3ba43fb88490b3a0d94142821512aa25240b48a5512790a16485890d14aa05a447f4283974e2522116c095003a08b45b0801d012a08b4098822118a109fe1b28094845b061c1168a1d05562d2a116c131000e242c111c2151292088613a8b8b053105de390817683833ad40cc41918cca06420d4c7270b3a237c09241918b4a1c7c2258036824b199429986851461041633287f481d303a42418b4281c319ac36c8d4b109218f45e94095844223cc111822111e6089411088a111e6025400e816f121619dc12480e10eea23e43da810481c3088448588a111e6025400e816f01c20416082819281c319dc0e6824919961dd447c4095812a328404a822d00dd025603782250442228404a8a55121502560c980e1044223cc4508e73121a0074112890b000e0924011883702d2212459b87f70322104455c86510c9e25144808b7f024a02520c8ce8b02dd03d64a48007128d03860c9801d1ce601bc1128221121a228448580070492008c41b841102d2212459b807517ee240203ace77170a064413f886a803b00740e0869700ea1fac07a407581c200745df8283002e0dec080813d010a06a402b8075058a0704070828500390706070801d177e0a0c00b837b02020a8406a816f048a0d943f181c10a02248c00786771b3a1a8c19e8d6483832efc00b837b020204f404281a900ae01d40e082c58806118426c41c1801e250450e8bbf020238ec0a181c112710a0e6288282857b0cc41c54283803a0a0c00e89410b450a86070827518a2038413a85a301c209d400e894105073b9c07a41c19b0e3ad41b7414393d6050c4dc417f8d2e05bc2a28c8880c30c844ca401d80c2007434b87ea80c305bc03081c101c20a0c0bf42878156334c0b8820b83e2082a0bfc8ef114209d409e817e850708a400e425f90560dec32b801684370c841b7838a838307f4628801c8223117c576406b86da24e200ec06b0fd60072068c32b0222031a00ec0d100d6007407088c10c56252406cc13d04ea0a6413c80c711020c0c0f78b09025e05ac05380d8835f019405a40d180d61fac068410b86f6042a068c06b01c2230409e80d1129209d40bfc0850b920dec05587b9002d0346315806b925a00740358a2313d6242c0b78247143a03443f5817e81a303840b785a5050e09ac1e480d10a6e07020bfc0e1118204f450e81db042a) (ReplayFast.packedGroup 6 0x2ef455c8251115d05b60b78045071e008c0e085490ce204bc1238737164e1e245248ce5003a1c640c38783151633fc497878f01e21e2c3f68a591a0a1ae42228693134225cc3b2821510d9053e74b8285038d0446022838f00460eb40e040df82b6008c00e8e9705c6071a054c1311dee27e417b8a9f187d008e00e8e970046012c0ad8697008a110c3888b11192e1cda011c023029e0112011c0a91182089c01140a98046007474b80a902e5008e00e86ad071e01140b7802302da1a0c4ab40a9808a110c00e87110d5a05bc054868307be153414e40a9808a110c00e87110d5a05bc33882df0dae27e44278a79042a25247d88e9a808b037c02288ff008a037c66e804501be23fc02280df015227ac044801d1a5a0ad40b784d71092001c5aa818281bf007474b80a9038e056c08880df040e089c56040df847e037c124815b003a3a5c05481c702220dd4228816f0b321ab45628849166e1fdc15f88430e1e061c45088f904b20cf448088850d45037e0ad823f003a3a5c05481c7000e05bc11380de822308fc69686770222243411f8d2d0cee04444d18899015202040ad801d1d2e071c588873703ce193c3288b650a5e001c0b78671055e2c9c26e85710f062b8416e82b705720c02088c23f16ca14bc0b7811104921664135827e822302a40ad801d1d2e071c088823f8152242c0548ced003a3a5c05481c702b60b8c054823f1215091e0ad801d1d2e2c440e3423f8152056c00e8e97038e04f405d816f0ce23c4c588873706ea09842288247164e076c39a878b0f122d8c1398a5914920dc411f840d024601fa13fc0a9025f056c00e8e9704fd044600380bb02de037e1308374815308a400e8e9711e6090411480a9008a23fa054cc45045202a400e815b01be1c3456040df815204f400e8e9701be0444097815b003a05bc2d78005008606e40ec890918a20f241e78319074a2402097c13d02b600140bf411182b62b0405440df8152056c2288ac0815308a40974045803a01141588286808b0aac52a813d080602a40ad82b105c60af450e81db02220114054815b0556295415882e301be0af600e816f0b32135c0c18848856308a405442ab925a248a054c01d07f202a40b7801d02b61f8c486870f0b3219ac588828b968a23c2143ce97038d0a160ad8b10850719445c88de081530a2c11280a908060a2c484815b11e62abc0ed811118a2011639a8b63008a3442140ce97003909e647f816d8046348c484815b025e076c023844300460f7c00e87171d2e05bc2d782f51532010c6288533015e05b456c41918f7e038e07183be808f007474b815b008e2432011c01d0046064414541c184f20074124802304b6070213fc375038d008e00e816f04fe1b4435687110516242c47f85ff0b32307401188491d62257213fc15b003a3a5c56081c684f3007413bce97038e056c171425b82b6007474b87e3038d09464dc89bb180a3eb2120c15b06e908b60f887d88447220414c41e3844e00020e0c0bd118506d605e88ae83631c6458e8aa71e7506664fc8fb10e6d064605e88a0830719cc51c8fc481eb257407a4179873a13520bbcd11006905960f488fe829f237c00e870d030504be1fc801c824b09e413480c6820b0b7c46940f5806211ca06fc21501e902fe0738d8a81330d940404095864e0a02038c327066a0e5a00ec099020a01c404a801d02de037c113822b017e21d4225859918fe35aa05fc0bb015305e44844099815208a4054816f020a01c404a801d013205142a4859902c20dd204cc0df013205bc2a481050b32058400e409981be02541448099016b295405a409980e2025450e81db017e0cac78982750132040205fc095143a0074789805584ea08b40c68055020204941be40a981be02fc082816f003a0254038844b024e02a44844127830e1c7c33588df04ed02a60c3871f08962c4471d86b3058602a429988df053902a60548c30817f01c404a8875020a00740b780bf121216647c04105824e08a4082890c824f049c0828a2314aa0872093c071012a00740b78af101be04144f6821d0026061c5118b110e6e2434593878b14b22e5c4dd82ab0759041603887e30129037e0388375012902a619581db03a902065118007143d01c606f80a9030e01c40408095003a05bc46f80e102fe064400940e18656038406340df80e208a406f40e1860606d206fc071188a02a40b7818700e2020404a801d11be037c0bf89090b3a1c9c316882d0025037e46f8131030e0cac06f81d5053230c413a854b020a0d3a06fc1df18a206bc066c657105502a60388081012a002c114817f02de061c332801d1212167439388df0e7d01c60408095051200740b78673019a02a4038800701be0384111859d038a152411388c30122112c1308871116a0d4c43e88ae81c3001c0b78081012a0a2400e80bb14aa257405a80530b3a038413084451af626ea070c9ed135a02440b240df819a06c40388677177e025400380a9019a020400e816f14aa25745c68d9d048a38ec0f3821501be24f413a8101002e1474669820909463324591812681bf19cc7f18a1b135d02d60038241011101c606680a900e2288c789801d089605bc2d2808101a228742a483d680e3248c040809500162efc05480cd02de19cc00e8f1304ea005c10d82bd05ea02d414c804d00e2)) (q (ReplayFast.packedGroup 6 0x1c343418923140a00340c28443045206dc54c8843015e0fec5458260830b00344fa416d84b60cc411e411b864e052408d818482d3052420584d282c325641fb82aa82a3028422b814909a60a541cc40ff814203ac0b0841e81fb102c20982d3008220ba072c2b302d9023e12c832b03aa08fc0ef80e480570cac12a812f03b6188200ec5a102d1003615b8a55056e003412580ff01820654125801d01fa3e8200ec195001a092c04789b900a6007405081af1c2a03fc0cb82bf143a0d4c4fc83d3030e096c14d8719090200ac39b86b904f210cc66a8aa90362174412e850502a109e60ca800d0142092c02980ff032e1b9a125c1950b4505462c581510a5906be15b805304b639146eb8bd481fb003407f801d01420adc1478017094603f402681ae832b3144125800d032a0e7c13f419598a20654125c1f103e6068e11487d8832b003462880ff00a6028437380a1049503fe0508053070a2b5c18b827e808f0af4060402b848a003200ecdaf0fc600366d78a0504f20adc13a800d080604f414c81e901b20adc0ca8046801b0b0413c8a05003a00ac7978275001a0adc077871f16c208a42d0828a801b096c195825503460032015c275056e0a3c12d81ef00460c0c1548b09014e02ac01580fe803b0074160c01314450076502827904ea0adc00e80ef85ee03ba00ec195003a0a9c15b8b11030e08a446f88f10d660a4c0f4413f827e254215ec14908aa134a13ccdaf140a0adc1478279144619bc15e82c10806023409e8473176a09a439b807f058728743878e5680ff013403f42c19216004435682b70e220b0450e8d4906960d4c4dc809d080e096407a830485831c443568053056e0a3c4fc825b04aa0b0470a8525057e17442c68b211ab10b0612a82b7013a101c37b8472857b09e415882b684f309e4009407f86e2077c03f4279940a3cbc34182b7051e1c3435682bd0452240413c858d168e210c4248a8b150e02343ec82ef0a5e096434d83d9186109e602982b7051e08a4480870d0d0609e470a8c31057e0f6415389090d36168471a42bf8116090215ec2b7057308a404681530fb10ade491825117d50ad634b80910e320202125c16102e634f200ec05304b60cac097824b0039023e13c8197070a023c13f404b82e60c72013c02700950ac60a98d1e854f2bf41538908855f08cc3ca42ab84aa25e4269837105910a9e57e8754832b065413c41a18b0e0f0200ec1a10039068e0d1801c8183030400e415582aa0072041c08300390046008801c804f009c00e42918df2007206bc0d700390a1e306801c8497092c00e428599260072140c7a9003909fe28b801c84f3270c00e40a18142007213bc915003906f60de801c803f007c00e418183020072135cfd7003909862fc801c84b7139c00e42598abe007212ac2e1003909462ae801c848f38ac00e424195c6007211fc8b9003908c63a4801c83f30a4400e41ed9b4a00720e6c1f90039054e0a9801c832f395400e4193965a00720c1cc25003905fe41f801c82e716c400e416f8a1200720b5c569003905862e0801c82b7142c00e414f89d20072097c5b90039049e2da801c81d719f400e409d85820072037c56b0039019e33c801c80a71a0400e404796761722022c32702d5008e00e8681070a0a9a00ec02300ce011400e828702b601bc68d4045803a019c143815b0fc6027452a804501d60074033802302de05146da8046808b019c0ad801d050e1f8c033809d00a629540b7812f004601140758145008e16640b040eb844e019c0ad801d030e3a5c097804502de242c1248719029e175c2988127121a1ab42258bdb063235742cc88431096213400c819709622a2c3d787ed01d621420a7c01d00ce0a1c4858a550492056c43e88a111f22b0409780451ebe05ba093c06704b5027600e806704ee01be0b78673003a04bc0228bdb109e29e40f6801d029e019e1408067045223d2033c02302b6019c0c98d1b00ce04bc022816f089608a4093827880cf01bc6288c4502b6019c3f1809d05b605bc2998045003a1c5c3418665025e037c1ea869b1066295c5ed801281bf08a423f409d803a1a0c01183a907e2391416c822905ba1aba033cc4518a207f405d8045003a1c5c341816f0cca04bc0ad8b11045238ec4338067121a002c147817f121224041ea8481013a305c1318265106220ec41c8b6d15161fb43d782550305019e0b7812f02b62c4471d81e7003a1ae40228717045207f405d86830046112c5ed82c31086213447c878f16da2a2c3f6840701be067467086af07aa019c0b941c187aa0b420c1c34502e70074022848115f20d9c1da875d075d02961c080a482db00a4173412f803a090414382410046064c0f482410461014e43e800700a5037e022801d08f212044df8900808f27b44618a551445008e01180df008d044609c80fa81bf08a4011801d1d2e056c06f80070222287c0e680b512b60512088c045071e008c0e08227003a3a5c0e3815b0fc604440ad80df025e05bc0228023003a3a5c0e3867111862c4439b81e7164e286c3c1878b14b22e5c4fd801d02b62c4439b86b9008a1c640b78a5d13763bbc4ae411181be04bc022838f004607040b78549030e007433881110cee091c39b892f0d722c9c50d87830f161e245268d0514b229240b68933172e1d441e487a3059e) (ReplayFast.packedGroup 6 0x288c02b816900760dd44858215129209d404282f7041206940f080e700d5015e00583751216056405f8a1c806f004c00e892303d22bfc1148036807710346c5836b02d604cc4e840378016103409b82890076242429c871d06ea16841a381231202015c0228243010a00dc47881b913ea1acc0208bd1069624e202bc00b0e3a14e434281370d5a175c5a38d57108621241a58a8b150e339c34d8479079e13440d588fe80770a240aa8d8b008223fa01bc05307fe06ac0bf84d309b2197432a837b06be0db40368d3c803b248c098803714460dd4582838f0b4600c405489f906f20b7c01e801d143900de491866900760dd4009838f02623144018822900162a6401e89090a7200da01ec221001500c60578c3f07f600c473b8aca800b002c47880050d66095c484403b8452059201cc6530c96060a019c6530cb6053c69e400b80160944015c0670d41008677386a8802b15fc118400d844e22da005ca05002a003401080a10056002c019803900760a6c0a180ff04f6086c1cb8149126900ee00a803300560084005800f140a242c0068aff143a00e40e280a101d6267c44a82450e6e050c0f38b270f061e243c7877d00ae1b9c2c681970ef6269420c803b0676099401e4057802a2814015800d15fe008401989b913d606b446082450e6e2c9c3c58a5908661d7c0b089f880730d947d04033801600ac0108015140a00cc01c829b177204ac13d80dc8073281400a890b0042002c01c8197008a089c02b88c08073281400a802b0042022c12c800b014203ac006825b0dce056c22b82a305ee084417940338016008405080eb002a0d94043829b177210343738151032d002e00a890b00660054485802b0042061c0068aff13d6267c44a800b143a071449182450e6e079c02c844514362c9c04987830f161e241ee878f14b21df420d87b3133a0e541c981dd0c860acc07c818b031208e42c98039019e2fd4535815f0e9501661b280208057005448581d10fc6008600a8fa1004200545118059140a00ac4dc800d13d6248c03b845101b204943568a1d0b421c3c52d8e31033101de00a8a23005601640108923140a03bc13482750e6e0b0c5028b63027a005412a81df06e218a401780fd1c2a0bcc4734021802a3e8400a8a051216288c01589b900b200344f58443019628741ee80771182278c01080e10261032e3908555063d01de00a81ac80b3005448581d100b20054511800d15fe28144f58923162201dc39b8a1d06ea114406582750e1e304a065c0150195036e2e480d181b6034202cc015121607444918015140a041400a8a23140a2c4439b86b303ce00ac4dc800d13d6110c0c38aff112a1c44183884310921e3c5458b37033a3384077825d16c61bcc59f80590af629aa077c0151246032e0778a04805700547d08923002a288c0158a05020a015e502801501ea103409e80cb015637fc0de825902de042c32b882b009e015c15180ef0fde01fc0d0416f940a005407a840d027a032c05582590ca220ac027816f00ad042e2068a05002a03d409e8dff001a025c5028015027a06f42068259001a239c17b847301de1fbc1798211009e01fc18d83c0820b09d40774093802a234c5024057881a2e6c049805681a302ac085402b85ba005448581d1030e003400a89eb140a03bc0828274802b309c00a80d1005505b60c382a711f224241f187150ec105860578a53132104ee0c3871713ea0f7c114869b176e23c2068c00d00eb1f8c045809680570d9400ac015184d007e2468c2e802b248c0068aff140a005400f8013001a00ac06c80d1006e27d434c82291212168459c402b830e003401589f500ea0a9c333813d010a076412f85c880eb0a240208b1104b205b417a8075019a0214206827c819b1c7c1148901197223c200fc0151246281400f80cd00261a0c006870d0d5a04ec09280ad1f62032209dc13d0512003403b82a713ea11442d7829d0b920f2459d4077827a095409781db00ed033600687170026112c4fa83df1a15007e00a8a051246003400f81bd002603264fa8451036e212459b8bdd18ad007e00a8923140a004c38b800d0d5a112c4fa83df17ae08a41bb8945153100565028923001a04c400f80150042090c1ba8013015b061c4fa822911f224243e688f0806f061c38f89f507be110c11480370b422422010c275015a03240664015803e248c502800d15fe0054009800d06ea04ec4fa82290d0623e448488bd0b420084419413b8d5a1c340988289001a096c12a89f5008203f470a852502761cd40c7824d1222215209dc25504b614a429281b303be184c41580b10ca2090207ec0af07ee05840278034802b004c49186ad0e2e1a0c5028289017600340c283df08860b7c11481b70c1e219c54c8843109221340f380af0f1e2a2c59b87ed01e2294c2e98f2d01fa09745b18059002903f664281a2811f110c021401f9246281400f801304b205b4047827502620a24006813b010a0dd410d81e101fa01aa09dc229011e04c403a818507be2424480837906ea007660d801c80eb0fec03a401f8026248c0988a05001a2bfc0ca801f030a08a40de86ad0e1a1a0c12c890912020f3c0d785a1168e210c4248b6d15162cdc177813b0fb207cc41541af851216bc0e981d9105602c4116401f82620a24006821f06d6007c07e41958d5a))) (q (q (ReplayFast.packedGroup 6 0xcfc122873703ce1ae44858f8b164e1e0c3c5878f149a34145148a59133a0e4c1ca82ad0566190c07c872f1fb200b411a80cf033e0d9a017c00b00220f7c38b80231a2a1a2c00285fd0d3620f453c8245164e38e2011c023002200144dc83dd1a9a288a011c0110026002c00285fd07be023a008c9ff00160044502800505b200bc72280231372242c4fc8ac31f163b7c1668481143a0a1412287e319aa1cdc01885d107d229e4593862f0c62094c01dcd9311c500de0058b6d149a238c32182528063002c050814d024e001404189cd19a62d4c3128373009e0c52011c00b0cd2001416c8023003900be1f58011140a08ac000401193fe002c50281fd0d16001416c8289124602ec7228f2f002200bc4cf8a23137227e435687111f162b0c16684811b7630542ef85dd006e1d343c980310e6e090c7ee8689021e099a018c00b0d5a1c4424080370d160b3460a8030806f16a4223834d1c0100c600581e71b7617743a6875b1d3e002c24082cd0d161e3c5b68a8b01e2238c05283b4805f0074005800505b2008e02e80de803b001461840118016001416c8e451e5e1a2c0088895133e288c4dc89f90d5a1c447c58ac3059a12046dd85df0bba0dd42258689180e305408c810f07410046005800505b2391479781e9002226ec02e89fa8023002c2fe844b008608a47994005802200140378d9c80230044025800500ea0d92008c03f000a02840118053002200743f182750202005c035803b00da27ac1a189f8803b002c01180531216004450e853d133e225401f80050e32007457f89eb005e00c44fc8ef706ca2dfc3e080370f8d00c600580311f6202bc17a81390e6e03ec56c865d164e0574032891f0f0500760058023002228742eb871900a6242c29e899f112a00fc002801d03d209144fc87370902079c35c8acd10ba216c42c87910efe1ebc15881c503ba181c305859306b2055c13282630eca10e4069837f0e9d00460118053007e0014008836500b209144f5835d13f1014e011803f000a1b4478982a08047002c01f8005014203ac62880530bfe1c9c01187e304ea040400b85d108f201ac01d8aff00da070c2518cc918e60c6c373883b107226541b2858d0fda1ebc14c828d021a269c47f406d815e21bc0d9820e80770014075809d080e272c01d84a280d704a4111403b814203ac1c1803b05022c62011c00b00a61c9c29c803f18a200140358aff004608a409d88ff04663ec41ef8597157a31ca035c00505ba0e3c2038669048a08a400586850d5e070447840378f5e00da029c00b007e3144002805315fe01ac0d38b6080d7002c0298685000a1c5c01189f507be08a4484824511e2079c35c878500b21a6c035890080b305ac002812702962d8c02c406b801612041bc8b7f0ee61f042878a6c80cb0fec1ad4059806202bc17a8297041e06cc310405380222d8201bc00b0bae00da025c00501fe0284075827707fe11840258ad4807f0fac0d48004806f0bb40e2860a805f1f8c002402386ca001200ec0a101d60e0c0e683ed08b611ac0c880331efd004604e800502d602840758127029a091c0bd8032800b004401b82c11246004400e8023000a168c015c13d04ea036402280851622074c0ec85c901620342002c011027a0074017802b0e3a00fc62880d9000a27d201fc011027a103400e810909a610fc08d8b348057002c0158052805f004400e827718a204f413a808d01b2021458880da8047002c33780111246007434586ad004601644f58451005e175c38783071086213c5268a8b14f2339c01f89f906f22f5c1d5890b0a7a045a01fc1230b4500be0058011143a00fc01782da80b3002c0aa890b143a05641584023802200740118c5102460322002c451162208a448083cf0009015e2d08d568047002c62881fd004614e42eb870d0d5a007414482b90b42056475286bd10ce210c0e481bb1516339c6478039818e03dc15740238016004401c802300a70b6c5b0803f8022103400e8d8b06d605ac62f811308422cd2011c011081a048c5778d8b06d6008a01cc15516c100be0b5836b07e604b45a98629005e05f406b4023825a00bc011402b80220fcc08489dd00ca01c406a865506420efc693835f007207dc267402396a60a1a008c02b0582002c01f82db1246007401189f90016242c00889eb05be08544a480250e4228740c68101047e0252012cb7f166e21242258b3314350046485844b013a101c14880110b46015c13a8053143a1c8402c8c65038a23ec427834b0eee0bf4012817505ee34ca02cc15305ee2a3440e4057801619bc22587110d5a0c1c2408fdd1086213412e8a8b0fda339c50e826b03da0d2c30d8e1d0975014e1488407013a014c0b5826b03da1bdc06b861100ca272c1be40238452002c4918c510e3e198c00e803f12020f5401188ff15320a7c41980cd18e624240cd8b108047002c00e892318a200fc48083d505b6291404e84070522015c13a805905261aac35988f103de2c243a38023014e02ac4e68d8c80b3002c148801d0a5e14e40c98909033604ba02bc3d508962f6c021884d0a5e1fb417d834b020500fe01f892312163c4c01880af112500fe49183fb18a200c40578e77022100ee0298c85016609cc13a89cb07c900de037803e803b0074015c06f0055007600e892303d2103409b8aff006e) (ReplayFast.packedGroup 6 0x34b452a81870d2e001414487e3056a2c1c0c08b111f5a07fc0f386b900260dd43dd80b50896210c425884d0bae1e3c545813f0f5e1fb407884351ab206744b989af11061ce40078e0f0b220c22009c00b049e0202008c00b17b6212459b82d9153223e447f83fd077e0f747054001800200ac0088013040e19bc00e88a08027002c00880090056000c0008067002635bc1b2822706c6259c47f886711ea0914480867503fe01ec593401380160044004802b0a76175c000818705121b44356866f0e1e16847de80571eca210c1ab81b9037629345458ce7191e097407b82170f3e08cc3ca801b00321462008c02b0012000c000806700220dd40098207116a1ab43878e31135222da009c7e31ade000c000801106ea00ac00480670d5a1c3c11388ff0d4638c41fa89008023000c000892c8013001455f4001801600ac38c801306a614ec0048011002a230c00086a88023002c2eb86ad0cde015a004c00b0056004c29d83530e32175c008818705121f8c58380151156217c46188b50d5a003c1ee844312762aa42c888a1090a11f475c874d16b21dac40b88191042290452b87ed1e5a2f6c5518009024200a4159805b0e65005605e802a802700ac00281b48023002c001800505b2004c00a802b0022002c015800505b2000c0098015115e089c200402d8016175c0c3866f1da62c3c7de402b8006007e00388bf044e092200acd8907060fbc70f80e3032210ac14181f88027002c0028003000e0b646db85cf1e8e08ec008cedf017a22da007c00b0d5a017c2cf884b0f5e383a004c00b0e32175c5268a8b040a10d451e40038016001416c80110026267c4dc8187000600cc09e8039121609d401e8aab007e014450e89f9002a0b34511802b06ea090c0f485a10e6e27ac04d83cd1856296c3c1843b089a2db43ef801f1bc9000e0058005002626e44cf8895002200cc01c890b1556000c2eb8009001e0d94122873703ce00bc4f58aff005a2c9c4fc87830f1628e41668379079a1e3c3d88a590afa0bc401b80e5064a1bac09a402f814203ac0608d1f070a0a02007ca231e5e0072004c7e31622288c79787370562002c38786ad000a175c4858aab1372267c44a89eb005a27e41668379079a32dc3a282f11ada1224421887712361d9413181631511000e00580330072004409e8013000a28740078003005e031c134873500e6073c0eb8171167600242018096805f002c017800f027a04bc0ed873504e209cc5b1837100fe028c20183c706220c6c59a81788007002c00289b9143a00bc4fc82cd001e288c356890b155607f405d8187133e07a41ba824313d61cdc1e681e718561e0c3c5878f16da293451487b1179a30bc0728003046e09743778e0d00e50106526804a8073004c2d1403380260faa00ec1590015004e0058011000a0074622813d18a200f4028804100260056005813d010a00f4022800501d6028407f8039020200cc00a8994808304f4002803d0da200ac1ba824303d202b201fc10907ee0efc32a80d48073100c0234035814209b4063403186fa018400b401d84520072017c13d000a0fdc057807d02ed00b600583f7015e39dc106401d80161a140088005003a311401785d70a721c5447c866907b20b346398831149a1aec0168cda805f2424007890d00162424334813d000a1c342fe88f907b2010c219821911de0ba423c84d309aa0dc42668b6303ae2d7c039402d8a32080c24388ee803b00440168c45120217fc3348005003a00bc47f816d0432183c477402f80160fdc017800505b239141a7811d018100be005813d0e2a14e42eb86690d0a0a2436886ad0b42015c7de80311ac201a442180410376086454588ff10ce01e46738039035500763f1890d00160dd43348685000a0b6447c88f5005e007445e88fe803b002c35687150bae1a1441888331516295c03c8ce71b3621dc229801c8063002c2eb86ad0b42015c668834b108613445458ce8805b0044622890100162424007800505b200b42fe890d11f200bc47f83e308a2010a017ce4518a100b61fb813d1212003c0028289121a07a447f804118a2136405783710069007607b848a8023002c0028011005a17fc00e89b90a760d4c017803101421f8c122873703ce0d9402781c500aa27e41e98a1b13d608544a48275002e04040358479094617440bd80370b1a00fa02ac00b009e00c400880a1005e3c4c13a8101015e2e14029c20f03e2292a027c01d1215012e00582cd0a76080435d403f902e1822018c00b005e00b4002801d13720d4c29d8a230e4200c4225803f11f6242a01fca2300621c847978b1117561cda018c00b14460dd42d087211e5e00144dc83530a760a2412187371fc21acc426805717a21fb42ec81c900620f745824031817622547cd80ec805f0fac00ec00b005a004434287270a72314413a802f01420e5c08084790ba219a400e83e706a607d441d88390fda1ebc6fb81470c1500be0058c51005a14e434280110cd23114017801d07ce07d4418883314ae00c47d88b11028234c2018c00b0d0a07d44198a5700261c9c5fc8e38805f002c342801d07ce0dd412180130452084c478402d802200bc50e8031005a168a018c0f3005f00446228c5116c200b602a800a804711e40b3401180160044002802f13720f744cf88950046345434587e306ca)) (q (ReplayFast.packedGroup 5 0x7e0058003003a295400d8013001e0244000800511f2240447f82cd0ee638c423c86ab002d007600580030002019c00d86a307921a8429782750026003c048844b0cde061c002801f003a089c45788b706a6032c1668b1103fe2fe435988430186301a00ec0050006003c00f8091089619bc45088f9022a3aa45e485a10fce2c4452b8bf903fd006e00980030122003c225866f0d2e0014144802114aa02d400d822f01962c440ff8bf910922cdc10a893f16fe24f200dc90111de23fc0f28a1a8027002c001800f0122112c0008067000a0ea45c686a3154a0f2400f80130036217c45788b506a61cec35887e7103225cc55184b71b32043c0f5401b800a000c007809100ce2e3455286a30792007c1138013914223e447f8d410e761f9a007c003001e0064010800b0006003c00c8013026e0dd4000800704ea02144408501034a1f540b880b9041500660338d2c802b08545c040138016003c09b80030002001c033800505b22e341fa8109084609bc19683c50712013405b400f80060014007806700263bd400a801914aa2e347d6824303fe079c1b2889913462c1c4f689fb03f6002c1bc81870f061e2c5178b6d14b22f3419282ea8033004c00c83651185006600982271de900560028f508027002c1ba8003000200140078f0b030e019c14486d10cde16840488013003609d43518243079207fc0f38fe10d66210c425884d16da34043d787ed124e005405d8a5502620a6400c81b91a92072c08f8d6106a221e44d789ad1a1a176423d80e909710056001866f0122003c1ba824303fe3f8442587af000a005400580030cde024400783750002006c12181ff1fc221343f6884b0f5e21243d6818703ce1acc4218d0100ce1a8c1e48275002616840028f0b114223e4433890106a630a416681b9013e305404d82990576018a00dc013000602443378375000a003c0108a55048607fc7f0884b0f5e006410a81cb126d006647c890111fe110c56e4013800602443378375001e019c0028b8d04862a940ff8fe110961ebc00980158396170a009c8a11d4623fa008c00300ce2e34010400f8006001c0338249001e34b4408400f8006092400a80670d2e02443518243079207fc0f38227028a295475080888003002c00180670d2e0014144800114aa34b40078181003202d42eb871900223c2c200801300363b7c4f0898f1106012474e401b935a26bc50d8b7f0c82368a00cc00b000200140018181001e019c69686970032100400d83650025006e337801c80330004001818100ce34b452a8007011210dc00a40118cde00b400e84790021005634b8098801f002c00180670002) (q (ReplayFast.packedGroup 4 0xc003801900110016001800100ce00443518007008a001448680a101fe005c63484c102e61b9a002c00b00060004033800700220d8c47f8675000a23e41378901059a006445082490d460f24350852f001e09d40c38451054a3512008c003000e006467e8af70006001c00c822719f9001e00780010026007401a800b0002004413a80030036001c00e806b002a019c35180170202128c18d8561132a06cc14c80c5041d0076001800f0036295400a80130fc62c444f689fb064607fa00dc01b0022004c0f18cf28037002c00a80030002019c00886a307921a842978013030e001448688f9120202841668017020211e42e8824507d207fc53c8b2700160b3431786310076144a00ac00300ce00440098b8d002a028410e40158016000c00080670d4609d400b8101084a0ee402940118016003c00180010022006c00a8a55003a085449f893d059a286c3b98023125d007600d8005045d005600a801b80160044009800f000600040c380050492243447c890111de028416683d31dce228452a88ff16fe1dcc3e081070081004e005800f0006000400380670d2e0a24337844b0122006c13a86a30792007405a801f00260d4c0658b1103fe2fe442687ed097e12dc086847900620a62009c003003a29540098091001e00144d780251359) (ReplayFast.packedGroup 2 0x50002000c7cf4001800200161128004800300040e340058002302a001c0270003000c0038019000a06fc00580030002019c00886a307921a84297800f000e00641b18275030e1a5c3378009001a0b340098145116a1144152875e8027089c002400d800600140008011000e0064137800c8013)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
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
  intro h26 h28 h74 h82 h84 h94 h123 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486094 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z1349 28),Z4148,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2261,Z2862⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3922,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1598,Z2388,(R u121 Z2980 121)⟩,⟨⟨(R u71 Z745 71),(R Z3991 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1868,Z2579,Z3257⟩,⟨⟨(R Z1072 u69 69),Z4076,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u57 Z2080 57),(R u101 Z2734 101),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3831,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 (R u26 Z1405 26) 28),Z4164,(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,(R u101 Z2304 101),(R Z2907 u128 128)⟩,⟨⟨Z503,(R Z3940 u84 84),Z503,Z503⟩,(R u37 (R u1 Z1678 1) 37),Z2427,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨Z779,Z4010,Z779,Z779⟩,(R u37 Z1906 37),Z2632,Z3278⟩,⟨⟨(R u7 Z1148 7),Z4098,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u74 Z2156 74),Z2768,Z3642⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,(R u94 Z1528 94),Z2340,(R u57 Z2925 57)⟩,⟨⟨(R Z568 u10 10),Z3957,(R Z568 u10 10),(R Z568 u10 10)⟩,Z1752,Z2462,(R u121 Z3136 121)⟩,⟨⟨Z806,Z4043,Z806,Z806⟩,(R u37 (R u7 Z1974 7) 37),Z2656,Z3336⟩,⟨⟨Z1193,Z4115,Z1193,Z1193⟩,(R Z2219 u123 123),Z2796,Z3707⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3896,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1566,Z2367,Z2946⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z3974,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,Z1821,(R u57 Z2497 57),(R u94 Z3194 94)⟩,⟨⟨Z921,Z4060,Z921,Z921⟩,Z2049,Z2678,Z3439⟩,⟨⟨(R Z1231 u84 84),Z4132,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2236,Z2829,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1389 u92 92) u123 123),Z4152,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,Z2265,Z2882⟩,⟨⟨(R u65 Z431 65),Z3926,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1606,Z2401,(R u57 Z3003 57)⟩,⟨⟨(R u71 Z751 71),(R Z3995 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R Z1888 u5 5) 37),(R u82 Z2587 82),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R (R Z1097 u18 18) u30 30),Z4080,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,(R u121 Z2106 121),(R u101 Z2742 101),Z3568⟩⟩,⟨⟨⟨Z157,Z3837,Z157,Z157⟩,(R u28 (R u26 Z1409 26) 28),(R u101 Z2313 101),(R Z2911 u128 128)⟩,⟨⟨Z523,Z3945,Z523,Z523⟩,(R u101 (R u65 Z1704 65) 101),Z2434,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z790,Z4014,Z790,Z790⟩,(R u37 Z1912 37),(R Z2644 u123 123),Z3284⟩,⟨⟨(R u71 Z1165 71),Z4103,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2170,Z2773,Z3652⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3876,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u94 Z1535 94),Z2344,(R u57 Z2929 57)⟩,⟨⟨(R u74 Z587 74),Z3961,(R u74 Z587 74),(R u74 Z587 74)⟩,(R Z1763 u66 66),Z2472,(R u121 Z3143 121)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4047,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,(R u101 (R u71 Z2000 71) 101),Z2660,Z3372⟩,⟨⟨Z1198,Z4119,Z1198,Z1198⟩,Z2223,Z2802,Z3713⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z3900 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1580,Z2371,(R u57 (R u26 Z2950 26) 57)⟩,⟨⟨(R u7 Z710 7),Z3978,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1843,(R u121 Z2519 121),Z3211⟩,⟨⟨Z954,Z4064,Z954,Z954⟩,Z2053,Z2685,Z3469⟩,⟨⟨(R u57 Z1248 57),Z4136,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2241,Z2834,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1393 u123 123),Z4156,(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2269,Z2888⟩,⟨⟨(R u74 Z479 74),Z3931,(R u74 Z479 74),(R u74 Z479 74)⟩,(R Z1630 u30 30),Z2409,(R u57 Z3013 57)⟩,⟨⟨Z765,Z4000,Z765,Z765⟩,(R u101 Z1892 101),Z2606,Z3267⟩,⟨⟨(R u94 (R u82 Z1113 82) 94),Z4088,(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,Z2138,Z2755,Z3596⟩⟩,⟨⟨⟨Z185,Z3858,Z185,Z185⟩,(R u28 Z1413 28),Z2325,(R u57 Z2917 57)⟩,⟨⟨Z531,Z3949,Z531,Z531⟩,Z1726,Z2440,(R u57 Z3111 57)⟩,⟨⟨Z796,Z4035,Z796,Z796⟩,(R u101 Z1936 101),Z2648,Z3322⟩,⟨⟨(R u71 Z1172 71),Z4107,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2193,Z2784,Z3658⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3880,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u94 Z1542 94),Z2348,(R u121 Z2934 121)⟩,⟨⟨Z605,Z3966,Z605,Z605⟩,Z1788,Z2483,Z3158⟩,⟨⟨(R u65 Z853 65),Z4051,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2025,Z2664,Z3386⟩,⟨⟨Z1203,Z4124,Z1203,Z1203⟩,Z2227,Z2806,Z3719⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3908,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1584,Z2377,(R u57 Z2954 57)⟩,⟨⟨(R u7 Z720 7),(R Z3983 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1848,Z2541,Z3232⟩,⟨⟨(R Z966 u84 84),Z4068,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2057,(R Z2696 u84 84),Z3483⟩,⟨⟨(R u121 Z1276 121),Z4140,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2253,Z2843,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z4160,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,Z2276,Z2897⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z3935,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,(R (R Z1657 u92 92) u128 128),Z2415,(R u28 Z3072 28)⟩,⟨⟨Z773,Z4005,Z773,Z773⟩,(R u101 Z1899 101),Z2619,Z3272⟩,⟨⟨(R u7 Z1137 7),Z4092,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2142 u10 10),Z2764,Z3614⟩⟩,⟨⟨⟨Z261,Z3862,Z261,Z261⟩,(R Z1472 u30 30),Z2333,(R u57 Z2921 57)⟩,⟨⟨Z541,Z3953,Z541,Z541⟩,Z1732,Z2458,(R u57 Z3118 57)⟩,⟨⟨Z801,Z4039,Z801,Z801⟩,Z1957,Z2652,Z3328⟩,⟨⟨Z1182,Z4111,Z1182,Z1182⟩,Z2203,Z2792,Z3666⟩⟩,⟨⟨⟨Z334,Z3884,Z334,Z334⟩,(R u94 (R Z1551 u90 90) 94),Z2359,(R u121 Z2942 121)⟩,⟨⟨(R Z647 u69 69),Z3970,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1814,(R Z2487 u128 128),(R Z3182 u30 30)⟩,⟨⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z4056,(R (R u82 (R Z915 u66 66) 82) u90 90),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,Z2031,Z2668,Z3410⟩,⟨⟨Z1222,Z4128,Z1222,Z1222⟩,Z2231,Z2813,Z3733⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3915,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1589,Z2382,(R u121 Z2974 121)⟩,⟨⟨(R u71 Z736 71),(R Z3987 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1854,(R Z2566 u18 18),Z3236⟩,⟨⟨Z1025,Z4072,Z1025,Z1025⟩,(R u57 Z2067 57),(R u37 Z2712 37),Z3528⟩,⟨⟨(R Z1282 u90 90),Z4144,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2257,Z2855,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1358,Z4149,Z1358,Z1358⟩,Z2262,Z2871⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3923,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1600,Z2389,(R u57 Z3000 57)⟩,⟨⟨(R u71 Z746 71),(R Z3992 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1869,(R u82 Z2580 82),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z1074 u69 69),Z4077,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u121 Z2093 121),(R u101 Z2736 101),Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3832,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 (R u26 Z1406 26) 28),Z4165,(R u28 (R u26 Z1406 26) 28),(R u28 (R u26 Z1406 26) 28)⟩,(R u101 Z2307 101),Z2908⟩,⟨⟨Z509,Z3941,Z509,Z509⟩,(R u101 (R u65 Z1692 65) 101),Z2430,(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨Z780,Z4011,Z780,Z780⟩,(R u37 Z1908 37),Z2639,Z3279⟩,⟨⟨(R u7 Z1149 7),Z4099,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u74 Z2158 74),Z2769,Z3644⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3873,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u94 Z1529 94),Z2341,(R u57 Z2926 57)⟩,⟨⟨(R u74 Z576 74),Z3958,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1755,Z2463,(R u121 Z3137 121)⟩,⟨⟨(R Z833 u18 18),Z4044,(R Z833 u18 18),(R Z833 u18 18)⟩,(R u101 (R u71 Z1988 71) 101),Z2657,Z3337⟩,⟨⟨Z1194,Z4116,Z1194,Z1194⟩,(R Z2220 u123 123),Z2797,Z3708⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3897,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1568,Z2368,(R u57 Z2947 57)⟩,⟨⟨(R u94 (R u74 Z684 74) 94),Z3975,(R u94 (R u74 Z684 74) 94),(R u94 (R u74 Z684 74) 94)⟩,Z1822,(R u57 Z2499 57),(R u94 Z3202 94)⟩,⟨⟨Z924,Z4061,Z924,Z924⟩,Z2050,Z2679,Z3443⟩,⟨⟨Z1235,Z4133,Z1235,Z1235⟩,Z2237,Z2830,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3793,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1390 u92 92) u123 123),Z4153,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,Z2266,Z2884⟩,⟨⟨(R u74 Z467 74),Z3927,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u28 Z1611 28),Z2404,(R u57 Z3010 57)⟩,⟨⟨Z754,(R Z3996 u84 84),Z754,Z754⟩,(R u101 Z1889 101),Z2588,(R Z3263 u123 123)⟩,⟨⟨(R (R Z1098 u18 18) u30 30),Z4085,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,(R u121 Z2109 121),Z2748,Z3569⟩⟩,⟨⟨⟨Z159,Z3840,Z159,Z159⟩,(R u28 (R u26 Z1410 26) 28),(R u101 Z2316 101),(R u57 Z2914 57)⟩,⟨⟨Z525,Z3946,Z525,Z525⟩,Z1712,Z2435,Z3105⟩,⟨⟨Z791,Z4015,Z791,Z791⟩,(R u101 Z1932 101),(R Z2645 u123 123),Z3318⟩,⟨⟨(R u71 Z1167 71),Z4104,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2175,Z2780,Z3653⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3877,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u94 Z1536 94),Z2345,(R u121 Z2931 121)⟩,⟨⟨(R Z597 u92 92),Z3963,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1765,Z2474,(R u121 Z3144 121)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4048,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z2011,Z2661,Z3382⟩,⟨⟨Z1200,Z4120,Z1200,Z1200⟩,Z2224,Z2803,Z3715⟩⟩,⟨⟨⟨Z360,Z3901,Z360,Z360⟩,Z1581,Z2372,(R u57 Z2951 57)⟩,⟨⟨(R u7 Z713 7),Z3979,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1844,(R u121 Z2523 121),Z3221⟩,⟨⟨Z958,Z4065,Z958,Z958⟩,Z2054,Z2687,Z3470⟩,⟨⟨(R u57 Z1253 57),Z4137,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2250,Z2837,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 (R u26 Z1395 26) 28),Z4157,(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,Z2271,Z2889⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z3932,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,(R u94 Z1634 94),Z2411,(R u57 Z3014 57)⟩,⟨⟨Z768,Z4001,Z768,Z768⟩,(R u101 Z1895 101),Z2615,Z3268⟩,⟨⟨(R u94 Z1117 94),Z4089,(R u94 Z1117 94),(R u94 Z1117 94)⟩,(R Z2139 u10 10),Z2757,Z3608⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3859,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,Z1447,Z2329,(R u57 Z2918 57)⟩,⟨⟨Z535,Z3950,Z535,Z535⟩,Z1727,Z2452,(R u57 Z3112 57)⟩,⟨⟨Z797,Z4036,Z797,Z797⟩,(R u101 Z1937 101),Z2649,Z3323⟩,⟨⟨(R u71 Z1174 71),Z4108,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2194,Z2786,Z3661⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3881,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 Z1546 94),Z2349,(R u121 Z2939 121)⟩,⟨⟨Z609,Z3967,Z609,Z609⟩,Z1791,(R Z2484 u128 128),Z3179⟩,⟨⟨(R u82 Z897 82),Z4052,(R u82 Z897 82),(R u82 Z897 82)⟩,Z2028,Z2665,Z3388⟩,⟨⟨Z1210,Z4125,Z1210,Z1210⟩,Z2228,Z2807,Z3721⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3909,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1585,Z2378,(R u57 (R u26 Z2955 26) 57)⟩,⟨⟨(R u7 Z722 7),(R Z3984 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1849,Z2562,Z3233⟩,⟨⟨(R u28 Z978 28),Z4069,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2059,(R Z2697 u84 84),Z3500⟩,⟨⟨(R u121 Z1277 121),Z4141,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2254,Z2845,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z1399 28),Z4161,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u37 Z2278 37),Z2901⟩,⟨⟨Z493,Z3936,Z493,Z493⟩,(R u37 (R u1 Z1666 1) 37),Z2418,Z3073⟩,⟨⟨Z774,Z4007,Z774,Z774⟩,(R u101 Z1901 101),Z2626,Z3274⟩,⟨⟨(R u7 Z1139 7),Z4094,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2143 u10 10),Z2765,Z3619⟩⟩,⟨⟨⟨Z264,Z3863,Z264,Z264⟩,Z1473,Z2335,(R u57 Z2922 57)⟩,⟨⟨Z546,Z3954,Z546,Z546⟩,Z1737,Z2459,(R u57 Z3123 57)⟩,⟨⟨Z802,Z4040,Z802,Z802⟩,(R u37 (R u7 Z1962 7) 37),Z2653,Z3331⟩,⟨⟨Z1186,Z4112,Z1186,Z1186⟩,Z2205,Z2793,Z3670⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3885,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u94 (R Z1552 u90 90) 94),Z2361,(R u121 Z2943 121)⟩,⟨⟨(R Z650 u69 69),Z3971,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1817,Z2488,(R Z3183 u30 30)⟩,⟨⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z4057,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90)⟩,Z2033,Z2674,Z3424⟩,⟨⟨Z1223,Z4129,Z1223,Z1223⟩,Z2232,Z2815,Z3739⟩⟩,⟨⟨⟨(R Z410 u10 10),Z3916,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1592,Z2383,(R u121 Z2975 121)⟩,⟨⟨(R u71 Z739 71),(R Z3988 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1865,(R Z2567 u18 18),Z3237⟩,⟨⟨Z1028,Z4073,Z1028,Z1028⟩,(R u57 Z2070 57),(R u37 Z2716 37),Z3530⟩,⟨⟨(R (R u26 (R (R Z1313 u10 10) u18 18) 26) u30 30),Z4145,(R (R u26 (R (R Z1313 u10 10) u18 18) 26) u30 30),(R (R u26 (R (R Z1313 u10 10) u18 18) 26) u30 30)⟩,Z2258,Z2856,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1378,Z4150,Z1378,Z1378⟩,Z2263,Z2880⟩,⟨⟨(R u65 Z424 65),Z3924,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1603,Z2392,(R u57 Z3001 57)⟩,⟨⟨(R u71 Z748 71),(R Z3993 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1870,(R u82 Z2583 82),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z1076,Z4078,Z1076,Z1076⟩,(R u121 Z2096 121),(R u101 Z2738 101),Z3564⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨(R u28 (R u26 Z1407 26) 28),Z4166,(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,(R u101 Z2310 101),(R Z2909 u128 128)⟩,⟨⟨Z514,Z3943,Z514,Z514⟩,(R u101 (R u65 Z1698 65) 101),Z2432,(R (R Z3102 u92 92) u123 123)⟩,⟨⟨Z785,Z4012,Z785,Z785⟩,(R u37 Z1910 37),(R Z2641 u123 123),Z3280⟩,⟨⟨(R u71 Z1161 71),Z4100,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u74 Z2161 74),Z2771,Z3645⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3874,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u94 Z1530 94),Z2342,(R u57 Z2927 57)⟩,⟨⟨Z579,Z3959,Z579,Z579⟩,(R Z1760 u66 66),Z2468,(R u121 Z3138 121)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4045,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u101 (R u71 Z1997 71) 101),Z2658,Z3338⟩,⟨⟨Z1195,Z4117,Z1195,Z1195⟩,(R Z2221 u123 123),Z2798,Z3710⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3898,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1569,Z2369,(R u57 Z2948 57)⟩,⟨⟨(R u94 Z688 94),Z3976,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1839,(R u57 Z2503 57),(R u94 Z3204 94)⟩,⟨⟨Z926,Z4062,Z926,Z926⟩,Z2051,Z2681,Z3456⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),Z4134,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2238,Z2832,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1391 u92 92) u123 123),Z4154,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,Z2267,Z2885⟩,⟨⟨(R u74 Z470 74),Z3928,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u28 Z1612 28),Z2406,(R u57 Z3011 57)⟩,⟨⟨Z758,(R Z3997 u84 84),Z758,Z758⟩,(R u101 Z1890 101),Z2594,Z3265⟩,⟨⟨(R (R Z1102 u18 18) u30 30),Z4086,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,Z2112,Z2753,Z3570⟩⟩,⟨⟨⟨Z160,Z3841,Z160,Z160⟩,(R u28 Z1411 28),(R u101 Z2317 101),(R u57 Z2915 57)⟩,⟨⟨Z526,Z3947,Z526,Z526⟩,Z1723,Z2437,(R u57 Z3106 57)⟩,⟨⟨Z794,Z4016,Z794,Z794⟩,(R u101 Z1933 101),(R Z2646 u123 123),Z3319⟩,⟨⟨(R u71 Z1169 71),Z4105,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2187,Z2781,Z3654⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3878,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1540 94),Z2346,(R u121 Z2932 121)⟩,⟨⟨Z599,Z3964,Z599,Z599⟩,Z1773,Z2479,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z849 65),Z4049,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2022,Z2662,Z3384⟩,⟨⟨Z1201,Z4121,Z1201,Z1201⟩,Z2225,Z2804,Z3716⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3905,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1582,Z2375,(R u57 Z2952 57)⟩,⟨⟨(R u7 Z714 7),(R Z3980 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1845,(R u121 Z2525 121),Z3226⟩,⟨⟨Z961,Z4066,Z961,Z961⟩,Z2055,Z2690,Z3472⟩,⟨⟨(R u57 Z1254 57),Z4138,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2251,Z2839,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z3824,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,⟨(R u28 (R u26 Z1396 26) 28),Z4158,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,Z2272,Z2891⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z3933,(R (R u74 (R Z490 u66 66) 74) u90 90),(R (R u74 (R Z490 u66 66) 74) u90 90)⟩,(R u94 Z1635 94),Z2412,(R u57 Z3015 57)⟩,⟨⟨Z771,Z4002,Z771,Z771⟩,(R u101 Z1896 101),Z2616,Z3269⟩,⟨⟨(R u94 (R u82 Z1120 82) 94),Z4090,(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,(R Z2140 u10 10),Z2758,Z3610⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3860,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R Z1469 u30 30),Z2330,(R u57 Z2919 57)⟩,⟨⟨Z538,Z3951,Z538,Z538⟩,Z1728,Z2455,(R u57 Z3116 57)⟩,⟨⟨Z799,Z4037,Z799,Z799⟩,(R u101 Z1938 101),Z2650,Z3324⟩,⟨⟨(R u71 Z1175 71),Z4109,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2195,Z2790,Z3663⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 (R Z1547 u90 90) 94),Z2356,(R u121 Z2940 121)⟩,⟨⟨(R Z621 u5 5),Z3968,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1799,(R Z2485 u128 128),(R Z3180 u30 30)⟩,⟨⟨(R (R (R u82 (R Z911 u66 66) 82) u84 84) u90 90),Z4053,(R (R (R u82 (R Z911 u66 66) 82) u84 84) u90 90),(R (R (R u82 (R Z911 u66 66) 82) u84 84) u90 90)⟩,Z2029,Z2666,Z3390⟩,⟨⟨Z1212,Z4126,Z1212,Z1212⟩,Z2229,Z2808,Z3722⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3910,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1586,Z2380,(R u57 (R u26 Z2956 26) 57)⟩,⟨⟨(R u7 Z723 7),(R Z3985 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1850,(R Z2563 u18 18),Z3234⟩,⟨⟨(R Z993 u18 18),Z4070,(R Z993 u18 18),(R Z993 u18 18)⟩,Z2060,(R Z2698 u84 84),Z3512⟩,⟨⟨(R u121 Z1279 121),Z4142,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2255,Z2847,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z1401 28),Z4162,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u37 Z2291 37),Z2904⟩,⟨⟨Z497,Z3938,Z497,Z497⟩,(R u37 (R u1 Z1672 1) 37),Z2420,Z3092⟩,⟨⟨Z776,Z4008,Z776,Z776⟩,(R u101 (R Z1904 u69 69) 101),Z2627,Z3275⟩,⟨⟨(R u7 Z1145 7),Z4096,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2145,Z2766,Z3620⟩⟩,⟨⟨⟨Z267,Z3864,Z267,Z267⟩,(R u94 Z1475 94),Z2336,(R u57 Z2923 57)⟩,⟨⟨(R u28 Z552 28),Z3955,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1749,Z2460,(R u57 Z3124 57)⟩,⟨⟨Z803,Z4041,Z803,Z803⟩,(R u37 (R u7 Z1971 7) 37),Z2654,Z3333⟩,⟨⟨Z1189,Z4113,Z1189,Z1189⟩,Z2214,Z2794,Z3689⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3886,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1553,Z2365,(R u121 Z2944 121)⟩,⟨⟨Z652,Z3972,Z652,Z652⟩,Z1818,(R u57 Z2490 57),(R Z3184 u30 30)⟩,⟨⟨Z917,Z4058,Z917,Z917⟩,Z2034,Z2675,Z3425⟩,⟨⟨Z1224,Z4130,Z1224,Z1224⟩,Z2234,Z2817,Z3752⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z3920,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1594,Z2385,(R u121 Z2977 121)⟩,⟨⟨(R u71 Z740 71),(R Z3989 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1866,Z2568,Z3251⟩,⟨⟨Z1032,Z4074,Z1032,Z1032⟩,(R u57 Z2074 57),Z2722,Z3531⟩,⟨⟨Z1341,Z4146,Z1341,Z1341⟩,Z2259,Z2858,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1384,Z4151,Z1384,Z1384⟩,Z2264,Z2881⟩,⟨⟨(R u65 Z427 65),Z3925,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1605,Z2394,(R u57 Z3002 57)⟩,⟨⟨(R u71 Z749 71),(R Z3994 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 Z1875 37),(R u82 Z2586 82),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z1080,Z4079,Z1080,Z1080⟩,(R u121 Z2102 121),(R u101 Z2740 101),Z3566⟩⟩,⟨⟨⟨Z156,Z3835,Z156,Z156⟩,⟨(R u28 (R u26 Z1408 26) 28),Z4167,(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,(R u101 Z2311 101),(R Z2910 u128 128)⟩,⟨⟨Z522,Z3944,Z522,Z522⟩,(R u101 (R u65 Z1703 65) 101),Z2433,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z788,Z4013,Z788,Z788⟩,(R u37 Z1911 37),(R Z2642 u123 123),Z3281⟩,⟨⟨(R u71 Z1163 71),Z4102,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2164,Z2772,Z3651⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3875,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u94 Z1534 94),Z2343,(R u57 Z2928 57)⟩,⟨⟨(R u74 Z583 74),(R Z3960 u84 84),(R u74 Z583 74),(R u74 Z583 74)⟩,(R Z1761 u66 66),Z2470,(R u121 Z3142 121)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4046,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u101 (R u71 Z1999 71) 101),Z2659,Z3339⟩,⟨⟨Z1197,Z4118,Z1197,Z1197⟩,(R Z2222 u123 123),Z2801,Z3712⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z3899 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1574,Z2370,(R u57 Z2949 57)⟩,⟨⟨(R u94 (R u74 Z697 74) 94),Z3977,(R u94 (R u74 Z697 74) 94),(R u94 (R u74 Z697 74) 94)⟩,Z1842,(R u121 Z2516 121),(R Z3205 u128 128)⟩,⟨⟨Z938,Z4063,Z938,Z938⟩,Z2052,Z2684,Z3458⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),Z4135,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2240,Z2833,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3818,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R Z1392 u92 92) u123 123),Z4155,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2268,Z2886⟩,⟨⟨(R u74 Z473 74),Z3930,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u28 Z1623 28),Z2408,(R u57 Z3012 57)⟩,⟨⟨Z762,(R Z3998 u84 84),Z762,Z762⟩,(R u101 Z1891 101),Z2597,Z3266⟩,⟨⟨(R u94 (R u82 Z1107 82) 94),Z4087,(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,Z2117,Z2754,Z3589⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,(R u28 Z1412 28),(R u101 Z2320 101),(R u57 Z2916 57)⟩,⟨⟨Z529,Z3948,Z529,Z529⟩,Z1724,Z2439,(R u57 Z3110 57)⟩,⟨⟨Z795,Z4034,Z795,Z795⟩,(R u101 Z1934 101),Z2647,Z3321⟩,⟨⟨(R u71 Z1171 71),Z4106,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2191,Z2783,Z3656⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3879,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1541 94),Z2347,(R u121 Z2933 121)⟩,⟨⟨Z602,Z3965,Z602,Z602⟩,Z1787,(R Z2482 u128 128),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z851 65),Z4050,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2023,Z2663,Z3385⟩,⟨⟨Z1202,Z4123,Z1202,Z1202⟩,Z2226,Z2805,Z3718⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3906,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1583,Z2376,(R u57 (R u26 Z2953 26) 57)⟩,⟨⟨(R u7 Z716 7),(R Z3982 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1846,(R u121 Z2529 121),Z3231⟩,⟨⟨(R Z964 u84 84),Z4067,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2056,(R Z2695 u84 84),Z3477⟩,⟨⟨(R u121 Z1274 121),Z4139,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2252,Z2841,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z4159,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,Z2274,Z2892⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z3934,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,(R u94 Z1646 94),Z2414,Z3052⟩,⟨⟨Z772,Z4003,Z772,Z772⟩,(R u101 Z1898 101),Z2618,Z3270⟩,⟨⟨(R u7 Z1135 7),Z4091,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2141 u10 10),Z2760,Z3613⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3861,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R Z1470 u30 30),Z2332,(R u57 Z2920 57)⟩,⟨⟨Z540,Z3952,Z540,Z540⟩,Z1729,Z2456,(R u57 Z3117 57)⟩,⟨⟨Z800,Z4038,Z800,Z800⟩,(R u101 Z1939 101),Z2651,Z3327⟩,⟨⟨Z1177,Z4110,Z1177,Z1177⟩,Z2201,Z2791,Z3665⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3883,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 (R Z1549 u90 90) 94),Z2358,(R u121 Z2941 121)⟩,⟨⟨Z635,Z3969,Z635,Z635⟩,Z1813,(R Z2486 u128 128),(R Z3181 u30 30)⟩,⟨⟨(R (R (R u82 (R Z914 u66 66) 82) u84 84) u90 90),Z4055,(R (R (R u82 (R Z914 u66 66) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u66 66) 82) u84 84) u90 90)⟩,Z2030,Z2667,Z3397⟩,⟨⟨Z1217,Z4127,Z1217,Z1217⟩,Z2230,Z2811,Z3724⟩⟩,⟨⟨⟨Z386,Z3914,Z386,Z386⟩,Z1588,Z2381,(R u121 Z2973 121)⟩,⟨⟨(R u7 Z725 7),(R Z3986 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1852,(R Z2565 u18 18),Z3235⟩,⟨⟨Z1023,Z4071,Z1023,Z1023⟩,Z2064,(R u37 Z2703 37),Z3515⟩,⟨⟨(R u121 Z1280 121),Z4143,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2256,Z2850,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z1402 28),Z4163,(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2299,(R Z2906 u128 128)⟩,⟨⟨Z500,Z3939,Z500,Z500⟩,(R u37 (R u1 Z1677 1) 37),Z2421,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z778,Z4009,Z778,Z778⟩,Z1905,Z2630,Z3276⟩,⟨⟨(R u7 Z1146 7),Z4097,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u74 Z2150 74),Z2767,Z3635⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3866,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1499,Z2339,(R u57 Z2924 57)⟩,⟨⟨(R u28 Z554 28),Z3956,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1750,Z2461,(R u121 Z3132 121)⟩,⟨⟨Z804,Z4042,Z804,Z804⟩,(R u37 (R u7 Z1973 7) 37),Z2655,Z3335⟩,⟨⟨Z1191,Z4114,Z1191,Z1191⟩,(R Z2217 u123 123),Z2795,Z3696⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3895,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1557,Z2366,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z3973,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,Z1819,(R u57 Z2493 57),(R u94 Z3193 94)⟩,⟨⟨Z918,Z4059,Z918,Z918⟩,Z2048,Z2676,Z3427⟩,⟨⟨Z1228,Z4131,Z1228,Z1228⟩,Z2235,Z2824,Z3754⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z3921,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1597,Z2386,(R u121 Z2978 121)⟩,⟨⟨(R u71 Z742 71),(R Z3990 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1867,Z2570,Z3253⟩,⟨⟨(R Z1070 u69 69),Z4075,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u57 Z2076 57),(R u101 Z2729 101),Z3534⟩,⟨⟨(R u28 Z1344 28),Z4147,(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2260,Z2859,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486094 ok2486094)
