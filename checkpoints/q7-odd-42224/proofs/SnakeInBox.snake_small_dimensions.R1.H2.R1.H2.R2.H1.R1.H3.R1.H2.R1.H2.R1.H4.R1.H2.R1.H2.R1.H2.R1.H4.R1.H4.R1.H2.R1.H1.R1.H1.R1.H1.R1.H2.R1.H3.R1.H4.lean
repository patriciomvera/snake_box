import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2287717 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126456722931776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994520702001000833058) (lf 103367511432038939215151174) (lf 3490073)) (node (lf 1433735) (lf 132504104607889) (lf 1843297) (lf 3539285)) (node (lf 10330320810210796666888) (lf 106115691405471) (lf 925805) (lf 3506559)) (node (lf 106113677893777) (lf 12175328519692063703106) (lf 8523800631) (lf 105564391079976))) (node (node (node (lf 10000343173) (lf 123158724870216) (lf 10000343173) (lf 10000343173)) (lf 130303739076749) (lf 48934106505241) (lf 3244331)) (node (lf 14027071633) (lf 11437512784544503578646) (lf 876643) (lf 3473761)) (node (lf 1286173) (lf 4362592289) (lf 69826572574767) (lf 13422878792)) (node (lf 29140078370853) (lf 15906480325) (lf 69827243663455) (lf 11543412780))) (node (node (node (lf 1630343) (lf 15435874388) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 53332555767885) (lf 3244349)) (node (lf 46731190542357) (lf 12752216234) (lf 61029808365639) (lf 3359083)) (node (lf 4228112407) (lf 4899512325) (lf 9372026984762365821102) (lf 10200973336)) (node (lf 56628540153895) (lf 53331750395921) (lf 3195139) (lf 15033172020))) (node (node (lf 110512261177481) (lf 91880723694654925561987088) (lf 69825364451415) (lf 3424585)) (node (lf 47830433718291) (lf 35738356244535) (lf 7584161865) (lf 3252619)) (node (lf 53328528777241) (lf 1646665) (lf 1085498367919390896) (lf 10469408796)) (node (lf 1384489) (lf 132506252353681) (lf 3211535) (lf 105565599039546)))) (node (node (node (node (lf 1597573) (lf 688195) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 103367511432038389123694614) (lf 3178785)) (node (lf 2214731785) (lf 3557187603) (lf 12986944728738600517664) (lf 3473751)) (node (lf 10330573015638421438472) (lf 140200686117023) (lf 893005) (lf 11274616839)) (node (lf 123708011454609) (lf 1925327) (lf 1040507) (lf 11274936360))) (node (node (node (lf 11074117765) (lf 688207) (lf 11074117765) (lf 11074117765)) (lf 1062944631225090188) (lf 53332287234073) (lf 3375413)) (node (lf 1543675923) (lf 12819292311) (lf 6644342821) (lf 3375461)) (node (lf 86322065875085) (lf 106115624206496) (lf 69826438291503) (lf 14362402902)) (node (lf 2751766533) (lf 663631) (lf 14093884496544902529086) (lf 131952938975276))) (node (node (node (lf 22541666230281) (lf 126458199326806) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 6241820749) (lf 3408193)) (node (lf 46732801187861) (lf 104466155389082) (lf 108203214782563297027211302) (lf 3342703)) (node (lf 10805829783) (lf 112713432342661) (lf 62129856946225) (lf 10201096216)) (node (lf 88859811120685952352403462) (lf 62128917192721) (lf 3293443) (lf 102266795671606))) (node (node (lf 9887797121271134789636) (lf 106114751783085) (lf 123710025195735) (lf 3195211)) (node (lf 47832447049751) (lf 69823350956087) (lf 1925227) (lf 3375485)) (node (lf 53330676293649) (lf 48933166948361) (lf 974947) (lf 10469531676)) (node (lf 10920688686960707141640) (lf 5839151123) (lf 3326223) (lf 123157785346106)))) (node (node (node (node (lf 1597587) (lf 15435874371) (lf 1597587) (lf 1597587)) (lf 1053944579064422562) (lf 14430027926) (lf 3309863)) (node (lf 5436088337) (lf 92484965266054652776169490) (lf 123710025212113) (lf 3391835)) (node (lf 10268876937) (lf 140200551866543) (lf 131957302051020) (lf 425991)) (node (lf 6644097059) (lf 5436448837) (lf 8523833451) (lf 123156577386536))) (node (node (node (lf 7231862348606289805445) (lf 15033172047) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 14967087323) (lf 3506485)) (node (lf 10403094675) (lf 1499305) (lf 7315431461) (lf 3506533)) (node (lf 121506572181645) (lf 811075) (lf 140203907735787) (lf 15436144742)) (node (lf 95119098552483) (lf 1712335) (lf 115457101795695841518534718) (lf 12885426228))) (node (node (node (lf 79791760533807327459983364) (lf 131956428636256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737416622121) (lf 123160135155916) (lf 3522881)) (node (lf 86321931657363) (lf 483381) (lf 15503769766) (lf 3457393)) (node (lf 14966579355) (lf 56630687899719) (lf 13577312605488510992464) (lf 13892780056)) (node (lf 127005338427555) (lf 132505178579145) (lf 3482023) (lf 12214460470))) (node (node (lf 95118293049477) (lf 106114751766697) (lf 123710025162911) (lf 3178833)) (node (lf 118209782145171) (lf 69823216705591) (lf 16040960235) (lf 3473789)) (node (lf 88521357631641) (lf 99135754527527676485877768) (lf 1007699) (lf 123155772080156)) (node (lf 10920940892388331929608) (lf 48933972254741) (lf 3326229) (lf 12885450816)))) (node (node (node (node (lf 1409359877) (lf 17047249022) (lf 1409359877) (lf 1409359877)) (lf 130304007577771) (lf 48934106603593) (lf 3424553)) (node (lf 10805715081) (lf 1499191) (lf 1013431976714698912) (lf 3342687)) (node (lf 102815008792731) (lf 7084410014100092207262) (lf 69826572574827) (lf 12483354682)) (node (lf 93469629776035) (lf 14027432133) (lf 1007709) (lf 11543150636))) (node (node (node (lf 581639) (lf 16107823216) (lf 581639) (lf 581639)) (lf 7449600047) (lf 1810525) (lf 3424567)) (node (lf 29138736029715) (lf 1384601) (lf 1603340847549022244) (lf 3424615)) (node (lf 990879889489035404) (lf 46734412161093) (lf 140203773485287) (lf 17046757502)) (node (lf 30239321546787) (lf 1712209) (lf 17114579134) (lf 647220))) (node (node (node (lf 110510650499205) (lf 139654083887216) (lf 110510650499205) (lf 110510650499205)) (lf 35737416572945) (lf 69825498701915) (lf 3227975)) (node (lf 85772108734596) (lf 434221) (lf 7047274569) (lf 3391859)) (node (lf 1318945) (lf 127008023060679) (lf 13577312604388730732592) (lf 126454038577176)) (node (lf 8486285992611741450374) (lf 132505178579089) (lf 3227913) (lf 123157516910646))) (node (node (lf 1187975) (lf 132504104607917) (lf 140202699579551) (lf 3391829)) (node (lf 18143619768341) (lf 96114251527134608856825886) (lf 1941613) (lf 3383707)) (node (lf 123708011454623) (lf 936859236700815496) (lf 679987) (lf 94569274638376)) (node (lf 11342766217) (lf 12544182333624451366932) (lf 3375385) (lf 13893107776))))) (node (node (node (node (node (lf 1106053) (lf 131954281152576) (lf 1106053) (lf 1106053)) (lf 10994736881380318609451) (lf 103367511432038939215151126) (lf 3522841)) (node (lf 1433759) (lf 8855301943827497287824) (lf 53332690051105) (lf 3359063)) (node (lf 10330573015638421454868) (lf 140200686117051) (lf 7584194637) (lf 3539327)) (node (lf 123705863938193) (lf 1695949) (lf 7986798679) (lf 11274838056))) (node (node (node (lf 11074084997) (lf 126457259802696) (lf 11074084997) (lf 11074084997)) (lf 792728653582860428) (lf 53332287332425) (lf 3178801)) (node (lf 14027202705) (lf 11437512780695877238806) (lf 811043) (lf 3490145)) (node (lf 88521223397525) (lf 1441187619047604256) (lf 69826438324327) (lf 688135)) (node (lf 3020234789) (lf 15906611405) (lf 69826975227967) (lf 117659287601196))) (node (node (node (lf 1122313) (lf 16107044948) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 6510321749) (lf 3277119)) (node (lf 29138736029701) (lf 12752216218) (lf 108203214782563847118798918) (lf 3211631)) (node (lf 6375596055) (lf 5704884293) (lf 9372026984762097385646) (lf 100065759117336)) (node (lf 56628540137507) (lf 62128917192777) (lf 3227907) (lf 15435874356))) (node (node (lf 110512261243017) (lf 91882494582086001678942224) (lf 69825364418591) (lf 3457353)) (node (lf 30238650343447) (lf 69823350956091) (lf 7584161833) (lf 3449251)) (node (lf 35736342700049) (lf 44535120453701) (lf 132507124760752) (lf 100066027552796)) (node (lf 22542605918217) (lf 5839167571) (lf 3244303) (lf 109963645616186)))) (node (node (node (node (lf 1204359) (lf 1597524) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 122609976533143) (lf 3359011)) (node (lf 3288473609) (lf 3959873587) (lf 12986944728738600452128) (lf 3490135)) (node (lf 10268893333) (lf 105015911309487) (lf 892973) (lf 11275395112)) (node (lf 7084274890716363292816) (lf 1925339) (lf 1007723) (lf 13892911144))) (node (node (node (lf 11074183301) (lf 1695828) (lf 11074183301) (lf 11074183301)) (lf 1062946280693858444) (lf 1794139) (lf 3391797)) (node (lf 3422724115) (lf 12282290327) (lf 7315726405) (lf 3391845)) (node (lf 121506572230805) (lf 565315) (lf 110620845065368920025317422) (lf 15033171975)) (node (lf 3557138469) (lf 647239) (lf 14093884496544902398014) (lf 139649520484396))) (node (node (node (lf 40133852274697) (lf 131955757547606) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 6241820701) (lf 3440961)) (node (lf 46732801122309) (lf 4362559541) (lf 131407143297191) (lf 3375473)) (node (lf 12819112095) (lf 109964384813188) (lf 62129856913489) (lf 13087473688)) (node (lf 127004935774371) (lf 101553310987325458780586000) (lf 3326211) (lf 105565330604086))) (node (node (lf 95117487743109) (lf 132503030849709) (lf 140202833862875) (lf 3244363)) (node (lf 84023517438318590189256710) (lf 69823350956079) (lf 7449976939) (lf 3391869)) (node (lf 87045020344130017658339344) (lf 57729259970569) (lf 974931) (lf 109961632350236)) (node (lf 10920940892388331929636) (lf 51132995624981) (lf 3522833) (lf 126456320278586)))) (node (node (node (node (lf 1597603) (lf 15436636262) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 122060220711062) (lf 3326247)) (node (lf 5436219409) (lf 3557187621) (lf 123709958095056) (lf 3490139)) (node (lf 720660063086346376) (lf 140200551866527) (lf 130307833036972) (lf 1105972)) (node (lf 87650737709102135901454371) (lf 6241787981) (lf 8523833435) (lf 126455112319016))) (node (node (node (lf 73735) (lf 15435874383) (lf 73735) (lf 73735)) (lf 4228243499) (lf 14832853147) (lf 3522869)) (node (lf 10403111059) (lf 1499289) (lf 1603340847951921220) (lf 3539301)) (node (lf 720662262378037388) (lf 1614019) (lf 140203907735783) (lf 16107044871)) (node (lf 95119098552453) (lf 1695943) (lf 140203773386943) (lf 548916))) (node (node (node (lf 79791760605864921497911300) (lf 139653010145376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695688745) (lf 121510666272924) (lf 3547567)) (node (lf 86321931657349) (lf 532533) (lf 130857387475110) (lf 3482023)) (node (lf 12819095703) (lf 98530627489893313900199942) (lf 13577312605488510992432) (lf 10201235480)) (node (lf 127005875298467) (lf 114912724066449) (lf 3514795) (lf 13893025846))) (node (node (lf 112711552966797) (lf 97318390276241) (lf 140202833862815) (lf 3211601)) (node (lf 6715326495144419672198) (lf 69823216672815) (lf 15906726059) (lf 3506557)) (node (lf 106113677910173) (lf 99135754527527676485861384) (lf 1007667) (lf 126454307012636)) (node (lf 10920940892388331913224) (lf 51132995510293) (lf 3211543) (lf 13087801408)))) (node (node (node (node (lf 2483101701) (lf 13422420040) (lf 2483101701) (lf 2483101701)) (lf 95119232770189) (lf 48934106603545) (lf 3457321)) (node (lf 11879456905) (lf 34638307581975) (lf 123709957996704) (lf 3375457)) (node (lf 102814874558611) (lf 9371810785588483047582) (lf 62129856929839) (lf 12885426183)) (node (lf 1351717) (lf 14832771277) (lf 893021) (lf 100067101294636))) (node (node (node (lf 1122439) (lf 17047347326) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 53332555817045) (lf 3473719)) (node (lf 46730922074131) (lf 105565331456152) (lf 1603340847951675428) (lf 3457383)) (node (lf 2214846487) (lf 5167980613) (lf 140203773452463) (lf 85772107743256)) (node (lf 56627600613411) (lf 53331750395977) (lf 140203706269886) (lf 1695796))) (node (node (lf 110511187370117) (lf 62126769446953) (lf 69825498701911) (lf 3342663)) (node (lf 1237015) (lf 434205) (lf 7047274537) (lf 3424627)) (node (lf 35736342749209) (lf 7896134315035445444742) (lf 132507124990160) (lf 131951596797976)) (node (lf 8486322021408760414342) (lf 132506252353737) (lf 3326217) (lf 126456051843126))) (node (node (lf 1302673) (lf 132503030833297) (lf 8265145767599913156766) (lf 3424597)) (node (lf 13745439023113) (lf 96114251522628260181950494) (lf 7584194667) (lf 3408255)) (node (lf 88521223381137) (lf 110514207752328) (lf 13651140118577370775602) (lf 11274715176)) (node (lf 11342749833) (lf 12544200348022960848916) (lf 3408153) (lf 12885590080))))) (node (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 103367511405016791359471638) (lf 3195163)) (node (lf 927837191354318982) (lf 3691421747) (lf 53332287299617) (lf 3408215)) (node (lf 10330573011789929414664) (lf 140200686117047) (lf 7584194605) (lf 10200743943)) (node (lf 123708011454621) (lf 1794253) (lf 7986798647) (lf 13087604776))) (node (node (node (lf 13221568645) (lf 131954818023496) (lf 13221568645) (lf 13221568645)) (lf 1062946280693907620) (lf 53332287332377) (lf 3309873)) (node (lf 7674638256168252833928) (lf 11437512784544503480342) (lf 6913024035) (lf 3514795)) (node (lf 88521223397517) (lf 12953575601) (lf 61030076833839) (lf 1106004)) (node (lf 29139809902597) (lf 14832738445) (lf 69826438225983) (lf 123156845821996))) (node (node (node (lf 22541666164741) (lf 17046683732) (lf 22541666164741) (lf 22541666164741)) (lf 16040452267) (lf 53332555767837) (lf 3350935)) (node (lf 46730922074117) (lf 104466155389082) (lf 108203214782563847118798886) (lf 3285391)) (node (lf 6375858207) (lf 5704818693) (lf 9372022478413690945710) (lf 102264782405656)) (node (lf 56628540203047) (lf 53331750363153) (lf 3252619) (lf 16107044916))) (node (node (lf 6198790635083801870468) (lf 91882494649641645491191824) (lf 105785658228184424664121374) (lf 3490121)) (node (lf 47832447000599) (lf 35738356211759) (lf 7047028777) (lf 3187075)) (node (lf 53328528744465) (lf 40136939708425) (lf 132506990543024) (lf 102265050841116)) (node (lf 57727112241189) (lf 6107603027) (lf 3260687) (lf 12482936890)))) (node (node (node (node (lf 1335431) (lf 15033172035) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 14899929286) (lf 3309861)) (node (lf 5435957257) (lf 3691405347) (lf 12986944728738332016672) (lf 3539287)) (node (lf 10268893321) (lf 105015911309471) (lf 132507057873069) (lf 11543085063)) (node (lf 1335331) (lf 1053962173398220994) (lf 1007707) (lf 11274977320))) (node (node (node (lf 13221666949) (lf 14362001487) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 6376104027) (lf 3424565)) (node (lf 3422740499) (lf 104465886920854) (lf 7315726373) (lf 3424613)) (node (lf 121506840682645) (lf 581699) (lf 110621361574202983892762670) (lf 15033491552)) (node (lf 3557072901) (lf 778319) (lf 14093884496544365527102) (lf 12214255668))) (node (node (node (lf 40134926016521) (lf 139652339056726) (lf 40134926016521) (lf 40134926016521)) (lf 8781505959783715651750) (lf 123709890977949) (lf 3473729)) (node (lf 83417800140907063963435012) (lf 532539) (lf 15973802182) (lf 3408241)) (node (lf 10671579287) (lf 112163408068740) (lf 62129856913457) (lf 109961363914776)) (node (lf 127005338443943) (lf 101553901283135817486237712) (lf 3350935) (lf 13087719478))) (node (node (lf 95118293082253) (lf 132503030849705) (lf 123710025195679) (lf 3293515)) (node (lf 84023517546408279781031942) (lf 69823350956063) (lf 7315742819) (lf 3416479)) (node (lf 87046200935750735069642768) (lf 99135754527527676485877828) (lf 974899) (lf 10469670940)) (node (lf 89464347790445215167578120) (lf 46734814781461) (lf 3178773) (lf 131953878499386)))) (node (node (node (node (lf 873787397950718084) (lf 16107044931) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390292645) (lf 122060220711062) (lf 3375401)) (node (lf 82209907429036952849055752) (lf 3557072917) (lf 1013431976714698912) (lf 3211615)) (node (lf 1269787) (lf 140200551833775) (lf 1957999) (lf 12214255623)) (node (lf 11208532131) (lf 7315529805) (lf 8523833403) (lf 131952670539816))) (node (node (node (lf 188423) (lf 15436734566) (lf 188423) (lf 188423)) (lf 4228243495) (lf 14967070875) (lf 3359031)) (node (lf 84672462880915) (lf 1581225) (lf 1603340847951921188) (lf 3359079)) (node (lf 990879889489084564) (lf 1630403) (lf 132507192058031) (lf 16107233392)) (node (lf 92370051022980) (lf 1827023) (lf 17114710238) (lf 1597492))) (node (node (node (lf 84122371432581) (lf 131956831289446) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446959) (lf 1826911) (lf 3178821)) (node (lf 85772108734610) (lf 532525) (lf 130857387475110) (lf 3539313)) (node (lf 14966579351) (lf 98531217785703672605851654) (lf 13577312605488510795824) (lf 117657945423896)) (node (lf 127005875364007) (lf 132506252353741) (lf 3547567) (lf 12214501430))) (node (node (lf 385041) (lf 132503030833321) (lf 140202699612375) (lf 3342673)) (node (lf 7896026205551422750854) (lf 69823216672799) (lf 16040943787) (lf 3539325)) (node (lf 123705863954589) (lf 114912455614601) (lf 811091) (lf 131951865233436)) (node (lf 11342766245) (lf 12544200349672429731908) (lf 3277079) (lf 109964048269376)))) (node (node (node (node (lf 2483200005) (lf 13422461000) (lf 2483200005) (lf 2483200005)) (lf 130303739125925) (lf 53332287348809) (lf 3522857)) (node (lf 14026940553) (lf 11437260579116744491030) (lf 123709823778976) (lf 3408225)) (node (lf 120409073885339) (lf 1581121) (lf 69826572574823) (lf 12886007872)) (node (lf 2751766563) (lf 15906513101) (lf 208915397443676) (lf 105564659515436))) (node (node (node (lf 1237127) (lf 14362001492) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 6510321755) (lf 3506487)) (node (lf 46732801122323) (lf 105015911211163) (lf 1892455) (lf 3506535)) (node (lf 4228128799) (lf 5704851525) (lf 9372026984762366017742) (lf 92369177608216)) (node (lf 30239724216359) (lf 62127843418185) (lf 3162371) (lf 688180))) (node (node (lf 110512261111941) (lf 62125695639569) (lf 53332690001951) (lf 3375433)) (node (lf 17044108140563) (lf 11658630516849915559964) (lf 62129454243881) (lf 3506547)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 132507124990128) (lf 139648178307096)) (node (lf 8486322024707362447494) (lf 123709085524113) (lf 3178765) (lf 131953610063926))) (node (node (lf 1433745) (lf 132504104607913) (lf 9371954918371161129118) (lf 3473749)) (node (lf 18143619751945) (lf 106115691405495) (lf 7584194667) (lf 3441023)) (node (lf 106113677893785) (lf 114362699792520) (lf 8523800679) (lf 100066832859176)) (node (lf 11879653513) (lf 12544200349672429617172) (lf 3424537) (lf 117660629778496))))) (node (node (node (node (node (lf 1335429) (lf 13423370312) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 103367511432038939215052822) (lf 3277083)) (node (lf 1187857) (lf 3557187619) (lf 12986944728738600517712) (lf 3424599)) (node (lf 10330573015638421454856) (lf 140200686117039) (lf 7584194637) (lf 10201653272)) (node (lf 123705863905425) (lf 1925325) (lf 7986667575) (lf 109962437656616))) (node (node (node (lf 10000375941) (lf 139651399532616) (lf 10000375941) (lf 10000375941)) (lf 1062946280693907596) (lf 48933972287513) (lf 3277107)) (node (lf 1204243) (lf 12819292327) (lf 7315677221) (lf 3539297)) (node (lf 121506840682651) (lf 12953460897) (lf 69826438324271) (lf 14362001415)) (node (lf 3557105701) (lf 8707854109071898083468) (lf 14093884496544902529118) (lf 126455380754476))) (node (node (node (lf 40133852209157) (lf 123159664394326) (lf 40133852209157) (lf 40133852209157)) (lf 12819226791) (lf 6510321741) (lf 3375425)) (node (lf 46732801155093) (lf 12550750362) (lf 108203214755541699262988326) (lf 3309935)) (node (lf 10805829787) (lf 97926090784102505085681668) (lf 1974385) (lf 105563317338136)) (node (lf 88859811084653856798556166) (lf 62127843385361) (lf 3260675) (lf 17046683700))) (node (node (lf 7379454317793297612932) (lf 97318524526761) (lf 105785658223678075989245982) (lf 3162443)) (node (lf 47832446984211) (lf 35738356211743) (lf 62129453998121) (lf 3219847)) (node (lf 53330676293657) (lf 44535120437257) (lf 1007735) (lf 105563585773596)) (node (lf 57727112241161) (lf 5704933395) (lf 3293455) (lf 117660227125306)))) (node (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 14899929238) (lf 3211559)) (node (lf 3288604689) (lf 3691405331) (lf 12986944727638820388896) (lf 3359067)) (node (lf 10805780629) (lf 140200551866551) (lf 132507057627309) (lf 11543830572)) (node (lf 2617548835) (lf 1679437) (lf 1007675) (lf 117659019165736))) (node (node (node (lf 13221798021) (lf 14362992726) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 104576584825608357357961242) (lf 3473717)) (node (lf 10134659219) (lf 1581239) (lf 7046996005) (lf 3457381)) (node (lf 121506840682637) (lf 680003) (lf 132507192090855) (lf 15435874311)) (node (lf 88253503491431971867082756) (lf 909391) (lf 14093884494345342271550) (lf 12482723892))) (node (node (node (lf 40134926082057) (lf 126458870415456) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 123709890863261) (lf 3506497)) (node (lf 83418980732527781374738436) (lf 3959857197) (lf 15973802150) (lf 3441009)) (node (lf 12819095707) (lf 1630279) (lf 62129856716849) (lf 10201194520)) (node (lf 127005875314855) (lf 123709085556937) (lf 3449251) (lf 109963377180726))) (node (node (lf 112710479126669) (lf 132504104607919) (lf 140202833862871) (lf 3342667)) (node (lf 118207768879251) (lf 34638576148511) (lf 109412288176133265261609002) (lf 3441021)) (node (lf 87046201075363972919820304) (lf 99135754527523827993837576) (lf 1007715) (lf 117658213859356)) (node (lf 10920940888539839889416) (lf 51133264076869) (lf 3277077) (lf 139650460008506)))) (node (node (node (node (lf 1089541) (lf 17046683715) (lf 1089541) (lf 1089541)) (lf 97318390292621) (lf 53332287348821) (lf 3408169)) (node (lf 14026940557) (lf 1387137825643986964) (lf 123709958095008) (lf 3318163)) (node (lf 10404224882845128286226) (lf 140200551833759) (lf 62129856929895) (lf 12214919222)) (node (lf 11476983971) (lf 6241755205) (lf 1007725) (lf 139649252048936))) (node (node (node (lf 319495) (lf 16107044943) (lf 319495) (lf 319495)) (lf 7449468967) (lf 122060556427418) (lf 3408183)) (node (lf 1220629) (lf 1581209) (lf 1603338648525766692) (lf 3408231)) (node (lf 990879889489084556) (lf 1613893) (lf 140203907735727) (lf 17046683655)) (node (lf 1368103) (lf 1958095) (lf 17114710206) (lf 13422362676))) (node (node (node (lf 92918464454789) (lf 139653412798566) (lf 92918464454789) (lf 92918464454789)) (lf 62125695672361) (lf 53332690034775) (lf 3211591)) (node (lf 83572884127876) (lf 532509) (lf 7584161895) (lf 3359091)) (node (lf 14966841503) (lf 98531217821735768159698950) (lf 13577312605488242360368) (lf 123155503644696)) (node (lf 6715398561535624495238) (lf 123709085556881) (lf 3178761) (lf 117659958689846))) (node (node (lf 9961593105864873607174) (lf 106114751766673) (lf 140202699612319) (lf 3375445)) (node (lf 1253401) (lf 96111964126363120197550110) (lf 130857723322538) (lf 3359103)) (node (lf 123705863954585) (lf 114362699792580) (lf 811059) (lf 139648446742556)) (node (lf 11879653543) (lf 12544200349672429731860) (lf 3326231) (lf 12885549120)))) (node (node (node (node (lf 4630683653) (lf 117661166649416) (lf 4630683653) (lf 4630683653)) (lf 130304007577765) (lf 53332287348761) (lf 3195179)) (node (lf 11879587985) (lf 11437512784544503578662) (lf 843875) (lf 3440993)) (node (lf 981871590655615122) (lf 4362592305) (lf 62129856897071) (lf 13422362631)) (node (lf 3557072931) (lf 14832738501) (lf 2089087) (lf 109962706092076))) (node (node (node (lf 1368199) (lf 15033172052) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 6241869909) (lf 3522871)) (node (lf 29139004497941) (lf 104466155389082) (lf 61029942616103) (lf 3539303)) (node (lf 6375612447) (lf 46734143692805) (lf 8855513644349823500462) (lf 94568200896536)) (node (lf 56628003282983) (lf 62128917192781) (lf 3187075) (lf 14362001460))) (node (node (lf 110511187435657) (lf 62126769446929) (lf 69825498701855) (lf 3408201)) (node (lf 30238247673875) (lf 1564735) (lf 57731273269289) (lf 3539315)) (node (lf 53330676293663) (lf 8486466157489704943750) (lf 1085498367919390896) (lf 92369446043676)) (node (lf 8486322024707295297670) (lf 132505178546321) (lf 3162383) (lf 139650191573046))) (node (node (lf 1302663) (lf 132503030800529) (lf 9371950412022486253726) (lf 3490133)) (node (lf 48930482233353) (lf 106115691405487) (lf 893035) (lf 3473791)) (node (lf 123705863938201) (lf 114362699776136) (lf 8523800663) (lf 102265856147496)) (node (lf 792726454291169416) (lf 1761367) (lf 3473689) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p2287717 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf0c3fa83c9077e0ee428089730fee1fc438d806303da0b442ce87e10ae6159c2b785890b1a162c40283810cd619a437086e70cb2170c2ec85e10376255c33b86790df21bb431a86830d6a1a74366854b08aa11742dc807705be0c3c3e5867b09ae138c1aa878110b6225a33dc553045a0a7a2a5c3e30912100448483550276135c2628077045a154a0ddc3e30a021fdc3f8871b018e02f406582950e8e014400082b90f02138c35586ed0d0a185c0f981ef04a606ec03b835508ba10020f6c44307c614043fb87f10e361ba437586ef0df21bb437186830d9a19ec356895707ea031c05e80cb066e1d1c15c878109c6069c2a984b504a615a425180010b820ddc373834f0bc2100422e807680c71fec22183e30f620f0c3fa83c9077e0ee428089730a2a152c2a7896b0d561bb434281ed0cfe1a9437986b105a216743f085670ade162448484b5096620140d383370b6e1e04031830f0e8e03943e541ed8ff61ec428086ab0dda185c221895707ea032c19b81ec92e7105c3fd496f8ff61ec43ff896f100525c616887e092df110c1f1850112de138c3c082b90e8e031c4ab86770cf219fc37c86ed0d4a18d434e86f3090e0b442ce845508b61f842b988050b720b7c187894d0f9525be22183e30a021aac376869d0d9a121c2a8851512d525b61a7840492d7115422d85b51009225e15c874683db1fd428087f70fe21c6c063874700c61e040d388970dde1b8c35684b5093e2004267837f036e010c0f648978a0216742c6858b112e0e04028866b124b1b842ec406380c60dfa355c4430cf21aac37589570b3a0a5449246878a6613322e7c4890b9e1a1a4b4c8770c29259e44a83f692cb0b4c402466f8cde0e0244bc1a709c607ca315c425018e110c08488970c55258e0f481b70559258624f84db123a24e425a495f850a0a8a1b8c3c506e1257634f848e92b70f8c20c833d07f2256646684b292af110c1fb49558ae20fda4a9c0e301be21c24a8c1a7129f0a1414b4883867a220a315c62b0cf2232614b857907ed186e464861a929b03942c382a0857f046415f494b86a2131a4a4c27704d20212130c2610c47188c03b48d38c0612ca357c59d0c07234c35745fd8dc617f22eac5d50c05251e2f08076928b127c26145d18ba2186a4a1c0770ce21b942ef46198dc61862495c0c1125522b6456848e92830f0c247493f836e0d3c268493d8cd60e0249dc8970cf124e646286169107127c25946d7893e0f8c2c183f9110619dc37c86d68907120c0814937867a138425d4935808607ca499c42502ce040a498c4b70aea0fe2497c423125d230619e88c0925f0cf41fe492b82c224aa496c4271257013c0844929818e0fe2493c07304551806352860090e721cc2fe49258ade12d2491c4e707860dc2490c58503820a7a48fc035006e0a8a48ec4db038207aa48dc1c109be07ba48cc6f90d05245e17e82c28c8702c4219811e85f701dc17d85ed8bca1b1432140cf8002033c2de86e50bd9132e26581fe922b11a4206491390ea1ba2136c26d01092446140826f0109199e1ef80848b7f16fc3338380921f127c25a490d89e2150412582450581242e2c082e90a3a137442e490987c6100a2d7c36f011a0db22d6c5af0ace16b2483c56d0ae616aa482c53704da158a481c17d02fe1ffa480c6ef11ff1b8c33d48fd8b020bc415048fb89f2089a47cc30b010a23de08c830d05850c2e102830a91eb0f9421f83fa91e719a41c0430b86160b02478c7c9059e1e6a477c31106260212476c46f0b7123ae10382c68b9b17dc1c085cd0cdd233e17f88ce91d3116c2d548db85860b1c0a588da91cf099c04248e5879e1272471c30706120212470c443091d22c645886b491bf22541fc48dd85be0b0a46dc2430109236627c855e91af14cc2db48d586b21042469c6d30de10c1618285b691a30ccc19a837a919f0c0404248cd8d5e1b4c33e48cb847a052c04248c98ba218ba463c6cd118b1bb435548c386060b0a1ccc37d06f60e641a645cf8b9e1a7a460c3e307f122ae1ac84d08c0b1b9c30247a9915619e213ec27d04e209d4401427d8f3a09f43d4461f8dce187a405c80b002922fe1ed837c917b1c94415808491771b8c35648b98dee1a6a45bc2a3116b21d430a48b382a2047a458c6f90d9522be03b83810bc21b9c33448ad8c9e1a8e35286a291571bb434e48a990fe1b32453c6f70d951ae637186b88c7f175431f46f78df21bda452c6b90dc61bf2451c14d016603ca450c4550b4d227e37e86398dc618e244ec6fd11371b8c3434899829e10da319c5d50c65225e37685fa910b22143fa48958ba618c2449c6d70af5175e03b80530bbe1b942eb489182320b0a447c06d0455223632d85e980ee17342f4488b80da0292444c19703bd221e0bc81890109221616987b691070f8c2bd45d38ba619fa440c043014921fe37686ea90fb0f8424c487b8b0a127c0d181c1096a131443cc6a910ef1be435a48758df218d2439c6e30c9521c600080770b821b9c2f045c5800217142e1486f8c5e21b636986ae8ca31754328486b8dda19e2434c0010702170c370866a88a70e2c229462d8b9e18b2433c3e104fe158a432c6350541218e376862a8c47177c372862290c30af4113485f830605d4042485d838213142bb829e90b7161c072841f0809147e0e2851f0989) (ReplayFast.packedGroup 6 0x27b617582ed0b91234624f84db09691116060844513da23424f7c8c50cbd27b62fd886b125d26ee3dd89ba93d7068c25a49e98fa6004c00480110d8124ae12d816712560c8a4f3c9190bf12796463855293c71094060844507ed24ae32786a30c9619842fe892a93c31344155841093bf02f4065886893bb169c44e840093b70cf425b43bb878a0eec4e348e98afe23a24ecc57d0a3a16a24ebc5c90cb20d524e8c5850382136c4e8448381ca0f8c21286290c62246430085d30905275633086ce93a707044e8c49f098d273e1ac837b008613440db81ee939b0d642688411036e036c14e44838c86120c1fb49cb89ca0cf449849c98e960a5a4e3c45908be22ba4e2c04902ca04224e1c04f09ce07ca4e0c1090206012447e49bf808a07ba4dec3e707ed26ee009801100121a924dcc0130022002435d49af8b0206f4290829f1357227c2d4498d877e22ba4a9c4e5135524ae0b38425009e139c1e1892d06e60fcc24749238dee16a248bc35906f1243602789228db7004c36d4819837a2062479c94d0c860b7c22a85b8903306e447e433f867e0ff2409c3ab111a0d5a407c581053d05363c4878310e102ce0a680b301e9202e0368222900f095427e88ae8fe70f842b247cd8a7213da3dac2770f0b0f74052474b90c618da396c30f05911c9608e89168df30a1c14485c4861b046418682c48ddb0c3c16046e780ae0292134c26904ee0afa372c5010f290afe46782bf01091b8e21982c68dc3069c3af46df850a0a8236ec285053d1b6e00886968db31714284893c8da7089c111850d002600240da46d18ff2082c00487f9040e082c00886ba8c87161c32140158e5a0052362c7070d891b0638b86c08d771c7435d46a58e261a9234bc72510151a4e39886968d231ce434946458e161a4229fc7210c890e3601f853e866b0ecc19a435b87660d6a1aec3b306b90d5e1d5835686ab0eac1aa435387560d4a1abc32d06ad0d56196835486a70cb41a9401380260e32004c00907190046008838c802b203c00a46c58e960052360c7cd00291aee3f980148d4b1ed400a469790260052349c81900291a463c280148c8b201c00a45cb8c8a172a309c6450c2517de32285f68be319142f845db8c8a176a1c0c697070101de34b807680031a5c00045c78d8a171a32cc6e10cb1194e37388f28b831b9c2e045df8dca177a04ac65301291876329861c8c171b8c30546618dc619822f5c6ed0bd5178e37685e28bcf1a942f3468b8d4a1a2a332c6a50cc91a3e36986d08cdb1b4c35d46638da6198a277c6f909dd10be37c842e83271be40c9457b8dba15ea313c6df0af5182e36d857a8bd71b642bd44ef8d8213ba217c68f085d179e349842e8bc71a4421743818cda0e02148c6270521064e3058192812b17ac04a40778bce01da2efc5df00ed17262f180768003172400045c78b8e00022e5c5cb00010d8e20e83628d57096c4c643178d560c5a47ec03512a519a61d7866891a3108c4954889876e24321ccc8d1073121ee26d887a8baf00cc2eb4643883626ba28fc5850a3d150e14588fc839300dc0e441c7806e071a1e6c3a9079914ae1d7852a8a5b0ebc2964467875a119a232c3ad08c90d1e195834680a700cc0294051806601421abc03906ad0d5601c835486a700e41a943cb87520f2a076c03501d903ae01a80ea80cb00ec03240f5807a03d2079c03d01e514fe120888883bb00fc0ee41d9807e076223ec3b70a7d075e01f81d683bf00fc0ef434b876a11f2199c333069514f61db853c8a830edc2a0447f876e150a23dc3b508fd0d7e1da847a866b0cd41af435b866a0d6a2a2c3b70a89076e01f81da86bb0cd41ae40678076019a107c245041d04ae0958642914700f445149b78a3a26d624f84c4936711bc24b49b186b213324d7c3e301ca100a4d6c5f50bcb179403b45ed8b52154c12985a70aa6051412e82f78bda0bda2e0c5c1000126ae19e836e935307040f749a781b61042465c09f1195224e37c889284d709ec1358084934b081c160420984120662334c3810a5619a437386c293470af411149a188aa10321d2c3a3074a089a4cfc20b058126760d3873c9337021c4574995932a26123b2c2db05a21d924ccc46308c222ba46cc5a90b3a145446c499792fa0fd24cac303112224424c9c5330ab91826304807686c7121c1b1840082d701dc0b586098bbe1b9430448658df221924c8c3590825263e06d804302252636129825d05f30be42f6c5ed00ed179636285e4911709e40c0888a93170e8c2284989850a24824c3c4330585222e1ef888a92e701b40994317862e25ca1a6c333069926161818328930714cc2b1498191c60214134832892ff0d64206461b852e186c0f5497d8aea0fb425b497b81de103a4bcc3e307ed25de28a856292eb0d3c37549738ac615941d184f1071925be16f85150b5125ae218840c9143145445046eb866e0dda35ac03f0082134a356c46f08190c5e199833506ed0c5618a83170109114e1c384528d570edc1d885628d0715a425a467f869e19ee1f184048cf3073429d84ce8cd714cc2da463581b61154207420f89ea083a2f0c1b1040e088a0e5c1b10396081c0cc45d9839a170e29a84ce8b7b1bbc2ce454b8b1216aa0f6c06d02f604e2031c7ff12e6200c031896e83771b942de800080c71fec22183e30f62)) (q (ReplayFast.packedGroup 6 0x20fc20f883c95cf109420d884695cb1d4c3ab84170ea92b8e197832b07f52b8623585b895bf00941a64add85b60b4c3b34adb889625e2526ca4d0eae20fc56cc7911537109c2728a9a80c7018c3fe4ad785a21f020e7c1cf099d2b563d4848695a7090c12381988e8b1d141514a4192aa1672144c1a7051202e414b465587f215d42594347894229020ddc1bb0caa0d1a568c53b060e16da567c231045a1312566c19f0b892b2e0d384ba950706045414aa78a5e26c254cc52f099d2a5e13a8926950705cc042466793061c643334a45811602342ac477f88de16d238cc5330b6a055c2db46958e321a543bf49f78686293a438c4d7154d201e37b8a448a0f097c28388068d2b0ad454b44658d2a11923f3c16504ba041c2ac868f0bfd1f8e0de81b910e11d160f181048e332a643e487450fc603942c38a830e321fac3f287af0836031c4a8862910ea2464151893f0cf51f8e38c87eb0e8a2a643e481e101ee1f9c3f287af018e2544318862f0ba621b44fb87e315670d6446a8a5f081a003c53ac15501e521be0728285151e29d4151471989b61ebc38c87e48fdb16242ce47198e321fb454c87c90e8a031c4a8886f121d1c6654c87c9050a2acc0e08585097a1d140f080f70e322b2c3f3833501ca026415187e90c6e107c4358a8f0fc92b2e54c87c9050a07042c287450fca127c06389510c5221d443b82a3098e2b2606d8ac7869e1042559cab30fc52a0e54c8a830f912b162c280e508420d4456284050af215d41518a67098d2b162c2868d0d1218fc33682a30aee131a561c1530b712b0643f86a30b3a123c1ca83cc957f059c55ec4250886122255dca65128d02661ed837706fa009403280990136295c24d8ab988620c5a45cc5ab11721222559c4df15652ade27f819d10d12ad62c280e506a219ea559c7450fca1ebc2138a9a93fb27f42d44ab183e222d41524aaf820a2ab605d80c50b8127562ac89d506e52aae17382e50c7e18740f781f10352067412c88fd128e2aa653282a2954f276428e89fc954b12cc4f7836c8e8b1d1415b8a9695471adc550c86b07e92a7e2c281c112360d94263445788ba115c457490f8a02069c4874a9d8ade16724b3c57112cd2a6e19e888c95330abc54bca630fc12a5627181a703d52a4e17582ed115d2a462908519115d2a3e1f180c712ad13ce11184f30421294e529837286c71a8c1b183f4928b135c2be851d128926de26b89b6891b0f0c2464a8d873e0d32545c54f131a16442d44a7b8c7a18e434586fd14f50a5630c85fd02120a540f947a98f520fd2542c59115092a261f18400950f286c1004a858b2622ba4c6c3c913192a0e14287ae9503039420f894d0af2100a25cc575097129fe43b84c294fb15942ad823f0a8923460d388d094f7100c2b888e8887710ec22089de94f30f0c2738556927724ec49940d982ce0c8a06ac0d5000a036253bc3e307ee100443586848907031c241895094eb174c31e488d818e2232539c40313ce040a538c4dd038214741518a67098905860b081029387096c4e14a63859a298a537c68f0c9929b612382490b6d29ae19e84e5125e233425d4a55835a0a5a46fc11b058509fe4a68a550c8509b613f826c911b069c44685770aea237c14b49fb86a6196449e488d834e27ea0dfc4c5098606fc446835294d30f6c1bf4a678cda18ea282c5730b51095e0d182570a0a2582532c28d051e1702443c53708de221c24d45cf884a173c3214a6385a61eba530c279065127ce2bf89190dee10044f985a68673108c1fe8a03067222ba4f5c50b13d5297e26884cd0492075a52ec3f914b724ec0824a59867a1394259857507e9295e1ed849c94ab1a2c31e40f987c6106c221859d0dd21bbc379891911fe1a8c1fb80f9018e1f1a078c0f111a9293e2128443149e1672529c6630cf925e620d897891c310941e4816511c103e622183e30afe116c4ab840301f21222528c42512ad293e37788ff07f929364108359108d292e07d82a2949309dc4474a4787ce0fe23dac06d0f69291622a854a827704ec0a18488948708c433442ef8516038c177451b84a6146a520c93d0946171251fc1d3099d24c6462886b068a06a44984a3d859a0b443d84a3b80ee28e63128264946f0f941fa45278a4e16a251ac15d01c6041a519c04f06dd28c628c85a8945f1124283859c945b0ea41d68486923f247c38a4a2b87520ebc2a84a1b8946286a514c5170985206614f88190541289e02281a903e5289602481c903e1282e03983a68a37146c2a942ef85de0a82281c4fb1416140c3294a2381760fe24a1c943079520ae2a9851509ed1b6e41586da9443093c1944a1f85be16da50ec2f505e6251a50dc19d0969286602481630211285e21d8488894b12942634a15806a00cc0834a1387520ebc2ab439387260e441fe439787ee0e5c1fc4a1187ca10b41fb442f87ca10ec22c842e941f04f409f85aa82df18240b74a0d875e0eb42d34a0b89f612ec1a1865294131e2c0048013002219124fbc0c7034e27da503c51d0afa169a502c0b101ad13ee27d84a10969280e1f2843b07ed280628c84fb0aa527fe041807b050527f645385528db7002436d49fb896e1acc35886330ba60a5c2bc892893f306dc06d82ac93731fe44dc49f7884e272a4fac035006604124f9c34f0a2a13324f8c66d0c5d) (q (ReplayFast.packedGroup 6 0x1b0c43a86cf053e154c0de852c91cb1ef435784cf0a2a22a45ae844f11c91abe3de850106661edc1d3893708721aba5c9c207001a2d4c113826903622d444ff8b4b13492e3e20d8b8e97230e8c09b4b8f87c603942024b8d8aee15a414f4b8b85be26925c4c8770dee2514503834f134118d631a85aa8a8308fc2a04b878e8e2a6c3fa4b858e821edc3de892b0f8122d648e88b513112206113822309f2066c2ac81f3077222025c1c86310fe2e064a8859d016e10e409c4b7f85a61f2a5a9cb531349239e00685e104e6239a5bec227044613e40cd84b496f71e540d387c496f32bf45bbc80516eb0b4c3e34afd8b12276457e86fa96e71dec5b8c2d30f012dbe4008b6d8f621f2c599890e96d71f0c4a887da96d30b4c3e24b678f2a1e5c438879296cb16244ec4b638f8a096c3bd4b61829e232c11e80850136044c15480b296a3081c16082c7029e2d4c00688eb04d62d443694b5f8b1223a25aacb5506452d763e08b5b85a61ffa5acc7cb16af0a144a64b5582ce2c425a9c207001a23ac039806d0026233c47782c7029e23e418d8ad30496088427b4b51840e00340d8880b058e2b4c0a780848da7089c28786d2969708f45a54b4d969a2d3e26d84e310a92d363ca84d70f252cce1428b3312412d2e134831a83a3140425d4197832a065c0e8880b057d0dc60268370901f0bc440748eb823a23aa498c0c5126126f605d89bc9683097412989c693d30c0c16049e585fe0b12360c51d13c904b63d687d3025a060438b89e9119e1b024f4c9e916812c162b1839d0ab927a609687170fa62a0c0b98911160a0814162811d024a27a4113412d960a29845a08b0504f204b438b87d3119e01b409b8861023a27a6287850d13d12d2615b80d6968f110c1fe4b058f360b643d6412d825a1eb2520c071045518262d582390b4d08360b28049020d04be17f820d058104b65828609025e04b413c8a610d821c5c3e988cf00da04cc4308433074627a2304c12f0c1123c63ea8a9b0f9d1f2615b80988c131c5c3e982d105b21f243cd827914c214341058609119d04be38b87d3150605cc48881850fb205f43a1812702b210e43ea8425018e04bc27c82110d3a123c1dc85630496091416286c185a21f22108c86b10fe2902097c7170fa62a0c0b98911024e04bc2ae824b048a089c16288f0826321ac464412d8f5a2c145a0821104f204b409887170fa6265436082270456081c15a81b48d831f7c27c83a30a1a27a42c486e30862113410387d50fb21b0406880af0e8603e420787d6842309e409681310e2e1f4c00380d3005600843d687430faa08ac111850d14c2090c15a82110efa233c54d888b0f9d2d161028222968704741614b418f920b443d6497b88de25ea304c06d044d05b6304816c967f24e449b4ae3893e16040e084db098e1afc35c863f0dfa241c4904aab838216140278aab15c52a7e0d3849f050a16140e082a30c6e18ec46285d10cda2a7c25b493589b6127c0d385d110da234425b84f9066e15941bf824f12692cf61ac8a5e9673102c2da49f189b627c2599c63f0d652c961618b33058d27c624f8585038225444f884c695c707042c2804f0c7e187449082a5123607c414681a904b2094447e452f8416143429784f69517047421b43a987522a2a4fdc07d16491f9e02487e6910f0edc443432d865a27ea2f6ca0d0bd90ce65718338964b010459247e787921f9a54fc4df153d21be20f886e956b00cc59c433b86560cea1ddc3ad07752a461d78a90931b0ea44c64457875a115a3f1c0370fc52a062c38a8090bb161442e4a718b0229c24ccc3ad133127762bf89dc938f0eb44e349fb875a27ea54bc4211569243e26e890e83770cac0dd414d8e120532547c50f152d220e2128a8e8f6b06243da459389b2220a217c593085d204e01c8812866b010419a435d80820d7259dc139026a01c408d8690964f20ec0048b268f0b01b43c24a2987ca0f9c2e58a2883b3065c0ec4a298cb619bc1a98a28967301240228aba93930a1406389c905452cde4a6863f0c4d2cd607b83990086019452e809d0dd52cce121831a966308141604b2f8c3a07aa596caa10cbd2cae10582c682c3039420f816090e721cc0814b298382137c5624b279076004c0088690964b11f41ae83dd0936124c0c1845280d701ac002802f0046085410e82c3014a0e9c093811e93f7116c22c89fa95fb231457e435b80820d6a529ca5307e92c7e16a8798878b0f140b4848e9297110c3a9434189b2127c4a5433b86760d044344ab5893e136419e8ab5163e12da591c5890b4d2bae2b28aeb0ac52c8643c84c2963f1a2c3584b1d85be16e2458c8b10aa52c6e280859c859313d416449139226167258cc2d90f392c5e16d877291531404221855311521672450c359136222842064b158afa0bac29485a896270b4c3a34b1185a61d02587c34d07421592438c5890a0221c2586c08d0bad2c2e1d0834c9613140457e86b11176174c3778a40960f0b643d34b0585b21e6a581c6fb10fe1672580c2d10f790c1e1838aff8a6e16da57ec50115ed2bee2c08a1d128e2be622f85aa95ef127c26b84b495eb110c574c5010b122ba2579c57d136d2bc651e869495d316742be8ae895df0b4434a4aed876e0ed42da4aeb89e21512574c51d0dd221dc573c49f09ae1312572cae515ce) (ReplayFast.packedGroup 6 0x2392095c06303c2007c1038b53049e04ac11484f90a1e21543ee8b7b12c104ae12782df00c6066c5a884e880c700341038b5300c60634361825b034e1eb409587c705d221c2095c00d000e23ac1038b5300c61b0c0c681a70f5a16140e087bd093e007c0cd8229073a0e8c58584f903c2151c11189ff04b62d3416082c705be232c4778139013602dc0958b5d0886179c3db8379069e131c35f86b710ee194410886cb064612142ac406380c6096c141406397162dba00fc00d11d6081c5a98013134a0b1c16f8119003e08a411384f70336093c134826b047a065c031847f0dda13a41418b6e89d321543ee88b50f890a0e16987c30f5a14044b04063803e081c163811900c61f320cbc207001a0b1c08c8b53003e089c13488e716e5007e5a98207001a0b1c08c88e7134a0b7c0cb8283003e1e0413489e9019e088c3cb879303362bf200fcb53040e00340cb828309c6007c0c6c19b044609a40d387b0803f0a0c0cb89a505be081c00f87b103a620045bc86ed16d9007e141800d11d6004c27c8b53040e269416f84e9031a09a44f480cf05fa007c46741158fb62bf43ef401f8302021c00f8af716fa12ec41987db0f862104408872f10ae15dc2b4856f068a0d0c19e8823170618dc30b86cd0df6206444085ab0eb22d0408a884e803f1aa437b801f0f862d943e3401f8d6618cc35488850fb6215c5b58589003d221637b887513122d943ef4283832e003447580130a1a13e45a98207058e046447389a505be200c3ca8269019e0bf41118b4d10aa1f740cd849f0f8a2ccc25a419791d6004c2868b6916a6081c163811911ce065c0ccc31d16e5065e5a98207058e046447389a505be096c0cb828303322b4c0ee86ed054a1e1636182d310e21f1a361c1a70f850a9618e8b7904750a0e103819704b60c7427c89a505be066c11d8b790dda0b4c4b087ac84770b4c3e1419791d6004c286809f934a0b7c006823b040e0b044778b5311d60a0c0cb822303320b1c18981d3036e028c04d809f000e2c2c3de82a50bce0dfc3db45e78f7a140412d84e30bce1f0421183c30ab21b3443588c514b1179e006812b02720e8c00984f10b6a11bc3df8b610b0e2c4402780e5156104ae095849c854b10e4221849d0f81074627181a9068a074214ec2a50ada0a72141c1d300c61eb211dc0cf03962d4c10385e7032e088c0cc823b0505179e03180cf00fa01ec18d89a4843f21ac462865483a7074c0d382d3043d15065a98207045206542a0421f96a2074c067820716a6200c10f824f032e088a10fc007040e2d4c06781d316a2200c28087fb0396065c111822903322c2c0db823b152a0a0c30b809b0146231449b837f0fe9065e0ca819683a7033c0e58b7080c7081c186800d0bce09ac0e98199019e072c10f87c500c61dea10fc2070bce074c0cc821f019e072c2a08b708d070b4c3fd45e791d6081c0e981cb16a61b4c4448226832f033c031411580be1e12067c20716a6003447581cb04d21b4c113819713d21a0a00fc0cf050a138c05b81390872088c0cd822709f216745c186ef0c6e1b3437d88bb145607445be832b003e15a45c6881905421d7405485ab02861f8a067c28509c602dc0998115027210e4111819b044e13e409080f70b3a2e0c37786f30c6e1b3445d8a2b03a22df4195801f0ad215d45c6891f054202a406785cb0fc60d0c0a185e70cdd10b60638443084a167437a86ef0c6623fc464406391d6150410f84f9085a133c26884f106b2004c1ce89a5040e00344758013074a14540d88b530da6092c031885f0939018e271806304b60b4c5ae85530f7a1b3445488c50ade2df2216cb53033606c4006800711d6081c2a0821f0da6277c27c800f085a0b0416f831111de28fc44280d70272217c3618b850f6122160cd817b027202dc5a589b3110a2e1c3fd8b810ffd2e1e1698b5d0f7a2e062218a6a96970d6c2684a3f874a114400984f10b6a1354237835a885b10b451f86c2885b138c38887b30f721ec43de8b630f5a1f1c3db85890b020ba449b89fd0d521acc45d85210a321bdc328861d0dde152c19181f30b3a28bc09f842d011222ba51fc2d30ff620143e587f50b1224dc35988bb0c661bbc4a8859d016e10e422189030271277e10388898dda1a0a361c2d3170e1fea357c2b30e811a0e44484ce8a830034475820716a606c40cd8227049e09a45a886c30dda239428084e30d061f1c2c4854105be08f414180a30d5e133c268851506b227f4415c57f0f7d1abe3de8501000e1edc3578937002622ec367882a8a83081c376899f0a811a0e10386ed0336089c472824f0d0615062a08a3e8d071bb42718501133e13dc16f851512ca154c2c486cd13fa231434146c38362081c5a98227001a09a45a889ff0f9a1b0c472c7c505a6200a3e6c20716a6089c00688eb002626943e68b4a8d871b0c5a8818d040e066c0068b53044e09a41c788e509c614040d882c1119608f416982830ff61f2c04d80a313be074449b83370fea0e9c48b844f00c5277e28086b3117618cc3778b8091cb138c280856f0b1a162c25a86b305a618cc3fd871b0fee1fc43e589df12a11b0e2718501040e00345a9822704d2093c25e800711d6066c3d987b90f5a2e4c2cf87cd0582004c16f88cb11de0e3c05188e50ae6159c2b7858d0b1612d432986a91176)))) (q (q (ReplayFast.packedGroup 6 0x1b04356825305a61e043c287fa8d8307d440f425384a61b0447c81f501ee15ac15d829911de00f435a83df05a61e043fd8801120224d4063867d14a100f601e804108211ad618a85b90b6e11e433cc5370109094e0fa82d3121907de1ae840c83eb094c15a825311ce03dc15888f90cf21fe42998719099e1ad42db826d063207d45828add05a60b640fb879c8ff303dc47382530562203c2b5856905a61fec40187f50a0213843fc480f86b22354268840d02aa03cc0fc80050731094e47382ab01ee25641578ab3124a094c29985b706062bba129c0f711ce25641578ab30556249441d880f09ee252456883ff097a03dc16882d90d2a0c0c16188ed0b72228c0a8845508220104526825315361e82492c925104d256615580f70576259415385330d830b4c36048f985562592473c8e705620ad43d546c18d821e02473c959132a0c741578ad111f2260441d88e70b0e1eec063883c932b03dc15d895915e20c3c2db853305a623e4360c6c110052606343871900820d6c45a8666854f133c15385b692b30aac42685870fbe0abc4b246c18d821fea4a4c6c1103923362c988cd09d124963cb8a9b1089203e4078794903f247c40f88ea9247213c2c287d8832b06540eb491f9082160c41e49118a66133a424c7d50b0a2102274c42709d1207e54d881e8faf243415787d7109124363fe8583100124063ff82af0fb123e63c0878f055e161c3be481f9046160c40f48f190aa160c42548ef88de23b4154840e91d71e4c2c1878e8faf16143eb48498fb6161c42448e78fba161c42547d78b061f5a0d5c1ab034e1de2031ca750819007e031801e8257018c09541d380c6074a369c0630da5199e031866691cb018c541426d80c609b2004c06300110046031801091c7018c4a4426980c609a2009c06300250c56031831491b7018c4c048cf80c623ba465c06311c5231e031899484d7018c13548b580c62442455c06311b5222603188f890bf018c467408580c60212265c06310bd07de03182b505622224002800300e207dc26589b89113018c00f86bb0016237c08d82c711de082c3688273111e11d43358510899711d42dc85b5062623bc079827300ae132c20a48858ad6159c22183b083ef14e410581f7099d1eae16987aa91031f2c2c288008f571f2c2c387fc891b081418d415382ae054c207429585b21eaa129c0630852013c2738949010a0ca40438159091a1a9c34f85d50cc20a5451a890d04a6204a41dc77d0fba1b043ea43a580e6088c1d28839805604e241ac2d3163120ce02c834907a60dfa408c86d09650aae155858110221df415a8b7e8ff3109c3fc482f85a62002412c22914a1204615882ab05a60abc3c0480f8a8e15ac2b4878d0f0e109c27086e50ff313a419e89588fa706dc31785d103dd1b0606387ba85570aac2c086c10f9b0abc3ea46c1818e1b043ddc5690ada069c27182970c5e21b428084b485570b4c2bf85810afa20043e587fd0ff62a6c15587f48f17113454546c185a615fc2be86c110021ff43fd8803018e078407b856b0ada069c54d82970fea18c42ab85d314a21ffa360c5810afa1b0415787da8d8316042bf856b055e1b023c2c1a70ad615b40638a9b052e208431885d314a11d4640f8a9b10791cbe44a82968d83078407b87d70fba1f5406388f106b2155c46a8a5f0fb2036c00384251669183654d882289ef13dc41245e789c612d22f0ca9b10810aae45582ab11a9155e1ac80988a8324e425b44f79536210a274c33d1251121622d8a7a88ff231c2a8438987120c8a1f5c5cb0cb5065e05c80c30b95018e0cb8063056a1fe20d7c0010c1a06ba0fbc1f70445065e0cb878a876f0d4420043b58fc60a8a1d9c1c1136d065e0cb87ba87630cf428083f5045324042ce419785a61fe40cb83b08363128c0c9419785a61fe415781970fa60a141d983b5081a20bc0d88229106906c607281b1093e29c21d8c2b70ea10e265378556836306c441c83b1076e156a1c1c9ef06dd0c36012806480a3014449285c8857f070414e42a583662902141c28b101d06c61c483830362144a114c3b3076e13320d8c1b11071072e0d381ee83631eec1d883b705a61fe413c8562832f2bb441d40a981520a8a067c59f0635027e14780df0545018e16987ba803f018c0e581d30ef6018c0e980cf003e150428787c5013e1ec20c6c141020504563e187c70a021b0457b4063801a081c5a9801f00c60c340958b8b022904ae135850f044d04565a9820700c60c3447386ed003e0e1c006853d032e04540cd8b7b0446093c09587850319045608a82a516d1065e17e81b0822b20045bc880280c7007c1c3800d000e081c5a9800f00c609a44f485e1044e088c1d284f90a1e0e740cd853d03620b7c4678181014a04e405b80d700be065c08a87dc832f065c5a682290f8a1f0c3e3851d15ee16142c489230d5108a64a886290c5e21d443689890976210419e88228363081c5a9800d04d2088c0ca801f044e0e741d28007001e093415f8a83014a04e408880d6832f1e5c3c687930efa1e543bd85890afa127c57b82850d521acc45d88930c661bbc2ce83eb129d018e00f800d040e2d4c03189a5032e232c14181b111ce08a408c8b908507018c5b941978bc22dca095c24f04d62d9a031c06302562692031c063003e081c5a982270a1e) (q (ReplayFast.packedGroup 6 0xbd438d87f10fee03dc4ca86bb002e069c2918801167a1fd421184e5067a10ec2fb86170cbe1154452840d069e0db41b883bb0fc613fc05e8a6a914b07ac0f7804d147517de211843b0d3a05aa291c2850382136c29186370d6e0a8c56489d28a47136c24f81a7050a218c46285230bd5168608682b306c61fec07b87b10f961e042c482db08860bcc17a871b0fe21fdc2d084590b4a069c27185011152167412e86ef143a22ec28145a18886162438d87f7034e138c280859d0dea1bbc379863311761a8c4a884bb07e205aa291c97d12a10d8e08687fb0886148c3fe845b082e0f8c5af83630df61c043fa886b0d161a8c50b4523821a1fec15987b1088616243c087cb0e361fc43fb80f7050a148c22a84590b42069c2f98863118a21fc4a8859d017a032c28483470bd625f420684e506b21fd22f9c6370dbe17be06d840e8b4327fc400452385b6110c38d87f70a961c0c380863f0d461b7c4c486dd01b620040de88d50fea108c2f9410d821a06621c4c4e1067a2cb41b6410d85ae04320a7c4231281047e0a7811e837f147412d845b08be0c8c1c4864707860f241df88770dee06fc2b78522882716844528573124104364bd89fb021a116c16987bf05a6104c22a80f70e221ecc3e185ef12fe1eda2f7c4430b120ba421185ef0c6e1a741e285f70b3a1bbc47f88bb14b117de22d845f08b20eb427f8509138e19bc0de85f7053e0a7414780ea8827117c22a82e901ee162422187110f6626cc1b084db082618dc31d887f0cda16744e984ff0a120cb24d9c4bd08aa07da452c51d09ba27642d088a510b904364fd82e905a60434221854b0df61c04435868b0d461efc20b83e31366285e24383f511d625d61dc8974821b27ec16982e9056603dc50b84430a961c0c37d863f136e1ecc3e185ef021a1eda2f7c42309ca17ba50bc2e90a962b8c381834f0c7e269c15f49b3882e26ca21dc4230875168631c86fd0c7619b40e084dd0b4227624ffc1a7050a07044c484db093e18dc31d8863118a19b44a885a112fa17aa485c2e90a3a16b438186ff0c7e19b4485401182362cac00849fb856627be5bf87ac936b07044da49eb83820a0a2f9c13b02d51416282829e8753024c03b83a90c4a098a263c2e909b6127c490885d0a5224742e182591575104e24f84db03820ffc49082bf051e036c07584130be60d3c53284c710f2170a4efc399005e0dea2e1c1a90b85264637b887506b2264406d829d054206dc2b985a90a2a13524edc08d091d2656068899493af07041a049cb8c6625424dbc035006e0a722cdc59b07e926ce17482d306c61eda4cbc2d30f5905ae244816b090d22060698880932b03bc05a43eb87d60d524c3c589145e2a422f7c33d10d620ac49783f5033a06a41f385c70bde03321b1c45b08860d8c5af48118cfa15bc40844d38a2a06dc26945c3868a12da0fac071027204cc018843303e907560ea85c293030f7c1be497b8d061ef24b9c0871111249608c892492bb127c26d89ea92b3116450b4949905e1f0a3c2c0d301a200520b8c1710f09148e2d48b150a46271a2d0c56f0b421312120c2d30f81076612081d882d702440b5492582e204ca491c0350072101a478c03b11e1247e005811b12e60212486c0d30d4923ae22d8a8891cf0eac4eb4727806a00e433d8726918717244f68251064510ee19e88c510d6069c21d489785a62c7a21dc4b71056272c25084a3087520ae19e88c510d6265c497415f82be12223d4c7a9128119a630486690b4d0d8e1f186fb0e0221ac3458362804b15ac19b802507ea0df447f83b912b91eae0e9882b0f8d02d608d80b48ab7156c2dc40138012004c3d5488581a601540bd811290770f7c4c1455b88f202120fac39f08a1074e0e982b703ea156c157883a8ab70adc0fa855b110a2b4401e82d105b20b6c34a873f0e760c0c46188e50b72054447183288ab707d4157855a910b07d415b82af11cd212623a85b490771d0c2c2875883a7074c0fa82d3112d1eae00886c48f0b05ec042455b8e86161c3aa41d390761e142ad82d30fea23ac41d87ab100614cc2678add106a2bc453681d303ad1eae42487ab15ba20d457881d3110a1ffc481846f12f6126c4d985b50d760e6c2268539001122164428682920b261c545455b90761e1441d88490f5604361ac8a5f0822001c08683988147156c051855c910b108c44248f985661d1a478c05f010923be12d8a7891d720ec16988050b021f2a473c75d0b021d0a443c56909ca276a440c0d10d7521260fa8b12907707d41598b12904b2414042481f85a21f923ebc11d0fad1fe618782ac8faf00440048013002915861dc85608f930f3424347bb8022004c00486928eff0d6434346c185020f7c18b456d8a661dfa155c6110391094e299855a83eb094c15a856d0d8207d41ae84110556094c07b82d10d2a230c15788a28adb094c15581f50ada1eec01e88ed08de232c20685b507ba221c4fd47bb84a607d419a891f11d61f2406387bb11e115b612981f50fae00f42b682af124515b612982ab03ea15ac2b687f9018e294434082db05a218cc34a8297060627a437081ab0b6e13d410288e5118e11f23fcc2af10911f5e129831d03ea1f5a155c25303ea0aac42b8585055e1f7a129c25303ea0ac43c2c2d311011c66221882484a707d447c825306ba) (ReplayFast.packedGroup 6 0x98a0afc15f0f8a2d8c1d4415f85d21eb4171869505d60bb40b3842502bd098e22d83e312f2100c07d80db12c507a63d68167084a1ee43d9871107fe073c106842e839f036c07682ad0bea06dc2f2804903d1057e2a387b90f661c44389889705ae1d844b983cc80eb110c2c4810d0e82059c21287b90f661c4445c82d508b2117c3cc807503c2096424783b9039e0d9c3e282750aca12ac27c8b0302bd09662c487b90f661c4434d86a70d3a1bdc328887f0b522d542ce8515049e13e4283855d0f8906fe3a084250886059c3d98711037e1f143018366837f0ac43d68741084a110c16b876105aa06fa03ac74114c6110c3bd80d904b2098c03a87ac84c7098c12cc741088603642a38589059a10940b388b908be0b5c3dc87b30e221a6c35386f70ca216a45aa823104b210ba131c741088603642c4842502ce22e416a879905ae1d8422f8713091e0ee425c84ab04a323dc13541bf8f3209d40f08547003e16243a081671172116c3df845f0f721ecc38881bf0d361a9c34e86f70ca2175443f85a916aa167411884f904c6022c0848107016e036c05a82a50d4906fe13a81e10a8e162445c845f08b2115424783b909562d540b4815f04c61c0c116863f0bde0a7203ac5470b121d04212844302ce22e422f84590f721ecc388848f04a2191c324864b10ea21dc37b88c510fe18642d4859d09d60e541c086c7098e290c2958075067206fa128c741084a059c22185470b1222e422f825089731d040b384430a8e1094128c7b90f661c445aa816904a20f32255c5890c8e192437b887f11b10d9e2c488b908b20d9c2808b030bed10be2218589084a251c30283cd0d361a74435887f137a167408b850909fe10bc45743cd8bd219d4221858912b2123c0e788af079a13fc254c33d0857148c2ce41cf8a12073c2de43a98886162428084e30b3a22a437985a50d462afa0afc15f07510ebe33d89e702090e46439832286cf097c1e488ad064506fe212848f12b2191c324864b0dee21ac2fe8425142a0ebc08483fd12aa0e4c19581be867306f40f480fb05390bde53288188527271c4578a8509120f942f1869c837f0d9c2fb81be844b139441541cf87220e5425c41bf879a19cc33886530bbe1644293415d838a1f0a06cc7c503c22d8c0b384250f721ecc38880d91256191c324864f0f6e1bdc43586a312b2123c24483b9077e0f2422d81bf0bee1efc3e1857106b21bac1fa409d87320d34032809d06ed011608682d30e8e1fdc3f8871b0ffe1fec0638add106a2bc416c804503360a4c0ae82df039e200c0d3819f035a1e0413e8a8f00a613e41128b430da1014e2218589084a293c2ce821109520d0c37486ef0bf61a7444988ff00a622541f283e702ca17042e589470cde08e411984ee839f0b4c08687470ffe1fec022842508860a4c2c480c70e361fc43fb81a70f02067c0d6850101f2293c2ce82110ffa12a42578343067a1ba435b87f5112628a440082b1101d0576149819b15ba2bc441a801f05b2031c38d87f10fee073c40181a70f0209f4547819f035a057427c84ff044a08ac368807108561aec05386d882bb110c2c484250e361fc43fb80f9149e167410887fd09520d0c19e86e90dde17ec34e86fb0fea224c47f80530b5216ac1f283e702ca057422a840d0b9617041ac866f128e149440041cf818e14042218589084a167410886ef0d3a1bec47f8338808b04343ff8747084a110c16c82d10b12031c38d87f10fee10b409886370d3a1bec02287810956200c13e81cf112a13fc284852905ee0bcc2afc2b10f9514a60638425088604c434e816513b618aa17bc8af05ee188c50141cf89f2162438d87f10b5216ac28a84eb0abe0ee424781650a12271c294823710021b740e787ca895704343a387ff0b1214042164045821a1d1c06387ff084a110c09886fb0d3a185c2fd8589085a1c6c3f887f7138a176c2808895153613fc28487c9045e08d430481e903d6116402284ab127a0ff437c872e8f9317a44e386750f91225622f813d1579176e0638425088604c42fd89c50df61624216871b0fe216a42d588e90a2a13ac3fe8a9b0a121fd44e3852913622002029c42507fa123c084808d07260d9c1e680530bb619d219cc42514061c6c3f887f707ee15c42d585a908be148428c8895131a1fd42478165067117de2d485f70b5522561fb89790ae21ff42d589d908aa25fc4004749911209ec44746e3808a04220dfc4dd037d188e3408633129d098e31182628c6b0d0c1fe460388820efc24745f788be2a42098c86302610ea61d485a8865f0cbc195880912521d22086c10d0f8e04344b245a18cf6195c1aa44d389a616a22cac01f0d75148e25c86ee821b0ae408644b9917623fc25c83f4831f063c0e3415f88be057a1d4c323091e08c41d444c181960d1421d889507f905a60b483230126123a21dc0cb14a9104e05e8a46875f0ebc1d685ac8777099c5a2410d821a2d721b8c2e90826242a10dc133026a01cc10d86e308a10d8e28084e30b3a180c565411f8582047c163416b8b2a18d42a1410d821a1ec408687fb0886162415987cb06c60bcc17a871b0fee03dc14282db06e21ff422d841707c605ac34d89190dee224c4758b23098227cc4004371821a0acc3e587fb0b120b6c3b3836305e21f843c08443106a007c10985a105e6))) (q (ReplayFast.packedGroup 6 0x194433088ff1176058c191825f0a9a153c13187b704b2264423187be84c7109c19e893706e612cc32a8047094602ec0d741638dde22ec47f86e90f5a0ba43e187b90e221ecc0ad816304b2251c213833d09c212cc32a84a31559096648c87110f5a1edc47381c993222e3c3df40df8a02162428e84d7093e0b4c3d682e913b21bec37f88c50cda1a3c2c984b3128a15444ba87b6815b1064460403385a600cc3bd4067881a104422a80db0a96227c2a1403380ea00cc18e80ad01ee037c389806707b60aec0ea82d714c6225c3b08889099609ec52b8115889a0c5a033c033015a03dc03a831d05ae298c44b876105760454389830b1112132c1f0827b00da02940e78067004210e41b841158e260b7c1718695133e2d0c4dd850f07aa113c0398565074e09ac199811902ea00b409a40ff8d1a226c31f86fd09a60a7206fc0ad01ee01d4019831d022a0264020833505760b543cc82d714c61d8444480ff07b609ec0c180df039d03fe16f82e30d2a2d0c07f411586ba02b408a87c30f661c443dc87b70f5a136c55582e916521c0c3df89a10a9505b631f80db057d04561ae80ad00ea00cc16b87c30f6e1d8426d82d5084e013c3cc8a6301ba04543df40dd867a0f8c1a8836f0cbe21ac46280dc822b245407f82a9082103fe389899f13760f5422780730926127423884cb040a04aa06fc43914ad02b601980750e820b543cc871305ae298c3b0801f02fe05a41b8844d089e07a44dd86a5041601c43698133023209aa019cb690332162412d825905a605b408a84bd04c603fc12d85890f661c4428084e3015a27f4191852102b6058c0198987087e1672056c4e30c8e192443a88c5055a02b44db8714815b096c271864d0d1e156432488c51436074432586190b1227f429080330b3a10fc517851900ea1204056866f0ca624f4309867301be28941e5403389c6096c03a84810dea1bbc37886510c3a23fc45d868f0646286c2ac815b02c600cc0f8803700ee18440e482ab055b0cac19884b281bf138c323864910ea23140e88a1b0b8a037c14782a085571ba437a88750ca218741918a2702b6058c17b894681ff04540b682630a020a6416686950b120b5c12d84bd00ea12043d98711112e1d8427189fd0a32148407f8a2f0b3a10fc15582ad035202b2155c7b30b7e19c4388871304b625cc45783cb02b61564537832281ff138c12d86f50dde194445d83231436056c0b18077055603fa056c58904b6138c4fe85210a32109c027833d055a27540ce83bd078e0ce42ce843f127a22bc2e2815b01590ce637486f50dde1bdc32886610a960c8c1b7899902b6204a156cb3f1385098e0b6811505d21eb428082e30d2a0c8416a82ed05d60ba416f858905ae096c25e80750902138c3d987130e22225c3b08101145e167421f89730521040627186f50dde03fc2ea88bb036e286c15681c901b6183c3088aad00ee012408040ff89c61bd437786f10c3a23fc45d868f144e07c450d85590092098c4a3844906862ab42e083e707f503f62658136806700cc07f80fd0726098a0b6c58902da1e2412d825989c609620b6c19900ea120419c8b1105a60b5416682d70d2a14043b0817f0f32007c0b483710872138c0b64371803e04e409a807102361a921b3c11b03d204d20b6c5890b3a096c4fe85210dd21bd437886f70ca2187434783230ab2283c048816d006600dc0f8433985d20b4c149c6af0f590a4617582ed128e187c171825b15262a4450084a10d961b3427788c5150d079602781f0822b06645b4831d12920794159825b10e20b4c3a0858904b614742cf83210229098e024804f1285045626e81150a02127c2a986cb0daa1b3443b85d5118a21fc57384b30b3a078c1f783f30211096650688a7142507a6226844f0021079618e8949063a0dc44f741bf88aa27720b4c0d1121903e61f18419076d03762cd859280eb167c18e804500ea1f0206cc163128d02b605d80dd072101d62cf831d008a01d43bd84430b1204343a08167084a03e445c845908be298c12c81be80eb0c742cf810d008a1d0407c87b90f661c44221807503c2036415d85470532110c2c48167084a22e422f845b0352067405685cb0b8e171433a85f501da05a4024804f11861924560864e81f3167c18e804505d21eb4086874100ea0ac43bd82e905c610940b387b90f661c4422185890b3e06a40ce80ad0b8e0a440f280f907c6116c25384890d4615ea0f2c19d0352162405685c513da171c2fa82ed05d210940f286a701da175410640ad884a110c05d83e7137a07a433b88ff015a1bbc44984a70b39079655f85a5088610940b3848f12b206740d482e905d60bb418f85890b96171c00085c50cb617d430889ed01da08341e283c104c617e41a983470392079453f4169833a06a421281670886041c0f485fd0176192c34f85c502d2230a131c425088606740f48aad128e083402485fb0bfe21fc2e8859d095a07c20f4c425088624cc2fd886b042212c41fe40758b3e0c740228074839f16242b185650a2a13e458185a882bf22744834117818a1b8a03ac10d00ea0ba43d682b10e821dec0af82e305d21eb417582ed05be110c2c48167084a1ee43d987110d361a9c34e89190baa1874435887f137a167416b831f04c61efc0e781e9041a28bc27e85e50526181c08b4263884a) (q (ReplayFast.packedGroup 6 0x1b1c034852d012a12fc52541e78f661c443dc87130b7216dc22a85310a6e173c3df847508f226ec042838f1335064644b82d305ae1d844d288df0d4a005c3e08443132e079c5b48b1b088610943d987110f72009437486ef0de621d447f86a3137a2af424788e1029e11541dc85e9128e16ec34c85c114ca145411f83e301ca161c0c8860a847f1edc23381c5066e22a426b829306ed079e16984430e2616e42db84550a2a14c429b8533157e173c3e1869b0d3a1efc43b887f08ea11e42ce89bb010a13e41ec83c505560662046c3410d2a0b7c04685730ace15c418f832105ae0b4c44b85970b321d843dc87ad134a237c47682e505ce1a943df85b90b6e005c20d80e508aa1454321868d0d0a1a242ea863f10d61a3c08382a307ea154c2aa81e706d62c32046c3410d2a0b7c18f832105ae0b4c44b87130f721c443d987610f5a269447688df05ca0b9c35287bf0b7216dc00b807107c6106c072858708aa11cc28a890914e61a3434286890baa18fc34781070796251c043808d010a1554122823f11f50f2e5568a65032217aa1a0c3410d290f16136856486830b7c19082d705aa0b4c3e287130ec21eb4476839103062c743df85b715c211541f1841b01ca161c29889bb14e6113c1a043c18ea21e3a1dec5b908e60e4413687f28767136c4ae81a3165e1aca1d4c4cb089e21f21c8c5b90b6e11cc33c4203886a22ca0c8c56903220a8a0d8c20303610d0605b80c70ec20dc43cc4323838a0ba425b8ab709650a8600f869285271f0c1ac87be838b10fc51b419d8016000c362415f82d20dc2078c29f054207140e188fc8067039420f845b02bd00961a08323033a0a4c18e83910066074c2be85810e261f043e187ad02ce110c2128a6305ae225c1ac80f10ec2007c352802506f6016444443958f4e007c008869286830d04191c2d306450d062cf831d0f5601142cf834086470e542c08322872b067414980f70b3e1ef43d6810100661f142be87ab0f860ac42ab415f890a25340af8a8087231ef40e98390872720fc54d87c08723167c02287bc87071054451843686df01cc07e434783a601121a0c7bd0f5600ca19cc50f0ac905ae37b887502d5067618e819d03a600cc341414383a618a4431814286630f542878a0a833b06743de80330b020ac43d6419d8526167c19883230ace15a42b5857d0b021ef438887b30f721edc3bd87ab0f861eb419e81a9033a013c21384e513c20d3c1b7865f10d6231443f83f907ea12cc02380bb087e13fc43443318526167c191857d0b021ef43db877b0f561f0c3d6804f084e27841a7833d09ca0e0c443432380661ef2149c2d305261ef2176cb5f0ea90a4e019858105250bae28484b28523046c15e80d70056202a131c74b12a1096e270826283eb106c33d8107009e012407f415b91be1a4a080c03303a616043d6810105621dea080ca630066074c16b876102020b543cc801f0b3e1eac2be87c30e2616043d6850102b61edc1ac80f10d4a222402c837d13be0dec1ee80a1005a07d20adc4e30662096c2bf857d0ad2109c027815a82030bac17680330b460b7c198825b03a61c443dc87b30b021eb42be85690ace14041d484e305aa154c19086d50d9a04042ea88c5145e1674259843f07e60fbc50c829082b70cf425989d50d661ac445d83c70ca21994367832306de154c0ad852110250cc619880330b02074c15987ac866300cc0e9874086571bdc43a8521037a1412035c38500d50aae2c282aa862f28b43e4406b80f601aa17bc2f3135d0ba6198834685c7007c59d42ad8b0e21ba155c4db13690aa62c389d684bf069c4b042598afa0eca0e7c4df153d058e0e989c881f3160c07c40ff8072239a06fc061130103762c1834081b3074c36f407583a61b72033ca650541011e22485090b3900ce16980d902c600cc03a804705621c4c3d687c305ae1d842ec84cb00ce298c44b852f01be126c24b83d501b9037e38984cb08e211a404289bb07c2113c24e40dd889a26ea033c0750e260ba416b87610066176426585890f7e019c1ad83db14ae225c21c8275039d019e07284cd01fe14544d581c8808f036406f84bd02c6162401980750572167c3d682e905ae1d8416a8a63112e09d4023806707b615942b1850f0a1a15144dd824b1685011e13a87110f66127c25e81e10f7e0cd41f18b37051a0a3c02387b707b60ddc45f85650a1e2b7a023c41b09b22a5c02380dc80cf1eb417484bd00ea167c18e835d081a1044033847111462c9434a41cd83fa01745874047808e06ba06fc2b1006503665b482d30a02162406f816301ee00cc3d987110f721f0c15887ad05d2036438186fb0e0218fc43588c510fe1a2c517859d087e07243df81cd101e1eda0e6c427067a138432a84b3017603141a341c987c6106c072829d127e10120b1c2d300660ae43a040df80660ac406f4143900e17ca06cc2d30f5a0ba406f87c305ae1d843dc87110f660b5428085890b52152c28a85190a4211540b18a2f0b3a10e421f86530cae03640e4825f0a9a153c4c3899902861efc1ab81cd13621eda0e6c427067a2a941b6857710ca19720e4c2e90f8600cc03a83230c8e193448c868f039a13843db83550391073638985590772125426581cd099d03660ad80d882c7115429087ad05d200cc3e187110f66078437486f50dde) (ReplayFast.packedGroup 6 0x1d414b82df15e2067c15283bb09f2077c02988d710090c7e0698adc8437200c3d8848105a21f843d8821b068e259210dc30f0435011640182b30e8e074c38e8a9b0fea0dfc1ef80450d6a20120b0c31f02c10e46109827d05490e3e22185810b12116c1f1803301ca173c32182f505e605943468685128e18fc4358a51018a0f2a1c6ca1f057d0e06469859c8693162c27f859c83cf0b040f385b685ff0f7c2b142cb85fe2cc2149c50b095109561058269044d08fe472820513c9076639681d90ff1086e2db85310b721c74161843502a226e4190813d106907de2db85b510920b7c18784550ffa2a043e540fd889a03f20b0c0c102c10726012884500621d720e1c2ab0a9224720d7c0b1165506662bb85e6808b167c02287b0831b169c2d6822f1509059e08681d30f6100a60158029026505760d381f2829f03cc12d408d80620c7434180310f7901be447832080d306b45664031804a00c45ba406788d61e2a02bc891010900c616b8a6305a61d8402b803104360c3c47b808d16860632018c2d705a61d8444b8a6300620c3c44b8a6305a61c4c16b87610062233c139806d010e0c440f080570f7e106c3d987b90e2201a43d6858701ca01bc1b081990f8a053c3e081670886173c1a4845d018a095443a8919053a019c0e4815d128d0666333833501bd01be44b8a6305a61c4c16b87610062233c139806d0622015c3df841b07c61edc19e806f0f8a053c3e0816708861ea20a7c01f0e26132c1c086a5023608fa037c05706b60b4c3db87bf01ca078416b87610f661c4444b821314c601bc34387c10f86110c1a484d9158a2a5c05d80c5038606ba018c01f0e26237c1608b4305861a94102820b13760464038808504e60a941ce83a10dce048c018405785ae0b4c3b0889714c6015c0cc821b061e053c0fb87b684370c7407b82ba829f007c389806911be23b41608b4305861a943e08205041626ec08c8071125602143e2826b0a1e0f64035822a80af0ac41ff82d3112e298c16b8761003e1c4c07b814f00ae1f140fb8311119e018410d87c1084a110c165819b0366277c35283590526046c5848b2b016e11f459c80b485970184139880b03fe203c1c6421b87ba11bc265849a83ef007c38988df05822d0c16186a5040a082c08c89bb1066021202bc01f0e2609d41658311119e203c1ef806105f6077c1bf805703fd053e16981e105ae1d84389889714c603dc3db81f70f8a053c3e088ed08de1e2c207831306de03ca0fbc01f0e2609d403782cb119e04f40fb81b30d4a046c00882c708ea08742b2840f014202bc10d41f78e260b2c467813d00da09d4115850d137611d4424853303ed0b2e00f88df05822d0c352820b137606cc547406f859601ba1c1ca9d096909560b380f70bf2191c083825516a90e060d980710776132c111822b041614441ce844f0dce1264239808486df046c0f488df00220c441b7425b88ea103a0a7c44302ce0b4c3d98711112e084c1e1814f0d3a1a7c43588c50cc2140412d436b8b3a15bc2f3425584aa175a02bc1b3161500c602b81b300610d2649d8978867316e42db84550a2a0ce21a0c3b90aa10ce648c8877080627e426242cb8e26233c0c183e106220c4c1e2886709e216cc1d482cb13750c8604288cf15fd0c7e2fd886b0633030456d42fb87be1592173cad910410b96220863484ff115413f42e188ea0e0a0a5c14b06310b564908a6713a10b2e226887c847f07a409b41e789ea091423e419187ca0fda034c025063a01a45bb409590f212ca034c2d3059a025403483ff05be1ebc16b82c30ec2047408c818d86be16e2034c2d300d104f61ec827b067103b61c9882080d30b3404a87bf027a2da43e08443084a059c389806905be1a5416b88970dda0b0c4cf830b134a1d8408e8119023626ec04286a501da2af4247814f08aa0ee43db85bb0692016448b847c81db0b5c3b0869505be0b0c08c8713112e0c2c0428087023a267c4dd838f00da046c4d286a5084a059c3d987110f720a6401286a70d3a1a842ea868f03220bec11c80ed016e0ac40cc88ef0f6e0f4c1a48059031903b6212844310d626f44998a03042203b427e85cc8323225c34a82df05860464389830b010a01b408d89a50d4a04744cf89bb028203e408380b700860ac40cc804f0f6e0f4c1a4818d80d600c209ec71300d20b7c2dc85b70d6a11d429889bb059a0f6416f80690e261a5416b88970dda0b0c3b0801f0a1e1d2408d806b0d49025616980948243106c1ff872713ce27d207cc13d0319025603482df011b1c4c16b8a63112e1bb43b0830b1112267c00f806d11be2d0c26589bb0d4a113c1eb8371005a00841d38219014901be570871301ee23b42dc85b707221efc22a85330a62106c3e183351376160c03787610182112c53b83510f6e037c04c406f91da1efc20d871307220484227818314ae1edc07c86850d122314331806f09f2164a037c5b70a661f0c47687bf06a21c4c1c88ae10a6226ec3b0806f089e0f841de83a70ef60cdc26f8a3280d301a417082cb0f5901a616f80250d2a02344cb82e505ce0c7c19082d705aa0b4c44b89a50ec21ee438887b30f82237c21284430d4a005c0c885730ace15c42c5858d0b2e079c5b4898d091e1a6c353869d0d4221d443582110d1e0fd42aa8559068622bc2df83810bba))))) (q (q (q (ReplayFast.packedGroup 6 0x3be0778410822b0d4416a411185b61db2087cb170f8503ae151829f028203aa085c71d05a61c4a079c1e3031d037e12e81f0816b0bc40b54027893e07040134099893e0cf42728541123501be26f80dd12d207ba033c28b05de0ed2032c0c5067d01861e88a7c80b3137c0f240278c4e18fc1514009801201643d8802710061c745788add106a007c0bf83670d7601c409c8133089e113408c89b90da209ac286822680b300240b387b1004e200c38e8af115ba20d4025817b03da04f40368451023a04ca025c8cf064216e4022c151058500263a38009008a1ffc3fa88030e3a1fec3d880c708862a6c1a3892f0f0219dc340867d056221d448c863310da1f2c4a7828515e22b7441a819b11e609d454787fd009620041ae8593081a13e423c806e809714cc29781f71371011600487f5004e200c38e87fb0f62086c15d804506ba17645788add106a132c00f82750a5e0d9c35d82a500e2143c09c844d1371011610d87cb09021d1c57882db106a01143fe86ad082210344518155058612341634045850a074c19e8427018e1c6c3fb83e3015a039452e86770d02012c43a85d516ae0a8c08180f9046a05ba004c80300121ec43a387fb008a0ac404c805910061c745788add04a220d202cc2b10f020d3c40183db0e3a158c2b2851509f2014c400898306b2075440287fd0b12106c1f181bf0936132c56e405383a6127c26d8b2111a1011640180090f621fec1ed87470e3a0aec022841b0ffa019413683c50ac613c4029840f08d226e4287883480a70f6c03282bb01e600145858a6906ee0184205849b092604540c540459006002415d87cb0f621fec3a380c703a60f6c38e80450ffa203c02981cd00b209b4032c471081e052424d40598ac615945858007005e07fc12481de80a7200c0638801093e074c02287fd07b61c7453483770086017403081fb03fa0d3c03385630d7e1c0c28a84c900a6036c14d840f016a115440285890b61014e0638803020a17e443a80d905be2bc456e883505822d0c54786d0808b0f6c0728045066e29a41bb8043069e0eba022c3e307f2297433b8043123219fc45f40098f62014c3ff87470ff60d1c212805910020024158878109b6223419b837b008a0cd2004c7470ffe1fec1a380591006014c38e82bb00ca14c429b810b04da02141ef80df05f60dfc19a8b0b074200140a780088217200c08589b907a20df419a84791586103a085c4770b720c4c578406590061c742db85b502ae09b42b183df06422bc202cc8030d0e14cc4888359054e06dc3fe82ad0f95014e40187b100a60d1c2998911054e07e415d40538ffe1ec43a388031002014c1ef80610f021fec0d389350886031c212862f0cfa2322029c05300ca0ac43e587ff0f62010c3a388030e3a1fec1a380c7084a01643fe80b501b6228c08285f910ea036446e8af0816b103c208847906ea2092033c0270baa0b4408287e115ba20d406d80b50b29016621280c701ca296c44140538ffe1ec40e9874710061c7402e80590f020aec3fd8347084a1ad418a87fd0b6e220c1f185330cee200424f84db0671009e01387b0805b026c03e83df15d5009e401802d0fea014c3a382b30f960ae43c081110216009c05b87fb07320d3c4a889f10c6220042e988d50ffa0f8c03383db0ffe105c4ab4067900600b43fa8111021e009c1bf834d16160e7c129849d02cd014e401802d0fea009c38e80f700a6035c06a80af016223542078af1106a06bc46f82c702ae0814135808507be158c2d9854480a7014c1a380f7005a1fd401388030e3a0f6c57880d701aa02c441a81e9093a060c45540538ffa03dc0298af1004e035c06a80670e3a0dbc41a4053804e03dc40180d7016202bc3fd841b03a602dc3ff80530886220c22a8a770cee0d3c48c86870c860b443e587e105620762029c3470ff61ffc441867710ea25c42dc82df061e2d62016c0530f621f2c01687ff06c2009c05b88030e3a0c6c18f880106ba0cc419987fd05721fec06b80d5015e02c420a847908ea09b41428443125e1a0433e863310da0a5c2c98af1106a066c27c82c7124e1b42199c4d9093e0a1401687ff016e10743fd833d12b6165c36b4331805a0d1a18fc02d068e200c01680b706360d8438e8533063e0d6c424833108f209b42ae8b051372143441a43318cd6200a18fc68710050c6e3e588030f0203f44a888010c5221d41a38533099e09f60db85b705be01d2016c0b710061fc401682b90f621e040e981a709ca014c3e589510c5218c431786f70ba621b407e880102161fec19e80ad11ea2b2c25b87fd09da14242b7840f0ada1154334880481fb2544317886d0ba213940d3849f13e2246c1b284b680a71ec410d87fa805b0d8401383330ff61d1c40187b101ae035454d80b10f022bc441a81e9066200440338b4315160b1c0ab820505620c6a013c7b11006008401680530ffe29a43fa802700561c7441a8af115ba034c3a387fb15361e041c88a8f07761434004811d01f9086e1588781153623e2029c7fb00a620d43d84053804e008401580b70f62086c18f80d509020d1c40187470f96084c2218007057609f40ff81b700a60ab449787fd0fea203c0ef871d00fa020c1908970868f0d1c4024053836e084c13e81e10f960a140e98017000e200c38d87f70fe219dc34088750c66) (ReplayFast.packedGroup 6 0x7f4076431b85b21e9218ac07f0b6d0a463b8812700da007c0c0813902d61e1414842fb84d20b0410b811902d508a62258229063103be0fc80ee85df01fc2da42a9824e0b0a137c2a50b7103ae3ff82b512021f044a8879081970ad415c8803011a1d6a045cb7b0f2a20dc399826f01162a6c103408b8f2a09bc24f8b7b106e1ccc045894f01fa18a431788750ba221b42e1805081171e541378b7b106e1ccc05e808b0382127c14281d3039e0cf404c84b7009a1aa4359887510ee18744c482a9123a050411789ad01d5022e065879504de127c1428b7b03a620dc399808b0ba221b402888d112fa18dc2cb85ea8117032c3ca826f093e0a145bd81d3106e1ccc31d80510c2a185c46288d112fa165c449405183820a140e982a31312050448e81cb045e022c02842078382127c14281d3018e058c4a789f10c36039407186290c5e0d4c43b85d10cb62b3c0e580490bd1047e003800f169102c60078207003e047a001c0030161048e001812280af000c02b41d5800607520e6c0030399062e001818a82d7000c0b5425580060952025c003009508fe001823e82e3000c0b842dd80060c82095c00302550926001824885ab000c47242c18006238a134c00304d10ac60018314855b000c46d42a78006233a152c003119509ae00188c683d3000c135412f800622d2096c0031155049e001885e810b000c042410b86a6129204ec501108501ae001839b074601c408c812711c60e941158861040a01ac04240638f9601863b1812d0fb9010622f8a0f091100ee0318410801b11542d8400b8886138419e850100c215c42ba8380800707a4006800b0006042c15b86c50c8a00ec097853e8077042c15b80030076010404e402d897a00b20f3c4bd03cd008e4888022854320ec011429f8efe008a13ac9b1004509be25e8b4e84db12f45a642538a5e008a128c8a10045093656880228493199c0114245954e008a11dca990045089e3438022843727cc011420f94be008a101c993004507fe4e7802283fb273401141fb91aa008a0fcc359004507de29a802283e314ec01141dd8a72008a0cec4bd03b9056e26a8022821f133c011408189a2008a03fc533004501e625e8334807f12f42a2403d897a0d7201dc03d073a0e84020803b007e0de4390403f810201fc03c88bd007e07a40ad4061867a108c22183b110220fd201fc707056e042a01ec03d03d21c2a01ec10b03e2020403f8079117a00fc39a84e3033a1c8401d803d0e52018420d83cf06fe1c4c19b888c80c3043c01e8729001a000c005806083db0c0c2db419d8e26020403f8079153622f2030c01509061c4a01fc08100fe01e445e8041007e0184268873080c3067439c80250e3a12f403087210e2607b406381f1856e1c1a0f6c2b50e1603f40874061870e01820cec10b056e0034001800b021607b439081e90e160674097c12f0d2d07b60f4870b021e0104343802303820f442b2824f04f20ecc38741e9801a000c00582b50d76023415c8706832310fc0c841d98b8a07620f2c04f1351078e0618a5483b3190416e415b8e1604be54d8712821f04bc087871c825f003403c808100fe04bc0ce8031117904be1598716821f0abc38b40238476200415b802281ab16dc2dc80d5041e0b0206ac00f04060b0a011c75900461e4c04681d880471d6406a884f0f861cc416d82d105b220bc42087730fd61e9c0c2815b0162113c22687bb072a082c13483290446217c01187b50c1902c609c80b102d5035608787590f8620bc09780d505b61dcc0be82d10fd60b643d3815b026610cc2408925003e046c349898b0e62238c0ad80d50902089c1158451040a008c1cd80a50109077e17e82c083b70f2412e8558837f1bcc358836a821f21040188801056a0abc3c987db0f86031c21280d50872043c42a86c30a0225444b3842c831b174c4aa40d5821e03543e18731105e0b6c16882d90ee61fac3d382af003e056c0b58139028e060447288e310be08140e682b503b6093427889e90a79056e00f873102b504a62e488af00d213ea06bca91031a154a06ac841025e1d64018880101aa1f0c39882d105b21fac3d380b102d601b4038885f11be035a058c0d5024602c408c812901ae238c01589a30651048e091823e825f1f0c16882d905b61fac3d3877301a2034c150405790be0b2c02b410f8f8606fc11d8801056e077c3c9810f10461f0c2f08758821f08ec40081e3025e08ec4008731021e079442f81e304de0ca40f485650aba0f4412287bb023a0b120f4c10f0476200439881e90a261eec08e823e83d31f0c2878b0683c708ec400810f0e62077c0f181e510be239453087a7118e215c3ac87c30f26069c42085890a1610b20f2c73100fa0a040c083df118e2baa0f1c23b056e20020efc23b03b30ad440041d59196156a0adc06d00e2217c0ad41cd91ca08fc1028125044d06fe16887ea81eb03d444241af8b1a10f42ce418f85e60caa0c5c8e3010a01b42798a4882d708fc09b41678a0213842594157842620d2070c403080203841f54155808e0cf4191413595e220d400f8881003e04e409a807102361aea0a7c4e1001104360e9840d122a11d4086414981c21682079c0e5018e0a140e986770d0221d448c86330baa2d5c151867b052e041408180f9046a1d1400d80890bae01dc1a8861101e5)) (q (ReplayFast.packedGroup 6 0x237c34843b5884a110c063842d0ae61cbc4aa418d884a110c06381a70a0206fc0c6842c876706a44df40df83a6257a024c04901bd0ebe14281cb131e0a8a1d5c27d063d0ea606980d10d210b864b582e0870b087420643218a3a281c2a8830d88aa0ee419041f781f20be20f5c17306020ca206ec1eb12d203720bcc38507161442088c1790312021205fc2e7002900b63de81d3056e0abc15a87530faa1e341428111038200b4314887510ee0a8c06d80e5107a2b1c4e8402d82221ef415787d5056a1e3415b8753005a207401e81f6805b1ef415b8753056a1e3415787d512a202fc3b6811107520b6440f87a100ae00b4445426984fa094e1bb837d005a0c320a1c10f0a2a0032088cb0102221f943de82af0faa0ad43c682b70ea60ea442282d905b61e843b6827904a6015c0c0806d027a000c19486db05be10cc0198133107a02dc0a1895082231f943de82af0faa0ad43c682b70ea60ea4132881d009e13941d7811103960eac30a80db10ea103c03a826905be0b6c09783ad0ed904461d487e504ca20740db810f0102145408843af903a1394027883d06b6039404081b70755099615a82af056e09cc13e8117002a0c7c21886c108f6049c0224111856a1e3415787d5037a06e43de87e5050a0adc3a98547063a1c8c4048361009e13941ad81110c6e18ec43185d103c60b64144815d05b600043d0876d0c4a015c043826482231ef415a878d0fca0abc3ea8285056e1d4c0e983a9108a2024088886303c60b6416d87a10eda09e402b83ad010e0b7c1ca411189ca013c2c481d30c2e1bec0ae824f0222003606d829b001a103a088c0d905be04441d6c18506510eae14281d3116e072a1d4c7bd103e0b6c0e8876c83ef2ca40e789a7107905be10e85b8822f06240bc81f6811302240b7402f805e045a028c02f00a1081e0178206825300bc094438f805e0e3a079c02f01e5019e0178066864700bc19143a7805e21a2078c02f01e10ba601782e8874300bc55a4261805e098219dc02f06750e7e0178afa873300bc3f142f9805e0be20b7c02f02dd0e560178818872700bc50e4391805e140a1c4c02f0ca50e06017866e86f300bc2f44375805e251a03bc02f00ed0dbe017893c86d700bc2e44367805e1aaa1b2c02f11f9000e0018a6106bf01b4093435d8e7e00c43ce43598522062400a4353864e0284190434d84fa15921a5c3890aea2a92017c02f0f7107de042812f03ee158a06bca2b01ad081e26d820681e3161407840278b0a009a0dfc501037d079626f81e4831f16040c740338b0e00ca06ac30301a90d1e2c183b6867f1204228433989020d2a19ac48106bd005624d80148657126400a4327892e0052190c49300290c7e24e8014830f061c00a4189831200520bac175002905de0bb801482f305e400a431b889a0052173c3e100290a461ee801484fb0f6c00a426b89220052134c4710029098e2398014848311b400a422188d6005210ec46f00290856227801482ff05fc00a4183830600520c2c18500290746135830705a905560fc8080805f07443a78155042a1e240e8874f055e08743e881d10e9e08543c4802f075a0eac0e98829018e09cc416841b1512272c346421d90362a6c414421980fe09f4087421585720ad40aa874e805f00bc0e8c2b705a61fda0aac7f7006220a2017c74f105200c43fb802f056a1e22017c0310fee031c1d589f1055e1f42014c0f915f100565ae832b15ae1fa418d8029002a292402b401595ae1fa418d802f10a60c0c4d288df002a01c401480ed01d608644c240ed84d2088a075c17305aa0b045a2402995ae1fa4017885306360c0c4d288df002a0c740768851107e09043c888310e56066c3e084e30052087407586ed12060b543ec87570726081c1264029863600ac0808071039a04e4014806b0669040610a826881d70c6c56b87e9003e087411082c50236047400a898b107100be3e0883f01da214408087ff0b120b6c3b88ad70fd20c6c01782fb087203ac31686ef163503ae41f80ed10a204043ff87c1056e1d5c06380ea805f00bc3e0883f01da214408087ff056e1d5c063858912020b6c3b8828503a62b5c3f4831b04821e44418880d06520b7c0938291010e10e40aa894f03360694524881909f2244a0aac83f01da214408087ff15ae1fa4093808705be0adc3ab87c112020a140e982410f2220c440686290c5e21d443681d1103100be18d8ad70fd203b442887c10b1220fc080890105b61dc400f87ff056e1d5c063828504821e4417b8831101a1cac0ac832705aa08fc0e682050236049427c80150446005c0cd802f052e0e4c17386310c5e138c10386010ba221b40ff8a1b15ca2702076c0ed0f820adc5ad40ed81da2b5c3f44117822e24b405d815481db0c6c41f875700621ffc13c83210ee20c7c19c831b107e1d5c01887ff04f209043c882af0f820ca43ec80c705be098c076433986360c8441f875700621ffc13c877104821e443e082af018e1f6456b87e9063e0ca416f89890c6e218c0754335863604cc12a87d684e707e4007c20f001e00ea133c27304ce0212199c67d0ade21b40b34331867a0fec2ba816686571dc4190c2db0f81090612082b50ffd0c7e18d81cd047e143c28687d686370c6c3e040d5860e035416a826a83fb0e7c1cd837e81db0a143ab8b57108e) (q (ReplayFast.packedGroup 6 0xbd404d809f054615e414680ab0bf6019a055c4db084a1ecc388886b118a24c44f1895d03b1026e2c48443084a18dc31e887f0c021a8c1a48047041a0c5a04cc5890b0a110c15f86370c7618e443f866d0dfa0d2402389d1065a152a043c30703aa0a041ef85650ac613e4278851510f60aac0bc86bf027a18fc4dd847504b616e406d8098804f1ecc38880e507c60e3c0b087c70ec20c1c0e887af0b1e0a2c0138315064a0922033c20d007707042c282a3057e0a3417982f507260e8455740338f7a1f1415a877b00660abc3d6825703820adc3a087b70f661c4401d8ae900ce026c3e3403b8076021c3e3406783822ba43e38067084a106c0d887be8137127c26e81c10b0a18dc35b86170556147c02483b30a2a02bc1c6409985be0afa043c1790872110c225812b0ec201f404181850559019e26e8501118a21fc43587b30e2226f40354033856a1dec15b8741055e1eb43e287b70f661c4401987c704e61ef43df824d08360f8c2c380e509c602640958439014e1154131826b0c8602143468685010e18fc4358931063226f41fa876100ce0cdc34a837f0606026c1d6406b8b3a163403540a786b209ba04cc50109c60f8c20d80990c6e1a1442d88f306aa15cc1468657155a1c6204cc44310d6231443f89bd035e01aa019c2b70e820abc3d687b7013203943e282b50ef6138c2c0831d0f661c442c4850100661ef420d82290ec20614053845508c60c9c00a84390772167437486f50de224640c785d50d1e19ec0fa8559011e03fa053c3e30b121404114841b01ca138c2c0864304361a1444d85f90d521ba449886fd143628bc2ce85ab0b4e182421f82f50a32022405d83a68067162407285810066116c20f82f305ea1f9c07f84070d0a1a2444d887f0d1e1bf42ce81af088e035a04cc2b5056e09cc3df40978606079a01dc1c115ea065200ec2df0e82013c3de842709ca0cf41b087b30e220a642c08097093e00f459480990f7e06a401d8411014e036c15f863710d6231400e409785be1d043de87b30e2202ac04b824b048e043a055c04f084e139419e83610f661c443df835b07c603940408a5d036e031405d829d0c6e21ac46283f508920c8a04bc29905be013c21384e503c20cf4007834f12a6025c04381530109025e32e865f10ea21ac462893103de0e541fc857701560072011c2b50ef609c43b082b70e820abc3d687bd00161f141b0830705aa0a4c1528309064a042c113807f00460d6c4248563160a075c19f8097023e04e2085c1d10ef61d0402787ad06c200f40858b29033a02640bc87bf033604f4170818b041226ea149c31514c2042c0bc41a38b12108c22181a305250a3e2c4867711fe1bdc377869f0b521674247851509f21582138c7bd056e11143a04261805a210a12cc3c70ab102a61cc82a280d321d454a80a90032097403441b1843a05bc1ac82a4828310d40a8833482570444193831f04c604aa091c123054d01a643a828501be01d40a0837506d6187c2e08069036109561a4859d0a120e02115c21d06b508660a08366840b162c2c6836e83df15d41f3801d85d60c8a00cc019003a07ba054c28f0151024e2a980930aa107961c9839483c717b42a98551045e024e0498260834b14040d241bb8382243c43c8af2834b0a2427188c503ca179c25d8a1b037615dc0f1417982f203dc3d0835d034a0ad43bc41ab884a08120d2c17901ee1e841ae82af0f3607843cc870d03562a6c10381a50f3d0816079888283cb14042738863118a21fc1448a1b159613ec0d7833a83bf03cc27441a583a61e6c3bc817901ee09cc3d081ab0f460f8c20d80c701ca25440b18629036e24644b68080832b070428084e30b12096457488770d7210e436586fd064105f63148875043105e639f8799056e20d20bbc3e3082e116c10d416b8c6218bc2e9886d0ca9052e1cb8a11071211920a3c18702ee0212092c16f0b6a0d4c092832682570a44042412585620a9c125814a8247061c082c2910029040e148831e81a3034446f82a706220c4c0bd891e81cf0fa407384028123122404884868113040c04481048217068c4ae893903c9040616882db052a1fbc010877681db0694061894e815f0394071836b06ca1964085406b8692286c2ce856f0966170c1a183a68043008415b875c8043211400f8021070e0e2c0088691041601c407681b30f2e1f1c12a819b09e2077c3ef87371536081c08782cb0329008603582fb015e048c0108b27023a05ac075c06d0551008600f8073026e046c08c869100560e94010822b040a0e740528084815f01ac00f82e302fa08fc0c2814705aa04943ae811b023a08140758691164e04ac0d988590f8e1e5c0c6884480d701ac11f80af07462c9c2188101120a0d7c0994101815e0e8c593831b00d608fc4228439003e02dc1d487c70eba109439287df050a074c40b817909820ad4530879705be049c0d38087026218dc1ca40af80d608fc422801f015e292409383b7058a085c09987c707521d740808b43164d04065248127076e09c43cb827910b2063410a40af80d608fc00f819b02020b7c093830105fa01b43ef8133016e00ac3e3869101a202bc3ae894f0c5221d45ab884d077a2c9c10a8339081d0ef6218840e80d704740358b26820304040e6832880d7007c08d806b0d210ede00f822b00e2) (ReplayFast.packedGroup 6 0x8e403a4087844605e2041c591146101ee080896480f31cec072876e80ef0b04194401983820aac0d386bf0c6618fc30e895100320142033c0771471019613e811680b31564118855080ab0724004401182fe2bc409a801f0636085400886ba809f002401dc02516ed00c655c8014805f061418d811d01d604da00ec5c50409006e221859c801f160417a839307322aa2002c00500461f1c01287b1003a1ef400d8741084e1ecc38882b5055e1dec3d6804f006221d448c806500ce0ee401785fb0c2e197c4a9834f001e1efc3218055165211543e281170029003e0278427001e10440e080db00b200ec0478106805f1394213833d10d62314498802e80cf013c2728427067a294c1b9865f10d6231449881ee80cb013c2728427067a1ecc38884390892112c3b08185063e0ee41b9865f10d6231449881ef14460c8a018c04f09ca109c19e87b30e22197401883730872112c1dc8761030a0c7a024c58110ea1bdc4f58543050606dc0a1403189ca109c19e86770d520194017c1ef07e900763de801b0e82109c01187c70b1200943d887b30e220ad4221800b0ef61f14157827109ca068c3d6876102f2160400e838f14c209e43df81590302015c3d782f1016a0a3c2fc86a90dd200ba011c02300361d02011c049000a008c03387bf000a012401887c5043a1ef421385b9054a06241a9801508720ee41c2834f09c20cf4280834a80cf1ef4002804900621f1403c87ad056a1dec21087110016019c31b805480f30abc0244067867a0f8c43588c5015a0fd40e28167018a02ec22482e880ab0cf4270858701ca0f8c3d98711009e297406280bb01821d840c280550cee1a0433e89190baa198c4368403020e0dcc0b3813f078e15dc0544055867a0f8c1fa843908920c8c35486b112321994201837308aa0ee4195404b88862a72018c01b0e82001402587bd004600c43d8404b8e82012c3bd808d056a1ec2025c00506c201543a087bd0062012c3d8405f84f205e202ac07f044e08ac2da404b855e1eb400283610e8200f459483850f7d012604687b0808f0a6c02483b306c901162c486ef0d9e1bf42ce85510b4e10e4186401b85661eb400d82b70f61006e5318045000a00943e387bd067a011c3e280550f7e012c00d843908961154193817f0ec1015601287c7063a00141b0821d070a05bc09285b5007a0c440ee8147002a0e6c16b89bb06361d8200dc04b08961d840bf804b08961d84224843f0872106419e8711063e0ee400d80ad016e0dc444b401b8b0e140427086770cfa2464331886d01ce0dcc0b384bb00360ba2025c41907c60cf41fa83330761011e3de800506c2011c22a821d04c61efc1ad82dd07c6106411382e7030e0d1c18f868508722a82023c5b906220a9c0a380be808b001401287c70f7a0cf41b0800b0886108c3e28a63008a115417785b509b200f424f85850a2a10343df835107c62a8c26140458f7a00943e380450772002c3e282d7112e012c3b0827b00da05ec00f80d1014a015435240458846110c19e80f70f66121c56a8a6305ae225c34e857107ce0f943b0886b10fe095400f80d1125e17c43528017019900ce0f486d2804f2cc40bc4005804e1ec43de80310e8200943e382b905661dec3d6800500fa020c01987c516c6140416680470d2900ce16e82cd0f5d001601387b114c6009c3d887bd00621d0415987ad0f6e0ae43bd80250f8e00142da85b9163a1454153805f00660f7c03f837d055601e4207816d0d7d00ce01387b1004a1f1c00285b9054e16d428a87bd00621d0415987ad163a1edc15c877b0f8a2d8c27185010aa6225c16b86cb0ec221d443b817100da034400f885d03ae1a940b4808103f222140598132800b009c3d887bd00621d043db80250f8e0014019889705ae1d840b880d1003e1a940b4883306e210c44dd4033854e01140424005804e1ec401287c7000a0a9c04285b702a20b22002c38b000a009c3d880250f8e01ec19a803309f214043e28531014500ce3db80270f621ef4018874100be0acc3d682b90ef6019c3e283df048a136c01940678f6e009c3d887bd00621d0402f8005070e0e2c19f82b30f5a0ae43bd84e30066028444b82d70162057c3b0403386fa0dfc1a781f9066e274424f8094800b009c3d887bd00621d0415987ad0f6e0ae43bd80250f8e00cc3e28b630a020b3434a8047028e021c10e826300ce23c40428291063e0dfc2298a8d000a03d2043c1230b71019e0a38263044223c404289bb03fa040a023c4e3062216dc28a81f111620aaa019c0270f6200943e387b704fa00cc29b8563047a16da019c7b704fa009c3d887bd00621d0415982b9004a1f1c0a38015063e0874131822111e207f41be837f137601e4546823b000e075a013c7b70066009c02387c7060e029c095826304421b04042404784fa0abc3d682b50ef60adc2cf804704a60d3c4e886bf10ee18fc4f5869500ce1aa44ae817880cf09f413c834d0ac613c4165803e808f167c13e87bd055e1eb415b8741056a09cc13281170f7e1ebc00a828b05e209fa013c7b700661ef418e82af0f5a0ad43bd82b70e82151c3d98711084a110c01387bf04e6161404387c70b12019c06d80e3081e104422a834f13a21adc35e86b910fe1a8c37e8349008e0244304831680cf07042c284250f661c4404c82f305e2)))) (q (q (ReplayFast.packedGroup 6 0x24e189807a811b11e403d408b83e201ea044c30300f501fe187807a80a3069c028407d92460382006c18d001901e64fa80888023004456e4077883603ca035c13515b901a6065808a80cf13dc06a406580061cca030c22100f500de0018814806b00d401b80df0e29017e10e807a80af04e400b405589c61d6a029c83d01ca1f52027c2411131012e001875a80931f2c0e787f48033069c01f8951017a110c271850103a606bc1a4806b074e1aa4359861d003100fe280862f0c5a21b4377804b0bcd00ee004800b0fe900e604a80b4806705fc00b4031828a024a017c003108500b60b28a450211008e00180d48043061400b401f811e154c116822f00e900660d3828510ea128c0dc8075032608cc034401780320adc00b40198e76007c1578018803f1db400f875f00061dd427180230ec600842cf873b0ed2001406386e1153625443b586290c6218bc1398875123218042e9886d0ede2d5c32184fb07c6106c24180f90295008e01080230042007c15d87650006025a010c01f0ebe1ddc0128767055e1d8c01080030eea06ec00240218eee00943b382af000a1db439d80210ed61ddc00f875f00061dd40c680030eea1cec06381d30ec6007c3af827300f21b840b184e312a214040db862d021e14540224021803e2a6c3af401f85720ad439d8019811a1d9a00bcadd0009004e22b8a89080604ec07f400d834e0692001c5470076003400282b5055e000c03f854704c2033403080130e762a6c24180390ed609cc3b7401380fe00142a382610006004c21280c7055e0034066806101920064010894f0c62174c1978601138a18a443a802d03a60ad416c805f003e07ac060807705be049c1ca80ad002e06d2010c19b034202b402f812701820ca200cc4f9000a0b64001854704c2004c00280c9003200340108589034e10b2009c0c9000a151c130800d056a0abc001807f00321d742c4844305b200bc3a6803109f2026c04c859d00261ba4377811d0dee22ec05d88d1015e09cc16f82ec8063017c0608565015e0f7c093402f80fe001416c802f000600643ae854704c2110c2c480c9001a074c211833d044a1bec21584f900be03042ae896f015d00be002807f056a2672016c31d050a018a006c02d056a00343c3833d00fe1cf400280c7000610a4157877d050a00643cb82d90b120b6c5a3805f149e019c3af868109f21a5431980c1052e02bc0cd80ad024d003615a82af0efa0014001807f0a8e00c41ef800d04e600ba018c2b5000a0b6416d82d10ebe015c34a402f809a0982006c00500320b64168805f0d2a15942b180bf013600fa001c01900aa01bc002804f00be000c13e834d0ac6026c018803f005e01f40064031800609f4037804f00be019401880dc805f01bc027805f00060d34002827d0ac6145427c805501420d3c029400d80ce0b6c34a80e30ebd000e037804f00be001402a807f001a0b6c3af818500ce1a540018057005e08541738a0901361592006c0e7006601bc0028547009e0984063805f055e074c00c8a9b034e209c3e7894f0c5221d437b858900921a5405f811106520b7c093807501b20b9c4bb800c81cf00cc0028547009e098406382af03a601541ad83c10242039c54d81a70f9e00e40728081036e058a073c77d01ea1e1a071c127075903762a3801900fe072400480650755015603f80190a8e0ad402a40a180fe006413440338a8e006403f875d004a002400282b500de017c03382db0d2a1cec0f58185015e00bc0018127042a01b400980a1006501ee03d8004819b0b6c00240c980ce1a5203fc2b7009d00ee00480190075013e00c8547009d01be16c800480cf0b4400240198a8e006400482d300450136384878f03561cf200cc02300320ad4073401980ce0adc016802300fe1454026831d0a8e038c26d80390e0a0062033c5b7054a0c2409782ff009a019c15a878680cf013418285b7054a0c2409782ff0f9e078403380c901d5019e0118305009a1f3c15b874d0e3e151c0808260809b008c1b080cd06b603f411384e5034e0c742cf8547056e041c14281c1039e00d40818755022a037403780e9045e013417c82cf00cd040e06680fd0a8e040a083c2b7055e033407e85470e86040e54d8260819b0ad415782b7005a03343be8a9b0e85033615a80c900be0334167869481fb0ad407e82af0ef903f63c780fd056e1cf207ec5470e12098407ac42107c6077a064c2b7004603f4382873d01921d3414f84db060e075400c83df12ed032607e8023005a032403f820301ea07b442480130d2a0b3c04d40c986c2032207ec023005a03f401680c701ce25440be8039818e27c401c8101834e081a07eca9b01cd032639e874d01fa032439d81d115dd03d603f8b0481d7089c150835a81cf0b6c168875f03a21a52071c009055e0b6c03140d784e6212a06ac0cb0f290346230821a80ef01dc0bc4011802205e2017c02f02f100ce0198178804300840bc4003800605e2066c21301a902c60588178818b099c0bc405780ae05e2060c1cd02f102fe1658178817708fc0bc40b5877605e200fc01f02f102be5308178815b29240bc40ab8da205e2054c2c102f1029e185817880db01b40bc40a3842e05e2050c20b02f101c6038817880e701cc0bc409b8a1a05e204cc50f02f102560d98178812309dc0bc408f846e) (q (ReplayFast.packedGroup 6 0x9c05d8016804f01bc01982af003201143be8329014202a4046804d0f19002643f88c50705001e002804f0066006402c870500960abc28082d10e861a540248089004e028428a894b08aa140427181a703c206fc35180090e9a0f0c2a880070916121c36a815906d21874510815c801309cc0044059856e00ca024c1a70382097c02480750432037a028c0890652093c2a98515004d013e01982b7056a1cf2024c49f0c6e18ec46285d10cda070c2f340439086010c3e24045856a00ca021c0690fb9010600187dc807f00545028056807b0224577403b80420ca200cc0cd003100c6045809a803301bc01980210062032200bc0170032021201cc0dd020900ce00282d30001004e0578012806302240508329013202a2013c0890135007e063807712f1007615480af0109005e0498016803302540134017815e0b0a00ac06d01c5004e07180a305890006000897a8023147437486f110ee1bdc347851f140e00c44ec400982820b0a003c47f0975000600087810f620024003890f000e00543a3803306c200043c0800909c61aa435988750c660072003c033000e00543a3801100021e043d881a70012055c5788443037e174c00983630ae20fd420b87fd03f203bc08680b10d75004e3d88033002a1d1c51e801102ae00043c08009066e005c021801305661f2a009c343068a069c22181bf0d461a2c01f850106c2138c0e987f10e36254400c83ed07e21ba437a86ef0de221d430e88bb0d1e007c0e581f309f606dc12e815500261ff2019c03b0021001e1b08011002a1d1c00087810f62069c00484e3007e001c48786a90d6621d400ec61d0039001e00480010f021ec40d38011088606fc2e980150e8e016c00380330ae2005c19b83f5082e1ff40fc82b3041d005e00480010f021ec40d38501006615bc2f388bb0d9e162c2b880170022110c0df868b09c6074c38d837f06f60ee41a781f90aa2156402c87fd0a5a097420b84010d9211741bc4033801200043c087b1034e004422181bf0d16140427181d30fe21c6c00d83630dde1bc419b834311761a3c1bf837b0bce13ec1dc834f03f215d42ac80590ffa097422b84170801005e00485010022110c00087810f62069c271858900360d8c37486f5066e05dc30e81ff0ff9004600a874700021e043d8800909c6004448786a90d6621d4319861d002e0d8400ec2b30f621c6c3e582850876014200bc0010f0200243d880110a0200543a3871b05660b443e58b6d0092065410c825e802300543a380010f0200243d882db05661f2c00e803300021ec40ab8011000e016c0608071041e044c00b81f9016500762718501034e0b6c01981d30fea24dc35486b3117621d4319861d0dde254405b806b075e10e406a80d3036e26e43f6809700f6056c02f835a802b002428080010f0200243d88a9b018e03dc0d384e303a61fc438d82bb003a0d141a180150ffa0f8c20d803905120a5c16885730aee0a1c37c815715e2179c31086a90d6222ec48c85d30d9e06441d3851b040213bc28b851900fa01fc22a80a08073106c54d80c7034e138c0e986290c6218bc48c85d310da064446885e7072205241744015803a0cdc00087b10f022a6c3fa8009018e069c271801511a2179c0fc857706f6020414b80430fa5005607b800105761e0400487b1034e0b6c0c68a9b0fea031c0e986a90d6622ec31986ef052e15cc0ab8af1002a167200ec0f700020aec3c0800909c61ec40d382db031a2a6c3fa80c703a62234565841b0d521acc35887fd0c66174c14b85730af2055c57883fb002b10e437b80a701c2017c5c4825080031ec400487f10e3600743fa833d029e157c15c8747018e109c07a87fd0a022bc4000821f0c6d000601e80c7067a109c280816b129e067c142843b05b6002c07a829903c2074c000865500721a0433e88ff0baa198c1b685af07720104047804500be103c00a88a301c901061b280d901f201e2000c4270d6222ec33285d30d9e104c2e58001003e196c30881c706ae037c2d78364807b1404005803d0b26233407386a90ae22e2201cc34f0b260d5c32b80810b8206dc04f401d8abe0ae43d882850012140401c844300821fc438d8747018e10940d582d1042213043fe86370d6e17ec34e88e1009e007406c80db03f5007606384430a021094108869d11c21b342fd8637076a067c14284c105a2074c07c82f9045e08e400f82350aaa12bc04f83bf003a293a027c4d7093e03c428f81f6808300e400487b103a61fc438d84430a0216242ce82b90dd21bd437786f10de61d1c43a86f70c6623fc45d868f0d46031c21282d11192010450188e1149e0b944de8157095e04a4548801f03c616a201cc0390abd00460ab801080730a6402780e900722bc2027c1570f6100e601c82c3058e090c02780ab00e6035407280e2809f034c21b804f019e018201cc0af015a02d406280b10d7601740388039010a037414880a481d30b6c3d840e780be1032070c32706a6038404240e581ba04b200bc133002d038e09b801681c305d400b40dd8306005a06ac215002d034e18d8016819705cc00b406d80da005a038c071002d030606980168177060400b407380e6005a05ac11d002d02be08c8016815b046c00b407b8b6a01ea050c5b900f5026e2db807a8133098c03d409783ba01ea04ac31100f5) (ReplayFast.packedGroup 4 0x5622a80388023001c012800100de033400282af056a032400984390022069c00a80630e86031c0194015800e0094000806f019a0abc15a80c9002610e4008800500060054032804b00ce01a40184015800a0a140d381d3000e16242808363006606ec2ce8343068a0cf406380bd07e20fb4374874d0e0a224c13982e901a21d52008c06f000a000c00385890efa008c372873d0e12031c00f859d0f1e1bbc47f88bb06621e1c139849f04da0042009c02100260c94093806d002a00fc02b82bd0056021a009c021002600ea00ec0bf003900ce00385890a02167437a86ef0c6622ec0cc82968027004c0544031803e035a016c007074e17040418a0104ba0e4a014c25d04b1009e01280008033001c02c8589008a008c3c187090f1a1cf428080050036109406381d30dd21bd437883b5149e1c6437b85d50d1e06b40cf84af06860f941f38029005a0e9c0a68083045e280200bc4250886162429481310bf61a7437d8029062d001e00282db000e009c0198019002e0634271850105a200f434a82af006a014406580bb010a00c43e68723009100d628084e3034e1b2c36a86cd10ea18cc0048035088e003200bc06f00660b4434a808900060abc00b80cb017602140218030802f02241948091002d009e0378033000e03dc01e82d10d2a))) (q (ReplayFast.packedGroup 3 0xdc032801509fe18dc37d80170c1211641c4800b055e0102005c393037a01d2001c013000a069c00180110886001c2c4805900960154005850106c61d3400d8009066e1ba437786cd1176243c0bb875504ea07e428a834106ed005600880070b1214244fb4013803200460088007004a000400982b50f19004e008802f000e000c04e858900b21d4c037800503a6009400088090e46069c27182d10d2a0b6c00982af0f9a10e414281bb00660d8c2ce80090172030c19b86ef0c6e1a1430b86cd1176286c25a81970b8215d432d8015103a00a40f24015800a074c1b081ff06aa20f4029801d002a1022008c0590021) (q (ReplayFast.packedGroup 2 0xa2431b86170df600b41ca800f037203ec0e5400b8022001c314862f0dee21b41cf84fb071100260038589050a0bdc27181a70a021604019859d001202e406186ef0c6e185c45d8395001e286c0234003856e1d4c000c007004a00442c484430026000400281d3034e000c212818d018e2a6c29483b50262) (ReplayFast.packedGroup 1 0x7004e000440482af0006000400880070e461f5401780190b0216240028501034e138c142803505ee076c004843d088e002c00680ed12a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287717 : (runProg 6 (evenMask 217) (s2287717,get4 s2287717 0) p2287717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h30 h50 h58 h62 h64 h90 h92 h122 h123 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u128 := (R u124 (R u122 (R u92 Z3091 92) 122) 124)
  have u116 := (R u124 (R u122 (R u92 Z3093 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3094 92) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2287717 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4074,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1044 u5 5),Z2191,Z3437⟩,⟨(R u71 Z328 71),Z1228,Z2435,Z3715⟩,⟨(R Z567 u28 28),Z1582,(R u62 (R u50 Z2764 50) 62),Z3885⟩,⟨Z798,(R u37 (R Z1888 u5 5) 37),(R u57 Z3012 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4107,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1121,Z2232,Z3521⟩,⟨(R u71 Z369 71),(R Z1364 u28 28),(R u57 (R u50 Z2493 50) 57),Z3761⟩,⟨Z652,(R u30 Z1609 30),Z2815,Z3916⟩,⟨Z875,(R u101 Z1937 101),Z3225,(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4135 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1167 71),Z2340,Z3601⟩,⟨Z453,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2606,Z3801⟩,⟨(R u7 Z722 7),(R u50 Z1728 50),Z2856,(R Z3942 u90 90)⟩,⟨Z926,Z2026,Z3319,(R Z4027 u90 90)⟩⟩,⟨⟨Z186,Z1203,Z2394,Z3654⟩,⟨Z497,Z1554,(R u50 Z2659 50),Z3854⟩,⟨Z771,Z1818,(R Z2909 u128 128),(R Z3962 u90 90)⟩,⟨Z970,Z2057,Z3384,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4085 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1056,Z2196,Z3469⟩,⟨(R u7 Z339 7),(R u57 Z1245 57),(R Z2458 u64 64),Z3721⟩,⟨(R Z572 u28 28),Z1589,(R u62 (R u50 Z2770 50) 62),Z3899⟩,⟨Z804,(R u101 Z1896 101),(R u62 (R u57 Z3106 57) 62),Z3988⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4114 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1127 u94 94),Z2241,Z3563⟩,⟨(R u1 Z389 1),(R u92 Z1373 92),(R u50 Z2551 50),Z3775⟩,⟨Z683,(R (R Z1656 u94 94) u128 128),Z2824,Z3924⟩,⟨(R u50 Z880 50),(R u37 (R u7 Z1962 7) 37),(R Z3233 u64 64),Z4013⟩⟩,⟨⟨⟨Z158,Z4142,Z158,Z158⟩,(R u71 Z1174 71),(R u62 Z2346 62),Z3615⟩,⟨Z459,(R (R Z1499 u89 89) u125 125),Z2620,Z3825⟩,⟨(R u71 Z736 71),Z1751,Z2863,Z3946⟩,⟨Z943,Z2031,Z3325,Z4034⟩⟩,⟨⟨(R Z272 u5 5),Z1210,Z2409,Z3663⟩,⟨Z512,Z1560,Z2700,Z3873⟩,⟨Z778,Z1833,(R u57 Z2920 57),Z3966⟩,⟨(R Z991 u28 28),(R u57 Z2080 57),Z3390,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1075 u69 69),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3505⟩,⟨(R u7 Z343 7),Z1256,Z2463,Z3735⟩,⟨(R u92 Z586 92),Z1594,(R (R Z2800 u114 114) u126 126),(R Z3903 u90 90)⟩,⟨(R u1 Z827 1),(R u37 Z1906 37),(R u57 Z3116 57),Z3992⟩⟩,⟨⟨⟨Z87,Z4118,Z87,Z87⟩,(R u7 Z1139 7),(R u101 Z2304 101),Z3569⟩,⟨(R u65 Z418 65),(R u124 (R u92 Z1429 92) 124),(R u50 Z2560 50),Z3782⟩,⟨Z696,(R u37 (R u1 Z1678 1) 37),Z2834,Z3930⟩,⟨Z891,(R u101 (R u71 Z1988 71) 101),Z3237,(R Z4019 u90 90)⟩⟩,⟨⟨⟨Z163,Z4149,Z163,Z163⟩,Z1187,(R (R Z2376 u106 106) u126 126),Z3619⟩,⟨Z467,(R u62 (R u30 Z1507 30) 62),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3829⟩,⟨(R u71 Z746 71),Z1773,(R Z2880 u64 64),Z3950⟩,⟨Z956,Z2049,Z3335,Z4039⟩⟩,⟨⟨Z290,Z1219,Z2415,Z3689⟩,⟨Z535,Z1566,(R u101 Z2729 101),Z3877⟩,⟨Z785,Z1843,(R u57 Z2924 57),Z3973⟩,⟨(R Z995 u28 28),Z2132,Z3420,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4102,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1106,Z2225,Z3510⟩,⟨(R u71 Z365 71),Z1341,(R Z2485 u128 128),Z3757⟩,⟨Z628,Z1600,Z2808,Z3908⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1932 101),(R u62 (R u30 Z3168 30) 62),(R Z3999 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4125,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1149 7),Z2329,Z3575⟩,⟨Z443,(R u124 (R u92 Z1440 92) 124),(R (R u50 Z2566 50) u58 58),Z3787⟩,⟨(R Z704 u94 94),Z1723,Z2843,Z3938⟩,⟨Z919,Z2011,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4023 u90 90)⟩⟩,⟨⟨⟨Z180,Z4164,Z180,Z180⟩,Z1199,Z2385,Z3645⟩,⟨(R (R Z492 u90 90) u106 106),(R u62 (R u30 Z1518 30) 62),(R u50 Z2650 50),Z3835⟩,⟨Z758,Z1799,(R Z2885 u64 64),Z3955⟩,⟨Z966,Z2053,Z3353,Z4043⟩⟩,⟨⟨(R u71 Z319 71),Z1223,Z2427,Z3708⟩,⟨Z547,Z1577,Z2753,Z3881⟩,⟨Z794,(R Z1866 u108 108),(R u57 Z2928 57),Z3980⟩,⟨(R u92 Z1004 92),(R Z2141 u58 58),Z3432,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4075,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1047 u5 5),Z2193,Z3439⟩,⟨(R u71 Z330 71),Z1233,Z2439,Z3716⟩,⟨(R Z569 u28 28),Z1583,(R u50 Z2765 50),Z3886⟩,⟨Z799,(R u101 Z1889 101),(R u57 Z3013 57),Z3985⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4109,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1123 u94 94),Z2234,Z3545⟩,⟨(R u71 Z370 71),(R Z1365 u28 28),(R u57 (R u50 Z2497 50) 57),Z3762⟩,⟨Z679,(R (R Z1631 u28 28) u64 64),Z2817,(R Z3921 u106 106)⟩,⟨(R u50 Z877 50),(R u101 Z1939 101),Z3229,Z4009⟩⟩,⟨⟨⟨Z141,(R Z4136 u106 106),Z141,Z141⟩,(R u71 Z1169 71),(R u62 Z2341 62),Z3610⟩,⟨Z454,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2615,Z3820⟩,⟨(R u7 Z723 7),(R u50 Z1729 50),Z2857,Z3943⟩,⟨Z932,Z2028,Z3321,(R Z4029 u90 90)⟩⟩,⟨⟨Z187,Z1205,Z2401,Z3656⟩,⟨Z499,Z1557,(R u50 Z2660 50),Z3861⟩,⟨Z775,Z1819,(R (R Z2910 u116 116) u128 128),Z3963⟩,⟨Z973,(R u57 Z2067 57),Z3385,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4086 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,Z2214,Z3477⟩,⟨(R u7 Z340 7),(R u57 Z1248 57),(R Z2459 u64 64),Z3722⟩,⟨(R u92 Z575 92),Z1590,(R u62 (R u50 Z2771 50) 62),Z3900⟩,⟨Z805,(R u101 Z1901 101),(R u62 (R u57 Z3110 57) 62),Z3989⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4115 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1128 u94 94),Z2276,Z3564⟩,⟨(R u1 Z395 1),(R u92 Z1375 92),(R u50 Z2553 50),Z3776⟩,⟨Z685,(R u37 (R u1 Z1666 1) 37),Z2829,Z3925⟩,⟨(R u50 Z882 50),(R u37 (R u7 Z1971 7) 37),(R Z3234 u64 64),Z4016⟩⟩,⟨⟨⟨Z159,Z4143,Z159,Z159⟩,(R u71 Z1175 71),(R u62 Z2348 62),Z3616⟩,⟨Z460,(R u30 Z1501 30),Z2639,Z3826⟩,⟨(R u71 Z739 71),(R (R Z1762 u106 106) u114 114),Z2865,Z3947⟩,⟨Z947,Z2033,Z3327,Z4035⟩⟩,⟨⟨Z285,Z1212,Z2411,Z3665⟩,⟨Z515,Z1562,(R u37 Z2703 37),Z3874⟩,⟨Z779,Z1834,(R u57 Z2921 57),Z3968⟩,⟨(R Z992 u28 28),Z2124,Z3399,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4094,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1076,(R (R Z2221 u108 108) u123 123),Z3506⟩,⟨(R u7 Z344 7),(R u30 Z1293 30),(R (R Z2482 u108 108) u128 128),Z3739⟩,⟨(R Z594 u108 108),Z1595,(R (R Z2804 u114 114) u126 126),(R Z3904 u90 90)⟩,⟨Z833,(R u37 Z1907 37),(R u57 Z3117 57),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4122,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1143 7),(R u101 Z2311 101),Z3570⟩,⟨(R u65 Z424 65),(R u124 (R u92 Z1430 92) 124),(R (R u50 Z2562 50) u58 58),Z3783⟩,⟨(R Z699 u94 94),(R u101 (R u65 Z1692 65) 101),Z2837,Z3931⟩,⟨Z902,(R u101 (R u71 Z1997 71) 101),Z3257,(R Z4020 u90 90)⟩⟩,⟨⟨⟨Z164,Z4152,Z164,Z164⟩,Z1189,(R (R Z2380 u106 106) u126 126),Z3620⟩,⟨Z477,(R u62 (R u30 Z1513 30) 62),(R (R Z2645 u116 116) u123 123),Z3830⟩,⟨(R u71 Z748 71),Z1787,(R Z2881 u64 64),(R Z3951 u106 106)⟩,⟨Z958,Z2050,Z3337,Z4040⟩⟩,⟨⟨Z293,Z1220,Z2418,Z3690⟩,⟨Z540,Z1571,(R u101 Z2736 101),Z3878⟩,⟨Z787,Z1844,(R u57 Z2925 57),Z3975⟩,⟨(R Z996 u28 28),Z2135,Z3424,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4103,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1108,Z2227,Z3512⟩,⟨(R u71 Z366 71),Z1358,(R (R Z2486 u108 108) u128 128),Z3758⟩,⟨Z631,Z1604,Z2810,Z3909⟩,⟨Z864,(R u101 Z1933 101),(R u62 (R u30 Z3178 30) 62),Z4000⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4131,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1161 71),Z2330,Z3577⟩,⟨Z444,(R u92 (R Z1441 u90 90) 92),(R (R u50 Z2567 50) u58 58),Z3789⟩,⟨(R u7 Z710 7),(R u50 Z1724 50),Z2850,Z3939⟩,⟨Z921,Z2022,(R (R Z3263 u123 123) u125 125),(R Z4024 u90 90)⟩⟩,⟨⟨Z182,Z1200,Z2388,Z3651⟩,⟨Z493,(R u62 (R u30 Z1519 30) 62),(R u50 Z2651 50),Z3837⟩,⟨Z764,Z1813,(R (R Z2906 u116 116) u128 128),Z3956⟩,⟨Z967,Z2054,Z3359,Z4045⟩⟩,⟨⟨(R u71 Z320 71),Z1224,Z2430,Z3710⟩,⟨Z548,Z1579,(R u50 Z2754 50),Z3882⟩,⟨Z795,(R (R Z1868 u108 108) u116 116),(R (R u57 Z2929 57) u58 58),(R Z3981 u90 90)⟩,⟨(R u92 Z1010 92),(R Z2142 u58 58),Z3433,(R Z4070 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1051,Z2194,Z3443⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1239 57),Z2453,Z3718⟩,⟨(R Z570 u28 28),Z1586,(R u50 Z2766 50),Z3895⟩,⟨Z800,(R u101 Z1891 101),(R u57 Z3014 57),Z3986⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4110,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1124 u94 94),Z2236,Z3550⟩,⟨Z386,(R Z1366 u28 28),(R u57 Z2503 57),Z3763⟩,⟨Z680,(R u92 Z1637 92),Z2819,(R Z3922 u106 106)⟩,⟨Z878,(R u101 Z1940 101),Z3231,Z4010⟩⟩,⟨⟨⟨Z155,(R Z4139 u106 106),Z155,Z155⟩,(R u71 Z1171 71),Z2342,Z3613⟩,⟨Z455,(R (R Z1497 u94 94) u125 125),Z2616,Z3823⟩,⟨(R u7 Z725 7),(R u50 Z1732 50),Z2858,Z3944⟩,⟨Z935,Z2029,Z3322,(R Z4030 u90 90)⟩⟩,⟨⟨Z188,Z1206,Z2406,Z3658⟩,⟨Z503,Z1558,(R u50 Z2663 50),Z3866⟩,⟨Z776,Z1822,(R (R Z2911 u116 116) u128 128),Z3964⟩,⟨Z974,(R u57 Z2070 57),Z3386,(R Z4056 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4089,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1064,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3495⟩,⟨(R u7 Z341 7),(R u57 Z1250 57),(R Z2460 u64 64),Z3724⟩,⟨(R u92 Z580 92),Z1591,Z2783,Z3901⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),(R u62 (R u57 Z3111 57) 62),(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1135 7),(R u37 Z2278 37),Z3566⟩,⟨(R u1 Z401 1),(R (R Z1393 u89 89) u123 123),(R u50 Z2554 50),Z3778⟩,⟨Z691,(R u37 (R u1 Z1672 1) 37),Z2832,Z3926⟩,⟨(R u50 Z884 50),(R u37 (R u7 Z1973 7) 37),(R Z3235 u64 64),(R Z4017 u90 90)⟩⟩,⟨⟨⟨Z160,Z4146,Z160,Z160⟩,Z1177,Z2359,Z3617⟩,⟨Z461,(R u62 (R u30 Z1504 30) 62),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3827⟩,⟨(R u71 Z742 71),(R (R Z1763 u106 106) u114 114),Z2866,Z3948⟩,⟨Z950,Z2034,Z3328,Z4037⟩⟩,⟨⟨Z287,Z1215,Z2412,Z3668⟩,⟨Z519,Z1563,(R u37 Z2706 37),Z3875⟩,⟨Z780,Z1839,(R u57 Z2922 57),(R Z3971 u106 106)⟩,⟨Z993,Z2126,Z3412,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4095,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1103,(R (R Z2222 u105 105) u123 123),Z3508⟩,⟨Z360,(R u30 Z1305 30),(R Z2483 u108 108),Z3752⟩,⟨Z599,Z1597,Z2806,Z3905⟩,⟨(R u65 Z840 65),(R u37 Z1908 37),(R u57 Z3118 57),Z3995⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4123,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1146 7),(R u101 Z2317 101),Z3572⟩,⟨(R (R Z436 u89 89) u105 105),(R u124 (R u92 Z1438 92) 124),(R (R u50 Z2563 50) u58 58),Z3784⟩,⟨(R Z701 u94 94),(R u101 (R u65 Z1698 65) 101),Z2839,Z3932⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4021 u90 90)⟩⟩,⟨⟨⟨Z178,Z4158,Z178,Z178⟩,Z1191,Z2382,Z3632⟩,⟨(R (R Z489 u90 90) u106 106),(R u62 (R u30 Z1515 30) 62),(R (R Z2646 u113 113) u123 123),Z3832⟩,⟨(R u71 Z749 71),Z1788,(R Z2883 u64 64),Z3952⟩,⟨Z961,Z2051,Z3339,(R Z4041 u106 106)⟩⟩,⟨⟨(R u7 Z305 7),Z1221,Z2420,Z3696⟩,⟨Z545,Z1572,(R u101 Z2742 101),Z3879⟩,⟨Z788,Z1851,(R u57 Z2926 57),Z3976⟩,⟨(R u92 Z998 92),(R Z2138 u58 58),Z3427,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4105 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1109,Z2228,Z3515⟩,⟨(R u71 Z367 71),(R Z1362 u28 28),(R (R Z2487 u108 108) u128 128),Z3759⟩,⟨Z635,Z1606,Z2811,Z3910⟩,⟨(R u50 Z868 50),(R u101 Z1934 101),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4132 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1163 71),(R u62 Z2332 62),Z3578⟩,⟨Z450,Z1487,Z2594,Z3791⟩,⟨(R u7 Z713 7),(R u50 Z1726 50),Z2853,Z3940⟩,⟨Z922,Z2023,Z3317,(R (R Z4025 u90 90) u106 106)⟩⟩,⟨⟨Z183,Z1201,Z2389,Z3652⟩,⟨Z494,(R u30 Z1521 30),Z2654,Z3840⟩,⟨Z765,Z1814,(R (R Z2907 u116 116) u128 128),Z3959⟩,⟨Z968,Z2055,Z3372,Z4046⟩⟩,⟨⟨(R u71 Z321 71),Z1226,Z2432,Z3712⟩,⟨Z557,Z1580,(R u62 Z2755 62),Z3883⟩,⟨Z796,(R (R Z1869 u108 108) u116 116),(R u57 Z3010 57),Z3982⟩,⟨(R u92 Z1013 92),(R Z2143 u58 58),Z3434,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4080,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1054,Z2195,Z3446⟩,⟨Z334,(R u57 Z1244 57),(R Z2456 u64 64),Z3719⟩,⟨(R Z571 u28 28),Z1588,(R u62 Z2767 62),Z3896⟩,⟨Z802,(R u101 Z1892 101),(R u57 Z3015 57),Z3987⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4113,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1126 u94 94),Z2238,Z3559⟩,⟨Z387,(R u92 Z1372 92),(R u50 Z2548 50),Z3764⟩,⟨Z682,(R u92 Z1649 92),Z2821,Z3923⟩,⟨(R u50 Z879 50),Z1957,(R Z3232 u64 64),Z4012⟩⟩,⟨⟨⟨Z156,Z4140,Z156,Z156⟩,(R u71 Z1172 71),(R u62 Z2343 62),Z3614⟩,⟨Z456,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2618,Z3824⟩,⟨(R u71 Z733 71),Z1734,Z2859,Z3945⟩,⟨Z940,Z2030,Z3323,(R Z4033 u90 90)⟩⟩,⟨⟨Z191,Z1209,Z2408,Z3661⟩,⟨Z509,Z1559,Z2666,Z3868⟩,⟨Z777,Z1831,(R u57 Z2919 57),Z3965⟩,⟨Z980,(R u57 Z2074 57),Z3388,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4090,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1072 u69 69),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3500⟩,⟨(R u7 Z342 7),(R u57 Z1251 57),(R Z2461 u64 64),Z3733⟩,⟨(R u92 Z584 92),Z1592,Z2795,Z3902⟩,⟨(R u1 Z814 1),Z1905,(R u62 (R u57 Z3112 57) 62),Z3991⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4117,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1137 7),Z2299,Z3568⟩,⟨(R u65 Z415 65),(R u124 (R u92 Z1427 92) 124),(R u50 Z2557 50),Z3780⟩,⟨Z693,(R u37 (R u1 Z1677 1) 37),Z2833,Z3929⟩,⟨Z885,(R u37 (R u7 Z1974 7) 37),(R Z3236 u64 64),(R Z4018 u90 90)⟩⟩,⟨⟨⟨Z161,Z4148,Z161,Z161⟩,Z1182,Z2370,Z3618⟩,⟨Z462,(R u30 Z1505 30),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3828⟩,⟨(R u71 Z745 71),Z1765,Z2869,Z3949⟩,⟨Z952,Z2048,Z3333,Z4038⟩⟩,⟨⟨Z288,Z1217,Z2414,Z3670⟩,⟨Z523,Z1565,Z2722,Z3876⟩,⟨Z782,Z1842,(R u57 Z2923 57),Z3972⟩,⟨(R Z994 u28 28),Z2128,Z3417,Z4064⟩⟩⟩,⟨⟨⟨⟨Z35,Z4101,Z35,Z35⟩,Z1105,Z2224,Z3509⟩,⟨(R u71 Z364 71),(R (R Z1312 u28 28) u58 58),(R (R Z2484 u108 108) u128 128),Z3756⟩,⟨(R Z620 u5 5),Z1598,Z2807,Z3906⟩,⟨(R u65 Z849 65),(R u37 Z1910 37),(R u62 (R u30 Z3167 30) 62),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4124,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1148 7),(R (R Z2325 u105 105) u125 125),Z3574⟩,⟨Z440,(R u124 (R u92 Z1439 92) 124),(R (R u50 Z2565 50) u58 58),Z3786⟩,⟨(R Z702 u94 94),Z1712,Z2841,Z3937⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4022 u90 90)⟩⟩,⟨⟨⟨Z179,Z4161,Z179,Z179⟩,Z1195,Z2383,Z3644⟩,⟨(R (R Z490 u90 90) u106 106),(R u62 (R u30 Z1516 30) 62),(R u50 Z2648 50),Z3833⟩,⟨(R u71 Z751 71),Z1791,(R Z2884 u64 64),Z3953⟩,⟨Z964,Z2052,Z3351,Z4042⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1222,Z2424,Z3707⟩,⟨Z546,Z1574,(R (R Z2748 u113 113) u125 125),Z3880⟩,⟨Z791,(R (R Z1865 u108 108) u116 116),(R u57 Z2927 57),Z3979⟩,⟨(R u92 Z1001 92),(R Z2140 u58 58),Z3430,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4106,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1115,Z2230,Z3519⟩,⟨(R u71 Z368 71),(R Z1363 u28 28),(R u57 (R u50 Z2490 50) 57),Z3760⟩,⟨(R Z647 u69 69),(R u30 Z1608 30),Z2813,Z3915⟩,⟨(R u50 Z873 50),(R u101 Z1936 101),Z3211,Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4133 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1165 71),(R u62 Z2335 62),Z3579⟩,⟨Z452,(R (R Z1494 u89 89) u94 94),Z2601,Z3792⟩,⟨(R u7 Z714 7),Z1727,Z2855,Z3941⟩,⟨Z924,Z2025,Z3318,(R Z4026 u90 90)⟩⟩,⟨⟨Z185,Z1202,Z2392,Z3653⟩,⟨Z496,Z1553,Z2657,Z3841⟩,⟨Z768,Z1817,(R Z2908 u116 116),Z3960⟩,⟨Z969,Z2056,Z3382,Z4049⟩⟩,⟨⟨(R u71 Z327 71),Z1227,Z2434,Z3713⟩,⟨Z564,Z1581,(R u62 (R u50 Z2758 50) 62),Z3884⟩,⟨Z797,(R (R Z1870 u108 108) u116 116),(R u57 Z3011 57),Z3983⟩,⟨(R Z1019 u116 116),Z2170,Z3436,Z4072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287717 ok2287717)
