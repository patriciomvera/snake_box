import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2331718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13893058618) (lf 57349) (lf 57349)) (lf 10920940892388331929636) (lf 999917878962077846) (lf 8255168575)) (node (node (lf 647185) (lf 138553498501216) (lf 647185) (lf 647185)) (lf 1387137825643986964) (lf 1135028616763703500) (lf 3473717)) (node (lf 118209782145171) (lf 1614019) (lf 127558852591782) (lf 3506535)) (node (lf 6509830161) (lf 5167947789) (lf 7584211047) (lf 16912449543))) (node (node (node (lf 872488965) (lf 14362894422) (lf 872488965) (lf 872488965)) (lf 128654538793122) (lf 5973385289) (lf 3285391)) (node (lf 5436219409) (lf 105015642742935) (lf 53332690051105) (lf 3522881)) (node (lf 88520954912905) (lf 125907840311429) (lf 7047258153) (lf 3424633)) (node (lf 11476983971) (lf 1958095) (lf 13577312605488510992464) (lf 131951596797976))) (node (node (node (lf 1105927) (lf 125357748158536) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 123709622395033) (lf 3260687)) (node (lf 3556941843) (lf 104466222637226) (lf 6913040483) (lf 3178833)) (node (lf 6241345557) (lf 44535120437257) (lf 7315742763) (lf 3408255)) (node (lf 6778298373) (lf 8265082710607389065360) (lf 1007667) (lf 138549740404776))) (node (node (node (lf 40134926082057) (lf 16912449615) (lf 40134926082057) (lf 40134926082057)) (lf 3288670225) (lf 6241869909) (lf 3473693)) (node (lf 810731505810817156) (lf 105015911309487) (lf 13134568224772871192612) (lf 3277151)) (node (lf 6375858207) (lf 876635) (lf 8389533805) (lf 13422362631)) (node (lf 100616656707747) (lf 121510330671253) (lf 25233784920) (lf 12214362166)))) (node (node (node (node (lf 286739) (lf 125356808634426) (lf 286739) (lf 286739)) (lf 92919941079177) (lf 122060220711062) (lf 210014908956734)) (node (node (lf 1302663) (lf 131956831289446) (lf 1302663) (lf 1302663)) (lf 169328347742228) (lf 6510338135) (lf 3408183)) (node (lf 48930482233367) (lf 55531042054213) (lf 62129454243941) (lf 3285391)) (node (lf 6509830161) (lf 14832738501) (lf 7449927727) (lf 100065759117336))) (node (node (node (lf 2483134469) (lf 15302418532) (lf 2483134469) (lf 2483134469)) (lf 7315267621) (lf 6510288921) (lf 3449251)) (node (lf 11879587985) (lf 101167352037526) (lf 12986944728738600517664) (lf 3342661)) (node (lf 7969714099905612644488) (lf 98530627489893313900199942) (lf 132506789404901) (lf 3539321)) (node (lf 29139809902627) (lf 53331750363153) (lf 141303419363565) (lf 102265856147496))) (node (node (node (lf 581639) (lf 14227767375) (lf 581639) (lf 581639)) (lf 16040468655) (lf 6241869907) (lf 3211543)) (node (lf 5704458261) (lf 16912982202) (lf 6913024035) (lf 3391829)) (node (lf 1279039888104259596) (lf 99135754527527676485877768) (lf 16040960235) (lf 10201653272)) (node (lf 99517145063557) (lf 6107619411) (lf 1666398938913718322) (lf 13087703092))) (node (node (node (lf 92919001325701) (lf 125358553464916) (lf 92919001325701) (lf 92919001325701)) (lf 132503030800529) (lf 68725987057741) (lf 3260711)) (node (lf 47830836387863) (lf 4228259873) (lf 61029942616103) (lf 3408225)) (node (lf 14966595743) (lf 1794255) (lf 8389501005) (lf 14227767303)) (node (lf 127005875314855) (lf 52232775721043) (lf 8389615675) (lf 13893025846)))) (node (node (node (node (lf 1597573) (lf 13422362691) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 5973401685) (lf 17249042656)) (node (lf 927837191354318982) (lf 1499191) (lf 52232909938719) (lf 3359035)) (node (lf 10330573011789929414664) (lf 55531042021381) (lf 7584161895) (lf 3441009)) (node (lf 123156108132496) (lf 1695823) (lf 1080995317913600174) (lf 109961363914776))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (lf 3288719403) (lf 119311441764553) (lf 3547567)) (node (lf 1543675923) (lf 101717107875993) (lf 141302345474257) (lf 3342663)) (node (lf 7969822190145161560200) (lf 7896134315035445444742) (lf 132506789404841) (lf 3391869)) (node (lf 55528894275619) (lf 101553310987325458780586000) (lf 9445818464107210014928) (lf 11274936360))) (node (node (node (lf 1630343) (lf 15033172047) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 14967087323) (lf 3424537)) (node (lf 3556941829) (lf 516155) (lf 59930162520133) (lf 3359063)) (node (lf 1302559) (lf 7969930299079227113608) (lf 68727060930667) (lf 12080701492)) (node (lf 1368103) (lf 51133264076821) (lf 1876181) (lf 116560312827956))) (node (node (node (lf 110511187435657) (lf 123159664394326) (lf 110511187435657) (lf 110511187435657)) (lf 3959857203) (lf 8389369941) (lf 3195179)) (node (lf 84023517438318590189256710) (lf 175926021586976) (lf 13208364209916567371814) (lf 3375461)) (node (lf 14966579351) (lf 1925339) (lf 139104127639781) (lf 15033171975)) (node (lf 127005875364007) (lf 52232641470487) (lf 2072701) (lf 125356540198966)))) (node (node (node (node (lf 1597587) (lf 1695939) (lf 1597587) (lf 1597587)) (lf 8560118009301034123400) (lf 5973401625) (lf 3195139)) (node (lf 3288473609) (lf 1396149973036711958) (lf 123710025162911) (lf 3375425)) (node (lf 101715094462613) (lf 125907840344261) (lf 7047274537) (lf 3539315)) (node (lf 3422855203) (lf 909391) (lf 62129856946225) (lf 117657945423896))) (node (node (node (lf 11074117765) (lf 13893173320) (lf 11074117765) (lf 11074117765)) (lf 3154468903) (lf 119311441666201) (lf 3326217)) (node (lf 84672462880915) (lf 1531963) (lf 9445746397716005191840) (lf 3195211)) (node (lf 102815008776339) (lf 44535120453701) (lf 128108474212521) (lf 3506557)) (node (lf 55528894308389) (lf 132506252353737) (lf 9445818464106941382832) (lf 123156577386536))) (node (node (node (lf 40133315338245) (lf 15435874383) (lf 40133315338245) (lf 40133315338245)) (lf 7583703087) (lf 53332555817045) (lf 3244315)) (node (lf 117108257235091) (lf 516143) (lf 13134568226422340206660) (lf 3440987)) (node (lf 6375612447) (lf 8560262142083443753096) (lf 8389501035) (lf 12483354682)) (node (lf 88858040197222780681601030) (lf 12544182333624451366932) (lf 3080296) (lf 126455917625396))) (node (node (node (lf 139277) (lf 138552827412566) (lf 139277) (lf 139277)) (lf 3691405347) (lf 139103322218715) (lf 3522861)) (node (lf 118207768879251) (lf 565315) (lf 131407143297191) (lf 3506533)) (node (lf 2214846489) (lf 6241787981) (lf 139104127590605) (lf 15435874311)) (node (lf 26940786663461) (lf 12617969311018801217558) (lf 208915598770268) (lf 12482797626))))) (node (node (node (node (node (lf 155653) (lf 116560715481146) (lf 155653) (lf 155653)) (lf 10920940892388331929608) (lf 122060287959190) (lf 7449862207)) (node (node (lf 9961593105864873607174) (lf 126459138850916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 169328347856932) (lf 1826911) (lf 3506485)) (node (lf 118209782210711) (lf 1630403) (lf 1071984270166769830) (lf 3178861)) (node (lf 794657) (lf 7315628109) (lf 7584210991) (lf 16912539772))) (node (node (node (lf 1409359877) (lf 15033172035) (lf 1409359877) (lf 1409359877)) (lf 3288686629) (lf 48933972287513) (lf 3326211)) (node (lf 82209907429036952849055752) (lf 855785096552431766) (lf 53332690018337) (lf 3547567)) (node (lf 119307817394325) (lf 8412670172895966150788) (lf 7584161865) (lf 3449251)) (node (lf 93469629776035) (lf 1712209) (lf 13577312605488510992432) (lf 138548666662936))) (node (node (node (lf 73735) (lf 126457259802696) (lf 73735) (lf 73735)) (lf 11879702699) (lf 1008925627905638600) (lf 3293455)) (node (lf 5704425491) (lf 104466222637210) (lf 7181475939) (lf 3211601)) (node (lf 6241345549) (lf 99135754527527676485877828) (lf 7449960547) (lf 3441023)) (node (lf 55528894275589) (lf 5839167571) (lf 811091) (lf 100067638165556))) (node (node (node (lf 79790579942186610048679940) (lf 16913129596) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7583703081) (lf 8389369947) (lf 3522845)) (node (lf 954862087049461892) (lf 105015911309471) (lf 13134568226422339960868) (lf 3318163)) (node (lf 10805829787) (lf 12175328519692063703106) (lf 68726792429645) (lf 13422878792)) (node (lf 127004935774371) (lf 14295802005) (lf 1024123) (lf 13087719478)))) (node (node (node (node (lf 9518817198302440767492) (lf 126456320278586) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402149) (lf 1777753) (lf 210014103650366)) (node (node (lf 1433735) (lf 138553901154406) (lf 1433735) (lf 1433735)) (lf 103915996881045) (lf 53332690001951) (lf 3424567)) (node (lf 48930482233365) (lf 46734143692805) (lf 7047274597) (lf 3309935)) (node (lf 123705863954585) (lf 15906480325) (lf 110620845065368920025317422) (lf 102264782405656))) (node (node (node (lf 4630618117) (lf 15435874371) (lf 4630618117) (lf 4630618117)) (lf 7315267597) (lf 5973286937) (lf 3482023)) (node (lf 14027071633) (lf 104465886920854) (lf 12986944728738600452128) (lf 3211591)) (node (lf 7969822190145161576596) (lf 98531217785703672605851654) (lf 128108608659657) (lf 3187075)) (node (lf 55528088969251) (lf 62127843385361) (lf 141303419347177) (lf 11274838056))) (node (node (node (lf 1122439) (lf 14228774996) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 6241869851) (lf 3227927)) (node (lf 29138736029701) (lf 1564735) (lf 1876069) (lf 3424597)) (node (lf 1279072873855795212) (lf 99135754527527676485861384) (lf 15906726059) (lf 11274616839)) (node (lf 125906229469349) (lf 5839151123) (lf 2072805) (lf 109963242962996))) (node (node (node (lf 110511187370117) (lf 126458065109076) (lf 110511187370117) (lf 110511187370117)) (lf 97318457376912) (lf 8389402717) (lf 3309863)) (node (lf 47832446984211) (lf 175926021586976) (lf 61029808365607) (lf 3440993)) (node (lf 12819095707) (lf 1925327) (lf 110016824881924623630630988) (lf 14228185172)) (node (lf 100617059360931) (lf 52232775721031) (lf 1007723) (lf 116560447045686)))) (node (node (node (node (lf 1204359) (lf 13423370312) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 53332287348809) (lf 17248944352)) (node (lf 1187857) (lf 30239992635415) (lf 6376054815) (lf 3391803)) (node (lf 10330573015638421454856) (lf 97926090784102505085681668) (lf 62129454243913) (lf 3457393)) (node (lf 1335331) (lf 663631) (lf 1076488969238724782) (lf 10201194520))) (node (node (node (lf 78582687194285503361908741) (lf 16912449603) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719399) (lf 119311441764505) (lf 3383707)) (node (lf 1812111379) (lf 101716973658265) (lf 141302345441489) (lf 3457353)) (node (lf 1269787) (lf 8486430125394151096454) (lf 128108608430249) (lf 3416479)) (node (lf 3557105701) (lf 101553901283135817486237712) (lf 9445818464107210014896) (lf 13892911144))) (node (node (node (lf 1122313) (lf 15034081376) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 14967070875) (lf 3490073)) (node (lf 5704425477) (lf 4228309039) (lf 59930162520101) (lf 3424599)) (node (lf 2214846491) (lf 8560226109437932765320) (lf 7584194667) (lf 12214255623)) (node (lf 30239724216359) (lf 48933972254741) (lf 1876149) (lf 117659824472116))) (node (node (node (lf 110512261177481) (lf 125358687682646) (lf 110512261177481) (lf 110512261177481)) (lf 3557187619) (lf 8389369933) (lf 3391789)) (node (lf 84023517546408279781031942) (lf 175926021586976) (lf 13208337187768711561254) (lf 3391845)) (node (lf 14966841503) (lf 1053962173398220994) (lf 139104396091621) (lf 15033491552)) (node (lf 6715398561535624495238) (lf 52232641372183) (lf 1711436586065690716) (lf 126456051843126)))) (node (node (node (node (lf 1597603) (lf 14227767363) (lf 1597603) (lf 1597603)) (lf 8560118009301034107016) (lf 53332287332425) (lf 3219847)) (node (lf 5435957257) (lf 1396146124410372118) (lf 1008928926708908190) (lf 3408193)) (node (lf 119307280507029) (lf 125908377215173) (lf 7584161893) (lf 3252619)) (node (lf 2886000675) (lf 1712335) (lf 62129856913457) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 116561655005256) (lf 11074183301) (lf 11074183301)) (lf 4228243499) (lf 123709622493385) (lf 3162383)) (node (lf 1220629) (lf 34638576050203) (lf 9445746397716005126304) (lf 3244363)) (node (lf 119857371898002) (lf 40136939708425) (lf 132506789159081) (lf 3539325)) (node (lf 55528088969221) (lf 123709085524113) (lf 9445818463007429755056) (lf 125355600674856))) (node (node (node (lf 22541666164741) (lf 15436734566) (lf 22541666164741) (lf 22541666164741)) (lf 401449) (lf 68725987057755) (lf 3277083)) (node (lf 99516071190661) (lf 516127) (lf 13134568226422340206628) (lf 3178845)) (node (lf 2080595991) (lf 745549) (lf 68727060930661) (lf 1597447)) (node (lf 88859811084653856798556166) (lf 12544200348022960848916) (lf 3080280) (lf 131953475846196))) (node (node (node (lf 9664831620) (lf 125359358771296) (lf 9664831620) (lf 9664831620)) (lf 3691405331) (lf 123709890928845) (lf 3375413)) (node (lf 100615985504407) (lf 581699) (lf 130857454854342) (lf 3359079)) (node (lf 6509830175) (lf 7315529805) (lf 1135037413930598604) (lf 15436144742)) (node (lf 57727112241189) (lf 12617996333166656798742) (lf 141304224653501) (lf 13087752250))))) (node (node (node (node (node (lf 286725) (lf 117660227125306) (lf 286725) (lf 286725)) (lf 10920940892388331913224) (lf 118761685827734) (lf 210014909087838)) (node (node (lf 1187975) (lf 131956697071716) (lf 1187975) (lf 1187975)) (lf 169328347856916) (lf 53332690034775) (lf 3522869)) (node (lf 1253401) (lf 1613893) (lf 130857387475110) (lf 3211631)) (node (lf 2214797329) (lf 14027432133) (lf 7449960551) (lf 92369177608216))) (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (lf 7315267627) (lf 5973385241) (lf 3350935)) (node (lf 10805715081) (lf 104465954168998) (lf 53332555800609) (lf 3178821)) (node (lf 119307280490633) (lf 1630279) (lf 7584161833) (lf 3473785)) (node (lf 1351717) (lf 62128917192781) (lf 13577312605488242360368) (lf 98967321215016))) (node (node (node (lf 188423) (lf 131954818023496) (lf 188423) (lf 188423)) (lf 11879702695) (lf 1794139) (lf 3326223)) (node (lf 46732801122323) (lf 104466155389082) (lf 6778806307) (lf 3342673)) (node (lf 2214764557) (lf 99135754491495030974873608) (lf 8255299691) (lf 3539327)) (node (lf 99517145063587) (lf 6107603027) (lf 811059) (lf 102266661453876))) (node (node (node (lf 79791760533807327459983364) (lf 117661971955796) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7583703057) (lf 68725987057749) (lf 3211559)) (node (lf 1237015) (lf 105015844126878) (lf 1892455) (lf 3342687)) (node (lf 10805829783) (lf 1695949) (lf 8389501029) (lf 1695751)) (node (lf 100617059377319) (lf 990910679573102740) (lf 8389615723) (lf 109963377180726)))) (node (node (node (node (lf 1106053) (lf 131953878499386) (lf 1106053) (lf 1106053)) (lf 97318121824393) (lf 53332287348821) (lf 141304224686305)) (node (node (lf 1695903) (lf 138554572243056) (lf 1695903) (lf 1695903)) (lf 12148056213) (lf 6510338079) (lf 3506487)) (node (lf 10330320810210796666888) (lf 55530236715013) (lf 57731273498697) (lf 3342703)) (node (lf 123705863905425) (lf 15906611405) (lf 132507192090855) (lf 10201096216))) (node (node (node (lf 2483200005) (lf 15436636262) (lf 2483200005) (lf 2483200005)) (lf 1351106279309082636) (lf 103971162662587912732344344) (lf 3490053)) (node (lf 7674638256168252833928) (lf 101717107974313) (lf 12986944728738332016672) (lf 3227975)) (node (lf 7969822186296669536392) (lf 98531217821735768159698950) (lf 128108608659625) (lf 3219847)) (node (lf 3557072931) (lf 62128917192721) (lf 141303419347121) (lf 13087604776))) (node (node (node (lf 1237127) (lf 14362001487) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 6376087635) (lf 3277079)) (node (lf 46730922074117) (lf 4228341815) (lf 59930430972003) (lf 3473749)) (node (lf 1279072873453092876) (lf 128106595131529) (lf 16040943787) (lf 11275395112)) (node (lf 125905424130181) (lf 102157552558725185994768402) (lf 2072789) (lf 12080242740))) (node (node (node (lf 110512261111941) (lf 131955623329876) (lf 110512261111941) (lf 110512261111941)) (lf 131953275027600) (lf 68725718556749) (lf 3326247)) (node (lf 47832447049751) (lf 21475344432) (lf 61029808136231) (lf 3490145)) (node (lf 14966579355) (lf 1794243) (lf 132507057873125) (lf 14362001415)) (node (lf 127005338427555) (lf 52232775720983) (lf 1007707) (lf 117659958689846)))) (node (node (node (node (lf 1335431) (lf 1695811) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 6510288983) (lf 3162371)) (node (lf 3288473613) (lf 34638307581975) (lf 105784551419033653416149022) (lf 3522875)) (node (lf 10330573015638421438472) (lf 97926681079912863791333380) (lf 62129454243881) (lf 3482023)) (node (lf 2617548835) (lf 647239) (lf 1974385) (lf 13892780056))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 123709622509769) (lf 3211529)) (node (lf 1812127763) (lf 101717040857256) (lf 9445746397716005191888) (lf 3490121)) (node (lf 6107389979) (lf 8486466157489704943750) (lf 132506789388489) (lf 3441021)) (node (lf 6778331173) (lf 101553901350691461298487312) (lf 8892402629997261095088) (lf 116559507521576))) (node (node (node (lf 13745036271621) (lf 15301640271) (lf 13745036271621) (lf 13745036271621)) (lf 401455) (lf 122060556427418) (lf 3522841)) (node (lf 5704687637) (lf 4228309023) (lf 55531981545509) (lf 3490135)) (node (lf 2214846487) (lf 8560262138234951729288) (lf 68726792478821) (lf 12214919222)) (node (lf 56628540153895) (lf 12544200349672429731908) (lf 1745077) (lf 123157382692916))) (node (node (node (lf 110512261243017) (lf 126458199326806) (lf 110512261243017) (lf 110512261243017)) (lf 3557187603) (lf 105181121531399715726983244) (lf 3440941)) (node (lf 87421443301523) (lf 21475229728) (lf 13208364209916567142438) (lf 3424613)) (node (lf 1318945) (lf 1679437) (lf 132507057823949) (lf 15301640199)) (node (lf 8486285992611741450374) (lf 12617996333166656897094) (lf 208915598884972) (lf 131953610063926)))) (node (node (node (node (lf 873787397950718084) (lf 14228676692) (lf 873787397950718084) (lf 873787397950718084)) (lf 7181131819) (lf 6510288981) (lf 3227907)) (node (lf 3288604689) (lf 1396149973036613654) (lf 1843297) (lf 3440961)) (node (lf 119307817394327) (lf 117111478853765) (lf 62129454227497) (lf 3375481)) (node (lf 3422871587) (lf 1695943) (lf 62129856716849) (lf 125354526933016))) (node (node (node (lf 13221666949) (lf 117661166649416) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 123709622493337) (lf 3211535)) (node (lf 29138736029715) (lf 11585104751532957909034) (lf 9445746397715736690848) (lf 3260747)) (node (lf 2214813717) (lf 57729796874311) (lf 1925227) (lf 3359103)) (node (lf 3557072901) (lf 132505178546321) (lf 1007715) (lf 126455112319016))) (node (node (node (lf 40134925950981) (lf 16107044943) (lf 40134925950981) (lf 40134925950981)) (lf 401425) (lf 6510321755) (lf 3391773)) (node (lf 117108257235077) (lf 4228341815) (lf 107598382910851810972958756) (lf 3211615)) (node (lf 4228112407) (lf 876621) (lf 7584194661) (lf 1105987)) (node (lf 88859811120685952352403462) (lf 12544200349672429617172) (lf 25233784920) (lf 138550545711156))) (node (node (node (lf 253969) (lf 126458870415456) (lf 253969) (lf 253969)) (lf 1482805) (lf 139103322218709) (lf 3391797)) (node (lf 118208171548823) (lf 680003) (lf 130857454854310) (lf 3424615)) (node (lf 270361) (lf 6241755205) (lf 1957999) (lf 16107044871)) (node (lf 57727649128487) (lf 12617996332616565440534) (lf 8255299679) (lf 109963645616186))))) (node (node (node (node (node (lf 548869) (lf 123157785346106) (lf 548869) (lf 548869)) (lf 97318121824421) (lf 999917878962077846) (lf 210014909087806)) (node (node (lf 1695889) (lf 138553766936676) (lf 1695889) (lf 1695889)) (lf 1387137825643986964) (lf 6510338139) (lf 3359031)) (node (lf 48929945346069) (lf 55530505183301) (lf 1908841) (lf 3244399)) (node (lf 6509830169) (lf 14832771277) (lf 7449960495) (lf 98966247473176))) (node (node (node (lf 4630585349) (lf 15301640259) (lf 4630585349) (lf 4630585349)) (lf 3288637453) (lf 6510288969) (lf 3416479)) (node (lf 11879456905) (lf 104465954168982) (lf 12986944728738600517712) (lf 3227973)) (node (lf 6789122479188201341064) (lf 56630687899719) (lf 7047028777) (lf 3506553)) (node (lf 2751766563) (lf 62128917192777) (lf 13577312604388730732592) (lf 100066832859176))) (node (node (node (lf 319495) (lf 138551887888456) (lf 319495) (lf 319495)) (lf 12819243183) (lf 6376104027) (lf 3490065)) (node (lf 3556974613) (lf 139100906021045) (lf 7181492323) (lf 3342675)) (node (lf 6241394709) (lf 99135754527523827993837576) (lf 7449960491) (lf 10200743943)) (node (lf 125905424130211) (lf 5704933395) (lf 679987) (lf 12080144436))) (node (node (node (lf 79791760605864921497911300) (lf 123159530176596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030849705) (lf 6510321749) (lf 3227943)) (node (lf 47830433718291) (lf 105015575691422) (lf 61029942616135) (lf 3375457)) (node (lf 12819112095) (lf 1925325) (lf 7315693645) (lf 1105999)) (node (lf 127005338443943) (lf 1761367) (lf 8389615707) (lf 12214460470)))) (node (node (node (node (lf 1335429) (lf 138550948364346) (lf 1335429) (lf 1335429)) (lf 101716168335497) (lf 48934106603593) (lf 17249042672)) (node (lf 1695919) (lf 846777897163456660) (lf 6376087639) (lf 3522871)) (node (lf 10330573015638421454868) (lf 55531042086981) (lf 57731273498665) (lf 3408241)) (node (lf 88521290481808) (lf 8707854109071898083468) (lf 132507192058031) (lf 13087473688))) (node (node (node (lf 4630683653) (lf 16107044931) (lf 4630683653) (lf 4630683653)) (lf 1351139265060569100) (lf 123709622509781) (lf 3514795)) (node (lf 1204243) (lf 101717107974297) (lf 12986944727638820388896) (lf 3260743)) (node (lf 7969822190145161576584) (lf 127008023060679) (lf 132506789404873) (lf 3375485)) (node (lf 6778298403) (lf 101553901350691461298487368) (lf 141303419314353) (lf 109962437656616))) (node (node (node (lf 1368199) (lf 14362992726) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 104576584825608357357961242) (lf 3326231)) (node (lf 46732801155093) (lf 4228341791) (lf 57731139264549) (lf 3490133)) (node (lf 1279072873855746060) (lf 8560262142083443769540) (lf 1941613) (lf 12080021511)) (node (lf 1026919682161262724) (lf 1744981) (lf 2072757) (lf 13893009460))) (node (node (node (lf 92919001391241) (lf 138552693194836) (lf 92919001391241) (lf 92919001391241)) (lf 3691421747) (lf 6241820749) (lf 3522857)) (node (lf 84022336846697872777953286) (lf 21475344416) (lf 13208364209916567371846) (lf 3514795)) (node (lf 12819095703) (lf 1925315) (lf 139104396091627) (lf 14362402902)) (node (lf 127005875298467) (lf 48934106488855) (lf 1007675) (lf 123157516910646)))) (node (node (node (node (lf 1335443) (lf 1597519) (lf 1335443) (lf 1335443)) (lf 8560118005452542083208) (lf 5973401673) (lf 3187075)) (node (lf 2214731785) (lf 1396149973036711974) (lf 123710025195735) (lf 3350935)) (node (lf 84122774184073) (lf 117111747322053) (lf 7047274569) (lf 3359091)) (node (lf 2885984291) (lf 778319) (lf 62129856946281) (lf 116558433779736))) (node (node (node (lf 13221568645) (lf 13422420040) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 123709622509721) (lf 3227913)) (node (lf 3422740499) (lf 101716906541208) (lf 8302034753247350751392) (lf 3162443)) (node (lf 10404369013426501148690) (lf 1646665) (lf 132506789388457) (lf 3473789)) (node (lf 29139809902597) (lf 123709085556937) (lf 9445818464107209818288) (lf 117659019165736))) (node (node (node (lf 22541129293829) (lf 15302516836) (lf 22541129293829) (lf 22541129293829)) (lf 3288719401) (lf 1810525) (lf 3195163)) (node (lf 99516071190675) (lf 516151) (lf 59930430971941) (lf 3227993)) (node (lf 4228128799) (lf 8560262142083443769480) (lf 7315742821) (lf 12482723847)) (node (lf 56628540203047) (lf 12544200349672429731860) (lf 25233784920) (lf 125356405981236))) (node (node (node (lf 6198790635083801870468) (lf 131955757547606) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3959873587) (lf 123709890978005) (lf 3457325)) (node (lf 100615582834835) (lf 1597507) (lf 13208364209366475784230) (lf 3457381)) (node (lf 270367) (lf 5436448837) (lf 139104396091597) (lf 15301927012)) (node (lf 1384489) (lf 12617996333166656897046) (lf 208915598884956) (lf 138550679928886)))) (node (node (node (node (lf 1089541) (lf 14362001475) (lf 1089541) (lf 1089541)) (lf 10994736881380318601250) (lf 53332287332377) (lf 3252619)) (node (lf 5436088337) (lf 101717107859607) (lf 53332690051161) (lf 3506497)) (node (lf 119307280507017) (lf 125907571875973) (lf 7047258185) (lf 3408249)) (node (lf 11208532131) (lf 1827023) (lf 62129722695729) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 123158724870216) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 119311307448473) (lf 3244303)) (node (lf 46730922074131) (lf 11585104751532957909018) (lf 9445746396616225063072) (lf 3342667)) (node (lf 6241394715) (lf 44535120453641) (lf 7449976939) (lf 3383707)) (node (lf 6778429477) (lf 132506252353681) (lf 1007699) (lf 131952670539816))) (node (node (node (lf 22541666230281) (lf 16107823216) (lf 22541666230281) (lf 22541666230281)) (lf 925745) (lf 68725718605909) (lf 3440925)) (node (lf 117110136316053) (lf 4228309039) (lf 13134550210374361710628) (lf 3244383)) (node (lf 6375596055) (lf 745539) (lf 68727060930637) (lf 1597575)) (node (lf 96218610196643) (lf 14832804037) (lf 25233784920) (lf 102266795671606))) (node (node (node (lf 385041) (lf 131956428636256) (lf 385041) (lf 385041)) (lf 29140480991253) (lf 139103322218701) (lf 3424565)) (node (lf 118209782161559) (lf 811075) (lf 1071984270166769830) (lf 3457383)) (node (lf 270353) (lf 7315497029) (lf 7584211051) (lf 16107233392)) (node (lf 10920688686960707141640) (lf 122060287959238) (lf 8255299647) (lf 12482895930))))))
set_option maxRecDepth 524288 in
private def p2331718 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c40918167025e110421f87d50cd21f420b3c01f00a600840138023004a024c04b809901360394099807f0ce2048c26589290f9e059c0c5809104ce1f6c28d855d0bb208bc495871e82cf026404b805500fa00940118021000600043ea800585ea1a6c34e86270c5219cc49a8721045a176c00284150e05048e265892d1032255446b8441103a0a3410b824501220a04091812701ae00740f1886b129a188449841238246059c14785cf01720b2400e81a105890a06334828112bb173c44048d7899624b440c812f025a035c4a488ab003a085c0ef88d712b7062c04848d78996007433b81e3064a256c33488d710d5256e43e88d78a1613044a688d709e52556496821b12aa1104146881d903a19a4412467181ca026c04c809700aa024c03e80250046009c0108053003e000c00086710fae17443e8888f85ea1a6c34e86270c5219cc49a8721045a250c38180048d431a8417a4671925a19c42e9885710d219a443d8441025e04b40c5888f0122091410b46718432086c4aa819f0396110433889598cd221ea4abc5e90bed223e3eb8829111d255610c804f043604b406b89491155254e0f082a892a30784108494f84de0a1a4a6c4c10a16137a338c8290ce221a24a5c01d12930c04181835490330d9440c839b073a0c8c1a9494783c20a8a123c2470d7b059c048468790da1374435467587360e741ab46638c62198a310c8b30de5186e39986f2857701fc04c809700aa020403e802500460084003800300020a2433d867f0c6618a4343865f0cea053c117822d08960e0c2a08363000a1af430d86210c92196c07782bb026d24a610d8219033e073a146c8ab051a02e215dc27705760a5a140c56508e20a04117467786ae0d541c283228cd324cc233841d1251198625786290dd50bae208829587860f62140c14f0cee1c54330407f850201f403f805500ae19a414a8099012e009401082ea928b0cbc1ab49398a361764474c8c905e51a8635088e90bb124ce233841d07b9195e396865685d70bac116869b12571ccc3394929895e247648e86c891bf237c37947038c36192407846db915e1a6a23ac43f08e919c621f801d08eb0364096421d91821c7a09ac8df0cb9001603f80050ce204d410e428181ca074403e807f00aa015c334829505260004001892b01e224a404c809700b2020401280230042014c003800505d61a6c34e86270c521974339867d0e42053c11782810896150410e83630c361adc332861703b61b6c38184751263142c2ec492f903a007223ac94308ea1e5c2ea878688eb13941f3847508d6158449787ad0f661d343d787b90f761efc19a89370a6a15aa497c931056624ba498c7c90f9e1d443e587d50fb624cc19a89370ad524be4978931128a085a497c937125e1f243e787510faa1f6c49989388ad70ee41ab44758ad611d420a85df8a22177a4a2c7cb039621024a1c4110bb5250644385cf0fad24fe28885d8927b1dac425809092770ee425f493987720cd41ab49378816176a26ec4c10aba142411784dd0cea1bd639186f48ff71fec3ac801c9253026404b80250046008449489358cba19cc0a78383045d24ae03f80050c92186c3388135043a01f403f805500ae19a414a8099012e008c010892b029e24a432e49338fae14d43ed49318f5e210429b8844925f24b4434821f0f6924b606f843f025924ae03e807f00aa015c33482950132025c0128021070608bc33989298c4e1a6c17549278b9e1754437421f8a720acc0e58216826b0d8409a821e843b1ae432b808100fa001c0018137043a0d8a334c0050006000407781d90c9a1c24334492592221b9a491c17d05dd248604183630c7a1cb435c490f921e1a1a469c2d711a60bb2376c6ef0dd9247e2548731123b1ccc374491b8d360bd248cc17d05ae0bba387c8d90e1d245e12f82f48e7b243c39e48fb91f61cf237ec7230df91a3e318868e922b1034489c467030612a2488c73f0e79243e319869905dd24363918720921714b427e490991aa1c72483c7210c521a7412d890582fa0bd2481c4830c0924063a1868b8e461a2a47fc1e90a0123f61fb86d38e861c8c36948fb8e7e1a6247cc41910791a1631886848e2f17242fb87170e7e1cba47bc62f0d0523d623885f691e7063404848f18e2e1722477c6b10c8b020c312864491db06cc14148eb837e0a0a474c6310e51239e15e85f5044a0bb2472c1b905051b3e0c382ee8c5f18bc36748e384e20a12470c8db05dd237e399869a91bb0bbc2fb88db8d362366399873091af1bc446ac73f0df5234e14b88d18d32233e39f8686919b10742ee88cb85de232639087230d39187e00580830c321cb431e461d8016187c30e48c78e2a1bda462c26f0509230e31886a091831ccc36448bf80160d8c30e871b0d750dc62bd8371090122f6314867e917717a42fa48b98bea22de2ec88b58e6222ce399871e91631c7c457c7330cf922b62858521108607a43d748ab838a072400e48a98a6207a410c436f86de0072453c1d509e222962e28296891703b424582d507ee171c14c48a388ba121425448a191421054213883c914321c420b883e913f10542148798913b219420a886691371fcc28887f491331fb420a87ee912f225444185111109225628d850b1111224e3f8851b0fe9224612f82ec911f035c06d81c50039) (q (ReplayFast.packedGroup 6 0x1c2432049e787e613ca4f2c41d084a1e6a4f1c1a50429278620e841110e1274e48089ae8a93274c2a4432386020c8a10ec3c3082208742ed473181f2100a281c3a1073a140a32fc65f0e610a3615382a501f60a322a4c5b90b760e342a4837293bf0b2c4eec57d0c0d276e22883fe93b307a44b2879c93af01d4097438787120e1c1a74903865e13ec203857d120527560df81b30f7527464e885270a2e1ef24e9c30106060d3a4e8c7af0a32210a4e7c74d0a4e1d8a4e6c0ff025d272e368871c916722cc2fc494580ea2512391c3a1073616e2364c7210e3e1c8c39987350d9217dc2df83d493930f0c1fc49c78aca158444249c58a4a17624e1c1e912c919fe33f82849363176c45a89b09383178c4dfc8b30bed26f63ac80908cff19fc37dc6fb0bed26ee07289b98906100a4dbc1e70b1e13f24dac26900e608624d9c2a1043126c633488b0890b0f2424283f4935f178c30446158e56185400546a78e361a9a4d6c51b0bad18de38d8636843b08741ea4077814a00d4090807691ef23dc1eb49ab8bb61c7c39986c901aa265c45849a98bd211ac2fb46bf8d7e0d8a4d3c1d105550a6e137829a841f0a9c10782aa8d7b0aa4153824d0d7922ce39888b30bb5269646585da93470b2c1554661874e178433087209343033c08a499f80ea0d524cec4c7099222fa4cdc5bf07ad2666137828293030c244c049978b8e0f5a32ac32709e5194639186508c6318c432a49958d360bba31ec63d0105261e12d89869327256c2ee4991883a262a4c7c3b301061b04395863a931b07a4152498b8306048e09185e093130f0c2ee821d07ad261e0918686930b0b2c153498382020aa235dc6bb06c5260626084d892ff03fc202497d83a208024bdc41f12f3061c087497788ce106c4bb429586120a524bbc30907b925d607f82a688470b2c15240618846018408a497381fe0ac41534971819e0f624b7c5170bb922c645885da92db0784152496b91621782329c5e1021e1c9c377865291e7062c4794969884e17824b3c0ff05512596197852b0a01258e0ea8296916322c41424961808a011c14d495f89b616f42fa48d384de234a4adc8b10505256606782888da31cfc36849558a36156c2eb894f916a17d249ac56f0b6124b62c684fa9257125c1ff492982ea0bba48dc2d705d9099e133809091bf13a430346b780d60c741aa46178c2e1adc1b148d781fe0a02455c5810912182a447c2710505207626084da90331cb430c475f866a14cc19847038bc617d237dc7230e69114e29f854309b105b60b6845309351bde1e183f68de70d1c04d83428d9717bc15e46af8b821822343c5270bc109261278249043119f639186ca8ce7161430246698b8217da32ec32f081118ce35c83628c57025c04c82f48c4f048c2ed4625883a176a002c43f0009137632783630c4a1afa011c4890c11008628385d88007079417082a28003000404c809700460084001814887df10542ed42c98772110425f42bb92221cba0cfc219033e086a146c1e50121068e133821882cf071c10b41359162176202bc5d91162253a000c023004a015c04b80990002001c3d28167010317543da407d8e66197202ac54f0b69000602a800105761e1c2ea807c80ff12d425f8169031d01f6000805502ce1e5a02cc1e9042d001e14488190cf9001620584410872219c14a8870800704d417a4001857601fc02c8055010201f40128027000e000c00080050a0e068c3e585330a721f643eb84c109be1bc437986330c4e1bec38f84f30bae0fbc07883290c9a1c2435741a3800a141c03f8059004a009c02981a3009e1d8c10f853b0a661ddc3bf877b0982253437886330df6077e2c084f08347039404d809700b2024c011802700a6007c0ef88131072175441d8669107e0b24159812f025a062c06b8091003a22ac0d141df85660014072809b0132025c0128023004e0084029853b0a6614e449681df08820a32121c6f70bb218ac39241df800a14e4299853b01320094013802103be20a441884dd1059077e0728053056604bc01080270046009404b80990136001429d85330a7224b4146818b025a035c049801f003a22ac33980910347077c1088243034519ce1b2839b073a0c8c1a8428d851a19cc33486868ce721fc26e887c851b2564434400581ca026c04b80590046009c029801f000a1d7c02780510ea21d8c10f82b3125a1dac33b866908821dca002c0e50136025c02c80930046009c029801f000a1f2c14685d5059220ea32fc6270c531c7c2eb42c98816016404d80970046009c0108669107e10dc41e83c307b21b2c314865f029e11c42e78846851b0acc41c8813025e04b406b80df003a22ac41d82170cd2077c4ad883e85030cbc202412391920bd2002c0e50132025c0498025004e0084029812305661f3c14087d7000a1f5416487db077219cc220835901221c0c146467385921f6c13386731033189c48d46738ce61bcc117894d0a9e1f642c785b48e07062c09483e105ea12fc34d860d0ce3189c3ee873109c7178c2b285f48593146c2ae82f511be138a002c099012e015403e802500460084001800100090a3609182b302ce1f42140c1230566059c2e887d082cf026404b805500fa0094011802100060004447412380fe04cc072809b0132025c04980250046009c0108053003e) (ReplayFast.packedGroup 6 0x161e2c38606951709840c282f4951310ac41d496188da157c2f9406192c21d4a02dc061022a0f7402d8314835713140d54a878ac217d2542c8c905d92a0e2ed87291186248a540c6d107f129fe0c2862294fb08140ca820294f7218c00d801100321c5253cc5cb10d129de24186088e57212c3954a1f943e15e62b9857910be006c00880190039287e44288570aee006c0088a1e94eb1dac35d41ab8356136a483c425120e176a4d3c2cb134d29ce0c084ae874b169c1d283ad0c7929c60c182ee946714942ec8729118628ca537c201004a080a536c459095129ae0228043022529a61bc837707b923a6292826311d217821c9c393072e12b2533c3d706fa0f62532c0310c32199252fca5f0929298e17e82f907b1017e02f81850229298636e849494bf0f1422383d694bb12240794819903203ca0acc15702b21822514c399072e181217fc2fd05fe1ae21d2c5a70b460e945144a578f66295a52dc46709512966168860894af004400d80190da928d61688a3494ab05f40304a538cce0772528c5810c09293e072810e8e5700443954a4d85a2248a524c8e305a22922525c6db05d9044602280430221292636d82ee948f0b6416d86228c2f0ecc30b86c0948b098c4824a438bde0b440114a1b8f9e286a520c1b509b528fe3f4801b0022006437f4a3d9186282a51dc46707ad07d612681f4947317bc0114a37819225ea51ac5ef144d0a7e280829f080928ce1688a0a9463008c3f64a2f8c0a1b4c1fa4a2d83060bd2515c2d105d928a62bf8632944f16043034a258c461a8c1954a2383aa288626084f293df00444f74a1f80321b5a50ec3c707ad286e00d801900221bba480c9010c0d2866457869b1235285e457869b14152856505869b115e23b2509c0cf050928460418a0f8e16162a506c3a51241282e12d82ec93e7244430349ef803600643fd472b80361caa497c9ef0c0d23be1ca88ef065923e649387d0913f21ec29087b8906b1ec43d5861e9063208c42887710c3d20b612c8551124120a62f1871d0e521c7c48888c311b226bc17782ed0bee05642238495013a1914372482581b203dc07a8127000601bc048482190a610a43ca47ad8f5a214a40bc839084e214a409c71308321b8a3f1c89f10e210643cd47c984de1ccc14288af0d111eb620a884e8f1f1e3c47c87908f1f105c2158798876f0edc3cd842b107d0ede21484270f2102b603883bd01590e3e18b83b708f60e3a3b5c27304ea18723afc7bb0ab61efa07ac0f5027202e23adc5f90bea118c23985e50d751cce13782988e5b09bc14b472b80321c6a330c4270cc100763bf801c8e331dcc38c47158f061c52389c7490e251bfe3aa86fe8ddf1d44377471b8ed624ba371c76f0dc51b663bd86d88daf1ddc36b46d58e9a1b52363c7630d8d1ad61ce875e8d2f1d9c35a437380821a5a181c05106050bde3ae82f6866b0e7419a4331873a0cc2199c39d06650cb61ca832c86570e541954329872a0ca2196c2fb06590cae17d832a86530bec194401b80360dca008c01106e5006600c8372803b20c400e4719904a007238ac83500391c4e3c7801c8dff1f8c00e46ef8f920072371c82100391b66416801c8daf20a400e46d58f5a0072363c81300391ad640b801c8d2f1d6c00e436d86da0072181c30300390bde17b801c86030c0400e400b8d2e002a336c6970cd9193e34b864e8c731a5c31c40838dc6020a356c71b0dad199e38d86668c971c6c32546a38e361ab2319c72d0c65186639686188c5b1cac316466f8d4619ba33cc6a30cf11a4e399869281471bbc05140338dde00ca359c6ef0da9191e37786b48c871c54389463f8e2a1bfa31dc7150d65172638c85c8889f1b6422743cd8d8e0f32051c6470145020e32180828c5b18ec04146238c7e020a019c62d0065002e311800a933b104c4f949038a56240a146c2b105191526391854886c70e641b1498985fe26724a4c4111311198629186608cef252433b49a1884a26824dac53b13691ade21f86b6903b142c40e475f86061d7a10fc075043d22b628f88ac83bb011c0ee41d9808e0762077c04501dd076e02381da879b0bf41e643b387260eca18ac2f90629162e1cc858a892b0e5c24a431385f20c4a033c04300cd0196021806480c7010c031432d80920cb2195c04906550ca6024832887630e4c1d843b587260ed21d7c393075d03ce02280f281e3011407849b78a6226da1e0c39b078107d602781f483e7013c0f9489d93c2227224dc39f093516461d08590866b0c0c19a433186060cc22c9c3a10b250cce181833280ef012c03b416d873e05b2502c39f07362812504c32f09f5267e197899e8c831904041481980162064324467f88e219fa503c27504e606dc30e46198c32002a502c4b710a523c6290852511091a5635186948e7f19ec348c73f0d21091e05482468e0b171426d46c98d92175a35cc73f11e10d8e1b1858b0d721cb43824a0388820ee425b472192221c7237dc7210bc61bea500c48307fd27fe20884250f31040e08182a6932f265c14249fd81ee038a00fc01f0c3927ee07f840093f3013402782a2937b20044de49f78c0a27d6249848f124127ce253833907e927c6210841d107d27be2be85048cff035433f49ed81fa126420049eb873e0e6c25e49e98bc617da203c32f080d1c2602981288c83))) (q (ReplayFast.packedGroup 6 0x2b0e3ac8801087e01d43fd87df0252039456141658262059409647fb856207a410c8131025a0594133434b90021d64137834b0fbe0ac40f48219048e04c2315c5a1066e0cb440087590eae1fe4141828904de09cc13a80c701a21f7c30a878b0d4a18ac28385210a16146c3d4880b101a0ac40f480750552086407d82668c570f3c2ec871f0c36137c26d837f0625168619687fd0a3e06fc2d08421084e10ac40188070f1604d414182890176176438f861b11b2137c182862a8b4316840df87fd0a3e0cb43ab87f90bb61ca438f86850c360a0c14484df09b609cc13a80bb01aa031c0688305060e1874401878b0b82176c39386ed0e3e236439488c30e3a24443ab87f90ffe18ac403818305de1fec22b845d07ca1aec219853f155e20123fdc235095e12a405081610c4516860df87fd0a3e0cb456988070b42176c394871f0d0a186c46c82830512137c05d80d5018e0c14401878b0c5710f41f2845708fa19a440745a18ffa105c402842b0f16102c28f81bf0eae1fe43ff813505060a24137827304ea03443ef861d01fe100c24185d90e3a1ca448888c30d5e0bd40bf8a4689ab199c31144d38bb21c7439488d511861a14177817702fe0e24311861d09a31dac5a24389846e08cc278434b84de1f7c1a2c1e905620a92196c7570ff2171426084c509a20e243fe851f099a1764394872711861a1432382850506030406380d109aa18643558635065a18ac031432d86960d1420b832c8713130440583890a6613343d443898982202c2e28389100e060c26687a909a61ca42ed840b083a10542148803100a1e2c1978501080a1adc0f180f90ff5134e461868505de0bd4142828304a6031c0d2878b00ea086c1588ad8899b171429081b912b617621c4c4cd101a0ee41c444cd89a2130440585c50eae1fe43ff851b0bb21c743948725119e2444342864316860a1414180c7034a06e4269878b0f5216842d380750afa08dc12982651412188c10a880509262bea1c4c4c11016133440785c50c1a06fc14185cd115e200c38f85d90bb6148420584110f520e2440244d18746133440784c11016171426885070a3e148428d84cf0ffa1ea44068283115e1c7c2ed840b128a201c3068389100a104459b438990020cbc59d834f12560d5c4f7807500e60e2403f4945881610542148805128a1e2a268c5c50bb22b8439444cd8b7a2d242fa84cd09a22cd25a4c5c50e761cd4342890d0506133c2ec4b358b8a1764394871f0d0a186c46c828309a62cd25a3c1b103861dac30c8b4581820a125a1c5c5098a0a1406080d10c392d061418b3f8b8a137a59ec1b10c392cee2c68a089673163427e4aa38a4a2a8c0f487a8966f17344014aa38a46146c55141f392ca07cc5044b35963a17d2599c5190bb12cc61d185b889eb242427a4b2f8576181a546c5e515192cb635d81950c392cae19383fa96530c5c4f74adf91862b7a492c609124a12a2066c0bf019a1862593c5c10be92c7e13788c30d0a1a3c58f82ec9203140427d81d10afa24043964b259222289a591c5e70bed2c862fb85f50706116c35d4b1f852e07e414146cd85da0bd456882d30312248231fc63f0d992c762de84d896370a2414180cb0ed52c6631e86230c321dac05e8284932f1c1414148f7819e23dc39d87350d0a19f44cb48f7819e19a42fb8a130b7e23da58bc5550d7513de0e884f6962b115c4f44add8792123c2c08adc96270b642c1c2db124115462a88582905b096441689210b0717942fa457f8b0615fc4904a078512281c142491f923e17da588c0350076085a587c037007e085a586c1d109e92c2e2aa870295cf2b9c3744b0991b21c0a583c0b101dd093620182a9049a05cc1724aeb95d60fd2582c46b13d12c0e38182d711c12c060f782aa95af2b5c1fd471187120c8a1d6ca270b7a13ba1d2c69d0dd61c443a182f30c16008c0bd81890b0615fc2f68921074a0eb41c184a691fb0a9415482cb01ca23f43054aff84ca0bd248ec91d07a92bd62f58af495fb0f0c1fa4afb83a207a43ef82d70d5e0a5a57cc0b701dd2bde0c482f495eb17b44904af384a60842506c5c309dd0eb61d68a0c95e323542774aef84b60bd2576c0c705112bae2df802295d315742d148e584de2392573c8c107ad2b9627787010dfa1acc3a183f515c716fc5574ae18d0a23aa50cc26f14320a0a56fc26312352b761938a2e95b7180c2564ad985ae1f7a56bc6b30e012b560e4836e95a7109c4c54ad185aa2b3e0bd82ee959b038c0964ac9817605d409842f184be158417888db0be9092e1258ac8959700c44b8428783860a1a563c0d5158d2b260d0822084cf09a41334ac785ae1f22562c26f15870b5c14c433f867e1692560c1d1084529164618a44957f0ee41ac4abd826a0a1255dc5c10c0d2ae615782a8956f0f241e588be956b1aec2488622956709e413d86188e1f1c0c38785a29563178c16b8608955b2ab42b288c70e6e17d2557c4890c092ab62b28a4083e7093c0f94aab89b2170c1ea4a5581922952554c10105012a9e2a186b8954b107423289be920b1cec4618904954720244b287fc954309c433f4a9f8e4218220a9c2cf02a60bba54ec5e911e9054e0a982be953708dc1b14a9988e2270254bc25705b20bb254ac52f152707bc27e4a9184822482547c71f11b223d2546c5590be9) (q (ReplayFast.packedGroup 6 0xb5c14b4b8f90be2e3c1b583650af6218c29b8b9310b6153c1ce839f065a2e5c2ed8b7f96fe213a5ccc63304aa097431e4b97873a0e6c2ec85db0a2e102c2088839172b212c18d834e971f217c5c9885b06d20dac5c78a1e9723142c5c8452990be0da41b58529143e092c5ca87b3036a153c5cb885b0f66207430d871f16652e5e1ce83a10a092e565c7885b172714c42814b91848620725c7c54f0a16176438f861b103a2e360df8b8b8b9e1f3a294c54f10be0dac1b288630a5215ec5c587b30a6e1c0c39a890d0bb617645c6840b0a2e19d441c4b8d8bb2176c28b88390ba201d442584250f292e2e2f1894e9713246c46d87028a53217c1b5836510b615ec1b585290496140a4a7c94f16652d5e4418b5710f52e1e0b78b5901212e1617688db09c52e0e47887be96031f5c29087a4918f1b6c46246818d0222f4463873512bd04660f78b0102320a925c0c7b50a4221a25bfc40b07fd2df639a85c50dea136a5bdc8cf12222b144dd860894a7294c523495b8bb209bc4ad4b79865a17625bbc7db04c61e925bac5e3004528c651887ee96e7031c0be800685bb0b7414b4669915e2364334828496e30bd41778289050609845b7ca47143b03443b540bf817e28725b6c90d13892dae45a84e296d306f43b54b678c1209043024b658c8219340794b6385ae1fc259dc56308d217e20d4c1b7035218724cec5750ada29ea412c6af12c51bf620686fc894f004c41243d588ca178c2fb872f12222abc20686d1078612241fa87350cfa0f5439c86ed133a008c12086f702ba0e6402284a9094e027c31186a306560ddc31686c10b020eca1d2c489074920b6132882c8ff714c43fd457f873215fa55ac397156927d61cb89f4904b0ac4412434b85f20d2a56ec5ed15b92ade17e8ab6906b1d2c41a46bd969a1af24fec43911ad260629689fc83e714ac0f9450d8a1a2602036c53900d927be20886f691df012447745798a5e2cea2b8c5710af1200640089ee81eb036407a46b580a21ad219ac05106690cce02883328df3110455f463f89820f0c193840f061213cc31f83d88de3103c19383c30982143418484df0de21be436886470c5e0fe41a383d901ca014c5b0c0bb0259243e487872c96af21045ab887296bf130428684da941b1b4446a8a0d07f12d760f48b5b8a5a1402198c05106612d660f282e105492d5e2898581136128862868a2096ab02ec5734b5382021022539c3a914e52d461d484ac8cab1434260865496172c2c5904ae395c61e8a575c48915d505be154816f05492d3e2f1860495e706945794b4d809a013c15443538426029c136406d80da0c7c1a94b4b83d20aa25a4c1ad0c392d0e2b08702966f0b642c48606966b073410d4ae78306119c573432387160c8a380cae30e811bf61e184890dfa16040e888fc8dfb160428487010dfa03943a182a7059622aa594c04b009e0862593c4e30f392b9e57384a89647119c4924ae391b2138a380c4890b02142438086fd0d661d0c57183f68a13130428484f0846301d410d419783120ba415e81970462187a58bc1ef05512c460958035025d2bee01b832295cb1ed43dc840d0f6d237623585e303062372053c213014e085a570c0d5018e1e5a561c183149f178c48fc46b123d27f60e681c70606140248ec91d094d26c6193841309122b942de85c3145d24ee2ed82d7153d1e2e21d893a826b171409a85dc88bb117424384a88d9303fc21984048d4b11ac0638429136118ae210830908e21b2230ac463164516861448283018203442e082730cd218742fa846308e62c5a269c1bf0aca2c9c141434b8c2a1a94189432d916a1c0a09ac62109b5015602a8803026a202c28580d50b420cdc19687570ff21ffc2ec872911861a143188289050a06940dc81b1038609bc13a876b0f52134c3ef8619059618d41a5862b0f1605f408a82f50132019a315c7570ffe01d4158862b148d0d2e2088425100a25cc3c5413580aa200c06a834b0f5214840dc813505110d2e02a880301aa0d2c3c5817d084a22c44de85db04de0bbc39487df059618c40f48a4f0555203619788fe8697168403a853300aa200c06a827d13ee201c220880d04de0d2c3ef82b103d20aa458889fc901b0a14457871f11621764208851b100a2034197856a93ef107423389aa80ab06fc02a4059856201624dec69d0eb324342ed44d38bb21ca446184d305d918ae0bf82f504a6099410d853b1019015631581350c5622bc38f85a1065a141c285851b1016203402a878b0eb2201c4a2c4290bb51d663ac88050832176a3acc3b9087620041978b3b069e24ac59440558a362034285880b0a421ea428388af0e3e1a04463867b122220043ac87570ff21ffc21f807500aa2b0c1338945100e0ee455f8357060a0cbc27088050a9e16ec2da860d0afa163c40780910bc6158c2aa860705b2024c4fb4945915e1c7c1f785db100a251419783bd137a079c2804ac380ea10fc457871f0cf6244446781690fbe09bc5618ae1100e0fbc40280fd05012b8621f83b9157e0f8450184bf09061834558880e82d30ac407d812e80ab10fc285880b02d2015256cc2b11151015629087a900ea146c406850b1016141c400875904ce2b641dc8abf11e60c142c7805509c12b664038191077a25142ed4169887e062c0b488070bb61054402832f07fd) (ReplayFast.packedGroup 6 0x62253c05d094d006e02e801a848f0174123428d80ba0a3235ec05d0d7919d602e88f281230174048466189c20c141f2451d819e25ea217c8bd0e6a138a1cec53310190a7e197829e86f3147426d42218a5e0ee41a7419989520de4256407785a20bba02ec1990442212c02e862510a5017602e839d0442212c0cc80770f2a10942eb40778442212c0cc807710720e9e21085d680ef066403b805d088219d429c839f10ad088611085cd10c50e461d38309078610ba0ccc19907221f3a30fc2cd05d90e4611085cf10c5066602e8729118608844318199072211f44298183122d0e460cc839100ba1ca4461825f05ea05d40c1817d140a10fc3ca439183321ca4461883907220174291825f05ea2b4c0ba817d10a6281421e879487230884431805d08ae11f442981830cc1066602e87291186212c44886851186017440a876507220b6416d825f01aa0bd4142828902fe066413a81bd0c3d1ece3948723918622422afc18915fd140e06a88e28743074407282a280ef01dc3d9439d873a0e8428385110e450e7e28d85d8844308842f1805d073a0e7c2e985d510ae212c4aa841116fd0b9e12f82e686a30c9c1fa42218abe0b5c3f4822110b601741a887030e6a243449f422180ba01dc3d9839d03d22d6c28188570a0e08822afc7cf0abe1fa41a885e300ba01dc3d987030e5e2444513885b03d2140c2838b788abf178c02e8a870bc60174397873b119e244446186850e5a181c48d8999118a08fc132802d102a1d941c882ef0e661cb405881550a53065430f436b8ac222e21b4c55f06cb11cc2fc42218ab62de203bc22100ee0d462b0805c8443017403b852516f1023624486f680ef218c0468076811f2914394408d86d60da41b282cb05a220041a882c105860dac1b4808f011a04ec00b822087372874144435186d60da41b282d1100201741318525102a1d941c882c70f9e06cc2ec872911861a1417a828911da05fc5b7407790c620843f4805d00ee1e54294817d11d1077626a81dc80ef0174131852511ca217c02e826303ee0e741cd839f081624744278417082220e4425847d096e05d449c885706360f9403b8350923b0e741cf89fa91cb2a142f0485f80ba14945c7885304c6262a410c05d0a4a176456f87288f5b16fc528470f87861224573442f88ce2472173c5610e1d09ae07283fa810f1b6c4cc405d810e1e541d0839b05ce217c02e85b504a614a40be8626810f10bc43183a107360b9c42f805d0b6a023c04388210f5a239421e84370882213c135883910960e841cd82e710be16d412985e3102a1d941c885db1382189c38e87290e3e1c9c236845f1222230c46c864702b20bb448d8a8d05b21fa44908097013e27ac42d83270a2e0d224f5c1e917252396431825307360e7c4e0862708ae05d425b47ad87420e6c173885f0b6a023c043840b0f5a212c21088390cea09aa3d6c40b11ca1ecc33a8839082e1eb442748e5810e0b9c42f839b074216d404781f704d5208621783a107360b9c42f805d0c2216c240bc0f7055117ee0d98288885f017421744bb830e189a217c85f07420e6c17385b10c1a16d44298253011e021c1358183171a189a02ec42f10c601741cd82e70742217c30685b704a6141c2ec87291186173442584bb08ae173c17a87cf02ea26ac20589ea89770e6c17383a110be183425d85b6847b0284490413584b6262a02ec42f10c6217c5c588530a0e20543b283910bb21c74394871f1222230c342866f0c3617ec02e8857037e0a0c14485c10b8a04d426f85670aae00bc3b586bb090e1824523825d15ed017628388150eca0e4429b85350f6620e40d988ed04b6261c1768201040a06240bd823d00ba1dac31145fb902e208429a853b0bf6215c3d988e50fd12e3e2fd8820885f2e3c2f1885f0a0e10bc3d9853710ae16be2b288b8885f178c28385d90e3e23642fb842f08e2212a217c5070bb2178c38f88d90bee115c429825b0bb21ca4461839b073e0bd40ba84b7085e10f44278b9b0f2912ee1cd839f04a616bc17a817509752e7e0c48644971f12742f882e710be0e6c1d08611171e16da5cac1d505392e3e283808f010e25f442b853704d525f65b585d8929f11ac4e042dd84ee0b723d6c39d073e10cc1ff4529873a0e7c20584190a5117ee1ce839f081617ea173c3690a9e1eb428382e70ae22de443142e78f5a0b9c42b81b510ae141c2a7839d0742096c2ec8b910e52216c337820103a214123d6c2e70f5a215c290854f036a096c5c885d910b61ca4281866f12f91eb6173854f073a0da41d0857110c6178c4a7872389f6216a2fdc9fb0f5916ae1658a0a8a530ffc42742e78f66217c5c787230b5614a42a7836906d62e544318a1f0c1a17ec17385db171b102c40b88210ceb01d433a42e78e3a233c0e882e703d22e345c8885a85cf0da4047808d06d60d943f482e705ae0a5c13b82c110012e562d5854f06d60d942f8857b065a2e525cec25d12412e565ca88390bb610842e8884a972b0e741cd8b9d00ea1e542ed840b084a2e525cec9370ce9234e24e86108e47217c5c7854f06d20dac4698857143e267429b8723041a094c1968b890bb617643f4840b03d219d442d85171071234e2a7836b06ca132c2bd85cf0f9e06fc0e88b9110b614c40f487230fd2094c4694b9b82fa10643134b9784de)))) (q (q (ReplayFast.packedGroup 6 0x1b443768aeb090a06040cc858294b70ac45d589110da20ac4001804b00d201bc04882e3128e1b1c52d86e2947728ec1774a9f8f961f143e98517148727445214a5b864e2baa51dc2cb12e51bae1e7861713ee2dfa091c6eb01ca048c21c83cf0816176c38e86d11716185a4dec9bd05d91bae0918081011a1baa425c9f910960a8a375c43900ea0f3c158840b0c2e2ec424483c30dd62d5409346eb854e0b2c24483c309ce05d452d44e78dce1bac3688911121a0fd430584e70bad048e1e7808d01020ac409180bb088603fc20582a705960ccc5d88bb70a2e175c38e871f1222230451d84098b7e29dc204412381020ac41e7844301fe0aa40f0808d06660404205812300d2049c0ba8bb1153e2ede4fb87ca976327dc3ec4a9f8a2e175c39386ed08ce12a424184089523202c2f782d1153e176a52cc5ef14b1020604087b90ee2208c428808d10fa2a4420585190bc21c74394871f1222230c46c85cf1102178c59b89e908e6247a37dc47113d116ae07f85ab054d02065d88a910df60202522cac30f8127463a1890d0bad1bee5d883cf176e1f042328a45011a102c21c89d10df6175a591c48903062c8a5ddc94f10f1128625082ee9773037c435851902692ede2e78a9096ff0f543ee41f5855207d41534b6f929e21ba54dc2fb05fa207c24483f49523102c5488b6e84a3176c39488c304a128e63db87a905a22dfc51c4a91953602342058bb10f7a1e943d887ab0e961edc50281830912176c21f87290e4e27443d788c30dda06044d88acf05de228c0cc858515212ed62f087290d0a230c3e9876d109a207c0c1845913160bbc3588afc9767011402483fa9763102c2c885da9323096c4c846178fa627dc4324257872a1c9c376872911860bcc0cc861704ae0c9c1b14b7f8e42176a56ac25d05e9185e1798199095a098430b48f3809623ca1d2c2630a4a0e9254dc43315361e944fb87b49537023421c840b13a204d22c8c72911862dfa128ca7105a21f144fb880282471bbc4fb871a811b048c1578b4d011a07a455c82a502de03fc07b811f1152141412885911536071456a4a9b83d22ae408f80ff15352ebe1288504811b102c04687b90bb6048c3b8882310a21ca438f88c311b2173c44085e30bea17dc54b8ba98706247e30a8a8d15de1afc0bb817f0c89023604689368d0f060c48f408d8d0e048c38e871f0da223642e78ba901ca02345d6cb050f812e2e24489ee811b102c046843f171502364a78879011a21ba5d4cba902451a1e09184390866102c5d687b910ce20fc2e7868711021c7c42bc47110ad2eb62ed80ff17531ca44618ba8975724a40934ba9855e2e9615382cb14e12a962f18b75154a2192091c123056207a42058ba50faa214441187710bb61ca4461868516a2259c1988a8710fe0ac415482a5023e0b2c17782ed04a609641088af9034a0e6a5d2cba502452e9e38e85d6974b07a420585db0e52230c15881831747108c1774ba18a361f5a5cdc0e505512e4e0f4842300452d4615881e900ea14cc10c825308460bb2476c2b111d906060c08b508247102c0918b6f8faa214441187710f72176c39488c30d0a2a5c22c86b115f2189c1778afd84c2291a57cc17702fe188a358c1a90735116613a80c11161048e272840b052204145b78337087210fc091874f0f8e1f343d287d30fa212241e185db0e3a1ca439386d111861bb457e89ef06561aac358864f15f211640bd8189152e289222cc4a9033211643194af9922217ac55780230a860b6c57c86b882472dbc21f8439066e102c2ed87270dda1ca44618acf140a2a5c4fb886510921da424481830c4e048c0cc84ad04c2263a500c45b08d214fc5008362959f0b6c56740b7960e03bc05b88b095fb122457e4a25872a28925c7c9110da20bec575881e971b011402489c90ed92dbe5b7840b171a253c3e04b8d88162e2e4a78183130e211a5b7cb6f081627dc2ed872911862dfc5c3c5cd0f690e6e1cd828296ff096c51648c9919229c25b7c7a50f96149c12d8ad296a7188c523825705e52bde43c8a43101d157e29f89210abe289a111c88f057a088c1764ae782f612a256fc5e315492a6e02c85331513175422146d3891228e436986f6950f07a42988500940b1edc3da8489140929163db83d50f69289e5b383630c092876342861b16811b6e36d888e940b0f0c502416d83e20b841554101820202e40b68b528de70d1c3798062940b035457341978166065a4d1c0110036268a500c55f1241077602381dc92d3149c4b449eb856207a415149a785960bba4d1c0190e2525ee169825905d924e6008801900361b5a48ec319003522a613388a8883707bc280416783c2059a206c91d081a106c41e491d90ca104c41d419782f6065a479c071012123b60f4896691d30ac45a548e580d22c44096824700760842191c3230b69218e2be84f91346182a0ffc2ed134e07fa42fc53f1535216e03b813f057d215e46c89e890a7060c52446b5884a2a22282c5050d6a13f2427c84f110a147c422484f8a46146c420484b83ca024241cc5270a422102410c01900360c02340c6810505048e1318122902b0c741f2480180361b1a3fdc5270a4a2112091c52502451fa611a8b188f9f074416582a28f2b0cbc500405d80ba2e1a3b2c05d0ff5099e02e826680230174008401980ba) (q (ReplayFast.packedGroup 6 0x1eac3d88005030619cc3db80ff0b9a100c30887c10906178c2358b050e5e1cec39a87391222230c48686ed169e294417a85d9095615f43df82530a0e2cc2339c183091210541f786270e3a1ca4393891111861bb456782ef095a066445186729063178c244841507de270438e87290e4e11a422d891111861bb459b8b4f159e1614490818905ea1c2605084ac8db72ccc3948685017617ea0fccb330e52230c0c182ef0d0a0a2438e891111aa146445885c10b8a09d4514898b04c207e4279804905f606a452344d18b222cca0dbc18305de0bd41308b0510c220cc3c08b71148e06dc26886b08d5305d409441ff84b606cc57781ff02ea1c22243c9f70f4901f620e84868053060c16582e305c20bbc04886990d36024c488807d115e053c142828900521704357876b166e1234311465f93721822315c71d0e52244446186090947128c1774487890e122408e85da890f0abc1e784870c2d170e1688804890f001407f85db0e4e1bb4221c9b912250e262438a6c80ef1b6c03b408d8cbe17da040c5cf10f1007e5ab8884800b0204158840b003e1dcc002808d01fe03dc07d811f024a173c2e985d5110221ec22185e312aa21fc29d831584ce086a046c005003e0204158808d01ae040606d89530e31023600f808d01020014080807510fa0ac42058127062a072c43d850b0bae1c7c46c84e312b90c563b985cf0ba60a9c440887b048e178c4aa821b0a7621fa092c1c503921c62080c87d107e145c544843310ce173c2e988810c5621ea002c01f0ee2208c428808d10fa0204158840b0faa176c38e87290e3e1b4448888c30d0a198c460810101ca03fc07d811f10e2049421f886713de123c24980d508b2238c4588289000a17041398031166e1874418865915f204dc17a80950291049643887d50816176c38e88d50da21dcc41f8517064e0fe450685c70b861604279887f03a2099c10881a51325040620585db0e3e230439486850e3a244446a87711046214443e81f70522040443883890176049419b843f000a219c1e183d714ce116423088b1051217042e2827300622cdc30e800b0c321aec35486650b0a0c540ec850b09e126ae15880030ee607844a382cb05c6024444889b510fd04961c4812510e2102c2ed872911861c7446a877110460ac40fb8291107e110c28b832701ba036407787190dce03440f08af305d90e26438840b0bb61c7c46087290d0a230c38e88d50ee2208c42882b1071210fc03a8867024e0f0c0ba80d513560bbc17a800511620a2453384610596094c01885c50ed60694151821b0d760744283858509e10e26438840b0bb61c9c323872911861c7446a87711046214415881f7052220fc28b832708b203bc247849301a21b9c17782ed02ea05fc093805306920d1c1bb8031131213cc1c489b1832a20c2373c2cb0c062c34151440985c6251a068c4590bb61ca4342871d12222354144899301a217042e28273166e13cc185c6190cca0762077c91101dd040620585db0e3e2304394868511861c7448888d50ee61dc4428887d056210cc21c8867066620fc28b81010176238c403800312e60b8c04882cb012610241eb83d914ce0c2c22c846105de0bb44b5898902ee0e24139883082030ac44a981010e3201a409381751475007e00f808d1362039407f840b151210fc24284890dce060c52789268dcf12244f786d10dce244a242c875090a21924c2c1c503921c6a3e7c1c503921b8a26ec6ed0e4d121623385cf10f2178c2fb8735121a175c28585d310e5047608e872688bb074432a41238b9e222a08ec6ed122503be36888d507ea16fc2e186090f9e13ca056cacf16ce280201cc291020a00e411e80ad1586222a056c2b100060a44082848501de176c38e87290e3e1c9c3688911118623643768a9b159e117405b864b015a02ec45885c10b8e2abc51483f50b0a0c9c5908846815b176c39488c30e3a0ac44c28a5a807327445488a9f0bb61c74394871f0da2244446188d915362bdc567870313d2178c5a780b70706116c514858509b9007e09180810562023420589b101ca013407f80f701f6047408f801f087e219443584890bb61c74368891107ee16fc3048a51059621b429d82670436067c38d828d007202b200fc40b047a0e5c24488750fa61db441e85170306176c22c898b0e3a1ca412988d511861a141778603003e0cf612e8a46803f207c3b6839b034a08440e881e109e21b8c264801e847b08f43ec8779105621644218875030611642ed871d0e521c9c36888c30dda0fdc1fd82ef030212b42e3833d148e22c44c980d1169108f62ed871d0e521c9c368891111861bb454d845d17660fdc1fd85bf07920e543048605166e060c16d85850c4e12b40cc823c88bb20f40c18181159e0bbc16c845c93a32a442ed871d0da224444e8860905a21ff4595880493a316fc2f783f7100919ce16c80a115ea19cc4904197805a09c416885ef0e3a1ca434888c3057e01dc0cb82ec93630204158840b0b07176c39488c3174903be2ed871d0da22a6c39386ed12220a440828013015e129c07a817501220e4c04984ad0332269416d82d908ba2ecc57a8645148e2944362864b076603bc595445d83320e4c3b68af50c8a117430285850d7d12163a787c70f9a1f2c3e983270a2e060c4e885d713621c7439385850b12) (ReplayFast.packedGroup 6 0x22ae20a88aa80ef07a415887d3030623942ed85d91142141c03a8059043206941298077000e201405d805d015204c2472c72911862e8a30bc005001e0ac45a68673113a185c455c489001e0ac40f485db0e3a1b444888b930b7e2e6c1fb467383d20ac407f897f130627ac4a988e50605170e2e585cd001e0ac400285c30ce603fc4bf82a9064a0744455495d80ea14ec13386b712b9274603a89b5863614e41aa49a784ce08624cac04b025925a6441853906aa059c18f86d890c7145c43140ad8a7602b24aec19f129519ce30b84891322227428583ef0e3a1b440778bb315360e54339403b8076073a455c9910982142c2ec890909e5228e2858863864e12242c8c5910bad1b5603a82b10a72059c1ab8355063e252c07b812f01561af22e1c7d713ee21a22c8c0ef0e39121e23881eb0e7627a2135c1d107c503be368826b01dd104e44388550eea209c08c43e38caa104c1938ad684a3160446a89110a122b0445540ad877a0d5a007c005001e02b443e82510baa07fc433889d0b9e0a7e54c888084a302b43ea829f04a217642e8889e853f02b4007887d10ce0a7c2ed89f113fa278214fc7d504a31ee43b8882310a207d20ffc2af01fe262c2028b17026b035c08ec0db0605046658281eb0e7502b60078005015a02ec08e87bd02320abc06b80db01be07fc3da87b715ca1c3a08cc00f023a1ef405680bb0f4a04d43e08adf0f6a037406c86d5030611ac08c86690596265209ac11d170e121c08ec0ad001e047406f813483ff03fc2028b17060504d62c8862512d221ac41d85d313fa2e0444e8134823b02b40078005023a06dc312896907de176c2ec850703fe09443ec87d311ae1f2a128c18304a2170c06c80dd01fe1014181840309062a4c08c886305961cf2128c88b053e26d20ffc89d10d603fc4ae411d83fe04741f18250823b02b4007872911861a1408e80dd01b2274445186ef0306269c08c49d18ef220ac42c807d0fb1047639481ff023a1b6c3e8411d913a047430b4991976221aa0ffc5cd03fd110e39485d883ff003c0ff862512d2264443541ff8e5207fc45187d083ff03fc0028442815b00140ff80ad055e262c3db8489082a173c52240ad83fe1d2c3d587b1001e27443db848907de1c74394871f1222230c46c8a010f82178c38189e9015a2d3a500c5cd03fe27443db8415140a1e924e8c1ff001e1ef400289d10bb6109c46b87ae93a307fc38f88d9175a1e944fb8b86832f1ca4342819687c70fbc2ec852107c52576140883a8d63193405b419791c6065c44741ff800a07fc15785cf131616440c183ef0b8725742684251913a176a0ffc00f000a16440ff87d912d21f2c46b83ef0fa507fe4fb83ef0bb2176c12886b103fe170a4dac73b16091ac629086b10a4e17344c8c9fd1075214e4298728836f1c7c46c81b7160a1f72221c7270dda107422148a393ee173436dc685118621243b4881b00f90a7e34288c30ef220ac42c807c83ff262c293850703fe0a7c2e8883883ff03fc4378b81107607fc2f1874512051ac644e83e38ba221ca128c5d90bb6148420e8883049b174443541ff8cde230c0ff400f801e1ee428c87711046214412687d50b9e22042f185d90e3a1ca438f89111186236459b88b9175227a2126c771104621440fccb3303eb1ca40f5c8c30d0a01f600b80218d6209d45a24017952e2be41778afd05e9003e010800f00fa001400b80bb01be07ac0c181f5082a28e428c81f90db507d64028a490fa507ae07f824d054d0086007801701be01f42728005132200840f5841504a2228a0f5c7b709a222d4599402181fe10141548b4d054e07d419981eb05960b8c04888f3025e02ac1f18359119200824c8c5cd001d233618d8535069d228e3e0874b0f561ec441845c389a2060c4ae44d1960a21e2128cb330e3a1b4428c8a9b176a12245d982510fba1f344184251966606de38f88d90e521a1446181b6802f001403e898b09a21ec43d5874b0ce61eda007c07d001e09442e180170f6a200c437851905a2233200bc00501fe0a9c1658183002d094600789d100fa094444e899114b51b6e45187c484a3139412887b5100617bc16886db177218ac4988a788db71b6c3e84251800a03fc202825101ae036c55c82a7060607ac17281730805003e007807d000a26d444e8a4f1486146450085d8936b139407f840505520a9c0fa833303d60b2c17188f3025e05d400b87b510de1464466c5e308d6176431589c0802f107400b87c10bc611944dc8924802f1464466400f800a139403e800f13a2227400b87b5136a2ee43e84017800a139403e800f113a274405d84d10e1e1eda007c0ff080a07d415482a70666005c00781eb05c623cc2e78acc93a301f400289d11475170e2e18a5b8f6a219440185191145170e44e85db0e3a244457b83d50b862a9251dc98b113a28ec527c8490ed2206c432883110dd290e3db83d50f8128ee4c585db1403047456f887893a301f400289d1140126464c887a90f6e17bc1688b22932314644c84251883a0942500c5cf0fa2262c44e898b0f4a1f4c599811d891204724e8c07d000a262c4dac27d13ee185c4248769103619ca4c5c0ff025a04ac05286bc92bb1cec429c8c315dd0dfe1bf834a8db702ec36d88530f51228e20a8a428c231c7c46c8b0480fb01f426887b50e96))) (q (ReplayFast.packedGroup 6 0x1863d7848905ae060c49d85db0b821c743948727119e1b4446186ed052e122c1798181033208cc57a4023800a0624219843f081601841d2802317750e962e6818880c3060c030418983121ee400287ef05ae102c0e985da831300140c4818307231ed43d382d7119618921a3c0d5118905ee0bd8b9e84f323844f44261808a011c14e41898312095e16b840b04a323242ed41d3947a1ca20c4c00508161fac31281830e4e1bb448984890fda10e4030c9870fc9008e24482d7081624dc38e890d119e1b444888b8f024a2ecc2458b7500462bac357860b10c217ac2f68297074a074c030818904ad091e4ea895a824b235446781d50a3204945ca88a513cd00a646a88cf05ae07544b18125172a229c13c827b02be162407886490c9a00a430c4211813a1c22030c93b0d5e182c2f58061073228420ffc31109bd049646789111049047656f87f682030b5c16887de81a30c244a640298c820984537401f84be189a007c0e50d510016014800f0562001400f804b00de175406881ff03d20a340b78baf01210346007801f00de00a4158800501a2035c07b86bd02550346002800f003e01d4199897f00a600a42e980d110fa219c41f887110f6227428583270612175c1a3863b0e49034603a806f00d2012c0688489081a0ac4080886b0b2220ea080c40d051a0b2c15881010db207844a9805d01ca1b4c40541018786122420684e71229034603a840d0909007e014800f056200141f185d5003e2d34068853311fe01640e281c90605034615881e902de22a415283e311ca07fc2ea80d110ce20fc438812510f621fc44e8211135a091c38f8131118202ec14a40d1856207a40ff833111fe141c55c80e5054a0f8c47285d5081a03444f08ba681a31034432883d0f9e21cc10885d7048e1c7c09888c1017625da03bc2b107c60d5433b82b1043e059c18f804f0601007e00f8005001e0ac401483e3169a034419a86d5023a01dc43d887f10fa04942888581113a175c38e872511aa190c28481d10422094c5744077866a0ac41f1810109121054128896910d6222403b89ac84a31224158839107aa21b42ef82510e390f5615886fd07aa173c4464391856221a44428897078616042ef88fd0e3a0744135c8d5122213c42de8a50823b1b54158853b04d619dc0e4821a8203227424240d1856203fc4c5897f12a6047203bc7270dda245200fc333000a003c158802907c625fc00f887d10ce20fc438889d0a2e0c9c2eb871d0da2272407281010259007e002800f05620ccc4bf8b4d0052103403b85d3003e0344244847510d6210c1c8888888eb218c41d86fd1089034643a850b01a101de20682b107c601dc135821b033e07240e587cf0db21b5c45186c687c7035c07b812c84d70ac4133826901f61af40b44077881a0ac4283853700ee220c43a886b1086122418485d70e3a1c7c36888c113de0bac0728b6080ef14dc283840d056201dc068848904d620ec26e891484d70ac413584d10176035c2c180e501f60f8c13384748b070ac455c895303a218fc38d44d185620594096826701ca03dc1f1847583a208440d286f1130909ae06d81c902ca04b413380e504d60842068c40d0bae1c7c46c85cf09a101de206887310c62102014c00f0562001401487730faa01dc0f4867301a211d42ec82a901ee03ec47288a910fe146c43d44758ee619cc06881e905621ca4461868516a20cc45ad887b174605d409880bb047b06fc14440d183d21dcc158806900de0aa407b80fb0e3202445d7896c80ef00a43ea800f000a21f411e88810bc601dc23a80d1066a228403a89b510f6141628585ae81a30ac407f898b12a6036406e871880ef1dcc00782b103ee00142ed87290e3e230c34288d90e062a6443380d100ea01dc07f80f701f60cd44ae89b510fe156c43d40d190fa1dc44118851107e0ccc06886c910e108f601487d5001e001411e85cd08eb1dcc1588867113a27c406a80ff00ea04bc0ba89730596091c177869b0d3a22bc48682890bb20694283821a847b21f43b8882310a208f42e68866867b1eb41fb407780ea0ac409684750176037438c88e300ed03462ed87270c8e1c7446a84590522145c193859101a2123c19e8053068e0d241bb8031131213bc279858516590cf62c883270a2e176c39488c30e3a1b4419e80e507f228342e3860312d62b24177433d8e52230c38e88d50dce24a4097423d8bb61c7c46087290d0a230c38e891101aa22c414485c10b8e2cdc1ec80310ed62be4313833d05dd01de4d588068053003c158800500522d3433988ab00ed00e62be85048053170c007800500520cd430b8039082a228443a84d100ea26d439a8873121a24c201cc617177612242c180750072039411e45839776122434385db0e3a1b445d988c905b20b6c39386ed0e521a1448882b10b06039407d823d07ee0fec19b85c70b7e0e541428aaf017604c40ba81910c4e12b40cc80930b3a263a2c1c2b10b051a1e56187dc8c2f1bac44e86170fa100a600782b1000a03fc4c5897f169a254c05d833300ea04bc0ba89b913221a1c20e87d10ed2206c424886f08d62924401802912e526e623a80dd06051a1e30b87dd0bc626e4343461793ee2dba2c8c517064e164226ec4dd0bad170e2e185cd0c2d278624486d112220fdc2df8b9291cb07a4296898100b1) (q (ReplayFast.packedGroup 6 0x223a189c6a706250bf65098b6912b10a7e246857e822707a448540af800a02bc3cd885110461dc443380cf13ca176c394871f11861a1431888c111620a242e3897100621dac0be82ef0c4e045404c8a46815f001405485db0e521c7c39388c30d0a18c446086ed015e03ac56789f70f2e21240c386cf0c4e0b6408980c71162045413982118132009458c411385ae061c1418289163609cc13a80cb148e186404c82110c92297408940eb85fa0be440d89710f1902be02287690a3a1d1a054c42913ca1e5a02bcad117321b3201ccad1151a2e743664023805a1ccc05882ed05de1cb404e82330a510016054829f00ae0a7c05480af110200143f7802301d60e4443e80390cf61a643978999123608a4381403984de178c16b840d00710e463b8885107221c742ec850b07ab174443d43918bc60b5c4678911048e0e4439989af166e17641f88828853f02a405780050fde0a7c011403985ae233c4888b970c0e074401c43ad8bc616221c8c26f05ae233c48886b9172e13ac303429f9102219c16b829f081627c444e807507221f54159847104f227a40ba873b0e6a04c4461890d01ae036c48d85d90e32094c283819e872327c4208840b0bc60b5c3b888510722233c4888b97135e181c11f848307aa20a443e82470bb10e4633d872f118a0f444f4424785ae233c48888df172d02be2e680ae839b05dc1fb41b78b02235448883ac81d709bc16b840b0866176c438871d0e52233c46186850e662e5c07580ed11620bb41778999005a08cc04e89b081c7035414240af8152128405481b7000a1fbc1378867048e008c057887b01aa2b1c458828501ca2274457871f0bb2142c140887c815f01d43f7826f04fa219c16b877110a2041429c84e70bb6104406a8ac709160a14072817502ee19ec45e8129119e1a745cb82ed03a2094c119821515f2073432580e3015e03c20dbc00501521fbc137886713e206da123c0a9094202a4433840b000a1fbc13781b781aa22c208ec42f11d502a608e85d5015105460e487148153127c00280a9048e04140a882d709da10541c8415191320542054c005093e02a43ee87c30bc60b5c0db84850bb502a608e8005093e128c01184a505ae0f9c255807511ba20cc3c080a889570b5c46e84ed084e211a252c7f7129e109c3f2846b03062c1446e873b0e6a1ce416d82d911861a1448686ed05ea12942e887f0894b060c3f387e10ea60fdc49880a10fe61e5425544a38866128c123c2470f85128e219840b020a13b40a8c7530fc21f9c3fb87ed0bc627042ed8151091220c4234845b0e3a1ca438f82db05b2244446188d9155e157c381449f8b9a04721fbc63d0c462d1c1cd41518bb61ca44618acf0e4e1bb438e89110da21fb424487e70ea628c430582ed0b7e08dc10883f70c821ac208ec11d000a1fac16b815109a1121625185f7093e129439e89ae823b054400284850239128e397873b1222230c25189ae8b1309bc33f425795be1f720ccc069025905462f88589124e008c2c485c3084e20ec03a84150332206c3b482570fa202a616b8105030629c448786990d361a740e888cf115e24345628999118a176407280b1034a00b40ca80bb0a0e04a430c82150c9202a407881510321170e27681988b3b12345734589890a06622c1c399072e182a12bc257033113b616b825089cf0b5c38e8729119e230c3428b9705da26640e8825313c5066600287eb13ee01862e787c280531dac0d6828280470184011802900af17543ea402980c21ee400281988047018400287ef0046015c43388810052227454c40299102041442888230ee21ee4014887d05ae282c16b86990d3a244448689af0bb6120c1ea89f080af018402b84a18b9e1f5202bc061000a1fbc3dc88670b9621ec44f81b901aa015a092c1d30bb100a616b851916661c7439481250cde00a20ccc1990fdd0bfe41985e305fd0e4646e8878848f1f743e985e30912105449d406189ce0e440308005048d10364678911053226ec4d74247848e0b5c46e83f58baa1f720c4c281065e0622123c5d50f85046646585d880c30464002840d0f4e1edc16b8489082a0fbc49d871d0b7e233c3688911172e0fd430581d1064a13b42be87bd09fe141c12384150e961eac3d8852b00c1103608c8005081a0b5c0c18b1f05de243c394869b115e26640fd85d8881b1d4c3f087e70fda07d41f74119800a0e4427381190f4e1f0416b85e30ba21eec0db89310bb617643de84270a0e1ebc1978900836f178c16b87290c56230c4e084a11275046613e81190ba2103444381b70a1314842ec440d85ae103458f87290e7627a424f85da82331d4c3f087e702321fda273c5cd072109ae2c0826a83af09bc46786b9172e075c57a440d85ae2c7c3a289ae83330b5c0cc4391800a060c206839089bb08cc11b8abb052d122e06a8475918e0bba206c47505ae122c20684d191ba21ba206c1830819122e0c1848b0b962e0442985d8891711d4242c2d71192189223ac00503061fac206c8530c490bce12e82f283ff19dc01f8354837706ec0ff43d59222233c1978407031303940c443a5847e0a5a0ccc26f1429062614e829903a217044974181813612ba011c005031210fc01187ef0f7220fc293840b0bc21ca446182d71415008e0c4843f0866102c00280230f621eac3a587a70f6e) (ReplayFast.packedGroup 6 0x27c32786ab0dba148c2cb80b7065618144e4849482271e341a2882a813f178c165863f0e06156c16d82e70bc2176c38e891114521b4431c87250c861ca446189e908be15444b082d70d7e20b4589864f05ea027c05b85a50afa180c37b85290f3e044c3ce463f8e6a24342ec85db0a22146c2f0425984e609621f5c3c3050a0a242e2827304ea13bc27883eb03b229941ec462b82ea0e8c25e45c38b8618aa31dc8c3122d18ae315863a8a27097c289463b8bc623d4391873a8c731d1c4b98b8c8c57023c16b82cb0bc62a6447a8735121a1764288851b0bc21fc42fec5d30f85178620880970a530ac44b982a509eb07a443a409788421e7c4ff89d90f21023e04780970f821e044198861111a09e6292826383ea176204bc08f012e217441787bf0efa121a04bc0970a5209e204bc2630e961eac3d88097019e109445888f70bb6171c23687290e3e13d434288c11596256204bc2630f0a0b5c3d382e70f7a025c28d85230f761ebc02f84410bc62a6447a84110e5e24443db833f81fe240a173c5e30a2217f2131c525012f15845bc408f8bc21f0444680970a4a023c2ec40978bc21f0444685250bb21ca446182630fba0b9c3d182ed0a4a176439286430e5219bc461871d0da2098c3c082cb05ae0b6416d87f7055e0a9c15282f501ca03fc0e88879040610444f789c9012e180c19f8a248bc30b9c2f087db111214543d087bf0c56178c47a85e30e5e1cd4488890d1532181c2ec84110afa141c3fd8a0910ed18ae16582d70fea0abc15380ff0c2f2a6420888768bfb2a3c2ec45e18bc21e942e985e30f761d7c28d88b88bc3178c54789c485cf0b9c28a87c1111a023c5994515884a2a62173c60f00be0b9c3e087811066218444687a30a2a098c59985810e3a1ca439289111186190c2d285a307460dec577855302ee05fc0ba8a9715ea2484528848f090621e421b84bc85cf178c2f085810a220b9a2f0c7bf151e2cca2efc4450929103e2cf870284b31dac58c859315fd0736461868505da0bbc132825903990a5620782948b87097c4828b42873300640088800872f11e44d14395909a0f0c1ca8399072e28ba2ceca09108d164e0bc8a7e8b0f0354144455f857a14e60cd81da84f3178c06a84710cfe23d413c86690b8e09cc13a873b0e6a05fc0bb869b0d0a19f4176828907b6096401888348a53098c289c2ed0a261a6a28ec0310ed5144e46c8b428a1f055401144f591b21544206420783ca081c2dc85bb0ade164a276c0750ec913ae21b8331150d09b62208075075604b407f833483ff01d42998441065e267c1ab867703fe0eec587821b03ce09b2122c3350755085e29d80750882085c10d824504ce19d407e812e89a3097c574445d825e079433a43e38cea04ba077c5bd11aa1174077412380be04d4421833510ea110403a841107c60eac4b488950bae1c7c46c86fb024512ae2208675025604c407d88f287af04fc1eb44a5888201d429c8076891b071438a4135886e03fc4c583a712a604d2233c05f0b9e107e2728335110e21e4423850b0822110403a85d707561c74592888c8143028404c8348874f10dc4bf40818a2e0e9c38e88d50da2108404083c3064e0fe4072841e88bb17f4277441f8b9e2ae422e888685e705fc17943b3866a21dc1d5c53b0ad50e7619989fb10790e261e1840f06a1026e0b7898304ce026c1094377864e16042898add0b4a168c277837b0756131c490436d8b22145c19386030bae283438e434188220b1e2c88517064e180c27a85d685170a2c4fc82c70f8207140e483410e290b0e2e787a2858327e416387c112e621e4208836d0ba60a9c15282c1110e07440f484410586222c42385d7121219521b6c0db01ae25b438a434181ee0a8c00182090cea049a18ac4c10a1e2902160c9f905810b0e28380fb0882047c42788ad062a1eea160c28d00de0634098428f854e03fc147429f878610441eb428f8f6e25b43714035806a00f455f41a18776024209dc25713f20a3c06d82a7054a0b0c16080fb03420db409d425781ee0a9a02fc05f00b70f3c00289e51532016c44041818fee0ab43e040bf808a2d9202fc3cf00bd02be285851f0f3e0e743c8405f800a02bc02d82570302017c16582d7017e2b7c20f87f70bb61ca431882ad054e039451b405f80be02fa0c0c00500b602fc0c08adf0f81060612d8187083e189a05fcadf0f45019e0e481c50039017e0c3841f0192119c53880bf0d3e1bb40c3841f00ce017a079c32f0fd902fe34e869f0ca21bb40c0811480cf12342ce89250dd223044cd405f883e12bc1c486990d361a7448888c10ca2107c5358583022a0f744cd8a6905f2017a02dc5cf00b5017e1a0829f07661b0c36086330c5a17ac2c3405b80b6129405787d5030e107c4a287290e3e1c9c318866311821bb431380c908ce24cc0a7825f0056019a02dc4a5015e1f5431287270dda1c7c46087290c62230c38e88d5030e107c3e6874f0192119c52a805f0e1e244c08783dd017e167425787cb16a61f4c24180e506ee1a9c351864b0cba016c19480f30fb2148451144a5800a02bc251c5cf0f0d026e0e281c90e25019e20f83dd095e045404d8a6906820ecc03386390d890a7e303829f0c1112865468b9c893f2364546840c890b05f4217c47104f110364578669050a117c53a4391837e))))) (q (q (q (ReplayFast.packedGroup 6 0x19d4037812f01fe173c3e942658a22146c04b833c84b3092429285110a36148c3de87bb0f5e174c3d280d500be110412f8891137a1a6434d8411122222bc3db828501fe170448142498a4a1e120efc061036f1ecc2ec40c5818a023e13a828480c30b5c013808f0f1201842e787c302261ca446186850222068606a828505ae1d4c3f087e70656291a089c75500be17644a185db0a0e148c449889b0fda102c0d087e480c30b5c3f387530fc21e9c13c8060816f17644a18511100a2a8c405408f811e02dc16581b7056225cc4c682490e3a1ca436888c303be044408941df8c7210443b64113859602dc158898d04921c7448880d50e521a1414285c1145209cc38f88c111aa07dc16c82d7148e199c0ec81df0a22044c43a80e305d5077e06a82850b8a096407182eb03be21d212cc2fb09e6044a124c5d91286144443a41b7836e1ca4461811104070354342828504ea09cc14482db05b206cc0de8834836f17644a185250a22148c0d3c7b70f7a27f43d740b78e8e1e343c982790f0a02dc132817f05ea189c34e890d0bb2144428d8096816f1d1c3c6879304f21e1406a82db05b20b5c02f849d148e192c0d385110a36148c3cf8097144a1e743c881e90bb602dc45889650e3a171c5408798834f1d1c3c986410dc2199c3c2878d01aa176438e87290e3e1a14460828501c60fdc2e3827305d60f6c1ec81d908c2025c24a826a811f009c04782cb09460ac44b9898d0b9e1f4c3ec89430e52230c08889430e4a190c38e88d50a2210443e6874f0f8e0b6c16c805f093a06dc17481a6836f18b4360858106ee168c2d2837b0761069e4a1863b0e51030e325863708221764394866f0e3a1b44061408f804e173c3d28b770a4a176439488c3011e06060bf8aee811f0b2c25185cf0f9a1d3c16d82d905ae291c2e787a50a4a176439488c300be127417a864b0c6e14942ec87250c861c7c46087290cde1c7436887cd0e9e1f1c04784110302030e06980c3028e2c1c30e821d139229f419d8064830310441e1894914ce11842bf89210aa6168a047c6370a4a176438f88c10e5219bc331871d122224343e6874f0f8e1f4c07f82ab03a2080c1008a6f034e019430e842101860f1c1eb808e813f11fc1cb408f8c821b840478a5f0c0a06042bf846f013e0f720c0c3c508c2113a088c265020705fc17a40e387361474142409f87020532047c5bf011d009e04f888d00da10940138a8310c220cc3c082d905b6033c21285db0e5218c434288c302fa26844588959004a0962013c09f004e1f72066cab30531023e5338af4804f023c04f888d00da009c212833c812705f4064810e804f10942ed871f11821c7448888d50da221843c081f700be127416582d105ae0b6416d880f0fee06044c6888b0b02144404982c70c0a123c1e184250bb61c7c46087290c621c7446a817d01920bac329811514ce039c1f98027131213ba049c98d1116160446a878310c220cc3c0887902062d64152809103a2024c278826b0c8218f426486e1019a297a036c09f111a023c08887dd00da1e8c43088330f02017c071888b036e1fdc1948943049221e2194c71d0e52233c4618685158a0bbc462850f1331092621b87830bb20e7c2838523110e211c0d0c07512ca0cbc1ab81e713da06820dbc78110c201b4071888b0f4620cc02f82b103d206dc39488c305de2d440ba824906622d740e68886849310dc07f8983162e2c4438a41b78bb2250c28d852310f2221c4e1884681c7160428885d90e3a1ca448886850c0e17040714111811e027c44687a3056601b43c188610f02017c08887f706da102c208842110f2211c03a81b7111614cc197835713da0eec048824903ce13fa0dbc5110bb21c7439481b711860ca4177897b0d462be21b6c06d067b1ecc2ed41118f460acc036805f026a21e43d9894280db1e8c419878103ee017c1e782cb05ae0b6416d87f712e60ac443c898d0822250c445871d0e4a144436888d51222190c03687dd02220b1e2c082cb0b7a180427883a1067904464a1871f11821ca4342871d12222354288858105b20b5c30280d507d501b6158898d111616044b9833510f22184419878104be13441bb85a5110e211c1d1806d0949027e04f86fa81d70db41d082c6813f027c07587db105e21743be85e3011e1cbc39d87351222230c342890d0bb6109420887a110ee044430382ed05de08dc04e81590c4619fc195cb690735044616582d712e61fd2075c09f01d6044424287a085cf178c38e89110c0e1c7c46c87291186017c24e82e705da08dc41441118bc6044447a42e793d2117c23685e30822176c38e87291222230c4d7860705da124c11b84a08223023c15980eb013e1cbc39d87351222230c48689af0bb2176c2418507081610442108877108a1cc403a80670436094c17640eb813e03ac28a87a081d7023c04f82d70fea0ab402f81350c2d027e28985c30bc60f3c04f8105019e109445888f70bb6171c236871d0e521c7c48886850c62230446c8a2912b2044407583d90aa200c4206409f8bc623d416b808f0b86027c3c485e30e5e1cd4488890d0bb2250c2ed85070a46224c44d87ed08161f944cf896512060c7c0f180f90dfd027e16d82cb0c7e0b9c4f4845f0e06156c2a885e312c20b5c02f849d0bc2176c38e86d1122228a408986bf0c66) (q (ReplayFast.packedGroup 6 0xf4e2b284e3037e1cec39a86850dea243447582890bb617141e984e0855b0b5c203409b8f46178c47a8735121a1764285809b055a0202203c7a30bc61e242b284071172026c29082ad0f0906260c48841110e21a42108a988313103416b82cb089e0624230851f08be1f92230c5d90e3e186c46c84e3108e1f742108309037e2cfc4c9445f8a16148428f8843068a1eba20dc2d705961e8c43787f7055e01dc09d845e881b0b5c227818901861f9420d87f681870b5c1658407055e103409d80c30822176c38f88d909c6117e44582590f81030e16580c283131e8c20d879081871e6443c82af01860622227c86f1076106e2f185650a3e22e2206c2af12e9020603687a30f3e02043c244078a1601dc2ec82af15c61c7a1f9caf10e390ece2e284e082f30ecc0bc43eb837e26621f1c25f0f7d02b61dc80ac87430e843f540ad815a01fa1eec83b003e21121ebc1bf16e50f1e38189e90706111c42f43c588b60e5e2b485590d7d05e627181bf170a1cec12a8397118605e417743b385b20b6c27181bf0e760e5c461868505ea2c6c2c943b18c5a1b041da43a78e8226ba1d1c17d074506a658d81a9017a281a1d1c0c714910e8616b817d018e11d21cbc4e304ba1cec311868516350e263818b7d0d010e062b18b1286f72cbc38143778a76099c0cf436d831605a21a9c0dd10290cfe397873b1222230c3428b3705de0e6c57c432185620b8c17082670cea024403789b3025d0bfe2f181eb0e761d1438185f70c2a181c1c1853f0d76285c01042dd888201d41d582b100b2085c19a424588820ac403a8973131a0912160c53500d60c7c37c428f85960c9c36888d513920e24072860309ee0a8a145c3270da223541c4860309dd09ee0ba8aee83df0b64529412384b62e1206dc5e300be23d454c872f0e6a102c2088421122224345a685d90a0e048c06d898b0f6e13b441e40db81ae036c14782cb0c0e15f45498303074e1b8a091c1230f7904ee09d85d3110e14842ec8729118619bc0da825b14162b04100413b8136030e2f1805f11ea2a64397873b0e6a102c20884211222230c48685d90a42030c5a6813b03de03fc4c58b171206035c06d86c683df20f450582cb054e0a9407b81ef03e21b8c06d84aa827716ac43a40c3910621cc4fe8840813701b43a387930f1a1e7c3d18b4d01021e1429881e9131a026c16589ff05ce176a040c5e300be23d454c8735081610844ff890d0f22176429783b915520cbc2bc852108360d3c389892b13460c843ce407780da017c00f814d018601dc04040ef8a2e142c420407789ca17bc2f187c1101e04d412b833510f2176c38e8077108e145c19380ee80ef09b4220853b006a01da040c13b04f61f0440782d10ba6020213dc5d304f504ee2e9813a84af102c208842104ae03fc09a8975169a1ebc17082e311e60f8a12bc7b7107a01d41d9413b80be09ec3e0808105960a2c09d825703921232040c05f026a0204233428b85160b0213dc05f11ea2a6439a8411121a176428587bb026a21ca061cb330e52230c54b871f11821c7446a851904f617042de85e305fe0124430801704b6282c57782cb05b605fc4ba8af510f211bc061829e84f72ccc39488c3152e1c7c46c871d122228a447a8781002e2ccc38f88d911ea1e04419871d122228a446087291186235428c806d00be096c5058aef05960b6c0ba817f12ea21e41e184110186299c14f845708c2248426385850c0a13bc241832704f50126024804709e509ee501884683772ccc38f861b0a3213040dd87290cde230c0da825b15de0344102817f00c905363d185d30f3a04de2f18504816f09dc467869112220b743658607047e151c05b858b0cda1c32015c5e300be127400f842f08e223d40bb817f0e5e1cec39a89111186198c33e86070c12246c11b8641010618f4370865b0e16162c1b08543092a0f0c38b827b156604dc06983db0056053219ec87901fe1e8a19dc1e905550bf60ad80b5017d01862e08a28803f0184212817d003d01e616d80c5019205f417e8659148e01e40a4814f04cb118409b4259855a2632124c2ad1695087e15682a683bf23ec491418992ea0a9427a87b6822705540ac85c1053102de13b85ef0abe0b72030c59500c2009c13286990d361a744678911115e24342ed89430bb2102c2108511016e173c1a387d30f9606243ec40b78bb2149405b85950f12044c3d340b783be165403082590492099434c869b0d3a2444457890d0bb2176c4a180b70a22146c291840b0bde1824241821f0a060cae3e987d90f960bee07f8406843f0ac402f8135024620f443981e9043d09962ca8061112109262ca81df04b2018412f82ed0d321a74488890d0bb617644a180b70816108429285110a361edc2f787af0f7a0cfc3dd41df8b2a01840ef82650491077e2ca81de8417095425042078416081a03bc07500ed0b1e29982c681c70be4071420783d2081a03bc5d500ed0bae22084ea826b0abc09a405d969a017209dc2af02750b1e21c899e84af0abc12b40ad80e602b2150c43111ad09e621b89ec81531274054426b8ae6267212cc1df0a0e0184013805f04b20994288851b04d60354158825f112226f434d840b0bc222bc17182e1169a0a240488675034a01bc1a982a1025d09ae3d982b100be250c2ed840b0bc20b8c1708b4d0122) (ReplayFast.packedGroup 6 0x110400f82b303fe21dc20885db0e52230c17682ef04a605d410d813101ae019a057c01f10ba1df4056c51f0bb22a14394871f0e4e230c460861b0c8e026e06982ee80cb007c42e877d105e142c2ec83290b9e1f6a015c077002e00ec02a803f031201b404d85070a16147c056802b04de0f4c06a87c11116211c03288b0815b1a6c34e88d9121a1bec2ed87c11116211c032c40b082201d403288788057127417982ed05de094c12a817700561f0444588470fba11041dc807505660eac10c821b0df213e40e4832280572a6437d84110e5e233c48882610b0626bc320802b0dc20d7c24a409b8bb21c7c46c86fb0f82176438f88d90df620cc38e89110b06233c130861b0e52230c00f82f306520bb417787dd04aa05dc32080830c7a1b84385809f0136181a04fc5bd15ea0c3c2b384d8813720cc488849d0c12120c04d858b06c2130c229849506220f0c55986b881370acc12987830136211c20f84410a7601d410b8731033e054203bc017007600fc0c48077015a1fda03bc01f01e61fd202ac521024900fe3c4803f031201543c2801f0f4201dc394809f01b61e1a04fc5cf00a901de30685d90bb6142c28f840b13fe1e7c04f879080ab1e4c3c687470f4600ae2f1801f11ea0b9c39785d90a1602dc015403f8a421764394803f01a2128a01fc1230f4500ee0c480af007e007c442801700ee1eec01d87290d0a230c38e891110aa209c3ba80550fae03542c3828505da0bbc2e08607046e2da457c40558b9e015201dc2b10eee176c208842110e6210407f813513fa085c4a9803b04d901de0e985d90bb62ccc41c8411110627f4439403f815e015400f8017031201dc394868502220a2c0e985cf0f4a1d4415881470f96110429d807505ba0db437c8377007e073a0a3c7270c8e1c7c30d88c10e52230c38e8911150a0bbc3a78583003e1274069c14702ee05fc18484210a3e026c12a8af911de18dc1a186f30762034c534414786120a540a3821c8223062400f8055015e01dc39486850b9e007c14587da80ef17642ed850b0a42147c20584110222069c3068507056201dc5a683b900ea0b741b68207134d04462838b83112e213c4068876815f01543ce85cf0f0e02bc39480db95c211d2068c7930f1a1d1c0f540af8bb2176c29089ff015e1e1204dc50d0452034203bc51f0a16210c476883c80ab026c00b818900aa221c2f18a9911ea102c208872f10e6244407f865e80ab098c03b805501aa09c41e9846d149222c443088330f02211c0ba840b0822118419e87c10562275a03bc0770fba1f142f18a9902222a7203bc06d05220abc09d807701b6222c3e0824904b203ec4db82e484c701b413180d508da0f4c423878310c220cc3c0844108c21f04122853b0641098e06187dd0bc62a6447a811188161044210872f0e6a244448686090bb2120c285832a818701b414882af027601dc06d87830f82222c29882eb0642096204dc09b0f390286009800d0e25026e3d1809b080d005e00b82cb01860b5c3f587970b9e1f44434881b0ed2212416c82db0312044443680a108ce09142ec87b503df1b6c39440a190361da4424879708be20ec2ec82630e521c9c3da88c30d0a191c158897307ee2634432817f10d6105c17a83270141044628d85d90e52230c342811107ed005e06182d70312005c3c48b63015b173c3e1801f0fea035423687e5088211d439485d90bb6142c29084110fe61e9c3f6807500cb0cbc1d5401781860b442e78017081a202200bc1890596030c05685cf003e005c3ba882710aa22143eb8065108211041dc82450f7607ac39485d90bb62ccc2838411110605b443940658842176c39486850e3a21544138775059603540f582850f7617141588973131a21cc1478882802f062406180ad0b9e07bc220801f0596005c06a8065077209144ea8289115e1c7c2ec85db0a0e142c29084110f7a1edc0b6c16d05f5019603283458bb206ee23a872880cb2e0c1a28896802f0cdc16585cf003e1f343a787db048a1e9458085d90e52230c00b8637030219bc0dd81b504b60c44032820483df0b2c22f85d90e521a140f7828b81aa08f20f7c2cb08be176438e87cd0e9e1f2c18481ef03761e920f7c2cb056225cc4c687d30fb2130414541bb8bb21ca44618181002e18dc2ec871f0c361ca433782d7036a096c0dd84df040213140f740ad803e030c0c4879d0f42173c306878715c211b43c884750e5217642ed850b0a42102c4ff879f0f0a027e1978579013e02b223ac685047911b628f84210612176438f88c107b30f642e388b081e72a6421080f30fc9103602a87c4855b0b44407806d05ae0abc09d807701b5030e0618189800a017c3cb40c385ae0b2c0c480c30f3a1dd44138855110e21a43f8806d048a1eec09d84870fad05b622080ff09320cbc0b688f306ad04ee15780770275030e0618189055a0b5c165840d0fd621bc3e885e308ce176445c87290ab621b412286db0f69119e28d8b81048a21b2206c2d700da103407987f6881b01b4165840d10c220cc3c087dd048a1f04230c52104c510362f1856507a622e41228b008187106c2f18189055a0b5c16580c30fd616bc2858b8104b221aa061c2d700da030c079c5e30882159427188b90e6a142c290890d0fe61e9c2ed8075082203cc1d542ad8f2e1e8c15684078f0e))) (q (ReplayFast.packedGroup 6 0x1e943e98b3313fa1f6201dc01f05b20b6c2f186fb0cfe035439d827304ea230c3428289036606f441a817f15a9007e00f8009007621843c08081108e10842ed87290e3e230c34288c105da0bbc12a8af900ce02b2040c03b0102203c2f7878300da002429b802b0312110403a809b07561fdc043841110f20cbc445809f09ce1764123867b068d020601d87811066218400f800901021fdc04b88470842176c19480ad8ba61f7204bc03b01021fdc3c1806d005600240c48087082221e404b809f815a1f7204bc03b00da0624015844100ea0eac04087f7010e104443c832f1116002429b86f9060a1e044198861003e139c2ec80d5068e122c33d868302fe05dc123862f0b7a16fc1ed846f03ad021e015806d001214dc03a803b0f0220cc430801f0bb60ca454287dd04a60acc0e5821a810300ec3c08861003e01b401580090312026c42384210bb61ca438f88c30d0a230417682ef04aa2be403380c30fb9019e06a80e307b100ee00f806d0012019c54c8421012e0624015806d003e2a64208840b0076002403a83ab00a2027c1d680810eda02b43a740818312127400f806d153200ac04080090a6e01d437c831908221bec21781770e5e1cec0ba817f1222230c04340af89021b842ef409f8312019c54c840b005601d41d58051082200243ef87ed013e1f0c056c2b30396085a04fc5e31541019e2f1802b0012062404d8067145220dc3a184210eb1019e01581891532102c2088421107a1d8440880ff026a23a43e5839d00ce120c1d3409b856214dc22082c100ea0eac1b6816700a2099c4a5821901ee117201dc03b0103178c51488570e8100ee0c4801f005601b4004853700762a642108081012f1f941d685d30f9502060c4849d003e00ac03680090a6e00ec54c841100ea1be418c80810df610bc0bb872f0e7605d40bf88cf1222230c1308087935e0bb424182551406191424086e50bbd019e45780668103102c03a83ab00a214dc37c83050822178c3f6832f0fe6020410b82b30f8611c437d80d50cfe1cd42e3867d07b502063f087530bc606940e587c3067e1bea01dc03b0102021c2ed840b08421d8c19040878562178c38e87290e3e244446188d90c0e0bb4381857d04a6153c2d98b290b6a12cc1904081888201d41908051075500ee4b9824501022a6200fc06d0056062416b801f007502062088421107900ee16587f7056225cc122898d10f2211c445841101d5007e16b82d100da00ac00f87df055a1ffc01d87c4803f178c16b82cb00da00ac0048189010200ec2fe82cb03ee007c1588973131a2a6420882570fa502063f38973109a10441ca403b8bc6062401582d701020b6423886fb01aa19fc39d87350b8e230c342867d07b6038c01d8a4681030b2c0238753056225cc122898d0eda1d841a08778805700242e5802a80ef00a430e406791b21c0c4f4856907a20a240de849e8057007c3d080090f462a6421087910a6a06241dc86fb0e76230c39789110822102c2f187930e8e132c24e802b085e26bc30382ed05e605d40bb84830afa094c12a8645096e16d4372838d0bbe1202015c7a30df61cec34288c31532178c3c9878d0e8e0b5c16d82d90f1200ac3c28097029a1e1c33f8587018a09cc0de86190c3a18f401dcaf915a900ae3d186fb0e6a24340fb8b330101005e26b8702801300243cb8017031200ac434803b0f6a206c3b4884900ca21b403387d1037e01dc39485d90bb6141c285851f10d620ec03a809b015a021c3f5409b88160ac45a6836d115101de461868505da0bbc1cd825515f1019e2e7803a80cb146c0db403b8f6a21bc2f1886909c61cbc39d8911118626bc30384830afa00ec2278b8505de0ee429d807504a605d437c85b514060e2c1b840558a3e00fe20b85d6807721bc271872f122226bc24187370c8615942f1860f10da146c4aa82f104be169c205862a80570024434801700a9002600f8009110a00ec3f88855104e1dd43ce8017031200fc3dd8065110e00ac3eb826f01aa0ca41a388b10bb222f421085070d3a02b4420402b8012062400b879d00761fc401f87bb0056019600f88850eee178c2178a990b1205d4205841108421f5c4398841056601d410b812f0392071407c86d6807f002401d87f1002e282c34d88af11b20d1c37d89408057173c443400980ca00ac03b80170076015401f8189093a019c04d809f001211041dc853b00ea0d5c2e780ad0d361a74457890d0bb6104414587d9065e1f4a056c3b90882183405b4009906e1d842e787cb04de03542458ac7118a22c40bb867b117a1044467869d052e0bb41198af90c96199c078800903b5027e306850b0bb21ca4461868505160bb4177825302ea027c22083b90a7602ba04fc5cf0f95026e00f851f0bb22a1438e87290e3e1c9c46789111186230430d864704c2160c04d40678c1a12743d8874b0f56019c3d784410772027c283850b0f7a02b43db84110bb61ca446180b785da0bbc1298175015f0b2423c8548815b0ee4220860d0af20cbc13c892b06ae295c47985770b1e16c204fc5d90e3a1ca438f89111186186c17682ef05e609540ba8177097a027c53b40678e961ec400f80ac80cb005c01d8055003e1efc0158077007e062424e8065111202bc1ee844100ce1f6c13780d5158e22c40728411050221da033c0750a66) (q (ReplayFast.packedGroup 6 0x141c20588590ef61de444480a30e5e24444d78607090608dc32286e50e1a162c29e8361092a0f9c20b833510860ee4501834f08ee01fa051c1770bc6216441587790c2a17dc2fa83830415000600085e9059a09dc06a40018bd20b3413b85d902a61cec2fb80010d12233c349869910b500062f485d902a61cec2fa85f707060b3413b8299052e072434c869f0d220afc15e815b016a112c11c819b0a8222fc3198921018604fc0a186650d8600040ed89c50a4e07f41d780a283930b3413b82990bd217d42fb83830c3e0bbc0aa86150415054e166827711861a3c34a861f05de0a5c15e8153046602740fe84d50a71071613b871d0e52233c34888c30d0a054c4cc80230509035e43e800501ad06de2b685750021069e2fb83c50be906864418521034215940da824312bd06864418521116d067e0be80c70bb62a0c45886270e520b6c16c82730d0a18c41448211022905b601d824c8137026c58d414d85ae0ca20a4c8b50bf1023e05e808e828f01d421982b101fe1b244a989b9025904ee4958004820703e42024035806a1e7a04bc5510c2a0da4490882d020501fe18e8317104101ee2ec862109b100d601585cd012e01ec3c9878d0e8e1e8c2f1807f0f0e00d422b85f70e761cd40f5890d0f0a17640f48148806b025c015807b029a04ec0f485070f4601fc3c3840b0f261e343a381470f3a146c01a87a11672268c0b684450e761cd434286f5033e06fc144828301761714330419f89ae15542b1839b0d7505b63d18151828e2c9a0a6c7a300fe1e1c01587930f1a1d1c2ec87290e3e1a1409188d9037e168209ac5e30e3a1ca438f8911118623644d7860705da1c0c2cc83c6812f01ec205849d0f261d1c3c482d7012e1c744678911026a1e443c78417029a1e8c2f189af0c0e120c20180e5053a08fc414414d8b9a00aa09ac02b012e1c7c46c85d10f3a04d427187a2826b025c394802b00f617443ce88c30f120b5c015847d05de01940ba87a10c1a1e2a04bc09700fe1e1a04bc5d90f1200ac04b87990b9a09bc01587a3026a005c091413585ae233c488829907da26ba00bc67b0e5e005c1414097881600ac04b832f0f22147c091409780561e2416b840507fe03942e68483158a274c3d1407b805601fc3c3809700f61e2416b81350bb2141c2e687a30bc6240209ac2d70f261e343a3832880f7025c03d81350a6623fa09ac07f0f0e00ac3c9878d0e8e1e142e884610f39025e03f807b0f360c9419787990fc60fbc244871d0da224441fd8aeb01ca0b2c16b80970f1101fe2ea802a80f701ec3c383b70f221e6c0c18251130e0b2c16b878504b21e2203dc79b0f1a1d1c3c983b70bb61ca434288c30306253c5388627026a09741cd8a46806b00ac28f87910876146c3d083b90292141c18b83e5157e00d4039807f09fa16a403d838e8293141c015847708f6268c0a3879d0a362ce43d041478ba200aa09dc7850a42048a015c02b0f2d04d624e818905861e1c0df81238ba21e72088c56509c61cec39a86850dea0ecc141410b8ab6146c1c4410988d60232083c9cb0bb90406214894e81e714842ec871f11b21ca446185e3030218541c088b881e301344ca40eb84b60f8a071c6d901b7142c36b40d788521e7a06ac71d0e521c7c34888c311b2239a069c18d00090346193851709e5033e067810902161f22067c09f05de041c46340af815e06f458d40c585a6095417640c3859a26a446d8a70816f071c10940af8ed60a1405e8076815b06fc5af409f85de2344399409b83862cf204bc2a706760ada049c571143e15bc44240878382136a040c5070a16147c2ce888a80f3153412540618ad217e201dc4250bb61ca44618923084a0b6c16c8061153210942ed871d122200ec036871f11821ca4318868511861e043ee8833019e256450983d904e600c403c8b190b260bd404c89a080f314744ac406d9452178c4304061807610942ed87290c62230c0be8a9901260bbc07282cb05ae1fdc483821f0f8100ee2e7803b084a176c39488c3149a01843e24067948e164c56a403b8b9e0ae401d84250bb61c7c46087290cc618c434288c302fa032404982ef05ea29ac08a80e505960b5c16d82d90132019c19d806d016a01843e6863d05fa195c132829e80c310942ed871f1182032453187290c6205f453588c305de198c342871d1222284c030807880db03240a4822b044e25642e587d717221f62033c2d703421f0a01dc5cf084a176c3948631118605f406482ef05ea045404c890704061e9200fc0090b96007c01d87c10f0220cc43080670bb61ca40f588c30fba106c50540678076104443c80670842211a033c01f00761f0412d806d005600240c4844100ce0bb434e890d1666222c197857913fa07cc495891d0441019e03680090a6a06241dc801f00761f043c0883310c200ac16882d70836203c3fb87dd00ce07e4445403b8076007c0158a990df6108439d87af106e1d8440888c304b6121c48d87cb02761f92033c44102d900ee03680090a6a007c015818900762a6420883b90bc6127437d842f02ee1cbc39d817502fe24444618583135e181c1768a0b090615f411b82530e96280c2da8641071a02ba01dc02b003e0b4401d8101055a1ea43ab87f90ffe121c3e2403b85ae00240c4802b003e2a64208803b0df61cd448685fd0186) (ReplayFast.packedGroup 6 0xb1e1dd805a85870ee402d42c18932016a15ec47b00b50ae623f805a856b10f402d42ad88fa016a153c60d00b508d621d805a831305b449a40058c1a001208ac1d300a103862e68848817f030c4244067882e0d42014c25f10d9001602d80050852061c2ed87270dda0e4c39486310d0a230c38e86d1159e1b3c313808f046a0b5c0148a9b01c2031c1f38115013202fa014c05b000a00960c384290c4e176c39488c30d9e08d456787270dda0e4c3188a6b00ce061c214862704ba176c39386ed07261ca43188a6b0d0a230c01280cb00522c62002c005054e1e8c2e681888557176c4e087290e3e116c23488c311b22b3c10542a7854e184402d42a780b600142ed8429015200d4498812284631c7c46c87290d0a06e42d0414182820afa00ac26f0bb2256c55e871d0e52233c46180150531017e29d823080b7017c3ea805b0baa219a150c51b0bb222e438f85bd0c36236426c84db0bf20da43ad803108e20c4a14fc4cd15590a1e2b281bf0a160e2202fc005050e2794433879b07aa017c42888230ee205e214ac5db0e521c7c34288d909a50a1e143879a821706fc08542918bc626bc3038a8d13d21c0c223838306c5040e0e98102851f10c40f4428d8a160d12143c771104621440cf405f80be1734440423b859e05dc177422d847608b2140c721127d017e02f886684f30ac4122402381f6024200ac015004501fe4ef82a4801b003403f4221801a0882101c00d0405099e006826684ef00344a5426d801a0dba132c00d05190246006809084c7119420e88b284c3105c4b7414988d605241f74257808a2062126c43107fd0386063897881af173406b40db820a036c38a8257049a176a06dc03b0e36036c2ea86ee81b7098421586c701c200ec38d81050606102c40985d10bc627a41ff872f0e6a120c488890d0c0a17642be850701b6081a070c00d04fa00ec38d81050602115c130840b01c20f92126c26300760932131c71f11b200ec38d87150ba2138c36b42618d2e0dcc17b819e84b305340ad805084af1c4c212824d8b9a1c6a00fcad9003d0926496801e848f092400f4245931a007a121cb5d003d08e6472801e84570a8400f42239216007a110c8a9003d087e163801e843b23a400f421b93fa007a10bc981003d0846480801e840f282400f42038eca007a0ffc579003d07e659c801e80b3016400f41f59552007a0f9ca95003d07c64db801e83db259400f41e98502007a0f3c1ed003d078e0f8801e83b7079c00f41d783c6007a0e9c32f003d07262c7801e82db163400f415b83d2007a0a6c531003d0446296801e81c714cc00f40a18a56007a045c52f003d022627f801e810b13f400f40518a02007a027c4fb003d013627288968097139419a404189ca0cca006c04f00a200343a885db0eba1d9c020814c802b0554177400d810a022c0448015127a00340508749087a037c025804d025207243a680510bb61ca4461827a8143014402785db0e52230c48c4015879e0442009c3cf01850036002800d00a2176c39488c301c60bba006c0150142003400981870e3103c6065828681c70b5c027405180a20054006804d0026102c0718719082a05b2071c1d303b61e0c205804f00a20054006804d002603c40508813085610043b182810906038c2ec81f30e39038e00a800d0026174407140f183a6102c02880f103921d340eb85d9138a14844e7877f02b61dda0ebc04b009a102c0e980f101be04a40ba81c910a61d32078c1d3009e1d743b380410ea203c40eb814d0bb1075e2058051009a075c3b1841702db10143b740f18ea2013c137840b05220144025874d056a03c405d8abd0a0e273c292816c83a7076c3c1840b009e014400a800d009a004c38d841103a61dbc2ec84010e3a120c0f9c9111561076e2e6811083af141c028804b06aa0c6c1d587770a361dfa0e9c50708160144025804d08221074210876f0ee61d8c1ab82810772007c288877e8393037c15980f0827f0b442f7871d0e521a14461869104e2088a027c755027e0134027801505560b2c02881c9014210142058a828393013402782a90eba1d9c02081c8827f013402782a90eba1d9c020813f0393001455c82b10ea21d340fa874d00a2012c2ec85db138a141c4e7840b02db15ac3bf413f809a013c15582cb002a003400980a110262a0a088c015001a004c06bc0c30e35035628888b8816b156c45c40a3837e044200fc16d020a007c09f87d901aa222c05187f304de174408e88828147028c2e880d5111604fc3ec816d01ae21f444181bf0aca0e2405a889681470b2c06a888b0a26028c34d88d909c60722051c0d5111620ac09a85db0bb205b417780a305d907262e8888282db1e7c0e4816d110507260e4888b0bc6072444585650392222c09f87d90bea1cec34281bf027e1f64576879e839317340e4879e839f23ac0df855d0e09072e3428390839300ec43541c7838e25420d0c43f13a1057621c89cc802f1c7400b85d8821f01a459a40b783c202da06bc13f0fb2127442c882b0ef2001406b819f0f3d009614282730512061c087811505de189c0ae8099004a1fa206ac5cd01a9066e2f3845b0be5056e1dc843b1199050e2ea8008803f007c435413f8baa035643580c38076007a05ac8830342117c12287bc8147001424e82e902ee05fc0ba85e310fa)))) (q (q (ReplayFast.packedGroup 6 0x2e0c11885d880b301343fa8735121a1764283873b0cf21a14461801310da01cc10a80750562056c0608059043222144e381a504a608f4117814505e901ce33c8685118620bc3be87bf01d6282c57781b30bf600840a2822d06bd0136009886d009a1cec3428210809b004c43684e303b50076283804d1706213c0eb81d303d20ffc0b88239022a081c127809100e60d541ab831d058e007421480f90f4108e64368225807600220ebc1d7022908562e8804c84230fac0edc5d11109071630e835e834717341944197846a0b0c17d416580ea10fc098415d8e3a244446785e305ae2e5c303813509d200520a9c565037e0e22002c005062d0236213851f0119042628b8108828314ec1618358827b057407f80d30d79033e0698090817f076c0d14089829a056c0fc40779182186c5554031806200bc144405b837a01da000c3871006016c000886d10061f443b4881b05820b442f78089019e1fac1ca80bf0a4620ec11182430afa074c30388650e8610643ac40cf819e07142ed40898bde0b443b4881b0f2e002405f8523011220ec2ed8075038a03043f540bf8ed2206c2ec80150e3a1fac48889dd0445022600481110f2e02242f782d10ed2148c41d8075017e219406087eb02a61d1430483ed1122234456240c1843a03dc11c40bf817e074c10887ea81131da440d81970bb2176c1f789450a0e148c0548865001220ec08a8103043e075c18f871a8003030443785e9070e1f443b4881b024a0b443da80010fd604f4303857d0446022209ec2d104e21d143a088c30d2a236417686cb044a22ea060c3870fa20e8c194405f8a2e098419383f280b70a041c387d1100609c406086990d361a7434888af11b2243444788e30bb22ccc2ed81a501762b8428385170a161ed4205883b10d201d402d826702ca172c158886f0fd617a44ab82cd0281016e03a83870fa2016c02f8215056207443f582cd121d030640180c1117a22bc39a871f0bb2142c4348a2b100608ec3b4881b0b9621bc4ab861508e6082a02dc17503060b0c17f805b05f6114415b40c1870e1f4413887691036223c471802d01820b44177813d0bde0afc3498741166e2d241af428190060a0443640978bb21ca4461809705d90e4e0c186a0870f174c1c98397124e0226434800909c6178c4be872f0e6a141c5c0851f1222243441d89450bb60b0c205841910ca074c070835701122bec2be83870c0a120c17e439790d204dc493439580ca21a21c9c86d005221a4004851b02fa1a821c7c1d313b50de62ad8b6d0e6a17cc2de839f0c420de21b1c2d7019d0cbe0f5844286330b0c1ab42ff8a760cba15bc56d0aea1caa0f7c41910c904960428125020a002417f810500120b642e5886f0bc61764394871f117223644f4838311861da440d8362824b02140fb802b03de21a42ec87290e3e19bc46c812505960b5c3f584e3036a096c437820103a20a942e782b6824b021409242b985d60ae414941ef83de0bfe126881b026a1762126c5cb10dd07be3b4881b0bb21ca4461868515160d1c0d481ed8ba61f42042c52510da149c41d81f71702146440d85d30fa202140f681ef0bb60fbc205886503a607a409d83ff01fa0c420f6c025005502160fb8b810ba61f443b4881b010a07260f58728810b07dc5c085d30fa2172c43785190a4e20ec28387691036055c3cb81ed0316063404882ff03920b5c04281e30fd507b60f6851905ba174429282c310361da42f181eb0e761d14381861513d20e0c22b830f0906181429f8a2683db174406140bf85ba03fc0f681d30802078c05f41578bb6102c21484250832055c12686b510ca27142ec8b3310da141c0e982c303fe038418c872b05e20ffa126c5d102af10940fb824d1666055a126cb810bb1055e20c84290bb21484478883910e600360e9824d0116003204bc2f502ae158438f872511b2190c2d18241012d0e2e30e83348557030c3e8406d80da0aaa118c06d046100060368000802b01b400a42a180da0a820d3c06d034d067e036819e82a701b40a941c580da07120eec06d03b9025e036809681e701b4079417980da05e21c2c06d072d0e0603688be86ef01b41d841cd80da073217fc06d05fd0dc60368b1286df01b42c9436d80da0fda105c06d0415015e0368056807301b401c436380da247a03ec06d00f907ae03681ea82f701b40bd419780da065a1afc06d15f10d4e0368b0a869f01b455b434780da291a1a2c06d12410d0e0368632868301b435f433f80da191219ec06d0c79020e0368082867701b435d433580da188a111c15b04450b0606188030f6a28cc4364281850228d2149c0190036004406b40d18b8a0a4c06840e183a60b941a740bf88720b0404888f3058e0d5a036c0bf0ba2215407088610e0201b2044c5b9041a0222006c2c3046a0bc40e981ff001a0d3a199c1d3049902ae18080ab05f90cbe16185ba81c303841e7832b80760ca62e5800886470d5c1aa838500210a862ad82a08227055c089430b808e0c2a081c43902050c8621f8352832312740c84317893a184a189c49d07810c4624e849a80b712f402d430f896e016a180c4b900b50bf625a805a85f712fc02d418d831a016a0c5c18b00b50bc624b805a85d711e402d42e988ee016a173c43700b50b9621a805a85bb110402d42cf8962016a164c3bf00b5) (q (ReplayFast.packedGroup 6 0x142c0eb821f02060c74377406388d200e202ac4250fa21734021c7dd084a1f443e3874f02fa17443eb80430f4a2c0408c8b790aaa03ca021c7dd0bc610ac3e584250fa210643e984290f8e05f415087db0586003429d850b1172176435081190a9e15542b1871d0e3e094c16d891111b216d430a857d06862984302403f814a130428f825b04be095407481c1035e08a401f871f0c361364260851f007e1c7446a80490caa1c9c32386d1119e0c9c20b82f9060e0444021834906ee018c1da816102be033436140438a3e130420b803f0e3a1b4446a82f90caa044419384ef119e010c02a806300ce036406883f880cf171c1e583f10c3a0a6416a833480c70c9c20b806707f60f2c30e80ed06690156021830705f20c9c20b851f069e018c55a83510da21c7402a4063808618dc30e806301ce041c1fc40e9823e046c186830705f2095412d8327082e130428f80550e3a1c7c39386d111aa186c3238049103a0d242ab810900c627d4193835107f60f2407483448213155c18382f90c6a18dc0848ab507920d4208fc4c10a3e137c30d871f00a9046e052825f060e0ed436182f904aa130428f80550e3a1c7c46a89110c36012440e8377021212442f682db0c1104262ab85670685029628f84270bae1ca44618a710306147c21385d70e52230c5778109014a2b3c09040a58a3e109c2eb87270dda1c7446a84c10236029408f41218982147c21385d70e3a2354024810905f2048412a825d066a199c0c1872911862bbc09383070e3e186c1a28557103a06bc16b81d8824f130428f84270bae1c7446a818302121c9c3768a2109e20ce456d41218a3e2b4a08fc33909dd046e08d84ae814b109c28f85d70e4e1bb408f84c10e3a235402483470cce180c2ff82d7095212b422483390d7228840ce80a4823f29cc1d4811b888e12b2088c32709de08fc02480a5061619ac1e5808307f2057c03341098306130428f84270bae1c7c30d84d909be08a43134059871e016207cc5e708b626fa06ec39f0ab6146c38f88b90c362c7206cc545154d035e16983a481a70b5414c40c181be0acc0b240b985de05d40cb40b78bca179c19d405988620162010c3690c2a00842a8833a814f090411b82ec814b13bc279823f03b101e6158811102b6205c02e8217014d01a61418b41132e09cc13a803106fd019607181d680b3074c0f483ff02e20c42002c53b000901062e882aa800b01d416e83188007000c2058059000a0b2c1284003800625fc00182b112ce056c032898b024204f40204065800a000c07f82b1025e01d4037896703ca056c032809080b3001400180ff05620b9c4b381e502b6016435e8091003a01960b9804113f50166037818d025d00164b98003820a000c06e87d280070ac409c800510e603e4198883d0486033c05285d9056a04fc569880504a6000c07b811f04be071c00986e30a6e043a002c139103e1db4002840b087e0ad42ed883d03061ca428f86a111861a145388acf05b209741b64005903e1db415880050026146c05285d902b61ca421181cc800b04e4158806500b202ec002880504e2292455e81750a1605a4110406580b2080c28580a480b301d4198883d0a3e029412c4005800603ec15880bb01be051408d81170fa6078400282a504420304165801300ca21ca002c2b1014a0a34283816710e5000e158800300b205144a382e3012201bc069812f000a0ad202cc2b1000601a415a812d025601bc02c406985620014096812b00de02e40c8840902850016205843f107a00143e982470b9e21e42f18108800b0ac420585db0e52230c21f8a2d129e29c443c82cb128e051400284a7024e01a406b400585620a8c002825301a6212c0b182c500f2092c12f83670a96004c18985b6814b176409f880502720ac405b80f701b2129c09680a5017102de2ec813f100a1ca434288c302720ac409980fb016e1b8c0a280690262034c5ac8090816f176409f88050e521a14461871d1222207c3b682b102d61a84177825304be097412a82db00260db44398537016d05ae0c9817502d602ec14282890b8209d40de8b37038905ae158813102d601bc048416b85622d62099c2b10286251c16582ef02ea04bc095806f0176238c099880482871b8c0a281988273030c432413380060b8c04840b9817204e4001809081bb174c0a140cf8562141c28885170a16211442081530266033c363810f04a6099c07d80dd025a049c20581750c4d037606e818a819f145c0c585170a16210407b85070a22211409982b101b202e4093816304ce08640f280ce8267054c158806900de1b1c2e980f70f9605bc0d2820905460b2c0c580d9017204cc0b5809105c21ff413885ef057e1cfc447416f80d2054c363818b01ee036405c820f00de0ac40b7816b04260794048418b818620ea0b7c2b104ce08340b741538562078405b816f04cd051606c80dd0dc5007603a82dd025d004e009886d003a1734446404d84ba06b40de861d068d007602687a1002621b4063817d003a1ca438f88c30d0a236417a8289050a170411485f4803b17642ed840b083221dc2e8801c809b004c43685d1009901ce0c6805983160242026c04d110a213c0a9404d802621b402687f500b205142e88072828b004c43680f909c6221207cc075028e068402580c080e71efc417877d110a) (ReplayFast.packedGroup 6 0x23c01d8031050603c40d8800b079a02562f186b9002d00c6461836f05ea0bbc342808f0c621c1c36f80490076170405a85f511721cbc39a87390a3e244437a890d0bb610a416d8347092a026404a86050b160d7401840338e0e023c01d835b06c202f430382d905b60d1c1b782f501320254018c0fd0386032c018803281fb09bc139834b04ae138413f810c817b029c2c540498a16130445c85d90b821c74394871f157a235434288d9017a012404d80fc81bb0be440d881f01ba20bc143800c81eb1ed443287eb03a6090a01cc0390bb1024e049826b111903ce19685da812f15b41cc40858a4e14642908525012e021442088850eea209c07587d701e6221c05581c907dd03ce413877501b603ac3eb88270eea221405c823501db0b0c0fb89d50bc607ac39d8745162a2a342fa89e90c2a0e0c19d8a270736120c45e830f0d3a09ea075c5d50171036e20a806c814b149c3fd80ab108d025e29085190a4e03ac06d80a505ae025c04280b910820a3c19980e509060a743458743135e173444340978a42025c43940eb8a4203ac042887281d7148407585cb0b9a02e2075c5190a4a1484293808501722104442888704360034080879c81b714843f880858ba2030c04240d98d6a03642e6884681b3041435a80d90baa015206cc6b50ba22104408876102f102d628d80b4819310940f740c58192031c3e840ab8b9a02ac2e585cf001208941d087d0815717340d180ab0b9e172c11287d10ed2206c4328419033d02ae06282f1015600ac07f82e7080502ae08280c505d60bc422a82a701b20c040b180aa81b30a9c2e585cd05ca0362055c3010156063a062c0f30b9a172c15380eb054e172c05c80db0656049406287d10f6a0bfc004825307ad036e2e585cf01b503ae112838681b7173405c82250fa20024063828c81b30894062c3870fa21da440d80090d6a067a05cc22510d1024641c87af0a3e1eea038c50b0a321eea035c9390a3e0e62008c01b0022006406d8a5706060012031c7c3004e1f7202bc61506e215a45bc402f80c61f0428580570a36028428f87af0586141c26584e301b21cec39a800d046a1a1448687b70bb610643c285d50f4a028c1c8802f060a1ea40b681f900e20d640f981e300d609b407a8090805f1ebc11a83cf0e9604740df80a3051209cc13a8305005e02ec1a583e506ea0ba452b40638996173406c40578a36028428f87af0586142c28384cb0f4e0b5c02b82a70312040c3d283eb117a1a7406c82b90171015e3e087a700c6159434c869b0d3a233c46c890d0bea17642ed85c100ae0a62031c7c109961d2c06282ef05da05d404e825304be03ac271872f0e6a233c488890d0bb2176c283851f0a16102c3d782c30bc6181c4d781130afa120c19f85b5061e1c341c6858b0a7a15ea02bc0e50a3e1ebc285874b0f56102c0f487b707da03b402b81070d31015e062805700c5041e48889ae81cf1a2446788d90d32039a081c51b01420a9c26581030b9a0e1a081c3cf0449038e21c80750a7607fc0e980e302760c8a011c073026204ac0378022804322bc01040e381c601d4032810304ed02de457808f115e236404d8353167602da069c0ed01a503f628585d90e3e186c26084d90bf222e41be80b681b7006c06d403d87c200f438840db8032004406d87128143033400985d50fb5013e027841d0fd602843fb85d1050e1fc2050c41d0b9a1faa034c7290e3e1a1430d810680b30724599404f883a1fac20a87ed084e1f9421487890816074c0f4810301fa04443d380690dfe013c08b88f303ce04541a6805907c901a619085d10d6e173422b87f101161fdc0dc83790fe9013e20584290f1210543f6841d0fd6109c3f281110f4e1d4c0278507011602843fa87f1073e06e4028c7290e3e1a1430d8068809f102c2148789082a1fb420e87eb084e1f9408887a703d203f40e9835506ae013c02883050636093c3f880910a4206e41de87f5073e1ca450e871e8223040c0e9807501c6019435b827680ab01543c34109870e1f42010c8d90041041e0df806881f304fc2ed40f38ade15dc149406d8bb603a438f88d90e52230c2f1806d034e05ec17a40e98e3a24442f18b3705b204d2073c0c505de05dc031402b83461e8c01585db0e3e23640a8403584d20b242da402b83461e8c01581230aca00d42858b7880e30ef40388358814b148405281fd03f607dc06c85d514321f5a06cc2251701034600987da819b030c43640a583aa17440618124812f174409c407f8a4220e40e9887280cf088c0ad807e80c70bb412e8a8d067e18541c28365068101060bf834480731c7c46c872911861c7448882d70bc62de44d7891b13d20bbc0ac8569088e082a013c5f100721654013809680731f6c02085d90bb601543c380390fa60aac2e8806700c31f5c28f87ca807301543c3840b0072105c20887cb0fa20b0c2e887d71602142c0f8807500e605041ef830f09060b5c2718057857626ba020c06100821f5a01cc7c70e9e00e43e980570fa217443eb8565014a1ca438f88c311b203140cd80630bf102962e889450bb617643c3842700ce1f2a030c5f10ce21c7a02bc2630c4a10742b485590e5203e44618056807310541f780f90e521c7c46188d9018a00e42348060812f097c3e3874f0fa2025c2e88ba080cf17543eb85071602))) (q (ReplayFast.packedGroup 6 0x1e0419b85d1110e06e429080510bb1003e052832e801b00342658012801b02ac4198781001a1f0401781b504b61764350872902ea05f4461866f03d61e8c50582050fba0ad406f82d700a604c415787f6801b02ac15e82e914f605b40a680890fee0b5c006825305da1a6c34e88af121a0fac2ec85db0fba147c040884710f200dc20c802a801b002c2d982cf0b69002e22b80ab0b2a153c1c6804900161e04419803314f6221c00c801300361f04007802b02fa0074006808910f21fdc20c82d7134900762858b910bb2046435081af03821ca416c82db04ba089c33183350296053c059861c801f006400580ab0a9e01242ca8033110e004c00d87c10a7608d4161838d14f601d41ac8305007a003c28584c100f5003e03a8235015600dc04487dd0fee0b5c1f5867b117a233c34e8ac5001e0bba00dc521036a096c2ec8b910d421ca438f817f02ee230c337861b152e282c10081ab00350066055838d0092002c53d85950066221c2a78457009a006405588470a3e20cc3c085d90e3a1ca438f88cf1222230c30d801d03a2009c3fb80250111009e16b802905da0bbc179825502260cf200ec0ab108e147c2ec871f0c360074012c0ad07e900760a681f8803302ac2a780490b2a002c0198887108e147c3e081b500321c74394871f1222230c337861b062a06ac52085bd04b62a5c5778181141608040ac801b85ae077200cc0ab0b2a00cc44388470a3e1762005c049071a153c22b85e30be61cd448685d9003a002c00c856d012100661cc852714ad002e1c680490a9e115c2f185f30e6a24342ec801d0086019439d800b00d6022400d88110ec200643f2401b8a3e1dd441387f1003300b42ea80268017153c22b88b3003a0094015838d0092178c2f98735121a176402180650e7615b40db800b003600642ea8a3f06e60bdc0168a1a808703bc28b8096803b01942a784570bc617cc39a890d0bb21cbc48888b300920e3405585d1003a142c0388b37008e00ac00385d50085011e2e88775066e0f3c082800500960f9c0a3842d0fe21ab41af8b02803b153c2f185f30e6a24342ec872f119e1cec459806703ee00342e8840b0a9e02ac2ca8011011201cc0158075006e011c0318305003a028c41380390fe101ce0be841916061fb201bc0750566030401b807280cf174403385d51601019e033802f0f75019e2908775104e07aa032c049071a02ac240405790760ba41cc404d908e221c437851f08420c2403b862880930ba400440478586022c1ac4045882e1642020c2df09b900fe12e803e80470ac4011402f8a4200ba01dc51900fd00de0a680be8067132c049402588560362009c2250001002e001824307ce0cc2003c03b0002174401d80010b9a001c413877502fa031c443800b0e761c0c546861513d20e0c19d80af117a1a7417782f504ba0dc2005c8c30d0a0bbc17a8289011e0132003c17d018e002c0df80068017002c063803b0002009421584290832036412f828d002600340558878804b031c0dd85da803b0114023829b0ea500260618001804a17c4000800910d2002c084860f11a6138c4be81370e5e1cd42838b810a3e2444486883b0bb60b0c20580c901c2074c0328357006e1c6c0fa83ff0fd6120c558400180661da440d8025000207b400e85e301d20b642ed836308321ad407a81df166d00ce01987691036009400081ed00820b6c1a3833f015e22f439a87030c2a0e12020c1ed004a000440d876900921a6c0208b088093248c00040418ab215a42f186990d36244445788d9135e02bc2fb8447067500ce0128001030a1da440d81ed04fa031412e82f5000e1a6c0de81ad115e2364334808f0e0618545468383070100760ab80850e5203a44618685151606a41b783470231000601580330002033404287b503da009440d876900721fac00182b107ce00741658245019e012c06d8004803b00942f18001019a02143da87691036141c0f680390fd6010446182b10006054c17682ef04a605d4087871b01ee087406780db0039010600183e705621ca43a283ef00ce033c025800480730b5c016873b0e8a039c2f182d70c0e09bc39680d709d20a42016c2d711861a14347891b05de23144cc87330e5a0274058802d02aa08cc0ca838a8067009440d8769006600e43f54033805600cc01285e31172176438f88d90bee0e0c38e8911103603a43b4825b0ab209743da800313ea015c4d74033804a176439488c305da0b6c35085e311721c7c46c85f70706206c07487690ab218540204001804a178c1b580250be2165430780010bc6149428887b500f21fac16b80310b36167c1bd403185ae178c48d8b890d32165c4f94029852e22940438ab2804b00c447c824d001221bc40d8029004a02aa018c86f0062093443480090a36041406680ab015212ea018c39310de02ac06689270fa21764394871f0d0a186c12681cf10d1002e00584290529002e005803b052a10ac20c80dd01b1002e2b280310016042c0094031830e10a42ed87290e3e18c453580b68017178c01d8049052a106421580d9013216542fa873b11861a14047809b00621c1c01980a70b160d8400540338bea1cec3428031011e026c39a86f50c62230c39789110e720124303860505b2002c2268033012902663b4800d0ed900c62e285bd0506133c45c400b8d0a) (q (ReplayFast.packedGroup 5 0x145828735121a004c00a800707de1fc4001879c80271eec00280eb0fae00642094005802e008400f80eb0fae02e4003879d056201d40a38013000a012c011c15b044203ec1544013803e005c07587d7000e1e741588019110e178c44280130a26056c21140178f76008400c888701d61f5c4138775017201641978235002e03b447840218042210400f8019110e03ac3eb88270eea001c3ce8003082e176c4e084590e521c7c23984630d0a2364546833b00b60e6a010c0eb0fae209c3ba87bb10720cba00fc7f1002b006444380eb0fae209c3ba815d0bb200b400a80310e76103a00bc9c500421c7a00ac0390029004e44289c701a90036006872900162dac3ba8827002600b43f84013904e1dd434288c3011201f43dd400d8016001c2ec85db0bc600ac283840b001a142428f801f002607e441e88ad0fca09bc16b8b7b002d004e2058007005607fc3db80130112013c137811c803f003400585db081617641f383ef0026141c1988248802700bc03a8141060a028a006c00b0bb6102c2ec85070b2a1dd441380390fe2022412487bb107200ec1f780ec8017004c00780190f0220cc44387dd000e1e8c00585d9002a1fdc19787c100060ac400680250982007c022860300bd007e3c083cf00d100363ee80070f461e04419800b002a1fdc1e7832f0f82000c2ec87291186008c40782ed001a00fc034400d8e52230c17682530562056c02e806f003e0734068400b8fba001c3d185210a16147c28d87c1108e034403a8025001600343a2402585960b5c13c87f680171f7429087c10a16146c06880070f46147c423807500161ca4006c8c30d0a0bb4129801f07d61fda005c7dd0a421f04285851b01a2001c3d1851f108e038c43c843f00ea141c011880f0f02176c1f782c3000a0c9401282ef05da05d4129809d003e1fdc00686070c1215f400585b4801b09bc06885bf0bd6009c344868d115e1acc46280bb001a04a418780e509060ff2013c0d3053201041f68083141e182a012c6990d36233c45780250b8223aa012c0070f46181c304857d07da002c2da8ac5006a099c3fb82e304c9008e3ee80070f460b442f7827101f204fc2ec85090a0e142c28f851b0f82211c068807501c621e420a82c303961d1452c860707d2002c2be85c90b6a133c1298a4b0505002e005840b000e1e8c24183ed05fa0c3c2d68175003e027c3fb401d926214241f7822b0f6d006e28d80a080331734009400f8baa004a006c2ad0fba003c00387c10f460ad400c850b0019006600387a310661e042ec813f101e00543fb82b116b2008a00ac2d70029003e05587dd10661e0400783cf0156) (ReplayFast.packedGroup 3 0x242e8800b00021654003897d000900060078005000600043ed80ab0fba138c39a890d001a01542ed400d800a02ac3ee84e30e6a243400985d88003000c00580a1000a0a1c00684e30e761a142f180150aca06fc1c480f301460a2c144851f08160c1400080bb07ca0af4174801100ad000e00180170015000e0058005037e2c1439d868513321cd448685e308d6023400a86a5129e013c0158565029227dc0018001003a1eba009c0050a160184580801300c5005e2f180050aca17c43e3874f00c601b445c841500aa000c58040158a420a7a009c2b100ea008a003c01b000b006444380eb0fae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331718 : (runProg 6 (evenMask 217) (s2331718,get4 s2331718 0) p2331718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h22 h28 h32 h58 h60 h63 h64 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2331718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4055,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z992 u28 28),(R Z2218 u105 105),(R u63 Z3227 63)⟩,⟨⟨(R u7 Z306 7),Z4151,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1309 u28 28) u30 30),(R Z2380 u78 78),Z3568⟩,⟨Z535,(R u101 (R u65 Z1692 65) 101),(R (R Z2644 u113 113) u123 123),Z3791⟩,⟨(R u14 Z773 14),(R u37 Z1912 37),(R u63 Z2811 63),Z3935⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4088,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1072 u69 69) u86 86),(R u60 Z2237 60),Z3324⟩,⟨(R u7 Z344 7),Z1384,Z2439,Z3619⟩,⟨Z583,Z1757,(R u60 Z2662 60),Z3860⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z2000 71) 101),(R Z2880 u64 64),Z3956⟩⟩,⟨⟨⟨Z88,Z4108,Z88,Z88⟩,(R u7 Z1149 7),Z2267,Z3386⟩,⟨(R u14 Z446 14),(R (R Z1495 u89 89) u125 125),(R u57 Z2490 57),Z3689⟩,⟨(R u14 Z659 14),Z1831,(R u37 Z2710 37),Z3882⟩,⟨(R u22 Z883 22),Z2059,(R u57 Z2925 57),Z3997⟩⟩,⟨⟨⟨Z161,Z4128,Z161,Z161⟩,(R u32 Z1199 32),(R u14 Z2336 14),Z3455⟩,⟨(R Z487 u78 78),Z1590,(R Z2566 u58 58),Z3754⟩,⟨(R u7 Z725 7),(R u37 Z1885 37),(R u22 Z2768 22),Z3915⟩,⟨Z945,Z2161,(R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4059,(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,(R (R Z2222 u105 105) u123 123),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4158,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u63 Z2388 63),Z3574⟩,⟨Z553,Z1726,Z2648,Z3823⟩,⟨(R u32 Z778 32),(R u101 Z1936 101),(R u63 Z2824 63),Z3943⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4092,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u22 Z1089 22),(R u60 Z2242 60),Z3333⟩,⟨(R u71 Z368 71),(R (R Z1391 u89 89) u123 123),(R Z2458 u64 64),Z3641⟩,⟨Z594,Z1787,Z2674,Z3864⟩,⟨Z866,Z2029,Z2887,Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4114,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),(R u37 Z2281 37),Z3424⟩,⟨(R u14 Z453 14),(R (R (R Z1550 u78 78) u86 86) u96 96),(R u57 Z2503 57),Z3708⟩,⟨(R (R u14 Z673 14) u30 30),Z1843,(R u101 Z2729 101),Z3896⟩,⟨Z904,(R u57 Z2076 57),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4021⟩⟩,⟨⟨⟨Z181,Z4134,Z181,Z181⟩,Z1227,Z2343,Z3503⟩,⟨Z500,(R u32 Z1614 32),Z2601,Z3759⟩,⟨(R u71 Z740 71),(R u101 Z1895 101),(R u22 Z2773 22),Z3921⟩,⟨Z952,Z2171,(R u57 Z3112 57),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4079,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1017,(R u60 Z2226 60),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1341,Z2395,Z3589⟩,⟨(R Z570 u28 28),Z1732,(R u60 Z2652 60),Z3828⟩,⟨(R (R Z808 u78 78) u96 96),Z1958,(R Z2856 u127 127),Z3948⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1132 7),Z2251,Z3339⟩,⟨(R u1 Z389 1),Z1428,Z2475,Z3651⟩,⟨Z598,Z1813,Z2680,Z3874⟩,⟨Z873,Z2033,Z2906,Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4118,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1175 71),(R u101 Z2304 101),Z3434⟩,⟨(R u14 Z457 14),(R u63 (R u32 Z1557 32) 63),Z2547,Z3716⟩,⟨Z705,Z1866,Z2755,Z3904⟩,⟨Z917,Z2130,(R u122 (R u121 Z2980 121) 122),Z4025⟩⟩,⟨⟨⟨Z185,Z4140,Z185,Z185⟩,(R u57 Z1242 57),(R u14 Z2348 14),Z3519⟩,⟨Z515,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z2616 u59 59),Z3775⟩,⟨(R u71 Z749 71),(R u101 Z1901 101),Z2784,Z3925⟩,⟨Z961,Z2183,Z3158,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1021,(R u60 Z2233 60),Z3319⟩,⟨(R u7 Z340 7),(R (R Z1364 u28 28) u59 59),Z2415,Z3614⟩,⟨Z575,Z1750,(R u60 Z2656 60),Z3841⟩,⟨(R u1 Z819 1),(R u37 (R u7 Z1974 7) 37),Z2863,Z3952⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1141 7),Z2258,Z3359⟩,⟨(R (R Z436 u89 89) u105 105),Z1447,Z2484,Z3663⟩,⟨Z637,Z1819,Z2689,Z3878⟩,⟨Z879,Z2054,Z2910,Z3992⟩⟩,⟨⟨⟨Z154,Z4122,Z154,Z154⟩,(R u32 Z1191 32),Z2330,Z3445⟩,⟨Z470,(R u63 (R u32 Z1562 32) 63),(R Z2562 u58 58),Z3737⟩,⟨(R u7 Z714 7),Z1870,(R u22 Z2762 22),Z3908⟩,⟨Z938,(R Z2141 u58 58),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z4029⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z4145,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u57 Z1250 57),Z2358,Z3534⟩,⟨Z523,(R u37 (R u1 Z1666 1) 37),Z2639,Z3782⟩,⟨(R u32 Z764 32),(R u37 Z1907 37),Z2796,Z3929⟩,⟨Z971,(R Z2194 u59 59),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z995 u28 28),(R (R Z2219 u105 105) u123 123),(R u63 Z3231 63)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4153,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2382,Z3569⟩,⟨Z538,(R u101 (R u65 Z1698 65) 101),(R Z2645 u123 123),Z3810⟩,⟨(R u32 (R u14 Z774 14) 32),(R u37 Z1913 37),(R u63 Z2815 63),Z3936⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4089,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u22 Z1077 22),Z2238,Z3327⟩,⟨Z360,(R Z1388 u89 89),Z2442,Z3620⟩,⟨Z585,Z1763,(R u60 Z2664 60),Z3861⟩,⟨(R (R Z859 u89 89) u113 113),Z2011,(R Z2881 u64 64),Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4109,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1158 71),(R Z2270 u124 124),Z3388⟩,⟨(R u14 Z447 14),(R (R Z1496 u89 89) u125 125),(R u57 Z2493 57),Z3690⟩,⟨(R u14 Z661 14),Z1839,(R u37 Z2712 37),Z3883⟩,⟨Z884,(R u57 Z2067 57),(R u57 Z2926 57),Z4017⟩⟩,⟨⟨⟨Z162,Z4129,Z162,Z162⟩,(R u32 Z1200 32),(R u14 Z2339 14),Z3458⟩,⟨(R Z491 u78 78),Z1591,(R Z2567 u58 58),Z3756⟩,⟨(R u71 Z733 71),(R u37 (R Z1888 u5 5) 37),Z2770,Z3916⟩,⟨Z947,(R u122 Z2163 122),(R u63 (R u57 Z3106 57) 63),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4060,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,Z2223,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4160,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1331,Z2389,Z3575⟩,⟨Z559,Z1727,(R u60 Z2649 60),Z3824⟩,⟨Z791,(R u101 Z1937 101),Z2829,Z3944⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4093,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u22 Z1092 22),(R u60 Z2243 60),Z3335⟩,⟨(R u71 Z369 71),(R (R Z1393 u89 89) u123 123),(R Z2459 u64 64),Z3644⟩,⟨Z595,Z1788,Z2676,Z3866⟩,⟨Z868,Z2030,Z2896,Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4115,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),(R u37 Z2285 37),Z3425⟩,⟨Z454,Z1553,Z2541,Z3710⟩,⟨(R (R u14 Z676 14) u30 30),Z1844,(R u101 Z2736 101),Z3899⟩,⟨Z905,(R u57 Z2080 57),(R u122 (R u121 Z2977 121) 122),Z4022⟩⟩,⟨⟨⟨Z182,Z4135,Z182,Z182⟩,(R (R Z1229 u86 86) u96 96),(R u14 Z2345 14),Z3505⟩,⟨Z509,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2607,Z3760⟩,⟨(R u71 Z745 71),(R u101 Z1896 101),Z2774,Z3922⟩,⟨Z954,Z2175,(R u63 (R u57 Z3116 57) 63),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1018,Z2228,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨Z334,Z1355,(R u63 Z2401 63),Z3591⟩,⟨(R Z571 u28 28),Z1734,Z2653,Z3829⟩,⟨Z811,(R u37 (R u7 Z1962 7) 37),(R Z2858 u127 127),Z3949⟩⟩,⟨⟨⟨Z61,Z4099,Z61,Z61⟩,(R u7 Z1135 7),Z2253,Z3341⟩,⟨(R u1 Z392 1),Z1434,Z2478,Z3656⟩,⟨Z599,Z1814,Z2683,Z3875⟩,⟨(R u22 Z875 22),Z2034,Z2907,Z3989⟩⟩,⟨⟨⟨Z141,Z4119,Z141,Z141⟩,Z1182,(R u101 Z2317 101),Z3437⟩,⟨(R u14 Z458 14),(R u32 Z1558 32),Z2548,Z3719⟩,⟨(R u7 Z707 7),Z1867,(R u22 Z2757 22),Z3905⟩,⟨Z922,Z2132,(R u122 (R u121 Z2981 121) 122),Z4026⟩⟩,⟨⟨⟨Z186,Z4141,Z186,Z186⟩,(R u57 Z1244 57),(R u14 Z2349 14),Z3528⟩,⟨Z519,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2618 u59 59),Z3776⟩,⟨(R u71 Z751 71),(R u101 (R Z1904 u69 69) 101),Z2790,Z3926⟩,⟨Z964,Z2188,(R (R Z3179 u58 58) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4085,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1022,Z2234,Z3320⟩,⟨(R u7 Z341 7),(R (R Z1365 u28 28) u59 59),(R Z2432 u127 127),Z3615⟩,⟨Z576,Z1752,(R u60 Z2658 60),Z3854⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1988 71) 101),Z2866,Z3953⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4105,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1143 7),Z2260,Z3382⟩,⟨Z440,Z1461,Z2485,Z3665⟩,⟨(R (R Z647 u69 69) u78 78),Z1822,Z2692,Z3879⟩,⟨Z880,Z2055,Z2911,Z3993⟩⟩,⟨⟨⟨Z155,Z4123,Z155,Z155⟩,(R u32 (R u22 Z1193 22) 32),Z2332,Z3446⟩,⟨Z480,(R u63 (R u32 Z1563 32) 63),(R Z2563 u58 58),Z3742⟩,⟨(R u7 Z716 7),(R u37 Z1875 37),Z2764,Z3912⟩,⟨Z940,(R Z2142 u58 58),(R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64),Z4030⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z4147,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,(R u57 Z1251 57),Z2366,Z3563⟩,⟨Z525,(R u37 (R u1 Z1672 1) 37),(R (R Z2641 u113 113) u123 123),Z3784⟩,⟨(R u32 Z768 32),(R u37 Z1908 37),(R Z2804 u86 86),Z3930⟩,⟨Z974,(R Z2195 u59 59),Z3199,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4057,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z996 u28 28),(R (R Z2220 u105 105) u123 123),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4154,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2383,Z3570⟩,⟨Z546,Z1712,(R (R Z2646 u113 113) u123 123),Z3820⟩,⟨(R u32 Z775 32),(R u101 Z1932 101),(R u63 Z2817 63),Z3940⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z1080 22),(R u60 Z2239 60),Z3328⟩,⟨(R u71 Z365 71),(R (R Z1389 u89 89) u123 123),Z2448,Z3632⟩,⟨Z587,Z1765,(R u60 Z2665 60),Z3862⟩,⟨Z864,Z2025,(R Z2884 u64 64),Z3981⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4110,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1161 71),Z2276,Z3390⟩,⟨Z450,(R (R Z1499 u89 89) u125 125),(R u57 Z2497 57),Z3696⟩,⟨(R u14 Z663 14),Z1841,(R u37 Z2714 37),Z3886⟩,⟨Z892,(R u57 Z2070 57),(R u57 Z2927 57),Z4018⟩⟩,⟨⟨⟨Z163,Z4132,Z163,Z163⟩,(R u32 Z1202 32),Z2341,Z3500⟩,⟨Z493,(R (R Z1603 u96 96) u127 127),Z2594,Z3757⟩,⟨(R u71 Z736 71),(R u101 Z1889 101),(R u22 Z2771 22),Z3918⟩,⟨Z948,(R Z2165 u105 105),(R u57 Z3110 57),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4061,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1002,Z2224,Z3304⟩,⟨⟨(R u71 Z331 71),Z4163,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u122 Z1334 122),(R u63 Z2392 63),Z3578⟩,⟨(R Z567 u28 28),Z1728,Z2650,Z3825⟩,⟨Z802,(R u101 Z1939 101),Z2833,Z3946⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4094,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u22 Z1097 22) u30 30),Z2245,Z3336⟩,⟨Z386,Z1422,(R Z2460 u64 64),Z3645⟩,⟨Z596,Z1791,Z2677,Z3868⟩,⟨(R u22 Z869 22),Z2031,Z2900,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4116,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1172 71),(R u37 Z2287 37),Z3427⟩,⟨Z455,(R u32 Z1554 32),Z2542,Z3712⟩,⟨(R (R u14 Z677 14) u30 30),Z1860,(R u101 Z2742 101),Z3900⟩,⟨Z906,Z2086,(R u122 (R u121 Z2978 121) 122),Z4023⟩⟩,⟨⟨⟨Z183,Z4136,Z183,Z183⟩,(R (R Z1232 u86 86) u96 96),Z2346,Z3506⟩,⟨Z512,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2613,Z3762⟩,⟨(R u71 Z746 71),(R u101 Z1898 101),Z2780,Z3923⟩,⟨Z956,Z2177,(R u63 (R u57 Z3117 57) 63),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1019,(R u60 Z2229 60),Z3317⟩,⟨(R u7 Z337 7),Z1358,Z2404,Z3596⟩,⟨(R Z572 u28 28),Z1735,Z2654,Z3830⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1971 7) 37),Z2859,Z3950⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1137 7),Z2254,Z3352⟩,⟨(R u1 Z398 1),(R (R Z1442 u96 96) u124 124),Z2482,Z3658⟩,⟨(R u14 Z609 14),Z1817,Z2685,Z3876⟩,⟨(R u22 Z877 22),Z2035,Z2908,Z3990⟩⟩,⟨⟨⟨Z152,Z4120,Z152,Z152⟩,(R u32 (R u22 Z1184 22) 32),(R (R Z2325 u105 105) u125 125),Z3439⟩,⟨(R u14 Z459 14),(R u32 Z1559 32),Z2551,Z3722⟩,⟨(R u7 Z710 7),Z1868,Z2758,Z3906⟩,⟨Z926,(R Z2138 u58 58),(R u122 (R u121 Z2982 121) 122),Z4027⟩⟩,⟨⟨⟨Z187,Z4142,Z187,Z187⟩,(R u57 Z1245 57),Z2350,Z3530⟩,⟨Z520,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2619 u59 59),Z3778⟩,⟨Z758,Z1905,Z2791,Z3927⟩,⟨Z966,(R Z2191 u59 59),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4086,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u22 Z1032 22),(R u60 Z2235 60),Z3321⟩,⟨(R u7 Z342 7),(R (R Z1366 u28 28) u59 59),Z2435,Z3616⟩,⟨Z579,Z1753,Z2660,Z3858⟩,⟨(R u1 Z825 1),(R u101 (R u71 Z1997 71) 101),Z2869,Z3954⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4106,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1146 7),Z2262,Z3384⟩,⟨Z443,(R Z1469 u30 30),Z2486,Z3666⟩,⟨(R u14 Z653 14),Z1824,Z2700,Z3880⟩,⟨(R u22 Z881 22),Z2056,(R u57 Z2923 57),Z3994⟩⟩,⟨⟨⟨Z157,Z4124,Z157,Z157⟩,(R u32 (R u22 Z1196 22) 32),(R u14 Z2333 14),Z3452⟩,⟨Z481,(R u63 Z1566 63),Z2564,Z3752⟩,⟨(R u7 Z722 7),(R u37 Z1876 37),(R u22 Z2766 22),Z3913⟩,⟨Z943,(R Z2143 u58 58),(R u60 (R (R (R Z3076 u28 28) u58 58) u59 59) 60),Z4032⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4148,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1288,Z2367,Z3564⟩,⟨Z526,(R u37 (R u1 Z1677 1) 37),(R (R Z2642 u113 113) u123 123),Z3787⟩,⟨(R u32 (R u14 Z770 14) 32),(R u37 Z1910 37),Z2806,Z3931⟩,⟨Z977,(R Z2196 u59 59),(R u63 Z3225 63),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4058,(R u1 Z7 1),(R u1 Z7 1)⟩,Z997,(R Z2221 u123 123),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4156,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1312 u28 28) u58 58),(R u63 Z2385 63),Z3572⟩,⟨Z550,Z1724,Z2647,Z3821⟩,⟨(R u32 Z777 32),(R u101 Z1933 101),(R u63 Z2821 63),Z3942⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4091,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z1088 22),(R u60 Z2240 60),Z3331⟩,⟨(R u71 Z366 71),(R (R Z1390 u89 89) u123 123),(R Z2456 u64 64),Z3635⟩,⟨Z593,Z1773,(R u60 Z2667 60),Z3863⟩,⟨(R u22 Z865 22),Z2028,(R Z2885 u64 64),Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4112,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),(R u37 Z2278 37),Z3397⟩,⟨(R u14 Z452 14),Z1533,(R u57 Z2499 57),Z3706⟩,⟨(R u14 Z665 14),Z1842,(R u37 Z2716 37),Z3895⟩,⟨Z894,(R u57 Z2074 57),(R u57 Z2928 57),Z4020⟩⟩,⟨⟨⟨Z164,Z4133,Z164,Z164⟩,Z1215,(R u14 Z2342 14),Z3501⟩,⟨Z497,(R (R Z1604 u96 96) u127 127),Z2600,Z3758⟩,⟨(R u71 Z739 71),(R u101 Z1892 101),(R u22 Z2772 22),Z3919⟩,⟨Z950,Z2170,(R u57 Z3111 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4063,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,Z2225,(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨(R u71 Z332 71),(R Z1335 u89 89),(R u63 Z2394 63),Z3579⟩,⟨(R Z569 u28 28),Z1729,Z2651,Z3827⟩,⟨(R (R Z805 u78 78) u96 96),Z1957,Z2839,Z3947⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u22 Z1102 22) u30 30),Z2250,Z3337⟩,⟨Z387,Z1423,(R Z2461 u64 64),Z3647⟩,⟨Z597,Z1799,Z2679,Z3873⟩,⟨(R u22 Z871 22),Z2032,Z2903,Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4117,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1174 71),Z2299,Z3430⟩,⟨Z456,(R u32 Z1556 32),Z2545,Z3713⟩,⟨(R (R u14 Z678 14) u30 30),Z1865,Z2753,Z3903⟩,⟨(R Z915 u86 86),Z2117,(R u122 (R u121 Z2979 121) 122),Z4024⟩⟩,⟨⟨⟨Z184,Z4138,Z184,Z184⟩,(R u57 Z1239 57),(R u14 Z2347 14),Z3515⟩,⟨Z514,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2615 u59 59),Z3763⟩,⟨(R u71 Z748 71),(R u101 Z1899 101),Z2781,Z3924⟩,⟨Z958,Z2179,(R u63 (R u57 Z3118 57) 63),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1020,(R u60 Z2231 60),Z3318⟩,⟨(R u7 Z339 7),(R (R Z1363 u28 28) u59 59),Z2409,Z3613⟩,⟨Z574,Z1749,(R u60 Z2655 60),Z3833⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1973 7) 37),Z2860,Z3951⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1139 7),Z2256,Z3353⟩,⟨(R u1 Z401 1),(R (R Z1446 u96 96) u124 124),Z2483,Z3661⟩,⟨(R Z625 u5 5),Z1818,Z2686,Z3877⟩,⟨Z878,Z2048,Z2909,Z3991⟩⟩,⟨⟨⟨Z153,Z4121,Z153,Z153⟩,(R u32 Z1187 32),Z2329,Z3443⟩,⟨Z469,(R u63 (R u32 Z1560 32) 63),Z2554,Z3727⟩,⟨(R u7 Z713 7),Z1869,(R u22 Z2760 22),Z3907⟩,⟨Z935,(R Z2140 u58 58),(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64),Z4028⟩⟩,⟨⟨⟨Z188,Z4143,Z188,Z188⟩,(R u57 Z1248 57),Z2356,Z3531⟩,⟨Z522,Z1659,(R Z2620 u59 59),Z3780⟩,⟨(R u32 (R u14 Z761 14) 32),(R u37 Z1906 37),Z2793,Z3928⟩,⟨Z970,(R Z2193 u59 59),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨Z35,Z4087,Z35,Z35⟩,(R Z1049 u5 5),Z2236,Z3322⟩,⟨(R u7 Z343 7),Z1375,Z2436,Z3618⟩,⟨Z581,Z1754,(R u60 Z2661 60),Z3859⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),Z2872,Z3955⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4107,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1148 7),Z2264,Z3385⟩,⟨Z444,(R Z1470 u30 30),Z2487,Z3670⟩,⟨(R u14 Z656 14),Z1825,(R u37 Z2703 37),Z3881⟩,⟨(R u22 Z882 22),Z2057,(R u57 Z2924 57),Z3995⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,(R u32 (R u22 Z1197 22) 32),Z2335,Z3454⟩,⟨Z482,(R u63 Z1571 63),(R Z2565 u58 58),Z3753⟩,⟨(R u7 Z723 7),(R u37 Z1882 37),Z2767,Z3914⟩,⟨Z944,(R u122 Z2160 122),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),Z4034⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4149,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1296,Z2369,Z3566⟩,⟨Z529,(R u37 (R u1 Z1678 1) 37),(R Z2643 u113 113),Z3789⟩,⟨(R u32 (R u14 Z772 14) 32),(R u37 Z1911 37),(R u63 Z2808 63),Z3932⟩,⟨(R Z991 u28 28),(R (R Z2217 u105 105) u123 123),(R u63 Z3226 63),Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331718 ok2331718)
