import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138549740404776) (lf 155653) (lf 155653)) (lf 125906229502117) (lf 51132995510293) (lf 16980476124)) (node (node (lf 1187975) (lf 2080835) (lf 1187975) (lf 1187975)) (lf 1450033) (lf 1567303803253391388) (lf 3522857)) (node (lf 17044108140563) (lf 1531963) (lf 108203214782563847118569510) (lf 3244383)) (node (lf 14966595743) (lf 125358554259588) (lf 62129856929895) (lf 14362001415))) (node (node (node (lf 2483200005) (lf 100067638165556) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 103367511432038939215151126) (lf 3293443)) (node (node (lf 14026940557) (lf 16643981391) (lf 14026940557) (lf 14026940557)) (lf 3691421747) (lf 15101321375) (lf 3359035)) (node (lf 1253401) (lf 8389042205) (lf 62129454243881) (lf 3457387)) (node (lf 123705863938201) (lf 99135754491495030974873608) (lf 111225898279995991999184944) (lf 92369177608216))) (node (node (node (lf 1237127) (lf 109963377180726) (lf 1237127) (lf 1237127)) (lf 32438747488291) (lf 48933972287513) (lf 3326223)) (node (node (lf 1220629) (lf 17047404630) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 1013430876934635680) (lf 3211591)) (node (lf 87421711769747) (lf 17114325167) (lf 128108608659625) (lf 3408249)) (node (lf 12013854883) (lf 876611) (lf 1859763) (lf 17046896664))) (node (node (node (lf 6198790635083801870468) (lf 15033909306) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1062946280693907620) (lf 119311307448473) (lf 3211553)) (node (node (lf 99516339626131) (lf 16643981424) (lf 99516339626131) (lf 99516339626131)) (lf 105015642742935) (lf 13134568226422340206660) (lf 3244369)) (node (lf 121506572181645) (lf 46734412161093) (lf 68726792478821) (lf 11274616839)) (node (lf 88253503491431971867082756) (lf 15034097864) (lf 16712007896) (lf 138548935098396)))) (node (node (node (node (lf 9518817198302440767492) (lf 102266124582956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526037914533249156) (lf 12544200348022960848916) (lf 17114579134)) (node (node (lf 1433735) (lf 15034024008) (lf 1433735) (lf 1433735)) (lf 62125695672361) (lf 16980353237) (lf 3211569)) (node (lf 47832447000599) (lf 102816351084699) (lf 131407277777063) (lf 3309923)) (node (lf 8191210140627843104918) (lf 98531217785703672605851654) (lf 13503521126143398363182) (lf 15301640199))) (node (node (node (lf 11074117765) (lf 12080242740) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 999917878962176150) (lf 3482023)) (node (node (lf 7674638256168252833928) (lf 15034122324) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405347) (lf 17114587351) (lf 3326269)) (node (lf 10330320810210796666888) (lf 1564735) (lf 66528037642341) (lf 3285391)) (node (lf 123705863905425) (lf 119310502125765) (lf 1007735) (lf 102264782405656))) (node (node (node (lf 22541666164741) (lf 15033876534) (lf 22541666164741) (lf 22541666164741)) (lf 96218878664867) (lf 119311441764553) (lf 3211543)) (node (node (lf 46731190509587) (lf 16644833400) (lf 46731190509587) (lf 46731190509587)) (lf 12148056213) (lf 6778806307) (lf 3408201)) (node (lf 10537361555) (lf 140200551866551) (lf 128108474212521) (lf 3506553)) (node (lf 24741763391523) (lf 6241755205) (lf 8121147479) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 136351925076026) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 9150562459341049888920) (lf 3178789)) (node (node (lf 117108525703317) (lf 17047683192) (lf 117108525703317) (lf 117108525703317)) (lf 1499305) (lf 125909316706469) (lf 3391829)) (node (lf 990878240020267148) (lf 55530236715013) (lf 62129722662957) (lf 12080021511)) (node (lf 99517145063587) (lf 5704933395) (lf 8658067579) (lf 100066832859176)))) (node (node (node (node (lf 1204359) (lf 116559775957036) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 990910679573217476) (lf 3162371)) (node (node (lf 2214731785) (lf 138551887888456) (lf 2214731785) (lf 2214731785)) (lf 11879702701) (lf 123709890928797) (lf 3473717)) (node (lf 84023517546408279781031942) (lf 102816283967642) (lf 1071984270166769830) (lf 3457381)) (node (lf 10625473221738958618640) (lf 126457260597382) (lf 17047609518) (lf 1106032))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 1777753) (lf 3211529)) (node (node (lf 82814444134824463330082835) (lf 136353669906516) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282405043) (lf 123710025212065) (lf 3277119)) (node (lf 10330573015638421438472) (lf 1432179319744348190) (lf 66527500738601) (lf 3457393)) (node (lf 2617548835) (lf 114912455598217) (lf 1007715) (lf 116558433779736))) (node (node (node (lf 40134926016521) (lf 136351656640566) (lf 40134926016521) (lf 40134926016521)) (lf 102266259734699) (lf 136904298930391) (lf 3408153)) (node (node (lf 46731190542357) (lf 15301738596) (lf 46731190542357) (lf 46731190542357)) (lf 34638307680279) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 1286173) (lf 1564833) (lf 7449960547) (lf 3391869)) (node (lf 29140078370853) (lf 647239) (lf 7986667575) (lf 10469629980))) (node (node (node (lf 253969) (lf 647235) (lf 253969) (lf 253969)) (lf 4228243495) (lf 1827027) (lf 3211559)) (node (lf 117108525670533) (lf 1482905) (lf 1044961022799544484) (lf 3359063)) (node (lf 2214846487) (lf 97926681079912863791333380) (lf 68726792429645) (lf 12482723847)) (node (lf 125906229436579) (lf 14295916691) (lf 8658067565) (lf 11274936360)))) (node (node (node (node (lf 1089541) (lf 11543642156) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 990910679573102740) (lf 3227907)) (node (node (lf 5436088337) (lf 1835087) (lf 5436088337) (lf 5436088337)) (lf 11879686289) (lf 1826911) (lf 3408183)) (node (lf 6715326495144419672198) (lf 8389091373) (lf 66527500755045) (lf 3408231)) (node (lf 123705863954585) (lf 44535120453641) (lf 70926084186161) (lf 16912539772))) (node (node (node (lf 188423) (lf 138550545711156) (lf 188423) (lf 188423)) (lf 10920940892388331913224) (lf 66526426882121) (lf 3211535)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 8302034753247350751392) (lf 3178821)) (node (lf 7969714099905612644488) (lf 17114325179) (lf 62129453998121) (lf 3391859)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 811059) (lf 126454038577176))) (node (node (node (lf 110510650499205) (lf 109963645616186) (lf 110510650499205) (lf 110510650499205)) (lf 97318390292621) (lf 123709622493385) (lf 3195163)) (node (node (lf 46732801187861) (lf 15435956326) (lf 46732801187861) (lf 46732801187861)) (lf 11437512784544503578646) (lf 1876069) (lf 3293515)) (node (lf 6241361941) (lf 581699) (lf 1941613) (lf 10200743943)) (node (lf 55528894308389) (lf 62127843418185) (lf 1693423836756623448) (lf 125354795368476))) (node (node (node (lf 385055) (lf 15301640259) (lf 385055) (lf 385055)) (lf 12819226795) (lf 1810525) (lf 3375401)) (node (lf 7822122132367603810436) (lf 1384601) (lf 61029808136231) (lf 3539287)) (node (lf 4228112407) (lf 125907571875973) (lf 16913375460) (lf 647175)) (node (lf 99517145063557) (lf 1744981) (lf 16980476124) (lf 125355600674856))))) (node (node (node (node (node (lf 286725) (lf 17047027752) (lf 286725) (lf 286725)) (lf 125905692565637) (lf 12544200349672429731908) (lf 140203773386943)) (node (node (lf 1302673) (lf 13422420040) (lf 1302673) (lf 1302673)) (lf 26941189365801) (lf 15101305045) (lf 3244331)) (node (lf 30238247673875) (lf 94905178124557991190806554) (lf 131407277777123) (lf 3318163)) (node (lf 10671579287) (lf 1630279) (lf 62129856929839) (lf 14362402902))) (node (node (node (lf 4630683653) (lf 102266661453876) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 103367511405016791359471638) (lf 3326211)) (node (node (lf 14026940553) (lf 16912449615) (lf 14026940553) (lf 14026940553)) (lf 3959857203) (lf 140202833862871) (lf 3244349)) (node (lf 13745439023113) (lf 8388976669) (lf 66527500755017) (lf 3309933)) (node (lf 10805813393) (lf 99135754527523827993837576) (lf 111225344864161882050265136) (lf 94568200896536))) (node (node (node (lf 1368199) (lf 12214460470) (lf 1368199) (lf 1368199)) (lf 58827831861283) (lf 66526426865689) (lf 3358995)) (node (node (lf 15944596496403) (lf 15302656100) (lf 15944596496403) (lf 15944596496403)) (lf 3557072917) (lf 1859683) (lf 3227975)) (node (lf 102815008792731) (lf 17114325151) (lf 136904835915977) (lf 3424633)) (node (lf 12013887651) (lf 1486246156383649858) (lf 1728691) (lf 92369446043676))) (node (node (node (lf 7379382255801213173892) (lf 125356808634426) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062946280693907596) (lf 136904298930377) (lf 3277089)) (node (node (lf 117108525670547) (lf 16912449648) (lf 117108525670547) (lf 117108525670547)) (lf 855784546461073558) (lf 13134568226422340206628) (lf 3260753)) (node (lf 720662262378037388) (lf 55530505183301) (lf 59930565189677) (lf 11275395112)) (node (lf 88255274378863047984037892) (lf 14027391120) (lf 8389615723) (lf 17046929436)))) (node (node (node (node (lf 1106053) (lf 11543273516) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 12544200349672429617172) (lf 140203706269886)) (node (node (lf 1433759) (lf 125357748158536) (lf 1433759) (lf 1433759)) (lf 62125695639569) (lf 14832803997) (lf 3309873)) (node (lf 47832446984211) (lf 104466155454634) (lf 1071984270166999238) (lf 3375461)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 13503516619794991923246) (lf 15301927012))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 972895731106496662) (lf 3514795)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 17114587295) (lf 3162431)) (node (lf 10330573015638421454868) (lf 34638576148527) (lf 62129454227529) (lf 3309935)) (node (lf 15100813465) (lf 128107132035271) (lf 974947) (lf 10201096216))) (node (node (node (lf 40134925950981) (lf 125356540198966) (lf 40134925950981) (lf 40134925950981)) (lf 102816082665643) (lf 136903762043093) (lf 3227927)) (node (node (lf 46732801122323) (lf 16913268860) (lf 46732801122323) (lf 46732801122323)) (lf 99517749035156) (lf 7181492323) (lf 3457353)) (node (lf 12550643867) (lf 140200551866543) (lf 1117020816129196200) (lf 3539321)) (node (lf 29139809902627) (lf 7315497029) (lf 8121147447) (lf 102265050841116))) (node (node (node (lf 95118293049477) (lf 138550948364346) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 1827037) (lf 3227941)) (node (node (lf 117108257235077) (lf 17047715964) (lf 117108257235077) (lf 117108257235077)) (lf 1499289) (lf 128108474179749) (lf 3473749)) (node (lf 990879889489035404) (lf 55531042086981) (lf 68727060930637) (lf 12080701492)) (node (lf 125905424130211) (lf 5839151123) (lf 68727732019293) (lf 102265856147496)))) (node (node (node (node (lf 1335431) (lf 117659287601196) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 990910679573217428) (lf 3187075)) (node (node (lf 3288473609) (lf 17047289928) (lf 3288473609) (lf 3288473609)) (lf 11879702697) (lf 139103322218653) (lf 3506485)) (node (lf 118209782161559) (lf 3959857197) (lf 1071983720075411622) (lf 3506533)) (node (lf 1297054836638056464) (lf 126458200121478) (lf 62129856946225) (lf 16643981319))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929636) (lf 48934106603593) (lf 3227913)) (node (node (lf 10134659219) (lf 138552693194836) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 123710025179297) (lf 3309887)) (node (lf 88520954929301) (lf 12819325111) (lf 57731139051561) (lf 3482023)) (node (lf 6644080675) (lf 128107668971721) (lf 1007699) (lf 117657945423896))) (node (node (node (lf 40134926082057) (lf 138550679928886) (lf 40134926082057) (lf 40134926082057)) (lf 102266259726498) (lf 123709622509721) (lf 3473689)) (node (node (lf 29138736029701) (lf 136354743648356) (lf 29138736029701) (lf 29138736029701)) (lf 34638307581975) (lf 15504023779) (lf 3195211)) (node (lf 6241361947) (lf 1450145) (lf 7449960491) (lf 3416479)) (node (lf 24741763391493) (lf 778319) (lf 2039929) (lf 116558702215196))) (node (node (node (lf 385041) (lf 14227767363) (lf 385041) (lf 385041)) (lf 7449468967) (lf 1826971) (lf 3227943)) (node (lf 117110136348821) (lf 2039989) (lf 1062975421309026468) (lf 3408215)) (node (lf 4228128799) (lf 97926681115943859833552900) (lf 68726792429613) (lf 12483354682)) (node (lf 99517413531813) (lf 1761491) (lf 8658067549) (lf 116559507521576)))) (node (node (node (node (lf 1409359877) (lf 136350985551916) (lf 1409359877) (lf 1409359877)) (lf 88859811120685952352403462) (lf 1761367) (lf 3252619)) (node (node (lf 5436219409) (lf 15301640271) (lf 5436219409) (lf 5436219409)) (lf 11879653521) (lf 192420910841886) (lf 3473719)) (node (lf 7896026202252887867526) (lf 8389091357) (lf 57731273498665) (lf 3457383)) (node (lf 15100813471) (lf 44535120437257) (lf 62129722499121) (lf 2080775))) (node (node (node (lf 319495) (lf 17047126068) (lf 319495) (lf 319495)) (lf 11342749833) (lf 48934106505241) (lf 3244303)) (node (node (lf 12013756563) (lf 14362214486) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 1013431976714764448) (lf 3195205)) (node (lf 1269787) (lf 12819292335) (lf 66527500509225) (lf 3539315)) (node (lf 11476967587) (lf 647245) (lf 679987) (lf 10201464856))) (node (node (node (lf 110511187435657) (lf 12482895930) (lf 110511187435657) (lf 110511187435657)) (lf 130304007577771) (lf 136904298930389) (lf 3277083)) (node (node (lf 46732801122309) (lf 136354877866086) (lf 46732801122309) (lf 46732801122309)) (lf 11437512780695877238806) (lf 57731139264549) (lf 3342667)) (node (lf 88521223397517) (lf 680003) (lf 62129722712165) (lf 10201653272)) (node (lf 55528088969221) (lf 62127843385361) (lf 1693419988264484952) (lf 126454307012636))) (node (node (node (lf 647199) (lf 917571) (lf 647199) (lf 647199)) (lf 16040452267) (lf 68725718556749) (lf 3408169)) (node (lf 7822230218758660702340) (lf 2039977) (lf 108203214782563847118798918) (lf 3277149)) (node (lf 6375858207) (lf 125908377182341) (lf 138554371768492) (lf 1105999)) (node (lf 125906229469349) (lf 51132995625029) (lf 2072812) (lf 126455112319016))))) (node (node (node (node (node (lf 286727) (lf 98967589650476) (lf 286727) (lf 286727)) (lf 125906229436549) (lf 12544200349672429731860) (lf 17114710238)) (node (node (lf 1433745) (lf 116561655005256) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 16980386013) (lf 3309867)) (node (lf 47830433718291) (lf 105015911276715) (lf 128108608643271) (lf 3514795)) (node (lf 12819095703) (lf 56630687899719) (lf 62129856897071) (lf 1835015))) (node (node (node (lf 4630814725) (lf 12080144436) (lf 4630814725) (lf 4630814725)) (lf 6715398561535624495238) (lf 103367511432038939215052822) (lf 3350935)) (node (node (lf 14027071633) (lf 2080847) (lf 14027071633) (lf 14027071633)) (lf 3557187603) (lf 123710025162911) (lf 3277117)) (node (lf 48929945346069) (lf 1423169371576303644) (lf 66527500754985) (lf 3211631)) (node (lf 15100813469) (lf 99135754527527676485877768) (lf 111225898279995991730552880) (lf 98966247473176))) (node (node (node (lf 1630343) (lf 116560447045686) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 66526426767385) (lf 3391763)) (node (node (lf 29138736029715) (lf 15436873830) (lf 29138736029715) (lf 29138736029715)) (lf 1387137825643986964) (lf 6913040483) (lf 3342663)) (node (lf 10671595675) (lf 105015911309487) (lf 128108608430249) (lf 3449251)) (node (lf 8338730055520019054755) (lf 5436448837) (lf 15168323762) (lf 94568469331996))) (node (node (node (lf 7379454313395251101828) (lf 126456320278586) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1062944631225090188) (lf 123709622395033) (lf 3359011)) (node (node (lf 117110136283283) (lf 2080880) (lf 117110136283283) (lf 117110136283283)) (lf 1499317) (lf 13134550210374361710628) (lf 3342673)) (node (lf 990879889489084564) (lf 55531042054213) (lf 68727060930661) (lf 11543085063)) (node (lf 88255274414894044026257412) (lf 1728595) (lf 8389615675) (lf 94569274638376)))) (node (node (node (node (lf 1204357) (lf 109962706092076) (lf 1204357) (lf 1204357)) (lf 25841275035683) (lf 119311307530437) (lf 140203706269886)) (node (node (lf 95668115996806) (lf 13422690376) (lf 95668115996806) (lf 95668115996806)) (lf 11216124826914795126800) (lf 16980353181) (lf 3375413)) (node (lf 47832447049751) (lf 104466155454618) (lf 1071984270166999206) (lf 3391845)) (node (lf 18144022470681) (lf 127008023060679) (lf 140203773452463) (lf 15436144742))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 26940786663433) (lf 999917878962077846) (lf 3547567)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 140202699579551) (lf 3211583)) (node (lf 10330573011789929414664) (lf 34638576148511) (lf 62129454227497) (lf 3342703)) (node (lf 15100813457) (lf 128107668906183) (lf 974931) (lf 109961363914776))) (node (node (node (lf 22541666230281) (lf 126456051843126) (lf 22541666230281) (lf 22541666230281)) (lf 102815948431523) (lf 119311441764505) (lf 3277079)) (node (node (lf 15944596496389) (lf 2080992) (lf 15944596496389) (lf 15944596496389)) (lf 1499191) (lf 6913024035) (lf 3490121)) (node (lf 12550627475) (lf 140200551866527) (lf 1117020815994978472) (lf 3187075)) (node (lf 55528088969251) (lf 7315628109) (lf 7986798679) (lf 10469531676))) (node (node (node (lf 94567664820356) (lf 17047175226) (lf 94567664820356) (lf 94567664820356)) (lf 7449485359) (lf 1810643) (lf 3309861)) (node (lf 117110136316053) (lf 2039991) (lf 1062977070778040516) (lf 3490133)) (node (lf 1302559) (lf 55531042021381) (lf 68727060930605) (lf 12214255623)) (node (lf 99517413499043) (lf 14430150867) (lf 8389615725) (lf 11274838056)))) (node (node (node (node (lf 1335443) (lf 15033794604) (lf 1335443) (lf 1335443)) (lf 56628540137507) (lf 972894631594852500) (lf 3195139)) (node (node (lf 5435957257) (lf 14227767375) (lf 5435957257) (lf 5435957257)) (lf 11879686313) (lf 139103053717661) (lf 3522869)) (node (lf 118209782145171) (lf 3959857181) (lf 1908841) (lf 3539301)) (node (lf 10805829789) (lf 1646665) (lf 70926084202545) (lf 16644104312))) (node (node (node (lf 1105927) (lf 12080513076) (lf 1105927) (lf 1105927)) (lf 10920940888539839889416) (lf 66526426882133) (lf 3326217)) (node (node (lf 10403094675) (lf 17047388244) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 123709890961617) (lf 3350935)) (node (lf 10805780631) (lf 12819325103) (lf 66528037642313) (lf 3539313)) (node (lf 3422904355) (lf 8560262142083443769540) (lf 1007667) (lf 15033630744))) (node (node (node (lf 79791760533807327459983364) (lf 17047142454) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1417261) (lf 136903762043081) (lf 3490073)) (node (node (lf 46730922074117) (lf 138553766936676) (lf 46730922074117) (lf 46730922074117)) (lf 11437260579116744491030) (lf 15369789603) (lf 3244363)) (node (lf 2214830101) (lf 12752126112) (lf 7181459499) (lf 3441021)) (node (lf 55528357437477) (lf 909391) (lf 13872528070710259417176) (lf 117658213859356))) (node (node (node (lf 647185) (lf 14362001475) (lf 647185) (lf 647185)) (lf 7449600047) (lf 1728667) (lf 3309863)) (node (lf 117110136283269) (lf 12148088985) (lf 1062977070777794724) (lf 3473751)) (node (lf 6375612447) (lf 125908377215173) (lf 110016382146554406048989228) (lf 1105987)) (node (lf 95119098552453) (lf 14430134419) (lf 8389501021) (lf 117659019165736)))) (node (node (node (node (lf 2483101701) (lf 138550008840236) (lf 2483101701) (lf 2483101701)) (lf 127004935774371) (lf 48934106488855) (lf 3260675)) (node (node (lf 10805715085) (lf 15435874383) (lf 10805715085) (lf 10805715085)) (lf 797232803100295312) (lf 15101321431) (lf 3506487)) (node (lf 7896026205551489900678) (lf 3557138461) (lf 66528037642343) (lf 3539303)) (node (lf 88521223381137) (lf 99135754527527676485877828) (lf 70926083956785) (lf 2080903))) (node (node (node (lf 581639) (lf 102266795671606) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 66526426882073) (lf 3260687)) (node (node (lf 14161240211) (lf 136353804124246) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 1013431976714698912) (lf 3227973)) (node (lf 32437539397651) (lf 12819292319) (lf 136904835916005) (lf 3252619)) (node (lf 12013838499) (lf 876621) (lf 13651140118577370775602) (lf 136349643374616))) (node (node (node (lf 110512261177481) (lf 116560715481146) (lf 110512261177481) (lf 110512261177481)) (lf 130303739125925) (lf 123709622493337) (lf 3326235)) (node (node (lf 86321931657363) (lf 138553901154406) (lf 86321931657363) (lf 86321931657363)) (lf 11437512784544503480342) (lf 55531981545509) (lf 3178833)) (node (lf 121506840682651) (lf 811075) (lf 68727060930667) (lf 10469212167)) (node (lf 55528894341157) (lf 12396576851988690042896) (lf 1693423836756508760) (lf 10469900316))) (node (node (node (lf 647215) (lf 16643981379) (lf 647215) (lf 647215)) (lf 16040452263) (lf 68725718556701) (lf 3457321)) (node (lf 7822230220957683957892) (lf 2039961) (lf 108203214782563847118798886) (lf 3162463)) (node (lf 10805829783) (lf 116561655931012) (lf 16913375404) (lf 14227767303)) (node (lf 125905424130181) (lf 51132995624981) (lf 2072796) (lf 11275206696))))) (node (node (node (node (node (lf 286739) (lf 100067101294636) (lf 286739) (lf 286739)) (lf 8412490009117514285188) (lf 12544182333624451366932) (lf 17114710206)) (node (node (lf 1302663) (lf 117661166649416) (lf 1302663) (lf 1302663)) (lf 26941055115281) (lf 15101304989) (lf 3326251)) (node (lf 30238650343447) (lf 105015911211163) (lf 131407277777095) (lf 3228003)) (node (lf 14966579351) (lf 98530627489893313900199942) (lf 13503521126143666798638) (lf 1835143))) (node (node (node (lf 13221568645) (lf 109963242962996) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 999917878962176198) (lf 3416479)) (node (node (lf 14027202705) (lf 117661971955796) (lf 14027202705) (lf 14027202705)) (lf 3959873587) (lf 140202833862815) (lf 3309885)) (node (lf 48929945346057) (lf 1423205655862673436) (lf 57731273269289) (lf 3244399)) (node (lf 10805780625) (lf 99135754527527676485861384) (lf 111225898279994892218925104) (lf 100065759117336))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 10994736881380318609451) (lf 123709622509781) (lf 3490067)) (node (node (lf 46730922074131) (lf 1835120) (lf 46730922074131) (lf 46730922074131)) (lf 12148170901) (lf 7181475939) (lf 3375433)) (node (lf 102814874558611) (lf 105015911309471) (lf 136904835899593) (lf 3473785)) (node (lf 1351717) (lf 6241787981) (lf 8121147495) (lf 98966515908636))) (node (node (node (lf 7379454317793297612932) (lf 12483166266) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1062946280693858444) (lf 136904298930329) (lf 3391779)) (node (node (lf 86321931657349) (lf 138555109113976) (lf 86321931657349) (lf 86321931657349)) (lf 12282405033) (lf 13134568226422339960868) (lf 3375445)) (node (lf 990879889489084556) (lf 46734143692805) (lf 62129722662989) (lf 11543830572)) (node (lf 95119098552483) (lf 5839167571) (lf 2072701) (lf 98967321215016)))) (node (node (node (node (lf 1335429) (lf 11543371820) (lf 1335429) (lf 1335429)) (lf 30239321546787) (lf 119311307415701) (lf 70926889590897)) (node (node (lf 1187857) (lf 136352864600136) (lf 1187857) (lf 1187857)) (lf 97318524526761) (lf 139103322218709) (lf 3391797)) (node (lf 84023517438318590189256710) (lf 104466155389082) (lf 1044962122311188646) (lf 3424613)) (node (lf 18143888220177) (lf 117661167575174) (lf 16040902830) (lf 917511))) (node (node (node (lf 13221666949) (lf 15033860148) (lf 13221666949) (lf 13221666949)) (lf 57727112241161) (lf 999917328870719638) (lf 3178761)) (node (node (lf 1812127763) (lf 14227996756) (lf 1812127763) (lf 1812127763)) (lf 3959840787) (lf 123710025212113) (lf 3244351)) (node (lf 10330573015638421454856) (lf 1432179320012783646) (lf 66527500738633) (lf 3441009)) (node (lf 1335331) (lf 119311039013061) (lf 974899) (lf 10201194520))) (node (node (node (lf 40133852274697) (lf 12214730806) (lf 40133852274697) (lf 40133852274697)) (lf 95669055742114) (lf 123709622509769) (lf 3375385)) (node (node (lf 29139004497941) (lf 126459138850916) (lf 29139004497941) (lf 29139004497941)) (lf 34638307680295) (lf 7181459491) (lf 3539273)) (node (lf 837756402579759250) (lf 1564849) (lf 7315742819) (lf 3219847)) (node (lf 55528894275619) (lf 663631) (lf 7986798647) (lf 109961632350236))) (node (node (node (lf 139271) (lf 13422362691) (lf 139271) (lf 139271)) (lf 4228243499) (lf 1810587) (lf 3162407)) (node (lf 99516339626117) (lf 1482921) (lf 1062977070778040484) (lf 3539285)) (node (lf 2214846491) (lf 97926090784102505085681668) (lf 62129722466349) (lf 12214919222)) (node (lf 125905692565667) (lf 1745107) (lf 8389615709) (lf 109962437656616)))) (node (node (node (node (lf 89070240841860) (lf 125355869110316) (lf 89070240841860) (lf 89070240841860)) (lf 56628540203047) (lf 990909030104334484) (lf 3219847)) (node (node (lf 3288604689) (lf 14362001487) (lf 3288604689) (lf 3288604689)) (lf 97318390276241) (lf 1135030266232471708) (lf 3359031)) (node (lf 118209782210711) (lf 8389091381) (lf 62129454243941) (lf 3359079)) (node (lf 10805829785) (lf 40136939708425) (lf 62129856716849) (lf 16912449543))) (node (node (node (lf 73735) (lf 136351522422836) (lf 73735) (lf 73735)) (lf 10920940892388331929608) (lf 48934106603545) (lf 3162383)) (node (node (lf 12013707411) (lf 15034138710) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 1013431976714764496) (lf 3547567)) (node (lf 14563877013) (lf 12819325087) (lf 66528037642281) (lf 3359091)) (node (lf 87650737709102135901454371) (lf 8560262138234951729288) (lf 811091) (lf 125354526933016))) (node (node (node (lf 79791760605864921497911300) (lf 12482797626) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390292645) (lf 119311441666201) (lf 3522841)) (node (node (lf 46732801155093) (lf 17047519332) (lf 46732801155093) (lf 46732801155093)) (lf 11437512784544503578662) (lf 15504007331) (lf 3260747)) (node (lf 6241394717) (lf 565315) (lf 109412288176133265261609002) (lf 3383707)) (node (lf 29139809902597) (lf 1712209) (lf 1693423836756623464) (lf 15033663516))) (node (node (node (lf 253959) (lf 1835075) (lf 253959) (lf 253959)) (lf 16040468655) (lf 122060556353690) (lf 3326247)) (node (lf 6641530511650192507012) (lf 16711590057) (lf 1892455) (lf 3490135)) (node (lf 2080595991) (lf 117111478853765) (lf 139104127590573) (lf 13422878792)) (node (lf 125905692598437) (lf 1728659) (lf 14020102025499227553884) (lf 15033761832)))) (node (node (node (node (lf 4630585349) (lf 17047060524) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 103367511432038939215151174) (lf 3285391)) (node (node (lf 11879456909) (lf 917583) (lf 11879456909) (lf 11879456909)) (lf 1466419) (lf 17114603743) (lf 3522871)) (node (lf 7896026205551422750854) (lf 8389042221) (lf 62129454243913) (lf 3391851)) (node (lf 10805813401) (lf 99135164195684672269221896) (lf 111225898279995991999184976) (lf 85772107743256))) (node (node (node (lf 1122439) (lf 12214362166) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 66526426865737) (lf 3293455)) (node (node (lf 7748434236364146507923) (lf 138552827412566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 1013431976446263456) (lf 3342661)) (node (lf 1270031589472165906) (lf 17114325175) (lf 128108608659657) (lf 3375481)) (node (lf 11476983971) (lf 876623) (lf 1859795) (lf 138548666662936))) (node (node (node (lf 110512261243017) (lf 117660227125306) (lf 110512261243017) (lf 110512261243017)) (lf 792728653582860428) (lf 136903762026697) (lf 3178785)) (node (node (lf 117108257235091) (lf 17047535718) (lf 117108257235091) (lf 117108257235091)) (lf 12819292311) (lf 59930162274341) (lf 3211601)) (node (lf 88521223348365) (lf 1613893) (lf 62129722712109) (lf 10470088732)) (node (lf 55528894275589) (lf 123709085524113) (lf 16712016089) (lf 136349911810076))) (node (node (node (lf 9961593105864873607174) (lf 16912449603) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 68725718491165) (lf 3506473)) (node (lf 1237015) (lf 1116992775226982552) (lf 108203214755541699262988326) (lf 3211615)) (node (lf 12819112095) (lf 125357748953220) (lf 1957999) (lf 14228185172)) (node (lf 99517413499013) (lf 46734814781461) (lf 16980476124) (lf 136350717116456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb62476c3750821 0x13f2477c4210b76 0xd52478c2170b0a 0xc1c13148f3834a) (w 0x23de3a9868e91eb 0x1d4c3a048f98e82 0xb6247ec75111f7 0x123c2fc48ff821a)) (q (w 0x186439e86d48bf3 0xb2a480c0090786 0x1d4c37449038182 0x241e1f9842e920b) (w 0x1a44484c7330e21 0x1862486c4e31217 0x18e230dc0090c36 0x2403f86150e9e))) (q (q (w 0x3400a8206921f 0x24463ab8696840f 0x1712489c7570e2d 0x244439f491587ee) (w 0x1d463a98750922f 0x99c13181bb04a5 0x18ae31586ec9233 0x1d2a48dc35f080d)) (q (w 0x247634a85db0c5a 0x247e0cd81ad0119 0x65e0cb81a70119 0x69e03f86250c81) (w 0x1a413346418d8a 0x248e23c85f69243 0x173c27e85b905b5 0x249e07982ca924b)))) (q (q (q (w 0x15c31b874d0c5d 0x1cdc2de462f80fe 0x6a60d4808c9253 0x104a495c37d09e1) (w 0x1a4a496c0df07e2 0x1d4c328492f8c56 0x24ce096868f1263 0x1a5249ac3ed084d)) (q (w 0x10f444349378c5a 0x24ee10984fc9273 0x5a49ec3ef0b89 0x46249fc1f1040a) (w 0x1cfa4a0c1830172 0x150428649439226 0xfc42e2494589a6 0x25263a28742928f))) (q (q (w 0x5a34fc62d0d3d 0xfb4215494b81ca 0x253e24a85fc929b 0x104a4a8c4890bf9) (w 0x15f427949538922 0x18e43a786d292ab 0x193a4abc07f0786 0x17124acc6970eae)) (q (w 0x1704278495b89aa 0x257e29e85e092bb 0x1c3a4b0c773002d 0xfc405f470f8e8a) (w 0x258e06f8016817f 0x175a4b2c77f0119 0x7cc40b49678a3a 0x18062bb860092d3))))) (q (q (q (q (w 0x101c4b5c9050e81 0x25be2bb85fa92db 0x17fa32cc74f0cb1 0xf9c203497188f2) (w 0x10524bac43512e7 0x258e2df84d512c6 0xeda4bbc1ab0271 0xfbc20943818702)) (q (w 0x25ee19c860892f3 0x1c324bec3390619 0xa4c046497f8ea6 0xdd44b184f09303) (w 0x23ee47d870c92c7 0x1baa4c1c6290d21 0x2324c2c7110e66 0x242c2724987866e))) (q (q (w 0xcfc3034989858a 0x263615082c49317 0x13c24c7c9370589 0xfc420a499186ea) (w 0x258c0f5801701be 0x10aa4b1c46106ea 0x18a43a34993871a 0x1c4638885d7132b)) (q (w 0xb2a4cbc55912e1 0x23e44c6499983da 0x13b24cdc5d711f3 0x172c4cd499d89a6) (w 0x9e613c808c9337 0xaf44cfc2bb002d 0x268e24f84ba9343 0x2324d2c92f080d)))) (q (q (q (w 0x1f824d3c3410686 0x92c18749a992a2 0x15244b149ab811a 0x26b630787ba92c7) (w 0x267a4d7c4930bf9 0xd2c187830b028e 0x9e24cfc08d0496 0x9e6186831102fe)) (q (w 0x1b6a4c3c335130d 0x4e2312c3c30c4a 0xfb420949b18342 0x9341884495892a) (w 0x26d625184ba9367 0x231a4dbc4a30c11 0x155418149b98c1e 0x6260a181889377))) (q (q (w 0x6040bf86091199 0x129c304417f8332 0xd161a2830a8303 0x10ba4dec6d30785) (w 0xdd427649bf871a 0x270623c841689db 0xc321a2c24b0689 0xd140468143068e)) (q (w 0x12b6256808c868f 0x26c24e1c24d0615 0x14ec2ee49c588ca 0x27261f38420938f) (w 0x138a4e5c74f0c29 0x1b441e149cd898a 0x10fc3e746d18c26 0xcfc30449cf8fa6)))))) (q (q (q (q (q (w 0x1f244e9c4a313a3 0x1f8c2e485cb0faa 0xf7c24789ce93ab 0x2340d684bf0976) (w 0x1814304827f0686 0x128c3ee860f0fc2 0x273e3eb84310ebe 0x12ea4ebc49f0fad)) (q (w 0x183c3ee49d98356 0x123c4eec7e113b7 0x1e7c3e989d713b2 0x1f5421e84350fae) (w 0x176c21885d7139e 0x273e3eb89d50fc6 0x1f724eac0eb0829 0x13c24ebc7db0a3a))) (q (q (w 0x134c1ba896303fa 0x14a429b87d90f86 0x10d43cf87d30fba 0x275c28a875f087a) (w 0x104425783b492c7 0x27661f6893506ea 0x5c25283f5084d 0xedc1ef8379011a)) (q (w 0x110c3cf805f0772 0x87410f89d90fa6 0x1f643e184d30a1e 0x14543af85290a6e) (w 0x109a02fc38d0862 0x276624e84a587e6 0x258c3ea805f0fb9 0x17f202fc7d713ae)))) (q (q (q (w 0x183c3f08963890a 0x1f242e589df8bb2 0x1f0c269850f0442 0x1f7429485370fb2) (w 0x17c3eb89cf0a2a 0x275e4e789d7139e 0xe343ea85c913bd 0x275c3ee851d0fb6)) (q (w 0x17e4e7805f0fae 0x275e0fe837b09e1 0x17c3e785350fb9 0x14fc278405f939e) (w 0x105a4e7c4d306ea 0x7bc00b49df87de 0x1ca435849e18406 0x14c1ee46b18c7a))) (q (q (w 0x184c32f86dd0322 0x8e4138807f0c6e 0xc320c8c0990466 0x1bc2309c2b90666) (w 0x149c11a49e38eae 0x84c11949e58426 0xec16d49e78a36 0x42446049e98072)) (q (w 0x173c10982d693d7 0xe3429f850e93db 0x11142ee49ef89a6 0x6660cc81a893e3) (w 0xe742bf83830a25 0xde427841a98b4a 0x1956382865493e7 0x177409589f58e92))))) (q (q (q (q (w 0x27c44fa812c93ef 0x13fa4fcc053088a 0xcac16b49fb8426 0x18e403f89fd8422) (w 0x172c00486150c2e 0x185e1538103020e 0x187e1e1861f0dad 0x74c11c46d78df6)) (q (w 0x280629185da93ff 0x101a501c5c7087e 0x15042774a0581ae 0x28262e388de940f) (w 0x1104505c0530261 0x283e2a385e0941b 0x25ca508c35f0815 0x16dc203497386ca))) (q (q (w 0x14ac2734a1389ca 0x25fc33d4a1586ca 0x24c649886e8942f 0x2866374870d1425) (w 0x215250dc6d50785 0x26142034a1d8b96 0x176c2d585ad09ca 0x189e50c86270e82)) (q (w 0x101250cc2010595 0x17241f385db12d6 0x4ac0268616943f 0x245c2ed4a218262) (w 0x1b743a686369447 0x18a433e4a2580fe 0x26564ca867c8c53 0x1fa513c5430bc1)))) (q (q (q (w 0x18b432b46398c72 0xa64148808c8c5b 0x4242e882d89453 0x19f64c1867c9457) (w 0x260e16285bb0809 0x13ca347c68f0dd2 0x17dc516c35f0ab2 0x7644c64a2f8816)) (q (w 0x41c081890e9463 0x2406181929467 0x1cf43a686190cbe 0x28d603f863b0c6e) (w 0x276251bc5b30809 0x13344804a39871a 0x16044804a3b8996 0x28ec27f84fb042a))) (q (q (w 0x5a28fc51f06ce 0x4c251ec0e701ba 0x170c1654a3f81ae 0xa8416d4a41882a) (w 0x279c50b84e29487 0x8e2522c4c50a36 0xb2a523c1d90a5a 0x1b6c1e14a498566)) (q (w 0x28ac4ac812e8db7 0x293623685fc9497 0x100a527c4d70b89 0x1cf4319496b92d6) (w 0x2946081812c8c67 0x294e3a187450e5d 0x175252ac1090259 0x1af252bc5c90a52))))))) (q (q (q (q (q (q (w 0x184400446bd8e7a 0x6740b546118e9a 0x51c0b2419d80d2 0x296e12681c494b3) (w 0x182252ec7730119 0x14dc2eb4a5f88d6 0x15b44684a618c1e 0xf9c2114a638ae6)) (q (w 0x299e4f1873e94cb 0x29a61ef89a70c11 0x1dda4c0c29b1301 0x1f0a535c7630a76) (w 0x29a425f4a6d890e 0xcec0464a6f8946 0x11ac213433d867a 0xe3c2874a7188da))) (q (q (w 0x67c0d5849694e7 0x29de1f3840494eb 0x29e62db83ff09c9 0x19f6162867d0465) (w 0xf9c21a896b0bb1 0x29ee48b85d892d7 0x29a253ec38d084d 0x29ba257c791095e)) (q (w 0x110c45d87bb14ea 0x1e441fc8431086a 0x69419087dc94d3 0x231c472844f14de) (w 0xee253fc60f0f22 0x108c0968383008e 0x1d5c3a986f10ca2 0x101428a86e70dd2)))) (q (q (q (w 0x172c06b8109143e 0x16c4cf4a8187ce 0xed41dc87dd06f2 0xc5c1c1832110ce) (w 0x1b9c3ab86f1083e 0x172c50f84050a2a 0x2a043dd83e70f22 0x2341488354933f)) (q (w 0xa640544a83934e 0x1f74541805b00d2 0x1264253899f01b2 0x2a043dd8a75097e) (w 0x231c534879108f2 0x183c53f88bb11ca 0x18ba02dc5e707f2 0x5ec00e822b0122))) (q (q (w 0x4ac09682c504e2 0x1a4c51582db1392 0x1c1434b86f10ca2 0x1ba437687570ea6) (w 0x35c08484050dce 0xf9c02d84650f76 0xe5423c8a7f1176 0x1e3c44f82a10b96)) (q (w 0x183c47288c714d2 0x239446384af0bce 0x17a42de405b8c1e 0x1cdc34982c509b6) (w 0x1b9c37687570e0a 0xa842e58a1f080a 0x121c3ee44af87ce 0x136e30788c701b2))))) (q (q (q (q (w 0x136c2578a7f1175 0x239446388d114d2 0x16c30784790bce 0x12be2278a6e80b7) (w 0x183c18f805b1031 0x1d6a02dc60f109e 0x10401f875f138a 0x17a624387ca89b7)) (q (w 0xd52376c33906a9 0x172c42346f18652 0x11bc18647378b92 0x58c03589a0933f) (w 0x22da4e2c46f133e 0xa844f64a69886a 0x29fe4e2849694df 0x17da540c4430f69))) (q (q (w 0x16cc1338a858ab2 0x5843478405038e 0x1d143aa84790182 0x1d043a986e90e86) (w 0x5740ca89aa82c3 0x21840aec49714fe 0x2a042ec831702c2 0x26ae2f383f9092e)) (q (w 0x23120b0c1610bb1 0x230c4f681bf13de 0x71c0ec869704be 0x14dc39f899b0eae) (w 0x1fdc46382a114c2 0x125c0b08a691092 0x6fe06085e707f2 0x1cdc426845714f9)))) (q (q (q (w 0xbe40df85cb0b8e 0x58c06e80e7002e 0x1a4236846f08d6 0x125c53a80810532) (w 0x21820dfc5e707f2 0x1e1c4c38457862e 0x6fe19481bf08db 0xfe453a829906a9)) (q (w 0x18f253ec1bf0bce 0x1ac403f463d8e52 0xa1414586b1865e 0x2a1e53a835494ff) (w 0x16c2f383f9037e 0x96451e81629513 0x28f60a1830f049a 0x125c3c3808d08ae))) (q (q (w 0x232545c5e707f2 0x172c4244a3d947a 0x2a241488a8a951b 0x29d402d81bf14fa) (w 0xc7c40a85e707f2 0x5842378162837f 0x29f60d1829900d2 0x2a262f383f9092e)) (q (w 0x29f2236ca8108da 0x179c1fc84971502 0x29f43c389aa94fb 0xa5417f446d88da) (w 0x174c160846d1357 0x16c0df8815151a 0x11ac25f41bf863e 0x11b62328a7507be)))))) (q (q (q (q (q (w 0x21b253ec38d0859 0x269c4c38a8b862e 0xfc07e8138951f 0x2a3c00880410016) (w 0x29d4160846d090e 0x3f623285e707f2 0x2a1a236c3210fc5 0x1f2a543c5e707f2)) (q (w 0x2a1a547c321062e 0x15fc2d240fd81fa 0x6042364a8787ae 0xc843af834f011a) (w 0x121c07e82990522 0x28743b784ae81fb 0x1f12257c5cb0e6e 0x3f42438a918642))) (q (q (w 0x1f642a484f481fb 0xd7c2fb85590aca 0x101420581c70b66 0x35c3aa86e90d1e) (w 0x1e7c3ee87450ea6 0x176419087430e82 0x2a5619c89b69527 0x2a5e22183210f3d)) (q (w 0x188c2ae856b0c49 0x16cc1f480090bee 0x1a3c20281d70396 0x1d4c06b87550dd2) (w 0x1f343e887c30e8a 0x1d043cf87dd0eba 0x17641908a930e86 0x189623c8487152e)))) (q (q (q (w 0x12bc19081a50f91 0x6fc07e86250b96 0x197a02dc31f00b6 0x261a07ec6370e9a) (w 0x10fc44441bf9512 0x5740d189c4895f 0xfe424b8161037e 0x16c25787870bce)) (q (w 0x125c0df8a3c82bb 0xfe453a82990522 0xbfc25787870bce 0x174c160815d052a) (w 0x3f403f415d80b6 0xc5c0ae886081fb 0xc7c40a89b9151a 0xce40c08a8282bb))) (q (q (w 0x72c1f4890082c3 0x1ba4347840503ae 0xd5414c81608303 0x29d424387e30672) (w 0x6fe19085e707f2 0xc840df84870ebd 0xc5c190815d0bd2 0x121c19087c8837f)) (q (w 0xb5c0b8832e892f 0xe5c10a8a3f025a 0x1ab4478851f0012 0x1cf43a787db0c32) (w 0x29b436a86d30a82 0x172c2ae81810786 0x1f443e6875d0542 0x10141f485b7004a))))) (q (q (q (q (w 0x156427a851506c2 0x102c1af83650fb2 0x35c34781c70dd2 0x16cc2fb87dd08f2) (w 0x1d5432b86e9080a 0x1d4c06b86970e2e 0x1f3c3ab87450d6e 0x1d0c3a587410f3e)) (q (w 0x2a5c2ec83210e7e 0x57424383170b96 0x125c23c81bf00b6 0xce4472405b82ba) (w 0xd5425886088303 0x5820dfc8e50672 0xa643c888e5123e 0x121c54781bf0522))) (q (q (w 0x16e0ae805b0c1e 0x5720b0c52f0bb5 0xc7c02d8a91090e 0x57615c834680b7) (w 0xccc0dfc2b9133d 0x1eda1a3c05b08ae 0x17da24bc7a103b2 0x121c1a3451f91fa)) (q (w 0x17a6251860c868f 0x2a2a30cc60f11c9 0xb8a312c333067e 0x6fa32bc0410086) (w 0x1eca0dfca8f0c4a 0x6fa312c4350886 0x206202dc05b068e 0x52c0b241bf8c1e)))) (q (q (q (w 0x59c183825e868f 0x3040e3898c8d1f 0x1a5e034819d0d1e 0x24a2188c9a10621) (w 0x51c18646d38eae 0x1ba60a5830e8dab 0x3ea38bc53b0bb5 0x5ac0b3802d028e)) (q (w 0xc323a1c0690d1e 0x13540e247458296 0x278429487f88fb7 0x71c3f487fd1336) (w 0x14dc271884a9253 0xb1442785b913c2 0x1d4c34a870d0d2e 0x71c3a587410d6e))) (q (q (w 0x234234ac0690d1e 0x29842eb853113c2 0x1a434789290d2a 0x37447a855905f2) (w 0x1a40ce81670182 0x1a3e19c8987143a 0x12ea34ac7570d41 0x59c2398457026e)) (q (w 0x1a5e3478069033a 0x1a863a3890909cd 0x1a5c4d3868f1515 0x1264306468f80b6) (w 0x14c429b88d08d2f 0x23d610982348e1b 0x1a3e175868f06a9 0x97a3a1c743130d)))))))) (q (q (q (q (q (q (q (w 0x1d0c1aa492984a6 0x1a3c02d83f90582 0x3c0fa89288e87 0x59c0b580b501f6) (w 0x2a2c4d3834100d2 0x224cfc3f90582 0x267c1aa46158c2a 0xbfc3a1868f00b6)) (q (w 0x267e34785d30582 0x3c4dcc02d1251 0x59c0b580b501f6 0xd5419d833d00d2) (w 0x16c1fc82c10e86 0x11b219dc99f0d1e 0x192219ec33b0dda 0x1fa236c0091396))) (q (q (w 0x424210463d8c7a 0x142a3a1c3e70d1f 0x131427e499f871a 0xcec19e8a8e938b) (w 0x182c54384bc8677 0x272e4d384a7067b 0x93a4a0c0411281 0xfc03349e184f6)) (q (w 0x46e020811a80cf 0x89251eca691151 0x10408e42258086 0x4660208118823b) (w 0x18a08fc041023d 0xfc0304063807e 0x19601f806480c3 0x442087c039021d)))) (q (q (q (w 0xf3c1ee41118072 0xe1e01e838687bb 0xe2a1c4c03d0711 0xdc02a438b807a) (w 0x15e01b805680ab 0xdca1b7c35706dd 0xf4c24d437386ae 0x162e1ea858a8937)) (q (w 0x161a1b8c35706e1 0xd74268458787aa 0x86601d821889a3 0x162210dc03b0435) (w 0xad44cc458987aa 0xd1615c83449333 0x23c251fc5191399 0x10dc3a148f18b9e))) (q (q (w 0x18be01b862e8e87 0x28ea50fc435143d 0xe45194a3b86ba 0x6461e781909467) (w 0x22311c6230011 0x1884004461d8c3a 0x188631d807e8013 0x1fa31bc63700fd)) (q (w 0x1914058407f8c7e 0x18fe32380b08c77 0x6da058c6430161 0x19940db46438cce) (w 0xf0e36c83c2836f 0x1342322c70709a1 0x1c7c2ab44d18e12 0x155e39085568c8f))))) (q (q (q (q (w 0x16f2332c7390b79 0x1d5c05845bd8e76 0x6de3ab81b68163 0x1c6a333c7330d95) (w 0x1ccc39846cb8e66 0x155e39985568db3 0x1bda366c7050d99 0x1c1431f46f78e0a)) (q (w 0x18ee3a9863a8c7f 0x191a321c7530c85 0x1d4c33246478ea6 0x1a0635b86808ccb) (w 0x19ba35bc74d0df9 0x1d34355466f8e9a 0x18de3a686368d57 0x185235dc74f0d75))) (q (q (w 0x1d3c4de46158e9e 0x1b0e39e86c28dfb 0x19aa325c73d0c95 0x1cf4339466b8e7a) (w 0x191639e86448ce7 0x1872371c7290dc5 0x1c0c004461d8e52 0x1fe381807e8013)) (q (w 0x18d21e1c7030785 0x1ad432e46358d6a 0x19de35a86768cbb 0x1aa2343c6b50d0d) (w 0x1ad431146a98d6a 0xe1e1ac83868c47 0xe2a1c4c3590711 0xf441c3438b86b2)))) (q (q (q (w 0xe261e88388870f 0x5a1c5c3d10715 0x11400b46b58eea 0x1c163bd80168e07) (w 0x5a383c777002d 0x1d8c00b47098ece 0x1c7e3ce80168e37 0x5a390c78b002d)) (q (w 0x1e0c00b47298ebe 0x1cce3bf80168e63 0x5a39cc76b002d 0x1e5400b473b8ede) (w 0x1d363ad80168e7b 0x5a3a7c799002d 0x1e4400b47538f0e 0x1d0e2e887428eaf))) (q (q (w 0x185a4dec53b13f1 0x5cc0c846178072 0x286c2b881e28323 0x78e308861b0cd2) (w 0xb5a0a6c14d002d 0xa8416c49f98542 0x1f0c0ec87d894d3 0x29d62e1841694db)) (q (w 0xc3a188c46f0621 0x2a1e4c3808d0286 0x1b4a05fc2bd017d 0xa645434a898992) (w 0x52c3094a8d8522 0x10e422287b28c27 0x2a4c49c87ac9527 0x1f0422288929273)))))) (q (q (q (q (q (w 0x2a5e47b86989527 0x2a663a6843d0e61 0xc454dc57904cd 0x1e144874a9d86f6) (w 0x97a54fc8771132 0x2e408f4aa180d2 0x14c43fb40b98306 0x75411c41839186)) (q (w 0x14f4269892a9547 0xf44320838a954b 0x83c0e482348c83 0x8441418236954f) (w 0xa242d34aa99466 0x1a7437b84229557 0x2abe1798838955b 0x28ca558c3670815))) (q (q (w 0x12643044ab3841e 0x2ad651587430652 0x2ae64888ab793c6 0x4c2559c2111565) (w 0xd9c1d34abb809a 0x2afe3338652957b 0x1782560c2b50e9d 0x217a561c54308aa)) (q (w 0xfa42024ac58e86 0x2b2622889b4958f 0x2b2e40989b71029 0x2b3630484990e86) (w 0x2c61f481030161 0x28ca567c0490469 0x2b46098812b009a 0x2b4e02985390471)))) (q (q (q (w 0x2b56122813f0605 0xb122ffc5590bfd 0x150c42c4a97952e 0x2b5e21884410bc2) (w 0x2b6629983651425 0x13fa22ac455141d 0x173c109851b098a 0x1884361838895b7)) (q (w 0x84c029804d15bb 0x108c096832d0656 0x278c32a8a2b05b6 0xa9c34686931222) (w 0x197a56fc1090ba2 0x5d40c9849b0d6e 0x4b40958743009a 0x10dc34e86550dee))) (q (q (w 0x118c53946b78212 0x23744af84d30a7a 0x1adc16d820b0426 0xb1418a81d911aa) (w 0x10dc1f3810915be 0x232c56488bf0ba2 0xa9c55780d711d6 0x1efc435879911ce)) (q (w 0x17f445987971146 0x2abe1eb84bc94e7 0x1392564c57f0b41 0x1b645644adf86ca) (w 0x142c13e859095c3 0x16461c684d313de 0x2b8e00a800f01f1 0x138a572c9e30c9d))))) (q (q (q (q (w 0x127c3044ae783aa 0x2bae228886095d3 0x138a576c46310c1 0x1a42577c4c50a36) (w 0x2b243034af18d96 0xe401b812c9593 0x2b662208ad895e7 0x2bd62a184c510c9)) (q (w 0x18ac16285bb1409 0x139438a8713126e 0x156c26384e295ef 0x2bee05a80fa95f3) (w 0x214a57ec463141d 0x2c064738aff85da 0x13d2539ca730bfa 0x17f44004b038402))) (q (q (w 0x1bf2539ca73160b 0x2be42738b0786d6 0x1b4c26e84069613 0x76c30a83e91617) (w 0x2c1c5094b0d839a 0x1852583cb0d15f2 0xab4157840706da 0x1b4a583cb070b76)) (q (w 0xab40e684c914f2 0xd6c1ae86d294f3 0x3f607e8192961b 0x101420383c906e1) (w 0x18e435c861507d2 0x11b40884b0f8c6e 0x1642236c3e707d2 0xd5c20345918a7e)))) (q (q (q (w 0xf242034b1186b6 0x6cc1194b13880a 0x9411c4b15841a 0x2a241b84b178092) (w 0x1b4431186b9055a 0x26ec3694a898db6 0x15dc46849bb8d2a 0xf1c1e2840a9633)) (q (w 0x169258ec5a71637 0x4ba58fc3cf07aa 0x13fa590c039006e 0xa9c41f4b23899a) (w 0x14c11a4b0d961a 0x2c9e2a98302964b 0x2ca640a82011185 0x186c31c85831435))) (q (q (w 0x3bc3a64b2b8c2a 0x7411b4b2d81c2 0x3bc4b04b2f8466 0x7342714b3181c2) (w 0xb6c09182369667 0x181a59ac20f0552 0x172c4104b378652 0xd5419f82fe9673)) (q (w 0x2cf614083549677 0x26d24e4c5c91391 0x63c0984b3f889e 0xa1c11c4b41809a) (w 0x2a044da86249687 0xf141ee4b458862 0x2d2603489a6968f 0x9cc512ca2507b9))))))) (q (q (q (q (q (q (w 0x101a5a5c5a10b4e 0x1b6c31183e9018e 0x156e2b3855b09be 0x110c063810113ed) (w 0x2c242b386fc969b 0xb944294b0995f2 0xb625a8c107169f 0x171c27d4b53865a)) (q (w 0x15be2b78b1c96ab 0x139c026836b1695 0x75456982330472 0x168258ec2890ad2) (w 0x84416d4b4b8b06 0xa9c2e586210c2e 0x8e40d882368c2f 0x1240ed823896af))) (q (q (w 0x232c251833c96b3 0x110c2ee87470db2 0x214c19f85c9117e 0xcfc1aa82810b96) (w 0x2a0a19ec5cb10a6 0xb2454d4b5b9396 0x2aca54dc06902d6 0xa9c16c82d716b2)) (q (w 0xd54194833f10a6 0x20745ad808f0532 0x228c43f8797163a 0x224258ec9110f32) (w 0x19040248b170746 0x82c1088ab313de 0xb6416b88bf11ba 0x214c1538a2b13da)))) (q (q (q (w 0xa641aa8329067e 0x21fc3cb8b5b011e 0x11a25aec7991146 0x12f426083950946) (w 0x157c2d383d707ba 0x18e431b86dd0dfa 0xcac5a7455f8ade 0x9dc2f488be8adf)) (q (w 0x4b404683550212 0x23c02689cb134e 0x84416b45e98f32 0xa9c2f4855f0ade) (w 0x2d7440e82e510a6 0x228c43f87971166 0x235446589110f7e 0x238c3df88b3163a))) (q (q (w 0x2d7446a455f9196 0xc4c162881d03b2 0x232c2af88390546 0x1a0439f89110ba6) (w 0x24143a589370c5a 0x1d24366874112fe 0x110c2ee87470db2 0x1efc47188eb067a)) (q (w 0xf5c55e455f9166 0x128c22784bd1122 0x8b445f8ab3136a 0xa9c16b8a2b05b2) (w 0xd5446588530652 0x2444451887f05ca 0x17743a486cd0e7e 0xa04475833d0886))))) (q (q (q (q (w 0x157c1408b3b0516 0x238c3df88b30ba6 0xa9c16c455f91d6 0x27dc42981730adf) (w 0x1cfc4888b5105ca 0x28a459d45e98bba 0x17a441c8313103a 0x1e642e9855f02da)) (q (w 0x238c475833d0886 0x181a2afc8b30f7e 0xd545ad829d04ee 0x185c04789a71196) (w 0x21fc3cb8b350c36 0x1cfc48887991146 0x1d1c36c874b0d02 0x238c19e84430bba))) (q (q (w 0xb9442980d5018e 0x207213bc0d71072 0xa0414483551692 0x2d445a945e98f32) (w 0x214c15385e904ee 0x20e43f0816b05ca 0x157c06080d701a2 0x1cfc48888eb067a)) (q (w 0x1efc45984430bba 0x19a40f2427791c6 0xb5c55982d8867b 0x72410782328abf) (w 0x185e02489fe8bd3 0x21aa4e5c5e90c36 0x9de53985fd04ee 0x17f413b853711c5)))) (q (q (q (w 0xfcc2e2427794e6 0x9de13b8b0493ff 0x226c43c878912ad 0x2bcc588895694e7) (w 0x134c29f84ee957b 0x4042c18636960b 0x1b7c36e861b0dfa 0x169c2d083dd0dc2)) (q (w 0x255c5a68a888203 0x2be427385ab0b6e 0x404142823109c6 0x27dc0988049009a) (w 0x1d2c316873f141a 0x1d1c36c874112fe 0x1bf258ec4430bba 0x64c07e86610b06))) (q (q (w 0xabc1f4863a9677 0x13ca5a4c6e10c36 0x2d3e2ac85f51422 0x4b41ee80491691) (w 0x2cec0b8816f137a 0x1d042d385a10132 0x1d1c36c874b0c5a 0x2cca5a4c4430bba)) (q (w 0x2c4458e4b338992 0x1d2c3168b21120a 0x17743a0897f1666 0x131c4804b1d8886) (w 0x35420084e106ba 0x18b45908b1d018e 0x1d044bf8b330e96 0x167a58ec4430bba)))))) (q (q (q (q (q (w 0x2c745a8c3cf07aa 0x17942b285f708f6 0x1d1c36c87410ea2 0xdc258ec4430bba) (w 0x2834098840b0092 0x16dc31f8a8896bb 0x2be427385b90b56 0x4b4024823109c6)) (q (w 0x3f40b8816f137a 0x2c445a482850516 0x18b43a4873f15e6 0x25fc59989050e96) (w 0x18fe22185dd0e82 0xdc24f4c9e90ed9 0x16ec5934b5f962e 0xdc41ee84070b3e))) (q (q (w 0x5dc30886b90dba 0xa145878b4d02f2 0x241439f86950202 0x2c843a386d90e82) (w 0x13402489f7141a 0x17743a5862d0262 0x5dc18141018886 0x8b40db417782f2)) (q (w 0x1b741ee85a70462 0x155c2c181770c6e 0x40415684cf0486 0x1d1c36c873f0d2a) (w 0x1344fb8a0d1642 0x17743a5862d0262 0x13fc2c541018886 0x8b42d685b7070e)))) (q (q (q (w 0x169c2038975050a 0x1ae41ee83710b3e 0x1b4439586c10dbe 0x244c08083c30dfa) (w 0x1b643a089050e7e 0x1340248a0d0e8e 0x17743a5862d0262 0x2cfc42041018886)) (q (w 0x1cdc50e88490b07 0x80440346378b96 0x1cae14f82a70596 0x2c9e1ad83570805) (w 0xb2c03582b70e75 0x201c3e4820102d6 0xa2c0bc8956969b 0x2cd416b82db050a))) (q (q (w 0x1d2c340873f1222 0x6bc5a685cb041e 0x2cd606086db0c46 0xa2c31c824502ed) (w 0x19a40f28ad3050a 0x186c30886150d06 0x1d2c340873f0d2a 0x5cc0b783028d07)) (q (w 0x2cec2a982ad02df 0x1cfc34a85a11692 0x2d443a5862d15e6 0x110c2ee87470db2) (w 0xa2c04c85a69677 0x2d7c58b86829693 0x134145812d16ae 0x11ec2b585f68d07))))) (q (q (q (q (w 0x5bc32f819296bf 0x2cd426785550c22 0x17dc5a483fd0da6 0x2d7c3a386d90d2a) (w 0x2c3418d87410ea2 0x27a406a80c70bca 0x244418c80c10e56 0x155622185dd0e7e)) (q (w 0x2c445af8b1d0201 0x1d1c36c8b51120a 0x17743a087510bca 0x3bc3a941018886) (w 0x211232fc7d701c2 0x1df45108b6185ca 0x1cfc488889510e6 0x1242ee874b0c5a))) (q (q (w 0x17743a5862d0262 0x1b5e36b848096c7 0x2d96096822d05b5 0xe8a5b3c4451109) (w 0x26643994b6980a6 0xad43994b6b8292 0x21dc4ab4b6d856e 0x22044ab4b6f8f0a)) (q (w 0x25c0984b718f36 0xadc15a875696e7 0x8040358b758596 0x1f7440c88d102d6) (w 0xadc15a871e96ef 0x5ac100806b0596 0x2de63f188d7103e 0x2d345bdc2b50595)))) (q (q (q (w 0x29e44804b4d8402 0x1e3c172884f0b96 0xf0c3914b7d964e 0x1a2c14645758aea) (w 0x2df25bfc07f0e47 0xa9c4f64b7d913e 0x1341458b569703 0x1a2c1468b569707)) (q (w 0x1a2e31c807f0c2a 0x1ac16582b70e99 0x2cb43db816b0402 0xb2a5c2c1af1666) (w 0x2e1e2e084d5165a 0x1ac15b82b50e99 0x284a5c4c16b0596 0x25fc482836d03b6))) (q (q (w 0x101c0b8846c9717 0x110c1b289bd141a 0x1ac0a4896088db 0x2e36598816b02ca) (w 0x2cc44b0806b02d5 0x1f2c15b82b51663 0x2e3e06080d10596 0x255a5c8c89f1579)) (q (w 0x186a5c9c75d0f9a 0x22725caca1b0992 0xf4426184d316aa 0x9040db489d87aa) (w 0x137c30d81b7841a 0x2e2c2dd85b707d2 0x241459384050816 0x73426481b6841b))))))))) (q (q (q (q (q (q (q (q (w 0x31c06a861b055a 0x6de4828b27041a 0x4c426f80970471 0x1382106c04d0816) (w 0x2c74263863f0802 0x17dc23d831b12fe 0x2d443a087510bca 0x110c2ee87470db2)) (q (w 0x21242c1884689bf 0x18dc11682dd10aa 0x5c44de812d1392 0x3f419482e502ea) (w 0x2cec140828506aa 0x244457981011692 0x1d2c316873f13c6 0x17942fb847b0636))) (q (q (w 0x1b645a887410ea2 0xf0422185dd0e8e 0xc0c2e583308b07 0xab426782430da6) (w 0x196430a86b3027e 0xf0434a863900fe 0xb9431b85548cb3 0xdc59087890746)) (q (w 0x1b343a5862d007a 0x1d1c36c8b510e92 0x1d442f285f70802 0x155622185dd0e82) (w 0x235a423c2851695 0x5ac034878b1506 0x2c9e196855e963b 0xad439d8b3b8b96)))) (q (q (q (w 0xb9439582cb056e 0x5ac0358b1d0402 0x172c2af4b1d82da 0xd5439587c90652) (w 0x1d7c3ec8a2905ca 0x201a3afc16d163a 0x205c172872b1676 0xf0448886590ebe)) (q (w 0xcf6308833c8cb3 0x2c765ab872b8472 0x196459dc04d0516 0x3541fe8555108e) (w 0x137c2c180c1018e 0x1a0439f82c10782 0x17dc18d83190e96 0x2d443a087510bca))) (q (q (w 0x110c2ee87470db2 0x171c2db84fe89bf 0xdc42c5822d080e 0xf74024859f0b4e) (w 0x27244de812d070e 0x64c03c817502e2 0x198436f87250d72 0x1b4431f8b490d82)) (q (w 0x278c58881010dfa 0x1d2c316873f1226 0x17dc23d831b120a 0x2d443a087510bca) (w 0x110c2ee87470db2 0x188c17289e88203 0x16e42d5835d0db6 0x20fa2c1cb3309c2))))) (q (q (q (q (w 0x18fe1728b0d0b96 0xb9459a465992ae 0x188c3af82ad102e 0x30439f89110db6) (w 0x168413a83028ebf 0x255c09f82850482 0x196c39f86950ebe 0x1b6c31182ad0c3e)) (q (w 0x2e0c3a386d916a2 0x155431f86db0c46 0x31c06a84010b06 0x24445a884df0202) (w 0x25fc3a586810e7e 0xc6c18c87470db2 0x1d442f285f708f6 0x40622185dd0e82))) (q (q (w 0xa9c26fc2e5109d 0x155617286370cca 0x131c27083fb06ca 0x110c2ee874112fe) (w 0x13fc2c4864693d3 0x83c2678243070e 0x137c31b8b0f12ea 0x1afc396804906e2)) (q (w 0x69c0988a0d0d8a 0xf041df890501fa 0x90e172844315e6 0x2c9a267c5cb109d) (w 0x16261e083bf054e 0x5c64de81711419 0x191e153810716a5 0xcac2af4a0d89be)))) (q (q (q (w 0xf041df82a70657 0x2d2e15389fc961f 0x133c506824309be 0x244c488874105ca) (w 0x17743a5862d0e7e 0xb9426742438886 0x2bc19889ba899f 0x184415783e90206)) (q (w 0xf040f286690d56 0x22e44d389b68663 0x23621e0c8c30f16 0xf0444688bb13de) (w 0xe9c26f821311ca 0xb041988b1712ea 0x82c11c8b570886 0x26404b84cf046e))) (q (q (w 0x23c026812d0262 0x90c198c07300e2 0x1a0439f8af313d2 0x1d04482874b0c5a) (w 0x110c2ee87490d9a 0xf0626384e08487 0x2dda355c2810de1 0x90c06084010782)) (q (w 0x110c2ee874112fe 0x172c23685548487 0x2c4457985ab0b5a 0xcaa236c443120a) (w 0x2e44195c2a700fa 0x110c5888a0d09be 0x11b4482873f1222 0x1d043a5862d1716)))))) (q (q (q (q (q (w 0x8e22aac4430bba 0x25c15783e91616 0x13450d81310c36 0x2e2c236855500ea) (w 0x25fc340873f1666 0x2c443a5862d15e6 0x110c2ee8741120a 0x27f42218b90855f)) (q (w 0x244450684df054e 0x24143a5862d0e7e 0x133c22185dd0e82 0x444169830288db) (w 0x4fc20389750b76 0x9140f28001162e 0x25c5ab8239046e 0x1924342866d0cb6))) (q (q (w 0xf0c30f812d0262 0x1cc038804d0dfa 0x2c44157846d00ea 0x1a0439f86950582) (w 0x1d04482874b0c5a 0x160a038c4430bba 0x2c9c4ab42af913e 0x2dda236c32b054e)) (q (w 0x31c06a8401055e 0x40412180710182 0x17dc18c831b08f6 0x25fc39f89110bca) (w 0x110c2ee87410ea2 0xdc4001824480e3 0x64c03c817102de 0x198434286b916ba)))) (q (q (q (w 0x102c37e83c30da2 0x80427940038886 0x203c44d889d0203 0xc35c868282df) (w 0xfa41af816f0da2 0x1014205831b0b76 0x17945798b110bea 0x1cfc48986950582)) (q (w 0x24143a5862d0d02 0x156422185dd0e82 0x15ac2b685650aba 0xb945b486368007) (w 0x90e2e485c70716 0x196433282851629 0x1d0430d875f055a 0x18fc50d874b0d02))) (q (q (w 0x79411a42ad8e7e 0xdc002c03b000a 0x1db459a884a855f 0x133e2d785cb05ca) (w 0xdc402980050559 0x1d2c34082c107fe 0x1b4435c83c30cda 0x35439f863f099e)) (q (w 0x1692002c0d1018e 0xc0c029827507ba 0x4441428241025e 0x11b432c8193027e) (w 0x1a54488875f0c36 0x1d1c36c874b0c5a 0x1b7c33086491436 0x133c30f865b0dfa))))) (q (q (q (q (w 0xabc2ee873f0c7e 0x144b584030b76 0xb041e1866d099e 0x1d04482874b0d02) (w 0x34431f80d5018e 0x1622185dd0e7e 0x2de2120c06f1675 0xa040348355134e)) (q (w 0x1f4458f880f02d6 0x17d412080050ef6 0x34406380d50c7e 0x15b42b580030182) (w 0xb042f2855d0aca 0x1b643a586810e7e 0xe22185dd0e8e 0x2b641fd86371511))) (q (q (w 0x2c4400381cd0c4e 0x13452840058886 0x142aa84df0c36 0x25fc39f8a1b05ca) (w 0x2c443a5862d15e6 0x17743a08b8b120a 0x15842f2889f0886 0x2af2002c0710ae2)) (q (w 0x244450d81b7141a 0x8345888af30e7e 0x16b43a586810c5a 0x17743a08905080a) (w 0x1f45c840078886 0x14106800700f6 0x24143a5862d0d02 0x158422185dd0e82)))) (q (q (q (w 0x2c82002c0710ae2 0x186c03780770326 0x1b04330824314f2 0x31c22186fd1436) (w 0x100444f863f01aa 0x1e2b885610bca 0x1be139826d0465 0x31c06a800716f9)) (q (w 0x17942b08571000a 0x24143a5862d0e7e 0x1c43a486cd12fe 0x110c2ee87410636) (w 0x1e2fa8070800b 0x3845a784d50e75 0x201c3e4820101de 0x1afc1b840779096))) (q (q (w 0x2c3c34581a700a6 0x1dc5a641b78b12 0x2dfa03bc84b100e 0x4b411a810704d2) (w 0x6dc0248b17004a 0xb9403b833115e6 0xd7c1e5816f0aea 0x102c18c85ad07d2)) (q (w 0x2bcc5888007080a 0x1cfc48989110bca 0x24143a5862d0d02 0x1c42ac87490d9a) (w 0x110c2ee87410636 0xc645bb4007800a 0xc6c00280070182 0xe13b80710006))))))) (q (q (q (q (q (q (w 0x229c25d84a31169 0x16218843d1152 0x1e07780e10e65 0xa145b2810701f9) (w 0x2d6c14c8a9a80e3 0x22d45b18b4900e2 0x22543be85e71152 0x1d2c316873f1222)) (q (w 0xc6c3e987470db2 0xb9442282a70b96 0x13643bf83191022 0x17743a0897f1666) (w 0x5940358b6a80ef 0x1f4c03b80c102d6 0x1de18c88110636 0x4b20b7c13f1375))) (q (q (w 0x162408381b78092 0x2d24098420d8c7a 0x83437d4243809a 0x90c1de88470902) (w 0xca4024855e841b 0xa0403883550262 0x169c1e386d680e3 0x1df4121820d00e2)) (q (w 0x1d2c316889510e6 0xc6c2fb87470db2 0xb9442285cb054e 0x24443a087510bca) (w 0x2db2106c5dd0e7e 0x3040b582cb00d6 0x1dc4558201041a 0xc6418d88110fa6)))) (q (q (q (w 0x83619489b680ef 0x4242af88a7116a 0x21cc098812b0092 0x2cba156c2a7112a) (w 0xab407e832b0422 0x2254439877d00e2 0x1c64548647054e 0x134c58281a91109)) (q (w 0x84c12088ad162e 0x8dc08180990416 0x134145812d0262 0x21cc160831b00e2) (w 0x18b4340873f1222 0x1b643a486cd0e96 0x8042ac85dd0e8e 0x21142e585651156))) (q (q (w 0x1c62b6881105ca 0xa0402980c31639 0x5ac13388850fa6 0x1ccc015801906f2) (w 0x170415b82b509e6 0x80403880c10596 0x15942b688ab1022 0x1d2c34080770ab2)) (q (w 0x21cc3be82c10bba 0x9dc00188af000a 0x165a287c08007 0x1c6140829916b5) (w 0x1d6c19483550f82 0x2be057813e80ef 0xad40e2823f0606 0x8045c38b89165a))))) (q (q (q (q (w 0x18e432d8b070f6e 0x1ebc3ac87ab0c7a 0x2aba09fc6950f3e 0x1f043d9859f0946) (w 0xa9c0bb810d0aa6 0xff4056816e8353 0x1d6431e813f0cb6 0x2d6c3e0413f8f5e)) (q (w 0x6a409f808f0516 0x1e9c03b8695054e 0x2ba09fc75b05ca 0x1a1c122830302ee) (w 0x82c09f86db0cba 0x1ed403b82d905ae 0x1ebc3d585f7170a 0x1a54153831b0f3e))) (q (q (w 0x1d1c36c897f120a 0x2d7c39f89111696 0x172c2eb87410ea2 0xc643d182e50f4e) (w 0x3045a740778bca 0x1edc1008b871712 0xc6c3cf80770aca 0x172c2eb8741120a)) (q (w 0xc643d182e50f4e 0x1ec400287b10f76 0x20aa001c2770006 0x1c44794005862e) (w 0x1b64417883b067e 0x1dac18c88050e8e 0x177418d83170f8e 0x20d42e982ff0886)))) (q (q (q (w 0x1413b8003062e 0x1e92002c00304ee 0x9dc0018005062e 0x8b40b982dc8007) (w 0xf7409689f70b4e 0x90c31e8171020e 0x211c5c681ed171e 0x216c42b87710786)) (q (w 0x1d2c316873f1222 0x1d445af87470db2 0x172c22185dd0e82 0x157430f40058dc6) (w 0xc9435286a7000a 0xb0442d885702a2 0x1d043a88b5f04aa 0x255a002c4430bba))) (q (q (w 0x134c0c6886511e2 0x1af41008b4f16ba 0x15942ae8a1b10c6 0x2d0420285f70b6e) (w 0x143e580d108fa 0x216c42b877116be 0x1d2c316873f1226 0x17743a08751120a)) (q (w 0xe2c1d240058886 0x20f4002886680e3 0x163d4885d05ca 0xb942518ac51079) (w 0x218425e886d0932 0x15b414485a707ae 0x1d1c36c873f13c6 0x2b9a03bc4430bba)))))) (q (q (q (q (q (w 0x1dc43340af898e 0x1ea442e80051012 0x186c0d78b30800b 0xc9454186a30282) (w 0x1dc43b9825500d2 0x1de3e582c110ae 0x169c4e583c51435 0x1dc40488670512)) (q (w 0x1f2c41e816b02ca 0x34406380d505ca 0x1014201886d0182 0x16cc2f785e30bda) (w 0x215c3b88277000a 0x24143a5868110b6 0x17743a386d90e82 0xc3d4885d0886))) (q (q (w 0x1de1f48406800b 0x21b209fc2991241 0xa64433886116b6 0xc7c404833b0502) (w 0x17743a386d90ee6 0x1441187a90886 0xe13b800310ba 0x16444838d116d)) (q (w 0x25d20a0c89916dd 0x113c51c416f8182 0x2ddc06089751176 0x231c3a089050636) (w 0x213c1af85cb0bb2 0x95410082e509e2 0x234446c84d3111a 0x5c418c881882e3)))) (q (q (q (w 0x1b40b541718886 0x14c428a817082ef 0x1eec29b85250a76 0x22bc13b80030a6e) (w 0x20d20b8c0030a6e 0x5c429b81a9862e 0x17120b8c00304ee 0x219a116c3f7056e)) (q (w 0xe001853702e2 0x5c641385431065 0x1cf211fc43714ed 0x1baa120c2b7056a) (w 0x38416542438cce 0x4541fa8992848b 0x9de1028708822b 0xab627085b70805))) (q (q (w 0x4b2157c3650a66 0x1782181c4071262 0x9f4112432b88a2 0x11b6287850b0663) (w 0x208a240c57315cd 0x138c0ec84cf85e6 0x15fc59b82d68aa7 0x15562e7821309fa)) (q (w 0x42421e8a2305b9 0xaa415586148aeb 0xa242b48a448b07 0x158c057458983aa) (w 0x1240668130815f 0x17b624189a28ac7 0x18de209802f06fd 0x1b2c34d463f8822))))) (q (q (q (q (w 0x84c4f685010cb3 0x19860be81188cbb 0xb12341c1d915ed 0x16e42db8687934a) (w 0x1b52341c1d90d06 0xaec4e1468b857a 0x7400f86868d4b 0x1a9e0ef82c48d0f)) (q (w 0x1b5630a86c1070d 0x43a371c44b1269 0xb5c30e81790c9a 0x123c2fe46f185b6) (w 0x1cee2e184128df7 0x217a3afc4d30a1d 0x23b23b6c8610656 0x244c2aa477b87de))) (q (q (w 0x258c43045559222 0x39407a89608eff 0x1a0e06b86829067 0x2bd442c484795ae) (w 0x242c28a8a1509c6 0x13844c28402910b 0x181413f858e915b 0x24c624f86091243)) (q (w 0x211e2998365108d 0x116c2f0498590c6 0x26ee1448ad2934b 0x256616d89590259) (w 0x23dc2698a3110c5 0x4b410586510a1e 0x17f2328c2a112b2 0x117c51349c3891a)))) (q (q (q (w 0x27f62b485a093d3 0x157a506c6230d7d 0x2bba50ac5bb0b5a 0x16dc27d4a3983b2) (w 0x29e607f842c94ef 0x107a544c3ed0821 0x2cc08c4a9b87ce 0x2abe2158427030e)) (q (w 0x2192562c1c70595 0x8dc43182130a7a 0x128c4304a47948e 0x217c1c8842d15af) (w 0x218c07f81090a7a 0x23dc32a8a31025a 0x35c3b9867b0cfe 0x2b660298441072a))) (q (q (w 0x25640eb81cb1465 0xa842e7821313ca 0x14f44c24aef80a6 0xa2c1428aef10ca) (w 0x11040298ad9148e 0x35c2f0885710b6 0x28c40ec8884930b 0x216450788630aca)) (q (w 0x1ea441180d7130a 0xbf4179883d0fd6 0x21ac2f082ed05f6 0x147c2ea48858efe) (w 0xe9a28fc5ab0b62 0x76411942438486 0xd9434149858a5a 0x13842d885f68d07)))))))) (q (q (q (q (q (q (q (w 0x15940ec89cc95b3 0x161e0378586939b 0x218a577c2fd0f51 0x11442164af5941e) (w 0x35430a4af78946 0x2c2e0968b07818e 0x2c3e2b081cd1201 0x2582588c5bb0845)) (q (w 0x182258ac2b5056e 0x10b41fa8119030a 0x13fa58bc4a3084e 0x1a7c36582db0b72) (w 0x2c762e786f90dea 0x16dc16d865909fd 0xe1458e84230b76 0x19662e781090876))) (q (q (w 0x221442e8ad71269 0x13dc3b9839110da 0x149c109865910be 0x2bbc176883d10b2) (w 0x149c32c885f15d6 0x20f4577821310b2 0x2bd2442c86705da 0xb6c34c897f139a)) (q (w 0x1dfc435885f0212 0x221410985cf15de 0x219c176883d0542 0x28c448589cc95af) (w 0x2bac22a886295d7 0x1dfc43580d715d7 0xbb441e888515de 0x21aa57acad710ce)))) (q (q (q (w 0x20f4442877f15d6 0x2bae56b886705da 0x104c3e5849110c1 0xfb457580c1019e) (w 0x2bbc56b8af510ba 0x14844334ad7899e 0x22164428aed15ae 0xbb441e82a1099d)) (q (w 0x1044078837e95af 0x21844a9c49112a6 0x211c42e83ed151e 0x1db42ef853d10c6) (w 0x2bbc3bf886b072a 0x208c42f888510ca 0x2b0c42c476d85e6 0x217c44288650eda))) (q (q (w 0x2bae0c381188edb 0x1784423846310b1 0x22144328aef10c2 0x2bb6115812c908f) (w 0x21641c780530ca1 0x211c431886115fa 0x21943b9843701ae 0x4242e8841b110a)) (q (w 0xbb441e8aef0eda 0x844107890e8ca3 0x21744d288608ee7 0x3f2328c4cf0ca2) (w 0x28c2423ca35019a 0x291c267490f9266 0x4bc0b98a2a899f 0x24ce084862d0d3e))))) (q (q (q (q (w 0x133a51ac6ff0935 0x24cc523ca2b14fe 0x1dc442d869f0d02 0x1454176883d15ae) (w 0x150c42c843b00a6 0x19444338aef0eda 0x168a57ac88510ca 0x182c358857f0132)) (q (w 0xb6c1948a7f0422 0x2c7608485d11456 0x145417684cf1079 0x150c42c805310ce) (w 0x2bbc44288650ca2 0xa2c1428846899f 0x2c7434d8629099e 0x154c2db84210932))) (q (q (w 0x215c42d812d025e 0x4242e88ad70ee2 0x10ec02982ed107a 0x2bbc3b6854310b2) (w 0x2ccc39a86f910da 0x219c2b28af50e2a 0x218c28a877f10d6 0x221443286510a7a)) (q (w 0x24443148a46899f 0x216c267864f0ca6 0x2b5c176883d0ee2 0x216402985150eda) (w 0x19444338aef0a86 0x292a267c88510ca 0x16dc210817502f6 0xbcc41181d909c6)))) (q (q (q (w 0x2bd437c8715099e 0x218c029843b0aca 0x150c29e886710b2 0x174408486510a2a) (w 0x22144328ad70eda 0xbb441e877f10d6 0xbec3f544cf95de 0x112c20944cf899e)) (q (w 0x250c280455387da 0x194e47d85da8ca3 0x16e427e4735947e 0x175a3b6c9ed0426) (w 0x297a3bfc5c70a4a 0x169a423c46b1242 0x17f2432c093012a 0x248611f888588f2))) (q (q (w 0xc7c523c2ef1045 0x27bc198899e9497 0x654046499f89a6 0x7642734ad78346) (w 0x2bd60e7861a95df 0x9a6136826909f9 0x2c762c683410c0d 0x21aa590c8fb09c5)) (q (w 0x1ae41b74b278642 0x26542ed4b2d8c22 0x2c9a59ac2331663 0x131c5ca4b2792c6) (w 0x2c9e59388609677 0x16bc2dc8b210bb5 0x2d262db84e0968b 0x3141624407880e)))))) (q (q (q (q (q (w 0x17da152c1d9054a 0x2bb416d4b4d946e 0xfdc05a847695db 0x1c0c0208906816b) (w 0x1f8a1fbc0170e62 0x1ec25a9c86d0636 0x8225aac0d9019e 0x1a0a5adc00d002a)) (q (w 0x8fa341c4410a66 0x10dc45b4b5d88fa 0x138a5b1c7b51152 0x2d962b284c50a2e) (w 0x20124a5c94b0825 0x20725b4c3170632 0x2dae5b488390626 0x18225b6c37f0829))) (q (q (w 0x90c2014b6f8652 0xe3e022838e8487 0x13c20e7c1cf0ab5 0x246e26185b71236) (w 0x17da5bbc5590b3d 0x15043af4b798aca 0x10bc1d684288ebf 0x2df6110875e875b)) (q (w 0x278c4898a770845 0x84c293865894ef 0x2e0e1ba841496ff 0x4ba030c0a300c1) (w 0x16f255fc3a5157e 0xb6a5c2ca2b0d3e 0x2a5e15080d7152e 0xe42434c4cf10d1)))) (q (q (q (w 0x1141c94391808a 0x2c561598b148727 0x1a58ccb191031 0xf4320400781e6) (w 0x272621a89c88c83 0x2c2122c2b70489 0x14fc4cf40b18556 0x2e1e2e585d6933f)) (q (w 0x2e4a525c3191495 0x22945b84b898fa2 0x2cb61ab8b2c96e3 0x29da4e6c5211399) (w 0x36c3434a778b9a 0x19762e7865c8d0f 0x1db22bac5d10ae9 0xd6c50a476d8b9e))) (q (q (w 0x1dce01d8772942b 0x2a72477c5d111dd 0xf545954a9d8056 0x10c02285109657) (w 0x2c606380b0971b 0x5a24b5c5c912d5 0x2bc427f4b8f8296 0x13142e782131462)) (q (w 0x3408c4af18a36 0x24d4557818716da 0x14cc551418787da 0x135c0f38a5a926b) (w 0x114c25d4a5b8576 0x194c5734aa38946 0x2c741124653898a 0x144428584d71316))))) (q (q (q (q (w 0x75c0e5861a9317 0x18f432681109723 0x2e4e125825e8223 0x2d324c1c9051305) (w 0x4ba5cac9050ea2 0x7c41654b97809a 0x263e4c7874a9733 0x2e6e1b2843f080d)) (q (w 0xdec53a4b9d8a5e 0x926124825e973f 0xc3a5d0c72f0b41 0xce41854ba3866a) (w 0x138c2d58a60974b 0x2e9e29b870f1292 0x14dc4f8899515a5 0x17745ca87409753))) (q (q (w 0x2eb60638ac69757 0x10125c5c0d51715 0x73c1624baf81ae 0xb120e7c0d70d4e) (w 0x1a45414bb1968a 0x26844d94bb382ce 0x159427349b38296 0x2344299888c976b)) (q (w 0x14b429c888a976f 0x145c3fd488b976e 0x23623fdc7f90ffa 0x234246cc51b0a5a) (w 0x1fec46c88cf0a42 0x7b60f689268ff7 0x233e009800f1365 0xe4a4d9c2a11455)))) (q (q (q (w 0x296a1d5c3ab0a1a 0x16ac16b4a5b843a 0x4242114bb78b72 0x25fc51c4bb987ce) (w 0x2ef621b8bb89777 0xb5616e85af05a9 0x14b40ed836d1769 0x2efe0bc812a85bb)) (q (w 0xb6a5e0c3ed1165 0x28fa5e1c2ab0206 0xb6a388c5190e22 0x23f42ed4bc5815a) (w 0x2f1e0ec823491fb 0x10fc1b286a10bb5 0x2f2610982d48d43 0x18ce02a86330c41))) (q (q (w 0x8145e5c3f1002d 0x7645d84bcd83e2 0x2f3e3b982da9763 0x2f46077806b02d1) (w 0x19b6004866d03c1 0x188a5e9c2950675 0x1b125eac0c501a6 0x2542d24bd78c46)) (q (w 0x223c4f788d297b3 0x238a5edc8db117a 0x14b45734b199632 0x14b42714bdd8ad2) (w 0x2f86015837c97bf 0xb125eec5ab17b9 0x1a0c444492f925e 0x159448682c497c7))))))) (q (q (q (q (q (w 0x16ac2d781d90a5a 0x2f9622488ec921b 0x104c060835f1311 0x26262d585af0822) (w 0x24bc2d68441175d 0x104a497c5af01ae 0x21a25f3c411005e 0x12144664be9862a)) (q (w 0x2fb619c8a5e97d7 0xc54242848d0fad 0x174c5f58bed10d2 0x121c4664beb8bfa) (w 0xc3c1258ad702ce 0x1a2c38f806b0296 0x23ac3ce83210fc6 0x174445f4bed8d4a))) (q (q (w 0x17443ea4bef90a6 0x2b5c5d94bf18f92 0x1dbc2e887309767 0xc845f88bb30016) (w 0xc3412582bd17de 0x12a452f84ab061e 0x1a945f6860908e6 0x2a8418285c49767)) (q (w 0x24bc46b81c709a6 0x122c24388b517c6 0x52c1f9816708f2 0x237c4608ac31126) (w 0x173c2e887e300d2 0x1e7442a8321011a 0xd441a7880311d6 0x2ecc19c8337066a)))) (q (q (q (w 0x2432182c2ed17d6 0x213c425884501ae 0x12a430443358fd2 0x24be4758bef066f) (w 0x82429e832b07c1 0x1a41298ac304be 0x17143418bc087c3 0x2ece0f781bd11aa)) (q (w 0x2ecc12f81c313fd 0xf840544bb389ae 0xf860348ac300ce 0x11be0b1846f02d5) (w 0xb045d983e11372 0x2b0c44888010242 0x1a43cc8b1d15ae 0x1e64497834f134e))) (q (q (w 0x173c46e88eb17de 0xc5c18a87e110a6 0x2fac2e9830510d2 0xc7c475430585da) (w 0x26dc46543e1903e 0x2fbc18988690672 0x23761f085d3103a 0x2b2a497c2bb149d)) (q (w 0x21a440383390ba2 0xf8446e8317063e 0x174c5f582ed060a 0xfb45f2430585f6) (w 0x26e6575842691bb 0x10aa575c2bd0ea5 0x2ba20c3c3ed030e 0xfbc31f4bb38652))))) (q (q (q (q (w 0x2f0617688488c7f 0xfb45f2c4a9084d 0x241e254890697d7 0x2fb626981f709e1) (w 0x1f4a5f7c179025d 0x22ca5f8c8a90926 0x23925f9c8d50d06 0x243645a80d7121a)) (q (w 0x10aa5fac683102d 0x1fda5fbc041008a 0x17725f1c8c317c6 0xc144644bf98a6e) (w 0x14ec29b888c97f7 0x2ffe2e488ba97fb 0x30063f785350ff9 0x206c246831d0fbd))) (q (q (w 0xcda601c5fd12de 0x172445b8849067e 0x2fee4668bfb0b96 0x300e1828c0311cd) (w 0xc74602c96f103d 0x301e47589af0fc6 0x1cdc604c33f15d1 0x214c4e988be9817)) (q (w 0x11dc05d814e93a7 0x134c24283f313fe 0xcfc1a18339109a 0x26bc60584a3136e) (w 0x17244e985cb0b8e 0xc543f0484d8b96 0x300c4268c06981b 0xfb42238988909b)))) (q (q (w 0x265c2714989891e 0x1a443158909175e 0x35c22182c50d26 0x14c44608989116a) (w 0x23ac46b85c903b2 0x16b42d585af11d2 0x16be5fd884d060a 0xc142e88c0910a1)) (w 0x1313 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4462655055601273933253487398690857),(2,1040454672580264008),(3,815240603533221972),(4,14942159955973048942596),(42,9740205143287027277828),(43,9740205152083120300036),(45,995364245246484533),(47,206718655995932),(48,941344691298836612),(49,900803498022609028),(50,900812294115631236),(51,900812294652502148),(55,10920972448372451778596),(56,6653437518339196809129379519602696),(59,12544182333623511449619),(63,14942214005766452543494),(87,13134563722822712401961),(88,15237393441090730926099),(90,122060555853971),(92,117659959255191),(95,7859155233203050152083),(126,23575750731575332442341382),(128,8707894651363544965293),(135,10256777031044749778962),(136,1744480360882367976155257424183302),(138,8523368657784315240595),(140,819742003801809042),(141,963870386017198226),(142,963870386419859607),(143,963870386419851410),(159,1062944630822379665),(160,8264618768366909505552),(166,842262201163104388),(174,6899906537417474179206),(176,13872496543862459400265),(183,12544457072993265950788),(184,9187527986383426224180),(187,66497266479428222669947012),(191,10805829785),(192,12819325040),(193,1026943871618064489),(195,564565947841451923709623713944),(196,67102393593621030745907350),(200,402911604041399708471092697861372992782342),(203,95668317397126),(204,1013405584475758726),(206,8117346601489669456017),(211,15089787958356128956422),(212,98964436025403),(219,84628054184642345204613125),(223,774690062797316140),(231,31060344261868003356240127268333234845855137341446),(241,1393944955633994611036657415230009262867529732),(246,7859128224800969089181),(259,1026915284316102803),(262,140202833797183),(268,10847144907794660253730),(269,10847144912193109418018),(274,819750800968704162),(278,15168086163),(287,12544200349122673451028),(288,1116992225403764856),(289,2109598406346506581414622848909320),(290,99516809453715),(292,6494042138999314997388),(308,108203214755541699262816303),(315,69217681669002059599462444),(316,6899884012822066233478),(338,11363649242107258019859),(342,7221379650771543236788617971671108),(343,7221379650771432515789579843346473),(362,1396149973036613654),(366,107599010140682712871411717),(385,217903139613466025860607934472),(386,136897184047129),(392,995398333395681412),(405,136904768757975),(408,1076460377775333538),(410,4624914331221561319386302367834137),(411,17114521790),(413,3570132465858263824716232372428853),(414,2028404384168011847711556643110916),(418,102816619552941),(419,990894733097410708),(439,11953868503918762827780),(440,11953940561512800755716),(441,11953940565911115702276),(448,574473094970082794893887996036),(451,179226167279687),(452,179227241021511),(453,179227241136199),(455,14362935495),(456,15436677319),(457,15436792007),(469,71939425159276985325248678),(470,8597182655677521797270),(480,13134568228071808999492),(481,1824016128436437058),(494,1513254010118275088),(496,139654889570357),(507,999888187517075542),(515,7221379650771543236786418746949652),(554,136904567349449),(555,123157785583669),(566,70126220951332925597876386),(567,87971467526284),(576,107599010100150317097525289),(586,9335025397028340605076),(587,8412471985915394564120),(589,23488880670),(594,122060287959238),(598,9408843898517953052806),(599,1008916275814670421),(615,16711630906),(616,14905446649199623692322),(621,8301940138067320078360),(623,12147621942),(630,8707908163813708046537),(655,316950433453518819314602049624),(681,1121517267924459668),(682,1022615545308111231649531183145),(683,128452869835063674763231274),(685,31058169933765299258074272600744289513469753999364),(687,421969742677092898114105378711087295365124),(689,84628054184646193965113349),(695,11437512784544772055062),(698,36573843357957120254591001),(705,14499438109751106387972),(707,906261573400120474135760805924),(708,4169428086949006385193),(709,1648378493627318318),(712,1144041314314805449),(727,9371504501222745120793),(734,15938536383717355175986),(756,89464347821974261319671843),(758,1148541614534860960),(764,139104060448981),(767,16980344941),(768,139103590645933),(776,14351864145614343290884),(777,12550856861),(778,14499438098204019703812),(779,89464347790447414392070149),(780,139646634795129),(781,14647012050793696116740),(782,14794586003383372529668),(783,1806001729926955074),(784,14610172612439680614406),(785,15089733908562725355524),(786,963853891261898837),(787,299612925305010673274476331028),(788,3481897),(789,3514709),(790,3547417),(791,193140408490553001469529890820),(793,1582206226354241226135316910358532),(794,3350793),(795,68916889258320926755848389),(796,14462598659850004201478),(797,126033542186047456325828627),(798,14794640053176776130566),(799,1026941675816788168),(800,3763523139640452431888),(801,126034132481866612198375459),(802,14647192232167689969698),(803,11437512782895235981337),(805,3252503),(808,113945612425733335698423846),(809,2454463748535957987331105765040169),(810,3514649),(811,104465887019143),(812,31435871731112846156939289),(814,272378244514438206082985115689),(815,1008905833206161436),(816,819743653069250706),(818,15385134061506068627506),(819,3481929),(821,3252517),(822,1338767792904755849467804898082820),(823,3186983),(825,3252519),(827,3350823),(830,257507548283359593711190442004),(832,3547433),(833,3726625148993387438105),(835,26599504347338682325344261),(837,104466155282579),(839,846786653651262990050518294553),(842,3383611),(843,140203706007647),(847,3547447),(848,299617156803705807899793629220),(850,104466155413667),(851,11363649242107861958661),(852,3350845),(853,10737934385),(856,23576378033472625478598662),(858,89070240825411),(859,770025001708277362223801901076),(861,3219781),(862,3252549),(865,3252551),(869,3481959),(870,3514697),(872,1751958534398509122),(873,15237560108916392214578),(874,212947450041573385342862540804),(875,32039965692530637859733532),(876,3481969),(877,1837526927318548546),(881,1121518367436087494),(884,104466155389085),(886,140200283340960),(888,3456776133339972999802994985281808532812906500),(891,3514711),(893,16980386005),(894,1769972932907991106),(897,109412279795844),(898,89070240825423),(899,900808995714924616),(900,774708206148550700),(902,125352446599209),(903,3449189),(904,38690090871218107872747556),(907,13872496543861586862121),(909,756693807639068712),(911,139648849559684),(912,1026909785281298532),(913,14905473641656705450000),(916,729668911339962396),(917,27038940065495941533316295137257773418283620417540),(920,963859390498111574),(921,954852191243370580),(922,299617156803705809000379121700),(923,117659958976631),(924,810737003167514676),(925,990910679572963476),(926,1116981777828708472),(929,12617996332616766644249),(930,104466155454621),(934,729666712316706840),(935,1134996176338190460),(936,3416445),(937,123156175143044),(939,89070240825456),(943,1040457421292904614),(950,886458763938104537795170590761),(953,1582191373794258791636246970105860),(957,1031445275444158665),(959,1693423836756500521),(1005,8449410519962276364451),(1021,126459139391593),(1049,7859150744447635071034),(1059,17114644701),(1062,8449622163852840312857),(1074,111225898279994892218408969),(1076,12483231802),(1090,2072669),(1093,125357748199465),(1102,13208900205893397577807),(1110,2190757759251544686370865824809028),(1127,102815948365981),(1132,126450884452393),(1134,1031445275377049801),(1142,8449599696438547857609),(1143,846844682090604492249562013718),(1144,108203030288100962167349295),(1145,123707810250909),(1146,89464348038150891455676424),(1147,3416373),(1148,1697887299645505556),(1149,3088741),(1150,1715937986401337432),(1151,93696104843582412627001375),(1152,262466865186185459019685085188),(1153,99517749035029),(1154,3416405),(1155,140202162569366),(1156,3481957),(1157,2924853),(1158,628937617637634757306953834521),(1159,2048741264040418498981349084528648),(1160,3383607),(1161,3383655),(1162,15168061587),(1163,3088695),(1164,8707700969090300878988),(1165,841869352860943665953132683284),(1166,1391678813230661720),(1167,123706736386182),(1168,12544925428662680100884),(1169,14020520861914041892972),(1170,886458763938104537794700689430),(1171,959366238378950813),(1172,56221544649715656311455884),(1173,70126147164364328548991108),(1174,990910679572750483),(1175,127007687401635),(1176,17114644705),(1177,1072082673599152034199323746312),(1178,89464237222574612355031048),(1179,3547445),(1180,963880281621602393),(1181,886400735498763035597200613417),(1182,15168348338),(1183,1031423831544316038),(1184,100065961246871),(1185,3088743),(1186,1071983720276500646),(1187,124259109585043),(1188,3449209),(1189,544758907139085341769740632196),(1190,972895731307823254),(1191,16980287645),(1192,2072789),(1193,68917073725761663851364509),(1194,9298190461722250543268),(1195,262466865186185465617560240134),(1196,2393542227302386202213211216969736),(1197,125908175700131),(1198,1044961020786139300),(1199,136904701681880),(1200,837758600931737658),(1201,2072801),(1202,954858789118541908),(1203,13872528070710259490919),(1204,8412530542063915925548),(1205,4722911469007931088964),(1206,13909241395078958186516),(1207,16980418733),(1208,16980475997),(1209,102762421305910970848714772),(1210,12544330953511867547668),(1211,8302007694811517321352),(1212,120960776315028),(1213,17114579131),(1214,140200283357338),(1215,3416421),(1216,97318121750662),(1217,1032535083446714748774889324564),(1218,89464680070535919931039782),(1219,105015910989958),(1220,77077322575763161250963481),(1221,9408911461862038093992),(1222,1387138925356941332),(1223,1697886199932551188),(1224,8560320698775009566884),(1225,8523368657784919367830),(1226,3088681),(1228,99517413482644),(1229,38690090808138572675448852),(1230,1062977070912282820),(1231,69823915659915026832359586),(1232,102816350781572),(1233,1148541614803320992),(1234,136904768757973),(1235,140200551514246),(1236,117108458356764),(1237,9150404814660045217944),(1238,684618070249906200),(1239,16980385949),(1240,68010047053911997807755400),(1241,11437373172956055117849),(1242,9408852908468806017184),(1243,140202833797310),(1244,534855084482612888824553070738),(1245,89464679944430731848351769),(1246,38690090668519285766406164),(1247,8523395679382683590806),(1248,959382182505381981),(1249,2072733),(1250,108203214782563847118823462),(1251,13872528070708245897257),(1252,12618117933655130808342),(1253,540417582215828345356596821566431277760518),(1254,107599010140683813456879657),(1255,1040457422299799716),(1256,17114579127),(1257,9408974508401349017654),(1258,7969952822025031721093),(1259,8560320698775009304709),(1260,123709555400902),(1261,702632468759388188),(1262,1134992876662366236),(1263,120960574849172),(1264,131403183644834),(1265,3383639),(1266,89464311009554755215458312),(1267,89464311135655545251635236),(1268,136904701550793),(1269,1144031956787470359),(1270,11437445230550093021225),(1271,1040457422434017446),(1272,13872528070709319639065),(1273,8560320698774203957381),(1274,3088665),(1275,316949223900419794599369949204),(1276,11437512784544503603238),(1277,886400735277397600362400505897),(1278,911162558709727164258098479149),(1279,15168364722),(1280,13872496543862593617993),(1281,1693419987257696329),(1282,102761941677051505598177305),(1283,8707903660214080315556),(1284,139653412757623),(1285,84628054328766330044620820),(1286,11990680904179520684036),(1287,136904567357641),(1288,12544673229832528240660),(1289,7221379649562506678158901750562836),(1290,6287752498754880331020211216056324),(1291,2924841),(1292,1031423832416952468),(1293,1783483731790102594),(1294,139650191532151),(1295,4464580490782332067860),(1296,1900504002602017413889458467353974282080275796031608766468),(1297,1400686012485402712),(1298,200569863221943473470368251910),(1299,136904701575369),(1300,97318390186118),(1301,11437373172956055093273),(1302,1031448570488528965),(1303,4237604409793566483198761924724491536090963988),(1304,11363649243207575085076),(1305,1582191373794443236556237485244420),(1306,26307452958),(1307,12544339963460102823956),(1308,13134568225872584024105),(1309,31133492661725849324666884),(1310,1008923978503233625),(1311,13134626775416653520932),(1312,7969952814327443783828),(1313,11437512780696078565398),(1314,32644797613767974040444964),(1315,102265923256372),(1316,102816485245076),(1317,102265923805229),(1318,2072787),(1319,127007687327907),(1320,84628054247692739853574152),(1321,3088753),(1322,84628054391824420939399176),(1323,113643749955255696165109847),(1324,8117409653533988520083),(1325,1040434329870999715),(1326,837765198806908986),(1327,17114570942),(1328,13872514559911377379369),(1329,125352715067437),(1330,103367511405016791560798230),(1331,3088727),(1332,11437512784544503603222),(1333,900812293511520361),(1334,8412471988114417819676),(1335,11437445230550093045801),(1336,121510532145350),(1337,68912682878179236649353232),(1338,990909029164671124),(1339,1022571721747150195846537592854),(1340,999917878962077719),(1341,1400689860977541208),(1342,8523395679932774949014),(1343,279798025256529416402686427142),(1344,1008889887535603797),(1345,9408618688298941022342),(1346,14020592919508079820892),(1347,6899866003371560403078),(1348,990910679707459780),(1349,139650460000309),(1350,6899879515820582477958),(1351,102265051390005),(1352,774704906203734060),(1353,1144024266716422233),(1354,140202833797307),(1355,292179540974397115527594188822),(1356,64683508779089959310008409),(1357,103367511432038939215175750),(1358,9298118388183951843461),(1359,67701543152012896275398660),(1360,6494033130150792765585),(1361,9408852908468738457753),(1362,75264155698213596261810308),(1363,89464347821972611783745544),(1364,27038940035551093305113510616247447296829231792132),(1365,911162558709718157057434427433),(1366,93998336303003415255498774),(1367,65289927305006456155340949),(1368,102762089264516543759417349),(1369,1582191373794258791633498526580740),(1370,846844688030451579284428832793),(1371,1022632173608975578320104472601),(1372,124830999106547954676547609),(1373,84628054184646193696636945),(1374,3791507817615213391808791284992709226062315536),(1375,2109588500407897883215809248149512),(1376,9297974263098257735804),(1377,136904701567177),(1378,99517748903973),(1379,12544200349672429223955),(1380,911200944945379585827231563824),(1381,1148522370127544364),(1382,846828062902737954519361355801),(1383,89464347758918368374235141),(1384,3122224120148755144278218918196238449356472324),(1385,89464679944432381115793433),(1386,234989918842981036822025427380446757787547169712209938),(1387,95668317429894),(1388,7708197101385844351988185783042116),(1389,13208332683067693391913),(1390,252563344724350988826827685894),(1391,107598235323386772274618404),(1392,128457186454244464937205808),(1393,954852741670437013),(1394,2810137),(1395,107598382910851810972770345),(1396,17114603710),(1397,1008909132882002052),(1398,421996660355358394052522362193109764456468),(1399,107598382910851808959569961),(1400,31133566412661804620914708),(1401,1261056275853246471),(1402,982954919004746136508650536964),(1403,9408960997608574730390),(1404,13134590746069945851940),(1405,7822230220408129495172),(1406,136904567431369),(1407,138555176222774),(1408,138546787582006),(1409,8707908163811694518445),(1410,1062976521022021796),(1411,118780098020886115820675078),(1412,7971868421699069449157900547670052),(1413,65304004585526153747135320181203599366),(1414,15237830327094399754299),(1415,170159296240628312797428577792247944232964),(1416,103367511405016790554009622),(1417,12544182333624451440660),(1418,99517815881786),(1419,77077323008161509486805144),(1420,1067421288924741676),(1421,12544182333624384331796),(1422,17114652847),(1423,13577380161131920351280),(1424,13909331477518141374500),(1425,108203214755541697383677987),(1426,89464347903035205851840537),(1427,102258474131485),(1428,1008905833407086636),(1429,18777596976114776542098490935151214596),(1430,207996898847158477818741964804),(1431,10920940892388331929605),(1432,1337635617702215768),(1433,13134568226422339739683),(1434,299617156656059768576068075556),(1435,17114710079),(1436,819754096349077556),(1437,250093811727716662957159006212),(1438,12751994929),(1439,9408852908468738793632),(1440,84628054184644544429195281),(1441,89464347776934416151093256),(1442,36573991008492346287743012),(1443,1513254009849815056),(1444,13134568226422340083780),(1445,11437512782895236112425),(1446,7708157487304587219812791068827668),(1447,6896586310089920551600577051271188),(1448,13577380161132188991567),(1449,139650460254333),(1450,954846687443263509),(1451,10920940892388331905032),(1452,89464348029139843910148101),(1453,1026919682362613907),(1454,102763306745121806009704468),(1455,114852675792889672456904781),(1456,116560379936822),(1457,1008923978503487577),(1458,13134644792563942072356),(1459,7822320273704750841881),(1460,98967590248507),(1461,138550546104379),(1462,68916741670855888258367620),(1463,17114579007),(1464,9371423412789482602512),(1465,84628054220671142089334792),(1466,815241702440730736),(1467,111229919737759704493654096),(1468,114852675792889672457035868),(1469,99516809502868),(1470,1040457421293019305),(1471,3800421132487614603289),(1472,11437445230550361497641),(1473,8449581680390569533588),(1474,2474746155116667824822939088732185),(1475,1693423836756508727),(1476,47152018017013026699575312),(1477,1032473428561955796012945842181),(1478,130857454854279),(1479,990894732896010380),(1480,119988322805682997972582406),(1481,6899875013320668119180),(1482,1032480683002407275170045272084),(1483,84628054184646193696653329),(1484,1031423832416870548),(1485,7221379654700699738004498948890644),(1486,881516071130456509336536031252),(1487,8449599694786998206597),(1488,126941933934986171270365232),(1489,102816082641050),(1490,140200283357354),(1491,1042383296474774180602782752804),(1492,316949224232393642728898199577),(1493,2596457950851226167821371431362580),(1494,12544200349672429264915),(1496,6247281772059056059876542721105940),(1497,17114603583),(1498,107599010140684363212816420),(1499,1396170314471628838),(1500,846786653429897556466059370521),(1501,15385071002865149321257),(1502,103367511400512091415044121),(1503,84628054283725385901482004),(1504,16711942198),(1505,11437512780695071825939),(1506,93696104699460626340290579),(1507,89464348029142592689324040),(1508,11437445230550092947478),(1509,959382729979379844),(1510,8449568168490229342342),(1511,3456776132010745004018079223040450416768843780),(1512,8117382639083049926789),(1513,3509275333526994530402191425577013),(1514,123615100264523036400721926),(1515,12064467880474358890500),(1516,911162558709727164254541455369),(1517,74959525675627517491986504),(1518,13134617770966043172905),(1519,107598567396306946577735716),(1520,116561655931021),(1521,68917036760191174992896025),(1522,1148536666665402566),(1523,990910679573217413),(1524,102262634881053),(1525,1148536666665427142),(1526,8560329707622390669481),(1527,84628054283725385901481992),(1528,1139532215987372060),(1529,623990696393527666154492207129),(1530,564552644860652118851946094617),(1531,118761685926023),(1532,13872528070709923741737),(1533,123153288699929),(1534,109959283810345),(1535,117655865319536),(1536,900812292571865128),(1538,139654957146156),(1541,1148541614399889527),(1542,1134992876326314037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113c46d838d162d 0x1a0c428888f0b9e 0x1bec4db88b1067e 0x239c4698989117a) (w 0x262642683050242 0x21041ef844f097d 0x1dbc341891f011a 0xd0c1a0884b108a)) (q (w 0x128c37d89b7067e 0x172c4e985cb1816 0x21342d789890b92 0xae454545af97f6) (w 0x134c50e83ed0b8a 0x23a42e488c11412 0x1864001484d860a 0x16c50e81210c26))) (q (q (w 0x23a42d7884d116a 0x1f8c5fd81a5060a 0x17b2309c5af0642 0x2fdc4db8341123e) (w 0xc5c434484d888e 0x2ba44cbc3391313 0x2fec30985af13a7 0x21141f6884c9517)) (q (w 0x2136574833f0e6e 0x28a44094b178b96 0xae418f83550cae 0x129c30781a50006) (w 0x182439b8bff0faa 0xfe42e48121136e 0x184c5458b170642 0x213a32bc5af17f6)))) (q (q (q (w 0x1dbc48f80030c1e 0x195c19f83390682 0x16bc0908b1707f2 0x2a2c2e58bfb0c26) (w 0x195c02d884c8caf 0x172c5fd86130b5e 0xf5c55f46139516 0x14c25d84b70316)) (q (w 0xe3407f88931526 0x12744ec84290706 0x282409083ed088e 0x23a42e488c10a62) (w 0x24342d74657860a 0x195a426c61311ae 0x2fec46b884d0906 0x2fec57486578c26))) (q (q (w 0x223c34188b0909b 0x22f44da8b3f088e 0x1e54428891f0ba2 0xcd2486c30511a6) (w 0x128c48f84bb088e 0x24342e587370ede 0x16bc426833f0682 0xcd65fd86570c26)) (q (w 0x2ba419f84831089 0xcd44e985cb00b6 0xcd65fd85af0cae 0x1fa419f8ae917f5) (w 0xcd43ff88030b96 0xfd42e24335860a 0xd2415c82e28b5f 0x184e1e4839c85c7))))) (q (q (q (q (w 0x2172038c6c500e1 0x217a32bc8b3062e 0x243645f884d862e 0x2d9a48fca1d11d1) (w 0x12444da49d38886 0x2142504c447034a 0x2a2e45e85d105d2 0x21a440d82950dd9)) (q (w 0x1f7a55fc317063e 0xce443489af062a 0x1f7a58bc8e9136e 0x239c55f8321034a) (w 0x23a419a8a8b162e 0x2872182cbfb060a 0x2a2e182833505d2 0x1f2255fc2e90e6d))) (q (q (w 0xce441e89af062a 0x2c5e25189d1136e 0x1f2419c829511e5 0xc7c190883d100e) (w 0x274458b8853062e 0x172c19a8abf0946 0xc165fd8a8b060a 0x1ed219ac9c30f3d)) (q (w 0x14cc56f48f3860a 0x17343dc4a8b8b56 0x15fc34b4abf8f66 0x15dc27946978652) (w 0x114c1f9842895bf 0x122431f4b178946 0x1e9c2e887b2967f 0xcae19587b496cf)))) (q (q (q (w 0x1ee63d385cf0f71 0x16340cc84851545 0x66625187950c0a 0xc14551c2fd0f81) (w 0xbf41958b66975f 0x2fde182853d05da 0x2d9e18282ed16cd 0x133a195c3050655)) (q (w 0x1e7c3038339062a 0xbb40c3894f0a0e 0xcd22efc5df060a 0x1c5449b8a3116aa) (w 0xcac2ef87b11516 0x1edc5d78ac30f5a 0xbec24b87a116ce 0xc1417687a717ee))) (q (q (w 0xce44db87b48657 0xcac3df8317099e 0xbf45b38305175e 0xcfc4db88f28657) (w 0xcac55187b9157e 0x1832195c2fd060a 0xcac47443358952 0x22f40cc88c8892f)) (q (w 0x1ef20ccc8510ba2 0x664195830505d6 0xcac18287bd092e 0x2ba419588c88333) (w 0x23a44cb832b11d2 0x666195819911ce 0x236c2e782eb10a1 0xc1419587bd0332)))))) (q (q (q (q (q (w 0xcae1bd89d48333 0x1f0424bc2eb1439 0x2122267c199060a 0x6642e588f305d6) (w 0x26dc17587b28bbf 0x133c2e48305067e 0x12ea3dcc5df0332 0x128c22981ab090a)) (q (w 0xc143dc87370f4e 0x133c2ef81990b96 0x16c2f68844890b 0x214c22981ab136a) (w 0x172c18287370f4e 0x121426785df0332 0x12a425241998f72 0x12162568608860b))) (q (q (w 0x1cca252c48d02c9 0x12b607480dd01ce 0xe401e8a650f01 0x177e1e88adc899f) (w 0x1ee601c803d0849 0x1d4a46dc3850f9d 0x1762479c20503e2 0x27564e4899794ce)) (q (w 0x1d4a533ca670849 0x1d4a545c0e701ba 0x12020f4c1e903f2 0x1d1a0fcc4c50a36) (w 0x2afe1d18aa38cce 0x1392237c06b08dd 0x42c3b94add86da 0x2a925aac2d705b2)))) (q (q (q (w 0x11b4287800f0372 0x6e41984aa589a6 0x12920dcc50f0a16 0xf1420143318296) (w 0x142e5eb8388894b 0xdfa552c53d1549 0xec16a4b678056 0x2cbc02a4baf8072)) (q (w 0x7c4102873c97af 0x2b760ed8adc97ef 0x29e24e2c2131389 0x149428089250706) (w 0xe3c5524a798426 0x245615e891497f7 0x43a563c0cb158d 0x5ba5ffc3e707d2))) (q (q (w 0xa3c5c9416f86be 0x1de06580769807 0x862603c0db0d4d 0x18dc54442198362) (w 0x79c10e823c8c6f 0x2994360838883cf 0x302e0e38a489813 0xdd44e78bcd0829)) (q (w 0xf241e684e6979b 0x284650884f4879b 0x260a35dc6bb06e1 0xfa4369498391ee) (w 0x30460248130981f 0xe2a31ac6350dc9 0x304e1cf83a70a46 0x4b260ac5830abd))))) (q (q (q (q (w 0x8e2572ca6515ca 0x304260bc0530a76 0xe40884c1181aa 0xf9c21a84048223) (w 0xd641ae84fa9833 0x7c410287569837 0x2d265a48408983b 0x289602680531449)) (q (w 0x138260fc053046d 0x2922610c35706ba 0x11444af4c2383fe 0x10cc4b94c2597f6) (w 0x23dc48281ce92e7 0x11ec2b885f6984f 0x30ae22185d89853 0x232616c58305b1))) (q (q (w 0x8da08bc041022e 0xad40f64c2f8a6e 0x2c6626c8b1883db 0x27e2618c19914c1) (w 0x66453449f98332 0x2fb62a08bec94d3 0xe3a2efc03d0bbd 0x66454b43ab8756)) (q (w 0x1c462e38710952f 0xa4e2c51b1389 0xd7459d4003844e 0x146e28d86529677) (w 0x2e1201bc0371449 0x17445aa46538ba2 0x27162e789c4944b 0x146a5aac565174d)))) (q (q (q (w 0x14bc350451b8b8e 0xde1e780368d43 0x2d2253cc5cf14f1 0x8fa2b3c36b0ace) (w 0xb4550423f88f2 0xc1e0a3830701f6 0x1cb2550c57109c1 0x3943a646778cee)) (q (w 0xc400b472d81ea 0x2e1621d88b69693 0x5a5d3c44b030d 0x1ca2619cbe701c6) (w 0x2f9c4a54c3581ea 0x2c465888a2a97cf 0x30de07180f10ea5 0x104a61cc0f102d5))) (q (q (w 0x278c5884c339866 0x13ea588c1091222 0x2dfc4624c3b8996 0x30f644488b71092) (w 0x222261fc2bb0b89 0x3943a94b85970a 0x39439e4c4181ea 0x250423b4c4381ea)) (q (w 0x2f9a622c42f1283 0xb52623c5bf09ae 0x85451944f989f2 0x85e16b82d9042e) (w 0x3126008800b0e99 0x312e35082c3080d 0x31361b2843f0a5e 0x2cec2728b0f09c1))))))) (q (q (q (q (q (q (w 0x27562e489d489cb 0x1822587c4750b89 0x1e044ab4c4f88e6 0x814165478190ea) (w 0x172c2ec487581de 0x17244cb8a9a98a3 0xf4454d8896932f 0x1e0644b878098a7)) (q (w 0x314a5dfc173177d 0x7541194c5587a6 0x9ec2c74c578a5a 0x297e52f85fc84f7) (w 0x2e6a62cc9630fad 0x2e6e29785db11f6 0x182262dc4431191 0x174458844ab8956))) (q (q (w 0xfcc2548c449623 0x2c00983f687e7 0xeb41c843f78022 0x3445ae43ad885e) (w 0x250e4a185da96bb 0x27122c7c4f70b1d 0x11e45ca4c458afe 0x317e2d88bde98bb)) (q (w 0x101a630c5591729 0x35c482897f184e 0x5a404e8164880f 0x176c48b8a2a813b) (w 0x245e0a5816282d3 0x309e07780e10e3d 0x26d20efc1df15e9 0x159445549b5888e)))) (q (q (q (w 0x1ac54e803295eb 0x1ac2458b8e8067 0x259e2e38966971f 0x2fba631c6e107b9) (w 0x76411c4bef82e6 0x7c4102870298cb 0x3945244703939e 0x315e1448c5698cf)) (q (w 0x272420f810b0a15 0x2a22634c43507ce 0x2f742eb4c6b888e 0x1c3e296870f1292) (w 0x279a5eec44b071d 0x117c50745938b26 0x14a430785d688bf 0x586222816098db))) (q (q (w 0x2e8a637c5291769 0x30ea5d1cad70496 0x116c6124c3b8b02 0x2f2a612c95f05da) (w 0x273c47689d703d6 0xad45f34bcb89a6 0x181a638c3ed0b8a 0x1b82639c30b04f6)) (q (w 0x15842fb4c758d7a 0xa144ab4c778bc6 0x2cdc5e44c798516 0x29dc34b8424966f) (w 0x1a5e08489e31622 0x16f62de869f05b5 0x2ac253bc527183d 0x191c5e74ab181aa))))) (q (q (q (q (w 0x24745184b11854e 0x1b0248ec5cb0a62 0x177c1c4804d1616 0x83c109821102f6) (w 0x18b448882db1456 0x278c21187430e96 0x177e08483e70e7e 0x134c4af840d0b89)) (q (w 0x27e4083832e9617 0x307e2f286d2979f 0x16f626282130b79 0x8da63dc1d10465) (w 0x1460288c7d8516 0x1f1a10cc22b0431 0x3032115c8390636 0xc3a115c22b151e))) (q (q (w 0x6f45a44c0d88e6 0x2cc33041bd96b6 0x8ac43440b38266 0x4ce37d8ae90672) (w 0x1986518890b1399 0x116409981a50bd9 0x17b621e85da8267 0xb6c16b8179021d)) (q (w 0xa14145863c821f 0xe1433a82188c7b 0x74048862f00fe 0x4ac5df827115da) (w 0xb6c53282c5025a 0x278c49b862d1366 0x66437386ef1222 0x18be08480d70542)))) (q (q (q (w 0x19d625789931189 0x109c4ec84a91199 0x27662698a069217 0x265a503c51f09c5) (w 0x84c0884997886a 0xe1434b41118c82 0x142a34bc5c70a46 0x416210841f020a)) (q (w 0x142e2b2852b09c1 0x59a554caa71551 0x1ac61c4c7f9746 0x23403489289873) (w 0x24c446249299452 0x11f460c48c591be 0x41c0c6812a91bf 0x2e5e0c78b969903))) (q (q (w 0x2e9209ec13d0161 0xa2430b4c838566 0x2aae2b68aaa990b 0x104a3edc20b0fb5) (w 0x98a226c3ed089a 0x2b5c5d1824b02b6 0x321e245816484c7 0x1a8a242c9a70909)) (q (w 0x7dc56f41df83be 0x300e0fa8c0295bf 0xbfc19982b90615 0x322e04883a49913) (w 0xc3c18681c313c1 0x70e303860908e6 0x1c5a33bc6770b15 0x28243ce49e1887e)))))) (q (q (q (q (q (w 0x28264888a2b0f06 0x10452e82e30f39 0x22404380810086 0x111c3a940438ede) (w 0x2c0208011129a 0x1e42171c0450026 0xb943b74c8d8c1e 0x1dac18b80428edf)) (q (w 0x1e2a647c7990ede 0xc543944c918d06 0x32564a68a989927 0x1dac64989c3191d) (w 0x4c00580110ede 0x2c3a940438086 0x1bec3b7c0130022 0x10b4251879c991f))) (q (q (w 0x1ccc21a87830f0e 0x1040088c8f0f0f 0x10c402280130016 0x1040088786991f) (w 0x10c402280130016 0x325e29b87908f0f 0x4e425683210e51 0x2c02080110356)) (q (w 0x1e64218803f0026 0x1dac3c383f9191e 0x1040088c9505e2 0x10c402280130016) (w 0x2c00887530f0e 0x1a8c19244ad8026 0x1a9e06986a68f0f 0x1e2a47ac05311e9)))) (q (q (q (w 0x954300832703be 0xd63cc8775006a 0x77e59a80930469 0x1e62193c2f10ed5) (w 0x24145ae8405110a 0x172c61580d10e82 0x1dd61f384ad0086 0x1dd63ba82f10eb5)) (q (w 0x22162568c510085 0x30ae1778c970ec5 0x1dba3c3c61b0f0d 0x443ba8729090e) (w 0x1e2a628c0130016 0x15b42b287091606 0x4c00580110ab2 0x231419484f89607))) (q (q (w 0x167c2bf8b8d0c16 0x12f41eb83af1606 0x2c008871f0976 0x1e4408489110026) (w 0x278c3a184990eee 0x11a41d983950086 0x26bc3cc84bb097a 0x108c24c8c2b18a2)) (q (w 0xc9c62481090e86 0x1b643ba8729034a 0x221439f874713c6 0x174c009800b0022) (w 0x1dbc25680430b96 0xf9c20d83f90582 0xebe4b1876e864f 0xfc020845312ed))))) (q (q (q (q (w 0x1c7c25183f68767 0x1e0c009800b0022 0x2592193c3270ede 0x224043832705c6) (w 0x313c4be42e38102 0x297458a8339064f 0x2c04480870102 0x31245d98a2a87ef)) (q (w 0x2444009876f05e2 0x10c15388850e7e 0x1e741fb82e30f06 0xfc02089b085c7) (w 0xc5c4d7879887ef 0x4c005801112c2 0x324c171876b0ede 0x4c005801112c2))) (q (q (w 0x1e6227cc2e30ed6 0x2ed42ac896b12e2 0x241462681d906ca 0x1dac2ec874112fe) (w 0x10c2e584ad05c6 0x1e7602d83468eeb 0xb8c3b5896f0f32 0x1e443ba878b09f2)) (q (w 0x69417c876314d6 0x1ddc3ad83b30f06 0xece0a8876f09b6 0xc7c3cc849302ed) (w 0x20400583b30ece 0x1dbc0d282e30ed6 0x1b4058803482ef 0x124c0b2816b0276)))) (q (q (q (w 0x10c040800b0f32 0x1cfc3ce81a502a2 0x1dbc0d284f90602 0x24dc0bb80d7131a) (w 0xb8c3b585d90e96 0xd602185cb095a 0x121c38f81371345 0x3ec3b781a50026)) (q (w 0xd41fc80110016 0x3a41fb403585c6 0x26ac1aa40b188ba 0x3124504832901f7) (w 0x1e6418f87090162 0x69401a8965135e 0x204009800b0022 0x174c1668089010e))) (q (q (w 0x176439f82a10ede 0x172c25682e30ed6 0x258c3cc40358086 0x4401a87290642) (w 0x1dac3b780130016 0x32343cc403585c6 0x4ee159897c8163 0xd601a83af0161)) (q (w 0x1e54022804115ed 0xce430340b1806a 0x2dfc552878c82ef 0x10c1668045044e) (w 0x32441ca80350f2a 0xbec17987630ed6 0x2c39980350f2a 0x152a171c0130022)))))))) (q (q (q (q (q (q (q (w 0x13dc1c843af89ee 0xe4e27b83928723 0x23121d9c4d31189 0x141446243f78a06) (w 0x12b628788c48927 0x2312269c50d1189 0x144c46244db8a22 0x140e29f88c489f3)) (q (w 0x2312282c5431189 0x1504462450d8a8a 0x144629e88c48a1f 0x2312283c5071189) (w 0x135c46242218442 0x144e2c688c489af 0x2312284c5091189 0x874462438d871a))) (q (q (w 0x87e10f88c4843b 0x2312111c2231189 0x264c462453d92be 0x15064f788c48a7f) (w 0x23122a1c9cf1189 0x16444624545949e 0x163656188c48a97 0x23122c8cb051189)) (q (w 0x4544624005800a 0x11b623688c4822b 0x23123adc9e91189 0x13dc4234763933e) (w 0x1dae58e88c48ecf 0x23123afc75f1189 0x26fc462476f94b6 0x1dde4c588c48eeb)))) (q (q (q (w 0x23623c1c4f70ff5 0x24bc462478b89ee 0x1e4653e88c48f1b 0x23123cccbed1189) (w 0x2514462479d933a 0x211e55288c48ff7 0x2312442cbfb1189 0x79c46241b98372)) (q (w 0x23665e688c483cf 0x2312497cb7d1189 0x311c4624945944e 0x258627b8c3c92bf) (w 0x23121d6c4f70759 0x13dc63947038e06 0x262e58588c492d7 0x23124c9c9d91189))) (q (q (w 0x2f2c462499d984a 0x9ee27b827a918b 0x1e5227bc4f71261 0x84c2824795806a) (w 0x7644b28381152e 0x1ce409987210212 0x2c41798afd0e62 0x2240438081008a)) (q (w 0x1d3438d8043006a 0x2c3ca803f05fa 0x4438f80130022 0x1ca201ac00b0026) (w 0x30406784190922 0x1cc4084843b121e 0x1ce43418965174e 0x114390837f05e6))))) (q (q (q (q (w 0xb3404480870102 0xd438380530086 0x1e5417e874d0e36 0xfe00980110016) (w 0x2dfc398849d0859 0xd4383803f133a 0x1d3438d8043008a 0x2c3ca804105fa)) (q (w 0x1e5201ac0130022 0x1d3201ac03505f6 0x119c398870705c6 0xd4228845b08c6) (w 0x1e54009800b0022 0x4400580130ea6 0x10aa008c0170017 0x112421340139372))) (q (q (w 0xd657a88ae802f 0x2d040298aa90259 0x2c8a01fc6810c5a 0x110c2ed4041870e) (w 0x1162478c6a8087 0x2061d9851109e1 0x2802043c1d50d41 0x2ba446340898872)) (q (w 0x11cc4be40b18672 0x15ec51480328267 0x3c41bd8031004e 0x2c04640338016) (w 0xb8e0058986811b 0x9e20aec00b02b9 0x2c4d342798016 0xe060058a8286ff)))) (q (q (q (w 0x2a1a19dc00b0675 0x2c546442b8016 0xc4600583108893 0x28a2233c00b1341) (w 0x2c0a6457b8016 0x1c1e0058ad6829b 0x2602390c00b1295 0x2c0cb47318016)) (q (w 0x1d3600588d8832f 0x257a3cac00b17cd 0x2c61948d98016 0x252e0058bd29263) (w 0x6f24afc00b1691 0x2c63841bd8016 0x26060058ba292cb 0x231249fc00b127d))) (q (q (w 0x2c63f48c58016 0x24a60058928930f 0x1212131c00b04c5 0x2c4433400b8016) (w 0xe345de88ba890b 0x1340d3499f8706 0x18a43628269178e 0x1a3434883871226)) (q (w 0x2bc433e8109020e 0x66406b8a97131a 0x9a610984c50542 0x2f1c13580930c65) (w 0xb6c537817913ce 0x24e10982a10332 0x18ce03b80db1675 0x70a4d0c3d71555)))))) (q (q (q (q (q (w 0x26ec44449a38672 0x254446549a7918e 0x26c64b788149357 0x1e2c13449b98626) (w 0x24823c5c58d04d3 0x2f0406b89218c5e 0x1e1444c88b716c6 0x232c4d587b51152)) (q (w 0x11543c588c2937f 0x269c3c28899072a 0x7444c686910c52 0x2f8a22ac0d70fee) (w 0x20544b787670b1a 0x2f042fe82fb08aa 0x233445487b5137e 0x17f222ac8cb1356))) (q (q (w 0xbf422a478b8ece 0x269e15d8aea88ab 0xcc24dfc28918f5 0x30406c87d7033e) (w 0xcc61758849131a 0x5940ce81450701 0x3643eb819f091a 0xc4c16288150182)) (q (w 0x24dc19888610546 0x6761bf8608828b 0x67e4f385951389 0x1e442df860309f1) (w 0x29a410580ff0cea 0x10c40cc832905ae 0x1419b82a1095e 0x28f42eb871d033e)))) (q (q (q (w 0x1a44314868d1222 0x10d43eb80d9131a 0x6643a585db087e 0x1629b88a9028a) (w 0x26fc10582130a81 0x14461896f102a 0x3644c686910c52 0x28f442489c30fae)) (q (w 0x5143a585db095e 0x22a40cc85370f6a 0x1ed446588cd05d6 0x230a002c4551192) (w 0x5160ec81d11362 0x1646388cb000a 0x1ed400282f90fed 0xcdc49088b6800b))) (q (q (w 0x110c06b87851132 0x143402e81e68547 0x71c10b88891252 0x101c4c68c0706ca) (w 0x1d2c3a08911126e 0x230c29480430e7e 0xc544dc88150fae 0x1e1443b88990626)) (q (w 0xa8422180d70332 0xce4430808f0e62 0xca41a1837f0682 0xba442488cd0546) (w 0x1445488cb118e 0xc320f3c4551192 0x5f41aa42a385c6 0x1d1208cc119030a))))) (q (q (q (q (w 0xc7443087d70666 0x230c2bb88150626 0x260a198c5591762 0x232a203c74112e2) (w 0x5160f387f7028a 0xb14203829f0661 0x10c3a58937028a 0x66446588c70a6e)) (q (w 0x14454844301ae 0x79c3fb84551192 0x51447c80428663 0x22a406b81990a6e) (w 0x1fdc22a88c9000a 0x231c198884903ce 0x5164e188ca800b 0x28ca002c9ab0009))) (q (q (w 0x79e098812d031e 0xcc61bf84ab0119 0x14203c2ef105d 0x12ae4b685da88ab) (w 0x1802257c53b13e1 0x17f446545778912 0x23e6178882e8ceb 0x297c4664921800a)) (q (w 0x101450a83291196 0x1f5c0688b411253 0x2a0433a84791132 0x1d2c316873f1222) (w 0x172c0218741120a 0x1441782e51092 0x1ed429b89ab1152 0x6422a87f71242)))) (q (q (q (w 0x25b633a88cb091a 0x1d4c4cc848d01f1 0x232c002882f12da 0x205449086751356) (w 0x1dcc63c8b34891b 0x25fc5a08c8115f2 0x10c3a587410c5a 0x189c1b5836d0b96)) (q (w 0x2122313c53701a2 0x1f5c313896d85ca 0x22640e38b29028a 0x14417878510ee) (w 0x1ed44d588a91502 0x2ac22a87f71242 0x9bc2ab4971891a 0x157c54f8b2b1202))) (q (q (w 0x2e2c2b381cd0ab6 0x1e1443b88990c4e 0x25fc39f89110e8e 0x1d2c3168c811682) (w 0x10142db85bb146e 0x172c0218741120a 0x25bc46145578a6e 0x21243eb80c10aae)) (q (w 0x25c417282450596 0x205424680ab056e 0x11e44658005105e 0x26ac4548a810cea) (w 0x11543fb89210f6a 0x2d0430b8928891b 0x24443168681120a 0x10c39f874b0e82))))))) (q (q (q (q (q (q (w 0xb9406888490b96 0x123414481450fae 0x11e449087b51502 0x20bc44c85370cea) (w 0x22a422a87f7000a 0x20ba0a2c8c71356 0x514464800505e6 0x51625486e2800b)) (q (w 0x115638180e50e99 0x123615a82b70ea5 0x20522abc57f1741 0x50c4c3455b8646) (w 0x966224857b04b2 0x197c5458c37060d 0x233c0d1816b130e 0xc1e3eb82e300d2))) (q (q (w 0x159e002831f1029 0x23e2313c31910c1 0xa9c60f46758ace 0x15262a489f28dc7) (w 0x175a313c2b30c4d 0x156c00247039292 0x232e2b384068ab7 0x160c0818aed0321)) (q (w 0x1b8436f89cb182a 0x64630b809907ba 0x1cc03c81031655 0x2c6c0c88ad10256) (w 0xb9416588490182 0x1cfc48881af0f0a 0x185c3a089050c5a 0x1684555874b0d02)))) (q (q (q (w 0x15b453087470db2 0x316c29b82890c1e 0x205446489271152 0x1f5c43b8899000a) (w 0x159c41782f3056a 0x1c9203cc6750f6a 0x25b20c8c58b1612 0x232c3fb80790b96)) (q (w 0x20bc17988c90ab6 0x1e61ca88c70ace 0xc644308ba51199 0x1440a80790376) (w 0x1e62b3882f056a 0x21240608a331379 0x226443b82e50596 0x9cc5d481d3038e))) (q (q (w 0x14c3a58681046e 0xf6c144856d0b42 0x12bc3a386d91556 0x14d430786750f6a) (w 0x159c41782f31192 0xad40d78005102a 0x1fda257c567105e 0x1e444484af05de)) (q (w 0x1e62b3882f118e 0x189c2b382cb105d 0x159c41788150cbe 0x141918079000a) (w 0x2c842ea44af902a 0x60c2adc5a90b62 0x1a2c47981e91186 0xbcc46488cd0672))))) (q (q (q (q (w 0x2bc0c84183838e 0x1684340897f00de 0x1774397874b0e82 0x21dc144870f0a36) (w 0x1ed462d81c71132 0x15b430784af0cea 0x231c2948005102a 0x159c41782f31192)) (q (w 0x1344e58c628323 0x8e45af8aab1092 0x1d4436c82e50156 0x1d043a388f30d02) (w 0x17745d488c30e96 0x1fdc29b82890322 0x21843eb818305de 0x1e1462d83190646))) (q (q (w 0x15b433a87b510ee 0x2324463860f102a 0x142b3882f05e6 0x4720c1c4af038e) (w 0x2a7c2a080bf02da 0x31040558207028e 0x222403c81831152 0x82c2f486171752)) (q (w 0x13411982130422 0x175c3a586810472 0x1430788490b96 0x232425781c70a6e) (w 0xa242b3882f05e6 0x19d43da8815118e 0x31d41ee40798fee 0x218205fc3c506de)))) (q (q (q (w 0x23cc05580791622 0x2acc05f8c6f1186 0x8cc11c8aab009a 0x1a044bf86d90c2e) (w 0x1d2c3a087471222 0x21242e585d70e7e 0x60c44c887705ca 0x20541448ba90a6e)) (q (w 0x1ed43fb84af038e 0xbcc464860f0cea 0x231c0028567105e 0x205400283230fae) (w 0x1e62b3882f05de 0x272c11b804d0c41 0xae41a4896a8307 0x27413c81648323))) (q (q (w 0x269c3a981470916 0x92204ec079119e 0x20ba0afc70702be 0x1417781e9862e) (w 0x9260a38c86840f 0x1d4c13cc48b1871 0xcec4548c370492 0x183c03c88cf052a)) (q (w 0x1d4a15cc005118e 0x26040a3815b1806 0x51e03c88cf0e0e 0x20bc15c82fb1191) (w 0x81c430814705de 0x51c19087d6828f 0x1f5a0a3c407000a 0xa3c046415b8636)))))) (q (q (q (q (q (w 0xb8c3a24207852e 0x1392147c07900d2 0x62c51080c70802 0x2ccc2fb84790006) (w 0x14dc180856505ba 0xa5e2f2860f16be 0x28ba0afc35302bd 0x197c0af800308f2)) (q (w 0xc040a387f70182 0xc6c54087d70bca 0xbcc464860f1152 0xae603c8005118e) (w 0x1c1a171c46f00f1 0x286424682e30ed6 0x230c59483b30572 0x1e143da8a81052e))) (q (q (w 0x1e412a889910ee 0x1d2c316873f1222 0xc6c3eb897f120a 0x172c2eb87410ea2) (w 0x1fdc29b82e51092 0x232430788a9028e 0xbc400288c705e6 0xff455d8140852f)) (q (w 0x28ec27e86d30b02 0x62c16d8c110206 0x84c1538b4b0c8e 0x21243da8a810006) (w 0x22643c282e505e2 0x24442e385370602 0x1d2c316873f1226 0x1d043a885e516be)))) (q (q (q (w 0x183c0a387f70efe 0x11e417988c9118e 0x50215cc0051152 0x5060a387f7009a) (w 0x15740a08c79046d 0x17dc1098b4b0c8e 0xbc415c88490f6a 0x1a043a88b5f05ca)) (q (w 0x1cfc3a587411222 0x14dc14b85c70efe 0x1e1417988c90c1e 0x51c3fb889910ee) (w 0x142f288c71152 0x506466800503d2 0x99c03589a7051d 0x974374429780f2))) (q (q (w 0x97603c814110c2 0x245a12bc2570891 0xb412b806b04c6 0x1a2c3a9825d00f2) (w 0x233403c83390d4a 0x2e4a016c14110c2 0x95e0ca87070af6 0x1bb212ec44904bd)) (q (w 0xb412e825704b6 0x1a94345875300d6 0x218403c88cd0672 0x2ae445b425b8282) (w 0x2914518858d0d1a 0x230c5f1856503b2 0x16c27987b51192 0xa7c0608a8b005e))))) (q (q (q (q (w 0x25f40b1882f0b82 0x96442481430276 0xa5c0ae808d0502 0x974125825b027e) (w 0x1d4c035802d04ae 0x22a40a387f70d16 0xce435288c7000a 0x50443088cd00f2)) (q (w 0x1f5c190882e805b 0x4ea016c005005a 0x233419c802d189e 0x272016c14110c2) (w 0xbe016807904f2 0x303209fc3830959 0x506303860904f6 0x95c017415d8672))) (q (q (w 0x30dc04e806b0406 0xbe0168079119e 0xc843eb848b0059 0x2e3c04e4163800a) (w 0x1e401688cf186e 0x92c53a830a813b 0x65438382630066 0x922019c2591872)) (q (w 0x8243a9828f04ae 0x9641838033134e 0x233c61b802f02c6 0xc8418b87d710c2) (w 0x1e400285e70582 0x2ed2017c02d028e 0x10c41af85dd11f6 0x71c5948721082e)))) (q (q (q (w 0x5463383f101ca 0x1e412a8005001a 0xbcc4648537005a 0x51c3fb802f105e) (w 0x93464188cc8067 0xbc41780790ea6 0x3d461140338066 0x17dc4bf8c5e82c7)) (q (w 0x159453087550e82 0x71c59485cb16aa 0x9541728a491092 0xbcc46481470fee) (w 0x58c0198479000a 0x1e4016802f105e 0x310412683108413 0x1e40b180330412))) (q (q (w 0xce017882f005a 0x20bc01680f302b5 0x140198861005e 0x13cc23c8a8482b7) (w 0x58e2e0837b14ea 0x29d461c83531539 0x17dc18d84790fae 0x12340b188c30aca)) (q (w 0x21842f285e70596 0x29843a087510066 0x56c17288490b96 0xbcc464802d00f2) (w 0x1fdc002802f105e 0x27042fb4209828e 0x1d4c2b2835f07e2 0x71c0ff8b29176a))))))))) (q (q (q (q (q (q (q (q (w 0x1d044bf87510412 0x266442485cb14c2 0x21842f2815b05ca 0xbcc46485370066) (w 0x954002802f105e 0xb40a387f700f2 0x232417981e8805f 0xce002802f0c1e)) (q (w 0x1f5a099ca750265 0x182409983210916 0xb401988610672 0x2324179882f119a) (w 0x4ce002802f0c1e 0x6f40dd8ba508ad 0x20bc466813312be 0x232417984d916b6))) (q (q (w 0x51c002802f0c1e 0xe3c4b0846c8267 0x13a42f082ed0896 0x117c3da87f709d6) (w 0x183c46482fd028e 0x7bc002802f005a 0xbb40dc415b80f2 0x25820ddc3b30a22)) (q (w 0xe3c0dd81bd85da 0xfc40ad84150896 0x117c10181ef0ea6 0x1fdc03c81331186) (w 0x232417e87b5028e 0x14017802d0c1e 0x51c0de87f680f3 0x183c46482fd0f6a)))) (q (q (q (w 0x154a099c005005e 0xe44099844b14e2 0xb430788c908be 0x12b20adc005005e) (w 0x17141c7846d0382 0x14f4176840d0896 0x56c1d985110102 0x183c464814708be)) (q (w 0x1e4002802f005a 0xcc04e886080f3 0x42448780cf0fae 0xbcc41780791186) (w 0x51c3fb888900a6 0x1ed43ad8b85116e 0xb430788c905fa 0x23245e08005005e))) (q (q (w 0xce002802f0c1e 0x141c4ff8177057d 0x61c006800f0926 0xfb42f082ed16da) (w 0xbcc3ad80330896 0xb430788c905fa 0x1e4002802f119a 0x21840c88848801b)) (q (w 0x244c3408317033e 0x344e6870b0e2a 0x1fdc03c88c303b2 0xbcc41788cd028e) (w 0x14017860f1192 0x183c17688c8801b 0x29fa019c005005e 0x28cc0948173062e))))) (q (q (q (q (w 0x84414583690abe 0x2f1c5698aef1666 0x244432a86291212 0x28c434686930d22) (w 0x21dc3c2856503b2 0x3406081991132 0x20bc01988490542 0x2224029853905e6)) (q (w 0xbf43da81470fee 0x14017860f1192 0x2041c781ba80f3 0x230c29e840f0896) (w 0xb40a3875b00f2 0x14017860f1192 0xfb45574079801a 0xbf41c881330896))) (q (q (w 0xbc016860f1192 0x1e4019800d000a 0x117c33088c2813b 0xcc4248079013a) (w 0xbcc417800d0182 0x14017860f1192 0x231c01681470fee 0x233c1f78930800b)) (q (w 0x1d6c5ee85e0801b 0xf441ea84fa805b 0xce2228a00805f 0x1f4203cc48f1369) (w 0xc7c18e88a3135e 0x1427b88a4813b 0x107c2db802e8253 0x12017c9e31226)))) (q (q (q (w 0x118c002413392c6 0x24dc518889a828f 0x2a6c00286f915fa 0x35c2c68897086e) (w 0xf440cc875b112a 0xbec3f8812907a6 0x56e42182fd0f5e 0x14cc0c3ca0d06e5)) (q (w 0x35c06280d3041e 0x4b416d839f074a 0x1bd4316869f0cce 0x10ec08484250df2) (w 0xf4c1e883cf0332 0xa8443883bb0ef2 0x56c44180531086 0xbf43d782fb0fe2))) (q (q (w 0x12545da88a2833f 0x33c20a87d106be 0x24dc4bf8a310182 0xbf43d786cf0d92) (w 0x145444f83ed1086 0x14f444d81d90bc2 0x4a40cf88970896 0x228a0ddc2fb0fe2)) (q (w 0x254c02287d10642 0x6ec1d0800506be 0xfb42f0853d0a2a 0x4a41e883cf0896) (w 0x1fc40ad888300a6 0x225c17e87af05f6 0x12022c2ed033e 0x2254341889b133a)))))) (q (q (q (q (q (w 0xbb40ad8883008a 0x1fc417e87af0252 0x2694002404585f6 0xe9455185da82b7) (w 0x67e29d844500a6 0x44c21484a31149 0x83453441bb87da 0x2294251842901fe)) (q (w 0x22541f681bb1086 0x10e421f8005112e 0x24443a487170862 0x67c3d786c70d9a) (w 0xf3c1e880451142 0x6ac03c41bb8332 0x225c44f860f1146 0x6f62eb88a500f3))) (q (q (w 0x2c7c14081ab06a9 0x1e45348329113e 0x10a407f81131086 0x244444b83ed0946) (w 0x6f43a386d90e7e 0x1e60cc80451142 0x10fc0028895114a 0x1ebc29d84310872)) (q (w 0xf4402288a1033e 0x25da0dec199079e 0x1d2c49b82c50182 0x11445081990bb6) (w 0x7640e5818683d3 0x16ec1f580ff03d2 0x117403c841f084a 0xf441fc88a5000a)))) (q (q (q (w 0x21c41dd877907a6 0x6642ed873f13c6 0x210a03cc0451142 0x2c5c07f811314d2) (w 0x1445289b70652 0x278c03c889518aa 0x11c025873f1222 0x6f41d285db073a)) (q (w 0x14ec0cf87af0376 0x22841e883cf0332 0x7dc4c94047808a 0x44e2fc88a280f3) (w 0x15b408941878aca 0x61c44d8079101e 0x10e454a889680f3 0x252418b85d510b6))) (q (q (w 0x183c5a888a50e5e 0x66403c85f91146 0x1402387f10252 0x114450889f0a6a) (w 0x44e381872e80f3 0x227c29a819916a2 0x228a0c3c0451142 0x15640c3860f0df6)) (q (w 0x228444f800500f2 0x2744074079808a 0x1402387f115be 0xd9444d83b306be) (w 0x10c3a486cd073a 0xf4444f85350332 0x114450843f079e 0x2760948079112a))))) (q (q (q (q (w 0xc5c4528a9510b5 0x278c629809d1146 0xf4c0cc80430e7e 0x10fc44f8535000a) (w 0x1144508079112a 0x1e417c87ae80f3 0x12b2023c0470fe2 0x294c2cf4079871a)) (q (w 0x22c041842a813b 0x6ee22c8004830f 0x120d2c1a50009 0x114400241bd88b6) (w 0x80e247800483d3 0x12104c45d0009 0x124400241a18342 0x9262518004841b))) (q (q (w 0x1212bc49f0009 0x129c002425b8942 0x98e258800484bb 0x1213cc3df0009) (w 0x1194002428f896a 0xae62278004852f 0x1215fc4530009 0x12cc00242e3888e)) (q (w 0x6ae0d58004860f 0x121a4c4830009 0x12740024353890e 0x66e0cd800486df) (w 0x120d6c1ad0009 0x12dc002439f8982 0xf1625d80048743 0x121efc4bd0009)))) (q (q (q (w 0x12fc00244078972 0x10361018bf0800b 0x142115c3010455 0x173404440518a72) (w 0x10ae28788c48113 0x442223c52711e9 0x10ec34b411187a2 0x112e2e785bc8893)) (q (w 0x31a210bc5cf042d 0x6ac1cf444f8ba2 0xf444cb4451852e 0x9243c0445387a6) (w 0xf4c1e8802e88af 0x9fc2c7402f8b9a 0xf1405283a088b3 0x23422dc349014b))) (q (q (w 0x1824302818504fe 0x229417183ed0852 0x9fe1a48410830b 0x117630781130b3d) (w 0x228430781990bad 0x117e09988a3008a 0x118e28183b309d9 0x1d42ac856514e6)) (q (w 0xefc1dd807d00f6 0x220c09481331146 0x27422f4465808e 0x228430783d5079e) (w 0x27609988a3008a 0x1fc453983490855 0x119404e85370a52 0x4a445088830376))))))) (q (q (q (q (q (q (w 0x1ec03a8045008e 0x2761df83bb00fa 0x7ec10280ed00c1 0x150c3a683b7076a) (w 0x1860dd845506ea 0xbde3f882f71141 0x18444185390a6a 0xed628a809d1052)) (q (w 0xed428e852105ed 0x220a17bc09d1052 0x14ac28b88a10eb6 0xbde17b889b0a52) (w 0x2741dac2f31051 0x2e2222ac89f076f 0x172422e445f8646 0x61444b83d5079e))) (q (q (w 0x228c44f856505ee 0x115445044658266 0x119644d846508ab 0xdfc0d680a10009) (w 0x984133827b0c16 0x15b4140880f0402 0xf3c2cf8b1f0ab2 0x227c09988a307aa)) (q (w 0xbdc04e88290226 0x228430788970b92 0x227c0c28465076e 0x182089c1331146) (w 0xd7c13f40618a06 0x1b3420f839d07ca 0x175439f874913c6 0x44c03088830872)))) (q (q (q (w 0x20a41e983d1079e 0x225c2e482f7013a 0x11941db88a10c1e 0x4cc451889f030a) (w 0x24bc3f84113914a 0xe9408480531086 0x278c01786cd084a 0x220c1c7873f0e92)) (q (w 0x8240dd85d50f5e 0x172430781130862 0xbdc23283b71142 0xf3c44f8185112e) (w 0x4cc45183d307a2 0x6161f686368227 0x172413dc4571149 0xeec03e807b00ea))) (q (q (w 0xf3c0cf43b7877e 0x11c420843d387a2 0x2ddc4c9441f88d6 0x1d1c0fd802f0db2) (w 0xf4c2ea87f10e7e 0x225c3d7860f076e 0x6f417182091142 0x228c1ea83cf0862)) (q (w 0xbe04e88290266 0x22741ce8a2d0b3d 0x1d1c48986cd0db2 0xf3c2ea873f0e92) (w 0x228c30783d507a2 0xbd43d744258266 0x115e0fd8425088a 0x1d4212843904f5))))) (q (q (q (q (w 0xefc1dd807d00f6 0x83422f4465876e 0x7c44078705125a 0x1ebc23282050402) (w 0xedc22b87f107a6 0xeec03e807b00ea 0x20a409988a3077e 0x107a017c02f013a)) (q (w 0xbc44181bb06ea 0x44c44f82f708aa 0xf3c2b2845c805f 0x228c017889b07aa) (w 0x227c08983b70266 0xbc17b889e805f 0x11602283b4805f 0x167a017c02f1142))) (q (q (w 0xf541e785650a52 0x109204ec1331146 0x44e02288a10a6a 0x228c229860f113d) (w 0x225402288a10266 0xae418242f7805e 0xeec17b8781071a 0xefc03a807d00f6)) (q (w 0x44c44f42f7914a 0x7ec17388430b96 0x225402288a1087e 0x220c0238829005e) (w 0x1564080411385ee 0x2aac5a8835f101e 0x1d1c36686d9073a 0xf3c30789c70e92)))) (q (q (q (w 0x10fc09988a307a2 0x11c414802f112a 0x227c02288a10a76 0xbdc44181130fe2) (w 0x10d413d40478766 0xbc44a80451142 0x1d403e807b0776 0x1dac0054113877e)) (q (w 0x4d40028279114a 0x1ebc44181130f22 0x10d4221843f0f02 0x1f403d80750862) (w 0xbc44a83bf0776 0x25242ee80451142 0x183c04e85290e5e 0x228c023889b113e))) (q (q (w 0x4a402288a10266 0x9e40d680048017 0x1162c7860a805f 0x1eca023c1fb12d1) (w 0x29843dd40758952 0x1f622185dc80f7 0x17740018c5d0e81 0xfe422185370c1e)) (q (w 0x35c4c78042813b 0x4a60058a328227 0x29fa09ac00b1475 0x2c0f1427b8016) (w 0xb9e0058ad083c7 0x286a17bc00b0c41 0x2c55943058016 0x1fe005807e873b)))))) (q (q (q (q (q (w 0x69a1dac00b0c71 0x2c36d41a78016 0xeee00586fc876f 0x1b421dfc00b0c3d) (w 0x2c1e143cf8016 0xf460058abc8787 0x1b5a1e9c00b1611 0x2c4ab43d58016)) (q (w 0x1096005855e883f 0x1ac207ec00b01f9 0x2c3b944538016 0x73e00581ce88ab) (w 0x2cea22bc00b1449 0x2c60a445d8016 0x85e005821688bf 0x1392232c00b1201))) (q (q (w 0x2c588446b8016 0x11c60058c7888df 0x18ba241c00b0c79 0x2c01f44878016) (w 0x9a60058268807f 0x18ca049c00b0125 0x2c0f3448b8016 0x2e005818283cf)) (q (w 0x25920c1c09101f9 0x3b44cc448d91b2 0x12461458454891f 0x5a249c2b10b89) (w 0x23041f6838d06de 0x110c0908a93116a 0x29844724017887a 0x5c30c877e892b)))) (q (q (q (w 0xfbc1a488ec802f 0x239430c8bf8893b 0x247c24a4017802e 0xbac3e044958ba6) (w 0x17f224ac495002e 0x10f4453440d881a 0x51c0f4838e893f 0x128e2fd88b28943)) (q (w 0xd5202ec05d0479 0xa1c09444a7834a 0x29dc55381d30506 0x12a61098053088e) (w 0x16c463688fb17bd 0x2d543aa85f70b52 0x6b404644af8aca 0x95c45a44b18336))) (q (q (w 0x12d617988b08967 0x25ea25bc1331165 0x29c2259c8b50966 0x179c2bc44b9871a) (w 0x12f62c786048977 0x6b40cd876b0119 0x57e0af80068337 0x2f4423986091169)) (q (w 0xd440af89990e66 0xbc412284790006 0xc6c3a887d30bee 0xbbc3f98a610e82) (w 0x12cc42e85e50b96 0xbcc458860f0402 0x12dc5b084bb115e 0x264a25dc5fb02bf))))) (q (q (q (q (w 0x14743f988ab03e6 0x21120f9c5370a52 0x183c17285d70b96 0x57c0f984bb1166) (w 0x694178800282bf 0xc6c3e985f708f2 0x183c0af87410ea2 0x217425d88b30bca)) (q (w 0xbbc3f9415f8966 0x57e25a88af02be 0xecc2c88be109e5 0x57c2ac8267006a) (w 0xa4414c8330896b 0x80401a4299896a 0xd60af88b50532 0x8dc02682f10f61))) (q (q (w 0x1df44398471083e 0x1a044f68b4b065a 0x298439f874b1222 0x15ac17787f30426) (w 0x156445781f30aba 0x12cc42e82a702be 0xd417988b10b96 0x156425182e5108a)) (q (w 0xe6c05f403582be 0x139c2d38865003e 0x15a40ea82890472 0x1d04397868112fe) (w 0x14a42eb870f0e96 0xb2a0afc5cb017f 0x51c4234007800e 0x20420f9c53d0942)))) (q (q (q (w 0x1f4c25b80350646 0xe6e0a8840c8533 0x204418c89a310b9 0xa641cd88b3006a) (w 0xa66481812c806b 0x109a01ac0351169 0xfca1cdc24903d2 0x147c28543f394e2)) (q (w 0xab2206c5350aca 0x2392156c90512fe 0xfa423244278aca 0xa6c0a182a28947) (w 0x4cc475429b8e62 0x12d61a488b48967 0x4e2e182b70025 0x290a25bc04d18f9))) (q (q (w 0x76c56744bb8332 0x8cc14288e4897f 0xa8a260c2110a62 0x261c034806b08ce) (w 0x12ca0a5c3530296 0x186463042a38bce 0x102c1af83b309e6 0xdac23244e5920a)) (q (w 0x17dc2d884e115ba 0x190a274cc771666 0x11740e682a9041e 0x9bc16b44eb8c36) (w 0x13ac0da820f048e 0xf0c18284650d0a 0x31dc4bf84e90ae2 0x114c22f41b58ea2)))))))) (q (q (q (q (q (q (w 0x91e440879b076a 0xb5c081820f0c29 0x2922137c583185a 0xfb445a445f8182) (w 0x10c42218a930a7e 0x63422a44eb8242 0x79c1ce80c3025e 0xf6c0cf40c3841e)) (q (w 0x150436288930716 0x2d5c10582130c46 0x1e6c026828b096e 0x230408185371102) (w 0xa2460244ed8212 0x152c4498053046e 0x13de46082ef1006 0xbdc09486c30081))) (q (q (w 0x22d2020c109020e 0x10c27dc8eb0aee 0xe8c3668749092a 0xa240128641103e) (w 0x1245978235050a 0xb8c13f45178a6e 0xd7c1b388b507da 0x145c10881110746)) (q (w 0x1d2c3a486810d9a 0x12408181070e2e 0x230407f84eb0a6e 0x162c2d141118212) (w 0xdcc1de83cb04ff 0x1afc1458099074e 0x186c31184550e4e 0x34c0628211041e)))) (q (q (q (w 0x24cc096812f0976 0x14c440879b0212 0x1c2275c62d0542 0x83c22a8bd50132) (w 0x29a425d80c502e6 0x1c6029812d025e 0x145e0e582850251 0x13b41ce8235046e)) (q (w 0x14c440879b00e2 0x18b439f89111126 0x1d24366874b0d02 0x14dc0908a930bb6) (w 0x75c069898c89db 0x31942488bc681a7 0x1c446b81070206 0x14c440879b09da))) (q (q (w 0x18b439f89111126 0x34c3a486cd0d02 0x2a4c2ed874b126e 0x3192038c5370242) (w 0x35c22a84eb0516 0x24cc09684bb018a 0x14c44080710212 0x1cfc48882a11126)) (q (w 0x1d2436686810c5a 0x24dc06987470db2 0x48454985db0e96 0x12dc28b40718a6e) (w 0x84c2238a770976 0x24dc34080d300e2 0x176c39f874b1222 0x2a4c44985371102))))) (q (q (q (q (w 0xdbc21740718242 0xe9c1af84f10b7e 0x244c36684fd0b2e 0x13ea062c73f0e92) (w 0x235c06284951406 0x14c29b81c7039a 0x316144881f099a 0x1d1c27e85950bb9)) (q (w 0x111c33c86291226 0xa1409484cd018a 0x48454985371102 0x174c1d783910426) (w 0x224c5bf88c1044e 0x254445a40c581fe 0x34e24a8a0311d6 0x11bc5e48173048d))) (q (q (w 0x8410988811786 0xeda0b9c12d025e 0xf642cb84fd0996 0x69c01286c51826) (w 0x24440b98107018a 0x111c53b84b7050a 0x244c31686810d9a 0x34c39f874b0e92)) (q (w 0x22043cd821316fe 0x14c0908a930a6e 0x2cc425f40c59126 0x224c29b811111ae) (w 0x34e06281211526 0x1d1c1d2859d0bb9 0x44633f86290d9a 0x17dc1b983fb0da5)))) (q (q (q (w 0xf642cd859d0bca 0x13dc1d183a511d6 0x24443a886cd048e 0x1c5c39f87410e92) (w 0x8d40d981cd11ae 0x1afc09485830222 0x19040d383b501a6 0x22043cd82850516)) (q (w 0x14c0908a930a6e 0x314038883b1126 0x21540848107143a 0x31615b85ae80e3) (w 0xf84436814b0fc5 0x34e2f383170642 0x7540fc8a17088d 0x5ce0de8b3e8223))) (q (q (w 0x60e09581830259 0x91e2dd82d10841 0x1522168c3b309dd 0xbbc3d041fd83fa) (w 0x874008437385e2 0xfee23088ec87c3 0x1082248c10913a9 0x219a275c3eb0216)) (q (w 0x9663ee881904b2 0xa40158a75000d 0x1e07983f9001e 0x172c21e8a7b1455) (w 0x95c1e240298542 0xfec1f183a08057 0x9e404643a18412 0xfc61f8801087f7)))))) (q (q (q (q (q (w 0x223424ec1bb0939 0x13de1718bea89db 0x10f445d44fb9176 0x145e1b7842889fb) (w 0x24b422682eb023d 0xf8c04180a30272 0x2c4c1dd8a348107 0x11361c784f8823f)) (q (w 0x1232293c2570c19 0xb8c4a6453f85c6 0x152624a88ea8a83 0x1e8c3df831f0f49) (w 0x25122a9c2eb05ca 0x254440e455f828e 0x1e8c17e881a8acf 0x14f40de88848ae3))) (q (q (w 0x89c20d839516fe 0x163e2f0881a8aef 0x2014548820d0309 0x165e10689788b2b) (w 0x243c06080cf0f8a 0x165440981090876 0x201440b86831022 0x16563f28053072a)) (q (w 0x14441c88145103d 0x16542bb8813072a 0x1f9440382f30b1e 0x206c2b882ed05f6) (w 0x1676124881e828b 0x11044ac80ff085a 0x204c0a2881101ae 0x14442bb83910426)))) (q (q (q (w 0x15c41ca80530b2a 0xa840cc82fb0fca 0xbb440382f3100a 0x1c2a0a2c81b0b1e) (w 0x13144e6881f0aaa 0x20342a38505102e 0x20642c78515028a 0x201415082fb0fca)) (q (w 0x206c176880705e6 0x20442bb8bf4828b 0x51c0de8813101a 0x201c402814503d2) (w 0xbec17682f30fca 0x20720a2c81b0ae2 0x5160a285058266 0x1a2a2a3c2130975))) (q (q (w 0x7c410287090672 0x15c61a484128aab 0x206213bc1f104ed 0x95c304458f8aca) (w 0x16a61718a888b2b 0x207c2d7c25713a1 0x173629d8b248b7b 0x72c5c88645181d)) (q (w 0x1f922eac199058a 0x13d43ce80470a4a 0x13d640b81450a2a 0x20622fcc55d1031) (w 0x11c4c945fb8ad6 0x17d40e38a10808f 0x143c0238805131a 0x1d2c49b88170ab2))))) (q (q (q (q (w 0x172c2ec8741120a 0x185e0a285bd100e 0x78c10a8bcf0975 0x102c2db802511e2) (w 0xc5c2fa8bad080a 0xf0c3598765131a 0x244c488880b0bf6 0x24143a589370e7e)) (q (w 0x14742e585d90e82 0x1f942b2860f0c2e 0x51440c85bd100e 0x187c17788048c3f) (w 0xb4c56a461f8fca 0x12dc0c18b570206 0x2d2c238841f009a 0xa9c2f286470636))) (q (q (w 0x196c1e186850eca 0x244429b880b077e 0x1a04316873f0d2a 0x201c2e58a610e96) (w 0x2022169c1450b7a 0x17ec16983bf9346 0x17e440c861f103e 0xf0e1558c0e85a7)) (q (w 0x17e62e585251275 0x17ee2e585251286 0x94087821503c5 0x17d460c840b158e) (w 0xbd440282a11336 0x244448283050c96 0x185c39f87410a3a 0x202c3b282270bb2)))) (q (q (q (w 0x1e8c2de88070b96 0x514307856505a6 0x78e40c856b0aba 0x266c2fa8ac71721) (w 0xbd61788804842b 0x1d044828305042a 0x78c3f28a610a6e 0x2064307855d0ad6)) (q (w 0x202c3b282d30f46 0x5142de88070b96 0x246c1ca83ae83c7 0x1af41e1807706e2) (w 0x136418285d508ca 0xf943c640778542 0x172c2c085510da6 0x8560a285bd100e))) (q (w 0xb6c169c17904f5 0x8542d0822905ae 0x1dc1a380e70e12 0x172c2e9880b0eca) (w 0x202415081a11222 0x266c0e581d7038e 0x5142de88070a6e 0x778fca))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,544757697216916351233681203241),(2,122060287901856),(3,8117526758669172187269),(4,14942159955973048942596),(5,27038940019215711862439869974381233780620670418950),(6,8117540287062253871261),(8,10872832132),(9,65289927250954464466985112),(11,13873095526462532165657),(20,38690090731581227435204633),(21,140202498261152),(22,1121523864859893862),(23,122060287844497),(25,13872496543862593495065),(26,14228562004),(27,24483551959483569500528649),(31,4828252907569507753503134519829415295063326724),(32,267898183850559455327238934565401592238895234302394372),(33,13872496543862660702233),(34,1148539963522269287),(35,71335072781293328414834732),(40,10920981438528873611281),(42,9740205143287027277828),(43,9740205152083120300036),(45,995364245246484533),(46,70125113921492577663877265),(47,206718655995932),(48,1031441426146566246),(49,900803498022609028),(50,900812294115631236),(51,900812294652502148),(55,10920972448372451778596),(56,42207045798738557773887285792612753431),(58,1148540510727225368),(59,6268824458295196255620747028907891073690261239230310679041653681223616653349244731412),(60,8560307181928007909478),(61,113644635416990031920046104),(62,13872528070709319737369),(63,1823983139865886726),(64,1121522214451314790),(65,544758907139080848615339663508),(67,299617156803692288304012959785),(68,1693419987257712713),(70,11678236816),(73,28319894875150207070679122471971175489453024133124),(78,253196668632329696473259527517830778134548),(82,122060556402833),(87,13134563722822712401961),(88,17114292336),(89,100066363891861),(90,122060555853971),(92,117659959255191),(95,316949224417041256591032426537),(97,3122224118154690021810773002245003062649356292),(98,124259243827347),(105,17046675509),(125,74960411398609118300471448),(126,1697249090063535570950),(128,8707894651363544965293),(130,31240913380765589101129951235070679341565734862852),(135,6288235307460345269194200354848786),(136,309516143387771241327747211289),(137,299617156656046260526568996889),(138,7969961824275611672678),(139,968374536876777616),(140,819751899406459026),(141,963870386017198226),(142,963870386419859607),(143,6896281737245131670415812564598804),(148,163424709612943488351884935172),(153,253),(154,3800475177329927176196),(157,140200283381914),(158,124824727087445609443172371),(159,1044959369504800839),(160,140200484757607),(162,11543707692),(163,16711885001),(165,12550774941),(166,102815210102916),(173,16712007893),(174,17114292327),(175,316949224232519763310613471273),(176,13872496543862459277337),(177,63142974998999302412656333094153855098),(180,2454463747326441799827081155461145),(183,12544673261170824241237),(184,9187527986383426224180),(185,1139547610224959688),(187,17114710203),(191,10805829785),(192,12819325040),(193,5679292580373135801960805626445830),(194,8412706208291262996680),(195,102815747006621),(196,67102393593621030745907350),(200,140200283398247),(203,11678261401),(204,974901),(205,17114079334),(206,17114579088),(207,36574359835272035051053081),(208,10805813401),(210,1319069),(211,1841997538375368710),(212,98964436025403),(213,1319065),(214,1319057),(218,171559418097770752670808474860708755221857489365736223147762434052),(219,84628054184642345204613125),(220,70126036357782601903415398),(221,14564368585),(222,16711885013),(223,774690062797316140),(225,140200484757676),(231,3791545930403809003447281160631158989213868038),(239,6003892859837550505253113956696081),(241,51988422420388225499889684),(243,381130873798179934302814576795383159128068),(244,16711885015),(246,959366238043398301),(249,9187509989582472282214),(252,13134644787066249257001),(254,1031448572972048517),(257,16980353237),(259,97318390276254),(260,14564368537),(262,14832803997),(267,6287802012729674287392267459231748),(268,10847144907794593128457),(269,10847144912193109418018),(270,92919941062758),(271,96218610196582),(272,100616656707686),(273,100617059360870),(274,819750800968704162),(277,138550545973307),(278,15168086163),(287,12544781313474604245012),(288,1116992225403764856),(289,2109598406346506581414622848909320),(290,99516809453715),(291,846786653651262990049243226163),(292,17114587351),(299,2089183),(300,8117364591142791118876),(301,1826975),(302,17114587295),(305,14967087265),(308,17115859179572330054997606062190960646),(311,65304613132084923109248317402902478852),(315,8449424031860602847276),(316,14027399313),(317,34154478955102280763031558),(319,61151911447828160451754000649919266862),(327,14832836817),(331,14564270233),(332,693301132460930044873343680520),(333,842270998732808349),(337,2081021),(338,11363649242107258019859),(342,1032474637598514425730978979908),(343,7221379650771432515789579843346473),(348,14564384969),(351,14564384921),(360,1062977070777532518),(361,34154478955102280762974214),(362,1396149973036613654),(366,107599010140682712871411717),(369,14564384981),(371,381130873798179934303072853734261856043012),(378,94568268070956),(379,1783450743219552262),(385,217903139613466025860607934472),(386,217710416461890),(387,14967054497),(392,121508585619588),(403,140200484757682),(405,8449581680390569140357),(408,17114185872),(410,140203706212542),(411,17114521790),(413,435807185773686822543255314485),(414,2028404384168011847711556643110916),(418,102816619552941),(420,1810645),(425,1810589),(439,1827031),(440,11953940561512800755716),(441,12147032088),(447,17114325136),(448,1148513023473991824),(451,179226167279687),(452,179227241021511),(453,179227241136199),(454,118210990497894),(455,14362935495),(456,13423403111),(457,14362927207),(461,1148554808607260870),(462,163424709428498565612926271492),(463,120960776274080),(464,69219194518215277396828304),(469,8781668110263303856294),(470,8597182655677521379431),(471,1117020814115668071),(473,15369789542),(474,1765436344710070278),(475,224307486228546),(477,216061149020226),(479,140199275741228),(480,13134568228071808999492),(481,124826092412243085223190547),(482,122060556402848),(486,13134550210374026240036),(487,213862125764674),(488,462830544142482103492210170313256487518224),(489,973128469445687188617907683364),(490,3911128624576359579676),(494,1513254010118275088),(495,122060556337312),(496,761200156045508710),(504,117112149655684),(505,9408812373322172383384),(507,131407277744230),(509,114912455409822),(515,999920078052524192),(518,59153242270379607754841165492120002628),(527,32039338422149743168847878),(530,51509978324425546537373823031492870148),(531,139646366228581),(533,69219120713224583445291110),(547,89464311009554755215458329),(548,1022615545935300524109549985817),(549,302088503152099492075334344726),(550,8781668110262699606118),(551,3813592142563889999606603900427650984375795716),(552,120960239345817),(553,2324550987356571828230),(554,163424709428498568361369796612),(555,51509349569727833335590680667038547972),(556,16040583271),(557,122060287942801),(558,3726688201035088969732),(559,102816485244949),(561,1062975420436652134),(562,32039338422143145293692932),(563,12550824068),(565,484582861792471196922168561006293991604228),(566,70126036357782601903390822),(567,421969742433686649593598532539770254524420),(568,279806488216918093520376676358),(576,107599010100150317097525289),(577,14794797680813739851782),(578,17113677882),(579,844301706370777174356961468422),(581,56494238589367620699950238495420882950),(582,8117540288163510394982),(583,959366238043398297),(584,316949223531484943365775482905),(585,124258908299445),(586,1693493106257633321),(587,139648245375095),(589,23488880670),(590,15369674953),(591,7896161293195117494297),(592,16711884999),(593,262468981064669255242208034820),(594,102762089264516544363896909),(595,12752126109),(596,49183545469678380495379195807093956631),(597,299617156656059788919784898580),(598,1044959371652808806),(599,316950433453541335663001280548),(600,1425569),(601,2080892),(602,17047461972),(603,89464680084040121072164881),(604,995414279334731878),(605,1396146124611698710),(606,140202632134759),(607,89464348029135995418124293),(608,732937274511057611332675510308),(615,12618536781614682906631),(616,14905446649199623692322),(617,1071984269830963302),(619,15235047526),(621,1071984267951915110),(623,12147621942),(626,567633195658069409488388107325185588895764),(628,34714633593499625999969099989949468020245004435462),(629,103367511432038939214929939),(630,125908376485960),(634,71333855296186113053196332),(635,140202162692294),(636,1071980969417031782),(637,1148535016256307286),(638,963836848227688473),(641,128108474212454),(642,11543740460),(643,131407277514854),(644,131407277252710),(645,107599010140682713744089156),(646,128106594902118),(647,128108473950310),(648,136904835899494),(649,140203772993638),(651,118761685926038),(653,36573991003988746660323369),(655,316950433453518819314602049624),(659,17114710206),(670,136904567357542),(671,990910129817165926),(672,118211795796118),(673,1031441426146426982),(674,115460667629670),(675,11437445226701668032534),(676,1693493114780459049),(677,1144040213863538790),(681,138550747430936),(682,631418637938614407387805884460),(683,126946029179726178468823088),(685,316949828990609012000148881444),(687,16711753830),(689,84628054184646193965113349),(691,117109532098604),(695,11437512784544772055062),(696,118761551708308),(698,36573843357957120254591001),(699,616563357282299010553739550745),(701,11879686302),(705,14499438109751106387972),(707,906261573400120474135760805924),(708,4169428086949006385193),(709,1648378493627318318),(710,136903627710566),(711,774687862700154924),(712,1062975419631042662),(713,6003873050681486289870832510771236),(714,2089150),(715,118761551274132),(718,122609976311852),(724,120960709206212),(727,2089143),(734,12282331180),(742,89464975092333711976595481),(751,4203851097823481878875399682963338270123171846),(756,89464347821974261319671843),(758,13872496543862660718617),(764,108203325463027739284398121),(765,36574064790963392231170089),(767,16980344941),(768,139103590645933),(776,14351864145614343290884),(777,812120101274010199155186147398),(778,14499438098204019703812),(780,139646634795129),(781,14647012050793696116740),(782,14794586003383372529668),(785,15089733908562725355524),(786,963853891261898837),(788,3481897),(789,3514709),(790,3547417),(794,2760969),(797,126033542186047456325828627),(799,1026941675816788168),(800,3763523139640452431888),(803,11437512782895235981337),(805,3252503),(808,113945612425733335698423846),(809,302086991478316143573624832025),(810,3514649),(811,1135023666812846133),(812,31435871731112846156939289),(814,272378244514438206082985115689),(818,15385134061506068627506),(819,3481929),(821,3252517),(822,1338767792904755849467804898082820),(823,3186983),(825,3252519),(827,1328622920084013102),(830,257507548283359593711190442004),(832,3547433),(833,3726625148993387438105),(835,26599504347338682325344261),(837,104466155282579),(839,846786653651262990050518294553),(847,3547447),(848,36574359961388218787110948),(850,104466155413667),(851,11363649242107861999621),(852,3350845),(853,10737934385),(858,89070240825411),(859,770025001708277362223801901076),(861,14499591243684718878724),(862,3252549),(865,3252551),(869,3481959),(870,3514697),(873,15237560108916392214578),(874,212947450041573385342862540804),(876,3481969),(881,124826203092707527279206455),(886,140200283340960),(888,3456776133339972999802994985281808532812906500),(891,3514711),(899,11678261405),(900,774708206148550700),(902,125352446599209),(903,127244165425920274380202025),(904,4722911477805097984036),(907,13872496543861586862121),(909,756693807639068712),(911,139648849559684),(913,14905473641656705450000),(916,729668911339962396),(917,27038940065495941533316295137257773418283620417540),(918,7859128216003466666008),(920,11879653534),(922,299617156803705809000379121700),(923,117659958976631),(924,810737003167514676),(925,990910679572963476),(926,1116981777828708472),(929,12617996332616766644249),(935,1134996176338190460),(936,3416445),(939,89070240825456),(941,136903493492838),(943,1031433177661751398),(945,69218936178212807294337126),(947,17114570855),(949,17114194022),(950,886458763938104537795170590761),(951,842268249416818790),(954,8191322758109136601190),(955,9408911461859823255654),(957,1031445275444158665),(961,125355600715879),(963,1338782650603226473698854296403972),(965,17114832999),(966,115461271609446),(968,8191327264457543041126),(970,8117540287063797440674),(972,1031432078418583654),(974,1062977070777794662),(988,12618104422856315822087),(1005,8449410519962142138407),(1021,1071982616738316390),(1049,7859150744447635071034),(1059,616563358389612630462206115942),(1062,963872583227981877),(1074,111225898279994892218408969),(1076,12483231802),(1082,1031423832416821381),(1093,125357748199465),(1110,2190757759251544686370865824809028),(1133,7379400247656378327068),(1134,1031445275377049801),(1135,102763306898245296610058260),(1142,8449599696438547857609),(1143,846844682090604492249562013718),(1144,108203030288100962167349295),(1147,3416373),(1150,1715937986401337432),(1151,93696104843582412627001375),(1154,3416405),(1155,140202162569366),(1156,3481957),(1157,118761685926086),(1158,1135024766324490293),(1160,3383607),(1161,3383655),(1162,15168135315),(1164,8707700969090300878988),(1166,36573732681992429199761428),(1169,14020520861914041892972),(1170,886458763938104537794700689430),(1173,70126147164364328548991108),(1177,1072082673599152034199323746312),(1178,89464237222574612355031048),(1179,3547445),(1180,963880281621602393),(1181,886400735498763035597200613417),(1182,15168348338),(1183,125906229436562),(1184,8191345276105998401687),(1187,124259109585043),(1188,3449209),(1189,428378336612154926264685862965),(1191,16980287645),(1192,2072789),(1194,9298190461722250543268),(1196,2393542227302386202213211216969736),(1197,125908175700131),(1198,1044961020786139300),(1203,1693423836756582503),(1205,1148522371134931047),(1207,16980418733),(1209,12544240881519320178708),(1210,12544330953511867547668),(1212,120960776315028),(1213,17114579131),(1215,3416421),(1218,89464680070535919931039782),(1220,102262970974261),(1221,9187509990133234810982),(1222,1387138925356941332),(1224,8560320698775009566884),(1225,1062975417483559014),(1226,3088681),(1228,99517413482644),(1231,6937081796493077469748905346785305),(1232,911187040011044241652587012137),(1233,17114292396),(1236,117108458356764),(1238,684618070249906200),(1241,11437373172956055117849),(1245,89464679944430731848351769),(1246,38690090668519285766406164),(1247,89464680084046718611824678),(1249,2072733),(1250,13208364209366676987945),(1252,12618117933655130808342),(1254,107599010140683813456879657),(1257,954873080286224409),(1259,8560320698775009304709),(1261,702632468759388188),(1262,1134992876662366236),(1263,120960574849172),(1264,13872496543861385535529),(1265,3383639),(1266,89464311009554755215458312),(1267,89464311135655545251635236),(1269,1144031956787470359),(1270,11437445230550093021225),(1273,8560320698774203957381),(1274,3088665),(1275,316949223900419794599369949204),(1276,1396149973036736550),(1277,886400735277397600362400505897),(1278,911162558709727164258098479149),(1279,15168364722),(1282,102761941677051505598177305),(1283,59153242270379607570387240501977481252),(1285,84628054328766330044620820),(1287,136904567357641),(1289,7221379649562506678158901750562836),(1292,1031423832416952468),(1294,139650191532151),(1295,4464580490782332067860),(1297,1400686012485402712),(1301,11437373172956055093273),(1304,11363649243207575085076),(1307,12544339963460102823956),(1308,13134568225872584024105),(1311,13134626775416653520932),(1312,7969952814327443783828),(1314,32644797613767974040444964),(1315,102265923256372),(1316,102816485245076),(1317,102265923805229),(1318,2072787),(1320,84628054247692739853574152),(1322,84628054391824420939399176),(1323,113643749955255696165109847),(1324,8117409653533988520083),(1328,13872514559911377379369),(1329,125352715067437),(1330,103367511405016791560798230),(1331,113945612353666944493731862),(1332,1396149973036736534),(1334,8412471988114417819676),(1335,11437445230550093045801),(1336,121510532145350),(1338,990909029164671124),(1339,89464311009550906924777497),(1340,59489240908062784699889769356160589865),(1351,102265051390005),(1352,774704906203734060),(1353,1144024266716422233),(1356,64683508779089959310008409),(1360,107599010100150317097787460),(1363,89464347821972611783745544),(1365,911162559152462532824600518697),(1366,93998336303003415255498774),(1367,65289927305006456155340949),(1368,102762089264516543759458309),(1370,846844688030451579284428832793),(1371,1022632173608975578320104472601),(1372,124830999106547954676547609),(1375,113945095817803035383988232),(1376,9297974263098257735804),(1378,99517748903973),(1380,911200944945379585827231563824),(1381,1148522370127544364),(1382,846828062902737954519361355801),(1388,7708197101385844351988185783042116),(1389,13208332683067693391913),(1390,107598235323386772274356229),(1392,128457186454244464937205808),(1393,954852741670437013),(1394,2393542236975084175330592359088136),(1395,107598382910851810972770345),(1400,31133566412661804620914708),(1401,1261056275853246471),(1404,13134590746069945851940),(1405,7822230220408129495172),(1407,138555176222774),(1408,138546787582006),(1411,118780098020886115820675078),(1414,15237830327094399754299),(1415,15168061595),(1417,12544182333624451440660),(1418,99517815881786),(1420,1067479014090604588),(1427,102258474131485),(1430,207996898847158477818741964804),(1431,10920940892388331929605),(1432,1337635617702215768),(1433,13134568226422339739683),(1434,299617156656059768576068075556),(1435,93701159931524692765384726),(1436,819754096349077556),(1438,12751994929),(1440,84628054184644544429195281),(1441,89464347776934416151093256),(1442,36573991008492346287743012),(1443,1513254009849815056),(1445,11437512782895236112425),(1446,7708157487304587219812791068827668),(1447,6896586310089920551600577051271188),(1449,139650460254333),(1450,127244054745455832122859556),(1451,10920940892388331905032),(1452,89464348029139843910148101),(1454,12544348967910376710169),(1455,114852675792889672456904781),(1458,13134644792563942072356),(1459,125357748953229),(1460,98967590248507),(1461,138550546104379),(1463,17114579007),(1464,9371423412789482602512),(1465,84628054220671142089334792),(1466,815241702440730736),(1468,114852675792889672457035868),(1469,99516809502868),(1471,3800421132487614603289),(1472,11437445230550361497641),(1473,8449581680390569533588),(1475,1693423836756508727),(1477,1032473428561955796012945842181),(1480,119988322805682997972582406),(1482,1032480683002407275170045272084),(1483,84628054184644544429211665),(1484,1031423832416870548),(1485,6896318882398371636432019523182612),(1486,881516071130456509336536031252),(1487,8449599694786998206597),(1493,2596457950851226167821371431362580),(1494,12544200349672429264915),(1495,170428463505415),(1496,6247281772059056059876542721105940),(1499,1396170314471628838),(1500,846786653429897556466059370521),(1501,15385071002865149321257),(1503,10330573032681254363156),(1505,11437512780695071825939),(1506,93696104699460626340290579),(1508,11437445230550092947478),(1515,49186790657690541945617043362045624329),(1516,911162558709727164254541455369),(1517,74959525675627517491986504),(1519,107598567396306946577735716),(1520,116561655931021),(1522,1148536666665402566),(1524,102262634881053),(1527,10330573032681254363144),(1529,623990696393527666154492207129),(1531,9150616484391481917560),(1534,109959283810345),(1535,10256772556582583205911),(1536,900812292571865128),(1540,7951551351285401217082552576704534),(1541,102816485113893),(1544,84628054382809525573066757),(1545,6653437523476615024646991385231368),(1547,89464975092337560468619289),(1549,13208400242012188368963),(1550,1031423831544316016),(1552,1603340847951945795),(1555,1144013822027341973),(1556,114852675792889671651598413),(1558,7971754532725210340484412470247428),(1559,89464975272481545563455496),(1560,13872514559911041343529),(1562,64381978345502597952192540),(1565,108203214796076295335501894),(1567,124258908332195),(1569,9150544426797242687608),(1570,13208945173718607781929),(1573,3969995449464430423510235800368409242658963509),(1579,10920981453922304860198),(1580,16979820572),(1586,89464348029142593159110664),(1590,13872514559911377379429),(1591,107599010176718108034105380),(1595,14020102025498220863580),(1600,84628054247696038992486420),(1601,140200283381930),(1602,89464680084042320296747013),(1604,9150427332657712267416),(1605,812120101089506725772310880273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc03b80dd14b1 0xbc440283171012 0x1b643a589370e7e 0x11ec23c89050e8e) (w 0x2e5423e87c50342 0x172c3f28a610e82 0x51430785bd100e 0x2ec417a407783c6)) (q (w 0x24dc29b8077102e 0x172c3f28a610e96 0x78c0a285bd100e 0x207c19c8acc80ef) (w 0x1cfc4f185bd100e 0x16f440385cb14c2 0x1e8c0d2809d028a 0x2e5423e87c500ee))) (q (q (w 0x172c3078a610e82 0x16f440387e503c6 0x9dc1654077828a 0x39e140823681bb) (w 0x1f141598a5901b9 0x1dc40c40dd900a 0x6220e5c2f900ef 0xcdc398811b04ba)) (q (w 0x207c19c83550d16 0x20243e281a50396 0x16f44028b6b0642 0x1dc17780770bce) (w 0xa9c154878680ef 0x16f4403880b0eca 0x17ac1e1846a8237 0x11ec26284e115ba)))) (q (q (q (w 0x31c09a86d28313 0x1e8c15385e501aa 0x205c06e82f11012 0x11f43e281a50312) (w 0x11e420083fd08f6 0x1dc060880b0eca 0x1d044bf873f0582 0xbbc3f285250bb6)) (q (w 0x5142de88070b96 0x3fc2ce842e8397 0xb6c0ebc8130706 0xf942dd83e709fe) (w 0x84c3b28403026a 0x241439f89131222 0x1f9429285db0e82 0x16f440385cb05de))) (q (q (w 0xeb209ac1cb028a 0x17042e184f10b3a 0x204c11a81c70596 0x30407f81090246) (w 0x14942de88070426 0x46c16d4123828a 0xbc43d180d10246 0xb0403b813506be)) (q (w 0x1a0439f89110426 0x1f9429285db0e96 0x16f440385cb05de 0x161a09ac817028a) (w 0x19a42fb81e50c1e 0x100c30887250796 0x16ec15485830bf6 0x202c3b285b50b72))))) (q (q (q (q (w 0x24143a586810582 0x14942ed87410ea2 0x201c2e582ef0fca 0xef40e581450b7a) (w 0xbc43d14135826a 0x48e1af812303c7 0x16dc1f381d709fd 0xb6c091840307ca)) (q (w 0x24441098077026a 0x1d2c340873f1226 0x14942ed8741120a 0x201c2e582ef0fca) (w 0x205c0e581450b7a 0x4d61558bc48247 0x6e00d80210469 0x201c15381771011))) (q (q (w 0x179419741cb8b7a 0xb6c369817904ea 0xffc40f81cb13da 0x244c4e2857f098a) (w 0x48c0e6861b0d5e 0x1d2c340801b0eca 0x1cfc48881351016 0x1f9410985250bb6)) (q (w 0x5142e5807705de 0x11aa0e5c5bd100e 0xeec34441d79542 0x77c0378561051a) (w 0x72c5b289e7147e 0x13144e281d706d6 0x25fc09a801b0246 0x1d0448889130d02)))) (q (q (q (w 0x14942ed873f0e96 0x172c40587650426 0x201c17787e500ee 0x281a091c1450b7a) (w 0x1dc200858f037e 0x14c42ed874112fe 0x201c2e582ef0fca 0x20620e5c1450b7a)) (q (w 0x1d044bf81cb18de 0xbbc3f285310bb6 0x5142de88070b96 0x16dc1f481d68397) (w 0x85606381e283af 0x75c201847b08d6 0x25fc482880b0eca 0x1f9429885db0e82))) (q (q (w 0x16f440385cb05de 0x1dc0e58021028a 0xa362f183048453 0x344146811b0da5) (w 0x85430d82f10f46 0x8a41ff836b09ba 0x1cfc0e58021039a 0x202c3b285310bb6)) (q (w 0x1f9416080770b96 0x5142de880705de 0x206430785f68397 0x5142798559042b) (w 0x8540a242298766 0x46c06887a2842b 0x157426886d305e2 0x1d043a882151032)))))) (q (q (q (q (q (w 0x1afc1b887170e7e 0x202c3b286230012 0xbbc3f282c10b96 0x48c0a285bd100e) (w 0xffc01184010396 0x17340f1411b80ee 0x140c3a5880d0d02 0x172c27a879d0bb6)) (q (w 0x71c0a285bd100e 0x298440c41e3902e 0x8543aa8949060b 0x5142e581e30ab2) (w 0x10041af81cb0246 0xbbc3f2820f00ee 0x23f20f1c5bd100e 0x172c27882290a2a))) (q (q (w 0xecc0a285bd100e 0x113c086849a842b 0xc12114c5cb14ca 0x204c11489e30e7e) (w 0xd841c4880d0ec6 0x188c08d87010d8a 0x172c40587650c36 0x8540f181f10046)) (q (w 0x205c1af80770802 0xbbc3f281230396 0x2ac0a285bd100e 0x205c091821504ee) (w 0x1dc200835f0396 0xb2c05e893e8157 0x2024159813b0b8a 0x46e1d985e5103e)))) (q (q (q (w 0x4ee2018ab90dcd 0x4ec23c81a502c9 0x3141f280bd1026 0xecc2de88070b8a) (w 0xadc060811b0156 0x1e8c06887c50246 0x1dc0e5881705e2 0x1f142aa8809054e)) (q (w 0x201c17887a301a2 0x205c13b80770b7a 0x37400140bd8396 0xfe40a28479034a) (w 0x2f440f40c58f8a 0x19041ed8818817b 0x100c1d183a707ce 0x24143668b4b0c8e))) (q (q (w 0x1cfc3a087491222 0x203429d871700a6 0x1f942e5821506f2 0x5142de880705de) (w 0x1e8c091811b0156 0x1c24159880905e2 0x30416582b5056e 0x2f40e5881700ee)) (q (w 0x2ac0df80c48157 0x51417887a301a2 0x1f9416080770182 0x2ae0e5881705de) (w 0x1dc06b82f90f45 0x2cd205ec0ab100a 0x172c4fc84bb05a6 0x153c43240c58a6e))))) (q (q (q (q (w 0xa2c332823909a2 0x2b2a06ec2f717fe 0x201c2e580dd021a 0x240a285370b7a) (w 0x186c14686150c92 0x2b2a004c80b0eca 0x29a4197817b1392 0x201c19c82a10012)) (q (w 0x51418b88090b7a 0x202c3b2861b0d5e 0x16cc252859e8013 0x11ec5af856b0b16) (w 0x100425740dd877a 0x278c06e800908d6 0x25fc482874b0d02 0x14dc3a386d90ea2))) (q (q (w 0x1c9c10880d70e82 0xc5c062820f0c36 0x172c2ec873f1222 0x201c05e87e5028a) (w 0x202c06d87650b7a 0x1dc05588050196 0x1cfc48880c50426 0x16f440385cb0bb2)) (q (w 0x201405e87e5062e 0xb0c0a287650156 0x207c055880500ee 0x260a281bf1032) (w 0xf1203bc145087e 0x2a4440240ab8692 0xe8205ec0ed01d2 0x6141f6836f014a)))) (q (q (q (w 0x111440987a30692 0xe540a284310872 0xc842fe881c818b 0x207405e89788197) (w 0x28aa05ec2090bfa 0x36e2de880716de 0x1c5c019875f0fc9 0x70406d89110e7e)) (q (w 0x172c26a85c5053e 0x51405e87a3018a 0xca06ec5bd100e 0x36c1d989110e7e) (w 0x2ec40485c5054e 0x172c06e8709029a 0x11dc1ca838f028a 0xb8c40983ef04ae))) (q (q (w 0x201c05e87a312f2 0x172c01940db8b7a 0x3760a285bd100e 0xca06dc37b01b5) (w 0x1264084838514ce 0x1c2455780b51026 0x172c1d984d50722 0x2f43d180c5072a)) (q (w 0xfbc2de8807028a 0x3dc4a78b6a821b 0x119c3848809056a 0x103c08685c5016e) (w 0xfbc1bd80bd01b6 0xdbc4a08428816f 0x207a06dc3ef05c6 0xecc4aa40b7816e))))))) (q (q (q (q (q (q (w 0x436224873e81ef 0x38c384878d0066 0x204c1f7841701e2 0x51405e87a30b96) (w 0x207c05b85bd100e 0x48e26a8c3e8237 0x105c07880e30e12 0x3c605b811b07da)) (q (w 0x1c243c6810d01b9 0x2f43d180e501ea 0x3762de8807028a 0x204c06e80cb1009) (w 0xfbc3e284170b52 0x32e05b881f01e2 0x148c32c82510fb5 0x1c2407b808b056a))) (q (q (w 0x11dc07a8277029e 0xfbc12b8417016a 0x1e8c06585a91026 0x5142de8807017a) (w 0x3cc4ef40dd816e 0x2de2fe80b701ba 0x2dac18a894f0f89 0x32c40480b7100a)) (q (w 0x2f406d40b7903e 0xa0456440cb8b7a 0xa4194881f094e 0xc843e280cb1026) (w 0x15943a386d90a5e 0x205c0b088051032 0x2f43d185cb016e 0x20742de8807028a)))) (q (q (q (w 0x5ec24d40298bfa 0x16d42d98a2b0842 0x55c4fb40cb8212 0x32c2fb83d502b2) (w 0x4242e583bb0dfe 0xa7c1cb82988197 0x3764f186d30846 0x3040d889bd0cd9)) (q (w 0x16ec1f5841705b6 0x32c2f180dd07ca 0xd8c2d488130212 0x13840e3835f06d2) (w 0xfe4405876509c6 0x278c488852f018a 0x25fc3a5862d0e7e 0x205c0b087410ea2))) (q (q (w 0x2f43d185cb016e 0x20742de8807028a 0x37601482c10bfa 0x13c10c867305ed) (w 0xf1c1e683c9074e 0x10840bd80cb04e2 0x14bc0848a2b05b6 0x25fc39f89e31222)) (q (w 0x1d2436687410ea2 0x204a065c5cb02c2 0x131c28f80cb0a7e 0x3742dc85b7098a) (w 0x3141fc880b0eca 0x1e8c05b88170a5e 0x16f44038145017a 0xa601485fd103a))))) (q (q (q (q (w 0xb6c07e80cd0185 0x244415386471696 0x18b4097812d0e7e 0x163c01440bd8e96) (w 0x17f440e80b7102e 0x110c17a87a28053 0x165a004c1450012 0x2440881bb01e6)) (q (w 0x6ec2154009900a 0x30e0dd88ec816f 0x104a065cbd7185d 0xa206ec3ed05c6) (w 0x9741fd40298c1e 0x3c625883c5073e 0x10207bc56305cd 0x9d40e682db03be))) (q (q (w 0x1b0413786150b06 0x271456d8bc3070e 0x43629885cb0426 0x24444f1824705b5) (w 0xbc1bf411b8aea 0x4ee15c8249066e 0xc6c18b80090f89 0x53622a82da8013)) (q (w 0x4cc40e8009077d 0xe742e64009903e 0x554165812f038e 0x56602980c1019a) (w 0xfb4171859d0851 0x61607f81091026 0x18b40298159025a 0x172c38b874b0d02)))) (q (q (q (w 0x202415982f10f46 0x31419088050636 0x16f44038009101a 0x145a0acc80b028a) (w 0x2e5a0d8c3ed05c6 0x1d2c3168159030a 0x16f440385cb0e2e 0x514004880d018a)) (q (w 0xc8440282f10f46 0x31417787e4818b 0x1f142b38321100a 0x203403b8504818b) (w 0x31606288110012 0x204410680290289 0x24406881d00ee 0x2e6a004c819018a))) (q (q (w 0x1d04482844501ae 0x2414625402982c2 0x14bc2ed874112fe 0x270c0624077887e) (w 0x73c01440098012 0x6644f04029888a 0x5162518402818b 0x2220acc2490f81)) (q (w 0x26409741858e7e 0x1d2c316804f074a 0x2c9a027c7490d9a 0x25443e941bf862a) (w 0x24dc3e6875d0052 0x17c3a089050e96 0x42409d87d48397 0x18b40e587cf0256)))))) (q (q (q (q (q (w 0x35c02f874b0886 0x143402e41cb8b96 0xb5c047820b042e 0x1f3c1aa832906fe) (w 0x71c0e580290316 0xa544a887d30226 0x1d7418986a70012 0xa9c2e585290f9a)) (q (w 0x1e7c3a089051222 0x24dc39f87e305f2 0xba43e4805f0e96 0x72e17787c680bb) (w 0x8aa02ec7d900ba 0x1f7a02ec05d05de 0x20ea02ec05d05f6 0xbc0ce41cf8276))) (q (q (w 0x5c60b885e0833b 0x2d7422582a70649 0x4ec416810907ce 0x2eb430d86a3051a) (w 0x24142c488250ed2 0x13841b58b331716 0x14842b284c512fe 0x22c0d2838083c7)) (q (w 0x11f407887c7010a 0x2cda042c00908f2 0x12dc25f857f0082 0x1c6433d89c511e2) (w 0x148410985cf0d32 0x4ec416408b898a 0x78e41d81e3086e 0x20ea042c0851075)))) (q (q (q (w 0x2140f1808b8116 0x1e9441388250ed2 0xbb4410858905fa 0x20d417d87e702e2) (w 0x20943b4808a810b 0x1044106822a8117 0x1794153866507ca 0x57441d41e38bce)) (q (w 0x13841af81e310d2 0x214415808b12fe 0x173c17e87a50ba6 0x20842b284c50a42) (w 0xbec3f3817105da 0x1e2c41d4085906a 0x2160b880851072 0x20c2045c6c305ed))) (q (q (w 0x2164138085141e 0x10b20b8c1331071 0xe6c12483f50232 0x1e941c88b7f105a) (w 0xbb44108085072a 0x78e5c088228233 0xce416c82a71045 0x133409442158652)) (q (w 0x2444489893b124a 0xf7a10bc2130b9e 0xe9c24c822987ae 0x1c4c4f186cd0842) (w 0x11e423d846b0e16 0x91e1b283e70806 0x5d41ed85b90299 0x108409783a70a16))))) (q (q (q (q (w 0x278c31686671212 0x91c37386ef0dd6 0x31c06887c7034a 0x1da4029830301aa) (w 0x174408483e7104a 0x20c40a6c3650a56 0x20d417d87e7108e 0x6f441584a10862)) (q (w 0x20b41668147104e 0xbec3f3417583d2 0x209c0ba824796fe 0x5d60f4882d028e) (w 0xb3417d85770fcd 0x31c23d845c84df 0x25cc201850b01aa 0xd941f3890512fe))) (q (q (w 0x9dc34c817484ef 0x1da4137883102e2 0x6f44158431106a 0x7a44168147104e) (w 0x5d42d7882082eb 0x5d4123808482eb 0x5320f4c2ed1042 0x10ec3b482770d32)) (q (w 0x20c417d87e702e2 0xbb441081e90a7a 0x5360ba8085106a 0x193c48882150b29) (w 0x4ba0b8c5d10212 0x5c4096815582aa 0x14c084843b0f8e 0x8340d2802a82e3)))) (q (q (q (w 0x208417d87e702e2 0x2140a6882b05da 0x141c1f9402b82ea 0x178417d87e70232) (w 0x29c19f86050242 0xdfc0ba81ad000a 0xac41682490c12 0xac17e87a48057)) (q (w 0x2160eb84028057 0x1b244bf8b8b03ad 0x11041b28243074e 0x212053c0530a66) (w 0xd94482897f1716 0x20ea042c5330882 0x73c41641198056 0x20dc2228827087a))) (q (q (w 0x2efc0c1414d8232 0x30a423e8465018e 0x2b620b8c7511716 0x1054209835f08f2) (w 0x73e39f8b8682eb 0x322a0ebc42b0fcd 0xc6441c40998132 0x183c2b685a083d3)) (q (w 0x7de0fb8008842b 0x1b7453b8b470b45 0x4a430882850b0a 0xe42b28b3309c2) (w 0x12fc25b84c50206 0x42121c2130a5a 0x157c445424789ae 0x2232137c8d30426)))))))) (q (q (q (q (q (q (q (w 0x9bc29685330abe 0x10dc57242998426 0x238214fc10901ae 0x9be137852d0532) (w 0x10c40dd8a651161 0xb6434e86f7033a 0x180c19c8869054e 0x223c30481090ba2)) (q (w 0x238426c853917b6 0xecc26984ad0706 0x84c13785150416 0x23c198429984ae) (w 0x1be430d893305ee 0x2b9453280d5018e 0xb3c24e88b1086e 0x84401d81090532))) (q (q (w 0x12b41c1822f041e 0x14541d984d30a26 0x2f6c2e8888f10fa 0x136410988e10a72) (w 0x67201dc20b04de 0x1ef414b819d84ae 0x238429c888f0076 0xec250853c8077)) (q (w 0x82c13783b3095a 0x2e0a01dc2130a2a 0x7bc004422f87de 0x9be102824083df) (w 0x42451584371559 0xec474429987ce 0xb3c28a815a859f 0x235c29688e485a7)))) (q (q (q (w 0x84c166822703e6 0xee16982cf0076 0x4b608484370259 0x25bc00483130909) (w 0xb3e01d853711ca 0x1d5c15a8a4d0a89 0x8b460e84f106f2 0x14dc28a82cf106a)) (q (w 0x238c10983b30076 0xec5fe803b0a6e 0x4245838c08859f 0xb9e12a857c85a7) (w 0x8b41d48c1d09e1 0xc5c41a83b3033a 0xecc47284ad090a 0x84c28a82cf17fa))) (q (q (w 0xee01d85370416 0x2418b814b10c5 0xc84167c7d9063e 0xc0e14b802e85eb) (w 0x220c2c4490309 0xb7c3ba43058c02 0x136c2df83370c06 0x17243d9838d095a)) (q (w 0x27fa198c5c70f82 0x17243d982b107ee 0xcc42e381990f4a 0x1f0416f89068663) (w 0x171c2e487b3071a 0x17243d98331066a 0xac44ff42df8f82 0x17243d98115048e))))) (q (q (q (q (w 0xae42e381990f4a 0x27ca08ac5c90f66 0x1d2123c2050a06 0xee203ac7c10b92) (w 0x183402c82790a12 0xae43c882e1022e 0x1ecc03a8223071a 0x45416f87c10b92)) (q (w 0x18243e040598b8e 0x2203ac7c1067e 0x15b427981158402 0x92403a41178ab2) (w 0x1d62e487b30f82 0x27f2100c4b11679 0x1cfc03d42238512 0x1efc2e589c51226))) (q (q (w 0x56453c407b8266 0x2494280841d0f66 0x298439f89111226 0x84c29285cb0f76) (w 0x56621881330f7e 0x147a158c2b51731 0x1afc1b883cb135a 0x100c00d81350c46)) (q (w 0x16dc3ac87ab080a 0x1d2c340873f1222 0x172c2ed8741120a 0x2cf459742df872a) (w 0x6941c3810b08ca 0x11ec1dd879f0d82 0x1eac1ca82df08fa 0xb6c3a586810eb2)))) (q (q (q (w 0x176c39f89110b72 0xa1c20f42df8b96 0x279411b81e504d6 0x405684ab072e) (w 0xf3c3248669021e 0x1d2c340847b0776 0x27b410982db02f2 0x14942ed873f1222)) (q (w 0x1bc2170c3850b96 0xb84202801b026a 0x1cfc4888213070a 0x1d04482874b0d02) (w 0x4d62e585250bb6 0x1eac09a82df0f59 0x13342db82c10eb2 0x27b410983290996))) (q (q (w 0x176c39f89110b72 0x1b9209ac5cb0a4a 0x26c13583dd034e 0x147c2cf85a1078e) (w 0xdd43dd860f022e 0xb7e2618759072a 0xe143d984f70f81 0x4d43d882df0f5a)) (q (w 0xb6c28081790706 0x244448986d913da 0x17ec39f87470b72 0x1ec3db81590bb6) (w 0x14942e581330f7e 0x4cc3df407b8426 0x56611382fe826b 0x1ee03d82cd0ba6)))))) (q (q (q (q (q (w 0x1cfc48989c505e9 0xb7e29285cb0bae 0xb8648989c511a1 0xb843858a3911a1) (w 0xb7e16f860f0be2 0xb8653b8b2f0da9 0xb6c0e681270469 0xe1c36085830c2a)) (q (w 0x49e25f8bc3007a 0x2a6442f824d1905 0x13dc09d8390839b 0x17c18d81cd05eb) (w 0x290407a80f301ca 0x138451f835f038e 0x2e1c00485f1006a 0x25fc39f81f9002e))) (q (q (w 0x10c421e8443029a 0x27142fd87191226 0x234403d8525098a 0x55c28f41cd85be) (w 0x941d381930b36 0xe1c11a84451416 0x198c36180490036 0xa1424182f70252)) (q (w 0x1e24084810705c2 0x249428084b7099a 0x2f0c60d85f9138a 0x244c31686810d9a) (w 0x1cfc3a587491222 0x172c0e6860f14c2 0x73603d82130a4a 0x111401989f50ac5)))) (q (q (q (w 0xd541c387d90316 0xbdc09486c3094e 0x21e414082850516 0x2edc19484cd0f12) (w 0x16e416d81070212 0x235a019c5cb0426 0x1d1c02188ab09ee 0x22e401982e10c52)) (q (w 0x172c5e182db0212 0x1e2443c82130a4a 0xce1c184cd0b72 0x235c21e84f71171) (w 0x1cfc02185db1156 0x172c1c180331222 0x42445c40338a4a 0xca434f833705b6))) (q (q (w 0x140432e88d70e3a 0x14942e585b90066 0x172c2f640338426 0x22aa0fcc9130e7e) (w 0x244c39f804312a2 0x172c46a80330bf2 0x4ec4e940338a4a 0x254416fc8a7116a)) (q (w 0x4ec2a443318886 0x1cfc1988891117e 0x17ec48981f9088a 0x149401984c5138a) (w 0x14942e585da8067 0x271401988d08663 0xcd603d81cd1226 0x16a41af85ff09c1))))) (q (q (q (q (w 0x238c26285250406 0x10f4468870b1176 0x73403d80330662 0x2bc21a3c3350e7e) (w 0x20ac09384bb024a 0x1a7c1a3803510e6 0x10f446889c50e3a 0x1cfc0218331088a)) (q (w 0x73401983350cf2 0x1ec10985250b96 0x22ec46e888c8067 0x22bc092c8e30406) (w 0x2cc2093c4450886 0x23920e6c5250b96 0x2c62198c8bb0276 0x130c49284ef0952))) (q (q (w 0x17ec0e389111226 0xebc02184470e7e 0x174c457888d10f6 0x84c29282270b96) (w 0xcc40e6803300f6 0x49e03d8033024e 0xe4445f84f711d5 0xcc0938125072a)) (q (w 0xb8c55780dc8663 0xcc410188bb07da 0x49c09283950722 0xc12092c033059a) (w 0x49e1098a770512 0xe4444384f71125 0x49e1018127093a 0xe1c08382850115)))) (q (q (q (w 0x2494266803d05c2 0x2f0c60d85f90a02 0x12dc2e589111226 0x85a045c5250426) (w 0xa140e3892b0032 0x29dc22384c3075e 0x22c60d85f9072a 0x49c2ed873f1226)) (q (w 0xcc11385cb0ba6 0x1ec10981cd096e 0xf6420f41278a4a 0x1b0c0128c13060b) (w 0x41c14282f7042e 0x14c53b84470996 0x22c36685f9124a 0x1cfc3a489111226))) (q (q (w 0x1ec10981cd096e 0x21fc3cb85db0a4a 0x49429285cb024e 0x224424e88b2824b) (w 0x49422184450066 0x13dc549412780f6 0x80e10188dd0722 0x80c198c49d1271)) (q (w 0x110c019812705be 0xe9a092c07b024a 0xa1410b8025060a 0x11140298a77088e) (w 0x22c01c81070996 0x249460d85f9096e 0x244448986810d9a 0x298439f874b0e92))))))) (q (q (q (q (q (q (w 0x22e10985250b96 0x79203fc07f0e45 0x6c30886690586 0x12a403f80971416) (w 0x18b41098525088e 0x9ac08380390d02 0x12400d8b72824f 0x1b043628615034e)) (q (w 0x41c3168127070e 0x1a0401c82e104d6 0x22ba01cc5250426 0x150449c41278886) (w 0xe0c01c8127093a 0x14043b680ff099a 0x2f0c4928c1b0bf2 0x1cfc3a589111226))) (q (q (w 0x136410985250b96 0x1ec092808b0066 0xe4409d83928067 0x5c02188af09f6) (w 0x172c092808b0066 0x249200bc07b0a4a 0x42421e81f91446 0x5c10985250b96)) (q (w 0x9ac03f401780f6 0x175a019c23303be 0x14942e589110e7e 0x1ee48981ce8073) (w 0x22e01c85250eda 0x20aa049c01b0125 0x19440444125806a 0x20b44138089870a)))) (q (q (q (w 0x149403d89c4824f 0x1a040498a3080f7 0x76438e89370d3e 0x238a049c213138a) (w 0x3c447241cf8266 0x29bc19483550522 0xc7c39f80091222 0x172c21a805b0bb6)) (q (w 0x107428041f98a4a 0x80e48889130976 0x1e3c04984ed11a1 0x4842e582130112) (w 0x22ba049c525002e 0xa5c0d5809303f2 0x84c0448017111a 0x73c45d85cb0a4a))) (q (q (w 0x7e617888348127 0x20aa049c0170126 0x20c210bc49d05e2 0xbc4093426b85e2) (w 0x944ba826b042e 0x42c5c8861b0036 0x1d04482807b002e 0x8d42fc84cd1836)) (q (w 0x24940bc828b05ee 0xa14307808b0072 0xf43a58681046e 0x298439f89130a02) (w 0x172c29282130126 0x824106800c8037 0x243419088a70faa 0x43c00081e50676))))) (q (q (q (q (w 0xbdc326866b0036 0xa2c24182850012 0x8d411b82810512 0x13342dc807b0bce) (w 0x24940bc803d0bf2 0x1cfc48985010072 0x172c530874b0d02 0x484049860f0116)) (q (w 0x5c0d585250426 0x2634178882c8003 0x183c1cc85a50462 0x1d1c36c874b126e) (w 0x2f62006c5cb14c2 0x18d4065401b8516 0x16942b5839907ba 0x96307801b0b42))) (q (q (w 0x166c1ee83c70a3d 0x15ac23840cb8c1e 0xe1c20e80cb0b3e 0x1b142fc84cb1836) (w 0x9414281a70dca 0x5c090874b0d02 0x1b6400d8501007a 0x244c49281790e8e)) (q (w 0x14942e58a610e7e 0x183c04580390426 0x43c056800c8037 0x120c326801b070a) (w 0xf40bc8001004a 0x17e428089250b72 0x1d1c48986810db2 0xe4045873f0e96)))) (q (q (q (w 0x14942e5860f14c2 0x24c00b81210426 0xdfc12b83028003 0x112006c89111d6) (w 0xa442bd834f04ba 0x6c00683548037 0x14942e582130112 0x40d588eb117e)) (q (w 0x80c0e6400d802e 0x14942e589bf0cf2 0xbc441c401b8426 0x22fc00680090036) (w 0x4cc0498001002e 0x244c1b78a788003 0x415f86791222 0xd0425e400d802e))) (q (q (w 0x25bc46b83370492 0x9243b383c48037 0xafc0d5801b11d6 0x2400080170037) (w 0x84c292800d137e 0x16645dd40258c1e 0x944e289850e32 0x6a012c00d0426)) (q (w 0x244c53c824901a6 0xe403d8b870e7e 0x344df8009004a 0x415f82130a4a) (w 0x29c2006c8e5002e 0x1a6c36585010706 0x2dbc4f6401b8a4a 0x172c12483c50036)))))) (q (q (q (q (q (w 0xa8400082bf0426 0x3600680170356 0xcdc194833903c5 0x6e00680011076) (w 0x49421f813b104d 0x176c1c1883b09ee 0x2444365873f0a02 0x14942e5801b0d36)) (q (w 0x600680010426 0x600082f1002d 0x3617883171075 0x7a200dc57b06a9) (w 0x6c5b440258626 0xbc40d5860b04ba 0xca4000857f001a 0x1cfc153891113da))) (q (q (w 0x1e7c08487d4801b 0x9742bd84a70037 0x15fc01cc60b0492 0xca418c800911ca) (w 0x12dc5b840458636 0x1a0410985250f82 0x2401c80010b02 0x340228b5f0632)) (q (w 0x1d2c000857f0636 0xb6c5a587410ea2 0x27b419683290426 0x179439f82a71222) (w 0xc6c01c400d8b96 0xca42bf83190012 0xa9c48882db13da 0x224a022c73f0426)))) (q (q (q (w 0x235c46e807114ee 0xb3410688e50486 0x2d4c08488c10426 0x402287c1116a) (w 0x25fc3a586810602 0xb6c3a386d90e82 0x2c3415389110426 0x172c16685e50e7e)) (q (w 0x9c0324045801a 0x106409c83b10146 0x82410680e9073e 0x9c17887c6804f) (w 0x89c18b81250356 0x1cfc48882db01fe 0x34022831b054e 0x12ca006c5cb0426))) (q (q (w 0x42bf800d0a4e 0x1cfc48889ed0652 0x5343d24027854e 0x172c01385d6808b) (w 0x97c00440658a4a 0x22630784ae80e3 0x22e139827513f1 0x22049c24b0011)) (q (w 0x9241e240a39296 0x60425340ad85c6 0x61c15d824e8197 0xa5439882930536) (w 0xbbc0d440cb8196 0x238a065c0cb10ce 0x20d2065c0cb1386 0x34450f410b862a))))) (q (q (q (q (w 0x49e09d88ba821f 0x32c3ee82ef0215 0xae45f240cb90ce 0x2c4065410b871a) (w 0xdb40da40b191ca 0x21ec3c788d10e1a 0x32e2e580b10ffa 0x2406583b30201)) (q (w 0xc6c191855906be 0x24145ca8bad0816 0x176439f87411222 0x11f406885cb0886) (w 0x4064bd88668197 0x60645d82490636 0x3443a0890511be 0x2dea0c3c0cb0c32))) (q (q (w 0x6e413e822515c6 0x14544cf8777095a 0x61c38b8043111a 0x1ff422181210766) (w 0x5442e582cd0162 0x61e45780cb0c32 0x61c386810f0301 0x11f405887fd13c6)) (q (w 0x43e45780cb0c32 0x22ec1f2810b1119 0x1cfc46f84050e2e 0x32c30c810f0dce) (w 0x22bc22180d108fa 0x32e2e580b10ffa 0x42e278816f16e9 0xa9c194868b10cd)))) (q (q (q (w 0x1be434f82db05aa 0x2c40dc8c1d133e 0x2ada087c3b3059a 0x30437382a70d6e) (w 0x43c5ba810b090a 0x91c09d88bb0212 0x1454386803b0766 0x110c38b8043111a)) (q (w 0x1f742e580b10ffa 0x4b402486148077 0xaac1c482d30d82 0x4242ef8a650552) (w 0x1d2c316873f13c6 0x1e3c1ca81270217 0x2c43fe844310f6 0xa9c080410f8b96))) (q (q (w 0xd5422a80e68203 0x39e212832917de 0x39c047837f066d 0x14c2e5844310f6) (w 0x92408080b10ffa 0x31e0638a5081cf 0x2ac41d384790451 0x69412480e706ce)) (q (w 0x2414340873f1222 0x2ff43a486cd0e82 0x43c4468053018e 0xec3a5862d0fba) (w 0x110c05887fd0196 0x40455a40e7915e 0x39c45d87430932 0xec39f891113c6))))))))) (q (q (q (q (q (q (q (q (w 0xee47288af0196 0xa0c30d8bef05ed 0x2a9c0e98bc9050e 0x14c22384a914ee) (w 0x5ec19740cb8426 0xa9c27f83870e86 0x9d435686c10b72 0x4a4143800a81cf)) (q (w 0x9d407382db020e 0x84c5e181d30c2a 0x4241c3400b8392 0x2c5db82d509fe) (w 0x74c0e486150d82 0x39a005c2131786 0x1045e482db0b06 0x8d40ef806f0092))) (q (q (w 0x422180cb0016 0x1a04316891313c6 0x1cfc4888bc30e96 0x172c10985250086) (w 0x2c1c0db86148017 0x2f0c16d82a901ce 0x25c03f40498426 0x4a065cc11165e)) (q (w 0x4c40608a190572 0x13fc11b8383012e 0x10446881b3009a 0xcc065810d067a) (w 0x12408481071176 0x110c09082c104ea 0x244c4f18001059a 0x2f0c3a586810c5a)))) (q (q (q (w 0x1494021873f1222 0x2c00485cb0426 0x1e3c43d80b10ffa 0x32c30a4013911a) (w 0xe1c17086c104da 0xaa427f8109020e 0x4c4f68bb705aa 0x18b448980010886)) (q (w 0x24445e1874b0d02 0x84c29280430e7e 0x2c43fe800b0b96 0x622009c78f10f6) (w 0xce4bf808506ca 0x3041af895d1431 0x25c04d8a0b074e 0x2fbc5e4404180a6))) (q (q (w 0x2344020807f020e 0xebc0e3826d0066 0xe54029844714ee 0x1b3400580090026) (w 0x1d24488862d0d02 0x10c39f874b0e82 0xec29282130002 0x174c43d878f0b96)) (q (w 0x22bc05887fd0886 0x1345a1401389be 0x282c1c580988067 0x1d2c3168053025a) (w 0x110c38b87490d9a 0x4c0e7403b8b96 0x10617887ba8027 0x102024c13b0a95))))) (q (q (q (q (w 0x7fc00440138026 0x25e0fa8008809b 0x2204cc2670011 0x994004409b84c2) (w 0x39e48c80088197 0xa72080c25504a1 0x954036410d84aa 0x43e14a800880db)) (q (w 0x22093c24d0011 0xa44004406b80d6 0x1a60348008825b 0x22098c9990011) (w 0xcec004416f868a 0x6062bd800882f7 0x220c3c6a50011 0x2864004418983da))) (q (q (w 0x6a612a81c2834f 0x2207dc0fb0011 0x1e6400441b38ede 0x6de1038008836b) (w 0x220e1c48f0011 0x9542a9414b8296 0x73612a89a28393 0xfc2004c0390011)) (q (w 0x3b43964039809a 0x4c401c82ca809b 0x73e53a84170073 0x3561b680d51425) (w 0x3261f480c90809 0x1ff20b4c5cb02d1 0x76413441d38162 0xf606b8af1007a)))) (q (q (q (w 0xc5c0efc2f30231 0x7960d2816a83c7 0x69a0f4c14b10d9 0x21520f6c2b701ca) (w 0x200c11b845505ca 0x7d6440868105de 0x574547878b0fc1 0xbcc015415d8fc6)) (q (w 0x262a015c7e302ba 0x6e425680810382 0x14441d9802d08da 0xb601582fb03e6) (w 0xf9c21b8bbf023d 0x1f544d9874315f2 0x278c32a862b1212 0x1a4c348858d1222))) (q (q (w 0x1a0c51887cf0d1a 0xbcc08c80d714da 0xac3e4879f0f9a 0x1f7401687d90a5a) (w 0x1bb2040c2fb0f86 0x1dac12e84b10302 0xc7c547811f92f6 0x4643ad81730fc2)) (q (w 0x2043e9802d0fc6 0xbf417682f30056 0x42c98a3e8057 0x15fc0bb87e2805b) (w 0xccc53787c88103 0x17c39f89110652 0x1f8a0aec02b0fbe 0xb0411541738672)))))) (q (q (q (q (q (w 0xdc420441c18266 0x219416185f50ad6 0x14411b8233165e 0x1f74307827b139a) (w 0x192c004812117fe 0x114c19786af0d7a 0x29bc2bf808b02f2 0x1f2400082130a8e)) (q (w 0x1f843ae87e30322 0x1a0439f89110266 0x1d044bf89050e96 0x149402f87470db2) (w 0x1f0c0ae802b0fbe 0x1f22004c1c10f96 0x12c419b816f0036 0x7043e587e30672))) (q (q (w 0x18b40c584430256 0x1e7c06b805f0e96 0x4cc3f080a30356 0x146004802b0fbe) (w 0x24028860f0161 0xac3ef81330fc2 0x2609987e1063e 0x1f7a028c2ef0f85)) (q (w 0x4cc3f0802b13b6 0x1f2c2bf81768117 0x1f0c3e4800d0002 0x22c17782e500be) (w 0x4cc3f0802b0fbe 0x263f180090f8e 0x22e19286a9076d 0x1f8a051c1330fc1)))) (q (q (q (w 0x9740c0415d8322 0xc7c0c0817a82f3 0x18243b5825d0962 0xce400487dd0c1e) (w 0x4cc3f083170f96 0x7063f1802b0fbe 0x1f8418c81cd0f95 0x1bb20ffc7e30266)) (q (w 0xce4258860902f2 0x80e641809302f3 0x81e0ff81c10f8e 0x14c20f83db074d) (w 0x172c3238b4b087e 0x1f0c3e7835f0f3e 0x164427982f10f92 0xecc1728115008e))) (q (q (w 0x15642b2855d0fb2 0x1f1c00487cd0eba 0x1d24366873f1222 0x17945af81ff0382) (w 0x183c02f87410ea2 0x1f8401587df0fba 0xc02840478266 0x241fc81210336)) (q (w 0x4cc3f087dd0c1e 0x1f1c103802b0fbe 0xbc43cf40098382 0x11e40e087c70012) (w 0x1f2c2f280470bee 0x17c3a08751040e 0xac3ef87dd0c1e 0x142004c1330fc2))))) (q (q (q (q (w 0xac3ef80090a6e 0x1f8c0e087c70fba 0x11e17382d08013 0x1461ea83c70c25) (w 0x30d20cdc2b512b5 0x39600487d301ca 0x1f2c09383110ef5 0x3ac06f83170e52)) (q (w 0x1f4c17887c708c2 0xfbc3e941278012 0xfb424941c18012 0x1f1c1d987d50f92) (w 0x6642e385c90b96 0x243e9802b0fbe 0x47e0e6811e840f 0x171407281630e51))) (q (q (w 0x1d043a883ef0336 0xecc01587df00be 0xc640f681150bca 0x1f1c00487d30f96) (w 0x66e3f1811f151e 0x6c0c5843d0255 0x39409380fb0f3e 0x6ec0e084150182)) (q (w 0x17c3a5862d06ea 0x243e9802b0fbe 0x1f0a072c7c90faa 0x14417c851f13f6) (w 0x10e40c28c3b0f3e 0x1f2407287cf11b6 0xcdc0c881870faa 0x244c00487cd0672)))) (q (q (q (w 0x17c3a486cd0e7e 0x66c28e81ff040e 0x1463f1802b0fbe 0x2072c15d0335) (w 0xac3ef87c30102 0x1bb43f140018f92 0x43c04d80930962 0x1564072800103ee)) (q (w 0x60ff819b00a2 0x1f2417780270f85 0x43e5822b05ca 0x179c01587df00be) (w 0x605187dd0336 0x1f7c000813313b9 0x15bc3e440018056 0xca419c833f0f96))) (q (q (w 0x1f7c02f873f1222 0xc9c3f140518056 0x1f74000805d0f96 0x25c2bc809a8103) (w 0x25443f0831f021e 0xaf415d83090e52 0x1f2c00487d30102 0x2063ee800100ba)) (q (w 0xc3c04981790fc5 0x1f74000805d0f96 0x1f4c18f89a88137 0x20404d40e58012) (w 0x1743e5817301ca 0x8aa02ec7dd0002 0xb0400487d312a2 0x1f2c016811e8103))))))) (q (q (q (q (q (q (w 0x1d044bf8a6d0102 0x43ec87dd0d02 0x17c3a5805d0f86 0xb63f1802b0fbe) (w 0x173460b82850435 0xa9430a8b2d0ce2 0x204175879e8103 0xf242dc82c50046)) (q (w 0x31bc2578b3317be 0x1d7430789cd0aca 0x1a0449b80090f9a 0x17c3a0897f0e96) (w 0x1f7c3ec87dd0a52 0x17453687c30056 0x28c01687c90002 0x8c17287c68047))) (q (q (w 0x17601181ca805b 0x30418383e502e9 0x60c02883550842 0x1f5400d8181087a) (w 0x278c24c824904ba 0x1d444bf874b0c5a 0x15943e985290e82 0x2d2c178879f0c8e)) (q (w 0x240af82030f96 0x1f7462c87e10c1e 0x1f8c3ae80010fb2 0x1cfc48880230f8e) (w 0xac3ef85cb00be 0x1743e1802d0f92 0x144c10085a08103 0x6a04dc60b0afe)))) (q (q (q (w 0x26c0288351015a 0x9c2fb84790102 0xbc410187cb0bca 0xb43e485cb02be) (w 0x183c2b2805d0f86 0x1f1c3f18c590fc2 0x1f643ee85290046 0x1d1c3a886d90002)) (q (w 0x243e9805f0e82 0x1faa000c02b0fbe 0x13a2004cb27148e 0x86a00dc56508fa) (w 0x1bc0578b330cee 0x1d04340897f18ae 0x8e2b481d50e96 0x110c24b80591525))) (q (q (w 0x168401185dd0bae 0x215438787110e5e 0xa242b481d50a62 0x2304244848c804f) (w 0x10c40cc85c91076 0x8c2ee85d70a92 0x1c4445a872f0b42 0x15a414480270e1e)) (q (w 0x23a2013c1d50a62 0x18645bc402b85e6 0x21b42f2802d91ca 0x12543a087510296) (w 0x14601582ef1006 0x32422182f10f81 0x14c4440879b0036 0x1d043a8897f120a))))) (q (q (q (q (w 0xac1778803092a 0x186425a800108f2 0xac475805111ca 0x6ec3ca405188f2) (w 0x18ea02cc05107e2 0x16e42db84650206 0xf040ed847f02a6 0xd7c6378ad909c2)) (q (w 0x15940dd83ef0822 0x1f0406088e50c32 0x6240e181310002 0x14c4440879b035e) (w 0x12543a0875112fe 0x17601582ef1006 0x16407a8377039d 0x215402888eb00ba))) (q (q (w 0x694000405985ca 0x21b4001831b00bb 0xac30c82ef1006 0x11f4064801a80bf) (w 0x186402f814b0002 0x1e6c3e0844311ca 0x25fc48285311102 0x200c24a87410ea2)) (q (w 0xbc445a802b05de 0x23ac02880590037 0x4a40b840518266 0x130430c802d084a) (w 0xbc43e080330886 0x2874440879b06da 0x18b439f891110aa 0x2bc3a8874b0d02)))) (q (q (q (w 0x16e40ea84e71666 0x1d044bf8ae70b62 0x270c4758573092a 0x200c01580510a62) (w 0x18640af402d85de 0xac177880311ca 0x270c475802d00b3 0xb9446b805110aa)) (q (w 0x419184b2805b 0xb646b8051005a 0x8342578c0b16a5 0xbbc40181cf08f2) (w 0x16401340518056 0x186447282ef1006 0xa140fa40278056 0x41c081818f03ce))) (q (q (w 0x3cc4de8a0b0002 0xd7c1b480510182 0x18643a5862d1102 0x14c447285651666) (w 0x14c24a874112fe 0xac013802d1126 0x235c1fc82ef1006 0x282c0ab800080b3)) (q (w 0x2d4a040c0c101e6 0x1445248b6703ca 0x10340e384790102 0xb9442a805918de) (w 0x235c3e08a93004e 0x1d2c316802d1126 0x200c24a874112fe 0x186447283f905de)))))) (q (q (q (q (q (w 0x9e178802b11d6 0x6a028c573010d 0x25fc48282af08f2 0xbbc40184950e82) (w 0xac45a843f11ae 0x144213802d1126 0x9c45a82e5143a 0x23ac016889311ae)) (q (w 0x4cc01582ef1006 0x9e08588c08037 0x1e6c006800b03d1 0xbbc40184951102) (w 0xac09988eb0c32 0xe5402480268017 0x125400d88810f36 0xbbc401813311d6))) (q (q (w 0xac2218a1d10aa 0x198c01d8192804f 0xb6311861d0d8a 0x11e402f8c850295) (w 0x31c083802d1562 0x224c02989bd1416 0x6bc221800b004e 0x1e6c0798c27116a)) (q (w 0x1d2c340862d1102 0x424a8741120a 0x14dc09988eb0c32 0xbbc40187c111ca) (w 0x272016c8550056 0x241400d8a49169e 0xbbc40184950e82 0x69409988eb11ca)))) (q (q (q (w 0xac3e088b50886 0x4541448c168077 0x9c449803b038e 0x6c45a800b0766) (w 0x23ac24a874b0d02 0xbbc401802b0266 0x2e42a87c111ca 0xfc44de80c31125)) (q (w 0x5ac46080070212 0xac4005820d01ba 0xbbc40181a5005a 0x1f0430c80010036) (w 0x2154015813311d6 0xa045ab8144800f 0x157408b809906be 0x2d7c02985f70ab2))) (q (q (w 0x22d44498a9308f2 0x1ac0b1824703ca 0x17042f2800d0032 0x9140d3886d0e3e) (w 0x22043cd81150296 0x1d44482874b0d02 0x23ac30c84950e82 0x1f0447285370266)) (q (w 0xac401582ef1006 0x9c45a400b8036 0x29644498213041a 0x71c38f8c170466) (w 0x21b41598a4910ea 0xac400583190512 0x21540d280070182 0x12543a586810036))))) (q (q (q (q (w 0x14dc09988eb0002 0xbbc40187c111ca 0x1e17882e50056 0x1c00d83230229) (w 0x26f2005c13311d6 0x30c44980db13d6 0x2c22f83ef0692 0x1f0430c82e510aa)) (q (w 0x6c09988eb05e2 0x2d4c17788030056 0x4cc475800702a2 0x5c2c283d0801b) (w 0x2d042728b5f0aba 0x3446408a37172a 0x3445a844308fa 0x186417288550016))) (q (q (w 0x6c17887c111ca 0x1d44482874b0c5a 0x4cc47584950e82 0x1c01582ef1006) (w 0xa8c19088ea800f 0x23aa005c0071076 0x1c41d89c301a6 0x2003c00b0002)) (q (w 0x3a4000400b841a 0x5e0d08000801b 0x200dc2b50a89 0x80c003402781e6) (w 0xc843f587e70057 0x2ce2016c31b0646 0x25c038403b8332 0x16540034049836e)))) (q (q (q (w 0x16612b800680a3 0x20d4471805b115d 0x1c6304800680bf 0x20da02fc01300bd) (w 0x171c39a40818232 0x37408e40978a32 0x127a04dc17d0166 0x4b40bc409d8886)) (q (w 0x28e19c81a90dda 0x28c25881410ed5 0x2dc44840a38672 0x14a429a880111aa) (w 0x13dc00340ad8a6e 0xce4159896a8167 0x40798a40816f 0x138418d81c706be))) (q (q (w 0x22e42b28711098a 0x259c3a0897f0662 0x183c09080b710be 0xbd428e843d0862) (w 0x4840228443024a 0x3ea05bc2c1000e 0x672061c0930962 0xce419b89390862)) (q (w 0x2dc45d40c98242 0x48449c80f10ed6 0x10f42fe88bf0862 0x213205bc09d0692) (w 0x2dc022843d0192 0x254445f40458242 0x11621e809d008a 0x144c305409d8276)))))))) (q (q (q (q (w 0x2941e2837f0962 0x274c27b83910692 0x10c40228249013a 0xd4c0004045800e) (w 0x2de18c8868813b 0x21a2064c16b0001 0x8242b840d38636 0xe2072c0ed07de)) (q (w 0x1a01cc4130e76 0x28c00340e982ee 0x3b62d780068147 0x46a078c7070001) (w 0x1132079c43d0212 0xf8a081c3b300c2 0x174427541078142 0x45e1d982468217))) (q (q (w 0x88a08cc4451415 0x1a0c01e411b8a5a 0x47621b8486807b 0x1242043c5cb010d) (w 0x66414f411f886e 0x4a62e88298824f 0x2b209dc43d02d1 0x2ebc61640ad8a3a)) (q (w 0x1de1b280768283 0x9da079c5d101e5 0x17442ef41458866 0x54e57981828297) (w 0xb4a082c7b90209 0x66401441578ba2 0x57619f80068053 0x1a0b4c339000d)))) (q (w 0xd04003416b8a26 0x5d61a1800682e7 0x1a0bbc34d000d 0x182c00341798696) (w 0x60e303800682fb 0x2003c605000d 0x50c00041498292 0x287)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1277980),(1,544757697216916351233681203241),(2,122060287901856),(3,1949918),(4,102258474024989),(5,14832803868),(6,117108257234972),(8,10872832132),(9,116560380239984),(11,10805780508),(13,115460868956262),(17,7646748228577087122266223074975785),(18,138550545178669),(19,117110136283164),(20,3791545931733118128869704503130093097589088262),(21,12550840364),(22,92367365668893),(23,122060287844497),(25,89464347776934416151158801),(26,14228562004),(27,24483551959483569500528649),(28,8117540287061851013164),(29,100067638714487),(30,31133566480215799031472153),(31,4828252907569507753503134519829415295063326724),(32,12147621912),(33,13872496543862660702233),(34,8120901657),(35,9298203974168252039213),(36,6272654180269088088108),(38,959366237305085976),(39,933438224939442465862746030097),(40,190),(42,9740205143287027277828),(43,9740205152083120300036),(44,223),(45,995364245246484533),(46,1318940),(47,1135028616360304752),(48,1031441426146566246),(49,900803498022609028),(50,4722911475053365747753),(51,900812294652502148),(52,86321394720812),(53,86321126219820),(54,79174300631085),(55,10920972448372451778596),(56,1818814),(58,824242302813659160),(59,36574359961388218787110965),(60,8560307181928007909478),(61,38690090835186561940119593),(62,13872528070709319737369),(63,33851730937318614556082182),(64,12080578612),(65,544758907139080848615339663508),(66,69288544831580892699687180014222254086),(67,299614134230816770506826817577),(68,37783396483985288825479204),(69,32039338422156341715238940),(70,11678236816),(73,102816082649132),(75,4464598511229095051300),(76,1062946280089681964),(77,8117526759219196526743),(78,1810460),(81,187),(82,122060556402833),(83,20771236185315939186819436293623324678),(85,122060287942816),(86,76170444162448968681136233),(87,13134563722822712401961),(88,1384560),(89,14430150854),(90,122060555853971),(91,102262970974253),(92,117659959255191),(94,4203851097823055883895702097838971839959859206),(95,316949224417041256591032426537),(97,614075690361882348902841253932),(98,13872496525718638207017),(99,84628054382817221684649992),(100,990879888884989980),(101,1062942981554798636),(105,102262970974237),(106,7221379649562506678158899602989061),(109,990910129817174168),(110,120960709206164),(114,14295670937),(115,8707700969090300608556),(116,1949883),(118,183),(120,11678261276),(121,1022575046293113603128218140697),(123,381130873798179934303072853734262124519444),(125,74960411398609117427990572),(126,1697249090063535570950),(128,102266259726381),(129,71939535839743625263366246),(130,3813588059175486950821527250374838786812223492),(131,14027391117),(133,12617996333166656675859),(134,797232802831663149),(135,11879653420),(136,309516143387771241327747211289),(137,299617156656046260526568996889),(138,125906229436460),(139,1031434827734229094),(140,84629271813875194875027476),(141,111225898279995991528939561),(142,103064136238452171058913286),(143,38690090763120170735427609),(145,125908175773859),(146,14227767348),(147,26297272838392929216307208),(148,26297272838396777641426969),(150,11879702572),(152,99516742271020),(153,253),(154,10201563160),(157,36573843357957120254689305),(158,124824727087445609443172371),(159,1044959369504800839),(160,973114566983057902891163631620),(161,102815008776220),(162,8458074323888448950130793806766086),(163,16711885001),(164,10403078172),(165,513160432589508944064844662421438112931846),(166,98962019614745),(169,693273020065080053950293655572),(170,84628054130599149676175368),(171,3813566278777713033836862957217107513436184582),(172,1116992775226851369),(173,16712007893),(174,1564855),(175,316949224232519763310613471273),(176,13872496543862459277337),(177,63142974998999302412656333094153855098),(180,1564859),(181,16040452198),(183,102816619552812),(184,11513056557242434353785118213830916298129042027675590730258902662288424966),(185,1564847),(186,1564831),(187,12819325087),(188,12819325103),(189,435803255584167941280704667692),(190,15973728446),(191,10805829785),(192,11879563308),(193,1949886),(203,11678261401),(204,974901),(207,36574359835272035051053081),(211,1031423832416747564),(213,1319065),(214,1319057),(216,14430150806),(217,842266049990410284),(218,1031432078149599276),(220,70126036357782601903415398),(221,14564368585),(222,16711885013),(223,12482682909),(228,138550746390552),(231,8117526766917120065580),(233,917544),(235,4645216558143371571892739855777832),(239,2039860),(241,16711131195),(246,1031441424804110380),(247,125905155678252),(249,9187509989582472282214),(251,125905424130092),(252,10268573748),(254,1031448572972048517),(260,14564368537),(266,911161652310523872563188596781),(268,10847144907794593128457),(270,92919941062758),(271,96218610196582),(272,100616656707686),(278,15168086163),(279,1031443076219478164),(287,12544781313474604245012),(288,1116992225403764856),(300,8117364591142791118876),(301,1826975),(305,14967087265),(311,9150616484392421597304),(316,14027399313),(319,61151911447828160451754000649919266862),(326,1783494180170465346),(327,14832836817),(331,14564270233),(342,1032474637598514425730978979908),(344,125906229420180),(348,14564384969),(351,14564384921),(359,1026889441228529692),(366,107599010140682712871411717),(369,14564384981),(371,16913375277),(387,14967054497),(405,8449581680390569140357),(420,1810645),(439,1827031),(440,11953940561512800755716),(441,12147032088),(454,118210990497894),(455,14362935495),(462,163424709428498565612926271492),(463,120960776274080),(469,8781668110263303856294),(473,15369789542),(474,1765436344710070278),(480,13134568228071808999492),(482,122060556402848),(486,13134550210374026240036),(487,213862125764674),(489,973128469445687188617907683364),(495,122060556337312),(496,761200156045508710),(515,999920078052524192),(530,51509978324425546537373823031492870148),(549,302088503152099492075334344726),(552,120960239345817),(553,2324550987356571828230),(554,163424709428498568361369796612),(555,51509349569727833335590680667038547972),(556,16040583271),(557,122060287942801),(561,1062975420436652134),(563,12550824068),(567,421969742433686649593598532539770254524420),(576,107599010100150317097525289),(581,56494238589367620699950238495420882950),(590,15369674953),(598,1044959371652808806),(600,1425569),(603,89464680084040121072164881),(604,995414279334731878),(605,1396146124611698710),(615,12618536781614682906631),(636,1071980969417031782),(638,963836848227688473),(641,128108474212454),(647,128108473950310),(648,136904835899494),(653,36573991003988746660323369),(673,1031441426146426982),(674,115460667629670),(683,126946029179726178468823088),(685,316949828990609012000148881444),(687,16711753830),(689,84628054184646193965113349),(708,4169428086949006385193),(710,136903627710566),(712,1062975419631042662),(756,89464347821974261319671843),(781,14647012050793696116740),(786,963853891261898837),(790,3547417),(799,1026941675816788168),(800,3763523139640452431888),(803,11437512782895235981337),(809,302086991478316143573624832025),(810,3514649),(811,1135023666812846133),(823,3186983),(830,257507548283359593711190442004),(832,3547433),(835,26599504347338682325344261),(839,846786653651262990050518294553),(847,3547447),(848,36574359961388218787110948),(853,10737934385),(858,89070240825411),(859,770025001708277362223801901076),(861,14499591243684718878724),(870,3514697),(876,3481969),(881,124826203092707527279206455),(891,3514711),(902,125352446599209),(904,4722911477805097984036),(907,13872496543861586862121),(909,756693807639068712),(917,27038940065495941533316295137257773418283620417540),(920,11879653534),(923,117659958976631),(924,810737003167514676),(925,990910679572963476),(926,1116981777828708472),(929,12617996332616766644249),(935,1134996176338190460),(936,3416445),(961,125355600715879),(1021,1071982616738316390),(1049,7859150744447635071034),(1076,12483231802),(1093,125357748199465),(1110,2190757759251544686370865824809028),(1143,846844682090604492249562013718),(1147,3416373),(1151,93696104843582412627001375),(1154,3416405),(1156,3481957),(1157,118761685926086),(1160,3383607),(1161,3383655),(1162,15168135315),(1166,36573732681992429199761428),(1169,14020520861914041892972),(1178,89464237222574612355031048),(1179,3547445),(1180,963880281621602393),(1182,15168348338),(1187,124259109585043),(1192,2072789),(1196,2393542227302386202213211216969736),(1210,12544330953511867547668),(1212,120960776315028),(1215,3416421),(1218,89464680070535919931039782),(1220,102262970974261),(1222,1387138925356941332),(1224,8560320698775009566884),(1225,1062975417483559014),(1226,3088681),(1232,911187040011044241652587012137),(1245,89464679944430731848351769),(1246,38690090668519285766406164),(1257,954873080286224409),(1259,8560320698775009304709),(1265,3383639),(1282,102761941677051505598177305),(1301,11437373172956055093273),(1304,11363649243207575085076),(1308,13134568225872584024105),(1314,32644797613767974040444964),(1317,102265923805229),(1322,84628054391824420939399176),(1323,113643749955255696165109847),(1328,13872514559911377379369),(1329,125352715067437),(1330,103367511405016791560798230),(1338,990909029164671124),(1365,911162559152462532824600518697),(1375,113945095817803035383988232),(1376,9297974263098257735804),(1378,99517748903973),(1388,7708197101385844351988185783042116),(1392,128457186454244464937205808),(1405,7822230220408129495172),(1407,138555176222774),(1408,138546787582006),(1415,15168061595),(1417,12544182333624451440660),(1418,99517815881786),(1433,13134568226422339739683),(1438,12751994929),(1440,84628054184644544429195281),(1442,36573991008492346287743012),(1445,11437512782895236112425),(1446,7708157487304587219812791068827668),(1447,6896586310089920551600577051271188),(1450,127244054745455832122859556),(1452,89464348029139843910148101),(1459,125357748953229),(1477,1032473428561955796012945842181),(1483,84628054184644544429211665),(1486,881516071130456509336536031252),(1487,8449599694786998206597),(1493,2596457950851226167821371431362580),(1495,170428463505415),(1500,846786653429897556466059370521),(1519,107598567396306946577735716),(1520,116561655931021),(1524,102262634881053),(1529,623990696393527666154492207129),(1531,9150616484391481917560),(1534,109959283810345),(1536,900812292571865128),(1544,84628054382809525573066757),(1552,1603340847951945795),(1559,89464975272481545563455496),(1560,13872514559911041343529),(1569,9150544426797242687608),(1570,13208945173718607781929),(1586,89464348029142593159110664),(1590,13872514559911377379429),(1595,14020102025498220863580),(1602,89464680084042320296747013),(1604,9150427332657712267416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2070c0e10001 0x68c00040e381c6 0x3be0778000830b 0x2035c06b0001) (w 0x654000406980d2 0x5960b28000830f 0x53a000c1670001 0x54407c414f82a2)) (q (w 0x2940c3808c81f3 0x11640384151878a 0x11d41864007800e 0x15fc0be41678b8a) (w 0x63e2bf81828313 0x29520c8c3230015 0x2c20c41938876 0xd244bc4195801a))) (q (q (w 0x1e02c80068337 0x239a0cec0690001 0x57403840b7816e 0x5d40b9808c8343) (w 0x235404388908347 0x1eb20d2c8e71002 0x4ea0d4c9d3087e 0xd9445641af854e)) (q (w 0x16ac2d68199024a 0x7065b380c8836f 0x70e013800b0071 0x214a0e5c1c10329) (w 0x8620e6c2a105d2 0xb6c35c82710cde 0x24dc34f8371131a 0x299409386f90d0e)))) (q (q (q (w 0x35c1f381090252 0x4745898975027e 0x17241d983e701ae 0xb9c0da411d887a) (w 0x474459846306ea 0x20e417481cd10a6 0x20043cb87bf05de 0x224403c88bf0a6e)) (q (w 0x23541d985150a6a 0x200203cc51d0a52 0x200208ec53705f2 0x1aea093c53705de) (w 0x18c41f38a051626 0x2444c880571166 0x263409581c7003a 0xa8444888d512b2))) (q (q (w 0x195434c890511ee 0x7608484bb0d3a 0x35c459800b0159 0x20e408e87bf019e) (w 0x10f400e4057824e 0x7f4008401d8b96 0xae41c6890b07ea 0x20e402b801d117e)) (q (w 0x8741108853024e 0x4743df80790416 0x23541d988011122 0x14a428e85370a6a) (w 0x24c185401d8a2a 0x1e6189886a80af 0x14c0b089951269 0xaf415d87388123))))) (q (q (q (q (w 0x2b61b780708127 0x2b0208ec25b0e61 0x50c1864127856e 0x15e0bc80568253) (w 0x1caa094c1770251 0x4ae25b828b041e 0x1b64531818f0b41 0x212c2e58a610e8e)) (q (w 0xbcc469860f05ca 0x234417787f90512 0x2340c28354827f 0xacc02b81290302) (w 0x73c0dd81c08253 0x50e01381c30016 0x1c20b0c09d0005 0x5de1aa818104b6))) (q (q (w 0x60a02bc2b300ad 0x218c032817982d6 0x1fe4172884b00ae 0x234c468860f05de) (w 0x4fc0bb84b105e6 0xc6c07e8c1080cb 0x3fc0d888ab0886 0x191c5a582d9084a)) (q (w 0x1cfc3a589110c5a 0x1fe443c878914c2 0x68c04785cb05de 0x218c153813b1172) (w 0x234c032832902d2 0x2344172884b05e6 0x234c17787f90e1a 0xbc43db406585e6)))) (q (q (q (w 0x4cc46a406580ca 0x5a4038406580ca 0x4fe02c83c481fb 0x68c038418f852e) (w 0x7060d18354836b 0x1220e1c3ab09f1 0x12c2024c00f04a6 0x5a40bb41c782d6)) (q (w 0x2c13c863e839b 0x82400681ca83cb 0xb3c46a41cb8016 0x79e03288310266) (w 0x20c4099832111a9 0x732032c1e700ca 0x6820e3c0e9038e 0x2741e241e784b6))) (q (q (w 0xdac2f2808a83d3 0x25fc56c85f718ee 0xdbc05c408b8ea2 0x210205cc3c50272) (w 0x1de410803b00ee 0x122c1e7866903c1 0x13841e080210992 0xd942978b9d09ce)) (q (w 0x248c0644021887e 0x168c2bf81c28273 0xe7c1e283d706de 0x138c51c84c3013a) (w 0x70e2b4852d03b2 0x222c296855f11c1 0x4120f0c0650f06 0x172429880971666)))))) (q (q (q (q (q (w 0x10941ce8170812f 0x17a4119806f015e 0x25fc5c585cb0066 0x8c488862d0d02) (w 0x2d1439f874b0e82 0x22422185dd0ab6 0x8542b9860f0e22 0x14c40ea8b550e5e)) (q (w 0x183c2b28baa8047 0x1cc04a827e8067 0x156318872500aa 0x2bc273801f07a6) (w 0x1a044bf86d90472 0x146c3a587410e8e 0x172421a85db0d42 0x7e2b481d50a62))) (q (q (w 0x12037c3d70009 0x2544473407384b6 0xab423d8020812b 0xd94297890512fe) (w 0x17742f981b68043 0x110c01087410086 0x183c52b40218a5e 0x5c62bc8098820b)) (q (w 0x7d6083805907bd 0x239c0fec1cd1311 0x7fe040805d05fa 0x1ef40e681e310d1) (w 0x78e02e81ff0f7e 0x78c17982f10f79 0x20402e81fc83c7 0x191c5a5815283fb)))) (q (q (q (w 0x244432a8109086e 0x16343468693117e 0x2fcc06b88911462 0x200447388b3007a) (w 0x6640e6886903fa 0x78c02e80650102 0xe9c24c806e807b 0x51437986c90e86)) (q (w 0x223c234805306ca 0x22f421b87930242 0x5a4094406f8a5a 0x132437b81568253) (w 0x28ac329869d0d6e 0xf9c084844b086e 0x5141948176828b 0x1e4c43e805d072a))) (q (q (w 0x51403788e0828b 0x1ffc02e8065117a 0xf5c23c80a680df 0x1092002c005078a) (w 0x2a434c80670032 0x11e414781b7010a 0x110429685650242 0xb240b84019811e)) (q (w 0x60403480190192 0x19419481750346 0x14038803500ba 0x1e4c43e805d111e) (w 0xa9c2f2806f06de 0x78c01a812910d2 0xbcc3ff806511ce 0xae40f44005807a))))) (q (q (q (q (w 0x238200cc36f00ba 0x17940378019000a 0x239c0948869054e 0x78c01e82f3006a) (w 0xd540f38180800b 0xb94428401982ba 0x2c040fe803d85e6 0x7940e04005800a)) (q (w 0xf141cf825b0302 0x19e02e800b037a 0xe7c0b283b10171 0x82400681cb032a) (w 0xbfc037c00b00ba 0x19e02e814300ce 0x1602e80050032 0x4d200cc31f0101))) (q (q (w 0x66002801905fa 0x216040831f0009 0x82c48486d90385 0x28c433e81470d22) (w 0x2fcc06b82891122 0x200445981e111c6 0x77402e8019010a 0x2041508065000a)) (q (w 0x21618f88e68033 0x6600280810032 0x6417980a3016d 0xc7c57f4019800a) (w 0x2140408019000a 0x6401e80050102 0x2c0de813e8033 0x204042801900ba)))) (q (q (q (w 0x6e4165403d800a 0x2d9c20b8a750b7e 0x1b2042c54d071e 0x106413c82cb0062) (w 0xc60dd839f0e76 0xc444781110109 0x1ffc47388510f7a 0xbc406e80c905e6)) (q (w 0x2c01e802705ca 0x19402e80050032 0x660768852800b 0x34a01ec4b106a9) (w 0x26c1e2406d8056 0x1204dc36f0362 0xbcc04080a78642 0x71c62280e8816f))) (q (q (w 0x28c4346891317d2 0x4d406782ed10a6 0xbcc040800505fa 0xc7403280b71002) (w 0x2de00282f30102 0x29e05b80a711cd 0x26e17183490135 0x3fc08481b11179)) (q (w 0x29c03680808173 0xc8c05b88e7000a 0x1600280b711ce 0x20b415388ff08ad) (w 0x183c0bd82dd1046 0x25fc610873f1222 0x14c42e58a610e82 0x195c415406d8aca))))))) (q (q (q (q (q (q (w 0xdbc15f8150814f 0x5ec045806d08f2 0x60404782ff014e 0x5a40ba81a302e6) (w 0x183c02e85d30652 0x29843a0897f1842 0x159429882cd0b96 0x168412d818880db)) (q (w 0xd54053c2810302 0x15943a386d900da 0x1742e5860f14c2 0x11cc0a8406d8a62) (w 0x1a4064819d026e 0x5cc17f809d016f 0x17416685d30346 0x17c18b8258819f))) (q (q (w 0x1b40678355106a 0x5cc05b405f80ba 0x5dc036c05d0346 0x1fcc3f387a100b6) (w 0x14032805d00be 0x22a02fc2cd00ce 0xc3a0808b88f2 0x14c43078a610aca)) (q (w 0x172c17887ab0026 0xac01a82c100ba 0x194033805f06e6 0x208a02fc2cd000a) (w 0x33e0df80b78636 0x33c17f81ab0399 0x1402f82cd0ba6 0x35e0df8822819f)))) (q (q (q (w 0x169c0c083d700e5 0x6ac1048b3d06aa 0xc6c06b816905fe 0x29842b287470db2) (w 0xb342e585d30c1e 0x16405540738a62 0x1ea2088c2090157 0x33c01582f10636)) (q (w 0x274036405f80be 0x33e0d5806d82ee 0xbc441c8169037d 0x2b445f4129826a) (w 0x36606c891d086a 0x4a406c81111165 0x6ac1788839019e 0x19402f8801026a))) (q (q (w 0xc64411405f800a 0x33e0b4831f05e2 0x5a406783190f51 0x1cbc4d08450819f) (w 0x183c0448b5508f2 0x209c41a81d50a62 0x15cc18f8125010e 0xbc403780d980ca)) (q (w 0x152037c005059a 0xf4c11c80af05ba 0x1d04397868112fe 0x15cc5308b550e96) (w 0x29143dd81d50a62 0x1ec404383550502 0x1740ea85730b96 0x291404240558f56))))) (q (q (q (q (w 0x37406482810062 0xc7c3d2802706aa 0x33c03780550016 0x15cc16685d300ba) (w 0x19402f81d5000a 0x15630780be8063 0x49423e80890025 0x1940ea831f01b2)) (q (w 0x15418f81f880df 0x1942e5806f07f2 0x2243dd406f800a 0x1eea042c1d508fa) (w 0xc4037808500aa 0x19402f80050b96 0x15618f87e68063 0x17c01887a105e2))) (q (q (w 0x1be0d5818e8063 0xa5c03784b9117d 0x174c45981a5003e 0x15a4144813510fe) (w 0x2004032805f0b12 0x6ac08880050062 0xc44718031026a 0x20f418b8820803f)) (q (w 0x542018c16902ba 0x159402d8077052e 0x19c427825b108a 0xbac0c0812d1042) (w 0x14032803106aa 0x2082018c2f10356 0xc4178832105d6 0x15945aa85568063)))) (q (q (q (w 0x96c3dd817d0c1e 0x16e29882810302 0xc8402fc05d06a9 0xb943d281d900b6) (w 0x19401887a702ba 0x1e82018c01f000a 0x214a02dc7e905d6 0x16c018813505d6)) (q (w 0xbc44104031803e 0xc400f831f0392 0xc7c17287a480b7 0xc400f805b0f4e) (w 0xbfa00cc01f0032 0x4842e9801f8582 0x16e2e982fe8063 0x19c092808b0005))) (q (q (w 0x68c0d681690c1e 0x1594298897f1842 0x424477407780ca 0xdbc42f843d010b) (w 0x34401940878932 0xce298844308fa 0x42402981551379 0xb8c0dd885f10b2)) (q (w 0xcc01a804508b6 0x18b403b831b010e 0x1d2c3a0891113c6 0x4842e58a610e7e) (w 0xca401880650c1e 0x1f2043c1a302d2 0x19c03b81250e82 0x183c03285310242)))))) (q (q (q (q (q (w 0x21c41e831b0062 0x64090816900b6 0x2b843a3405b800a 0x110c12d85dd02fa) (w 0x17c09282810302 0x1de032853100ce 0x84407b80c10071 0x3cc0c58263060e)) (q (w 0x60442f8355087a 0xac24c825b06de 0xa040b5803c8073 0x5f42bf85a100f6) (w 0x3084599831b0072 0x1d1c316897f0db2 0x1cc39f874b0e82 0x183c29885cb14c2))) (q (q (w 0xc6c41e40398aca 0x49401c88210056 0xc402d80770066 0x1594002860f0032) (w 0x9cc01b403180ca 0xf342d385a102da 0xa040c0898518ca 0x17c397868112fe)) (q (w 0x2d54044874b0e82 0x14c40ec8c310642 0xf2019c5650c1e 0xc6c06b803782de) (w 0x1d1c36c80a700be 0xb94019814d0bba 0x183c2b2803102ba 0x6400280650a62)))) (q (q (q (w 0xce00988348063 0x1fc5ac887b0849 0x219c15386471696 0x1d2c4888681175e) (w 0x172c02285db0e7e 0x23c0b483290a62 0xe6032884f0346 0x12c402b80c31911)) (q (w 0xe4028403d86aa 0x64002803101da 0x57404287e88063 0x17a01cc43d0652) (w 0x24444f18039005a 0x1fd421e81050e7e 0x126412d836f0302 0x1fbc15c802e8073))) (q (q (w 0x1fd403381250042 0xa9c09d83170636 0x5740d187eb0fd2 0x1d843f6832902d2) (w 0x19401c85650a52 0xbe18d87ea8043 0x1b64053805f007a 0x1fa42e58c6d0e8e)) (q (w 0x14a430781210ba6 0xe401081a10aca 0x1401881d300ca 0x8c0af40218032) (w 0x57442b8771107a 0x183c18c828902d2 0x1cbc08d857f0306 0x8e0ea860f16aa))))) (q (q (q (q (w 0x24444278a2b1175 0x13f42ed8b450e7e 0x8c0ea85310ae6 0x5741b787370652) (w 0xb8c0c880a48063 0x4ec41a88bb0026 0x15cc5a2884f063e 0xc402281d50a62)) (q (w 0x8c194815d0346 0x10842db84808063 0x1cfc3a089e312fe 0x22ec21e81090bb6) (w 0xdbc39b8531109e 0x1c403280230932 0x20d2018c0650062 0x194011831f05ca))) (q (q (w 0x1400c80210062 0x138c0138ac48047 0xacc21085b7005a 0x1fac3f989e312fe) (w 0x47c39f87410fce 0x14a4636831f0632 0x10f42e585730c1e 0xdbc3fa81d30212)) (q (w 0x3f43f5402d8932 0xb6032802d0632 0xb43f482e500a9 0x6400280210046) (w 0x21ac2b1846e8043 0xd5401e8b970316 0x23bc085832900be 0x1d2c48889e30c5a)))) (q (q (q (w 0x10f408485db0e7e 0x96c1b78181117e 0x21fc09085d30932 0x8e42985cb1002) (w 0xb607f81b11165 0x109416c81db01aa 0x22fc488890512fe 0x176c09d873f0e82)) (q (w 0x21ac0478045054e 0x21fc19481690346 0xc603885cb0a62 0x19429888530046) (w 0x6400280211002 0x17c01b81be8073 0x20e40ae825b0302 0x684010803905ca))) (q (q (w 0x16dc04b40378072 0x15a4642809117be 0x1cfc4f181d50512 0x1d044bf874b0d02) (w 0x1724298843d0bb6 0x12641b788bf11c6 0x84400806510fe 0xde01b8019000a)) (q (w 0x684400803110a5 0x1400c8021006e 0x53c23b400580ca 0xd241f7819b016a) (w 0x86239819c8033 0x1a4398857901cd 0x2a411d81708063 0x5cc018403780d2)))))))) (q (q (q (q (q (q (q (w 0x140b481750346 0xc600281691496 0x14113831b0011 0x26028803102d2) (w 0xb2018c2fb11cd 0x24dc48282d90052 0x1cfc3a587411222 0x11413c85db1122)) (q (w 0x14a409d88bf006e 0x172c43f87970162 0xbe43df80650062 0x1417788390542) (w 0xd440d183290012 0x5a403c81bf069e 0x2400282ef1072 0xba4004885300a2))) (q (q (w 0x322002c133000a 0x17a004c19d15f6 0x1e9a014c071023a 0x5041da402d80ea) (w 0x3c41aa403188a6 0x5e42bf82150502 0x168201bc16901d2 0x3a40cb857f167a)) (q (w 0x1ce201cc16902f2 0xb201ec0df01d6 0xbbc410402d8b96 0x12c1d140518fd2) (w 0x15626c80048097 0x1c6a02bc49d0009 0x9c15881cf06f6 0x75a02dc1ed05de)))) (q (q (q (w 0x19600280610376 0x208c1948535035d 0x73407d882d104e 0x174028805b0242) (w 0x14090800b01b6 0xa60b4802880b7 0xda033c7e71046 0xbbc3f787eb0a6a)) (q (w 0x1b6402d831900ce 0x19449c85d90e8e 0x1442e5800b01b6 0x1460e9860f0242) (w 0x20b424c83e50d1d 0x24c05680710b8a 0x278c18d882302d2 0x143c4eb85d90e7e))) (q (q (w 0x20843f3814d0076 0x16e002860f0766 0xc8c177802b005d 0xbe0e9805100b6) (w 0xbc04082ef0ffd 0x1460908158805f 0x4bc066818d0061 0x4240c98b97017a)) (q (w 0x1d2c316873f1222 0x58c008403180a6 0x1840fa405b8bca 0x2c013805d0192) (w 0x13c05e4027800a 0x2cc0d8838301fe 0x24445a580311176 0x172c38b80530e7e))))) (q (q (q (q (w 0x1e3c5fe888d10ce 0x18402280a3109e 0xd245cf404f800a 0x140d38b1500cb) (w 0x4540f681a700b6 0x151202dc0050562 0x3d41f78833162a 0x1d44191805b0636)) (q (w 0x14dc30785dd0e82 0x9c02780a3008a 0x1cf2013c02f00a2 0xac40f681a700ca) (w 0xfbc00d404f800a 0x13ca00dc04f1886 0x904027c37b05ce 0x1400d83b30596))) (q (q (w 0x2fdc137894680a3 0x14600283b300a2 0x40c0e2816b0201 0x25640f882b50416) (w 0x6c02880c11886 0x22f4153843b0ba2 0x223c04d886900a6 0xecc05c80610146)) (q (w 0x20400288510242 0x1d3a00dc02f004e 0x7b409881a700ca 0x49c2e24027800a) (w 0x9c07a802f87de 0x9e00288390766 0x24f2023c0470009 0x49a028c0050766)))) (q (q (q (w 0x141d98051009e 0x13c102802e809f 0x1441c83b3004e 0x20c203401b8036) (w 0x34005816508e6 0x8ba006c1ab0412 0x150c23081ef007a 0x24c05b4027800a)) (q (w 0x3402885c30656 0x3600280270412 0x11c0f5803d0335 0x9e00282090a1e) (w 0x1d1c41186d90071 0x15b453085370632 0x9c3f388350c1e 0x1e94040803b001a))) (q (q (w 0xad449e400d8036 0x1d043a8805b009a 0x1043d0860f14c2 0x1401683b305de) (w 0xc6405187a8804f 0x6c17887bd004e 0x3943df400d801a 0x3b400d800d1072)) (q (w 0x6e0fd8004801b 0x12013c4f30009 0x2d3c002402d93ae 0xe61958004805f) (w 0x1201ec5110009 0x140c00240418a86 0x13e2c88004809b 0x12028c3b30009)))))) (q (q (q (q (q (w 0x1fec002405b9326 0x1ce287800480cb 0x12030c0610009 0x45c00240758246) (w 0x1ee0f9800480ef 0x1203ec1150009 0x7dc002407f834e 0x15602a812a800b)) (q (w 0x8f2006c1df0019 0x614031808d043e 0x2c0a48165030e 0x1cc0878051005a) (w 0x7444dd406381c6 0x2165fe8c008107 0x12b202dc2e700b5 0x1cc016806307c2))) (q (q (w 0x2c06d82ff071e 0x53a005c04100a2 0x1c423b81750176 0x24f41a4805908ce) (w 0x144039802d07de 0xb04190800a80c7 0x21e006831f001a 0xb04044c00505fd)) (q (w 0x3418f8087001a 0x245435a40878bce 0x1fb403981b3005a 0x1b3442b83a300a6) (w 0x176439f87490dc6 0x11443d860f0a6a 0xd64028804110de 0x172c1ae835706b6)))) (q (q (q (w 0x1400f8824805b 0x1eac43e802d00fa 0x2afa002c087107e 0x7e38b853b00a6) (w 0x11400f805b0fd9 0xd642f3804110de 0x21f441f85cb06ae 0xb600280870f56)) (q (w 0x21bc022801f0fd9 0xc7c41280610036 0x20fc2e58005005a 0xd641ab887d0f56) (w 0x18c17f4005810e 0xb0404482c10016 0xc74014886a8017 0x1a0404188010626))) (q (q (w 0x238c00e85db0e96 0x15c44880450016 0x1efc429800d0b96 0x1404a8951000a) (w 0x2c4a8887e8017 0x56a002c0ed000a 0x42002c005007a 0xfbc48a80750072)) (q (w 0x3610f80648017 0x2c0bf8019002d 0x14410480ab00b2 0x6e40274005800a) (w 0x2e028804d071a 0x32c007812d04a5 0x9c5f0837d0132 0x32007c00500a2))))) (q (q (q (q (w 0xaa40a5400d82d6 0x5e39f89e302ae 0x3a00cc04d008d 0x59a007c07d0ab2) (w 0x7e028801b82d2 0x22005c2e70015 0x68c0348049013a 0x3c400280fb02ea)) (q (w 0x19a004c029001a 0x292a006c8390632 0x2400680790052 0x2617c8029044e) (w 0xb5a006c3670095 0xaa410785e90d56 0x6040d1805e804f 0x8602e825b0042))) (q (q (w 0xa602e806d05fd 0x1d1c41186d9006d 0xcc53085370632 0x1f9c01d80050052) (w 0xf12016c0091072 0x1ba019c05d0042 0x74408987bf013a 0x2004471801d0542)) (q (w 0x1418f88b310a6 0x32404f810c8073 0x17c04e80c102f2 0x24dc435898d02d2) (w 0x3140e8874b004a 0x22cc42988911002 0x1740148039063e 0xb400480050076)))) (q (q (q (w 0x5e425881cc8013 0xc6c41181690646 0x21aa012c0091072 0xc741908315038e) (w 0xbbc004c009004a 0x1dc1168010804b 0x6740da401180a2 0xad45878059013a)) (q (w 0xa602e80510022 0x1ea40018017047d 0x20f43f5885f10ae 0x278c482801f099e) (w 0xc6439f8741162a 0x2c39b86250bb2 0x183c1ca80770052 0x17400280350026))) (q (q (w 0xadc070807e802f 0x3bc0358138803f 0x7c3f5871b0bca 0x4c307800f02c2) (w 0x3e015805d000a 0xf7c0838b0f0001 0xad404e805d0042 0x1d043a88051001e)) (q (w 0x4c30780850bba 0x3e00280350352 0x31c30d828d0bed 0x14c642847907b2) (w 0x172c0018aab004e 0x1fac42b87710f52 0xc6401b8859107a 0x1d4436c800f0ada))))))) (q (q (q (q (q (w 0x1d1c488862d0d02 0x177439f874b0e82 0x17400b80850352 0x1401a80130c1e) (w 0x5407c81308007 0x3e00280770022 0x1ea4068802f1699 0x1d0448287510636)) (q (w 0x3c04281a90bba 0x183c028807d0056 0x1401a847d0026 0x9400480030646) (w 0x152001c00905e2 0x31c1d3864106ce 0x11a4029819f0836 0xf7c019889107ae))) (q (q (w 0xb0402e809d0052 0x8c221887f0f2e 0x1b343a586810c5a 0x24445a586470e92) (w 0xbc409a80430e7e 0x144598013003a 0x20042e5802b10d6 0xc429800905de)) (q (w 0xca459e82368023 0x1904006842508aa 0x46402980310316 0x34409e8b411122) (w 0x191c5a58011001e 0x244431686810d9a 0xa9c39f874b0e92 0x4d443584430086)))) (q (q (q (w 0x1e5c45982f10056 0x14009801d10fe 0x2417788010b96 0x2ee2006c00310a6) (w 0x2c0dc88bf0706 0x110c028804d0032 0x74021873f13c6 0x22cc42985cb0026)) (q (w 0xacc00d400b800a 0x5ac27c400f80a2 0x67c1aa8383021a 0x115404783db0346) (w 0x82c007886b0c8e 0x224402980c7185e 0x21fc028805d0016 0x1cfc48884430512))) (q (q (w 0x1d2c3408c850c5a 0x214c45985cb0086 0x4c00e82ef1002 0x2c448400f800a) (w 0x321400780d1007e 0x110c021874b0d02 0x172c459801d10fe 0xbbc40080050026)) (q (w 0xbc43df400b90a6 0x24001800d0016 0x5a44c440038266 0x204001805900e2) (w 0x2600188e70006 0x406482c7161d 0x1c41ef81a30142 0x14402e8059013a))))) (q (q (w 0x5a406940018012 0xc473805900e2 0x607681330002 0x400282fb00f5) (w 0xc17680008007 0xe 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h28 h30 h48 h58 h63 h92 h96 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3997,(R u1 Z5 1),(R u1 Z5 1)⟩,Z908,Z2135,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z319 71),(R Z4101 u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1182,(R (R Z2351 u45 45) u48 48),Z3515⟩,⟨Z494,Z1447,Z2619,Z3753⟩,⟨(R u71 Z740 71),(R (R Z1763 u97 97) u102 102),Z2807,Z3923⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4017,(R u1 Z43 1),(R u1 Z43 1)⟩,Z952,Z2193,Z3325⟩,⟨⟨(R u71 Z364 71),Z4126,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1239 57),(R u109 Z2412 109),Z3589⟩,⟨Z546,(R u30 Z1519 30),Z2654,Z3806⟩,⟨Z797,Z1841,Z2881,Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4038,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1034,Z2238,Z3390⟩,⟨⟨Z440,(R Z4146 u63 63),Z440,Z440⟩,Z1288,(R Z2487 u128 128),Z3644⟩,⟨Z626,(R u96 Z1588 96),Z2677,Z3859⟩,⟨(R u65 Z851 65),(R u37 Z1883 37),(R u121 Z2943 121),(R Z3959 u63 63)⟩⟩,⟨⟨⟨Z188,(R Z4058 u48 48),Z188,Z188⟩,(R Z1124 u94 94),Z2264,Z3470⟩,⟨⟨Z472,(R Z4162 u120 120),Z472,Z472⟩,Z1384,(R Z2562 u58 58),Z3691⟩,⟨Z696,Z1723,Z2758,Z3899⟩,⟨Z885,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4001,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z914,(R Z2142 u58 58),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z328 71),(R Z4107 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1195,(R u109 Z2361 109),Z3546⟩,⟨Z503,Z1490,Z2627,Z3773⟩,⟨Z754,Z1788,(R Z2831 u63 63),Z3927⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4023,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R Z2219 u123 123),Z3335⟩,⟨⟨Z386,(R Z4133 u48 48),Z386,Z386⟩,(R u57 Z1250 57),(R u109 Z2420 109),Z3604⟩,⟨(R Z567 u28 28),Z1553,Z2658,Z3823⟩,⟨Z802,Z1846,(R u57 Z2919 57),Z3944⟩⟩,⟨⟨⟨Z155,(R Z4043 u48 48),Z155,Z155⟩,Z1050,Z2251,Z3424⟩,⟨⟨Z447,(R Z4150 u48 48),Z447,Z447⟩,(R u92 Z1328 92),(R u57 Z2497 57),Z3653⟩,⟨(R u109 Z632 109),Z1592,Z2689,Z3863⟩,⟨Z865,(R u37 Z1910 37),(R u57 Z3002 57),Z3963⟩⟩,⟨⟨⟨Z287,Z4062,Z287,Z287⟩,(R u7 Z1135 7),Z2273,Z3488⟩,⟨⟨Z479,(R Z4166 u63 63),Z479,Z479⟩,(R u96 (R u92 Z1425 92) 96),Z2577,Z3708⟩,⟨(R Z703 u94 94),Z1728,Z2766,Z3903⟩,⟨Z892,(R u57 Z2074 57),(R u30 Z3162 30),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R Z2164 u122 122),Z3317⟩,⟨⟨(R u7 Z339 7),Z4112,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u96 Z1210 96),Z2368,Z3568⟩,⟨Z519,(R (R Z1498 u94 94) u125 125),(R Z2645 u123 123),Z3780⟩,⟨(R Z780 u48 48),(R (R Z1814 u97 97) u103 103),(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4028,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,Z2223,Z3352⟩,⟨⟨Z410,Z4137,Z410,Z410⟩,(R u121 Z1265 121),Z2465,Z3610⟩,⟨(R Z572 u28 28),(R (R Z1578 u32 32) u63 63),Z2662,Z3829⟩,⟨(R u1 Z814 1),Z1857,(R u57 Z2923 57),Z3951⟩⟩,⟨⟨⟨Z160,Z4047,Z160,Z160⟩,(R (R Z1073 u69 69) u117 117),Z2255,Z3433⟩,⟨⟨Z453,(R Z4154 u120 120),Z453,Z453⟩,Z1353,Z2511,Z3661⟩,⟨Z652,(R u96 (R u92 Z1638 92) 96),(R u37 Z2712 37),Z3874⟩,⟨Z875,(R u37 (R u7 Z1971 7) 37),(R u57 Z3015 57),Z3969⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4081,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1146 7),(R u109 (R u101 Z2313 101) 109),Z3500⟩,⟨Z484,(R u96 (R u92 Z1432 92) 96),(R Z2591 u122 122),Z3716⟩,⟨(R u7 Z710 7),Z1735,Z2770,Z3907⟩,⟨Z899,(R u121 Z2100 121),(R u30 Z3173 30),Z3988⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4013 u120 120),Z35,Z35⟩,Z940,(R Z2169 u122 122),Z3321⟩,⟨⟨(R u7 Z343 7),(R Z4118 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u96 Z1222 96),Z2382,Z3574⟩,⟨Z540,(R u30 Z1509 30),Z2649,Z3786⟩,⟨Z791,Z1825,Z2874,Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4032,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z996 u28 28),Z2231,Z3384⟩,⟨⟨(R u65 Z424 65),Z4141,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1274 121),Z2483,Z3632⟩,⟨Z594,(R u96 Z1583 96),Z2666,Z3835⟩,⟨(R u65 Z840 65),Z1869,(R u57 Z2927 57),Z3955⟩⟩,⟨⟨⟨Z180,Z4053,Z180,Z180⟩,Z1105,Z2260,Z3443⟩,⟨⟨Z459,(R Z4158 u120 120),Z459,Z459⟩,(R Z1364 u28 28),Z2541,Z3668⟩,⟨(R u30 Z671 30),(R u37 (R u1 Z1672 1) 37),Z2753,Z3895⟩,⟨Z879,Z2023,(R (R Z3075 u28 28) u58 58),Z3974⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4091,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1169 71),Z2329,Z3508⟩,⟨Z488,(R u96 (R u92 Z1437 92) 96),Z2613,Z3724⟩,⟨(R u7 Z722 7),Z1754,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3917⟩,⟨Z904,Z2117,(R (R (R Z3205 u122 122) u125 125) u128 128),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3998 u63 63),(R u1 Z6 1),(R u1 Z6 1)⟩,Z909,(R Z2138 u58 58),Z3257⟩,⟨⟨(R u71 Z320 71),Z4103,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1183,(R u109 Z2356 109),Z3521⟩,⟨Z496,Z1473,Z2621,Z3756⟩,⟨(R u71 Z742 71),Z1765,Z2810,Z3924⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4018,(R u1 Z44 1),(R u1 Z44 1)⟩,Z961,Z2194,Z3327⟩,⟨⟨(R u71 Z367 71),Z4128,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1242 57),Z2414,Z3601⟩,⟨Z548,(R u30 Z1520 30),Z2655,Z3816⟩,⟨(R u96 Z798 96),Z1842,Z2882,Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4039,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1041,Z2239,Z3401⟩,⟨⟨Z441,(R Z4147 u48 48),Z441,Z441⟩,(R u30 Z1305 30),Z2488,Z3645⟩,⟨Z628,(R u96 Z1589 96),Z2681,Z3860⟩,⟨(R u65 Z854 65),(R (R u37 (R Z1888 u5 5) 37) u45 45),(R u121 Z2944 121),Z3960⟩⟩,⟨⟨⟨Z189,Z4059,Z189,Z189⟩,(R Z1126 u94 94),Z2266,Z3472⟩,⟨⟨Z473,(R Z4163 u120 120),Z473,Z473⟩,(R Z1393 u123 123),(R Z2563 u58 58),Z3692⟩,⟨(R Z699 u94 94),Z1724,Z2760,Z3900⟩,⟨Z887,(R (R (R Z2060 u102 102) u103 103) u120 120),(R u57 Z3110 57),(R Z3979 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,(R Z2143 u58 58),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u71 Z330 71),Z4108,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1201,(R u109 Z2362 109),Z3550⟩,⟨Z509,(R (R Z1495 u94 94) u125 125),(R Z2641 u123 123),Z3775⟩,⟨Z758,Z1791,(R Z2832 u63 63),Z3928⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,Z973,(R Z2220 u123 123),Z3337⟩,⟨⟨Z387,Z4134,Z387,Z387⟩,(R u57 Z1251 57),(R u109 Z2424 109),Z3606⟩,⟨(R Z569 u28 28),Z1564,Z2659,Z3824⟩,⟨(R u96 Z803 96),Z1850,(R u57 Z2920 57),Z3946⟩⟩,⟨⟨⟨Z157,Z4044,Z157,Z157⟩,Z1051,Z2252,Z3425⟩,⟨⟨Z450,(R Z4151 u48 48),Z450,Z450⟩,(R (R Z1339 u94 94) u122 122),(R u57 Z2499 57),Z3656⟩,⟨(R u109 Z635 109),Z1594,(R Z2698 u120 120),Z3864⟩,⟨Z866,(R u37 Z1911 37),(R u57 Z3003 57),Z3964⟩⟩,⟨⟨⟨Z290,Z4063,Z290,Z290⟩,(R u7 Z1137 7),(R u109 (R u101 Z2304 101) 109),Z3491⟩,⟨⟨Z481,(R Z4167 u63 63),Z481,Z481⟩,(R u96 (R u92 Z1426 92) 96),Z2583,Z3712⟩,⟨(R Z704 u94 94),Z1729,Z2767,Z3904⟩,⟨Z894,(R u57 Z2080 57),Z3166,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,(R Z2166 u122 122),Z3318⟩,⟨⟨(R u7 Z340 7),(R Z4113 u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u96 Z1213 96),Z2371,Z3569⟩,⟨Z529,(R u30 Z1505 30),(R Z2646 u123 123),Z3782⟩,⟨(R (R Z782 u32 32) u48 48),(R (R Z1817 u97 97) u103 103),Z2863,Z3933⟩⟩,⟨⟨⟨Z87,Z4029,Z87,Z87⟩,(R Z992 u28 28),Z2225,Z3353⟩,⟨⟨(R u65 Z415 65),Z4138,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1268 121),Z2468,Z3611⟩,⟨Z573,(R u96 Z1580 96),Z2663,Z3830⟩,⟨(R u1 Z821 1),Z1861,(R u57 Z2924 57),Z3952⟩⟩,⟨⟨⟨Z161,Z4048,Z161,Z161⟩,(R (R Z1075 u69 69) u117 117),Z2256,Z3436⟩,⟨⟨Z454,Z4155,Z454,Z454⟩,Z1358,(R u121 Z2516 121),Z3663⟩,⟨(R u30 Z662 30),(R u96 (R u92 Z1649 92) 96),(R u37 Z2716 37),Z3875⟩,⟨Z876,(R u37 (R u7 Z1973 7) 37),Z3052,Z3971⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4085,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1148 7),(R u109 (R u101 Z2317 101) 109),Z3501⟩,⟨Z485,(R u96 (R u92 Z1433 92) 96),(R Z2592 u122 122),Z3718⟩,⟨(R u7 Z713 7),Z1737,Z2771,Z3908⟩,⟨Z901,(R u121 (R u109 Z2102 109) 121),(R u30 Z3174 30),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4014,(R u1 Z37 1),(R u1 Z37 1)⟩,Z943,Z2170,Z3322⟩,⟨⟨(R u7 Z344 7),Z4120,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u96 Z1225 96),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3577⟩,⟨Z543,(R u30 Z1510 30),Z2651,Z3789⟩,⟨(R u96 Z794 96),Z1831,Z2875,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4033 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1010 92),Z2232,Z3385⟩,⟨⟨(R u65 Z430 65),(R Z4143 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1279 121),(R Z2484 u128 128),Z3633⟩,⟨Z599,(R u96 Z1584 96),Z2667,Z3841⟩,⟨(R u65 Z843 65),(R u37 Z1873 37),(R u57 Z2928 57),(R Z3956 u120 120)⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,Z1106,Z2261,Z3446⟩,⟨⟨Z460,Z4159,Z460,Z460⟩,(R Z1365 u28 28),Z2545,Z3670⟩,⟨Z680,(R u37 (R u1 Z1677 1) 37),Z2754,Z3896⟩,⟨Z880,Z2030,(R (R Z3076 u28 28) u58 58),Z3975⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4095 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1171 71),Z2346,Z3509⟩,⟨Z490,(R u96 (R u92 Z1438 92) 96),Z2615,Z3746⟩,⟨(R u7 Z725 7),Z1758,(R (R Z2801 u117 117) u120 120),Z3919⟩,⟨Z905,Z2122,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3999,(R u1 Z10 1),(R u1 Z10 1)⟩,Z910,(R Z2140 u58 58),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z321 71),Z4105,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1189,(R u109 Z2358 109),Z3524⟩,⟨Z497,Z1484,Z2623,Z3763⟩,⟨(R u71 Z748 71),Z1773,Z2813,(R Z3925 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4020,(R u1 Z45 1),(R u1 Z45 1)⟩,Z964,Z2195,Z3328⟩,⟨⟨(R u71 Z369 71),(R Z4130 u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1245 57),Z2415,Z3602⟩,⟨Z550,(R (R u30 Z1521 30) u32 32),Z2656,Z3820⟩,⟨(R u96 Z800 96),Z1843,Z2884,Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4041,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1046 u5 5),Z2243,Z3403⟩,⟨⟨Z443,(R Z4148 u48 48),Z443,Z443⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2490 57),Z3651⟩,⟨(R u109 Z629 109),Z1590,Z2683,Z3861⟩,⟨Z859,(R u37 Z1906 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨Z190,Z4060,Z190,Z190⟩,(R Z1127 u94 94),Z2267,Z3477⟩,⟨⟨Z476,(R (R Z4164 u63 63) u120 120),Z476,Z476⟩,(R u96 (R u92 Z1421 92) 96),(R Z2565 u58 58),Z3696⟩,⟨(R Z701 u94 94),Z1726,Z2764,Z3901⟩,⟨Z889,Z2064,(R u57 Z3112 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4005,(R u65 Z21 65),(R u65 Z21 65)⟩,Z918,Z2145,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z4110 u120 120),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,(R Z1206 u32 32),(R u109 Z2365 109),Z3563⟩,⟨Z512,(R (R Z1496 u94 94) u125 125),(R Z2642 u123 123),Z3776⟩,⟨Z759,Z1799,Z2850,Z3930⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,Z976,(R Z2221 u123 123),Z3339⟩,⟨⟨(R u1 Z389 1),Z4135,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1253 57),Z2427,Z3608⟩,⟨(R Z570 u28 28),Z1565,Z2660,Z3825⟩,⟨(R u96 Z804 96),Z1852,(R u57 Z2921 57),Z3948⟩⟩,⟨⟨⟨Z158,Z4045,Z158,Z158⟩,Z1054,Z2253,Z3427⟩,⟨⟨Z451,(R (R Z4152 u48 48) u63 63),Z451,Z451⟩,Z1341,(R u57 Z2503 57),Z3658⟩,⟨(R u109 Z644 109),Z1595,(R Z2699 u120 120),Z3866⟩,⟨Z868,(R u37 Z1913 37),(R u57 Z3013 57),Z3966⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z4064 u63 63),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u7 Z1139 7),(R u109 (R u101 Z2307 101) 109),Z3495⟩,⟨Z482,(R u96 (R u92 Z1427 92) 96),(R Z2588 u122 122),Z3713⟩,⟨Z705,Z1732,Z2768,Z3905⟩,⟨Z895,(R u121 Z2093 121),(R u30 Z3167 30),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4010 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,(R Z2167 u122 122),Z3319⟩,⟨⟨(R u7 Z341 7),Z4114,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 Z1219 96),Z2374,Z3570⟩,⟨Z535,(R u30 Z1506 30),Z2647,Z3783⟩,⟨(R u96 Z787 96),Z1818,Z2868,Z3934⟩⟩,⟨⟨⟨Z88,(R Z4030 u120 120),Z88,Z88⟩,(R Z994 u28 28),Z2226,Z3359⟩,⟨⟨(R u65 Z418 65),(R Z4139 u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1270 121),Z2472,Z3613⟩,⟨(R u92 Z578 92),(R u96 Z1581 96),Z2664,Z3832⟩,⟨(R u1 Z828 1),Z1865,(R u57 Z2925 57),(R Z3953 u48 48)⟩⟩,⟨⟨⟨Z163,(R Z4049 u63 63),Z163,Z163⟩,Z1076,Z2257,Z3437⟩,⟨⟨Z455,Z4156,Z455,Z455⟩,(R Z1362 u28 28),(R u121 Z2523 121),Z3665⟩,⟨(R u30 Z664 30),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u37 Z2719 37),Z3876⟩,⟨Z877,(R u37 (R u7 Z1974 7) 37),(R Z3073 u58 58),Z3972⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4087,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1149 7),(R u109 (R u101 Z2320 101) 109),Z3505⟩,⟨Z486,(R u92 Z1434 92),(R Z2593 u122 122),Z3721⟩,⟨(R u7 Z714 7),Z1752,Z2776,Z3913⟩,⟨Z902,(R u121 Z2106 121),(R u30 Z3178 30),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4015,(R u1 Z38 1),(R u1 Z38 1)⟩,Z947,Z2179,Z3323⟩,⟨⟨(R u71 Z362 71),Z4122,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1231 u120 120),(R u109 Z2409 109),Z3578⟩,⟨Z544,(R u30 Z1517 30),Z2652,Z3792⟩,⟨Z795,Z1839,Z2879,(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1019,Z2233,Z3386⟩,⟨⟨(R u65 Z431 65),Z4144,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1280 121),(R Z2485 u128 128),Z3635⟩,⟨Z605,(R u96 Z1585 96),Z2675,Z3854⟩,⟨(R u65 Z845 65),(R u37 Z1876 37),(R (R u57 Z2929 57) u58 58),Z3957⟩⟩,⟨⟨⟨Z186,Z4056,Z186,Z186⟩,Z1109,Z2262,Z3449⟩,⟨⟨Z467,Z4160,Z467,Z467⟩,(R Z1366 u28 28),Z2551,Z3689⟩,⟨Z682,(R u37 (R u1 Z1678 1) 37),Z2755,Z3897⟩,⟨Z882,(R Z2033 u48 48),(R (R Z3078 u28 28) u58 58),(R Z3976 u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4097,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1174 71),Z2348,Z3512⟩,⟨Z491,(R u96 (R u92 Z1439 92) 96),Z2616,Z3750⟩,⟨(R u71 Z736 71),(R (R Z1760 u97 97) u102 102),(R (R (R Z2803 u102 102) u117 117) u120 120),Z3921⟩,⟨Z906,Z2124,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R Z3995 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4000,(R u1 Z15 1),(R u1 Z15 1)⟩,Z913,(R Z2141 u58 58),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z327 71),Z4106,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1194,(R u109 Z2359 109),Z3525⟩,⟨Z499,Z1487,Z2626,Z3769⟩,⟨(R u71 Z749 71),Z1787,(R Z2830 u63 63),(R Z3926 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R Z2217 u123 123),Z3331⟩,⟨⟨(R u71 Z370 71),Z4132,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1248 57),Z2418,Z3603⟩,⟨Z555,(R (R u30 Z1524 30) u32 32),Z2657,Z3821⟩,⟨(R u96 Z801 96),Z1844,Z2885,Z3943⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,(R Z1047 u5 5),Z2250,Z3408⟩,⟨⟨Z444,(R (R Z4149 u48 48) u120 120),Z444,Z444⟩,(R u92 Z1317 92),(R u57 Z2493 57),Z3652⟩,⟨Z631,Z1591,Z2687,Z3862⟩,⟨Z864,(R u37 Z1907 37),(R u57 Z3001 57),Z3962⟩⟩,⟨⟨⟨Z191,(R Z4061 u120 120),Z191,Z191⟩,(R Z1128 u94 94),Z2268,Z3479⟩,⟨⟨Z477,Z4165,Z477,Z477⟩,(R u92 Z1422 92),(R Z2567 u58 58),Z3707⟩,⟨(R Z702 u94 94),Z1727,Z2765,Z3902⟩,⟨Z891,(R u57 Z2067 57),Z3158,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,Z919,Z2158,Z3275⟩,⟨⟨Z334,Z4111,Z334,Z334⟩,Z1209,Z2367,Z3564⟩,⟨Z515,(R (R Z1497 u94 94) u125 125),(R Z2644 u123 123),Z3778⟩,⟨Z769,(R (R Z1813 u97 97) u103 103),(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4027 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,Z980,(R Z2222 u123 123),Z3351⟩,⟨⟨(R u1 Z398 1),(R Z4136 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1254 57),Z2463,Z3609⟩,⟨(R Z571 u28 28),(R (R Z1577 u32 32) u63 63),Z2661,Z3828⟩,⟨Z811,Z1855,(R u57 Z2922 57),Z3949⟩⟩,⟨⟨⟨Z159,(R Z4046 u120 120),Z159,Z159⟩,(R (R Z1072 u69 69) u117 117),Z2254,Z3432⟩,⟨⟨Z452,Z4153,Z452,Z452⟩,Z1352,(R u57 Z2506 57),Z3660⟩,⟨(R Z646 u69 69),(R u96 (R u92 Z1637 92) 96),(R u37 Z2706 37),Z3868⟩,⟨Z873,(R u37 (R u7 Z1962 7) 37),(R u57 Z3014 57),Z3968⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4079,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1143 7),(R u109 (R u101 Z2311 101) 109),Z3498⟩,⟨Z483,(R u96 (R u92 Z1431 92) 96),(R Z2589 u122 122),Z3715⟩,⟨(R u7 Z707 7),Z1734,Z2769,Z3906⟩,⟨Z897,(R u121 (R u109 Z2096 109) 121),(R u30 Z3168 30),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4011,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z935,(R Z2168 u122 122),Z3320⟩,⟨⟨(R u7 Z342 7),Z4116,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1220,(R Z2381 u102 102),Z3572⟩,⟨Z538,(R u30 Z1507 30),Z2648,Z3784⟩,⟨(R u96 Z790 96),Z1822,Z2869,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4031,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z995 u28 28),Z2227,Z3382⟩,⟨⟨(R u65 Z421 65),(R Z4140 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1271 121),(R Z2482 u128 128),Z3620⟩,⟨(R u92 Z588 92),(R u96 Z1582 96),Z2665,Z3833⟩,⟨Z833,Z1868,(R u57 Z2926 57),Z3954⟩⟩,⟨⟨⟨Z164,Z4051,Z164,Z164⟩,Z1103,Z2258,Z3439⟩,⟨⟨Z456,(R Z4157 u63 63),Z456,Z456⟩,(R Z1363 u28 28),(R u121 Z2529 121),Z3666⟩,⟨(R u30 Z668 30),(R u37 (R u1 Z1666 1) 37),Z2722,Z3881⟩,⟨Z878,Z2011,(R (R Z3074 u28 28) u58 58),(R Z3973 u48 48)⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z4089 u48 48),(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1165 71),(R (R u109 Z2325 109) u125 125),Z3506⟩,⟨Z487,(R u92 Z1435 92),Z2594,Z3722⟩,⟨(R u7 Z716 7),Z1753,Z2797,Z3916⟩,⟨Z903,(R u121 (R u109 Z2109 109) 121),(R Z3179 u58 58),(R Z3992 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4016 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,Z950,Z2191,Z3324⟩,⟨⟨(R u71 Z363 71),(R Z4124 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1235,(R u109 Z2411 109),Z3579⟩,⟨Z545,(R u30 Z1518 30),Z2653,Z3803⟩,⟨(R u96 Z796 96),Z1840,Z2880,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4036,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1023,Z2237,Z3388⟩,⟨⟨Z436,Z4145,Z436,Z436⟩,Z1282,(R Z2486 u128 128),Z3641⟩,⟨(R (R Z621 u5 5) u45 45),(R u96 Z1586 96),Z2676,Z3858⟩,⟨(R u65 Z849 65),(R u37 Z1880 37),(R u121 Z2942 121),Z3958⟩⟩,⟨⟨⟨Z187,Z4057,Z187,Z187⟩,(R Z1123 u94 94),Z2263,Z3469⟩,⟨⟨Z470,(R Z4161 u63 63),Z470,Z470⟩,(R u92 Z1373 92),Z2560,Z3690⟩,⟨Z689,Z1712,Z2757,Z3898⟩,⟨Z884,Z2055,(R u92 Z3098 92),Z3977⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4099,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1175 71),Z2349,Z3514⟩,⟨Z493,(R u92 Z1444 92),Z2618,Z3752⟩,⟨(R u71 Z739 71),(R (R Z1761 u97 97) u102 102),Z2806,Z3922⟩,⟨Z907,Z2126,(R (R (R Z3208 u94 94) u125 125) u128 128),Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
