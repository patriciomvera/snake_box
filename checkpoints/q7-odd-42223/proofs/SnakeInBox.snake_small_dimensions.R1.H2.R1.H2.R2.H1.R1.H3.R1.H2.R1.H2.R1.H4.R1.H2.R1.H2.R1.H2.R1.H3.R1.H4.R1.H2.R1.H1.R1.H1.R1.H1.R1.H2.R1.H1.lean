import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2391714 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114816699) (lf 155653) (lf 155653)) (node (lf 88521223381137) (lf 123157516910646) (lf 88521223381137) (lf 88521223381137)) (lf 106115288719513) (lf 14564384981)) (node (node (lf 11678236816) (lf 3408153) (lf 11678236816) (lf 11678236816)) (lf 56628540137507) (lf 1564735) (lf 140202699579551)) (node (node (lf 47832447000599) (lf 3293511) (lf 47832447000599) (lf 47832447000599)) (lf 90673421238057828838834188) (lf 1459212463857246212) (lf 57731273482279)) (node (node (lf 51131384569883) (lf 85772107743256) (lf 51131384569883) (lf 51131384569883)) (lf 1466419) (lf 15101206673) (lf 139654017663206))) (node (node (node (lf 4630814725) (lf 141304358756543) (lf 4630814725) (lf 4630814725)) (node (lf 87650737709102135901454371) (lf 125357211287616) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 94905178124558541550665770) (lf 14832853203)) (node (node (lf 14026940553) (lf 3178789) (lf 14026940553) (lf 14026940553)) (lf 1035923583082487970) (lf 106115691405495) (lf 141302345490653)) (node (node (lf 963870386419851410) (lf 3490133) (lf 963870386419851410) (lf 963870386419851410)) (lf 130304812884109) (lf 15436792007) (lf 7047274597)) (node (node (lf 121508719730837) (lf 98966515908636) (lf 121508719730837) (lf 121508719730837)) (lf 1482805) (lf 48933972369429) (lf 2007267))) (node (node (node (lf 1188972292932182020) (lf 3227907) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 29140078370853) (lf 126458870415456) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026797) (lf 6510321741)) (node (node (lf 29139004465171) (lf 3457325) (lf 29139004465171) (lf 29139004465171)) (lf 101716705222823) (lf 7084410014100092207262) (lf 1859683)) (node (node (lf 119307817394325) (lf 3424613) (lf 119307817394325) (lf 119307817394325)) (lf 7449468967) (lf 1044953874766004360) (lf 109412288176133265261609002)) (node (node (lf 6375858207) (lf 116559507521576) (lf 6375858207) (lf 6375858207)) (lf 9002857885867424759956) (lf 134704470204565) (lf 16443416757))) (node (node (node (lf 95117487743109) (lf 3195149) (lf 95117487743109) (lf 95117487743109)) (lf 125905692598437) (lf 4094074925) (lf 1008927827197329564)) (node (node (lf 117108525670547) (lf 3391803) (lf 117108525670547) (lf 117108525670547)) (lf 10994736881380318601250) (lf 106115557171361) (lf 13134568226422340206628)) (node (node (lf 10404369013426501148690) (lf 3252619) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35737416622121) (lf 100344827939109294114897932) (lf 7315497005)) (node (node (lf 53330676293663) (lf 1409068) (lf 53330676293663) (lf 53330676293663)) (lf 101717107859607) (lf 9076798002144061571270) (lf 16577650871)))) (node (node (node (node (lf 1335429) (lf 208915397443676) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 139650191573046) (lf 123705863938193) (lf 123705863938193)) (lf 101716973658265) (lf 14564384921)) (node (node (lf 3288473609) (lf 3195163) (lf 3288473609) (lf 3288473609)) (lf 10847144912193109418018) (lf 69823350956091) (lf 1144036915530088606)) (node (node (lf 10256777044239291965458) (lf 3244363) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 97318390292621) (lf 13758931077) (lf 108203214782563847118798886)) (node (node (lf 88521223397525) (lf 100065759117336) (lf 88521223397525) (lf 88521223397525)) (lf 3557187603) (lf 6107603027) (lf 974947))) (node (node (node (lf 10000375941) (lf 9445881521099733975230) (lf 10000375941) (lf 10000375941)) (node (lf 15235063971) (lf 117661971955796) (lf 15235063971) (lf 15235063971)) (lf 103916399648923) (lf 14967070875)) (node (node (lf 1543675923) (lf 3309863) (lf 1543675923) (lf 1543675923)) (lf 26940786663461) (lf 106115691372719) (lf 123709890961617)) (node (node (lf 48930482233365) (lf 3490135) (lf 48930482233365) (lf 48930482233365)) (lf 8707709976289488486540) (lf 15638077637) (lf 1621353597059760168)) (node (node (lf 8117414157133615939732) (lf 116558702215196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1387137825643986964) (lf 12544200349672429731908) (lf 2023651))) (node (node (node (lf 92919001325701) (lf 3318163) (lf 92919001325701) (lf 92919001325701)) (node (lf 29140078338053) (lf 1867876) (lf 29140078338053) (lf 29140078338053)) (lf 33539064504349) (lf 51132995575837)) (node (node (lf 29138736029701) (lf 3375413) (lf 29138736029701) (lf 29138736029701)) (lf 128104984289445) (lf 1581121) (lf 15772459235)) (node (node (lf 119309428007049) (lf 3228009) (lf 119309428007049) (lf 119309428007049)) (lf 12819243183) (lf 181426532859980) (lf 15906726059)) (node (node (lf 14966595743) (lf 126455112319016) (lf 14966595743) (lf 14966595743)) (lf 1499191) (lf 9002984002601856041108) (lf 974935))) (node (node (node (lf 112710479093893) (lf 3244303) (lf 112710479093893) (lf 112710479093893)) (lf 99517413499013) (lf 106115557187757) (lf 1826911)) (node (node (lf 117108525703317) (lf 3277119) (lf 117108525703317) (lf 117108525703317)) (lf 102816082649251) (lf 141300197695665) (lf 125909316706469)) (node (node (lf 102814874558611) (lf 3375485) (lf 102814874558611) (lf 102814874558611)) (lf 11215841098488869093392) (lf 14832738501) (lf 130307833233612)) (node (node (lf 35736342732817) (lf 105565196386356) (lf 35736342732817) (lf 35736342732817)) (lf 135802505322663) (lf 9076798002144061472918) (lf 966744)))) (node (node (node (node (lf 872488965) (lf 208914457788476) (lf 872488965) (lf 872488965)) (node (lf 123708011454617) (lf 123157785346106) (lf 123708011454617) (lf 123708011454617)) (lf 833265998702641304) (lf 15101272217)) (node (node (lf 5436219409) (lf 3391773) (lf 5436219409) (lf 5436219409)) (lf 100617059377319) (lf 69823350956079) (lf 53332555800609)) (node (node (lf 100615985504407) (lf 3457357) (lf 100615985504407) (lf 100615985504407)) (lf 130303739125925) (lf 125908377247941) (lf 131407143526599)) (node (node (lf 86322065875085) (lf 117657945423896) (lf 86322065875085) (lf 86322065875085)) (lf 12148170915) (lf 14698586323) (lf 1007699))) (node (node (node (lf 13221666949) (lf 141304358772929) (lf 13221666949) (lf 13221666949)) (node (lf 15235113123) (lf 1736788) (lf 15235113123) (lf 15235113123)) (lf 7010609527555859234970) (lf 1810525)) (node (node (lf 12013707411) (lf 3522857) (lf 12013707411) (lf 12013707411)) (lf 57727649128457) (lf 140200686117023) (lf 141302345474209)) (node (node (lf 10330573015638421438472) (lf 3244383) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3288719403) (lf 15637979273) (lf 15638241449)) (node (node (lf 2214846491) (lf 126454307012636) (lf 2214846491) (lf 2214846491)) (lf 103916265447589) (lf 12544200349672429617172) (lf 2056403))) (node (node (node (lf 10268844169) (lf 3449251) (lf 10268844169) (lf 10268844169)) (node (lf 95119098552483) (lf 2080894) (lf 95119098552483) (lf 95119098552483)) (lf 4094124061) (lf 123709890978005)) (node (node (lf 46731190509573) (lf 3506485) (lf 46731190509573) (lf 46731190509573)) (lf 8560118005452542083208) (lf 11806208975238779502624) (lf 15772442787)) (node (node (lf 7969822186296669536392) (lf 3211631) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16040452267) (lf 15705260236) (lf 15772442795)) (node (node (lf 12819095703) (lf 100067101294636) (lf 12819095703) (lf 12819095703)) (lf 11437260579116744491030) (lf 48934106587207) (lf 8523800631))) (node (node (node (lf 918828891648401540) (lf 3490065) (lf 918828891648401540) (lf 918828891648401540)) (lf 6641602578041397330052) (lf 103916399599773) (lf 12913288357382577635358)) (node (node (lf 99516339626117) (lf 3408193) (lf 99516339626117) (lf 99516339626117)) (lf 1053937981860438178) (lf 9445602264933595545776) (lf 9003074085041039229124)) (node (node (lf 120409073901723) (lf 3473789) (lf 120409073901723) (lf 120409073901723)) (lf 106114751783081) (lf 14832738445) (lf 1957999)) (node (node (lf 53330676293649) (lf 125356405981236) (lf 53330676293649) (lf 53330676293649)) (lf 9076653869361651925142) (lf 48934106603545) (lf 1040507)))) (node (node (node (node (lf 1409392645) (lf 14093884496544902398014) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 139650460008506) (lf 1335331) (lf 1335331)) (lf 34638710399003) (lf 6376087579)) (node (node (lf 11879456909) (lf 3522845) (lf 11879456909) (lf 11879456909)) (lf 127005338427555) (lf 69823216705583) (lf 12986944728738332016672)) (node (node (lf 118209782145171) (lf 3375445) (lf 118209782145171) (lf 118209782145171)) (lf 130304007577765) (lf 1026937276964839556) (lf 9076870068535266394278)) (node (node (lf 121506572230797) (lf 1245208) (lf 121506572230797) (lf 121506572230797)) (lf 12282388627) (lf 14698569875) (lf 679987))) (node (node (node (lf 13745036271621) (lf 3162371) (lf 13745036271621) (lf 13745036271621)) (node (lf 29139809902627) (lf 126458199326806) (lf 29139809902627) (lf 29139809902627)) (lf 9224218816401005428890) (lf 6241869853)) (node (node (lf 7748434236364146507923) (lf 3326251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 10920940892388331913224) (lf 140200551866543) (lf 9445746397716005191840)) (node (node (lf 119307280507029) (lf 3490145) (lf 119307280507029) (lf 119307280507029)) (lf 3154468903) (lf 972891882010476680) (lf 8255283307)) (node (node (lf 2080595991) (lf 98967321215016) (lf 2080595991) (lf 2080595991)) (lf 134702859460757) (lf 121510330785941) (lf 1728691))) (node (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (lf 125905692565667) (lf 35738221912093) (lf 123709890928797)) (node (node (lf 86321931657363) (lf 3424567) (lf 86321931657363) (lf 86321931657363)) (lf 32438613270563) (lf 106115691421857) (lf 57731139264581)) (node (node (lf 32437539397651) (lf 3342703) (lf 32437539397651) (lf 32437539397651)) (lf 8781505959783715651750) (lf 7315497029) (lf 7315742765)) (node (node (lf 1318945) (lf 117659287601196) (lf 1318945) (lf 1318945)) (lf 11437512784544503480342) (lf 103367511432038939215151174) (lf 17114783959))) (node (node (node (lf 148437157003280) (lf 3277079) (lf 148437157003280) (lf 148437157003280)) (lf 1368103) (lf 103915996946589) (lf 123710025162911)) (node (node (lf 6641530511650192507012) (lf 3547567) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 59926672416805) (lf 9445602263833815416992) (lf 9003074083391570215076)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (lf 106114751733905) (lf 184723389906960) (lf 1648386740300070958)) (node (node (lf 123705863954589) (lf 102266795671606) (lf 123705863954589) (lf 123705863954589)) (lf 106115288719541) (lf 53332287332377) (lf 8523833451))))) (node (node (node (node (node (lf 286725) (lf 16846250171) (lf 286725) (lf 286725)) (node (lf 106113677893785) (lf 125356540198966) (lf 106113677893785) (lf 106113677893785)) (lf 101717107875993) (lf 119311441764505)) (node (node (lf 1187857) (lf 3424537) (lf 1187857) (lf 1187857)) (lf 10846928735012546469922) (lf 35738356244535) (lf 1008928926708973726)) (node (node (lf 47832447049751) (lf 3342663) (lf 47832447049751) (lf 47832447049751)) (lf 90673421238059478307602444) (lf 1459221259950268420) (lf 61029942616103)) (node (node (lf 18143888187405) (lf 92369177608216) (lf 18143888187405) (lf 18143888187405)) (lf 3691421747) (lf 123159329734800) (lf 131407344877742))) (node (node (node (lf 10000343173) (lf 140204578693311) (lf 10000343173) (lf 10000343173)) (node (lf 11208532131) (lf 126456722931776) (lf 11208532131) (lf 11208532131)) (lf 94905178124558541550665754) (lf 16846135515)) (node (node (lf 11879587985) (lf 3211559) (lf 11879587985) (lf 11879587985)) (lf 1035927981531660455) (lf 106115691405487) (lf 123710025212065)) (node (node (lf 1253401) (lf 3539285) (lf 1253401) (lf 1253401)) (lf 6936768500368374268044) (lf 14027382981) (lf 57731273498665)) (node (node (lf 121508719730829) (lf 100066027552796) (lf 121508719730829) (lf 121508719730829)) (lf 11363464594523139899412) (lf 46734814781461) (lf 2007251))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528357437477) (lf 1835104) (lf 55528357437477) (lf 55528357437477)) (lf 35738222026781) (lf 53332555702301)) (node (node (lf 46732801122323) (lf 3522861) (lf 46732801122323) (lf 46732801122323)) (lf 128104984289447) (lf 9371810785588751483038) (lf 6913040483)) (node (node (lf 101715094446217) (lf 3457381) (lf 101715094446217) (lf 101715094446217)) (lf 7449600047) (lf 745549) (lf 16040960235)) (node (node (lf 10805829787) (lf 117659019165736) (lf 10805829787) (lf 10805829787)) (lf 9002839869819446395028) (lf 9003002018649834406084) (lf 2023543))) (node (node (node (lf 95118293082253) (lf 3326221) (lf 95118293082253) (lf 95118293082253)) (lf 99517145063557) (lf 4094074909) (lf 1008927827197264028)) (node (node (lf 117110136283283) (lf 3440955) (lf 117110136283283) (lf 117110136283283)) (lf 102816082665643) (lf 141300197728441) (lf 13134550210374361710628)) (node (node (lf 87421711769747) (lf 3449251) (lf 87421711769747) (lf 87421711769747)) (lf 35737416605737) (lf 14027432133) (lf 13429720636300764741676)) (node (node (lf 18143888220177) (lf 139649520484396) (lf 18143888220177) (lf 18143888220177)) (lf 105015642841255) (lf 8191327264458147414166) (lf 1144050110474928310)))) (node (node (node (node (lf 1335443) (lf 208915397443644) (lf 1335443) (lf 1335443)) (node (lf 123708011454621) (lf 105565599039546) (lf 123708011454621) (lf 123708011454621)) (lf 106115288604825) (lf 15101272277)) (node (node (lf 5435957257) (lf 3244315) (lf 5435957257) (lf 5435957257)) (lf 96218610196643) (lf 35738356211759) (lf 1843297)) (node (node (lf 87421443301523) (lf 3260747) (lf 87421443301523) (lf 87421443301523)) (lf 130304007577771) (lf 15369674949) (lf 108203214755541699262988326)) (node (node (lf 88521223397517) (lf 102264782405656) (lf 88521223397517) (lf 88521223397517)) (lf 3959873587) (lf 5704933395) (lf 974931))) (node (node (node (lf 11074117765) (lf 9445881521099197104318) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 123159530176596) (lf 11476983971) (lf 11476983971)) (lf 103916399583387) (lf 14698569883)) (node (node (lf 1812127763) (lf 3326247) (lf 1812127763) (lf 1812127763)) (lf 57727649128487) (lf 106115691372703) (lf 141302345474265)) (node (node (lf 10330573015638421454868) (lf 3490139) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 8707709974640019669132) (lf 14027366537) (lf 15638257893)) (node (node (lf 8117414157133615939724) (lf 117658213859356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11363464594523139899412) (lf 12544200349672429731860) (lf 2023635))) (node (node (node (lf 10268778629) (lf 3326211) (lf 10268778629) (lf 10268778629)) (node (lf 55528894341157) (lf 139653278580836) (lf 55528894341157) (lf 55528894341157)) (lf 4094124085) (lf 6241820701)) (node (node (lf 46730922074117) (lf 3391797) (lf 46730922074117) (lf 46730922074117)) (lf 6789194545579406164104) (lf 11806208975238779502624) (lf 15369789603)) (node (node (lf 6789122479188201341064) (lf 3309929) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16040468655) (lf 1794253) (lf 16040943843)) (node (node (lf 10671579287) (lf 1376296) (lf 10671579287) (lf 10671579287)) (lf 30239992635415) (lf 9003002017000365523092) (lf 974903))) (node (node (node (lf 112711552966797) (lf 3260687) (lf 112711552966797) (lf 112711552966797)) (lf 125906229502117) (lf 106115557187741) (lf 69825498701911)) (node (node (lf 99516071190661) (lf 3309887) (lf 99516071190661) (lf 99516071190661)) (lf 129204361715875) (lf 141300197695649) (lf 134706081112293)) (node (node (lf 120407060603027) (lf 3391869) (lf 120407060603027) (lf 120407060603027)) (lf 11215908654132681342992) (lf 15906480325) (lf 130307833233580)) (node (node (lf 53330676293661) (lf 116560312827956) (lf 53330676293661) (lf 53330676293661)) (lf 135801968320663) (lf 1777753) (lf 7919698008)))) (node (node (node (node (lf 1409359877) (lf 2089087) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454609) (lf 125356808634426) (lf 123708011454609) (lf 123708011454609)) (lf 864792845495894168) (lf 6376104027)) (node (node (lf 82209907429036952849055752) (lf 3440925) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 127005338443943) (lf 69823350956063) (lf 12986944728738600517712)) (node (node (lf 118208171548823) (lf 3178833) (lf 118208171548823) (lf 118208171548823)) (lf 103915460059277) (lf 117111747289221) (lf 131407143526567)) (node (node (lf 103914386186389) (lf 123155503644696) (lf 103914386186389) (lf 103914386186389)) (lf 12148170899) (lf 14295916691) (lf 1007667))) (node (node (node (lf 13221798021) (lf 17249059040) (lf 13221798021) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 139652204838996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9224227824150620029098) (lf 53332555817045)) (node (node (lf 10403111059) (lf 3195179) (lf 10403111059) (lf 10403111059)) (lf 10920688686960707141640) (lf 105015911309487) (lf 141302345441441)) (node (node (lf 88520954929301) (lf 3277151) (lf 88520954929301) (lf 88520954929301)) (lf 3288719399) (lf 15638077577) (lf 128108541542568)) (node (node (lf 2214846487) (lf 1277980) (lf 2214846487) (lf 2214846487)) (lf 101716973625493) (lf 121510599237843) (lf 2056371))) (node (node (node (lf 11342585993) (lf 3482023) (lf 11342585993) (lf 11342585993)) (lf 99517145063587) (lf 35738221977645) (lf 123709890977949)) (node (node (lf 46732801187861) (lf 3522869) (lf 46732801187861) (lf 46732801187861)) (lf 8560118009301034123400) (lf 1441187619047604256) (lf 1053968771944571042)) (node (node (lf 7969822190145161576584) (lf 3244399) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819226791) (lf 1679437) (lf 9224444023324234498218)) (node (node (lf 14966579351) (lf 102266124582956) (lf 14966579351) (lf 14966579351)) (lf 11437512784544503578662) (lf 48934106587159) (lf 7986798647))) (node (node (node (lf 918828892453707908) (lf 3178773) (lf 918828892453707908) (lf 918828892453707908)) (lf 8412490009117514285188) (lf 106115557138605) (lf 123710025195735)) (node (node (lf 117108525670533) (lf 3440961) (lf 117108525670533) (lf 117108525670533)) (lf 1053944579064430763) (lf 9445602264933595545760) (lf 9003074085041039229092)) (node (node (lf 120409073868947) (lf 3506557) (lf 120409073868947) (lf 120409073868947)) (lf 106114751766697) (lf 15906480269) (lf 69826438324327)) (node (node (lf 87046200935750735069642768) (lf 126455917625396) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9076626847213796245654) (lf 6510288983) (lf 1007723)))) (node (node (node (node (lf 2483134469) (lf 14093884496544365527102) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 116561118134336) (lf 2617548835) (lf 2617548835)) (lf 33539064422427) (lf 6107586587)) (node (node (lf 14026940557) (lf 3178785) (lf 14026940557) (lf 14026940557)) (lf 127005875298467) (lf 69823216705567) (lf 12986944727638820388896)) (node (node (lf 118209782210711) (lf 3391829) (lf 118209782210711) (lf 118209782210711)) (lf 130304812916909) (lf 1630279) (lf 9076843046387410583718)) (node (node (lf 121508719730843) (lf 139648178307096) (lf 121508719730843) (lf 121508719730843)) (lf 12550824099) (lf 981902380739747986) (lf 13651140118577370775602))) (node (node (node (lf 22541129293829) (lf 3187075) (lf 22541129293829) (lf 22541129293829)) (node (lf 29140078338083) (lf 1753174) (lf 29140078338083) (lf 29140078338083)) (lf 9224227823600260169882) (lf 53332555767885)) (node (node (lf 1220629) (lf 3375405) (lf 1220629) (lf 1220629)) (lf 97318121824421) (lf 140200551866527) (lf 9445746397716005126304)) (node (node (lf 88520954929289) (lf 3514795) (lf 88520954929289) (lf 88520954929289)) (lf 4228243499) (lf 1044949476048404616) (lf 7315742763)) (node (node (lf 4228112411) (lf 100066832859176) (lf 4228112411) (lf 4228112411)) (lf 134702322458773) (lf 117112149942421) (lf 9224480056518695862450))) (node (node (node (lf 24740957888517) (lf 3178761) (lf 24740957888517) (lf 24740957888517)) (lf 125906229436579) (lf 4362575917) (lf 123709890863261)) (node (node (lf 99516071190675) (lf 3506487) (lf 99516071190675) (lf 99516071190675)) (lf 58827831877675) (lf 106115691389089) (lf 59930430971973)) (node (node (lf 50031738724379) (lf 3482023) (lf 50031738724379) (lf 50031738724379)) (lf 1450033) (lf 5167947789) (lf 7315693645)) (node (node (lf 18144022470681) (lf 123156845821996) (lf 18144022470681) (lf 18144022470681)) (lf 93696104730988573316399126) (lf 103367511432038939215151126) (lf 17114783927))) (node (node (node (lf 1302673) (lf 3293463) (lf 1302673) (lf 1302673)) (lf 30239321546787) (lf 864795044787617948) (lf 140202833862815)) (node (node (lf 7822230218758660702340) (lf 3178821) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 90671650296583557193433100) (lf 1613893) (lf 9003074085041038983332)) (node (node (lf 51129505521691) (lf 3408255) (lf 51129505521691) (lf 51129505521691)) (lf 797232803100295312) (lf 15101206733) (lf 140203773485287)) (node (node (lf 106113677910169) (lf 105565330604086) (lf 106113677910169) (lf 106113677910169)) (lf 101717107974313) (lf 5973385241) (lf 8523833403))))) (node (node (node (node (node (lf 141839281831940) (lf 16846119099) (lf 141839281831940) (lf 141839281831940)) (node (lf 123705863938201) (lf 126456051843126) (lf 123705863938201) (lf 123705863938201)) (lf 106115288703145) (lf 15101272279)) (node (node (lf 2214731789) (lf 3490073) (lf 2214731789) (lf 2214731789)) (lf 10847144907794660253730) (lf 35738356244527) (lf 1144037465621479582)) (node (node (lf 10256632915856673923090) (lf 3162443) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 97318390292645) (lf 14295867589) (lf 56631493189671)) (node (node (lf 85835946946058649289785356) (lf 94568200896536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 3959857203) (lf 1728595) (lf 139654017663150))) (node (node (node (lf 11074084997) (lf 9445881521099734106334) (lf 11074084997) (lf 11074084997)) (node (lf 11476967587) (lf 1572928) (lf 11476967587) (lf 11476967587)) (lf 94905178115550791936065562) (lf 14832853147)) (node (node (lf 14027071633) (lf 3227943) (lf 14027071633) (lf 14027071633)) (lf 1035927981531652258) (lf 106115691405471) (lf 123710025179297)) (node (node (lf 48929945346069) (lf 3359063) (lf 48929945346069) (lf 48929945346069)) (lf 8707709976289488486564) (lf 13356277897) (lf 7047274537)) (node (node (lf 6936696433977169445004) (lf 102265050841116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1387141674136125476) (lf 51133264076869) (lf 2007219))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (node (lf 29139809902597) (lf 139653010145376) (lf 29139809902597) (lf 29139809902597)) (lf 4362575931) (lf 6510321693)) (node (node (lf 29139004497941) (lf 3178801) (lf 29139004497941) (lf 29139004497941)) (lf 101716168335497) (lf 9371810785588483047582) (lf 7181475939)) (node (node (lf 119309428007061) (lf 3359079) (lf 119309428007061) (lf 119309428007061)) (lf 11879702699) (lf 876621) (lf 15906726115)) (node (node (lf 10805829783) (lf 123156577386536) (lf 10805829783) (lf 10805829783)) (lf 9002857884217955877012) (lf 8117540287063797563540) (lf 1040503))) (node (node (node (lf 112710479126669) (lf 3162383) (lf 112710479126669) (lf 112710479126669)) (lf 125906229469349) (lf 4094009373) (lf 995415378645057692)) (node (node (lf 86321931657349) (lf 3522875) (lf 86321931657349) (lf 86321931657349)) (lf 102815948431523) (lf 106115557105825) (lf 13134568224772871192612)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (lf 35737416605713) (lf 14832771277) (lf 130307900350637)) (node (node (lf 35736342732825) (lf 100067638165556) (lf 35736342732825) (lf 35736342732825)) (lf 100617327796375) (lf 9076798002144061571222) (lf 7919698008)))) (node (node (node (node (lf 10872832132) (lf 208915397312572) (lf 10872832132) (lf 10872832132)) (node (lf 106113677861009) (lf 116560715481146) (lf 106113677861009) (lf 106113677861009)) (lf 864792845495992488) (lf 123709622493337)) (node (node (lf 3288604689) (lf 3277083) (lf 3288604689) (lf 3288604689)) (lf 100616656707747) (lf 35738356211743) (lf 53332690051161)) (node (node (lf 100615582834835) (lf 3293515) (lf 100615582834835) (lf 100615582834835)) (lf 103915460059301) (lf 14295801989) (lf 108203214782563847118569510)) (node (node (lf 103914654638235) (lf 105563317338136) (lf 103914654638235) (lf 103914654638235)) (lf 12282405043) (lf 12470404365078758055954) (lf 974899))) (node (node (node (lf 13221601413) (lf 9445881518900173848766) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (lf 105015911211163) (lf 16846119067)) (node (node (lf 10134659219) (lf 3408169) (lf 10134659219) (lf 10134659219)) (lf 57727112241161) (lf 140200686117047) (lf 141302345474257)) (node (node (lf 10330573011789929414664) (lf 3277149) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8707709976289488437388) (lf 15638143173) (lf 128108608659625)) (node (node (lf 8117414155484147122316) (lf 123155772080156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1387141674136010772) (lf 12544182333624451366932) (lf 2023603))) (node (node (node (lf 11342520453) (lf 3350935) (lf 11342520453) (lf 11342520453)) (node (lf 55528894275589) (lf 1884262) (lf 55528894275589) (lf 55528894275589)) (lf 33539064438813) (lf 6241755165)) (node (node (lf 46732801155093) (lf 3424565) (lf 46732801155093) (lf 46732801155093)) (lf 8560118009301034123428) (lf 1441187619047702576) (lf 15772475619)) (node (node (lf 7969714099905612644488) (lf 3359083) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11745452199) (lf 1925325) (lf 16846282987)) (node (node (lf 12819095707) (lf 139649252048936) (lf 12819095707) (lf 12819095707)) (lf 34638307581975) (lf 9003002018649834291348) (lf 8523800679))) (node (node (node (lf 774704907479523460) (lf 3293455) (lf 774704907479523460) (lf 774704907479523460)) (lf 125905692565637) (lf 103916399665325) (lf 69825498701855)) (node (node (lf 117108257235077) (lf 3350935) (lf 117108257235077) (lf 117108257235077)) (lf 129205167055019) (lf 141300197630113) (lf 130307497435301)) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (lf 97318524526761) (lf 13758931085) (lf 130307833036972)) (node (node (lf 35736342700049) (lf 117659824472116) (lf 35736342700049) (lf 35736342700049)) (lf 7010591510958326464662) (lf 53332287348821) (lf 852056)))) (node (node (node (node (lf 2483101701) (lf 14093884496544902529118) (lf 2483101701) (lf 2483101701)) (node (lf 7084274890716363292816) (lf 126456320278586) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 864792845361676440) (lf 6241869907)) (node (node (lf 9731940489) (lf 3473693) (lf 9731940489) (lf 9731940489)) (lf 127005875314855) (lf 34638576148527) (lf 12986944728738600517664)) (node (node (lf 118209782161559) (lf 3211601) (lf 118209782161559) (lf 118209782161559)) (lf 130303739125901) (lf 125907840311429) (lf 131407143297191)) (node (node (lf 121506572230805) (lf 125354526933016) (lf 121506572230805) (lf 121506572230805)) (lf 12550856883) (lf 14698602707) (lf 811091))) (node (node (node (lf 7231862348606289805445) (lf 17249059008) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (lf 9224227824150620029082) (lf 6510321755)) (node (node (lf 12013723795) (lf 3260715) (lf 12013723795) (lf 12013723795)) (lf 10920940892388331929636) (lf 105015911309471) (lf 9445746397716005191888)) (node (node (lf 84122774184073) (lf 3318163) (lf 84122774184073) (lf 84122774184073)) (lf 4228259887) (lf 15638143113) (lf 1925227)) (node (node (lf 4228128799) (lf 139648446742556) (lf 4228128799) (lf 4228128799)) (lf 134702591025301) (lf 119311307530437) (lf 1859795))) (node (node (node (lf 11342651529) (lf 3514795) (lf 11342651529) (lf 11342651529)) (lf 125905424130211) (lf 35738221977629) (lf 121510733455517)) (node (node (lf 46732801122309) (lf 3359031) (lf 46732801122309) (lf 46732801122309)) (lf 8560118009301034107016) (lf 1441187618913386528) (lf 1876069)) (node (node (lf 7969822190145161560200) (lf 3285391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16040452263) (lf 5436448837) (lf 1941613)) (node (node (lf 14966841503) (lf 105564659515436) (lf 14966841503) (lf 14966841503)) (lf 11437512784544503578646) (lf 52232775720983) (lf 7986667575))) (node (node (node (lf 253969) (lf 3211543) (lf 253969) (lf 253969)) (lf 8412526037914533249156) (lf 106115557138589) (lf 140202833862875)) (node (node (lf 117110136348821) (lf 3506497) (lf 117110136348821) (lf 117110136348821)) (lf 1053944579064422562) (lf 9445602264933595480224) (lf 8707908163813707907236)) (node (node (lf 981871590655615122) (lf 3539325) (lf 981871590655615122) (lf 981871590655615122)) (lf 97318390276241) (lf 8707854109071898083468) (lf 69826438291503)) (node (node (lf 88521357631641) (lf 1474612) (lf 88521357631641) (lf 88521357631641)) (lf 9076653869361651826838) (lf 5973401625) (lf 1007707)))) (node (node (node (node (lf 4630618117) (lf 14093884494345342271550) (lf 4630618117) (lf 4630618117)) (node (lf 6644080675) (lf 117660629778496) (lf 6644080675) (lf 6644080675)) (lf 34638576050203) (lf 104576584825608357357961242)) (node (node (lf 10805715081) (lf 3424547) (lf 10805715081) (lf 10805715081)) (lf 127005875364007) (lf 96114251527134608856825886) (lf 123710025212121)) (node (node (lf 819742003801809042) (lf 3424597) (lf 819742003801809042) (lf 819742003801809042)) (lf 130304812884133) (lf 21878194247) (lf 9076870067985174806694)) (node (node (lf 121506840682645) (lf 92369446043676) (lf 121506840682645) (lf 121506840682645)) (lf 12550824083) (lf 1744981) (lf 2023669))) (node (node (node (lf 22541666164741) (lf 3195139) (lf 22541666164741) (lf 22541666164741)) (node (lf 55528357404707) (lf 139652339056726) (lf 55528357404707) (lf 55528357404707)) (lf 1548349) (lf 6510321749)) (node (node (lf 29138736029715) (lf 3391789) (lf 29138736029715) (lf 29138736029715)) (lf 92919941079177) (lf 140200551833775) (lf 9445746397715736690848)) (node (node (lf 119307817394327) (lf 3375461) (lf 119307817394327) (lf 119307817394327)) (lf 7449468971) (lf 1044953874094915720) (lf 7449960491)) (node (node (lf 6375596059) (lf 102265856147496) (lf 6375596059) (lf 6375596059)) (lf 6936804533563976614036) (lf 121510599237829) (lf 16443547861))) (node (node (node (lf 9887797112474236461060) (lf 3211529) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 99517413531813) (lf 4362575901) (lf 121510330736797)) (node (node (lf 117108257235091) (lf 3522871) (lf 117108257235091) (lf 117108257235091)) (lf 10994520702001000833058) (lf 141300197744825) (lf 59930430971941)) (node (node (lf 10404224882845128286226) (lf 3359091) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 26941189365801) (lf 7315628109) (lf 7315693613)) (node (node (lf 35736342749213) (lf 125355869110316) (lf 35736342749213) (lf 35736342749213)) (lf 105015777091751) (lf 103367511405016791359471638) (lf 16577781975))) (node (node (node (lf 1433745) (lf 3326231) (lf 1433745) (lf 1433745)) (lf 30239724216359) (lf 851282596235411612) (lf 140202699612375)) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 90673421238059478307651620) (lf 46734412128261) (lf 1892455)) (node (node (lf 51129237069845) (lf 3441023) (lf 51129237069845) (lf 51129237069845)) (lf 864788446912544912) (lf 14027432081) (lf 131407411994799)) (node (node (lf 123705863954585) (lf 116560447045686) (lf 123705863954585) (lf 123705863954585)) (lf 101717107974297) (lf 6510288921) (lf 17114816747))))) (node (node (node (node (node (lf 1204357) (lf 8255283293) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 1490998) (lf 106113677893777) (lf 106113677893777)) (lf 106115288703129) (lf 123709622509721)) (node (node (lf 2214731785) (lf 3522841) (lf 2214731785) (lf 2214731785)) (lf 10847144912193109426215) (lf 35738356244511) (lf 1144037465621446814)) (node (node (lf 10256777031044749778962) (lf 3195211) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 103915728511147) (lf 15369609413) (lf 108203214782563847118798918)) (node (node (lf 85837127663781805736230924) (lf 98966247473176) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 3557187619) (lf 5839167571) (lf 1007735))) (node (node (node (lf 13221568645) (lf 9445881521099734106302) (lf 13221568645) (lf 13221568645)) (node (lf 12013838499) (lf 139650862661696) (lf 12013838499) (lf 12013838499)) (lf 138001528627387) (lf 16846151899)) (node (node (lf 7674638256168252833928) (lf 3260711) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1384489) (lf 140200686117051) (lf 141302345490641)) (node (node (lf 48930482233367) (lf 3408215) (lf 48930482233367) (lf 48930482233367)) (lf 8707655931444491223180) (lf 14564335813) (lf 7047258153)) (node (node (lf 8117288054694580748428) (lf 105563585773596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1387141674136125460) (lf 51133264076821) (lf 2056439))) (node (node (node (lf 9731907717) (lf 3293443) (lf 9731907717) (lf 9731907717)) (node (lf 55528894308389) (lf 126459138850916) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 6241820749)) (node (node (lf 46731190542357) (lf 3309873) (lf 46731190542357) (lf 46731190542357)) (lf 97318121808009) (lf 9371806279240076607646) (lf 15504023779)) (node (node (lf 119309428072601) (lf 3408231) (lf 119309428072601) (lf 119309428072601)) (lf 11879702695) (lf 876635) (lf 16846266603)) (node (node (lf 12819112095) (lf 125355600674856) (lf 12819112095) (lf 12819112095)) (lf 9002857885867424645268) (lf 9003002018649834406036) (lf 974951))) (node (node (node (lf 95118293049477) (lf 3211535) (lf 95118293049477) (lf 95118293049477)) (lf 125905424130181) (lf 106115557187765) (lf 1008927826794610844)) (node (node (lf 99516339658901) (lf 3244351) (lf 99516339658901) (lf 99516339658901)) (lf 129205167038635) (lf 141300197728433) (lf 13134568226422339960868)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (lf 35737416572945) (lf 15906513101) (lf 130307497500845)) (node (node (lf 53328528777241) (lf 102266661453876) (lf 53328528777241) (lf 53328528777241)) (lf 105015642742935) (lf 9076770979996205891734) (lf 966760)))) (node (node (node (node (lf 1089541) (lf 1711434935858593852) (lf 1089541) (lf 1089541)) (node (lf 123705863905425) (lf 117660227125306) (lf 123705863905425) (lf 123705863905425)) (lf 864792845495992472) (lf 14564368537)) (node (node (lf 5436088337) (lf 3326235) (lf 5436088337) (lf 5436088337)) (lf 127004935774371) (lf 69823350956087) (lf 53332690018337)) (node (node (lf 118207768879251) (lf 3342667) (lf 118207768879251) (lf 118207768879251)) (lf 95119232770189) (lf 15369543813) (lf 131407277777095)) (node (node (lf 121506840682651) (lf 116558433779736) (lf 121506840682651) (lf 121506840682651)) (lf 12550840499) (lf 14430150867) (lf 1007715))) (node (node (node (lf 11074183301) (lf 9408965512754617893054) (lf 11074183301) (lf 11074183301)) (node (lf 15235080355) (lf 126458065109076) (lf 15235080355) (lf 15235080355)) (lf 102816351084699) (lf 9224371956933029675162)) (node (node (lf 10403094675) (lf 3457321) (lf 10403094675) (lf 10403094675)) (lf 57727112224777) (lf 140200686117039) (lf 123709890896033)) (node (node (lf 10330573015638421454856) (lf 3211615) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1433647) (lf 14564237449) (lf 15638257833)) (node (node (lf 8117414157133615890572) (lf 125354795368476) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103915996995733) (lf 12544200348022960848916) (lf 2056419))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (node (lf 88255274378863047984037892) (lf 139653412798566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094124077) (lf 105180088500219139439820828)) (node (node (lf 29139004465157) (lf 3473717) (lf 29139004465157) (lf 29139004465157)) (lf 8560081976655523119240) (lf 1441187619047702560) (lf 15504007331)) (node (node (lf 7969822190145161576596) (lf 3178861) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819226795) (lf 1925339) (lf 16040943787)) (node (node (lf 14966579355) (lf 98967589650476) (lf 14966579355) (lf 14966579355)) (lf 65424633159703) (lf 1761367) (lf 8523800663))) (node (node (node (lf 918820095555379332) (lf 3326223) (lf 918820095555379332) (lf 918820095555379332)) (lf 125906229436549) (lf 103916399665309) (lf 12913153249393756520478)) (node (node (lf 117110136316053) (lf 3375425) (lf 117110136316053) (lf 117110136316053)) (lf 129205167022243) (lf 7121298999747529801888) (lf 134705543946405)) (node (node (lf 102815008776339) (lf 3441021) (lf 102815008776339) (lf 102815008776339)) (lf 106114751783085) (lf 15906611405) (lf 130307430383788)) (node (node (lf 53330676293657) (lf 123157382692916) (lf 53330676293657) (lf 53330676293657)) (lf 9076653869361651925158) (lf 5973401685) (lf 2056315)))) (node (node (node (node (lf 4630585349) (lf 14093884496544902529086) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671624741008) (lf 1523770) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1531963) (lf 6241869851)) (node (node (lf 10805715085) (lf 3490077) (lf 10805715085) (lf 10805715085)) (lf 100617059360931) (lf 69823216705591) (lf 12986944728738600452128)) (node (node (lf 100615985488019) (lf 3195219) (lf 100615985488019) (lf 100615985488019)) (lf 103915728511141) (lf 125908377182341) (lf 9076870068535266394310)) (node (node (lf 103914386186381) (lf 126454038577176) (lf 103914386186381) (lf 103914386186381)) (lf 12282388643) (lf 14430134419) (lf 811059))) (node (node (node (lf 1122313) (lf 17248813248) (lf 1122313) (lf 1122313)) (node (lf 24741763391523) (lf 125358687682646) (lf 24741763391523) (lf 24741763391523)) (lf 9224227824150619963546) (lf 6241869909)) (node (node (lf 14161240211) (lf 3309867) (lf 14161240211) (lf 14161240211)) (lf 10920940888539839889416) (lf 140200551866551) (lf 8302034753247350751392)) (node (node (lf 101715094462613) (lf 3408225) (lf 101715094462613) (lf 101715094462613)) (lf 7449485359) (lf 1044953874766020804) (lf 7449976939)) (node (node (lf 6375612447) (lf 94569274638376) (lf 6375612447) (lf 6375612447)) (lf 103915996881045) (lf 121510330785989) (lf 1859763))) (node (node (node (lf 756688309946753156) (lf 3547567) (lf 756688309946753156) (lf 756688309946753156)) (lf 99517413499043) (lf 4362575925) (lf 123709890928845)) (node (node (lf 83418980732527781374738436) (lf 3408183) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1400875) (lf 106115691421873) (lf 59930430972003)) (node (node (lf 1269787) (lf 3309935) (lf 1269787) (lf 1269787)) (lf 16040583343) (lf 6241755205) (lf 7315742821)) (node (node (lf 8191210140627843104918) (lf 116559775957036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11437512780695877238806) (lf 65427317907479) (lf 17114783975))) (node (node (node (lf 385041) (lf 3227927) (lf 385041) (lf 385041)) (lf 8412526040113556504708) (lf 106115557073053) (lf 140202833862871)) (node (node (lf 117110136283269) (lf 3522881) (lf 117110136283269) (lf 117110136283269)) (lf 1417261) (lf 9445602264933327044768) (lf 9003056068993060733092)) (node (node (lf 981886983952621714) (lf 3359103) (lf 981886983952621714) (lf 981886983952621714)) (lf 106114751766673) (lf 184724396580940) (lf 1648378493627318318)) (node (node (lf 106113677910173) (lf 139650057355316) (lf 106113677910173) (lf 106113677910173)) (lf 9076653868811560468630) (lf 6510288981) (lf 1007675)))) (node (node (node (node (lf 2483200005) (lf 141304358887615) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 123158187999296) (lf 2886000675) (lf 2886000675)) (lf 67623924883483) (lf 14967087323)) (node (node (lf 11879456905) (lf 3522851) (lf 11879456905) (lf 11879456905)) (lf 819750800968704162) (lf 96114251522628260181950494) (lf 123710025212113)) (node (node (lf 963857191877664914) (lf 3473749) (lf 963857191877664914) (lf 963857191877664914)) (lf 130303739076749) (lf 15503909063) (lf 1908841)) (node (node (lf 121508719763613) (lf 94568469331996) (lf 121508719763613) (lf 121508719763613)) (lf 6863008549520194945170) (lf 51133264076883) (lf 2056437))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 55528894275619) (lf 125359358771296) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026805) (lf 53332555767837)) (node (node (lf 46730922074131) (lf 3440941) (lf 46730922074131) (lf 46730922074131)) (lf 128104447402149) (lf 140200551833759) (lf 9445746396616225063072)) (node (node (lf 88520954912905) (lf 3391845) (lf 88520954912905) (lf 88520954912905)) (lf 4228243495) (lf 1044953874766020744) (lf 7181459499)) (node (node (lf 4228112407) (lf 105564391079976) (lf 4228112407) (lf 4228112407)) (lf 9002857885867424759972) (lf 121510330671253) (lf 16443547829))) (node (node (node (lf 86321394720901) (lf 3178765) (lf 86321394720901) (lf 86321394720901)) (lf 95119098552453) (lf 33538661785629) (lf 1008927827197329612)) (node (node (lf 99516339626131) (lf 3359035) (lf 99516339626131) (lf 99516339626131)) (lf 10994736874783114616866) (lf 141300197744817) (lf 13134568226422340206660)) (node (node (lf 10404368998033204142098) (lf 3539315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737416622125) (lf 7315496973) (lf 59930162339885)) (node (node (lf 35736342749209) (lf 126455380754476) (lf 35736342749209) (lf 35736342749209)) (lf 105015777091735) (lf 118211661586583) (lf 16577781943))) (node (node (node (lf 1433759) (lf 3375385) (lf 1433759) (lf 1433759)) (lf 56628540153895) (lf 864795044384964764) (lf 140202699612319)) (node (node (lf 1237015) (lf 3211591) (lf 1237015) (lf 1237015)) (lf 90673421184014633310388236) (lf 55531042021381) (lf 57731273482311)) (node (node (lf 51129237069837) (lf 3539327) (lf 51129237069837) (lf 51129237069837)) (lf 864788446912512144) (lf 123709085556881) (lf 140203773452463)) (node (node (lf 123708011454623) (lf 117659958689846) (lf 123708011454623) (lf 123708011454623)) (lf 106115288719529) (lf 123709622509781) (lf 17114816731))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac529c2530019 0xefc1e08a5581b6 0x29663908a4c94af 0x17cc5004a5b9492) (w 0x142c2e14a5d93fe 0x17ac2f98a2914bf 0x28a42f98a2a94c3 0x17cc2fe899094c7)) (q (w 0x299e06d800c94cb 0x10241df83c104c6 0x29ae112800c94d3 0x29b612982630019) (w 0x29be23b820b09e9 0x29c610481f90101 0x1ff4539c7ff0aa1 0x29de38f87ea94eb))) (q (q (w 0xda443289651189 0x25b4465436980f2 0x29e639087e6918b 0x212e002884d1095) (w 0x233253dc7f71015 0x153c3324a7d90a2 0x21044b0890894ff 0x1302540c0050a92)) (q (w 0x246a541c07b00fa 0x215c47b4a8592da 0x2a1e1c183a691ef 0x233c544c95b1285) (w 0x2102546c6e11517 0x219a420c0051086 0x1403c883d12ce 0x2a464b188f2951f)))) (q (q (q (w 0x2a4e003800b04e5 0x235254ac5f70fd5 0x2a664778a9792f2 0x24f454dc9791289) (w 0x2a7e2cc87ba953b 0x25aa550c7c70fcd 0x2a964788aa392da 0x23c2553c4cf101a)) (q (w 0x2a942674aa992da 0x2a9e0f78aa69557 0x1944556c6570aa1 0xca411282f4955f) (w 0xe141d34ab1865a 0x2ad642b89229567 0x25ba55bc8551241 0x91c1d24ab994fa))) (q (q (w 0x2af627d85ac9577 0x20255fc5eb0fd5 0xe92560c1ff0426 0x2b162308ac38496) (w 0x202563c2410749 0x21ba564c1fb041a 0x21be4818079109a 0x2042481c0630659)) (q (w 0x8cc0064acb8c62 0x2b3e07a83c4959b 0x104432896510b5 0x192c2d5485b80f2) (w 0x202568c5ef0b0e 0x25743cd4ad383f6 0x2b5e325880c95ab 0x2b6606e85930b8d))))) (q (q (q (q (w 0x25a256dcab711a1 0x20344ae8add92f2 0x25b44404adf8f36 0x1782571c8cb15c3) (w 0x215c4694ae58b1e 0x196c329855095cf 0x2bae4bc88ee95d3 0x25f446cc96311b1)) (q (w 0x2bb62c785e492fb 0x89c577c3990019 0x2bce334881495e3 0x19ac42c89250bb5) (w 0x72c059811c95eb 0x2be61c8800c95ef 0x1cb438c4afb8726 0x38c5364afd8d8e))) (q (q (w 0x25da57fc3bf0782 0x215c46e4b0192f2 0x2c0e28b85ca91bb 0x32575caeb12ed) (w 0x38c1e04b0581c6 0x163c2f34b078726 0x2c2e4b689369613 0x24e2586c69512d6)) (q (w 0x2a9426a49399276 0x2c4632c85c6961f 0xfbc1f981d1023d 0x2c562a786629627) (w 0x15244338967120d 0x25e443f4b1780f2 0x73c0ba487f91aa 0x2c6e36887ba9633)))) (q (q (q (w 0xa0c43c8955114d 0x2c760018001020a 0x157430b873b0a91 0x224c45f81870606) (w 0x117c1d188cd10a2 0x58416d8548963f 0x241c44480750002 0x151c0ad82e09643)) (q (w 0x1e6c38087e68a8f 0x3bc28589f08e03 0x2c8e30785c70b86 0x1cc4204826505a1) (w 0x16342e987e8964b 0x22ec42c895d0e02 0x42ae86490606 0xf3c04480150022))) (q (q (w 0xe401d8b1d0796 0x26fa2c6c07500ee 0x5422e9c4070812 0x2702380c0ef0c1e) (w 0x22ee3808a2d164a 0x8444e24b278ba6 0x2c9c4cc4b29937e 0x2c945244b2b93ea)) (q (w 0x2cbe2fb85b0965b 0x214c46087610605 0x442c68187112a 0x22404380150026) (w 0x584590841f089a 0x245c45382850a8e 0x20fc42288891166 0xc000887510f2)))))) (q (q (q (q (q (w 0x163603a80770076 0x247448bc5ef0b61 0x2cac0c3889310a2 0x54a3afc75f0aba) (w 0x286c595c6110422 0x174c598c7011456 0x190c324899913ea 0x23044298895030e)) (q (w 0xc0a321c75f0606 0x22f4324c1870aba 0x22fc324475f9122 0xe8c46688511126) (w 0x213c47884cb0c86 0x255445a46438ebe 0x11340b082e1111a 0x42a185450c86))) (q (q (w 0x5c00880370006 0x1dc03a80150026 0x224043803b0072 0x28841088a3e889b) (w 0x190e3808a308a8b 0x19264cc89f50ba6 0x224c428891d122e 0x18440a9475f830e)) (q (w 0x151651f8545116b 0x22d64e28b291169 0x245e2e98545164a 0x26e44f7840b1655) (w 0x2ca64cc891713d2 0x22fc599c9631281 0x2cde18186e5166b 0x216448c85ef0b59)))) (q (q (q (w 0x58420f879b12ba 0x15244858845111a 0x2ca43618b370e76 0xa141e7863f0b0e) (w 0x185c590883f1146 0x5404380890ebe 0xdc00880170026 0x42c68107089a)) (q (w 0xe458e83cd0796 0xc07f827900ea 0x2e220fc03b00ee 0x107c324475f8b26) (w 0x3fc01c803b006e 0x19261088a42883f 0x286c594c0dd0019 0x2ce60a981510c92))) (q (q (w 0x2ce259dc5eb0fd1 0x2ce62a282d104aa 0x2ce459ec40b1449 0x2cfe38f87e69673) (w 0x19144e58b3b1672 0x182c32289929673 0x142c39885210a7a 0x2ce44c789951306)) (q (w 0x173c13c80ff0c96 0x1c843714b398dfa 0xa1459c8b418d86 0x224c4a188a3030e) (w 0x241c4288853107e 0xe8c58f88cd119e 0xdc0078003083e 0x5400980170022))))) (q (q (q (q (w 0x41c1e78089010e 0x2c741e580010b1a 0x1d403b80390076 0x2c7e2f787e8883f) (w 0x27d420488bb13e9 0x99437d4b399396 0x261c3e0850b0e62 0x2ce44c789951306)) (q (w 0x1e6a59cc7550c96 0x29e459c4b438b0e 0x2c8441f88a3050a 0x61c18183a30c2e) (w 0x213c44888bd1196 0xc20f84cb11e2 0x540098011006e 0x11341e78089010e))) (q (q (w 0xf2c000858d020e 0xe401d8b1d079a 0x3fc13c807500ee 0x22cc2a38b20883f) (w 0x107a226c0770006 0x102c4f4441f88ca 0x36c57c45478812 0x9744ee458d877e)) (q (w 0x9844e74af9964a 0x27d257ccaf913e2 0x2ce61688b218812 0x132c554caa91121) (w 0x2cb44fa4b45830e 0x9e401b8999165b 0x16341e34b478072 0x16364df85d308e6)))) (q (q (q (w 0x1634325845d1689 0x260c4dc87bf04d6 0x3c5a389b7138e 0x22404380130022) (w 0xe401d8b1d079a 0x2d1e20f807500ee 0x273c5a4c3730595 0x151c5938af913d2)) (q (w 0x22ee20488ba964f 0x142c59187b50ded 0x27c44f587310f7a 0x2d143188af91176) (w 0xf1245dcb2708ba 0xc6c3db86cb160a 0x98437d86f7059e 0x261c3e0850b0e62))) (q (q (w 0x22ec4c2898f132a 0x1ee42c98acc9177 0x3bc13585c90f6a 0x26e43e0860f0a16) (w 0x26dc4e089c71306 0xdc0078b471176 0x22404380130022 0x2c741e6827901fe)) (q (w 0x1d403b80390076 0x2d2245dc41f05ae 0x2b3651089dd0816 0x21d4591c9671165) (w 0x17bc20d810705ba 0x432585b1030e 0x4c00b80110006 0x21c01c807700ea))))))) (q (q (q (q (q (q (w 0x2c9e31f8b2e8837 0x2cbe2d8863f13b5 0x106a5a3c4550995 0x214442a88931242) (w 0x4c1d488cd11a2 0xec58e83cb002a 0x107c03a80770072 0x2abc2e1441b9176)) (q (w 0x1d143b387b50b06 0x142c37d86f70a82 0x286c4ea87bd0c1e 0x2b3439882d10816) (w 0x2d2606e8150959b 0x9445a5c60f001a 0x2774516840b169b 0x183c5a44b4f9442))) (q (q (w 0x275c006840b1693 0x2d3c130825513aa 0x23c2566cacd169f 0x2d1c1d18b51918a) (w 0x106c5664b4788aa 0x3fc0418037001e 0x22ec5a3841f04f2 0xec58e83cd0796)) (q (w 0x22403a80770072 0x106e0098015010e 0xdcc1308731059d 0x106c4c28995131a) (w 0x2d1c20f8279006e 0x2c741e683cb1176 0x1d403b80390076 0x4c00a80870112)))) (q (q (q (w 0x192c23181868837 0xea446688511126 0x3412c823296a7 0x170c3da87b90b26) (w 0x224c23181870c62 0x142c1d488cd10a2 0x2d4c4e087bd0c1e 0x106c4db89c71306)) (q (w 0x4c008800f1176 0xf2c13c8087002a 0x1dc01c803b163a 0x106e20f82d700ea) (w 0x2040fd8abf02a5 0xb2c38f88bb86e2 0x224c0c34b5385a2 0x247421e8b5590a2))) (q (q (w 0x276c2d68a690c7e 0x8442f585850f46 0x36c0a581510172 0x2d4c1298a6d0726) (w 0x2d5e2a389d5139e 0x17dc0a981fd143d 0xdb404087eb0bd6 0xb44165871f06e6)) (q (w 0x54c10889ee96b3 0x1c7c3f585eb0bee 0x9744f4837305a6 0x2d5e2a38b5716b2) (w 0x54410885eb165d 0x9dc00580fd0296 0x1b540bc89d516a6 0x2c8c4514b2f8b3a))))) (q (q (q (q (w 0x1b0c362828505be 0x201c2d74b538006 0x21d408385871686 0x1cec16f88b3107e) (w 0x25744a189210dca 0x234442c885310aa 0xc00088c9119e 0xf3c00a8013002e)) (q (w 0x1d401c8b1d0796 0x201e03b803b16a6 0x29a431f843d1689 0x2e430887a313b6) (w 0x29b41c980db02a2 0x21d40834b4384a6 0x22cc2c38b59907e 0x110c0c082dd0b5e))) (q (q (w 0x214c478891f0996 0x449f8943109e 0x21c00980170006 0xec58e83cd0112) (w 0x107c03a80770072 0xb7612e89f48303 0x20fc45187210509 0x1b9439d82df1166)) (q (w 0x6060c08b5b8dc6 0xc40383a916ae 0x4c00b8011006e 0x3fc0438083002a) (w 0xf2c1e7827902ae 0x2d4c03a8039163a 0x1dc01d841f0836 0x273c38089d6900f)))) (q (q (q (w 0x27a43808a1a96bb 0x9445a589ea96bf 0x2d7c1b982cb04ba 0x28925b0c54716ba) (w 0x2d6a5b1c9e106e6 0xea446788531286 0x3c0018b6116b7 0x540098017006e)) (q (w 0x1dc01d8b5304f2 0x2c8432189f496cb 0xdc4038b65168e 0x22404380150026) (w 0x2c741e583cd01fe 0x107c20d80750072 0xb2a403c0770076 0x2d961b9825d080a))) (q (q (w 0x201e01c88071331 0x1e941198a670779 0x11cc2e9858d0f42 0x1e8c05c458d937e) (w 0xe4c06d8b678782 0x11cc2c68257001a 0x26e22c6c9bf0ba6 0x3c001858d16b6)) (q (w 0x3fc00a8013002e 0x1d458e83cb04f2 0x26dc03b8b5305ae 0x163601d80391306) (w 0x5c00181811381 0xec03b8b53002a 0x107c20d88070b1a 0x95c119418182ae)))))) (q (q (q (q (q (w 0x1ed43dc8593001a 0x11745a286310b8e 0x6043e0860f01de 0x260c2c68b471372) (w 0x107c20d8807136e 0x4c008800f05ae 0x55c0448087002a 0x2c741e583cd04f2)) (q (w 0x1d403b80390076 0x2040fd814a8303 0x2c2c48d441b81b6 0x258c45f441f8d36) (w 0x1b9c59a82fe8b1b 0x1c7c45d8a2485ff 0x32403c2cb05a2 0x289420dc3710836))) (q (q (w 0x22ee129854705a6 0xe4c585c0db0781 0x1c7c3ae82fe968b 0x27d42a388071176) (w 0x233217fc999165a 0x117c1d182fb0b1a 0x201e4b688bc8b1b 0x116426582fb11e2)) (q (w 0x2d8217fc58d05fe 0x2d944c344cb96ae 0x132e2658985131a 0x163643a89671111) (w 0x186c224810702c2 0x16c42d781870bde 0x5c00880010c96 0x21c01c80750026)))) (q (q (q (w 0xdc04180ff159a 0x21544498921001e 0xea446688d110a2 0xf2c0c082ff0996) (w 0xf3c0078089079a 0x9e403a8077163a 0xec04380ff02ae 0x4c00a80830072)) (q (w 0x22ee01b8011002e 0x2cb60fd860f02a5 0xdc4597808113ae 0x11240c34b2f86e6) (w 0x287c218863f1416 0x5440fe81c70162 0x18fc50f4b5382a6 0x2d4c2f586110b62))) (q (q (w 0x2d4c5a48a1a96a7 0xdb418b800d0102 0x2cbc4ea8251060a 0xc5e1d082d105a6) (w 0x1cbc37186c31499 0x288a18bc3170e3e 0x147c38d4b2f94f2 0xc5e59e831696a7)) (q (w 0x1cbc37186c31445 0x248418b4b3d8e3e 0x214c42a88931286 0x233446788d110a2) (w 0xbfc26588bb0752 0x2241e683cb0302 0x1dc58e83cf001e 0x3fc0ab827900ea))))) (q (q (q (q (w 0x20c01c803b010e 0x4400b8013002a 0x1b0c4cb4317806e 0x132e38f872f0dc6) (w 0x41c45dc5f30fd1 0xa14453884510f2 0xc00087e70e42 0x266243ccb1d079e)) (q (w 0x2ce218bc039062e 0xf341e58b4715f2 0x1dc01c803b163a 0x54043808900ea) (w 0x229e01b82790026 0x229e45387311491 0xb745ae8b43139d 0x1f642f242dd85a2))) (q (q (w 0xb7659082dc95f3 0xb743978a791499 0x3fc0088037114e 0xf2c5a383cf04f2) (w 0xe401d8b1d079a 0x21c044807500ee 0xc5c4cc8013002a 0x4401b800f05fe)) (q (w 0x20c00a8013002e 0x55c07f8089010e 0xf2c1e783cd04f2 0x1dc01c803b163a) (w 0x22520c0c18100ea 0xb760c388c112b6 0x270417fc5f70fd1 0xf2e2c385ac862f)))) (q (q (q (w 0xec4e543cd8bde 0x1b2c59485c8879f 0x61a453c7bd0f6a 0x107a58ec4630c8a) (w 0x2ca6593863f0bee 0x1b2c00680db0171 0x146259cc7b50f6e 0x146629f853d0ac6)) (q (w 0x171a424c84910f5 0x6041e7487b8b22 0xf3e20f85b08303 0x1c042a28b291459) (w 0xe441df441f8812 0x61c21e841b1687 0x18fc48e88511126 0x2cc220dc409164e))) (q (q (w 0x22540c3864b0c8a 0x10f418188c110a6 0x1bcc3aa8afb077e 0x1cc413287bf1672) (w 0x18fc5aa4b478812 0xb741814b55923a 0xb76232875d0c96 0x54c5abc6111485)) (q (w 0x102420d84e516b7 0xe2c20e83d28837 0x1b0c3ae8b3696c3 0x34147841b1446) (w 0xf0c1df80db087a 0x2bec20482d105aa 0x224c32581868837 0x16142d6891d10a2)))))))) (q (q (q (q (q (q (q (w 0x10f40a880b90bd6 0x94c5368a6901b6 0x2bec20481570836 0x106e20487011462) (w 0x1d741818b350dcd 0xa3c52c8a6988ca 0x10241de80db001a 0x13940a54a5995f6)) (q (w 0xb542048a590772 0xeec05c43b98812 0x2d7a1ddc7a314da 0xeec16883b905ba) (w 0xe840ab8afb0836 0x129c21a43b98812 0x2d1c1dc841e8777 0x94c1df43b982ae))) (q (q (w 0x295e2048a568837 0x107c1dc871f14d1 0x2d821dcc157168e 0x41408381610faa) (w 0x20fc4228875111a 0x1cec2a4844d1216 0xc0c17d86170aba 0x235444988bf030e)) (q (w 0x2324466885910a2 0x44000845f075a 0xe403a80150026 0x5860c08089010e) (w 0x37420fc2550019 0x2ca44f5444d8dee 0x24fa446c00d1692 0x5844fa4a5992da)))) (q (q (q (w 0x4401b800f0772 0x20c00a8013002e 0x3fc0458089010e 0xe845948b5c82c3) (w 0xee62058b2b13b6 0x1bda534c3710101 0x278259ac50b114e 0x256c460416182c2)) (q (w 0x226642b8898966f 0x16ba5a3cb55164d 0x233448e83ab0f32 0x2d560c3889310a2) (w 0x2cb60408b2d1459 0x2d761b8829105a5 0xfb2569cad302a5 0xe5c0408b618952))) (q (q (w 0x54c00681fb051a 0x2dae3078b699692 0xd245b6c1c70101 0x2dc649d897296df) (w 0x34146839707d9 0x2dd63d683f496e7 0xa445b0cb610952 0x2d563258b5496ef)) (q (w 0x28aa5bcc4a50101 0x16340834b1d963a 0x97444689ee96f7 0x2cac1b982d504a2) (w 0xa2c040488d8816 0x5440fd80db001a 0x2df65b2840b02a6 0xc8c192857300dd))))) (q (q (q (q (w 0x13bc256883296ff 0xe341de814109f2 0x102c5958b7d054a 0x2dfc1a6822b0e5e) (w 0x2d941b9825d08e6 0x5060bc888d13ea 0x1b0c39089430dc5 0xea4467895b0a8a)) (q (w 0x2ca45208a010706 0xb4c5958b5d0526 0xe0c1e942a58816 0x28425bec7cb111b) (w 0x10f422484ef094a 0x248442a88d1075a 0x2ca451a85870b5a 0x17ac304808103f6))) (q (q (w 0x98459582a515a6 0xa961b9840b05aa 0x2e061d48a8b0dc5 0x28bc1c186c30e42) (w 0x2d741498b8393fa 0x21444498b1c970b 0x2c761c183a9119a 0x28bc5c3c7210fc9)) (q (w 0x1f2458e89fd052a 0x2b4c2f586091452 0xa945a78b4b170a 0xbdc16a82d304a2) (w 0xa962058b2b06e6 0x291c58ec7c71529 0x1b0c5c045458a8a 0x2ca45008a410706)))) (q (q (q (w 0x2cac5bb85458a8a 0x2cac2a24b4f8816 0x13bc21e8b548a8b 0x151404081fb0956) (w 0x15162058373169e 0x2b341658b4d1705 0x102c5bb837305ee 0x2d3e5a58a2c969b)) (q (w 0xa2c5a78b4b1705 0x2d362058b77169a 0x20457884ab07d9 0xb2c1288b4b1706) (w 0x102c1b982f7159a 0x2e0c3078ad2959b 0x1f6c4194ad3965a 0x12ac1cc84f707e2))) (q (q (w 0xa34040800d03f6 0x2cac1b98acd15a6 0x1cbc3988b4d0816 0x1cbc3988545159b) (w 0x3c0a082a50e3e 0x4c00b8011006e 0x22c0438083002a 0x299a0b0c16101fe)) (q (w 0x2bec5bf83bd0456 0x102c5b2825d08e6 0xe0c1d4454586e6 0x2b4e5b182d494cf) (w 0xfca578c28b0595 0x2892596c28d072e 0xa2c167416182c2 0x1bda5a5c25106da)))))) (q (q (q (q (q (w 0x1d7a5a6c7bd0a16 0x25c25b2ca6d076e 0x5844cc4b7f92b6 0x1e9c21a41618072) (w 0x5425c1c3f11703 0x224a5c2c2d514aa 0x27c25c4c91d12c6 0x1c544174a5594aa)) (q (w 0x16bc3c8880c8e2b 0xefc18d86f29717 0xc6e57d87bf1672 0x28fa59cc7f71019) (w 0x9943088b4f1652 0xb4c16a8b850446 0x2041a382d0969f 0x54c0a881fd14aa))) (q (q (w 0x28b45948a3f0c22 0x2c941a3837c94ab 0x13243808b4f14aa 0x5c01b800f13ea) (w 0x22c04380830026 0x276a5a7c16101fe 0x2cea5c2cb2905ba 0x2e145c6ca290f92)) (q (w 0x2e1630486110e02 0x1b0c5a08a9d0e15 0x29043e58a9d8e42 0x1f1c54e4b8f9402) (w 0x146c5c78b29145e 0x3428c828d051e 0x7f40404a9d8daa 0x34168828b153a)))) (q (q (q (w 0x54c0a880db14da 0x2e165c28a9d8e02 0x27d25c7c7cb14f1 0x3fc0c08b4f170a) (w 0x20c04380890116 0x4400b8013002a 0x2cd25a7c00f006e 0x164c2e44b358f7a)) (q (w 0x9545c2c00d01ba 0x183c28587bd166a 0x1fc43ae880a966b 0x213c47884d49723) (w 0x2c865908b4e9727 0x1c0454e831b14a9 0xc6e204825d05aa 0x29565218b291461))) (q (q (w 0x1c0418d8a9d8c22 0xc9a18dc1570812 0x1f742f3406f80de 0xc3421a43278a3e) (w 0x200421d430d8876 0x2c8418d89f49653 0x4c00b8037001e 0x22c0438083002a)) (q (w 0xf0a0c0c18101fe 0x10f45c9431b96ca 0x1e843718a57127e 0xb2c1a282330d82) (w 0x29b452480810516 0x20c0078afb001a 0x7f40a880db0e3e 0x604398870114aa))))) (q (q (q (q (w 0x21c044808b02c2 0x54c00b8013002a 0x2a7407f80370812 0x4c00b80370e02) (w 0x102407f808b010e 0x29563e487ea8303 0x13520c0c18113e9 0x16340824a9d9552)) (q (w 0x2d3e3eb88289643 0x182451583cb1469 0x232a1e5c5eb0c22 0x54515c3ad1726) (w 0x60422a80870026 0xb420b0c1610112 0x147c4c84181852a 0x2d963e387c9132e))) (q (q (w 0x5845cac0391331 0x1f6c25f83f082c3 0x2e663e487e8972f 0x61a5cdc96d1121) (w 0x117432584d51552 0x272428f89c29553 0xf125cec7c70f92 0x5844e54b9f84ae)) (q (w 0x1b1c37841618076 0x2e8e3e587e69743 0x29e25d2c6770bd1 0x9541684ba78f8e) (w 0x2eae1a780809753 0x2eb61ce839b0019 0x2ebe308820502a5 0x28aa5d8c2e50649)))) (q (q (q (w 0x2c840ae4bb388ae 0xeb41d4843f0706 0x1d400a80130002 0x542590c1610072) (w 0x16b25dac60f01d2 0xa440404bb795b6 0x2eee1018a1a9773 0xb525dec4a107e1)) (q (w 0x2025dfc2d30446 0x2c7a5e0c4af0962 0x4140838bc38f96 0x574444883f10ea) (w 0x4c0008a2b087e 0x21c01c8075002a 0x275a5e2c1610112 0x3404084531696))) (q (q (w 0x26a406c81f51456 0x2f2607489b2978f 0x2f140a98151178e 0x20c00a8013001e) (w 0x3fc0b08089010e 0x26ba5e3c9f5006e 0x28ba5e5c9b11682 0x3a45e287e70f8e)) (q (w 0x233c42989431796 0x58400a80171642 0x1c7c397873113ea 0x3fc01b8151178e) (w 0x1fa42eb8a28978f 0x24841e58bc50d32 0x23444278855126e 0x4c00b8b211196))))))) (q (q (q (q (q (q (w 0x183c2f5808b010e 0x2e644f645d78c12 0x17ac30485d70d33 0x185c2d745d7978e) (w 0x20fc444815f0c36 0x41e6810710ea 0xe403a8013002e 0x4c5d9461b82c2)) (q (w 0x2c860448087002a 0x5725e2c7cb0fd1 0x120c2f78b7b96f6 0x1f2c00084d30fd2) (w 0x186c48d884f11e2 0x224043803900ea 0x17cc5bd4bc782c2 0x23c426987e90906))) (q (q (w 0x27ca5bdc7cb0002 0x163c4f883271682 0x17cc38f89ed166a 0x213c49f87e90fce) (w 0x1d400a801716f6 0x8144f787cb0072 0x27ac30780e9029a 0x268407f8037178e)) (q (w 0x100c59089e502c2 0x3c04380890bae 0x574421888a8baf 0xea4082838510ee) (w 0x54009800114ce 0x222e0b0803900ea 0x20438f8371177d 0x268c00681fb1746)))) (q (q (q (w 0x183c5b48b4902a6 0x2eea5b4c9a71352 0x2eee0a8815301d2 0x2e3630786091719) (w 0xc9a5b4cbbb16d1 0x17cc5118a1d0b1e 0x8145108a1f1682 0x1fa438f814d166a)) (q (w 0x286c3e58ba301d2 0x100c20589a713f6 0x186c5b4cb8d16d2 0x214c42a89431242) (w 0x3c44588cf11a2 0x20c00a8017006e 0x26b25e5c16101fe 0x13ba5e6c9a71656))) (q (q (w 0x2ddc1b980810956 0x287c50089db0406 0x268a5e7cbcd175e 0x2dae4d389a916d6) (w 0x20406c84ab16e5 0x27f41018b770296 0x2dac5dd860f1436 0x24dc31e869a96d7)) (q (w 0x186c5b9c91b109e 0x54c2f5860f13d6 0x151c595820313de 0x175c5e589e91342) (w 0x3fc0458087006e 0x1a5a2ebcb9502c2 0x22ea30cc6190c2e 0x41408386978f96))))) (q (q (q (q (w 0x57c444883f10ea 0x269230cc0010c32 0x10644d184811706 0x13545e384d3087a) (w 0x1d401b8619179a 0x22c04480870072 0x23c40b0815701fe 0x186c48d884f126e)) (q (w 0x102457d87011352 0xdc07f81610bae 0x1f2451a4b95801e 0x24dc30c8bcb8fd2) (w 0x1d430d891b109e 0x58404580870072 0x18645cc8a288c33 0x1c042f5814b040a))) (q (q (w 0x2e5407381510c12 0x3fc01b85d70812 0x2bfc07a831a8c33 0xefc06f8a6c8637) (w 0x222420c815c95ff 0x23c441f84d509a6 0x246c082884f10ea 0x1d4000861b178e)) (q (w 0x58404480870072 0xc6e3e0831a82bb 0x2d04168828f132d 0xefc3df89950996) (w 0x106657d8a6d001a 0x2bec20c80df16cd 0xbec20e84d08833 0x11d44c58985131a)))) (q (q (q (w 0x106421e846f08f2 0x214c47888bf1286 0x247448f884f10a2 0xc6c4c7861b1236) (w 0x2bec04480150022 0x55c2eb81611302 0xdc00b808701fe 0xc6e01c8619001e)) (q (w 0x17ac11987b50b8d 0x1fa413c82d70c62 0x25ac1e98421101a 0x216442788d511be) (w 0x23c43fb84830716 0x11bc26a898b11de 0x29b400683c5087a 0x263c3e080f50ebe))) (q (q (w 0x263457d808902ba 0xfec4c487cb080a 0x175c0b089810636 0x3c04380ff02ae) (w 0xb8218dc0390c32 0x106617d83030e76 0x2e3420ec0e90299 0x2154490861b1382)) (q (w 0x3fc01b888b11a2 0x267459089bf0406 0xe418d898302c2 0x183c20e44cb8076) (w 0x17342828070883b 0x1d744084071835a 0x25ac038863108b6 0x26dc4e38b7b109e)))))) (q (q (q (q (q (w 0x183c1e2825704b6 0x2bec3af800d0f82 0x55c4ce898301ce 0xf4a038c00f01fe) (w 0x21644e388d510f2 0x23bc241838b0a16 0x67c26a89bd0b9a 0x1f2c038843d08de)) (q (w 0xff410289bb138a 0x183c38087c1083a 0x1dc03a815d1382 0x39c04480870106) (w 0x132c4dc8161133a 0x3fc18d80391306 0x52a038c0370076 0x39c4df85d30406))) (q (q (w 0x260c26589b900e2 0xdc0b0831b133a 0x1c607f803b0072 0x224a0aeca9d0309) (w 0x6141d1816194fa 0xa4425983ec8637 0x2062265c0810747 0xc8a2ebc85912ee)) (q (w 0x12dc1f8461984a2 0x10cc0c9843a8c37 0x364006839b05d2 0x6140b083ac8327) (w 0xdb4040416188aa 0x222622e815c90f3 0x10d421c81c71755 0xdb41288af09117)))) (q (q (q (w 0x2bc48fc081001a 0x54c0a8888b0386 0x2ecc4d0496b975a 0x70c44549959112) (w 0x54c3078a0c953b 0x20450881fb164e 0x27e45058b771656 0x25ac2348a2495e3)) (q (w 0xbec16b843a9643 0x27ec4e884d916cf 0x12d45b389d489b3 0x13641d1808103f6) (w 0x70c26544d99116 0xa92265c4d913a2 0x16b450d84d9959a 0x132c59085eb0c1e))) (q (q (w 0xa945aa8acc8997 0x2ef44ea42a5944a 0x19ac40c4acd93a2 0x1e9c1528acc9643) (w 0x13644eb42a58996 0x17ac30785ad1436 0x132c15281528997 0x20fc4598af10832)) (q (w 0xe043cc838510ea 0x230453383ab020a 0x214442988cd123a 0x40c28893112a) (w 0xe403b80750006 0x22c07f8071132a 0x5404180870112 0xdc00880170026))))) (q (q (q (q (w 0x128c5bc4105801e 0x4162318104854b 0x128c00682e90865 0x7ec4458081015e) (w 0x132e5d6815302a2 0xc6a082c10513e9 0x151c4fd838308c6 0x265408284030816)) (q (w 0x54043808900e2 0x243a082c0110026 0x136643e8549109a 0x2da445983cd16b1) (w 0x22fc4a189210832 0x2344428885310aa 0x453388cd119e 0x4401b800f0006))) (q (q (w 0x1d400a8013002e 0x22401c808300ee 0x4144d9484d81fe 0x21f61b68322820b) (w 0x16b444ac78b0fd1 0x26563c687e89183 0x171a566c2050299 0x18640064af18b1e)) (q (w 0x2d5617284388c33 0x120c42c88df0845 0x13544f288ef0716 0x18f41e74b598806) (w 0x3a44f583cf8bee 0x2d645d7815113de 0x2ecc038808b0fee 0x54043808901fe)))) (q (q (q (w 0x41401b80170026 0x1e9c3d885e496b3 0x2040b286790872 0x273c2388b4b05ca) (w 0x21d441f88b30832 0x1f9c08389ed0e3e 0x213c45e891b079a 0x279400688f10f96)) (q (w 0x100c4f580d909aa 0x8145d7841d029a 0x1dc03a80030002 0x2d644f38bad0072) (w 0x22407f81051766 0x4c00a8083010e 0x3c01b8011002e 0x27c453c89f2917b))) (q (q (w 0x27b459a858f064e 0x1fa43f385f30e3e 0x54420189e50f96 0x27bc1e789eb01d2) (w 0x3fc5d9808b117a 0x4c00a80870112 0x4140078037002e 0xf345c9891a917b)) (q (w 0x183c30489eb13da 0x21c0448bb3117a 0x22f600b8013002a 0x5440fa80d9123d) (w 0x111445e491f82a6 0x2d2e0b28080966b 0x64e5d68193086a 0x5940c8887d0101))))))))) (q (q (q (q (q (q (q (q (w 0xb04035832290fb 0x200c40282330aa2 0xb9443e84390f5e 0x3422d89cf04a2) (w 0x8145d7814d01b2 0x279c5d688bd087a 0x3fc0828bb3166a 0x5404180870112)) (q (w 0xb0600780370026 0x18660b4818b0c31 0x341a982510465 0x222c3af84310f5e) (w 0x2041b682e30c32 0x27ac074841d03ea 0x27bc22d83cf139e 0x2cd44f38bad0582))) (q (q (w 0x22407f8bb30116 0x4c00a8083010e 0x4140078037002e 0x2bba160c8bd087a) (w 0x182434c4619872e 0x4c5d982c10bd6 0xb060448087002a 0x1a6633b87d91051)) (q (w 0xb6c26cc4d9020d 0xbec1e6863b0c66 0x24dc45f89210d36 0x2344427885110aa) (w 0x17dc1d588cb119a 0x27545058a1f070a 0x54c48f8bbb0406 0x4401b800f0002)))) (q (q (q (w 0x1d400a8013002e 0x22404380390106 0x2da2319c0ff0116 0x214c4a187e90bee) (w 0x27ec50f88cf0f96 0x18cc201840b075a 0x4c00b8037001e 0x5e407f8083002a)) (q (w 0x191c31b84d88c67 0x202c40683cd0e76 0x237c4b78921084a 0x1fdc42c885110aa) (w 0x232446688d10706 0x286c1d689fb1416 0x2ebc20e84030816 0xdc0008633040a))) (q (q (w 0x1d400a8013002e 0x136603880ff0072 0x18ce0a982031449 0x8ca31dc03701fe) (w 0x12043d783d304f2 0xb9443e84310872 0x2eb406c800d04a2 0xbfc50f487d88e2)) (q (w 0x21f40a68205117b 0x250c4268b6913aa 0x2164429841711aa 0x233c3e5838309b2) (w 0x102c1d689fb1192 0x5c007863b0806 0x3fc0bc80150026 0x275226cc0370106))))) (q (q (q (q (w 0x282c43e863b88c2 0x1f2c102814d0896 0x232442c88d50706 0x5420189fb14ce) (w 0x4c04186330816 0x2da445e800f006e 0x299c46788531286 0x100c20589fb0f96)) (q (w 0xdc00784d90c66 0x20c00a8013002e 0x2da226cc17901fe 0x21544a189211182) (w 0xeac46788d110a6 0x2832319c5eb070a 0x18443198a11079e 0x299a319c1790c1e))) (q (q (w 0x24844fd885511a2 0x2045d683cd0746 0x80c0fa8a1b143a 0x64c40088328747) (w 0x213623582a509e6 0x213450f487d9436 0x12ec040484d879e 0x213443e48bd8972)) (q (w 0x184431983a30296 0xf321d1c6090c1e 0x2874319c8d3156a 0xe8c20583ad1436) (w 0x299a1d1c6090c1e 0xf2c5e7892315ce 0x10f423083cf0c1e 0x22c07f83a302f2)))) (q (q (q (w 0x5426c8083010e 0x3c01b80170026 0xe8c5e28b6a8747 0x3fc26c85eb02f2) (w 0xe8e00780370106 0x286c50e863314cd 0xe8c201840b13f6 0x5c26c860f0c12)) (q (w 0xf321d1c0150026 0x17ac30489ed16e6 0x27bc20e815313d6 0x151c4f48baf0406) (w 0xdc08282c10746 0x22c0438013002e 0x5744d9410581fe 0x22404380130022))) (q (q (w 0x25ac4d242c180e2 0x1e7c22d8445133e 0x102422e8afb14ae 0x20c00782c1087a) (w 0xb0601b80ff020a 0x26b21d1c7db07e1 0x57426cc9a9079e 0x21c00980170022)) (q (w 0x1c04038808b0112 0xdc07f81050812 0x13620aec2c10c22 0xb04308815d08ba) (w 0x22c0438013002e 0x3fc08284090e02 0x17ac5e5415d806e 0x246c2d642c18c12)))))) (q (q (q (q (q (w 0x1fa4478878b109e 0xf3c16044d989aa 0x151e20486428583 0x151a319c2650785) (w 0x39c0a88baf0582 0x5c01b815d0812 0x3fc04580870026 0x2cf4168415d820a)) (q (w 0x21441458941122e 0x224c0408a6d001a 0x5440c281fd01b6 0x18445958bcd02a6) (w 0x245a160c4090d16 0xee404082dd0516 0x2f3450f814103f6 0x36c00681530742))) (q (q (w 0x26ca16ec40902a2 0x61216ec2dd168e 0xf3c5e683cb1712 0x102438082c105ba) (w 0x283423384ca8583 0x1a6c3f787f70bd6 0x24dc4b98645101a 0x224444b884f10aa)) (q (w 0x2d7c4d48b31030a 0x102438083a10582 0x10245958a248583 0xee623283b885bb) (w 0xe845e68a1f0282 0xee20a0c2dd0812 0xf3c5af89a90a8a 0x102438083a10282)))) (q (q (q (w 0xf3c50f41418582 0x52c101820516be 0x10240ae814101ce 0xdc00781050742) (w 0x5400980170022 0x224043803b0106 0x41603880ff0116 0x10ca0a0c67b1051)) (q (w 0x11b421a415d8966 0xe408289988583 0xb764838548820b 0x1d7a1dcc6cb0de5) (w 0x1f841f843cb82d2 0x162431b85ae8997 0x151e32e85508a8b 0x2d2a321c50b0de1))) (q (q (w 0xb8c0ae484d85c6 0x59425a843482bb 0x574448c08110fb 0x245e33c80809183) (w 0xeac48fc7931019 0x214442a88cd12e6 0x6143228893112e 0x6160b08463116a)) (q (w 0x27141e78bb51381 0x6160c2899d175e 0xc6c20083831375 0x5860b08463137e) (w 0x1f6433b85850bc9 0x125c39f89cd0f36 0x1fdc212842305be 0x202c3aa83288637))))) (q (q (q (q (w 0x5940c8808106de 0xb940c984310fde 0xc6c4de8bad054a 0x343e5800305ee) (w 0x15220c8c00f01b2 0xc6e18187590ec2 0xc6c4db84770321 0x237c1c1808300ee)) (q (w 0x22fc464885912ba 0x534466885112de 0x270c1e789c50c22 0x21d441f89071166) (w 0x403a83cd020e 0x234442a89210a8a 0x270420089bb14ce 0x2ecc4df8203083a))) (q (q (w 0x6140b0899d0112 0x1c401c89830116 0x3fc0088015010e 0x41401d89b9006e) (w 0x20520c8c0170026 0x27242a985490ee6 0x20041938551139a 0x1ec43f78803100a)) (q (w 0x2eb415282e50866 0x118422589b7137a 0x15143378191087a 0x20fc42189071262) (w 0x270c006887510ee 0x5341e680d9020e 0x215430889771242 0x232446889c510b2)))) (q (q (q (w 0x27043e58a67079e 0x80c200841d1376 0x5844ce8bb3137e 0x3c00089b9030a) (w 0x4c00b8011006e 0x21c0418075002a 0x1c407f808b0112 0xec01c81051306)) (q (w 0x2ebc554899c8003 0x27041e789c5116a 0x2d044e341618e02 0x17244e4850b030b) (w 0x270c3e0858f064e 0x27141e785f31382 0x213c0a6893f040a 0x13543f488f10bd6))) (q (q (w 0x1844566419181ce 0x95c1e5800c8637 0xf3c4e087c1078a 0x26dc4de831b138a) (w 0x64421e845b088a 0x1f2c444899d01ce 0x5842e983fd1376 0x4144c1800115f6)) (q (w 0xdc00780ff00e2 0x5400980170022 0x224043803b0072 0x125c1ea40018116) (w 0x24845c5400f8fa2 0x2344428885512de 0x258c48e4011919a 0x287a01dc96f0073))))))) (q (q (q (q (q (q (w 0xe92038c203040a 0x22e37180879516 0x4163c687931031 0x206a0b0c7fb0841) (w 0x176a0c8c81d0f0e 0x18a434243cb8b0e 0x1ed438d43cd839e 0x1e121e7c51f064e)) (q (w 0x258c4b7441d903e 0x15163f8880a884b 0xe922e9c6c30dc1 0x179a380c385087e) (w 0x152239fc1150a3e 0x23ea40dc83b120a 0x2076281890512ca 0x14f241dc51f0bd1))) (q (q (w 0x172241fc04b0a1a 0x1ef4285884381da 0x215636486f0909f 0x151242cca9712d1) (w 0x2b7446f48759572 0x224e08880809113 0x19cc44bc5950bc1 0x22ce3e287e88ce7)) (q (w 0x1bda45ac7c70fd1 0x22fe3de82670a2e 0x1b1c285872b0ded 0x9b412c800c91f7) (w 0x20e44b28872920f 0x20206bc00501ae 0xb42439c1c90146 0x2554474491d84ce)))) (q (q (q (w 0x1e424f893f90d6 0x73c3c1882a9283 0x1f5c219843505ce 0xefa4b5c8010f5a) (w 0x101c4f7c467071e 0x102c27b4a578f7e 0x5d2533c20d06f2 0x2aa60578a8b8c4a)) (q (w 0x2ad62b787490aa1 0x10d2566c4610749 0x249256ec3950942 0x3341d64afb92f2) (w 0x7bc587880a9663 0x2cf63c7880a966b 0x1e941e34b478dc2 0x1cb416643bd877a))) (q (q (w 0x1f4c13f83d2878f 0x147c395871a96b3 0xfca5afc6c70fba 0xe145634b67822a) (w 0x1b82223c44716d3 0x25bc4a1880f0f1e 0x2334467885110a6 0x2a46548888290a3)) (q (w 0x22125b5c50f0ded 0x72c0bb4b739276 0x9f424a83d296f3 0x2dee035832c892b) (w 0x21162a488451215 0x1104266490b925a 0x24b628886f88883 0xb2a5c4c28d07dd))))) (q (q (q (q (w 0x3342d6413b8276 0x2e3603581ae9717 0xfc25c9c72d0de5 0x293a5cac1150806) (w 0x4541f84bab8f8e 0x2de60598b78975f 0x2ece2fc81ef0255 0x246a5dac1150bcd)) (q (w 0x1f2c3f5491b95c2 0x2eee0f284ce95c3 0x2822484c9090a91 0x110c5dd4bc78f96) (w 0x2f3608c83f29797 0xf122b6c56d0df1 0x10141df4bcf84d6 0xa541f74bd184ca))) (q (q (w 0x2f5608780b897a7 0x21925ebc8f709a1 0x2f6603c891312ca 0x214c4574bdb8af2) (w 0x22be035832a90a7 0xf025eec1cf02ed 0x3bc1e04bdf81ea 0x219e433807897c3)) (q (w 0x221a5f1c8f1099d 0x258c441485790ae 0x22165b888849107 0x250a443c473077d) (w 0xdbc040494396fe 0x81c1524b7186ee 0x12940b2843096ff 0x4043ea83d497cb)))) (q (q (q (w 0x2fa601d85aa97cf 0x112c5594beb901e 0x2fb61c18acc9567 0x16aa5e8c7bf17a1) (w 0x1b342a84bef8f22 0x2fc628f86730e2e 0x14f25f9c63d0b55 0x11bc1df4bf580aa)) (q (w 0x2fe64a186e097ef 0x2fee3c98797101e 0x3945fec0d90019 0x17143d185cc97ff) (w 0x173606681308b8b 0x1722600c4750779 0x1f041e18c038f72 0x301e3e387ea980b))) (q (q (w 0x2ce2604c71f0fd9 0x200c56e4b398896 0x2fcc01d880c9817 0xaf43ce83c28077) (w 0x1fa2606c3ed07e2 0xd4c5b64c0f8f0e 0x17125b6c3f307e2 0x171a608c6590c16)) (q (w 0x1eac2e14c138c02 0x305e1c183d6982b 0x30661c2843f074d 0x306e0988ae3074d) (w 0x30760978a9109a9 0xf1260fc7551021 0x306a610c38f08da 0x133a611c5f9019a)))))) (q (q (q (q (q (w 0x1fa2612cbe71532 0x17f43f44c278bea 0x243e48785489853 0xef2615c457144d) (w 0x19144064c2d880a 0x16aa618c7f7185f 0x30ce1d38adb95b6 0x1eea5bbc3ff16ed)) (q (w 0xb4a61ac7d70d9e 0x30e614a8c3780aa 0x54c0aa80ad0241 0x23f64b088fc9877) (w 0x30f60318201035d 0xb4a61fc7f11031 0xb941194c4180a6 0x94417283229887))) (q (q (w 0x311e3a782f0988b 0x109646684251019 0x26543f483a70f0e 0x225644a85aa9893) (w 0x334468893b1242 0xe9a625c6310bf6 0x3346258c4d932a 0xe9a625c4610bf6)) (q (w 0x1e2c6194c4f884a 0x13448e4c518f1a 0xa541f78619123b 0x152c3304c538e5a) (w 0xdc15b46618cce 0x1fa43c3880c8ccf 0x23344b1896f18ab 0x11844ca8ac718af)))) (q (q (q (w 0x265462b83a498b3 0xa4c3bf8718932b 0x316e2a7865e98af 0x52a62ec56f0eda) (w 0x317e30c80e5004a 0x1772630c75d1491 0x11844ca4c638b0e 0x31963188a430bee)) (q (w 0x2922633cbc5140d 0x1e8437a4c698496 0x1e442d446f58df6 0x1f2c50346fb901a) (w 0x31b62fb8c6698d7 0x31be1ca846b0869 0x1e0c1a583550599 0x187c41789cb18a6))) (q (q (w 0x15a432f854f0ffe 0x12b43ed8c090dea 0x8d46348c6d0802 0x290c2fb8c5918ca) (w 0x167417b8c5d0c62 0x30265128c4b1332 0x29fa629c96f183d 0x2f0427b4a7f8a9a)) (q (w 0x196c23e4c5d8816 0x20aa632c80114ea 0x29a415c82d0f4e 0x68c62e882d809e) (w 0x13dc27c84a708fa 0x68e1d082110816 0x31a635e867b0101 0x2d3c3c14c718bd6))))) (q (q (q (q (w 0x11f453f8801169f 0x18446344c739056 0x8440d1837906e2 0x266460482f7144a) (w 0x2f0441441a39896 0x31de089808098eb 0x31741b880551656 0x11f263cc40b0d5e)) (q (w 0x13e40aa84a70342 0x31e41bc804f14ce 0x31e635486af0816 0x13cc0aa81a118e5) (w 0x31745e0837100aa 0x13c61d4c5d8816 0x28942058c5d00f6 0xe8463c82f70742))) (q (q (w 0x1a7c35486af05ee 0x16740d18999144a 0x28920d1cc091896 0x30240d186a99062) (w 0x30ee08a81528347 0x317625e84bf0101 0x1d341f782950f05 0x1f6c41588290f66)) (q (w 0x1a7c34e8c688e9b 0x299c27b83710e9a 0x100c5128211095a 0x29a61bc8a6898e7) (w 0x1a8e351867b09ee 0xa4423e8ac109e5 0x200453a83ef0cb6 0xffc35188290f66)))) (q (q (q (w 0x1aa4639898d095a 0xbdc1d081a30fb6 0x26620d1cc091896 0x2417846a39896) (w 0x2aa407e83950876 0x684056847d14fe 0x31a404f815502a6 0x1a7c34e867b0696)) (q (w 0x13dc3ed8829104e 0x1004418821109e6 0xe84632469d895a 0x12b4279869d05ee) (w 0xe8441882110802 0x1a8c51282f70b3a 0x17ac603469d9812 0x1aa6574899c8d47))) (q (q (w 0x2b1a554c7d91749 0x21441d24ba58706 0xd744374c6597f6 0xadc28e81bf0112) (w 0x2d6438683d7056a 0x1f2c3f585ef04fe 0xade2f78a54856b 0x146c38f84fb0a6d)) (q (w 0x17bc2ec87eb0b52 0x1af433486771476 0x293439282b486bb 0x20ac41487710fae) (w 0x18c4308835d0d3e 0x249446a82410f96 0x22b44648979128a 0x24ec49088cb12da)))))))) (q (q (q (q (q (q (w 0xad61c18ac711a2 0x15942c08a7518e9 0x20c43ec86770d7a 0x29d45e082b48bb3) (w 0x161c1ae85650b02 0x84430885d91476 0x24ec49289211332 0x2b1c46488d112f2)) (q (w 0x1f2c41884610c62 0x289450389cb0706 0x312c60481a30d3a 0x12ac25480808347) (w 0xd763b88af2856b 0x147c36387170bd2 0x159429b469d8fba 0x31dc2f4470d8ad2))) (q (q (w 0x154434f85810efa 0x19cc386853f17e2 0x21be30887dd0a3e 0x2eaa456c05502a5) (w 0x187c2f048cb8f8a 0x74404046218c42 0x12043b888169243 0x25162358be4924b)) (q (w 0x111c0408381142e 0x272c3be874f158e 0x1443328bf10aa2 0x1c7c437870d00aa) (w 0x1f7428f867308c2 0x290c51d87e70bd6 0x16743f485f70bde 0x2ec5438a06888f)))) (q (q (q (w 0x1540a98155022a 0x1f9c39289cb0816 0x17bc5218a3b0422 0x1df652685eb0bee) (w 0x23e446984470fd2 0x1fc43e2880d12ea 0x18c4512899914a2 0x68e0d18c4b08c2)) (q (w 0x3f2223caf512d1 0x844330486f805e 0x1fc42124af38406 0x2bd614883ee884b) (w 0xfc41f781111771 0x317c01386f696b3 0x2eae1f887a50c32 0x17925f2c5870b55))) (q (q (w 0x200c2a84bf1821e 0x312e2fb8bc49813 0x176262fc51f0bc1 0x17ec51d899915e6) (w 0x31a62ce85eb0bde 0x2f04040836f09e9 0x31d639387ea98e7 0x102c27c4c778f96)) (q (w 0x176630285d898f3 0x269263dc7c9163d 0x129c27a4c7d95d2 0x18c3324c7f88d2) (w 0x313a640c0a70ae2 0x692641c7f10706 0x1f2c4ff4c8580c6 0x189421a4c878f92))))) (q (q (q (q (w 0x19c5d64c898c46 0x322e3128c89034a 0x694646c84d0651 0x1984645865f0ae2) (w 0x17dc2f78a34991f 0x324e2b7865e9923 0x322e3308c8b191e 0x264a647c235059d)) (q (w 0x2f1a64ac5f70bf6 0x325e3f48bc78f8a 0x326619687551011 0x10de21b87b30861) (w 0x63c0fb808105c6 0x63e33084771916 0x1fa2645c7550659 0x17dc5214c9b992a))) (q (q (w 0x1dfc0404c9d8fd2 0x25544354c9f905e 0x127449f807890d7 0x24fe3e58c9c893b) (w 0x2ffc0d24955940e 0x59421b82e50612 0x207640e854897ff 0x2cac0aa80ad01f9)) (q (w 0x18430f86bd09ba 0x1440538c8100c6 0x2cae3088af30b02 0x20ea650c3a1054a) (w 0x3fc334883b8fba 0x234c1ea88190efa 0x25e447c88d512ee 0x2ce4528896912ea)))) (q (q (q (w 0x31a451d87f70896 0x17bc3088631142e 0x281c240877d8706 0x23563f4859d1942) (w 0x118c4bbc7f11019 0x18c459c8c7d1432 0x2acc1c189f898fb 0x26cc23180d3074e)) (q (w 0x31f44ba88f911a6 0x167453f8bc1054a 0x32860288c8098fb 0x1504090851f0e65) (w 0x241c019831b0a72 0x5a45d68323004a 0x10dc219819902ca 0x184457482e71006))) (q (q (w 0x200c07281928637 0x17a20c9cae90636 0x64a18dc5e30f56 0x328423b84ef0816) (w 0x194c46a8a6f0d5a 0x29420c9c59d15e6 0x285c3be85e3892e 0x20c450387e90bd3)) (q (w 0x64e0c988d514de 0x118c06987f1189d 0x29be1c189b314a2 0x13d44188a070c62) (w 0x283a650c59d15e6 0x34c5594ca38bb2 0x25d447c88d31366 0x17a46518ca59672)))))) (q (q (q (q (q (w 0x11a43f485ef140e 0x18c446a81931942 0x1fa20c9c59d15e6 0x12041528a070efa) (w 0x23565ff80808efb 0x20c4400896b0281 0x44c33c831a8283 0x167457988d492d7)) (q (w 0xdbc1bb877d08ee 0x31a42f4477d8326 0x1df63be8a070fd2 0x235623180d3189d) (w 0x31c434f8b4f1055 0x281a34fc8311002 0xdbc3f4869f14de 0x167453f863115e6))) (q (q (w 0x64c1bb877d18fa 0x17bc65185e88327 0x32940c987e9140e 0x167457986310efa) (w 0x321c2ec8bc68327 0x167457981930bb3 0x17a63bd88268327 0x26620c9c19313c1)) (q (w 0x1df63f4869f8bf6 0x268a537c5fb0fd1 0x1f2c2ec88d50416 0x1df4318878d0f0e) (w 0x68c51289550326 0xcb40b489068327 0x259444d45d9834a 0x63a44dc07910ca)))) (q (q (q (w 0x31ca0cec207033a 0x129c41884690282 0x2d3e0698c488283 0x2ffe066844b1891) (w 0x5d421a4c4f8bf6 0x31c63d6843298d3 0x31ce231844b1349 0x1d0c3a48c71104d)) (q (w 0x946404c719006 0xb940064c7d865a 0x1e2c56d83a89903 0x9d256dc7e90f1a) (w 0x15940c785d918fa 0x15bc1948b7b044a 0x67423b865f0ae2 0x63c05d8ada831f))) (q (q (w 0x13bc1ff8401192a 0xe845bd8235033a 0x322432f856f0c62 0x167423b84a1072a) (w 0x6761238a48831f 0xc1405d86f915b6 0x25143d7879f034a 0x23042fb81f702ca)) (q (w 0xddc52189cb0102 0x18c40c7837306de 0x197c2b8856f0ad2 0x11dc25083951912) (w 0x33456d418f8b3a 0xc8c3128ab484eb 0x2ec11a81a5065a 0x28642258c49132a))))) (q (q (q (w 0x81c3f480630f8a 0x11dc31884ad056a 0x25160668c488bb3 0x2ad650b8bff1331) (w 0x2ad25ffc4ef0802 0x16743188bff15e6 0x17660c784770bb2 0x13bc0a980510569)) (q (w 0x325408a80710802 0x1c62f585f71922 0x64c51284770bb2 0x29243638baa8bb3) (w 0x91c526814b0e3e 0x100408880bb0fda 0x31244ca87c30f8e 0x112c3f481f7156a))) (q (q (w 0x272c04082b50bee 0xdbc1bb8a43142e 0x18c40c785d906e6 0x10ca0c7ca250326) (w 0xe542ecc80305ce 0xe5423885d8932b 0x2ad602a81548bb3 0x22cc2fd8b2b1331)) (w 0x16741d08a51056a 0xbab895a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(7,11437553315291882471446),(8,11400502215452029059092),(28,3449173),(29,302086689431355714897386635284),(55,4787153799196942057399004414738564),(56,4543737652899404154688696310472768),(67,1607818055877279780),(69,257522057164172482776318492708),(107,25388696716618210033680388),(130,1720444882952634419),(157,455615133428830169469295992983),(160,631417429234182744340958544016),(174,75564800543959785789579437),(176,94905362591999278646181930),(192,70126220762173494038659208),(194,107602810417660974915190820),(199,67708000138508866308014133),(200,1720444884026638398),(201,995395578911785013),(206,125347882672165),(209,995342251188461613),(314,3394597273062567346201),(338,106115691405456),(346,106115691372688),(347,6980034645),(352,75564874330934981116141722),(366,214411881693260),(383,7919640661),(390,75564874330933331513090202),(395,954855487898918952),(397,999917878962077846),(403,1040450275608510614),(430,14094388955229109305462),(436,1807988108998335512592),(465,9408695262688423854230),(476,9003074085041038721187),(477,77078245241767559389659290),(478,846777897163456660),(483,69823915520289693616095396),(485,103367511432038939215175702),(486,139653010940059),(487,74357498236000171084529814),(524,49852094148566569341403767552728121356),(525,73751411801025943633731747),(526,1157556511578775726),(527,1031417234474549380),(530,169883070070844),(539,855787295844155546),(544,11806208975238712393773),(547,943348697684101032893089464342),(550,40546159957512831471812637399253688452),(586,93696104717477774434361385),(590,38083524784860919274651664),(613,7932955736791659724950),(620,217903139096943700241056792596),(652,70126110225840184721735812),(674,208915732987964),(675,1053963823471042717),(694,73753182891143743805882509),(710,2318615),(738,990910679573102740),(742,84628054382816122642833416),(745,13134568226422474448932),(747,15237582629114894598206),(748,8670825501389309190301),(753,139642205069367),(756,77380661420849021597835454),(780,12282388612),(781,77078097640791172657332374),(784,9076793500193768792262),(793,73752924434039987816964244),(797,864785690750591029),(801,9003074085041039229141),(804,106113677860960),(816,123160135106716),(819,10921089541962360733732),(825,9076811514592278274246),(843,6510272567),(844,9445881521098324631742),(846,63475342889755297241675563648638992502),(847,10201276501),(849,14563475559),(852,8634089657919538003996),(890,1062977070777794724),(893,114860497063739444026703932),(896,1387144423317872676),(902,1044956624082018502),(906,631424986976108392360141373607),(927,74357461274957479163650201),(934,633902377326325287181832536233),(943,7859114700806403817619),(958,10201514069),(1027,3416365),(1037,213862125879372),(1038,3911160153072286081028),(1045,1153061708313116862),(1046,62870636635070971071570060),(1053,1040453574210543766),(1055,8560262144832021143685),(1056,218255339962372),(1057,73752444949314404688797829),(1058,220459195646028),(1060,3318039),(1061,224852409729028),(1062,6899861500321688936592),(1063,8449581680390569140357),(1064,93393504530379917767442468),(1065,3481897),(1066,9003074086690508021956),(1067,3547417),(1068,3121463),(1069,1697280615260121800708),(1075,215507366297616),(1077,3285263),(1079,7822230225905956069522),(1081,122607426191521),(1082,169883070201916),(1084,797232253143072912),(1085,9003002020299303198868),(1086,75564800543959785789448349),(1087,2547993),(1089,3449113),(1090,3121433),(1091,73751596268466680729280676),(1092,3121467),(1093,75564800543957035869487248),(1094,11437512784544503603238),(1096,619026846056118565188167508112),(1097,824254399589310608),(1098,1531274456747122708),(1099,9076798003793396162758),(1100,3547421),(1101,158882517467152),(1107,69219378967641615043338372),(1110,7969822195093433688214),(1111,71334187369105191335133341),(1113,1040472),(1114,843864),(1117,7919640663),(1118,140200551866512),(1119,8560320698775009304709),(1120,619026846056118565188100399248),(1122,3416373),(1125,17047535735),(1130,4501419931883650039837),(1132,3449143),(1134,3547447),(1147,3547457),(1149,1099005318041084068),(1150,3252549),(1153,71333560125763489279221905),(1155,125905692565650),(1156,217710416576588),(1157,191871893323852),(1159,224307486343244),(1163,1013432526134689936),(1165,2793753),(1166,8560320675682312306821),(1167,208913383784499),(1168,105015038632080),(1170,14094388937636923261046),(1174,73753182891143744343089316),(1180,3514721),(1183,15033081911),(1184,38083487868852574695440400),(1185,3121509),(1186,3394597273063037247513),(1194,15033876565),(1205,8302007728899599098009),(1211,208915732856892),(1214,3137847),(1226,8670825501939333521581),(1271,9002880405515030405284),(1301,19647258416743740181053460),(1321,815244452360765572),(1322,6980042839),(1323,8449478083303542390937),(1324,3416421),(1325,15436906601),(1326,1008923976489705526),(1327,9003042553245705347282),(1328,604183958291969789878715752532),(1329,1008923978502971476),(1330,117657945514073),(1331,9445602264932320223377),(1332,106114751733918),(1333,94019318333572),(1334,99517145063570),(1335,7919542297),(1336,123706736386205),(1337,140204578783436),(1338,17114816716),(1339,15637332056),(1340,7919689829),(1341,208914457526331),(1342,3449141),(1343,129207449059484),(1344,3911115109376611991556),(1345,864796144299327633),(1346,3416405),(1347,1387141674270367764),(1348,3481957),(1349,995382389537726610),(1350,11400574283493642354724),(1351,1697253593662491852804),(1352,2629913),(1353,1026915284316102803),(1354,64878166155349),(1355,3383607),(1356,2629943),(1357,3383655),(1358,75564800543957035869528208),(1359,75566940623001157109170323),(1360,852071),(1361,3416445),(1362,3121473),(1363,36875816580963393488781337),(1364,9408852906269715513494),(1365,1715907196317302816),(1366,1053966022695665877),(1367,128657961754837),(1368,584378427639960483573290868876),(1369,169328750534676),(1370,7969822195093433688212),(1371,3514709),(1372,3121461),(1373,11363649245956354228265),(1374,12544673227633303633940),(1375,14563590248),(1376,123708011561121),(1377,11363649245956354228269),(1378,1387164214124494893),(1379,11363464594523139973161),(1380,106114550341785),(1381,208922041221180),(1382,1387137825644060708),(1383,73752334156244027620753565),(1384,1531271707766267924),(1385,70124486700666123354374188),(1386,15126879644474134904882),(1387,1711434934314827805),(1388,9003002018649833939091),(1389,3394597273062567346196),(1390,9224241334949502181530),(1391,36876591371250931803324466),(1392,6980042807),(1393,2531609),(1394,9076798002144061595846),(1395,3547445),(1396,128657961754781),(1397,3137857),(1398,9076798002144061595798),(1399,100617327755396),(1400,9003002018649968648340),(1401,995412078834753689),(1402,74355948497810652570968233),(1403,100065961246871),(1404,9408839395470833500310),(1405,3383639),(1406,9076870067985375895718),(1407,604171565474004530247530422421),(1408,3383679),(1409,73752924596187168735658117),(1410,959366237305086084),(1411,9002970478057333629075),(1412,9076770979996407218326),(1413,73751411801025943633600659),(1414,14056855885013754511392),(1415,1715907196182986784),(1416,73752777004220180549836948),(1417,609131183648982553635815882898),(1418,1058469072567107740),(1419,3911115109377417396240),(1420,1004422574141300882),(1421,75566940623006104307515555),(1422,57181517652053),(1423,7919558741),(1424,115457101795695840646062142),(1425,3219755),(1426,8449424030211402571912),(1427,12544222866020157857812),(1428,9408695264337355686042),(1429,37389020318918080319847889186436882577),(1430,9076626847213192241302),(1431,1035933475331153984),(1432,11363577188362316185625),(1433,3449189),(1434,36876222431851013101453337),(1435,3481901),(1436,208913383776309),(1437,1777782),(1438,208914457845820),(1439,1908854),(1440,1603338098971279396),(1441,9002857885867424645283),(1442,9002857885867424555155),(1443,114861087431616193936982052),(1444,7859141721854412218504),(1445,842268798367260816),(1446,1044961022799683748),(1447,3394597273063037247517),(1448,2629941),(1449,9076843046387410722982),(1450,75564800543957036674867354),(1451,14563876960),(1452,609123930094064865860968980624),(1453,6789122479188201242720),(1454,70124818809623892515430536),(1455,127008962699430),(1456,7121271975400382447766),(1457,97318120980524),(1458,109411608485912),(1459,74356870835014338048475289),(1460,11363464597821876183081),(1461,9003056068993060470917),(1462,74355727132375418508853392),(1463,105015240040592),(1464,106114751766686),(1465,3514649),(1466,7010591510958393573526),(1467,869295345141883030),(1468,119859250946199),(1469,71334187369106840803901597),(1470,1396149973036736550),(1471,869299743993634973),(1472,9113547359708362719386),(1473,470474041341877438548947452054),(1474,73752444949306705825702020),(1475,64878099079256),(1476,74355948497810652570919075),(1477,102761941677051505598177305),(1478,66498484090646673965162644),(1479,6913040439),(1480,1711437684167639085),(1481,73753182900152593737392292),(1482,74356870862035935812722841),(1483,9408668240540568117398),(1484,720983),(1485,3416349),(1486,109412682227752),(1487,73751411787513495148585108),(1488,9003074085041173471428),(1489,852023),(1490,11363464595622852927529),(1491,843877),(1492,70126146975189502417723528),(1493,4564089388656708260367152123125813),(1494,12550824068),(1495,74356870862036485904154777),(1496,71333560175304735051776163),(1497,84628386424216046014742548),(1498,74356907868128918665355417),(1499,11400484201054459166740),(1500,824251651749822608),(1501,11806208975238779346969),(1502,74356059191786443801772182),(1503,8560118009301034098824),(1504,140200686117008),(1505,5839167543),(1506,720951),(1507,17047142519),(1508,117108257234972),(1509,11806208975238712238105),(1510,74356870835014338048475283),(1511,73752924452054386326478996),(1512,8449478083853298319529),(1513,74357461157846844609806505),(1514,64987511238522682488291475),(1515,15975173135897138167840),(1516,185270796533776),(1517,364833354346119184),(1518,1004422576154566802),(1519,73752334156245677089636509),(1520,73752334156245677089636505),(1521,1873533183275270176),(1522,12544200349672563974164),(1523,11437373172956055093273),(1524,14056833363716612964372),(1525,302090013977359655127617077268),(1526,1387138925357015076),(1527,12544339963460102823956),(1528,74357129233564152391475347),(1529,12544222867670566584340),(1530,8560262136585549848729),(1531,73751374907537796214587549),(1532,14056905430107817787428),(1533,32644834507276463230050340),(1534,729669461565677700),(1536,7121271974300132548756),(1537,9002984002600916377748),(1538,65289853454972069885542548),(1539,6980165720),(1540,138003340689595),(1541,8670839012738215633050),(1542,3854113441943309170948760694587529),(1543,1007704),(1544,1013427027301343380),(1545,9003002018100078592148),(1546,9113790571682373214404),(1547,11437512780696078565398),(1548,1387144423317872660),(1549,217895582757101217208311382024),(1550,217897094172621145327458762760),(1551,208923114831932),(1552,9002853380617992962196),(1553,240186059508878591315727818760),(1554,215421214167891416914088689689),(1555,7919558681),(1556,7919640601),(1557,1144019866924589109),(1558,7121289988698977632404),(1559,1711434935120134173),(1560,1711421188741750813),(1561,227807566732857313112256561172),(1562,77078245471474781429055651),(1563,8560118009301034123417),(1564,70126220762173494508462233),(1565,65289927187904618030112904),(1566,66497856833785376866992273),(1567,1720444884563509310),(1568,8560118009301034123409),(1569,68311208692245968312369315),(1570,56826413396899792099238028),(1571,1076455979997290658),(1572,414379548256673812),(1573,6510256183),(1574,1387157067768700948),(1575,414377898922123289),(1576,35968937730808280984756244),(1577,230913347387452),(1578,208913384013884),(1579,77078097843478997297914025),(1580,414379547786846249),(1581,1058469072567173324),(1582,140200551833744),(1583,9076838537839309938898),(1584,15301713965),(1585,103367511405016791560798230),(1586,32644834507276463230066724),(1587,1491032),(1588,5071142200200959281524266887250066),(1589,1491063),(1590,12214607957),(1591,75564985024913521125859482),(1592,77380661362296176107815099),(1593,102265050865717),(1594,64877964754985),(1595,55531243233321),(1596,77378373745322217379725465),(1597,712789),(1599,77380661164111403284799648),(1600,842268249550897284),(1601,4685887358876984451092),(1602,56825896815999337094086801),(1603,14362787959),(1604,8154447273364238590130),(1605,6936768500367971418221),(1606,4787114188440341623141830654820492),(1607,8560081976655522889765),(1608,123159664336981),(1609,1067476271821963476),(1610,123155503587413),(1611,17047142488),(1612,940891255864444023345192583260),(1613,123155503824981),(1614,15033352277),(1615,631424986976108392359537131664),(1618,702612125109411893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2391714,get4 s2391714 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2391714 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ffe50b899515d1 0x234c55980cd1331 0x31f659c897511f2 0x2eac277840117fe) (w 0x2eae23b820b0c62 0x4440eb8195029d 0xddc15a8bfe83af 0xc6a5ffc4771756)) (q (w 0x75c0404ca1822a 0x100427986ab0d42 0x2ffc3188c7d0416 0x2eac1b78377056a) (w 0x64c0c78a2508ee 0x75e5f4880c831f 0x2eae06985fb1891 0x2cac15a4bff88c6))) (q (q (w 0x2cae1d0859d0cc2 0x11a463ecca5142d 0x2bcc2008b2b09de 0x31f2595c59d0c62) (w 0xfba651c6310942 0x20a41488ca78f66 0x2ffc4da4ca98e9a 0x13d44188bff9336)) (q (w 0x15c419482e31582 0xe5464486650ade 0x1674330863108d2 0x262a655cb2b1946) (w 0x31cc65289a51756 0x2cac3188cab1757 0x9d62fd8274994b 0x34c4068ab90759)))) (q (q (q (w 0x8d413a898108c6 0x19942b78571065a 0x18c423483951912 0x1fc45958ca30b3a) (w 0x2cac3188bab194a 0x188c30f882884eb 0x53c00480fc8ae3 0x1aac0b787df0542)) (q (w 0x13cc5c183f107da 0x4442008469072a 0x3f43188c7c81fb 0x2bcc1bb82b50102) (w 0x198413a837306de 0x264207ec3a10b3a 0x17bc2fd86bd122e 0x5045ff49178bd6))) (q (q (w 0x19942b289171166 0x18c415a83951912 0xdbc1bb80fd08d2 0x5062ce866104ea) (w 0x245e3f0811b07e1 0x26062f785fb1321 0x2602579c1ff0101 0x2ffc04088b3122e)) (q (w 0x2bcc0a0883109d2 0xdbc1bb82b5072a 0x3f4318859d0cc2 0x289407e8bab04ea) (w 0x3f60c98631031e 0x13cc0a0c1f70101 0x27820c7c37906e2 0xc8a07ec1a301fa))))) (q (q (q (q (w 0x64e23881ab085a 0x68e2f287b50e31 0x9d63b387650aa1 0x36408585990171) (w 0x204006855102ca 0xb8c17282e7175a 0xcb41928b7b00ce 0x200c21944e988e2)) (q (w 0xcb403184e88b33 0x213419144e988e2 0x3022330c4710356 0x2eb421b843302da) (w 0x2bce0338315109b 0xca406c80e51901 0x2cae2388063187a 0x2e0e2388c8d0355))) (q (q (w 0x1ac033830f1099 0x11c42748b2b1706 0x2136172843289d3 0x364072800d175a) (w 0x9e41eb4b2b88e2 0x25e456a4b8381fe 0x2eae2fd8bc495ab 0x2eb40b488050869)) (q (w 0xb9c033800d0aa2 0xc945bd832d05ca 0x159c0534bff88e2 0x1d2407d85510046) (w 0x6ac191816d02d2 0x19862388661035e 0x2bce238806b15e5 0x175a646c3750101)))) (q (q (q (w 0x1c541fb45d78cd2 0x25944a787628e2b 0x22823b1c549120a 0x14127883912ca) (w 0xbc0b480fa849f 0x64c41cc1af0356 0x2bcc33048a180c6 0x5b4218466197fe)) (q (w 0x20e4035830f0aa2 0xe5423885d90cc2 0x10c608c83f0861f 0x2dba41cc6cb0465) (w 0x311400649058146 0x18f42fb8ada929f 0x2dbe4838a4895b7 0x64c4e587e70e4e))) (q (q (w 0x364072894f00c6 0xa945e38063187a 0x285a0c9c477094e 0x18f42fb8c490896) (w 0x2ffe4bc88de929f 0x2acc2118ca39192 0x28441c187f70896 0x51435c4ca59402)) (q (w 0x253c652883109f2 0x3640ab81770c52 0x30f426381ab0176 0x11dc03e807b00c6) (w 0x1fb2263c1930902 0x1f9a4a7c71f0bd6 0x23e44724ca58e4e 0x55c4ba842311cb)))))) (q (q (q (q (q (w 0x2ec2d381a91672 0x1fa45598cab8896 0x202c4ba88f911a6 0x234e1c287f70896) (w 0x11dc3aa8cad942e 0x2f045e381930902 0x32ac3f44caf898e 0x64e0c98a169963)) (q (w 0x1e6c06c86d716dd 0xb5c2cf81a9064a 0x10843f38b3902ae 0x237c4ae896f0846) (w 0x2324466897912c6 0x1fdc1c28ab30fd2 0x32c4192c8d30896 0x32bc0c983850fee))) (q (q (w 0x12042638bc1178e 0x64e512847701fa 0x22ca263c23515b5 0x2bcc0d7459f8bee) (w 0x1c9c5d148cd9656 0x2cae60488cc92bb 0x272c5b7c7271491 0x18b45d18275195f)) (q (w 0x32c657988cd0356 0x1a9c2b587330a81 0x17945958275064e 0x1e9c3168143026e) (w 0x23340d581af0f62 0x17bc65889ff15e6 0x50e2748c970bd6 0x294450b849711a5)))) (q (q (q (w 0x13a65e38a070eaa 0x178c3fb8cab0649 0x2f1c1c187e9142e 0x20c40a18a0709d2) (w 0x13d4277840b12aa 0x289423b80fd0326 0x1c6437587ba8287 0x232c65641938fbe)) (q (w 0x1b2c191822b0326 0x1d5420e8769120e 0x18ac558800d0c32 0x5dc2a5854f0c5a) (w 0x30f40d580d901ca 0x12a425582b500c6 0x13bc24084ad0942 0x3f40a1840109f2))) (q (q (w 0xa920a1ca2508ee 0x2f120c9c4771142 0x3342634325992a 0xe844c48a010cc2) (w 0xe840c983250b3a 0xbd419143258b3a 0x112c62887e885eb 0x28044fc80cd0c7a)) (q (w 0xc945e28c951312 0x50c51280fd192a 0x20c45e3877c864b 0x16741d0819309ea) (w 0x50c512847701fa 0x1a7c5e24193864a 0x131e41e8004883b 0x1072274c29306b1))))) (q (q (q (q (w 0x55c0d5441d8286 0x12045e0842300c6 0x20c44bc84f511be 0x22cc5598a091192) (w 0x3341c287f70896 0x10744c489f90bf6 0x11dc07e83250326 0xc3a0c9c143144a)) (q (w 0x3f42ce83a10942 0xc3e0c98143144a 0x334628863d1485 0x1fa450b844b1332) (w 0x50c512847700e2 0xbd2038c30f0326 0x5dc004802f0a9e 0x6ac0d780af01f6))) (q (q (w 0x12a425582b500c6 0x91442042f588ee 0x2942192c389070e 0x12a63f4841d8f8a) (w 0x1c427a85e39062 0x3f40a1830f05ea 0x289423b83a10b3a 0x1c60a1869f0326)) (q (w 0x50e3ed8801105d 0x31fc0c9c8311485 0x28943f485f714a2 0xc3e32588d485eb) (w 0x1e343c387cb1346 0x198643580788c5b 0x1fc41c1830f1365 0x1bae28f8bf48d4f)))) (q (q (q (w 0x18b417a86a7140d 0x128427742f580e2 0x289423482f50802 0x1f7428f871685eb) (w 0x1a9e03889b28c5b 0x118c399c64b169d 0xbd617a869f0d4e 0x20c434fc6770d71)) (q (w 0x26cc3258c7c8d4f 0x21ae5f7880c907b 0x1c603882f51079 0x311a17ac83118fd) (w 0x3244531483d86a2 0x23363e08b069143 0x50a469c7bd11f5 0x1545924143896e))) (q (q (w 0x237e1ff8b5c91ab 0x572007c38b001d 0x1c842e9415d872a 0x20fe307883e8ba7) (w 0x31ba47dc7d718ad 0x1f741e749558942 0x17362fd85cc879f 0x298252ac5f314a9)) (q (w 0xe544604a618bee 0x298e2018b589183 0x1234ec72b0d39 0x21a403c4005908e) (w 0x21964328078908f 0x24a03cc86d00f1 0x2274110409390e2 0x88644f822090d3))))))) (q (q (q (q (q (q (w 0x15822a4c90d0a91 0x24ac30e45619222 0x1d064a687408c3b 0x1d023cdc95f0f35) (w 0x256c2b0474192f2 0x21b649d89288ac3 0x1872049c93b0125 0x25b4470461d9276)) (q (w 0x21a64b1886890e3 0x22c244ec8f91185 0x23e4110489f91f2 0x21964b288648443) (w 0x131a430c96710c1 0x259c16e44c792ce 0x21de4b0887685bb 0x2522452c9611149))) (q (q (w 0x24d448048b192c2 0x1649a80049187 0x152203cc93500f1 0x23b44314549926a) (w 0x223e476888e90c7 0x22e2455c8ed1155 0x11c446048b991da 0x5ce0b9800c9183)) (q (w 0x340b9839d0871 0xe0c1ea48e1900a 0x1e943dc85ca91db 0x1e7c3d885c891f3) (w 0x24361cd84389203 0x2386312880511c2 0x18e432687f31211 0x10da488c8111016)))) (q (q (q (w 0x24a6152808102ca 0x164c085816f0171 0xe743af416f873a 0x24d63de86f89257) (w 0x24a249dc7ad1701 0x2526234836f06ee 0x10ca1ddc8010775 0xe5425b894d9002)) (q (w 0x59425a843692b7 0x232c14d800c92bf 0x15bc2b585ca92c3 0xe1c1c4884092c7) (w 0x5b4402895492cb 0xc54188803492ab 0x25b606e8bd492cf 0x2ca24bcc7bd14bd))) (q (q (w 0x1eea52fc395096e 0x28f2558c7bd0d92 0x18ba579ca450be6 0x231446b4b07900a) (w 0xe0c47683a7164b 0x28d42fa89929653 0x17f4522499394ca 0x1e7c21a4b2b9336)) (q (w 0xe742e285c3015e 0x16642a84b4f8b26 0xb941504b5985ca 0xfc43d387df0866) (w 0xcb25aec39507da 0x2e0628b80330ed2 0x2f561b9840b09dd 0xdbc5b8811116b9))))) (q (q (q (q (w 0x11a42008bd509de 0x1b343a94b5d8942 0x11c44814bd58ef6 0x534162814e9207) (w 0xb1613c83d701fe 0x2fd63cf87b10b8d 0x30f623880630645 0x311e0e580b30241)) (q (w 0x28fe51f87271389 0x315e3eb877b0e2d 0xdea637c7d107a5 0x21b42ee4c7d80f6) (w 0xd8c220486d91b6 0x236e02b85388883 0x1c5c63fc7b50bc1 0x37c0bb4c918a3e))) (q (q (w 0xb7a655c1af0356 0x1639e8005116e 0x32b61c980df0781 0x32c61c88257077d) (w 0x32ce03c89570eed 0x2b1a65ac0cd074d 0x205a65bc8f1118a 0x2c941d4497d92fa)) (q (w 0x32ee11487ba9973 0x9fc39186c30e15 0x1f3c59047d38fa6 0x32f61a587829643) (w 0xa7c3a182230de5 0x2d7c38b83550f0a 0x1e1265fc51f0d8e 0x330638b871b06aa)))) (q (q (q (w 0x16aa661c3530541 0x33162fc80c70c7e 0x1b82663c7430f05 0x124c42346e18486) (w 0x2d4426744938922 0x2dc2664cc190912 0x332e27c84f30956 0xdfa666c4891795)) (q (w 0x1bc2667c07f00f6 0x133a668c5070e56 0x10fc6644aeb95d6 0x334e13483bc9993) (w 0x6d60da81b71031 0x33561b084850999 0x335e0ef8487099d 0x32fe3ee872b197d))) (q (q (w 0x155e2d585570b59 0xf141de838d0825 0xe341fc83c099b3 0x1106244844099b7) (w 0x37c66ec0f10019 0x95c5bd855099bf 0x338e0f584ce99c3 0x7b40984ce58886)) (q (w 0xfe41df4ce7807e 0x1f2c4f24ce9871a 0x1a9e30286a699d7 0xfba676c6691031) (w 0x33be1c683f9095a 0xcfc1eb4cf18fb6 0x33ce2fd87ec867f 0x17267ac0670069)))))) (q (q (q (q (q (w 0xb6417e82fb0abe 0x1b2c37c42fd846e 0x33de0f688468abf 0x33e625683f909e5) (w 0x1ae267dc5950f75 0x2ec55e4cfd8c0a 0x1b1c39586f2957b 0x2f1c3538a0099ff)) (q (w 0x26b2353c7cb190e 0x12b41d14d0199be 0x193e485864e8747 0x242e4d9847913c1) (w 0x340e1b381ed09a9 0x34163df826b19b1 0x205a1b5c8c706d5 0x33cc51848c7892e))) (q (q (w 0x111422589e899e7 0x34263bd882e9a0f 0x202685c5fd0fd9 0x317464f4d0d8236) (w 0xc6c3d885810236 0x2d9433b85e10d6e 0x1f1c4cd8989132e 0x26043e187c50f96)) (q (w 0x1fb43f385eb192a 0x1efc13588868237 0x33cc08d898e910f 0xe4c1c88cdc8237) (w 0x1c624cbc3bf077a 0x266e3ef86cf0536 0xd861b084910999 0xd8c5b2c1ef09a9)))) (q (q (q (w 0x327e33b8cfc992b 0x293224ac38b0929 0x33f651d8cf396be 0x108a362c6c50dbd) (w 0x114456b41b18362 0x37c0064d0f8fee 0xbf617e84c69a23 0x133a689c3f91995)) (q (w 0xef20d8c4870362 0x19a461f4d158826 0x34661358cfe9a2f 0x293268dc4451449) (w 0x13ec37b8d1d8d8e 0x9ac68280bb0b5a 0x15542bc4d058f7e 0x7bc31e869b0b52))) (q (q (w 0x1e2c6828a489a3f 0x1c7c4b780390fd2 0x34162fd87270e4a 0x292452687bf1a31) (w 0x348668889b09a33 0x341440587551a31 0x1c9c3928d1b0fee 0xc6c2c08d0c9a0b)) (q (w 0x19dc302851f0d6e 0x33f451d8a07053a 0x29343f487c90f96 0x17ec41b88351492) (w 0x2cd61b18b349a1b 0x340c66b8bd91a3d 0xb6c3bc874097b3 0x1e458b878912ae))))) (q (q (q (q (w 0x340c66a8cd70fd2 0x202c4b4897511ee 0x1eea4abc8b30fee 0x5ac05b85510ffa) (w 0x341c980df0352 0x33fc668826f04b6 0x191c4d989570eaa 0x1b1c3df864b0c6e)) (q (w 0x17ec4598a510fae 0x32c17e4957949a 0x1e2c42f85ab017e 0x1fa4432886703ca) (w 0x340c66a8cd709aa 0x25bc47b889d0072 0xd8c4ab880d12ea 0x1fdc51289e11492))) (q (q (w 0x1c9468285fb1a36 0xbf64cc811b0e4e 0x255e4b780390b51 0x18f417f88090f16) (w 0x178e2f18a429a0b 0x1bdc3aa84fb1a0a 0x1b1c3df826b1a32 0x336a682ca49149a)) (q (w 0x1f2c5f98a070176 0x25bc01c87e90f16 0x178c68cc63d101a 0x1fdc68289e1089e) (w 0x178e52487bf0bf6 0x2942682cd1318cd 0x1fa43e286a719f2 0x34144f0844f1a32)))) (q (q (q (w 0x1fdc52487bf0bc6 0x1c94393871f0bf6 0x28c408d82fd1332 0x23dc66a8bd885fb) (w 0x24e44b7803912ea 0x18f43fb880d12e6 0x33144d98475144a 0x20343c5896f0072)) (q (w 0x10f43fb863d05fe 0xe42d845e38bf6 0x2e6451d46a792de 0x22cc5288c9f17b3) (w 0x178c2fd8d0d1486 0x46c393872505fa 0x25bc01c88948bc7 0x17ec063864b1a1e))) (q (q (w 0x178c23a88959366 0xbf6518899905fa 0x17842f1c7a30de1 0x181428f86770eaa) (w 0x2e2c51d880b09f6 0x1f2455b896f1486 0x234453e863d0f16 0x31243f48a510fbe)) (q (w 0x22cc50386c71566 0x292452680cd0896 0x17ec3fb89f5178a 0x313e31e8c4e998b) (w 0x1c94393871f1989 0x33562f588b2998b 0xbf45188cc51331 0x2a9a08dca170236)))))))) (q (q (q (q (q (q (q (w 0x17e45f942fd8c7a 0x2f962f88be4954f 0x2fce23c80df0789 0x331608c8597064d) (w 0x348267cccdd1345 0x243a682c9b101e2 0x108c39d815f111e 0x1e542d4488f8842)) (q (w 0xd5414f4d0d8dbe 0x1b863ae86e09a27 0x202c68ccab90749 0x1f3c33588149a37) (w 0x2a244b8880a902b 0xf02370c6e10eba 0x95c0068cdf0726 0x274c4d2899704d2))) (q (q (w 0x115c22d845d13ce 0x1ec42f04d1f887a 0x348e23b84f89a43 0x1722587cb0f1021) (w 0x2b92692c7a10f6a 0x349437b4d278cee 0x1faa694c7bd0a16 0x4545844d2b8bea)) (q (w 0xff41f94d2d8fc2 0xa744494d2f871a 0x100415a83ef07e2 0x31422483a69a63) (w 0x194433a86b89a67 0x1cbc116829e9a6b 0x1eb43db87170e3a 0x2ede5db83a89a6f)))) (q (q (q (w 0xefa5dec3951779 0x34e612e838f08da 0x34ee1c1848f07a9 0x10d269ec22b05e1) (w 0x213269fc39d02d2 0x5c5db484d8736 0x845c54015802a 0x22044628a850752)) (q (w 0x5606480150262 0x1472010c34d1a79 0x162c38584c711fe 0x209a064c78b0b0e) (w 0x343a1d4c35306aa 0x162e063864b17d2 0x347a47fc1ef1845 0x11144f34bb7888a))) (q (q (w 0x7842674be988ae 0x11ac0ba4c23891a 0x3268fc43b0866 0x9946164d3d8a2e) (w 0x350e3dc85c69a83 0x34f26a2c6c70e35 0xf0c60283930722 0x16ac48d812a980b)) (q (w 0x2c941eb491b83ca 0xf5c43f812c964b 0x81c1bc84f890ff 0x352654285aa9a8f) (w 0x1b9255dc3831575 0x14344214d4b8f2a 0x353636687ba9087 0x4726a7c58f0b85))))) (q (q (q (q (w 0x179c2f081d3015a 0x1f7c14d83f69aa3 0x116c2664d53872e 0x15142478aaa9aab) (w 0xd4c0ea84c29aaf 0xfc2261c5e507e6 0x2ed418d87b91042 0x352449b4821822a)) (q (w 0x8c01782d0926f 0x133c548812e976b 0x2c36586880c9a93 0xee2c3863d0075) (w 0x131c4b280bd074d 0x135205ec867108e 0x2c5a6acc36703e2 0x1354611848b03e2))) (q (q (w 0xaa41d241f1899a 0x1fd440642a987a6 0x1dc44be888c9ab7 0x1f4438d871704f2) (w 0x237415484cc92fb 0xaa61c188f715ce 0x15743b986130ec5 0x205c61f8abb158e)) (q (w 0x25fc462880b101a 0x223415488d712ea 0x1f443f8838308ae 0x131a3b9c27f091e) (w 0x2c4255dc0bf0196 0x1e642ee4b1181ea 0x7444144d5d87ae 0xc6c3d88597023a)))) (q (q (q (w 0x2a3a08ec6770bc2 0x202a13dc27d04f6 0xe9213ec7f30eb2 0x59c3174a8f8706) (w 0x18be39287e682cf 0x1ef43214d5f8f8e 0x34b628f8d2c8c87 0x2aa628f81151551)) (q (w 0x18b263cc20318f1 0x35863638b5f1a26 0x1b9a0a0c2070281 0x8fc42046e7848e) (w 0x358e06083a6847f 0x54a452c8a5108d 0x309a6b2c4030222 0x147c6934c278f92))) (q (q (w 0x23c44628c4c9acf 0x6062018180989b 0x35a63bf84af104d 0x356a698c7df1a61) (w 0x1f5c6b44d5b8c72 0x3142fe8c489ad3 0x2c226b5c64508c6 0x35b608a87e10c06)) (q (w 0xfd26b7c10d1691 0xdc415a80810222 0x202a1fac40b06f2 0x2b3a6b8c7f30eae) (w 0x2c2a6b9c7c108f2 0x2d0a585c393080e 0x15b25a1c7bf04b6 0x1f6467d456d8ae6)))))) (q (q (q (q (q (w 0xd4c1194cfb8ffe 0x2dd41f6434f869e 0xb061c782c087db 0x2f3220fc267083d) (w 0x1fc46174b758732 0x35d63228b0c979b 0xb426bbc3491919 0x2f926bcc2cd013e)) (q (w 0x25bc4354be58c96 0x35ee4688a7d156e 0x27044e285ed1385 0x35fe31e880c9afb) (w 0x36060a7802302a5 0x360e1cb829b07e5 0x361633a87ff1051 0x361e074860f0b89))) (q (q (w 0xb526c4c1cb023d 0x125c1ed4d8b80a6 0x11e41de43db8716 0x24de49b86949b1b) (w 0x2ccc37285a315bd 0x171a2d1c80912de 0x147c29e4b05960a 0x1e646bd83aa9b1f)) (q (w 0x11ac0a084ee9b23 0x365623a8cda9b27 0x26ba6cbc45b1721 0x20ba6ccc00d01be) (w 0xe4420d4d9b907a 0x7ac31f89368837 0x13413382d4926f 0x12443ba88169b3b)))) (q (q (q (w 0xd742f044918f9a 0xbc21aec51f0c5a 0x20449481cb1816 0xa346c9837306f2) (w 0x11ac1f883ef0522 0xad23bac3950942 0x1f361f782d300a6 0x75a494c0b31b11)) (q (w 0xa541f94c0b9b22 0x3cc3da85ca9b13 0xe5c5c44d91917e 0xb3401282d29713) (w 0xa4425e83ee9b3f 0xb346bc837c9b43 0x1b7c4a188109b47 0x17242e384fb0c62))) (q (q (w 0x250e32a85508dbf 0x36443648da58cba 0x1bea6c8c8bf0a2e 0xf0a37dca851546) (w 0x369e2c98a6d0f72 0x25bc01c8b331a19 0xe6408f4d0d901e 0x36ae2cd87ba9b53)) (q (w 0x161c32580c717d5 0x13c425781409b5b 0x3c46cc4daf89f2 0x7441f74db1935e) (w 0x5a40d64db387e6 0x13ec37b4db588e2 0x63e0c784f09b6f 0x36e61bc804505a9))))) (q (q (q (q (w 0x171c01880ad0019 0x1b3c0064dbb8b86 0x36fe25983ee9b7b 0x2026e0c3950522) (w 0x1edc6e1c2b5122e 0x35163968d449b8b 0x21526e3c0e10019 0x1cc437848558e62)) (q (w 0xa5439787cc9b93 0x24723d4c7b70f52 0x1ea45a947cd8e62 0x37123d4c2950e5e) (w 0x1ea438d837906e2 0x1cbc3ef82950a3e 0x24763f089288f53 0x2d4e250839507dd))) (q (q (w 0x347a6c5c3791b15 0x251268fc43b0396 0x25162fc863d08ae 0x20426e2c12102a5) (w 0x2a440954dcb9572 0x373e28585c89b9b 0x10e26e8c0a100ad 0x98c1e14dd385ce)) (q (w 0x246a6ebc0eb1bab 0x23743cd491b8c96 0x32e41eb479b97ce 0xa8265cc383019a) (w 0x5a40064dd98456 0x11c40d781a900ce 0x5be06e816e9bb7 0x2f5262bc6cd18ad)))) (q (q (q (w 0x1f845ba4bd58ffa 0x2a7603d8a9c96eb 0x25b24b0c961178d 0x1b1c668496d8b2e) (w 0x2fce1c98bf299a3 0xf6a6d0c7db1b41 0x1cc46ce43db8fa2 0x34ce1c28d329b3b)) (q (w 0x35826eec7c91175 0x11446184d618e56 0x36463de8d909863 0x2d6239fc6090e7d) (w 0x1ef46024b598736 0xee2f6803a980b 0x2c123bac3ff0ee9 0x1ed46dd4b058f82))) (q (q (w 0x1ea61ff87a89b77 0x34aa670c47919c1 0xb45c04ddf8faa 0x3263ca80c89703) (w 0x1dba1aec7dd06b9 0x2f6a3b5c76b0a9a 0x1a54349808f0aaa 0x2c841a183cb037e)) (q (w 0xe42d489731272 0x161c3e7866b12de 0x2c0440a85ed15f6 0x18f43f8880d12d2) (w 0xf2e3f0873e8687 0x2e022f6c7a11b75 0x31c48d46938a26 0x102c027814a8d2b))))))) (q (q (q (q (q (q (w 0x142c3078d248e7f 0x1ed42f1476f8c86 0x200c3a4843a8bc7 0x1f3e0b681ac8f2b) (w 0x310a40ac7d11a75 0x246e1cd86cf04a2 0xfc20f9c89b03e5 0x8e4420489b8802)) (q (w 0x17f44594239848a 0x2c862cb8bf0848b 0x13cc1a4809f1241 0x17c0d7434989f2) (w 0x1d242cc4921840e 0x20140b684348b33 0x2fc617183229703 0x22ca486c8031219))) (q (q (w 0xbbc0064c438bf6 0x10ca692cd3f0866 0x27f2176c4a305da 0x19c1964d3b8b3e) (w 0x378659d85c49b77 0x2e4264bc5fb192d 0x24326f1ca7d12de 0x9244b24de585de)) (q (w 0x15444018d249bcf 0x2a242e94d2582da 0x37ae1358d729bd3 0x1fb268ccd190a89) (w 0x37be5018ded8e4e 0x25326f8c4a3086d 0x2eb45aa494d894e 0x2d56238816d100a)))) (q (q (q (w 0x2c526f9c0cf12c9 0xe3c1e04b158a9a 0x2a8c48f83a69beb 0x153462d491f918a) (w 0x37de24b8c6e98b7 0x17226fcc7871015 0x170a6fdc50d01e6 0x17226fec5050cba)) (q (w 0x29320cac5c3032a 0x1c8e4e58a490e46 0x2026ffc2571ae5 0x1b44486834f039a) (w 0x311461e806b0aa2 0x2d54238839b04a2 0x1d4a700c2e50012 0x13141a78357063e))) (q (q (w 0x243440181cd1182 0x154415288bd0da2 0x11c41cd806b00c6 0xc7e172800916aa) (w 0x151a1a7c38317cd 0x2d5423881ab121a 0x24b2262c2e50012 0xcaa2a3c2590ece)) (q (w 0x281a496c25904ea 0x27d45128a4d0ee6 0x9144cc477394a2 0x1dca701ca511486) (w 0x80404087738966 0x380e4e581c71c06 0x272c701877314e1 0x26642fe8ae08ee7))))) (q (q (q (q (w 0x8043918a43140e 0x12e445e84b714e2 0x24147008b7f0ee6 0xc7c496839b1bfe) (w 0x11c40048b5505ca 0x2dfe46587e68ee7 0x2e8c5034e018e46 0x380425b87231c07)) (q (w 0x381e32e85749c0b 0x3812704cd5f1499 0x245aa82e5125a 0x27d2702c31f08e2) (w 0x31120cec9cb033a 0x13140e68e051aee 0x131618f84710ee6 0x1314426880116fd))) (q (q (w 0x291a3b9c72508e2 0x20044658773194a 0x245aa8b590a8e 0x1314426879f0f5e) (w 0xdd443c454788e2 0x272a43ccc450ee7 0x10dc0b288790a8e 0x13145ac806b05ca)) (q (w 0x1316238800916aa 0x2d622a3c28f1235 0x2d54238806b063e 0x115c4fd431f8012) (w 0x2d665b787e69237 0x380a6bbc65d035d 0x380e5b78a5112b6 0x380c702c7c50fcd)))) (q (q (q (w 0x13142a389cb16de 0x2d54172831f125a 0x1e12262c4710012 0x6aa705c8031002) (w 0x2b8c0954e0d8ade 0x27043938a2c95c7 0x38465b78ba29c1f 0x4dc1f74e13940e)) (q (w 0x354e3ef829b1aa6 0x385652887c516b1 0x2d5418f892d12b6 0x272c23882e50012) (w 0x151c4e54e178a8e 0x2a244b78b469c33 0x38625a3c8cf14fa 0xc7c4968e171c26))) (q (q (w 0x11c4172800916aa 0xf643c683d09c2f 0xf6607383bc87a3 0x2dfa70cc29b1c11) (w 0x2dbc7018e171026 0x2d54172831f125a 0x21e44e584710012 0xc7c172890d02ca)) (q (w 0x245aa855108e2 0x2dfe43c89ca921b 0xb9418f892d1c25 0x380e238800916aa) (w 0xc7c21b816516fd 0x2dfe701847105ca 0x2a1a622cc451395 0x380c4e54e1b96a2)))))) (q (q (q (q (q (w 0xcac0b28e0c9c3b 0x241470e825110f2 0xc7c7018b7f188a 0x2dfe486847105ca) (w 0x245aa892d1c01 0x2dfc4af887912b6 0xc7e238831f05ca 0x21e64f887271371)) (q (w 0x20218fce17063d 0x63a496cdb31b82 0x63e2358d47054a 0x25f24afcde9119d) (w 0x123c6374b558d8e 0xd9458b4b7f8706 0x216642c8544988b 0xfda637c4570a89))) (q (q (w 0x1f243f34d478542 0x4763ec811c9bd3 0x3652700c0e71b29 0x37da701c0f50f82) (w 0x9746164df78716 0x36ee12f8dba985b 0x38362e5852d0b8d 0x308270ecc7f0e39)) (q (w 0x338a70fc7bf04d6 0x120c6724ce388aa 0x2ebe3f08bae9c43 0x388e1c683fd0781) (w 0xfca712c2410759 0x1c8454a4e27821a 0x38ae3928ba29c53 0x38b61c683fd0785)))) (q (q (q (w 0x2f7a192c3251661 0x2c0461f4b318f82 0x38be115829e97bf 0xef2718c0e71801) (w 0x19ac49b4e3381d6 0x164c00649378b0e 0x38de31889769c6b 0xeb2144c8a50511)) (q (w 0x80c2774df39be6 0xfb271dc4011c73 0x2f8248ec3ef123a 0x1f045674e3d880e) (w 0x2f3e3df8bce959f 0x2e52719c2631c65 0x14ea5cac7e1072a 0x120c2664e3f89f6))) (q (q (w 0x390e21f84ce9c83 0x390a722c39507e5 0x142c2e24e438912 0x2d7c1f0883a9c8f) (w 0x392610481ae87c3 0x2ac0af858d0211 0x1636300897882bf 0x171a212c4250749)) (q (w 0x2eca725c5c30062 0x107c1e34bb3819a 0x118c22b89a6878f 0x145628a86f49c9b) (w 0x3cc727c5130b89 0x14242be85409ca3 0x115c31d4047808e 0x6bc31281768c77))))) (q (q (q (q (w 0x11844f14e53834a 0x1342848d8e9cab 0x14563b385148a13 0xe926c7c4571445) (w 0x163c2c64a8d951a 0x30ba72cc6591caf 0x1cec3b14c2f8f0e 0x397624086989cb7)) (q (w 0x216e0df833510b5 0x230272fc5070de9 0x18f46284e6186ea 0x28cc731c0cd18a3) (w 0x398c50d4e658f8a 0x39a64a28a309ccf 0x346a735cded1495 0x234c32182350eaa))) (q (q (w 0x1e1c3c6872b0d8e 0x3122736c4571a37 0x16342e486310176 0x363c51c858f0c02) (w 0x1f243e3850b1cda 0xe543dd458d8f7a 0x16362fe858c9cdf 0x14f429b8dfb1ba1)) (q (w 0x142c39586010a3e 0x39ba6e8c58f0f7a 0x37444d34e6f9002 0x16345118a1d1ad6) (w 0x16363e487c70246 0x163450f8e6d1481 0x14342e2458d8f8e 0x39c65b787ec9cdb)))) (q (q (q (w 0x16345218e738bfa 0x39d62fe8dec8b1b 0x39a42c6c58d1395 0x1c7c28a85509cd3) (w 0x1fb42ec800d02da 0xe5425b8d3f086a 0x27545108801063e 0x118411a82471416)) (q (w 0x2b6c21e8e4d0896 0x26fc4fd80cd1cce 0x10742fe8e691436 0x145652187cb0b1a) (w 0x3e22c6c29b1625 0x182c6b34e69815a 0x28ec5188a4d1acf 0x2d1e5a383a49cef))) (q (q (w 0x1f0c3e387c91ced 0x39e628a841d1cef 0x19dc62fc60518bd 0x292451d8a4d0bc6) (w 0x2e2c6fc84fb0eaa 0x29f438f8ab712de 0x37b465a87ed11a2 0x1e343e18e7908ae)) (q (w 0x1f1c28a841d0f16 0xe5430d4e798f92 0x39e673c8a248c37 0x145473c85fb1ced) (w 0x256a28ac9cb083a 0x19747284e778622 0x14443b386f49ca3 0x232c6e88e6a9cf3))))))))) (q (q (q (q (q (q (q (q (w 0x1f2451e81231656 0x1f145228d6b136a 0x2762595c7c51466 0x11843218a0f1cee) (w 0x1cac643843d0896 0x1f246e88d1b11a6 0x154268dc1230d8e 0x346c52645118a22)) (q (w 0x26ca595cb2b0f8e 0x2cac5218d1b9ad6 0x37463e48a3a9657 0x2cae5218b2b1ce5) (w 0x39ae5208d6b1361 0x397a595cb2b1461 0x1fb42a887550e3e 0x12844aa85d91012))) (q (q (w 0xe450c8a4b12de 0x39542258ded046a 0x399456d863d154e 0x1e2c3c38bc7148a) (w 0x17ec066859d0f8a 0x33fc3d28d249cab 0x3ec0d48a4d094e 0x1734287850703b2)) (q (w 0xabc37a84a71a7e 0x1fb43aa871f142e 0x10f442b896f1012 0x8d461989230072) (w 0x2b6c31e8aa7189e 0xe843c587870f1a 0x3342ce87c70246 0x395426480fd0bf6)))) (q (q (q (w 0x3ee52185151656 0x28544e9876719a1 0x2b6c627824114ea 0x290c400879f019a) (w 0x2cac72a87c701f6 0x17ec73840fb8a2a 0x30ca07dc0fb1656 0x26b42e6c64b08c6)) (q (w 0x3342fd80fb1a36 0x3ee3c5878d1656 0x4724d6c77b0aa1 0x1e342e6411d8a3e) (w 0x15ec35a45cd8f16 0x26c41058c9e9657 0x2ab451849b19062 0x20c42ff8b2a989f))) (q (q (w 0x1a643fe85510cee 0x20c43e18d851ba2 0x1dfc5608c9e9657 0x20c46e886771056) (w 0x327e07d8515083a 0x28bc2fd85cd1361 0x1f1c5958dd1193e 0x173628a80fb083a)) (q (w 0x17340668c9f145d 0x3ec20e87c71656 0x12b463545cd8a2a 0x173628a841d0b9a) (w 0x374434c87fd189d 0x3f441887c31b0a 0x1dec41249b18992 0x19dc3288aad0ffa))))) (q (q (q (q (w 0x12b46438a0513fa 0x1f1c3e580fd1362 0x3ec20e88310b9a 0x272c28a84c90f86) (w 0x163c3008dfc81f7 0x12dc1ca83f68a2b 0x22fc30c87ba8b9b 0x15424d8c72d0d8e)) (q (w 0x19f4367800d0a12 0x1cbc2f0871b18ae 0x163c3008cc50a3e 0x3ec3e18aad852a) (w 0x281c6e88b2b883a 0x1ff45584c4f8f96 0xa546cf861898d7 0x33fe69f800c993f))) (q (q (w 0x274440084a70a8e 0x10f4225846113f2 0x1f1c3e48a389a4b 0x37f63e38a4c9b0b) (w 0x6e40af4c4f989e 0x282c22489a682bf 0x397e22b8a1a9cab 0x20241ba80631915)) (q (w 0x282c4ea896f1182 0x341c23082350072 0x251456d863d154e 0x3ec1d0878b0f0e) (w 0x1f2c48d8e4d087a 0x25166278e5f019a 0x322e22b8d071415 0x2514732c3a11002)))) (q (q (q (w 0x22442d4945883a 0x2ecc26a8015099e 0x3ec15381ef11fe 0x234453e88f316e6) (w 0x1e2c2fe878d196a 0x17f46278e671462 0x283a00aca43128a 0xffc5a987a90896)) (q (w 0xdcc64c485b852a 0xe44e8806712de 0x2a9c2308d25046a 0x33468d8adb0c7a) (w 0x1f0c21e885b13fa 0x107407d878b0f0e 0x543e587c9189e 0x313c7318a3090b7))) (q (q (w 0x280242dc85b0bfa 0x3ec42d8a350f52 0x216e00a87cb0f92 0x39ac22587751429) (w 0x290406685fb18a2 0x5442d8a2f140a 0x1f0c62787c70f96 0x10fc4d2401581f6)) (q (w 0x287242dce5508aa 0x282a47fc7c908ae 0x341c22b80711cc2 0xe84417877f14e2) (w 0x18ec5568e5f0cee 0xe8464549459c9a 0x269425b8944934b 0x1f0c6158e6511fe)))))) (q (q (q (q (q (w 0x23fe00a80fb0f8a 0x23fe47f87cb1235 0x23fe47f87c71b1d 0x1c763bd86cd0e39) (w 0x1cbc28f8c7f0e35 0x2cac51e491b8c0a 0x292a4a2c7c50f92 0x2e2c6fc86db16be)) (q (w 0x234453e8ab712de 0x28cc2fd8cb50fda 0x1e343e48a3d128a 0xa5447f87c50f16) (w 0x19dc48d494581f6 0xa5400a87c31ba2 0x321a48dc94501f6 0x2f1c00a87c31ace))) (q (q (w 0x15ec2a849459236 0x147c3398c570a6e 0x2e2c27d86050e5e 0x17ec65a88d1156e) (w 0x25143e58c8713fa 0x1e343e1891b178e 0x23fc00a80fb0f16 0x329c41446739bfa)) (q (w 0x23fe14a84ad07fe 0xfb41f7867b1b51 0xa5425683ff11fe 0x476302811c9237) (w 0x28f24a2cda10f05 0x1f145e388cb0f52 0x28563e4867301f6 0x20c43e1891b190d)))) (q (q (q (w 0x19dc47f811c9237 0x3ec09187c31236 0x19cc00a8a151062 0x1ecc3fe8944823b) (w 0x12b41ff88291056 0x4746c28a050cee 0x1f1c3e58a151062 0x1f0c07d80150ce6)) (q (w 0x3ee4ab8976802b 0x544482802f0595 0x52a08ec0491b02 0xfcc64f8bb5120a) (w 0x124201829507da 0x23fe00a89988ce7 0x20248dc20102a9 0x14448d494580a2))) (q (q (w 0x255e02181549237 0x22e3c4878d0115 0x298a502c28d1751 0x317448b4a1598ba) (w 0xa6c38d4a418102 0x2a9e3ff851094c7 0x1ec41f888230bc9 0x1e1c6bf48238f66)) (q (w 0x2b6e1738bd4955b 0x1bda595c2010101 0x39467a4b8b8a0e 0x2ece04c81a69753) (w 0x2ed628b826d1269 0x34fa627c5690cbd 0x2fe44054c519002 0xa541fa82d297f3))))) (q (q (q (q (w 0x326634080809917 0x14f22f4c7fd0bd1 0x327e395851f0a0e 0x75a5cbc111172d) (w 0xa541f64ca78176 0x18641f94cf58806 0x19ce20182950ce6 0xf2a683c6311b0d)) (q (w 0xa745b04d1b8b1e 0x5325b0c4011592 0x10e07280430402 0x11c2a84d259182) (w 0xa6c340800d0102 0x20ec62b8595053a 0xf2c662872b16be 0x1074023c1150a3e))) (q (q (w 0x1f2c5038dd111fe 0x203468389aa9acf 0x29f427d896f185e 0x1e3422b83a50116) (w 0x1c9c3e48a350f0e 0x22843f64d7f848e 0x1f2451b87271afe 0x28c26bfcd6711fe)) (q (w 0x26ca6b6c51f1ada 0x25bc617880d1a0e 0xe940458a7d09f6 0x27f45008727048e) (w 0x1e3422b8d6d1406 0x359c47f87cb0f0e 0x17dc7384d079afe 0x341e6838d671486)))) (q (q (q (w 0x385c6288d250019 0x39344d2863b096e 0x26964fd843d1cca 0x191450d8d87134d) (w 0x25bc40686310c7a 0xe940458a7d09f6 0x4543938247134a 0x28744fd8a1f1442)) (q (w 0x1e1c3c68d671a0e 0x23fc20e87cb0f92 0x1dfc25e882e8117 0x10745548dd0934b) (w 0x22c47f87cb140e 0x22c30488fe8117 0x1940d7408b9ba2 0x341e3dc83ca9553))) (q (q (w 0x12b46e881151136 0x23fc045841d0f86 0x11a045c7cb140e 0x1f3430c40478c12) (w 0x19f444b47cd852a 0x315c29f85630aa2 0x147c02a872f0dd6 0x326441445638c12)) (q (w 0x326604589ca912f 0x4542018d0707e5 0xa546e887c311fe 0x5a405c48ff9932) (w 0x26242b189ba9933 0x543e188ff190e 0x37f4045841d0f96 0x22e2fb8dec802b))))))) (q (q (q (q (q (q (w 0x3220ec05502a1 0x16322b1c0e301ee 0x1b3c531458d8016 0x51c1008b6c91ff) (w 0xa7425983f6828f 0x1102448c8910fbe 0x1106120870116a2 0x1c024c4c0e50019)) (q (w 0xd0c4e04a6396a2 0x115c4dc4b519386 0x115c22d89ce9a0f 0x34963ef8d82939f) (w 0x28ca6b3cdf30749 0x230c4544d6d85fe 0x8e611c8d669153 0x7760ee81e9108d))) (q (q (w 0x51a249c3670925 0xd8c26a4147827a 0x7ac22e8d749187 0x35fe6ee8a3c9aeb) (w 0x36c6c1c0eb0019 0x36a601985ca9b1f 0xfdc219834d0541 0x114c1b184cc9be7)) (q (w 0x394c0e681a49bfb 0x133c42d89e69c2f 0x10ca42dc1eb19ca 0x202672c3f70456) (w 0x37ca642c169190a 0x7d40d24df399ca 0x133c1b381f29cab 0xd346ec4e5f899a)))) (q (q (q (w 0x391466183f09bb3 0x1f045f04cc3872a 0x398639287e497c3 0xfb2731ca551439) (w 0x7d45954bb99772 0x1f9439089f083eb 0x13c100814a9657 0x399e53b82d09ccb)) (q (w 0x1334046835f03e5 0x11544d54e6b899e 0x298c7214e7393da 0x390e22988c294c7) (w 0x133a73bc2230019 0x19b4423468f8d1e 0x1e4c08289650922 0x61c1d383ad0036))) (q (q (w 0x20c5808b9b118a 0x133c04088ef11e2 0x7ac24084b50966 0xe546f9401b88aa) (w 0x12ce28680348923 0x271c336c7bd1b9d 0x37744e1858f174e 0xbfc6af89c11676)) (q (w 0x39ee5d389c69be7 0x1c7c5a64e7d8d96 0x2e9c3f38223138e 0x39f4322801b07ee) (w 0x346ee89c30fc2 0x3a407680dd133a 0x27046f980bb026e 0x37ce1ca82ff1abe))))) (q (q (q (q (w 0xff46f98d5f1371 0x1a140e4814c9be7 0x171c2e4861f0a4a 0x1f84584858f0bca) (w 0x14943de8e7a8a4b 0x27046ee89c3022a 0x2c2617f8b3b1abe 0x332407481eb1339)) (q (w 0x2ec6af89bd1382 0x23bc2eb85e49cf7 0x27b442d87e10b1e 0x1fec2448a551342) (w 0x27ac4f3872501d2 0x2c2409b8e7b1372 0xbfc1fe8b3b1be6 0x149608a8524826f))) (q (q (w 0x4dc2ebcd5f137d 0x53c04e8b6c826f 0x216e3f0811502a2 0x27024f3c04b0c31) (w 0x1fa2584c2ff1abe 0x114c7124df39142 0x39ee6ee89c29c4b 0xe5442d8e7d9abe)) (q (w 0x150273fcb3b026e 0x1eec05285c1167e 0x2044a2880502a6 0x8bc14b84b50d0a) (w 0x39141f88cc30bca 0xe543f081150b1e 0x4dc37e8b3b1cfa 0x216a117cb091cfe)))) (q (q (q (w 0x2cec73e85250f4a 0xfc214bcb09026e 0x4542c786190986 0x33244f644b58fc2) (w 0x17cc45944c3941e 0x26cc0f584c30b83 0x3bc07480ed096a 0x4dc59d82970176)) (q (w 0x1f9209bc22f1612 0x279c0a8422f8be6 0x175a14bc11510b6 0x124c26a4137826e) (w 0x124e1b081dd099e 0x8e611c83891ac5 0x2712249c4550926 0x395209bc1370c5e))) (q (q (w 0x1ef429244b582ca 0x1c9c2fb8a47145e 0x130e51c87e70fd2 0x124e57388f70925) (w 0x149624989751799 0x228445945d788aa 0x130c6968a308c5f 0x167c09b8b3b0b9e)) (q (w 0x1a166ee8a3a8987 0x38d42e444c38986 0x142c450c26f04b6 0x37743f38727146e) (w 0x34b44e049e78f82 0x4dc4e48b3b0b3e 0x130e2618e7b0986 0x1492584c2ff145d)))))) (q (q (q (q (q (w 0x27b2292c0e91c9a 0x26cc29289f31a5a 0x167c6ee8a3101d2 0x149626181371676) (w 0x27ce08a8d250019 0x3ac0778b090c5e 0x4dc29283fd01b6 0x12045f145258986)) (q (w 0x19141cb8d53123e 0x3744ce800d03d6 0xbfc4e080e901da 0x130c05d89b91a0e) (w 0x2f8e09b85251392 0x27044e18d7d126d 0x3ac07789f3133a 0x2f8c1fe80db01ce))) (q (q (w 0x130c05d85251392 0x18ac2cd44c3826e 0x166e17f8a1a8a4b 0x10c040462b8986) (w 0x17cc6968a1c926f 0x288c59d862b0fd2 0x4de52184c3026e 0x2c0446281050749)) (q (w 0x130e26788ef11e2 0x18ae3c9878f1519 0x45414b8b2d1311 0x21cc6ce478f8806) (w 0x1ee430c82910bca 0x4540a983f107da 0x2db2439c40300aa 0x18640868153014a)))) (q (q (q (w 0x14fc29e850f001a 0x1542018731140a 0x27ce53c8b089383 0x2a3628587310a79) (w 0x3643c74be380aa 0x28b23c7c403052e 0x4740064cc385fe 0x4545ba8cf5165a)) (q (w 0x2dd614a87df0806 0xe5449680a302a9 0x298c5158a0f0176 0x604169823506b6) (w 0x7ac3f3871f00aa 0x100c73989ab13da 0x602496c2950fbe 0x324d5c72d083e))) (q (q (w 0x358e5a48a2b81da 0x330c506801b10e5 0x26a44f986451992 0x2c2445985f713d6) (w 0x1540a981d91ac6 0xa5c3c78b2d0176 0x100c59d87e1022a 0x18645b6401b826e)) (q (w 0x5440a78e650092 0x1f923c7c0e90806 0x2e9c51b487394b6 0x17cc51c8055151a) (w 0x6c290862f1166 0x283a00dc1371676 0x8d40ec8dc114c6 0x246c0c081550102))))) (q (q (q (q (w 0x17cc4f680550e5e 0x3a43c781111166 0x18be31787df0806 0x2dd431785c11259) (w 0x6e09b8b3b0036 0x2892317c8bb1439 0x374515401b8036 0x45414b8b2d0f1f)) (q (w 0x290a496c4030fc2 0x4340a8401b8036 0x2cb46c1415181b6 0x27ce2018115052e) (w 0x290c51d85f310e5 0x5444f985211382 0x2cec09b84030036 0x2814287800c90e7))) (q (q (w 0x54429e85190806 0x8bc51d45198806 0xe346eb85190e3e 0x1f8452185210806) (w 0x4dc00d88730f3a 0x375c52945199676 0x21ce07787c10786 0x14643978a6d0301)) (q (w 0x100c59d815110e6 0x15400d838d026e 0x544439401b826e 0x4de1c6840300aa) (w 0x546287826d1751 0x146600d82ff1489 0x2f5a4e0c24b0759 0x146451949f38902)))) (q (q (q (w 0x357c52745198036 0x1fa2502c01b139a 0x146459d8d2d15e6 0x358a502ca050036) (w 0x1f8408a8297165a 0x24b46bf42978806 0x2cec28c8a05148a 0x116c4e8401b8036)) (q (w 0x24b62cb8c988a33 0x9bc502c25b0019 0xd43128c4e9457 0x294e03381af034a) (w 0x274e22d844513a5 0x1c6c38b82231a25 0x2c261b18d5494c7 0x37f25bac39d1259))) (q (q (w 0x24b25d4c453196e 0xaa2496c39d021e 0x2aac4bb42a988ae 0x313e0698a8697af) (w 0x13325ebc45d17ad 0x24b264cc36308b2 0x6c69d4cb781b2 0x54602581509987)) (q (w 0x205c33487711c39 0xf5413c8793020a 0x1f9a082c7dd07a2 0x1cac5aa43d19c1e) (w 0x28bc3f887dd0a3e 0x123c3f485f713d6 0x167c1e84b559abe 0x37cc18b8cc316aa)))))))) (q (q (q (q (q (q (q (w 0x330e13483c496ab 0x20ec082c0ff0209 0x357c5174cc98a3e 0x2c0454b8cc8945f) (w 0xf443df8cbe9993 0x6c5aa859f145e 0x22ec5144317862e 0x2ec218bc3170b3e)) (q (w 0xc5c2cd43d184ae 0x166e0b68550862f 0xe740b48dd30aa1 0xaa44bf8c3e8b3f) (w 0xe7454f4a2f891e 0x2d560758cd2953f 0x68a0e6c1cd02e9 0x205c07f82790ee2))) (q (q (w 0x235c4bd88ed111a 0x143e28786f48347 0x22363368ca51405 0x175e2eb89a301d2) (w 0x25d44bb868d0fd1 0x123c22b8a2f0552 0x175e2c785d71763 0x267453e896f1799)) (q (w 0x334e05d80e9150e 0x20fc4be810f1b79 0x1c7c3ee851f064e 0x271c5d387e71392) (w 0x123c3f88cd30cda 0x163c2eb89bb1a0e 0x6c1d0831719aa 0x2ec46ee89fe8baf)))) (q (q (q (w 0x334e2e089c29763 0x175e00d85d71762 0x163c4f280ef1119 0x3a42c7866c911b) (w 0x2ec443c87e69763 0x1f046e748799342 0x4125d8c0ef0b1e 0x2d62082c3270a3e)) (q (w 0x2f5a43cc8791762 0x21e45d8c1eb0c8a 0x335400d888d091e 0x272243cc3170bae) (w 0x8a43dd87dd14f2 0x200c5678033001a 0x163c65b838f08de 0x4144e4488d8f82))) (q (q (w 0x25a45d38a971602 0x22344de844512ee 0x18c42a8866d138e 0x171c2e4865d0caa) (w 0x2ec407787c1133a 0x21e44dd89b9091e 0xc5c66a801b0b1e 0x29743f448798bae)) (q (w 0x17062e089ec911b 0x28da4dcc9e711a5 0x3bc51c89b9194a 0x26e62e08ddd1abe) (w 0x279e0f5845d099d 0x175c43c89b919a5 0x10e22ebc31719aa 0x320e6c433039a))))) (q (q (q (q (w 0x288a262ccb7098a 0x88c5af4879820a 0x1c9c5108d6111a6 0x26fc6af87e71446) (w 0x6c2eb83170c5e 0x4145a08a22862f 0x3a47268c82820b 0x19144d345d78176)) (q (w 0x1d8a2ebc0e90bae 0x205c32387370e4e 0x20342a286130fce 0x28bc4ba897f1752) (w 0x123c154838308ae 0xc5c52142a98fe2 0x184e2298ac6862f 0x10721b6c36d17e1))) (q (q (w 0x107620480db021e 0x106c5a28e330019 0x26e602a814c8c5f 0xf62517c0e71365) (w 0xef21ecc40904ba 0x2d8c1964a3984ba 0xc3a196c06704be 0xd745114b5f8706)) (q (w 0xe46a585a897af 0x1a3c61f4bf19666 0x25a44ba8b0111ee 0x32dc18f800c8d1f) (w 0x1a445758c3e9907 0x22cc347880d0d1a 0x334e3f8848f15d7 0x116c4f583d913ad)))) (q (q (q (w 0x26a4669843d08ae 0x27f450d848f1762 0xf6618b801b05fe 0x21ca4d4c6cb1699) (w 0x1a3426148738812 0x15144bb86dd0d22 0x12ca261c68f0fce 0x126024825f00ce)) (q (w 0x6c503845719a5 0xc7c024800c8d1b 0x2fa44e78049925a 0x123c5d889a101d2) (w 0x27943f8848f15d6 0x6c1ec83170d1a 0x24b652e88b28d1b 0x3a438f87550edd))) (q (q (w 0x26cc3f38545146e 0x17cc5d8868f0986 0x24b424784570fd2 0xf6400d868d0b82) (w 0xe44421800c8987 0x180c2c7841d10e6 0x37d45db45c18f82 0x1f046d3468d887a)) (q (w 0x1a363e0868c8edf 0x18c4439c76f0b8d 0x3bc3f4868f12ee 0x2cec24784090f82) (w 0x3bc204868d111a 0xc5c00d84c30b82 0x2a2408244c387b2 0x23244678a971602)))))) (q (q (q (q (q (w 0x18ec1258383074a 0x3324597410593aa 0x198c5e6861f12d2 0x1a3650e89a71c9a) (w 0x2a5c5808a7910f1 0x13145058b3912d2 0x18c451081050d1a 0x210c27d850b0a0a)) (q (w 0x163c2eb85c90b8e 0x147c4be4105943a 0x1f9c38f87211446 0x1e843ce87bd1442) (w 0x41650e87f1020a 0x275431d824b0849 0x25b4640843a898b 0x198c3128623175a))) (q (q (w 0x18c451084c51906 0x171c421850b0a0a 0x2b12262c58f0b92 0x275431d86239bc6) (w 0x1c7c3908bd68c77 0x2f344b48b010fce 0x18ec02489a71c9a 0x13143d087bd1442)) (q (w 0x41424084971416 0x1fc41c18a1d0b1e 0x27a445d8b3b0bae 0x130c4fd83d9062e) (w 0x76455a40498036 0x102407785f3161a 0x171c318866b0fe2 0x10f42e08a1d0c1e)))) (q (q (q (w 0x1f04204876f0c5e 0xf64261804901de 0x36c1e14049862e 0xa3c16741058726) (w 0x169c4bb431784a2 0xf664648969150e 0x229a024c0491485 0x228446944c381da)) (q (w 0x9bc1de44c58a16 0x35b452245d781d6 0x1a4460f463b8092 0x390c3f4850b1742) (w 0x23cc4b78a4b149e 0x29f438f87270e4a 0x184e1c186131746 0x198e3f3871f0ded))) (q (q (w 0x172406e800d04b2 0x163c427850b114e 0x278c3f485eb15e6 0x2bca309ca450c26) (w 0x3a43f485eb15e2 0x19ae3188645136a 0x184e309895d1495 0x142c453844d0b91)) (q (w 0x2bcc2c7884f0e62 0x31140f8444d8bd6 0x1fa20f8cc2304fa 0x1a3630989cd089a) (w 0x1a3e562875d1b95 0x24345518b391431 0x43c476800d11ae 0x3a428a814d01fe))))) (q (q (q (q (w 0x338c26789b503b2 0x3228ac58f1086 0x293c2a38327021e 0x27342418a19174e) (w 0x1a3c4f1858f1086 0x1b743f348798706 0x23145518a8f1022 0x21e428a88f1111b)) (q (w 0x2bcc02a868f13c6 0xe0c52287e90bd6 0x1a345258613139a 0x235a28aca450cd6) (w 0x18401a466b911a 0x3b412f850d0102 0x2c842f2800d0226 0x10cc42683cd05c6))) (q (q (w 0x12042418a19086a 0x2e9c52743cd80aa 0x1a3647680ff064e 0x2bcc4f1866b079a) (w 0xe0c3f4868f0bd6 0x1e8c3cf879d0f4a 0x1ef4525895d139a 0x2a5c34643cd8a2a)) (q (w 0x154243cc4cf11de 0x32dc0b6800d05de 0x120c50c84350866 0x141428688790902) (w 0x17ac57986910b8a 0x19144da87e901d2 0x1ef452583cd0c62 0x14543d2879f0f46)))) (q (q (q (w 0x184c4e643cd948a 0x1a32226c7bd089a 0x143400645158b1e 0x151c3758327021e) (w 0x1f9c5d3871f149e 0x278c28a84831432 0x2574347866b139a 0x2bcc2c7844d1496)) (q (w 0x14561c187e90bd6 0x29f4479896f03e1 0x286423889e3158a 0x292c43c848b0906) (w 0x2bcc348844d0b1e 0x18d44da87e90bd6 0xf3428a86450c82 0x28245228c2b0706))) (q (q (w 0x18ec0248a270036 0x2bcc2c78dce8037 0x7c63e087e90bd6 0x2bcc2e08ca51399) (w 0x3bc0f88a4b0fd2 0x12431d801b13ee 0x1260738d8c8037 0x106263885d0081)) (q (w 0x1bca0f8c01b1935 0xf409843cd8d92 0x1cdc31b82dc807b 0x25dc0ef88670aba) (w 0x133c1b08d0318de 0x2c04479896f102e 0x115c3f888c914fa 0x131e13e8c44889b))))))) (q (q (q (q (q (q (w 0x14561c683fb0781 0x337a2e0c75105e1 0x26744db8613863e 0x134e6e684d28c6b) (w 0x366201ec0cb0079 0x32e4d789dd063e 0x11b431dc26b077d 0x204c26481f08c83)) (q (w 0xc7c5f98cf883e3 0x18d41fd89d11346 0xee2335c38f078a 0x7b443343b984b6) (w 0x2d143ce83f08d1b 0x3242ec38d021a 0x3ac1f784330456 0xefc1de879d0f3e))) (q (q (w 0x3242ec85d071a 0x29b44db826904ae 0x21e63ef8bd290cf 0x22362c385ef0b55) (w 0x842a7880318d1 0x1aa64ca86a8921b 0x2032496c0af0875 0x117456b49958c6e)) (q (w 0x12612e80489343 0x363a4d3c36509a1 0x1f8408a885b165a 0x269a4d7c38d0c0e) (w 0x320f4c45903d2 0x13c0aa44598452 0x275e3ee8c90934f 0x27ae10280e702a9)))) (q (q (q (w 0x2e2511caa31341 0x268208bc11702c6 0x58e3f8849312ea 0x2682249c65b035d) (w 0x22140954a27954a 0x133c0db8e5e910b 0x396c2a241b786c2 0x33e2527c7f10842)) (q (w 0x30242cf4a5d81be 0x2b16329865b0b3f 0x18c44588050b3d 0x36d40d48ad780d6) (w 0xdfa575c169158a 0x2bac0064af185c6 0x2bae66f8c2104d2 0x6a2192c3251969))) (q (q (w 0xa12579c169158a 0x2ec62108b2f843e 0x2c0447b81b7187d 0x2baa0dbc96912ea) (w 0xe3c2378aeb863e 0x2f360ef8cf6976f 0x79406388851341 0x2f4e21681a4910b)) (q (w 0x133c1b083251799 0xd860ef868c864b 0x1a3651d85ef1165 0x2d9a5e6cd5f1395) (w 0x2edc50b4b678fc2 0x2ede22d844513c2 0x28ea5ebc7bf19b1 0x4543464be98bde))))) (q (q (q (q (w 0xe3c1fe87df07e2 0x12242478a17140e 0x18b451d468d8902 0x1f9c2f787710e3e) (w 0x25a458088b3102e 0x33140064c098fe2 0xee451d826f1ac2 0x1c7c2f585ef0de6)) (q (w 0x15143aa87e70fd2 0x1efc34686c71812 0x1a364cc89cb16b2 0x1a3422e8bb71365) (w 0x272c0f88b590f7e 0x2f344fa8a4d14de 0x2e3632d8b8c8d1b 0xa74006896b126d))) (q (q (w 0x32dc28f81150536 0x18445268a3b19fa 0x1f9c6578725163e 0x58c4d981f11332) (w 0x1a344e582a9140e 0x122450b8a6f0553 0x30646518a4e926f 0x169c39383850882)) (q (w 0x1fa450b86470c6e 0x6dc15489770fce 0x58c22b81f10d16 0x58e49b868d1396) (w 0x17ec2268c4d0649 0x272c49b8163019a 0x27aa0b1c68d08ae 0x102402441b780aa)))) (q (q (q (w 0xaa63ef83ee8093 0x1e743df8b891b61 0x9741fd8d39077a 0x3fc631432588da) (w 0x113658f8a3a8883 0x281c1fd81f1135e 0x1a363be8163091e 0x26cc1ad845d0999)) (q (w 0x15453689eb05aa 0x17ac2f78a3b083a 0x23dc3f387e90e3e 0x102434681f112ea) (w 0x181c0db441d82c6 0x58c2048b1f1476 0x1fc420e89a11366 0x281a0dbc77d03e2))) (q (q (w 0x12242478a17172a 0x379c6b3441d8902 0x7cc4238369061e 0x133c19b808d036a) (w 0x28ec20e8817099a 0x1fa42fd85ef1332 0x25d458088f715ce 0xa9c0f8868b12d2)) (q (w 0x27d422b87f102c6 0x107422641b5836e 0xb5219bc99902c6 0x281c1ad82350806) (w 0x2b9c1ec84cd075a 0x30fc4bf8b0111ee 0x169c35c866900aa 0x1f9c3f4871f0bd6)))))) (q (q (q (q (w 0x7c44cc8205066e 0x58c40984c9106a 0x18c43f889a11366 0x27d422b81b512ee) (w 0xe9a0b1ca6f036e 0xb2a061c0c30712 0x30e452d41b5809e 0x38ba0dbc4030e3e)) (q (w 0xe446ff41f1869a 0xf662038e30866f 0x23fa20ec4731859 0x1f5c38e468d8fbe) (w 0x17a63eb85e88e3b 0x173230dc7db0c35 0x1efc1dc45cd8fb6 0x1df600a88ec8773))) (q (q (w 0x1cfa41ac01505fd 0xe5c6a9473f841a 0x23fe3ed8e6e91db 0x30ba49bc7db1349) (w 0x10246eb496b88ba 0x167e238859e92ff 0x210a1e8c46d07a1 0xe5443e48438c1e)) (q (w 0x19063df864090fb 0x2b1208bc399022d 0x5465c49a588e2 0x14263978508935f) (w 0x208a375c6090dd5 0xe5c2c648238fb6 0x21761fe885c8b1b 0x1fa24f5c47115e5)))) (q (q (q (w 0x545944a4f802a 0x46e153811a958b 0x376a410c7e11041 0x1cb43394af3863e) (w 0x26c63ef89b08ce7 0x339258fc4711909 0x1ef42624b29872e 0x1a3e230868e898b)) (q (w 0x1c525dbc3ff1915 0xe5444847158fb6 0x1e6e3ea879a9123 0x68a263c45b098d) (w 0xe3c32041a38fba 0x1bae39786ea8c83 0x28522c6c7df0b19 0x1f7c3394a158fb6))) (q (w 0x26c63de89b08ce7 0x131a5dbc7df176d 0x1f440d144c786be 0x1476454851c8347) (w 0x2a1a30ec5890c39 0x37da454c0d308aa 0x2ec61c587fb1762 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12645524643845),(2,33549388792942766262992900),(7,1396185707433091094),(8,11400502215452029059092),(10,974901),(13,1144037463540572278),(16,128654404575399),(28,3449173),(29,4501442450983446085652),(30,84628054382809525573066757),(32,1475892658180773191684),(33,7969700589106730508421),(35,9408879935014305194137),(36,815246651652546713),(55,4787153799196942057399004414738564),(56,6494033124647932264501),(60,222654191878160),(67,1607818055877279780),(69,55531847458857),(73,129660245848911147956273160),(94,6247130726749393099696240817471492),(97,1387155418501259283),(100,886396504000054387971092398084),(101,564557181874592852869732728860),(107,25388696716618210033680388),(125,38386789370037540810686524),(126,121501739647029),(130,9002839869818506780819),(139,7748456757111532191891),(141,8117522257818525302825),(142,534847829968333896031388483717),(155,7969952807180618244249),(157,455615133428830169469295992983),(160,106114550341789),(161,1148548761762881719),(163,74356944617484283339317401),(168,1031419432960991365),(174,9224218816401341014189),(175,3320801272524366372887),(176,94905362591999278646181930),(177,69826907906113),(179,75566055071195379098968221),(183,959369535638675603),(185,986391133604241540),(192,70126220757662197494259848),(194,107602810417660974915190820),(199,9445602263284059545757),(200,1720444884026638398),(201,141304358510688),(202,73752444949314404688830619),(206,125356406538277),(209,566268410854105694874275065110978279956533),(216,792376530320781445275872280607),(218,55617081717386495296479377),(219,8412539553111730233449),(230,619035913036677177452637946002),(235,36875632095519254342238228),(238,1783461189653897245),(244,11806208975237772714001),(248,100067035119783),(249,29015916919841163728584720),(250,95668317429913),(272,130869835760325128897200163),(279,64878166155351),(284,14648101936199520034845),(287,14647169687227289714692),(290,8523620377),(295,30224768984008544149979140),(314,130307497607341),(317,16624242828372074685399044),(318,208914390417453),(324,30829600855720030204313616),(331,65289927318509007827837064),(338,106115691405456),(340,8523251547150365376678),(346,106115691372688),(347,6980034645),(352,9224227823600461521050),(354,51511966255614090670908775577913057330),(366,216061149134924),(374,75566534564927061634728111),(378,77077322904563323418026144),(382,36875816549438196097187865),(383,7919640661),(390,75564874330933331513090202),(391,549485887340560413),(395,70126220726139199461548168),(397,999917878962077846),(399,102815948365981),(402,470473738962835066004932689948),(403,1040450275608510614),(406,584364524439556021484717080620),(411,959366238043398301),(415,93696104735492172943843350),(417,572010484829167676),(420,77378373745326614822183049),(423,11437373172956055117849),(430,63475342889754390547310885662106796150),(432,1765446791144415257),(436,1807988108998335512592),(437,14905257468874591666192),(438,56826413392396192471875724),(465,9408708773487305965718),(468,9445881521099733590183),(476,1062977070777671843),(477,9408708775686597656730),(478,846777897163456660),(483,69823915520289693616095378),(485,1040449725516931225),(486,9003074086690508021924),(487,8560329700476840099990),(488,8707705475438841536675),(492,869294244891959449),(493,11437553315291882373142),(496,69823915691448472775893175),(502,855785096552431766),(506,74356059173768196061970585),(524,49852094148566569341403767552728121356),(525,9002857885867424686243),(526,869294245496037524),(527,125905424130194),(530,4685887358876850208804),(536,74356870862036485904154771),(539,855787295844155546),(544,103368729025234195102474310),(547,943348697684101032893089464342),(550,14362263637),(556,124805643911300),(584,5071211536932491250450796930990230),(585,68009641365157813406564492),(586,11437512782895236112425),(590,38083524784860919274651664),(596,2080856),(601,7859051647112414560389),(602,56826413320329801267052684),(609,69219378967641615043338389),(610,8523427205130032160916),(611,114851273619632348413141022),(613,7932955736791659724950),(617,217897094246408121622296969236),(620,217903139096943700241056792596),(628,71939609518613187676946601),(644,8523368657784583561349),(647,1062977070777532549),(648,1053968221517553861),(650,9002857885317668872340),(652,819749694543994934),(654,19797819463),(658,963886882651070610),(674,208915732987964),(675,1040434329870999715),(676,222658218901580),(683,12544182333624451440660),(687,9003074083389556687011),(688,128452353245149422426816524),(689,117110136389781),(694,9003042556543501631629),(696,9445881518899032973502),(709,3247009808025143975961),(710,8523359633541422145688),(716,8744815141316982169778),(717,1053954475541373083),(719,8043699253277296402579),(721,166077403361106128383645356489609153118229),(736,1022412784468844706),(738,990910679573102740),(742,1148520721598955670),(745,1603340847884836900),(747,8449455563656138006661),(748,8670825501389309190301),(753,1062977070777917636),(756,1153061708111863998),(758,8375812720143709257879),(777,842272647731716245),(780,12282388612),(781,1148520721666203798),(782,129661795582611912733138970),(784,9076793500193768792262),(785,4685927891273496543277),(789,37178453918299658996064292),(790,1071984270166999255),(791,9002857885867424686233),(793,73752924434039987816964244),(794,56523960545025250742829084),(797,73752924452056035795288237),(800,1031427131354554541),(801,1062977070778040533),(804,106113677860960),(807,32040076413534074370097180),(816,220455168622608),(817,9003042556542897651830),(819,10921089541962360733732),(821,40545267427490914827955191544908415004),(822,1031443076219551892),(825,8523427186985137283222),(834,1753185),(838,1044962120432017571),(839,454914143456477229),(841,70730019647743699486875781),(842,26599504347345277985955862),(843,6510272567),(844,9445881521098324631742),(846,7748452466112061082368607945441398),(847,77380661308244735987212448),(849,14563475559),(851,14056833363716612849684),(852,37389020264447207286456195364008820764),(866,13134568228071808999492),(879,40545835399340253686202144842694017084),(880,36876074875930963876356137),(883,107598382910851808959569961),(885,1040449724577292441),(890,1062977070777794724),(893,15384998937023700566076),(896,1387144423317872676),(902,1044956624082018502),(906,5172633488774475981678352253993110),(910,1148547113099509926),(913,126459139391593),(921,396363500479750173),(927,7121204404911619604625),(928,124826092376219787239112746),(934,633902377326325287181832536233),(943,7859114700806403817619),(945,4021867644610805334060),(949,15906668716),(951,7859263336088862007444),(953,97318390276254),(954,9076667381809801404573),(958,1396149973036736534),(967,117108861247637),(970,8744815141316914987162),(973,302086991478316143573624832025),(980,1040449724376080553),(998,8523427187535832834217),(999,66499000599488434212601996),(1001,13208332683067693391913),(1027,3416365),(1034,11437553318590417379350),(1037,213862125879372),(1038,3911160153072286081028),(1040,636378257183647716534449004697),(1041,77078282238853341443973270),(1045,1153061708313116862),(1046,62870636635070971071570060),(1050,6510256181),(1052,8449410519962276364451),(1053,1040453574210543766),(1054,131403183644834),(1055,1044952224827121797),(1056,218255339962372),(1057,1098995421160874117),(1058,220459195646028),(1059,217706389553168),(1060,3318039),(1061,224852409729028),(1062,9224227824150619988131),(1063,8449581680390569140357),(1064,93393504530379917767442468),(1065,3481897),(1066,9003074086690306425001),(1067,3547417),(1068,170982581829692),(1069,65289927187904619238072468),(1070,57430913249740348370223257),(1072,3219725),(1073,3350797),(1074,213858098855952),(1075,815242252061605928),(1076,127243058301481241373081635),(1077,114860497063739444026638356),(1078,93998336303003415255498774),(1079,7822230225905956069522),(1080,3416379),(1081,604181238061297186485755519124),(1082,169883070201916),(1083,3252503),(1084,8523251547150365376681),(1085,9003002020299303198868),(1086,9224218816401340883101),(1087,2393542227302386202213211216969736),(1089,3449113),(1090,36875484508044867110379542),(1091,8449478081654275063981),(1092,3121467),(1093,75564800543957035869487248),(1094,1531274456680013844),(1095,3501383072076922298810711849723603158101622802),(1096,619039842045590927745362346128),(1097,824254399589310608),(1098,85767611703321),(1099,633902378359595173931600167056),(1100,3547421),(1101,74356059205296692592320662),(1102,3547437),(1103,3547433),(1104,604183958144391325998468341908),(1106,162181052350480),(1107,69219378967641615043338372),(1108,11363577191111229612061),(1109,3350823),(1110,7969822195093433688214),(1111,71334187369105191335133341),(1112,3252585),(1113,1040472),(1114,843864),(1116,3350827),(1117,7919640663),(1118,140200551866512),(1119,8560320698775009304709),(1120,9224214310602019152016),(1121,11806208974138261184544),(1122,3416373),(1123,115457101795695841518247991),(1125,17047535735),(1126,959370087072440467),(1129,127008962683044),(1130,1031423831812915353),(1132,3449143),(1133,534852968419697690558631903364),(1134,3547447),(1135,8560158545546373832840),(1136,8154447272264659714180),(1138,3547451),(1142,8523251546599267180693),(1147,3547457),(1148,990909029164671124),(1149,9408884439714182324393),(1150,3252549),(1151,9408938480159858057399),(1152,1130522268021588116),(1153,71333523232275341860118673),(1154,12819243169),(1155,125905692565650),(1156,217710416576588),(1157,103915995889692),(1158,31572978455940616733660362287638347922),(1159,224307486343244),(1160,1783634366896242717),(1163,7932955736791659724959),(1165,7969822188495894118545),(1166,57430765657770610398552216),(1167,1878051626175340564),(1168,66498041368780108037496965),(1170,14094388937636923261046),(1172,117658147291287),(1173,7859155233203050152083),(1174,75564874330933331311632531),(1178,8707894651364685938852),(1179,9408965504507206623407),(1180,3514721),(1181,1112493574183149722),(1183,15033081911),(1184,38083487868852574695440400),(1185,1053963823135424669),(1186,95668116070537),(1188,7121285482900595490973),(1190,9408708775686597656746),(1191,1908953),(1194,986394433817075869),(1195,65288783381669163501232261),(1197,1148521271623344298),(1198,6778445865),(1199,1391671665398423588),(1200,1144006124372000887),(1201,9003078578194030895252),(1202,218256615301124),(1203,71636086715060426458071173),(1205,1711433285852733469),(1206,7933059316282608001171),(1211,208915732856892),(1212,1031445275444158674),(1214,40878466961410820043467013833714229301),(1215,9002826357370692771973),(1216,117657945448533),(1220,729669461565677714),(1225,123159664853081),(1226,1711434934717685820),(1227,9002857885867424645277),(1229,1071984270166646947),(1232,1711434934314868765),(1234,8302030231502895423635),(1235,65288783422205408773832849),(1236,1044961021926867107),(1237,69823915515782244624121992),(1238,1148549312122929356),(1239,25691703047370651400871958),(1240,75566387153117803982545065),(1244,7969754636150751019156),(1248,11363649245956354187284),(1255,98967589756989),(1257,102266124640317),(1259,8781695141207789469911),(1267,1441205211435089949),(1269,68008977214817165452148883),(1271,9002880405515030405284),(1273,15975740591099454292000),(1282,1031423831544316036),(1290,9408663734191557648528),(1297,1878068120527577117),(1299,1445722556300009501),(1301,125906229436562),(1303,99516071190556),(1308,6936804533563641110676),(1311,1026943871617933408),(1312,77076953929147253691629712),(1319,720949),(1321,37222684218331365459690509017707249797),(1322,6980116567),(1323,8449478083303542390937),(1324,3416421),(1325,15436906601),(1326,55012803243489771603279900),(1327,1148520721598988442),(1328,73752924596187718491054169),(1329,609136625549358428175966994597),(1330,117657945514073),(1331,9445602264932320223377),(1332,106114751733918),(1333,94019318333572),(1334,99517145063570),(1335,7919542297),(1336,123706736386205),(1337,140204578783436),(1338,17114816716),(1339,15637332056),(1340,7919689829),(1341,208914457526331),(1342,3449141),(1343,129207449059484),(1344,3911115109376611991556),(1345,864796144299327633),(1346,3416405),(1347,1387141674270367764),(1348,3481957),(1349,995382389537726610),(1350,8449581680389763965064),(1351,1387141674270367780),(1352,2629913),(1353,1026915284316102803),(1354,64878166155349),(1355,3383607),(1356,2629943),(1357,3383655),(1358,9224218816401005355167),(1359,75566940623001157109244051),(1360,852071),(1361,3416445),(1362,3121473),(1363,9408970009756571443397),(1364,66498484090639526938181777),(1365,1715907196317302816),(1366,1711433285852897340),(1367,128657961754837),(1368,75566940582470409327886514),(1369,169328750534676),(1370,7969822195093433688212),(1371,3514709),(1372,3121461),(1373,1769961385082691605),(1374,12544673261168609632338),(1375,14563590248),(1376,123708011561121),(1377,11363649245956354228269),(1378,2287666511357753344020),(1379,11363464594523139973161),(1380,106114550341785),(1381,208922041221180),(1382,1387137825644060708),(1383,7859159751647963676829),(1384,1531271707766267924),(1385,70124486700666123354374188),(1386,15237560108916392214578),(1387,3813556048864789043391259298914445),(1388,9003002018649833939091),(1389,9408902456312050704557),(1390,9224241334949502181530),(1391,36876591371250931803324466),(1392,6980042807),(1393,11400484171913575448596),(1394,9076798002144061595846),(1395,3547445),(1396,128657961754781),(1397,604182748185436941404708642973),(1398,9076798002144061595798),(1399,100617327755396),(1400,58035339221018021035573392),(1401,8117409660681015500948),(1402,74355948497810652570968233),(1403,100065961246871),(1404,9408839395470833500310),(1405,3383639),(1406,9076870067985375895718),(1407,604171565474004530247530422421),(1408,3383679),(1409,73752924596187168735658117),(1410,66498890031626628634001540),(1411,8191345281055680061594),(1412,1441187619047579689),(1413,9002880406064584663187),(1414,36875816589985437895327776),(1415,3984911086825136062496),(1416,73752777004220180550033565),(1417,609131183648982553635815882898),(1418,129207650459804),(1419,3911115109377417396240),(1420,1004422574141300882),(1421,75566940623006104307515555),(1422,57181517652053),(1423,463042169349179571497212215443),(1424,9076798002144061104275),(1425,3219755),(1426,11400619292548458135574),(1427,12544222866020157857812),(1428,619044375591205964700001263766),(1429,8412526010422581198900),(1430,9076626847213192241302),(1431,10847144907794861588519),(1432,7859159753297432559773),(1433,3449189),(1434,302090014161723499326904541209),(1435,3481901),(1436,208913383776309),(1437,1777782),(1438,208914457845820),(1439,1908854),(1440,1603338098971279396),(1441,1031427681110368419),(1442,9002857885867424555155),(1443,32644834507258870574235684),(1444,7859141721854412218504),(1445,842268798367260816),(1446,1044961022799683748),(1447,544758907139022296324505034899),(1448,64685353525544476593324072),(1449,9076667381809868628134),(1450,6936804533563640979589),(1451,14563876960),(1452,15301787689),(1453,6789122479188201242720),(1454,7121285486199130292377),(1455,549485887474802717),(1456,8523265057398015074454),(1457,97318120980524),(1458,11806353092076122800153),(1459,7932928714643804045465),(1460,11363464597821876183081),(1461,9003056068993060470917),(1462,74355727132375418508853392),(1463,15301681193),(1464,106114751766686),(1465,3514649),(1466,7932942211147155800211),(1467,869295345141883030),(1468,119859250946199),(1469,71334187369106840803901597),(1470,1396149973036736550),(1471,11437553318590417379366),(1472,8080529691580627828893),(1473,11437733509858740068402),(1474,73752444949306705825702020),(1475,64878099079256),(1476,9076653869361651851427),(1477,9003056068993060806820),(1478,68009641365164960433545364),(1479,6913040439),(1480,1711437684167639085),(1481,73753182900152593737392292),(1482,7932955738440927092889),(1483,9408668240540568117401),(1484,720983),(1485,3416349),(1486,109412682227752),(1487,73751411787513495148585108),(1488,9003074085041173471428),(1489,852023),(1490,11363464595622852927529),(1491,843877),(1492,2398355981899552628777),(1493,5704704025),(1494,12550824068),(1495,7932955736791659724953),(1496,427446166400878266673539187374803858604072),(1497,66497450946868960168149137),(1498,8707894651364685750405),(1499,70126220802705890684903560),(1500,57430765657765662059315344),(1501,11806208975238779346969),(1502,9076667381809868628118),(1503,8560118009301034098824),(1504,140200686117008),(1505,5839167543),(1506,720951),(1507,17047142519),(1508,117108257234972),(1509,11806208975238712238105),(1510,1376359),(1511,8449455562006669402260),(1512,8449478083853298319529),(1513,472949921420389639657796829324),(1514,1148547663124029610),(1515,567034573368836683721514090644),(1516,1753176),(1517,364833354346119184),(1518,1004422576154566802),(1519,1860056473011994686),(1520,7859159753297432559769),(1521,8449581680389763965081),(1522,12544177830021266874388),(1523,11437373172956055093273),(1524,14362026069),(1525,302090013977359655127617077268),(1526,1387138925357015076),(1527,12544339963460102823956),(1528,1042378157802076468892043608100),(1529,9002826354621578190995),(1530,1130524467246309524),(1531,73751374907537796214587549),(1532,36876222463396004252581924),(1533,32644834507276463230050340),(1534,729669461565677700),(1535,3383611),(1536,7121271974300132548756),(1537,9002984002600916377748),(1538,69218973125745250625945748),(1539,6980165720),(1541,302085178126493719476518027284),(1542,3854113441943309170948760694587529),(1543,1007704),(1544,1013427027301343380),(1545,9003002018100078592148),(1546,9113790571682373214404),(1547,11437512780696078565398),(1548,1387144423317872660),(1549,217895582757101217208311382024),(1550,217897094172621145327458762760),(1552,9002853380617992962196),(1554,215421214167891416914088689689),(1555,712729),(1556,7919640601),(1557,1144019866924589109),(1560,208913719320605),(1561,227807566732857313112256561172),(1562,77078245471474781429055651),(1563,8560118009301034123417),(1565,65289927187904618030112904),(1566,56523776100114064710279313),(1567,1720444884563509310),(1568,8560118009301034123409),(1569,8523522073),(1571,117659959255191),(1572,414379548256673812),(1573,6510256183),(1575,11363577188362450542621),(1576,9408695264887715373203),(1577,230913347387452),(1578,208913384013884),(1579,1148547113166889158),(1580,414379547786846249),(1581,129207650459860),(1582,140200551833744),(1583,9076838539488980033746),(1584,15301713965),(1586,32644834507276463230066724),(1587,1491032),(1589,77078097856988695796269234),(1590,12214607957),(1591,1711437684637442101),(1592,77380661362296176107815099),(1593,102265050865717),(1594,64877964754985),(1595,55531243233321),(1596,77378373745322217379700889),(1597,712789),(1598,797232803100295327),(1599,9076820523440800456902),(1603,14362787959),(1604,8154447273364238590130),(1606,797232803167412382),(1607,8560081976655522889765),(1609,1067476271821963476),(1610,96717644530287597777657881),(1611,139650191237145),(1612,11806208975237772812317),(1614,15033352277),(1615,8523427205130166575240),(1616,8191327264457341984921),(1618,7919673385),(1619,45036988200578471823032380),(1620,633902378211913121206568935593),(1621,4462669911486872444990746554245260),(1622,9002857885867424587923),(1623,15302197353),(1624,9002857885867424719011),(1625,4095654622002202001424),(1629,75566940622992358264578211),(1630,131407344877745),(1631,76775792597094345288892584),(1632,76775866397583089350754502),(1633,73751411787513495148462213),(1635,131407546204334),(1637,77378373745326616365867168),(1638,11806488200064876650521),(1639,105564995911839),(1640,1099008066954502349),(1642,1777791),(1643,11806208974139200626713),(1644,604172774547398091968487817364),(1645,9002880406064719110292),(1646,815240603533222034),(1647,99516675235989),(1648,584378428746742609997659922589),(1651,84628054292737532555853841),(1652,9002880406064719110308),(1653,100067638698036),(1654,14094316844858177667134),(1655,9408947469215358951590),(1656,1148524020133961894),(1657,125908511146086),(1658,8523251546599669833878),(1660,55012803243485373355442204),(1661,9408938480160462266546),(1662,125905222287446),(1663,75564874335441878204522628),(1664,8264956585624875040796),(1665,11806208974137992618001),(1666,8486317514509389709340),(1668,77078245480484181116698814),(1669,6980116505),(1670,2474721398129787400523740674031676),(1671,208912914014237),(1672,815240603533222020),(1674,475425801314537999865289572500),(1675,1720497661725818942),(1676,4685959416470888136740),(1677,1040449725718257817),(1678,15369789542),(1679,5071142201107727433211534411751570),(1680,9261373532570816012486),(1681,77378373727307819138678941),(1682,1040432681274597526),(1683,77078097811945552831226054),(1684,8560320693277451124884),(1685,64878166073369),(1687,9076622342513851834518),(1688,8523265057399155925136),(1689,1387141124380139545),(1690,77380661308244186231382176),(1691,8781690619463535583406),(1692,9002853382267797348521),(1694,1031441425877975186),(1695,9224227824150619857043),(1696,8449478083853298245780),(1697,9003002018649834152084),(1698,9076838541686392299686),(1699,4990042272347110940979743367118998),(1700,217897094246462164817825415176),(1702,75566940623006105717063858),(1703,9003002018649968648388),(1704,609131789255712101706524459157),(1706,1441187619047604269),(1707,4685959419220137009184),(1708,11806353092076122742801),(1709,208913316675613),(1710,6937351642939786918200585111257110),(1711,843817),(1712,8523427204578195865762),(1714,65288746528717261757423752),(1716,9445881521098727104687),(1717,53329870954521),(1719,7859141738347287961736),(1720,208914390753340),(1721,7859128224800969097373),(1722,4501442454831938150429),(1723,64382863906313925882445964),(1724,8560118005452542083217),(1725,11400502217102437351444),(1728,7969822190145161576581),(1730,15436791927),(1731,990909029164490905),(1732,74357461130824696754151574),(1733,8560158546095726952593),(1736,8560320691625230835845),(1737,58337681401428164509810845),(1738,9002880403315805626516),(1739,1711437684167680045),(1741,631424986976067842369496899746),(1743,8560118009301034123397),(1744,9408668240540568248489),(1745,574462213456943489783199744164),(1746,128657693253789),(1748,73752592523266992284795013),(1749,5071211541165059919798140304507026),(1750,302090013829781198936836644889),(1751,77380661164111953577509021),(1753,9076626847213796245663),(1754,66497819940297229112336524),(1755,9003056068993060470853),(1756,70124818809616195195641989),(1757,71333560125763489614766213),(1759,74355837817346210313658534),(1761,64986884076261718724296848),(1762,4381530368342877992108847482945672),(1763,959355791609077892),(1764,9003074083391570215081),(1765,169881795002428),(1768,1753207),(1769,75566534542408513138040986),(1770,73751264213560905203613829),(1772,126455314186407),(1774,794711),(1775,57180443566105),(1776,990909029164417142),(1778,1058449279075770522),(1780,852055),(1781,8449568151997353664669),(1782,6778716201),(1783,1026920776504623145),(1784,7121289991997915218074),(1787,1396185707433091110),(1788,208915196117052),(1789,9002984002601855721605),(1790,11806208975238309716009),(1792,9002880403315805626521),(1793,959372835784401053),(1794,1040488),(1795,71334482607099957166186636),(1796,1884201),(1797,138004749836462),(1798,9003060567644013478036),(1800,15301271593),(1801,15302311977),(1802,17047519273),(1803,472949921383446610264605212812),(1804,100616522457129),(1805,1445688469426184212),(1807,1031427131153162388),(1808,11806353092076055748637),(1809,9002857885317668741268),(1810,11363487112520941248532),(1811,74355727132375418844422291),(1812,531481387657338965),(1813,6912663593),(1814,9002835366218879410324),(1818,117112149655684),(1819,208922041376828),(1820,58337681405931764137042073),(1821,58337681405931214381228185),(1822,73752334178765874249744537),(1823,1044949476047913029),(1824,11806208974139200823344),(1825,11806208970289970487328),(1827,1031445275444158612),(1828,68010194767478374821666956),(1829,9003002018649834406021),(1831,8117540287063461625989),(1832,972894631258988677),(1833,465521675725584822268471689356),(1835,125908847091925),(1836,1031448024156119197),(1838,9445881521098324631615),(1840,64878098972713),(1841,963875880353669184),(1842,55616823408919120069165201),(1843,55616823449457563089682520),(1844,6641530511650326749316),(1845,6490608777303409563919483784101912),(1846,990910679572709509),(1848,15301541929),(1850,55531847098393),(1851,91820295078020),(1852,8560320691627646886052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2391714 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14925bac11916e9 0x9746104525816e 0x132e1fd84ca9813 0x307e1fd87df1b11) (w 0x2562611c3fb10f1 0x1cf45d887771156 0x37dc0b088170682 0xe2c54b8bff1602)) (q (w 0x2e43d58b6c8eef 0x58e3e281628173 0x2566075826f0785 0x167a5d8c6c30dbd) (w 0x255a616c65d0caa 0x14442e1495781da 0x30be3d88803100a 0x39b261cc0330019))) (q (q (w 0x130c6944c4581da 0x142c39884c3969a 0x116c3ae8b34989b 0x2c0468b81a2966b) (w 0x1fc400a88c9118a 0xe3c2378b308347 0x31a67258dc698c7 0x6ba582ce4b1609)) (q (w 0x31a42e34c8181e6 0x320e0628ac498d3 0x30f2642c46f159d 0x75a5e9c06317a6) (w 0x243a0ebc6370b12 0x212a2c4c7610eb2 0xe346f5484b817e 0x9941fd8bf69917)))) (q (q (q (w 0x32125fbc3950f7e 0x1d2421c4c85871e 0x11bc236899e9923 0x328e05d8a869937) (w 0x164c248887d023d 0x8c6944cb58f62 0x14dc0508057004a 0x278202bc50b0a7a)) (q (w 0x14de006825784ae 0x1bdc69486cb0ac5 0x142c3de873104ca 0xe341fe8bae996f) (w 0x33160b18a309973 0x1512456c4031159 0x8ec5664cc98dba 0xeb24b2c84112ca))) (q (q (w 0x3564b280d50492 0x167a4b2cbdf1191 0x27aa2cfcdb500d6 0xe3c06f8db515ae) (w 0x2b364018dd293d7 0x8ca56bc8031921 0x1ac2a84bdf8516 0x26dc5c085d9035e)) (q (w 0x268a2ecc99d1376 0x26524d1c2e31696 0x308c4ef49958fea 0x268c2194b4b93a2) (w 0xef43cf83fb086a 0x1f2c5a5825d1842 0xe3c2408a6f0f8e 0x268e04180bb1936))))) (q (q (q (q (w 0x314446088671a29 0x26744e689b71002 0x21244754c919936 0x1f2424f81098212) (w 0xd9c3f48bc5183a 0x20c4d18c91007e 0x120462184c90246 0x17ec05f80bb082e)) (q (w 0x29bc3e5894086cf 0x105c62183671093 0x271410485d886cf 0x326c1c7899d1922) (w 0x27845e78a488bb3 0xfec50348eb871e 0xe3c5a5825d077a 0x23aa4cec7c71936))) (q (q (w 0x18c431e85d91bda 0x326c62184c90246 0x17624d1c5fb0176 0x26dc4dd89c50d52) (w 0x215c09787ed0562 0x268c4068b0d12ea 0x326c62184c90246 0x17ec537899d0f0e)) (q (w 0x1c9c47542b18176 0x203431885d98bb2 0x1fb44788aa3155a 0x1e1c4ce82b109aa) (w 0x12340df81c114de 0x132409185fb06ce 0x2ec64d84811886 0x1fcc2ac88448563)))) (q (q (q (w 0x265440688110df6 0x26743f443679546 0x132409180831922 0xc9467c46a98cc2) (w 0x35c45a5875519c2 0x37e45c080df0e6a 0x1fa44d988450f8e 0x2a8c1b389950c8e)) (q (w 0xd6c04481311102 0xc962fd8c9b071e 0x2a8c6fc86db0e51 0x13643f687c711e2) (w 0x17ec19287e909aa 0x22c435486610c6a 0x2eac24f88e711d2 0xac420b84811886))) (q (q (w 0x2a4468143258bf6 0xc94424863599ce 0x17ec15884171886 0x278430988ea864b) (w 0x1e2c6fc85ad0db6 0x2a1455187e91366 0x6fc09587ed1102 0xac464d85fb064a)) (q (w 0x19c42a185788563 0x75c2ab8b16864b 0x1fd431b861c83af 0x13244ce85d88a87) (w 0xee468245579936 0x1b6c06587bf1742 0x2ec07884d909f6 0x20343aa86310aae)))))) (q (q (q (q (q (w 0x1f1c5568df90e3e 0x1fa43f689b30f0e 0x2a8c62181230bf6 0xcd424584d511e2) (w 0x1982065c4810562 0xd9c44081310112 0x192c063849f11d2 0x22143c886948113)) (q (w 0x13541b388f08263 0x2eac24f808911d2 0x4c40df864b1886 0x1e1c51142b18bf6) (w 0xcd426a87e911e2 0x105c06585fb0562 0x280c1fd89c68197 0x8f41e283bd0f7e))) (q (q (w 0x10cc16b8301046a 0x11bc4d942b1871e 0x155e02e82b086cf 0x242440d884110be) (w 0x26cc5fb8a068af3 0x303c40589cb18c2 0x26d423785148b5b 0x1e7c40089cd1412)) (q (w 0x16b62fd85ac8bb3 0x1f1c6fc875d0e51 0x15244a587ed0fd2 0x191c13e89950bf6) (w 0x155a2a4c5fb18aa 0x254c4a8884110c2 0xb5c2bc87410ef2 0x155e1c785d90866)))) (q (q (q (w 0x2a0443488ab050d 0x155c3ac82f90b12 0xe3c2ec843305ae 0x156c1588040850f) (w 0xa1c32387610b52 0x4c05d80bf0bb2 0x7042a1812f0256 0x1e2c3e381bb037e)) (q (w 0x11bc3c687870f12 0xe44d987e91282 0x25bc4b98857113a 0x2eac2a4896912ea) (w 0x1204621836506c6 0x1062fd80cb082e 0x127c05f81091839 0x310c03a8635007e))) (q (q (w 0xb5c4348a80807f 0x200452840758866 0xab405f80750213 0x6fc60e812b055e) (w 0x16b401e803f1282 0x9f44d9876108de 0x2a8c441880b132a 0x1e343c387890f92)) (q (w 0x1fa43f688f111e6 0x310c02084d5178a 0x32c1c784170902 0x8dc425403f8bf6) (w 0x17428182fb09b2 0x1624484886311fa 0x1d8413e8995100e 0x1fa43c3880b0eba))))) (q (q (q (q (w 0x17ec01e88f11546 0x16b426a88f31106 0x122c26a88f11546 0xfc03b83350676) (w 0x1d84408403f8196 0x191c3b08b0e8083 0x4c40df808880bb 0x310c19a85fb1756)) (q (w 0x16ba03ac03f082e 0x268402d8791103a 0x2a145518187132a 0x23c43ae87591736) (w 0x1d426a805d161e 0xfc32580c70196 0x16e3a78020807f 0x209a02ec7db1711))) (q (q (w 0x2bc66e4075907a 0x196c0358af30356 0x278c4da8551063e 0x20044018805148a) (w 0x191c02040779936 0x15fc30286b68083 0x1d3c2a880810cb6 0x10cc33b882f06a2)) (q (w 0xe3c21a81651702 0x120452180898fb2 0x17c35081ae8197 0x2040a1882701e2) (w 0x2ca4197883d001a 0x28d449487db1282 0x34fc0b280cb13fe 0x10d417b84170246)))) (q (q (q (w 0x26cc1c784810866 0x77c0f281d91886 0x2eac01f81ef03da 0x3c413783c48197) (w 0x32c528412f8f7e 0xfc0f283671886 0x310c08485fb1732 0x154467c8b8c8197)) (q (w 0x3c424941bb9402 0x2304031800d0aa2 0x213421982e70376 0xe3c64d8b811a7e) (w 0x27c48141bf80ee 0x6bc1348c9314a6 0x18c0df8d01001a 0x213417381bb1182))) (q (q (w 0x10cc5c08d3f13c2 0x6fe1c780771936 0x7bc621859d1366 0x32c5d581d903ca) (w 0x6ea01fc481007e 0x29c40df40cb94e2 0x16744f082e30377 0x10cc22d845d1886)) (q (w 0x1fb20dfc43d071e 0x9a41de83fb147e 0x17ec680800d179e 0x6fc4ed8a01109a) (w 0x10f422d845d1a7e 0x11745d589b3071e 0x320dfc481007e 0x5a41e281df84d2))))))) (q (q (q (q (q (q (w 0xc7c17184370312 0x29144f189b514e2 0x6fc3cf880100ee 0x10f41c784811886) (w 0x1de01f845b08ba 0x6fe03b85f91789 0x7b64ee8ded136d 0x8de41e8837104d)) (q (w 0x1f6c219868b0992 0x1a344ef4287871e 0x23fc38f87250bbe 0xfec4db83b50fda) (w 0x2f5c6f689dc8563 0x24a41fd89b70562 0x8ac1188b29123a 0x27443ed8287044a))) (q (q (w 0x116c2648123037e 0x10d421980770bf2 0xe3c240803f087a 0xa1e4268cfe8457) (w 0x2dbc17cc3fb1395 0x9a41de87ed140e 0x17e466e8bcf050e 0xa1e1c7884d1a7e)) (q (w 0x10f4240822b037e 0x26ca0dfc077007e 0xfc0df822b88ba 0x330a0dfcc4314a2) (w 0x37b44e6436781e2 0x2f3c525825d076b 0xd9c00680df17e6 0x20044f189b5063e)))) (q (q (q (w 0x1dc2fc81bf0f3e 0xfc21e845d08b6 0x2aa201fc38f1886 0x154453880810cb6) (w 0x2c6203bc2e905de 0x46426541bf8c52 0xb6455d81d685df 0x285a0ebc7f705b6)) (q (w 0x120c50342db807e 0x20a224fc2db0927 0x2a8c55644d9906e 0x17ec5b287e911e2) (w 0x150e6c287e88a07 0x242c30283e10c75 0x272c3df836313c2 0xe345268c23195e))) (q (q (w 0x1fb43c587c70b16 0x2f6433b85fb0fd2 0x29c408d43e18bf6 0x293461189371396) (w 0x26cc3188549871a 0x2a8c2c58677101a 0x23c43c587c71ba2 0x48c1f084d50fd2)) (q (w 0x1fdc22285fb0b3a 0x15243bd8ae887c3 0x15263ed882f149a 0x19dc2ce89b3116a) (w 0xf840f285fb0246 0xf842fd8bd887c3 0x15540488bda87c3 0xe449c85a90d36))))) (q (q (q (q (w 0x18f4281896f12e6 0x290c3c58aad03de 0x1114281c5fb0fd2 0xb6c242848707c2) (w 0x294401f8481093e 0x3c41e142db9886 0x4c40068a6d1366 0x2e2426580ff0232)) (q (w 0x3822098c5fb07f6 0x18b452643e18efe 0x1fb438f87250997 0x196c08d8a7107c2) (w 0x272c2fd859d0246 0x2f6450b88950262 0xfc240849f14ea 0x1e9c3cf87b30f5e))) (q (q (w 0x140a098c5fb05b6 0x285c2228485090e 0x310c528803f0262 0x4c60808ae2807f) (w 0x293a01fc03f13e9 0xfe01f82db8bf6 0x2934364877b0c59 0x272c38f8725195e)) (q (w 0x1d3c1a8878287c3 0x121e36987ba890b 0x2bfa24fc51f14b5 0x140e1c6851507f6) (w 0x319a17ecc0f05f9 0x19465545558bf6 0xbe41f740658cb6 0xbe61c687db06aa)))) (q (q (q (w 0xbe43c18c231395 0x1ff433b882b071a 0x196c53a42f98d32 0x156e3bf8a4c8aaf) (w 0x155c08d8d5f14e2 0x1a64415880105f2 0xbe633b859d0246 0x192281c5031395)) (q (w 0xf843f640658a96 0x46c03286530aa2 0x12f425f8c5d14e2 0x140c032c2a7096e) (w 0x16740918a3b05f2 0x29c404442f98bf6 0x19dc417895b06a2 0x357c2a440898fb6))) (q (q (w 0x140c2ce81230112 0x327c52640898cee 0x1fb46af803716de 0x1acc2f280ff1a92) (w 0x155c53a811b03b2 0x167409187b11002 0xf8601f85fb0cee 0x140c1f080650111)) (q (w 0x167409182f91476 0x1964d985fb0fb6 0x2262fd803f05f9 0x2e6404480651485) (w 0x202a032c5550bf6 0x75c21042f99556 0xd7c3c6878b06c2 0x133c2668cd70fd2)))))) (q (q (q (q (q (w 0x25bc5ff88f70072 0x17ec01f896912ea 0x1cc41dc41d78fee 0x318413283c319be) (w 0x20c0eb880b0eaa 0x272c1fd8da11482 0x28ec50b87f7071a 0x17ec5cc846f1216)) (q (w 0x134c05f8a8083af 0x108421182d902be 0x46c0ec803d142e 0x1e343c3880d0c62) (w 0x265413e80410fd2 0x23cc5ff8aa31106 0xd8c58488ef11e2 0x17ec1e4859d0246))) (q (q (w 0x2e64237890b007e 0x15544d985fb03ae 0x12dc1f7403d80ca 0x5a44d289ea80cb) (w 0x57e16d89f4817f 0x57a0ebc5fb1169 0xe144fc403d807a 0x12fc341415f8706)) (q (w 0x1e1c51384ce85fb 0xf40f2803f14de 0xfe0638be4807b 0x29343d1879d18bd) (w 0xf601e867703ae 0x28ec01e80891485 0x294201ec5fb1732 0xf601e80899886)))) (q (q (q (w 0x116022825f0069 0xd862ca867d0bc9 0xb8c0b28c8d1b75 0x34fc2198435001a) (w 0xd4441743e1863e 0x29ba269c4b90866 0x116c43345038f86 0x8c46d54549854e)) (q (w 0x27822abc4331702 0x2bac2bcc03d08b6 0x16261c7803d087a 0x106c1fd8bc50a31) (w 0x10f407880df001a 0x6a22d4c03d0bf6 0xbc204bc1ad012e 0x12e445e809718b6))) (q (q (w 0x15240b48d3f0872 0x16742d483c504a6 0x6b601e838f087a 0x104c594845b0561) (w 0x155c1128231077e 0x167426481230866 0x341c785fb087a 0x37e01e80df01e2)) (q (w 0x12dc078cbab0a31 0x37e0d6803d01be 0x12dc4ad8225046d 0x37c66c83c10826) (w 0x10f42648123035a 0x37e281803d071e 0x97469c8bc50cd5 0xbdc0bc85fb054e))))) (q (q (q (q (w 0x34420d6c03d087a 0xf421e8367063e 0x33fa11bc0df071e 0x8dc1e08413096e) (w 0xc7c2648123035a 0xf421e80df06ce 0x37e4fa8589071e 0x1e743d28d9b0865)) (q (w 0x3c6078803c835b 0x2e2408f86770359 0x186c25b887d1a7e 0x10f409180f107f6) (w 0x8de06f879d007a 0x5e42fd8bc519f1 0x10f405f831f0563 0x2eac0654413807a))) (q (q (w 0x10cc5c082e305ce 0xc7c34587a502f2 0x8dc01e843d017e 0xdd45e940cb81be) (w 0x12e425d808114e2 0xf421e84130196 0x6ea065c23704ba 0xf241fd8da1096e)) (q (w 0x167411b82f70196 0x37c3d281791886 0x77c68a40cb8d16 0xc7c26481230562) (w 0x2fe01e843d017e 0x5e4621859d0375 0x57425b83c90d16 0x32c2bc82f7017e)))) (q (q (q (w 0xf8205fc03d087a 0x20403380450ad6 0x5e467c800d0aa2 0x5945c08d3f063e) (w 0x10cc17382e30582 0x1e9401e843d1756 0x32e0bc8a5c808b 0x32c04b856f0ed1)) (q (w 0x240c61e8749085a 0x10f45d5808106ea 0x97418f87bf007a 0x37c02284bb0972) (w 0x37bc4dd404581e2 0x1143df85fb1756 0x33741de404581be 0x34fc1fd85491712))) (q (q (w 0x32e01e843d096e 0xf42fd845b03d9 0x10f414340cb8196 0x290c1e484b7007a) (w 0x1143ce87bf0196 0xb6c4fa80df017e 0x2fe13a86f8808b 0xf40228445142d)) (q (w 0x114115803c808b 0x1144008a16808b 0x59a022c03d088a 0x11464b40cb8cfe) (w 0xed41fd8a3881bf 0x37c66f8e1f1496 0x10f422d89e3063e 0x17ec6218045007a)))))))) (q (q (q (q (q (q (q (w 0x37c22e89b481bf 0x37e022803d1886 0x310c06f84451431 0x8fa06fc045007a) (w 0x30ac4fb40f1849a 0x11401e84c901be 0x2a643be403d9886 0x4c45434045899e)) (q (w 0x2fb412480bc81bf 0x4c62ff8d26817b 0x2f65f6823b0179 0x2a3a0b3c6311cad) (w 0x182c65b41bb8496 0x7b62b7876c83bf 0x2aca10ac0a50429 0x279a115cb391572))) (q (q (w 0x8de2418c31154a 0x158a11fc0c5150d 0x9743e08c210a8e 0x93602684b28493) (w 0x2a1a143c5ff0d3d 0x120c02242b195c6 0xed61cc84308583 0x321f0c39d1259)) (q (w 0x1d941e644139b22 0x1a4c1738322879b 0x10b62388067006a 0x1f3a126c0670499) (w 0x233443344318caa 0x140e2fe8bc48967 0x297a28cc03d1461 0x200472e455785e2)))) (q (q (q (w 0x200403a8a5e8af3 0x17f452740758fb6 0x1d2c38887828b13 0x1a6441287bb0972) (w 0x19dc3ec8801071e 0x1ad40e282148b53 0x19dc2c78af9050e 0xd5c04042158bfe)) (q (w 0x1a644128a8303a2 0x16a410a8aaf0ffa 0x1f6409887c11622 0x17fc33b858f15f2) (w 0x27d42bc8044842b 0x2be407f8a07142e 0x8542ff86770b1e 0x19644d943578992))) (q (q (w 0xa1e0ec81e5050e 0xd5c50382c113e9 0x163c57c80ff050e 0x132410a85ff0cee) (w 0x48c10a89cf0246 0x17d45e242158992 0x122c1af8d54850f 0xd5e2fa8a3a8583)) (q (w 0x85464385798fd2 0x17d452742158a32 0x10e425c85c08b53 0x94c2a4816918a2) (w 0xe3c4cf87bb190a 0x2f142fe8a428a93 0x49470d4215842a 0x2b12022c045099e))))) (q (q (q (q (w 0x11602281270252 0x281a094c9930fd1 0x2f44fa4215842a 0x1f9c0ef849e817b) (w 0x77e3ec81310f96 0x142c00680ad0b91 0x367c16687bd04aa 0x1f9c13c871f14b6)) (q (w 0x232428f8a9707ae 0xd944fa80bd0706 0x3fc2c787cb06b6 0x34a205ec48d0916) (w 0x2a1c52482350176 0x1c7c4fa81bb151e 0x135447888c50fce 0x1f9a1b2c5ff0f96))) (q (q (w 0x26cc28f8e5914b6 0x2f41b281e50f96 0x77c20787d90262 0x17fc2c7867715f2) (w 0x27d205ec4c90246 0x2f140ef80bd008a 0x146410a84c9106e 0x2f63e08b10808b)) (q (w 0x1522022c04513c1 0x116c22e88010f82 0x11421e89d3139e 0x11628c87d90b1e) (w 0x281c02287cb0af1 0x163c2ff80bc808b 0x4c612382b8817b 0x77e1c683f907dd)))) (q (q (q (w 0x6e1078ac90035 0x856111822707dd 0x121a1b2c6e90f75 0x103e34186270a9e) (w 0x103c243c8370e99 0x14b416983e7052a 0x46410b80a3013a 0x172c006875f022e)) (q (w 0x1dbc13182530b8e 0x6340cf81f514e2 0xfec28a8da10786 0x380c3ed838d0f82) (w 0x36a4139409d81ea 0xf041e18479033e 0x20ba051c0f50f82 0xf7c3fe87bb0e96))) (q (q (w 0xe343e0875f0aa2 0x39c44e5418d8fb6 0x1f040cf85c70bd6 0x35321efc09d01ea) (w 0x5ac006449f8ffa 0x32c10b809702d7 0xcc2828a730aa2 0x380c6d2849f0b96)) (q (w 0x27405183fd01ea 0x1f6c24f83df159e 0x2722065c7c1071a 0x36140944185830a) (w 0x32c04e80a307fa 0x45c00640a3871a 0x12fc0e28d468197 0x26b2094c7db00fe)))))) (q (q (q (q (q (w 0x4a4006882f1ca2 0x1ec43ed84bf0392 0xa82094c5910b26 0x85e3ed83dd1a12) (w 0x1f245ce8727146d 0x32921efc7e90fda 0x28744df8a210f92 0x152651588d28a5b)) (q (w 0x180434188371049 0x1d2c32c85c91c06 0x1f6c1c687fd0f76 0x172c32e86550aa2) (w 0x12fc07a87c10b26 0x16b653a8cba8af3 0x3d42c786010b91 0xe3456780330f82))) (q (q (w 0x385c0e7882e8b5f 0x1d440d2895b02ee 0x1f043dd80a30e96 0x19643ed838d01ea) (w 0xfda2e0c7fd0caa 0x6945bc81cf042e 0x1fc25f887d0252 0x1362094c7fd0fb6)) (q (w 0xf7c29c42178cb2 0x12dc62e8e53014a 0x16cc0948683042e 0x16bc3fe89930b82) (w 0xcc2a880250056 0x19643ed8e03000e 0x2b3c711865d0caa 0x2cc43e080f50a2a)))) (q (q (q (w 0x1d2c4124129871a 0x164c3dd84d9906e 0x19542a886591c06 0x1f6c3e0838d0cba) (w 0x4a6094800c8b83 0x1faa2ecc76b0ea5 0x17643bd87231b0a 0x4a419b82250452)) (q (w 0x264c28a8acf0b82 0x1a0c32e85511c46 0x1f0407a86550cb2 0x38d45584129871a) (w 0x1544094812f04b6 0xe34567865d0fb6 0x1ff42a841298caa 0x170632e86550453))) (q (q (w 0x1d7c1fb802b1ced 0x7240e781d3034a 0x170409484bf042e 0x2b3c07a87db1c06) (w 0x16bc0064129871a 0x2b3c094858f0b5a 0x1f041c687db0cba 0x6146af8a46834b)) (q (w 0x6164788a590dc6 0x72650885fd1315 0x61622281850999 0x61450f85fd1319) (w 0x15e427d87ed0392 0x20dc39188270902 0x1d2c3a8832906b6 0x9cc0cc86c10e8a))))) (q (q (q (q (w 0x127c558875f0f76 0x2dd42a881190ffa 0x163c2d681a5000e 0x2b3c28a82350252) (w 0xe3407a87c11c46 0x195432c87db1c06 0x103c10b41298cba 0x45c3af85790232)) (q (w 0x380c1c680f50f82 0x4a40cd86590fb6 0x1eec20784d8830b 0x15443af87fd0232) (w 0x16b401980cb001a 0x19643ed8e03071a 0x4a40cd865d0caa 0x6663e080f50b92))) (q (q (w 0x1d7c0c681190d05 0x19641c680f5022e 0x4a40cd865d0caa 0x63624f85508233) (w 0x66e1c683fb1ba9 0x37ec2f586010a85 0x2c6c2a841a58f82 0x6620e4c229001a)) (q (w 0x1ff41e181850b7a 0x72400585510232 0x195432e818d034a 0x1f0407a838d0fb6) (w 0x46463585508233 0x197432a87db071a 0x317448d8b128233 0x6163ed82150446)))) (q (q (q (w 0x1f2451b87271385 0x264c0c6c7ed0fd2 0x614006802502aa 0x3d41e1876f1456) (w 0x163c094819f0cb2 0xe3408c85b30b26 0xbf441241858f82 0x24d43a18837104e)) (q (w 0x264c0c681998fb6 0x6141fd83fd0762 0x1ec42c785b70aa2 0x197409481190f6a) (w 0x46670186590caa 0xf7c38f8c571b09 0x2642094c7ed0fd2 0x28dc4ec89c3166a))) (q (q (w 0x1fa43c387c9146a 0xe346b981858a5a 0xff44c983fb1c06 0x264c1fd8184831b) (w 0x113c50541a587fa 0x320e4c9d313aa 0xec40d2833706ce 0xe343e08593031a)) (q (w 0x3174417418d9c06 0x1f6c34185510e96 0x1f6c1c687bb02d6 0x6a40d7806314ea) (w 0xcdc23c80a30196 0x69408c80f50f82 0x1f042e5850d0a0a 0x380c0c6811901ea))))))) (q (q (q (q (q (q (w 0x34fc01984588147 0x12dc4008c8511fe 0x3d43e085cb08de 0xd8c4e540cb8232) (w 0x3d43e08c1282d7 0x28e051858f0232 0x34aa0c6cb79034d 0x1b8451b41a58f92)) (q (w 0x2dbc3f387890f92 0x260c2fa89c2842f 0x16442a88129042e 0x3044282860b1622) (w 0xff41fd80f50f82 0x692094c7f7017a 0x283c4de82178e4e 0xfec0948a131316))) (q (q (w 0x72405180bd07fa 0x85c4db41299c06 0x4a44ec898513ba 0x28c05e83fd07f6) (w 0x182c71a8b108253 0x4a419b8d7304d2 0x4a6051838d0f82 0x34448802b1c91)) (q (w 0x32c65a80771252 0x10d469f887d1702 0x12dc4008c850866 0x28c05e812908de) (w 0x4643ed838d01ea 0x281203bc3fd07f6 0x20046428d3f025e 0x28e1c6846f096e)))) (q (q (q (w 0x14d42a8856d0069 0x304428b86f70332 0x3428b826f0b8a 0x1ec42c785930b22) (w 0x380c07a87c10f6a 0x142c2e540bd8232 0x46407a87c1017a 0x142c2af40bd80ee)) (q (w 0xf7411982f30e92 0x28c1c687c1097a 0x2f412d86cb1916 0x2a9c3dd40a380ee) (w 0x1a0a065c5cb18d6 0x209c4148cc700fe 0x144449a8c11106e 0x16442c787b11c06))) (q (q (w 0xe343ed81190196 0x662094c7c101ea 0x234c094850b1822 0x32c3d8858f0b22) (w 0x2f4365825b0146 0xe3407a87c100ee 0x1de08c87db1c06 0x163c2da891b023d)) (q (w 0x16b425f8c5d07e6 0xf0c00582150446 0xe3403b80f50f82 0x2eca051c5050fb6) (w 0x2f61f982d31252 0x65c3af83e7090d 0xa5415d840f014e 0x14bc3058527017a))))) (q (q (q (q (w 0x383404086010c1e 0x2743b781170b8e 0x28c1398c391b42 0x11e43ed81191c06) (w 0x1dc1e180330782 0x27607a838d0f82 0x1ba461c85930195 0xf0c08c809d04b6)) (q (w 0xe3403b80f50f82 0x6340a5409d8fb6 0x30440c240a3828e 0x9cc012802b0146) (w 0xf0423c846f1c06 0x17ac3b785910b1e 0x172c2c98a2b0b8a 0xf0c3ed8119013a))) (q (q (w 0x3d41c687c100ee 0x88c6c38b12804b 0x172c2c78593004a 0x46403b83c3013a) (w 0x3d43e0838d0fb6 0x1f042598ce8804b 0x1de1c682ee8057 0x23c4551896b0fd1)) (q (w 0x24cc4898324813b 0x1a6c048866110ca 0x35d44b981c11272 0x1fa46ee878712d6) (w 0xcd432288b303de 0x11742fe809d16ca 0x1f040718c208123 0x9dc06d814a8147)))) (q (q (q (w 0x2f6003800b0216 0x2b32085c8030399 0x329208bc0af0162 0x4a64f48119802a) (w 0x1264210833d102d 0x297c6ec85cc828f 0xe341fd8632830b 0x5041718df0831b)) (q (w 0xa942cc419788e2 0x108c0de88188333 0x1f6c03241bd8936 0x7061ca82a880cb) (w 0x23244b48cc90749 0x7be2ea8c3e8393 0x21aa10bc8030f75 0x2042114ca851546))) (q (q (w 0x163c36f427788ca 0xbbe17b832c8553 0x10ea179c391173d 0x2b4a17ec435060e) (w 0x188a192c2350496 0xcfc24e432d88c2 0x1fdc56a4335952e 0x3cc28b85c4866f)) (q (w 0xcfe3fd88c6867b 0x2d1c315879717f1 0xec622989c086cf 0x541eecb3f0c85) (w 0x543e489ec87bf 0xfde0808c8287e7 0xe92207c5050aa1 0x1e7460a415f82be)))))) (q (q (q (q (q (w 0x28ec06f899888b3 0x11e423189b288f3 0x2a410d800488f3 0x3c6fb8161102e) (w 0x160a3801f092e 0x13e4278820d0549 0x12b4086889a8153 0x121e2568cb88437)) (q (w 0x12662cb810f0bcd 0x2f7224dc2671b71 0x1cc4287449d8c52 0x12fe00a87e68967) (w 0x9f402089951211 0x154301829689b3 0x143e5d189fa852f 0x2b5228ac6c71725))) (q (q (w 0x1cbc16845278c2a 0x1f5c24f452d80aa 0x14be4b587e6893f 0x2fe3de87b5017d) (w 0x6aa29ac015167d 0x193a2a1c471032e 0x1f9c3ad86d70a4e 0x25bc6b8880b12ee)) (q (w 0x1f2c54388c914fa 0x3202293c7f10706 0x2224405455f80ce 0x2294597456d8846) (w 0x6c4199808d0556 0x390426783d30842 0x1f2c47b88dd11ca 0x131a2bcc4830716)))) (q (q (q (w 0x1a441b481f31ab6 0xaac04681270366 0x157472084cf0666 0x1fdc222880b101a) (w 0xe2c3e583d307aa 0x15dc04941278906 0x245400082850556 0x8dc0bd817f1146)) (q (w 0x223c54082dd162e 0x185c19c821f0e76 0x108c21081b90156 0x49c47788f517fe) (w 0x120c1c583d507a6 0x202c406855d0fd2 0x1f2c3f3857912ea 0x193a000c7f7088a))) (q (q (w 0x185c39d869102f6 0x23bc2118421099e 0x446b8a9710e2 0x25d4406880b0aba) (w 0x1f2c3f387e90af2 0x1fdc22284830716 0xe647328a148127 0x28520bdc403021a)) (q (w 0x100c1cb828d036a 0x6d6345883682ff 0x17f4048809d13cd 0x16442dd80be8123) (w 0x13cc2558a68813b 0xd1417840bf89f2 0x3dc1de4237860a 0xc162f58c76850b))))) (q (q (q (q (w 0x371219cc7d9104d 0x2e422bbc07b013e 0x1f9c393877712d2 0x16b63e587f7092e) (w 0x1a62096c2ad0259 0xab625388011062 0x134a2d7c38f1299 0x28ac3b545b38d06)) (q (w 0x130a2dbcc850b6b 0x1bc2261c50b0c1e 0xeb44538a7d18a6 0x16ee3de80bb01da) (w 0x17062c786030b8d 0x65c171818b0651 0x7243f341978282 0x125c3bb41c9802a))) (q (q (w 0x1f645e088968bb3 0x2fec4288ac68bbf 0xe1422583a48bcf 0x184e3078c4c8bf3) (w 0x13e427983770549 0x18763048c3a8c2b 0x188e02a840b05a9 0x2dda313c60f17c5)) (q (w 0x10ca09ecac9027a 0x552315c4a1072a 0x2d722dec5bd0b7e 0x2ddc56445bf9592) (w 0x18b602a81150c3a 0x393a319cad90019 0x8d4261463581da 0x179e3ae85e68c6f)))) (q (q (q (w 0x127231dc5eb149d 0x17bc5274647815e 0x13cc1b984108c9f 0x1c94570466b89ea) (w 0x2b0c125895e8ce3 0x119c1dd467d8706 0x2ffc21043bb871e 0x129c40083388cff)) (q (w 0x1a3637e87e28673 0x2932290c6fd0a41 0x1c4c52646918d9a 0x1a6637e8a5a8d2b) (w 0x293234dc6fd0f01 0x1c6c526469f8e2e 0x1aa638c8a4c8d43 0xa82359c6fd0f05))) (q (q (w 0x1bf415142a18dfa 0x1b063958a4c8547 0x2932363c7df1499 0x1cb452646cd8e5e) (w 0x1b5e3ee8a4c8da7 0x293236dc7d71499 0xa5452646df8e1e 0x1b3e3678a4c852b)) (q (w 0x2932370c77b1499 0xa6c526451f8a3e 0xa3e1478a4c8537 0x2932149c2931499) (w 0xa64526429d853a 0xc9e1938a4c8533 0x29321e7c3cf1499 0x30d452646e991a6))))))))) (q (q (q (q (q (q (q (q (w 0x1a7634e8a4c8df3 0x293237dc8fb1499 0x32fc52644e989d2 0x1c4662b8a4c8e1f) (w 0x2932389cbd51499 0x334452647179336 0x1c6e6988a4c8e33 0x2932391cd371499)) (q (w 0x358452641818302 0x1cb66608a4c8e57 0x2932397c97d1499 0x351452647359ad2) (w 0xf2e1e58a4c8e83 0x29321aec35d1499 0x1ea452645478a8e 0xf1e1e38a4c8e97))) (q (q (w 0x29323a7c83b1499 0x1424526475191da 0x19ce3398a4c8a13 0x29323accbb71499) (w 0x26c452646eb8dd6 0x1c7638e8a4c8eb7 0x29323afcba11499 0x1c5452645e98bd2)) (q (w 0x1dde5b08a4c8e2b 0x232a3bcccf51499 0x2b6c526477b8dfa 0x1e063e68a4c8eff) (w 0x29323c1cafd1499 0x16345264047808e 0x1e1e6928a4c8b1b 0x29323c8cd1b1499)))) (q (q (q (w 0x1bf4248479794c6 0x1ea64d58a4c8923 0x293218bc3171499 0x21e452644c5898a) (w 0x1f3e6118a4c8f9b 0x29323ebcc1f1499 0x68c52647dd93ae 0x9261248a4c8347)) (q (w 0x29323efc6fd198d 0x14b452645498a92 0x127e24f8a4c8a5b 0x29320c2c6fd0309) (w 0x70452645158a2a 0x121637e84848383 0x2faa37ec6fd1979 0x203a3ccc7930f32))) (q (q (w 0x2adc4b787e397de 0x1e641d588d114fa 0xeae32580d308c6 0x381a3f9c6010bc1) (w 0x1a643f345138a26 0x1faa40dc015100f 0x333c037481d8bf6 0x24111817500f6)) (q (w 0x1f7c150854d0a9e 0x1be24283550d66 0x1f2c4fa838d140d 0x10046c0454d802a) (w 0x2172412c619022a 0x186c01089290622 0x16bc1fc81df0b32 0x1f6c1ca84670776))))) (q (q (q (q (w 0x841a685be906f 0x1004032859912b6 0x30a45214065872a 0x27d44948015055a) (w 0x1f6c01081df0b9a 0x2b744ad83950b32 0x16fe03289991002 0x1c42b7855f1461)) (q (w 0x31440a08551001a 0x16646b589b312aa 0x5740328999072a 0x16fc1858801109a) (w 0xbd2032c95b144a 0x152c0ba483b9582 0x364c48b83b50ed2 0x27d41fc8837110e))) (q (q (w 0xe542cc87db00ca 0x57441d8a4315ba 0x256c2df830b1002 0x26041d54065944a) (w 0x290c3de82ad1462 0x1f7c34a8d6b0f76 0x272c41383a90482 0x173430d83ff09c6)) (q (w 0x2dc10d80b31332 0x1f6c1ca88010eaa 0x1dac23389f513c2 0x57623589b308d2) (w 0x347c41484e30c35 0x2004215815d037e 0x57623587db072a 0x2c52182ad023d)))) (q (q (q (w 0x1d44cc8d6b03a6 0x173427184011052 0x57452f802116a6 0x1f6c400876d0a96) (w 0x26cc23389f508d2 0x5743ca402188d6 0xe5403280210a9e 0x76c19a4021944a)) (q (w 0x2a1c23c88c903c6 0x3141fb81010bea 0x1961c180150246 0x17ac42986670299) (w 0x1c94338827f119e 0x102c4e58241158e 0x17a451d80651332 0x204c27184e10672))) (q (q (w 0x11a44f0843d094e 0x281c1c1846b1366 0x289450b846713ea 0x844308814e80eb) (w 0x28ec34180651332 0x10f450388130fb2 0x11ac4d9846713ea 0x290a08fca17144a)) (q (w 0x2ac44188a31106a 0x2cc03a811f104e 0x73c0df83e1016e 0x27d423584a71002) (w 0x10a42158a2508ce 0x22ec5214075942e 0x1f644188a3b023f 0x1d0c03a882f1056)))))) (q (q (q (q (q (w 0x1dac25380211002 0x119c4fa801508d2 0x47a03aca25142e 0x1d43ca411f9062) (w 0x183469a897903da 0x1eac3d684690ed6 0x22ec5218211023e 0x28ec0328999002a)) (q (w 0x11ac4fa89b30fb2 0x84503843d08ce 0x28944098a17094e 0x17bc2c38c3280eb) (w 0x28c20aec0d30c96 0x1f6451d815d00ea 0xe0c23589b3087a 0x27d42538021140e))) (q (q (w 0x1d65128a1708ce 0x7b43b685670d7d 0x290c3a182110c1a 0x47c45d8999104e) (w 0x20044098a3b00ca 0x11ac4d98469087a 0x845038075002a 0x285c23389f5094e)) (q (w 0x18dc5f64065944a 0x25d43f38ae70e3e 0x19146b588111332 0x1d5403282ad1486) (w 0x10f42538021140e 0x26cc234876b13c2 0x119c4fa801508d6 0x313a032ca25142e)))) (q (q (q (w 0x28c403ac64b1b96 0x11ac4fa89b300ca 0x281c3aa843d08ce 0x285c51284a70042) (w 0x76e325881080cb 0x281c231875500e9 0x1d651284a70042 0x5140f1ca690821)) (q (w 0x6bc35f86bb039e 0x1db42b985670356 0x82c63884f309ea 0x129c17f8a431062) (w 0x84650383a10f96 0x2dc464e820b05e9 0x34033854302ca 0x314407e8211109a))) (q (q (w 0x1f2c40080751366 0x28942538021140e 0x24fc51840759462 0xc2c171883a8423) (w 0xbc473086f885eb 0x236a19ac5ef0f96 0x82c0df86a5000e 0x13d44158521080e)) (q (w 0xd141a8873509e2 0x15ac4e5833500fa 0x1db43df8bd10ace 0x28ec29282f50ed6) (w 0x20041088831055a 0x16bc1dd8a31140e 0x846253838f0b32 0xab62b78c890aa1))))) (q (q (q (q (w 0x8403a821113e9 0x154203aca25094e 0x2662108c56f0ae2 0x2b244d983359ad6) (w 0xc5452184f50a86 0xd4441e82f50616 0x209c108839b13ea 0x200449d84350776)) (q (w 0x319a108c4a718e2 0x17ac51284a70042 0x13cc0f184f485eb 0x6fc07a818901d2) (w 0x15ac17a8b4f0b8a 0x18a40e785510ade 0x8403a821118e2 0x1b6a0c4ca25094e))) (q (q (w 0x6244158829090a 0x62651284a71002 0x3cc0f1c9630aa1 0x340df86290423) (w 0x1ee41cd839d1052 0x253421b87a50f5a 0x129c4008c710312 0x10b20c4c075144a)) (q (w 0xcc013876b16e2 0x65217ac0f30a2e 0x6fc17a81959676 0x129c21b87cb039e) (w 0x3450387b90f4a 0xbd64a6839d0736 0x1da2108c16d0421 0x180c42780ed12c6)))) (q (q (q (w 0x35ac08f89991476 0x20bc3a182111366 0xe6c1ce800d05ea 0x27d43d287ad0f72) (w 0x20042d7894d086e 0x1f2c4188a43094e 0x3224581411f940e 0x8464b185510ed2)) (q (w 0x52417ac33513e9 0x17144b384ef078a 0x15ac54e83110616 0x15440ba82f10ade) (w 0x8443d5859109a6 0x10bc3a484a71002 0x52600481bf1366 0x22ec178c6031475))) (q (q (w 0x15bc2e283359332 0x1da418586931ad6 0x1f043de81ad13ea 0x1f2c25388010292) (w 0x240df89b30e92 0x3b407b82f48293 0x353a0a4c9b30292 0x29543f28a3b0bd6)) (q (w 0x15ac3de86f70e3e 0x8c40f6876d0ed6 0x6b63a482e5044a 0x2d3c4fa8d6b0669) (w 0x258c2b7856b0f82 0x5cc05780b70aa2 0x52217ac7cb001a 0x26cc0d682f5000e))))))) (q (q (q (q (q (q (w 0x5263a487cb094e 0x172c3d5858f0b65 0x204171876b0f7a 0x2e0440080f31242) (w 0x14d437b41ad894e 0x1dac2db87bd13ea 0x3418f82250462 0x15442b7856b035a)) (q (w 0x5246288b8102ca 0x1d2452184a7085e 0x1db418a84308293 0x1d2407989630aa2) (w 0x35ac4218998835b 0x27d400681ad1366 0x1e943dc839b073a 0x47c0a484350776))) (q (q (w 0x1d40c488311486 0x129c0108a0700ca 0x865128a171002 0x1341d380bb12cd) (w 0x1f9c4ba8caf15ce 0x118c18586930a8a 0x1ef44fa876b0706 0x1f443a487550f82)) (q (w 0x1962b78634809b 0x15443b48591109d 0x3142f5899900ca 0x25d457383a70fd2) (w 0x1d541c184630a8a 0xc443b540658fa2 0xe3c2b183c51456 0x2944026806513ea)))) (q (q (q (w 0x281c3a48009000e 0x159c3b4404d9366 0x17d451d8e570a82 0x1f9c38f87e90bd6) (w 0x3dc4cc89f5002a 0x8e3a480ed0046 0x8c2e285eb0951 0x145c2b587688047)) (q (w 0x1284156802280eb 0x8e3a48075072a 0x28ec2a28101088d 0x27d42c2858f08c2) (w 0x1dac3de812f0b96 0xb8c4cc8a4313c2 0x6bc0a082030416 0x2e042f585510ae6))) (q (q (w 0x248447c85c5054a 0x1f443a480750eaa 0x3cc5288023140e 0x47c2b78942823f) (w 0x1d245128023009a 0x1365b883228047 0x196503806514a1 0xf1451582690ed5)) (q (w 0x1c1c785630f82 0x15bc2a8411f8012 0x17c49084310293 0x128403289b301e6) (w 0x17e08f89f5054a 0x10cc3cf87b10421 0x258c31285508313 0x6243d287b911f2))))) (q (q (q (q (w 0x26ca0c4c43700ea 0x1bda032c0f300ca 0x1f9c38f8caf0f3e 0x1ebc3d38bbd07fe) (w 0x5d40e580650c56 0x1c017801500ea 0x47c4fa818901e6 0x8c512805f086e)) (q (w 0x5c4026876c80cb 0xa401780650a96 0x289402f84370312 0x21d4651404d8046) (w 0x294407989b308c6 0x1ee466a85c880bf 0x1962a7810b0f4a 0x1d647c89210331))) (q (q (w 0x26642f580ff0085 0x1f4412287e90efa 0x27d42cc81990902 0x1ee40ca4043823e) (w 0x25a454b80430f4a 0x18c432c8a431012 0x1f44003806500ea 0x27d402f8a510fe2)) (q (w 0x1d1c3158a07023e 0x8c026850d0eaa 0x14342e44043944a 0x1ee43d287d11676) (w 0xe3c4fa805f140e 0x18ac50380430872 0x2894011804d0e8e 0x1fa2011ca510eaa)))) (q (q (q (w 0x2b9c3be8a87024a 0x15144b48975152e 0x2b3a021c7d108c2 0x1dac02189f504b6) (w 0x340e6831f13c2 0x2c52021cbad0eaa 0x1bb42e485cb0c16 0x32bc3f3404d8ed6)) (q (w 0x1014026876500bf 0x13646687c1078a 0x3142318875150d 0x2dc4d9804d13ea) (w 0x1d5402180af02d2 0x18ac50387d10a9e 0x120456b87490e8e 0x130a021cbad0b32))) (q (q (w 0x2dbc38f876504e2 0x2cc39f89cb0fce 0x272a026c00b015e 0x1df456380ff0e7e) (w 0x25a44ba8a9715ce 0x3a44f084610a8a 0x13400681cd063e 0x153c3aa89f50706)) (q (w 0x1d1c3158a070fa2 0x120456b81990e92 0x38f2026cbad0b32 0x266402680658f82) (w 0x10e5d68a510086 0x1362c786d70f75 0x78a03ac68d0dd1 0x2de0068173015e)))))) (q (q (q (q (q (w 0x28ac29b82f70ed5 0x2a1a085c3bf119a 0x26cc23180c512ca 0x5458385430cd2) (w 0x17f40548998823f 0x19444598a431066 0x1834343417394a2 0x47c4cc896d15b2)) (q (w 0x10e418a8173160e 0x15443b6880516e2 0x12942408a510b26 0x170a08fc4a1140e) (w 0x15bc0b9c56b0c76 0x154208fc593023e 0xab421a880502e6 0x2c2c980b7023e))) (q (q (w 0x2eb408589f50086 0x894331876a823f 0x5ce00a82e50462 0x11844d9831f13c1) (w 0xd3c4cc418988c6 0x3a42408a07152e 0x734219862b12d2 0x1ec451d81730a8a)) (q (w 0x1d542e18d4f0b8a 0x47c006818914a2 0x2eb408589f5144a 0x15ac2b7854b0046) (w 0x42c4fa80151676 0x2df20b9c023175a 0x1204503827910b2 0xb94426862b0466)))) (q (q (q (w 0x1db440286cb04b2 0x6240b985510ed2 0x42c4fa811f001a 0x10c5d68a510eaa) (w 0x732085ca250046 0x47e00582e5063e 0x2be00a80af1bc1 0x1f9c38f8d8b195d)) (q (w 0x10e421a8311054a 0x15ac08f800d015e 0x1da400a854b0ade 0x1f043de89f50ed6) (w 0x10c5d6810b0f3e 0x32ba085ca250046 0x136c05387e700a6 0x10e421a830b054a))) (q (q (w 0x15cc2b3856b015e 0x1dac3b480150ade 0x1e7c3e087bd13ea 0x5ce52789f4815f) (w 0x258c2e180e30bd6 0x6562c9856f0ad6 0x2a1c07f80bb1255 0x25d454b8ae70efa)) (q (w 0x2c7a0ccc54512d2 0x66423189b301c2 0x129426d80a313ea 0x281c17183110902) (w 0x201456e8439086a 0x2dc0ca85510eda 0x1d540068593015e 0x28e0218bad14a2))))) (q (q (q (q (w 0x15443b682e511c1 0x1712057c9630b8e 0x16442a8856f0ad6 0x26a465740af815e) (w 0xeb4503823507fe 0x2b9c05780bb150e 0x15142f5871f12ea 0x10c3aa87e90fce)) (q (w 0x28c0c4801514a2 0xbcc2da83c4815f 0x1b2c33140b78016 0x6563b6876b0ad6) (w 0x1d425182a30dad 0x20e440287bb109a 0x2eb43658275013a 0x32bc702407585ca))) (q (q (w 0x2dc1d9819500ea 0x27d41fc84050f8a 0x29440218bad015e 0x2894011810b0146) (w 0x1da42a5811e80eb 0x1d43cf87bd0ed6 0x2eb4021810b0146 0x845128a170046)) (q (w 0x10e1bc882c8047 0x1d61cd82e917bd 0x2762258189142d 0x65c00680e115e5) (w 0x11dc6d740a3863e 0x2be26489e116c6 0xa6c38b892507dd 0x100c14a852c816f)))) (q (q (q (w 0x10d40b28a688217 0x4441f6418989de 0x102c26f8a69032b 0x148c2f185e4832f) (w 0x6b639282b68333 0xb4a0f1c2b509ed 0x2b240278153129e 0x3fc13c84af1782)) (q (w 0x542408ac507a6 0xa9421a42118816 0x91619d82fa8463 0xe92151c01514f1) (w 0x54a156c3850892 0x164c1e342e9809e 0x176217ac2950eb6 0x1fec66688ef171e))) (q (q (w 0x1804193430b8f96 0xc8e301885a8623 0xcd61fe838d12b1 0x131219cc51f0931) (w 0x1bf21a2c54901c6 0x29ea1a8c82b0ffa 0x118c0ed43a98896 0xc240b2854283b7)) (q (w 0xb521d5c94916e2 0x8d430943b3812a 0xf1e2058c36877f 0xf86230875d0cf9) (w 0x1722214ccfb0a21 0x1484006858f01ba 0x3134313825504ce 0x1502215c50b0f7a)))))))) (q (q (q (q (q (q (w 0xd9a216c5690aca 0x11843ae824b0e42 0x1b3402a8758885f 0x18c42dd85c8886b) (w 0x142c3078e570b1e 0x30340a544478f7a 0x2ddc39f8ac9056a 0x18aa23cc38d07fa)) (q (w 0x13c16a4499921a 0xd76366835c8947 0x2a2252c60f0989 0x8344d340a988ce) (w 0xcde1c58336898b 0x2daa269c7c110e5 0xa3c29644db8e62 0x94c20283c289c3))) (q (q (w 0xa6c67745118722 0xfe41e1429b8db6 0x192c3f14525871a 0x14d65518a8508ca) (w 0x32416c823d0441 0x1e644a384ff12ea 0x14d46868beb101e 0x1d7422787f70c96)) (q (w 0x1b1c5a940c98d86 0xe341fd83c28443 0xb660128044847b 0xcae17387650655) (w 0x13fe3f481270fcd 0x2aca29ac3991c4d 0x235c40688c50b4e 0x15e4000809312ea)))) (q (q (q (w 0x43430d40938fee 0x25c44581a88a6f 0x2ffc5808004812f 0x8ac2128969152e) (w 0x112c3fb80151672 0x1c842ec4005870a 0x7263fb87e70392 0x150e36b851f1aa1)) (q (w 0xae17b84730055 0x1f441c584510391 0xa4409d8b768393 0x24c3f4413b9592) (w 0x24e22b8015097e 0xf322a4c40716a9 0x3e208bc117120e 0x229a004c00b0012))) (q (q (w 0x14fa2b5c50b0c1e 0x1d0c3af45718bd6 0x2b0a2b9c69f0e5a 0x147c350457988be) (w 0x182c52145998dae 0x82e1058a428b5f 0x290a2d9c60d1485 0x82452145b58d56)) (q (w 0x8161028a428413 0x290a2dbc6591485 0x196c521457b8af6 0x172e32b8a428b7f) (w 0x290a2ecc6771485 0x19ec52145e98cea 0x183633c8a428c17 0x290a2c0c5811485))))) (q (q (q (q (w 0x1abc521457f8afe 0x18963568a428c23 0x290a302c6051485 0x17fc52146078c0e) (w 0x18d63288a428bff 0x290a31bc6b11485 0x7fc52146518ca6 0x7f60fe8a4283ff)) (q (w 0x290a0fcc1f91485 0x83c52142138426 0x194e35f8a42841f 0x290a32bc6b51485) (w 0x1adc52146598d72 0x198e35e8a428cb7 0x160a333c68b0d05 0x1a2c32f45838d16))) (q (q (w 0x19c634588328cbf 0x6a33ac60f1889 0x114c0dd401b80fa 0x2fe1ff80be8377) (w 0xcfa316c4010c59 0x834021433f8fa2 0xce630483388087 0xaa262c40b0989)) (q (w 0x116c64a402b87f2 0x10ae307842a88b7 0x57209dc40b0275 0x1fec0de415d88c6) (w 0x51e3fd8146837b 0x179a2b6c7f70ad9 0x192432945e78482 0x29432b467796ae)))) (q (q (q (w 0x147c3f946798cb2 0x1b0468e86428cf7 0xd162d783448d07 0x10a2343c649029d) (w 0x10a62c7849f1a3a 0x2044a285810a7d 0x412345c6090c1a 0x182c415468d84ca)) (q (w 0x29a402982ca8d27 0xa345c48db3056a 0x1a561fd838d04a6 0x1a7e2c082130cc5) (w 0x1a96524849b0019 0x10146d08a4100ee 0x1f6c0ef828d071a 0x2c7438f87211476))) (q (q (w 0xd442ef4077940e 0xde453483710d02 0x1c7c39086a486a3 0x26643f58a150436) (w 0x1f6c0ef828d0b16 0x281c4d98a17071a 0x11d423384050f8e 0x1de03b85870bee)) (q (w 0x2f4410dc6990fc9 0x281c2fb87c7071a 0x1de50384ad00ee 0xf5a2efc2651b15) (w 0x40456a85dd0e0a 0x2a5c3e585fb0b0e 0x160429c43d795f6 0x1a060bc80f88bbb)))))) (q (q (q (q (q (w 0x1faa352c07f18f9 0xa543c146ab8f8a 0x141e2838dc88d5b 0x2e003800b04e1) (w 0x19ea111c2230541 0x9c633486d70b1e 0xa861c686c70f75 0x1faa33dc4751959)) (q (w 0x25e2357c7250ef6 0x28ea358c5910c6a 0x1c7c02bc0570a3e 0xa9c6af8a511c0a) (w 0x38542fa85eb0246 0x12a625485fb1462 0x216c6c080db12c1 0xe341fe8b67022a))) (q (q (w 0x101c0a746b5978e 0xad45d746b781de 0x19240a9882500a2 0x1ad235cc1150802) (w 0x1f244fb8a3d0c0e 0x4545b646b5802a 0x28f4107838d07fa 0x543e486b513ee)) (q (w 0xa7434546b58f86 0x454679851f0636 0x331450d468b96ae 0x20140b680968d77) (w 0x157439b8762812f 0x1ab636386ac8d7b 0x1afe23186450849 0x2a244b78b3d0dc9)))) (q (q (q (w 0x1b9654788cf14fa 0x1bb63ec85d91051 0x1c16235820b09e9 0x20238bcba70b59) (w 0x30fa396c1ff0426 0x11745dd47378f8a 0x1b5c28f86208e7f 0x152c2a787688c43)) (q (w 0x1d262ec85e08a97 0x1d8a3acc4511ab5 0x2e8c39d855d0e42 0x2a8c2108759101a) (w 0x1fdc47788f117fe 0x1992390c4830716 0x7fc534473b8ad2 0x1d6620284f109e6))) (q (q (w 0x2f04534821309f1 0x106c11b42138962 0x1e7c401843713de 0x13cc5348a9d0386) (w 0x8de202838f09e2 0x2e5a3b4c44f14f5 0x1f1c59f477b871a 0x2d142eb800c8f07)) (q (w 0x175e2038b430f7e 0x1a4e37e869314d1 0x19ce339810d0f51 0x1a3206ac0c301a9) (w 0x11e2346c7bf0812 0x2db223cc0db021a 0x6e30e81150036 0x300213bc63f04ed))))) (q (q (q (q (w 0x19ec20d8a6d19be 0x8c230ec475080a 0x19ee534837902ca 0x3237ec63112f1) (w 0x233420d8a6d050a 0x309220dc7c1050b 0x370a3ccc4830716 0x1ea63f082b515ea)) (q (w 0xd2c3b9841f1b45 0xbd43c08db30b26 0xa543ad86ad0da6 0x1cc45a642f58d8e) (w 0x2b7471d891c8d5b 0x5440e475b8942 0x1f4600a8c168f87 0xd9a3efcd1d0d51))) (q (q (w 0x2b240aa47e38496 0x26c04a853a8fe7 0xffc14a8220812b 0x8863ae87e28137) (w 0x1f8e02a860f02a9 0x136a369c6d31395 0xa40d5426784ce 0xdc456440298352)) (q (w 0x20962038e3889b7 0x26cc4f083ab142d 0x20b65ab8ab48757 0x8ec1af884103b9) (w 0x13342678e6b019e 0x33e22983a7074a 0x1fe438183411965 0x2df440c819103d2)))) (w 0x29f454b8b0111e6 0xe9c08185d51192 0x123c3e58a4f158a 0xc8c4530706))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1396171963940429879),(2,4685887358327228637228),(4,810737553594581141),(5,810742502202318995),(7,1396185707433091094),(8,11400502215452029059092),(10,974901),(13,5152341170813404725139894063661174),(16,140203637866554),(17,1067470222292156474),(18,1148535015250239645),(20,8117414157133615939717),(21,7859182270745813557288),(28,3449173),(29,4501442450983446085652),(30,5704785945),(31,1531271707766267929),(32,1711414592812843053),(33,7674714822310257369228),(34,9408659227293394673689),(35,9408870920116321329254),(36,815246651652546713),(38,75566866754954021261688934),(43,574473397201542184005779898454),(45,131403183644839),(46,9408695262688423780515),(47,15302197366),(50,7859182273494592667801),(55,4847971316540075373877342617354343),(56,6494033124647932264501),(58,8338770590665645785251),(59,631407757384822865707475312694),(60,222654191878160),(67,1607818055877279780),(68,17046347801),(69,55531847458857),(72,53330676260889),(73,459402900079566901),(74,1044943978355630221),(75,66499000599488435621961876),(77,869297544702009446),(78,10939244597),(81,39216688533188615961342021252003635332),(84,77378373740823016604303513),(87,77380661164109753547464748),(91,519992335122039003631696772935862404956262),(92,3732416506929425325266455986593936),(94,4624845003556936266237876657873032),(95,9445602263833748250784),(97,1387155418501259283),(100,17282053283483569909693725372194201620),(101,42374132442590650273090883088098410644),(103,435612606883911225390199538322444927565842),(106,14648101949943885242413),(107,25388696716618210033680388),(111,217903743264660562530653118484),(120,1787984580960362514),(125,38386789370037540810686524),(126,121501739647029),(130,9002839869818506780819),(132,16845856894),(133,824251651548455014),(139,604185772123488611497330188437),(140,6778429481),(141,8117522257818525302825),(142,534847829968333896031388483717),(143,75565907353110007013286051),(147,940931155359912431850736803895),(148,864790091280154665),(150,693278159549389463959103520788),(151,8449455562006669271173),(152,89464348029142593159110664),(155,7969952807180618244249),(157,58337423097463289532391577),(158,8006756223334684565657),(160,106114550341789),(161,1148548761762881719),(163,945881095376874730880709836847),(164,130307833176282),(168,1031419432960991365),(174,391859900382593053),(175,11364032118995359801380),(176,94905362591999278646181930),(177,8523522113),(179,125908511531101),(181,92363339210797),(183,959369535638675603),(185,1474648),(189,77075773269958246540673171),(191,77075773301490041740353689),(192,70124449807177977076711526),(194,77075920906967278381351015),(196,41542289843806167142513228252823421085),(198,9003042532902391062676),(199,9445602263284059545757),(200,2576126013368546974773916104630292),(201,141304358510688),(202,7010591510957521100953),(203,77680605177708426292412569),(204,40878548093526022308928768186449977494),(205,9002835366219214913669),(206,125356406538277),(209,6267839036996521508602156312617013),(210,6980034585),(214,56630687997993),(216,792376530320781445275872280607),(218,17248551009),(219,8412539553111730233449),(221,11363649248705267540013),(222,945881095376874730880709836831),(223,122606016749714),(224,7010605022307299934310),(228,38387121280809983768068125),(230,619035913036677177452637946002),(235,6912909337),(237,1711427237733376029),(238,1783461189653897245),(239,9076667383459068944550),(241,77378373727311667630702736),(246,130307833176236),(247,115457101777665498546683927),(248,100067035119783),(249,29015916919841163728584720),(250,95668317429913),(252,88521357631584),(254,88521357598816),(255,106113677910112),(258,88521223381088),(260,88521223315552),(261,106113677893728),(263,88520954880096),(264,3456962625858005718522138466521903311276621844),(265,633902376256418636705396236384),(266,9076653869361651818659),(267,74357940975877835846017202),(269,125352245256280),(272,468429890610700333),(273,783718705347731559),(276,15384998937023700500500),(277,50581494734868),(279,64878166155351),(280,75564985015906321535549584),(283,77378373754336014912364713),(284,14648101936199520034845),(286,9002835366219215044756),(287,11363464595622852796441),(290,742783066366712582817779580940),(292,7859155248048000802918),(294,64381683229127014574358661),(295,30224768984008544149979140),(299,99516876611628),(307,1099004218327769221),(312,118211795009631),(314,130307497607341),(315,14020011938111033810973),(317,16624242828372074685399044),(318,208914390417453),(322,9002970478057333629097),(323,5838921753),(324,30829600855720030204313616),(327,92919941062758),(329,96218610196582),(330,100616656707686),(331,968391030155321497),(332,96218475946086),(333,9408708772937415811174),(334,100617059360870),(336,75566866754951270469378150),(337,6913040437),(338,106115691405456),(340,40545835404292920537708376914171543612),(342,1387141124380196893),(344,217895582830901704302031716372),(346,106115691372688),(347,6980034645),(352,1441187618577834029),(354,51511966255614090670908775577913057330),(364,631413802013934485940141039641),(365,5704687641),(366,216061149134924),(372,65288783422205408773849233),(374,75566534564927061634728111),(375,71333560112250490903896128),(376,119311307055190),(377,9002857884217620324500),(378,619039238505040842665890226278),(380,4501491978483175751712),(382,75564874330933331781591194),(383,7919640661),(386,119303790059561),(389,2576116103198956234426017040801817),(390,75564874330933331513090202),(391,549485887340560413),(392,968391031967105126),(395,70124191570778093102628966),(397,999917878962077846),(399,102815948365981),(401,64987621946024667106189460),(402,574459795051730762488013561893),(403,972895731106103398),(405,71032841357924768882655372),(406,572012681570435117),(410,9003042532902390931589),(411,15237542083521692524599),(412,1108003716101988454),(414,8449599696438547423365),(415,1720444884026351671),(417,572010484829167676),(418,1031441424803741792),(420,77378373745326614822183049),(423,11437373172956055117849),(424,633902377068084384246913114215),(427,14362026009),(430,63475221158155242691154853403953119334),(432,9408947483511224983702),(434,619044377583638984890678395045),(435,3984965149811873849380),(436,1807988108998335512592),(437,14905257468874591666192),(438,56826413392396192471875724),(465,9408708773487305965718),(468,208914457518133),(469,8117436684470956949532),(472,11363649248705133256724),(473,70124486732194071404748941),(474,9076766462650938220691),(476,1062977070777671843),(477,1148524020402397338),(478,846777897163456660),(479,1031441423998853157),(483,8560158541697680457881),(485,968389380887748710),(486,9003069581441411424420),(487,8560262145929385263206),(488,8707705475438841536675),(491,1022575348487643492341189591065),(492,869294244891959449),(493,11437553315291882373142),(494,1062975421309165686),(495,1062975421309165621),(496,463926290647785517),(502,855785096552431766),(505,14362771575),(506,74356059173768196061970585),(507,26296424243129542303260697),(519,128657491927237),(521,70126147105793891342983314),(524,49852094148566569341403767552728121356),(525,959370087072440489),(526,869294245496037524),(527,125905424130194),(530,4685887358876850208804),(532,631423172960117609368279990374),(533,1031441423998853223),(534,1044956624082018440),(535,56631627259949),(536,66196547783655892404306060),(538,869295344739098726),(539,855787295844155546),(544,103368729025234195102474310),(547,574473397164648687605849169956),(550,14362263637),(556,1112510068736827588),(557,11806353092075116109849),(572,7121267470700840689811),(578,16040419431),(579,9408807857626910466201),(584,5071211524843159262822410688315495),(585,100059920719931),(586,11437512782895236112425),(588,2787855879376569313127886621578295571555516562),(589,70126147015730145602445445),(590,122608030015634),(591,9408938485107660308582),(593,70124486732194071404814481),(594,8449568151995675738214),(596,17045987353),(601,1062975417483559045),(602,56826413320329801267052684),(607,852021),(609,1044961021926867097),(610,7969862727489610219665),(611,114851273619632348413141022),(613,1071984269831364710),(617,66498890031612334982897812),(620,1783634365352738861),(621,869292046204280985),(624,6789163017633034084454),(628,71938096822548198619160678),(639,114859760175777705743573047),(641,6510010393),(643,9003074083391570288809),(644,7969961826473695289446),(647,105565330931776),(648,9002880402215488741524),(649,71334482607099954548801669),(650,9003074083387744747622),(652,14227611673),(654,19797819463),(655,14430036070),(656,14362927207),(658,9002880403315805683860),(659,2576116112569016784658531703029780),(662,6789163018732612821094),(663,1711425039515525149),(666,9076626847212990832787),(667,9408681751889541537939),(673,65289927304997658049028198),(674,208915732987964),(675,842268249416818790),(676,7121289988699245977733),(677,15906668763),(678,1466487),(682,12214509593),(683,631420149095897933973510439066),(685,140203772993638),(687,66498779238551853317988485),(688,128452353245149422426816524),(689,117110136389781),(693,1031449123533037700),(694,3984775976087468785690),(696,1044949476047913049),(697,5152341179579888011969005855735910),(699,4381530368342878068671140659871889),(700,11363649242107862163485),(701,14027432032),(703,114912723607648),(704,14026940512),(705,114912656490593),(708,6509994009),(709,3247009808025143975961),(710,7896035226495378194534),(716,1044959372793659494),(717,1053954475541373083),(719,66498963701488990584733843),(721,166077403361106128383645356489609153118229),(724,5838905369),(726,38387158363452064718577709),(727,14564368480),(729,119311307055200),(730,141302077005920),(731,121510330343520),(733,315820090035538133399380426633805453238308),(734,66801010733993954571919496),(735,121509793472608),(736,9003002018100078125204),(738,990910679573102740),(741,121510330736736),(742,1148520721598955670),(745,1603340847884836900),(747,1031430430157873305),(748,140202699579488),(750,7969885260330617077856),(751,70126147015730146407948433),(753,1062977070777917636),(755,31435797966647402495844393),(756,140202699612256),(758,8375812720143709257879),(764,169328750534692),(767,119311441764448),(770,14564384864),(771,119311441272928),(773,140202699120736),(774,122609976205408),(776,121510061940832),(777,1031441423998943385),(778,77378373745328265700417696),(780,12282388612),(781,1148520721666203798),(782,1098984424098570397),(784,995415928669397094),(785,8560158541697680441497),(786,141302076940384),(787,1031441425945141401),(789,9224241334949502181546),(790,968380035039043737),(791,9002857885867424686233),(793,73752592536779440233062532),(794,121510733455456),(795,141302076547168),(797,1777717),(800,1031427131354554541),(801,1062977070778040533),(803,122608030015637),(804,106113677860960),(807,5839167541),(808,121510732996704),(809,9445723876418527690848),(811,9445732885817342951520),(812,9445732885817342558304),(813,8191345279406278180960),(815,995415378645057633),(816,220455168622608),(817,9445732883617782431840),(819,1004422578033639521),(821,5192774760820905012537307820195992),(822,1031443076219551892),(824,17249058913),(825,8449433037409784758374),(826,120960574496901),(827,9445723872019474489440),(828,9445732885817342435424),(829,619028357250304586020765900957),(830,32644797613770723289374765),(831,124826092160020613624643626),(832,6641512495602214141981),(833,129757741752422),(834,1753185),(835,65289115531148881464295520),(837,70126147114808786574688352),(838,1031423831812808851),(839,454914143456477229),(840,15772442726),(841,5192928278684144918920200811503712),(842,9076667379610643931299),(843,6510272567),(844,15301681255),(845,139654017663079),(846,7748447510422857840865195613667430),(847,9445732883616775676000),(848,9076843043636752203878),(849,14563475559),(850,97318323159199),(851,14056833363716612849684),(852,9076870068534930358374),(853,8523677784),(854,1031448573777354916),(855,139644889661481),(856,1031444725688344672),(857,131407344418919),(858,9371770232297357238368),(859,65289853441459620326613142),(860,7969961819877565210720),(861,116561118486612),(862,4095668131704727093292),(863,4685909873026494922781),(864,15638241382),(866,13134568228071808999492),(867,16577388646),(870,15637749862),(871,15235047526),(873,128108473401384),(875,16577650790),(877,17114783846),(879,131407277514854),(880,140203773485158),(882,32644723678175640747941924),(883,107598382910851808959569961),(884,125908376911974),(885,968381683366830182),(886,9445881521097653338208),(890,1062977070777794724),(892,77078245471463234409357414),(893,9408884436961980653670),(894,1031443076219551837),(896,1387144423317872676),(898,77378373754335464418156640),(902,1044956624082018502),(903,76775792588079447238049894),(904,1148547113166618726),(905,1148547663123529830),(906,5172633486053544296781800698724454),(907,4685927891273899237421),(908,1099008066820087910),(909,7121267469050499432550),(910,1148547110884655206),(912,6510923384832988621041696088883229),(913,8781541991879537967206),(917,8449577159745693040742),(918,106114550341728),(919,40878466949022954550415721220490584117),(921,396363500479750173),(922,9445881521096176820326),(923,210015244501054),(925,995415378645000348),(927,1441187619047448601),(928,9076829517442761146470),(932,77078097771412606093410400),(933,968380035039043686),(934,633902377326325287181832536233),(935,999917878961684582),(936,7010586996361904955494),(940,77378373754336014509613152),(941,41542289838854104643231835454518378653),(943,9003074085041038983270),(945,4021867644610805334060),(948,208914457518125),(949,15906668716),(951,7859263336088862007444),(953,97318390276254),(954,9076667381809801404573),(955,7121267459704650645606),(956,7010586999660439847014),(957,9408668240540769443993),(958,1396149973036736534),(959,9408902456309097799782),(960,8449437548707738624102),(961,1908839),(963,828762947690086502),(967,117108861247637),(968,968391030155190374),(970,8744815141316914987162),(971,609136625364764877852272533606),(972,26296534923596183718068249),(973,302086991478316143573624832025),(980,64986884076261718724255888),(993,57180309331993),(998,7010591510958326489190),(999,7010587006259187490918),(1000,1396146124611698710),(1001,13208332683067693391913),(1003,6752323580378127450214),(1006,8781695136259584483430),(1007,9076870068535131684966),(1009,7859141730651176378516),(1017,65289115531160426537713800),(1027,15301787751),(1034,11437553318590417379350),(1037,15301664821),(1038,64878166056985),(1040,636378257183647716534449004697),(1041,77078282238853341443973270),(1042,58337681405930114869600409),(1045,1153061708313116862),(1046,6789163015433339699296),(1050,6510256181),(1055,1044952224827121797),(1056,218255339962372),(1057,1098995421160874117),(1059,217706389553168),(1063,8449581680390569140357),(1065,3481897),(1066,9003074086690306425001),(1069,65289927187904619238072468),(1078,93998336303003415255498774),(1079,7822230225905956069522),(1080,3416379),(1083,3252503),(1085,9003002020299303198868),(1087,2393542227302386202213211216969736),(1091,8449478081654275063981),(1094,1531274456680013844),(1095,3501383072076922298810711849723603158101622802),(1097,824254399589310608),(1100,3547421),(1101,74356059205296692592320662),(1102,3547437),(1103,3547433),(1104,604183958144391325998468341908),(1108,11363577191111229612061),(1110,7969817691493806317718),(1111,71334187369105191335133341),(1112,3252585),(1113,1040472),(1116,3350827),(1117,7919640663),(1118,140200551866512),(1119,8560320698775009304709),(1121,11806208974138261184544),(1122,3416373),(1126,959370087072440467),(1130,1031423831812915353),(1132,3449143),(1135,8560158545546373832840),(1147,3547457),(1148,990909029164671124),(1150,3252549),(1152,1130522268021588116),(1154,12819243169),(1157,103915995889692),(1159,224307486343244),(1160,1783634366896242717),(1167,1878051626175340564),(1168,66498041368780108037496965),(1178,8707894651364685938852),(1186,95668116070537),(1195,65289853400915678338359429),(1198,6778445865),(1201,9003078578194030895252),(1211,208915732856892),(1212,1031445275444158674),(1215,9002826357370692771973),(1220,729669461565677714),(1226,208913316880444),(1227,9002857885867424645277),(1239,25691703047370651400871958),(1244,7969754636150751019156),(1267,1441205211435089949),(1273,15975740591099454292000),(1290,9408663734191557648528),(1301,125906229436562),(1303,99516071190556),(1319,720949),(1322,6980116567),(1323,8449478083303542390937),(1327,1148520721598988442),(1328,73752924596187718491054169),(1330,117657945514073),(1331,9445602264932320223377),(1332,106114751733918),(1333,94019318333572),(1334,99517145063570),(1338,17114816716),(1339,15637332056),(1340,7919689829),(1342,3449141),(1343,129207449059484),(1347,1387141674270367764),(1348,3481957),(1349,995382389537726610),(1350,8449581680389763965064),(1351,1387141674270367780),(1353,1026915284316102803),(1354,64878166155349),(1355,3383607),(1357,3383655),(1359,75566940623001157109244051),(1360,852071),(1361,3416445),(1369,169328750534676),(1370,7969822195093433688212),(1372,3121461),(1374,12544673261168609632338),(1375,14563590248),(1378,2287666511357753344020),(1380,106114550341785),(1381,208922041221180),(1382,8670816494189718904986),(1384,1531271707766267924),(1388,9003002018649833939091),(1391,36876591371250931803324466),(1392,6980042807),(1394,9076798002144061595846),(1395,3547445),(1398,9076798002144061595798),(1399,100617327755396),(1400,58035339221018021035573392),(1401,8117409660681015500948),(1403,100065961246871),(1404,9408839395470833500310),(1405,3383639),(1408,3383679),(1410,73752592536779443454517410),(1413,9002880406064584663187),(1414,36875816589985437895327776),(1415,3984911086825136062496),(1419,3911115109377417396240),(1423,463042169349179571497212215443),(1424,9076798002144061104275),(1425,3219755),(1426,11400619292548458135574),(1427,12544222866020157857812),(1429,8412526010422581198900),(1430,9076626847213192241302),(1433,3449189),(1435,3481901),(1436,208913383776309),(1437,1777782),(1439,1908854),(1440,1603338098971279396),(1441,1031427681110368419),(1444,7859141721854412218504),(1446,1044961022799683748),(1448,64685353525544476593324072),(1450,6936804533563640979589),(1451,14563876960),(1452,15301787689),(1453,6789122479188201242720),(1454,7121285486199130292377),(1455,549485887474802717),(1457,97318120980524),(1459,7932928714643804045465),(1460,11363464597821876183081),(1461,9003056068993060470917),(1462,74355727132375418508853392),(1463,15301681193),(1464,106114751766686),(1465,3514649),(1467,869295345141883030),(1469,71334187369106840803901597),(1470,1396149973036736550),(1471,11437553318590417379366),(1473,11437733509858740068402),(1474,73752444949306705825702020),(1475,64878099079256),(1476,9076653869361651851427),(1477,9003056068993060806820),(1480,1711437684167639085),(1482,7932955738440927092889),(1484,720983),(1489,852023),(1490,11363464595622852927529),(1491,843877),(1492,2398355981899552628777),(1493,5704704025),(1494,12550824068),(1495,7932955736791659724953),(1496,40545835399340253686202144842828259388),(1498,8707894651364685750405),(1500,57430765657765662059315344),(1502,9076667381809868628118),(1503,8560118009301034098824),(1504,140200686117008),(1505,5839167543),(1506,720951),(1508,117108257234972),(1509,11806208975238712238105),(1510,1376359),(1512,8449478083853298319529),(1520,7859159753297432559769),(1523,11437373172956055093273),(1524,14362026069),(1525,302090013977359655127617077268),(1526,1387138925357015076),(1528,1042378157802076468892043608100),(1530,1130524467246309524),(1534,729669461565677700),(1535,3383611),(1536,7121271974300132548756),(1537,9002984002600916377748),(1538,69218973125745250625945748),(1539,6980165720),(1540,9002853380617993003156),(1541,302085178126493719476518027284),(1548,1387144423317872660),(1549,217895582757101217208311382024),(1555,712729),(1556,7919640601),(1558,8154420250116200046739),(1559,75869098223371226418159803),(1560,208913719320605),(1564,108312969625746),(1568,8560118009301034123409),(1571,117659959255191),(1572,414379548256673812),(1573,6510256183),(1575,11363577188362450542621),(1580,414379547786846249),(1584,15301713965),(1585,959369537316626589),(1586,32644834507276463230066724),(1588,73752592536779443454361757),(1590,12214607957),(1591,1711437684637442101),(1593,102265050865717),(1594,64877964754985),(1595,55531243233321),(1596,77378373745322217379700889),(1597,712789),(1599,9076820523440800456902),(1603,14362787959),(1607,8560081976655522889765),(1612,11806208975237772812317),(1616,8191327264457341984921),(1617,1387190602873364533),(1619,45036988200578471823032380),(1620,633902378211913121206568935593),(1623,15302197353),(1624,9002857885867424719011),(1627,1031443076219314345),(1628,968378385771700377),(1634,14228119617),(1637,77378373745326616365867168),(1642,1777791),(1645,9002880406064719110292),(1647,99516675235989),(1653,100067638698036),(1654,14094316844858177667134),(1656,1148524020133961894),(1657,125908511146086),(1662,125905222287446),(1669,6980116505),(1671,208912914014237),(1676,4685959416470888136740),(1678,15369789542),(1680,9261373532570816012486),(1681,77378373727307819138678941),(1684,8560320693277451124884),(1685,64878166073369),(1687,9076622342513851834518),(1689,1387141124380139545),(1692,9002853382267797348521),(1694,1031441425877975186),(1695,9224227824150619857043),(1696,8449478083853298245780),(1697,9003002018649834152084),(1703,9003002018649968648388),(1706,1441187619047604269),(1707,4685959419220137009184),(1708,11806353092076122742801),(1709,208913316675613),(1710,6937351642939786918200585111257110),(1711,843817),(1714,65288746528717261757423752),(1717,53329870954521),(1719,7859141738347287961736),(1723,64382863906313925882445964),(1724,8560118005452542083217),(1725,11400502217102437351444),(1728,7969822190145161576581),(1731,990909029164490905),(1733,8560158546095726952593),(1736,8560320691625230835845),(1738,9002880403315805626516),(1739,1711437684167680045),(1744,9408668240540568248489),(1745,574462213456943489783199744164),(1750,302090013829781198936836644889),(1753,9076626847213796245663),(1755,9003056068993060470853),(1759,74355837817346210313658534),(1774,794711),(1775,57180443566105),(1778,1058449279075770522),(1780,852055),(1782,6778716201),(1787,1396185707433091110),(1789,9002984002601855721605),(1790,11806208975238309716009),(1792,9002880403315805626521),(1794,1040488),(1797,138004749836462),(1800,15301271593),(1801,15302311977),(1804,100616522457129),(1808,11806353092076055748637),(1809,9002857885317668741268),(1810,11363487112520941248532),(1812,531481387657338965),(1813,6912663593),(1814,9002835366218879410324),(1818,117112149655684),(1819,208922041376828),(1823,1044949476047913029),(1824,11806208974139200823344),(1825,11806208970289970487328),(1827,1031445275444158612),(1829,9003002018649834406021),(1833,465521675725584822268471689356),(1835,125908847091925),(1841,963875880353669184),(1843,55616823449457563089682520),(1844,6641530511650326749316),(1848,15301541929),(1850,55531847098393),(1852,8560320691627646886052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2391714 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c07f81d91371 0x29f454b88f30efa 0x114c14389991192 0x7a61c18ba91396) (w 0x6ec1d283bf1491 0x28c42d981e90377 0x1a5c0c880bb01a6 0x114c25f82871332)) (q (w 0x123c1c18ba91396 0x114c1c181ba8323 0x6ec07481e88377 0x1fa42f585ef1462) (w 0x2ea44e581911366 0xa1c4cc83830f96 0x7bc4594191891e 0x2a5c3e5848f102a))) (q (q (w 0xda20f4c8c91602 0x13342678333011a 0x2a5c3be8b7d0206 0x7be53e88f31192) (w 0x13a211dc42b0d31 0x2043b9855b05c6 0xc321a0c20f03fa 0x2eb2186c25f175a)) (q (w 0xd7e3d287b91086 0x3b41dfc04b0299 0x1e3c11d85468857 0x114e0a9814d081a) (w 0x1c942b586db0d51 0x272c65783470696 0x114c028805506fe 0x76417e8c470856)))) (q (q (q (w 0xd6c26684d50902 0xd7c400871f0992 0xdfe13a86f085fb 0x1ef4358850b0ad6) (w 0x1c7c0258055195e 0x1ac45a481748857 0xd02206ccaf081a 0x7f445e840d0476)) (q (w 0x311c2298205041e 0xb14167440d8856 0x12043c7830d0682 0xa9c11d81ef0a8e) (w 0x2004215871f0706 0x285c206845705fa 0x23cc4648a97024e 0x7a45288a7d12de))) (q (q (w 0x17bc51885f51332 0x1f2c3f387e90bd6 0xe844f085cf1bba 0xdfa0f4c3c90992) (w 0x1ef4358850b1a3a 0x1c7c4e58caf0e4a 0x17bc51881e903df 0x1f2c3f487e70bd6)) (q (w 0xf3a0f4cddd13c2 0xbf638f86990c0a 0xaac19981b306d1 0x2df426684cf0106) (w 0x1bb424088bd0efa 0x49c4068a170fde 0x23cc4648a9708ae 0x1fa43f38a7d12de))))) (q (q (q (q (w 0x7a451d8a510f96 0x68408b41b38c62 0x53433285510d32 0x266402a842d0a3e) (w 0x1e8c2c78a31007a 0x17ac57c83610636 0x2a2a08bc7d90e3e 0x10ec23880b30396)) (q (w 0x12142598bad0866 0x1542155ccfd04c2 0xc36310851f0e1a 0x20bc15586990dc2) (w 0x1f441ea82790902 0xe0c3e5811701fe 0x28ec3ec871f0bd6 0x18842a98550822f))) (q (q (w 0x1c94393877f0ec6 0x1ce43fa81171396 0x203450b87550fde 0x18dc22b81271022) (w 0x2a5c4f086310366 0x29f44b788f31192 0x1f2c3f485eb0fce 0x7a451d8a510bb2)) (q (w 0x9e407f87d0822f 0x33f4155c74f0367 0xcce51d872516de 0x76a155c2ab0b31) (w 0x54425989b30eaa 0x1564008434184c2 0x76c06987390ec6 0xc7c4d98b5f0c96)))) (q (q (q (w 0x26645908341001a 0x395c518803d132a 0x272c51d89e10daa 0x115c0f485eb0666) (w 0x232454b8127142e 0x23cc3e587e90fce 0xaaa093ca7d12de 0x1c7c34c851f18fe)) (q (w 0x1f642ec8117024e 0x28ec4648a9714a2 0x1fa42f587e703d2 0x1b5c3ef41178f96) (w 0x9e438f87710e06 0x49c3f88816824f 0x2dfc07f827905fa 0x2a5c08b848f102a))) (q (q (w 0x7a451d88c91602 0x172208bc7cb0fce 0x130c28582590f1e 0x1dcc18b41278f7a) (w 0x15441f8113001a 0x1b5c28f83270672 0x163c0938699195e 0xbfc2fe8a311332)) (q (w 0x1f9c2f5871f022e 0x1f2c0f48a3b0fd2 0xa3c2cc411793c2 0x331452841e98d9e) (w 0xbf651885f70bb2 0xc36348830d0bd9 0x342fe810f1331 0x14f429f850d0b02)))))) (q (q (q (q (q (w 0x132c1aa808100a6 0x74c17e830d0b32 0x147c36b83270bc2 0x1c7c34c8caf03d2) (w 0x43e3708a5080a7 0x132c2848551198a 0x16542c78597001a 0x2f120e9c1e90f6a)) (q (w 0x1a6465781d300a6 0x14644cc41d38e3e 0x74e0e986090c02 0xf44cc8ddd16ad) (w 0xbf60e98a3b1462 0x28ec17e8ddd0b5d 0x115465142fd83a6 0x14346fd85c91366))) (q (q (w 0xc5e3d287b9175a 0x167a11fc455047d 0xd060068c2d012e 0xe9405d8235049a) (w 0x115c2388383150e 0xc5c11f89b3049b 0x45c4f0803d1462 0x93618b824c86c3)) (q (w 0x12e425d8201163d 0x11c406c8d3f117a 0x7d40a6437f9002 0x19c25a836d0242) (w 0xdfc006825f01ca 0x11c41268cc514a2 0x9364cc80550792 0x311c09081d10875)))) (q (q (q (w 0x18442a8845305ce 0x240403085830c6a 0x143421680350a82 0x1e38f80070cea) (w 0x18646b8aa31221 0x2df4081848b108d 0x20404180610fa2 0x1dcc16782790526)) (q (w 0xc5c003800d02de 0x30411a86dd01e2 0x2a1c1d28a310176 0x9344d984551152) (w 0x151c1b0899900aa 0xe0c1d084c90792 0x1c7c524811713c2 0x74c51d8caf0d32))) (q (q (w 0x24c50b400785fa 0x1f2c3f38699000e 0x8fc3098998800f 0x26cc0038235022e) (w 0x3066af86e880c3 0x1c06080611395 0x30b404b4061846a 0x39e42098551073a)) (q (w 0x11c418f87bd079a 0x278400387cb167e 0x2dec0508af0812f 0x15443b38513115e) (w 0x19c01a84310656 0xd0201ac4710a2e 0x11c404b8035175a 0x27842648061063e))))) (q (q (q (q (w 0xd611a80bb000e 0x34a44cc8c290b5d 0x3044e580930476 0xd450b84bf0e3e) (w 0x2ec00387cb046a 0xe0c22b83a4806b 0x115c1d34061822e 0x45c1c18061006a)) (q (w 0xdfc0a8800c806b 0x278418f816314a2 0x26cc01e8999000e 0x45c01a8a311152) (w 0x169c2d08ade80c3 0x1c9412787e9043a 0xe0c3e580930fee 0x30c00f84bf087e))) (q (q (w 0x285c21f8c190e02 0x1b5401a8a3100c2 0x198a003c117000e 0x20200fc20f0b02) (w 0x100c59640358b02 0x4543a78d5f1396 0x17ac2f78a3b0bb2 0x1f6c01e8999149e)) (q (w 0x58c5288007140e 0x1132030c01505fe 0x12fc39280978672 0x5406c817b1396) (w 0x29443ed803d1332 0x1fdc18789b302c6 0x3941df40a1870a 0x26cc1028061001a)))) (q (q (q (w 0x2841c287f7061e 0x45400a82ff0c0e 0x1c503864f1476 0x1ba030c03d1332) (w 0x1c540c2849108e2 0x12dc3ed8b211942 0x17340a18801072a 0x28ea037c61b0806)) (q (w 0x132403780a198f6 0x58c528803d1332 0x285c0038a0713c2 0x193c51d406180c2) (w 0x281c01e8999022a 0x192c4d9406f800e 0x1bc31d80608183 0x20d42ec8a3a80c3))) (q (q (w 0x1840b18a5118f6 0x2a8c06a84d880c3 0x1d3c5ca8bcc80df 0xdf2078c115096e) (w 0x7cc41780830696 0x355426a8481091a 0xb1402a82cf06b6 0xb0405d82351396)) (q (w 0xe0c5438a8f174a 0x132440080f1140e 0x17ac3f3871f05ee 0x17bc51d85d90fb2) (w 0x58c52880150fd2 0x266441a820502f2 0x23dc4b48a97007a 0x18406a84d912ea))))))) (q (q (q (q (q (q (w 0x100c249410388ae 0x6c405d882d019e 0x2da43fb8c191396 0x23dc0818a17070a) (w 0x13644b4897517fe 0x115c03080c301aa 0xf44cc8835040a 0x32840cc865a8187)) (q (w 0x18c43aa8c61022a 0x13fc59c83a9140e 0x1f642f587e70e3e 0x1fa42f78a3b0bb2) (w 0x58c528801500c2 0xf44cc8835040a 0x25bc47988c9152e 0x196a067c0c314fa))) (q (q (w 0x1d5429188110c62 0x3412a86f30dee 0x5343da87a301ca 0x814590831b0bca) (w 0xd2c64740d580aa 0x20c04280810832 0x20bc2638b1709aa 0x120424682790502)) (q (w 0x3fc089877d0fa2 0x1b5402a872901aa 0xccc0e982c11396 0x285c40080f1140e) (w 0x22c448788b9019e 0x265402084d904fa 0x2a5c59b88f312de 0x30c46488cf14fa)))) (q (q (q (w 0x1f9c38f803d1332 0x28ec2ec87d90bd6 0x115c03087e90bde 0x58c5288835002a) (w 0x1d5420f86f48083 0x272c4b784fb03b6 0xccc0e98a7d0022 0x285c0788a071152)) (q (w 0x34c48f822b11ae 0x2c8402089b30c96 0x17bc51d87d90bb2 0x1f9c3f4871f0bd6) (w 0x58c22b8a51106a 0x4600a803d1332 0x3459c8de5142d 0x18c42e58a8b0aa2))) (q (q (w 0x29244bc86b1109e 0x179428f8113085e 0x11fc2d98ae51642 0x163c26483a105ee) (w 0x2922020c0111462 0x294421789770dfa 0x163c02087d90dae 0x4451885b308ae)) (q (w 0x292431389ca8083 0x28c42178d5f0a42 0x29aa030c0070022 0x20440e686310cea) (w 0x190c3dd87550b26 0x1ef435886e91a3a 0xc02042c5b30d82 0xb04001801d05c2))))) (q (q (q (q (w 0x2cdc47985011172 0x29f437288fd121e 0x92c488864d119e 0x2924630868f0af2) (w 0xd7c40080850007 0x18404986db142e 0x10451d819114a2 0x11fc1c180111462)) (q (w 0x356c26483a105ee 0x1c22b827d1366 0x356c1c18002803b 0x2004042845704fa) (w 0x294450b86db06be 0x28ec03081910126 0x26cc22b80111462 0xe8400382f708fe))) (q (q (w 0x59c52440038992 0x17645288b9112ee 0x44518801d0006 0x272a001c00708ae) (w 0x25d457381bb174a 0x4451880070006 0x9140ee400388ae 0x90471282390306)) (q (w 0x272c0b58c991c86 0x7644e8ae711ee 0xec4181818309a9 0x2924630823506b6) (w 0xa54339818105a6 0x7411d80550806 0x23dc22b80111462 0x1c7c4ba889d15ce)))) (q (q (q (w 0x32020c0150fce 0x6046b7825f04a2 0x1c7c11d80550806 0x1044f081ef00c3) (w 0x28c42d980150fce 0xc50389b30022 0x9641368e348083 0x5402f4085824e)) (q (w 0x1ba4360808480bf 0x272c02f80859abe 0x30e0088a310b66 0x27840618061097d) (w 0xc50380111462 0x189c290867280c3 0x702061c055052e 0x294414a8a17096e))) (q (q (w 0x31846cb842f0752 0x28c420180c31492 0x1d4400640c38022 0x18c425b86751c8e) (w 0x31bc4088a1714a2 0x1d7c00587550752 0x1f9c6af871f0dd2 0x272c02f87bd0a16)) (q (w 0x10403082f70186 0x541d08003140e 0x4451885b308ae 0x318412586e48007) (w 0x20b42018a07000e 0x391c27d8a4900be 0x16dc10280e91b0e 0x28c42d984570006)))))) (q (q (q (q (q (w 0x7f404040038022 0x2e940034041841e 0x17ac2fa805680c3 0x543f387e90e3e) (w 0xc4cc80111462 0x15e6af82a700be 0x1b242a885cb12f1 0x16bc35886ad0f6a)) (q (w 0x4451883ad046a 0x15c4e580c508ae 0xc4cc82a31492 0x15443aa88548187) (w 0x395c31885cb1022 0x17d451d86b10a16 0x29f44b787e90bd6 0xa8c52487bd0186))) (q (q (w 0x115c0088a31002a 0x15c4e580031332 0x1d0415e86e88187 0x1b5c28f8053151a) (w 0x17ac2fa8a3b0b1e 0x30c067c7e70fd2 0x28c400a80571396 0x15e00189990022)) (q (w 0xc4cc8015019d 0x3182061c0111462 0x1b3c18f89e107be 0x28c407980e1001a) (w 0x1d5402b89b30022 0x293c2f58e46819f 0x15c4d985b718c2 0x36fa06ac0111462)))) (q (q (q (w 0x1b1c1ca8081053a 0x2bcc50381f90412 0x33c06a89e1000e 0x28c402b89b30b6e) (w 0xe8406184150022 0x2d62003c4c90006 0xe6406540cf802a 0x32e3de80e10b26)) (q (w 0x16342ff84291a9d 0x2782078c7bd072e 0x340798bb501aa 0x347425480cb01e2) (w 0x24c50386c7019e 0x26643aa8007142e 0x28c402b89b30b6e 0x30c20a89cb0022))) (q (q (w 0x1e26480030742 0x3c400685af0679 0x12a450386db0196 0x26cc2db89990126) (w 0x272c0088a3100ae 0xc1d080c3082a 0x31a2049cd1d0992 0x16a451d40cb9c6a)) (q (w 0x30bc5d6804d019f 0x24c50b863b067a 0xc4cc87bd1a3a 0x28c402b89b30b6e) (w 0x6741b340038022 0x1c0018a4916de 0x115c1d080c31396 0x1ab2003c81b0007))))) (q (q (q (q (w 0x25e406587b504aa 0x16dc38f8d910b5e 0x272c3f3804d8f7a 0x28c402b89b3002a) (w 0xc6af80070022 0xc72b86848007 0x212003c0111462 0xc04889990c1e)) (q (w 0xf7202bc0111462 0x19742a886c90eca 0x1c02b89b30caa 0x27840088a31002a) (w 0xcec3928288800f 0x4c17d82b90566 0x37f406b81e10032 0x7422d8d591186))) (q (q (w 0x4447b889d113e 0x184153816b0006 0xe941c48387075a 0x1d7a009c24108ae) (w 0x357c405871f0eaa 0x1e4c00989750fce 0x1ef422b8015074a 0x9040088a310a16)) (q (w 0x4e153805f000e 0x266438f84471475 0x116c00cc7e71bba 0x9040098a7d11e6) (w 0x445188015000e 0xa9c02f800308ae 0x4e2c48998800f 0xc0088a310c26)))) (q (q (q (w 0x1e11a80071396 0x6200ecc291331 0x4451880150b12 0x1e003800308ae) (w 0x17ac51d858f00a5 0x543f387e91bba 0x1c00180111462 0x17cc3168a3a8007)) (q (w 0xa545b38a3a800f 0x100c3e387c90a9a 0x4ec02781e28023 0x32200cc4030596) (w 0x28c44d98a490d32 0x17ac2648a1716c6 0x14e4c4878f0176 0x14a02bc0310c31))) (q (q (w 0x35940a580570dee 0x7ec08882790586 0x10d42018a6907ea 0xe643d687a50f6e) (w 0x14e02a8397072a 0x54a02fc64b0451 0x4ec1f2871f0d46 0x15402982cb05aa)) (q (w 0x199a029c4350806 0x1c7c60340618c3e 0x10d42f584e70c46 0x13bc2568670810b) (w 0x216042813d0806 0x2141bc8a150ce1 0xb2a042cb5700a6 0x24e201819700aa)))))))) (q (q (q (q (q (q (q (w 0x100c2628893029d 0x19c42c040c39592 0x148400680310a72 0x43408a80810063) (w 0x100c02a81531aca 0x30c564828d086a 0x204c04280930522 0xc62e780308193)) (q (w 0xa34018822f0325 0x20408684350f8e 0x44453482d50e3e 0x2b2445681350806) (w 0x21404982910186 0x100c4108a3a8063 0x45417487a88187 0x30c51e40d58806))) (q (q (w 0x35429080c90062 0x21404982911592 0x29a2018c43500a6 0x12b453340859aca) (w 0x14e0188053142a 0x216201808509ed 0x202049c4db0275 0x30e08883e714ce)) (q (w 0x6453484d70329 0xc404980bf0806 0xa4401880c28033 0xd0c51840198032) (w 0x1540a9860f14a2 0x2fc21e80530806 0xc600c80310126 0xc4029c05516b5)))) (q (q (q (w 0x28ec20180930032 0x2b240a540198c5a 0x374018c40316ee 0x16cc0aa4093821a) (w 0x15942c140bf8c92 0x19d405f84c50a72 0xcc0178a310c1e 0x1a6c1ac40338a42)) (q (w 0x10c2a782b50102 0x196c03981930d12 0x35942de80e90ca6 0x10d42018649017e) (w 0xad433880848187 0x1f8c07480730086 0x1472021c60f0806 0x1c243f282830be6))) (q (q (w 0x2d0449e8a9b0e0e 0x28da039c7c70d86 0xd643b88073045e 0x83456482b5065e) (w 0x8d41e482a70086 0x18b421a87c70032 0x10c256805c8087 0x86411282510186)) (q (w 0x13ec61c85290a0a 0x6415f82c90e3e 0x35bc30787310c5a 0x2e2400640438806) (w 0xad4042862508b2 0x100c6b786490b02 0x18b4290860f0a72 0x1c3f2405d886a))))) (q (q (q (q (w 0x10c02e84350f8e 0x1c7c31680331462 0x1e21a80190806 0x35940068a69177d) (w 0x2b24201860f107e 0xa5c290809311be 0x12ac0ca4033886a 0x1c0198a308087)) (q (w 0xce3f88c0a800f 0x2b24003883500a5 0x27da02ec4030522 0x1744f680530686) (w 0xedc21e8007175e 0x2b2420182bb09de 0x17600c80310522 0x64017828d15dd))) (q (q (w 0x1cc1d1805c80e7 0x27d202ec0310806 0x2caa039c01904ca 0x2162f584350f8e) (w 0x1cc04284790019 0x1ce00c802f051a 0xca042c4ad14a1 0x21411a8c730182)) (q (w 0x2ff42f580190942 0x2ec017805d00e6 0x64201803102a6 0xa44564828d000e) (w 0x13dc3388b568063 0x197c0d340338806 0x1840d3405d82ee 0x1ffc359882f093a)))) (q (q (q (w 0x2542be805d0a9e 0x1dd401981930a76 0x2b2427b83eb057e 0x20421a85210272) (w 0x43461c82910222 0xc408a83e7051a 0x1c2ce80190576 0x155c23e405d8806)) (q (w 0x1acc417825f037e 0x1862a787ff001a 0x2d7452f805b0285 0x1cc038847c80e7) (w 0x1324030866702ea 0x2b24277828d086a 0x6415d84030522 0xa4456480330742))) (q (q (w 0xca030c0190576 0x1c02e80610326 0x454088810d07d6 0x2b2401883e709ee) (w 0x6415d84030522 0x30e415f853c8067 0x454290828d021a 0x17600c8031086a)) (q (w 0xcc006826313e9 0xa34018810d00ba 0x301c21a40198032 0x10c53482d30e3e) (w 0x1c2f780190806 0x1e02a862d1476 0x6607587bf0335 0x8f2018c60f026d)))))) (q (q (q (q (q (w 0x1bbc1b240338f82 0x10e39882d50a82 0x99c4f888351459 0x1e943db8cb90c32) (w 0x28ec14b8403175e 0x28ec08a8779174e 0x18341078bb880bb 0x181c30c85e51b02)) (q (w 0x100c5d787b900ba 0x17651d87e1022a 0x47410783e316d9 0x1f8408a84031b02) (w 0x18651d860700ba 0x13c039c20f02a5 0x24c5b680528127 0x100c30380610c32))) (q (q (w 0x18651d87e1022a 0x24e51d81151159 0x100c1f1811d0c31 0x25602e8a3b022a) (w 0x30e3e38a951461 0x2414017878305a9 0x24c42d813f00ba 0x100c04a8b67052a)) (q (w 0x10c34c40c99476 0x1f1c061801b1046 0x184596800d0b2e 0x216c09f805d120a) (w 0x1f8408a8b6d014a 0x2d9c14a82970126 0x32451d8403012a 0x285200dca3b0c12)))) (q (q (q (w 0x100c1cb82551af2 0x1ec0e180b88087 0x1865cc8a3c80bb 0x17ac304860f198a) (w 0xe3406d805d029e 0x1761fe877b0222 0x3312049c60f1989 0x2db4049814f01de)) (q (w 0xe341fe87ab00f6 0x182403040958222 0x386400640618bd6 0x2544e680611b02) (w 0xe343d58db316da 0xff43bd811100f6 0x17bc357409580ba 0x2d5c2f28a3d0173))) (q (q (w 0xfa40ea89cd0222 0x345ab8d808187 0x17408880c30f0e 0xff43bd81c7012a) (w 0x1b1c05c89cc80bb 0x1745b38d2f147a 0xff43bd8111071a 0x1f241e58a3c80bb)) (q (w 0x25402e82ff0f8e 0x1b1a02ec3fd0ef6 0x32e41f88a3d035a 0x2734088838d00ba) (w 0x1b1a02ec3fd0ef6 0x2561f683f10446 0x2540e38061029d 0x28cc07787c10786))))) (q (q (q (q (w 0x44403f838d00ba 0x53a02ec3fd0ef6 0x17408883fd0126 0x1af440b4061838e) (w 0x3bc0b186ba8127 0x17426480610173 0x30e3e08cc480c3 0x18404a80b90785)) (q (w 0xe34264805d0186 0x176088807f07fa 0xd4c040894500e5 0x146c220406187ce) (w 0x83c2ee815300e7 0x310203fc081128a 0xffc25582b514d2 0x17c43ae8dac812b))) (q (q (w 0x13c4105847c8173 0x39a42e340c989ee 0x1cb427b40d59c96 0x1cc416a40d78326) (w 0x40e2d9868681e3 0x18208bc691042d 0x1b2c356406196ae 0x4d636681e8823b)) (q (w 0x170a09cc5ff1a9d 0x35a09dc015157e 0x1b3404a413d94d2 0x4340064095852a) (w 0x5041a6875a827f 0x50e315839509da 0x5520a8c1c50101 0x1f4028807f157a)))) (q (q (q (w 0xb4203fc58716ae 0x1cc402a80531706 0x29a416380bc82cf 0x5ae3d28d42817b) (w 0x5be365839b0f75 0x3c20bbc6e1105d 0x1f8a078c40900aa 0x223a0c0c0ef0812)) (q (w 0x2ac39086170aba 0x108c405880d0372 0x2ffc3fb84450002 0x2a5c1ea88f11546) (w 0x1f2c241838b11de 0x60e2d786b08157 0x6162c785ff0b8d 0x190c11a87551a31))) (q (q (w 0xd20c8cd1d0dd2 0x1cb432c86530c16 0x18a40e78666806b 0x143407b85c8832b) (w 0x1443f941978f82 0x5520ccc40701de 0x2f020cdcb570c92 0x18142ec86ed0d3e)) (q (w 0x6b614983c6833b 0xbb20ddc57b0aa1 0x594016808111f2 0x3cc0d481af1242) (w 0xb640185b70416 0x50c25083950311 0x17fc572414387fe 0x13e42588a688313))))))) (q (q (q (q (q (q (w 0xdc427841bf89e6 0x102c0df8ac9095e 0x19140f58b0e8383 0x7163058a688387) (w 0x4f20e3c46913c1 0x34742b9413d8c16 0x8242c0865a839b 0xe2c24b8160839f)) (q (w 0x19240c984f682c3 0x74e3e28b8683a3 0x20a20eac7810f99 0x35e0c980d7038a) (w 0x14e20edc40b03a1 0x7762b4842d0dbe 0x1a820f0c26113c1 0x1b3c00641b38366))) (q (q (w 0x7a667e8b6e83c7 0x19b472385910291 0x7be12c89e08293 0x2fc20f9c3830d7d) (w 0x17c443641fd8db2 0x8262c3810117ce 0x83613f827903d1 0xc4fa8ddd0689)) (q (w 0x64c2d78034841f 0x85e17b81ed1176 0x1d9c2a888bb0305 0x1b842ad821713c2) (w 0x347432186db0d52 0x112c0114217944a 0x27d41c18191087a 0x85c5288697068a)))) (q (q (q (w 0x34743e58643041e 0x83c5e18a30841f 0x83413c827f0e3e 0x25ec049420d96de) (w 0x1f2c211856d10e2 0x112c24b87f10706 0x1cc413086228127 0x18142ec869e841f)) (q (w 0x1c4c08f876a842f 0x1c8c36681f1053e 0x153c28f84cb0e3a 0x20210cc6e10d22) (w 0x1bd20b8c17100ea 0x16bc4bc421d8a16 0x9bc3608b6a8447 0x8a613589e0844b))) (q (q (w 0x1c2c3f2851b0ae1 0x2e2a117c93d1536 0x13fa11cc7bf04ca 0x238c5ff88d912d2) (w 0xcc41b4423f8f96 0x23411f84210362 0x1fdc05584cf1c82 0x2361c58483088a)) (q (w 0x752055c57f0ca5 0x368406b41b1812a 0x8fe15a84f083ab 0x84e0c982130eb1) (w 0xdaa122ce571475 0x9645c2424b80f2 0x9d43de8935176a 0x54c0568154849b))))) (q (q (q (q (w 0x27604e800c849f 0x311c090807b0461 0x4d441f800c80f7 0x1b5c19c851f0d9a) (w 0x94606d841c8463 0x163c56c8e4b0019 0x96617189e084ab 0x8ca12ac60304a9)) (q (w 0x97e368828b05d6 0xf0a130c8cd14d9 0x3682131c265071e 0x2944636826b871a) (w 0x28940018cc513ea 0x2ad42ce820303ea 0x289400189f483eb 0x289410187e284df))) (q (q (w 0x9f60fa8a310006 0x67c130c261132d 0x17242e380550b7a 0x9f44fa87c10ede) (w 0x134a0cfc1f51462 0x81441641f58b6e 0x29220cfc19f040b 0x28c43df810b1c52)) (q (w 0xc4fa8033047a 0x1f5a085c011040a 0x5ec0868a5103a6 0x42c1328a6d1492) (w 0x27d40cf85eb071a 0xbc4518410b8006 0x42c5038c4b1bba 0x168a085c19f040a)))) (q (q (q (w 0x2a5401d896f03fa 0x113c1c587691476 0x129c50b86090fee 0x1f2c2f5863d0ce2) (w 0x28c44128c79105a 0x292463088cd017a 0x27846a0823514da 0x67c024847507b2)) (q (w 0x28940038a070406 0x18ec0cf403b8216 0x14a01dc03b13ea 0x42e562804981fe) (w 0x39406c80bb013a 0x28940038a070406 0xec07389f50006 0xdc40e8409d8902))) (q (q (w 0x3c5288193006a 0x2a5c0298b5701fe 0x11ac1d38a171192 0x80c05d843d0342) (w 0x28940038a070706 0xec07389f50006 0x44c029417b813a 0x29a452785ef1476)) (q (w 0x28c404e817b09de 0xc512820301d2 0x20d401d80e713ea 0x39c07489f51462) (w 0xc512403b8076 0x1024205826e813b 0xa1c4cc403b8076 0x16dc0c28a3b0076)))))) (q (q (q (q (q (w 0xf451887c101ea 0xc4fa803b1332 0x27d41fd8a070a06 0xec4cc8a250006) (w 0x5401d801c81cf 0x76073840513ea 0x1ef45248a790621 0xa1c51d858f030a)) (q (w 0x16dc10581a915ee 0xec4cc8477003a 0x27d400a83ff140e 0xc4200ec0e7080a) (w 0x28ec723858f1036 0x543f485eb0bea 0x5ee2ec865881d3 0x2bdc074419f8bfe))) (q (q (w 0xffc01d89990352 0x82c2db840513ea 0x318433e40e981ce 0x2fd472387351492) (w 0x10144fa85af006a 0x6864f083ff140e 0xa1c3de81851475 0x29440c2c32d1492)) (q (w 0x16dc07484e30342 0x281c1c1803b1332 0x10144fa844b07fe 0x285c00e89e101ce) (w 0x5401d89991852 0x76073840513ea 0x28ec09a8e570d31 0x293c25f85b70bea)))) (q (q (q (w 0x281c01d89990a06 0x39c20289f507fe 0x3cc0d0c00d01d3 0x3200ec01d01c2) (w 0x682070c31f05de 0x39c23584dd1a7e 0x1a46bb41a1803a 0x166c014406981e6)) (q (w 0x1a428185b7005a 0xec4cc84eb0342 0x39c23583ff140e 0x1a42cd40f3803a) (w 0x16dc105802d0052 0x28a014c46b0a06 0x105c01180e1185a 0x32a016c4c908d6))) (q (q (w 0x17fc52487bd01d2 0xa1c5288a3b065a 0x140c2db8705094e 0x3cc33d802d13c2) (w 0x11ac0148bad0706 0x10144fa83ff140e 0x7401d899901ce 0x292431d8c2e80d3)) (q (w 0x2004528879f065a 0x27845b180a28197 0x200c2a8865d0196 0x26640148069100a) (w 0xffc50383830076 0x105c011840513ea 0x74073846b0992 0x28c41ff8554803b))))) (q (q (q (q (w 0x39c01d8999003a 0x285c0468a06803b 0xb64631802505ee 0x2664153803d1462) (w 0x982011c01d0076 0x9600e8a310f82 0x9ac014c503140d 0x8c51281410416)) (q (w 0x1a600e803b1332 0xc5128c290415 0x266403489f5002a 0x17f40b940698076) (w 0x32e0c980250147 0x26644f080af08ee 0x6fa057c01d0076 0x7401d89990196))) (q (q (w 0x71406440cb80d2 0x64c25687db1952 0x182c2d7865881c3 0x1a40c980c914d2) (w 0x26644fa85890b6e 0xbdc06584750076 0x7420b859d015e 0x1c7c1d981a68193)) (q (w 0x108c3f5823502ae 0x2ec46288710bf2 0x2f041a78ac511ae 0x404064848109ae) (w 0x28ec2fa80e1140e 0x16242db8193033e 0x11d44fa8015070a 0x2bc17b844f0196)))) (q (q (q (w 0xec4cc84170fee 0x1a62ce8069003a 0x20040a180290325 0x1a450b818f08d6) (w 0x1a600e803b1332 0x2894001802313e9 0x1dc3e7402380d2 0x1e941098503140e)) (q (w 0xf451284750c3a 0xec4cc80231462 0x12b46364069803a 0x7423a821300d2) (w 0x8c518803d144a 0x17ec0b9803b1332 0xec4cc80231462 0xec04489988047))) (q (q (w 0x1e9c3ba40698046 0x13452440778286 0x281c293804d897e 0x28c40118a5102f2) (w 0x3262358076815f 0x285c1c2832d0099 0x294423080af0192 0x8c33880691462)) (q (w 0x2c0467681ce809b 0x2bc46485eb056a 0x285c2258ab3149e 0x13bc2af8481005a) (w 0x1344f08b6308ee 0x1fc426487c5003a 0x1a451885b714a2 0xb601186710416))))))))) (q (q (q (q (q (q (q (q (w 0x13bc0d780630569 0x13244f08b6308ee 0x17d41228a48809b 0xe145188a4f065a) (w 0x238c46c800e815f 0x55c4598423024a 0x13bc50381a90902 0x27845b1804d08ee)) (q (w 0x741c2844b015e 0x1fc401d89990992 0x1a451885b714a2 0x2ec01186710416) (w 0xe0c0c2404d805a 0x1dc5798a0713c2 0x2ec0268a1708d6 0x19c42db820b005a))) (q (q (w 0x8c01d899914a2 0x348a016c0691462 0x82c05789e116c6 0x294401d89990b6e) (w 0x1a451880230992 0x74016818f142e 0xb601d89990b12 0x266423a80890049)) (q (w 0x8c01689f50076 0x30a459d81f4804b 0xf44fa8a3101ea 0x1f140128a250006) (w 0x266400e802314a2 0x17fc57c401d8076 0x9600e847a8047 0x11ec016c2f70119)))) (q (q (q (w 0x16cc09b8a070077 0x27d450b801d054e 0x201a026ca250006 0x1b2c0f180698f8e) (w 0x23bc3c6867e80ef 0x2262218bcb0fce 0x2e24057c7db14a1 0x1c7c04484810912)) (q (w 0x8cc16b8307059a 0x38c2b1828d00ee 0x281c1c6823d01ee 0xbdc12e87f7011a) (w 0x1f040268999004a 0x744d98a17054e 0x96512800313ea 0x28543b9871f0945))) (q (q (w 0xe343bd85ef0fd6 0x234503801b0022 0xa9c23d82f704ba 0xc4fa801d142e) (w 0x2944512803d1332 0x28940128a3102c6 0x74153803a804b 0xfec5038a25142e)) (q (w 0x289400189f5004a 0xee204862e804b 0xfec503802d0089 0x266401e8a31050a) (w 0xc4fa82a70076 0x2e8c34c8000805b 0x17bc020807e8003 0x443bd826b142a))))) (q (q (q (q (w 0xe40008a070036 0x25bc2048a9715f6 0xf4687899912d2 0x1e943df87c11462) (w 0x27d400e89b3005a 0x17fc65b40018006 0x1e641858a3b1492 0x28c414283fb140e)) (q (w 0xec4cc803d03ca 0x940008a510186 0x26cc50b8443054e 0x289400189f5003a) (w 0x9604889988003 0x744d9803301de 0xb600189f504ca 0xce00e80911365))) (q (q (w 0x9e401988d51331 0x38844778a9707a6 0x281c3e5838b0906 0x285c00e89b3005a) (w 0x289400189f50002 0x1c7c1468042805b 0x6c00c82b7001a 0x26643468c4b140e)) (q (w 0x6600189f5007a 0x2e24491835b13e5 0xce006888d02fe 0x28c40b1801914a1) (w 0x665128001005a 0x2ec06d83b70065 0x1f6c00189f50812 0xb601e89990036)))) (q (q (q (w 0x2941178e3f0dc5 0xafc29086990d86 0x14d43eb814b04f2 0x8f411a8a6d021a) (w 0x25fc2e7804f005a 0x1f6c00d8a150022 0x10243178a07071a 0x17dc4cc8a51178a)) (q (w 0x28c401e863f02c6 0xc4fa8a170886 0x744d9800103d6 0x6e00c8a49144a) (w 0x94001803113e9 0x28ea012c01d1366 0x17cc4cc802d8462 0x1f2c5e288070bfa))) (q (q (w 0x6400d8025140e 0x134200cca250002 0x1f9424081b706b6 0x281c47b8ca90022) (w 0x2f144ba86690812 0x1fdc6188b0d1332 0x294401e863f0bee 0x1f040618a31036a)) (q (w 0x7ac00c879d0f7e 0xc22189f50002 0x285c00e89b3144a 0x6604a87cc8003) (w 0x162a00dc3ff0d32 0x11444d940258f16 0x9454a4031803a 0x17ec50b801d1366)))))) (q (q (q (q (q (w 0x1e9400d80071332 0x12b40ea40258002 0x1e7c3ce87a507fe 0xcc3558a508067) (w 0x26642fd801b004a 0x9600087a5000e 0x943df873313e9 0x285c00e89b30062)) (q (w 0x400389990bf6 0x368409e874c804b 0x1ea2019c3ff095a 0x28ec4fa871f0bbe) (w 0x1e2c2c38d330fd6 0x17ec325858b1af6 0x26cc0038999018e 0x41ff8031003a))) (q (q (w 0x10e5188a07142e 0xe5c1cc82670019 0x281c01280430f6e 0x1cc51d40259462) (w 0x2543a583ed0d42 0x1c7c34c8afb052a 0x27d4699881d1192 0x1edc3d6838d0a9a)) (q (w 0xffc50b801d1366 0x400389990bf6 0x10c1ff80188087 0x28c40008a07004a) (w 0x13e40e8998809b 0xca039c001000e 0x6c03940338326 0x450380250086)))) (q (q (q (w 0x9602687c71462 0x2f0415b82171475 0x13a021c1931462 0x943e5835103a2) (w 0x13651880010326 0x10c02682b71475 0x10e5188001080a 0x28ec324860702f5)) (q (w 0x1f0c07e815d1332 0x744d9804313ea 0x941c58a310992 0x10e0008193142e) (w 0x141c2bd856f0cad 0x6743d7879f14ea 0x1360c985d90c0a 0xfe01f83d71231))) (q (q (w 0x76c32c8a7f0d25 0x19240c9869f1782 0x13c3058120809f 0x1540298b57049e) (w 0xfc4cc86490816 0x10c34c804d1476 0x400e89b30fee 0x941c583c91462)) (q (w 0x1f2c51882ff142e 0x312c518403f804a 0x36dc34c4043804a 0x1fac32580fb0e3e) (w 0x294400e89b3087a 0x1e943db85870bde 0x1faa027c39314da 0x1f2c104879b0dfe))))) (q (q (q (q (w 0x18ba039c5870bde 0x13e3d2840b009e 0x26cc22480d30215 0x26642058649003a) (w 0x29443fd849700e6 0x9450b838b007e 0x329a03bc0011462 0x1efc13283c30c96)) (q (w 0x102c00e89b30d32 0x27d402780310fd6 0x161c039899900ee 0x1f2c51880010bde) (w 0x294424b87fb0716 0x13e50b8025007e 0x1d840c3808f0ac1 0x210416f80d109fa))) (q (q (w 0x41c02c83db0502 0x21dc59182dd0cc2 0x19bc498892f1266 0x2eac39e815902b6) (w 0x6f40a3833f1032 0x2c0444c81610846 0x25d44b88a9717fe 0x11443258d0f12d2)) (q (w 0x1f2c518801d1366 0x294424b87fb0716 0x13c50b8025007e 0xfe0128a311896) (w 0x1baa027c031142d 0x2b445938a3b09f6 0x20b202cc01d1366 0x32039c649080a)))) (q (q (q (w 0x3ac536807789c2 0x101401f807301b6 0x1d22039c0430002 0x28ec2c2851f0c0a) (w 0x278463080b917d6 0x294436d821308e6 0x29243fb864b1166 0x4202803f142e)) (q (w 0x31c2fd8043009e 0x266400e89b31462 0x1a9c407404380e6 0x1d5427d87f70c96) (w 0x14543698d1d0dee 0x31c02187bf04ca 0x13c03989990bf6 0x285c00e89b3054e))) (q (q (w 0x2d7a01fc03f1462 0x744d98a310fee 0x9401f89f5142e 0x12fc381833e804b) (w 0x28ec2ff858f064e 0x37dc00783f701fe 0x2c0454b8025092e 0x26cc22483a71192)) (q (w 0xfe50b838b003a 0x1e7c53a85cb01a9 0x163c2ec819d0046 0x742f585f51476) (w 0x40c98123004a 0xe8401f8a51149e 0x7041b9847c8047 0x8440ed403f8326))))))) (q (q (q (q (q (q (w 0x232454b83a1007e 0x124007403f874e 0x102c324803f14a2 0x232454b80231332) (w 0x11241c58001074e 0x8e50b801d1366 0x1431c817d0125 0x13dc5e08a510392)) (q (w 0xd2423e82f706e6 0x13141d08a17054e 0x102c05f81030b66 0x26cc06289990c92) (w 0x9401180bb003a 0x5f44bb403f8002 0x235c4388aa30846 0x64c5288497001e))) (q (q (w 0x40c07f87f7007e 0x2ec06289990816 0x744d984490046 0x285c1c580250002) (w 0x8e1328c04801f 0x16d41c98d3d11f1 0x101428880230786 0x99401287c10002)) (q (w 0xfe08e85628047 0x1c5c52482650046 0x285c027819314a2 0x1014142847313c2) (w 0x3c4fa80250f82 0xfc01240238002 0x10e00789f504ca 0xe4c0068b3f117d)))) (q (q (q (w 0x10c28883c30f6e 0x943e087cb04ca 0x400789f5080a 0x342d781968087) (w 0x1444202876f0726 0x27d401287c10002 0x16b45284049801e 0x25bc59985d3093e)) (q (w 0x18c431a840f101e 0x13c2d78b050b92 0x31845248a170fee 0xa1423989e10086) (w 0xf0c11a85110ede 0x1f0400084050092 0x126012800f13ea 0x195c2ba85e90aa1))) (q (q (w 0xb2c16685330a62 0xdc4145825f00da 0xd600e803500fa 0x1a64036cd2b1475) (w 0x16e453a86f9033a 0x29442d780350b96 0xebc1db89990e2e 0x12407b856301de)) (q (w 0x8c0218a490ed6 0x1f04142847313c2 0x3c4fa8405009e 0x940008a170f96) (w 0x1f943f08356801f 0x158c65b86950036 0x25d45738d3313ea 0x744d9863112ee))))) (q (q (q (q (w 0x942d780071332 0x29443e28a170062 0x40078a070066 0x28ec2fa81d28047) (w 0x1a5452487e10d8e 0x740048253023a 0x40038999004a 0x1ed445f8e348013)) (q (w 0x12fc38f801b0446 0x8c004856313ea 0x281c012803314a2 0x8aa004c001001e) (w 0x15c4fa85c30c62 0x243d287b9071a 0x281c0128a170b5e 0x2ec2004c0bb001e))) (q (q (w 0x2784524801b18c2 0x1f040158cb70ede 0xffc0188009054e 0x285c000800f140e) (w 0x107a011c0250b5e 0x6c3368d290b26 0x8c4fa84bf0e3e 0x281c00480250b5e)) (q (w 0xffc00c8001001e 0x66000800f140e 0x3428685af0b91 0x1e943dc83970732) (w 0x3c50380090032 0x28c4cc4009804a 0x240008007071a 0xe7c59d8196801f)))) (q (q (q (w 0x15343dc8025001a 0xdc7334019801e 0x17f40f380c51836 0x44c51d40238892) (w 0x2b840fd85f302a6 0x14b4165823b14d2 0x8c4cc80550c1e 0x15341c080090002)) (q (w 0x285c00e89b3045a 0x3c503839113ea 0xc42011c025044e 0x37c07f8a3b0436) (w 0x17f40f380c50562 0x1124011840b1332 0xe4411389f50d5a 0x450b801d1366))) (q (q (w 0x1ee43db8009004a 0x8e0078a070a9a 0x18043f5866d0d31 0x31406f8a3b0622) (w 0x2401285fd03ce 0x2d4058854d0f72 0x285c00e89b30892 0x8c00c839313ea)) (q (w 0x2d22007c00f140e 0x3c4cc840b00aa 0x40118019016a 0x99401f400f804a) (w 0x4007801b031a 0x1f3200cc0250f82 0x1f143e38a51095a 0x140c50380190fca)))))) (q (q (q (q (q (w 0x4202800f0bfa 0x13940d640198012 0x174c0c086cd1592 0x8d41328a4918c2) (w 0x644cc80ef0786 0x2784618896f1666 0x10143e0828508e6 0x450b801d1366)) (q (w 0x60078009004a 0x9411888bb1475 0x44fa80150012 0x44fa80090026) (w 0x266411d87e6801f 0x44fa8015004a 0x744d98d6b001e 0x600089f50012))) (q (q (w 0xf451882650239 0x1f9c38f821c8013 0x1145288d570eaa 0x158c604818d140e) (w 0xf422e8a310012 0x1f1c000801d1366 0x2f42004c2650f7e 0x24007ca2508ce)) (q (w 0x4e2004c001071e 0x29f451d896f1c6e 0x35ac5038a8707ee 0x744d98463018a) (w 0x1d542f182228027 0x142c4bb85450c62 0x362c3d48a3a8033 0xeb43f482350bea)))) (q (q (q (w 0xffc00c897515ce 0x1f1c38f850b0026 0x26cc23180c51ad6 0x1ef40018a25003a) (w 0xb6c51887c70fce 0x1bb41fb8a3a8027 0xcc0c984a7140e 0x40098a511002)) (q (w 0x744d984631ad6 0x33a009c003144a 0x440081930dda 0x6200dc003144a) (w 0x2a1c38f8a7d12de 0x19b2011ca07097e 0x163c1da849b01f2 0x28ec39887e10f52))) (q (q (w 0x48c00e85eb0bea 0x27d40018a2507fe 0x6c52880231166 0x3146b580130902) (w 0x27d423182db1462 0x22fa009c01d1366 0x1edc5d684bf0e3e 0x416d8a310026)) (q (w 0x794007401393ea 0x26cc009838f0012 0x260348001003a 0x25bc026897714a1) (w 0x57441a8a7d1476 0x8ec518864b189e 0x281c1c184bf0d32 0xc2318a25000e))))) (q (q (q (q (w 0x244cc801d1366 0x15241e8800c801f 0x31844f08b6304a2 0x1d54264846717a2) (w 0x5c2009c001071e 0x47c1e8843906ea 0x1e7c06d800d05ca 0x2d5469c83bd0f42)) (q (w 0xe3c204846d04ba 0x2cfc1dc401b8002 0x1a343df897f001a 0xe3c00d89e118c2) (w 0x43aa800f13ea 0x3e00489990f8e 0x1f9c38f83b90d31 0x1a3403440238f8e))) (q (q (w 0x201a012c0091332 0x26643e3897f0f7e 0xae000838f0012 0x15dc2c085d90cb5) (w 0xa343b6837d14fe 0x29445ab823901e2 0xbfc0b18da30082 0x3bc5508a310e3e)) (q (w 0x1b2c1318a2500ea 0x8c3b587bf14ae 0x94536802b001a 0x1f1c000801d05ee) (w 0x8e00489990812 0x152c06d811f0019 0x34e400d83bd0f3e 0x11b412e864116aa)))) (q (q (q (w 0x10241c7802313c2 0x8e00489990002 0x83c011881b13e9 0xc51289e116c6) (w 0x244cc802313ea 0x2b44378166804b 0x1924029819b152e 0x15462782ff1192)) (q (w 0x2924550823b1462 0x281c1c180250cfa 0x118c512840b000e 0x3c01189f50006) (w 0x26643e3801d1366 0x1e3c05f40098012 0x278402a86bf0a8e 0x26cc5248c610dba))) (q (q (w 0x102c0048001003a 0x28940038a070706 0x118c00481910006 0x26cc3f8830f1462) (w 0xe0c25f871f003a 0xc5128007140e 0x118c0048190801f 0x26cc3f8830f1462)) (q (w 0x8e25f871f003a 0x102c52480550649 0x8c38f8003144a 0x15144ba8ae7074a) (w 0x744d98463001e 0x1c5038383097e 0x3e5288003144a 0x1b6c0c9873501ad)))))))) (q (q (w 0x17cc0168a308047 0x8c52780090bee 0x102c0078801094e 0x240008003144a) (w 0x13bc05e8a6c801f 0x1bec05d8ac9077a 0xe43f2871f00b2 0x6c4f0827712de)) (q (w 0x744d98021094e 0x4c2648009082e 0x1f2c31787a117a2 0x28c42fb8007140e) (w 0xe3c204846717c2 0x6e000800f13ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523881),(1,532533),(2,4685887358327228637228),(3,106115154387097),(4,1384551),(5,810742502202318995),(7,11342651445),(8,100616656593015),(9,869294245227470957),(10,974901),(12,114856513184081394008850492),(13,1148524019194208353),(14,1384605),(15,9445732883614091321440),(20,12214607897),(28,3449173),(29,1098981675319500953),(30,5704785945),(32,95668317397088),(34,9408659227293394673689),(35,9408870920116321329254),(41,6789163015433339715680),(45,131403183644839),(46,6752323574879898247233),(47,15384980920974245601300),(48,57732997112668219841388640),(50,7859182273494592667801),(52,1867879),(54,117655663869977),(55,15385971712892267307053),(56,6494033124647932264501),(59,55616823440444317192192102),(60,222654191878160),(61,5071132297587339363195239940677778),(66,106115691372670),(67,1607818055877279780),(69,55531847458857),(75,9076487215830111404117),(77,869297544702009446),(78,1572917),(80,1753173),(84,77378373740823016604303513),(85,77379369995618929576386656),(87,16577388670),(91,519992335122039003631696772935862404956262),(95,64382421166437909448949856),(96,10469744725),(97,134702322147393),(126,121501739647029),(129,64382421166437909583265888),(130,9002839869818506780819),(132,16845856894),(135,131407411134566),(139,74357940975869038209417318),(140,6778429481),(141,8117522257818525302825),(143,75565907353110007013286051),(147,70126147119328882702262425),(148,864790091280154665),(150,693278159549389463959103520788),(151,8449455562006669271173),(152,89464348029142593159110664),(154,118208842719334),(155,7969952807180618244249),(157,73752592523266994364809269),(159,824247802519543940),(164,8744810659159710802068),(168,95668317380752),(174,391859900382593053),(175,11364032118995359801380),(177,8523522113),(181,990910679572963476),(183,75566940623002805772705955),(187,77078245480484180512456806),(193,125908779966560),(196,9076798001594171441248),(201,141304358510688),(202,122609909063777),(204,65289853441459621266137233),(205,7121271958905895845984),(206,9445881521097653362784),(209,6267839036996521508602156312617013),(210,6980034585),(216,8449478081654409207910),(217,6288156113757382596284453310881845),(221,128657491894368),(225,3984933604823272914973),(227,106115557187628),(230,628947897897935548334181220454),(235,6912909337),(238,72241472155746555290255462),(239,9076667383459068944550),(240,125905424130092),(244,747655269349769257),(246,130307833176236),(247,125905155678252),(248,100067035119783),(249,4685909874126207877149),(252,88521357631584),(255,106113677910112),(261,106113677893728),(262,57728051781671),(265,77076142290422958937940064),(266,9076653869361651818659),(268,42374213549945841535208331166409408614),(272,468429890610700333),(273,1031445275242807392),(274,9003042556541890764902),(276,125906229436460),(280,968391029215666278),(283,77378373754336014912364713),(287,77378373745326616365891728),(292,7859155248048000802918),(293,2361403943108284235792),(294,567044850345265703220189438105),(295,7969822190145161552008),(298,9003002018100078198937),(299,99516876611628),(300,102816082649132),(305,73752924447552436167843988),(311,1573044),(312,118211795009631),(314,130307497607341),(317,16624242828372074685399044),(322,9002970478057333629097),(323,5838921753),(327,92919941062758),(332,96218475946086),(333,9408708772937415811174),(334,100617059360870),(336,75566866754951270469378150),(338,106115691405456),(340,40545835404292920537708376914171543612),(341,6288121449622746383362200361689141),(342,1387141124380196893),(347,6980034645),(365,5704687641),(377,9002857884217620324500),(378,619039238505040842665890226278),(380,4501491978483175751712),(383,7919640661),(386,119303790059561),(390,574472792738641408630130401382),(401,64987621946024667106189460),(403,972895731106103398),(410,9003042532902390931589),(411,15237542083521692524599),(412,1108003716101988454),(417,572010484829167676),(418,1031441424803741792),(420,77378373745326614822183049),(430,63475221158155242691154853403953119334),(465,9408708773487305965718),(469,8117436684470956949532),(477,1148524020402397338),(478,846777897163456660),(496,463926290647785517),(505,14362771575),(519,128657491927237),(525,959370087072440489),(530,4685887358876850208804),(539,855787295844155546),(579,9408807857626910466201),(586,11437512782895236112425),(588,2787855879376569313127886621578295571555516562),(590,122608030015634),(594,8449568151995675738214),(596,17045987353),(607,852021),(613,1071984269831364710),(647,105565330931776),(655,14430036070),(658,9002880403315805683860),(662,6789163018732612821094),(663,1711425039515525149),(667,9408681751889541537939),(673,65289927304997658049028198),(674,208915732987964),(676,7121289988699245977733),(685,140203772993638),(689,117110136389781),(701,14027432032),(704,14026940512),(708,6509994009),(716,1044959372793659494),(727,14564368480),(729,119311307055200),(731,121510330343520),(733,315820090035538133399380426633805453238308),(735,121509793472608),(736,9003002018100078125204),(738,990910679573102740),(741,121510330736736),(747,1031430430157873305),(748,140202699579488),(750,7969885260330617077856),(755,31435797966647402495844393),(756,140202699612256),(767,119311441764448),(770,14564384864),(773,140202699120736),(778,77378373745328265700417696),(780,12282388612),(784,995415928669397094),(791,9002857885867424686233),(793,73752592536779440233062532),(794,121510733455456),(801,1062977070778040533),(803,122608030015637),(804,106113677860960),(808,121510732996704),(809,9445723876418527690848),(811,9445732885817342951520),(812,9445732885817342558304),(813,8191345279406278180960),(821,5192774760820905012537307820195992),(822,1031443076219551892),(824,17249058913),(827,9445723872019474489440),(828,9445732885817342435424),(832,6641512495602214141981),(833,129757741752422),(834,1753185),(837,70126147114808786574688352),(840,15772442726),(843,6510272567),(846,7748447510422857840865195613667430),(847,9445732883616775676000),(850,97318323159199),(852,9076870068534930358374),(857,131407344418919),(858,9371770232297357238368),(859,65289853441459620326613142),(860,7969961819877565210720),(864,15638241382),(866,13134568228071808999492),(867,16577388646),(870,15637749862),(875,16577650790),(877,17114783846),(883,107598382910851808959569961),(884,125908376911974),(892,77078245471463234409357414),(893,9408884436961980653670),(903,76775792588079447238049894),(904,1148547113166618726),(908,1099008066820087910),(909,7121267469050499432550),(917,8449577159745693040742),(918,106114550341728),(919,40878466949022954550415721220490584117),(923,210015244501054),(925,995415378645000348),(927,1441187619047448601),(935,999917878961684582),(951,7859263336088862007444),(955,7121267459704650645606),(958,1396149973036736534),(968,968391030155190374),(970,8744815141316914987162),(971,609136625364764877852272533606),(993,57180309331993),(998,7010591510958326489190),(1001,13208332683067693391913),(1006,8781695136259584483430),(1045,1153061708313116862),(1046,6789163015433339699296),(1063,8449581680390569140357),(1065,3481897),(1085,9003002020299303198868),(1087,2393542227302386202213211216969736),(1091,8449478081654275063981),(1101,74356059205296692592320662),(1104,604183958144391325998468341908),(1113,1040472),(1117,7919640663),(1118,140200551866512),(1122,3416373),(1147,3547457),(1157,103915995889692),(1186,95668116070537),(1195,65289853400915678338359429),(1198,6778445865),(1201,9003078578194030895252),(1211,208915732856892),(1215,9002826357370692771973),(1239,25691703047370651400871958),(1267,1441205211435089949),(1301,125906229436562),(1303,99516071190556),(1319,720949),(1322,6980116567),(1328,73752924596187718491054169),(1330,117657945514073),(1334,99517145063570),(1338,17114816716),(1339,15637332056),(1342,3449141),(1347,1387141674270367764),(1348,3481957),(1353,1026915284316102803),(1355,3383607),(1357,3383655),(1359,75566940623001157109244051),(1372,3121461),(1380,106114550341785),(1381,208922041221180),(1382,8670816494189718904986),(1384,1531271707766267924),(1392,6980042807),(1398,9076798002144061595798),(1405,3383639),(1408,3383679),(1413,9002880406064584663187),(1426,11400619292548458135574),(1441,1031427681110368419),(1446,1044961022799683748),(1448,64685353525544476593324072),(1451,14563876960),(1455,549485887474802717),(1459,7932928714643804045465),(1463,15301681193),(1464,106114751766686),(1465,3514649),(1470,1396149973036736550),(1489,852023),(1490,11363464595622852927529),(1491,843877),(1493,5704704025),(1502,9076667381809868628118),(1506,720951),(1508,117108257234972),(1520,7859159753297432559769),(1524,14362026069),(1526,1387138925357015076),(1535,3383611),(1536,7121271974300132548756),(1537,9002984002600916377748),(1555,712729),(1560,208913719320605),(1571,117659959255191),(1572,414379548256673812),(1573,6510256183),(1575,11363577188362450542621),(1580,414379547786846249),(1584,15301713965),(1586,32644834507276463230066724),(1594,64877964754985),(1595,55531243233321),(1597,712789),(1603,14362787959),(1623,15302197353),(1624,9002857885867424719011),(1628,968378385771700377),(1637,77378373745326616365867168),(1642,1777791),(1645,9002880406064719110292),(1647,99516675235989),(1653,100067638698036),(1656,1148524020133961894),(1657,125908511146086),(1669,6980116505),(1671,208912914014237),(1678,15369789542),(1680,9261373532570816012486),(1692,9002853382267797348521),(1703,9003002018649968648388),(1707,4685959419220137009184),(1710,6937351642939786918200585111257110),(1711,843817),(1728,7969822190145161576581),(1738,9002880403315805626516),(1750,302090013829781198936836644889),(1775,57180443566105),(1780,852055),(1782,6778716201),(1792,9002880403315805626521),(1794,1040488),(1797,138004749836462),(1800,15301271593),(1801,15302311977),(1809,9002857885317668741268),(1813,6912663593),(1814,9002835366218879410324),(1818,117112149655684),(1827,1031445275444158612),(1833,465521675725584822268471689356),(1841,963875880353669184),(1848,15301541929),(1850,55531847098393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2391714 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2a411b83790549 0x19c2010c4670812 0x3c4fa80210036 0x93c03d401b8002) (w 0x1545ab805306ba 0x1fc440489691602 0x6c109864914a2 0x1e7c3d187cb0c96)) (q (w 0x18bc5038a310f42 0x119c003801317c2 0x1024004801d1366 0x3c4fa8001071e) (w 0x281c0ec8d568027 0x4dc02a815518c2 0x3bc2d989e104c6 0x58c0618a311a72))) (q (q (w 0x26cc22e84090002 0x6e00789f5003a 0x171c08b8635081d 0x3bc2d9876f0b92) (w 0x861c784090f82 0x14dc50387cb012d 0x28c440086f9001a 0x6c52886db0042)) (q (w 0x25fc0048013144a 0x27d42048001071e 0xedc03b4021801e 0x1bec020882d049e) (w 0x102400486cd00aa 0x843da800f13ea 0x29441c7803b12fe 0x27d40098a250036)))) (q (q (q (w 0x102010c001001e 0x2e8c38f882d0df6 0x281c06d87a10012 0x102400d8a510a6e) (w 0x2894000800f13ea 0x20b200dc0210026 0xa3c020800d01d6 0x24366852d0df6)) (q (w 0x3c4fa8a6d0812 0x1f2c0088a068047 0x8c434280208023 0x27d400487c10c1e) (w 0x12dc3e64025801e 0x312c5ab80208057 0x58c528802b140e 0x4c51280251462))) (q (q (w 0x3c4fa8409071e 0x8a007c0010012 0x58c5288b570036 0x4c51280251462) (w 0x28c417f800f0f42 0x112007c011004a 0x9c439b40118492 0x23bc2fa8b011476)) (q (w 0x2944247873f0fd2 0x41e487cb0022 0x27d400e89b30012 0x266401e8a310006) (w 0x318417c4011801e 0x29444f082f50fe2 0x34e41428481084e 0x281c1fd87cd0056))))) (q (q (q (q (w 0x28c41c787c10022 0xf40f2845d13ea 0x744d984c90006 0x3c4cc80090002) (w 0x1014233841a8023 0x4e0088a250002 0x163c193830d0365 0x2a5c28f81350dae)) (q (w 0x17d438f88c91476 0x293c25f8a870bd6 0x4c4fa80c508c6 0x26c503801d1366) (w 0x40048011144a 0x28c2009c00f1332 0x281c009801b9756 0x26640088a250136))) (q (q (w 0x60008009001e 0x181428f8d210339 0x260c986db0bb2 0x17a007c7bf0e1d) (w 0xf0466f89b308ca 0x28941fc85fb1686 0x463df838d007a 0x39c2009c1d71461)) (q (w 0x44e584750022 0x4601e8a250bf6 0x17ec008805f1365 0x1fb40978b6e8023) (w 0x2cc0e5800d0932 0x272c23388010776 0xfe41d184ad0002 0x394a00eccf1071a)))) (q (q (q (w 0x26435287bf1526 0x13bc66d8c0106f6 0xfe4000847519be 0x1efc38c8a748043) (w 0x19a45b787551052 0x161c2ed82b71b5a 0x64c0048a3b0f92 0x76401089b303ce)) (q (w 0x4449388810256 0x7450b87f7089e 0x33c414d80ff053a 0x17ec25484ad0746) (w 0x28941fc80011396 0xbdc363838d007a 0x36543df8e708023 0x4405d80c71366))) (q (q (w 0x289400089cb0bf6 0x221c7384011807a 0xe34009801113c2 0x17ec00d8a0707f2) (w 0xf451280011396 0x11c51d40119462 0x32c400640138f92 0x6e2038b0b0a92)) (q (w 0x312c50380470d09 0x44e58b6f0e4a 0x26640b18a510fda 0x121c528401d8bee) (w 0x31d451d8a070f8a 0x2dbc5248a551746 0x17dc4cc80011396 0x6e239801a8043)))))) (q (q (q (q (q (w 0x13ec3c58a770ded 0x2ec36585b10b56 0x1efc5158525001a 0xce2011cbc5140e) (w 0x1f9451d87250fc2 0xe8c52887c50686 0xe3419a8023021a 0x25bc01c8bc5140e)) (q (w 0x119c4d98a171862 0x1efc2eb843d08ea 0x7451284070042 0x44e585f70c7a) (w 0x2d5c0a7401d9332 0x19241fe80db021a 0x380406080228043 0x2f1450387bf066a))) (q (q (w 0x1ad42438a3a8047 0x292463a87c50f92 0x281c01080230057 0x8600089cb178a) (w 0x29446af801316dd 0x281c0b187ed0fd2 0x4e00089cb178a 0x119c4d98d0f142d)) (q (w 0xac3df85d71c02 0x2894010803912de 0x272c5e28a070026 0x4e00e89990002) (w 0x860008e111395 0x847158009001d 0x289402e80608013 0xff465c86b916ce)))) (q (q (q (w 0x1d3a007c001071a 0x44e581131c56 0x13041a981e88043 0x132420b8ba31c56) (w 0x188439d85dc8047 0x38ac4e5402b8a3e 0x77432d402d8002 0x156c2bd8041128a)) (q (w 0x165441781770aa2 0x1d3c2f081130f62 0x1f642ec802d0a3e 0x1b0410c8550805b) (w 0x18843ee846f0b7e 0x196c4a288010056 0x207c25c80410b02 0x8c50b88bd003e))) (q (q (w 0x176400089cb0042 0x281c0b18a51005a 0x17ac2f78a3b001e 0x2664518801d0026) (w 0x44e58d5f0022 0x7c0048a24803f 0x17bc51d800f140e 0x266400e80130bd6)) (q (w 0x28c400089cb0022 0x3e23989e08013 0x2782008c47113c1 0xddc4f0401388ee) (w 0x7e13689e0803b 0x2782010c26913c1 0xbdc23e4023863a 0xb63b389e08057))))) (q (q (q (q (w 0x2782018c06b13c1 0xbdc1bd40338652 0xde17b8272806b 0x278201dc2e513c1) (w 0x1d944f0403d80ce 0x10618c89e0807f 0x1db2021c32113c1 0xdbc4f0404585ee)) (q (w 0x12618489e0808f 0x2782026c31513c1 0x18c4f0404f8626 0x15603889e080a7) (w 0x16a02bcb7113c1 0x2b344f0405985ee 0x17e17989e080b7 0x2a4a030c27513c1))) (q (q (w 0xbdc0f6406385ee 0x1ae30a89e080cf 0x2a038c66b13c1 0x332c4f0400b85ee) (w 0x1d608f89e080e7 0x278203bc2f70d49 0x9344f0407b824e 0x6e00d89e080ff)) (q (w 0x38d2031c0630209 0x17e02f83c50042 0x281a044c0011395 0x1f40cc408d8706) (w 0x1ef4450852480fb 0x285c12382ac811f 0x24e10589b28123 0x26ca04ac5b71365)))) (q (q (q (w 0x2f242e240138026 0x53a04bc6310c8a 0x180433640998692 0x1f438d409b8b1e) (w 0x3d44d940a3871a 0x2a600a8cea814b 0xc4fa80fd1461 0x1ba001c00913ea)) (q (w 0xa740a8406f918a 0x732056c3ef07e2 0x1b0436b851f0e22 0x2ce0dd86568163) (w 0x300a05ac29d0d51 0x55438d80270f4a 0x9e076840112ae 0x353c03d80b100cd))) (q (q (w 0x142c3de86430b1e 0x17f45188a3b1332 0x1fa417f88bb0bd6 0x1c7c1538caf1a3a) (w 0x19544d9407b8e4a 0x2e6004826e8163 0x28c2051c60f0145 0x1d4a05dc7c505fe)) (q (w 0x101c03140bd83e2 0x96c5a640638f82 0xabc43f40c18d96 0x33408085f1135e) (w 0x26ca061c383041a 0x5ac02f40c7835e 0x294202fc7c10b8e 0x132405c40c98bb2))))))) (q (q (q (q (q (q (w 0x3364ba852e8197 0x2942008c0111365 0x158c4b140cf8bd2 0x3560658a1a81a3) (w 0x1aa06bc001195d 0x3474112406b838e 0x1d61cd807481b7 0x2a7a06fc3ff0361)) (q (w 0x1f0406840e1900a 0x38e230822081a3 0x2b2073c6c10d15 0x1f5406140ad8d8e) (w 0x3a623085e68187 0x1ba075c45d0385 0xe5c05b406f88c2 0x3b63008aec816f))) (q (q (w 0x2942078c7d914a1 0x1ffc52840f38ffa 0x3de36d8a5081eb 0x294207cc4b714a1) (w 0x156c52840fb894e 0x41e25e8a50820b 0x2942085c4af14a1 0x64c52841138962)) (q (w 0x4763058a50822f 0x294208fc82b14a1 0x20a45284123904e 0x49e4178a50824b) (w 0x19c2095c8130f09 0x5a44d9412f9026 0x4de0c589b2826b 0x26ca09cc1651365)))) (q (q (q (w 0x19744d9413d82da 0xc601889b28283 0x26ca06cc0d91365 0x80c4d9414388ea) (w 0x52e10089b2828f 0x26ca0a7c2071365 0xf44d940e581ca 0x14e02989b2807b)) (q (w 0x26ca0a8c1f71365 0x16fc4d941538ca2 0x56e0fc89b282af 0x26ca0b0c1a91365) (w 0x5e40ba41658356 0xae0bc802a82cf 0x196433c815b0101 0x12c072815482b7))) (q (q (w 0x16e09a805a8097 0x3572093c195024d 0x10e209aca9715f6 0x4401d8075027a) (w 0x2f2404a85c48023 0x1d607c81228077 0x1b9a058c0b110f5 0x1702043c247010e)) (q (w 0x2542e341699792 0x10da0b5c5b31792 0x592024c1650092 0x324076416d80a6) (w 0x186438d40ed81e2 0x5ce53288b282e3 0x5d605780850249 0x5de3df8d1d0541))))) (q (q (q (q (w 0x5e6089810b0101 0x1d20bdc0f70245 0x3c40c44075815e 0x25402f40f18192) (w 0x31a02fc0a51216 0x13da01ec03d01ca 0xd2052c085022e 0x39609184f7020a)) (q (w 0x3c20bec7c11c45 0x3c63e287c70a3e 0xdc4a281070429 0x2b20aac04b02aa) (w 0x2b60a58081020e 0x8fa02cc05907dd 0x1cc0a8814f00ae 0x50401880c680e7))) (q (q (w 0x17e2d7805e8063 0x66a03ec60f00f9 0x2663248b570132 0x5d201bc391006d) (w 0x3241554107819e 0x13421b41418c0a 0x4f40b68165054a 0x461cd8010809b)) (q (w 0x52e3a287430995 0x49427a811d00ad 0x12609c804882cb 0x13cc09cc11300ad) (w 0x454076417f89f2 0x606088805681db 0x19640a680c9188d 0x1d60848074829b)))) (q (q (q (w 0x616348810f0ea5 0x10ea0c3c11913e9 0x42403a80f900b2 0xaa46434059815e) (w 0x37a451d40758f12 0x1c9c4ae8a0701da 0x28ea076c0b91492 0x1c9c3f38c2701e2)) (q (w 0x2e407689991492 0x1d5c36240ed8112 0x1ce200807281e3 0x3e602b811d0cb1) (w 0x194c0b0852b0299 0x45c2d98bc90076 0x53604a80ed0126 0x1044038813909f1))) (q (q (w 0x4c02f8117029a 0x26202fc0ed0126 0x1c60a18a2f080e 0x26604081050245) (w 0xec329852b017d 0x24c2d98bc90802 0x5e40724139812a 0x4340b340e581ee)) (q (w 0xe545de8059020e 0x2bc01580770212 0x100404284f709e6 0x56a015c1170c92) (w 0x5b406c8145093a 0x10440018053018e 0x5e4085805709f2 0xf2408b80fb0226)))))) (q (q (q (q (q (w 0x196202cc0130126 0x15c08e8003060a 0x24c08b805909ea 0x17c52480890026) (w 0x17c00480ed0792 0x160433b40598792 0x19640648a3a80bf 0xadc07e8ae10bd6)) (q (w 0x27d439381170992 0x19244cc40779462 0x3b4524807701b3 0x5c07840778112) (w 0x92c45b813105be 0x6e410f807904f6 0x2df43be849502b2 0x214c54484230842))) (q (q (w 0x233c3fb8a9717fe 0xe0c0488a171192 0x5e404189f508c6 0x1f2c264848101f6) (w 0x3cc0c240178e4e 0x172c02780430aa2 0x16040288677014e 0x172c09d4043822e)) (q (w 0x1ec40798551081e 0x10c04c404f8f3e 0x10e08b84f501ee 0x1b0c3e985d1066d) (w 0x33c51d804f0086 0x31dc39387cb0192 0x43c2a840439536 0x19642e586351c56)))) (q (q (q (w 0x474021404f823e 0x23242d98117009e 0x13d40e38091142e 0x45c27b8411022e) (w 0x3641e4801713ea 0x292402c80ed00ee 0x7fc08e804e8087 0x31dc2f5804300ae)) (q (w 0x3b408b8a49002e 0x5e044807700b2 0x45c324840702fd 0x3b400b8999001e) (w 0x3cc0878122801f 0x1694518401781ee 0x3a42308c77010e 0x27d4393875d0706))) (q (q (w 0xc33b40439492 0xe0bc81170b02 0x38c001807d13e9 0x292439380ed02f2) (w 0x10a001c00f1332 0x33c0dd40438012 0x18c432980518cb2 0x45c1f080e9002e)) (q (w 0x1662d986490e4e 0x1adc08e80c90241 0x45c4fa804f00c6 0x16cc07686490792) (w 0x2924076804300b2 0x22400780031332 0x3e0428a068007 0x15c27b8401140d))))) (q (q (q (q (w 0x10e3248117023a 0x7402386b30e35 0x5d405287b301e6 0x10c08f8a070802) (w 0x3b40078649022e 0x24c00984f48087 0xc0218998808f 0xc00780ec8087)) (q (w 0x16603889e4801f 0x281c09c8be91461 0x18c42f586590192 0x45c2308c650fda) (w 0x1c9c07686490eba 0x27d2031ca490486 0x16420084f30286 0x1924001811700c6))) (q (q (w 0x166007804301da 0x27c00480ef017d 0x226c1a381110102 0xac27b838d03be) (w 0x16450380af0802 0x10c0018117001e 0x266404480ed0c92 0x3e2f5869e8007)) (q (w 0x10e0828e2b140d 0x31dc51885eb009d 0x28ea02cc7270f86 0x2402785ff1bbe) (w 0x13e503805913ea 0x324643872700d9 0x281a031c08500b3 0x18c007872715c2)))) (q (q (q (w 0x3e08b808502f2 0x13a02cc0591491 0x47c021872d0e4e 0x292408b800f00b2) (w 0x69451d400f81da 0xc52480c90e4e 0x28c42e580b28087 0x1fb42a885eb0bf6)) (q (w 0x5d407980f50e4e 0x3b40078043022e 0xe0448a490006 0x14c0b68647018d) (w 0xe0008002801f 0x26fa021c10502f5 0x292406a80030116 0x1c9c287404f8196))) (q (q (w 0x398a029c9bf1492 0xe341fe80ef0646 0x263439380530252 0x13c0018a49137e) (w 0x1c9c05487e680a7 0x1f9c3c883f280b3 0x18e52487271abe 0x1640318119130d)) (q (w 0x1f9a02cc04f1492 0x4fc1f8406380ea 0x33447b89e70902 0xe34485802104ae) (w 0x3bc716817d07fa 0x2b40aa40218f82 0x37b45d380eb0bd6 0x1c9c01083630eba)))))))) (q (q (q (q (q (q (q (w 0x17407783fd1c5a 0x1f0402980031492 0x384c1c680af009e 0x1f9a010c99900b2) (w 0x84044404f81ae 0x8473a80028043 0x8600080891492 0xda029c39d00b5)) (q (w 0x2430780650096 0x51c0a18a2f077a 0x5e201bc021080e 0x12e27884f9029e) (w 0x1660bc815109e5 0x2924044872701c5 0x1194031405b93ea 0xdc077860f0146))) (q (q (w 0x1c9c15380690042 0x1f04524875d0112 0x266201bc05b0012 0x22439380371a16) (w 0x1ca01bc0031492 0x43c354405b8026 0x22202ec0f70d22 0x15a031ca49030e)) (q (w 0x4c025801d00b2 0x16609b84368097 0x244cc87c10035 0x6e010803700c6) (w 0xc2fe8e710111 0x1f1402740038036 0xd5409540038006 0x6e265814b0b32)))) (q (q (q (w 0x860408259086d 0xde06e810d0205 0x15a027c00913e9 0xca024c0130092) (w 0xa94040825900b2 0x4c0a8814f00ae 0xc01483448067 0x1b0400d402993ea)) (q (w 0x1660018d1d0d06 0x266400180ef0949 0xa014c02913ea 0x3d4083406381be) (w 0x1ef40014065822e 0x1b6285800280d3 0xa038ca610005 0xb400140738de2))) (q (q (w 0xfe01f8002805b 0xa03ac84f0005 0x16ec001406180c2 0x1e6679800280ef) (w 0xa03ece470005 0x1ba400140838e56 0x22e3608002810f 0xa048cd1d0005)) (q (w 0x39c00140998d3a 0x28e0c18002813f 0xa053c6830005 0x36c00140ad82de) (w 0x2ce3368002815f 0xa00cc0190005 0x52400140bf8446 0x3260f78002818f))))) (q (q (q (q (w 0xa03fc07f0005 0x78400140cb8452 0x7e00f8002819b 0xa04dc09b0005) (w 0x304001408f811e 0xe0bb80028183 0xc06887470089 0x30405780cb1c6a)) (q (w 0x1a405380870116 0x28a001c02913ea 0xb401f855102e6 0x2b2014c0a700b2) (w 0x1d54053402d900a 0xe9453e896f0a8a 0x21c11a8461011a 0x22ca014c0290006))) (q (q (w 0x1094318825500e2 0x3354058404580d2 0x32038cbc900d2 0x1642a88a0f00a6) (w 0x38d403880450896 0x32400f80130062 0x51c5e486970706 0x5a2018c23503e6)) (q (w 0x11842128a3b0c62 0x21c11a81f30062 0xe0c01480690d2e 0x18c431940318006) (w 0x38d40b58463084a 0x16cc03480c9003e 0x25bc00c4045846a 0x38145f6871f14fa)))) (q (q (q (w 0x21c11a804508c2 0xa400183830062 0x66001809d140e 0x29942c785430135) (w 0x2f402e40298bd6 0x1cc20780f3021e 0x334048806900c2 0x5401487e88063)) (q (w 0x28c01840298006 0x21c01480190116 0x1ec42c080e4808b 0x25404980bf0ca6) (w 0x2b82029c5af022e 0x17d40808135025a 0x2244cc8a3b018a 0x1e5c28d8053002a))) (q (q (w 0x3dc048808b0282 0x23445b988c9152e 0x104411a8bed0002 0xe8413783a10002) (w 0x1140148087140e 0x28ea014c0030032 0x38142fa871f0036 0x266404880a71166)) (q (w 0x19403080a68037 0xc00d80290b12 0xa022c003013a 0x24c32940538b12) (w 0x1f42b3802f0d02 0x16bc005855100ce 0x45c00b80a7010e 0x18c00d8065010a)))))) (q (q (q (q (q (w 0xc02983a10052 0x2664001809d008a 0x43c09387948017 0x1ec4e1401b8212) (w 0xa60038e051176 0x28c03f402f8f8a 0x24401785b300da 0xbe00c800b0f22)) (q (w 0x1f1400587910051 0x2c0405b800c8053 0x151470289690e3e 0x192401380a70eaa) (w 0x1b1c01485b3006e 0x1fc43e2800b0802 0x64001802f08c2 0x96012800a8033))) (q (q (w 0x64013c09d0005 0x3406e80b28033 0xc4064801f0b22 0x2c307808b010e) (w 0x3ec0e381648053 0xa2017c1170212 0x1d400640298032 0x1a42c880e1005a)) (q (w 0x31c3dc801a801b 0x1e5c03b851f0166 0x22c0438097046a 0x244036860f014e) (w 0x22200dc0f70016 0x6a016ca07174a 0x3ec00184610002 0x2fb200dc0290032)))) (q (q (q (w 0x57a00ac015164a 0x1d5411a88111572 0x183c0538087012e 0xc230800b00da) (w 0x6e01380290036 0x154404085cb0155 0x5c0928043023a 0x42408b864901f6)) (q (w 0x2c07b85b3001a 0x641d0826f0122 0x202006c0030036 0x1ec40bc811d0086) (w 0x16cc05f805f0cb2 0x2b2c0058649022e 0x8d40af8a7d12de 0x118405380870eaa))) (q (q (w 0xc6045805c804f 0x3400180270051 0xc04e80190036 0x2cc0998776801b) (w 0x1040118e3509de 0x29c04380c9003e 0x6e00584010c1e 0x3400587910d09)) (q (w 0xac077808e803f 0x5c207803b0036 0x7c2d98065022e 0x9400c800b010a) (w 0xe001809d001a 0x53c0a882a50041 0x2ea005c13d009a 0xc004400d8006))))) (q (q (q (q (w 0x6e0018a308033 0x154019800b00c1 0x132407e8a170756 0x2a417f801a8017) (w 0xa64705401f8032 0x20c26580790022 0x1cba008c0910116 0xa1c51486d70a3e)) (q (w 0x28344c787f1092e 0x27a2010c0030122 0x8e00180d502c6 0x2e2012c2db1331) (w 0xa1c51440278006 0x122014c9fd131e 0xa402a80fd09be 0x1324001806b0022))) (q (q (w 0x844fe40118126 0x260a010c08b0006 0x8407e811b05b6 0x24c26480030022) (w 0x7c000841113ea 0x28ec0d18a868023 0x145e28c7b0b4e 0x4c005844b092e)) (q (w 0x2d5c50380031462 0x7c00889f50116 0x27d4012801a800b 0x28ec07f80988017) (w 0x83463d897b002a 0x281c1208e0500de 0x28c43f8808d0112 0x27d40058b570006)))) (q (q (q (w 0x16054801f000a 0x16002809d0045 0x11a008c0bd0061 0x474007805702f2) (w 0x3e0098093022e 0x196200ac003009d 0x3e0498117001e 0x43c079803f0021)) (q (w 0x55c2a840118122 0x2d5c007402182a6 0x12c20880110042 0x24c08b80f7005e) (w 0x5c028400f803e 0x26642408b570cee 0x1fb410680c316fa 0x2a5c0a08a3b0bde))) (q (q (w 0x224503802d1192 0x2442308a3101fa 0x24c08b84c90006 0x400f800f0116) (w 0x60138015000a 0x1fc45188b5f140d 0x1600a80010006 0x24451d808b0281)) (q (w 0x313c0ae88c9152e 0x281c00d84630706 0x7c0008015000a 0x2d2000c0030012) (w 0x163638091020a 0x4543048b010131 0x31644bb8b5112d2 0x18f4097805b08c2))))))) (q (q (q (q (w 0x1c001801b0bee 0x1fc43e2800b0002 0x740b8400993ea 0x6a007c4c900aa) (w 0x4004809f0142 0xf400740098016 0x18f40448c590026 0x132400d80fd0bee)) (q (w 0x17a008c9f5028e 0x16c00b80350042 0x1c0088117014a 0x1404281470802) (w 0x2c00080090116 0x18f462c80888013 0x3602008ca310bee 0x28c400780550302))) (q (q (w 0x192420084c90006 0x2b4451d400f96ae 0x192c4bb896f0072 0x3c22f8a3101a6) (w 0xc006809f13ea 0x3600480010016 0x3e2007c5f71891 0x3c08b80a516ae)) (q (w 0x100404580051592 0x34c32584c901fa 0x1623180031462 0xc00280110055) (w 0x2400689f5000e 0xc05c800b0002 0x448d5f0032 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h56 h58 h60 h64 h100 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have good : Claims4 f s2391714 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3144 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z795,Z4043,Z795,Z795⟩,Z1426,(R u100 Z2251 100)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3433,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z932,Z1553,Z2427⟩,⟨⟨Z503,Z3649,Z503,Z503⟩,Z1101,(R (R Z1734 u33 33) u36 36),Z2598⟩,⟨⟨Z662,Z3939,Z662,Z662⟩,Z1235,(R u100 Z2055 100),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3247,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z833,Z4073,Z833,Z833⟩,Z1469,(R u101 Z2307 101)⟩,⟨⟨(R u71 Z367 71),Z3488,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z966 u67 67),Z1580,Z2464⟩,⟨⟨(R Z545 u67 67),Z3713,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1122,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u60 Z2649 60)⟩,⟨⟨Z697,Z3962,Z697,Z697⟩,Z1288,Z2121,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3321,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z875,Z4148,Z875,Z875⟩,Z1502,(R u62 Z2343 62)⟩,⟨⟨Z446,Z3531,Z446,Z446⟩,Z1001,Z1600,Z2488⟩,⟨⟨Z585,Z3778,Z585,Z585⟩,(R u7 Z1148 7),(R u100 Z1870 100),Z2722⟩,⟨⟨(R u7 Z725 7),Z3990,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1337,Z2163,(R u121 Z2982 121)⟩⟩,⟨⟨⟨Z285,Z3373,Z285,Z285⟩,Z903,(R u62 Z1518 62),(R Z2378 u126 126)⟩,⟨⟨Z473,Z3591,Z473,Z473⟩,(R Z1049 u5 5),Z1644,(R Z2563 u58 58)⟩,⟨⟨(R Z625 u5 5),Z3854,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1187,Z1931,(R u62 Z2773 62)⟩,⟨⟨Z768,(R (R Z4013 u56 56) u120 120),Z768,Z768⟩,Z1375,Z2217,(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z799,Z4049,Z799,Z799⟩,Z1434,(R u100 Z2258 100)⟩,⟨⟨(R u7 Z340 7),Z3443,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z943 u3 3),Z1557,(R Z2434 u103 103)⟩,⟨⟨(R Z519 u3 3),Z3665,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1105,(R u100 Z1751 100),Z2616⟩,⟨⟨Z679,Z3943,Z679,Z679⟩,(R u57 Z1245 57),(R u57 Z2070 57),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3260,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z847 65),Z4132,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1479,(R u101 Z2317 101)⟩,⟨⟨(R u1 Z389 1),Z3505,(R u1 Z389 1),(R u1 Z389 1)⟩,Z971,Z1584,Z2472⟩,⟨⟨Z559,Z3722,Z559,Z559⟩,Z1126,(R u100 Z1856 100),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨Z701,Z3971,Z701,Z701⟩,(R (R Z1312 u28 28) u58 58),(R Z2138 u58 58),(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z181,Z3326,Z181,Z181⟩,⟨Z881,(R (R Z4154 u56 56) u120 120),Z881,Z881⟩,Z1506,Z2347⟩,⟨⟨Z454,Z3563,Z454,Z454⟩,Z1009,Z1606,(R u121 Z2519 121)⟩,⟨⟨Z592,Z3795,Z592,Z592⟩,(R u71 Z1163 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z740 71),Z3994,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1341,Z2167,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨Z291,Z3385,Z291,Z291⟩,Z907,Z1528,Z2382⟩,⟨⟨Z479,Z3610,Z479,Z479⟩,Z1060,Z1650,Z2577⟩,⟨⟨Z631,Z3873,Z631,Z631⟩,(R Z1205 u56 56),(R u101 Z1936 101),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨Z772,Z4019,Z772,Z772⟩,Z1385,Z2221,(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z803,Z4058,Z803,Z803⟩,(R Z1444 u124 124),(R u100 Z2267 100)⟩,⟨⟨(R u7 Z344 7),Z3452,(R u7 Z344 7),(R u7 Z344 7)⟩,Z948,Z1562,Z2448⟩,⟨⟨Z525,Z3675,Z525,Z525⟩,Z1109,Z1755,Z2632⟩,⟨⟨Z683,Z3952,Z683,Z683⟩,(R u121 Z1270 121),(R u121 Z2096 121),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3300,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z856 65),(R (R Z4136 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1494,Z2329⟩,⟨⟨(R u65 Z421 65),Z3515,(R u65 Z421 65),(R u65 Z421 65)⟩,Z989,Z1589,Z2477⟩,⟨⟨(R Z572 u28 28),Z3753,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u7 Z1132 7),(R u100 Z1860 100),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z707 7),Z3975,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1325,(R Z2143 u58 58),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3333,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z891,(R (R Z4164 u56 56) u120 120),Z891,Z891⟩,(R u62 Z1510 62),Z2356⟩,⟨⟨Z458,Z3569,Z458,Z458⟩,Z1020,(R Z1630 u64 64),(R u121 Z2532 121)⟩,⟨⟨Z596,Z3820,Z596,Z596⟩,(R u71 Z1171 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z748 71),Z4000,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1362 u28 28),Z2172,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3397,(R Z296 u69 69),(R Z296 u69 69)⟩,Z911,Z1534,(R Z2408 u39 39)⟩,⟨⟨Z483,Z3615,Z483,Z483⟩,(R Z1072 u69 69),Z1654,Z2588⟩,⟨⟨Z641,Z3877,Z641,Z641⟩,Z1213,(R u101 Z1940 101),Z2806⟩,⟨⟨Z778,Z4028,Z778,Z778⟩,Z1390,Z2227,(R u62 (R u57 Z3106 57) 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3234 u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,Z4064,Z811,Z811⟩,Z1450,(R u37 Z2291 37)⟩,⟨⟨(R u71 Z363 71),Z3458,(R u71 Z363 71),(R u71 Z363 71)⟩,Z956,Z1568,(R Z2460 u64 64)⟩,⟨⟨Z535,Z3707,Z535,Z535⟩,Z1115,(R Z1763 u97 97),Z2642⟩,⟨⟨Z687,(R (R Z3956 u56 56) u120 120),Z687,Z687⟩,(R u121 Z1277 121),(R u121 Z2109 121),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z152,Z3317,Z152,Z152⟩,⟨Z866,Z4142,Z866,Z866⟩,Z1498,(R u62 Z2339 62)⟩,⟨⟨Z436,Z3525,Z436,Z436⟩,(R Z996 u28 28),Z1594,Z2484⟩,⟨⟨Z576,Z3762,Z576,Z576⟩,(R u7 Z1141 7),(R u100 Z1866 100),(R u37 Z2708 37)⟩,⟨⟨(R u7 Z716 7),Z3981,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1333,Z2150,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z262,Z3341,Z262,Z262⟩,Z897,Z1514,Z2368⟩,⟨⟨Z467,Z3575,Z467,Z467⟩,Z1028,Z1635,Z2544⟩,⟨⟨Z605,Z3825,Z605,Z605⟩,Z1177,(R u37 Z1911 37),(R u62 Z2762 62)⟩,⟨⟨Z758,Z4009,Z758,Z758⟩,(R Z1366 u28 28),Z2191,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3427,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z917,Z1543,Z2415⟩,⟨⟨Z487,Z3620,Z487,Z487⟩,Z1089,Z1658,Z2592⟩,⟨⟨Z652,Z3881,Z652,Z652⟩,Z1225,(R (R (R Z2034 u36 36) u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,⟨⟨Z788,Z4034,Z788,Z788⟩,Z1421,Z2236,(R u57 Z3116 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3149 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z796,Z4044,Z796,Z796⟩,Z1428,Z2253⟩,⟨⟨Z334,Z3434,Z334,Z334⟩,(R Z938 u3 3),Z1554,(R Z2430 u103 103)⟩,⟨⟨Z512,Z3651,Z512,Z512⟩,Z1102,(R (R Z1735 u33 33) u36 36),Z2601⟩,⟨⟨Z663,Z3940,Z663,Z663⟩,(R u57 Z1239 57),(R (R Z2061 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3253,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),Z4074,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1470,(R u101 Z2310 101)⟩,⟨⟨(R u71 Z368 71),Z3500,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z968 u67 67),Z1581,Z2465⟩,⟨⟨Z546,Z3715,Z546,Z546⟩,Z1123,(R u100 Z1845 100),Z2651⟩,⟨⟨Z698,Z3963,Z698,Z698⟩,(R Z1309 u28 28),Z2126,(R u121 Z2933 121)⟩⟩,⟨⟨⟨Z178,Z3322,Z178,Z178⟩,⟨Z877,(R (R Z4149 u56 56) u120 120),Z877,Z877⟩,Z1503,Z2344⟩,⟨⟨Z450,Z3534,Z450,Z450⟩,Z1003,Z1603,(R u57 Z2490 57)⟩,⟨⟨Z586,Z3780,Z586,Z586⟩,(R u7 Z1149 7),(R u37 Z1875 37),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z733 71),Z3991,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1338,Z2164,Z2999⟩⟩,⟨⟨⟨Z287,Z3380,Z287,Z287⟩,Z904,(R u62 Z1519 62),(R Z2379 u126 126)⟩,⟨⟨Z476,Z3593,Z476,Z476⟩,Z1051,Z1645,(R Z2565 u58 58)⟩,⟨⟨Z626,Z3861,Z626,Z626⟩,Z1193,(R u101 Z1932 101),(R Z2776 u56 56)⟩,⟨⟨Z769,Z4016,Z769,Z769⟩,Z1378,Z2218,(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z800,Z4050,Z800,Z800⟩,Z1437,(R u100 Z2260 100)⟩,⟨⟨(R u7 Z341 7),Z3445,(R u7 Z341 7),(R u7 Z341 7)⟩,Z944,Z1558,Z2435⟩,⟨⟨Z520,Z3666,Z520,Z520⟩,Z1106,(R u100 Z1752 100),Z2618⟩,⟨⟨Z680,Z3944,Z680,Z680⟩,(R u57 Z1248 57),(R u57 Z2074 57),(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3261,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),Z4133,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1481,(R u101 Z2320 101)⟩,⟨⟨(R u1 Z398 1),Z3506,(R u1 Z398 1),(R u1 Z398 1)⟩,Z977,Z1585,Z2473⟩,⟨⟨(R Z569 u28 28),Z3739,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1127,(R u100 Z1857 100),(R u100 Z2676 100)⟩,⟨⟨Z702,Z3972,Z702,Z702⟩,(R Z1313 u58 58),(R Z2140 u58 58),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3327,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z882,Z4157,Z882,Z882⟩,(R u62 Z1507 62),(R u62 Z2348 62)⟩,⟨⟨Z455,Z3564,Z455,Z455⟩,Z1017,(R Z1627 u28 28),(R u121 Z2523 121)⟩,⟨⟨Z593,Z3799,Z593,Z593⟩,(R u71 Z1165 71),(R u101 Z1891 101),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z742 71),(R (R Z3995 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1355,Z2168,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨Z293,Z3386,Z293,Z293⟩,Z908,Z1529,Z2388⟩,⟨⟨Z480,Z3611,Z480,Z480⟩,Z1062,Z1651,Z2578⟩,⟨⟨Z632,Z3874,Z632,Z632⟩,(R Z1206 u56 56),(R u101 Z1937 101),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨Z774,Z4025,Z774,Z774⟩,Z1387,Z2223,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3211,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z804,Z4059,Z804,Z804⟩,(R Z1445 u124 124),(R u37 Z2278 37)⟩,⟨⟨Z360,Z3454,Z360,Z360⟩,Z950,Z1563,(R Z2456 u64 64)⟩,⟨⟨Z526,Z3689,Z526,Z526⟩,Z1110,Z1756,Z2633⟩,⟨⟨Z684,Z3953,Z684,Z684⟩,(R u121 Z1271 121),(R u121 Z2100 121),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3311 u120 120) u124 124) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z859,Z4139,Z859,Z859⟩,Z1495,Z2330⟩,⟨⟨(R u65 Z424 65),Z3519,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z991 u28 28),Z1590,Z2480⟩,⟨⟨Z573,Z3754,Z573,Z573⟩,(R u7 Z1135 7),(R u100 Z1863 100),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u7 Z710 7),(R (R Z3976 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1328,Z2144,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3335,(R u100 Z186 100),(R u100 Z186 100)⟩,Z892,Z1511,Z2359⟩,⟨⟨Z459,Z3570,Z459,Z459⟩,Z1021,(R (R Z1631 u28 28) u64 64),(R Z2537 u97 97)⟩,⟨⟨Z597,Z3821,Z597,Z597⟩,(R u71 Z1172 71),Z1905,Z2748⟩,⟨⟨(R u71 Z749 71),Z4001,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1363 u28 28),Z2174,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3412,(R Z298 u69 69),(R Z298 u69 69)⟩,Z913,Z1537,Z2409⟩,⟨⟨Z484,Z3616,Z484,Z484⟩,(R Z1073 u69 69),Z1655,Z2589⟩,⟨⟨Z644,Z3878,Z644,Z644⟩,Z1219,(R u101 Z1941 101),Z2817⟩,⟨⟨Z780,Z4029,Z780,Z780⟩,Z1391,(R u60 Z2229 60),(R u62 (R u57 Z3110 57) 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3235 u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),Z4070,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1455,(R u37 Z2294 37)⟩,⟨⟨(R u71 Z364 71),Z3469,(R u71 Z364 71),(R u71 Z364 71)⟩,Z958,Z1569,(R Z2461 u64 64)⟩,⟨⟨Z538,Z3708,Z538,Z538⟩,Z1117,Z1765,Z2644⟩,⟨⟨Z688,Z3959,Z688,Z688⟩,(R u121 Z1279 121),(R Z2112 u97 97),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨Z153,Z3318,Z153,Z153⟩,⟨Z869,(R (R Z4143 u56 56) u120 120),Z869,Z869⟩,Z1499,Z2340⟩,⟨⟨Z440,Z3527,Z440,Z440⟩,Z997,Z1595,Z2485⟩,⟨⟨Z577,Z3763,Z577,Z577⟩,(R u7 Z1143 7),(R u100 Z1867 100),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z719 7),Z3982,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1334,Z2152,(R u121 Z2945 121)⟩⟩,⟨⟨⟨Z264,Z3351,Z264,Z264⟩,Z899,(R u62 Z1515 62),Z2370⟩,⟨⟨Z469,Z3578,Z469,Z469⟩,Z1032,Z1638,Z2553⟩,⟨⟨Z609,Z3830,Z609,Z609⟩,Z1182,(R u37 Z1912 37),(R u62 Z2770 62)⟩,⟨⟨Z759,Z4010,Z759,Z759⟩,Z1367,Z2193,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3428,(R u71 Z320 71),(R u71 Z320 71)⟩,Z919,(R Z1550 u126 126),Z2418⟩,⟨⟨Z490,Z3632,Z490,Z490⟩,Z1097,Z1712,Z2593⟩,⟨⟨Z656,Z3882,Z656,Z656⟩,(R Z1231 u120 120),(R u100 Z2048 100),Z2843⟩,⟨⟨Z790,Z4035,Z790,Z790⟩,Z1422,(R u60 Z2239 60),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z3150 121),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z797,Z4045,Z797,Z797⟩,Z1431,(R u100 Z2254 100)⟩,⟨⟨(R u7 Z336 7),Z3437,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z940 u3 3),Z1555,(R Z2432 u103 103)⟩,⟨⟨(R Z514 u3 3),Z3661,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1103,(R u100 Z1749 100),Z2610⟩,⟨⟨Z673,Z3941,Z673,Z673⟩,(R u57 Z1242 57),Z2064,(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3258,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),(R (R Z4075 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1472,(R u101 Z2311 101)⟩,⟨⟨(R u71 Z369 71),Z3501,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z969 u67 67),Z1582,Z2468⟩,⟨⟨Z550,Z3716,Z550,Z550⟩,Z1124,(R u100 Z1848 100),(R u60 Z2656 60)⟩,⟨⟨Z699,Z3964,Z699,Z699⟩,(R (R Z1310 u28 28) u58 58),Z2128,(R u121 Z2934 121)⟩⟩,⟨⟨⟨Z179,Z3324,Z179,Z179⟩,⟨Z878,Z4152,Z878,Z878⟩,(R u62 Z1504 62),(R u62 Z2345 62)⟩,⟨⟨Z452,Z3545,Z452,Z452⟩,Z1004,Z1604,(R u57 Z2493 57)⟩,⟨⟨Z588,Z3784,Z588,Z588⟩,(R u71 Z1158 71),(R u37 Z1876 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z736 71),Z3992,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1339,Z2165,(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨Z288,Z3382,Z288,Z288⟩,Z905,(R u62 Z1520 62),(R Z2380 u126 126)⟩,⟨⟨Z477,Z3596,Z477,Z477⟩,Z1054,Z1646,(R Z2566 u58 58)⟩,⟨⟨Z628,Z3866,Z628,Z628⟩,Z1196,(R u101 Z1933 101),Z2786⟩,⟨⟨Z770,Z4017,Z770,Z770⟩,Z1381,Z2219,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z801,Z4056,Z801,Z801⟩,(R Z1442 u124 124),Z2262⟩,⟨⟨(R u7 Z342 7),Z3446,(R u7 Z342 7),(R u7 Z342 7)⟩,Z945,Z1559,Z2436⟩,⟨⟨Z522,Z3668,Z522,Z522⟩,Z1107,(R u100 Z1753 100),Z2619⟩,⟨⟨Z681,Z3945,Z681,Z681⟩,(R u121 Z1265 121),(R Z2086 u33 33),(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3262,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),Z4134,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1487,(R u101 Z2322 101)⟩,⟨⟨(R u65 Z415 65),Z3509,(R u65 Z415 65),(R u65 Z415 65)⟩,Z980,Z1586,Z2475⟩,⟨⟨(R Z570 u28 28),Z3746,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1128,(R u100 Z1858 100),Z2677⟩,⟨⟨Z703,Z3973,Z703,Z703⟩,(R (R Z1314 u28 28) u58 58),(R Z2141 u58 58),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3328,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z884,(R (R Z4158 u56 56) u120 120),Z884,Z884⟩,Z1508,(R u62 Z2349 62)⟩,⟨⟨Z456,Z3566,Z456,Z456⟩,Z1018,(R (R Z1628 u28 28) u64 64),(R u121 Z2525 121)⟩,⟨⟨Z594,Z3801,Z594,Z594⟩,(R u71 Z1167 71),(R u101 Z1892 101),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z745 71),Z3998,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1358,Z2169,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3388,(R Z294 u69 69),(R Z294 u69 69)⟩,Z909,Z1531,Z2392⟩,⟨⟨Z481,Z3613,Z481,Z481⟩,Z1064,Z1652,Z2586⟩,⟨⟨Z635,Z3875,Z635,Z635⟩,Z1209,(R u101 Z1938 101),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z775,Z4026,Z775,Z775⟩,Z1388,Z2224,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3232 u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z805,Z4060,Z805,Z805⟩,(R Z1446 u124 124),(R u37 Z2281 37)⟩,⟨⟨(R u71 Z361 71),Z3455,(R u71 Z361 71),(R u71 Z361 71)⟩,Z952,Z1564,(R Z2458 u64 64)⟩,⟨⟨Z529,Z3690,Z529,Z529⟩,Z1112,Z1757,Z2639⟩,⟨⟨Z685,Z3954,Z685,Z685⟩,(R u121 Z1274 121),(R u121 Z2102 121),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z87,(R (R (R Z3312 u120 120) u124 124) u126 126),Z87,Z87⟩,⟨Z864,Z4140,Z864,Z864⟩,Z1496,(R u62 Z2332 62)⟩,⟨⟨(R u65 Z427 65),Z3522,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z992 u28 28),Z1591,Z2482⟩,⟨⟨Z574,Z3756,Z574,Z574⟩,(R u7 Z1137 7),(R u100 Z1864 100),Z2700⟩,⟨⟨(R u7 Z713 7),Z3979,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1330,Z2145,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3337,(R u100 Z187 100),(R u100 Z187 100)⟩,Z894,Z1512,Z2362⟩,⟨⟨Z460,Z3572,Z460,Z460⟩,Z1022,(R (R Z1632 u28 28) u64 64),Z2541⟩,⟨⟨Z598,Z3823,Z598,Z598⟩,(R u71 Z1174 71),(R u37 Z1906 37),Z2753⟩,⟨⟨(R u71 Z751 71),Z4002,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1364 u28 28),Z2177,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3424,(R u7 Z304 7),(R u7 Z304 7)⟩,Z914,Z1538,Z2411⟩,⟨⟨Z485,Z3618,Z485,Z485⟩,(R Z1075 u69 69),Z1656,Z2590⟩,⟨⟨(R Z647 u69 69),Z3879,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1220,Z1957,Z2824⟩,⟨⟨Z785,(R (R Z4030 u56 56) u120 120),Z785,Z785⟩,Z1392,(R u60 Z2233 60),(R u62 (R u57 Z3111 57) 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3236 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z821 1),Z4071,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1461,Z2299⟩,⟨⟨(R u71 Z365 71),Z3481,(R u71 Z365 71),(R u71 Z365 71)⟩,Z961,Z1577,Z2462⟩,⟨⟨(R Z540 u67 67),Z3710,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1120,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2646⟩,⟨⟨Z691,Z3960,Z691,Z691⟩,(R u121 Z1280 121),Z2117,(R u121 Z2930 121)⟩⟩,⟨⟨⟨Z155,Z3319,Z155,Z155⟩,⟨Z871,Z4146,Z871,Z871⟩,Z1500,(R u62 Z2341 62)⟩,⟨⟨Z443,Z3528,Z443,Z443⟩,Z999,Z1597,Z2486⟩,⟨⟨Z579,Z3775,Z579,Z579⟩,(R u7 Z1145 7),(R u100 Z1868 100),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z720 7),Z3983,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1335,Z2154,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3352,(R Z269 u5 5),(R Z269 u5 5)⟩,Z901,(R u62 Z1516 62),Z2373⟩,⟨⟨Z470,Z3579,Z470,Z470⟩,(R Z1044 u5 5),Z1639,Z2554⟩,⟨⟨(R Z620 u5 5),Z3833,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1183,(R u37 Z1913 37),(R u62 Z2771 62)⟩,⟨⟨Z761,Z4011,Z761,Z761⟩,Z1372,Z2194,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3430,(R u71 Z321 71),(R u71 Z321 71)⟩,Z922,(R Z1551 u126 126),Z2420⟩,⟨⟨Z491,Z3635,Z491,Z491⟩,Z1098,Z1730,Z2594⟩,⟨⟨Z659,Z3883,Z659,Z659⟩,(R Z1232 u120 120),(R u100 Z2050 100),Z2845⟩,⟨⟨Z791,Z4041,Z791,Z791⟩,Z1423,(R u60 Z2242 60),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u62 Z3166 62),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z798,(R (R Z4046 u56 56) u120 120),Z798,Z798⟩,Z1432,Z2256⟩,⟨⟨(R u7 Z339 7),Z3439,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z942 u3 3),Z1556,(R Z2433 u103 103)⟩,⟨⟨(R Z515 u3 3),Z3663,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1104,(R u100 Z1750 100),Z2615⟩,⟨⟨Z678,Z3942,Z678,Z678⟩,(R u57 Z1244 57),(R u57 Z2067 57),(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3259,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z845 65),Z4078,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1477,(R u101 Z2316 101)⟩,⟨⟨Z386,Z3503,Z386,Z386⟩,Z970,Z1583,Z2469⟩,⟨⟨Z553,Z3718,Z553,Z553⟩,Z1125,(R u100 Z1855 100),(R u60 Z2662 60)⟩,⟨⟨Z700,Z3965,Z700,Z700⟩,(R (R Z1311 u28 28) u58 58),Z2130,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3325,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z879,Z4153,Z879,Z879⟩,Z1505,(R u62 Z2346 62)⟩,⟨⟨Z453,Z3550,Z453,Z453⟩,Z1008,Z1605,(R u121 Z2516 121)⟩,⟨⟨Z591,Z3786,Z591,Z591⟩,(R u71 Z1161 71),(R u37 Z1885 37),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z739 71),Z3993,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1340,Z2166,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨Z290,Z3384,Z290,Z290⟩,Z906,Z1527,(R Z2381 u126 126)⟩,⟨⟨Z478,Z3609,Z478,Z478⟩,Z1058,Z1647,(R Z2567 u58 58)⟩,⟨⟨Z629,Z3868,Z629,Z629⟩,Z1199,(R u101 Z1934 101),Z2798⟩,⟨⟨Z771,Z4018,Z771,Z771⟩,Z1384,Z2220,(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u62 (R Z3183 u58 58) 62),Z35,Z35⟩,⟨Z802,Z4057,Z802,Z802⟩,(R Z1443 u124 124),(R u100 Z2264 100)⟩,⟨⟨(R u7 Z343 7),Z3449,(R u7 Z343 7),(R u7 Z343 7)⟩,Z947,Z1560,Z2442⟩,⟨⟨Z523,Z3670,Z523,Z523⟩,Z1108,(R u100 Z1754 100),Z2626⟩,⟨⟨Z682,Z3951,Z682,Z682⟩,(R u121 Z1268 121),(R u121 Z2093 121),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3263,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),Z4135,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1490,Z2325⟩,⟨⟨(R u65 Z418 65),Z3512,(R u65 Z418 65),(R u65 Z418 65)⟩,Z986,Z1588,Z2476⟩,⟨⟨(R Z571 u28 28),Z3752,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1129,(R u100 Z1859 100),(R u100 Z2683 100)⟩,⟨⟨Z704,Z3974,Z704,Z704⟩,Z1320,(R Z2142 u58 58),(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z184,Z3331,Z184,Z184⟩,⟨Z887,Z4161,Z887,Z887⟩,(R u62 Z1509 62),Z2351⟩,⟨⟨Z457,Z3568,Z457,Z457⟩,Z1019,(R (R Z1629 u28 28) u64 64),(R u121 Z2529 121)⟩,⟨⟨Z595,Z3810,Z595,Z595⟩,(R u71 Z1169 71),(R u101 Z1901 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z746 71),Z3999,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1361,Z2170,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3390,(R Z295 u69 69),(R Z295 u69 69)⟩,Z910,Z1532,(R Z2404 u39 39)⟩,⟨⟨Z482,Z3614,Z482,Z482⟩,Z1067,Z1653,Z2587⟩,⟨⟨Z637,Z3876,Z637,Z637⟩,Z1210,(R u101 Z1939 101),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨Z777,Z4027,Z777,Z777⟩,Z1389,(R u60 Z2226 60),Z3105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3233 u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z809,(R (R Z4061 u56 56) u120 120),Z809,Z809⟩,Z1447,(R u37 Z2285 37)⟩,⟨⟨(R u71 Z362 71),Z3456,(R u71 Z362 71),(R u71 Z362 71)⟩,Z954,Z1566,(R Z2459 u64 64)⟩,⟨⟨Z531,Z3699,Z531,Z531⟩,Z1113,Z1758,Z2641⟩,⟨⟨Z686,Z3955,Z686,Z686⟩,(R u121 Z1276 121),(R u121 Z2106 121),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3316 u120 120) u124 124) u126 126),Z141,Z141⟩,⟨Z865,Z4141,Z865,Z865⟩,Z1497,(R u62 Z2335 62)⟩,⟨⟨(R u65 Z431 65),Z3524,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z994 u28 28),Z1592,Z2483⟩,⟨⟨Z575,Z3759,Z575,Z575⟩,(R u7 Z1139 7),(R u100 Z1865 100),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z714 7),Z3980,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1331,Z2148,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3339,(R Z188 u67 67),(R Z188 u67 67)⟩,Z895,(R u62 Z1513 62),Z2366⟩,⟨⟨Z462,Z3574,Z462,Z462⟩,Z1023,Z1634,Z2542⟩,⟨⟨Z599,Z3824,Z599,Z599⟩,(R u71 Z1175 71),(R u37 Z1910 37),(R u62 Z2758 62)⟩,⟨⟨Z754,Z4008,Z754,Z754⟩,(R Z1365 u28 28),Z2189,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3425,(R u7 Z305 7),(R u7 Z305 7)⟩,Z915,Z1540,Z2414⟩,⟨⟨Z486,Z3619,Z486,Z486⟩,Z1076,Z1657,Z2591⟩,⟨⟨(R Z651 u69 69),Z3880,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1222,(R (R (R Z2032 u36 36) u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z787,Z4033,Z787,Z787⟩,Z1393,(R u60 Z2235 60),(R u62 (R u57 Z3112 57) 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3246,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z4072,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1467,(R u101 Z2304 101)⟩,⟨⟨(R u71 Z366 71),Z3486,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z964 u67 67),Z1579,Z2463⟩,⟨⟨(R Z541 u67 67),Z3712,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1121,(R u100 Z1799 100),Z2647⟩,⟨⟨Z694,Z3961,Z694,Z694⟩,Z1282,Z2118,(R u121 Z2931 121)⟩⟩,⟨⟨⟨Z158,Z3320,Z158,Z158⟩,⟨Z873,Z4147,Z873,Z873⟩,Z1501,Z2342⟩,⟨⟨Z444,Z3530,Z444,Z444⟩,Z1000,Z1598,Z2487⟩,⟨⟨Z583,Z3776,Z583,Z583⟩,(R u7 Z1146 7),(R u100 Z1869 100),(R u37 Z2719 37)⟩,⟨⟨(R u7 Z722 7),Z3984,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1336,Z2161,(R u121 Z2981 121)⟩⟩,⟨⟨⟨Z284,Z3372,Z284,Z284⟩,Z902,Z1517,(R Z2376 u126 126)⟩,⟨⟨Z472,Z3589,Z472,Z472⟩,(R Z1046 u5 5),Z1641,(R Z2562 u58 58)⟩,⟨⟨(R Z621 u5 5),Z3841,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1184,(R u37 Z1915 37),Z2772⟩,⟨⟨Z764,Z4012,Z764,Z764⟩,Z1373,Z2211,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3432,(R u71 Z330 71),(R u71 Z330 71)⟩,Z926,(R Z1552 u126 126),Z2424⟩,⟨⟨Z493,Z3644,Z493,Z493⟩,Z1099,Z1732,Z2597⟩,⟨⟨Z661,Z3886,Z661,Z661⟩,(R Z1233 u120 120),Z2052,Z2850⟩,⟨⟨Z794,Z4042,Z794,Z794⟩,Z1425,Z2250,(R u121 Z3143 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
