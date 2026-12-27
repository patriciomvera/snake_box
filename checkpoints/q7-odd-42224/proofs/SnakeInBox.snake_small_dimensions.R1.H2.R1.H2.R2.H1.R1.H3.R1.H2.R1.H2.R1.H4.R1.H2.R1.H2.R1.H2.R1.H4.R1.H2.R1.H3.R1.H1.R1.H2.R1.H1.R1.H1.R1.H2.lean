import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10201194520) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438613270563) (lf 778319) (lf 17114718443)) (node (node (lf 927837191354318982) (lf 116560447045686) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405347) (lf 48933972287513) (lf 17114816731)) (node (node (lf 120407194837147) (lf 14228774996) (lf 120407194837147) (lf 120407194837147)) (lf 16980123837) (lf 123710025162911) (lf 3424553)) (node (lf 8338730055520019054755) (lf 55531042054213) (lf 1071984270166769830) (lf 3506535))) (node (node (node (lf 13221601413) (lf 13423050824) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307651596) (lf 14027399313) (lf 130857723297968)) (node (node (lf 1269907) (lf 123157785346106) (lf 1269907) (lf 1269907)) (lf 1499191) (lf 136904298930377) (lf 140204578824415)) (node (node (lf 1302559) (lf 125358553464916) (lf 1302559) (lf 1302559)) (lf 69823350956087) (lf 123710025113761) (lf 3350935)) (node (lf 11342749829) (lf 98531217785703672605851654) (lf 16712016101) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 13087604776) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 12544200349672429731908) (lf 811059)) (node (node (lf 30238247673875) (lf 138551351017536) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558553) (lf 14698569883) (lf 3252619)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 140200551866543) (lf 15504023779) (lf 3195211)) (node (lf 100616656707747) (lf 8560262142083443769480) (lf 15906726059) (lf 12214919222))) (node (node (node (lf 112711552966797) (lf 109962706092076) (lf 112711552966797) (lf 112711552966797)) (lf 11879702701) (lf 122610110881991) (lf 7986798647)) (node (node (lf 18143619768329) (lf 2031811) (lf 18143619768329) (lf 18143619768329)) (lf 35738222026797) (lf 139103322218701) (lf 3326223)) (node (lf 123708011454621) (lf 869299194305052832) (lf 130307766132901) (lf 3539287)) (node (lf 57727112241161) (lf 7315529805) (lf 16980484325) (lf 15301927012)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 1827023) (lf 140203773452463)) (node (node (lf 9731940489) (lf 126456051843126) (lf 9731940489) (lf 9731940489)) (lf 1499315) (lf 136903762043093) (lf 2072701)) (node (node (lf 837756402579759250) (lf 15034081376) (lf 837756402579759250) (lf 837756402579759250)) (lf 12684992669) (lf 140202699579551) (lf 3375405)) (node (lf 55528357404707) (lf 117111747322053) (lf 57731273498665) (lf 3309933))) (node (node (node (lf 73735) (lf 14362574934) (lf 73735) (lf 73735)) (lf 130304812884139) (lf 5839167571) (lf 974965)) (node (node (lf 14295441555) (lf 138550948364346) (lf 14295441555) (lf 14295441555)) (lf 93696104730989123407855638) (lf 9150593986187843240136) (lf 140204511707358)) (node (node (lf 6375612447) (lf 139652204838996) (lf 6375612447) (lf 6375612447)) (lf 69823216672815) (lf 1013431976714764496) (lf 3522881)) (node (lf 15369347237) (lf 8486430125394151096454) (lf 136904835899561) (lf 3473789))) (node (node (node (lf 110511187435657) (lf 116559507521576) (lf 110511187435657) (lf 110511187435657)) (lf 12819226795) (lf 14564368595) (lf 2056403)) (node (node (lf 47832447000599) (lf 1597519) (lf 47832447000599) (lf 47832447000599)) (lf 94905178124558541550665770) (lf 68725718605909) (lf 3416479)) (node (node (lf 53328528744465) (lf 16644882534) (lf 53328528744465) (lf 53328528744465)) (lf 7084410014100092207262) (lf 15504007331) (lf 3342667)) (node (lf 127005338427555) (lf 12175328519692063703106) (lf 1941613) (lf 1597575))) (node (node (node (lf 647199) (lf 123156845821996) (lf 647199) (lf 647199)) (lf 106114751766697) (lf 972895731106496662) (lf 2040024)) (node (node (lf 84628054252200188107210760) (lf 17047249022) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12953559227) (lf 139103053717661) (lf 3473689)) (node (lf 123708011454609) (lf 106115624206496) (lf 1062975421309026468) (lf 3318163)) (node (lf 89464347790445215167578120) (lf 14832771277) (lf 16980484269) (lf 16912449543)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 53331750363153) (lf 16040927441)) (node (node (lf 10805715081) (lf 105565599039546) (lf 10805715081) (lf 10805715081)) (lf 12550856883) (lf 136903762043081) (lf 139105067180221)) (node (node (lf 103914654638235) (lf 2031695) (lf 103914654638235) (lf 103914654638235)) (lf 9298023808194401632412) (lf 53332690051153) (lf 3359031)) (node (lf 95119098552483) (lf 125908377247941) (lf 15638257893) (lf 3359091))) (node (node (node (lf 1122439) (lf 2031772) (lf 1122439) (lf 1122439)) (lf 6936768500368374268044) (lf 14430150867) (lf 958515)) (node (node (lf 1253509) (lf 12885549120) (lf 1253509) (lf 1253509)) (lf 105015642742935) (lf 1794139) (lf 1148555359906676926)) (node (node (lf 12819112095) (lf 16644751446) (lf 12819112095) (lf 12819112095)) (lf 106115691405471) (lf 1013431976446263456) (lf 3227975)) (node (lf 30239321546787) (lf 99135754527523827993837576) (lf 136904835670185) (lf 3473791))) (node (node (node (lf 7379382255801213173892) (lf 126455112319016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 1761367) (lf 137454121795762)) (node (node (lf 100615985504407) (lf 14362001475) (lf 100615985504407) (lf 100615985504407)) (lf 105015911211163) (lf 12839492374438441861196) (lf 3547567)) (node (node (lf 123705863954589) (lf 17047683198) (lf 123705863954589) (lf 123705863954589)) (lf 1581121) (lf 107598678076773038304280644) (lf 3424597)) (node (lf 8486285992611741450374) (lf 1925325) (lf 68726792429613) (lf 1695879))) (node (node (node (lf 1302673) (lf 138550008840236) (lf 1302673) (lf 1302673)) (lf 11879686289) (lf 53332287348821) (lf 8523849851)) (node (node (lf 119307817394327) (lf 117661166649416) (lf 119307817394327) (lf 119307817394327)) (lf 12685107373) (lf 53332690034775) (lf 3277083)) (node (lf 87650737709102135901454371) (lf 680003) (lf 108203214782563847118798886) (lf 3391845)) (node (lf 92919941079177) (lf 15906480325) (lf 139104127393965) (lf 10470227992)))) (node (node (node (node (lf 1122437) (lf 12215091254) (lf 1122437) (lf 1122437)) (lf 26941055131685) (lf 15101206733) (lf 15906709681)) (node (node (lf 7674638256168252833928) (lf 12482895930) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 136904298930389) (lf 1139548160517701820)) (node (node (lf 12684894365) (lf 17046683727) (lf 12684894365) (lf 12684894365)) (lf 35738356244511) (lf 6510223393) (lf 3506487)) (node (lf 125905692565667) (lf 8412670172895966150788) (lf 15638257865) (lf 3252619))) (node (node (node (lf 1122313) (lf 100066832859176) (lf 1122313) (lf 1122313)) (lf 8707709974640019669132) (lf 14698569875) (lf 1007715)) (node (node (lf 1745053) (lf 123158187999296) (lf 1745053) (lf 1745053)) (lf 100617260679318) (lf 14832853203) (lf 8389402689)) (node (node (lf 14966579355) (lf 126458870415456) (lf 14966579355) (lf 14966579355)) (lf 140200686117047) (lf 7181475939) (lf 3457353)) (node (lf 56628540153895) (lf 128107668906183) (lf 7181459499) (lf 11274616839))) (node (node (node (lf 1207006482650996740) (lf 100067101294636) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 35737416605737) (lf 103367511405016791359471638) (lf 8523800679)) (node (node (lf 118209782210711) (lf 15301640259) (lf 118209782210711) (lf 118209782210711)) (lf 9224227824150619963546) (lf 139103053766869) (lf 3244301)) (node (lf 106113677893785) (lf 4362592289) (lf 107598678076771388835266596) (lf 3359063)) (node (lf 22542605918217) (lf 1925315) (lf 16980484331) (lf 14362402902))) (node (node (node (lf 1433735) (lf 13087719478) (lf 1433735) (lf 1433735)) (lf 12953460881) (lf 53332287348761) (lf 16980599019)) (node (node (lf 972865490711134344) (lf 16644636744) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100906021037) (lf 123710025195735) (lf 3391779)) (node (lf 11476983971) (lf 1728707) (lf 131407277777063) (lf 3539301)) (node (lf 1044931881915957384) (lf 15906480269) (lf 69826438291503) (lf 102264782405656))))) (node (node (node (node (node (lf 1106053) (lf 13892780056) (lf 1106053) (lf 1106053)) (lf 58827831877675) (lf 909391) (lf 17114718439)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 53332287234073) (lf 17114816699)) (node (node (lf 102814874558611) (lf 14362001487) (lf 102814874558611) (lf 102814874558611)) (lf 106115557073053) (lf 140202833862815) (lf 3457321)) (node (lf 1351717) (lf 46734143692805) (lf 1071983720075411622) (lf 3539303))) (node (node (node (lf 1351813) (lf 1278031) (lf 1351813) (lf 1351813)) (lf 90673421238059478307602444) (lf 15101206673) (lf 130857723101360)) (node (node (lf 10403111059) (lf 125356808634426) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 123709622395033) (lf 140204578824383)) (node (node (lf 2214846491) (lf 126458065109076) (lf 2214846491) (lf 2214846491)) (lf 34638576148527) (lf 123709890961617) (lf 3375425)) (node (lf 15369314469) (lf 98531217821735768159698950) (lf 15638241481) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 12544308438262711230546) (lf 679987)) (node (node (lf 47830433718291) (lf 139650862661696) (lf 47830433718291) (lf 47830433718291)) (lf 31339772715033) (lf 9224371956933029675162) (lf 3285391)) (node (node (lf 35736342749209) (lf 16644866148) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866527) (lf 15772459235) (lf 3244363)) (node (lf 100617059377319) (lf 647245) (lf 16040943787) (lf 12482723847))) (node (node (node (lf 918828891648401540) (lf 13892943916) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783081) (lf 122610110881943) (lf 7986667575)) (node (node (lf 10330573015638421454856) (lf 16912449603) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 68723839311931) (lf 123709890863261) (lf 3375385)) (node (lf 106113677861009) (lf 106115624304816) (lf 1062977070778040516) (lf 3277149)) (node (lf 57727649128457) (lf 6241755205) (lf 15906676941) (lf 15436144742)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 102816082649251) (lf 1958095) (lf 9372022478413690945710)) (node (node (lf 10805715085) (lf 16644489270) (lf 10805715085) (lf 10805715085)) (lf 1532083) (lf 123709622509769) (lf 8389615709)) (node (node (lf 981871590655615122) (lf 15301640271) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980091053) (lf 8265145767599913156766) (lf 3391789)) (node (lf 24741763391493) (lf 125907840344261) (lf 57731273269289) (lf 3211631))) (node (node (node (lf 188423) (lf 15033663584) (lf 188423) (lf 188423)) (lf 103915728511117) (lf 6107603027) (lf 1007733)) (node (node (lf 1286291) (lf 139650460008506) (lf 1286291) (lf 1286291)) (lf 93696104703966975552176150) (lf 8265118743802991411352) (lf 140204511707326)) (node (node (lf 6375596059) (lf 123159664394326) (lf 6375596059) (lf 6375596059)) (lf 69823216672799) (lf 8302034753247350751392) (lf 3547567)) (node (lf 15369281669) (lf 8486466157489704943750) (lf 16712016073) (lf 3539325))) (node (node (node (lf 110512261177481) (lf 117659019165736) (lf 110512261177481) (lf 110512261177481)) (lf 16040452267) (lf 14832836821) (lf 2056371)) (node (node (lf 47832446984211) (lf 1695939) (lf 47832446984211) (lf 47832446984211)) (lf 94905178124558541550665754) (lf 53332555767885) (lf 3482023)) (node (node (lf 53330676293657) (lf 138553901154406) (lf 53330676293657) (lf 53330676293657)) (lf 9371810785588751483038) (lf 15772442787) (lf 3178833)) (node (lf 127005875298467) (lf 1695949) (lf 68726792478821) (lf 13422362631))) (node (node (node (lf 647215) (lf 125355869110316) (lf 647215) (lf 647215)) (lf 97318390276241) (lf 999917878962077846) (lf 16712007896)) (node (node (lf 10330573028833030774792) (lf 13422420040) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 106115557187757) (lf 139103053652125) (lf 3490073)) (node (lf 7084274890716363292816) (lf 106115489988768) (lf 1062977070777794724) (lf 3342687)) (node (lf 89464347826474012186542088) (lf 15906513101) (lf 15906480301) (lf 16912539772)))) (node (node (node (node (lf 1597603) (lf 139648178307096) (lf 1597603) (lf 1597603)) (lf 1053944579064430763) (lf 12396644407632502292496) (lf 16040927409)) (node (node (lf 11879456905) (lf 12482797626) (lf 11879456905) (lf 11879456905)) (lf 12282388643) (lf 119311441666201) (lf 139105000063196)) (node (node (lf 10537361549) (lf 2031823) (lf 10537361549) (lf 10537361549)) (lf 1564735) (lf 6510338141) (lf 3408183)) (node (lf 11342749859) (lf 125908377182341) (lf 136904835916005) (lf 3391859))) (node (node (node (lf 1237127) (lf 16912711804) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 14698586323) (lf 1007735)) (node (node (lf 14295441541) (lf 13893107776) (lf 14295441541) (lf 14295441541)) (lf 855784546461073558) (lf 6376104027) (lf 8523849825)) (node (node (lf 14966595743) (lf 138552827412566) (lf 14966595743) (lf 14966595743)) (lf 140200686117051) (lf 1013430876934635680) (lf 3342663)) (node (lf 56627600613411) (lf 99135754527527676485877768) (lf 9150634525732254580904) (lf 10201653272))) (node (node (node (lf 7379454313395251101828) (lf 16644374568) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450033) (lf 103367511432038939215151174) (lf 8389566565)) (node (node (lf 118209782161559) (lf 14362894422) (lf 118209782161559) (lf 118209782161559)) (lf 7010609527555859234970) (lf 123709890978005) (lf 3383707)) (node (node (lf 106113677910169) (lf 139654889193596) (lf 106113677910169) (lf 106113677910169)) (lf 4362592317) (lf 107598678076773038304280612) (lf 3473749)) (node (lf 8486322024707295297670) (lf 1794255) (lf 68726792233005) (lf 14227767303))) (node (node (node (lf 1433745) (lf 139649520484396) (lf 1433745) (lf 1433745)) (lf 106114751733905) (lf 48934106603593) (lf 8389615675)) (node (node (lf 119307280507017) (lf 123158724870216) (lf 119307280507017) (lf 119307280507017)) (lf 12685107357) (lf 69825498701911) (lf 3326235)) (node (lf 11208532131) (lf 811075) (lf 108203214755541699262988326) (lf 3424613)) (node (lf 97318121824393) (lf 13758931085) (lf 9298226494919463764140) (lf 92369177608216)))) (node (node (node (node (lf 11074084997) (lf 12483526714) (lf 11074084997) (lf 11074084997)) (lf 59926672416811) (lf 14027432081) (lf 15906513073)) (node (node (lf 1204243) (lf 13893058618) (lf 1204243) (lf 1204243)) (lf 1548467) (lf 123709622493337) (lf 139104060407996)) (node (node (lf 14832378013) (lf 17047347326) (lf 14832378013) (lf 14832378013)) (lf 69823350956091) (lf 123710025212121) (lf 3522871)) (node (lf 15369281699) (lf 1630279) (lf 15638257833) (lf 3449251))) (node (node (node (lf 22541666164741) (lf 102265856147496) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 1007699)) (node (node (lf 1745029) (lf 125357211287616) (lf 1745029) (lf 1745029)) (lf 104465886920854) (lf 16846135515) (lf 3187075)) (node (node (lf 12819095703) (lf 16644833376) (lf 12819095703) (lf 12819095703)) (lf 140200686117039) (lf 6778806307) (lf 3490121)) (node (lf 56628540137507) (lf 8560262142083443769540) (lf 109412288176133265261609002) (lf 11275395112))) (node (node (node (lf 95118293082253) (lf 102266124582956) (lf 95118293082253) (lf 95118293082253)) (lf 26941055115281) (lf 103367511432038939215052822) (lf 8523800663)) (node (node (lf 6715326495144419672198) (lf 15302418532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9224218816401005428890) (lf 139103053766813) (lf 3162383)) (node (lf 123705863938201) (lf 4362477601) (lf 107598678076773038304034852) (lf 3408215)) (node (lf 57727112241189) (lf 1925339) (lf 15906726061) (lf 15033171975))) (node (node (node (lf 1433759) (lf 109963377180726) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 48934106505241) (lf 16980599003)) (node (node (lf 1269787) (lf 138551887888456) (lf 1269787) (lf 1269787)) (lf 139100906021021) (lf 140202833862875) (lf 3227943)) (node (lf 15235080355) (lf 1859779) (lf 1071984270166999238) (lf 3359079)) (node (lf 1044931881915941000) (lf 8707854109071898083468) (lf 13503516619794991923246) (lf 105563317338136))))) (node (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 1712335) (lf 16040911023)) (node (node (lf 5435957261) (lf 123157516910646) (lf 5435957261) (lf 5435957261)) (lf 3959840803) (lf 123709622509781) (lf 16846250171)) (node (node (lf 120409073885339) (lf 14362992726) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472877) (lf 140202699612375) (lf 3506473)) (node (lf 24741763391523) (lf 55531042021381) (lf 1908841) (lf 3228009))) (node (node (node (lf 1613957) (lf 1695900) (lf 1613957) (lf 1613957)) (lf 97318390292645) (lf 8265082710607389065360) (lf 130857454665904)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (lf 93694038668630720082395158) (lf 136904298930329) (lf 140204578693311)) (node (node (lf 2214846487) (lf 16644735060) (lf 2214846487) (lf 2214846487)) (lf 34638576148511) (lf 123709890961569) (lf 3408193)) (node (lf 125905424130181) (lf 127008023060679) (lf 15638241449) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 11274936360) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 12544308436063486623812) (lf 111830139851395718072385586)) (node (node (lf 30238650343447) (lf 13422362691) (lf 30238650343447) (lf 30238650343447)) (lf 35737953443865) (lf 1810525) (lf 3326211)) (node (node (lf 53328528793625) (lf 138553766936676) (lf 53328528793625) (lf 53328528793625)) (lf 140200551833775) (lf 15369789603) (lf 3260747)) (node (lf 127005338443943) (lf 745551) (lf 15772442795) (lf 12483354682))) (node (node (node (lf 918828892453707908) (lf 116559775957036) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702697) (lf 999917878962176198) (lf 16712007896)) (node (node (lf 10330573028833030774806) (lf 16913031292) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 68723570860077) (lf 139103322218653) (lf 3408153)) (node (lf 123705863905425) (lf 106115624304800) (lf 1062977070778040484) (lf 3162463)) (node (lf 89462576903014139050622984) (lf 5167947789) (lf 15906676909) (lf 2031623)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 129205167022243) (lf 1712209) (lf 16040960233)) (node (node (lf 11879456909) (lf 138550679928886) (lf 11879456909) (lf 11879456909)) (lf 1466531) (lf 136904298930391) (lf 114852565098911132447113276)) (node (node (lf 981886983952621714) (lf 15302516836) (lf 981886983952621714) (lf 981886983952621714)) (lf 16980091037) (lf 9371950412022486253726) (lf 3440941)) (node (lf 55528357437477) (lf 117111478853765) (lf 57731139051561) (lf 3342703))) (node (node (node (lf 319495) (lf 15302099044) (lf 319495) (lf 319495)) (lf 130304007577741) (lf 5704933395) (lf 958563)) (node (node (lf 1745043) (lf 13087801408) (lf 1745043) (lf 1745043)) (lf 93696104730989123407757334) (lf 9150562459341049888920) (lf 140204511576254)) (node (node (lf 4228112407) (lf 125358687682646) (lf 4228112407) (lf 4228112407)) (lf 106115691405495) (lf 1013431976714764448) (lf 3227973)) (node (lf 8412490009117514285188) (lf 1646665) (lf 16712016041) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 123156577386536) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 14564368581) (lf 1859795)) (node (node (lf 47832447049751) (lf 14227767363) (lf 47832447049751) (lf 47832447049751)) (lf 94905178124558541550600218) (lf 68725987057749) (lf 3514795)) (node (node (lf 10625756967207516225552) (lf 139653412798566) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 9371810785588483047582) (lf 8634112179769926238370) (lf 3375445)) (node (lf 127005875364007) (lf 1679555) (lf 68726792478765) (lf 13422878792))) (node (node (node (lf 9961593105864873607174) (lf 126455380754476) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766673) (lf 999917328870719638) (lf 16712007896)) (node (node (lf 14563877015) (lf 13893173320) (lf 14563877015) (lf 14563877015)) (lf 106115557187741) (lf 8265136760400524181660) (lf 3522841)) (node (lf 8264866511433774596240) (lf 565315) (lf 1892455) (lf 3514795)) (node (lf 89464347826477860678582280) (lf 14027432077) (lf 139104127590605) (lf 17046683655)))) (node (node (node (node (lf 873787397950718084) (lf 11275567144) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064422562) (lf 123709085556937) (lf 16040730801)) (node (node (lf 11879587985) (lf 13087752250) (lf 11879587985) (lf 11879587985)) (lf 12282388627) (lf 136903762043033) (lf 139105000063164)) (node (node (lf 14832345243) (lf 16912449615) (lf 14832345243) (lf 14832345243)) (lf 35738356244535) (lf 6510338129) (lf 3424567)) (node (lf 125905424130211) (lf 7822338331541218279556) (lf 128108608659657) (lf 3473779))) (node (node (node (lf 1368199) (lf 17046929534) (lf 1368199) (lf 1368199)) (lf 8707655931444491223180) (lf 14698602707) (lf 974931)) (node (node (lf 1745049) (lf 116561118134336) (lf 1745049) (lf 1745049)) (lf 104465887019174) (lf 6376087579) (lf 8523849793)) (node (node (lf 10671579287) (lf 139652339056726) (lf 10671579287) (lf 10671579287)) (lf 106115691372719) (lf 1859683) (lf 3375433)) (node (lf 30239724216359) (lf 99135754527527676485861384) (lf 1925227) (lf 1277959))) (node (node (node (lf 7379454317793297612932) (lf 138549740404776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26941189365801) (lf 103366625961301253300994070) (lf 8389566549)) (node (node (lf 118208171532435) (lf 15033172035) (lf 118208171532435) (lf 118208171532435)) (lf 9224227824150620029098) (lf 139103322218715) (lf 3178765)) (node (lf 123705863954585) (lf 4362592313) (lf 107598382910851810972958756) (lf 3490133)) (node (lf 1384489) (lf 1925327) (lf 13429788191944845393964) (lf 14228185172))) (node (node (node (lf 1695889) (lf 102266795671606) (lf 1695889) (lf 1695889)) (lf 12953460905) (lf 48934106603545) (lf 8523833403)) (node (node (lf 10805780617) (lf 125357748158536) (lf 10805780617) (lf 10805780617)) (lf 16980091067) (lf 53332690001951) (lf 3178785)) (node (lf 11476967587) (lf 1614019) (lf 108203214782563847118569510) (lf 3457381)) (node (lf 792726454291169416) (lf 15906611405) (lf 1957999) (lf 94568200896536)))) (node (node (node (node (lf 13221568645) (lf 12886179904) (lf 13221568645) (lf 13221568645)) (lf 59926403964965) (lf 15101206729) (lf 15638077617)) (node (node (lf 1812127763) (lf 116560715481146) (lf 1812127763) (lf 1812127763)) (lf 1548453) (lf 136903762026697) (lf 2089087)) (node (node (lf 12684861581) (lf 117661971955796) (lf 12684861581) (lf 12684861581)) (lf 35738356211759) (lf 123710025212113) (lf 3359035)) (node (lf 11611218085) (lf 56630687899719) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 40134925950981) (lf 105564391079976) (lf 40134925950981) (lf 40134925950981)) (lf 1433647) (lf 1744981) (lf 1007667)) (node (node (lf 954848893111255172) (lf 126456722931776) (lf 954848893111255172) (lf 954848893111255172)) (lf 855784546461073558) (lf 14832853147) (lf 3195139)) (node (node (lf 14966579351) (lf 138553498501216) (lf 14966579351) (lf 14966579351)) (lf 140200686117023) (lf 7181492323) (lf 3539273)) (node (lf 56628540203047) (lf 8560226109437932765320) (lf 16040960235) (lf 11543830572))) (node (node (node (lf 112710479126669) (lf 105564659515436) (lf 112710479126669) (lf 112710479126669)) (lf 35737416572945) (lf 122610110882003) (lf 8523800631)) (node (node (lf 7895918115861830975622) (lf 15436636262) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9224227823600260169882) (lf 139103322218709) (lf 3211535)) (node (lf 106113677893777) (lf 96716463925156082222497824) (lf 130307766132963) (lf 3473751)) (node (lf 57727649128487) (lf 1053962173398220994) (lf 139104127639781) (lf 15033491552))) (node (node (node (lf 1695903) (lf 12214460470) (lf 1695903) (lf 1695903)) (lf 1466419) (lf 53332287332425) (lf 16980598971)) (node (node (lf 1270064574955216914) (lf 139651399532616) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 12953559213) (lf 123710025195679) (lf 3375401)) (node (lf 12013887651) (lf 1613893) (lf 1071984270166999206) (lf 3408231)) (node (lf 1400875) (lf 663631) (lf 13503584176538181550126) (lf 13087473688))))) (node (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 1695943) (lf 17114718383)) (node (node (lf 2214731785) (lf 125356540198966) (lf 2214731785) (lf 2214731785)) (lf 3959840787) (lf 119311441764553) (lf 16846119099)) (node (node (lf 120409073868947) (lf 15033172047) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472861) (lf 140202699612319) (lf 3522857)) (node (lf 55528088969251) (lf 97926681079912863791333380) (lf 57731273498697) (lf 3359083))) (node (node (node (lf 13221798021) (lf 14228357204) (lf 13221798021) (lf 13221798021)) (lf 130303739125925) (lf 1728595) (lf 129757943038128)) (node (node (lf 1253523) (lf 16644522042) (lf 1253523) (lf 1253523)) (lf 93696104730989123407855654) (lf 136903761928345) (lf 140203773386943)) (node (node (lf 4228128799) (lf 138552693194836) (lf 4228128799) (lf 4228128799)) (lf 69823216705591) (lf 123709622460577) (lf 3440961)) (node (lf 11611185285) (lf 7896134315035445444742) (lf 136904835899593) (lf 3441021))) (node (node (node (lf 92919001391241) (lf 13892911144) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 12544308438262711230532) (lf 2056419)) (node (node (lf 47830836387863) (lf 13423370312) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 53332555817045) (lf 3350935)) (node (node (lf 35736342700049) (lf 139653278580836) (lf 35736342700049) (lf 35736342700049)) (lf 140200551833759) (lf 15772475619) (lf 3293515)) (node (lf 127005875314855) (lf 876623) (lf 9224444023324234498218) (lf 12886007872))) (node (node (node (lf 647185) (lf 117659287601196) (lf 647185) (lf 647185)) (lf 12953460911) (lf 999917878962176150) (lf 2040040)) (node (node (lf 10330573028832560988168) (lf 17046683715) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 68723839311917) (lf 139103053717709) (lf 3424537)) (node (lf 123708011454617) (lf 869299194305052832) (lf 1044961022799544484) (lf 3211615)) (node (lf 89464347826477860678582308) (lf 14027432133) (lf 16980484301) (lf 2031751)))) (node (node (node (node (lf 1335443) (lf 16644243480) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 53331750395977) (lf 16040960209)) (node (node (lf 14026940557) (lf 139650191573046) (lf 14026940557) (lf 14026940557)) (lf 1466515) (lf 123709622509721) (lf 139105067180253)) (node (node (lf 10805813403) (lf 15436734566) (lf 10805813403) (lf 10805813403)) (lf 139100905906333) (lf 1843297) (lf 3522861)) (node (lf 55528088969221) (lf 125907571875973) (lf 1621353597059760200) (lf 3482023))) (node (node (node (lf 581639) (lf 15436316774) (lf 581639) (lf 581639)) (lf 103915460010125) (lf 6107619411) (lf 958547)) (node (node (lf 1286297) (lf 109964048269376) (lf 1286297) (lf 1286297)) (lf 93696104730988573316399126) (lf 9150593986187708924056) (lf 140203706269886)) (node (node (lf 10805829783) (lf 126458199326806) (lf 10805829783) (lf 10805829783)) (lf 106115691405487) (lf 1013431976714698912) (lf 3211591)) (node (lf 1368103) (lf 99135754527527676485877828) (lf 15638012073) (lf 3441023))) (node (node (node (lf 6198790635083801870468) (lf 125355600674856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 990910679573217476) (lf 1859763)) (node (node (lf 100615582834835) (lf 14228676692) (lf 100615582834835) (lf 100615582834835)) (lf 105016045559963) (lf 68725718556749) (lf 3522821)) (node (node (lf 106113677910173) (lf 16913465468) (lf 106113677910173) (lf 106113677910173)) (lf 9371806279240076607646) (lf 1876069) (lf 3391829)) (node (lf 6715398561535624495238) (lf 1794253) (lf 68726792429645) (lf 1105999))) (node (node (node (lf 1187975) (lf 16644407340) (lf 1187975) (lf 1187975)) (lf 12953460909) (lf 1777753) (lf 2056315)) (node (node (lf 88520954929289) (lf 116561655005256) (lf 88520954929289) (lf 88520954929289)) (lf 139101174472891) (lf 1826911) (lf 3244315)) (node (lf 2885984291) (lf 581699) (lf 108203214782563847118798918) (lf 3375461)) (node (lf 89464347826477860678565896) (lf 14832738501) (lf 130307497500845) (lf 17046757502)))) (node (node (node (node (lf 9592613182895642705925) (lf 11544002604) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 1417261) (lf 14027432137) (lf 15906709713)) (node (node (lf 14027071633) (lf 109963645616186) (lf 14027071633) (lf 14027071633)) (lf 12550824099) (lf 123709622493385) (lf 139104999932092)) (node (node (lf 10805813389) (lf 16913129596) (lf 10805813389) (lf 10805813389)) (lf 35738356244527) (lf 6510321697) (lf 3473719)) (node (lf 11611185315) (lf 8412670170696942895236) (lf 16712016103) (lf 3539315))) (node (node (node (lf 1630343) (lf 94569274638376) (lf 1630343) (lf 1630343)) (lf 8707709976289488486540) (lf 14430134419) (lf 974899)) (node (node (lf 1286277) (lf 117660629778496) (lf 1286277) (lf 1286277)) (lf 104465887019158) (lf 14967087323) (lf 8523620417)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (lf 106115691372703) (lf 6913040483) (lf 3408201)) (node (lf 56628003282983) (lf 119311039013063) (lf 7449976939) (lf 1278087))) (node (node (node (lf 1155085) (lf 139649252048936) (lf 1155085) (lf 1155085)) (lf 35737416622121) (lf 103367511432038939215151126) (lf 7852564565)) (node (node (lf 118209782145171) (lf 15033983072) (lf 118209782145171) (lf 118209782145171)) (lf 9224227824150620029082) (lf 123709890977949) (lf 3195149)) (node (lf 123708011454623) (lf 4362592305) (lf 107598678058756990325784612) (lf 3539285)) (node (lf 26940786663461) (lf 1794243) (lf 15906726117) (lf 14362001415))) (node (node (node (lf 1302663) (lf 105565330604086) (lf 1302663) (lf 1302663)) (lf 11879653521) (lf 53332287348809) (lf 17114833147)) (node (node (lf 14563942553) (lf 126457259802696) (lf 14563942553) (lf 14563942553)) (lf 103916399599773) (lf 105785658228184424664121374) (lf 3359011)) (node (lf 12013838499) (lf 1630403) (lf 128108608643239) (lf 3506533)) (node (lf 1044931881915957412) (lf 14832738445) (lf 61030076833839) (lf 100065759117336)))) (node (node (node (node (lf 1155205) (lf 1597596) (lf 1155205) (lf 1155205)) (lf 90673421238059478307651620) (lf 123709085524113) (lf 130857723298000)) (node (node (lf 1237139) (lf 117660227125306) (lf 1237139) (lf 1237139)) (lf 12617924772) (lf 136903762026649) (lf 115457101795695841518534718)) (node (node (lf 8117414157133615939724) (lf 123159530176596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356211743) (lf 123710025179297) (lf 3391803)) (node (lf 95119098552453) (lf 98530627489893313900199942) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 11274838056) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 102762974726248130400632900) (lf 811091)) (node (node (lf 1237015) (lf 16644571200) (lf 1237015) (lf 1237015)) (lf 35737953558569) (lf 14967070875) (lf 3227907)) (node (node (lf 14966841503) (lf 139653010145376) (lf 14966841503) (lf 14966841503)) (lf 140200551866551) (lf 6913024035) (lf 3162443)) (node (lf 88859811120685952352403462) (lf 8560262138234951729288) (lf 15906726115) (lf 12214255623))) (node (node (node (lf 112711552868493) (lf 13087637548) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783085) (lf 119311441748119) (lf 7986798679)) (node (node (lf 1253401) (lf 2031683) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 123709890928797) (lf 3244303)) (node (lf 123705863938193) (lf 106115691421873) (lf 128108474425509) (lf 3490135)) (node (lf 57728185999399) (lf 1679437) (lf 139104127639725) (lf 15301640199))) (node (node (node (lf 1695919) (lf 13893025846) (lf 1695919) (lf 1695919)) (lf 3959873587) (lf 53332287332377) (lf 17114816747)) (node (node (lf 102815008792731) (lf 14227767375) (lf 102815008792731) (lf 102815008792731)) (lf 12953559197) (lf 140202833862871) (lf 3408169)) (node (lf 15235113123) (lf 46734412161093) (lf 1044962122311188646) (lf 3457383)) (node (lf 32438747504683) (lf 647239) (lf 16040943847) (lf 109961363914776))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9fc1ae897b14d929d606280c112d929ce0d782b8949f0e045274a098caa1a34504844294e312343344a6f8382268a536c0c90cc60aa23d4c39d0ae5097e136825f01011dd63d487748f37126433446ed85fa0a7a373c79b0dcd1b4636886ec8dbb1b7403649eb817220d24aac06104711c0e3818677061a23a433c891b12aa27aa535c4a10cd11c0e33b88348d971b2c38149eb923623a44f54a69838e0ad2533c173134525de325800f013e25dc15c824d056d29962d5866694c70e2c2d185628e031e6c3804a6184fe0c540dc8a2f135607b252fca5112a125be4b7870094bb155c4e4844494b7035c15c47438e860f2252cc0af10691d3e381878f0dd11b86370874e94af156c52ac9c30dfd294e186883494a325c442b4a4f8a6e1542526c47f02960392525c5570c7e1112524c47d07021102523c4950cd12916250866a94871204520c04301d528fe252866881df03bc0fa4a3d8b5e189a51dc1c1056928e61c885688e8b062c0f746c387921b0c3a24a3780c208ea51ac1b506460a9a519c24702f20852375c76d0dd528c62a083a50b2a15fa4e9c59d13a528be33081b9054d28b62c481b903cd28ae0dc858b03d527b64f5869507de27b2514c5a10ccd1d663d68758944f028425e810a944b058c139836894470ba4510c28b053d287e0998095010128761808994943713fc3544a198bc21a4a50bc1670a6509961328080942b191c3554a1386021a5a508c27904ce0202507c42101011cfe04a824501011aee35d873f079127ae34d86970bb2179c4f549d3874a274c326857e941b10a422b4a0b8cea0b22504c7a70ea31e6c3a84a078cba0c9c1544a0581721fc2501c5450ac928063a083c893ff24f4173886893fb0d041a1808093f713fc3564191832206024fcc64908cd27de33e868312a5272e19789ca93eb0bec34b49f38d72253a4f8c33f056d27be2d5866493db19e44f5c67b07b913a627483070d2d27a619d833d0101279e0e1808093cb129c33649e38a82158a4f0c19713b5277e1a382b693bb0fc41f7869293b70c2c14f49d9894a19b24ebc6770d25275634182dc93a70e9423447a98f1e1ea24e8c1c105260ae24e7c3390d5527361ba8377077d272e198808093931dd43c78752938f070c19a82ba8567070414982b28487090c0988080938b098c04049c38f4a1dc24e0c193053d26be2e88223135e156a4dfc28d053d26f62f4869493770f041df83e7073126e621484448e171e94385466b8b4e19aa4dbc67d05160b6a4dac49d136716c433648cf919e00524d8c7d5120202024acc8c70f9a25624d7c70d0ee71e6c3b94895912a1f1400a49ad84ea18924c2c5930cc9259e4c588ef0caa23ec4c3896692fb0c544be49679316231c3e688ef0cae23d44b3864b130a0a7a4b3c8c711de195c47a865511f623b434a86970bba259a4d5c9790df926a609c810a934f122433447118e221eb437149a580da0f2436e879f0e81268e15a82b9027603724cbc4e90d2d265633b86948e371b4438d499385120ada3bdc77b0ae11c563cd8714930b008c0cd8015015620823c8c4330ca11d563168629037215c2399c43108c91b863d286e4888f111c2c2866711f1111e22388f88da71e4432246c98e661b1e03686c70dc1111e3aa887b130a23ec354860311ee1f3447688c70752181c2fa86ad0626111c4578333112e19cc13f866112e2199c42185a1037223d432985370ae21df43bf86c90d961e4c38b8645054e0abc21382c3017e11b43ff88f1132210a44774447888e0afc4cd4447862619843e688ed132a1ffc4b888430372111c369874d132e168447a86530a6e15c43bf86cb0e2e0a9c156864304fe02fc064889711e20d0c23584891325265e1898661132a1ffc4b88843088e1b4c3a686fd0372199423789970e2e1b2c3bf85710a6a18b431f853711ea267c43082590d72079c47981830932159c47789a186fa11124cfc5e5035215924cbc3130cca0ab406488f1091a265a223c6610e221dec2234995932a199a4cec277008e07e24cac3130cc21f3447685a10b5a23d442186530a6e06e42b8877b0efe1b4c365874d0e2e0a9c321827f112e0d0c33489911327020423788ef132a110a3aac98511f61aa43e688ed0c02181c3568339068e22bc04089970f9a23b44c988ed118e26741ee84d710411b363668754933b138c410499b92e2210a4ccc23b046e05d410a47a38f4a1e8a4cbc6b911e5265626287cd11da133447989939042256c4c64991893e19a24c7c0af10412636211852e931702e4410498986020d8a4c2c6a9130a1a5c4c3c30d1041261630088ed118e259a4c1c6610a6e06340dc85530ae226063b7897f8f5a1dea4bec661057e09640dc835d054e25ee39189798f5a1c424bbc01503a2027c15c49758c2602624b9c005001e06b24b8c5ad0ccd25be3cd872692db000403686bd0f3e1b72360c0010d7f1b0435f496b8f1e1dd2394c6d10e5125a605f82a892cf255441049658f4a1d3a4b1c07100e60d224b0c00107921afc3cc874292bf0c0434a495d884609dc31246c580021b1c36242d185ee0b4411b495b82be054404049598326068400a49578b36071c0fc462f912e228c44e8381087d0f661ec8014888f06e415f85710c820a9a220c4410c5e111a4aac4db09d60f7227ac0cd09ea0c7c22b86430551) (ReplayFast.packedGroup 6 0x10a423f8a4d08ae2b963ac86e295c70c3440d4ae182e6074256fc0ab0f312b76186881c95b709340e84ad983a22b5e0078a67800e02f2265c289053d131e26384cb0e911cc60118561035a003c533472b89de103429746f5861a1fc2094c0c9085211d416187130e32259437587470886039c07286bd096600fc094814d09ee1cac37a43a18d9e1cc41d04ad58a6e15ca569c58d0702292a470c00911c12b461828a958bd21a6a46bc00911ad25f64898a9512f905c6100853f02e12b3e01d81ea94f7218c2f3800914f52b3600887869597004c00880090f312b2605b80ab0f3d239644d88e4884b1244332422d80b601842128625045a187a563c28d032e0a7a562c0ab0f59239654a88e4957b02ac3cb4aa58b1a2af254ac6970d3619e433d85f10011043608f80ab02192a362cb866694f70044009876c940329540f749d592f228ba4bec6970d3619e433d85f111ad25de51789ab03cd23a600980110f49239634b869b0cf219ec2f888e18026004444a48dd802600443c747bd80261ef2469c1b511a52106180884091b729b435e831309de1ab2319c3230c65235e00980110f3d234e0d88a74919f039c3888a0691971c643a384588d9306c40c281ea86df0ffc364836e91930afc16087f2918f205c170881a915b164c2a088798ace15941f8839490bf165c33248418d36199c30c836a907f06340f7481f8cba0a9a319c27f036a07fc153863305911ff6422883f12d91f8621185328fab150c32847d185220cfc4ea47c78d0e1f1c16b47cf85220cfc3e4c68305a91f1e08383d68f7b00443cb47b7801625da3d9c27f12f91af633186bc802b1f7400a47ad8fd61eb23d2c7b30f491e7e3f3879e8f3b1f043ce47998f8e1e623cbc7d5119d1e563ec87968f271f8c3ca478f8f6e1e4a3c3c7e10f1d1e163f787868eff1eec3c2476d8f7a1dfa3b4c7cd0ed910ce33d843287bb1f441ee47218f9e1c821bbc03706ed0eae20383aa874f101c1d343a9880e0ea21d1c7d10ed10dbe1ff836e87430ffc1d0439f87fe0e7a1b7c36f07450e861b783a0873f0dbc1cf43dd8f920f72009c01307b9002600483dc802300441ee401591ae00523d6c8e500291e963fe80148f3f238400a479d90f200523ccc8ad00291e5e46980148f2b237400a4793903e00523c7c8db00291e1e47480148f0b210400a477f90be00523b6c8c700291da646580148e43232400a43d787ae00521bbc37700290de61bc8014879b0f3400a437586ea00521bdc37b00291bce39086f287931da41e447658f321e1237dc7990df51cc63cc87308ebf1e7c50040018f3e000236bc79f0dad01b63ce806c8e571e743b240178e56005a383c72b0e0d1c3e395870e8dbf1e9436f46db8f4a1b6a38fc7a50e3d1d1e3b6875e8e771db439d47398f1e1dfa37cc78f0e7116ee3d685ba82e31eb40b846458f2a191237bc7970c891b7e3c986448b771e1c2dd43c98e8e0f220b8c6f702e11b6e37c817080db1b6c03646cf8dbe01b200bc6cf002d0bae1758aa494f32a3454a4977802225da53ac02b14e9292e32b8a4a935f194c4d744f58cc613d22fdc4030bf5298632b8a7893db0afc53049cd86ea27b24bec2e112f926ee4e689ba930716244c146bd88ea1af2175c26f05d510ce2198a7a93a712444e94a0784fe281a2fec4030bf906fe01681be870f0db41c344f7880213da1d1c02f07450e8601783a0873f00bc1cf441387fa104a39fc40b0e7d287e2048a1e93c30a344f0439586ea0e52029c03100a5013e018804e884b101421240dd8066037206dc03301b5074601a81d0839f00d40e741d3806a074a21dc37908750e5e1ba83968a9b0dec2a6450d88121432285c4090a150eae1bb83aa874f0ddc1d3460b8816182a1d4c3770751015601880549513092c544405180620142513c115144d2b0e29b857095830ce41b44abf874a15ea35ec4290192115a000c6bd0001011602281f4957b0e041d84abb837207aa38ec7ad0e39090e04a8242830315140c04ab98c8e15f23c5c41d091614a2369c7ad0da50986138826101011d0610382d48ddf1a1416a42098412060235fc0fd00021afc37745fb879217ec3a0879f0f152ade06c82b6956b192c35644bb897612dc3564ab387ea0fdc11b4ab1806600d415e43e987d20fd43114aa585da2ac455247718f4a1dc42ad4ab18d060ccc1768267142203fc16982d7052e2a243554aaf80da1b6c3ce86f4955b01cc038834e95571024202853085b3180c50a8a8285a70b6432582d2955312ec25e82d6954f228445584f3113d2a6e2f58622952b2a5454d439986ea0e62175c2eb154b0ccc1b34aa38b32180c312477b8f5a1dea550c6010bb6188a4fcc4ff091627e43564a9f8852110a54ec4291411279e15b82b501a2279a54dc6250c4e0fd42de83dc897312e425b846495330fbc1f483ba952f0cdc19a8080952b0dd41bb83ba938b09cc4e24a93868a0d1c0404a9181a603e2547c04701312a3620584050c492a2e21484589513170c10844f18b3215f2217c42f09e2114a396c7990e592a1e05f8458950b03040734a838c0615ea540c3af08a603d63ac873480a3024400c80f500a129fe2d6866c8e931d241e44a7d8a6e16245168a550aa529ee26c84c2882310441d94a79885211cc1c084451392154253bc655099a110a4bdc2c1062a)) (q (ReplayFast.packedGroup 6 0x269c44e86670bba228c58bc5ad0b3a228444d883b058621d418084cb030627242628b168bbb16a42ee855d107619ec21a82c30ca20a2443a45618cce15842d6883a978b226c34d869509b613ac5e24b7196e21a5c34d867b0bb92dc644d84db09d6177447088418cf21a523b8c30716e2132a2b0c669134e124444e889710360c0433385851646292c0c18bc710821a6c0a085c90ac2290c45186e507021dc25e3c1830cce1674450889b098a136c27588e10cf21a542e485611392228a398c9650eb516763338bc7114629c444f879b113a19a425088970b3a1cc45dec597114916762ce85c906022f2a5cec5e70d3529860218b868b3b167433347318b0e29822cecbd50b9222442c28a71113e1e6c44e8ae3177a228c2ce88a514c229ac44b459d977a228c538889f08522c8c2ce859f0cd2225c41d846f094a0e043fc8bd300860b143988b9d10e9298629b8a6097ab2b8c5e54bd389ca206a5e8c429087a2c8c44b84730c5d2f2e44d86950d3619ec33c84e111c12f1e5718bbc978b19e44704b23978a2c8c40d4895815a02ec44a4bc5978e2f1444e865717952f3e33d8696979b1a5434d867917712f2e451828d03362b8c14f4ae588ae2b940724a6f851a29ba5dcc89b09b22ee25e4c6770ca12f1e4548655113a2f1605c881a939b178434a89cd0c8e158a5e1c7470f012b6e56d899297831c9c1ae4bbd91362ef433d86790bba23845dfc4e10d352ef634b869509aa17725ddc1ef0e0a1c04375872701d20d7405f80c90626264c43a4b95972a1aa22eec89b0bba17b4470496f92de07b25dcc4e711c12ede43a867311192e661718b98976b1224399472f849a093c355439f8c6a10a4216857300021cbc1cf49c98cae0e042c68a491392156a5d7c247175d1eb65d987ad0e830a5c3a04bb38532040c16b4bb194da2df435e4baf82f20842132c27704c92eb633285970b560ea25d5c19d05160bc414f4ba9804602f25d3c28905691cae32f8429073a2a7c1d98453098a1caa5d2c7390e2d2e8e20c85329743031c061896c973f0a041418000953706345168a7d0dfa18c44ea427184e2106c54d4b9185862e425cec0c9170d2c9e1618661037215c42fa8b27054d03d607a83b297330b7c173885b10362e645254b9b89962e660cb8b22972f162c1ce865f07620ecc1be840d0ac6187c29a8b958bea15ba5c9c3090996065c36f430384de0c0c1b34b918086162c33081b914561b2415581ed0316096c53a4b8f84de0bf41b54af58ba22bd25c6c57f0af62e2e12781ce971312343324b87888a1b840734b858aa218fc21f4b838a8a267a5afcb5f10d2132c0cb8b5897031074250853284db0bf41364b7f8cc21204214839d0192232c1554b7d8e8e1c625bdc93914e224ba2afc2890b26132c0d5855f017a1edc3284b7990ce29c44344b6d905e02dc5b64b77903202dc3ce4b75816e1da24dcc47513712dce37c875294ef0c2453b4adf85860b1443b4a9f88ea2a7a53bc4cb0046065c56f432588fe29da191c32506461b3a5b8c19b16452dbe055878496db20bc055879284db0d941b5826d13d12af617f88268dbf02dc55e453b850a14ec36f4125824a039a5b5c5390aa128d613f8a34966709fc0628b3296d318fc2b94b678c0219fc3544721815602dc3904b658e8614ec36042a3854607b2590c5990a92072c2be438780860e1a525c29f051e0a3459046ed83521bb23c4c9c312ca0e140c78a4a87930f243c44b63885610fa5b0c30910692d7e415830910d105160a280c501d12d7619c82b696b70bfc17e881696b320ac5abc0ab016e00525aac289053e2d4e0d581a903362d463b680ab102d2d3e147879c964b14ec5924b4d921623643ef89a4969710d43284b498602284c5a3c69b0bce17645a2c67b16292d0e3ac845896270dac58983648e8b1b0401d874491a70a9c46982a896830ce41b24b3f828e1b3a59ec5450ad12cee01d818f03dd2ce605b87ac966f01841fd4b35843e08840c5805896670c941544b3185120ce415a4b2f922e004c00480110f591ef648087bc91d319ec33c8803001223a2566c5e115992cb612d81ee9657179c5654b29883214ba566c90d0bce004c0048acc964f0c4c3554b25830e154a591c0ab164302dc44a4b1f807e051c07548e9900619e433d88e889a312cc22183e309a12c7605580b70f492abe185830d102d1d8e1bc837b0ca11d7e3af83e388860f8c22244d18d861d8c268436d86e20db422244b3885612cc221414d955e053258ac84716291ec63d887390add2c6e3888a4c963302dc3bf4b178cce168434d84cb0d2e17a42ec85e70cf6008c00981ac962b002400980110efd075e0eb855696270cdc5084b1185be0b84265887110662b160d3819715892c3e489869b0d2e17642f3867b11ad2c36186883096172b2441847bd80121ef2584c30d0d2d2c1e18688268d77088c10f805904061aec36a4b0586d60d9419b825e959722cc56548dd80122372581c4190c4d00a6015802901cd2c061c08aff8762155c57ec9c30e6d2bee3a9896b0aad2be647287790aad2bde4b28a4895bb0c0456e48e58e0e1b4457947318cce0a243e288e50d361cc42654af5831a154a579c28903da06bc15c80bf01cd2bc615a82b902762bbe04f80dc95db052c4154aeb861a2062574c87f00260024008879c95cf) (q (ReplayFast.packedGroup 6 0x1826304833b0d552e0627585e70d312dfe11d82310bb6085257bc15d15ed2afe2ff8547157d2c8e2ff85470af92bde0a78080954f15045188b8b157d283e55188a7141d292e19c836506c62ad439f48a78c061aa409f86aa914b109c453489796d2114a448ca2f037219042b8463b8c0e1aaa136c7a312ca10fc31d868c83a7199c2d88b1704d209b40ce82fd053e0d8c14680510676074c0fa4427884e2eea40dc16106d51f1655387608a2b06d40d8896c88b70e045c34427977a2994334845b10ea145416181b9112e162c2af889f09121234450842711221454021845b10ea0b0c5148af710361bfc17f81eb0306292a3e1c3830889157e33080c908f60e742af84590c8618fc1558ba50ae5157e33087610eba1c6c39c82ab0c8215ca213c51508b621d416181d50abe22a43e286b50d7222ac4508427113a1f0c23784a1091a225c44f83a70cc6226445281b90b160e7457e8b7f0eba190439c85729133165c5dc47c3884e22742af88a90d6a22ac35c88a10a2a037c22d887516461f1433285ab0b42165c44b88a3114a0ea43e1889f112713fc232846b0c9210dc06d813b0d591f0e330838109020e740ec8afc884f157c45486b91142145422d887505861f143e18893113212645ef8665175a225c2c285a10b2e010c45188a50cc206e429b84270e66227c064839d0ae61e0c38d87f90559109e22d88750abe22a435a88ab0a2a1ae445084990cca165c45286610b42228c5ef889709de13fc44f80c908f62f0a192c4270649024e5cf86dc8123128420e83bb07820074027809101262e0429884b714f12ee630182d9150616042a4824d039d2e66321845896e710c4244846895ef157c454889d099a2bdc45145cb8b96061c4b04afd8cc203241ce8a8a954f1b440734a8183da26ac15642a385861b4438382a301d11fe618f831d05861c6c38381eb03da063c0c3825d14ea1b745cf82aa8a2b1fe45e38515177522562a88afd075d216e3be8965087d14563fc8515148e227a28ac51517791ba61c08a808a2b19a425288a1093e22742af88a90b160eb422d88750cc606e41ce84cd1772153c29b8bd10ae611e639c875288b72c8c333866908de25c42d58a290b2e20ec44b88a3114a11e4448845b0ff2264424a84a50a2a227444f8429073a197c0ec8a8b08a602fc55383391325116e3338597114a28a445185ab112e25c441d866908de1614021845b114229c424c889f113a0e741c083b116e62f5222dc479112228a445186670b2e229429b85ab112e25c441d85850cd2157c4548b2308b6227c244889d07021334524875312d62bd45e7855688b7143c06f8537112e0a245918451073a197c22d84ab0ae61df44e18af510b511e64b8883b0cd2157c4548b99112a22744c884990ff20b1423c86e888b706bc22d80bf057122562af88a90cd222543fc84a50d7222825cac4ef1729225651488a30cce16ac44b83810cd222543ab8bd4912b25c441d82c50cce16ac44b80430cd211bc2c288e504b21ba242dc85b05fa132c0cb889497bf12744f74bdd867228443098bdb939e1abc325813d13bd2f6635786810a152ad6097813315692f5e2d4866697ab11bc2af88a9164626e4220889f099a1234450459f8b3e16025e2c0bf01c52e6e5b983b48dd3216c40d83091735145651488a313222f1222dc1b910ea06bc22d8891114e0a242af82b511520ce435988aa88b7010c2c5839d08ee197c162814b01d21b8c37487590df2116c28a83b2979f216c0c182fd09952ad655a82b6942b180c50a85829787163429b81b9073a15cc5e1845a88d311a45e7846497a70fbc1cc4bcf827a027c06d49db833a276a5b8cb710ac51b5603686d500b129ce13e8a72978b0e0444e4a418852114a500c3af0ade25fc39a459d817e11aa2afc59d0ff2157c4488bcf1646199c4b885850b4216ac2cb883b1036228c44b88a50a6e010c1868a41178a292c42d85c9030609645008552948317a41858a40979f0b145ddc971107511e645089a7113e11e40a5866912e2199c24e883b0b0a168444b804304b2228c0c68bba979b14dc4bf856e848b16842b183e70c4e187c122860a979716ac212459d8b3a2f1e44b89e58b5627922cec59d177b2a34452459d8b3a264444e459d8b3a2ee651488a296e3009c1ca459d8702161c29b854f0b3a228423e83ad1646199c3348971092a20ec44f865f073a10a40ec845309de2a9c33b86a90bea18342b7869312fe13143a68bd083b3161c29b81d8962f167c33346e18dc22932520cbc510351dc60a582c50c5f120c52045dd92ca2a7a2b0c3ad0c5d157e180855f0b3a158433385ab0bba18be25586688bbb226c5e685d90bce2ee45e788e08ac30c042b088a316e2206a2b0c667177a19a424f889d094e225c1c0854f12e220ec2af889f085211bc33385851646197c1ce85370ac2114c0ecc75b0eba270c37c87390aae0ec40ec85728ac319a425386670abe227c44b839d0cbe127c44e842908de16142ce8b2309de2a9c33b86a90bea18342b786930efa13144b2862e8abf157c52387f88abf199c2b089a70abe17242d680df0cce20ec16188750602132c34a8bc5004602f42cb87b68abf15843348491112e269c44e80df0cce177458b88a30b5220ec161887506021dc42af86490d292c5e58b86668bbb15843348491112e) (ReplayFast.packedGroup 6 0x42c10989b71695154e61b83d30bd2134462485c90aa6206c35a88b29037154c1e983d5079609bc3598909103620922a9c653170a154c4874b8592362f9432384070816165c2bd455392360f2c5f28b850d06192c204840b0d5e0c4c0ea807f00fa15b42c48537074621fc1a481b90cc209fc14f8b8f0cd2060c2a980f70ede200c4bc82c3054d0e8e26581a7032e157c1d14c4987a60f541e58c478612209261fc3390d5d30de42389711225089e357891a842719dc5f2417d80fe0f5411385e9042608440be817504530bd414f422787aa0f2c61b82270be6244c1ea807f042208a403a8405081616845eb827b0c4908a61748378844f08a41138a21186d30e614180c1055530de03f83d5042a084c0be817504520a7a61ac71f0e2528e627286968c6f128424683a68bdf1954329892085ef26ac51642ad852e065c17b829e854b0ab431b82a4833306642f78a38903f19dc208c69507ea1a5a020c04108211f26193881e87db000c006876884db0e0441f85d104da1bfa1f5c3330f9108de272814f8e061a5a02dc7c110fe016c0b0815d110a053c4f4888f186a1acc446406180c208da1b0c64b0c75053e02d887f0f82053c508836285a31a0c31d42318c4a0fac310411b875211b202dc3ed060608c41f6826f02361f0443f89cb00b6047c16881050bd6176c574423187da09bc3e0887f188e30e461b8361155a04dc0408113187e09241184c4787da046c08f801f169e30fc14f43ed87da09e41b54c3582361a6c61e85e715d219ec61a4c458bce2ba2621c105023d3106266844087db0dac43f87c1186e223c08d8a1106ca04dc09f811f003e018c1fc83ed183214bc620888c987b176434d4c3798162edc0a78a10969f0a345a74149829200fc0744bb786d60d9413c89e8941317441c0889090eb09d41b5411b987a216408d84c5016e02e405780ab0fee1e7461b888b111a22043e0887f06d60d945088331067a21d45db888f05ca2824620c6b3110928265388a6b06f2220c43d8887085211ec5044c3789b613ac61b4c3f8156065c3ce4c3d82362e3a61dc687020a0b5a377c5c10ddd30e6003800516ed30de5748679186b284c619c6951702136c2ec8ae89863176434a46098b0215ec3238549139e18240e74bc18e022f02617c0ab13822ce2616c94508b7195c22d4c1386260c543568be38d06229241fc58d107d1c46074871105591fe60dc866100861fe40dc866100861c6c3838a2f055a28ac0f68281031e097412b8a74975b195c3ab844489a317ac2ed8b2e873f1c0c26c869286db0db4268437186e20e7a122c5e304892e8632f8c12820f002c0834b858d0619fc340889a963b00d401b858089a31004268439f8c7e0e7a469c2c311a52bf65f28be2912319545c24515805a14523fec661112100ae0158ba084db195413647ad85ee1eb23dcc7b90ff929be0068a6e956b11cc57e4aa7868e2ad22cac595154d02462d5809095eb00dc5d647b78ca62bd20b8c28502e1157e00287b684d70b0c2af41078d0e041a022c26b0089293e2c38a4e855f19741574a638bc6298a588c2e316210dbe017836e94f717a453d4abf8b322afa36fc0b90dbd23860578b1c9137226c47048d79226235a1d5c03707550ea601b83a89843246c0048c20963f0c044e640938582039c58f803b012530ae5368c298e361bda23cc5370cae10a41ce8473070215cc23c844494bb11cc21486570a6e161c1c08a5c984f1c1c0f34c258bbe1a523bac7750d19308e0cb87848abf06e42af496d807a25b22afc58b0abd308648d801300221e125f3c0b70f092f1629b85870aa50cbe19782db02ea08423e3c289178a0ae2083c1070532003c00283db0f8e2f9c16d4c1f852a1e7a0cfc381088901160cf8044983b131452449a397f6268a1d3c037074d306e54b8ab701012e6e5cd843e98330c1c275869a95ab161c56a4a6f801e29ba3d4c5870a6e1ea260bc3810cae155a609c39d0702195c2c38537182615ca60ac2b902760ad2609c77d12ca26e2608c13f08d92fce41680b717e5303e05d878e981b1a0c19f86aa831309fc29b8661037608040c485730db61df2605c36b06c60cec57b4c0988761942603c13d15dd30160198c03806a0aea5c2c68d0f4e1d443b98b8498032a0c30183a717ff11843544bfd89ae130a527c657149d2fee019803505711f4609a87d097f3070c1a282b4803707dc00d81f894770a4c51d4b6996d211625fbc1c7057104d6051813497eb02dc40e49c1851a2702358ca890d612e4e5c98826936712844d94bf38f0e02ac4164bf18cfa0a2c17a82d697df206418680ab17de0a345bb4bef903202ac14f819316ed0fc658e87f087330fc41cc4bed889e02b41ba4beb91722fa617f882a97cf09241084a098ba22822196c32d06c518ee19d863a97cb102c20486a897c702044f4836902661ab2305c5bd0c152f8645a8bd5817220725e8c2ff10590abe13f8327055d160e02581fa826b04d406e43b98afa0ee42c14bcf89f61a04356405380a603e200cc01901f1007600e839894b70a4c1bb48dd852a296a412c82511b92f1e48985e70bb2235a5a5c07d00fe0d3a247c68116950de60cd89be81b70f74008801306f20ddc3ca84ff08da119424780da97870ce41b14bbd835e07d25b2c53916c92eee1398263152e02045c5c0d10575)))) (q (q (ReplayFast.packedGroup 6 0x12263dc2bd02f20b5263cc2bd05aa091c0e84c77834e005263ac0a701621e3a639c4f314810e861ff83a098e3000c3ca4c6f815e20c2636c0a701621e7a635c0b9124931a635988fa98cf064c0d0879e98b7270462d829e8397003c0e54c65815a02ec3b14c63916e0b144254025804a159a623c2130026311a630c67f0d02004a551c4211545317e1b4884718bb142435749df81a2277a4adc1c712b51aee26486ba98b7008c3cf4c598d062eca62bc16302a6020262ac91306d1314e4a9865d1119314649f865b1255313e4a9865b1265313643785eb0bb6235a625c5e30bae235a624c6810a0a1aa20d2cc03106106560d281950f3d311e03f87a4986f084c03f80130f0d0be617c869481b7084c06d4c1f8cee1aaa55bc08111da2ada431cbfb11da218a31ac63508e211f44784635923a11dc477404980920202314c6350c520e0423e843e9837136c61047c98d2e104434a88350f9221ca582cb050cb2196c4974ab98c06166c55c8a1a9817136c2758ae89807136c27588d697cb24c432f894894b7193c0e3857f0036296a5eec33f05220af25ddc4db0d2d296e14a8a5a976f084c03f80130f290e4e03f8213002600521c8c39307220f745dac07f00260dd253cc279084229e25d4c60111ad27c614889f08397072c4d14b418d062d025c2c0130ed12d06148865096570a4c60f4a4b8bb22caa397c3390d5a118c15b82bb05261cbc0e8491b86722d041b180951496192c5fd82b50482246a525c339139e1ab452584631805265e381899693cf279c479848d14212d2e48f84e5104d2c7e34b85df09b61ef2589c6950d2e18342ec8a7b096e1aa2096c12d01d12c164a6865f12692c0649c8af78cc222124f3c4910942279a555c6030af92a5e4a58661111927364408661124527164e289cc952720a432f882e942323dc507c65f11e111ee47b847b125d27f64fe88430b0e21424fec58d0b1223da4f4c8510cbe212a4f3c9390cbe24aa4e2c661138927364448663125d272e433865f10d9271632f888280eb01d44e249b780ea2c7a4d0c0751815262603a8bb692b701d45dd40db80ea036a48dc0751835074e03a81d2922f01d4507491380ea2f72487c07515ed243603a8b04921301d44e6426580ea0992482c0751625097e03a825e802701d4009490180ea2a5a121c075048523b603a8a92916701d44fe487f80ea27a2175c07505d5218e03a89e684c301d4130484780ea284240dc0751395020603a8080900701d44ad47c989b6177c61041919032198c4144011911a198c499400980ea2aa4008800907ba1d8a022c04503221e7a227c025089d136626c84e711ad145e23f848111e5102e33c867b11ad10262d08b88880f29542ab4405929e24f4246893287ab120447c43d3929224c447c8a3112850f2e14882b887470bbc34a432f873a114a109c0b71049056628a82aa81db0cbc16b40e3898a2a7a03fc0ab104901f60bc81ce80eb244c03a88b300fe242403e8803094a03b203ec9130816101403e80751166187c2d588ed0b2e243c03f890914e224141ce85ad108e1f24486862304de218c0c685370b0a010c23d879b1202195c580407f9226102c202807d00ea22cc30f85ad108e1f24486862304de218c0c68597121e14dc2d588ed04a61614203840900fe200c241804302b224145da89010cae0e042ab87790eee1b4438386cd03d206bc0dc887f05120ae405f8a490a2e038a0acc07f100601d4459840500fa102c489861f0b5623b42cb890f0b5a211c135887f02b2246c359891708a201fc489840b080a01f403a88b30c3e16ac287866909560c04225869a80ff244c205840500fa187c2cb890f00fe245c109891b0cb216ac47685ad108e1f2448689910cd2240423784950cae0e8a03fc9130816101403e80751166187c2d688470f922434311826f10c6165c48785370b5623b42c287b70ede25fc03f887f0cc206e42b9839d148e241203fc07511660564359891a80eb244c03e8405081601d42d6861e80eb0d44489807d080a102c03a89170c3e165c03f881b10fd0e8e4828381085213cc1ce81d908a501fe489840b080a01f430f8597121e16ac476884700fe01d448b82130d6e246a03ac07510fe211c489807d080a102c30f85970b56243c47686b900ff242451f8a71100609ac4824075922601f4202840b00ea165c30f4075880a01f4205862300ea1ad448d407580ea01fc1a8827b07a60f541e58be5188e0e8a40dc07d00fe01d4202840b0c4609ec18583a30d291f2603e84050816244c2d0861e8d2300e44d083bc8aa7033c15c434d83720a92113c27f0f9105f61808ba9099501f603e891282b310242058c3e81db059c555407d80fa28a4486407d986e07540be85c907a601fc03e83d50796153c2a985f30cce18642cb85ab121e23b41098159051219a411380ed06021a441a58993056a0744007817b0ca2117c224843a81db19a423782890a9e0754203807f00fa10242658023035a05cc15a82b9069603b41b5880315de05040218bb50f8e240437289c3149d089e33e82f5044d05662cb890f069a218c0ac8259131222ca1a6c21300fe01f41a68b4b060219f414582278d2e289c16d415990fe218c204840b02b222cc15f8a9b06260c84113415990fe218c1e9807d06020dac1b1831315360b0c40180a702b2) (ReplayFast.packedGroup 6 0xc341858819102e29c46448828999b19f417a89f50d2e1a5420884d50bb201fc10980bc99973334668869719961a52668c6790cf62092666c4e10be21a6a52bc67b0b9229ec12c818d14ae20fa644c3810cae010c240825911ca1d5c4dc4a9b9912333217bc259031a2a6c17b85c904fe1a5417a8426999f1a5434b84110bb2135461b4ccd996230b2516c53704b206342038a2c9997177c26a8824999330cc246898493eb13944fa4cc784d6252a616c0350d6a101421484511912204442a83cb087a024447d8481008631c4446826b0192252c6198c2c98e3199c63885a11289101628784050cd131c61c0858d008612042878a8d0512252c3348833080a2b141ce887107620964472873c848b0f44122409189422bd404843ed90c228d405583ec970720a44338a35170602ac63841a983520c2451b4cc584d6221a65fc82f197e21b25bac0ab16e93306214882f104220b40248cc100860e041d880bf14e61cd2661c0ab055a02dc3ca4cc1885220bc410804903b2116259fc143167d2286450883291a7234c4384af38dce1c045794093836a024a559c82d156621aa58cc04303d9064e40a8837061202ac0c9829f051a2c6265fc2ad16d90f2e01a83cb197e2a2e5868a8a997f0f2c631c6b5129d160e2d782650b06070c0fb45838b5e09942c180809743070458548c985ce10921e5c971006a0d4446482c505822fbc33484a108de29c41448c63108610a45468a2910a2213c1ce8ba1033e06bc3a683cb05712b561c085370e3e270c56a82c8995f138434948c9919231be637880e95172c3c27084d511ae2f1c42048c9806a2a2c4648c89947e00d2464c97111912a2e51f8a6b12e22a345148a710ffe1fcc406880b100e2a2c14480bf19112b56527821d0aad232646487f694e725fc29b8ad514e61b4a64ac0af10590cbe2148473065d322615c81af08f12a2e5358a710cd228a43ff880708de202c1ce81d9151511e62c384789903319c4294c7f90760bcc40a4c7d83463202617c2f105e6205a0c9cc2f033a064c0d0876c985f20dc0d381970efd00d635b8c2f0d6e00d442689c116b100d635b8035185f1ad463e893c8ab7051c36e40358d6e24ec35b80350ab6063449b86b5192a24f22adc6b710d21ad42ad893c9407066c5014b77997621a201ac6b70d3a0d4401a86b512792d5e2658993056a008c04f8173002908a61458228946f17942d0856b146e08ec010c02107292ce642c881901560ab45bb47218e42208a1b6c2e705c60db257cc2f3185d2b161848ac5053d2ace1568bf2946b0ab44cf80b701560dea212c42510dd274e51d8b0a91a70ab4450c0ab16711096190883086db20c443788a506430ab456440e195660fdc1f4824b133100d61a586b7195e20ac186803505f6213416280e085f727045ab4035861a0c4c190831b110a109c144867d176600d416a40e18d6e2134415830d069632bc3448c8918fe096457c888505f63254450893705c209fc32b82f71272165c42f846f13a6051c0a188d301c2010c50388f30e26109438f89651256282c2148bb104060db2469c46f0fb6235448388cf019224ac24888f30b1a20fc37e88d312f228d436e49d388de0d744bd872712561b9c380849113a6010c47941e581c20792469c6fd0dfe25e43c488d2997b1f1454549d381d207bc0f280bf019206bc0dc892b1272274c479858d192a24da57cc84d04b220ac1868289099602ac5ac81730336268c49b86570cce19a42c2859708de124449c88f30a6e010c1c08af898ff20ac63f886899770ab45ac4cb9982a09940fa4cb58156268a5f7c9711071276e4ed8837102a278465a49db93b62fba622c0a100692e7e65c867b0cf231145cf4b8d971a205265ccac3103100d62658035004605d43b14cb7902a20dc1568cb581562c624edc9c10996276c0118b50973f2064605869a91a72e7c46949db8512276a56dc259107d11063bb86cd0881237604f8adb11b932ce46e80bc99631fc41868ca511d213ac5ce4caf99121adc4044cad8fe20c344e088e0995713ac26d8aca93eb19f44fa403b807603aa654c697082232a217dc67d05f532a655484ec994f13ac26d8c46994b2e0434b869509b617646234ca389d617c434c42f785ee28ba63ec30d10550bee17d8c7c994302bc40b4c9f816202bc3c748979386155a2adc9e116b1155623b858b073a225a28ac5550c5a156a1f0c2830a290f261f083c8993b0e3c2b54c9b8e9a10fa64cc1970f1d30ce1d388ac958730cc34b49bb83722b0a113c1b9044d0efe4dd8027077d06ae0cd81ab0f3d17560cd81ab0f250f261e485d4992f06e43d44c958b422422456c5931159324e2c588f8971b1a5c208869509b6176458a48ad8a822e342bf800702e622b2640c1ab03361dfa5a1cc8112490f2e05f8b4286971adc49d41f98b5a09940fc40b381661e7a01ac033006a01dc03c8c0507960d2a0cfc4290cae067a260c4c10875324629b85890f6d31e61488c78991f02bc4174c8d814e02c43ca4c89991229620ecc65703b132266448c8b815e2072644c6b7190f02bc4154c85815e209a641c0af1051320632b894298ff0c3c4de85e90cf219ec34d84eb072531f634a86970822176426d839283b30e040ec4c1b8bb2306a17cc67d05f131ee2758c2098f331ec63c4049905e0e7441040318062)) (q (ReplayFast.packedGroup 6 0x44e33386690b5612aa086c9930d5a030e231866881471ab43558bcf0a061f9c30386011006020446b80a189c6024602e810c810b00d404289190d060242042c03501221a0c41a80350d72024466e868312a224fc53588fd00861204343868518420f7c0ea87ed0c8e0d5c1ac8353062610f42718ce705420c7418f80a1128e16341c082a30e7a0ed40368085014621cc05b8397166d028e0c689ae81431024619824481231ae41898035087a024449f88350fde0a2c1798c3b17660b5c16a8be701fe082c106817f00260204401865109c626345d1845d014902461ac83550d720a2c189843d01be030c05082f110621ab43558113001e2a2416e80a313261aac06f8cdf105607544fd80910c06092e5f6882082270a2c08782dd14ce2a22087c4bf1351028614582d70d5a12fc09c80a081870c4c01a835101be0bcc5d9810f042e1d0411080c3016e1e5436c879c821f0a2c17982d701fe0b545d98c3b087a037c05b81150226043c46886ad0d56339412585c3151227ec1c9800d02fe2704040865108362f2c22e805512ea1992468c0df12761e7c3f389fb19c605e41058081131a04d4214847509de2f745a8888a8faf0ab4396c0b716dd1b6633180c908ea10a460983e589de2b92085c8d10fae2692050c0a102150e1e135876884430a2c61782d505ae0a845ab8c2d13f604d44c940c38e8227ec5ac405988ea10a432a87ab0f4e1b4438787510442087c0c6818b030a016426783e5087d016623a80590db21cb436080c313720e1c0734ce785161a0c4478835056a0bcc05584cb004605cc3c24ce58d0630ec5d986ab05aa10ec544817f0ca11d8e05b876294770a2c5588a3b19be0b5c16a82b5014205e45d783d90046132a1d0c2c10742222a51dc6830d0a1a1c42b87ef111e20d461080ab147602dc1e64ce393f624c2670c9fb110530b6616888e96af2d5c4424cdf858e31fc1798971106133763418a5e99b724c44b8884a8d6f1adc65b4cd993c6280c5b64bab89de1af25b2c3e313492d46064866315c91ade6178bab138217865a880b7102d172e2f086948aa31a1435b43f396c62d942ab85cb0aa100861f9802096072c0c5b8cb710ac920ee3dd8815107628d441b4cd78cf230da5b1c4c916c5323e647869a99ab227c179882883770a9c15481bd037629d2669c17315e1334612982590c4e16bc4294cb9817602b40e0879e996b1ae449d4c9d940606ac64e879e98b729bc5854c51851232d246ec00f11b92b865788ae10d6b0a24578807b049a2bbc4c9434b831a145201ac0350d6a0d2a545c04318c51306429828909811d2e144874a8d6b1ad401a8a8a9697112c34b46b78b820b6a01acb4b134e314435b891f006a196462d4c6385c22f0262dca8d127131465388b4b8d6a2d2c65c879b1695313e4438bc110b12a561858a9497db20a440c826b105d2d2e34e8b4b0d6e314401a891e9697143c34e8b05006a209c5a58a39061a2fb25e0c259178220fa5f6c6790cf61a6c2f387bc96e70ea45b94749817602b43cf45cd8ba617343a449f393e624ea3a5c0ad18b51ad635a8c628827249405c883080db01b43a584128d6b1ad45f686b712792fb635a8c4f17da249a627c69d006a29c46274ccf91e624ac442826b12712e660648b98999702e440b4b9992f21d645cc43a186a20b041d04bed817220ca5cccb9914d9113e2278bec968f02e405680bb168d303e0568c0e99731adc64c4ca3817220ba64cc0b910552cde20c85eb166d325e35c88848dbf0a7c14686de960b2a345388b048167209c15686de815302a40594027804e0dd2614c537185228ba647c5e711d1322618589bc8b8b173c2a8454d8b8a05fc2a64c7390a6270456444c190620c340558c5a814b02942604c458426004c3b14879804a21e2083c10703552b5632b8ad48ff30b0c3fc4b138cee2c4a4ddc6611375196e238865a95ab161c56a47f98b1a1fe2615c663185530b61448c44977f2fec65c45558cbe15521e4c3fd0791276e55789da96cb0dcc5b24b5785122d5a4ddc5891375196e32d8c72973f198c64b41cb8526072a23cc65f08f12e161878ca287432b7c5f7432f8cbe0cba017c02f07411ea632f87a896fb19dc34b4af585fe016a0ccc545033118de18089c0874719f41d144d18bd21342123c63715e901f6123807c969f0a245a740d98066036404048c9919222925a3cc99102d2a6e5368b7d15692a1e5ba882085f317a417c4a73991e203251cc30d1471295e2df854c930f1724527403592e200d20cfc4290cae067c3a68897873a1d645438a728ab7050c2ad431b88e6067a01ac31b006a30b440a84e5061a2d1c51c431b863629ac01a431b94522a6c01a8c2d0636261c41084e514721a6c61e867b0bce157e03f821317090f2e1448a8d099629c4578802302e606b405e855f13790c6e01a8c2d079610f406f8ccd084e225c18d8b9f199e19e433d8acd177e30da18dc27f0636010c32b858d0702334464484e514721a6c61e8a56991332246658816991316340218c8899a31634021830d155e322612c8a2d107e20bc37e885f12f212345368828912f037c44b888705122a345388b9f199e132c2af8af1004605cc3c34b9f861a20b244bc04301be195c2c6838119122e7c14484cb151a29c45788183035e05cc0f58b6d0dfe14dc44b4c898b1a) (q (ReplayFast.packedGroup 6 0x17ac2f1886f12862a2c639469988be106412186228bdb00cc163c20d058e02141a887e7106224c427f855d943618041288349100604dc22f88d7086a2ff2106cbe3114a083404244bf8d5218041ee845f89c62ca2106c3410686253c3f38831126222cc35c893b09fe286c401898d09ae0c7430080da810b24c44fd89f28013002401a8835041a117c228808512a61c0c21e8313061a28e45848411097e136c4558c21062a16fc44782890837106c328420d806a0024042895308be114438187ef062610f406f830d0d3213ac2ae84db1156308418a888f0512132c62880ab004608341ec4577861a1a522aec953022a2fc222fc035001202144a98703062617b4144893512a219a4333899308be0ad4328857702f61bbc2ae8a568ef70b7c17087c88ddf00d4004808512a61c0c52986948bdb00d4004888f062a22ac04289530e060c4c21e86ef097f0a2c5f882f5097e041420885ed0d291bbe01a8009111e0c54455808512a627d441a45ed8dde308229ac9dd0bda278a004c03501be021400482c50e821c0c1d08313051215e4418810d0a69027e04f8c808e83253c358c97110a9106e055843a830b2c3c34a84db178d017614582d518b20b5c61d805d087603fc328850b02fe1ac2004c009083606122e1c5e709d6275a25dc6ab0d2e12ec29dc4110a761a522bcc30d0d562c24208869509b614ee2de83dc897f0bd4654441b8836037c18984510a75106e01a870306261ab4355841b114a0c542bc441b85162fc417a82d5097e10442e183dd87ba106a2bcc819061a2c2434a85bd181508de1868236830b00242288185010a253c042843d01be25c43338855022616ac1accc7111f50616042888d010a0c54454828b06b21144189843d10660bcc672805d816e1eb2004c009062a0c4c02e81851106037c29dc0350e0614d64c98c070d59061602e800906260c540c2441b80fe31120c2c0350e06106c08686ad0a0a2f1c586869482e306140d98170883700d43818c1f0d5a18042828ae915d6207a02ec009010a24cc20d8085062a223402e894e89e320cc271893c80bb19fc3408313087a037c14482b512e2017220dc08500120c544468933062604344a74009801202141ac83130f3a13c4086841a89e30d6445486ad0d561414300889b15c6104220dc313010a14ea004c313010a106c1ac843d0f3a1d0421385790d56180430185f50d5a141414584f112e2052c29a82f5103e1a5c00980088a6b2f2c33488fb152e252c42a845d0c5e06e42c586510dc614d43bd4741862602143a0879c8a770d6429d479d86b224cc44f82f505162df42088695155217645db4741810a0d644528085062614ee35586010d5a14144a7853b11ad15e644682f50d5a1aac5be84110a0a180460584ec8a770bd420844f1927a0bd435686ab08221414300839288370d644fd8933113e0bd4208869516fa176426a8bb686b319dc34188a885e306bc23c42dd88020b72019c67f0d0224c4418803311ad0a8e18d8731065d09162cb8a828217240c085411b91be1f9448888d707be269206bc2650b5a189a042c035010a091433780d711560c544478951006a046c35c893e823700d408cca6b160a2a3451488fd129a29c44a384810545036628186a104c2188a019c4ff0d5e0d4c30180330235035e122867f0d02192c0428313087a037c45283150d72036408c88850cce19a44b885ab01ae0ad208cc67f0d0219bc3258655023207541ab8ab114e20bc21abc1d501be2ba43e08a6b048e21ec44c84810086222418b8883138a0d5419784ef10320d4e20c84e306a50d561ce875d03b21be439c88870bc60c662d08b96862f1234449411997de19a4538846f094225c436c40d986ae0d641aa86b9010a229418a8319062e0914189888b1276274c06c883100c324c423a842910a61a0433f88d708321f9c48887e511be2294337864b0c8e195406f84e306a613bc28186a100c20af405f80dd0d0a026c3b0875b0da200ec074803f00861b3c47c86c114c6250c29d84f117c9018642987e7087a037c0d78a330232298c4a1806110de0c7c4a48b21159101862f5826100c10c7e2c48c91031a309c3bc411989c610642568533100609040e682310c46178c2d940d992761a0433f88d7062a222c3f3831309fe0c7a06bc4ab00bb264c06b86670cd2124423186af049e15e40e880d9000e05cc009841b0c26015426580bd02320172178c669094211bc33385850c960ad44c9867f0d02037c5468a290e820bc4630807f03a201ec06e42f18832138c17883528e8319bc4148a9319811b664258843151a28a44f48851033e213a342c429141a11545f2839b14290e5e12982590c4617ac43743538d5e14bc303880280c30c24030431f8d5e180c303811b01b220c418ec80309c6263208dc4ff0c9227e408d42f18a062bba02ec05d01310b761ff8a41120509160428035114a19cc18a824512a2223c35c8669145224fc5358b05151a11bc246894711fa2534151c19f1269091604288a5062a0c6418b831301be1ae412286ad0546264c0868c0685471ab427786ab10fa22143e087bf19c22f3c281847512e229ac30186070c0220e443d888901022ba4021858b073a0cbc04183df0eba01b437c83b2848b222c49d828913f61ab4105c50304160ada106c00f02f63022105c0df15dd) (ReplayFast.packedGroup 6 0x5bc53a41e590be165c3018bb9026a312423086470cfe1abc2be8a330726258c12681cf046205cc13d83090bd625520dfcbcb0a2e075434181350d72221446a89070fb623cc5808939037a09645bb41bd8b1606e40218655001207b454086fd0dfe1c04060897912fe25943938a2f0ffa0d743218281028e110c22283e309920e0c53a85f712c104d642f85970c062ffc5dc40e390d21f7451a40c7806600ac0ea8009087a037c1238a6b062e22644788883125e010c0dc858b018e19cc13f89ed145e094c12c87130e2e219c38f89c30d960c241648a2b03fa060c51b8233130e24b2063c7d9084e3354341828b1986219c6728259063e0d04459892d1006108c2f685a109f61a9c30f85d70bc62eda019c02b006625c440a40a5867e0ad2050c8a500b319cc05040338056037c019805908a211d405282f3114a19cc06340d990da218443589cb033d031e4b886670b561b62052c4cb0156314405b817312e21dfa02cc6b900b225c4426405994e2336a019c02b00b200ca050c4750852032413f82a9176230ac389840106e60b1a02cc655001225c45f786b9109a091c53580591132210c63f8851012709fc54d405997de03244b88451001210f41238a6b1132210c4288ab50ec21d6c368871b12ca29b4152827d050609fc14081bd084e01646728085842e1ada02cc97114d6210c3dd8475085222cc04180e502861f0c3dc40338056037c35c897119b62134017c247062d00ae0158033129e0a2441882f3114a0c244378085026a11d42288259001219cc35c893b0fca237c48887e70caa0a8421e80a1068a23b44018083041a108c27784fb0d4a1a9c06383dd0b6a03644a185d1031a02940a180e3075a00bc34684c9099e1b0c4d286f103fe087c384871d05920b3414380fc805f11d42e8818d014a050c21482590f4e1e8c02c8773040207fc6488b3f005e1bec0df809281c710f406f84ad11f214cc02184c504d9029612c86730caa00241ae87250f461a3426780a481b3175c2a186510b8e10ec007820e818f002433986b91276108c041847508a2096441887e511be244432a8035087a037c1e883df09c61f8425680a3128617440c680a50286031c34684c901b207fc10f87090e1a1c743b982c9059a190414382850ab20e1435f40d98286174412c86730ab61b1c4d286d70f1a14e41018b350e121c342dd8773192217f2063c18d0ba211d43f288df122219543d587a700b21c3c3a8820303fe088c08d86d5070a2d8a052c2590ce61954004835d0e4a1c9c38587a30dce00ec35d868c8147178c2d1861e814320c435c893b0fce2f3c05086af06a62ea2050c6b912760a2409a84510415024e3ad86ff03ca1152042c28901be214c09a845118b500ce4a780090caa244446f87e51062222c04982f306122294437867304fe0964019842908ea29b45d8897b0e26050c0a3871f12ca0b24165820303fe12d45b240338012229435c893b10621f9c1a88931006613fc04286810cfe1a8c46b869909c6117c2f1878b0282250c54588f88127195400480351222237c418888b10a60bcc18488a510de19cc13f86b9012610a423a8bb114da1c4c38f896505920b2c10184b50256038a049c009114a19cc35c893b111609fc41887e706a224c427f8033010a1924340867f0d46235c271845f0d321e2c40185e311f209344a18ab912920ea43308ad508da1c4c4b4408589fe1f9c2ae40338d7224ec0198084805700ac4a740918512067414f406185121a0c3e78bb319ca081c3b1402b81260a2421e80df0fce20c435c893b026a1144052802b068e0d144768803041a1a9427d80a111ae20c420d854b161500ae06f843d08a2029463981d50fce00245e780a30c8e19fc46b84e306a610643508503072e0364437802b06ba1c8c3ac806110060242030c7e7179e19fc46b835309de11d4228823d00c2031c5068685039a2f92015cc7308320e5c3f383530a0613bc2718bcf01be10f422880a50282051c29984ad14c6250c015809181220202015c43d01be114425688df122208f415e802b1291036620c85eb01b100ae2c4847508a2324418f876f0ef206bc0d987590e0e1a1459d802a857b07341dc41358d7224ec41887e7126213fc09a8345041a23b209ac03313f5029663981d505121a0c3e7833f06420b5c09a80a5057a31e45a08547175d08363f38803131a0c7426b88d70cfe12fa049c94f041a11d42148009006a195435c891111be222c04988a50ce609fc5d88a6d18561c4c163c71f12ca0b2c16484b5025616e4071c4f70ebe1d9a049c6b91276222c41887e70caa0024341828b01c60b1c1a183411166200c21280930c7a1a2c53685dd0e25024e44580c90cc611d421485ed09de024c22b81430ec21ca41f245ed931a135c25f40938846222c06486630fce11d4214800909de1a9c5d884570ec21d6c368871b13860a94049826512ba17b431185a50b3623e42e48943149e2522049c88b0fca237c488809310a50f96211865508ea10a42288009087a037c1ae83e5131a14c426284ad0d1a172466842c7851620c4228843d06423392071c88b0fce1e843d387590ea21af427782c7068222cc40180e3131917b62d7895c858f1a0c356420d929e1ae449d820d00120b1c340867f0bda1a8c35287e7106224c446b84e308be1e2c34c814111f2))))) (q (q (q (ReplayFast.packedGroup 6 0x20d40608946828700d4015888f087a29ac58288fd12e2120442b8043028624d421480c904d62534664814788b6251a0a1c03514d623f40218481048e239c3f789190fda00242468b890812217c2c28947129a195c1c087f9037228b439e87790f0621cc1da8a4f137610342e485f50c46094c1308a810a02167209bc28913260ae41a28ad8821b108451e40db821a13fc5b389fb08a20d0c06d84d5086a130c1678696821b179c657402b80560e841628035021a1d0438184c112e219a440a8289046e2c242bc830d09d6136c1a3869507ba14ec2df86a90ca21174285410d80560b14086813712e21ae44264137996a043601583a1058a04dc4b8866914e22054086846f0942229433986d8826f00ac1d082c501be214c418828917f2316c3f384ff041a2ada050c3f911ad024e2778bb08057024c050800915da20c401589710cce20545148a65105a20840218bc1155e2c4a07ac5d9072503662ec8acc814300ac0508289061a00d43818b090d2a104426d85d907b9031609883488143002401580350e060282060c0350e060c342e540a1861a061456185c316fa1a544b884db0bb22c541098acd00fe004c53d82f70f260ddc44c4093806a00ac11b8831006700d411b87b5001210f406f897114d62054410804300da29c45468a29105220bc549882d199a0f2c32b8427155e318c12c803280db25c440a824701be0c5c050404b80960ef2030c5070d5900ce0a3804308ea162c1ce803307fa03d416e4033873a162c02184810a1e00d40a1806112ca00cc0db81ed0dfa1c143ac873b037d00ce1ce848100661b1c39a876b0eb20cbc25984f680c3162c37f873703da06dc019c3b107660dfc036402f848e22642d68603048a2c7416c859f12ba191c0e288b3114e0d22015c009005600bc419803305122b14438806104b2024c49e814b08fe0d7439386e701d6010c53288fa812719a425083588073032453684f5054a05241f0403380c200bc0158833006624f44468009007222a413f805d179624cc0648b1b14d9017645481d5127a11fc0a5843d06a2037c02e885f0b2e180c44c84ab1892118409a86af0c8e19fc4b1857d14662cbc1268231039e09ec0b98309045a134411c405d91f6010c446827f11c624543f48009087a252c54b81b90b161ecc517871113da21c438b8719018a0304129825d04ae06a436586eb0dba2514515803b030e000201cc02b00c207540178833006624f423f814b111a1fac01a8009087a27dc1798093179616ac499801100ba0d0445984210072226448b839b04a62e64391835c807324cc064842908fe052c004894b075606e41a687110e261c5c38c89790072259439c87470e460ef435e835d06fa13bc28981e30d5210fc2fa8754812700d401789f7005601840ea8833006624f40a58009087a037c47d809310be04d42554093808620cc446894b0372162c049825911a5024e4b7835c80c300bc358802a806722340048033009321544468405048e29ac44c8cc711f500ce57c8a7113662c5c454893311f6024c4a5402f805600cc017806102de01845388669094220843338585105211d42148655151a28a44178a93009220b466081d908b219cc05f89f1084d018603080d8821b0a245fd8683067e0bcc16a8bb3099605d43b140d98cce28a42cb86690b0a16ac23786b9126e24e44798043026e2d7a063c683067e0432030c28917f610f45388061114a00240de86730cce161433484a108de075406f8a8d1452031c06c825903660d74392872713862bcc02188f7192223d20d9c259085219cc32a81e51422231447587cb11ee23d429b8c91063e1dbc3bc81b3036e1b4c3838b3f050e1d120f2c6550086239439e87570ec21de40df8941070217441a541bf82821caa0dec669094223c402186670b0a11bc0ea80df151a28a4497892d018e219c09bc259192223943bc40c78612132c6288197011b1ad40e84061867e0bcc030402f806600ac0178451011a1ae441580a183aa091c53588990495023601780330056028464b845103aa195401a8009087a037c35c80590fba109c34182f3018e217c2cb86031132229c25583b70d521aac312850b1166090c04684b71885031e34187dd019211d42288009199e0eac49c85ab069a1c4c38c89650dd61d1c35e84ef0d5a22cc21080e708ea10a434840a1805e00cc050802a80b3198c32a8058814311d422881d5001210f41a8824714d622644e280a10f8221ec4448043073a162c06381bd026e1a0433f8ae906ae117c35181410d3217ac2f18c4e826f21ec3e086a90d5a17d4300860712c6200c040845f026e2ba426b84c30a5e193420686110c2a183c1d98b030e6a2f3444341bd8d060a2c0de40c783aa091c44c8889073a11444e284ef09f629043ae835503b21be439c8ae9110e175c18c40a18a1e195400480350142032400486830516031c3e688f7069a1c643a386bd09de06f635486ad0c0e22cc40185ec818f0bcc1458683019211d4228843d04d6010c65f87e3042e33941a088b3100617b427787c50d7900be01580df018e20a4017816f8d7220aa063c0330056031c0b786b9125505be0ea800906a22f2c28b81bf114a19cc35c888511aa241c3ed88f304fe010c0f28b01127206e40de8a2f04ba095c1ad87130e2e1c64388871f0d961bac1648a2b0076) (ReplayFast.packedGroup 6 0x7f614f828d16d907a60f480af101907a645e80090172248a0f1cac716d9062601c88be826b166c52d8a688243194c0fe8c9081ef0dac1b181631035014e4b880b500a628a449040539092082c4948a8d1246014c3348a3f123e03dc359892681ef0c0407b836a80a709bc4328849041624a44f288ef0a6e014c16f8301124e19c432981350d66131448f84a513b2187450b405384f2099c4d88153024201dc137886504a62124105892913ca23bc48283651102206c09d889d0312006600c8052831319d40dc85370cb206342c687d3119a23fc23784a5092a247c48e81ed09e60e745cf82af03c606243c18781019617e4383873b03d201044b6420b93ca23bc3348a3f0cce12542cb891d124608344408b9f0efa270c1058b8f041e219413c82670c2632444d88927067a307a105c15302c626c419d820a841f0dac5c7830110ca3244493420d8cd20ce44c98c0501e23152105c63b0c0e2f62103c5970c06182209ac13503fb17443ba41ed89e61c5c38c87390e8e15520f2c7a913022f120f1c7b10d3d075e18289bc838b0e341c48bb4825b14dc0dc812c837f14dc1c086570b1a101c51541bd873a2bfa0dbc603181906ce021847f145606a437f415984fe2ccc0ac41a99386259456941498b162c62096c6f70e360aaa01cc03914ca22ba01ccbf5075a06dc45c8039145222ec3348bd5116a195c1c0866712e216142cb88bd0a6e322c3fd84ab03462374096411395f60c6a01cc039145222ea01cc1b717aa00e4645811280732f5445a83810cae00e42a781b711722fd4523866712e216142cb88bd11ba14dc096c0bd14ee04b40d4855711821ddc56e86cd183a052201cc039116e06cc5f04039991606dc45c83ad007222d40de881d06120c3433381a9118106f64b8883d19161fec0db88b9037a292426284cd029223020dec3810086163424187570ea61b4437c862f0a320ed20dbcc8b0f3622d451488bb037a0a6c53888b703662a340db41bd837a29c445b41bd8f3622d451488bb08a206cc546897109960a2457041b795e20bc445e41b399161fec0d1887709020e0432b842901920c6c5c3874d00861d6441e8ab5162e22f20d4c85d099a16b42d085ab107a22ec09688af0ba227220d1c97115be20f20c8c1b908f1061e2108624830b09ac48e408d85120234578417f806a24a4004881282ef19f434b416f879e0f6c2f941498d361a5c33d8a4a826b16343db412d917621740c6883c81bb04bc06e4127834616940fd411982e605dc15a4115824e04b2071c5e30c4d036e33b830b169619a2042c827061e2e1458f869480db2e4c440405d8a0a10ca024c009082500ce144800f134605ec2248bc8805f00bc019881480772f7c01cc48910be2dca019c971106200be004802f12e202e4424402f801231aa015c72d10690026004802b006a00bc45582e312a61c0c3bd402f801200d441a8035001200ac16f802f0e062e045848c1b0d2900be00480350056254c173803a801300ac01a800905820b141d0802f114a0b8c17089db0e8100be19f8085147500260178049006a0024381802b05be00e2017c049006a0024381802b05be00bc14584bb067e00cc5e58a6b1056012400480350e0620644148191023100ce01582df006a0024381802f051612ec02486950d2e207c21e80df00ba00cc27684ab096e199430686a880670024019802e80bb0cfc1a0828b0d2e207c06d84ed07b612f424782db02fe26f41084049801200d4381802b05be1a5c26d86950092229417085d914f5012600480350e0600ac16f869709b61a5440f828b07ba04542a84039937a231a017c831001200d4381802b05be0612008cba513750026015843d01be00bc024894f00122c4408980c7114900260178049127a11fc0a5894f005600e442a80e30012223400888a504fe20cc02e8bcb1266032453687190dd60392008c93d08fe01b40088683111a24cc08c893c80db1a0c44687e910aa238c48a8657179604d447d894b13fa010c1c087f9145a1cf43bc8783175a0ed452789bb085616dc1e4404980560b8c452802f009205bc35c8cba809300ac35c89fe805f00ac01c802f129e21545358359009100be287802b006a0d4406f82e705c62294341836d005e0cfc110402f81be29ac1238b3900da00bc18b8cbf02920ab405b8cc301560e1c65b414990ce2184135883681c7038c0a441198192293457386e30a2625e43ac81870c62236a071c02b02320b9c17188a5156600ac17188a501c623220c3c6e1153d038e01582e70b421ae4071882a823300e408c8149929e050e514894482330b7c1a882e705c6229455988c9148a10242d08b55005e2e0c41d8b3900da32fc13583ec807325c41b6894e805700ac01a803912a20b14528403b8fae21ca01cc02b006a254401c803b087a037c0894039806a00ac4a8811910ae00e401a802b007624fc0a58009179628a447e894700862f0441a88730612132c05b80ab1845046601a802b018325c44a8403b807200ac01a8a8d0cce0464535897114e219a4514894d0b0a18ac31c88fd10ae24d42378947073a010c1c083b10e6a1cf439b897f11ca270c0eb87a8807300d4015888f11ce24640048143127e052c23f86b912a61c0c4b88c8910ae21cc12c835d0e461c9c4bc87590dce1c0401d8039126a2f2c47e8043107e)) (q (ReplayFast.packedGroup 6 0x10ae27f80f48833106407a441b89c603d220ac4e101e9102620a80f4880f137c07a415b82b603d20afc15f01e9101627280f48807146c07a43ed893603d21f5c4dd01e90f9625280f487c7123407a43e1893203d20b0c16101e90f7e24b80f487b30b3c14343cb894203d21dcc4290dd10ece20183ff07fa14dc2c3838114010eae20083ff07fa010c2c583b30e6a1d644bf84530c7e09761ff84030add03d607a893a81df0dec0e180ef138d04d609a825c80c31a0403041e3852a154a087c2d103c6043a1c6c1d105690bee1b0836302c608e2148c2e901ed08b6253866a814b0a4405241e386b208b207ac3b901ea326448f800917d503d607a83cb126d03d664c891f001222e45f480f510d220ac56380ab18ee0e3207acc99123e002445c82fb05e603d40f18be919221dbc4bc882b03fa109c1d583cd8586089a1d5c88506aa05741308b56863f0b0c13f86331721078e64c891f001222e45f480f51932247c00488b9127e0894334846f05f60bcc2c486550fb623544838175084e078c1898339110a2bdc161827f185228bc214842d0e2624ac4b289c30f122f2c4798381149e173c1f941e381ea2d5c1b182c30372094c18f826f10d105d6510833303c61a0c0ba42258cde19cc45282e914420ccc0f1817586c61aac0ba822515110bee64c891f001222e4426882b05fe0bea0d6c1d5005d05f6180829f004625cc0d6817d02e6269c4d143938cf230c207ac93d075622e418083cd105613ac26d839301ea21021d2c3a507af054c08b43cd875622e449e8301173a1a5c34d867b01e90f2e1bc8b58879319ec50943b9990e20221d5c3ab10550ede14186a8875702bc40480090172247a030c23900c201da1d4c07905ad0e961aa8363066a0dea09ac135008e09821cbc26106d107a619c81e8871b0a7c1468b5887130a244c982b5017e06bc07486e3070f1d644bf8b68812b0d94120812f012a01da108c273151d000e00182108417000c10540f1800603c20fec00303f907ae00181ea83d3000c0f441c580060712013c003004d03de00180f681af000c06b43858006113a1bfc0030b0507e600181f88637000c18d437b8006315a1bac00318bd0dce0018c6480eb000c03a436d800626821b0c00313110bc600182f086bb000c57e41d38006074a1adc00312250d66001890e86af000c4864265800609921aac0031209097e001825e86a7000c1ba434b80060dea1a4c00307ad0bd600183d885d7000c1e6426180062402121c0030485091e00188ec848b000c4594239800621fa116c00305d508a600182608367000c39f41178006211a040c003143d01e6001881a80ef000c040406f8482073a02dc87700b62062025c48708c9005600a878e806f0bd40bb40158f4a002405c8796801b16bc210804a8017181c19d86ae80070914114800d0016000c11c8003001a002c3bf82470f2a1f9c514800d0016000c037807900ee26c40048799045a0b0c01b80150fce1e1c1a487690f1e0bfc17981b303060634511876d171e09bc08b8b7e86931f9c2488348848f0034001800b048e1da43f386670b561f9a1a4c9ef0fcd091e22880df006e15843f340378fce08b403c807700de0034001800b048e11bc2468499094212943ca89b10ed21e940648429048a1dfc01b80430586116c3c3410d8ada04320dbc56d0a9905160db8144811b15b40464135826a0512103c20702890d165558144826f15b409b433f8a6a051219bc56d17d90cc65fb8144864330cc0a2431d8ada279a18dc95b0289072e0e58144863315b44fe43178ada2732187caa302890bde2b6872e85e72a340a242f198020512173c59502890b8e55f814485c32c8c0a242dd9132051216cca3102890b4e4c28144839307240a241cd839a0512167c3a502890b363028144858f17fc0a242c18a9205120e3c1c702890af62c981448573166c0a242ad8ada16ca14dc599028907462b681d0853316040a242978afa0512143c57f02890a162bd81448507180c0a242818a8e051213ec541028909ee2b683aa84db15b41d4425d92ae051212cc5910289095e2cb8144806f0eb43f3822d054200dc0ea826b115a1f8a125c3330d061aaa123c6690fcd09164b887e6847f175c30f423d861a265a11cc78f001a238211bc043157508b63e08003169e2fea114c0b9001a000c005878e843f004c10a410f8d061aac356821f15120b541698299021d087e0078297021e0b5a105c04d01a6082c4e38c56841f0c1461240f198ae03c44e3420b89262a420fec2ed03d60574487881b043d07ae1b2836b04f2206a086c42100e616bc312860b021907a613a8ac1144a315c1b08862828b20bc0a281e883c70a2c1f54145841e05140fe41a9853e193c43c41459292051449c81a90f36248a0d4ca731292051449c8a7114d611ec47b8b7b041622241c084290cae03244b88851058629820a2c1e310da2524539820b1112199c33489710b0a16ac237885111ee0b0c0c68043045211444d3892303521b9437f8737028a20fc0f58aa504b608fc1b742298a1e037c65184aa84430a2c1148331144e1544076421f84ce0d8a0fec941105e07f405585d484230dac1b2833700e9082e105821105120a7c3f1882f16da0464480815d12090846105820f85fe20ba106c47d1411082e45e882f017202bc49180091019) (q (ReplayFast.packedGroup 6 0x25e2118457072d019e55e8097113a199c2d588ef0b5a2124033892905e61964097836306d60c4c0988053100a05cc4408aad04d6075c48e818308e21b7c0b64173866a0984265866906b205a40118173196612820ebc1b904fe0b0c10889ab054d04be04b889d0cce168449085ad1092161417980671252094c137811710ca0634097836506aa0c4c4408053083e2012097c2530486054c09788051326107c44040978cce16ac47785ad1092168417982e9144207f40f581830046025c137811712e6054c05e409782820ba41b18291065a01e4402888102d20b0c317874f0421019e333806705be0d84413835904ce0db2033c5a1124216b4424809710ca06342d588ef04ae0924033837b00a60c4c1b4861306b60dd460f8881123a249c0dc85ef0ba20792033c5ab03ae201403382d1894219a2033c2570b5a21242d588ef0b42248404b88650492019c021818d0a6e16141688881062e06e41618a2b0dfa25e44bf8571164e17d413f824b11390b4612482570b5a21242d588ef0b42248404b886500ce0bdc3344067919a1a0c33b889d124e32443b7877912f21c74383882700ce0d64440835b1581092604b88650b4224842d588ef0b5a212412b81d7119a01ec303800b067618ec1688c1f0c961a0444e89270cd2126c6488463092a1dbc3bc8b5d100a25e438e870700ce220204bc5ab11de16b4424825705fa09bc17d836b17860d8c4028881066608e419d826b012e022c48e8aa113320eac12e41d783ae1a0433f87bd08320b8c333830310ca09bc124862302d21a8c1b442e383ae1a0412e838a83af18ec22982e308760974432830303ad0b8e31d84530d520f1430782e3104d114e22986ad076e0c4c11c833d0672014c13c816908462204402862701ea035c2d583e3030a2122229c445022e01dc0b4842308a6188a0ebc63b042e075c1e28445022e01dc0b484230c4a114e3538368878b1ab45b386a904721ef4307816907ea125a0ebc1d7145205ba0c2c18511dd075e33b81d70717219433383038716249c33b83030c1a179c2ec86a908761ef21c5c5a1124216ac47785ad1092095c648876f12fe11c448e87a9173e06bc5988880860719dc34a89d7082a11ec3de860116ce1aac229835f0c450b8e0b08485092d092611c82490606209a12ec5eb0bb61ef2124c26f02ae01dc303800b0876115455086230bd61ef20e4c24900ed055623d8415078d01ae23d87bc806300c422d80d305b20b3c23581cd00d500c614d845b083a0b8c167825d05b20b9c1e0838b0392004c01884b902aa0f12259c2ff02c20d5200ec41d0536117416781c504ba122c1e08a99003907160b481570965012e21882cf00960a6c0e2423f858e08fa26fc16904f20d9a26ec67f0fa905362608924810f021c0a644d782660da226aca2907f90c7e01a870280cf019c18f415980ce05621f9c06707e5134e03385cc89a3019c4b041bb80ce06ea263c067098d0c8e0338322829b019c0a644c380ce1b1a25fc0670db912ee03387428933019c367449380ce29d20b9c17303a1110e0b4826087fb0ff40cd8b0a883f09fc19381b9058625da1ffc30109950ff6381864b053e00d456e43c7806a2b2a1d2c3a506a90f162218498878702ac05b80af07760c241e18ac70f310f0e05783bb015e002405b80ab0f4a0c2456343bb8fea002442e43b995ea2062033c06712210ece20f816901e90976167845d0775042e12c856680d7124c22780770062107c1e04069879627ba033c4bb11fe097448a83c7078a0f0c035806900ce0ffc1fe86690cce11bc2c28a2912162994475838107720ebc085873707c6259426686290766095a1dcc4bb11fe0ee432f82f2897702e441141c5883a0f7c24382cf05c607141dd448d8922025c246447187c619a2200c4150d350eae3068c4884bb0eac12e88b10c6e1c8212ec3ab04ba24440d68a4710010eae42283ab122212ec12e8bcb11d60ffc1fe8a29148e19a44d3890b100211bc47f85370702195c00483b3112a22c432c85c906021c0c34a43ab84ba12ec2c58911179623aa12ec9111452244426884bf0976240c32f890b0a6e09743c08747080223fc26185ab0b5a23ac422847707562644400440188020ffc2388a4089a31614261c667122112fe4888903097e2004260c3e50cd112fe25d865f078e0f141e1806b00d2019c334846f07960f8447588ff07560ecc4228bd7169912f64eb860f0d510ee620083ff07fa0ee225dc2f3122112d61f58696896701dc08b82cd0c490fce32983f28713197c1c4415985860562257c65f112d06ee33081ba833f197c0cf412d8cc204b2255c661185100ce24f8032846f0afc51642118b1608da087c333021d058e0b182108147105c05144a98a1e12a2252c50f095d05b6287816c8947143c27644a18a1e12aa24dc50f0a1503d629880f4893314ac07a44978a5e03d2248c52d01e9123629480f4891714cc07a416582ca03d20b4c16901e905460a880f482ab055407a415782ae03d2243c4f901e9121626b80f488f7135407a446d89a603d2232c52501e9059e0b380f488c3147c07a445f890a03d222ec48b01e9116e25180f488b3148c07a44578a4e03d2211c42301e9115629080f4883f107c07a441d883a03d2229c51d01e9113e28080f4888b140c07a444389fa03d221dc4fb01e9) (ReplayFast.packedGroup 6 0x1c40a9813d003106de22f873282fb18040be8b6682a3054418b41a181720c2a0ccc67d09aa228a0cac6a90d560cf424d410b84fa042a0c0c6a902fb1aac09f849a82c718fc21685c507e5055e5ad8360826b05841b5411d822e0d9a086c365021a0d8a04ac09506c504360ab811681f30584203841e8153002c1248496813f1a8422281170c45022604480df013e10f4054886f021a03e42d582d0821b027c437808901be0eec179810d106e2f2c4308a2910d6047442c8289087a17845ad829f024f0d5408cc17302310476044804301be0eec16181bf0306205c5ad80ab053e02dc146876c821b25c443740f3851205f2054c0a916f221ba054c0f3106e02a440b816116b621d2084c1d508a20eb413582d307c20c82079c0a901f203cc42c84b3102d03e6333886e81e7022443782570b5609ac43040f187c219a2068cac106b6199a054c08901be0eec04fcccb10c9025e0ec832f09de1aa42fa8a010ade144442d403d8b160e740dc8663085210fc3a687530eb225fc1c386f9085e15cc06583af076214fc29e840f007a1342044cca10fe901961ac883080bb1f444f840498672273c35780478d02126a022c24906d100962328368801b00340248c80801b0034585401b89de03d2006c00d137e0bfc418400d804a006c006880f10a622fc01a800912a2249414480b90e962fe402380a5182a0ad403b8065015a2bc43a4810908620174188804509ba15140c08199091e087a022c1f5011207dc04b80450ca2123c104821f0d4609c204bc1b70a9608d42f5860d1892235a02ec4310cee0174328854b09b22f1c4eb4065917e214c006880f0012249414e874a808f214c006880f117e002465c8924804b00344078025008e214a024c0ab1061011e03a8ba105123052012c049117d006e42982b9038e0a241988c1504ca027c0fb400d90a600340e382b900350036429804711f216bc00d81c103860194228827b004a000c45f803512a207241bf80a904ca01dc0d08421001a0e64313404790a601940128943000622fc01a895101a2070c0e081c904ca01dc0548047012e2492068c28910a6000c45f803512a2078c431804719022efa00dc003117e00d44a8899d10c6091c59582bb0036034413240258b4a000c45f803512a20094431804704ee049a012c64f052a2cac0ca802481a710ec23d8496819f00d452c409794ba11e40c18bbc80cb029c64180d313a2327a026c6a7088d000e04b804d00ca000c0538958809b000c09a804d041616c44da822d094e09ec1df409783aa000c0538c8080cb019406989c702c627441bd810d01f1019600181d500ca033c6408065012e03cc07880d100ea07e4158836881cb14dc2c38c16812f29fc0018065019e319a032c9c706f6058c07c8971056625c40f4800300462cac5ae826104e6000c4e3837b0046039404b8a8f045e047403241e992e20eb418d4163800607c40238261057503be3598944800709140e08003191a098c07781f301f209140e0810d892a31b2001c16305c603bc09a824504c604340f481af000611e4410400383e603bc001828904c60adc1af81fb0b4a20b40b1c0ef00060a2413181f301f2043415b835f04c2047404b816280cb01941fb840085c707cc077826301f204341f682e283e70914077804703e60e5a0f4c04d08b603e2086c13501de000c0f4846b021a09d41b4410d84c20d7c086446b88a2098c0778003016a11ac130835f008e03e40fd85ad095111ae4c98263848a070c131424581de000c122807506be2e2a131c0d10562289403b40ef84c603ba159c2b318d90c6e05a84a884a312dc24d4135863604d2122c1f501de011c1cb40c58d521ab4123824504a20312229c49709221074256441f87be10742454401879e106424b813f0a190ff60e2849685df107430f426384c60dea0bbc2ef02ee0e8c55480d887cf09f42b243c582ce0da20a6cac7181d039613a814d06c5021e072808701cd0ede19b881486eb0dd4439438b858606346488a550421063e0c78ace86eb0dd44f5817e86eb2d841b6c0a701622b1c3c243358e060cd42ec8576866b0cd43818b08866b136c63d432d87d61a4a18bc15f00ed0c5626d8b0886170b8c45a4241867209041278ac108c21aba008c01106161684492430b8cce2492181c56307ce187a171c06712490afe2628496852710ec1db401180222492087c2e9021d0976180840083a711ec20a87bc83930a244ef406b8bce10543494011990a00444328067116a00d44b888491242201416282f314ca23bc0218adb0dfe1c144e186eb1922249c3818849100a1dc4583806a82db0bfc1b6414d84c205a4001408b86c60d940ab8074802324940088067116901b60ab816904be08e41b14011924a00d400889290116249c4b888490d7219a40a682f3100a05b403640b386722a9c12f836281230bf404881d281170c2c4ca4085847608cc04581310391004600889270be2177c04287bc80231794036825d01662274149884904fe24844928067116a00d418a82bf12521a04171843b076e1aa451785f500210b8e49280670d7222d2149c97112490a4616784b8810b19ec04242298452188a124c15702d201da0f2c3fd143101ae34a86970822176403541858372010c10881490d92062c12a825b092505b61e583e3030904be15d829303a1)))) (q (q (ReplayFast.packedGroup 6 0x2cc044422984520222048c091011105360a6808884b70db4044421785f20222087c217021d0216042808881e7085c079424f958e0222110c2170441083e107808882df085c0b74245842e25ca06dc0db011103b610b80ec84770d5c04442358dda0222119c25f011108be4be8088845708ac044422d842e17ca10fc2690111018e10b8062843b08d4044405f80be022210dc2330111084611d8088840b085c18841e98bd602220f3c5e90111065e0cb8088834f069c044419d833a02220e6c309011100fe01f8b2c8317073412441158372010c108818502921b240c5834d04b6095436081150931079633d8bba83c3081404441df878620720eec2e50ce609fc0dc8a2f0e261c5c38f87a30d960b24346821d0436079a0a9cb8f011104f6180813d06c1026e04d88ba827b0dec0a9800b04a22df209bc37b06d1026e04d88a2813f092431d800b08aa027a083c137020e284c26d87f0826f041c18084111862311a070ca130822128a06bc5f1060a09bc0708ad0814b203c17980a50ff6035c083c8e90bce30643f840d7814a1fec3f8830719490296656880f035600d440987030cce19a408385ab0ffe029401989a7026e118c354860d01ad00ce2508033011902963348667183e1ab44c9860d08c604f4128869280bb0294606805d049e05e40e841b5853e334c04641078cee0c3408341b181e220120d7c537036106ae0d78813006a1fec0d581b483b7107414d81c4836b284c1808c8e8363293c0f1876e835f06ac37a8b7c835710143f840d78c2218042c283470b42035c0d589d7194e1fc20d5c80b0a6e1fcc35183390ff60d1c4088669140a20140d58c9101ca02240c184cb061204dc57786b907c506ae35c876f07c6078c40341778bc60c0a095c7a5000e0fc2083cb7d1862329a07ec5d90bce0f1a07dc9e10111035654a8088817f179404440a189ce275a04dc945051605da032c3351069005e4a380351175001610f8017128609144a88035117e026c044826f0b1a23e40ef8585037206bc15081d505fa109405080a7101e001449882cf086e0a64166806506ce0d3c06a8c1080cb00d403288be800b00144a888a50cea0c9c13f8035117e0bf4137865d0542037c53687150f5e02fc14c85f50d3e13bc279841d038a03d41b3849707be2ab45e9804f077902fe32e839b01f602b449240a1848a026c04480a1017e1e7a07dc429019229b423a88ca817f254401a88bf05fa2b1a050c0b71061026e00b89430b1a23e412281e103be16140dc81af013620c44a88035117e0bfc05f8951015e03f4050822f07b102864988689042e00d445f880f019203ec05088a5140e1acc38c816101f2114c3a38bab1249028617f828b07520b6c13c842102ba189c08f816f0b82028207dc035117e03ec08381fd1149041e338827f064e0b945038c35059503f64a8865d0c8e02bc1ec8287101e24c41cd80c9017208b205fcb0f129d026e00b89430b1a23e41228951006a22fc0ef81b910620bfc04d894f0726300a04dc951098a02fc04d88a4817f00d40fe88be8137250c01a88bf05ca026c3d08979140e1acc07c801d126202bc064880e813b0b1c46b409b8ca619c42e8868c805b11ec20a88d6802f07940dc827d048a161400b8209114a254401a88bf1446085c1748106802f09c4122895103d219c40f284b1037209f446f81e103ba076c0ef8585036200b413f832701361e843d589790e3a1c3c503899f01120b9416580fb013a03f411185c909a63364362837d002d026e122895104e207a40f281b904fa077c2c281af013608244bc8a070ce200d445f82e5017d026e1228951064e09fc13881e90ce2079425883cf037209f42a78035117e237c0ee81db03be16140d78709133e022417280bf140e1c4c38a871f0f5e282c165820301f6026c07e82230b92174c50183e7097606ac3b284390b1e0eb45b8846d070903f601a88bf04e60584418409b848a25440f4867104fe0c9c0dc827d0b0a267c04482e5059603ec505820304e207942588035117e19740ee81db036a026c111827308ae071204dc67111be16142e484d30ba60f9c37985fb03561a7c04d812b01f909ce01a88bf00ae20c417f8485023d02fe1e7827d017e09cc49882d9086a121c14b8467059a117c124892516e219542e4860f057e1a32139c0c918dd09c612289510d6607a61228951006a22fc2c289b7129d07962c281b9035e09c4122895104e61acc139824512a200d445f85850372253c26a81e512120cfc0f44273848a25440dc827304fa00d445f8585189609dc46b8a630832189c08b81c519b20fbc24b848b089e12b45018c6c84ef09f41e8823f083a2dc2139c585037206bc138cc4b19b20b841c84265801231ba131c013042601fc1bb422d845a2492122c1b90b0a06bc10f8345045f0b04585422d88ea32f210fc5850ccd082e004880a8413267c04441fb91de133447d41f9805e1fca0fbc1f7082a13c20fbcb2f080a20920f9c27f064e282a0ecc39d03b2196a0f8c58d09020e044b289c30f1207c20b1c0430b1a12041c08b9b076a1cdc4b289c30f12058a0f8c163087d07a618384a283c7197c1ce875912fe2e54197412f825e2d72023c6af008e1aaa0e4c33d09ae1aba0e3c1170c2631720e1c26f011106fe02181be812f10a41c0858d0a6e0e7432f80968383) (q (ReplayFast.packedGroup 6 0xd8406882ff014d00ae0618677002a043c452866705e628a44b883ad008e015406b89a700ce0244036884f0056071a06bc055013319a41798971075a003c25080b9014d025e4968cc5101501560618677008e005408788a505e628a44b883ad132202bc03380911059011e1798a29002a25c44a28855031a011c4c88a4700ce2974499404792e2215417983ad1022011c0078146808f0054514894512e221540c682f30cd2269c033808b1066223417f891a8017030c33f8677002a043c452866705e619a45148971075a183430c8617045a01b40b683e90152002c4d38067012220ca005c6690186199c30c86170c1a005451486770cfe08b41f480a9039205b424d800b008e0dec04b40478cce183430c81c90cd2185c00a8a290cee19fc11683e90152011c11c831307f205b4036810f114a0bcc4b883ad013201540488815126602ee0c68a5c80ab019c02980bb00a902a605486a508c20da2061c66705e619a44b880c30c1a18644e7816d01ae06541f280a681af28a433380c30c3218344e7897100fe0ee2061c015021e22941798a2912e20eb450e80b3139e1aac19e8239022e01b43118423032a269c03f80c28167287431d8015021e229433382f30cd228a44b883ad0c2601b404280b3134e0f8c03f82f70187019c048888c816705b41798971012e011419c80a7876e1fc204bc2f312e20eb4007819d102902160b68a2900da005408788a50cd211bc1798971075a26442608a4700ce195c0488815012e24ca03fca4700da0a8401d8067002a2f2c23882f30cce043c452809102da01fc042883281230c64334846f002a089426682e50242282442140858cee28741d580e080ff20543f8830105be00540c6808b11f607ec112812080db01b45e88362805f0d8c17f866913262cc4017800f04820112017cb3105e6269c017860715ae0742036c06d12e2213a036c23900fe0754015828304ae0c3c0368231189230dc33f828105e219a2015c339110e0ccc452827f0626202c1618a2f0e321bac38b86cb11b21a74015866914ca199c23788f50b0a010c0c280e680ff2f4417d407b826e0f1403d8607148e011a036c207061e0e9a024c3db009100be0618c3e801f299419c83a7005e081c303800f00da0374068406d867204ba007c00f052a0e32024c67f02f900be19c8bdb0091004e009807e802b029c5ad824f002a238463a80a716b6093c1f8801594ca029c5ad824f150e029c0488b5b049e0054008806d016600bc32580d714921d4c17981c302a625ac52783630b92021206bc4c5099a1a5c45040b38306024400a80110702029c036847f16b6093c17980e50eee1b345248c41098a03544504091814e2d6c1278a2917e500ae0538b5b049e00ac06b80a70cce2d6c1278091057a2fca048c06d002a029c0088b5b049e199c04880d702ae02cc06d8175114a050423f8a2911ea213c4438043058609fc0e180eb06c61b8c18989d481b7169c5f940d781b601b400a8011014e2d6c12780fb0122035a07dc4c5099a053c45040db802a01b406f80c18cd229942504091814e024406040d7814e2f2c5ad824f150e064c00a801100da29243ab86d1014e2f2c33480df16b6035c16180db12360ee206dc0a716b60054447835505e6070c0b9836281af029c5ad824f002a0044521814102ae00aa053c01500220f0c40e8015002200241e187f1006a01b405386b9106502c633784ae814f2abc12d80a7016200540368aaf01f6207c5be8349094502b643b888100121fda02fc135124100565a3843d002a2d6c36f814c802b00545ea402f96b60a7a00ac0d7005e0a3414780b501760052017c02f089219a2017c181132205ec06d8651032e073405d80ad002a19a44d38c61093a112c226802f0cce0a740e68af114de05e402f822b0c3a0fea02fc6670b0a19a4237806d043a017c123881502960b143f8414b90421fc44148043073a052c1c441979322036c05d80ad017200540cb89c1099607e401d81ca830326440bd81df00da07a40c0867f18c201fe03f82130029060632883dd086216f40c041df8d021e420e5cbdf033905ee323837302f602e44c880db0cd2269c24e8af1005f1fc40ce802e837f06740fc4147911a051c408419d90420cdc3f840db81b602d405d80ad002a269c0e540db80da1ae405a80db102206b442a81d50cd2122424e83a705b9062e21485370702078c64d4147926609ac47d41098702010c24086550dfe1c144b289c303e21e243758b63164a2dac2678a8509a101b633483e501e201b400883c302121fc209ac20b11750426004881c80db01445ad806d02ad01460288668811b1ffc4788843058610a4615408b858606fa028c08b16b611c40e181351052022c0e18b5b026a0f841f283cb00a22082045c17f00710146008817f03be0424046819316b60674045821f06d60924028824d03e9044e33c820e811b2d6c12783f107c60754046846f0086044c14588a5028e0ee2089cb5b053e060c11a80110cce1614179826b110e14dc08941478586032446741138cae0e04089408d96b6093c046410982fe0304461885711fa03c4334847116b624a423783e5126a093c4098109011b0a2411d808d03162bc2084c0430852223c08482c30192051a0bfc0f10cd20f940bf40d7806a0dd2044c0d7011101b603680888167) (ReplayFast.packedGroup 6 0x19a00bc2f30a6e003c01c882103fa22940b08003001623f4338896700020bfc259810d10ea016c189827f0119000e00780390016000c034801711f611c44108161060e10140f2810d187a10042af40178cd2003c01c800307c2019c1f1801700d20004011802b0066051c1794033801e00e40018017005600040d582f3077200540c6808a805707542a780010056005425980f2805712cc4194023801e00e4001802312e220542028b48804720cc42a816105fe21d200bca29001e00e401189448007003c01c8003002e28a4011c82d060e079406c86951832335a00bc1430007000c00b8023001e00e403389710056139c5a4402b805619e45a2402b89d22052011c0030d61005e00186b112e2003c01c8003060210f42a780011692005c5c640198e621af200bc301002a192c33c867b0d1e0a7c58a82450046306405e4003801e00e40008003020e2042001c003001e00e400b8019134e2f2c03388fb08fe003c01c882103fa229418382f30f96019c0ea8001002a00ac1dc83ff06aa04645ba402b831a19d42c485370cae06e41618227064e09fc389871709561e2439c837104021b6a00cc01700020304007843d03422f7c410401783aa153c007803900020eb4241801505e6005c00c802b017203cc0ce402b875a00041684019906619a405c84a0802f00540c6800f00720bcc02183ad03aa00044d38067011603941dc87790da2005c41982ff1142049c2654017801e00e4179800106020d540a081730f8e02544c940038016000a007c0170d72003a00bc00b02fd003e0058035000701944a94001945225c44f280030542002c260801700020064452800f0056314c47d803310aa254c193805300760bca015c02f00560052017c2e5002900ae33985d10d66002c47e8857005e0e0423e858d099a224200cc01705d2013407b827900f1000605a8003002e0bcc3308a470982002c03386350032251c47a87df11b2213c496858b037213cc1ce81ed065e1d7437c8739008215cc2ba862d0a7e14f42fc802b055e033406584bf098600042638383007900ae18080150d120d442138199013600dc11083a28033005c26082f300ce291c00580191096215c02e88428033019c4c78015148e011c17940178006002c01c8017006a215c032800b007200d447e8019132224a200cc039001600d44a986530b1a0e0400a823705e5000e005800307ca27940158a7f0cda095c02483c50626014c00c8261110e21ec41c805108e202ec441401980060f944f2802b02ce29fc3368049078a0064005842301ea122c25b8a470a190066038813b003101260b381170c3a070407a402b80160122001c2f3001600ac02a89e50006223c443887b107229fc24f849500ce220c02ec4f30545000e0058003074a215c359830110a90156015800b007200d452f404d86ca0f5c07b4049819e00e201dc47703b100be4c880668057002c3348991019e129c24a8011007200ac47e887b074a0c04634402b8016033c01c802b126a220c35983a5060200ca015c00b019e00e400a80bb110e0e94180800f81de251a005c02b14523254015800f0cd21254179802f14ca002c01c803b009a012435c88fa8093012433b88210b860c542af404d802a011e0c68a5d190500ee01586670b0a0bcc334849508de00544b8802f14ca003c0058cdb108629740c1803b0c9619dc341829f015e081201dc657031606bc26284cd0b92275c42a4033948e24ca017c02b13220042015c00b0072003c017802b006600ec017800b12e20bcc00a80b90512269c10281b4807700cc4b88145018e0172019c0b9007629940058039140a06b40df82f2805f002c01c802f014a0024008802f12e2299400782f3134e00cc33440458d3a0e7c0508012805f1a74017803b14ca002c01c897105e608f40df402f801600e40088009196100ae35c802590220024493400f80d2002c01c8971002a1304012800f14520bcc333866901e2017c2f7858508de0f8c00885d10702002452787f3100e1dbc11b8429035e02c4056400f805613040058039001e2042015c4c1001600e400781aa804b130400580390ffe003e00480f10021002e005800f0cde19dc3418971114a0054514866914ca0bcc47a884311f6259c29b8c9105ca25ac090802b063a009423880f104fe23c403384290c8900ae4c581fa804b003c340867f001601a42af887b0cce106419c866906b60094054400f8056003c3098666801f002c0078a651335003e53281d500560a0c2fa863b001623140228a2906ba01b40418319005e23c4507800f10f606e44dd8783008e1c6c38387ff058603241528c39031e0c4c0ac836305d2109a023c02b0016013403d400f867201ec007402f9452002c03f887b0672291c0174045945200ac141800b0c760924068887b03aa01b403f8537008a0c4c1998055114900ae31d800b0496273c35586a9114a0c4c19e8239022e011c43d802b0856108c31285a10b5a095c036853700ab002c124827f01e20d84033830112ce1304046822511f5011e2d5818680571aac19e81170626092c45286a9139e002c4b88a2902da0bcc532806d10f6210c03f8251142623ec0ce809100a5002e00586810c76018413c802b0d52312421d8099027a0212015c00b0d02199c30680b2801719a41798971001600ac1f28471013e))) (q (ReplayFast.packedGroup 6 0x36028841d015e00342d1862504f2045c1218135027e03d422e8126801b02bc06c806f0002010400688530b12250a006c313001a070c081400d805602bc06c806f001a004c03941438002214a039c001098a01ca0a0c001129d01ce4a7888b1286194c039413d807a04f40288010827b0504046806f0b921314000894311f2293c1c08440811b00041ea80a880df01bc09e8619020501be02880af07ea004c20e80d9053618940e18141003a08b4029808d024e01bc17040c38002030a09ec13700a2004405784c500260004015813d0c4a07140e18279022e0504029810d026a04fc07a846f129e19c4429894311f2022c0448a088283013c059413d8c36040a09dcb5b011904be00080a9001222fa057c3f50b7a000402788d6801b00340978001007a02bc09bc275020504d607080dd00ed03662d7841d135902be057880e80b7041402d80d88263018417a400d825e0754000800c825f00f4000880f025300044298001058a0b0c45f80411115049e01580110b92131400980010092054c01e8125129e24c4045867115390496000893108ea02a2039c94f114a0774429407180e601c407c84de82431acc4a740c391be1f944a188f910a6030c05441058c8e033406580d984c60a12037c0cf022e01bc07082c101de03ac14280cd0196036413183a7082e0fd430f41038092014c1b5408b8116253a02ec26700b9015602a867b00fe284a02ac0550002235c2f3810502061a6a08fc29b030d04660048078822b0a6c17741118902010c0928a42810b044404240d381a603ba01dc11f007504460af803a821f106c01d410982ba00ea083c2ed00750416183803a820713ac01d4101820a00ea07fc101007503f607f803a81f7040c01d40f98d3a0d3a07bc69d0a1900ce354803281e71ab401940ef8d5600ca075c6af0065039e222803281cb0d0401940e3868600ca070c33d0065037619d803281b7141401940d98a1200ca06bc3330065035619c803281a7181c01940d18c0200ca067c283006503363408032819719fc01940c78d0600ca01cc4810071021e1618108805300a404340c5801204a2061c65702c503062c58184809719840eb401d8096007204cc001013102f612c823e8177005421240b988f60f2205bc001189902ce0008c4a816300045e340af8742068c45f40ad800223e2055c0010fc902a6000880e814f000446f409585122e9c04a82b6814b005449240a1885600ca04fc4cd0ce60b942a788f901120832036c03300da313204dc0710066108c1148627055a0a0a04cc4cd012f00ec4a78097060e0e4a04bc30718062c3a048c45d090e03d2046c35508860432045c2e51149022600088f90b1a250a042c497009f121401d4031883a076c167845d00620f04245804f052229e203fc4db007500ae174802a80f703e401d4079808e0042012c025118101b6340829280bb0b3431040458002189c31182ad0599004e009867b00b9004e0098033008a03f40098033008a01b40aa804d0d3501b633c80690d25011602280558bb219e44af404580022f1c12e88d6802719dc0098a1300da11ec02a40138026275c036804500ab1a240fb4045802611ec4eb4013802619dc0008bc7087611ec248848d0189004e000801308762f1c009840313ad004e33b801308b212f2009c06d0d12011400986af0c0e01ea009c06d00aa01cc009807900f6125a009c05500da1a24009800903560594022c49701a607da009c05500da004c1f6816503a6125a009c06d00260114008401380aa01cc03685e70026034c03dc15100750156036867700aa004425a83eb065a0fb424b85e7026205ac08881a10866004a02ac06d0d12015423d81f680ab01ec00481ab00aa125a03dc67700da01e4062849680f311ec20a8aca80db17644eb8069880a00ea033c47b082a2eda032c035117d018605b803a80bf02ac01d405d862a00ea02dc293006501560ad803a80a70bfc01d4051880e00ea026c30d007501260b0803a806f085c01b4047817200ea020c4b3007500f6057803a805700ac086403b800220c201cc04305862a1408a403783ce2abc34a831f0cf2035400080370112102a01bccab103900ce00089508047270c4b28789150a0fca00bc48b092e045c22784ac801f122c24b84870959002e20c80e28007051c42a4001800211c401180028003002c00186b3001e00040d8800f000225c43f988070006002c338801705e600cc514880a806711cc0c8819f0fed008e359800a801f002c00186b3001e00e40118667002e003c01c80010b4216b412b8033109e11c404b84b3105900ce00b838104ae16b42c284810006003c01c801508e21744527876f0eee1d6439d80331096205455a84b315e900ce021838b07620ee41ce84b3105100ae03c816903d5002e00b8003001e00e4000800b102628a44a38653005603c403384810702199c2c285ad04ae215c29b8043002a11c40c681bd126900ae3338003001e00e401589a700ce13340058a29128e005c2d68857002a17440c689c88057002c0078039005627ac033402b801624d400b80011026120c0018a29128e194c1d6843d099a0e0421484a1087e29fc336875310ae095c37c8043073a2a9200bca650006002c47e86b308e2003c01c8821002e23d417f80ab016e0de43b44017801e00e400b802381e2) (q (ReplayFast.packedGroup 6 0x125c00984ef003226e2035c0c300c901a605b806a80b702dc0344027808e029401b8093004e008408780fb0075013605280cf013a013420e80990162016a002c29b013e001c002404d809a029406780b50209013605280cf021900ce0198047124a01dc02680b700fe284a019c047124a00cc03bc265117d00ce0908077008e0294067809d050a02d41d38105012600cc06d80b280ef048403b4045808a2c2a061c1d5003501de14d80cf023e026413c80d880c7018c03b80ff007500c60108210800b00c4002400b80160012059c0b3000902fe5a98004817b042c00240b789aa001205ac177000902c605e8004814b09f400240a38352001204fc2e70009027612c80048133028c0024095967a0012049cb710009024664e8004811b21e4002408998fa0012043ca030009004e00983d280f70de4002406d94c60012022c19b000901062d18004807f0e3c00240378ac6001201ac569000900b62b580048053151400240238412001200ec0bf000900562d480048027153c002c005002a00140098037129d004e00e86b3002500760028047014a001400a802d003a00f440782c30045007601e8005002a0074011c88b002600d40c480050275007600280bb101e004c01a818900920014452832704fe007400680b70046107424b809100d9008e002801d016e003401680290026011c01a818900920234007840d00450076452802d002600d40c4800501aa070c01f841d003a189c3c1829b0e36089a01fc013006a0624024800516b6070c1b3802d03aa0a84014808d004610343118627007e0ab4087804f013900fe0238013001e125c01f813f01ed008e40788f9008603541c0808903aa1f9446f80c3076a133c39e87370da2008a01fc013006a062400281c3092e011422780f8805b004c01a8189009200145ad8853043e0daa014c005002600d40c4801516b6253c089802d045d007620e86230c4e17d44dd829a8037014c0588142800b000420980d5012a024c0a78099000a02b406f843d011a00741c080ab014e00042e88041009204dc09480750286063404480430a2a021c41f876f0ef21ddc01f82550eb21b4439d83b5154a103401484510d7a12b400d402982220dba00ec0ab014e17442c38a4f0ede1de4020813712f21b4438380750072050a002c09501320004002807b1249001604a841d0132053c06f80010126004c06a80410092014c03a865d026e050c094809f053600744988125019202d41fe84ef0d7a1d843ad86d10e36270c0148005055100a61a88329065600a205ac09500020034087804f013a045204fc0d5031a025420e80990126174432986890026260c53e85f504a6188c1b380fd001a05bc09f814b09150266009800100c9025600986b30127004c01a80c7031101fe03f8679034902065d58930804b033406d80f28027004c012805796b6070c05a401381a60094049800101aa004c0688413019e025445286730d12000404585d10ca6063404c809f0d1a0a6c08f87ab04a6045c13c82670e1e088c07080d900ae03ac20b81390102187c02983f50075034e01280c780aa0502058c9c11615025606380ee812702c401e802501aa0004054894f0ca617440688c910ede1de438389790b12063405580a700a6025403a8661058606e453e803f1872063c1298093114a05c436080d281a300940a1827501a1034e13f83230375034602980b586c60dac084813481631c0c012830100fd02be02f81308137031c06b810701de03cc1b28363026606ca049c0c701ae041c069836701e604cc09e4025804a0134381807f81ca1a5403f80b0804b009408c8188804b009450280b5004901d6000888a804b004c0c486b9007a0092036c0931261004e097811d00da004c097406d80da04bc0708075020501ce063814480db011c097806d00a602541dc406d80da04bc02480d500a6004432b800110a6253c01e880f0586026c0658931019210a405788a5011609fc3398059025a0c4c067807306cd02be02980c701ae0a2c07182d681370b0c06a894f0ba206343f288df025e23e4044804307020e2c24080870a2a07bc3bb82530e760d9c1da831301ae033c20688a5011603f402c80a1126101b6023812f16b601b400a8095111501b6068812f16b6012400a8011129e02bc452827f0ce601b405080cb03860d9c09a84230136003424b40cb8142012422e83b301ea124409a8409009e03cc06588d680db214c1618b43025e2d6c02480d512620324214812d01ce01b40e1809b028d039e5ad804902a20c4c1b3823301ce03cc06680cb11ae043c204849682a30b0c0628a6c815f035c05740d1802a31ba004c011001202a2002c2a50c8200143db406f81960344037414f807a02a2097c03d025e01e20a6c1ab10210396026869681a7031c07280d2823f0a6c08f823101b1052e22e80f681df035c0774147826a0d9a0a2c0d701e50476381806980d2284a07ec497001a188a071c0fd00920472057c053051602bc071823300ee04241b340d58002250a04ac0d5012904f6084807681c7031c071813c815f031c07280ae827b30bc07e82d681b3033c09a810501b1049e05080f2821b0a1403783a681b3033c07740af83c20b52039c0eb01ce045a037c0a10065014605081b6801b00340288001124a00f4097400d827a0034009c0530219) (ReplayFast.packedGroup 5 0xf40008047001100060c48001001600f41dc8005003e001c0a68021012e005c0a1800308e209ac05b830114260e4c0334007801e007c0298049002a001c23880f100be026c03d836500222294189802f02560b0c02c800c800f007c4078005001e001c47c801504d624c4050804900a601bc00c802506ce03ac46b861500250066002800711f200543f288df001e09b4135893100a20044029801b00321c7c34480a100e6022c03788a50ce609fc24086550586324c0dc8661062604d40ee82a705920b2c0418423010a132400e820303fe048c08d401b814201cc05f801a803f007c063402192e2025a00fc005003e011c0088015001e001c13680a7015602a4000826b094a24c402b801912ca0c94234401f800e02b200ec00500861c5c38c86cb0dd60304074401b803a070c10d8211000a001c136805100de008404a8035042a191c06e812680070014003894f08e2000a00bc00711f60c0403480b90726157a007c0c7007a00543598689000e02b403a80a9001e00040158016803300142c587130dca1bfc01c4017800a0b0c0dc88a501160f3419387130e2e012c38f86cb03e608640a4400f80a6003c05f8007008e00740e18016802b001c029805f00f602240238061015e028c3bf82eb0692005446b4017806200d2009c10f092d001e02a8a65000d00360308794800f00f40028007129e203c00d800b077206e41618661008e249432a802b114a09fc00680cb1262032406282aa801b001400583b900562294020801b008e249402483cd0e321d1c009800d003d004e20e848b092e11740404007807a01e44a78007101e004c452808b00321e844bc8016803319cc02084cd0caa1a342e4801e802f001400583b904fe0104330801b058606e411382ab054e03241898931004a02cc00f4013808a288a003c05f000d003e02f802900c20d2a003c0bf003a0104043802d000e0d4a002c2f3008e249403b80050017014c02284ca800f00fc0d3802c800b00cc026803300ca016c01e8065000a002c0198005014a0f3c023809d0126013c0118065002601ac0248053001e01c430d860f06ce0a5c1e7824d039e001c031400580320a6c4458013114a0c9c13f806b10a6203c1618065008e24940198005083a24c45d884ef009e0ff2005c033008e029404e80b3012600dc02e841900160fbc1248016802700ec009806505d200cc0248047014a0274059808d010e009a01dc0130031007e02f8090803300cc052841d00da02c446b401380ca203c035868707b60f3c174828b008e24944a78655111600cc024804f0176040401d83a905b603b400f808f00fa02f41ca837d075a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h60 h64 h74 h90 h92 h120 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3949,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,(R u37 (R u7 Z1973 7) 37),(R u120 Z2834 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4041,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1250 57),Z2238,(R u121 Z3143 121)⟩,⟨⟨Z629,Z4115,Z629,Z629⟩,(R u90 Z1539 90),Z2415,Z3510⟩,⟨Z859,Z1726,(R Z2645 u123 123),Z3791⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3968 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1100,(R u120 Z2056 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4058,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1341,Z2266,Z3251⟩,⟨⟨Z705,Z4134,Z705,Z705⟩,Z1560,Z2470,Z3613⟩,⟨(R u90 Z904 90),Z1788,(R u120 Z2684 120),Z3873⟩⟩,⟨⟨⟨Z160,Z3986,Z160,Z160⟩,(R u71 Z1161 71),(R Z2139 u10 10),(R u57 Z2927 57)⟩,⟨⟨Z496,Z4077,Z496,Z496⟩,Z1400,(R u101 Z2320 101),Z3322⟩,⟨⟨Z758,Z4153,Z758,Z758⟩,Z1594,(R u121 Z2516 121),Z3663⟩,⟨Z945,Z1869,(R u101 Z2736 101),Z3906⟩⟩,⟨⟨⟨Z293,Z4005,Z293,Z293⟩,(R u120 Z1212 120),Z2201,(R u57 Z3014 57)⟩,⟨⟨Z551,(R Z4098 u60 60),Z551,Z551⟩,Z1502,Z2369,Z3390⟩,⟨Z800,(R Z1653 u92 92),Z2580,Z3724⟩,⟨Z980,(R u37 Z1908 37),(R u120 Z2790 120),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1056,(R u101 (R u71 Z1999 71) 101),Z2850⟩,⟨⟨(R u71 Z361 71),Z4045,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2252,Z3158⟩,⟨⟨(R Z646 u69 69),Z4119,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u90 Z1543 90),Z2427,Z3527⟩,⟨Z871,Z1749,Z2651,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3972 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1111,(R u57 Z2067 57),(R u57 Z2914 57)⟩,⟨⟨(R u74 Z470 74),Z4063,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1364,Z2270,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4139,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1571,(R Z2482 u128 128),Z3619⟩,⟨(R u90 Z908 90),Z1814,Z2688,Z3877⟩⟩,⟨⟨⟨Z185,Z3990,Z185,Z185⟩,(R u71 Z1169 71),(R u74 Z2147 74),(R u121 Z2940 121)⟩,⟨⟨Z503,Z4083,Z503,Z503⟩,Z1469,Z2335,Z3331⟩,⟨⟨Z776,(R Z4159 u60 60),Z776,Z776⟩,Z1600,(R u121 Z2529 121),Z3670⟩,⟨Z956,(R u37 (R Z1888 u5 5) 37),Z2753,Z3914⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4010,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1219,(R Z2220 u123 123),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z571,Z4102,Z571,Z571⟩,(R u90 Z1527 90),Z2374,Z3436⟩,⟨Z804,(R (R Z1657 u92 92) u128 128),(R Z2592 u122 122),Z3756⟩,⟨Z993,(R u101 Z1933 101),(R u120 Z2794 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3958,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1072 u69 69),Z2029,(R u120 Z2891 120)⟩,⟨⟨(R u71 Z365 71),Z4050,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1274 121),Z2257,Z3193⟩,⟨⟨Z681,(R Z4126 u60 60),Z681,Z681⟩,Z1550,Z2437,Z3572⟩,⟨Z891,Z1755,(R u120 Z2674 120),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3977 u14 14) u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1123,(R u121 Z2093 121),(R u57 Z2918 57)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4068,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1384,Z2276,(R Z3263 u123 123)⟩,⟨⟨(R u71 Z739 71),(R Z4144 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1582,(R Z2486 u128 128),Z3645⟩,⟨Z919,Z1842,Z2693,Z3884⟩⟩,⟨⟨⟨Z189,Z3994,Z189,Z189⟩,(R u71 Z1175 71),Z2170,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z525,Z4087,Z525,Z525⟩,Z1487,(R Z2353 u14 14),Z3339⟩,⟨⟨Z788,(R Z4166 u60 60),Z788,Z788⟩,Z1606,Z2562,Z3710⟩,⟨Z966,(R u101 Z1892 101),Z2771,Z3920⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4015,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u120 Z1224 120),Z2224,(R u57 Z3106 57)⟩,⟨⟨Z579,Z4106,Z579,Z579⟩,(R u90 Z1531 90),Z2383,Z3446⟩,⟨Z833,(R u37 (R u1 Z1677 1) 37),Z2616,Z3776⟩,⟨Z999,(R u101 Z1937 101),Z2799,(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3963 u14 14),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1077,(R u120 Z2051 120),(R u120 Z2898 120)⟩,⟨⟨Z386,Z4054,Z386,Z386⟩,(R u121 Z1280 121),Z2261,(R Z3209 u122 122)⟩,⟨⟨(R u74 Z690 74),Z4130,(R u74 Z690 74),(R u74 Z690 74)⟩,Z1556,(R u64 Z2455 64),Z3578⟩,⟨Z897,Z1763,(R u120 Z2679 120),Z3854⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,Z1127,(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4072,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R (R Z1391 u92 92) u123 123),(R u101 Z2307 101),(R u64 Z3280 64)⟩,⟨⟨(R u71 Z746 71),Z4148,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1586,(R u57 Z2493 57),Z3656⟩,⟨Z926,Z1852,(R u37 Z2719 37),Z3899⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4000,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1193,Z2194,(R u57 Z3010 57)⟩,⟨⟨Z538,Z4091,Z538,Z538⟩,Z1497,Z2361,Z3375⟩,⟨Z796,(R u64 Z1616 64),Z2566,Z3716⟩,⟨Z973,(R u101 Z1899 101),(R u120 Z2781 120),Z3924⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4037,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u120 Z1228 120),Z2230,(R u121 Z3136 121)⟩,⟨⟨(R Z597 u92 92),(R Z4111 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1535,Z2409,Z3479⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1703 65) 101),Z2627,Z3783⟩,⟨(R Z1021 u92 92),(R u101 Z1941 101),Z2824,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1032,(R u37 (R u7 Z1974 7) 37),(R u120 Z2837 120)⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,(R u57 Z1251 57),Z2241,(R u121 Z3144 121)⟩,⟨⟨Z631,Z4116,Z631,Z631⟩,Z1540,Z2418,Z3512⟩,⟨Z864,Z1727,(R Z2646 u123 123),Z3792⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3969 u14 14),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1102,(R u120 Z2057 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4059,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1358,Z2267,Z3252⟩,⟨⟨(R u7 Z707 7),Z4135,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1564,Z2472,Z3614⟩,⟨(R u90 Z905 90),Z1791,(R u120 Z2685 120),Z3874⟩⟩,⟨⟨⟨Z161,Z3987,Z161,Z161⟩,(R u71 Z1163 71),(R Z2140 u10 10),(R u57 Z2928 57)⟩,⟨⟨Z497,Z4078,Z497,Z497⟩,Z1402,Z2325,Z3324⟩,⟨⟨Z764,(R Z4155 u60 60),Z764,Z764⟩,Z1595,(R u121 Z2519 121),Z3665⟩,⟨Z948,(R u37 Z1873 37),(R u101 Z2742 101),Z3907⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4007,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1213,Z2203,(R u57 Z3015 57)⟩,⟨⟨(R Z568 u10 10),Z4099,(R Z568 u10 10),(R Z568 u10 10)⟩,Z1504,Z2370,Z3432⟩,⟨Z801,(R (R Z1654 u92 92) u128 128),(R Z2588 u122 122),Z3746⟩,⟨Z989,(R u37 Z1910 37),(R u120 Z2791 120),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1060,(R u101 (R u71 Z2000 71) 101),Z2858⟩,⟨⟨(R u71 Z362 71),(R Z4047 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 (R u90 Z1268 90) 121),Z2254,(R u64 Z3161 64)⟩,⟨⟨(R Z647 u69 69),Z4120,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u90 Z1544 90),Z2430,Z3528⟩,⟨Z876,Z1750,Z2657,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3973 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1116,(R u57 Z2070 57),(R u57 Z2915 57)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4064,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1365,Z2271,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u7 Z720 7),Z4140,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1572,Z2483,Z3620⟩,⟨(R u90 Z910 90),Z1817,(R u120 Z2690 120),Z3879⟩⟩,⟨⟨⟨Z186,Z3991,Z186,Z186⟩,(R u71 Z1171 71),(R u74 Z2156 74),(R u121 Z2941 121)⟩,⟨⟨Z509,Z4084,Z509,Z509⟩,Z1470,Z2340,Z3335⟩,⟨⟨Z777,Z4160,Z777,Z777⟩,Z1603,(R u121 Z2532 121),Z3689⟩,⟨Z958,(R u101 Z1889 101),Z2758,Z3915⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4011,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1220,(R Z2221 u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z572 u10 10),Z4103,(R Z572 u10 10),(R Z572 u10 10)⟩,Z1528,Z2375,Z3437⟩,⟨Z805,(R (R Z1658 u92 92) u128 128),(R Z2593 u122 122),Z3757⟩,⟨Z994,(R u101 Z1934 101),(R u120 Z2795 120),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3959,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1073 u69 69),(R Z2035 u56 56),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z366 71),Z4051,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1276 121),Z2258,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u74 Z683 74),(R Z4127 u60 60),(R u74 Z683 74),(R u74 Z683 74)⟩,Z1553,(R u64 Z2438 64),Z3574⟩,⟨(R u90 Z892 90),Z1758,Z2675,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3978 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1124,(R u121 Z2096 121),(R u57 Z2919 57)⟩,⟨⟨(R u74 Z481 74),Z4069,(R u74 Z481 74),(R u74 Z481 74)⟩,(R Z1388 u92 92),(R u37 Z2278 37),(R u64 Z3267 64)⟩,⟨⟨(R u71 Z740 71),Z4145,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1583,(R Z2487 u128 128),Z3651⟩,⟨Z921,Z1843,Z2697,Z3896⟩⟩,⟨⟨⟨Z190,(R Z3996 u60 60),Z190,Z190⟩,Z1182,Z2191,(R u57 Z2951 57)⟩,⟨⟨Z529,Z4088,Z529,Z529⟩,Z1494,Z2356,Z3341⟩,⟨⟨Z790,Z4167,Z790,Z790⟩,(R u64 Z1610 64),Z2563,Z3712⟩,⟨Z969,(R u101 Z1895 101),Z2773,Z3921⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4016,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1225,Z2225,(R u57 Z3112 57)⟩,⟨⟨Z581,Z4107,Z581,Z581⟩,(R u90 Z1532 90),Z2388,Z3449⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),Z2618,Z3778⟩,⟨Z1002,(R u101 Z1938 101),Z2804,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z3964 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1080,(R u120 Z2053 120),(R u120 Z2901 120)⟩,⟨⟨Z387,Z4055,Z387,Z387⟩,(R u90 (R u74 Z1320 74) 90),Z2262,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u74 Z691 74),Z4131,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1557,Z2462,Z3579⟩,⟨(R u90 Z899 90),Z1765,(R u120 Z2680 120),Z3861⟩⟩,⟨⟨⟨Z155,Z3983,Z155,Z155⟩,Z1128,Z2112,(R u57 Z2924 57)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4073,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R (R Z1392 u92 92) u123 123),(R u101 Z2310 101),Z3318⟩,⟨⟨(R u71 Z748 71),(R Z4150 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1588,(R u57 Z2497 57),Z3658⟩,⟨Z932,Z1865,Z2722,Z3900⟩⟩,⟨⟨⟨Z287,Z4001,Z287,Z287⟩,Z1194,Z2195,(R u57 Z3011 57)⟩,⟨⟨Z540,Z4092,Z540,Z540⟩,Z1498,Z2365,Z3382⟩,⟨Z797,(R u64 Z1626 64),Z2567,Z3718⟩,⟨Z974,(R u101 Z1901 101),(R u120 Z2783 120),Z3925⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4038,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1229,Z2232,(R u121 Z3137 121)⟩,⟨⟨Z599,Z4112,Z599,Z599⟩,Z1536,Z2411,Z3501⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1704 65) 101),(R Z2641 u123 123),Z3784⟩,⟨(R Z1022 u92 92),Z1957,(R Z2829 u56 56),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1051,(R u101 (R u71 Z1988 71) 101),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z338 7),Z4043,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1253 57),Z2250,(R u121 Z3149 121)⟩,⟨⟨Z635,Z4117,Z635,Z635⟩,Z1541,Z2420,Z3514⟩,⟨Z865,Z1732,Z2647,Z3795⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3970 u14 14),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1103,Z2059,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4060,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1362,Z2268,Z3253⟩,⟨⟨(R u7 Z710 7),(R Z4137 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1565,Z2474,Z3615⟩,⟨Z906,Z1799,(R u120 Z2686 120),Z3875⟩⟩,⟨⟨⟨Z179,Z3988,Z179,Z179⟩,(R u71 Z1165 71),(R Z2141 u10 10),(R u57 Z2929 57)⟩,⟨⟨Z499,Z4079,Z499,Z499⟩,Z1411,Z2329,Z3327⟩,⟨⟨Z765,Z4156,Z765,Z765⟩,Z1597,(R u121 Z2523 121),Z3666⟩,⟨Z950,(R u37 Z1879 37),(R u101 Z2745 101),Z3908⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4008,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1215 120),(R Z2217 u123 123),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z569 u10 10),Z4100,(R Z569 u10 10),(R Z569 u10 10)⟩,Z1509,Z2371,Z3433⟩,⟨Z802,(R (R Z1655 u92 92) u128 128),(R Z2589 u122 122),Z3750⟩,⟨Z991,(R u37 Z1912 37),(R u120 Z2792 120),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1067,Z2011,(R u120 Z2886 120)⟩,⟨⟨(R u71 Z363 71),Z4048,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 (R u90 Z1270 90) 121),Z2255,Z3183⟩,⟨⟨(R Z651 u69 69),Z4121,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u90 Z1545 90),Z2434,Z3530⟩,⟨Z877,Z1753,Z2663,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3974 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1118,(R u57 Z2074 57),(R u57 Z2916 57)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4066,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1366,Z2273,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4141,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1580,(R Z2484 u128 128),Z3635⟩,⟨Z913,Z1818,(R u120 Z2691 120),Z3881⟩⟩,⟨⟨⟨Z187,Z3992,Z187,Z187⟩,(R u71 Z1172 71),(R u74 Z2158 74),(R u121 Z2942 121)⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,Z1471,Z2341,Z3337⟩,⟨⟨(R Z782 u14 14),Z4161,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1604,Z2537,Z3707⟩,⟨Z961,(R u101 Z1890 101),Z2762,Z3916⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4012,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1222,(R Z2222 u123 123),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u74 Z576 74),Z4104,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1529,Z2377,Z3439⟩,⟨Z806,(R u37 (R u1 Z1666 1) 37),Z2594,Z3763⟩,⟨Z995,(R u101 Z1935 101),Z2796,Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3960 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1075 u69 69),Z2048,(R u120 Z2895 120)⟩,⟨⟨(R u71 Z368 71),Z4052,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1277 121),Z2259,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u74 Z685 74),Z4128,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1554,(R u64 Z2443 64),Z3575⟩,⟨Z894,Z1760,Z2676,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3979 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1125,(R u121 Z2102 121),(R u57 Z2921 57)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4070,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R (R Z1389 u92 92) u123 123),(R u37 Z2291 37),(R u64 Z3268 64)⟩,⟨⟨(R u71 Z742 71),Z4146,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1584,Z2488,Z3652⟩,⟨Z922,Z1844,Z2700,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z191,Z3997,Z191,Z191⟩,Z1183,Z2192,(R u57 Z2952 57)⟩,⟨⟨Z532,Z4089,Z532,Z532⟩,Z1495,Z2358,Z3372⟩,⟨Z791,(R u64 Z1613 64),Z2564,Z3713⟩,⟨Z970,(R u101 Z1896 101),(R Z2777 u56 56),Z3922⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4034,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u120 Z1226 120),Z2227,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z583 74),Z4108,(R u74 Z583 74),(R u74 Z583 74)⟩,(R u90 Z1533 90),Z2389,Z3469⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1692 65) 101),Z2619,Z3780⟩,⟨(R Z1017 u92 92),(R u101 Z1939 101),Z2806,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3965 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1083,(R u120 Z2054 120),(R u120 Z2904 120)⟩,⟨⟨(R u1 Z398 1),Z4056,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u90 (R u74 Z1331 74) 90),Z2263,Z3211⟩,⟨⟨(R u74 Z695 74),Z4132,(R u74 Z695 74),(R u74 Z695 74)⟩,Z1558,Z2463,Z3589⟩,⟨(R u90 Z901 90),Z1773,Z2681,Z3866⟩⟩,⟨⟨⟨Z157,Z3984,Z157,Z157⟩,Z1129,Z2117,(R u57 Z2925 57)⟩,⟨⟨(R u74 Z488 74),Z4074,(R u74 Z488 74),(R u74 Z488 74)⟩,(R Z1393 u123 123),(R u101 Z2311 101),Z3319⟩,⟨⟨(R u71 Z749 71),Z4151,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1589,(R u57 Z2499 57),Z3660⟩,⟨Z935,Z1867,(R u101 Z2729 101),Z3902⟩⟩,⟨⟨⟨Z288,Z4002,Z288,Z288⟩,Z1199,Z2197,(R u57 Z3012 57)⟩,⟨⟨Z541,Z4094,Z541,Z541⟩,Z1499,Z2367,Z3384⟩,⟨Z798,Z1627,Z2568,Z3721⟩,⟨Z977,(R u101 (R Z1904 u69 69) 101),Z2784,Z3926⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4039,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1235,Z2234,(R u121 Z3138 121)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4113,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u90 Z1537 90),Z2412,Z3508⟩,⟨(R u65 Z854 65),Z1712,(R Z2642 u123 123),Z3786⟩,⟨Z1023,(R u37 (R u7 Z1962 7) 37),(R Z2831 u56 56),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1054,(R u101 (R u71 Z1997 71) 101),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z339 7),Z4044,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1254 57),Z2251,(R u121 Z3150 121)⟩,⟨⟨Z644,Z4118,Z644,Z644⟩,Z1542,Z2424,Z3515⟩,⟨Z868,Z1735,Z2650,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3971 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1109,Z2064,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z4062 u60 60),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1363,Z2269,Z3257⟩,⟨⟨(R u7 Z713 7),Z4138,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1566,Z2479,Z3616⟩,⟨(R u90 Z907 90),Z1813,Z2687,Z3876⟩⟩,⟨⟨⟨Z184,Z3989,Z184,Z184⟩,(R u71 Z1167 71),(R Z2143 u10 10),(R u121 Z2939 121)⟩,⟨⟨Z500,Z4080,Z500,Z500⟩,Z1447,Z2330,Z3328⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,Z1598,(R u121 Z2525 121),Z3668⟩,⟨Z952,(R u37 Z1880 37),Z2748,Z3910⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4009,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u120 Z1217 120),(R Z2219 u123 123),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z570 u10 10),Z4101,(R Z570 u10 10),(R Z570 u10 10)⟩,Z1515,Z2372,Z3434⟩,⟨Z803,(R Z1656 u128 128),(R Z2591 u122 122),Z3752⟩,⟨Z992,(R u101 Z1932 101),(R u120 Z2793 120),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3957 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1070 u69 69),Z2022,(R u120 Z2888 120)⟩,⟨⟨(R u71 Z364 71),Z4049,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 (R u90 Z1271 90) 121),Z2256,Z3192⟩,⟨⟨(R u74 Z679 74),Z4123,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1546,Z2435,Z3534⟩,⟨Z880,Z1754,(R (R Z2668 u56 56) u60 60),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3975 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1119,(R u57 Z2076 57),(R u57 Z2917 57)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4067,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1367,Z2275,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4142,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1581,(R Z2485 u128 128),Z3644⟩,⟨Z917,Z1839,(R u120 Z2692 120),Z3883⟩⟩,⟨⟨⟨Z188,Z3993,Z188,Z188⟩,(R u71 Z1174 71),(R Z2164 u122 122),(R u121 Z2943 121)⟩,⟨⟨Z522,Z4086,Z522,Z522⟩,Z1476,Z2346,Z3338⟩,⟨⟨Z787,(R Z4165 u60 60),Z787,Z787⟩,Z1605,Z2541,Z3708⟩,⟨Z964,(R u101 Z1891 101),Z2770,Z3919⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4014 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u120 Z1223 120),Z2223,Z3105⟩,⟨⟨Z577,Z4105,Z577,Z577⟩,Z1530,Z2382,Z3445⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1672 1) 37),Z2615,Z3775⟩,⟨Z996,(R u101 Z1936 101),Z2798,Z3938⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),(R Z3961 u14 14),(R Z61 u10 10),(R Z61 u10 10)⟩,Z1076,(R u120 Z2049 120),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z369 71),Z4053,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1279 121),Z2260,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u74 Z689 74),Z4129,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1555,(R u64 Z2451 64),Z3577⟩,⟨(R u90 Z895 90),Z1762,(R u120 Z2678 120),Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3980,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1126,(R u121 Z2106 121),(R u57 Z2922 57)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4071,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R (R Z1390 u92 92) u123 123),(R u101 Z2304 101),(R u64 Z3274 64)⟩,⟨⟨(R u71 Z745 71),Z4147,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1585,(R u57 Z2490 57),Z3653⟩,⟨Z924,Z1849,(R u37 Z2703 37),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z247,Z3998,Z247,Z247⟩,Z1187,Z2193,(R u57 Z2954 57)⟩,⟨⟨Z535,Z4090,Z535,Z535⟩,Z1496,Z2359,Z3373⟩,⟨Z794,(R u64 Z1615 64),Z2565,Z3715⟩,⟨Z971,(R u101 Z1898 101),(R u120 Z2780 120),Z3923⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4035,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u120 Z1227 120),Z2228,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z585 74),Z4109,(R u74 Z585 74),(R u74 Z585 74)⟩,Z1534,Z2406,Z3477⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1698 65) 101),Z2624,Z3782⟩,⟨(R Z1018 u92 92),(R u101 Z1940 101),Z2819,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3967 u14 14),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1098,Z2055,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4057,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),Z2265,Z3237⟩,⟨⟨Z702,Z4133,Z702,Z702⟩,Z1559,Z2468,Z3591⟩,⟨Z902,Z1787,Z2682,Z3868⟩⟩,⟨⟨⟨Z158,Z3985,Z158,Z158⟩,(R u7 Z1135 7),Z2138,(R u57 Z2926 57)⟩,⟨⟨Z493,(R Z4076 u60 60),Z493,Z493⟩,Z1399,(R u101 Z2317 101),Z3321⟩,⟨⟨(R u71 Z751 71),Z4152,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1592,(R u57 Z2503 57),Z3661⟩,⟨Z943,Z1868,(R u101 Z2732 101),Z3905⟩⟩,⟨⟨⟨Z289,Z4004,Z289,Z289⟩,Z1210,Z2200,(R u57 Z3013 57)⟩,⟨⟨Z546,(R Z4097 u60 60),Z546,Z546⟩,Z1500,Z2368,Z3385⟩,⟨Z799,Z1634,Z2571,Z3722⟩,⟨Z979,Z1905,Z2788,Z3927⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4040,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1248 57),Z2236,(R u121 Z3142 121)⟩,⟨⟨Z628,Z4114,Z628,Z628⟩,(R u90 Z1538 90),Z2414,Z3509⟩,⟨(R u65 Z856 65),Z1723,(R Z2644 u123 123),Z3789⟩,⟨Z1025,(R u37 (R u7 Z1971 7) 37),(R u120 Z2833 120),Z3948⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
