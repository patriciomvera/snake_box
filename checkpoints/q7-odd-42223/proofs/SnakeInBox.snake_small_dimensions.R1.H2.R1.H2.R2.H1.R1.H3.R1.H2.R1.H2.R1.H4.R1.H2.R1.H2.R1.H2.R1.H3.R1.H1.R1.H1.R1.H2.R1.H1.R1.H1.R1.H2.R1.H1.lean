import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2305115 : Store4 := (node (node (node (node (node (lf 286725) (lf 88858040197222780681601030) (lf 53331750363153) (lf 3195149)) (node (lf 42334217674757) (lf 35737416622121) (lf 53332555767837) (lf 3408201)) (node (lf 7822230218758660702340) (lf 104466222637210) (lf 57731139051561) (lf 2064391)) (node (lf 14966841503) (lf 97926681079912863791333380) (lf 2007269) (lf 14966841503))) (node (node (lf 872488965) (lf 1044928033423917192) (lf 12544200349672429617172) (lf 3522841)) (node (lf 3288473609) (lf 106114751733905) (lf 123710025162911) (lf 3359063)) (node (lf 6715326495144419672198) (lf 9298023808193998979228) (lf 15906726059) (lf 105564391079976)) (node (lf 88521223381137) (lf 7896134315035445444742) (lf 17114783975) (lf 88521223381137))) (node (node (lf 73735) (lf 11068262641749675245580) (lf 1108004270018969750) (lf 3309867)) (node (lf 84672462880915) (lf 103366241058964) (lf 6778806307) (lf 3457381)) (node (lf 32437539397651) (lf 105015911309471) (lf 1957999) (lf 17047175226)) (node (lf 29140078370853) (lf 8560262142083443753096) (lf 139104127525053) (lf 29140078370853))) (node (node (lf 79791760533807327459983364) (lf 7449485359) (lf 14564384921) (lf 3244351)) (node (lf 99516071190675) (lf 35737953558581) (lf 108203214782563847118569510) (lf 3482023)) (node (lf 121506572230805) (lf 12953559217) (lf 1657385143260282928) (lf 2080975)) (node (lf 95119098552453) (lf 14832738501) (lf 3227907) (lf 95119098552453)))) (node (node (node (lf 9518817198302440767492) (lf 100617059377319) (lf 5839167571) (lf 3260687)) (node (lf 95117487743109) (lf 3288703017) (lf 139103053717709) (lf 3539273)) (node (lf 47832447000599) (lf 103916399665309) (lf 15638257833) (lf 92369177608216)) (node (lf 53328528793625) (lf 117111478853765) (lf 16443547861) (lf 53328528793625))) (node (node (lf 2483134469) (lf 32438747504683) (lf 1098999269854716052) (lf 3490077)) (node (lf 10805715081) (lf 3959857203) (lf 53332690051105) (lf 3539287)) (node (lf 84628054144109948558278664) (lf 35738356244511) (lf 7315742821) (lf 16912842796)) (node (lf 8265006124671624773776) (lf 44535120453701) (lf 16577781943) (lf 8265006124671624773776))) (node (node (lf 1122439) (lf 97318390292645) (lf 48934106603545) (lf 3375413)) (node (lf 29139004465171) (lf 1098981675319459988) (lf 13134568226422340206660) (lf 3408231)) (node (lf 102814874558611) (lf 140200551833775) (lf 13503516619794991923246) (lf 17047224384)) (node (lf 55528088969221) (lf 1794253) (lf 17114587327) (lf 55528088969221))) (node (node (lf 110510650499205) (lf 7449600047) (lf 14564368537) (lf 3408193)) (node (lf 117110136283283) (lf 35737953558553) (lf 1108013067185733798) (lf 3252619)) (node (lf 1302559) (lf 811075) (lf 974931) (lf 17047404630)) (node (lf 125906229502117) (lf 8707854109071898083468) (lf 3293443) (lf 125906229502117)))) (node (node (node (lf 1597573) (lf 1384489) (lf 5839151123) (lf 3211543)) (node (lf 112711552966797) (lf 4362477609) (lf 9298167940976811344076) (lf 3260747)) (node (lf 84023517546408279781031942) (lf 139100906021021) (lf 128108474212521) (lf 16912678936)) (node (lf 35736342732817) (lf 8412634141899923931268) (lf 7986798679) (lf 35736342732817))) (node (node (lf 4630814725) (lf 10994520702001000833058) (lf 52232641372183) (lf 3375401)) (node (lf 14027071633) (lf 3691405347) (lf 106389051217826615441096736) (lf 3318163)) (node (lf 84628054252200188107194376) (lf 34638576148511) (lf 7315693613) (lf 13087703092)) (node (lf 6644129827) (lf 99135754527523827993837576) (lf 16577798361) (lf 6644129827))) (node (node (lf 1122313) (lf 130304007577765) (lf 53332287332425) (lf 3506485)) (node (lf 29138736029701) (lf 93696104730989123407855654) (lf 1099008067021611172) (lf 3539307)) (node (lf 981871590655615122) (lf 1581121) (lf 1144045712696787118) (lf 2080835)) (node (lf 88255274378863047984037892) (lf 1925339) (lf 2089153) (lf 88255274378863047984037892))) (node (node (lf 110511187435657) (lf 11745452199) (lf 1794139) (lf 3522881)) (node (lf 99516071190661) (lf 31339638497305) (lf 7047274597) (lf 3277179)) (node (lf 6375596055) (lf 46734412161093) (lf 1007667) (lf 17047519332)) (node (lf 8412526037914533249156) (lf 909391) (lf 3449251) (lf 8412526037914533249156)))) (node (node (node (lf 1597587) (lf 89464347826474012186542088) (lf 12544200349672429731908) (lf 3408153)) (node (lf 927837191354318982) (lf 106114751783085) (lf 52232909938719) (lf 3424597)) (node (lf 100615985504407) (lf 139100905971885) (lf 8255299691) (lf 16912711708)) (node (lf 53330676293657) (lf 56630687899719) (lf 2089207) (lf 53330676293657))) (node (node (lf 11074183301) (lf 129205167038635) (lf 103367511432038939215052822) (lf 3506473)) (node (lf 1543675923) (lf 1387139475112869908) (lf 15101321425) (lf 3514795)) (node (lf 972861642219094152) (lf 106115691405487) (lf 139104127639725) (lf 105565330604086)) (node (lf 1351717) (lf 7969930299079227113608) (lf 135256306680024) (lf 1351717))) (node (node (lf 40133852274697) (lf 8707709976289488486540) (lf 123709622509769) (lf 3473719)) (node (lf 46732801187861) (lf 104465886920854) (lf 61029808136231) (lf 3375473)) (node (lf 10478164982626875768844) (lf 1441187619047604256) (lf 7315529777) (lf 17047289928)) (node (lf 99517413499043) (lf 5167947789) (lf 139654889996480) (lf 99517413499043))) (node (node (lf 7379382255801213173892) (lf 16040452263) (lf 14967070875) (lf 3227973)) (node (lf 117108525670533) (lf 67624193450011) (lf 7047274537) (lf 11543830572)) (node (lf 12819095707) (lf 55530236715013) (lf 13651140118577370775602) (lf 12819095707)) (node (lf 30239724216359) (lf 1958095) (lf 3178761) (lf 30239724216359))))) (node (node (node (node (lf 286727) (lf 96218610196643) (lf 5436416017) (lf 3162383)) (node (lf 42334217805837) (lf 3288719401) (lf 139103053766869) (lf 3424585)) (node (lf 7822230220957683957892) (lf 103366643761306) (lf 7047028777) (lf 2064519)) (node (lf 1318945) (lf 117111747322053) (lf 2007253) (lf 1318945))) (node (node (lf 1409359877) (lf 1044931881915957384) (lf 121510330671253) (lf 3391773)) (node (lf 5435957257) (lf 864788446912544912) (lf 8265145767599913156766) (lf 3408215)) (node (lf 7895918115861830975622) (lf 1564735) (lf 16040943787) (lf 16912810024)) (node (lf 123705863938201) (lf 8486430125394151096454) (lf 17114783959) (lf 123705863938201))) (node (node (lf 188423) (lf 11068532859376786292772) (lf 1777753) (lf 3375405)) (node (lf 1220629) (lf 134153036538020) (lf 7181492323) (lf 3506533)) (node (lf 50031738724379) (lf 140200551866551) (lf 7449960551) (lf 13087801408)) (node (lf 55528357437477) (lf 876621) (lf 1139544861982818492) (lf 55528357437477))) (node (node (lf 79791760605864921497911300) (lf 4228243499) (lf 15101272277) (lf 3277119)) (node (lf 117108257235091) (lf 31339772813353) (lf 108203214782563297027211302) (lf 3539313)) (node (lf 6936696433977169445004) (lf 565315) (lf 1657385142991847472) (lf 16913170516)) (node (lf 99517145063557) (lf 15906480325) (lf 3252619) (lf 99517145063557)))) (node (node (node (lf 1106053) (lf 127005875314855) (lf 6107603027) (lf 3293455)) (node (lf 95118293082253) (lf 35737416605713) (lf 121510330736797) (lf 3162443)) (node (lf 47832446984211) (lf 139100906021045) (lf 128108608430249) (lf 98966247473176)) (node (lf 53330676293663) (lf 125907571875973) (lf 16443547829) (lf 53330676293663))) (node (node (lf 4630618117) (lf 58827026571307) (lf 1098997070629994644) (lf 3178789)) (node (lf 11879456905) (lf 3557187619) (lf 53332555735073) (lf 3211615)) (node (lf 84628054252200188107210772) (lf 35738356211759) (lf 7315742765) (lf 17047060524)) (node (lf 1335331) (lf 40136939708425) (lf 16577650871) (lf 1335331))) (node (node (lf 1237127) (lf 103915460059301) (lf 53332287348809) (lf 3391797)) (node (lf 46732801122323) (lf 1499191) (lf 13134568226422340206628) (lf 3457383)) (node (lf 120409073885339) (lf 140200551833759) (lf 140203773485287) (lf 14228676692)) (node (lf 29140078338053) (lf 1925325) (lf 1148553160883421374) (lf 29140078338053))) (node (node (lf 92919001325701) (lf 11879702695) (lf 15101272265) (lf 3440961)) (node (lf 86321931657349) (lf 31339772715033) (lf 9076870068535266164902) (lf 3449251)) (node (lf 4228128799) (lf 1614019) (lf 974899) (lf 16913268832)) (node (lf 125906229436549) (lf 663631) (lf 3326211) (lf 125906229436549)))) (node (node (node (lf 1204359) (lf 26940786647049) (lf 1744981) (lf 3227927)) (node (lf 385055) (lf 3288670225) (lf 1826911) (lf 3342667)) (node (lf 87421443301523) (lf 106115557138589) (lf 15638012073) (lf 17046896664)) (node (lf 53330676293661) (lf 8412670170696942895236) (lf 7986798647) (lf 53330676293661))) (node (node (lf 10000343173) (lf 10994736881380318601250) (lf 103367511432038939215151174) (lf 3408169)) (node (lf 14027202705) (lf 3691405331) (lf 12986944728738600517664) (lf 3408225)) (node (lf 84122774184073) (lf 11732417495893935505438) (lf 7315497005) (lf 13893009460)) (node (lf 11208532131) (lf 99135754527527676485877768) (lf 2007273) (lf 11208532131))) (node (node (lf 22541666164741) (lf 130304812916909) (lf 53332287332377) (lf 3522869)) (node (lf 46730922074117) (lf 93696104730989123407855638) (lf 1099005867796758692) (lf 3285391)) (node (lf 1286173) (lf 11806208975238511067168) (lf 7449976913) (lf 2080963)) (node (lf 95119098552483) (lf 1053962173398220994) (lf 2072801) (lf 95119098552483))) (node (node (lf 110512261177481) (lf 12819226795) (lf 6376104027) (lf 3547567)) (node (lf 117108257235077) (lf 35737953443865) (lf 57731273498697) (lf 3416479)) (node (lf 6375858207) (lf 55530505183301) (lf 811091) (lf 16913317990)) (node (lf 8412526040113556504708) (lf 1712335) (lf 3482023) (lf 8412526040113556504708)))) (node (node (node (lf 1597603) (lf 89464347826477860678565896) (lf 12544200349672429731860) (lf 3424537)) (node (lf 1187857) (lf 106114751766697) (lf 12913153249393756454942) (lf 3473749)) (node (lf 118209782161559) (lf 139100905971869) (lf 7449960491) (lf 17046929436)) (node (lf 53330676293649) (lf 98531217785703672605851654) (lf 2023655) (lf 53330676293649))) (node (node (lf 13221666949) (lf 129205167055019) (lf 1108007568621101254) (lf 3522857)) (node (lf 10134659219) (lf 11363446580124630417428) (lf 15101206689) (lf 3375461)) (node (lf 972865490711134344) (lf 106115691405471) (lf 139104127590573) (lf 16912924726)) (node (lf 29139809902627) (lf 8560226109437932765320) (lf 1702428286225432634) (lf 29139809902627))) (node (node (lf 40134926016521) (lf 8707709974640019669132) (lf 15101272279) (lf 3506487)) (node (lf 46732801122309) (lf 135252682399910) (lf 108203214782563847118798918) (lf 3408241)) (node (lf 88521223397525) (lf 11806208975238511067168) (lf 1657385143260479568) (lf 2064463)) (node (lf 125905692565667) (lf 14027432133) (lf 3162371) (lf 125905692565667))) (node (node (lf 7379454313395251101828) (lf 16040583343) (lf 1810525) (lf 3211591)) (node (lf 117110136348821) (lf 11585104751532957909018) (lf 57731273269289) (lf 12080701492)) (node (lf 14966579355) (lf 55531042086981) (lf 2023669) (lf 14966579355)) (node (lf 56628540153895) (lf 1712209) (lf 3211529) (lf 56628540153895))))) (node (node (node (node (lf 286739) (lf 100616656707747) (lf 6510223377) (lf 3211535)) (node (lf 9887797112474236461060) (lf 4362477615) (lf 121510733455517) (lf 3457353)) (node (lf 1237015) (lf 104466155389082) (lf 15638257893) (lf 2080775)) (node (lf 35736342749213) (lf 125907840344261) (lf 2007221) (lf 35736342749213))) (node (node (lf 2483101701) (lf 1044931881915941000) (lf 1098999269854716100) (lf 3440925)) (node (lf 5436088337) (lf 864788446912512144) (lf 1843297) (lf 3473751)) (node (lf 7896026205551422750854) (lf 35738356244535) (lf 130857723322538) (lf 17047027752)) (node (lf 123705863938193) (lf 8486466157489704943750) (lf 17114783927) (lf 123705863938193))) (node (node (lf 319495) (lf 11068532859376786292748) (lf 53332287348821) (lf 3440941)) (node (lf 29138736029715) (lf 134153036538004) (lf 6913024035) (lf 3539301)) (node (lf 50031738740763) (lf 140200551866543) (lf 7449960495) (lf 13893107776)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 17114718431) (lf 29139809902597))) (node (node (lf 84122371432581) (lf 4228243495) (lf 14564368585) (lf 3350935)) (node (lf 99516339626131) (lf 31339772813337) (lf 1108016365787996358) (lf 3359091)) (node (lf 8117414157133615939724) (lf 581699) (lf 1657384043480219696) (lf 17047388244)) (node (lf 125906229469349) (lf 15906611405) (lf 3260675) (lf 125906229469349)))) (node (node (node (lf 1204357) (lf 127005875298467) (lf 5704933395) (lf 3326223)) (node (lf 112711552868493) (lf 4362477613) (lf 139103053717661) (lf 3195211)) (node (lf 47832447049751) (lf 103916399599773) (lf 15638241481) (lf 105563317338136)) (node (lf 35736342732825) (lf 125908377182341) (lf 16443416757) (lf 35736342732825))) (node (node (lf 2483200005) (lf 58826892337187) (lf 1098999269653250196) (lf 3309861)) (node (lf 14026940553) (lf 3557187603) (lf 53332287299617) (lf 3244383)) (node (lf 84628054252196339615170568) (lf 35738356211743) (lf 59930565189677) (lf 100067638165556)) (node (lf 6644080675) (lf 48933166948361) (lf 2023657) (lf 6644080675))) (node (node (lf 1368199) (lf 130303739125925) (lf 53332287348761) (lf 3424565)) (node (lf 29139004497941) (lf 31339772698647) (lf 13134550210374361710628) (lf 3359083)) (node (lf 102815008776339) (lf 9371810785588751483038) (lf 140203773452463) (lf 2064451)) (node (lf 55528894341157) (lf 1794243) (lf 2089213) (lf 55528894341157))) (node (node (lf 110512261111941) (lf 12819243183) (lf 15101272217) (lf 3473729)) (node (lf 99516339658901) (lf 35737953542185) (lf 1108016365720617126) (lf 3187075)) (node (lf 4228112411) (lf 1630403) (lf 1007715) (lf 17047486560)) (node (lf 6641602578041397330052) (lf 647239) (lf 3350935) (lf 6641602578041397330052)))) (node (node (node (lf 1335431) (lf 89462576903014139050622984) (lf 51132995624981) (lf 3277079)) (node (lf 9961593105864873607174) (lf 4362477585) (lf 53332690034775) (lf 3375445)) (node (lf 100615582834835) (lf 139101174472885) (lf 7315742763) (lf 13087506460)) (node (lf 35736342700049) (lf 8412670172895966150788) (lf 7986667575) (lf 35736342700049))) (node (node (lf 11074084997) (lf 102816082665643) (lf 103367511432038939215151126) (lf 3424553)) (node (lf 7674638256168252833928) (lf 1482805) (lf 12986944728738332016672) (lf 3440993)) (node (lf 88520954912905) (lf 11732412989545260630046) (lf 59930162339885) (lf 16912908340)) (node (lf 11476967587) (lf 99135754527527676485861384) (lf 2007257) (lf 11476967587))) (node (node (lf 40134925950981) (lf 130303739076749) (lf 48933972287513) (lf 3359031)) (node (lf 46732801155093) (lf 93696104703966975552176150) (lf 1099008066820014244) (lf 3309935)) (node (lf 10478164982626875818004) (lf 1441187619047669808) (lf 7449976881) (lf 125357748158536)) (node (lf 99517145063587) (lf 6241755205) (lf 2072769) (lf 99517145063587))) (node (node (lf 110512261243017) (lf 16040452267) (lf 8255168603) (lf 3178821)) (node (lf 117110136316053) (lf 1531963) (lf 57731273498665) (lf 3383707)) (node (lf 10805829783) (lf 55531042054213) (lf 811059) (lf 17047535718)) (node (lf 8412526040113757855876) (lf 1695943) (lf 3514795) (lf 8412526040113757855876)))) (node (node (node (lf 873787397950718084) (lf 792726454291169416) (lf 12544182333624451366932) (lf 3473689)) (node (lf 1140957193) (lf 97318390276241) (lf 12913148743045081579550) (lf 3490133)) (node (lf 100615985488019) (lf 139100905906333) (lf 109412288176133265261609002) (lf 98967321215016)) (node (lf 88521357631641) (lf 98531217821735768159698950) (lf 2023639) (lf 88521357631641))) (node (node (lf 13221798021) (lf 129205167022243) (lf 999917878962077846) (lf 3195179)) (node (lf 10403094675) (lf 1387137825643986964) (lf 6913040483) (lf 3391845)) (node (lf 972865490711117960) (lf 140200686117051) (lf 130307497500845) (lf 17047142454)) (node (lf 29140078338083) (lf 8560262138234951729288) (lf 16980484285) (lf 29140078338083))) (node (node (lf 40134926082057) (lf 8707709976289488437388) (lf 14564384969) (lf 3522871)) (node (lf 83418980732527781374738436) (lf 135252682399894) (lf 108203214782563847118798886) (lf 3441009)) (node (lf 121506840682651) (lf 1441187618644951072) (lf 1657385143260479536) (lf 2064591)) (node (lf 125906229436579) (lf 14832771277) (lf 3187075) (lf 125906229436579))) (node (node (lf 24740957921293) (lf 1450033) (lf 53332555817045) (lf 3227975)) (node (lf 117110136283269) (lf 855787295844155546) (lf 7047258185) (lf 12886007872)) (node (lf 12819095703) (lf 55531042021381) (lf 2015476) (lf 12819095703)) (node (lf 56628540137507) (lf 6510223437) (lf 3227913) (lf 56628540137507))))) (node (node (node (node (lf 548899) (lf 127004935774371) (lf 1008921229322190992) (lf 3244303)) (node (lf 9887797121270329483268) (lf 35737416605737) (lf 123709890928797) (lf 3490121)) (node (lf 30238650343447) (lf 106115557187757) (lf 15638257865) (lf 2080903)) (node (lf 35736342749209) (lf 125908377215173) (lf 16980549813) (lf 35736342749209))) (node (node (lf 4630585349) (lf 1400875) (lf 990910679573102740) (lf 3473693)) (node (lf 14026940557) (lf 3691421747) (lf 53332690051153) (lf 3490135)) (node (lf 1253401) (lf 35738356244527) (lf 1941613) (lf 13087637548)) (node (lf 106113677861009) (lf 1646665) (lf 16577781975) (lf 106113677861009))) (node (node (lf 581639) (lf 11068532859376786243596) (lf 48934106603593) (lf 3457325)) (node (lf 46730922074131) (lf 134152566636692) (lf 59930162274341) (lf 3359079)) (node (lf 102815008792731) (lf 140200551866527) (lf 7449927727) (lf 16913006656)) (node (lf 55528894308389) (lf 1679555) (lf 17114718399) (lf 55528894308389))) (node (node (lf 92918464454789) (lf 7449468967) (lf 119311307448473) (lf 3375425)) (node (lf 117108525670547) (lf 35737953558569) (lf 1108016365787996326) (lf 3228023)) (node (lf 8117414157133615890572) (lf 680003) (lf 974947) (lf 16913186902)) (node (lf 125905424130181) (lf 14832738445) (lf 3285391) (lf 125905424130181)))) (node (node (node (lf 1335429) (lf 8486322024707295297670) (lf 6107619411) (lf 3178773)) (node (lf 95118293049477) (lf 35737416572945) (lf 139103053652125) (lf 3244363)) (node (lf 84023517438318590189256710) (lf 139100906021037) (lf 15638241449) (lf 116558433779736)) (node (lf 53328528777241) (lf 7822338331541218279556) (lf 2023543) (lf 53328528777241))) (node (node (lf 4630683653) (lf 58827831877675) (lf 1761367) (lf 3227943)) (node (lf 11879587985) (lf 3959873587) (lf 12986944728738600517712) (lf 3277151)) (node (lf 84628054252200188107210760) (lf 34638576148527) (lf 7315693645) (lf 105565196386356)) (node (lf 2886000675) (lf 99135754527527676485877828) (lf 2023641) (lf 2886000675))) (node (node (lf 1630343) (lf 130303739125901) (lf 48934106505241) (lf 3473717)) (node (lf 46731190542357) (lf 65425170161703) (lf 13134568226422339960868) (lf 3457387)) (node (lf 120409073868947) (lf 9371810785588483047582) (lf 1076488969238724782) (lf 2064579)) (node (lf 55528894275589) (lf 1925315) (lf 2089185) (lf 55528894275589))) (node (node (lf 92919001391241) (lf 16040468655) (lf 14564270233) (lf 3506497)) (node (lf 117108525703317) (lf 35737953542169) (lf 1908841) (lf 3219847)) (node (lf 4228112407) (lf 1613893) (lf 1007699) (lf 16913301604)) (node (lf 8412526040113757855906) (lf 778319) (lf 3416479) (lf 8412526040113757855906)))) (node (node (node (lf 1335443) (lf 89464347826477860678582308) (lf 51132995510293) (lf 3375385)) (node (lf 1302673) (lf 97318524526761) (lf 53332690001951) (lf 3391829)) (node (lf 118207768879251) (lf 103915996946589) (lf 7449960547) (lf 13892812828)) (node (lf 53328528744465) (lf 1630279) (lf 1684411688424226870) (lf 53328528744465))) (node (node (lf 13221568645) (lf 102815948431523) (lf 103367511405016791359471638) (lf 3457321)) (node (lf 1204243) (lf 1387139475112869924) (lf 12986944727638820388896) (lf 3490145)) (node (lf 972865490711134356) (lf 106115691405495) (lf 130307900350637) (lf 17047126068)) (node (lf 93469629776035) (lf 8560262142083443769540) (lf 1908953) (lf 93469629776035))) (node (node (lf 22541666230281) (lf 6936768500368374268044) (lf 14564384981) (lf 3408183)) (node (lf 29139004465157) (lf 93696104730989123407757334) (lf 1892455) (lf 3342703)) (node (lf 10478164982626875817996) (lf 1441187619047669792) (lf 7449747505) (lf 16913072200)) (node (lf 125905424130211) (lf 7315497029) (lf 1843393) (lf 125905424130211))) (node (node (lf 6198790635083801870468) (lf 12819226791) (lf 6376087579) (lf 3195205)) (node (lf 99516339626117) (lf 34638576050203) (lf 7047274569) (lf 10470088732)) (node (lf 12819112095) (lf 46734143692805) (lf 679987) (lf 2081020)) (node (lf 1368103) (lf 1827023) (lf 3547567) (lf 1368103)))) (node (node (node (lf 1089541) (lf 1044931881915957412) (lf 12544200348022960848916) (lf 3490073)) (node (lf 2214731785) (lf 106114751766673) (lf 140202833862871) (lf 3539285)) (node (lf 118209782145171) (lf 9298023808194401697964) (lf 16040960235) (lf 100066832859176)) (node (lf 123705863954589) (lf 127008023060679) (lf 2023607) (lf 123705863954589))) (node (node (lf 7231862348606289805445) (lf 1417261) (lf 1108007568621101206) (lf 3244331)) (node (lf 10403111059) (lf 1387139475112755220) (lf 7181475939) (lf 3424613)) (node (lf 1269787) (lf 105015911309487) (lf 139104127393965) (lf 16912957498)) (node (lf 55528894275619) (lf 8560262142083443769480) (lf 16980353213) (lf 55528894275619))) (node (node (lf 79790579942186610048679940) (lf 4228259887) (lf 119311441666201) (lf 3359035)) (node (lf 86321931657363) (lf 135252212498582) (lf 108203214755541699262988326) (lf 3457393)) (node (lf 103914386186389) (lf 12953575601) (lf 13577299093589848621104) (lf 2080847)) (node (lf 99517413531813) (lf 15906513101) (lf 3195139) (lf 99517413531813))) (node (node (lf 24740957888517) (lf 35737416622125) (lf 53332555767885) (lf 3375433)) (node (lf 7822122132367603810436) (lf 104466222637226) (lf 7047258153) (lf 14228185172)) (node (lf 14966579351) (lf 97926090784102505085681668) (lf 2072821) (lf 14966579351)) (node (lf 56628540203047) (lf 6510223433) (lf 3178765) (lf 56628540203047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2e17082e90e15 0x13723bcc28d06a9 0x723bdc1ff0a8e 0x67c04c43cf879e) (w 0x1bcc325419f834a 0x17c62f8864c834b 0xf142f086e90d1d 0x1bcc34b464d8012)) (q (w 0x19c62fb86708efb 0x1b023bfc2a70571 0x1e0e32787818dc2 0x178c2f047858996) (w 0x1bbc30245e18012 0x178e00480950bbe 0x19523c3c6eb0cd5 0x1e2e33387898dea))) (q (q (w 0xa1c0fd835305a2 0x1b1a3c6c59305ce 0x1e4635d878f8dea 0x15fc3c9c5990af9) (w 0x1e5e02880b48f2b 0x1a723ccc2a90571 0x71c15b469d8bea 0x1e760e682b68f37)) (q (w 0x18323cfc1c1056d 0xb222f6c0950bda 0x1bb42fc42c981f6 0x183604a80630c06) (w 0x19422bcc6e50af1 0x1bcc30c46e58d3a 0x192e096864b0f43 0x10ea329c5f70ca5)))) (q (q (q (w 0x82c27447a388ae 0x12040c984b28f4b 0x19762fb865c8f4f 0x16e2074c0e90589) (w 0x1ae435b47a988d2 0x10a23d5c66f0d6f 0xdbc21547ad890e 0xb7c0be81228f5f)) (q (w 0x1bbc346412385b6 0x1ec604a83c50c0a 0x185a3d9c5470a86 0x4ac32ac6550dea) (w 0x1ede37a86d88f6b 0x1e323dcc7890c61 0x794110478d864a 0x175439a45118a22))) (q (q (w 0x1bac35f47bb8e5e 0x1d2e3a5801c8d7f 0x4e231ec6ef0c79 0x19a2233c46701c6) (w 0x38416247bd834a 0x1f061cf84e88f7f 0x189a3e1c5a3087d 0x1072313c6470dc2)) (q (w 0xf6c1ca47c58812 0xb0a3e3c3bf077a 0x1bcc35e47c983aa 0x191a3e5c6db0d7b) (w 0xfd41df46478dc2 0x17cc32747cd87e6 0x5de0bb80988f9f 0x1b8434d47d184da))))) (q (q (q (q (w 0xcec04c46c18d82 0x1f4e3c184cc8677 0x1f561b5836d0779 0xe0c20347d7803a) (w 0xb7a1c1c3bf077a 0xe1c26947d9840a 0x6a625d81a88fb7 0xe921c1c3830f8d)) (q (w 0x137a25dc59b0b3a 0x169c22047918f22 0x12ec2dc47dd873e 0xe1420347df8afe) (w 0x1f363e683bd077e 0xb0a3f0c5810b71 0xb722c3c5870632 0xafa3f1c5a50696))) (q (q (w 0x188a3f2c35d0f7a 0x13c3ef46238de6 0x1f7e3de835c8de7 0x10723f3c0ef0271) (w 0x11a43f347e98dca 0x1fae10480988fcf 0x892363c7b70d8d 0x8ca3dbc2230366)) (q (w 0x145612082470a2a 0xc123f6c34305b9 0xb720afc2ff02be 0xa5c04c47ef8b3e) (w 0xce619c833a8fe3 0xcee0a383410601 0x2623f9c2370605 0xd623fac345068e)))) (q (q (q (w 0x1a5c19185ef0cd2 0x17d62fa86288bdf 0xf12314c33f05fd 0x1f2c2b2468d8d1a) (w 0x18a611a86288fef 0x18a43fcc33b0131 0x1fee17087e48c53 0x1a620d4c1750351)) (q (w 0x1e0c15b46998dd6 0x102421a47fd899a 0x9ec13a82fe8fff 0x177a400c51f0aa2) (w 0xaa415b48038dde 0x177434583c4900b 0x79c1c684d28bbb 0x1bb430745898b12))) (q (q (w 0x37600480dd0bb6 0x183e28781e70441 0x198e30486d30cc5 0x7d2345c095066a) (w 0x1a820f7c1ef001e 0x35415f41f58dea 0x7ec27d82188d43 0x13d40fd8216900f)) (q (w 0x10c02282d49013 0x164c0fd82d09017 0x203e08d82de901b 0x204628183ff0765) (w 0x187a409c7870c35 0x179c34848158d72 0x81416d45e7878a 0x205e06a841c8d23)))))) (q (q (q (q (q (w 0x4c240cc11b05b9 0x108240dc45500ba 0x107240ec45106ea 0x207240fc4cd0ae6) (w 0x4aa40ec0d90902 0x133a410c4530332 0x4aa411c37509fa 0x11bc2dc44a98952)) (q (w 0x46c22048258a26 0x20a625e84c8904f 0x1a5a415c6bd0c65 0x1b8430e46978f42) (w 0x1a3c1e247a18c6e 0x20b61ff84b68d1f 0x12da3c3c7870c69 0xc8c16e47ab8f56))) (q (q (w 0x20c60f282c2905f 0x86a31ac6eb0c69 0x82c16d48338f0e 0x1dd4157878c906b) (w 0x17ce2f986368f1b 0xaf23c6c78d0e79 0x181404a47838f06 0x20de17787488c0b)) (q (w 0x186a2fbc5f70c41 0xe6426f461b8dd6 0xbf60a382fc8c43 0x20e6084859505a5) (w 0x1dc241dc2050245 0x1f3c31b483d838e 0x1f3e2bb841a8c6f 0xafa414c3751051)))) (q (q (q (w 0xa9c15d483f85de 0x162c4184841838e 0x20c62b7841a8b17 0xabc1a9878b1071) (w 0x1932421c2e9064a 0x1932422c4c3098a 0x137c26d81fd0a86 0xdde27b8377108a)) (q (w 0x11bc28980750779 0xd5c1928740908f 0xb7413b81769093 0xa9c16a417785be) (w 0x1ae432882b89097 0x213e06a82b8909b 0x213430f4851854e 0x1e32426c1310c3f))) (q (q (w 0x132a3c6c59b0b3e 0x12f427a88091056 0x71c27f821a9057 0x114c06a884c90a7) (w 0x1e2e3c58356909b 0xb1c39b48559072 0xf1634983c490af 0x16e2349c3750ee1)) (q (w 0x106a42cc5d90afe 0x1dda42dc2b90dca 0x7d433f485d8baa 0x13dc1cc83af0866) (w 0x16862d0857c90bf 0xb6a2fec6e90bf9 0x218610584e70b8e 0x2233cc6e90cf1))))) (q (q (q (q (w 0x59a431c6ed0bb6 0x10ca432c08b0342 0x1e92433c40f092a 0x8dc0db47a58af6) (w 0x95a434c1d3040e 0x10da435c1d3046e 0xd2c04c486d8812 0x127c21d434b8692)) (q (w 0x21be153879e893f 0x1faa081c0390205 0x46616e82db0232 0x13ae1fc83f509d5) (w 0x10fa3f5c4090835 0xdac1ca443f822e 0x21c60458162872b 0x1822439c2a71019))) (q (q (w 0x198c04a46098da6 0xcce14182930666 0xea625783a90865 0xb62331c23905fd) (w 0x21d604c804b009a 0x96221ec11b0879 0xae21f3c3e507ce 0x8dc17f47cf8f9e)) (q (w 0x15e637a857890ef 0x7442ed86ed0c55 0x15d426545db8012 0x2be05787d08c57) (w 0x2232fc6f50cbd 0xe408045df8bbe 0x200c30840bd817a 0x182404a41018012)))) (q (q (q (w 0x102408484348c13 0x169c1cf84e48c23 0xe8e1b683a28fa3 0xe921d0c36d0741) (w 0xfdc25143a586da 0x128e1fc855087ef 0xe421c9c36b0725 0x134107439186d6)) (q (w 0x153e1fc854e841f 0x492090c04b0241 0xfcc20341258096 0x1e6024807887e7) (w 0x1ea03bc04900ed 0xdac1c740498092 0x3a62c680e880f7 0x43a1c7c36d0975))) (q (q (w 0x10c088410f8086 0x446023839a8087 0x17a1cdc0470739 0x104030405f8082) (w 0x18e020806280c3 0x126a1bfc36306fd 0xfbc24e439d87de 0x126e1f88548880f)) (q (w 0x8021c0c3630701 0x1d42884045808a 0x6a605881a88403 0x1bca24ec5930ef5) (w 0x112430844bb86da 0x1526020860c8a23 0x20022a8c7d50f8d 0xda4422460d87f2))))))) (q (q (q (q (q (q (w 0x1bce2cc878c8c23 0xcca3bdc59110bd 0x1f541c143338522 0xea622583a88707) (w 0x221b8c37106ed 0x179400443778bd6 0x262f480088bcb 0x2522f4c6070129)) (q (w 0x182c04a45eb8c06 0x180e367851c812b 0x1472303c6d10a39 0x1b9c2cb451d8d9a) (w 0x16ee37885ba8b2f 0x1a1228ec6f50a39 0x1b84365460b8dc2 0x1b2e37086de8d0b))) (q (q (w 0x1a1a301c6e10c05 0x1ae435346878d72 0x1a0e37586828d4f 0x17aa31dc6730c75) (w 0x1bbc30045eb8dda 0x19ce37786768c03 0x1a322efc6ef0bbd 0x1ba433e46778dde)) (q (w 0x184e37486128cfb 0x165a317c6e90c5d 0x1b4c2f245978dd2 0x2635880088bcb) (w 0xdda04ac6b10129 0xdac00e43778cca 0xf1e1e3801c86d7 0x721b6c36d0039)))) (q (q (q (w 0x1c9c00e43cd879a 0x1a363a9801c8ccb 0x72358c7150039 0x1d0c00e46b98e62) (w 0x763a7801c8d9b 0xf4a00cc01907a5 0x6c1e940118022 0x4461b281108037)) (q (w 0x4421cdc3650735 0xfb41cd411187da 0xe8e1fa83a28737 0xe921d0c3f50741) (w 0xfd41c743a587ea 0xdb6027836c871f 0x1a321e9c6f90cc9 0x1bdc35846658e0e))) (q (q (w 0x1ac637f874a8d1b 0x1b3235cc6fb0d71 0x1c0c00e46cd8dfa 0xfd61fa84ba803b) (w 0x18a225dc5950a21 0x1f341c14511861a 0xdc62c983708707 0xf321b5c36b0859)) (q (w 0xa9c168414f829e 0xb4e15382d2885b 0xbf619c82fd0131 0x306089814d0181) (w 0xc1c14c829f05f9 0x53603380b48227 0xc0214cc34305fd 0xab42f0414f829e))))) (q (q (q (q (w 0x93401f429f8556 0x69432b424f849e 0xa9c16982b905fb 0x18a60a48300860f) (w 0x21d2367c6630031 0x1492368c29d052e 0x17343b2454b8a96 0x204c09846d38ec6)) (q (w 0x13441f1807a8dbf 0x17343a0407b89a6 0x173438946e18e7e 0x173438d46e78e22) (w 0x173c3bb46e98e32 0x1592376c76b0dd7 0x161439a46ef851a 0x17343a446f18afe))) (q (q (w 0x17443bb46f58baa 0x1a3237bc6f50e8e 0xee237cc01b0032 0x1e2440643b9873e) (w 0xed420b84b68df7 0x17428183ff1036 0x1ec202ec19908a6 0x39416246fd87fa)) (q (w 0x1c56305861c8dff 0x1a22393c5311045 0xbf415d47318c76 0x12ec254841a8e87) (w 0x1d2e25e84de8953 0x7d440a869d0951 0x102422986490ca2 0x19f408844a98212)))) (q (q (q (w 0x15fc2be41118bd2 0x11f423f83c48e9f 0x1e361ba84cc8ea7 0x139427482790945) (w 0x186c179805c89cb 0x19bc35b866b0d06 0x1f1e2e6873680bb 0x106a3eac59f0e79)) (q (w 0x200622980cf0902 0x2002401c1f50c2d 0x1af434048138efa 0x12f427a84ca9037) (w 0x217e3ef8798908b 0x1be23eac5990fa9 0x17742ff46f98022 0x91c1218085045e))) (q (q (w 0x177608282de845f 0x1a7415d8577102d 0x133436286c30ca6 0x102c23e841a90eb) (w 0x14a425f84ca90f3 0x21f62cf857c90f7 0xbcc0cc805d06b9 0x14bc347405d8522)) (q (w 0x15fc29d85c285e7 0x22062a084e690ff 0x21ec267837b0ced 0x10e08080429107) (w 0x106a080c0d50f31 0x4aa239c40b08e6 0x1dc20b8c18702e2 0xc9c1aa418790fe)))))) (q (q (q (q (q (w 0xd8c20e42818502 0xf5420e479986ce 0x11fc25743d58836 0x1b5424d487f87fa) (w 0xfac1f885628dab 0x15c0ca813087e3 0x221e14985e8910b 0x6c00880190039)) (q (w 0x31c20e40118eba 0x131c1e28377081a 0x19da063c52f0a52 0xf1643d88830a5e) (w 0x41e0c48107025d 0x62638287510f61 0x207a263c1bb0bbd 0x1af43be837d0392))) (q (q (w 0x1a3c26085e08393 0x22262b984de9107 0x9861338261042d 0x17a2445c40d0839) (w 0x1eca198c331065e 0x15942ae840507fa 0x1f1622487c48f67 0x1062446c5810af9)) (q (w 0x4b2447c4c90ae6 0x201a448c41d0d2e 0x1e7c0e0864f0be6 0xac415985de9127) (w 0xa24298882a8563 0x12642f4482b8386 0x16ac41344998d1e 0x10442f08498904f)))) (q (q (q (w 0x196224cc4370872 0x3bc21448958d0a 0x71c43a4897890e 0x21c300860490eb) (w 0x5b60aa815902da 0x15cc44cc7e90575 0xbc40e388750aea 0x167422d849e90eb)) (q (w 0x18a443b801c88b7 0x940138898893f 0x226e0e782ba9133 0x1df415d8031102d) (w 0x22640988619034a 0x9436f489d81a2 0x1b7e06887e506ba 0x134a3d1c59d0f45))) (q (q (w 0x1ef4080489f83ca 0x19b2450c2ef06ae 0x228e1ac85650d96 0x21360cc82ef1099) (w 0xae2452c1830279 0x144c2dc48a78dca 0x22ae0c583569153 0x20cc1ae48ad865a)) (q (w 0x16fe2df82c49067 0x1e1e404878706b9 0x4aa0c7c18f0255 0x21d2401c4351006) (w 0x1b0420c487581aa 0x22be0d2884e8d83 0x22c606a84a91081 0x22ce16a86550259))))) (q (q (q (q (w 0x106a45ac6c709b5 0x6e416348b78efa 0x22ee153879a9173 0xae22aec5310ab9) (w 0x64c06c835d0f7a 0xffc2818562917b 0x158e45a8562917f 0xa9c06a84a9109d)) (q (w 0x21160e388449183 0x4e237ec4050df9 0x230e079842b006e 0x19fa179c52905e5) (w 0x23161d784db0f1e 0x17fe2f585ff0109 0x10ec0bf80bb0241 0x1ed416948c78882))) (q (q (w 0x23261ff84b48f6b 0x2062458c2eb1161 0x17243e148198b3e 0xeca3e1c11b05ba) (w 0x158a465c4f70732 0x158e27b83990a8e 0x1aca466c45d1151 0x9ec1a648b7916e)) (q (w 0x11942dc434d8b8e 0x71c10b48cf8a26 0xdd443a48d189fe 0x18ae31582b690eb) (w 0x1ec2469c47b0851 0xd7246ac497092a 0x1ec246bc28f0336 0xd74456832b0336)))) (q (q (q (w 0x1df420c47b186aa 0x1f8628787e091b3 0x206e264881b075d 0x21b2466c59d1199) (w 0x236e2c981090732 0x137a46ec2b10c09 0x197434282d50aea 0x1a962c986a90d4a)) (q (w 0x15cc16a889509bd 0xe6435284370aee 0x1aa62c98109089e 0x213a32ac6551071) (w 0x42415380d50c96 0x6641ae464b8892 0x160c22b8428912b 0x238622b85b891bf))) (q (q (w 0x1782471c1c7099d 0x15d426648e5837e 0x32415c48e7856e 0x6fc0e7829f0bbe) (w 0xdbc3e982be8193 0x23a621484250186 0x5d609e81750271 0xdfe431867506fd)) (q (w 0x12fc44148eb87ae 0x23b619182d29107 0xaea477c5730991 0x23c60e382ad018a) (w 0xb262c683170591 0x6da2d1c5a30af9 0xd52139c27304ee 0x16e213bc29105da)))))))) (q (q (q (q (q (q (q (w 0x23ce2cd85090f4a 0x1be247ac57f0b85 0xbbc1ab46f98e2e 0x364066870e8e2f) (w 0x1dbc40e87568e1f 0xaf4328869d0ec6 0x1dac3dd82a90e1e 0xd7c11180730e32)) (q (w 0x15fc1a683510bae 0x2642c085850b06 0x1e9402782df02fa 0x1424273827b09d6) (w 0xbd4105857d05b6 0xc0c05f815086bf 0xc8425183d10a46 0xdb408f83a0817f))) (q (q (w 0x87c111803500e6 0xcdc05f829d10d2 0x21842bf835f0dc2 0x13c16f817d0132) (w 0xb6c273827b09d6 0x142410585850f4a 0x2ac11040bf8afa 0x40c09e411f843e)) (q (w 0xe84111846f015e 0x2fc08a811b00de 0x5f404c811f0372 0xb7c16d804f04f6) (w 0x160c2c287a509ce 0x142410584eb0afa 0x11542808874817f 0xedc03483948207)))) (q (q (q (w 0x12e41e58099077e 0x12c1fc82790942 0x1f4421d84e909ca 0x1ce2034c39f0fba) (w 0x1c7a08ac2ed05c6 0x9e608a872105c2 0xd7e17682f10e19 0xd7c39082ef0e11)) (q (w 0xf462e8872486bf 0xfe637e85570a39 0x144c250c0730449 0x144c03a82248973) (w 0x13ae385872c89cb 0x1c3237ec11d05b9 0x1372384c72f05ca 0x1db226ec4bd09e2))) (q (q (w 0xc543bb470b8bae 0x1d2439b82c30e1b 0x16643ea82e905ca 0x1bf404c470f8af6) (w 0x814104834b0d72 0x1ae602682ef09d6 0x1ae43f1811d0d99 0xbbc27546b9840a)) (q (w 0x13ac384873889d7 0x13435c809889d7 0x1d12275c4eb0412 0x13ae275873305de) (w 0x47407f831707a5 0xb1c16180990fde 0x13410282090696 0xba4146873b0b0a))))) (q (q (q (q (w 0x1614467875d0e8e 0x12e42e685d109d6 0x9f4112806d043e 0x1762036c70f0a26) (w 0xc6407fc5b908d6 0x1cdc39585850586 0x21743a482ef051a 0x1b6387851300da)) (q (w 0x1d1a08ec583119d 0xd2e2bf86f105de 0x1c421e9c8370e6d 0x1b437344b98b9a) (w 0x13ae45b84b280db 0x16e625e84f10995 0x1cf235cc2e50e6d 0x1ae439e46cd85d2))) (q (q (w 0xb1407286648dfb 0x1b3636687488e13 0x1cd235cc6b90fa9 0xbbc37b470f8f8e) (w 0x2172387c6e70e1e 0x1734395471f8ba2 0x1bd43a347218e52 0x1c7c390828d0e67)) (q (w 0x1b6387806d03be 0x15220efc3e30729 0x78c16040a38146 0xd6440986688583) (w 0x4a21acc1990812 0x150c29586030c3a 0x1fc0c485490c22 0xbdc17c807d0106)))) (q (q (q (w 0x5540ac81410286 0x28a03fc7050ebe 0x4a421084b7004e 0x188c30d86990d66) (w 0xb74082807f0c4a 0xd641918329064e 0x1cac06784810eea 0xc64370871b017e)) (q (w 0x1124108830b0636 0x200203fc75f0332 0x2ec38d87ef0bde 0x7540f1866501ca) (w 0x3fc03f82c3058a 0xe9c0cc87d50d9a 0xd442c2806d0a26 0x22a2036c40905d2))) (q (q (w 0x16143ea876d08d6 0x20e1b787c480ff 0x1b6174806d00fd 0x1b603685850f25) (w 0x1fe3b385cd0ed1 0x1b62c288cd00da 0x1b43ea811d0da5 0x3dc160406d85d2)) (q (w 0x2fe37a87768147 0x12e4036c06d0ded 0x3de2c282c481cb 0x3fe0c9848109d5) (w 0x39603680e50e25 0xd32094c59910c1 0x139c16d82df02fa 0x6f42f041418416)))))) (q (q (q (q (q (w 0x62607287348287 0x62417785d10e8d 0xf4a0c4c7770dce 0x1b9c0c485d50b9a) (w 0x78411240e581ca 0x17441a587928313 0x133406188b88583 0x12c02682de85ef)) (q (w 0x10a41f083908097 0xb04388404d8856 0x22d42ad42f98b9a 0x7343c185b8864f) (w 0xffc451434b8a62 0x1a9c361434d8332 0xb7c0be82da86b3 0x236c1ac84cc8723))) (q (q (w 0xf8e25e84f306ea 0x12e627984bd0c41 0x20ea275c58311c1 0x13cc3a545ef802e) (w 0x13ae2ce84ea8c07 0x16e2308c2f90d99 0xb6a310c1cd0a62 0x882312c209067e)) (q (w 0xe8203cc11f00f2 0x12c09143a1809e 0xcde19b82da8247 0x1282353c3750839) (w 0x5740a842a18542 0x93418080b507d2 0xf401a824b0492 0x132a0aec089001a)))) (q (q (q (w 0x1992124c4bd09e6 0x28e37f87c90146 0x19ac1ad424b8b0a 0x2084111861b04fa) (w 0x1d2419180730332 0xcdc16d8099020a 0x1c1c3b0839105be 0x2f40b3424d8c4a)) (q (w 0x2cc0588165044a 0xeec1ef83f3014e 0x29c03987f8814f 0x11ec2bf83110b86) (w 0x106c38d836f0eee 0x144c15a8801102e 0x102422480d50826 0x49c3838761094a))) (q (q (w 0x66438b40a78c4a 0x41416e8323017b 0x1a7c33885f70256 0x114c21783a5014e) (w 0x167c126820b0e0e 0x144c09380e501aa 0x117442c40a78332 0x1d24053876902cb)) (q (w 0x21742cf84a50a26 0x41441788a0814f 0x40432888150256 0x1b8442e87490332) (w 0x49c072859f014e 0x592053c45301aa 0x144c46087690b3a 0x1cf4252812701ca))))) (q (q (q (q (w 0xfe2053c85d014e 0x15ec44b41658ab2 0x6c00c8664849b 0x7dc03c40198ec2) (w 0x1d6427b83378d52 0x1dd43ea857b0fb6 0x16642ce87690b36 0xeee093850f0b12)) (q (w 0xfe62bd80e70f59 0x166420dc5d30eed 0x156627d86a88943 0x4e405483870091) (w 0x1c4c07181370856 0x1f542bd81050212 0x16262cc859d0ed2 0x1332312c0c30571))) (q (q (w 0x17f402f8379004a 0x4ec09281690bd2 0x60c0938051013e 0xde40e784cc80bf) (w 0x1bc092813a86f3 0x7ec2ac46cd812e 0x6e417387868ab3 0xa343e482c30e4a)) (q (w 0x1dd43ea857b0326 0x1cac3b885990b36 0xb0c33281d903ba 0x1db42bd86f501d2) (w 0x1ddc2cc871b0942 0x156438940e98b32 0x1bde23284690eb2 0x3d42bd85bf0851)))) (q (q (q (w 0x16bc14688430e26 0x1cac3a487410326 0x1ddc18c83150616 0x1db42ce87690faa) (w 0x3a42cc871b0942 0xc663c5842c81d3 0x196421b86851111 0xada2dfc2d50d4a)) (q (w 0x85c342c633034a 0xa9c0e082890d4b 0x1c3e27782e303f6 0x6407184890851) (w 0x8dc11c8665029e 0x1c1c2bd830f05fe 0x13403884668473 0x148411d84d10132))) (q (q (w 0x10ac21483e10032 0x53c0f680e30182 0x1c1c3b0857b0cca 0x1c9417186f70472) (w 0x1dd42ce87690e6e 0xbfc2cc87d50b36 0xf84241801880e3 0x3062bd842b0852)) (q (w 0x8f406080c30fc9 0x64c08282ff00e2 0xa1c0e084a10eda 0x1b8411c872b0e1e) (w 0x42438986f5064a 0x10b419182a705aa 0xb8c37b877703f6 0x1c6c07487370e4a))))))) (q (q (q (q (q (q (w 0x166c3ba859d0ed2 0x1c62c785990faa 0x55a0a7c2e30fc9 0x1f409f85150c4e) (w 0x8f4302863f060a 0x1f60d585df0bc2 0x1dc445d86371011 0x170403e81ed09a2)) (q (w 0x35c21480c108f6 0x1c3c038814f0186 0x8e439581c1050e 0x64c19583250dc2) (w 0x42c08487130dea 0x10b416a8323021a 0x1c143a8858f0af6 0x1c6c250876d0ebe))) (q (q (w 0xb8c37b81fb054e 0x1da407487370e4a 0x1f542cd87750b3a 0xeba038c5990eee) (w 0x1d641cc844b07fe 0x14e4268838709de 0x22ec39581b90ee2 0x3041b7879f056e)) (q (w 0x12843b6857b0856 0x1c9417186f7054e 0x16743b480e90e6e 0x1ddc3ea859b0eea) (w 0x182c32b81a50b32 0x69431280710cb2 0x1c9417180710cae 0x16640748737054e)))) (q (q (q (w 0x13dc1d740718faa 0xe64225807d87fe 0x1f6c1b787590183 0x1dd42bd850f09a6) (w 0x16642ce87690b36 0x212209fc6510d0e 0x170c37a830f0326 0x13c426485270eee)) (q (w 0x1dd425e87d50af6 0xdbc21185990b36 0x17c4335864f0f02 0xa9c15c813f0ee2) (w 0x30c3ea80e90e6e 0x1c6c250876d00e2 0x11340c7414f8b32 0x27446a41578212))) (q (q (w 0xdcc2a181590962 0x232c1d784db00be 0xffc1cc844b093a 0x11ec423875909e2) (w 0x1c4c23480e3084a 0x734395814f02ae 0x1e0409f8771097a 0x20542fa86870d6e)) (q (w 0x1924328864f0f1e 0x167c2c7857b0572 0x1dd43af87050ea2 0xe3c2ce87690b36) (w 0x1c6c250876d0e0e 0x16640748737054e 0x30c03882110faa 0xb8405f405f8372))))) (q (q (q (q (w 0x17c3ea8737027f 0x1dda02fc59901d2 0xc9439586e10472 0x1fec1ab828d0646) (w 0x11a42f8866b0326 0x194440a81570e26 0x3a439b805f057e 0x1c6c250876d0186)) (q (w 0x16643ea859d0ed2 0x1cdc09f8599017e 0x17e3ea859901d2 0x20b20a7c6fd02ad) (w 0x1d243ac81930896 0xefa0c7c5d5070e 0x1d409e83830162 0x63c3bb41ed8a26))) (q (q (w 0x112c03e86830d6a 0x7b43ac804d0732 0x10ac214836f08f6 0x1dd43b0857b08d2) (w 0xe3c2ce87690b36 0x1c6c250876d0e0e 0x17e02f80710b32 0x1bf4066861f029d)) (q (w 0x1da42cf805f0e26 0x1c6c250876d0b3a 0x16640748737054e 0x6a409c405f8faa) (w 0xc941834071877e 0x1bf40eb83ba819b 0x3bc07387130cca 0x17c2cc859f01f6)))) (q (q (q (w 0x12342d7842881d3 0x17c2cc87770af6 0x12343bb40e981d2 0x17c232857b0852) (w 0x63e2cc87590b32 0x1caa0d4c57b058d 0x87c0d2829b0f3a 0x22cc09681f70c32)) (q (w 0x1d84150838300a2 0x8e6153851308ca 0x7340db82370e55 0x69416a82bb03ee) (w 0x185c30c86e10f12 0x6643da812b064a 0x1db422682390e92 0x30c383838f0b1e))) (q (q (w 0x39c332875901ca 0x1dc407d8737054e 0x3bc389810901d2 0x16743b4805f031e) (w 0xd3a11cc7d50b32 0x6dc17f81470406 0x166411b830d0606 0x13c447442038b3e)) (q (w 0x1b84101872b039a 0x121c2eb8749019a 0x12f42c7857b0472 0x30c232859b0eea) (w 0x39c332875901ca 0x3a43b880fb0e6e 0x63c07787130212 0x16642ce876900be)))))) (q (q (q (q (q (w 0x1e0431042038faa 0x74c15d872b0c9e 0x199415382030372 0x3bc073873701ca) (w 0x1d640c780c301f6 0x17c2cd87750faa 0x3962cc80e90ee2 0x16429685350931)) (q (w 0x1e04096824906f2 0x1bf422781f5102a 0x1924328864f0212 0x30c07782bd0e26) (w 0x12f43af87050ea2 0x63e39b84f30732 0x63c101c5af0099 0x167c2c7857b065e))) (q (q (w 0x1da407283a700be 0xabc2cd87750b3a 0x166407487710faa 0xadc17e88388473) (w 0x13211dc7370dfa 0x8f62bd846901de 0x74c39582390475 0x1da42cf81ab03aa)) (q (w 0xe9c11e87130b3a 0x166402f80e901ca 0x7560dc87d5055e 0x75433280e70405) (w 0x3a407283a70af6 0xcda0eac59900be 0x1340d485b10dfa 0x1da43ea859f0af6)))) (q (q (q (w 0x1dd43b884f30b3a 0xe9c11e87130b36 0x166402f80e901ca 0x7dc2d680788473) (w 0x8e407d86fd0d52 0x13cc2cf874103aa 0x1c4c2cd87750ee2 0x3a407283a7047a)) (q (w 0x16642ce876900be 0x7340c740798faa 0x7fc0db82370e56 0xa9c35481ab03ee) (w 0x39c39b86fd0cca 0x167c2c7823901f6 0x13cc2ce87690faa 0x1c4c2cd87750ee2))) (q (q (w 0x3a407283a7047a 0x63e03c859900be 0x19240af878911d9 0x199415382bb036a) (w 0x3ec07387370dfa 0x4242cf858f0186 0x3941d3823d0e26 0x16743b4805f01d2)) (q (w 0x6e403c87d50b32 0x3941d38203031e 0x20aa03cc57b01d2 0x166c3ba87d505d6) (w 0x3962cc80790e4a 0xb14074c31b0eed 0x17c2bd81ef01f6 0x16fa0afc59900f2))))) (q (q (q (q (w 0x1d043a482af05ce 0x162416283090626 0x7ec2c781dd0cca 0x1dd427d83990faa) (w 0x112c03c87250b36 0x15ec21583870eb2 0x17c126876d01de 0x16642ce876908d2)) (q (w 0x41402887e6831f 0xa9c17185bf1126 0x13ec225818f0e6e 0x1db41c387590732) (w 0x11a4077824d0856 0x16743b4858f0af6 0x1e439281fb00be 0x1cac2cd87750faa))) (q (q (w 0x1da0c7c15f0b32 0xe1c1db83bd015a 0x156437b87590a1a 0x57c0c7871305d6) (w 0x1da42cd87750faa 0x1c94383838f0b3a 0x16fa03bc59900f2 0xe6427d844b0b12)) (q (w 0x10ac3b683870eb2 0xa9c17186f707f2 0x7a4332873701ce 0x1da42c7857b03b6) (w 0x1c940fd805f0b3a 0x166c3ba87d500f2 0x372056c0770b32 0x6ac16a80b90046)))) (q (q (q (w 0x1cdc0f882a71082 0x1dc439287050ea2 0x76418b870881bb 0xb8c06e821881cf) (w 0x194c31d80e70e6e 0x133435d86c50f12 0x11a4077842b06de 0x104c2c7857b024e)) (q (w 0x1f540fd805f02a6 0x13d425e80770372 0x1e439280ad0ee2 0x3762cc859b0eea) (w 0x133426580d111d5 0x69435e884111e2 0xa9c0d582d50cae 0x1c143a8873703e2))) (q (q (w 0x1c9417587710372 0x424175855901ce 0x12f427a80dd0e26 0x15ec03b80ad0ee2) (w 0x104c2ce87690b1e 0x1e439281fb00be 0x16642cd87750faa 0xb24072872a80ef)) (q (w 0x2b603b859900be 0x210426680c30f5d 0xb5432b81a50d7a 0x2b439b82a7038e) (w 0x15ec08482eb0dee 0x7ec2ce87690b1e 0x1c9427a84bd0faa 0x16642cd877500f2))))))))) (q (q (q (q (q (q (q (q (w 0xb8c0e387fc815b 0x215c27a84bd054e 0x11a4077842b06de 0x1f542bd80ad0e26) (w 0x1c9402f859b0eea 0x2b603b859900f2 0x17c2bd80fb058d 0x14343ed40d180ee)) (q (w 0x2a402440dd8af6 0x16fc08287e7026e 0x3bc126876d0896 0xe642ac84fb0e26) (w 0xb8c37b80dd0eb2 0x1dc40688737054e 0x1c940fd8077015a 0x1f542c7805f00f2))) (q (q (w 0x16743b4859b0eea 0xb8c2ac40498b32 0x3f407987370e26 0x143c2d887250856) (w 0x15ec06e84d30eb2 0x1da42cd87750faa 0x1241c685990b3a 0x10ac17186f680bf)) (q (w 0x7ac01c87250e6e 0x15ec1c6805f03ce 0x1da42cd87750faa 0x17e02485990b3a) (w 0x15ec01c85af0855 0xb1a01ec049007a 0xf4024857b01fa 0x10ac061884080ef)))) (q (q (q (w 0x1d6432b8389034a 0x15ec084855905aa 0x1dc415380490b1e 0xb8c37b81fb00be) (w 0x16743b480770e6e 0x16643ea859b0eea 0xe643c7860280f3 0xe2426687590d76)) (q (w 0x1c4c079842b06de 0xb8c0e386f700f2 0x163c2bd81fb09ea 0x1242ce87690faa) (w 0x1cdc2cd8775097a 0x166402f877100ee 0x230c0ba812480f3 0x167c2bd80f300d6))) (q (q (w 0x882056c00d0b3a 0x1e4392803d0b5a 0x1dc427986a903ee 0x1f542ce876900be) (w 0x3462cc859b0eea 0x1d6206ec4110bc5 0x10ac1c4803701a2 0x1c9405687130af6)) (q (w 0xde2cc804900f2 0x1cdc15386490571 0x53c38a83b281a3 0x18141ce840100b2) (w 0x103c20885df0d56 0x7f421c843702e6 0x13cc22786a903fe 0x1d7c38287510732))))) (q (q (q (q (w 0x144c1de40598212 0x7d416980590eb2 0xcc38d80d10f12 0xdc06180f90076) (w 0x163c05687130212 0x166c3ba87d50b3e 0x1c1c1c7859d0ed2 0x1dc39b8049003e)) (q (w 0x1e4392805f0ee2 0x1c5409740338b32 0xde20081970766 0x10e421b817301b9) (w 0x1663c481f505a6 0x4b408380c50bc5 0x14401b80590c2e 0x7dc0ff81fd0442))) (q (q (w 0xe6427986a90212 0x118c3ac87130eda 0x110c2d8846508d2 0x1d443ea858f0066) (w 0x166c3ba875f0e0a 0x12400f859d0ed2 0x1cdc01e805f0ee2 0x166403c872500ee)) (q (w 0x1c4c23480ac8067 0x1e439280330d72 0xce2cc804900ee 0x180a01bc8d90d01) (w 0x7d43c78437059a 0x4fc3ea403d8732 0xbdc20e40498b32 0xdd401e86950d76)))) (q (q (q (w 0x13bc2878771097a 0x1dd43ea858f0af6 0x1d9422384090b36 0x16642ce87690066) (w 0xf435d84cc80b3 0x7943b884bd09e6 0x1ec3b8405f8372 0x3c420e8695007a)) (q (w 0x15ec02f82c70186 0x166c3ba87d50b1e 0x1d9422383a70812 0x16642ce87690066) (w 0x227c3b8403d80b2 0x16401e836f06ea 0x1cdc01987650af6 0xa8a01ec5990092))) (q (q (w 0x94c1b0826b0166 0x80426884e50586 0x166289857b03ca 0x154407881e3058d) (w 0x1d41df805900bf 0x1cdc01e87590a26 0x1c1c1c7857b0092 0x2fa01ec0330b32)) (q (w 0x1c343df40498b32 0x15ec0ee81eb0cca 0x12202cc5990e92 0x1f5401e872505ce) (w 0x83a01ec5990e26 0x1ac307822504d6 0x16bc01e4077801e 0x1e62bd807a807b)))))) (q (q (q (q (q (w 0x7ec02882210e49 0x182c30183b103ee 0x107434a869b0f1e 0x1e43b884f306ea) (w 0x15ec16380c301e2 0xe6420487d50b1e 0x1d64223859b0eea 0x16743b480330eca)) (q (w 0x30c09c407b8b32 0xec420e810500a2 0x7d4343869d086e 0xdd426686bb0d86) (w 0xe6420484bd09e6 0x60c09b40ad888e 0x19ac21b835d020a 0x85c318863503ea))) (q (q (w 0x13ec0708059050e 0x1c94332872b03f6 0x7940ee81eb03d2 0x1ec0dc80ad0ee2) (w 0x163c3ac8399088e 0x10242cd87750faa 0x16743b480330eca 0x166438985af007a)) (q (w 0xd7402888a480b3 0x18c4333821500f7 0x2fe1858776815b 0x41416b83250dc2) (w 0x3160568789026e 0xc2410a805100e1 0x1bcc33586e10c6a 0xb14062818306ba)))) (q (q (q (w 0x1240708351050e 0x1c94332872b03f6 0x7940ee81eb03d2 0x1dd43ea858f0af6) (w 0xf4383838f0b36 0x1642cc87130b5e 0xa4405640718372 0xabc192880d0f12)) (q (w 0x2b605f874103f6 0x3160f180750aa1 0x1f542bd80ad0589 0x1c4c01e859b0eea) (w 0x1caa056c5af0b32 0x19940ec80d19056 0x2b407080390ee2 0x1c402480c50e4a))) (q (q (w 0x166c3ba87d50372 0xf40198707071e 0x1642cc87130b5e 0xabc19286fa80e3) (w 0x2fc10c87410c62 0x1dda056c4f503f6 0x2b40e1872b0b0e 0x2b63b8855100a2)) (q (w 0x15ec26885bd0eed 0x2b439240bf8b32 0x2fc2a8804900ea 0x1c416382c301e2) (w 0x1dd43ea857b00b2 0xcc383838f0b36 0x16bc2cc8713007a 0x12543d840498b5a))))) (q (q (q (q (w 0x19c4294852f0aaa 0x1a2440d88c50ef6 0x1bd43b6807d07fe 0x1d7c38287510ba6) (w 0x12f422383990812 0x1c6a02cc37509e6 0x30c06c81370346 0x163c02c877680e3)) (q (w 0xf42cd87750faa 0x16743b480330eca 0x1dc03c40598b32 0x1f203bc59b0b3e) (w 0x1e3c343886706e2 0x1e6324865103ea 0x1d7c3828751056e 0x1db42238399054e))) (q (q (w 0x199405b87770ba6 0x1dc0dc81e703ae 0x163c1d380590ee2 0x16743b4859b0eea) (w 0x12439b87d5007a 0x166438980330eca 0x2ec09d40598b5a 0x11bc1f981ed0162)) (q (w 0x3442383db00ea 0x1dc05886cc80ef 0x211c1ed846f07e6 0x1d41df8761094a) (w 0x106c3b6407788de 0x1643ac8077015b 0xe3c2ce859f0b5a 0x1662cc87130e0e)))) (q (q (q (w 0x155c25785ed0ea5 0x85c2a184310526 0x71c26e84df093a 0x1b2422284f9097a) (w 0xb5408686b30c66 0x1de15381fb0cae 0x1d2409d81a70f99 0x85c10c829100a2)) (q (w 0x1ecc1418886816f 0x149c29b801908e2 0x178439583850716 0x7040e284d309a2) (w 0x1dc405b81b90376 0x414086810b00ee 0x195c31986db05aa 0x1c143a8858f0af6))) (q (q (w 0xe3c2ce87690ebe 0x1c4c01987650e0e 0x12439b82a7007a 0x1c9427c87d503f6) (w 0x1db42cd877500b2 0x662cc85ad0942 0x1344395853b0eed 0x1cdc2bd81b90382)) (q (w 0x166402c87250092 0x1f34058813c80ef 0xaec02880c3077e 0x1c1c1c780770432) (w 0x1cdc153803d0e26 0x13e43ea81fb0092 0x166c3ba80590e4a 0x6942cc85ad0942))))))) (q (q (q (q (q (q (w 0xa4437a40b18032 0x1dc40e382170eee 0x12439b803d0162 0x1c9427c87d503f6) (w 0x16642cd877500b2 0x105c21884ae8163 0x137426684df0aa6 0x12f40e388410996)) (q (w 0x2de22284f903f6 0x2dc3b88077056d 0x1e243c786b705aa 0x1af405886310c72) (w 0x1db42d68019034a 0x16743b4858f0942 0x12439b82a7007a 0x1c940fd80330eca))) (q (q (w 0x166c3ba87d500b2 0x1cc41d940198b32 0x1e415d4077900e 0x1dc02881390186) (w 0x16fc085810507fe 0x13e40fd82a70732 0x17841984077888e 0xccc262829300aa)) (q (w 0x203426f82170432 0x193c3c4878f0be6 0x15627c81fb0c92 0x1db402a80710575) (w 0x1d7c382875100ee 0x16fc085810d020a 0x13e40fd82a70732 0x1c415c4077888e)))) (q (q (q (w 0xe642df81050e26 0x7ec0248737054e 0x111c01e80590e4a 0x1da401987650eb2) (w 0x16642cd87750b3a 0x138203cc58f0faa 0x149c2a3855f0d8e 0x16c10984d50bd2)) (q (w 0x15ec03e881106de 0xffc0dc84f90b1e 0x150c3a9841880fb 0x1df443384e106e2) (w 0x19fc34081f50f1e 0x7ec204858f00fa 0x1f6223839909f2 0x1a7421984730739))) (q (q (w 0x1e4324865103ea 0x1d7c03e876d00e2 0xddc08681050812 0x42c0dd85e10d5a) (w 0x7ec15383990b7e 0x1c143a8844709f2 0xf43ac8077038a 0x1da401987650e26)) (q (w 0x1f542cd87750b3a 0x1c9402487370b1e 0x1dc41e859900b2 0x1f542c780190eb2) (w 0x16743b4859b0eea 0xf438980330eca 0x16439280490e6e 0xddc03e40198b32))))) (q (q (q (q (w 0x6ec0e287710bc2 0x1d7c3828751038e 0x11b43b680330eca 0xe642df810b021a) (w 0xa9c389846f0eb2 0xf40fd80490e6e 0x110c02c872509f2 0x1da42c7859b0eea)) (q (w 0x1c63ea85990b3a 0x42c0388055056d 0x1d641cc85bf021a 0x163c00c844308de) (w 0x1da43af87050ea2 0xa9c01e87130b3a 0x1f540fd80490e6e 0x1dd402c872509f2))) (q (q (w 0xada00cc5990b36 0x1df4041403d8fbe 0xb543b8865709a6 0x163c2bd81fb038e) (w 0x1da4084859b0eea 0xb9415381b90b3a 0xcc3b280d50faa 0x1522024c0190b32)) (q (w 0x4ac0ff8173013e 0x20e416a84bb11b6 0x1a7c3c481f50bee 0x224440b80250d2a) (w 0xa9c22481090812 0x192a02ac0d505ca 0x1da40fb822100a2 0x1d943ea82e50b3a)))) (q (q (q (w 0x166439280190066 0x11ac053876c80b3 0x1644598051077a 0x134c3b883750eb2) (w 0x124392805506de 0x1dd43af858f0af6 0x424383838f0b36 0x6e42ce87690892)) (q (w 0x3543ea82e5054e 0x642cc80330eca 0x143c34987588093 0x1d7c39280550a26) (w 0x1d64286877080ab 0x12402a8559038e 0x1dd43ea858f05ca 0x1d942ce87690b36))) (q (q (w 0x12600c85990066 0xabc19286550255 0x1d243088741031a 0xc6c18a830b0e36) (w 0x30c3bb8109024e 0x15ec0dc82c30352 0x6422480490e6e 0x167c3ea859d0ed2)) (q (w 0x1262cc80330eca 0x1db202ac0e90495 0x4ac2e986191026 0x1c6c067818d0eee) (w 0x1124084840900aa 0xcc3b2859d0ed2 0x1f5400c82e90b32 0x27c44c854880ab)))))) (q (q (q (q (q (w 0x4ac096817103fe 0x205416a84bb11b6 0x1924328878903ea 0x1cdc15380d50576) (w 0x1d7c2c7872500aa 0x424204859b0eea 0x1d942ce87690892 0xba402485990066)) (q (w 0xb5202ac7d50032 0x16615380d50e86 0x1db423585ad0779 0x4b4410836f00a2) (w 0x196c3be88150f8a 0x424383838f0cae 0x1d6401987650892 0x6417480550ab2))) (q (q (w 0x166c3ba859d0ed2 0x2372038c5990faa 0x4b4442805380a6 0x15c029407785d2) (w 0x14c27c821880a7 0xcb403b861d0be6 0x1c416a82d70656 0x11243af87050ea2)) (q (w 0x166c3ba805503f6 0x1da4084804905d2 0xcc3b280190b3a 0x15e2cc858f0faa) (w 0x65409787a10429 0xcb43028053051e 0xb5416b82b10656 0xa4410b405385d2)))) (q (q (q (w 0x19642f9807189f2 0x163c02b80d300a6 0x4243af87050ea2 0x12401987650892) (w 0x64174805503f6 0x166c3ba859d0ed2 0x1c6a029c5990faa 0x30c06782c50626)) (q (w 0x6401987650af6 0x1562cc80530e92 0x85c15781730665 0x18ec16a82d70976) (w 0x1a5434f878903ea 0x1c2a02bc2eb0212 0x102402987491002 0x1dd40fd84f900ae))) (q (q (w 0x1d9400c80490b36 0x1d7c2ce87690066 0x163c3ea85990e0a 0x764068877080af) (w 0x1c6c37f866503ba 0xb0c162803900ae 0xbac02c87370e1a 0x1dd42c7857b03f6)) (q (w 0x643ea81090b36 0xcc3b2859d0ed2 0x166402987490092 0x166189824a80af) (w 0x1db40ab86971001 0x102402c871b0bae 0xaec254870a80b3 0x16439b4077854e))))) (q (q (q (q (w 0x1da400c87d500ee 0x12401987650b3a 0x14c3a480570e4a 0x162c3b840598b32) (w 0x1b43ac83e30e1a 0x1dd43ea80590d72 0x6422481270b36 0xcc3b2859d0ed2)) (q (w 0x1c9402987490092 0x1cda024c59900ae 0x6402480d500aa 0x662cc80330eca) (w 0xe92019c04f0745 0x13c1c74049809e 0x14e2c288a8809f 0x210202ac4f31051))) (q (q (w 0x542f7405785c6 0x12e025817680b3 0xdfa036c30d093d 0xb84066407786c6) (w 0x1f617786de80f3 0x158a041c0db1131 0xfbc46a409f8b22 0x2c61f58164814f)) (q (w 0x402034c45900d1 0xb8c45d40b785de 0x31617288c0817f 0x216a034c5a700d1) (w 0x120406c8409088a 0x3460fb8880819b 0x5fc026800d0241 0x1bb2069c43b118e)))) (q (q (q (w 0xc0206ec75700ba 0x642be40e18296 0x972073c58501cb 0xcf417f40e9811e) (w 0xc340a587f281e3 0x35e06b829e81f3 0xb9c1aa87bd017d 0x13fc281875481fb)) (q (w 0x9b4089834e8203 0x4262c180e4820f 0x6a090c53d0035 0x1492092c53f0a72) (w 0xd3c139827b04aa 0x1fd418181790a22 0x244045801b0672 0x8dc00a80f9061a))) (q (q (w 0x96c29b8120825b 0xa743f8412183b6 0x21da097c01510d6 0x1e5a096c30d025a) (w 0x6e42b2821b07f6 0x4fe12c82570a4e 0x53e10b81f7036d 0x55e40487b910e5)) (q (w 0xee20afc59f101d 0x21f41a7416588ba 0x6c292857f0b8e 0xc0c0bc80f9091e) (w 0x96408982ff04da 0xc3411b8015025a 0x15f20bbc30d11ea 0x57c1d084e90b66)))))))) (q (q (q (q (q (q (q (w 0x16dc09e417f8b36 0x5842cd85c709ce 0x2ac0bf81070606 0x2bc13682a5012e) (w 0x1c4412c81130366 0x4243b187570206 0x5407c81210ede 0x74c39181d90e6a)) (q (w 0xc34096823704b6 0x9bc251416182ee 0xc340b0887682ff 0x6c2a5877682c3) (w 0x4241c9816107d2 0x8dc00780f90242 0x5860bb830d025a 0x2cc152826d10ed))) (q (q (w 0x5412c811302c2 0x4b411b825b03a6 0x11bc0914161861a 0x5fc1e583950782) (w 0x4b40908017020e 0x42400a800f01f2 0x171c11b830d05fe 0x25c05580b305fe)) (q (w 0x13a4137839f054a 0x166c0b0850709ce 0x5412c81130366 0x4b411b825b03a6) (w 0xc8c0ab40ab861a 0x1ddc14c82ff0e76 0xbb405580b38ee6 0x1dbc39a87230e8e)))) (q (q (q (w 0x74c13e811302ee 0x96c12c81b903b2 0x3e411b812d0242 0x21da055c30d002a) (w 0x10b439d41078646 0x159c0db81f7041a 0x1af442284cb0ee6 0x71c31886330f12)) (q (w 0x71c1768107029e 0x1daa083c4ff046e 0x1bc4161414f8b9e 0x1dbc18681070e6a) (w 0xc0a083c74704fa 0x41c391812f028e 0x494293811304a2 0x8dc09681210156))) (q (q (w 0x41e186801501f2 0x193c2f986cb027d 0xa643fa873b00ae 0xa443b784ff0eee) (w 0x1c8c39a874705da 0x4840b380c305fe 0x5407c80ab024a 0x41c12b81d910d6)) (q (w 0x15e1868237025a 0xe84081815f0e21 0x139c27685070eae 0x1bac24841038b3e) (w 0x41c084805707ce 0x8dc07c80ab024a 0x19c41ad4057861a 0x141c3ab88230d8a))))) (q (q (q (q (w 0xbb4148876f09ce 0xc8c39187350e8e 0x1d9a089c59b0306 0x1c4406e88b102ca) (w 0xf7c0d080a90ed6 0x153400d87f5033e 0x1cec089851f0c1a 0x77c3b787630a4e)) (q (w 0x21ac39181210212 0x76439a81b30372 0x1d1c096810704ae 0x3c07c80ab024a) (w 0x8dc02b82ff002a 0x1834081400f861a 0x4243b1800f0532 0x21ac39181210ede))) (q (q (w 0x95c0ec87350366 0x8dc186812d020e 0x2cc07c80ab024a 0x1dbc3a3829105da) (w 0x6e443587230242 0x41c12b81d90e6a 0x49411b830d025a 0x1dda007c0f90156)) (q (w 0x2ac092800f01e2 0x3e18680f9046e 0x45439782e70e59 0x15e3de877e8037) (w 0xada055c5070fa1 0x1dda059c2a705c2 0x643a740dd8686 0x3e62e6876081e3)))) (q (q (q (w 0x40e27e83ff0fed 0x1812083c2e310dd 0x44e33b827f0516 0xb5207cc0f90eb9) (w 0xb8c43940b98172 0xe643c88054822b 0xb8c10c4121897a 0x7840744125838e)) (q (w 0x1842fe85e881d3 0x4be2fe8060825b 0x10ca06bc0d7057d 0xa541ae413f8732) (w 0x1f2c2ad41578336 0x166c3d4416180aa 0xdd440b41658a12 0x1d9c46f876282ef))) (q (q (w 0x120c24486f882ff 0x1214008418d891a 0x63e3b187190916 0x86a01ec56b0079) (w 0x1f020cac56b0d0a 0xa7411141978a0e 0x1ce08f807303e6 0xa3408fc7df109d)) (q (w 0x68e3728176833f 0x69e06a82ef1041 0x68e22a81a3109d 0x1d9a0d4c58f0af9) (w 0xada0d5c73b0b2a 0x3e404c41b38f0a 0x6d607c85108133 0x462025c0f90095)))))) (q (q (q (q (q (w 0x3e4057411981f2 0x6de07c86d0815f 0x3a0ddc0f90d9d 0x71c01e400f81f2) (w 0x47a07cc76f0522 0x15ac0cc87630522 0x34c220411f8e46 0x1d9c2c8877281a7)) (q (w 0x5de22a81768387 0xd740b7825f0a91 0x208444e835702ae 0x15a40cc8453109a) (w 0x19ac328881501aa 0x7162b5884f0be2 0x7563b985930e75 0x17a20ebc28d1129))) (q (q (w 0x17340a741d98b2e 0x15fc3bb40ad815a 0x2b20eec1a903b7 0x7742e88747023e) (w 0x77e0d485830afe 0x9ec00680730131 0xb6c09183910742 0x16410588f309ce)) (q (w 0x1c1c3b485950e7a 0x4a40d5400d8b1e 0x49c15a81df001a 0x16cc2da85810afe) (w 0xf441af40738352 0x48c17c800c8247 0x16d42d9807305e2 0x6a42c08127056a)))) (q (q (q (w 0x15fc08f876a801b 0x1d1a039c1a90b06 0x173c03981a90afe 0x17440ee407383ba) (w 0x77c1788122823f 0x68c3ab4123824e 0x15a42b5876f0ec6 0x6a42c185810afe)) (q (w 0x171403485d88347 0x68c1cf80ab0876 0x160c2c0857f0b1e 0x48c284800d0352) (w 0xf4a006c1a90b6a 0xad4006806985f2 0x1daa006c11f024e 0x1d1c3b185cf038a))) (q (q (w 0x6a42c1857f0eb6 0x77403983a70422 0x1a7c2fb81a680e7 0x11040bb876b020a) (w 0x1d1c3b1875708b6 0x15a42c7876f0386 0x6a42c185810afe 0x77400680730066)) (q (w 0xad403481a90b6a 0x63a006c11f024e 0x6d2034c413031a 0x15fc0d4407390ca) (w 0xdd428087fc8157 0x1d8c3b78757038e 0x176208fc5670ad6 0x129405641238156))))) (q (q (q (q (w 0xca091c123024f 0x10620bbc5090a26 0x6362b4837508a2 0x9dc2fc82650bd5) (w 0x17cc335806111a2 0x3438840618106 0x68e14888be8107 0x18208fc11f0e45)) (q (w 0xadc0ca864f0be2 0x66c0e384ff088a 0x1dbc36982910316 0x1c043ad876701f2) (w 0x15a42b587230ed6 0x1c8a006c3a7001a 0x1e54006806185da 0x34030811e801b))) (q (q (w 0x1e540d485810b06 0x163c446400d8246 0x3e62e6874680c3 0x1ff2006c123001a) (w 0x131a08fc5670ad6 0xae415b802d0196 0x11843e1402d8ad6 0x20e2c780ab0106)) (q (w 0x70a006c123001a 0x173c00640ab8b9a 0x1424094400d8246 0x48c00680830156) (w 0x1ce1868072801b 0x1682041c5cd0355 0x16042d140ab8afe 0x6a62e6876e8253)))) (q (q (q (w 0x71c14884ff0d49 0x6a40fb87230ad6 0x20c13c81290b9a 0x10ea094c123001a) (w 0x4a43a341a98b8a 0x20c2c785cd032e 0x752094c123001a 0x173409141978b9a)) (q (w 0x4a6006812903aa 0x1b2c10b80d10345 0x193c14885030be6 0x3462b5858f056e) (w 0x1814016818f02fd 0xae419581930186 0xd540ab88ad06ba 0x1b8c29b86710ca6))) (q (q (w 0x1c043ad873b0e52 0x134429385650e9a 0xffc06881b90382 0x10bc2b587570a06) (w 0x1dac28285810522 0xb3c0ec402d8b9e 0x22fc1f8835504c2 0x17cc365866b042e)) (q (w 0x17c4020805b0316 0xadc0ca803d0c9e 0x1dba01ec2910ad6 0x135c217803d038e) (w 0x20c01687570202 0x3409480ab04f2 0x2ac2e7876b0246 0x48c05587230246))))))) (q (q (w 0x48c0cb812301f2 0x68404c402d801a 0xe7c0d487d0807b 0x20c2c7850908ba) (w 0x15ac3f482b88157 0x1df40c640d18ad2 0xebc29486810ea6 0xddc33d839b1036)) (q (w 0x6fc06880cb0bbe 0xdd4228811f039e 0x1dbc36983ff09fa 0x1d34380875b0eae) (w 0x68c567015a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(6,105565398163509),(7,102815948365981),(8,138554170360012),(12,247),(13,864791196093325353),(14,138549337931908),(22,105564391530549),(25,15436677319),(27,12138371980050819596356),(30,6420192104062886551686),(33,1744450650320982405170890815881220),(34,10846928735012546469922),(36,15436792007),(37,1107986124452839568),(38,73752887684684622135984260),(39,2023623),(41,1108004269079306409),(42,13134568225872584286281),(43,1445686270402928660),(44,9076761955202013356184),(46,3579051196404516331545),(47,332154142351637946710604890702104482750600),(48,1876087),(49,9740205152083120300036),(52,128657693253660),(54,9298014799894762725508),(56,89464310973526507952324644),(57,544750141319921844904694808710),(59,207996898847158477818741964804),(60,35665710021103761037115412),(61,792346912782272820948733657097),(62,26598766346968594762637317),(63,1753174),(65,140202095329399),(74,14942214005766452543494),(76,95668115996806),(79,31133455808772301266485295),(81,9372044971119771721885),(83,2150175607069896720337866078683142),(85,9408879919618927698039),(86,96),(87,105015240040582),(88,4605269957576641661647759859619637851299495942),(89,1387144423049437220),(91,11363577191111498047513),(92,767558489734897463723427012627),(94,11806353092076257058841),(95,1387164214258737193),(96,12101528036447238037572),(98,3579060210200169848857),(99,31058125321384038766863754439154514044222273798148),(100,65970911040402277311290003809024319494),(102,29319661241960341157855261),(104,5111731784858582753429327926722613),(105,40878710342895401940827433942558097560),(107,8052879203663255250252853686804486),(110,138551284424887),(112,986392784616775837),(114,244),(115,181),(116,71333560125763489614766213),(120,253),(123,12617949332),(124,17114333248),(126,30527775301252385926938665),(127,240188780625134525141582323732),(129,13171461712920223227952),(131,1387138925357015081),(132,213),(135,10256777031044749778962),(136,252563344724350988826827685894),(137,17614096554156082120668578286408024070),(138,11437445230550093045801),(140,74355948493299354684227718),(142,135254226051241),(144,2393591759715254546336093397655590),(145,17047224439),(146,732891939054745133107468615688),(147,225),(150,1582206226354241226135316910358532),(151,14647039066893768007684),(159,846786653983331405525146026057),(160,74357498235986974998978729),(161,982944340424173133789904551940),(166,62870636635070970534658181),(167,17114824800),(171,1441205211435040785),(174,296760788041313190439944448717391366594693),(175,118209782268057),(176,272379453477299949089772404809),(178,1099005316966981785),(182,25942680003083386629978382538154258800297690316804),(184,693275137234948523123475161108),(186,972864940955304072),(187,15637995689),(195,9372085521109073895524),(196,8560081978854747472005),(203,140203169071223),(207,210469453789357438983471366169),(209,13577299087540454170665),(210,3416373),(211,84628386424216047893815318),(217,267426484283635806179447685156),(218,6899906537417474179206),(219,7010587004059828691102),(221,65893984296366659362726035),(228,1032473428561955796012945801221),(235,11806353092075854340121),(237,2081013),(250,3383639),(279,27404360062709763976092039114932252269254893764612),(295,71636086715060426458071173),(315,1441187619047645225),(316,864791195288018997),(320,11806208973589243617321),(332,1148521271623344298),(335,14647012061241271173124),(352,17113227289),(361,93696104730989123407880214),(377,14610312254268725903426),(382,2548021),(396,292173496603566979559526285344),(403,292187098716354298092433571910),(413,846779546565075101),(421,3800484171886946000916),(422,267426484135949268547493298201),(428,2924887),(437,604181237950387018668943917188),(438,109412279795844),(448,11953940561512800755716),(461,179227241136199),(468,58492968690803916469930165103328043077),(482,7971868418978875625020946746196004),(483,923326993851793540),(486,986377388634980484),(487,1058434982672908420),(489,1144019870548434969),(490,12544182333624451440660),(499,8154384221869138354346),(506,139103791939783),(507,1008928926708973726),(515,1576312102422495262),(534,93696104730989123407880230),(542,8191327264457341984921),(543,9076798002144061104275),(588,2096542207670886640602117310564065585510080379310240219140),(589,1648378493627318318),(604,108203214751036999385817126),(622,13208400242012121243686),(626,905320293467455641),(629,15571017941),(650,6085460710890110692861538700902412),(654,124826092376219787239112746),(676,193140408490553001469529890820),(679,131407344877742),(680,574473094970082794893887996036),(686,13577299091390623776813),(700,15237560108916392214578),(732,1603340847884836900),(733,1801507478027583546),(749,2028404381750012634529708617285636),(750,135252212498455),(751,14499438098204019703812),(752,14647012050793696116740),(754,14794586003383372529668),(755,14794766178158820032578),(756,14610172612439680614406),(758,15089787958356128956422),(760,3449141),(761,3481897),(762,3514653),(766,3252489),(767,1582216129874555527191914881269764),(768,3219725),(769,108203214751036998446268454),(770,14462598659850004201478),(771,130568490019389275818967082),(772,14794640053176776130566),(777,3252503),(781,3449113),(784,1603338098971156525),(785,3416349),(788,855787295844049043),(789,881506399244266231986234236964),(791,3252519),(794,3449129),(795,2531625),(798,3219755),(803,3481901),(806,2150158270771006118228631549427716),(809,3547445),(814,3547447),(815,3383611),(817,1058450378654703789),(818,139648849559684),(824,3547457),(825,3219781),(827,14499618272979467206722),(828,3252549),(830,3252551),(833,3449161),(835,3514697),(837,193137688850243785514731831302),(838,729668911339962396),(839,14610298737421724516418),(840,1107989974220087459),(844,3449173),(846,3514709),(848,11363577186163292930073),(851,102762421305909871135760404),(856,954852191243370580),(859,3514721),(862,3416421),(863,3449189),(864,13171389648178554486852),(869,3481969),(873,1736788),(874,1819515279467397166),(880,1523770),(883,1245208),(884,1277980),(887,13577290084189959888941),(888,2007092),(911,193),(912,1409068),(915,13134536690777708666916),(921,1572928),(937,123314344747336099095494722),(956,1441187619047669805),(957,255044061096568095640633548868),(958,3416405),(959,1387139475247112212),(960,3481957),(964,3383607),(966,107598235323386772274618404),(967,3383655),(970,2089213),(972,1531272257522393108),(973,11363649243757330972713),(977,122060220833990),(979,106389051217824416216391709),(981,11843246595068828188704),(983,1098997070629601349),(984,3568263527607189239452275158109088103233093638),(987,1044931881915932808),(988,2548009),(990,2629941),(994,12544177830023884120084),(997,3023205),(999,841892317396766186440625659924),(1001,11400556267445663858724),(1003,574469467638996418572978274436),(1004,1107986124989816982),(1006,1040450275608436886),(1008,135255299915945),(1010,19647110842791150504640532),(1013,12544200349672563974164),(1014,1148553157460549782),(1021,19647073949303003085537300),(1023,103367511432038939215175702),(1025,19608019702233996458672799008914849812),(1026,1387141124581662756),(1028,732891636823294734149783724068),(1029,11437512781245968695303),(1034,3514649),(1035,102761941677051505598177305),(1036,118210252169369),(1037,2190757759251544668352068463411268),(1038,102762421346442267177951261),(1039,7221379649562506678158901750562836),(1041,13134568224771998818340),(1042,1108019662241996953),(1043,972895730301067417),(1046,12986944727638820331552),(1048,12544339963460102823956),(1049,257511175282179366483094929416),(1050,1108012514678333609),(1055,11363487112520337137684),(1059,905332389907341465),(1061,93696104703966975753502742),(1062,29319587364910404303265800),(1063,11363577186163293044761),(1064,11363577186163427287065),(1065,89464237146016167670128648),(1066,215421214167873402515579207705),(1069,227807566732857310913233305620),(1071,19647221536769141228437524),(1073,14351864145614343290884),(1078,103367511405016791560798230),(1080,56825896815999337094086801),(1084,12544222869320035377172),(1085,1603340298196131876),(1087,12986944728738332057677),(1089,2048768509300306193827614299308036),(1093,12544182333623511449619),(1095,7221379650771543236788617971671108),(1101,93091014604860055328292869),(1104,25692072022796068251238425),(1107,1535758262816096276),(1109,11806353092076257083423),(1110,11806353092075854422047),(1111,15384967394231975297049),(1116,134152566505509),(1118,240186059693359544502181036061),(1119,13577299087540454031401),(1124,12986944728738331959328),(1128,89464237146016167670128678),(1129,1098997070629601373),(1131,11806353092075854307345),(1137,107598382910851808959569961),(1138,982954919004746136508650536964),(1139,881506399096678750455733854244),(1143,13134568226422340083780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2305115,get4 s2305115 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2305115 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x406195828506a9 0x13ac39d82e101a1 0x142426b85cd00c2 0x48c0558083085e) (w 0x48c07c802d001a 0x1c7c0068123032e 0xb1c0f1804c801b 0x3ac358402d8b1a)) (q (w 0x3ac00e404d81be 0x1ad4416406181be 0x3bc02640838d32 0x2ae06b82b6809b) (w 0x1faa068c3ed0221 0x26206bc48101b2 0x3ae009814910e2 0xcfc16c827105fd))) (q (q (w 0x6943be87ce81f3 0xdd436084cc8223 0x67401e411f897a 0x1204041881c807b) (w 0xa5c14e80988107 0x1da091c1d3043a 0x2a4025407787ae 0x16ac08d8139026e)) (q (w 0x15c42b681b28097 0x20e0c980828153 0x1dfa01dc03b0aa1 0x15c1ab412981b2) (w 0x103442d405781b2 0x5460bc8150826f 0x43a0bcc4511059 0xeba0bfc409081a)))) (q (q (q (w 0xde27e8375006e 0x54617f81510605 0x14c414681030e4d 0x222a0c6c1cd0207) (w 0x36c44d418f8196 0x4de0658136832b 0x1bba02bc2e100ad 0x65e27e853107fe)) (q (w 0x18142f480c90155 0xb1c0f2802c8157 0x2aa064c0f5005b 0x7ec03840f5830a) (w 0x6163e980b280e3 0x63e06588a7031d 0x44e45681130f61 0x12da09bc2ad026d))) (q (q (w 0xb720d4c47f07fa 0x1ef441f41ab820a 0xbbc14381c106a6 0x70e01085fe8367) (w 0xa5420287ab06b5 0x74e2d48834838b 0x4fe2048447027d 0x1c720eac28d0ab9)) (q (w 0x17a00dc2790036 0x144c0298075009e 0x23bc20f404f8b0a 0x46070801080bf) (w 0x3d2022c62f0089 0xd541ab8295050a 0x1dfa070c6710ca6 0x6441ae40f5882a))))) (q (q (q (q (w 0xab415c4191852a 0x160c0b240cb8196 0x7662d287ec82cb 0xb4a0eec00d0859) (w 0x164425c41df801a 0x11e02380d083c3 0x1e2068c591027d 0x540914079801a)) (q (w 0x1c617380708247 0x48209fc2ad031d 0xc34075412189e6 0x63e1b4888281d7) (w 0x13a0e1c09d0385 0x3418c404f88de 0x58627b816083c7 0x502016c58d0059))) (q (q (w 0x25c0ae41418b52 0x35e22280d6812f 0x322090c5910241 0x1040e140c98b1a) (w 0x57617081e28083 0x71208fc4f3023d 0xf2404b41c38336 0xdec297805e812f)) (q (w 0x1d9c08d871080bf 0x7860fb81e0838b 0x20120f1c4c309b5 0x71c41f41e5838e) (w 0x36c0e582be83cf 0x7ae0c784cc83d3 0x2120f6c4930ffd 0xa612282430052)))) (q (q (q (w 0x5cc0b5816f1005 0x3a41ef814c810b 0x552046c08d036e 0x15cc058414d8902) (w 0x1524013841d0ade 0x1e6420384b51192 0x182435788790262 0x232400080628163)) (q (w 0x21e405884070462 0x1abc2f485fd0262 0x2c604a86410c12 0x153a0aac6f101c9) (w 0x1cea0b5c52304ea 0x101425b4173864a 0x67c14880b0836f 0x664426835d0142))) (q (q (w 0x1d6c38080d5029e 0xa9c196832b064a 0x1adc34e88150c92 0x21442f8866b0ca2) (w 0x2b2058c15505de 0x114c0aa80b1018a 0x114c0a740b1829e 0x67e0d5812a818b)) (q (w 0x6406a82ef0646 0x56c04641ab8e76 0xbfc1808011049e 0x5a41b7806701d2) (w 0xc340368663036a 0x1ca434588170e46 0x55c2bb827d0522 0x19ac427835d03ae)))))) (q (q (q (q (q (w 0x186430d81a50efa 0xbbc19182f50356 0x1cec3ad87030e02 0x20540cf40678332) (w 0xbbc19180b70ca2 0x10a036c01901aa 0x32c427812b0556 0x19a433581a50c36)) (q (w 0x24c12f807d06ba 0x1d3438080d505de 0x186424081108087 0x10c03381ab0e32) (w 0x354177806d0e7e 0x2c439d80c502aa 0x22ba021c14f0332 0x1984334807d053e))) (q (q (w 0x1a2c19a8157052a 0x1d343ad870105de 0xe0402e81d080cf 0x18b433a80c70a56) (w 0x193400488630c0e 0xf542b885750556 0x32c42788790f8a 0x19a433881a50efa)) (q (w 0x98c3f2807d06ba 0x2b4033826904be 0x1d343ad870100da 0x102404280b10e76) (w 0xbbc02180c5001a 0x2b2004c15501aa 0x2607880090332 0x1d04395828d10bd)))) (q (q (q (w 0x28a021c311063a 0x3c43bb405d8636 0x1b82004c00900cf 0x1e2036c0091142) (w 0x15fc39d4079820a 0x15fc2c0876e80fb 0x15fc252814e810b 0x2f43b5408d81ca)) (q (w 0x4140ec40938afe 0x1b842bf876b034e 0x186c42880b700fa 0x24c334866b034a) (w 0x39400486f1011a 0x151428e407d8582 0xe0425f852d0456 0x18043398677010e))) (q (q (w 0x8403185490bf6 0x5e4210883108ee 0x1e9c09881710386 0x33c240814d02b2) (w 0x199c03e87510ebe 0x186c334877d0c46 0x19bc35b81a90cd6 0x114c0cc800906ae)) (q (w 0x18c1d584e28043 0x2643ba809b0a86 0x3e42fd81f70416 0x19342ef82df0676) (w 0x9439e8105102e 0x21e42ba85770556 0x21440d381310086 0x1b442786a10196))))) (q (q (q (q (w 0x17439b800d01aa 0x8443bb80210e36 0x1d44383875f0e0a 0x694333878f0032) (w 0x19ac30d86690efa 0xd5c33786b70352 0x1db422981990012 0x61a010c07d024e)) (q (w 0x1ddc395830f08f6 0x6cc036811103ce 0x1c94073873701aa 0xd5c33481a50042) (w 0x49c3b6819908a6 0x1f40ed807d0012 0xd4407383d28013 0x7aa004c07d0012))) (q (q (w 0x8623f847d082e 0x2ca021c1cf11c9 0x243b1405d839a 0x1b62c080e480c7) (w 0x34a03ec10900c5 0x14c27587e102ee 0x1f2029c4570b06 0xd9c21b407d81e2)) (q (w 0x71c10d408786ca 0x24e1028122811b 0x10d4219810d008d 0x26e0c9835c808f) (w 0xaf2051c54303c5 0x46c0ec40b18fa6 0x91c1ec84ce816f 0x12f405840bd8a6a)))) (q (q (q (w 0xb440b7810e818b 0x45c22040c785aa 0x11bc03a8174819f 0xd601a80b481a7) (w 0x26a05ac5cd0ee9 0x2d43b940d58522 0x19942e68702816b 0x2e00a800b0026)) (q (w 0x122009c4d70065 0x13a405a401589ae 0x12628380b48067 0x2d2074c5a90169) (w 0x142405a40f98a16 0x4462d380b4821f 0x2d208bc20b0169 0x81c05a4123873e))) (q (q (w 0x4ae3ee80b4824f 0x2d2098c1410169 0x74c05a414182ca 0x53626b816a816b) (w 0x1a34034804d06d5 0x1360058413079e 0x6d2034c00b0131 0x2c08c40998016)) (q (w 0x2be00580ae8233 0x1f5a0a7c00b078d 0x2c1e641598016 0x1ce005807282b7) (w 0x542005c00b0079 0x5e00b8237001e 0x49412f80a10259 0xb5408a816f1012))))))) (q (q (q (q (q (q (w 0x7ec17182a7001a 0x21b41ac8054807b 0x1c2050c3990b22 0xdf401e40718c6e) (w 0x33e09180ce807b 0x136c34782670089 0x12f427b80a30c06 0xa7414b8068808b)) (q (w 0x13ec1ba81848147 0x61208ac4bd038e 0x12f408a84f5007a 0x17cc3248789038e) (w 0x1c8a01ec0bf0c9e 0x4563b7873f03ca 0xca092c5cd0ebd 0xfda096c1110246))) (q (q (w 0x12942484151894a 0x5a617681e482cb 0x352067c45f019d 0x165402340d585da) (w 0x496092875a808f 0x4942f4416b8d16 0x256092809482df 0x18220b8c1250c09)) (q (w 0x4942f64179824a 0x67e09285e6830f 0xf120d3c125045d 0x4940b641a9824a) (w 0x6ae092849882db 0x1d4a0d9c1250bfd 0x4940c741b5824a 0x1060928040831f)))) (q (q (q (w 0x2aa089c1250225 0x49407040ab824a 0x746092864c81c3 0xbca010c1250041) (w 0x49402241d3824a 0xf6092803c808b 0xbea038c0710165 0x27419481a7028a)) (q (w 0x2f401382290082 0x234121824711c6 0x197c2f986470f02 0x5a415486490c9e) (w 0x9e0e382ed0152 0x5aa020c3291155 0xbc15f409d84d2 0x1af4447402f8062))) (q (q (w 0x6402940318efa 0xc94157885480a7 0x2f6006884a8153 0xde2048399006d) (w 0x27a041c4510105 0xa3c046409f850a 0x294257405b80b6 0xea4023408d8966)) (q (w 0x11e04684090832 0x2360fb81050179 0x72052c1270259 0x1e32079c76301e6) (w 0xd2a092c4bd09e6 0x1ac0c441278552 0x4b600a811680d7 0x5160cb87cb0c41))))) (q (q (q (q (w 0x10f20b4c81900fd 0x45c03481810026 0x1d4037815f0412 0x5a403f811b0276) (w 0xe40bb822480df 0x2bc03f804b026a 0x1fc413816900de 0xfd42e487768073)) (q (w 0x45c00981690a26 0x1f641b6843f02be 0x1fc2d580390236 0x1fc230807f104e) (w 0x16e43e581d48027 0x3a42ee40398a62 0x12e1cb801510da 0x1da037c0f90149))) (q (q (w 0x18ac15582ad005e 0x2e2017c2b711ce 0xcb405540778566 0x19c407081910202) (w 0x66c0db407f8ca6 0x11e40bd8150814b 0x103420581d08157 0x11f420c40af8832)) (q (w 0x3a61a282fe8173 0x592023c595008d 0x33208bc14f02b6 0x234019411b8552) (w 0x117409180490256 0x12606d81c88067 0x9a046c2890ab9 0x2ec09e40278a62)))) (q (q (q (w 0x8d439040bb8276 0x4ae11f831e8247 0x1c8209ac23f0641 0x974390414f861a) (w 0x246048872082a3 0x1c820adc2370e41 0x224390408f811e 0x22e04587208113)) (q (w 0x1c8204cc0990e41 0xf9c390415f8cc6 0x5de0dd872082d3 0x1c8204bc0970e41) (w 0x1cc390400f801e 0x3ae075872080e7 0x1c82049c0930e41 0x5c39040a38146))) (q (q (w 0x1ae0358720802f 0x14bc01084c1015d 0x21ec267881f099a 0xebc253811e8043) (w 0x111c20480d1015a 0x1aec0fa83750732 0x2be09286c30d0e 0x176a031c0630e21)) (q (w 0x5ba068c1ad031e 0x25436a411f8086 0x1bc0678158812b 0x132037c0f900ea) (w 0x97c0b5404d82ee 0x3e6456816e819f 0x1be22f811100dd 0xcac0ee87b911a1)))))) (q (q (q (q (q (w 0x1ba2088c29103f2 0x35c3b340ef81de 0x11143ff41258efa 0x15cc34e86a682d7) (w 0xdd415e80b10ca2 0x3ee07d86e88163 0x5bc42981a3025d 0x193c19685f30d96)) (q (w 0x44405f80fd0e02 0x13cc1ba881a8223 0x18c3a3412f897a 0x5de24286e880c7) (w 0x9a0b3c1670dd1 0x3a2013c29109fe 0xc2437440e98246 0x5ee0a786e88247))) (q (q (w 0x5e40cf847f0149 0x1c00184750b76 0xd0400580ea8007 0x1e0a78629067e) (w 0x2e03387950e99 0x19142bc85f101e9 0x146428b80290c86 0x12ac29585610a36)) (q (w 0xa9c006847f036a 0x32c0a182b681d7 0x14cc0d940cb83d2 0xe0207ac2430482) (w 0xea4023854109ba 0x1064001887f0b96 0x10bc22285790156 0xc1405e80c702fe)))) (q (q (q (w 0x89c0d7822d0362 0x400281bd01ea 0x1a8c364800d0012 0x22f419180670d66) (w 0x184c33c82a7051a 0x6195832d02de 0x3d40d983c30465 0xe0b8863d0a2a)) (q (w 0x14ac014851b0ac1 0x107c256840b0226 0x36c040802b0842 0x3ac31e85150006) (w 0xd740c381710c02 0x194434e828d117a 0x5bc065864f0c8e 0xa9c195832d02ae))) (q (q (w 0x4dc22187e08007 0x7342f087230ede 0x400181cb0382 0x3ac37080670b32) (w 0x22f40c381710c02 0x194434e86490db6 0x5bc065864f0c8e 0xcac153832d02ae)) (q (w 0x1b4c0aa800b06ba 0x60338795051a 0x694065815702dd 0xc94195832d0002) (w 0x55400582a70ef2 0x21407240018da6 0x433481a500ba 0xf8401f400182aa))))) (q (q (q (q (w 0x19400883dd012e 0x26403982990686 0x1c00e808f00ce 0xe374800f00c2) (w 0x19a002c4310735 0x2e034800781d2 0x3e00082fd020d 0x55c008c10101f1)) (q (w 0x3440580008053 0x1cea000c2e1054e 0x19a007c701001e 0x111c050402b816e) (w 0x11e20580b8807f 0x16a030c4ff0119 0x111c01b405b85da 0x19617480a8806f))) (q (q (w 0xe201ec0090079 0x13cc057403989e2 0x2061b480d080e7 0x12a03fc2e100fd) (w 0x1674019404b885e 0x21604381aa8067 0x19a043c5a500cd 0x1724033408d8686)) (q (w 0x25e1a48066811f 0x19a04cc34700cd 0x52437440678b96 0x2a60a386e88143) (w 0x1ba2057c14b0dd1 0x24437440b78916 0x2e607686e88123 0x1ba205ec0df0dd1)))) (q (q (q (w 0x22c37440cb8342 0x3460ce86e88117 0x4d206fc1630dd1 0x78416d40e582a6) (w 0x46404b806881d3 0x6441240978af6 0x7fc201811e81d7 0x484097810b021a)) (q (w 0x111c0398399007e 0x19e0468066807f 0x1e8a055c0ab0601 0x24c0998059011e) (w 0x167c3ec869102fa 0x5c057830280b3 0xbfa00bc17b02b6 0x23e0468067029a))) (q (q (w 0x18aa049c1770851 0x542076c5f10d7e 0x2241f283dd006a 0x2260b9873e806b) (w 0x4f40ba80cb012d 0x5ec0548300812f 0x23416e40998132 0x2440b340a9810e)) (q (w 0x56c08b4091816e 0x2840b28169006a 0x22c0b380df015e 0x22e0bd8300806b) (w 0x344034817b000d 0x1d404b40078196 0x1dba034c46f01d6 0xbb40aa40af81e2)))))))) (q (q (q (q (q (q (w 0x1da065c733016f 0x264005407783ee 0x3f439d400b82f6 0x22c04440df8522) (w 0x235c088408b8646 0x17c400e866b003e 0x1cec04580b30142 0x22f400b81c70522)) (q (w 0xa4439d82a7001e 0x3e05780890e46 0x19ac43d88d70129 0x193c2f8800f0f02) (w 0xcac19680bf007a 0x37c27f87010e76 0x6c3998155038e 0x1c8c05780ad0da6))) (q (q (w 0x12540e9400f81ce 0xadc315829f0037 0x69435e80490ffe 0x2344318863303ea) (w 0x1d9c08281f7088a 0x37401580a905b6 0x1c040e3800d010e 0x5aa01ec4ff0e9a)) (q (w 0x6a408281c5092a 0x7dc191817105b2 0x9dc0ab82810082 0x17cc3c0866b042e) (w 0x192432785f103ea 0xa4401e86e1022a 0x18c380874d09fe 0x2b4057800d038e)))) (q (q (q (w 0x55400787330da6 0x3e39180cb0e46 0x5c048801f0099 0x126c030811102f6) (w 0x3bc04986d70306 0x61c191808906ba 0x354038887b0202 0x235c06f84ff0522)) (q (w 0x1c042c18469115a 0x1e040e380b70e22 0x17c4335864f0d96 0x7e39a873b017e) (w 0x3740bd815f0005 0x19ac03d821a8007 0x45432785f10be6 0x11a40e380ef0006))) (q (q (w 0xf614880af09fe 0x16c45f82670109 0x71415583ad0756 0x21ec468852f020a) (w 0x4e43cd88e7005e 0x1af431a80ed0d96 0x8c02881f5034a 0x19a4335866d0186)) (q (w 0x26c3f288330cce 0x3438887010326 0x8e14884ff038e 0xd74030818b0139) (w 0x19ac36e88d704ee 0xf4298802701da 0x11a427f82910046 0x1c443a687010826))))) (q (q (q (q (w 0xb2c39a81c7016e 0x39c05780ad003e 0x3e391800f0e66 0x3c4007807d0e65) (w 0x2cc0218010801f 0x1dc10f401f82ae 0x1dfc05981b90086 0x8e00686530cba)) (q (w 0x2f400380350015 0x1e00b817b003a 0xebc257867d0009 0x1a04359801103be) (w 0xc40e186690cae 0x161ff837508a2 0x2e33880230051 0x208c26480250101))) (q (q (w 0x2c34486c5076a 0x224002847d08fe 0x1c04108806b000e 0x4fc1ff82cb0e9a) (w 0x202002c45106ea 0x65402384c908fe 0x1df435e803101da 0x1b8c36d86dd0ca6)) (q (w 0x4fc002827d0aca 0x844228837507fe 0x572002c2a70e02 0x7dc04480bb0306) (w 0x1edc111800702b2 0x1e03a82cb00d6 0x30c09d80790dc1 0x28c06980d10132)))) (q (q (q (w 0x1e03a846f000e 0x10c05880db0041 0x1a7c362804703a6 0x7a005c37508a2) (w 0x4fc00586710ca6 0x1d5c2288375000a 0x1d34380810f000e 0x1e240634005854e)) (q (w 0xfc0b086bb09b2 0xa9c0068055025e 0x2c33880288023 0x10c2f286150022) (w 0x4fc0c281cf037e 0xa9c228837507fe 0x144c003400b897a 0x1c04002800b0eae))) (q (q (w 0x160aa87110e9a 0x6e4037837d0189 0x17d4272806b02da 0xa1414a805f0a26) (w 0x1d5c328876704fa 0x22f402b869f0d8a 0x20c06c8129019a 0x140c9848100fe)) (q (w 0x1c443a68701054e 0x43c098400582aa 0x4bc021801a8017 0xe64039813f0ef6) (w 0x1024222837507fe 0x211c01d80968023 0x209403a851308de 0x5400880178eae)))))) (q (q (q (q (q (w 0x2b405780030016 0x55400c874d0e02 0x1c44009842f0da6 0x33c04d4011801e) (w 0x19a424b80e102ae 0x46c09280ff0d3e 0x102400880d901ae 0x1cec009842f088a)) (q (w 0x3c388874d0e02 0x1ccc0aa80af015a 0x1e2401940118da6 0x4a406686490ece) (w 0x13f42788757000e 0x44153800509de 0x3c38880ad0da6 0x163998155015e))) (q (q (w 0x12003c7af0181 0x1e3c02240058212 0x6fc23e847f0cfe 0xe6403980370182) (w 0x5c006837507fe 0x2bc001800b002a 0x643a68211015a 0xb8439d8013085e)) (q (w 0x1c440aa8733000a 0x12a001c6d3001e 0x12dc1fd83bf025a 0x1acc03a851308de) (w 0x20c09287570d46 0x111400181930902 0x3405680af0da6 0xb8439d8013085e)))) (q (q (q (w 0x1c440aa8733000a 0x2940534003801e 0x109c23d8011895e 0xc9c1b783730a86) (w 0xe6422584f11036 0x5e1ff84bd013e 0x14a429788d30021 0x12f404f844b002e)) (q (w 0x1a0c003401187fe 0x3ca003c0110d6a 0x5420980e300b2 0x1c009842f0282) (w 0x50408e84690eae 0x1cec00980030b06 0x554006800505c2 0x3c05680af0032))) (q (q (w 0x1c443a687010e66 0x23a001c73300fa 0x3c400140058156 0x42c180ea8007) (w 0x1b2c0cb87570e22 0x174324864f0f12 0x6057873300fa 0xac04680050169)) (q (w 0x1e39d80058032 0x3c03e8711015a 0x30c03487568023 0x1b8439d800b024e) (w 0x1c44057818d0022 0x4399807d0da6 0x3c056800302aa 0x7d40f680668017))))) (q (q (q (q (w 0x188401c86bb0a82 0x111416e80b5020a 0x4ac39d8013011a 0x3436987110016) (w 0x2bc0e6873300fa 0xc0aa80010032 0x1d5a000c00f015a 0x160c0a08825028a)) (q (w 0x6400087110017 0x2b4057815500fa 0x63998003001e 0x13c45c81030ead) (w 0x3c05c80af0b0a 0x43998003015a 0x1b4c00487110da6 0x3ac06440098e66))) (q (q (w 0x24007858d08d2 0x664032400d8002 0x48c37087110ece 0x3ec165805301ee) (w 0x2b40078009001a 0x2d2004c0010e66 0xc8c3c7876701d2 0xb41a686d908ae)) (q (w 0x1cec3ab84fd032e 0x18c07d811d0e22 0x40048019001a 0x2b40578531051a) (w 0x3c43998003001e 0x1cec00286e08003 0x4c439d4005824e 0xc0728007021e)))) (q (q (w 0x1400780ad0002 0x7340c980d90ff6 0x3c414680e502aa 0x2bc056800f0002) (w 0x6400540018006 0x2bc07880010da6 0x554001800f015a 0x1ccc073807d0dce)) (w 0x6d0e3e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h56 h58 h62 h63 h89 h92 h105 h113 h124 h125 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305115 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z938,Z2029,Z3373⟩,⟨Z266,Z1187,Z2342,Z3653⟩,⟨Z490,(R (R Z1496 u89 89) u125 125),Z2663,(R Z3935 u62 62)⟩,⟨(R u71 Z751 71),Z1735,(R u124 (R u121 Z2974 121) 124),(R u71 Z751 71)⟩⟩,⟨⟨(R u1 Z36 1),(R Z1020 u92 92),(R Z2143 u58 58),Z3439⟩,⟨(R u7 Z340 7),Z1225,Z2415,Z3716⟩,⟨Z540,Z1552,(R u101 Z2736 101),Z3984⟩,⟨Z795,Z1813,(R u121 Z3036 121),Z795⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1097 u30 30),(R Z2220 u105 105),Z3524⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1335 u89 89) u92 92),(R u57 Z2497 57),Z3780⟩,⟨Z605,Z1591,Z2806,(R Z4064 u63 63)⟩,⟨Z875,Z1870,Z3204,Z875⟩⟩,⟨⟨Z163,(R u7 Z1139 7),(R u124 Z2259 124),Z3609⟩,⟨Z469,Z1395,Z2619,Z3830⟩,⟨Z685,(R u128 Z1647 128),(R (R u56 Z2883 56) u64 64),(R Z4131 u63 63)⟩,⟨Z902,(R u101 Z1936 101),Z3321,Z902⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z948,(R u57 Z2067 57),Z3386⟩,⟨Z285,(R u56 Z1195 56),Z2372,Z3660⟩,⟨Z503,Z1532,(R u124 Z2682 124),Z3940⟩,⟨Z765,Z1753,(R u121 Z2980 121),Z765⟩⟩,⟨⟨(R u1 Z41 1),Z1025,(R Z2166 u105 105),Z3456⟩,⟨(R u71 Z365 71),(R u57 Z1242 57),Z2439,Z3724⟩,⟨Z568,Z1556,(R u56 Z2754 56),(R Z4015 u62 62)⟩,⟨Z808,Z1819,(R u121 Z3040 121),Z808⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1103,Z2227,Z3563⟩,⟨Z446,(R Z1339 u89 89),(R Z2562 u58 58),Z3786⟩,⟨Z631,Z1597,(R Z2832 u63 63),(R Z4078 u63 63)⟩,⟨Z880,(R u101 Z1891 101),(R u128 Z3247 128),Z880⟩⟩,⟨⟨Z180,(R u7 Z1149 7),(R u124 Z2265 124),Z3615⟩,⟨Z476,Z1400,(R Z2644 u113 113),Z3854⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),(R u57 Z2921 57),(R Z4146 u63 63)⟩,⟨Z908,Z1957,Z3325,Z908⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z970,(R u57 Z2080 57),Z3424⟩,⟨Z293,(R u56 Z1200 56),Z2376,Z3666⟩,⟨Z519,Z1536,Z2689,(R Z3958 u62 62)⟩,⟨Z772,Z1761,(R u57 Z3013 57),Z772⟩⟩,⟨⟨(R u1 Z45 1),(R Z1044 u5 5),Z2188,Z3508⟩,⟨(R u71 Z369 71),(R u57 Z1250 57),Z2457,Z3756⟩,⟨Z572,Z1565,(R u56 Z2766 56),Z4021⟩,⟨(R u1 Z830 1),Z1842,(R u124 Z3086 124),(R u1 Z830 1)⟩⟩,⟨⟨Z141,Z1115,Z2234,Z3569⟩,⟨Z454,Z1363,(R Z2589 u113 113),Z3809⟩,⟨(R Z647 u69 69),Z1606,(R Z2856 u120 120),(R Z4101 u63 63)⟩,⟨Z887,(R u101 Z1901 101),(R u128 (R u124 Z3297 124) 128),Z887⟩⟩,⟨⟨Z185,(R u71 Z1167 71),Z2276,Z3619⟩,⟨Z480,Z1408,(R u56 Z2648 56),Z3870⟩,⟨(R u7 Z723 7),Z1723,(R u57 Z2925 57),(R Z4157 u63 63)⟩,⟨Z914,(R u37 (R u7 Z1974 7) 37),Z3333,Z914⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z994,(R Z2138 u58 58),Z3433⟩,⟨(R u71 (R Z333 u69 69) 71),Z1210,Z2395,Z3710⟩,⟨Z525,Z1544,(R u37 Z2714 37),(R Z3978 u62 62)⟩,⟨Z777,Z1773,(R u124 (R u121 Z3026 121) 124),Z777⟩⟩,⟨⟨(R u65 Z69 65),Z1058,Z2195,Z3514⟩,⟨(R u1 Z389 1),(R (R Z1311 u30 30) u58 58),(R u128 Z2469 128),Z3763⟩,⟨(R Z596 u92 92),Z1581,Z2788,Z4035⟩,⟨Z864,Z1866,(R u124 (R Z3102 u92 92) 124),Z864⟩⟩,⟨⟨Z159,Z1126,Z2254,Z3577⟩,⟨Z459,(R (R Z1388 u89 89) u92 92),Z2613,Z3826⟩,⟨(R Z678 u30 30),(R (R Z1630 u30 30) u64 64),(R u56 Z2875 56),(R Z4113 u63 63)⟩,⟨Z895,(R u37 Z1912 37),(R u128 (R Z3314 u120 120) 128),Z895⟩⟩,⟨⟨Z189,(R u71 Z1174 71),(R u101 Z2317 101),Z3635⟩,⟨Z484,Z1463,(R u56 Z2654 56),Z3902⟩,⟨(R u71 Z745 71),Z1728,(R (R u57 Z2929 57) u58 58),(R u71 Z745 71)⟩,⟨Z922,(R u101 (R u71 Z2000 71) 101),Z3351,Z922⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z944,(R u56 Z2030 56),Z3382⟩,⟨Z267,(R u56 Z1189 56),Z2361,Z3654⟩,⟨Z491,(R (R Z1498 u89 89) u125 125),(R u56 Z2666 56),(R Z3936 u62 62)⟩,⟨Z758,Z1749,(R u124 (R u121 Z2975 121) 124),Z758⟩⟩,⟨⟨(R u1 Z37 1),(R Z1021 u92 92),Z2161,Z3452⟩,⟨(R u7 Z341 7),(R Z1232 u120 120),Z2430,Z3718⟩,⟨Z541,Z1553,(R u101 Z2742 101),(R Z3997 u62 62)⟩,⟨Z797,Z1814,(R u121 Z3037 121),Z797⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1098 u30 30),Z2223,Z3527⟩,⟨Z440,(R (R Z1336 u89 89) u92 92),(R u57 Z2499 57),Z3782⟩,⟨Z609,Z1592,(R u56 Z2807 56),Z4066⟩,⟨Z877,(R u37 Z1876 37),(R Z3209 u125 125),Z877⟩⟩,⟨⟨Z164,(R u7 Z1143 7),(R u124 Z2261 124),Z3610⟩,⟨Z470,Z1396,Z2620,Z3832⟩,⟨Z699,(R u37 (R u1 Z1666 1) 37),(R (R u56 Z2884 56) u64 64),(R Z4138 u62 62)⟩,⟨Z904,(R u101 Z1937 101),Z3322,Z904⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z952,(R u57 Z2070 57),Z3388⟩,⟨Z287,Z1196,Z2373,Z3661⟩,⟨Z509,Z1533,Z2683,Z3942⟩,⟨Z768,Z1754,(R u121 Z2981 121),Z768⟩⟩,⟨⟨(R u1 Z42 1),Z1027,(R Z2167 u105 105),Z3488⟩,⟨(R u71 Z366 71),(R u57 Z1244 57),Z2450,Z3752⟩,⟨Z569,Z1558,(R u56 Z2757 56),(R Z4016 u63 63)⟩,⟨Z811,Z1822,(R u121 Z3041 121),Z811⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1107,Z2228,Z3564⟩,⟨Z450,Z1341,(R Z2563 u58 58),Z3789⟩,⟨Z635,Z1598,Z2843,Z4086⟩,⟨Z881,(R u101 Z1892 101),(R Z3263 u125 125),Z881⟩⟩,⟨⟨Z181,(R u71 Z1161 71),(R u124 Z2266 124),Z3616⟩,⟨Z477,Z1402,Z2645,Z3861⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1692 65) 101),(R u57 Z2922 57),(R Z4151 u62 62)⟩,⟨Z910,(R u37 (R u7 Z1962 7) 37),Z3327,Z910⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z982,Z2117,Z3425⟩,⟨(R u7 Z314 7),(R u56 Z1201 56),Z2382,Z3670⟩,⟨Z520,Z1538,(R u124 Z2693 124),(R Z3959 u63 63)⟩,⟨Z774,Z1762,(R u57 Z3014 57),Z774⟩⟩,⟨⟨(R u65 Z63 65),(R Z1049 u5 5),Z2191,Z3509⟩,⟨(R u71 Z370 71),(R u57 Z1251 57),(R Z2458 u64 64),Z3759⟩,⟨Z574,(R Z1577 u63 63),(R u56 Z2769 56),Z4024⟩,⟨(R u65 Z840 65),Z1843,(R u128 (R u124 Z3089 124) 128),(R u65 Z840 65)⟩⟩,⟨⟨Z155,Z1117,Z2236,Z3570⟩,⟨Z455,Z1364,(R Z2591 u113 113),Z3823⟩,⟨Z652,(R Z1627 u30 30),(R u56 Z2862 56),(R Z4102 u63 63)⟩,⟨Z891,(R u101 (R Z1904 u69 69) 101),(R u128 (R u124 Z3302 124) 128),Z891⟩⟩,⟨⟨Z186,(R u71 Z1169 71),(R u37 Z2278 37),Z3620⟩,⟨Z481,Z1411,Z2650,Z3875⟩,⟨(R u7 Z725 7),Z1724,(R u57 Z2926 57),(R Z4160 u62 62)⟩,⟨Z915,(R u101 (R u71 Z1988 71) 101),Z3335,Z915⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z996,(R Z2140 u58 58),Z3434⟩,⟨Z334,Z1219,(R Z2406 u63 63),Z3712⟩,⟨Z529,Z1545,(R u37 Z2716 37),(R Z3979 u63 63)⟩,⟨Z778,Z1788,(R u124 (R u121 Z3027 121) 124),Z778⟩⟩,⟨⟨(R u65 Z70 65),Z1064,(R Z2217 u105 105),Z3515⟩,⟨(R u65 Z415 65),(R Z1312 u58 58),(R u128 Z2481 128),Z3775⟩,⟨(R Z597 u92 92),Z1582,Z2797,(R Z4048 u62 62)⟩,⟨Z866,Z1867,(R (R Z3129 u62 62) u63 63),Z866⟩⟩,⟨⟨Z160,Z1127,(R u124 Z2255 124),Z3578⟩,⟨Z460,(R (R Z1389 u89 89) u92 92),Z2615,Z3827⟩,⟨Z679,(R Z1631 u64 64),(R (R u56 Z2880 56) u64 64),(R Z4128 u62 62)⟩,⟨Z897,(R u101 Z1932 101),Z3317,Z897⟩⟩,⟨⟨Z190,(R u71 Z1175 71),Z2329,Z3644⟩,⟨Z485,(R Z1470 u30 30),Z2657,Z3904⟩,⟨(R u71 Z746 71),Z1729,(R u121 Z2930 121),(R u71 Z746 71)⟩,⟨Z926,Z2011,Z3352,Z926⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z945,(R u56 Z2031 56),Z3384⟩,⟨(R Z269 u5 5),(R u56 Z1191 56),Z2362,Z3656⟩,⟨Z493,(R (R Z1499 u89 89) u125 125),(R u124 Z2675 124),(R Z3937 u63 63)⟩,⟨Z761,Z1750,(R u124 (R u121 Z2976 121) 124),Z761⟩⟩,⟨⟨(R u1 Z38 1),(R Z1022 u92 92),(R Z2164 u105 105),Z3454⟩,⟨(R u7 Z343 7),(R Z1233 u120 120),Z2435,Z3721⟩,⟨Z545,Z1554,(R (R Z2748 u113 113) u125 125),(R Z3998 u63 63)⟩,⟨Z799,Z1817,(R u121 Z3038 121),Z799⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1100 u30 30),Z2224,Z3530⟩,⟨Z443,(R (R Z1337 u89 89) u92 92),(R u57 Z2503 57),Z3783⟩,⟨Z615,Z1594,(R u56 Z2810 56),Z4069⟩,⟨Z878,(R u37 (R Z1888 u5 5) 37),(R u128 Z3245 128),Z878⟩⟩,⟨⟨Z178,(R u7 Z1146 7),(R u124 Z2263 124),Z3613⟩,⟨Z472,Z1397,(R Z2641 u113 113),Z3833⟩,⟨Z702,(R u37 (R u1 Z1672 1) 37),(R (R u56 Z2885 56) u64 64),(R Z4139 u63 63)⟩,⟨Z905,(R u101 Z1939 101),Z3323,Z905⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z958,(R u57 Z2074 57),Z3390⟩,⟨Z289,(R u56 Z1197 56),Z2374,Z3663⟩,⟨Z512,Z1534,(R u124 Z2687 124),Z3945⟩,⟨Z770,Z1758,(R u121 Z2982 121),Z770⟩⟩,⟨⟨(R u1 Z43 1),Z1030,(R Z2168 u105 105),Z3495⟩,⟨(R u71 Z367 71),(R u57 Z1245 57),Z2453,Z3753⟩,⟨Z570,Z1559,Z2760,Z4017⟩,⟨(R u1 Z821 1),Z1833,(R u128 (R u124 Z3083 124) 128),(R u1 Z821 1)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1109,Z2230,Z3566⟩,⟨Z452,Z1349,(R Z2565 u58 58),Z3801⟩,⟨Z637,Z1603,Z2850,(R Z4099 u62 62)⟩,⟨Z882,(R u101 Z1898 101),(R u128 (R u124 Z3291 124) 128),Z882⟩⟩,⟨⟨Z183,(R u71 Z1163 71),(R u124 Z2268 124),Z3617⟩,⟨Z478,Z1405,(R Z2646 u113 113),Z3866⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),(R Z4152 u63 63)⟩,⟨Z911,(R u37 (R u7 Z1971 7) 37),Z3328,Z911⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z991,Z2124,Z3427⟩,⟨(R u7 (R Z317 u5 5) 7),(R u56 Z1202 56),Z2383,Z3707⟩,⟨Z522,Z1539,(R u37 Z2710 37),Z3967⟩,⟨Z775,Z1763,(R u57 Z3015 57),Z775⟩⟩,⟨⟨(R u65 Z64 65),Z1051,Z2193,Z3510⟩,⟨Z386,Z1288,(R Z2460 u64 64),Z3760⟩,⟨Z583,(R Z1579 u63 63),Z2772,(R Z4032 u62 62)⟩,⟨(R u65 Z843 65),Z1844,(R u128 (R u124 Z3090 124) 128),(R u65 Z843 65)⟩⟩,⟨⟨Z157,Z1121,Z2238,Z3572⟩,⟨Z456,Z1365,(R Z2592 u113 113),Z3824⟩,⟨(R Z675 u30 30),(R (R Z1628 u30 30) u64 64),(R u56 Z2863 56),Z4108⟩,⟨Z892,(R u37 Z1910 37),(R u128 (R u124 Z3303 124) 128),Z892⟩⟩,⟨⟨Z187,(R u71 Z1171 71),(R u37 Z2290 37),Z3632⟩,⟨Z482,Z1447,Z2651,Z3881⟩,⟨(R u71 Z736 71),Z1726,(R u57 Z2927 57),(R Z4161 u63 63)⟩,⟨Z916,(R u101 (R u71 Z1997 71) 101),Z3337,Z916⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1017 u92 92),(R Z2141 u58 58),Z3436⟩,⟨(R u7 Z335 7),Z1220,(R Z2408 u63 63),Z3713⟩,⟨Z531,Z1546,Z2722,Z3981⟩,⟨Z785,Z1791,(R u124 (R u121 Z3028 121) 124),Z785⟩⟩,⟨⟨(R u65 Z71 65),Z1067,(R Z2218 u105 105),Z3519⟩,⟨(R u65 Z418 65),(R (R Z1313 u30 30) u58 58),(R u57 Z2490 57),Z3776⟩,⟨(R Z598 u92 92),Z1583,Z2798,(R Z4049 u63 63)⟩,⟨Z869,Z1868,(R u128 Z3199 128),Z869⟩⟩,⟨⟨Z161,Z1128,(R u124 Z2257 124),Z3579⟩,⟨Z462,(R (R Z1390 u89 89) u92 92),Z2616,Z3828⟩,⟨Z682,(R (R Z1632 u30 30) u64 64),(R (R u56 Z2881 56) u64 64),(R Z4129 u62 62)⟩,⟨Z899,(R u101 Z1933 101),Z3318,Z899⟩⟩,⟨⟨Z261,Z1182,Z2330,Z3645⟩,⟨Z486,(R Z1494 u89 89),(R u56 Z2659 56),Z3910⟩,⟨(R u71 Z748 71),Z1732,(R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u125 125),(R u71 Z748 71)⟩,⟨Z932,(R u56 Z2025 56),Z3353,Z932⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z947,(R Z2061 u120 120),Z3385⟩,⟨(R Z270 u5 5),Z1193,Z2368,Z3658⟩,⟨Z499,Z1528,(R u124 Z2681 124),(R Z3938 u63 63)⟩,⟨Z764,Z1752,(R u121 Z2979 121),Z764⟩⟩,⟨⟨(R u1 Z39 1),Z1023,(R Z2165 u105 105),Z3455⟩,⟨(R u71 Z364 71),(R u57 Z1239 57),Z2437,Z3722⟩,⟨Z546,Z1555,Z2753,Z4004⟩,⟨Z801,Z1818,(R u121 Z3039 121),Z801⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1102 u30 30),Z2225,Z3531⟩,⟨Z444,(R (R Z1338 u89 89) u92 92),Z2560,Z3784⟩,⟨Z628,Z1595,(R u56 Z2813 56),(R Z4077 u62 62)⟩,⟨Z879,(R u101 Z1890 101),(R u128 Z3246 128),Z879⟩⟩,⟨⟨Z179,(R u7 Z1148 7),Z2264,Z3614⟩,⟨Z473,Z1399,(R Z2642 u113 113),Z3853⟩,⟨Z704,(R u37 (R u1 Z1677 1) 37),(R u57 Z2920 57),(R Z4145 u62 62)⟩,⟨Z906,(R u101 Z1940 101),Z3324,Z906⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z969,(R u57 Z2076 57),Z3412⟩,⟨Z290,Z1199,Z2375,Z3665⟩,⟨Z515,Z1535,(R u124 Z2688 124),Z3951⟩,⟨Z771,Z1760,Z2999,Z771⟩⟩,⟨⟨(R u1 Z44 1),Z1032,Z2170,Z3501⟩,⟨(R u71 Z368 71),(R u57 Z1248 57),(R Z2456 u64 64),Z3754⟩,⟨Z571,Z1564,(R u56 Z2765 56),Z4019⟩,⟨(R u1 Z823 1),Z1839,(R u128 (R u124 Z3084 124) 128),(R u1 Z823 1)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1112,Z2232,Z3568⟩,⟨Z453,Z1359,(R Z2567 u58 58),Z3806⟩,⟨Z644,Z1604,(R Z2855 u120 120),(R Z4100 u62 62)⟩,⟨Z884,(R u101 Z1899 101),(R u128 (R u124 Z3296 124) 128),Z884⟩⟩,⟨⟨Z184,(R u71 Z1165 71),(R u124 Z2269 124),Z3618⟩,⟨Z479,Z1406,Z2647,Z3868⟩,⟨(R u7 Z722 7),Z1712,(R u57 Z2924 57),(R Z4156 u62 62)⟩,⟨Z912,(R u37 (R u7 Z1973 7) 37),Z3331,Z912⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z992,Z2135,Z3432⟩,⟨(R u71 Z320 71),Z1209,Z2389,Z3708⟩,⟨Z523,Z1543,(R u37 Z2712 37),Z3970⟩,⟨Z776,Z1765,(R (R Z3024 u60 60) u63 63),Z776⟩⟩,⟨⟨(R u65 Z65 65),Z1054,Z2194,Z3512⟩,⟨Z387,(R (R Z1310 u30 30) u58 58),(R Z2461 u64 64),Z3762⟩,⟨(R Z595 u92 92),Z1580,Z2786,(R Z4033 u63 63)⟩,⟨(R (R Z859 u89 89) u113 113),Z1865,(R u128 (R u124 Z3095 124) 128),(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z158,Z1123,(R u124 Z2252 124),Z3574⟩,⟨Z457,Z1366,Z2594,Z3825⟩,⟨(R Z676 u30 30),(R (R Z1629 u30 30) u64 64),(R u56 Z2869 56),(R Z4112 u62 62)⟩,⟨Z894,(R u37 Z1911 37),(R u128 (R u124 Z3309 124) 128),Z894⟩⟩,⟨⟨Z188,(R u71 Z1172 71),(R u37 Z2291 37),Z3633⟩,⟨Z483,Z1461,(R u56 Z2653 56),Z3898⟩,⟨(R u71 Z739 71),Z1727,(R u57 Z2928 57),(R (R Z4167 u62 62) u63 63)⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z3339,Z917⟩⟩⟩,⟨⟨⟨Z35,(R Z1018 u92 92),(R Z2142 u58 58),Z3437⟩,⟨(R u7 Z339 7),Z1222,Z2414,Z3715⟩,⟨Z535,Z1548,(R u101 Z2729 101),Z3982⟩,⟨Z788,Z1799,(R u124 (R u121 Z3029 121) 124),Z788⟩⟩,⟨⟨Z87,Z1076,(R Z2219 u105 105),Z3521⟩,⟨(R u65 Z424 65),(R (R Z1314 u30 30) u58 58),(R u57 Z2493 57),Z3778⟩,⟨Z599,Z1590,Z2799,(R Z4063 u62 62)⟩,⟨Z873,Z1869,(R u128 Z3200 128),Z873⟩⟩,⟨⟨Z162,(R u7 Z1137 7),Z2258,Z3589⟩,⟨Z467,(R (R Z1391 u89 89) u92 92),Z2618,Z3829⟩,⟨Z684,(R u128 Z1641 128),(R u56 Z2882 56),(R Z4130 u63 63)⟩,⟨Z901,(R u101 Z1934 101),Z3319,Z901⟩⟩,⟨⟨Z264,Z1184,Z2340,Z3652⟩,⟨Z488,(R (R Z1495 u89 89) u125 125),(R u56 Z2660 56),Z3922⟩,⟨(R u71 Z749 71),Z1734,(R u124 (R u121 Z2973 121) 124),(R u71 Z749 71)⟩,⟨Z935,(R u56 Z2028 56),Z3372,Z935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
