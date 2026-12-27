import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2214093 : Store4 := (node (node (node (node (node (lf 286739) (lf 11437260579116744491030) (lf 3440955) (lf 14228111444)) (node (lf 10134659219) (lf 8412670170696942895236) (lf 3473791) (lf 10134659219)) (node (lf 2080595991) (lf 69825498701855) (lf 10469629980) (lf 2080595991)) (node (lf 127005875298467) (lf 7986667575) (lf 524346) (lf 127005875298467))) (node (node (lf 11074183301) (lf 35738222026781) (lf 3195211) (lf 11074183301)) (node (lf 99516071190675) (lf 5436448837) (lf 1105978) (lf 99516071190675)) (node (lf 53330676293657) (lf 15369535652) (lf 11274936360) (lf 53330676293657)) (node (lf 10994736874783114616866) (lf 3514795) (lf 647232) (lf 10994736874783114616866))) (node (node (lf 40134926082057) (lf 34638576148527) (lf 3211615) (lf 40134926082057)) (node (lf 47832447000599) (lf 101553901283135817486237712) (lf 15436144742) (lf 47832447000599)) (node (lf 29139809902627) (lf 6778593321) (lf 117659287601196) (lf 29139809902627)) (node (lf 16040583343) (lf 3375385) (lf 1597536) (lf 16040583343))) (node (node (lf 1695903) (lf 565315) (lf 3285391) (lf 1695903)) (node (lf 720660063086346376) (lf 14430036119) (lf 116558433779736) (lf 720660063086346376)) (node (lf 125906229469349) (lf 7584210993) (lf 126455917625396) (lf 125906229469349)) (node (lf 3959873587) (lf 3309867) (lf 14227767375) (lf 3959873587)))) (node (node (node (lf 1597573) (lf 11437512784544503480342) (lf 3408193) (lf 14362214486)) (node (lf 29138736029715) (lf 98531217821735768159698950) (lf 10201653272) (lf 29138736029715)) (node (lf 10671579287) (lf 1585320401457348688) (lf 125354795368476) (lf 10671579287)) (node (lf 26940786663461) (lf 1720444884563509310) (lf 647226) (lf 26940786663461))) (node (node (lf 1105927) (lf 35738221977645) (lf 3211601) (lf 1105927)) (node (lf 99516339658901) (lf 13758931085) (lf 1105987) (lf 99516339658901)) (node (lf 88521290514584) (lf 15973802150) (lf 11275075624) (lf 88521290514584)) (node (lf 95119165653132) (lf 3162383) (lf 786496) (lf 95119165653132))) (node (node (lf 7379382255801213173892) (lf 69823216705567) (lf 3342687) (lf 7379382255801213173892)) (node (lf 84023517546408279781031942) (lf 6107619411) (lf 85772107743256) (lf 84023517546408279781031942)) (node (lf 55528894308389) (lf 13355938164705535475754) (lf 11543756844) (lf 55528894308389)) (node (lf 35737416605737) (lf 3522841) (lf 15436636262) (lf 35737416605737))) (node (node (lf 5435957261) (lf 1614019) (lf 3482023) (lf 5435957261)) (node (lf 10404368998033204142098) (lf 1745097) (lf 126454038577176) (lf 10404368998033204142098)) (node (lf 125905692565637) (lf 13577312605488510795824) (lf 12214337590) (lf 125905692565637)) (node (lf 33538661834789) (lf 3375413) (lf 786511) (lf 33538661834789)))) (node (node (node (lf 1597587) (lf 104465886920854) (lf 3522881) (lf 917600)) (node (lf 29139004497941) (lf 44535120453701) (lf 11275395112) (lf 29139004497941)) (node (lf 35736342749209) (lf 7181475939) (lf 94569274638376) (lf 35736342749209)) (node (lf 96768366002340) (lf 3227907) (lf 786490) (lf 96768366002340))) (node (node (lf 581639) (lf 35738356244535) (lf 3424597) (lf 581639)) (node (lf 117110136348821) (lf 909391) (lf 14227767303) (lf 117110136348821)) (node (lf 2617548835) (lf 7584145509) (lf 11275321384) (lf 2617548835)) (node (lf 7449485359) (lf 3293455) (lf 1032256) (lf 7449485359))) (node (node (lf 112711552966797) (lf 35738356162593) (lf 3490145) (lf 112711552966797)) (node (lf 7895918115861830975622) (lf 1531274456545771540) (lf 100065759117336) (lf 7895918115861830975622)) (node (lf 125905424130211) (lf 69826572574827) (lf 12080144436) (lf 125905424130211)) (node (lf 62126769446929) (lf 3326235) (lf 13893173320) (lf 62126769446929))) (node (node (lf 5436219409) (lf 55531042054213) (lf 3449251) (lf 5436219409)) (node (lf 51129505521691) (lf 6376087579) (lf 94568469331996) (lf 51129505521691)) (node (lf 30239321546787) (lf 811091) (lf 12214460470) (lf 30239321546787)) (node (lf 1387137825643986964) (lf 3522869) (lf 917583) (lf 1387137825643986964)))) (node (node (node (lf 2483101701) (lf 11584825526706189451290) (lf 3227975) (lf 15301853284)) (node (lf 46732801155093) (lf 630851) (lf 12080701492) (lf 46732801155093)) (node (lf 53328528777233) (lf 6778560549) (lf 11274813480) (lf 53328528777233)) (node (lf 32438747504683) (lf 3326211) (lf 1032250) (lf 32438747504683))) (node (node (lf 1630343) (lf 35738356211743) (lf 3408215) (lf 1630343)) (node (lf 1237015) (lf 62128917192781) (lf 786439) (lf 1237015)) (node (lf 87650737709102135901454371) (lf 7584145449) (lf 11543248940) (lf 87650737709102135901454371)) (node (lf 11879702695) (lf 3211543) (lf 14228676692) (lf 11879702695))) (node (node (lf 9961593105864873607174) (lf 11806208975238779502624) (lf 3391851) (lf 9961593105864873607174)) (node (lf 1261025489527685128) (lf 14295802005) (lf 13087473688) (lf 1261025489527685128)) (node (lf 99517413531813) (lf 69826438324271) (lf 116560312827956) (lf 99517413531813)) (node (lf 3691421747) (lf 3260711) (lf 125357748158536) (lf 3691421747))) (node (node (lf 1204243) (lf 125907840344261) (lf 3359103) (lf 1204243)) (node (lf 87971467575436) (lf 53332555767837) (lf 10469507100) (lf 87971467575436)) (node (lf 88859811084653856798556166) (lf 8523800663) (lf 12214599734) (lf 88859811084653856798556166)) (node (lf 1482916) (lf 3506487) (lf 14227865684) (lf 1482916))))) (node (node (node (node (lf 9518817198302440767492) (lf 11437512784544503578662) (lf 3522875) (lf 14362083414)) (node (lf 10403094675) (lf 1630279) (lf 3506559) (lf 10403094675)) (node (lf 6375596055) (lf 105784551419033653416149022) (lf 116558702215196) (lf 6375596055)) (node (lf 6715398561535624495238) (lf 69826975096895) (lf 548922) (lf 6715398561535624495238))) (node (node (lf 13221666949) (lf 33539064504365) (lf 3244363) (lf 13221666949)) (node (lf 99516339626131) (lf 6241787981) (lf 524295) (lf 99516339626131)) (node (lf 53330676293649) (lf 15369535652) (lf 13892911144) (lf 53330676293649)) (node (lf 11678343330) (lf 3547567) (lf 1695808) (lf 11678343330))) (node (node (lf 79791760605864921497911300) (lf 34638576148511) (lf 3244383) (lf 79791760605864921497911300)) (node (lf 47832446984211) (lf 5839167571) (lf 917511) (lf 47832446984211)) (node (lf 55528894275619) (lf 7583899689) (lf 11543511084) (lf 55528894275619)) (node (lf 1450033) (lf 3408153) (lf 15301640259) (lf 1450033))) (node (node (lf 1695919) (lf 581699) (lf 3309935) (lf 1695919)) (node (lf 1269787) (lf 1761493) (lf 117657945423896) (lf 1269787)) (node (lf 125905424130181) (lf 62129856716849) (lf 12080513076) (lf 125905424130181)) (node (lf 3959840803) (lf 3326251) (lf 14228774996) (lf 3959840803)))) (node (node (node (lf 1204359) (lf 12752183462) (lf 3440961) (lf 14362329174)) (node (lf 46730922074131) (lf 127008023060679) (lf 10469212167) (lf 46730922074131)) (node (lf 12819095707) (lf 1585320401457348640) (lf 126454307012636) (lf 12819095707)) (node (lf 10920688686960707141640) (lf 1720444884026638398) (lf 1695802) (lf 10920688686960707141640))) (node (node (lf 73735) (lf 35738221977629) (lf 3342673) (lf 73735)) (node (lf 99516071190661) (lf 663631) (lf 1597575) (lf 99516071190661)) (node (lf 88521290514576) (lf 15503769766) (lf 125355600674856) (lf 88521290514576)) (node (lf 96768634421388) (lf 3211535) (lf 15301640256) (lf 96768634421388))) (node (node (lf 1155085) (lf 69823216672815) (lf 3375457) (lf 1155085)) (node (lf 100615582834835) (lf 1744981) (lf 92369177608216) (lf 100615582834835)) (node (lf 55528894341157) (lf 62129722712109) (lf 100067638165556) (lf 55528894341157)) (node (lf 62126769446957) (lf 3195163) (lf 1597552) (lf 62126769446957))) (node (node (lf 2214731785) (lf 1630403) (lf 3391859) (lf 2214731785)) (node (lf 87421711769747) (lf 1745049) (lf 10201464856) (lf 87421711769747)) (node (lf 125906229436549) (lf 974947) (lf 12214362166) (lf 125906229436549)) (node (lf 11363464594523139899412) (lf 3391797) (lf 1695840) (lf 11363464594523139899412)))) (node (node (node (lf 1597603) (lf 11584834534455804051498) (lf 3547567) (lf 1032288)) (node (lf 46731190542357) (lf 44535120437257) (lf 11543085063) (lf 46731190542357)) (node (lf 53330676293663) (lf 6778806307) (lf 98967321215016) (lf 53330676293663)) (node (lf 92919873962120) (lf 3252619) (lf 15301640250) (lf 92919873962120))) (node (node (lf 1122439) (lf 35738356244511) (lf 3490133) (lf 1122439)) (node (lf 117110136283269) (lf 1695943) (lf 14228185172) (lf 117110136283269)) (node (lf 2885984291) (lf 6913040457) (lf 98967589650476) (lf 2885984291)) (node (lf 7449468971) (lf 3326223) (lf 13422362691) (lf 7449468971))) (node (node (lf 253969) (lf 11806208975238779502624) (lf 3514795) (lf 253969)) (node (lf 1253401) (lf 1531270608053633044) (lf 10201022488) (lf 1253401)) (node (lf 99517413499043) (lf 69826572574823) (lf 13087703092) (lf 99517413499043)) (node (lf 91882494582086001678942224) (lf 3391773) (lf 116561655005256) (lf 91882494582086001678942224))) (node (node (lf 82209907429036952849055752) (lf 46734143692805) (lf 3187075) (lf 82209907429036952849055752)) (node (lf 51129237069845) (lf 53332555817045) (lf 98966515908636) (lf 51129237069845)) (node (lf 30239724216359) (lf 679987) (lf 13893025846) (lf 30239724216359)) (node (lf 11363464594523139899412) (lf 3359031) (lf 1695856) (lf 11363464594523139899412)))) (node (node (node (lf 4630585349) (lf 11584834533905444192282) (lf 3342663) (lf 15435956326)) (node (lf 46732801187861) (lf 12175328519692063703106) (lf 12214255623) (lf 46732801187861)) (node (lf 53330676293661) (lf 1876164) (lf 11274838056) (lf 53330676293661)) (node (lf 32438613270563) (lf 3350935) (lf 548928) (lf 32438613270563))) (node (node (lf 22541666164741) (lf 69823350956087) (lf 3424599) (lf 22541666164741)) (node (lf 30238247673875) (lf 62128917192777) (lf 1106016) (lf 30238247673875)) (node (lf 11208532131) (lf 6912811049) (lf 13087637548) (lf 11208532131)) (node (lf 12819243183) (lf 3227927) (lf 14362001475) (lf 12819243183))) (node (node (lf 1302673) (lf 1441187619047604256) (lf 3178861) (lf 1302673)) (node (lf 1261025489527668744) (lf 12618104422856248672326) (lf 109961363914776) (lf 1261025489527668744)) (node (lf 95119098552453) (lf 69826438291503) (lf 117659824472116) (lf 95119098552453)) (node (lf 3959857203) (lf 3309863) (lf 126457259802696) (lf 3959857203))) (node (node (lf 1543675923) (lf 125908377247941) (lf 3383707) (lf 1543675923)) (node (lf 86321998758028) (lf 53332555702301) (lf 10469531676) (lf 86321998758028)) (node (lf 100616656707747) (lf 8523800631) (lf 126456051843126) (lf 100616656707747)) (node (lf 1482900) (lf 3522871) (lf 125358553464916) (lf 1482900))))) (node (node (node (node (lf 1106053) (lf 11437512784544503578646) (lf 3350935) (lf 125358687682646)) (node (lf 84672462880915) (lf 56630687899719) (lf 3539327) (lf 84672462880915)) (node (lf 10805829787) (lf 105785658223678075989245982) (lf 117658213859356) (lf 10805829787)) (node (lf 8486322024707295297670) (lf 1720444884563640414) (lf 1597498) (lf 8486322024707295297670))) (node (node (lf 13221798021) (lf 33539064504349) (lf 3342667) (lf 13221798021)) (node (lf 117110136283283) (lf 5436448781) (lf 1105984) (lf 117110136283283)) (node (lf 88521357631641) (lf 108203214782563297027211302) (lf 116559507521576) (lf 88521357631641)) (node (lf 1417261) (lf 3383707) (lf 14227767360) (lf 1417261))) (node (node (lf 92919001325701) (lf 69823216705591) (lf 3293535) (lf 92919001325701)) (node (lf 84022336846697872777953286) (lf 6107603027) (lf 1106032) (lf 84022336846697872777953286)) (node (lf 29140078370853) (lf 7449960491) (lf 126455380754476) (lf 29140078370853)) (node (lf 35737416622121) (lf 3424537) (lf 15302418532) (lf 35737416622121))) (node (node (lf 927837191354318982) (lf 680003) (lf 3375473) (lf 927837191354318982)) (node (lf 32437673631771) (lf 1761481) (lf 10201333784) (lf 32437673631771)) (node (lf 99517413499013) (lf 62129722499121) (lf 12080627764) (lf 99517413499013)) (node (lf 3959840787) (lf 3178801) (lf 14362001487) (lf 3959840787)))) (node (node (node (lf 1335431) (lf 12752183446) (lf 3473729) (lf 15301640288)) (node (lf 46732801122323) (lf 7896134315035445444742) (lf 10470088732) (lf 46732801122323)) (node (lf 12819095703) (lf 1585320401457250336) (lf 10469900316) (lf 12819095703)) (node (lf 92919941079177) (lf 3187075) (lf 14227767354) (lf 92919941079177))) (node (node (lf 188423) (lf 35738221912093) (lf 3375445) (lf 188423)) (node (lf 117110136316053) (lf 647239) (lf 13422878792) (lf 117110136316053)) (node (lf 88521290481808) (lf 130857387475110) (lf 126455112319016) (lf 88521290481808)) (node (lf 3288719403) (lf 3244303) (lf 15435874368) (lf 3288719403))) (node (node (lf 24740957921293) (lf 69823216672799) (lf 3408225) (lf 24740957921293)) (node (lf 118209782161559) (lf 51132995510293) (lf 94568200896536) (lf 118209782161559)) (node (lf 55528894275589) (lf 13429720636300764741676) (lf 12080070708) (lf 55528894275589)) (node (lf 35737416572945) (lf 3244315) (lf 1597566) (lf 35737416572945))) (node (node (lf 3288473609) (lf 1613893) (lf 3424627) (lf 3288473609)) (node (lf 10604470418) (lf 1646745) (lf 10201579544) (lf 10604470418)) (node (lf 8412490009117514285188) (lf 974931) (lf 13087719478) (lf 8412490009117514285188)) (node (lf 1387141674136125476) (lf 3424565) (lf 15435874383) (lf 1387141674136125476)))) (node (node (node (lf 873787397950718084) (lf 11584834534455804051482) (lf 3178821) (lf 126459138850916)) (node (lf 29138736029701) (lf 12101424440460528091144) (lf 11543830572) (lf 29138736029701)) (node (lf 35736342732825) (lf 7181459491) (lf 100066832859176) (lf 35736342732825)) (node (lf 96768365985928) (lf 3260675) (lf 15435874362) (lf 96768365985928))) (node (node (lf 1237127) (lf 69823350956091) (lf 3539285) (lf 1237127)) (node (lf 7822122132367603810436) (lf 1958095) (lf 14362001415) (lf 7822122132367603810436)) (node (lf 2886000675) (lf 6913040425) (lf 100067101294636) (lf 2886000675)) (node (lf 7449468967) (lf 3457297) (lf 13423370312) (lf 7449468967))) (node (node (lf 385041) (lf 1441187619047702576) (lf 3539297) (lf 385041)) (node (lf 1261025489527685140) (lf 12544200348022960848916) (lf 10201071640) (lf 1261025489527685140)) (node (lf 125905692565667) (lf 69826572574767) (lf 109963242962996) (lf 125905692565667)) (node (lf 97318524526761) (lf 3522845) (lf 117661166649416) (lf 97318524526761))) (node (node (lf 11879456905) (lf 55531042086981) (lf 3219847) (lf 11879456905)) (node (lf 85837127663781805736230924) (lf 53332555816989) (lf 100066027552796) (lf 85837127663781805736230924)) (node (lf 56628540153895) (lf 1666396739890462770) (lf 116560447045686) (lf 56628540153895)) (node (lf 1387141674136010772) (lf 3408183) (lf 1695870) (lf 1387141674136010772)))) (node (node (node (lf 4630618117) (lf 35738222026805) (lf 3424585) (lf 15436071014)) (node (lf 46732801122309) (lf 13826097346) (lf 12214919222) (lf 46732801122309)) (node (lf 35736342700049) (lf 1876132) (lf 13087604776) (lf 35736342700049)) (node (lf 58827831877675) (lf 3416479) (lf 1597504) (lf 58827831877675))) (node (node (lf 22541666230281) (lf 69823350956079) (lf 3490135) (lf 22541666230281)) (node (lf 30238650343447) (lf 53331750363153) (lf 15301927012) (lf 30238650343447)) (node (lf 1351717) (lf 7584129097) (lf 109962706092076) (lf 1351717)) (node (lf 12819226791) (lf 3277079) (lf 14362894422) (lf 12819226791))) (node (node (lf 1433745) (lf 1441187618913386528) (lf 3211631) (lf 1433745)) (node (lf 10268893333) (lf 12618104422856248672278) (lf 10201194520) (lf 10268893333)) (node (lf 125905692598437) (lf 110620845065368920025317422) (lf 12080382004) (lf 125905692598437)) (node (lf 3557187619) (lf 3424553) (lf 13422690376) (lf 3557187619))) (node (node (lf 1812111379) (lf 125908377182341) (lf 3408255) (lf 1812111379)) (node (lf 87971467526284) (lf 69825498701915) (lf 13087506460) (lf 87971467526284)) (node (lf 100617059377319) (lf 7986798679) (lf 12214730806) (lf 100617059377319)) (node (lf 12148048020) (lf 3359035) (lf 126458065109076) (lf 12148048020))))) (node (node (node (node (lf 1335429) (lf 11437512780695877238806) (lf 3375425) (lf 126458199326806)) (node (lf 1220629) (lf 98531217785703672605851654) (lf 10200743943) (lf 1220629)) (node (lf 12819112095) (lf 53332690051105) (lf 10469769244) (lf 12819112095)) (node (lf 1384489) (lf 1720444884563640382) (lf 13422362682) (lf 1384489))) (node (node (lf 7231862348606289805445) (lf 33539064438813) (lf 3178833) (lf 7231862348606289805445)) (node (lf 86321931657349) (lf 6241755205) (lf 1597447) (lf 86321931657349)) (node (lf 88521223381137) (lf 15973802182) (lf 117659019165736) (lf 88521223381137)) (node (lf 96768634470540) (lf 3227913) (lf 14362001472) (lf 96768634470540))) (node (node (lf 92919001391241) (lf 69823216705583) (lf 3318163) (lf 92919001391241)) (node (lf 84023517438318590189256710) (lf 5704933395) (lf 1106046) (lf 84023517438318590189256710)) (node (lf 29139809902597) (lf 7181459499) (lf 11543642156) (lf 29139809902597)) (node (lf 62126769446959) (lf 3490073) (lf 15435874371) (lf 62126769446959))) (node (node (lf 1187857) (lf 811075) (lf 3457393) (lf 1187857)) (node (lf 50031738724379) (lf 1761433) (lf 125354526933016) (lf 50031738724379)) (node (lf 125906229502117) (lf 7583965233) (lf 12214288438) (lf 125906229502117)) (node (lf 1482805) (lf 3309873) (lf 14362992726) (lf 1482805)))) (node (node (node (lf 1335443) (lf 12282282134) (lf 3506497) (lf 15435874400)) (node (lf 15944596496389) (lf 1646665) (lf 11274616839) (lf 15944596496389)) (node (lf 1318945) (lf 1585320401323032608) (lf 10470015004) (lf 1318945)) (node (lf 792726454291169416) (lf 3195139) (lf 14362001466) (lf 792726454291169416))) (node (node (lf 319495) (lf 1564735) (lf 3391829) (lf 319495)) (node (lf 99516339626117) (lf 778319) (lf 1695879) (lf 99516339626117)) (node (lf 88521156264080) (lf 130857387475110) (lf 11275206696) (lf 88521156264080)) (node (lf 3288719399) (lf 3260687) (lf 917568) (lf 3288719399))) (node (node (lf 95118293049477) (lf 12819218590) (lf 3440993) (lf 95118293049477)) (node (lf 118209782145171) (lf 1531274456545771588) (lf 98966247473176) (lf 118209782145171)) (node (lf 99517145063587) (lf 1957999) (lf 12080119860) (lf 99517145063587)) (node (lf 62126769446953) (lf 3277083) (lf 13422420040) (lf 62126769446953))) (node (node (lf 5435957257) (lf 46734412161093) (lf 3252619) (lf 5435957257)) (node (lf 1286173) (lf 117661972889752) (lf 92369446043676) (lf 1286173)) (node (lf 1368103) (lf 974899) (lf 109963377180726) (lf 1368103)) (node (lf 1387141674136125460) (lf 3506485) (lf 15436734566) (lf 1387141674136125460)))) (node (node (node (lf 1089541) (lf 11584834534455803985946) (lf 3342661) (lf 15301738596)) (node (lf 46730922074117) (lf 13490512069) (lf 12080021511) (lf 46730922074117)) (node (lf 53328528777241) (lf 55531981545509) (lf 11274764328) (lf 53328528777241)) (node (lf 1400875) (lf 3293443) (lf 917562) (lf 1400875))) (node (node (lf 1368199) (lf 35738356211759) (lf 3359063) (lf 1368199)) (node (lf 7822230218758660702340) (lf 53331750395977) (lf 14362402902) (lf 7822230218758660702340)) (node (lf 6644129827) (lf 7584145481) (lf 11543199788) (lf 6644129827)) (node (lf 11879702699) (lf 3490065) (lf 14227767363) (lf 11879702699))) (node (node (lf 385055) (lf 1441187619047702560) (lf 3457383) (lf 385055)) (node (lf 1261021641035644936) (lf 1531274456545656852) (lf 10201096216) (lf 1261021641035644936)) (node (lf 125906229436579) (lf 69826438324327) (lf 12080242740) (lf 125906229436579)) (node (lf 97318457376912) (lf 3391779) (lf 13422559304) (lf 97318457376912))) (node (node (lf 11879587985) (lf 97926681079912863791333380) (lf 3416479) (lf 11879587985)) (node (lf 87971467575444) (lf 53332555767885) (lf 10469457948) (lf 87971467575444)) (node (lf 30239724199971) (lf 8523800679) (lf 117659958689846) (lf 30239724199971)) (node (lf 12148048020) (lf 3424567) (lf 117661971955796) (lf 12148048020)))) (node (node (node (lf 11074117765) (lf 35738222026797) (lf 3162443) (lf 1032304)) (node (lf 86321931657363) (lf 1679437) (lf 475143) (lf 86321931657363)) (node (lf 53328528744465) (lf 15369535652) (lf 109962437656616) (lf 53328528744465)) (node (lf 58827831861283) (lf 3449251) (lf 13422362688) (lf 58827831861283))) (node (node (lf 40133852274697) (lf 69823350956063) (lf 3539287) (lf 40133852274697)) (node (lf 47830836387863) (lf 62128917192721) (lf 15435874311) (lf 47830836387863)) (node (lf 24741763391523) (lf 7584129065) (lf 116559775957036) (lf 24741763391523)) (node (lf 16040452263) (lf 3326231) (lf 786499) (lf 16040452263))) (node (node (lf 1695889) (lf 1597507) (lf 3260783) (lf 1695889)) (node (lf 10805780631) (lf 12618104422856248573974) (lf 13892780056) (lf 10805780631)) (node (lf 99517145063557) (lf 16040706222) (lf 125356405981236) (lf 99517145063557)) (node (lf 3557187603) (lf 3260715) (lf 13422805064) (lf 3557187603))) (node (node (lf 1812127763) (lf 8412670172896167502018) (lf 3441023) (lf 1812127763)) (node (lf 2214846491) (lf 69825498701911) (lf 109961632350236) (lf 2214846491)) (node (lf 127005875314855) (lf 7986798647) (lf 12214845494) (lf 127005875314855)) (node (lf 1499191) (lf 3391803) (lf 14227996756) (lf 1499191))))))
set_option maxRecDepth 524288 in
private def p2214093 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbe017817885830aac160427784c209da181c2b106b90a261578304850f0abc18140438056010a018c031051103260188286818f00b40644049805a031a019c0330091060e01b8182830b00dc0c2427f84d209fa140c26905010d7e15a835e851b09ac146445d85160c9a210c2c301820b72209c3bd075f0ebc02c406d818e000c03683b8871f0e3c00140f7810e03da201c41308050ff610a83e907c711ec1fe41bb80ee06ea041c0f9010603f210cc0e904310f360468632872303a4001839107990a6e14d835d084211d422e439b83420a6c1cd83e287e70fcc0f746d389960524273429186120a4416d432f869e0cba368c16f04050ebe23083ae8d9316442cc82ff0b1d1b0e16182d08d830ad4159832c8d670db416843a788de0e9a21dc0c1022e0b741cfc30b073e10ea1bfc61d06fe15fa34fc60b070215fa326c1ef0c9a0b42212c42505351a5e06d864f03dd1a460ed821d03dd19ce06686008cc7083c10681bd0d211956227830e84a708c40f082530c720f92323c0bd017618ca312c1f107e70dcc16843e581820e0410243c987ca01621e2c47107890e8e1d183c887570eac02c43a587e60e942038256886717d42e680cd0c02195414e40b1816207ea211c1210c250336066842303f106a602881a88847033421184330a62173426381fb0146198c30c833f0c3d108e312842305ca177a312c0cd03f6182c28784230bbe0b2c010862505da02d2312c0cd014213b42d88115010e0b0c2d88599044210cc298861f0c26073c17c864704b910ce2d884230bbe03342e68599098e07ec34f80870a1e0b9411081f90c3e184c30581590c4a0be408d82c30a92020416881cb0d8210d431782588847108c30c80cd0c3e07e40b083430a610f7623883dc88470cf430f43eb85760c3a0d3c221034d0e76211829a834f045412b419785f219cc15440ed864e1acc19540cd8b3217342fa829d0aca03b40ed85b10c3e184c06685df07d60e7420484330d2e07bc1f483a507fa065c3608254832f070c0e585490d82084c12b81970236069c028850e8d8308bc118820d0afd1a5e04c82ed09d90fae2d885990b9a17d414e856501da076c1f583ff025207bc09e86c1010e026c2a486c30a1d10ce05c85650b6203342ef861307860bb427680990743048406a40cd8c3e16642b280ed019a0cf430c42a984e20b5a076c21d0b61033632585650b32076c0f683eb073a1024364850f019a021c2d885cd0bea0a740768531063a0c6c0ae82a90a9203f430f810f03960972076c5cd0bea0a7418d82a901fa043c12e81cf0c3d03362e685f50d92143c2b2859903b6192c0f683eb073a102414e85b10c3e033429881cf04aa1a5c18d822f0462043c154857f01fa03e404180ed0419033630f85b10c2615942cc81db0c9607b41f783a108660fac1ce8409063619b413685490396095434b82d3045e08c409082c30afe13b4066860a8d9f08bc10546c98d9216c2366c1170d951b262b2859903b6192c0f683eb073a1024364861f039e072c298866d0a911b2e02080da8d93097408d8612819b033410640cf819e083a363c09905a51b1613c831a8d87014407d81a901c6065c10c46c1827a052c18e86188d7f087c12a410980a206aa076c10901d90f1e22983c68c6b18d41e246bd8446076c32446bb82c60c720bac37f02ea080a103c02d005e081a31dc1d9045218ea35cc09903e910de23d84368d6f058c0c946b580ee0192359c1bf06bd11e611d8254883f11e423d83e8871b0e3420f829a825f0d4c17f838a8253076c10e81ec80db11d41c7405b8252016c097406b80da01ac12d46b185860b72357c36f071110c623884308d5b0dec12282048d57108414d46a9880e0e941fe82148d4f08ec2cc439b87361092352c2ff07111a8e05481fa8d43028c0fd469f83f607e405186248d3b08a410e85368d37087427b469982a607e21e9c47707a51a5e0fa83eb073a102412e469582b207e2349c1d9040506ee0dd8691820e01920bdc17b041d0f561d183d48d1f053c0fc468d85f219ca1cfc39f089d1a2e16182d28d130a2c195468787720f2e23a83ca8ce70c3c217c673085d1a1605081fa8d07189c204468182ba0c7a2dcc5b9002916162c284a1002919fe0b081f887bf0f3c23083de87b311841ec467d8cd2112a33dc0d50cf30fcc23d83c08cef016414d83ab08ea1082068c20b041e0434068463b847618ec12a4675881e114622984508ce711dc2264661814a07ea328c65108f11046208866107110fee1d183fa8ce308ac337c11b04ad19b60ae831c8cd70be408d830a8cd311ec23c4667839e096a332c2ff0615198e0ab816b002919861d184848cbf0ca42ed465d88fe0fde23883f68cb705fc195462d8c5a0b5a32cc47f0caf11c421d465584f60c6a329c12104b5194623d840687e30e8c1f8464f87d611dc1e1464d8c7e0fba325c13d06390ece02c839b076519260a281ec8c8f18b41684645810e07ea321c14903d9190609082568c7f0e84219463d83b607ba31dc2030c73101c31bc47b07e518d6238840a8c67000c02c838f08ea0eaa1c9c00307230e4c1c8463183b207ba317c3a3082118b6204862b88ee10ba314c00305360e44237842287db0e7c1f6462788ee0faa1f2c3a908e60f92312c14f02be0052311c2b905f60c3a310c1cb04a9) (q (ReplayFast.packedGroup 6 0xf840d0404b809a012c29b84d30d4e07242c885990b2e048412d84070c6e19a41a1858705ca0e6c36486ae809703bc0f08231009613340cc84070c6e19a4144404b846207841b58407081a18dc1f1866907ca114c039804b056d114e305861f05ca110e1a185de809708c410f849503c205d41f2837b02f2081c1c38389017602f4025428989ca13b41bd817907120a2408182ff05fa01fc220c0e90d0e012221dc25b080e18dc33483390b2a0d0c2c3839b0d5e0e1c36483dd869e11721cdc3e505ca163a166c2cd061d01ce11881e102ea0f941bd8179040e080c1c38389017602f40b9804b05ca1502025c2b101de072410f82890426038c178819d01f203a402583cf0796114c1d78441060600f408e8073057e0a1a1b5c1990a86151c1aec1210ccd0ade29e83430a8d0a260e4821f0d5209520ccc1c90d7d01360ff804c827f09141bd81e102f204fc101401d8332134c26784e109ae121c26e84c903c208c4110869909ca13b4275847105f2046c1bd81cf08f201e42038409081e07ec31b83e307a618ac22880870406085407a82d7061e05cc0b880e500d20074319419983320a2427b829b822a16442cc859705f208ec0e7825b081e11441a1830b0b0e0b94364428983c208c404b84f30a0e143409081cf04b6101c20581fb0c6e0f1404383e50d96089e28282e509fd06660d2858d0b6e178428181e10462088408a81a7080e103c31b83e30cd211442fc86010bfe188c1bd8213040608541c381b3068a05c4073839a8317004c00885848273141c2868121039e096c203863707ca1414172834309fd025e08a8231034e102c1e281e1080e18dc2078451081218ac04980db01aa00ec01e809705f20c3c16b82ab04c204fc3598202812f16fc2f48613027e1262047c3430ba50136026808f0a2e145427785190996024c0f08231022a069c20384090816103c31b862b078a11441f280db0a4e0b9428f852905f20c3c14982d6811f013404784cd0a6a14e427880930a6e0eb4118836b034e0b9420585430a820f1406083a0811f013404784d10ace13d42b482270126072408a825d0816103c1e2845101b601042b782e50af215dc17c80970615023e026808f09a6132426a8231044e072412a840f08a204e417284e509c60be408d830b05fe13b209cc23103c2089c0e48255080e18dc0ba83e3092a103c228866909b61394118822709ae0be408d830f06160adc15d84ed03c20dec109838705fa067414d408f809a023c09c413f82e6127209cc4f904820b942d382c3070216a417c843b012f0bfc066408f83920eb404b82e5011e13dc28385050242094a047c1c90126045412e84070812102c20783e30c560f1422880db01aa00ec01e80c10b1e16ec2f2860303c208c40cc84a702e204fc0cd808e812f07241d6836b09ee122c28084fb09fe0784118804104aa101c205840f0c6e0f8c33483c507ba11441f284950a0e048409c80d90116025c05e8391031602f41ae8393057a110c187830d05e60a221c8c1e106f6084c10a838903360bc41c844a7807a00ec0f0863707c6080c24a849d82e20d72120c0930b3e16a42d782f9022e1b3415d83c50ca9066604982f905ae098418782ab093a09040cc43ad875a13c410f84f6893b024c17c830f05ae0aac130835c875b08841168536833307840cc835c86d7024c08a8139827208c429b85870392010412e863501b504e612b84070812102c31b83e3078a035406d803b008200f42d985cf0a7a161c24a81e106ba05c409f819b0406023e1b58138809b163427085250aea140c29f85a5044e17842db8231034e04540e484070816103c12983e3078a0f742fb849505ca174c2fc80410d9a0364047804d03160d72026c04d057a0eb20c5c171027e062a24cc37b040512560f081998332084a246c5210a3618ca244c60d028616fc2f484b90c6511ee0ec847703de189c1fa41df83ba077c1c9447783b2081223ac01108d910861c08420802b131400a4473897611d2238c48908e511be24e847088db1294237446b893211b2234c4b30b71119e25b846a88c31304234445f891a119a22cc4bd08c1115e263845e888f124422c4405892a115a14ec4ad088d0a36257829c805300a4202426b807209aa12fc4a904bd098e159828c80630ab401840c9855a0322018c2630061032613180c8853b12ac14e401380260a72004c00905390046008829c802b172c00a44758b820052239c4d9002911c62b6801488df167400a446d8aa60052235c5bd002911a62e4801488cf13f400a44618b8a005222fc5cd0029116628e801488af14ec00a44478b6a0052202c4a7002909ae135801484bf097c00a426984d200521ccc40507310f4620283d0877f10141df4059888e0162001c447000511162238444872b11841ca445388c2117a1ddc46f077510662378418887b11d4355438f88ea0e3a1d4c47307510dd62388374883b11c420e43b188ee0ec21a4c477069104e623b813887ff11dc1ff43ad88a60eb21ebc453087901ce2348072876f11a423343b588d2115a1bac46d06e90ec62358374869311641a4413987ae04e2039c3b500e50eb61db807280b30ec402c43a9875201621cbc3ad00b1000e1cb8002872b0e5400143998732000a1aec02d0c8d0c161bd863a85370ac414d417983c21ab2062c02d0189) (ReplayFast.packedGroup 6 0x7e40fd851109de00840518699088d1256172852688f30b0c07c82ff06f2120c1eb845105ba0c2c05c82f9041e13bc0fc81fb0276008423ac0a3088d0eb629284cb075a1462231c23503310eb604c821d0a520eb4298442386a60ddc1c243ad8242020a1b5c2c505e60b421afc24907110706117825a804707041af40038006008a14dc68303d903de11a81a6811f0c742fd402389c216342d285f90c0217fc0908235039e096c203866901f217dc172808e800703dc011800284f30b8410741718b4605c2120c6b90c9e1b2a041c691046a020a06bc02d0056035a011c0990046187c2cb85af0c2208d4348821d0242020e34182568047008c2c08083012f0cfc2d54083812e169c2d485b105fe0de416180830a721af41f48339086e19a42d681bd85b60e14141834f064d020e2d1808309f2090418d831d004a09e40aa84748107168c18d831d004a0554236801100a2020a011c099039e06f401142978cd20662011c33f0046164a0c5c23d047e0e5a011c58b0636062c13c8022837b1a4410e86270812095412e8235084503e611a821a80ab14f427f869901460a7200fc121022a141a001c0f70006165c2d785630c3e184411a80f90c12086c242862f06d6015400f40f98b5e187c11a80f905ca177207cc6110242158c0fc81fb010e008436583c7081e007e0d3836b05361432001c00301ee007c2b385810a9a073c07c833f0b260a5c0de42ef8c560a2214bc2ef0b02164409081f903f60a5c0ab816702d60f1c2c2840f01460eb412e41bd8672165207cc2e500470d0c2c3401f800603dc01185690a9e007c19c85ac803f16a42d880970b4e007c10d822f041a082c0c081f903f60084040846c803f16c42d482ff06f20b0c23e84830c560f5c35880b9041a083c0de824f0302042c14484f901f207e40fd801f08bb028c236428981260be4168402381ee11740118463051208d419c861c8513073c1448407067219a4307860704361872231c1cf0046118c23c8235093911e60e78289080e19a423c8495093b0cfc30c449584360cfc3064479867e1812231c2ef08f2118c144840b078a0a5e24a85eb052d12560fd8087074202e4106820f037a093c030829781da0a5c18d44638aba15942ad823506f20bfc20882888047008c1a182e508c511e611a80cc88c7073c2ed85df06ee0d4c11a83870ca20a22011c02306860b94231428986d6096c0d381210aba141c14480af03f5118e19f85d88047073c17283430ba215542eb85df01da048411a82e104b6083c204818103f618ac18d8087004609b416b829d05f2028c27f445d839e15e42bf8121046a096c203866903320d0c2bd856f07c2114e10d857686bb0c9c1ae832a887705bc19543e185161a24193835d837e0d7a07bc4d306ba03da1efc3850cb20b6a1e6c2f305ee10921cdc23504aa19440cc4391824605040a383cc86bb135427684eb043a08d40e782550812189c0948303827a0c7436940f7899e134c26a84eb039e13b411a84e501ee101c334801d09c6086e1bc86a4803b13ac172801c83330ddc1a9838681ef066412a84cd044207e40a9816503f6132405184708007000c07b8580831700240c541a180b20ebc1f083cf034203a410d42b785fa0c0433b41b3807a047c06d40f7800613540d980f683d70b1c16841b3848a16c20b9c2e50b3d05c60098011001211b207bc1e10b5216bc2d8837b01ee0fdc23f8389070e0bfc1a783530b4e16b41a1845d0b3d03de1f280e38b4e025e17283430b3d01b632e8386803b0d0c26d4003803a0adc0ec821d0462000c04b80e3020612c42db85e10a7e06640a2840703d618dc1f1866901220254036860081c708c431384090332095c0908542812f087426681990812189c3244003843a07640d280e3012e03dc0818503012207ac0a38002820702640f740f78462189c20481a704ae0484283409781c60694118821d03b203bc04b860102060dec203863707c619a40bc8693042608541c48387017602f40b98171068a0bc407483df0341025e118821d03b202640f783e90c4e18dc20482570242025a071c231043a076427080e30992026c0f786270812095c08d84e481c708c410e81d909da13ac0e78479080e10241f18627042a07bc07180f680db05e405d839100a604fa025c387043606cc1a2805908c60c0a00ec04b003a01b415bc4d30b2216642cb812106f608ec0e7843a80db01b426782b7009e02bc07e42b78d321a84238406d846201b400b804f01fa021c05785510aae15742b285630242073c12d8407081618dc1e2813f007a036a036c2310512048414d81cf04b6101c31b8289024208c414d81cf04b607841f2817508a60dec101816f00d90a6e2b186990d420052036c4070cd20e1c1a7829b0686197c172806c85370ca430d42898aba1a6409cc6a108e5040e2fc835d0bfd025e0f0823107ca01ce301861105ca0d0c2eb406d8652181a026c2b90ced007600e84f70b1a0a6c269401d80960784118804d09ae121c264801d0442005c27284ed09d60dec0e78479080e18dc1f1866902f2080c10a8389020601fc0b882ff00d90136026804a80ab05940fc404d846207840d2801d002e000c04b8138800708c40f084b10b6e178428186010442069c1bd84070c6e0f8c3348179027e080c1098387017601540b883450006))) (q (ReplayFast.packedGroup 6 0x7da194c4f50d4207e40fd814f08dd0b5607c81e1065d0b36172857684970dec12584ab07550996166830a84a30be418241ad84ca098416a4133824609441098133035a18ca0c8c21d09e101d60c88075032509ae04d809109c1008e0bf832902fe008c105416382fe0ca20a8c16302a209ac195427982fe09e432d4105820a1ad2189c28b06590c461888312869707640f643098ca21902182c3890cfa0c2a0c4c1d90c5e0fc41fd818904a901b61bd832b064e05bc1a7806d0d250626101818903d9077e1d58397071e077c04481ee85c30d541a88676859b14fc226407b80f60312148c45105220b3a164c2bb06190afe33d8476854f154c320429582de072c182421186c60e1a0fac3f7038311fc10d41bd8cea0c32064c17f041d02fe127820c806316642cb85810b2203240de8031047e0c0408981c1061a0d9c05f840704b5070622584550cd218bc1c5836104b506f62c085990b2e164415c81bd0d920b9c17282e309a6161c2c68121067a0cdc1a182f70b26165428b830f0cda115410885370c5e072c12d41bd8b22165c15c8581037a11e4186858d024214d20dec5810b32165c250844b0c6e19a40de858d05c60ba42c38263066e0d0c2ca85170b720caa0dec44d0c56112c33485810b32165c2c881bd0b1e0b0c20d82a70b0e021c17684d3013207ec2a641bd85ca161c19b83430836165428b836d04220e22064c5810b32165c2c882fd01920704225844d037a18ac2c782e505c6161c2c6833d05e60b142c984c7059d0706186830902420bcc29d41bd85920bf4334838506a606f42ca40c985fa0aec05f858708960bb417484d30b1a048401640318b0216642cb85910062161c17682e505d2134c2c786c90b1a04841bc80c906a60e1424284830c5e0f5c22886b108420c3405c856706ce070410640c98b0e0ba42c682e50b1e0b0c17684d30242127c2c1858903ea0e7420c80c90b8210fc21b862f089616d4026830c83eb0de41a8838507be121424180c90c5e114420c85b5061a0afc1cb40318b0216642cb859105760cf419b83430b26165428b803106a207d4336853703960da42328669070a163c173821109a6048412d84f706d107d61a5831d02ba14da018c5950b26164415d828f0b32127c2c18589073a0e3421e841908b610bc36482ff05ce0b8c01884d30b1a04841088295056e0d540e385b50812103431383b706d20d3418e81a5027a05842a680990d3a07d214ac1210576074401f825b0816103c1e2841d08a2036c1668294842308bc11d856702fe0844170832a885f128424f8589085e0eac09181d1061a112c22a86370cd218bc2dc825b065608bc11d82630ace0b84108442f8b2608f41aa81c707161214240862f076e09541b4834d063a08a40b0854c88370bdc1378479085e0b3a05fc2bb0b0e0b942c7837905d2163417684d3057e127c2c484370cd2170435880bf083603241a983848837106c20c83b303160d541c545c185ca0ba42c7858d06f216f616182da8b7305bc0bf856706f608ec35782028b6b08f40e3825a809b0afc026459d81820f941b982dc8483026412045018a02101a2bfc6510ca515b612d863908ed155e33a825a8aa71a0c0f7454183b2190a29fc62b05a1065e15d8093022e065a29dc58d0a6b0bac269443985f20b0c16882db0c5610e2290c15703f1147608b80d48a0319a410d4239847213f6089825689ef0edc20644f184ae1a0c126445d88ba14e21fcc3e507f21082102c1d90476081226cc3c5089d131e136831a870b0de417f8384837b0de421b8669037906fe16b836b04de19da0c1c32b064e06fc0c144c58126045436543f987ae0fe2260c4f10d421012163c50b015e0b1a237c4f5015e11ba25ec24503c2086c32e83e488bb07e40fd802102a6117223ac1f903f605940a98474858f142c051846084670b1c16940ff846603fc12b424383ca0b1c1d840ff81fe085205ec1e1017a090a189c39d06260e4a10cc373058e086225dc1c5047a095225bc0c701b10d661ac83868967141c05180af08e5035e06b83d90ced090e1218204895f08d40e7821d04a912b605c820c849b076c081424b849a092c1d544ab86020e22254c2210cdd129e05180af08e100b6179830a805700b401580d885430a8c15082d689230aac157830c88f30ae417b8308854f0b4415382d282eb05d402544758146005220ac13b041d0f66132826105a50f4e04c869086eb0ea41d58415071e0b1c16882d3054e09da1afc31d0b5503b6180835e80d3091c1aa83868007000c28b852501da1454265851b091e148428c85290a6214bc09083ad0a2601a41ec434582f219e41d0432f86ea11fa118c38702de0cba034c37b024208c40f0822101260be40d384070812103c31b83e30cd20f4c228820304260e241c380f50c460c3c0da834500d20ada1ecc4ef026a087c288869903f207ec0b28474826b0dec11881e104ae101c31b83e30cd205e41018213042a118c1c48387017602f40da813505e203a401783d9079d0eb604c8083843a020a076c52f0a2e0eb428985250996145c28c85290a62048423c84950a3e191428c849d0a5214c409084790a4e08d419e852b01da0cdc29640ed8a521464291849101da0b8410781f903f6060418d816b02ce09b413485110146072c277825905f218b224ec21f0442) (q (ReplayFast.packedGroup 6 0x6f41c680ac873f0a1408d82f9073e13da1c6c2ed0d4600c411a838d05fe03e424183d709ee145c128c11b04a10e3617381fb03f2028405580dd082a119a056c1fb03f2028405580ad01ba1054234407b837a01ec28c85ad05da0cec2cf407b837a01ec2ae86130c1e00c410e861108a60e6a03dc1bd00f61584176838d0ac501ee03d84c385d619ca03dc1bd00f614b417382ed05d6149c28f852507e70bfc1618285098501f6313862b07e501ee13182e700f6148c01880f9090a18bc1f8840305d601f2291c2eb0bed01ee17381bd05da07fc06980310a460b2c03d86068a471474165807a8a3b0cec2ea45178a160a1427f44fd82ca11ca08cc5a70cd205fc367821a821b0464086423f847e13f227bc2ff0b79062e1cb818b038a096a03ec07d0a4913c633480f880fb17842db84b10b1a076c11a806302521a4410a8255028e01f21c8c3910d2113b634e854d043e14ca26fc13304a906ee0dd846a8227044c18544c785fe086c32c86b085230be417f82910435130e16d84a78cae11fc253428d82fe0a3225bc5d509fe11be17f846e895712bc341812885230b0c23e84830c560f5c14840ff8b3e0d0c2d7407b843a076c17f80f9090a120c31783f108060f5c25d8063095e03fc09185f1098617fc1d786b1077a01ec348449f813e029c2334491846a12a423cc65101f111be161823688cb049c01a4459803a144c1a18562884318041bc85f680eb003c03a43ad8bbe0de42ea43838a1e0de428242b584ca1a840fd80af08ae0de42334265803a11942b242378136099203ec07d026507b630f83790c1104ae0f68612802708dc0e3825480130024008801308b100ce02e812a803b00741be803305ce0ad21bfc37f06ee0dec2bd437d8d3e0dec1bc8576856b13b41bd84d0803b0ad400e42dd8046033a15ac033056a0b9c019802304f50ad6067817f04fa0a361fd832a8107046c041427d89da0de4271401d806609f40de8033099613b41bc801d09c509f613d82e7019f033c1bb83790c0d09ee276837709d106f61fd835c82a30544115869a837708742c241818b4a08742c641518b02089427c410182020a6a082c27d04f60a34008801304d101d60c08074819f18741be860a806700cc0678601006611e4171860b06fa0d7430e40cf8066033205fc121037a095a02fc05f0209002602f80088023017c008401380be004a032c05f037500d602f803480c3017c032403380660dec1bc85770af20b8c15a857480670ddc01983790c0e183c17185fd091e16b2019c0bf02fe0b7401985ff0c22123c2d7403381a602fc0bf82dd06f205441c182e5019e00cc01880610b560cf42cf406181320db41b78235043a1a4415383ef0bae183431f806087070de405f817f05ba0544301848f0b4d05460bf80d30bee0b9406785d300660cf42fd403382a21aec01942dd88f20caa05fc0bf0a5202fc1bc852705c6149428c80bf02420eb428b42b5891e15a2147c28f087d0ace17283430bb502fe15980bf06f2038a159c0bf0b5d0a6e03f80e90d0e031a12ec3bb00f2031a05fc0bf06f201ca0f6c3790c0502fe05f814902420de4069864b03da11bc171860483db020c01840bf824202fc131836f0536097205fc0bf04c604841b781ed07de0fb4228840b0c820e0c151c30b05460c3205fc1cd039e0714090837906f60dbc13181ed07de0fb41e38451081600ac2488641047e0e0c0c583a9061a0eec21382c10d96010404484b680c708d4031406184e21b1a02fc0610bea0ddc1bd85ef00be15ca031c21d04ad01862f582b3056a12ac2f983370ba2018417485e280c301842fa84c70b4501862f985f50b46127c19b85d105da137c210857305860bfc0318061025e120c1eb82dd017202fa210c2ff0476108432c812e893f179c2f982e5093d131e11a858a845308a43104133822604ca250c15f0941017e02f852302fe1b021dfc3bf0799123e09083ad0061017e2f982b3056a017c17484c70ba1017e247818700c2017c096c12d0005123e17685d1091e17ca263c33709570c9c2f744a781f200c2250c0ab03ed127e2e8848f866e123a24cc39b0061123e24785ee83d707840f5448f85660ad4193448d83b208ec24c4253822a094a1b4c3690c2911e617182e9007111be2fd809909cd08263418630840308241b7820088cb0de42ad445b8ac6073c28944538a52073c308443f88320cf4295442f8b5e167c19b85ac86eb147c1ba852c883b158c0cc85608837114c2bc441988320cfc1a185d88833185c1a085dc881b08742c843fb85ce0bb401c43d984aa1a0c2a04375866e14ba0f5c2450931022e04581ea8357013c0d542e18c561892162c23b046a159a102c37b040908661628218837f0f641ba41ad835a06fa16ac37905a90a0618e828085570ac4170404d855601321c0c3810b390ade15782b687f3061c00143df891e123201ac0350cc506e605484a6830b011435b8195037206121dbc0c10a390e961d28692873b18d406a438d866e15521b4c3370bb1098e10e80308327102c12d40d185fe0fe203ac03501a100e601c8262806701d40198192857b0bfc164410d857a0c3201bc20f021a082a01ac035006e083a1adc34f02c508f61bb823d06b60e1a132c11b05f209921b0c14f02be115a197c0af065d0d4e1178304869b08d4018432f82be) (ReplayFast.packedGroup 6 0xfec2ff833701c103ce31783f1080605da06fc1730b4d014e02980a785da0fec04fc35d085d009e053809f01be009a06ec55b01970b942aa4053826e08ec01a80530d1e1a1425086a308be094417f82e708cd014e09b823b00a6046c06280ef05ce0bb41fd819501b9014e09b823b05ce0bb41fd80530ab6155410d848307ae13dc14280dc80a70b9c11d80d303b2032c018805305fe0b0c08580f901e60b54061848504ce18bc1f884030d2202740bb4053843a08ec0ec80cb0bca16ec03f83e9080e1a4409480630472095404e808d024604cc20083ff07ee11f41028053091905f61408322804f029c013405980b20e1a03fc21d03b208ec31b83e30cd2081410a80ed071201fc178844082270c040894177843a018c26f812880b3096c18781b100b1014e029804902ee104a038c12304b601c418740e58396013e1f5867504b10116299812709e5009e0ad8045009e009c00280e5013d015e046823280a70e541c783bd0092015c029824a82f704a420f80f881cb039413f81d5021105ae15882af071504de00b856905ce0bb41fd85770ade15d41ae83f30af5049e08d822d04ad049628384b30d4213f40fb410d880e19a420d410b83ea11da083c2ab070d03d61a185fe81e70ab415885e509ee19641c540cb819612d202cc07100b208441f381d281d70bfc33540c58456026c056c20904ad02ae0b2829c815308c4100406f80de0c3a01ac2eb006902860e78557059100d601a8017014216a4283857904760bb41fd85f905ce180c16185d70a5202b430780a90c1a114c138859103c2088412a840708120f8c315821505a603cc16740a1806a005c05585690b4a13e417382ed0b4e167c0508290815700d400b80c50a2a1494277823b05f2046c17380ab0a4d031601a801705da0b9c06282c501ea17dc28080ea81eb046c17c80eb081e114433582ff0baa0fac30440eb895200c2062c3fb05da13fc19d850b01520d0428440ab85fe0c1201ac2eb002e00d42d482ed07f602ac351855c8157175c2bc852904760cec30780a908a6183420683d8806b0fec17682e7002e00d428c85150a4a08ec1ae80aa806b0bb400b80ff006a0fec17682e70d460312070c35d0bf9031611d80c501c2086c0188485043a0622070c555067603761ae8560819707d410340c58a3a0d74303403585ce15dc35180350ae902ae28f85270a5a0a1427b8657038102a60c1832b02760c7201ac54b093615ac2b88034814309142c0409f809e03f2042c16b02ae111a033c0670a8901ee19885aa806b00d401840678a7a0cdc2a34065869e0e2a030c54d01f2156a023c58102a218f201ac21d01f2121431783f100c612ec11f8391025100b617e802c802f06f400b861d05da177c019c3370c3d005e00b81bd0c1e0bb42eb83370c21005e176807b037a005c019842f05fe0bac02381fd006a053c0af85fd08c21a8c065850b041a046c17c8352808f0bac05080a901560374106817b045e11a4128845e806b07f40b082ed031e0cc419985dc80670b9c01980a1015603740bd846680670b9c0fe82db01960834107818d01c20494019401785d60bb4173807b037a005c06e817b008e153c2d685a70b3e169417f8065050a00d427c404785d60b9c02385610bfa181c16182ff046e142c053809f08c1011e17582ed05ce01840328195008e049a032c0a7013e0a7419b801480c3021c17682e70a46156c2ea849f02a2141408d82f90c120fac03e844c802f0bb40de8017085d011e17f82c3096e08dc0834017802e02e417582e7037a011c2fe84150c0d011e00b82eb05da011c09382ff01720ada023c2ed05ce175419b8608802f0bb40de8017085d00d604d8438802f0bac173807b037a005c106822f01d600d42fe8607026e142a01ac0eb041a0bac17682e7032a00d411781ff01a604342e985e1096216dc28180c5006100d617382ed05d603ac0ca820d045e002c282811b008e038401a806500ce03d2023c20d041e05f4005804700c2042c04241958ab615542ac84f305fe0e7a07ac19505d60bb4173813d01ea0434093c5d3066e17fa086c2ff04a212dc083c3370a1903d629184b50b761754282810d04a2026c17c80f505ae0b44137837303e6107c11e40f5885a10d4218866907aa113c07a830f054a08f2075c20f02fa002c093806101d6021200bc07b02f60bac17380170376011408341bb88d6119c234846f08bd041e00b80e1041a00ce0838033049d04de17f8250821b156c1158504802f01ec0bd82eb05ce06f40188235021a06ec2b084bf0b8e17b42fe860708c2076c16184c705fe03e400b838d090a11f417b82f308060ec410a8213068e04dc03f8628837701ec018817b05d60bb41738125008a119c234829d01f20a1424183d709ed063e1b48616821b06ec2768005008a04340ea815b02fa063a072c12701c90b6e0a7815f08cd049623280e0821b0114053812701c203960928060818b08ac08d82ff050a08d407c81db060a1214241848105f60bd4317840307ae11441da8259042a0b7c16d810d01ca01fc1b880c507720ef421e83af06ae06bc1924127808e049c070441585fe0ade25386b0847b0e1c11e8357056d0e362ca8461008a08d4070810f060901ee26181bd00f616b4176859f066e16ba03dc07b0a5206f430780ad85da0cec2eb407b80f6)))) (q (q (ReplayFast.packedGroup 6 0x72c29980490aaa015c099815d0355015e19e855e80a3048418583eb05fe0372026c555009300c40308235070e0f7420e4047800e00042ae834d0ac6061c22d86530686101c2aa8437067215841ae8283051613dc2ad40198372148402384ea800f009c275802709ca0004267834d00320be42648041000e132a020c04103f5001e0138001099e13941a6801905f2132400381b90a42011e19f84e68033000401384e5099e121c26b8007010e006426580410992046c12882fd06020bfc27182e509b60fac2258455089a19a4317862b04b60b5c0e8826f020d010634781b88033001c043802709ca0064273804109c60d0400740418586070421882d08033009c00084cf03f2009c272816702ae13340dc84c9023608b412880e505fe138c007c2e509b5001e000802703f6133a000c0490b5e00040078027009216a42d284d50132001c27c8151022e0be403e8040800f160412382490032146409e84d50b4a079c02385ab0296001c29c404781de16041228569045e0264028824d07d20fbc1f18669078e18fc228805f00ad00662c081db0b4a135404c84a30b4201dc27c8151008e045c34b83ef0c7e0062020c44d06160c3c17f82bb01bd000602485af001e08bc01380490b52169426a80990082013435c83e907de19a41e380010a321604122856900bf008c2d68423060e12b406a4001804e012426a85a50b52013435c83ef08a218fc1e3800f0132128c2d081b30b020fe40ed8245048e092408783b3072e090434b80d5082e0eec01d833f0001013602485a5004e16a400784d50132013428c80510b5616040ed824503e215a41f48331067a03c2026c049012e01242d280270b52010417c84f905e60bdc00784d50132128c2cd85a103ce16041fc81db048a088c1238249021e07c429c83e907de19a41e38007036603540b4815505560e5c236838504b9010602485a9001e009c2d284d501320104226847d009a1ae41f483ef07c618fc36185a701e603bc2c080578d86169c04582d705a2128c2cd85a100d20924172859f057609cc187811f075606b41e5838f033e0862026c5a5009a146426a809900a216ac2c081db03e20fbc31f86c30552037a028c581044619b429c404d8b4a135404c85a900820f0c0d985a509aa0264020847d0786128c2d0858103b60914034824903e20e5c1f783bb0c7e022c36180c701aa043c1fc400f809216bc01380490b5201b426a85a50132003c02682f905ee0bcc27c80770a3216040ed824d07d20fbc31b8669078e0342026c0990946166c2d0807d0786113423e809d086a0fc4081863103ba1abc2b483870602038c1aa8519028e018a007c0490b52009c036813d0b4a13540f4804d05f213e403b85190b020c742d58143029a003c23e862b0a32050c0a6800f08fa0bcc17b84a30b361684028831107620b0c2d3833d02e50146121831700ad003e04c84a30b3616841c380e307120d442b48307079a0afc05d8398800f12940b88051035204240db81a3001e001c05b80fd00be03ea03bc13d030e051429c817107f206a408481b700ee075a026c1e90b52009c26a84a30b36168407085190b02088c1128119085a10c431b83e30cd2113c0768069070e038c1c483510ad20bf40268179040602ec1878131023e068208cc13d01320b5c1368321063216aa079c4f9022e0c3c15d817281c304f40a4835e81a3086c07185a70ad21b4408c406d8092169403685af0a3203841f483ef0c6e19a41e3863f08a203cc2b481d9004e13542d48099013a0bdc1b580d10406169c0b781198946166c0cc8389070e01fc2d68307069e0c4c06d803f0b3d03ce33480e281e3167c2d682e5023102761b584a30b3616841c4838706020d541a8809d009a167c187811f0359038601384d5013203840f840e3870e06641a781630b5901b6024806d0b5d03860ed858080db012403685a480ff0e1c03f8388813b1b0c047c2e50b4d01b601384d50b5202642c081db03e20fa4334821b01c500060df8001018e0bfc34582a304ed018e0d981de809301242ff80490bf2009c031850300da00c2031c34d01de01242fc802709c20484018818100c6101c3348463070e17f41a7808f0a4a04d40b18574811f12ac09e8149011d026e060810a80930124308834d004e01242728099097216fc2f482630b220f4c0c881db07d20fbc1f6811d02220f8c334863f08160854034838904aa08a417883b308a6150c083866d0892183414382750d1501262478048811b0f240e9408385ee0ae4187407f86020aaa024c34d004e134c03684c9009213aa036c26b01050126077809b027a0c0c18e84e702860124348807f07d1012624384d709ba0274046839507260ef40628485043603b4034806d00920e5c268812303a215b2062c1db01e5026e09484ab07d2132c03fc66900fe01b4268407f89e201fa036c199070e0d6c27440418c4e0b8200cc0190132052401e8041028206fa029c4070cd21aba013c2eb0ce60bac0298035004e157434784a10d0a11ca013c01700a616a401a85910af207642fc82e70c060b0c11d821d004e141c04d80c50c9a07bc07883fc804f15e417683fb047603842a18611004e04cc306833100da183a099c15d02f9009e1fd82ed000e009c0ad835d0309038610e835d0c1e18440e5839a80a70bac02982ed0ba6) (q (ReplayFast.packedGroup 6 0x294238401f89d6006e174833709b500660018379001213ac173860880130024007c01d00050026004800306ee0dec2b0854b00460024001826508b2032a004c019001e0024001836d06f20dec28a8329059a04542b7802d0af10066007800900060db41bb8379069a006400f80ef0d4207e40fd801b00520b9413c8036805314b434782c6803f007c01482e50046147c29484ef005b0aec34682888053007c296860f0a161a5417282f90a8a176c11680e480330b74293400f801e000c1bd837f06fa0d0c1f0856e801f07fc00481cf00060dbc1b68379006208d400782e50686175c0908653080e102420783e30c561144144802d0032087c0fd8215010e0404014401989fe14f435081f90d3202aa007c00900060ddc0188235001e0db40698075056a0e0c0d3840905de04aa007c2b3019d0026001800f00120b9c13240098006003c1bc8031046a00240e78044801f000c1bd84d104f6012c001801d099e13941a68019001d002602281cb0011011601886a3008e0b9c30180490089012e01184ca8033073c0188049099200640fd404984420be408d804e808f0b9c1c1404585da1752007c00f04f9002600481f880770dec01d4043803a0e9201fc01d057d00f600e847a807718dc33480a8806f10fc28f402f898a18d407b40098d0a002200dc161010900260048159029e057c20240098a2205940a9844680070b2c00140078cb21aba001c027000e0114004801b01de016c1a68003007600bc0e58610805f00dc2bc8611045a045412b84070cd20f8c31b81870b2207840f580bd0426094c2318069042a0e240cd80e7005e0a1c22283da80771a542a140378d2a008c2a1860f0c2208b40e58498803700240228507069a006c015c68f065e04e200dc009008a001c013801b005615e429481c9006e043c001403784b6102c1e2803f007a00ec01b403f81b203040394037880e18dc2df85e9027e00c2015c1fb03f212cc09d80370416093c02e812c80530e7412d401b8a861a640924009800e0114004834d024200ac04982f9024e006c014402b824200c410f8257080e1024205840f07c619a431583c508a205ac076821b005a00ac0ff81fb03f2021c06a80b90536083c10a821702760dcc0f2819d00960b441df80c68057048410f8257081e1144016840b078a00ac2038669070e086c076816b07c618dc021857d03c205e40f58213042a06d40ce8645017603a406d83cf07a20ebc00d803f079a16ec17285b28087048410f8257081e1144016840b078a101c334838701da05ac204862b00d2020c3228055008e04d419485148053103c228812100a20132004c34d000e011401380090052010c0fd8087008e14bc34a8546802b028c00a4047824206cc0e683c50325010e17c812103a2096c203840b0cd20f1410d864501b606cc01f8049092a147a014c027000e011400482f305ee0be401480310086011c0138003004e01b402d40438086101c204840b0cd218ac1e2816b01da0e1c034805586a2035a021c1210c82096c0e78042809713ec05180af04bd010e023849c802b02bc00a40298c8a0112004c1210012191400d806b00b201c200dc40b081e0f14228806f01b50026018812100be03dc0048493091607ec34c86a1015e00a2004c0310242017c12d830505fe0c0417e82af0c8a00242258455089a18dc33483a30c560e1c06d80d505ae06c400d8261072e0e9c1dd804b0086023409f857c8087098400d81cf055609bc021404b83fe022c06340098062048402f80f7008e0022024c1fb0d1e089c19786a100aa0b94233404783f61a3c0fc869500421302004c121061e1914018805f04b60c1418082af008e01240048515011a06c40d783870cba07aa004c12100be03dc12d830506020bf415781c507660ebc21583cf0afa07841a280bb01d2015c025800880af015c0fc400982420c1400482990b860d04160404b8076036c1e0863707c619a40ba40498242096c18282af039e14540248345090a11f405d83a30c56018c06d801b05ad011e090805f01ee096c320830505fe0c0417e82af03fe12740e281cf03160ebc1dd83cf00ee031c1d083c1078619a431582d7054209840238273009501de0fd81f9004201e405a806d88ea151a025c3bb05fe0c0417e82af018e03a41c983a103c60f041e183e30cd218ac02582a1047900260f08301055e04fc1fa83f707fe11fc025823d053e0cd40044063861e096c182830105fa0abc0e381cf01060d8c1b283b307be146c0248425062a11f40cf834880bf0c14180840f08a21914026405989b2036a02bc1670a8d0136187802d080e102420586690c560f14026405186020c12026c02b02d6036c16b82a104c20a4c03f80468093044c02c4047858210a4213843d06b20ea2022c34d0002157400380470a26158c0908551092e0124279809305f201342258455089a19a4317862b04b6011416b81d104da1a042af836b04ea01fa026c2f9024203ac1f580dc809300042ae8007008e144c2b181210aa2125c02482f705e6013422584550cd218bc12d81d100fd0136000855d000e158c09080510aaa0134242862f04b60b942ad82ff06ce0c32028c001000e011c2b180570aba03bc2b18513024200c4336853309da072c09a839b0a96008c2b040498ac60484028844b08aa19a4317825b0386) (ReplayFast.packedGroup 5 0x48417f812f0592176a00ac2970c1d004e00e800f069a005c01880270072061c0278025043a005407780130242190409a810c802708740c386030c1a15e40608135007a007c01d8111023a022404a83e9080e0d2c0098488804f099401c804f004a08740138641080e19a423180f9070e181c1a7817f0659009e01c860d0662196c30740258aaa157409080610cfa010200ac02b004a030401380150a0d00962ad80250a0900ae2a585770af2011c27a40298ade15542ea80270bad007e198860e803b0024171800f001200d4004801d009600c200ec00f00120d3400b8031003a17542eb80f90242121431786950a7a087c0e58258803b00e4014801d003e00ac248833d0c0900ae19484bd0162141200fc6030af2007c20381a70056141a014c0390cb6007619e83688013002401b4015822a024401f400184ca000c0004009801e19fc0078053001217ec19e85fe80130024001802906ee008c30d400f808a003c02a82e30a49003e02282e3002a003c00e84590005005600b805700a600c407a8009005e14340fd85210029015e20c851f051e14ba02ac0090a5d00762ac801d0001003e2aa800f0ba5014e2e980090bb901161a6801700620114294812100a90116022804f068615542ea85d708f212ba027c5630c12184410e8052808b01140258343009e1752025c6090c221244058850c808b011402540558a4e14a417f851f007214bc1ba82c9064e112c334806480a70c2407c400180021562028c2bb05fe02fa027c1cf0bae15fc07c404d8256000c2fc40458036012400185250bee01142fc404b875a000c2e940498036000c2ff404785fe08ac048867100a60a9a022c2ff02420282020c55b057a157201bc02d0ab200242b1403582c207f416c831e805b007400040298012000c1bd857c804f007404d4025822a024411580ac803f030401d401b884200240f64019804a09a200bc0170036006401382e304c9006600d8019003a009a00cc0170032156200dc017003e132c267802909ce13ac00e800309c200b426882e905c600e400d84e90cda0cac14a84cc8053121c26b84dd003a000c27084e505c6138c01684d10476042c06184d301f205ec242814d0189007e267801d0006138417184e509c6134c07c84850c5e12bc2754017803e0bac00c801f002e15d41bd8026803f005c00c84e1003e132c17184e509c60104264849109a5007e27584d104760b8c17484e509c6136c17f80a1023602c42644017803e00a400c82eb0a4a0a342fe8377002d00b617484db09d6008c19b84e88053007c0c38019006a0bac1738420803f0064270801f09d20b8c03a81fb0166))) (q (ReplayFast.packedGroup 4 0x42d5401f814e135200ec661003d005e00b85aa800f001c2a44019800a16aa006c00d0ac9004e06686010cc21a3c1b0801d08ad0016219831d000200140b08011801a153a002c4330002146418e801302ae0014219800101fd001618e86c5063600440024013886600042a78013005a10ca009c10506350036009800d00060b8c17480390045003600980010006003417485de801b004c0008032801716a40008612800b0064002800d0016007a00dc0c90035008e1ae801a803f11b40008456803b02cc0fb40158862005200dc5ad0002187200bc33d0b5d004e00982e9002e00e404f401785c6004a00ac44f0cc9004e01685b0800700040018600801f0ba42cf4009867e1462003c0010a71000e066800180020b94004400180120ba4000837d0006005c2ba85f70476013417f80068003003c0118009001e0ba406780030bfa0124000867f066217ea007c00905d200241728017009a003c1a6801b0092000c0e785f70ca60bfc208400f80aa1492003c1f507ca001c1c0400980120b8c00e800f069a005c00980310072013c012821d002a00a400f805103b615e41f28637080e08a43368542803f08743018577003e048421d8042802b087401c865b003e00543368066803f180c30386410ca2118a00ac229080e103c3348451002a) (q (ReplayFast.packedGroup 3 0x1c2d781fb001607e400285ab001a1a3c004400d804200a400d846c801700640fd8569010e004c347800d0016007c2d7819705f200942cf4013801216ba006c013001a11b200ac5af002a0ce428c40158b5e19fc03d4013815e0052006c0a30029000e00685b1002614c4001861f05d2110a00dc0810035005627c80010a1d001e0fd8087000e002c001801d0b6200ac2d7845d03f213e401382f9022e008c0cb859f05ca169c00a86c2803b007400f40258b6200b4047401d8006001e012801d0166001c0fb402d822e199426c83b68057000c2d24029834a05b2003c165000d009e0b38006804b1a6400340238c32) (ReplayFast.packedGroup 0 0x30002001400b8007001e00aa003c011002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2214093 : (runProg 5 (evenMask 217) (s2214093,get4 s2214093 0) p2214093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h52 h58 h60 h64 h92 h124 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u118 := (R u128 (R u126 (R u125 Z3186 125) 126) 128)
  have u110 := (R u128 (R u126 (R u125 Z3187 125) 126) 128)
  have u94 := (R u128 (R u126 (R u125 Z3188 125) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2214093 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1362 u28 28),Z3593,(R Z4139 u127 127)⟩,⟨(R u65 Z415 65),Z1762,Z3884,(R u65 Z415 65)⟩,⟨(R u7 Z716 7),Z2392,Z3969,(R u7 Z716 7)⟩,⟨Z958,(R u57 Z3015 57),(R (R Z4050 u93 93) u96 96),Z958⟩⟩,⟨⟨(R u65 Z69 65),Z1503,Z3663,(R u65 Z69 65)⟩,⟨Z469,(R u37 Z1906 37),(R Z3908 u93 93),Z469⟩,⟨Z777,(R (R (R Z2592 u113 113) u118 118) u122 122),Z3988,Z777⟩,⟨(R Z1046 u5 5),Z3337,(R Z4068 u96 96),(R Z1046 u5 5)⟩⟩,⟨⟨Z161,Z1564,Z3752,Z161⟩,⟨Z503,Z2034,Z3930,Z503⟩,⟨Z866,(R u52 Z2663 52),Z4009,Z866⟩,⟨(R u71 Z1175 71),Z3432,(R Z4090 u112 112),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z331 71),(R u37 (R u1 Z1666 1) 37),Z3823,(R u71 Z331 71)⟩,⟨(R Z593 u92 92),(R u108 Z2205 108),Z3951,(R Z593 u92 92)⟩,⟨Z905,(R u52 Z2866 52),Z4029,Z905⟩,⟨(R u57 Z1248 57),Z3524,Z4114,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1366 u28 28),Z3615,(R Z4143 u120 120)⟩,⟨Z443,Z1791,Z3896,Z443⟩,⟨(R u71 Z742 71),(R (R Z2456 u44 44) u64 64),Z3974,(R u71 Z742 71)⟩,⟨Z971,(R (R Z3234 u61 61) u64 64),(R Z4054 u93 93),Z971⟩⟩,⟨⟨Z88,Z1511,Z3690,Z88⟩,⟨Z478,(R u101 Z1938 101),Z3913,Z478⟩,⟨(R (R Z807 u96 96) u112 112),(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z3992 u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R (R Z1127 u94 94) u118 118),Z3382,(R (R Z4072 u96 96) u112 112),(R (R Z1127 u94 94) u118 118)⟩⟩,⟨⟨Z189,Z1569,Z3757,Z189⟩,⟨Z519,(R u57 Z2076 57),Z3939,Z519⟩,⟨Z879,(R Z2722 u61 61),(R Z4016 u127 127),Z879⟩,⟨Z1193,Z3439,Z4094,Z1193⟩⟩,⟨⟨(R u7 Z338 7),(R u101 (R u65 Z1692 65) 101),Z3830,(R u7 Z338 7)⟩,⟨(R Z621 u5 5),(R u124 (R u108 Z2263 108) 124),Z3955,(R Z621 u5 5)⟩,⟨Z909,(R Z2883 u64 64),(R Z4035 u96 96),Z909⟩,⟨Z1293,Z3563,(R Z4118 u112 112),Z1293⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1392 u92 92) u123 123),Z3619,(R (R Z4149 u112 112) u120 120)⟩,⟨Z452,Z1819,Z3900,Z452⟩,⟨Z764,(R u57 Z2493 57),Z3980,Z764⟩,⟨(R (R Z1018 u92 92) u116 116),Z3321,(R (R Z4058 u93 93) u112 112),(R (R Z1018 u92 92) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1554,Z3710,(R u7 (R u1 Z101 1) 7)⟩,⟨Z485,(R u37 (R u7 Z1974 7) 37),Z3921,Z485⟩,⟨(R u1 Z814 1),(R u52 Z2648 52),(R Z3998 u127 127),(R u1 Z814 1)⟩,⟨(R u7 Z1139 7),Z3388,(R (R Z4078 u96 96) u127 127),(R u7 Z1139 7)⟩⟩,⟨⟨Z293,Z1614,Z3762,Z293⟩,⟨Z541,(R (R Z2140 u44 44) u58 58),Z3943,Z541⟩,⟨Z894,Z2808,Z4020,Z894⟩,⟨Z1202,Z3449,Z4104,Z1202⟩⟩,⟨⟨(R u7 Z344 7),Z1726,Z3861,(R u7 Z344 7)⟩,⟨Z656,(R u37 Z2291 37),Z3961,Z656⟩,⟨Z919,(R u57 Z2926 57),Z4039,Z919⟩,⟨(R (R Z1312 u28 28) u58 58),Z3570,(R Z4124 u120 120),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1472 u61 61),Z3645,(R Z4157 u127 127)⟩,⟨Z456,(R u37 Z1874 37),Z3904,Z456⟩,⟨Z773,(R u52 Z2557 52),(R Z3984 u96 96),Z773⟩,⟨Z1025,Z3327,(R (R Z4064 u93 93) u127 127),Z1025⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1559,Z3718,(R u71 (R u65 Z127 65) 71)⟩,⟨Z493,Z2025,(R Z3925 u112 112),Z493⟩,⟨Z833,(R u52 Z2654 52),(R Z4002 u96 96),Z833⟩,⟨(R u71 Z1161 71),Z3424,Z4086,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1630 u64 64),Z3803,(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R Z571 u28 28) u44 44),(R u108 Z2158 108),Z3947,(R (R Z571 u28 28) u44 44)⟩,⟨Z901,Z2821,Z4025,Z901⟩,⟨(R u57 Z1239 57),Z3503,Z4108,(R u57 Z1239 57)⟩⟩,⟨⟨Z387,Z1750,Z3880,Z387⟩,⟨(R (R Z702 u94 94) u110 110),Z2342,(R Z3965 u96 96),(R (R Z702 u94 94) u110 110)⟩,⟨Z940,(R u57 Z3011 57),(R Z4043 u112 112),Z940⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z3578,(R Z4133 u112 112),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1363 u28 28),Z3596,(R Z4140 u112 112)⟩,⟨(R u65 Z418 65),Z1765,Z3885,(R u65 Z418 65)⟩,⟨(R u7 Z723 7),Z2404,Z3971,(R u7 Z723 7)⟩,⟨Z964,Z3230,(R Z4051 u93 93),Z964⟩⟩,⟨⟨(R u65 Z70 65),Z1505,Z3665,(R u65 Z70 65)⟩,⟨Z472,(R u37 Z1907 37),(R Z3909 u96 96),Z472⟩,⟨Z778,(R (R (R Z2593 u116 116) u118 118) u122 122),Z3989,Z778⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z3339,(R Z4069 u96 96),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩⟩,⟨⟨Z164,Z1565,Z3753,Z164⟩,⟨Z509,(R u57 Z2067 57),(R Z3931 u120 120),Z509⟩,⟨Z873,(R u52 Z2666 52),(R Z4010 u112 112),Z873⟩,⟨Z1182,Z3433,Z4091,Z1182⟩⟩,⟨⟨(R u71 Z332 71),(R u37 (R u1 Z1672 1) 37),Z3824,(R u71 Z332 71)⟩,⟨Z599,(R u124 (R u108 Z2252 108) 124),Z3952,Z599⟩,⟨Z906,Z2869,(R Z4030 u120 120),Z906⟩,⟨(R u57 Z1253 57),Z3525,Z4115,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1389 u89 89) u92 92) u123 123),Z3616,(R Z4146 u127 127)⟩,⟨Z444,Z1799,Z3897,Z444⟩,⟨(R u71 Z745 71),(R (R Z2458 u44 44) u64 64),Z3975,(R u71 Z745 71)⟩,⟨(R Z991 u28 28),(R (R Z3235 u61 61) u64 64),(R Z4055 u93 93),(R Z991 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1512,Z3696,(R u7 (R u1 Z89 1) 7)⟩,⟨Z480,(R u37 (R u7 Z1962 7) 37),Z3914,Z480⟩,⟨(R (R Z808 u96 96) u112 112),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3993,(R (R Z808 u96 96) u112 112)⟩,⟨(R (R Z1128 u94 94) u118 118),Z3384,(R Z4073 u96 96),(R (R Z1128 u94 94) u118 118)⟩⟩,⟨⟨Z247,Z1571,Z3758,Z247⟩,⟨Z522,Z2117,Z3940,Z522⟩,⟨Z882,Z2757,Z4017,Z882⟩,⟨Z1197,Z3443,(R Z4096 u120 120),Z1197⟩⟩,⟨⟨(R u7 Z339 7),(R u101 (R u65 Z1698 65) 101),Z3835,(R u7 Z339 7)⟩,⟨Z626,(R u124 (R u108 Z2265 108) 124),(R Z3956 u120 120),Z626⟩,⟨Z910,(R u57 Z2920 57),Z4036,Z910⟩,⟨(R Z1309 u28 28),Z3564,(R Z4119 u112 112),(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1469 u61 61),Z3620,(R (R Z4152 u112 112) u127 127)⟩,⟨Z453,Z1831,Z3901,Z453⟩,⟨Z768,(R u57 Z2497 57),Z3981,Z768⟩,⟨(R (R Z1020 u92 92) u116 116),Z3322,(R Z4059 u93 93),(R (R Z1020 u92 92) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1556,Z3713,(R u71 (R u65 Z115 65) 71)⟩,⟨Z486,(R u101 (R u71 Z1997 71) 101),Z3922,Z486⟩,⟨(R u1 Z817 1),(R u52 Z2650 52),Z3999,(R u1 Z817 1)⟩,⟨(R u7 Z1145 7),Z3390,Z4079,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1627 u28 28),Z3763,(R u7 Z304 7)⟩,⟨Z546,(R (R Z2141 u44 44) u58 58),(R Z3944 u93 93),Z546⟩,⟨Z895,Z2811,Z4021,Z895⟩,⟨Z1205,Z3452,Z4105,Z1205⟩⟩,⟨⟨Z360,Z1727,Z3866,Z360⟩,⟨Z659,Z2330,Z3962,Z659⟩,⟨Z922,(R u57 Z2928 57),Z4040,Z922⟩,⟨(R Z1313 u58 58),Z3572,(R Z4125 u120 120),(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1473 u61 61),Z3651,(R Z4158 u120 120)⟩,⟨Z459,(R u37 (R Z1888 u5 5) 37),Z3905,Z459⟩,⟨Z774,(R (R (R (R Z2588 u113 113) u116 116) u118 118) u122 122),Z3985,Z774⟩,⟨Z1028,Z3328,(R Z4065 u96 96),Z1028⟩⟩,⟨⟨Z155,Z1560,Z3719,Z155⟩,⟨Z496,Z2028,(R Z3926 u112 112),Z496⟩,⟨(R u65 Z840 65),(R u52 Z2657 52),Z4004,(R u65 Z840 65)⟩,⟨(R u71 Z1163 71),Z3425,Z4087,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1631 u28 28) u64 64),Z3810,(R u71 Z320 71)⟩,⟨(R (R Z572 u28 28) u44 44),(R Z2191 u44 44),Z3948,(R (R Z572 u28 28) u44 44)⟩,⟨Z902,Z2824,Z4026,Z902⟩,⟨(R u57 Z1242 57),Z3505,Z4109,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z389 1),Z1755,Z3881,(R u1 Z389 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z2344,Z3966,(R (R Z703 u94 94) u110 110)⟩,⟨Z945,(R u57 Z3012 57),Z4045,Z945⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z3579,Z4134,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1364 u28 28),Z3613,Z4141⟩,⟨(R (R Z436 u89 89) u105 105),Z1773,Z3886,(R (R Z436 u89 89) u105 105)⟩,⟨(R u71 Z733 71),Z2408,Z3972,(R u71 Z733 71)⟩,⟨Z969,(R (R Z3232 u61 61) u64 64),(R Z4052 u93 93),Z969⟩⟩,⟨⟨(R u65 Z71 65),Z1506,Z3670,(R u65 Z71 65)⟩,⟨Z476,(R u37 Z1909 37),(R Z3910 u96 96),Z476⟩,⟨Z785,Z2620,Z3990,Z785⟩,⟨Z1076,Z3341,(R Z4070 u96 96),Z1076⟩⟩,⟨⟨Z181,Z1566,Z3755,Z181⟩,⟨Z514,(R u57 Z2070 57),(R Z3932 u120 120),Z514⟩,⟨Z875,(R u37 Z2716 37),Z4012,Z875⟩,⟨Z1187,Z3434,Z4092,Z1187⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u1 Z1677 1) 37),Z3826,(R u71 (R Z333 u69 69) 71)⟩,⟨Z602,(R u124 (R u108 Z2257 108) 124),(R Z3953 u112 112),Z602⟩,⟨Z907,Z2875,(R Z4033 u127 127),Z907⟩,⟨(R u57 Z1254 57),Z3545,Z4116,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1390 u89 89) u92 92) u123 123),Z3617,(R Z4147 u112 112)⟩,⟨Z450,Z1813,Z3898,Z450⟩,⟨(R u71 Z748 71),(R (R Z2460 u44 44) u64 64),(R Z3976 u120 120),(R u71 Z748 71)⟩,⟨Z999,Z3318,(R Z4056 u93 93),Z999⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1514,Z3707,(R u7 (R u1 Z99 1) 7)⟩,⟨Z482,(R u37 (R u7 Z1971 7) 37),Z3916,Z482⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z2645 u116 116) u123 123),Z3994,(R (R Z809 u96 96) u112 112)⟩,⟨(R u7 Z1132 7),Z3385,(R Z4074 u96 96),(R u7 Z1132 7)⟩⟩,⟨⟨Z261,Z1572,Z3759,Z261⟩,⟨Z529,Z2135,Z3941,Z529⟩,⟨Z884,(R Z2778 u62 62),(R Z4018 u93 93),Z884⟩,⟨Z1199,Z3445,(R Z4102 u127 127),Z1199⟩⟩,⟨⟨(R u7 Z340 7),Z1712,Z3837,(R u7 Z340 7)⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u124 (R u108 Z2269 108) 124),(R Z3959 u127 127),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z913,(R u57 Z2921 57),Z4037,Z913⟩,⟨(R (R Z1310 u28 28) u58 58),Z3566,Z4122,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1470 u61 61),Z3632,Z4153⟩,⟨Z454,(R Z1840 u44 44),Z3902,Z454⟩,⟨Z770,(R u57 Z2506 57),Z3982,Z770⟩,⟨(R (R Z1022 u92 92) u116 116),Z3323,(R Z4060 u93 93),(R (R Z1022 u92 92) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1557,Z3715,(R u71 (R u65 Z125 65) 71)⟩,⟨Z488,(R u101 (R u71 Z2000 71) 101),Z3923,Z488⟩,⟨(R u1 Z823 1),(R u52 Z2651 52),Z4000,(R u1 Z823 1)⟩,⟨(R u7 Z1148 7),Z3395,Z4080,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1628 u28 28) u64 64),Z3764,(R u7 Z305 7)⟩,⟨(R (R Z569 u28 28) u44 44),(R Z2142 u58 58),(R Z3945 u96 96),(R (R Z569 u28 28) u44 44)⟩,⟨Z897,Z2815,Z4022,Z897⟩,⟨Z1209,Z3458,Z4106,Z1209⟩⟩,⟨⟨(R u71 Z366 71),Z1729,Z3868,(R u71 Z366 71)⟩,⟨Z678,Z2333,Z3963,Z678⟩,⟨Z926,(R (R (R u57 Z2929 57) u58 58) u61 61),Z4041,Z926⟩,⟨(R (R Z1314 u28 28) u58 58),Z3574,(R Z4131 u127 127),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1501,Z3654,(R Z4161 u127 127)⟩,⟨Z460,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3906,Z460⟩,⟨Z775,(R (R (R (R Z2589 u113 113) u116 116) u118 118) u122 122),Z3986,Z775⟩,⟨Z1032,Z3331,(R Z4066 u96 96),Z1032⟩⟩,⟨⟨Z158,Z1562,Z3722,Z158⟩,⟨Z499,Z2029,Z3928,Z499⟩,⟨Z864,(R u52 Z2659 52),Z4005,Z864⟩,⟨(R u71 Z1172 71),Z3427,Z4088,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1632 u28 28) u64 64),Z3820,(R u71 Z321 71)⟩,⟨(R u108 Z576 108),(R Z2193 u44 44),Z3949,(R u108 Z576 108)⟩,⟨Z903,Z2829,(R Z4027 u112 112),Z903⟩,⟨(R u57 Z1244 57),Z3510,(R Z4110 u120 120),(R u57 Z1244 57)⟩⟩,⟨⟨(R u1 Z392 1),Z1758,Z3882,(R u1 Z392 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z2385,Z3967,(R (R Z704 u94 94) u110 110)⟩,⟨Z948,(R u57 Z3013 57),(R Z4046 u120 120),Z948⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z3589,Z4135,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1365 u28 28),Z3614,Z4142⟩,⟨Z440,Z1788,Z3895,Z440⟩,⟨(R u71 Z739 71),Z2439,(R Z3973 u112 112),(R u71 Z739 71)⟩,⟨Z970,(R (R Z3233 u61 61) u64 64),(R Z4053 u93 93),Z970⟩⟩,⟨⟨Z87,Z1508,Z3689,Z87⟩,⟨Z477,(R u37 Z1910 37),Z3912,Z477⟩,⟨Z795,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3991,Z795⟩,⟨(R (R Z1126 u94 94) u118 118),Z3353,(R Z4071 u96 96),(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨Z184,Z1568,Z3756,Z184⟩,⟨Z515,(R u57 Z2074 57),(R Z3938 u127 127),Z515⟩,⟨Z878,(R u37 Z2719 37),(R Z4013 u120 120),Z878⟩,⟨Z1191,Z3437,Z4093,Z1191⟩⟩,⟨⟨Z334,(R u37 (R u1 Z1678 1) 37),Z3829,Z334⟩,⟨Z609,(R u124 (R u108 Z2259 108) 124),Z3954,Z609⟩,⟨Z908,(R u52 Z2878 52),(R Z4034 u93 93),Z908⟩,⟨Z1288,Z3550,Z4117,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1391 u89 89) u92 92) u123 123),Z3618,(R Z4148 u112 112)⟩,⟨Z451,Z1818,Z3899,Z451⟩,⟨Z758,(R (R Z2461 u44 44) u64 64),(R Z3979 u127 127),Z758⟩,⟨(R Z1017 u92 92),Z3319,(R Z4057 u93 93),(R Z1017 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1553,Z3708,(R u7 (R u1 Z100 1) 7)⟩,⟨Z483,(R u37 (R u7 Z1973 7) 37),Z3920,Z483⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z2646 u113 113) u123 123),(R Z3995 u120 120),(R (R Z810 u96 96) u112 112)⟩,⟨(R u7 Z1135 7),Z3386,(R (R Z4075 u96 96) u120 120),(R u7 Z1135 7)⟩⟩,⟨⟨Z290,(R (R (R Z1603 u93 93) u96 96) u127 127),Z3760,Z290⟩,⟨Z535,(R (R Z2138 u44 44) u58 58),Z3942,Z535⟩,⟨Z892,Z2806,(R Z4019 u96 96),Z892⟩,⟨Z1200,Z3446,Z4103,Z1200⟩⟩,⟨⟨(R u7 Z341 7),Z1723,Z3854,(R u7 Z341 7)⟩,⟨Z652,(R (R u108 Z2271 108) u112 112),Z3960,Z652⟩,⟨Z917,(R u57 Z2922 57),Z4038,Z917⟩,⟨(R (R Z1311 u28 28) u58 58),Z3569,Z4123,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z35,(R Z1471 u61 61),Z3641,(R Z4154 u120 120)⟩,⟨Z455,(R u108 Z1846 108),Z3903,Z455⟩,⟨Z771,Z2551,(R Z3983 u93 93),Z771⟩,⟨Z1023,Z3325,(R (R Z4061 u93 93) u120 120),Z1023⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1558,Z3716,(R u71 (R u65 Z126 65) 71)⟩,⟨Z490,Z2022,Z3924,Z490⟩,⟨(R u1 Z830 1),(R u52 Z2653 52),(R Z4001 u93 93),(R u1 Z830 1)⟩,⟨(R u71 Z1158 71),Z3397,Z4085,(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1629 u28 28) u64 64),Z3789,(R u7 Z314 7)⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z2143 u44 44) u58 58),Z3946,(R (R Z570 u28 28) u44 44)⟩,⟨Z899,Z2817,Z4023,Z899⟩,⟨(R (R Z1233 u96 96) u120 120),Z3479,(R Z4107 u112 112),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z1735,Z3875,(R u71 Z368 71)⟩,⟨(R (R Z701 u94 94) u110 110),Z2340,(R Z3964 u93 93),(R (R Z701 u94 94) u110 110)⟩,⟨Z928,(R u57 Z3010 57),Z4042,Z928⟩,⟨(R (R (R Z1335 u89 89) u92 92) u94 94),Z3575,Z4132,(R (R (R Z1335 u89 89) u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1502,Z3661,(R (R Z4164 u120 120) u127 127)⟩,⟨Z467,Z1905,(R Z3907 u93 93),Z467⟩,⟨Z776,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3987,Z776⟩,⟨Z1041,Z3333,(R Z4067 u96 96),Z1041⟩⟩,⟨⟨Z159,Z1563,Z3724,Z159⟩,⟨Z500,Z2031,Z3929,Z500⟩,⟨Z865,(R u52 Z2660 52),Z4008,Z865⟩,⟨(R u71 Z1174 71),Z3430,(R Z4089 u112 112),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z322 71),Z1659,Z3822,(R u71 Z322 71)⟩,⟨(R u108 Z579 108),(R Z2195 u44 44),Z3950,(R u108 Z579 108)⟩,⟨Z904,(R (R (R Z2856 u117 117) u120 120) u127 127),Z4028,Z904⟩,⟨(R u57 Z1245 57),Z3522,(R Z4113 u127 127),(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z398 1),Z1759,Z3883,(R u1 Z398 1)⟩,⟨(R u7 Z707 7),Z2388,Z3968,(R u7 Z707 7)⟩,⟨Z952,(R u57 Z3014 57),(R Z4049 u127 127),Z952⟩,⟨Z1341,Z3591,(R Z4136 u120 120),Z1341⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2214093 ok2214093)
