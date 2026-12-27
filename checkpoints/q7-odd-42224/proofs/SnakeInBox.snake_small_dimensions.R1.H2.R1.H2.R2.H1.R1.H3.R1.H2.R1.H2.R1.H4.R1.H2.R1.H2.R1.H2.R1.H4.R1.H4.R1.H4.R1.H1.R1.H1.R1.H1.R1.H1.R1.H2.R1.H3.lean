import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2479626 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1062946280693907596) (lf 68725718556701) (lf 572024230268092478)) (node (lf 99516339626131) (lf 106115288719513) (lf 1876069) (lf 1376296)) (node (lf 121506840682645) (lf 55531042086981) (lf 16040943787) (lf 116559775957036)) (node (lf 100616656707747) (lf 114912724066449) (lf 132507192107217) (lf 139652204838996))) (node (node (lf 92919001325701) (lf 1369155863667154988) (lf 121510330736797) (lf 141304224555201)) (node (lf 118208171548823) (lf 1532074) (lf 131407277777063) (lf 92369177608216)) (node (lf 53328528777241) (lf 15436677319) (lf 110016382146554406048989228) (lf 126455917625396)) (node (lf 57177826205732) (lf 50583239802948) (lf 1007715) (lf 131956831289446))) (node (node (lf 112710479126669) (lf 132504104607889) (lf 123710025162911) (lf 3260715)) (node (lf 101715094462601) (lf 35738221912093) (lf 7047274537) (lf 98966515908636)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 139104127393965) (lf 109963645616186)) (node (lf 163831125213227) (lf 122060220711062) (lf 974935) (lf 163831125213227))) (node (node (lf 14027202705) (lf 1499191) (lf 53332488618016) (lf 3342667)) (node (lf 102814874558611) (lf 35738221944865) (lf 128108608430249) (lf 102265856147496)) (node (lf 95119098552483) (lf 14027432077) (lf 140203907735727) (lf 138551351017536)) (node (lf 33538393350181) (lf 6241869907) (lf 68727732019261) (lf 33538393350181)))) (node (node (node (lf 10000343173) (lf 11879702695) (lf 123709890978005) (lf 17181958366)) (node (lf 117108525703317) (lf 101716973658265) (lf 59930162274341) (lf 1523770)) (node (lf 990879889489084564) (lf 112713432342661) (lf 68727060930667) (lf 126455380754476)) (node (lf 127005875314855) (lf 132506252353737) (lf 141303419347121) (lf 131955757547606))) (node (node (lf 110511187435657) (lf 106114751783081) (lf 8265136760400524181660) (lf 1157564759124213952)) (node (lf 819742003801809042) (lf 35738222026805) (lf 130857454854310) (lf 102264782405656)) (node (lf 1297089473536073756) (lf 6979919940) (lf 139104127639781) (lf 102266795671606)) (node (lf 101716705222823) (lf 14832836821) (lf 811059) (lf 139654083887216))) (node (node (lf 1433745) (lf 8855301943827363070096) (lf 140202699612319) (lf 3326257)) (node (lf 119309428072601) (lf 68723570810925) (lf 7047258185) (lf 109961632350236)) (node (lf 123708011454609) (lf 1925325) (lf 9298226494919463764140) (lf 125356808634426)) (node (lf 102816082665643) (lf 123709622509769) (lf 8523800631) (lf 102816082665643))) (node (node (lf 10403111059) (lf 7919353911) (lf 123710025212065) (lf 3277149)) (node (lf 120409073901723) (lf 35738154827808) (lf 132506789159081) (lf 117659019165736)) (node (lf 125905692565667) (lf 15906611405) (lf 140203773452463) (lf 123158724870216)) (node (lf 2213825486369090469900) (lf 14967070875) (lf 68727664771132) (lf 2213825486369090469900)))) (node (node (node (lf 11074117765) (lf 16040452263) (lf 121510733455517) (lf 141304359002353)) (node (lf 99516339626117) (lf 833265998702641304) (lf 486445941139210276) (lf 1753174)) (node (lf 10805829787) (lf 125907840311429) (lf 68727060930661) (lf 100067638165556)) (node (lf 819750800968704162) (lf 1008921229187940496) (lf 8892402629997261095088) (lf 126458870415456))) (node (node (lf 900803498022609028) (lf 97318390276241) (lf 1826911) (lf 3326221)) (node (lf 2147688468) (lf 33539064504365) (lf 62129454243941) (lf 117657945423896)) (node (lf 106113677910169) (lf 128106595147973) (lf 132507057823949) (lf 117659958689846)) (node (lf 97318121808009) (lf 7919558738) (lf 2072789) (lf 97318121808009))) (node (node (lf 10805715085) (lf 1482805) (lf 1144036915530088606) (lf 3350935)) (node (lf 7969822190145161576596) (lf 35738356244535) (lf 7584161833) (lf 125354795368476)) (node (lf 11476983971) (lf 5436448837) (lf 69826572574823) (lf 139650460008506)) (node (lf 129205167038635) (lf 123709622493337) (lf 8523849851) (lf 129205167038635))) (node (node (lf 46731190542357) (lf 12349530262) (lf 8302034753247350751392) (lf 3309933)) (node (lf 1286173) (lf 106115221553312) (lf 1925227) (lf 131952670539816)) (node (lf 99517145063557) (lf 1712209) (lf 62129856946225) (lf 138551887888456)) (node (lf 97318390292621) (lf 68725987057755) (lf 17249050845) (lf 97318390292621)))) (node (node (node (lf 13221798021) (lf 62125695672361) (lf 139103322218701) (lf 141304358904001)) (node (lf 87421443301523) (lf 4501284810151336230954) (lf 531485236149411938) (lf 1966192)) (node (lf 14966579355) (lf 1026937276696404100) (lf 62129722466349) (lf 116560312827956)) (node (lf 3221561380) (lf 1744981) (lf 1007735) (lf 126459138850916))) (node (node (lf 147339658625037) (lf 132503030833297) (lf 123710025195735) (lf 3277089)) (node (lf 88520954929301) (lf 68723570860061) (lf 7584161895) (lf 138548666662936)) (node (lf 106113677893785) (lf 119310502109321) (lf 132507057627309) (lf 131953610063926)) (node (lf 8560118005452542083208) (lf 999917878962077846) (lf 1745077) (lf 8560118005452542083208))) (node (node (lf 11879456905) (lf 32988906012692) (lf 53332689952801) (lf 3195211)) (node (lf 1269787) (lf 1581121) (lf 128108608659657) (lf 139648446742556)) (node (lf 55528357437477) (lf 7315628109) (lf 140203907735787) (lf 123158187999296)) (node (lf 1053937981860438178) (lf 1008925627905638552) (lf 8523833451) (lf 1053937981860438178))) (node (node (lf 1243039678521868309) (lf 106115288719541) (lf 9445746396616225063072) (lf 3187075)) (node (lf 121506840682651) (lf 1153027619828400288) (lf 7449960547) (lf 100067101294636)) (node (lf 125905692565637) (lf 1513271052884082760) (lf 508967238012370992) (lf 125358553464916)) (node (lf 97318390243469) (lf 53332555767837) (lf 69826438225983) (lf 97318390243469))))) (node (node (node (node (lf 1335429) (lf 1062944631225090188) (lf 68725718491165) (lf 572022031244836926)) (node (lf 117108525670547) (lf 101717107875993) (lf 59930162520133) (lf 1409068)) (node (lf 121506840682637) (lf 1459212463857270853) (lf 130857723322538) (lf 117659287601196)) (node (lf 127004935774371) (lf 132506252353741) (lf 132507192107185) (lf 123159664394326))) (node (node (lf 110511187370117) (lf 97318524526761) (lf 139103053717661) (lf 141303419248833)) (node (lf 118209782161559) (lf 1532058) (lf 128108608413863) (lf 94568200896536)) (node (lf 53330676293661) (lf 15436792007) (lf 132507057873125) (lf 131953475846196)) (node (lf 97318121824421) (lf 50583239802900) (lf 1007699) (lf 138553901154406))) (node (node (lf 95118293049477) (lf 7084346957107568115856) (lf 140202833862815) (lf 3326251)) (node (lf 119307280507017) (lf 68723839311917) (lf 7584161893) (lf 100066027552796)) (node (lf 106113677861009) (lf 8560262142083443753096) (lf 9298240007368016167116) (lf 116560715481146)) (node (lf 163834346438699) (lf 123709622509781) (lf 974903) (lf 163834346438699))) (node (node (lf 7674638256168252833928) (lf 64875347238962) (lf 123710025212121) (lf 3178833)) (node (lf 120407060603027) (lf 35738289143856) (lf 132506789388489) (lf 105564391079976)) (node (lf 99517145063587) (lf 14832738501) (lf 140203773485287) (lf 139650862661696)) (node (lf 59926672416805) (lf 4501428942933745877018) (lf 68726792364093) (lf 59926672416805)))) (node (node (node (lf 11074084997) (lf 16040468655) (lf 139103322218715) (lf 140754603065566)) (node (lf 99516071190661) (lf 106115288604825) (lf 486445941139456068) (lf 1572928)) (node (lf 990879889489084556) (lf 125908377215173) (lf 68726792478821) (lf 131952938975276)) (node (lf 100617059360931) (lf 123709085524113) (lf 132507057660081) (lf 138552827412566))) (node (node (lf 110512261177481) (lf 132503030849705) (lf 9298167940976811344028) (lf 3187075)) (node (lf 963857191877664914) (lf 35738222026797) (lf 127558852591782) (lf 105563317338136)) (node (lf 88521357631641) (lf 6979977289) (lf 130307900350637) (lf 105565330604086)) (node (lf 97318121824393) (lf 990910679573102740) (lf 679987) (lf 139654889193596))) (node (node (lf 1433759) (lf 3691421747) (lf 140202699579551) (lf 3244349)) (node (lf 119309428007049) (lf 68723570810909) (lf 7047258153) (lf 116558702215196)) (node (lf 8265006124671624773776) (lf 1925339) (lf 9298240007367613317292) (lf 126456320278586)) (node (lf 129204361732267) (lf 123709622509721) (lf 7986798679) (lf 129204361732267))) (node (node (lf 84672462880915) (lf 101717107859607) (lf 123710025113761) (lf 3211615)) (node (lf 120409073868947) (lf 106115288670369) (lf 1080992019110461608) (lf 123156577386536)) (node (lf 99517413531813) (lf 14832738445) (lf 1080995317913796782) (lf 125357748158536)) (node (lf 3984766962290204688396) (lf 122060556427418) (lf 563017030879117372) (lf 3984766962290204688396)))) (node (node (node (lf 13221601413) (lf 1071953480082866342) (lf 139103053766813) (lf 141304359002337)) (node (lf 117108525670533) (lf 864792845361676440) (lf 1062977070777794724) (lf 1835104)) (node (lf 10805829783) (lf 1026937276964864197) (lf 62129722662957) (lf 102266661453876)) (node (lf 1035923583082487970) (lf 1080978823225868432) (lf 9445818464107209818288) (lf 131956428636256))) (node (node (lf 900812294115631236) (lf 132503030833321) (lf 69825498701915) (lf 3227925)) (node (lf 204820) (lf 33539064504349) (lf 7047274597) (lf 123155503644696)) (node (lf 123705863954585) (lf 110514274869385) (lf 132507057823917) (lf 123157516910646)) (node (lf 6789194545579406164104) (lf 7919616087) (lf 2072757) (lf 6789194545579406164104))) (node (node (lf 11879456909) (lf 29140480991253) (lf 1843297) (lf 3178821)) (node (lf 7969822186296669536392) (lf 69823350956091) (lf 62129453998121) (lf 126454307012636)) (node (lf 93469629776035) (lf 6241787981) (lf 1648379043718709350) (lf 109964048269376)) (node (lf 129205167055019) (lf 119311307448473) (lf 8389615723) (lf 129205167055019))) (node (node (lf 46732801155093) (lf 101167352037526) (lf 9445746397716005191840) (lf 3211631)) (node (lf 51129505521685) (lf 140750441873584) (lf 7449976939) (lf 138549740404776)) (node (lf 125906229469349) (lf 53331750395977) (lf 62129722499121) (lf 139651399532616)) (node (lf 95119232770189) (lf 68725718605909) (lf 16980484317) (lf 95119232770189)))) (node (node (node (lf 7231862348606289805445) (lf 62126769446957) (lf 123709890863261) (lf 141304358772929)) (node (lf 100615582834835) (lf 4501284810151336230938) (lf 64878166204514) (lf 2064508)) (node (lf 999887088878043286) (lf 1026937276964839556) (lf 68726792429645) (lf 117659824472116)) (node (lf 57177826205732) (lf 51132995624981) (lf 974947) (lf 131956697071716))) (node (node (lf 86321394720901) (lf 106114751733905) (lf 140202833862875) (lf 3326241)) (node (lf 101715094462613) (lf 35738221977645) (lf 62129454243913) (lf 139648178307096)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 139104127590605) (lf 138550679928886)) (node (lf 8560118009301034123400) (lf 122060287959190) (lf 138553767657652) (lf 8560118009301034123400))) (node (node (lf 14026940553) (lf 29140413874196) (lf 53332622934096) (lf 3244363)) (node (lf 87421711769747) (lf 35738356260913) (lf 128108608659625) (lf 94569274638376)) (node (lf 55528894308389) (lf 14027432133) (lf 132507192090799) (lf 125357211287616)) (node (lf 1053944579064422562) (lf 977398781112287384) (lf 8523833435) (lf 1053944579064422562))) (node (node (lf 86321931657363) (lf 101717107974313) (lf 6913040483) (lf 3219847)) (node (lf 86322065875085) (lf 1153027619828400288) (lf 4501501009324950700074) (lf 102266124582956)) (node (lf 8412526040113757855906) (lf 1513271053890756684) (lf 508966138500743216) (lf 126458065109076)) (node (lf 792728653582860428) (lf 68725987057741) (lf 572024230805094494) (lf 792728653582860428))))) (node (node (node (node (lf 1335443) (lf 1062946280693858444) (lf 105180088500219139439820828) (lf 140754603065566)) (node (lf 86321931657349) (lf 106115288703145) (lf 59930162520101) (lf 1474612)) (node (lf 121506572181645) (lf 1459221259950293061) (lf 1941613) (lf 123156845821996)) (node (lf 100617059377319) (lf 123709085556881) (lf 132507191877809) (lf 125358687682646))) (node (node (lf 110512261111941) (lf 106114751783085) (lf 139103053652125) (lf 1157564759124345056)) (node (lf 118209782145171) (lf 12550750362) (lf 131407143297191) (lf 98966247473176)) (node (lf 53330676293657) (lf 1646665) (lf 139104396091627) (lf 138550545711156)) (node (lf 101716168335525) (lf 46734747664404) (lf 1007667) (lf 139653412798566))) (node (node (lf 112711552966797) (lf 8855301943827497320616) (lf 140202699612375) (lf 3211569)) (node (lf 101715094446217) (lf 68723839311901) (lf 62129454227529) (lf 102265050841116)) (node (lf 123705863905425) (lf 181426532859980) (lf 9298240007368016167084) (lf 117660227125306)) (node (lf 163834346553387) (lf 119311441764553) (lf 8523800679) (lf 163834346553387))) (node (node (lf 10134659219) (lf 64875347238962) (lf 123710025212113) (lf 3211601)) (node (lf 120409073885339) (lf 35738289143840) (lf 132506789388457) (lf 109962437656616)) (node (lf 125905424130211) (lf 15906480325) (lf 131407411994799) (lf 116561655005256)) (node (lf 59927477755949) (lf 14967087323) (lf 68727664902236) (lf 59927477755949)))) (node (node (node (lf 13221568645) (lf 11745452199) (lf 123709890977949) (lf 140754603065566)) (node (lf 117108257235077) (lf 864792845495992488) (lf 486445941139456036) (lf 1638472)) (node (lf 990878240020267148) (lf 117111478853765) (lf 59930565189677) (lf 138550008840236)) (node (lf 127005875298467) (lf 132505178546321) (lf 9445818464107210014928) (lf 139652339056726))) (node (node (lf 110512261243017) (lf 132504104607919) (lf 9298154428528259072156) (lf 3285391)) (node (lf 963870386419851410) (lf 35738222026781) (lf 130857387475110) (lf 109961363914776)) (node (lf 106113677910173) (lf 57179973951556) (lf 139104127639725) (lf 109963377180726)) (node (lf 101716168335497) (lf 1761367) (lf 549504032302579762) (lf 101716168335497))) (node (node (lf 11678236816) (lf 3959857203) (lf 1008928926708973726) (lf 3277117)) (node (lf 6789122479188201341064) (lf 68723570745373) (lf 57731139051561) (lf 117658213859356)) (node (lf 11208532131) (lf 15705260236) (lf 1957999) (lf 131953878499386)) (node (lf 102815948431523) (lf 119311441666201) (lf 7986798647) (lf 102815948431523))) (node (node (lf 1220629) (lf 101167352037526) (lf 123709890896033) (lf 3318163)) (node (lf 981871590655615122) (lf 141300197695665) (lf 1049465172316979368) (lf 125355600674856)) (node (lf 95119098552453) (lf 15906480269) (lf 1974385) (lf 126457259802696)) (node (lf 3984766962290204639244) (lf 1810525) (lf 68726725247036) (lf 3984766962290204639244)))) (node (node (node (lf 11074183301) (lf 1450033) (lf 123709890928845) (lf 141304359002305)) (node (lf 117110136348821) (lf 1531963) (lf 1892455) (lf 1867876)) (node (lf 14966595743) (lf 954875284611965060) (lf 68727060930637) (lf 105565196386356)) (node (lf 1035927981531652258) (lf 5839167571) (lf 9445818464106941382832) (lf 138553498501216))) (node (node (lf 900812294652502148) (lf 106114751766673) (lf 69825498701911) (lf 3326229)) (node (lf 262169) (lf 68723570860085) (lf 57731273498697) (lf 125354526933016)) (node (lf 123708011454623) (lf 119310502125705) (lf 139104396091597) (lf 125356540198966)) (node (lf 8560118009301034123428) (lf 122610110881943) (lf 1876181) (lf 8560118009301034123428))) (node (node (lf 14026940557) (lf 33538661720085) (lf 53332690051153) (lf 3227973)) (node (lf 7969822190145161576584) (lf 69823350956087) (lf 7047028777) (lf 131951865233436)) (node (lf 1351717) (lf 6241755205) (lf 1648386740367253610) (lf 116561118134336)) (node (lf 129205167022243) (lf 123709622395033) (lf 8389615707) (lf 129205167022243))) (node (node (lf 46732801187861) (lf 101167352037526) (lf 9445746397716005126304) (lf 3285391)) (node (lf 88521223397525) (lf 140750441873568) (lf 7315742819) (lf 139649252048936)) (node (lf 125905424130181) (lf 62128917192781) (lf 508967238281003088) (lf 117661971955796)) (node (lf 130303739125925) (lf 68725718605853) (lf 140754468831452) (lf 130303739125925)))) (node (node (node (lf 84122371432581) (lf 62126769446953) (lf 139103322218653) (lf 141304224686305)) (node (lf 118207768879251) (lf 4501284810151336165402) (lf 64878568865895) (lf 2080894)) (node (lf 1318945) (lf 127008023060679) (lf 68726792429613) (lf 123157382692916)) (node (lf 6979657764) (lf 46734814781461) (lf 974931) (lf 138553766936676))) (node (node (lf 95117487743109) (lf 132504104607913) (lf 123710025195679) (lf 3227941)) (node (lf 88520954929289) (lf 35738221977629) (lf 62129454243881) (lf 92369446043676)) (node (lf 106113677893777) (lf 8560226109437932765320) (lf 139104127590573) (lf 139650191573046)) (node (lf 8560118009301034107016) (lf 118761685827734) (lf 1040503) (lf 8560118009301034107016))) (node (node (lf 11879587985) (lf 32988905898004) (lf 53332622934048) (lf 3260747)) (node (lf 102815008792731) (lf 35738356260897) (lf 132506789404873) (lf 98967321215016)) (node (lf 55528894341157) (lf 14832771277) (lf 140203907735783) (lf 126456722931776)) (node (lf 1417261) (lf 1794139) (lf 8523833403) (lf 1417261))) (node (node (lf 99516071190675) (lf 101717107974297) (lf 7181475939) (lf 1245208)) (node (lf 121506572230805) (lf 1613893) (lf 16040960235) (lf 105564659515436)) (node (lf 8412526037914533249156) (lf 123709085556937) (lf 132507192107241) (lf 131955623329876)) (node (lf 1062946280693907620) (lf 68725987057693) (lf 572024230805094462) (lf 1062946280693907620))))) (node (node (node (node (lf 10872832132) (lf 11879702699) (lf 105181121531399715726917660) (lf 17181958382)) (node (lf 99516339658901) (lf 106115288703129) (lf 59930430971941) (lf 1490998)) (node (lf 720662262378037388) (lf 125907840344261) (lf 62129722712165) (lf 125355869110316)) (node (lf 127005338443943) (lf 132505178579089) (lf 141303419347177) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 132503030849709) (lf 9298167940976811344076) (lf 1157564759124345024)) (node (lf 118209782210711) (lf 12550750362) (lf 130857454854342) (lf 100065759117336)) (node (lf 1297089471455658008) (lf 57179973951556) (lf 132507057873069) (lf 139650057355316)) (node (lf 92919941079177) (lf 50583239688212) (lf 811091) (lf 138554572243056))) (node (node (lf 1302673) (lf 8855234388183685070992) (lf 122610245099679) (lf 3260721)) (node (lf 119309428007061) (lf 33538661785629) (lf 62129454227497) (lf 105563585773596)) (node (lf 123708011454617) (lf 1794253) (lf 8855504637150434525356) (lf 123157785346106)) (node (lf 96218878664867) (lf 119311441764505) (lf 8523800663) (lf 96218878664867))) (node (node (lf 10403094675) (lf 7919296562) (lf 141302345490653) (lf 3195229)) (node (lf 102815008776339) (lf 35738289045536) (lf 128108474212521) (lf 116559507521576)) (node (lf 99517413499043) (lf 13758931085) (lf 140203773485231) (lf 117661166649416)) (node (lf 59927477723173) (lf 14832853147) (lf 68727664902204) (lf 59927477723173)))) (node (node (node (lf 10000375941) (lf 16040452267) (lf 139103053766869) (lf 17114710238)) (node (lf 117110136316053) (lf 864792845495992472) (lf 468429893160960036) (lf 1736788)) (node (lf 990879889489035404) (lf 125907571875973) (lf 68726792478765) (lf 139649520484396)) (node (lf 127005875364007) (lf 132506252353681) (lf 9445818464107210014896) (lf 125359358771296))) (node (node (lf 756688309946753156) (lf 106114751766697) (lf 9298167940976408625308) (lf 3350935)) (node (lf 1253401) (lf 68723839311931) (lf 1908841) (lf 116558433779736)) (node (lf 123705863954589) (lf 114912455614661) (lf 139104396091621) (lf 116560447045686)) (node (lf 128105521160359) (lf 64877494984786) (lf 2072805) (lf 128105521160359))) (node (node (lf 9731940489) (lf 3959873587) (lf 1144037465621479582) (lf 3326269)) (node (lf 7969714099905612644488) (lf 95507501207548606221221916) (lf 7584161865) (lf 123155772080156)) (node (lf 11476967587) (lf 1679437) (lf 69826572574827) (lf 138550948364346)) (node (lf 129204227498147) (lf 123709622493385) (lf 7986667575) (lf 129204227498147))) (node (node (lf 29139004497941) (lf 12349530278) (lf 9445746397716005191888) (lf 3244397)) (node (lf 981886983952621714) (lf 141300197695649) (lf 1080992018976014504) (lf 126455112319016)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 62129856946257) (lf 131954818023496)) (node (lf 97318390292645) (lf 53332555817045) (lf 17249050861) (lf 97318390292645)))) (node (node (node (lf 13221666949) (lf 35737416605737) (lf 123709890928797) (lf 141304358904033)) (node (lf 7822230218758660702340) (lf 34638710399003) (lf 531485236149411938) (lf 1884262)) (node (lf 10671579287) (lf 1026932878649892996) (lf 68727060930605) (lf 109963242962996)) (node (lf 1384489) (lf 6107603027) (lf 9445818463007429755056) (lf 139653010145376))) (node (node (lf 1155085) (lf 132504104607917) (lf 1576312652513886294) (lf 3211553)) (node (lf 2147688468) (lf 68723570860077) (lf 57731273498665) (lf 131951596797976)) (node (lf 88521223381137) (lf 128106595147913) (lf 139104396091565) (lf 126456051843126)) (node (lf 8560081976655523119240) (lf 122060287959238) (lf 1876149) (lf 8560081976655523119240))) (node (node (lf 10805715081) (lf 32988906012708) (lf 53332690051105) (lf 3162443)) (node (lf 7969822190145161560200) (lf 69823216705591) (lf 132506789404901) (lf 138548935098396)) (node (lf 29140078370853) (lf 7315497029) (lf 132507192090855) (lf 117660629778496)) (node (lf 837765199746654370) (lf 1008925627905638600) (lf 8389615675) (lf 837765199746654370))) (node (node (lf 1243022086335823893) (lf 12282282134) (lf 9445746397715736690848) (lf 3252619)) (node (lf 88521223397517) (lf 140750441808032) (lf 7315742763) (lf 98967589650476)) (node (lf 99517413499013) (lf 62128917192777) (lf 508967238281003056) (lf 123159530176596)) (node (lf 130303739125901) (lf 68725987057749) (lf 2089087) (lf 130303739125901)))) (node (node (node (lf 92918464454789) (lf 1369155862660481064) (lf 139103053717709) (lf 141304224686273)) (node (lf 100615985504407) (lf 12550750362) (lf 131407277777095) (lf 85772107743256)) (node (lf 35736342732825) (lf 14362935495) (lf 68726792233005) (lf 125356405981236)) (node (lf 6979715113) (lf 51132995510293) (lf 974899) (lf 139653278580836))) (node (node (lf 95118293082253) (lf 132503030800529) (lf 140202833862871) (lf 3244331)) (node (lf 119307817394327) (lf 68723839311925) (lf 7047274569) (lf 94568469331996)) (node (lf 123705863938193) (lf 8560262138234951729288) (lf 130307497500845) (lf 105565599039546)) (node (lf 1400875) (lf 999917878962077846) (lf 974951) (lf 1400875))) (node (node (lf 14027071633) (lf 101167217803412) (lf 53332622835744) (lf 3293515)) (node (lf 120407194837147) (lf 35738356162593) (lf 132506789404841) (lf 100066832859176)) (node (lf 1315079681447624741) (lf 15906513101) (lf 132507192058031) (lf 131954281152576)) (node (lf 26941055131685) (lf 6376104027) (lf 2072701) (lf 26941055131685))) (node (node (lf 117108257235091) (lf 106115288719529) (lf 7181492323) (lf 1277980)) (node (lf 121506572230797) (lf 55531042054213) (lf 15906726059) (lf 109962706092076)) (node (lf 8412526040113757855876) (lf 132505178579145) (lf 141303419363565) (lf 138552693194836)) (node (lf 8707655931444491223180) (lf 68725718556749) (lf 572024230804963390) (lf 8707655931444491223180))))))
set_option maxRecDepth 524288 in
private def p2479626 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd320d7c23d0c2e25ec23483e508860be4026856110c6164c0d7889f042525ee30b860d047a185c2b087cb05ed25e630b84650c1125de03a88e092e30b24395824b12e21b1c4bac07504b125c6217841b081a0d342ac824b0c2e1f4c3ad84e512db148c4b5c58d12c71194302442f92820b241f6894d12c625ac21786e309ca253c4ae815505fa245c249442f8bbe0e641f6894d085e25b44b88973929a1a024b8c61912dd25b630c86a1047a0bda305c8170d5110be30c842b027a04b409c86a1047a013421785610a62109c1f2860a92d7258c1f68941059225b44b8896b0d6925c630c83ed129a177c1cc842b059204e42f6851d0dda25be145823d05f125b6164875b12d705744a7496992ca1d7a4b3c6b712cb145c2f6496387da0b244b0c5ed12bf145c34c495d8bd2256e2d183a092b30e541d849578a3a145c3cd49558696109a4a9c027009925461bb857a929f217c12b494d8592217c3eb494b82ae23fa4a4c5c304cd10be02685610b1e164c271835d072110ae21783470855251e2cf8258928b17442f4494385920fb42d5494187da0b2403985aa927f217c12c493d8a02076249dc1d1069924e60b081cd03f5054e0e68152926f03840844935830e157c25449338ba217fa498c03f1261219642d8865126304dc08746558cee1952497c02d037524b61fb8905125717b42f28255116924a62ae84a6902309fc4084927845e0bca492c0750b5716ac12c492387fa17a2490c28504bd247e15f87628cc319841a2491d80e6096248dc15b1233131c0d049178a0a17b248ac24d05520962489c24b04cd0cd61dd83350781205e15a881692230abc3dd490f80e602da486c085121701ec00349098b4a17aa483c02d067d24161fb83a292070c7425349018b460e8a47fc24b114123f60ad881291f70ad43e148d985fe236247cc25b0b5716ac1d148f781ba0a7a47ac23511e7089402648f180da0962477c21705d123b617e832880cf019c07748eb823203ba474c5411171239e0c4826e91cb048c17448e38b4e1232470c3950745237e03888c891bb029413948db8b861cf232dc65b0689236623d848a91af028c1de44c585fe131424848d5824a02c2469c07511a30fe446648cf891e169c1d248cd85fe0e9a465c0a304e1232609080b68f4b16fc3d248c781460a0c13848c580e60e92461c21505e1230611e8596917f02f40d9400f8612003c1b748bd830209ba45dc2ab05c51976334862d868a18b432e48b9808a081245bc5eb116b168424648b1856222c2459c1d1040522c612687d682cb05d40b248af89a622b61bb832a9157028c13948a9863a136425548a7891a16842f348a5896e066a451c44310fd05fe039825c82f705ec001817e91430b2412b489f86d213fc1a6489d828608ec14582f8913714442f3489980ba013244bc17902d2001a44ac55d094e181421f831e912715742ca889190fe110c306488f860e0d32446c5250b19222e2ab84a6911310e41db4887813e0132442c15504ad220e115804c91030624255430d80460c3419f487f848208b4026487d8a4a21ee29a834c90f30174105804c8cf317942d185d50ba60e8432bc345060a195c33c86528c5718ac32b834490ef028c40e4875849a0aa412b487388f61232438c32309c20c7a437c5d10bcd21b627984f9091521ae08c83e9089d21a61ca83ae90cf04ac026460384b216ac1d246018c0616643004865807e216a431c56104561652132c5c905ae0992430c24b0dbd217e2d285e890bb1104026485b90ae210a42cc0dd0545215e0e482a090ab07244204815850a2052429c5510ae9214618e83c0909f0724026484d81c201aa425c659068921263ca82c30e09211e3098845887e1822421c2a310830374026483f839a0a9a41ec0e5069918be317866089ef10d42ff422382220a8a0f6c223009907160f481ed09ee071241dc41d027620e61c483d508f120de15d82a90df520d60dd814d037920ce1fb846090630614026482f857e1ae2416c1cd03f920ae11581ba90530aec15f870c904f08cc0b781bc904b08cc29b8596904705ac11981bc904306240dc481f8aba181a40ec31d0779206e2e8851d0bcd20660c08006902f175c2f44815845e05ac0de48138496096a408c18504d9203e114818503752036114804c82cb0594003480b8a6608dc1c486230b2d202618e84aa900f0fe41d34805900a08bc119875e900b1bf411e870a90070f4c03f80d290030a2414587148fff0e241a046418cea19023fec71f09c61c8a3fdc6e3028e1baa3fcc28705121b8a3fbc5b30b721dfa294c5290a751fd616b85fe8fe719ec32c47f187f2048c22e47ef89b612a23f6c4310bf514ee29d834c8fd7106c206834c8fd310042f447e789821db23f2c5cd09321f8e2d482668fc3093c13347df87da17923eec03f04091f6e098814300991f661fe845c8faf055c12b47d5807e018a3e9c2c90fa3057412b47cf82a206523e6c5a109311f2e09a814900991f2623d84988f8f092c13147c582b6095a3e1c24d04b1076e1028201029e076a3e0c41506991efe09282e48f7b0a14179441f84960962207c40f083e0d323ddc5d70bcd1ee612782648f6f102c1a647b5827e04bc026417182c605c400347b389be06240dd47b188261ebe212834c8f5b1eb43cc84b90f351eb626184b30f41) (q (ReplayFast.packedGroup 6 0x94409e8235007e265427c4587835e1a0c2ef83990d16228c2c3866f044a26624cbc997009926661f688170bbe0e64215804d0d12265e06e82a5039a07c448681068f97205c394466f8bbe0e6434585871146177c1cc80fd07da263a2c3c5df073210ac4518235005200fc27cc06306ba109c1f381070bbe0e64082842a81830fb41cc85df04a21f2c21580c10b0e08dc27c89950bbe0e64215823707da094446d810509d2137444a82910cde18641794995827a00ac14882f0931f205c34445878df21a8c039881302aa0e8c1d385a305fa179428284890e0e138c24944f98f9603042ef83990856094411b84f9131e0a4417982f1020604042c349938a0a08122c3c2370732177c44a823707da236c2c3820502aa205c47c80730d51263e2ef8399085613e411b84e911b7177c1cc842b07da205c08288950d521ca4039881307460e9c0aa85a305fa1794282848909261d2244ac42b130e03e4096804d10bb0724152410587da01b408288f9074605542d182050acb14142f244f9846e04f43ea44f58b7a236a060c5df07321f2c21583ed131e13e437c88170df6030442c887e818b056c38340c18bbe0e6421583ed0b86205c37d897f084e0dac12588a3064a0bdc17884f50c3203040628703020e21ac19a44f98f96263c014802d0bbe0e6445180af0ada0c941f6823705ee03f430c856509f22254337c8170e8e1ca437087510e9617444a284c10bca17840ce85050e92055412a84e310ba0e9a27cc8170e521d444308745049617442fd83950bca16b427c866e931f263c37c89918b86244a27ac56d072a0bdc30c870f0ba213d24c7c7cb0bbe0e64451823708561f5407e80af05ee18642b2898d87da262e40b883f92261ca207ec42b130e01ec07e8085107e001a4c3c97f130e0da4213489589ba225227ac5e50b5a13d433749898e8e1ca42f08748930f10ac4bf842706d6041c4c2c855040125fe1f382a2912317042e1873090c31d1c3a884350e891f561c687d48f970e643e58861112208dc311825105220bca4bec5390b25224611b86230bbe228c17b442d80c60dac01f842c90c309442ef839909d2202c2dd47cb8f961c3c37c824b0b7a17441c486230ada0c941f6894505961afc0a087eb0bca13c43378703079211dc220889c8cdf0e5445585ad06ae120c29083050caa19ba3e5c62307da1f2c4308709112225ac35f47cb8c4608dc3e582f692ef13742ae859492db1b0c4b5c2cb124922461c4840d0fd61564448894b0b2612bc27484e30a0a1b6c383815b10e52506078842c8f9711a43e585610c1924b618e83b691570e541d0485d85fa124a07fc0ff054d17862e1824b10ba178440983a7074612242d185e490bb17b44ae848904ad178612a839d125a0e842f084830b590e762d3839d091d10be0b78492835f06bc4a0842f0d160fb442e82c9128922161f6894490bb22141f686bb0ee6217439e894d05021bd42ef8399114608f4178483184e209bc04f883090bb0b24125895d05fa0bfc3cf85ed0fae228428286f502aa139424945658b7a17042e187a50d761e3439e84dd079a225418e80a30aca0a0445583bf0052063c42e488585920fb442f85e90bda174428e86bb0f3e138c3eb86f5051600b411e8885037925961ca886292c70614137494b8b2a165c484c36909fa0d32451c139028e10aa217c1af05920fb421789450f51227e2a685fc912b0f3418e87ed084e0f941db47a58b7a1e92431c435075d15961ea831d11121fb41a08903069a11941c5856512fa0efa3f6c36306ba0cea3e9c54d0fd910be1f682c912c906be16483ed035e227c21787d31296259437847fb8c3621123e9c2c912ca1ce2217c42f12ee186c44f81af12821f4c1c487fb1142092c353814707aa11dc221889c8ff70e2430d845302ae250c35087fb09c60f5445184770b2a165c1f2886290c3137444a47d385920fb43e98861128623fc39a851d1212095a4a1c15d02ae1bb244ac55d0c36258c44948618c36135c44a47d390c2250c03a87d309da25b412586a7028e25aa4b6c61b05921f5c4bf85230c1a186c232844310fe164a4b5c61b0dbe1b0c458872905460bdc06e887e8fa7186c16483ed0fa616942f5850512d51f4e30d82c90fae1f4c4bf896d0dd9260e12587d690c31564164898300ea097412c815710c1260e4bf8157116223fc39486c3054603944c0c41b069925fe3f586bc8fcf1f9c26a84bf0ddd1f9e3f386e49147051c30d83d5114611da4bbc89f035e1b8c4a5872a92d30f941a6489f885e0b241f6889f12fe25dc30b896892ef10bc44f897f05920fb43048607087e0f943ab896907da15641a6841b12ee1b1a4bfc61b12e3051c4b3c28105e9227e21789410d56186c304861b05920fb4234844312ca1adc44ec87f05ed06be2178941059206bc44f889d0d5609fc304846908860be4406c23b101922761418967028e227417c82290c121194231897092cf259c234860892cf206414183ed12ce118c304481985060084138826f013620624b3c0d701aa01b405188e10ead227e1f686170c3625a20d7c42f07da06bc4b3861b113d25f6050804c92cf06bc4a082c907da259c0d7842f07da227c0a3897b85160bd24bcc563069925c623b84430099227e1648968835f10bc4b88979047a185c0d7814905ed218e1b482138ab2) (ReplayFast.packedGroup 6 0x26ee2ee82d309ed26e60ac848c936f049408f86ce8ad7082c2b549b585fe123a4d9c2fd064d13de2e384f681c7171407149b18b9a26be25b89ad88f6126a467c4cd05fe233a4d5c5b3052126a629b85f489a7134c0d049a790f61c2a4d2c5410a5a0d324d1c51309892686087810b010203ba45dc2171175267e2a0834c933b08642bd499b808e091a4ccc1590341265e2b184a6932b1e3c26586ea815b045c03480ac92d7158c28141ed846207b23f5c28105e21fac47a493d845e0a2c17849358cae0d32483c0e5054523de07482a2909703ac151467b803e018a33bc225046a23dc026466d8d7a056c36840eb81d6001a328c5270699173e2e788688c9f194432746498ca21922321c6510c8518ee328863a8c6b194431a46318ca218c21a2c66d068918f633b863c8c6719dc31946678cf6212a32fc67b0ccd0d1632f834490630a0c41848938c36224a217c4db085d0c361e9830c916714b44594873896621ca132c24f04c9209e2728826901f09fc407480b89c6202a47dc4df12691f3e10687ce912f083c49e48338aa21f223eac61b087e11ca04cc09903e70b2c20088328133026433f40db863a241a04cc1cb0d16030404c81f305e209fc3ea82f70c36225c2e88689049a0ad447d85e704ae01b4039850502aa13c40878109117207f401f804301b5225e3a886bb0fe701cc47d47d583e60264344881711f60fdc03986b283e70264060839904a207ca0e5c9910d0d071e21b83450fe619aa04cc68b01320a0417840e38aa217f204cc68b05ee026430d868709ea244a06dc0db01c6013204cc0990d25036e06f80db069a001c44b81cf03f9026604c896a81c7072c0e3834d01c6001a04cc0c10faa0262451c54d09311f5645187d5021d264e1fb85e4931b132c4c5c2ff092125ae1fb898e8ceb16a4246429f814a09c20f9c6570cea262c02281f3069a039414f467592d61f5433a498b821e042c00a80e1012d262621d8608930b10c42ff497f891a25b62d4825a8ceb19d4087810b03f6039407084ff012e0d34004835f00c525ae0fe8205039a010c003893981c20a8a479c44308ea161430648db8472089c02648a380f6021442ac0070acb073415040998132159442a81f3054121564c2810a8acb00fc498820100f602142b247d583ee0a8233ac10b10aa07ea04cc205007e08140fe804303920734026800701ba01ec04c806a8cb300a43ea46478a7e14ac1a64553868a154c32c867b0ce518e61ea838908e106be32386750c7103060d780c10d0520fe096804c8183030441f4895814e09c2438c36906d60802337c2cb127d030633780c08773028c1dc466f87da205c33786888e7b00b406b460b90e212a2082c3ed102d03fe2e885e48183030434580ff046a08941f6804d020a1cf430587eb813e09c23e5c6950a221792278c6a102b61ad207fc68b0bbe0e6406083ed01fe13c439ec2810c17182c039893f056a1a2233cc5610c0d18be039893e89e30bc408e88a3102e243c354417d80e623e2080c15b0f3503fe2ef839912fe109c1b483ed04a222e40aa810105e209fc07f806d11f103fe080842706d60da410088b9029e0d7444a84f101fe05f22b2c1cd000d03fe07f8204885b14cc24940ff801610b2060c1af01821a0a07ec0ed0545030607e80c107da18bc07f89910e5a1a9c039893f05960ad4361872911e619e207fc62f01fa0fb4355807312d624fc36382b50fd61cfc47c81d10746055407f85a30aca080a317c0fd01820fb431789910e5a1f2c2ef839911460fb439e896c906701d449f473d8e7a19e63f581d101fe19e40fd85050a4e14ac0aa8739098a1cd239ec225046a265a33cc7eb03a203fc100462f81fa03041f6875312d61b1c3f5813b102e1cfc0e880ff0c5e080c28285270a5617943af875b0b42133c17f848a8c5f055447c806d020e038444b875b09920bfc2f0c39d074103f607e81af0d0510ae1a2862f0c75040609e8101112903f61f688170d121a2c2ef8399085603f4082c235044a210a07ec68b01fa177c1cc842b020a094444a813d007e0bc44bf81070522109c070893906d222e40b6800681fb1a2c2ef83990856041445180fd12fe00fc213810706ba0384216801d06d2001c0e6820089e3041c10280e1112d040e299842e818306bc1f683250d16030408186790e7a236c38586a300e620cc3f584f107460e9c2d183970bca14442f048db87da20cc1f689130d4e1fac039893f056a1ca447c88db11e708d4112804d01ba0a940e887ea91b707441d1815503fa168c2b246798d0619e439ec8910ff613d233cc83f07da262c33c8225046a177c1cc88a3132d19e633c85df0732228c1f682f70c36244c36185870e7920fe1f6883392d619fa33cc98d0cdf1fac32bc1d10541161e1658944877f0c741df4103835e1a2c060832507da161c08186f90e161a8c039881307460e9c2d183970bca122428485e18a2a195a081c3ed020616742e186a709f301cc1d141038bbe0e6421584f90cde04b447985df073210ac33781010206047427c832507da205c2ef839911b6225425786a90e9a1ca43a385e100e620cc47c837502aa264c33c466f89f20fb440b85df073210ac3378225108620fa4c3c62b0ca519be27c83ed102e177c1cc842b04a20bc4082829111b6261c25784e7131113e62ef83990856))) (q (ReplayFast.packedGroup 6 0x12ec4294a3f82421f62419c4b10b8a20ca51ec3ed0bd128ee2d085e4946f05dc0034a2d85860b8a513c18d04ed288e218845e943f169c24b4a1b80de23224dec15b13792866289857689a70864269496d80e625b250ac7290bae1cea509c2bf055e1c4a500c20d1401282e49c8854940305440ec4883847e220a4b6c15b12da056c24749fd87120d0a4f8c409087611ca4ebc06f05660962338c28104de09c40c788868a1b1434338497d84fa09ca452c159043222921c3c239070e25f2479c43f076d224e2e384350bf5223e11b82fa90c714744dc480b8916169c1d0462387e617a21cac9db0d850a5e1ca85c710c504a60948688838714c4291834c8253070c4f081290d1e19f426886990bae130426a84cb095e223c4eb869510160a5c4f485e70e2e1c8438e85050712188c2c684751126153421885fb0e4d0a5e25785bd0b820a5c2578a130c3223ca405c2b7056a1bdc38b880b0e39275e2eb8a191461223e3e58a1a852f1e5c2de85c10f4a1dcc3c6838907920c7425388890676155c447424388022512094c68f13c2070c2658129052e090a31bc3f712890a5e26884d50996287c14b8a390c6e16dc3b5899513fa0e244f8873508f210c41e485cf0f0918de1fb85b70bae1c1c15b85e8852f132c2688a1f05b2175c30c8623052e275c3cb8705056e18da4ebc3f70b6e1c1c3cf87e1856e251214bc623052e16dc4ca42978b6e0fdc0ee86190f3e16f44a280ff05721b4414b87e109e60d141ab83a700da09945058a228fc3175c5134637928a10041f983ff0c6e179a094c1c3099604a4121c5b70d6904a64f081c309961f842eb8a01025217a4268869907ee28b428285d709aa12bc12189d70ea61d8c3ac838913e21f4e2de87d30b19275e34189d70d39090e28284c1095e1a4c34b855d095216342c7838f0412090a1cdc769063a1e0a094c9e10386132c3f085d70bd227840e184cb09a21f845168a3308020fcc1ff839b142a04a2519c5d714630fdc2f44a2f93a61a2a516c4cb0fc21eea509c7830ed21e4418e89289403132c26a84c109a21f842eb81dd0bd2179c1fb83f307fe141450f8a13145a16dc51783450f3e13cc5004a2f895e1dac3cc8995071215742c64a2d8736284a3f0c2af1425070e0e186888ce311f44dc4643807e043a2adc55b0b25070e33e868f0386286c4f08a190387070c33e448387fa1b2a0e1c68f13c219c40e186431466120c51889fd0fc2288a31bc50f0251120e51b80b30c86141428e806d0c6e146c2858699145a0b64517851d0bae0e5c1d089fd090616b412786f9147308dc17b4a2d8b3a170c2df8a2d074227f439b82ff0e5a1be42ae84dd046e163a31bc51b0a160fdc1f982d90253199c31b8129016928de2eb82b90fd128ce2888a089463170c4fe8a228c87175c2f280b300da0e7c5048491091605542d4859b04be09e4501429d8b4e126a0e1c9e10bae070c51885e88387070c3458217033d070e4f08a330d16178c1ff83f30802175c51b80b300da19fc08480d90cc202d4321819f03860b7c14e4a378a16282251ac3f70d2528ce4f085d70bce28c6157868a945708dc04c4a2587ee03fa338c6710d1128860038043021d19c633e89e10ce21a3c50c8a1b93d21a1250cc2b50d091f2e15782b50e2919c64f087cb0ce21a3a50bc2d3126519c62eb8a170ce2286c2f442d785ae17f2338c6711431287631186928ce3287415b8a2b016628c450f861914420994512452182aa06721a2c521068a19c2518c06d05720adc16c851b0d321864516869d052e28be33086490442067a14bc5d708660f8c14b8932945b16f427a86d90e1e282e505810e9457287415b85d709e6142c5134a2980da02ca513ca1f0c3228842de85fd05ae289651285b70e0d289611b82f104f2288e2db8734944316dc3cf4a1f8b6e1e6a50ec5d70bca286e1fb8a198d26188c34c4a1787361a2a50ac50b142716dc3ad4a11872e0e821cdc5d7055e179c2f483f706b20fcc50880b307361a4c34c86170d3a16f416985ff0762071a508c5d709e6142c50085b70f361e3c30b879e940316f416985fc8f97278450087cb0d1d282e13c8a0a941f08542bb465d85e2225447a44058cba10123e5c5d70f96283644d8a098b6e1a523e5c2b90b6e02cc50687cb0bae28242f283f3073e02d434a848b08fa198431d81288f97175c1fb87ca941b144434a4a0b84be07e41784a0987fe281e28a85e4940b166c501c2670d0d280610e819e93ff0e542e083b091e70bdc479887e93fb09e417a49fb8086006a4f0c9e10d3527e6022836e93ef010c00349e193c21a3a4fac21902b213440cd453b8a7621ec3cd453d8a6e14f24f9c5c110d127c61c484748a5f1c2c297870693df275c37b49ed8b661a124f5c21505ed27a6126891c93cf269437b49e58b861c424f1c15b04b525fe0ad897e93c3276433e49df855a048c17249cb939619a24eec08113b7024400349d98b6627124ebc2d311752756132868693a7049405a49d18c2a1a721a8c35306a20e9a29ec53d0f35273e32a8304939b087417349cb87460d541d246698c5a19a420349c9842a066a4e3c66b086d27164e1868487c70e5c1f7843307c5270e03980b2938305dc12f49bf8aa217142fd45078a0e11f424640c582ae03121adc35b069926f623d84b709190de61bc862b0cc5) (q (ReplayFast.packedGroup 6 0x296e2e085bf0b3e296c5bc4b8584a2167c3be82570b6a0402479c2bf0b8216fc2cc88f30c2e0e245c2843f079228f42374b858b82167c5c38b798f8a1e12479c7890efa23cc3d04b49970617042df8a2f16de2e145bc8b8b16921e8c3c587a71713157452c4b498b7e2e242e085b116912e2e5c285c10b7e2e2c3bf87a30f1623ce1e788f2971716fc5c58b89887e18142d88b88971717042df878714d21e225bccb8516f2296c21f85af0f461e9c2ae860c97131dec2ae877c94b70c7c3c38a5b0f112de62da8b790ef52e1e2da8774970b184c30b87a697070874268819e97030dc41954b7f857e09625bec9050ec12dee0ad887496f31dd43be831d14b52dde36587010e862dd62128413126924a626e8928945f28bc3494b7385521b825b8c53506fe1632477c2bb11dd2dbe2de869c96db167c5af4b6b8b32226a522ca450c0d1e5e3cb841d0db12da6118885a96cf085c0cd4b658aba12a25b1c06f016d2d864a180c50db52d7e48e877e96bb167c5adc25702b61a525acc7a3057e1d72583cb070e7503be083810f07ce03ba5abc15b0a2212325aac86b07752d4e414876105921bf229fc53f062305e41888492952b2a5436b82bf0d8d247e48f87aa96a30bf41d548d580e62352006c16d036e003400483aa969f08540de41bb80b601840dd4b4d856a226a4f1c59f13c515162068544969701cc12d4b498ece1dd44b68784968f131c2464b4580ae00ba5a1c7a30e1a152c3d3430b86160eaa5a0c5af0ef10d4e22e835308bd2cfe211868e95871dfc56186d695330b4c54c48c585fe231259ec22f01312cee288899283670fdc3174031806206ca201c515080617b259cc043010a043a59bc15103212cd61fe8b33859a2512598c15704b92cbe20e85f4965b0fdc595c2ff12b92bc60b68af096530b2c4914b2782d62482592c15b03392c8e1618b2187ee17b258fc71f09961b7258ec2d504d12c6e3bc80730d692c6608380dd11b52c5e0368a8c962b03043aa4b13831a289c05d826e96231b9c06086dc961f1b9c2658778961b026438e4b0b85fe1cb2131c5a90b36098a584c51101fd1f1e2e187c684d3170c134447588ea1a4a48cc21d12312c1e15f872a82a7060c0a94b05857e21ba080c6f102021c8a581c41708e113de391821d0db912f62e884f6896312c45818799097a1e6a581c4b7098e1e82258c6ed0de212c43774b018a22124257fc5990bcd25561a489548adf176c21985fb0ade116a57ec59506be163a57dc65104012be617f8a8295ef03940854af587ee0e9a579c5250be92bc6021820483a7074c1504aef89960672576c51d0bd52bae27f82a095d304f401d810e926f01f409d893695cf1e7c16a873495cb146c51bc3fb0bd9275e14082709393059c51b415382c2054a4dec4b702b626f428289c90b2d194629c86508a97074429385570a05151607283ea849315141a4854a848b09140248248822f09fc08b4877879a21da407c27f101d188e2ea862291b309344eb44b5896a236233cc6190cf10f8e2ed83e2934f26944d34a6189ba2982297c53d0a5d2b8e30f89a895c3043c084804301c2001a4fec3d513f92b7e0a8819295bb08740cd4a1f88f612d44da42a783a20a9a0fac377064d07be29685f481f300f40008019001607bc0fa82a300c60dbc07c80ec90970014000884a897712ec50f83b095b3062456c4adb83122026270880895b3136c2554ad787da2332407c80f030a08a456b800b03692b5e0248031101d2b5644a804c95a72a941384ad1884a17d2548c55115212b3e05283c0821b03840864acd896a26b2565ca8b14992b2640d86b8958f1ae435282bf0d552b162e885fa956b1b440488ab49557144c0ae8aaa95871084208834c958308c400f8abf82da06f255ec06504e10a7614e83b084e706241394aaf8a2e21ba552c0691549045e138826f030a2abc11d804d022e0a8a55dc17503792ae6288886e956f225c3074ab5800e02043684ab38586206a558c36506352abe41f82f0955b0dc422d4aab88f612c42464aa9805a06f2553c02b03792a9608b80aa954706341394aa18066035254fc0d10012035254ec00d06352a6e20088e092db13344b64a9985520b9202cc1b500b206e254bc07500de1aba54ac2cb057a1d82491c5d112452a4e10e82e29523171c21a84970b4217ea088c11111312a3e0ab86de951b24042f24a8b8ba6142c2f348a18a3a057433a88a0951314741648a8782ba2a162618a4695070e942d3848a9503092c16387d094ff0ddc22d4a7d851608ec114804d04eb027c13a48038136200a527c0a3078e0ef249fc3fd059601bc49f43f587ea293a53dc15d0a3a29e645085a50bcd29de1f685f494eb15a43034a73857a29c61fc892490430a0c41048f3863a23ca3d9c2830f6529be06b811301a529b6036825c94d70624141826e94d3184440f4a678b521f12412c61d1049299612b85a9091d298e0ad8490907f04f441f4a618aae240a52fc23d050a06d252ec5570951291617a82f3148a21e252dc4d71251292e52585e694b310fc30b860494af08cc2c74a558ba6143c2f34a5385aa17243e34a5187e2293e2ea85e8949b17a42f3835907e2196a525c5a109152926037825c948f19d412b4a45822609c2521ca3b091525b617f896c9483087448d45098a12174c2f3485386ee) (ReplayFast.packedGroup 6 0xc84053849f0c2e13a41c4888308de10244a5449f801a16fc2d887a3093e1e6412d8b6b0f41127e00685bf04b6167c2da8161923a1dea006c25b0b3e00340b085c3123a1cba0b0c00d09ea096c01285990b8622442d8873b0b6a1cd444d8b890e71003612d875d093e003408281890b3e058440487970aba2d7c305859f0f9624743be47cb820a136c2cf87cb099e095c57f81550a0a23b424947cb8b3e24743b24797820a00940b0859f0fde29645b6860b8c1616642cf8259113601cc3be460b815e2c6c12c41618b821e5a006c5b5093e1d74082818904b600942cf860b087e0f0c56d83bb076e029405387cb0aba1924459800d16d60582006c55d004a04142cf825900de1b4457f800d12ae1c1a459c025020a167c3ce825900de1b5c12b800d02ba1c323e5c105093e096c0c4875d0b6a182c012843f0c1d058645082590e1601bc0b086d48c171704082859915121e2a256c60b0959127e3ae825b0b7a167c3d5849f0b7a17043c68105031220243b985b50b3e1e7c264825716a22bfa3aec7cb0eb91e5e2cf87968f971704012861304b6167c42285b10f2f24743ba47638ac612b23aec5bd04b6167c2d8849f923a1e0212dc25b0f4a1e1c01285bf108e2d6212dc25b0eba170c583425b804a04142de80af0eba247c24f825a8e9709443a587cb057e1cfa3a5cb790ec1127e54a8b5302c2231421f82510c1e158c2b487b5093e1f2c15f809916d21cfa24fcb53152a1d84154874f1416216c1518043003e08c4072874b00c5058621f83c3076e06241dd80a5014e183c006c4170ad2127c02687b504622c0c006805b000e05840db475d804a04142de80af0eba184c422825a8d8f1b1c15e82a90d891d762298763057a0aec15486d90f2e1c3c3a8815310b604fc118803f02160394070800702da19ec459874b870a0d32012c10516de23cc2df85c3004a1d743bd873700e6251c13f87910f46265c15a81170e951e4630a8a448ebb170c0828025161a1a1a3a3c77f056a1d0a012c5bf11e604142cf80250f221ddc03982590eb20af415f82bb05521b3c3ca870512761d1a012c0250b3e2474479868e804b16fc08280250eba2d6415e82bb05521b4c384874b0aca195c49c82a3000e216c072816d046223a41a64025804a2b025bcc2a90e9d2b0647988c500e6167446a8b7c918b1d5415f877e851f1d541548742804b170c4798105015e09442ce8ac1051e1cac39782bd05760aa436186f90e52054c49c80070b5e009439a88c50e592b06057810504b623cc5608b7915b60412363c73f05661b1a5bcc59d11aa1d4c46285af0eb5096e2e0825b0ead2b063aa82bd05760aa436587010e8624ee150815312720a8c00380e510b605b449d82310a821f72012c16d09c2009456081bd0372082442148f396de04142cc88f316f216fc2e1873704fe16d43cc85b10f46265c08b874b056a226c3d08619047a0bca5c2c2c704b11e1e2df85c10f0d2de62e188f30d0e2c340824b6591222c360c4827f04dd23ce34585bf0d2e170c3438b6f11e6157408284df16192d46244832891e723cc15f85990b6a274c3c9889b0f1d2a263c2889b15121e22479c8f30d152c360c484a89513137c5b2425b8b8216fc44887870312096a479c9d311e51926324879b09921dba479c5b10f291bbe2d8873a8c93133c261876a881f0e642078ac284b70aa43a2825b054513e63308649043d096e5528276820b16f447981050dea170437487fb0b7a041437a88f30b7e1bbc375825b127e1af427c86e70b6a1bb4544881f0de12a262cc889b15120ad436d86e10cae24e448382a301ba159442b8007069a0134574c09308422ba227cc1050dd62de412dc1050b7a1bd447985c10dd216fc377859d0b3e1bcc30a8a5b0c1211141a68b0d0b621b9c03984f904b62d842a08a76961b04142d786f28f831f042b18604820b23cc0828b6f0c362114568c5c10d212416020810e820b16742cf810500e62c3456889050d9e0b2c12c490580e62412586c8f3020a2b4403982d904a2167c5a88259056a0b243a38705016e0a8c08e80dd11ea2c325bcc07316a316744824ad1820a28be1cc80af13c1265e5bc87a292f31354265876a8cf30ad412b410596de19e43bb81050d9624fc037877f13c62d02082c8f30b7e1dec40f877d09a2166c082877902b628bc246877f0a0a18542fa8ad10c0e104c4bc410591e616fc3bd85c30e5e207c3be85c10eea02bc2d7877f020a22bc3b2410589b222a418e8903031e06344cb883f020a24e448382a1000e0d3429f8896820b1d0c08281288cf316fc5a4867916a22de63c8893f0da519e62da8b4916de16fc4798b510f32132c4508709145e1e8430c8679107e28e25a8cb6f16a223cc40f869896af170440f878896a32d242da84d1145e1a525a4c5b10d35207e30c881e94b7158c3034a2f8b362d5a479c59f11e61b8c52d86e700e62dfc4798a2f16de170437488470de5296e5178b6f0b8223cc37485bf0dde296c5c486f094b723cc37185b10de60afc2cc889b0b6a1bb2479ca2f16de23cc52d89c30ea9296e2e08757087e16fc3ae83c3076e0c743a984d5016601b403786c7082e2d44194492d879224b2479c9c3145e2dbc2cf8b8316920afc4798b8514b62de45c58b8d8f8a1de25c5c43f07860edc5c4832096f316fc2da8b890ef5)))) (q (q (ReplayFast.packedGroup 6 0x33400e828e851b24e400385af07320a3c01d828d021e2dd40bd4615818e01ec042859f9546001a2ccc39907ae028c51385988b3b20a439282c30ded1666250839907360f5c05185990b371b7415f86f28b330e642cc8717000e1c9426a83f705860a3c37b803b1262041c4aa83e7069a0d8c00d815502f213d438f459987322d4c15f8771000e135414780431262041c1f683e7084e0d8c00d815502f213d43ce42ab906e1c4c15586f688b325e42b9871f0e2e1c4c17f85dd05a617fc1728459064d15ce4bc8b5b0b5209343a0874902b626d227ac2ff0bc22332278c4a1099b284c3a58724894318dc34d445b8732232c1eb444b85521a121d1cb730db9007600e804f0746001a211c82109c20efe2dc83d6876b154c2fd43a5817e09c21d1c0e1020d0e6e04d884c8623055c43a428d826e0a32147c18f10850a3600e803b021e006c2128312831f063c13b42738f62042212dc2bd04b903e60648270814b0294035886b159d03160528b5500d5029e13d88e6801b00342df8696801b003407c40258b5e1cd2006c7ef15a2028c12d868104e600940538b6f018a186c16c85c3001a2244353873b087e0f2c0a387d501821cbc4f887c084e7029c5b7800d0b82031430d89710c36211435840c5818a03e62e18686818b031405381610b8200943c5878301f216641398a310ee909ce2e080250f16166407c80a716de2d5c44d85b50f0903e605380c5004a170407c81618146275a082c2f1020308540cf40f98f160b2c16486cd0e0604e43f540c5801a2dbc05380250d7203143598599103e1adc44d86b50b6a28c435740c585b20ad416582c90d521a7c35189070546159432b893910ae0d3406e800710b620fc47a809915d21aba012c0c516de029c30a8a75032e170c2cd802501f216bc39a84cb02b616c439789e300ea1b0c082848d0e5a141418e85f50f6225ac59b876281f30a043c84025818a2dbc053861514ea003452d8609004a112c1a685b10b5e1ad402689e300da2a5c34f883f084a2412062cb6f014e18542e0800d11221ac41408a44814f00340808ad1014e0f2c33e40a78d161a4c08080a7018a1fbc56883c711661a3a062c5af16ba029e05380c50e962d4c54a82a10cae0a8c505885b01ba039400e8043010a0d34498835d06c603e400d40c595a2040405383cd0b5e0f1c2e180c50e6a1cbc3d2872c818b2b4408080a70b5e0f1c1548b6f0b3a028c336816102b6031412a87790e920e8c13883ed018e21920b0cad10202029c1e685af078e2dbc0b08a69099905860538ad102020f344bc8adc814f0aa415d82bd0b862dbc5688101032e003412882930d4e029c34f86a30d5209c432b8565054602941da826f000e0394307834d0942150418886b509e21fea080c5c30fde04043438b6f15a210fc05183ba82031fbc2e185c10b3e1ddc08087570e561d6c051815b02c220bc12b41618eee04043ad815b0b3e095c3bb81010eb6132c2d8875502c21d4c17f83a482c304043ac87770eb6056c26587ef0b821d5c2e1872b01462dbc2cd831d077e10c4494875f13c60e94246839f08b615cc0d041018b860a3c13981010e662c1c476410184e60a3c21187770fde065c5b785c10b32028c4178101132a1e543c7889b02b61e4c27a82ff0ed20e6c494410187322e0c080873702c109ce14784230eee1fbc0cb85c304a2167c4048735051a056c4f1806d00ea1b0c12b8875020a0aec394872d0df209cc42d480990122d72080c19716de09442cf831d04ae24a4080480996de2024336c2bd032e1b4433684cb14d22b7436a480985520aec0518b6f10ee25e4404815b020a29a456e876e90131c1c4048748851f1ddc3f7828f16ba0afc15e88c5152a1d2c5a980890cae2b0c432428f8eee0a3c2cf85b117190a3e3bb828e8ddf1bbc397428f8fde0af45b782bb055222bc1478a690da922be3f782bd05760aa410e828f12361b42147c5b10ef22ddc147870113c601b443244238eee1fbc2e0859f0f0a056c211877513c601b403a86cd04ae21d415f82bb0e8a1e2c38186570546219407287ae8847056c2e0859f08461e2c15f82568847056c2e0859f04ae0af415d82a90d9a1c0c3a28089084621923bbc7770b8622bc39988e90b5e23b639b873a91d316bc58348af8eee22bc34985af11671cdc34d48af8fde2b4405185af105f1d2c54a8b531013282c42d8085003a04dc067477789021fbc5b785c30b32167c40485b50e5e1ddc051882f0b5e1dfc43b83bb0eca112c26a88af0efa157426b82570fae179c0aa87010a0a10b446d82fd065a1642417cb41118920262e08b868ff700343558b6f0b3e095c0538a6914821ada3f7c00d0cf9196632c885a8f9709042cb47a582b60412196c371065900a601480d68f43137c52b4797810a27ea3aec0d101ae02844a943a58b3a166c1d28255091d1cde2cc8a308cb308e409b8658885710ac093460b831a12aa27ac59b091d13363be879b020a1dba139c02904e5127e014804c84e704dc06b425b850609ca082c59b020905862cd877f0f3a1dc40ad810585fe133424740a7905e1aaa012c4450c110036012800d014e186c08288450f0d0416082800d014e00943fd8b64814f041400684f504fe239c3d2400d8b3e096c00685bf02c200342df85c30e6e00943d28787087e04141e183b70776) (q (ReplayFast.packedGroup 6 0x1c342ce8b308257125401b401180221a2a062c985077500462f880110d2101761698744802309f434280a304fa1254008818b0a7a04ac051801d018a128c53983110dae1af429786d50666033c08e814b11de017402887630d7d0cce24a80a3003a0ef43ab832082571254051801d077a0c84062875702550c4653984c10d79062e1cc806a8257033c0a580490eb21254001819304ed0046008812b03161d4424a80a3094614f400e873311ae0ccc18883370f061a5219bc4930c8e111c19a4311862216bc5b0833686231c3437983110e9d14f60258277077e064a0ccc21702ae06620c5c01d092a1ccc0958023018a1d52095c751003a125439980c50146033c0958137009a062c026811d09462a6413b8209041a1d7c370874f098223bc297849b0df611ec021853d04091d7e08e87770ebe1e043768783896626b23c0c4c111de26b43834777861e006c07b82a28ec714dc102475f808607ea3a8c01d092a1ccc06280a30ea2008c3acc007029a09da3abc0230eab028c0c5849e8ea3125439980c50146033c08e812b026e01340c5801906860dc422f873788620eea19bc8750e6e1b8425b87488023007424a873300220cdc46b473790ea06743704011803a125439980c5014609f4067812b026e0134008818b800e062c13b4011809a047425789ad077a0cc4008801b00861cdc37688ef0e0d1cde25784e30ea214be2a8849c80231254008873702f613ac25181dd11b615b43ce852f153208040e487488e6f055425784e302f21cdc3a8c6f111de1c2a39bc551092a125c2d48257006e0aaa399c32111ad007600e869c8deb2aac38744f1886a13c200ec01d0d25116e22d87a28d671fc427886d68cdb0084042866d10ce03321f1c8c70dea1aca00ec48307c600741e9868e8deb10d4052c8c70d21007605284350862007419083c10d21029605288c70d670ecc348429985321c4a336c027026e033231fc6c109461b5a22dc2c507f225121f1c3e3014a0a0c22d40a58d3a1a4c2f880a48c2b1b2c380808710c9029634883a5014913c631b83f709e117ce46d82048b33083456f44f783a2140a052c68b0d26029434244f192660b7422e40a58d3a09cc1e3868f0d3a029434d84a3857e18da052c68b0d261a740528483814609ca0e7c5f1039d029634980a50d3900de1df8036814b0294139c5f10d21077e14d868e839f1c6c3668a730ee9036641e82a281931c640ef8700814b09c41e380a501920efc03540c9814a0324063801d079a0c841df80d9078210c4435810904e617cc0e785030a9a180422cc2d30d110efe13b81510541029600e83cd06420f1c05283c10cfe10c4091845d07f21a3a035c3bf089e0b4c389806b0e85113e09189df05ca108e3638712877f1b0403586ca81df0af435f40a5818e00741e68321014a03240778859078221ac2278413021103be06480c701de27dc06cc2ab01b103be07782770096064a061c2bb042e0b8a01bc277054208340c9401d806e00740c4897d013605c40c4897d0186028c211401d8d161a4c34e84f1003a00dc2d985b907370e6c1df82c50d960a5c36643bf8736251431b848287371e2c4b2877e831b0b14121401d8d161a4c251818d006e16cc27b86f50f5600741df83d30f021164043827d04be0e6c2db8155000e1e7c0bb84cb16ce1c3a00ec5b30f56028c1e383cd0f021dcc2db801d0f3e1d441578b2c89ef128c01b84f109ee0f4c2d9859901f212f416988610e8a27cc3a144bd8ba224cc25e88610eea0abc5184599831a16cc043827d04be0e6c2f887750f16166431b45f1886a0eca2ccc78b000e0b0c0bb870289ef13c41df803689e300dc1d2c27d1195007613e83a5010e0072251c03704fa09ba22cc75108af0abc519403794d61a2c349803707a61a3c1f1c3cd05350ea632c8788853725643484037806e0a6c1d487270e4a1b041ebc3fd058a25121d4c69d0cfe2ca434d429b806e1a14147c28d00d729cc33f403780d60a3c01b84cd07520a6c39343a98d3a1a3c1e383a381f22514189c689038b0b4c54c8457126503e63c589bb0e9d00de342828f00d6125401b86f50dce1bcc2cd83c7075217444a28b050dd20c4c44983f107f610d436d84f30a2e0ed201bc69d052a03c405780f90d1e02241d483130d06085c0ab82e904ba04740878037038a18fc1b9c63300f10c4e044886481f303c424a88c50b3a0afc15d83c701120e6c2b287710f16001c21a80430626043c05f80f886270fb45618a7f16850a6e3898719078e0a664dd871a851f01ac146c5b10d1d07a62d8871883bf0aec10b815705d2097408e806d054206fc0f48037167e043a06cc0d90dba27bc38940d981b21b8436d824d0bba0b4c43a829903be0b8a06cc68905a622ec341406b8d3a0e641eb80a300d61854278806b07320f5c05180f908b6032c2cc406b87320f5c051861507320f5c0518271144e0a342d7839907ae028c07c849501960a3c03580d907c60a6c38b8713163e1c7c2ee82d305fe17f4193886d06ee0dcc2a9429b85c215cc370824d0bba0b4c14d42e185521a22147c0070b5e0e6414784590d010a3e2d783a3055625e4021810f01de041c21285f30be2011c435831307220f0413b801b094a128c0aa858d03360b8410e84f715321d32146c39907ae028c07c86150146289c051828c803b) (ReplayFast.packedGroup 6 0xea2121c2cb048512ee2e584ba8253065c094408b84fa022a25bc4b70f91036e1e680da8ae309f400e453d8b962b320e2c0f10389133616c84cc81930d9c064452f8b661b7227bc9390aca13c659c8006895b107420c840b126a1afa03fc07f07c71e5c3bb41df823e0f8a027c69b0d32013c15f81df009e270c16a87810f2e1a1a1cac66b0163256421b404f8d0a1e0405884f1009e02cc036874b04f6097c156c16b0d0502c63c082d3031a13c4058806b0e261b1437d827b02d6097c45e89dc81c7256438d40b18f02013c34284f1031a0b541cd80e305ba02c437c86c30aca241c1508939039207441ca80070f6a0d3402186ca8163065c13d8271054601a405884830559038e2e884f1031a17dc44d868301c616dc57340e382d609ec12f85b7117a2ad2027c7810bee0b643138799031a19f4278804f01c6077e2e885710bf9038e16c82af099a077c36282890a5d013e278839b031a038c26184cf095a1b0437b871f0e2e04ec2b2804f121a1c22256c2890b6e14f2071c39b031a17442fe84f10a9a038c36086f702761594486873307da103420d85e5069a141427b40e38ba20e6c0c68933086213c407182890b6e14f428880ff07da12b42ed826305fe167c1ea802d08e6193c08e86bf0da60b9c0b584e1169d12b614485b7095915c62b885e68f331e0416a85db0f2f19f43c9c8c7053518fe045801d0905176e3538711051218fa1d4c5d90bb6168c1d4475f8dae159432b845b0ebd1e0634c877797061a023b1c56514411d7e48389810e650b6e13e808b02aa0b6a3acc3ff0a361792131c26309151d5e125891c8e131c240034755883215042fa4319863204bc00c88db11710436086804502cd1d461628a130d821c1e2b2813b121a1ccc206841b0e0e0d3400381d100862c6457d445b8dae020422d45718ae20b8a3a5c2690d0d1cce2b28ae08e1303840848707881a106c0b346d1869a1b2e20d810e8d670e7c12e457389d2220c553804c830306040da40d387aa00b42b980d301460c8a327c13b010e035a31fc5d109e212f437c852f0d8517fe1918572804f009c06b45f984362862256c8cb0ba217e40c4889f095917e62e88799097a1b4c559852f0e11167e3b586c9156614bc37f457389d21ffa29ec6d10e0e14be0b582e089e30b0c55744bd858a1fa2251c155055912761d984bf0bf21272073c0e7009903f6500834b01f9128623d84b71371120e0b889c90db5022e00e825f011609bc1508151000d0e6e1cd869288b7276c36b444f8e7609ec379431580260c521cac3950aca1be21cdc5f705b20e6a219c5330b2d108e26a81a087c701c405843a9939624021d1c56513b90e6e4e98330866f193c33043338a6a17d2198c0110cf90cbe0ad815706890c5e2098af686270afc34d43118bb610cc2ff42db85b6066a170c08704bd0046008869c855b01b412f429981762152147c4b30f9109ce26484f483d3006400341df8e1a0abc37d41cf811627020c5c525134d059e07082a7069904ae0b3882c809f008c02740f984ca1c4a05dc07b017500463458b1d00221a1a064c013062d02ee04e884c8137085c51640778cb618cc03b407f85aa1a1a035c2d505a61ca202ec15d04b90046008869c809f0c3c0bc879680231a4c1f18010803b026c13840118d261a2c340804f0022007413e807d010e022c04785b300d601741cd406b8da6116c3bd405d8146167a00ec04f0022007402e84cd0176128433f80890d1d017602e808d00fe1a5c589800680bb02ec02e863f0d950176042807b00ba1c64003856506650176347806d094624342b2818a803b017400e804f00da14f414c405d8b62007402781cf0536017200ec5b10146013c008801d00d6021403d8007018b289c34b401d809e007438c82730d960176486856501910076051801d00ba0a3c15686c080bb028c19b804f8d02013c062827d119616cc07c805d0c6e16e425e82d30e85017615785b900ba1d0a062c04f018a0a6409584cd074504ae06285b103bd0316027801d0146031426684a10d1e0eec218812b0e26285c392412b825616d418984828257251434d40c58b621a3c02780a3003a04ac38985dd05a60312095c04f003a028c00882e10d2e20742d78572809f013c13e88cb0b6607a40788123025610d435987d90fed04ae078878b058a04aa0f4c27d119617c413e85b30d9a1e2c2e885b904be16dc3ba81550f0a0fdc4c984cb09ea1444559876707521c0a027c04f003a02ec2f881e8817702ec1eb872481770af405d41e984e61c6c05181e9055b1cdc3f8427394e60a32027c5f10cfe0074027418f94ce123a027c69110b2028c01b818f009a04dc067804f16aa041a008c0110d250716156842280230044465827282571e2c49186cc80bb03e4278805d09790046345801104fa04ac0e287330e321c4c04482d3089e1b020e2c12b002209f400e81c50e321c4c16989bb0e36028c1dd85b1086224cc39241c58256004418886290d021d2c00e868f0746028c2608495077a0c842da852f090625141f681c507561d243a68331065e26f2241c74f16f61e72188c011051904ae241812a8177248c34d40118d16004405d827d003a0c4439987130bba0b4c4dd85ff0e6e1c6a399c06d0a7b24543444337810a01ec1df800686671c942ce86368623004405d812a8317))) (q (ReplayFast.packedGroup 6 0x13c204dc0b108a60e74058867d035e026c34082170116114c16a82d3074a0b8438b84d5033d0b4e37d8157042e17442de807f128a0fcc1ff8a5503421304380409b8b7a013c33e80b101360b4a18cc3ff07e617442de807f011612042fe87f110dd0b4e2de894507da24cc1728431023a18e204dc18d01350a66216868281370b4c04d867d0162022c2de804f0f320f542e8807f090225141f983ff10de1bec14c806b06321d1214cc2d507aa174403f869108561be414c86c2885716f424083198146049e1a284f30e6e17ea04dc1af024e026c340412785aa19f4058808b035e049c18c83a58b6e1c4218cc5bd14aa17444a283ff07e60fb40c6804f00fe114c1d286dd0632085c38084c1033d0c662de86c1027612f431c412790de25141f9818d035e02c422987d50d0218ec09388ee835f1a6c2158319032e02c4229807f031a06ba215c69b063202c4229839d831a25141f983ff05ca295421543198b7a013c058867d05aa16f43438283118e17fc47386910d1a127434b42db860e1f6212ac28909d20c62045c08b0d1d087e30e86c10f2e1bda061c721063a1c6a045c0c3011609a20c5c2bd0e49030e061868681a70fcc50840c38d2a19f410f808b01621a7c4f680c305b6095406982bb0c060e243b186bd0f4a1afa069c07f01a6062c30140d382ba097403686810d1a0a0c53580d284ab187426482ff095a15c428285f507da0e9c1d08255073915c617f84c90bb6095454144ad8c3a12b43cb867e895b29940ae868285b701fc03a82bd04b60b6c0ae818b0d19030e30e82d902b6030c12d85710c02180c3b186c70d7e14dc25685f48c07187436487970dfd180606184cb0c3a01fc0c586b28ae3056c26582ff0bb6233c282839d14ee0e8212dc07504b5062e1c483d50c3a0b8c1728215023a20e423b840b086218042a6818b0b2513de2748594843f1a54362808b0162114c27b86030ae2087c34d457196f615c43a74603874a1a1227bc6c50cfa16f4027808b0162114c27b8603043e1bcc463874b0f15087e03f82bf103606be17182e5043e06bc0934603818615c436b87070e1915c626582bf0c2a251227bc5710d09022e34782d50d0e0b4c34486950162022c33e85b300fe13dc32c80a70d3e18742ff86030ec61af426586a305761d423b1c61d10751a8e12b86750a0a2cbc33f469f80fe1a6232cc07f13da01d415e86990bfe0974301c61d16c214dc32b87550f6e17d227bc07f0162180c0538659057612b427b861d0de113de36a84f70e15196634f807f0162196430e86a302ba1d4625686f08d47095c53286a30ce91bc657985f50a6e269c48386be8d67056c533818f091a1a8e17f8505165e1b2232cc69f00fe1fa417f818f0de2231c3a58788814f1c8c05386c08c7f2bcc43d460380fe02c430182bd0582167615087230dee074430e87550f6e1672301c68500ea0b6c346459d93521bda25ec43110d10b6e17f8602814f187459789070a6a0d3420e8af2811702c416c808b07da12f43bf85d1014e1c6446285e8814f0b5425e872f05a61d0c3bf87790cfa02c404583ed04fa029c559894505b618fa25ec0b101160b5425e873b00d60fb416a818d128a1b0c161840d083624d437c44bd8cfa02c404585710d360fb425e457185c219f225ec5bd009e25142ce82bf0ea102c62de839a81171a5416c867d011602c4266876d0fee1672058c08b016219f434782d5097a01ac39d881b0df2063427b86c2897b16f402785710d360b4c34485ff097a063435184cb0db6196435e46a3831a17fc4a286830cae185435e813b0aca241c1a680450f56043c184890a8c2b056c359818e897b174425e86a28ae3206c34d408b8cfa0b4c3b1808b05860b1430a82e10ae1185616a8614814f12cc58780a70ef50c66016882281631a5416c8319016213342ce8ac70eda1fde27b8a948edb16740ee84cd0e4a0b1435140b185aa1a1c34780b10cf91c0633389c70769063e0ad818e8d471bdc36084f7827613da058c69b0b7a01fc22985d1151625143ac83f30cce19ac35180b107691a8e2de89ad0d3f12cc26584c90eda29ac372431985aa022c3b182c3058a0c64353861580d61c0437c43198ec60b1416182d306321abc2b8c6150e850c6616985bd009e0b8435486a30d3e15942b889dd008a1eac29c8319021d1d8e16a86b90efe0b8439d408b85aa1fdc04586a70e5e01ac39d86f9031a1c06361813b010e24dc3b1408b8fee0b4c1d286af0e86022c38046fb875a1bea3fbc2d50fee2b24170881b0e750b8613e82e08fef206c3bf47f189e60d123f7c3ff06891fa63b2807f0edd1f6629884928fab147c2878660892f13cc23f84968f930b0c37c47c193921c323d5c3830a7227e23d2c4e9104917fe1ea8283005a231c47385fe8f33138c011830f13f91e5e29b8b2e8e9700344ac45718cae0362170c69b0b6e19f40c6869515661a0c33f857105c10e9633e83a50df51c2625f84b30ed51bee2de829a8d8b1b142e8869a8d8b12f434d408b811615c62b889c880ff01fc4e186c48da7062413b46c58d0a16cc36246cb823e02d2321c7b50c851b162b6864f8b7a013a03fc5bd00fd0f8e36386c080ff01fc13483e30d0d189e47386968bb713244c545cd859229ea25bc5cd096d036e27080da838b0b640e2459f86ba0d7c2fa43a98ba2) (q (ReplayFast.packedGroup 6 0x6a448787228343241c07881a10c221bc43038425042506fe0ee81a105be06fa01dc0bb007600e40ef86c30f8e1b02077c1ef01de1bda0f7c2c105761b0201dc0b5024a1a4c01a85b30076011c01c826903f506fe0d081bf0e0a0aec38e403b8c26107401d875503de0d320fdc6f905761c420dfc611083a2cbc01d863e83431c8c15d870a81b30b9c10d8682817716cc01ac0350d36011c162867e806b00d434d80d9008d00d64e180350d0900ee21d8544806b083c16e82d308a616dc023804f05b202bc0fd8261007600d4161843f0de61e7410b80ba8083132c0d04035837e1ed41508907054608c430481d501ba000c30b834d009a0914124841b00820e14238806306de0ce401a42d385a60b761d182a30542241c06e81c903a201343da803f0da10b4e05781fb04f609c442c8939117a02ac21f823083f7011c01c826903f508c655b82a083f71f2439d41bf837e0a8207ac56512720a8448382a3000e07240e8834d01ba010c026823115e20d7c1b2867b01ea007e00f816d0035011e027869d03f6011c10fc5c1053507ee0238690831727b434d411f85a61c6a053c3710ae90096012873a808f271401c85b30b6e0e7413080a7043e1e9c54986f3089e258c56a804705ca0b8c08e811f024a085410d86d70f2a1c3401f816b04be07ec102845b09fe150c0e6818a843f16cc05385b70f3a0b7410f879485bb2e2452c87a30a9a16fc14740a785ba029c2db843f0d2a0e9434b892d0c920dec44d85110b42122c17f868c86f70dec3b743a58b7e1e0a1bdc21f05fe1324311895d07fe2a2c193c62b0cc60dec193439d8b661a6c05385b70d321a5444d8b6b0b4a280a053c0a705b90e6e0388a9a869f1e3c3b4896d0dd50cce58587348633092c1268728862b14a429d85250f350b8631185a108f611fc2f487ef0bcd0b7610f8692852714c4271858c843f00e43df418b868e062a0d2ca3d0251062e20d8041134100e60c58039001a25640d241eb897212620d4c611135100de1508271052609dc0c28859120e00dc0d7860f0c0e184c22641a5843e00e403980af016a0b741078613108e1d5c12c8731049a1d144c4860705420a8c2808aa5069a09dc3aa8a00806f0a840e882a301ba07ac1388277006e06940d4804d133e1f720f6c1ed05450b7e30886090c0e10c4280845d069a0fb419940bb8e7603c415082a3154a09c413b844f041a132c0cd87b502b202ea168c2d10e7500e64ff803885571b5c20d879480731a14107803905560b4e2d9878a855700e442286130d35087e01c869a841f274c3494039938600e20f5c6d3052609c201cc0390d09071646d8592807300e40c5c04f0d3900e601c818b0bae0abc51a85e88317062c2eb82af141a1a620c5c617108a181c2ae8787053505de09486e0807300e4344403b85420a8c37c8177075a2a9413b820d0f6a00ea0bbc90705420a8c16c818b0e0605dc21f81bf841e183a0c5c8490e0610fc307820f0f6900e601c82dd016900ee15180dd12720a8438286f904ee0efc02681af0076001a0bbc0dd0e0a05dc38186f90ada10fc307804d035e140444b826f069a000c13d841b070a0104122847100c60f2401a4039807202d408e811f024a1a0c33f890705420744349834d08360114514810e807327fc027869d054206fc05a82df024a047c08e81c5136e1b3442286170daa188c52a818b0a2e19843188038838b0714348403b8c1e181c048803b08ce043a0e2c6930546037448382a1037e10fc422860f0c2e083c280834d009a0d3c20d8041070a11c41e481c50c46295433386610cca18c401c85050a2e0dbc1bd89b30edd07162db864883170ffc0c54039807207aa0d7c5011401062e28f85ec82ef1c3c382870b0e06029e30b8844809f28bc4e280a70b7a05dc172811d05c6013c03f8399015e17444a2886f0bfa0fb41f983ff09e604a40d784f882ef1164027c9c513b21a6c05385bd009e0b9408f811d05c608541cd894510de0fb428280b30cfe01b4087810901ba03840bb818b0d06085c340418b825627da0bbc1af032e0854341848302ee07f2027c9c505aa27640c586cb032e013c36b873b089e071445e845a838b097c49c8170809f06bc36585bd13b2062c16a804f014e0e6c05a811d017621bc2828683145205ac11981c504be1f7413d86c2838b05ac12f81fd04f60a8c0e488410d85062e0c58a2f035f2acc504418b8b7a0e6c4ec86cb016a047405d80a7128a0fb416f80b300da062c0cf85b709961a520c5c6bd0e661b6a05dc75f0e19029e0ef80a70b661a6c05d80d9855e1a2205dc0a70b661a6c05d82c30d0502ee33f85bd009e02ec293853901b102ee2b285bd009e029c15180dd01c202ec00341778392190c42740bb808605dc2f940a78b7a0e6c03f80a7057a0b040e2859d0315029e2de839b00fe0b6405384cd07c60aac20e81dd035e0aa43a6861d1351029e05d89c3014d07b62b280dd01c2001c0f68af0814f16f41cd807f014d02ee05d83990b7506be10f8722831b10c41da418b858a062a05dc5b70176049e15f8684817716bc34d40b186ce0c52035c06b013716bc045406b8d36063404d806b06322512035c2d5013619f404580b1128a0fb41f983ff10de1bec093806b0df21b0c05d8730824f16f42e8807f0d22028c1e58481024d02ee2b2813b0176) (ReplayFast.packedGroup 6 0x1712088c2850221066e0ac819a82d705ac13d8189097a08cc0da4149826a052402646eb8a2217942d08b468db7147443946d795e610a40e988428d2f0e241a041b789d21a5a015c02b036d1b4e1ac87f08da3102c20c834c8d9f1844205834c8d9b25a423b46cb8496056c1658256885b135c21646c7930e0c0a362c61711b6110c3064415882a1b0e204834c8d83011c347419387f223e20a6c14d03251afe13286de8d7b157c0c488dd063d07d626781f48d3f188434f41e586ee154442981e50af101fe025899a806b011c03f80350e4517c62f889668d67003c33e46a382aa097a1e2c31d07891a7e20c85f48d2f0e242cb435b86820d6c19f469387aa051c23c45c58b8a0eca33dc2d9145519e616c8b3c8cef175c5a646718a262a1a32cc28b0cb117c614081308b8f171c2f840278516009a04ec3cd01390d162e483448c4b09fc17a429386fe0a4a081c4e502050cc630f833088a7114c312462988a618a21ecc45307b1052e229814a8853114c214442788a6109a1c8c45307211136229844c88ef11dc349447188e21a4a239c4730d2511be237869288f311e43494145828a1a4a0a4c1490d2504be0978692826704cc3494135826a1a4a21cc4390d25103620686928817102c349440988121a4a0a3c1470d250f0e1e1869287970f2c34943c987921a4a1eac3d50d2511b62368692871f0e3c349446b88d61a4a1c5c38b0d250e261c4869288d311a4349446588ca1a4a220c4410d25110e2218692887b10f4349443b88761a4a21fc43f0d250e0e1c18692882b1054349441b88361a4a20cc4190d250df61be86928c2f185c3494417882e1a4a09dc13b0d2504fe09f8692883b1074349446388c61a4a1e8c3d10d25187630e86928c27184c349461b8c361a4a0a0c1410d2518863108692879f0f3c349461189ae2232198c6110c3a0cc2332c31d08cd0cae26a832a86631a2c34989d3001a0cc2331c511098e056c52341cf850e073a08dc431023519663ed8185117e2042324c22f0f790076141801c8a5713a455442d385a621d20e8c1d10a56080a2b5c2cd080215aa0a1c163030612f452f40278286009a034c06901a103f607e82a08c87050c279463f859214740ae84b3148d189e13f86268c770a2c497406b8cee23d40f880dd00d518e62008aec82630bcc098887e813b0c7404e460588961812318c27f02230bcc15182f504520442281c4d70a05185625e861f047a149426b858e83cf1f6c06a411394ee23e2054c0a902260bda02ec2c700b907860f381e10aed083e2a8800d041d182e141862683730a0c0c481b88c070dc41a7420985ea082408988988c030bd4179813111e917fe0ce81e1033d09260ee82488be7013411182f08bbb08240c845bb82b2176a2d6c2c716610f161e283b68b3b08642bb45998aa212ea2b8c2cb083d15ae48085ea892b12542b542df85be1a5a0dcc1b90d2d15a63d986968ac7222c34b455f95b21a5a2aec7a10d2d155e305869681b7036c34b454b892a1662258c4950961151656d86968a87152c34b453b90a21a5a0a9c1530d2d14a648186968a03298434b44ff94ba1a5a279c6710d2d13c647d869689db12543f3442f885e1a5a275c9770d2d1386440869689bf22a434b4187830e1a5a252c4a50d2d060e0c18696863b0c7434b44dd8abe1a5a26dc5690d2d13662b1869689af155c34b418983121a5a25ec4df0d2d12b626d86968957138434b44a9892a13b2253c4d90d2d127626e8696892f12543e74193892a064a0cac495032911fe254869688cf12ac34b4459894e1a5a227c4950f59112e2ae8696864712541914445892a13aa190c495064110ce26b8696885b148c2c6442b847a13942cb43e385ee0bd4117829081e703cc05a436186c20e4a1f0c64d059d0efe1648aae877b238c1d74105850204121d1c7d102ba144c33a439d87ee144449583f70a222a3205fc7db017e20420dec02d051606f21c2c24d0cf10e0614582f286f7008455d4367907e06fc0e480f704010d962ea83f10bc90d3e28b899c8017002c03143458bba1fd20cdc21903350ce620082b912890cde2008b0885cf0b0c28e8a4a85cb09fc45e406b837e042a023c04700d50b8e19b82ce85bf13742ab858e85bb0b240ab851714f10b5e51d848c837300b427081b885a7093415a891d0bae09340068817151609a62f38359080a12141f085ac802300341db8889088a0042122c3e911d5004e00983670635027604e83bc84630ff40fd421b953e2a8210bc00d0b821c6a109c9a50df9083e2ee82d683f7145c0f7c2cd0bd907b62e9850b0bc9077e1c6859483ab179c2f48359092e0d120dfc85d107d06862618b00824b075415040f58a222a12077c3470696152206cc4e5086502ee3ad86fd02b21b8a027c4cb0077056428e88a6807309e413740378cb61754526400f809e1a7400780470176112c344403585521d32007c035008e02ec01c800f136e0364077400f8072049408e80bb007600d402382d9015e24e44838037108e1c7415d87050aca195c42d8007069a00fc2d784250a8207b4087834f0702003a01cc0bb006a011c01c80ef01b21a1415e88d50d9d03663098755131224d201cc0bb007206844e680d9121e03d436e40d9807203640d0403785462a9401b41a1808e241c05d8035054206fc0d086570f5e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc233dc2810c010d9e165867e837f0b240b682b50cf604e41b386a90a4e14e441e81be86cf04e41b386a88c87190c3b747ad93621a523d5c1590a3a0b3445b432d85fa0cb21edc47908ea10e41ed47978f2e001a3d4c24b0d0d1e960ab82c714911e8e5658ae503cd04c609882f48f431ae4007877e8f3f1a1c345879b804e1a023adc67d0d0e029434046838e561cbc00786a68c631de4318875a80fb01f4341416f82de1a0a035c06b0d05077651c868280430084341411783ba045a05ec0bd0d0507160e286828e031c04341410d821a1a0a0b5c16b0d051b1636286828f33216c341407f83ba01fa0e8c1d10d0518063008682839f073c34146498c921a0a217c42f0d05054e0a9868286cf0d9c34145438a861a0a33dc67b0d0515762ae868287c70f8c34140ef83ba03ba0dfc1bf0d05036606c86828177077405d401f803e1a0a081c1030d0506a60d48682854f0a9c341479795e21a0a0d7c1dd035d095612a868282cf059c3414795964e1a0a29fc53f0d05194632886828f23269434146478c8e1a0a2b2c5650d051e3e49386828f1b0774500465d8cba1a0a3c3c93d0d051e1647a86828ef72b8c341477390e21a0a3b7c7eb0d05026604c86828edb077444b476991b61a0a32bc6570d051d8e49886828ebf215c3414757902a1a0a01fc03f0d0500f601e868283ef07dc34141f983f21a0a0f8c1f10d0508e611c8682844f089c3414225844a1a0a296c52d0d0515260ee85488a8f07742a3404380861a0a0e6c1cd0d0508be1178682848f077412341d983ba07620ebc1dd03ad076e0ed86828407080c34141ff83fe1a0a100c2010d05011602286828a831504341417b83ba05ea0fec1fd0d05081610286828a4f149c34145398a721a0a29bc5370d0505e60bc8682846708cc3414235846a1a0a33ccb1705ad17862f084a315e917861fb85e115e9013e161804e825704ac341424f879611ca0ddc24f0375113633c8682872711dc239835d072507260e48682870311341c0407d80fa2c9a31ac63500f10c3618e84ab019a027418680068eab1cac05286e28e4f1544367471d849e252237fc9910d091b660a382870d471a8c34146d58712138c2cb46cf89821f92364c21914310e1e1c386828c0b185c21f86048d770c044ad87588a6714cc341403b859a00ea227c389089d05be273816f037901ae060899300d614141b380988d6b106436742ab881a0aaa120c2410b211a5e1c486928ccb0f54239416982d21a0a318c00f0d690ace12681bb856625d20cac76507ee1dc202dc16f0d0501262ca8afd072206ec024805b106a0652155c34d08320aaa2f7c5170aed15be2df87cc899f133c4a8444f826611da172c71f09921c5a14fc3f10ade0d9211dc3fb140d08de00786a482db08dc3414117912e075c106847e81fb09fc3c8869c80a316bc013827f0c62045c3c886270b66187c383844f00a21d5407e86830cca2a4435b86d50f361c8c037805c81fb18c430f827f0f22189c227870700a21d5408b822f05e2047434b8a910d31014613f82a304de0614318811705ca2b5444a823b053e0bc407680fd00a203ac0b685ef04091a5e2d980270e4e1aec5b186d88cdb0f0c1db43ef8dd21a8452786e687431abc1e186b0827f0fbc1d0412f825e04fa2bac41f03c2204a228c45105ed146628c85748cb31f5c340463b85621f0a2c4cad70be9113638e897a87d3061c31d411987d2046422644eb8ada2014274858e89ab14442618a4a88a31534507408f811e0eaa1bdc08f05120882174c00f0115082631085f483cf174c2ea865a838713540ce41a3943a0bd40d182f283632af412f41a784120bca0d1c13510fd060e08e890e82eb156430340d58c2e13aa066c4ab030502fe21e8474811b13a404640bd846614aa046c02d07aa1a5a010c021157d00760138283095e12e425f84b30ede1d4c3b580b91032209c37f801d000e05d41bd85b7042a220c1158717013e0aec33686c9011a033408e82e8811b023400b8765017a124c53987730386162421e8608817b011c3b240b9850622f2013c283004e069c06a81b1017a0bc2013c0bf050602e44b180268173068c1418275101a02fc0f380b905e1068e06a81850fb60a0c0d182f083cf0a0c0f3429d88a211c2136c27b0d21079e40881e6834f035414181a704d906ae2df829c81ab02fc32c81850fb60a0c3ab80d503560bc23abc659030a1f6c141809f101a0bc2013c7db0506009c44380d08cb30a0c53e865905e105162188ace817f02fc11d8830817f02fc0a247558f121e3441987848deb0f9422646658f521c9c37a879e828b0a0c1784133828a04cc026409b801e026a0c1c1830cc9026e2d8809a8ea30f3c3a5c38908f11cf635282b50d711cde1ea873c8e6b0e242c6470b8daa1c2c035874c8e67048405a47218b721b9a38ec2290fb51aae3fc86ab050a1a82387c4350bff170c1d94221805a0f4c06b419f833e17fc110470d943a051c17c470784fe18843128135101a0bca382c27f047a28741794295852a04a2073c0e705451c0e165894e8e0308d401e820483670b240d946fd871204ec1ea84788df7258c56a46a3943a223a1a1c4e907120d0a16bc6a305ad1be60c3882a87070e0c1a64499897e126209fc13f00991bde21d86048de30b0c01d45c589d208f44a5427b886a) (q (ReplayFast.packedGroup 6 0xe8e2e58498831f132c0c741eb8b7e07aa1cbc4cb0d010d8626386c886af0f54227413f872e04fa0d8c279036108fe0b6870a83bf08fc0ef401d803a13b2197c43308590c5e01a8662862712f437c40d98466036200fc03d003d0b6e013880e85a7138c16d4275850209d215fc5250a050af602a836085771c44129872a811f0f440474245804a1a62097c12f0cfd022e007868f0b6a022a0bac06f0165059e40b874081ab10ec34e408b801e1a3c34a85b101aa1a6a01ac313006a16c4044c6b30d1d00d618982bd0cfe0aec1288175007e04dc01a8565062e02241a481670b62001c0428245065d0226189825105760af433f8175006a0afc045840f01120cba045c251057a19fc189808b048b026c20e408b84a20aec15e867f062605d401a8565121a0cba01ac137007e02bc01a87b10ec6042c03d8089048a026c2d7808b0d3a184c30442a98a820d320bac2a902ea1a2201ac52d0b621a3c04d8025083a00d42fa81a98c261a720bac2bd0cfe0aec3cc403984f200e40d3827081370d54093868f0d0a0d5c1d1800f013619f4006817503520b4a0bac685024e1a3c539867f001e026c33e800d0f6205d4169c2d30d3105d6198817487471a3c007867d001a0ecc052819983321a02093c1270d350d5e093869b0d0a10c4347809b06ae1a64198860886af1a3c007868506aa19f400682d286ab072c342432f8ebe1d8c421409b81361a72169c7930eed049e093800d0d09049e093868f07ee003c2f48a51164225742d285d306ae099c342867d1406256412b80a50eb61ddc19741ff892e07fa134c6af127e1c62129c4c305760e8a086c6170d3903564e9810d16fe03543e8410d857e2a2c00785a5049a217c2f383ed0a36094c12e806f080a0f7415f85e711362bbc15f825d00de19fc03685050d321734340868904661594086879684a7094c05940d5857e003454585cd01e20b4c007825704d216842d185d10baa1a741d885ed080a0d5424584d5099212cc3e686990d8a185c06a87c70f321d021d8c00d0a22121c34c849b0c0a0ec43484269951609a42f4443f887e1a7201bc3f712ba142428a89cf006d01ae16c85d1165201aa14ec613053901ae035867e8873241c33f410f821e19fa1e4c3c9087211da37ec27903450d9e1c687ca837f02bc0df83668df70b2443746b58e221c3c061469f944a1a3a120c38d0481104e209867e85570aac33f46978ba2224a30ec2c310dd1046208867e8b1709fc37d446d85961a1221ec37d06990c560e4814907c5031600280ab0189093e21c824e817f106405f87190b5a1b9a05fc3150e3e2be438b40258b6616c4012867d017e19fc059841980e201bc38c4315858e250c0bf41418e3211b43bc40bf862a18742058419028202fc1c4843d08e90f6e1ed89f30e350f6e0ae83db099612be33a8b4a87b71b8406fc2b113d102fe30e8315081610640a085f5004a16c41ed858b05ed009618a861d081610640a384af004a02fc063810901be2272012c0250cfd02fe20c8315081618742fa82fb10fe162c05f40258b661a1430e83150816106434b877b0b5e00940ae82c7070217d428287f1148d009618a840b08321dec163861d0b5e177c1c085f10dda260c01244af8c3a0c542058419028e11cc21ec43d113910662d8841888db2c3c3fb42e985d21a3a20cc5af08310c562d7831486b70d6c3474315862a16c420cc68f0b621bf41ad869c870704cc1e5875c862b11b41c183150b5e1daa18ac5af070611b418a8419095e132c264834d0ffe1b92257c4af0c3a1ad4376838912f10c5630e856d0d3e0c542fa469f870611b426584c90dca1ffc34f47f192f21b9426486ec8ed712cc26086ec870721f43b58615047a11b4257861d0706165a3b5c46d0c3a15b425f84b3062a1fec2d7876a88db11b43f847ff8c3a1ffa3fac3191709156e3888319151e095a236c61d0a4a17d4236855b0b5e202433f85b3042a05b414687f513321c7a3fac0750b59156e2ad861d0b5e202433f85250b6616c437686dd0dce20440b68943102617c43fa867c90272a0436f48118a4a187423685f48ab7187429285f5047a11b617b814908da156a404c61d083a2bca3ffc389093a18423fdc23d036d1fc643e87f08feb01cc08947f18c3a1b442fa469f869a21f434f46fd8dfa1fd429a87f08fef057433a8b4b05191fd630e85f50dfa1b423f8c61d069a10ec30446fd8c3a05d2023c399008e1a7430b825b0cfe1bf40ba82aa840f081c0ec4229851608a417845798e761b3c37943778af217bc1bb42ab81e20aaa1bbc3770ee11fbe36786808fd71c5458a87608b9300342e487108fd300344f24095812a19fa3f3c6c709151f9643f870c81ab0e2406a46f78dee1a721adc2e90d1500461e6802d09d2140418e801106b51f762e6869a827704ec33f47d9845e0bea3ebc3ed07fa0eac3eac0890cfd145628a8a36882f105c33f47d180de19fa32ec65d15a51f3e0a0867e8f9b12cc261844b0d311f2616c828b0ff21b723e3c4af0966130c34c838f089616523ddc2b90f751f0e3c282f683bb28740a481dc83bf13a40ef45558aaa1b3a3dfc50503f905be117816e8f7b08d417844c580da0e7c12f81551601128e26184c509462be2066c0cd013a001a176c2ed04351ede05a811d01311ed60a3876e8f67287434b47af941e) (ReplayFast.packedGroup 6 0x17e37b834c80af122c2764055943a17c2017c0250b6e03ba015c44b0876140a011c61f0002006e2258502800716ec36e40018006004c02a8001063a0094343870f0045000e001853700aa006c2d9802f047a0d2c30f849d054603a4278804d03be00ac150402f803623dc001853700360d2c017878d054100be02a887f0026127430f811709ba11fa009c0030a6e1414009805500020c7400d834b0b62187c2d780250be209fc33e8279005e0a8447b884b0f1a02ac13b402f8bbe050414b811f01be1d12001c05500020c7400d861f0b62009430985f50b660f9c151820d0005004e02a8001063a006c2d880250c3e004c30985f50b660f9c151800304e208b413740138b6614dc02a8001063a006c1a585b1093a187c009847f0f1a0bcc012861f10fe0a840d382f504e2000c09640138c3e160c179400380061c3c397872905661c42001c7750e621d140dd871a8003006c1a385b100aa187c2d7849d0b66119c22c84dd00ae0004009828b0322000c18d802f0b0a045a017c17b01960cf2009c055093a116426e80010fb6187c17a400180ae015424e845908ce16cc00d85b10c3e00bc11e8001035a0bca000c5b1004a015424e861f0b5e006c1a3845900be16040bd83d908ce16cc02b802f047a172426e854d07ba0c942b6833d1562004c00080a9078210c4223804d00c604742fd845f06a617641bc405f80aa127423385b1003616cc22c8057005e187c01286130bea18641f68150805f13741a3861f0b5e1274012819105220014001831b00be0d9c2fa802f07ca0cfc19e83d90b0a02a429d405f8b06160417d8b450679015e02a849d08b2137423385b300360d1c30f85af0b6200942f8867d00be17d42c1858102f60f6411682f7078204540268057027a0cf420c82fd100e1a3a116c26b034d05ee19d8a9d0681017e2d9861f0be2006c2d8802500be104a0a8c37108c2048433e411785e60bdc3ed82908037015424e861f02a2006c00081170ac60d341bf853516e20d9c2fa861909ba0d8c19e802f0be20644233411782a216c402a849d0c3e05ec2528b71069a149415f836705be10b408b816c82f7054400d8055093a13fc1a6861f00aa0dfc24e85350b1a165c116816d0c320d9c30785af004a16cc073834902f61694184415180aa187c2d7849d004a09cc0a884ff069a0dfc29a860f0c32165c2d9816d06920c243d486b486131ad4163894304ad054624e8151094a0afc5b8834c84e7015424e845900aa1274001861f09ae13741a6837f0a6a0d9c2fa861906c61fb419e802f0fb6032c17a41d78b9217f20bdc54d00aa187c012831d02f5006e2d880550c3e1274003827303ae13fc1a6837f0a6a165c0b68207003505ee0bd8039069105ee4498731004709943a2401b80aa0dfc24e861f0a6a165c0b685f506d61864184860f0b5e16c401285b302f60a8423383490632008c00d806d0fea1ad218cc6b5058e0c6454b82588693187c2d88025041b17c402f41d7893a187c1a4838d06fe0d3426b8525057e10b42c7820d03ae05b21a4c49d004a187c308834d0a6a0c2430c85970b1a177425285f107b20cea139c0550c3e16c424e80250a020c741a6837f0a6a183c184833d004616cc02fc67d0832232202ac5b10b5e09cc346842913da015428285370d1e009430f805f069213240ae898a86931bb411e834908722c6c31d874880bf0b1c53840558d1a09cc21489ed068e187c3098055058e1a3c53b892480ab187c0b6805500ea2a5c373828b09e21f6c17d405582da009430f85af00be1de437686190722015430b405f8ef60fb40b680250c3e2344373861906e20e44230805f02420bec14586ae88531a342d7897913da10a430f869502b61a3c53b84f48c27104c2fa4429832e141429b89430d2a176c3474349851604e417d42738d1a1a3c2d786950c3e009430985250692135c53b861504e6055434081590ef605b410284290b2600fc1c846138b66184a30cc4bd1181184e30f86850c260d343b2853514ee183c30c82c71249186630f85350c1e01d43bd816d06d6185e10281550225184e342868f0b5e1a541a680250c3e14d4469860f884a17d21ddc08b0d0907661e1843f077500ae0d781d9029e00aa306c49d0e6918264e1868e8107020c04980068c0f1f5420b83aa8c0b0fb43d584168bef038400345cd8a9a13b2153c0e1054d172e01f80628b47024404080068b3b021403d80068837106c1a644f7910613da2b3c52703890e8e245850282971534225847b074503c6078814a885303c421440ed81e203b2083c1070cfd042e085867e8213042433f441d883a19fa20dc41b0cfd1036206867e825b04b433f403f807e19fa021c0430cfd0216042867e8127024c33f4091812219fa09ec13d0cfd04de09b867e827304e433f407b80f619fa041c0830cfd0206040867e810f021c33f4045808a19fa210c4210cfd1096212867e81cb039433f40fb81f619fa06ec0dd0cfd03de07b867e81c3038433f44538bee114a2b0c5f70c511566307869c8a2b182434e45038c0e1a72276c60d0d39110e221869c89b7186c34e44d989b21a72224c4490d39131e2b3869c8933136c34e448b8ac21a72227c5590d39112e225869c8877186434e442d8dae009214ec29d08f1103e2de85fa880b0b3431c43b389a216721d8c3ff0d75))) (q (ReplayFast.packedGroup 6 0x5642658699015a17e4064c54d0a0502b62d987150d2a144c33885db05621d4c1a3873e808f00cc06987610f4e1a540ac89188067034c09d80330dc61bcc0d48025083a17d429685410b660d3436e80d507d6039423984750dc20f5415e83408067034c09d86950426011c10e868f01920094086872500660f541c4847908ee0aac22182908067021c01286950066055412f827d0e76170c18981db0e9e08b43dc4033804a1dc417f8087021a132c09d8a1f0896047c0878109007e010c01980ad07961e2c45585db06b2123c23e866907be27ca056c0d704fa02b208fc3ed1156047c3c5421d8b7216c439240c98d2a034c10984cb02761a6410e869b035210742fa85050a5a15041a680d508ea0dc42bd40478d2a034c10984cb006a056c56e8699004a03243bf828f008e1dc2147c15b09960bfc532421382761d840d4841d0bea16c42d9850504261a3c38a80d502b611cc2ed83d50ea5085e17f82e681a71a5434580d3072e1bc434040d38d16177c34a80d30d1e0f4430385b905fa032434c84d5042e166a064c417027604343a880c8842f034c34785b9051d076610b81d90fd1063e3ef810e81a71a04345813b062e043406983d5071211e423b801b08861da40e2848b093e172c02640d3831e021c069815504be09f4343810d0626047c2e1829a83b704341c3827709520e3c11c859481a704342b68695071a14141c880d30e82175c15781da81a7146c28584cb05fe034c1934391821a0e1c13b84a9071e08e42cb438d90e60e1c4c689110e810e1e225810d0a8609dc37b83870699063e34a838d0d0a00d412b825d031e0e7c42f438d82b61a1218bc7810d150a3e147868a860315942fb428f8d2a0c5c34242778ebe0b42067c28f0ebe09dc08740ad88e6033c21f80ac85c7290c2f281ed060217542eb82e286d709fc1b5834a86f709fc1b5c96302910da600d846e86cf0a043864363859610043174227844e1da41aec44306ad076605181d886a7136c3e7827f05f22034221851483e310fc1dc400b807e043c08380e501c2109c3b9800b06a5073609c82f10f0a037415281cd03e216740834353839a001a1a5c22f04fe0bc20edc5030a2a113c2458443009a179c3b4803f0a0a076a0d3c109034e043a064c41707a21f5406443498a2a0bdc2218784868f10740d485f5027600941ea84790b3e2bac2a34341821e01b448a41f781ca042c0fb82a4849f102c0a3824e867f11243e140a789de0c7c132845901aa15340538474867b10742fa433b81aa1452073c2870ebe1f6c3de80e6866710ec143831d82720bd218dc43b09da110c3f2431985ee11ac2c943138a9a1b3c22543098842011408742fb897215442f742df827a0bc2168c2a301ba0132160c2f5025a1e1417942bf827a0132159c2f305ea08940a44291889e159a147c0dd054509de01f804c84e7051c50e84768243048422e4271810e097a137c4431019092600d824884d710fc28a422d85a21d3a108c0e5069900f622c811f063d002e01e836906ba002c102420d8f82097a0f7c4db05f102160218085021d077e0138a1b0d7106ee1f487da835b010c2b2800701c20a8a0d3c0430bed0646313873a819303243034181877619f20b1c1630d3505ee261869882c716c417440c98192043a0a8c1630301045e070810881df1fb40bd4057805a0a241bd8313026500be16286c08037045c012810d00360544245819107ca10242068357005e03bc3d0402f821a0544245801b03220f941ab840d0812009401783890fd6015c1e4868f0d36030438d839b0d49064648481508037006c2918369069a006c299850507da009420681ef0d35006e34a810d03221c2400d41918d1a06440d382ff0d1d069e28283ed10161a3a0c8c4090ca200941b4854909fa05420b9c43f0cd905460868502823f10fc2764057943a11a402b8148822f14141f680ff0153009434d4071859a21ba017c4fd082a13f41b4834d0d1e103408b802f01520a1c142827905b216042bf854d0a0a0fb408f815100e203fc24581490fde2384398856b07920e9c299833282a31aac36786a6822f00bc054828709fa0da401286b9069a1024206868f01bf01c405940a9805e13f42a68369004a037c13e82890d8602a43b0834d0af2103422582e90d820b0429940a989fa0da405483690a0a0fb4012894107ce045c2f6411f8a0a0fb40a8411785720b14151873e81df14141f680cb858a17b2017c4fd06d200bc361868e805f0da427e80a907320da401280cb005e2502065c0cb0dfa16e4345853301be009427e857f06d2141434782e90916112c077879d0ca20f941ab84b50ee103be1f685ed058a02a206fc02509fa15fc1b4850507da0d341f284090d1e1acc3b080ff0a29032e299858309fa15f41b4850507da009407781170196084406f834d08121a3c34186310b861acc2a6876101fe0a3c225411781de14cc27e854d06d214141f68025022e037c1a684090d1e1a0c318811f0dc61d84367815181fe112a08fc54d001e0ba435084b70895045e2a6802509ba045c24540ef8b0613f42be854d06d214141f6802501de084426e848b0196045e07f857881df04cc07740cb819606d2077c58109fa15fc1b486cd07a20f2c074c68f11220a6a06fc1490d45032e0b98549055902ae3e782fa815310341a64063821a) (q (ReplayFast.packedGroup 6 0x3542218011050e00e401281470222136c34a85030b62000c36f80e90e721cbc388815b000a144c2ed83470e59000e00884db0a0603542218011050e00e401281470222136c34a85b105ee082c123806100a6031c06481d90da2087c2fa868f0a0a1a345408002800b0a8c15080ed000a1db2063c41d021e031c14e4111802203ce26d834881d3156c39482b10e21032612288a515561f22046c17b0d2900e601c869a808308bc07a403980720044020827f06f607bc117823d01d21a62020c01100821a640d18695002200e4020869901921474142808d00550326008823d09b603240a4848b04a5032600882850516136c1f1408d90e6057434240418072004434a80c9011a0102074c695098600e400884db023e0be2046c0c90986136c08880e90f1e0b3409982f9028e0234079825a8267136c261811f842a203422184ed0a9a17ba074c4db0222130c14580b509b60c5415040c989b61f3c07a822f01920bd2020c6890bae0102064c4c3050a02d64508684811b2284352404b85ea0bcc09a887880731a6c34086950072147400884db009613b406480b4809700e434a801100961474218843f011a1284015408d89961e242e0808c8193128422540b580961a62046c3af0b4e218a025c4db01920d8201cc6810072004401dc4db0a2900e600884db0076012c04680390d0a1a54008803b09b6110c3c280f502b60b2c524408d8022136c04684ed016a052410b40b58a9a122c24c86cf0e71023626d84430f0a0bdc08e80b480971a5400884db009600e4342808d01ea085448d404b8d2a1444008804b01d204cc3948a15008103a628884cb09b61eec07484ed0a9a15dc25b821509320602074c133086210fc2ff874480971a54265801109b6071407a40418572226a01dc69b0096010400884db0d2a00ec35380e903b61a82074c0390d4900ee340804b0d2a03a4265803a81d3012c00881470082136c08f896701d1047e0ed869481d303a4388404b8082012c33e40f58f9e0bda046c15b059603d2025c01109b60acc140868680831a6c3408695011a010402582490d5e2a0408f424989960922025c6950022012c4fa81db04fa0c4c18d82870d09076e26588a0809700440a3869502b2147426d81db0d1e0a1c20085bb05f21bac3468699009621fa13ec5b90e45092620087aa80831a5404680110f9e136c17b82150081076e34a851d0022136c13e868f0b761c5c15587230626012c1c4887f03b609242c942ab82b2132c37583ed0c061a4a13ec15911fd0236046869a84570d340ecc4d90a050236008869503b208ac099808d0d520ae42eb86a109b6226c35b831302da094e276831901aa1942046c4db028e0232115c6810d2a07643658684843f0e2c349421d81aa0d320ecc0110d2a1a043e784db03b2085e17b816d0d31076626587cf09b6144417b81c5842a1e142bb84430b9906de26d814712cd023e28e81590c0a124417e808e81e703cc059418182920bda099c4db0ebe05241a440e98f9e023614382f480670a041604011802216c401980110d16022c02fc5b90d0900ce33e80110d1600cc34a808d0dfe1a1402f82530d320434074873b014a04cc28140e984a61a64086815d11421b6c26481c480bf0234342801103b21a6c345803500220f44019869501d21a6408682330f060604155835f0a4e017a074c4d51136096c17e85a507da23c41d5408d8b720046019868b0d1e003c33e827d0022087407440118d16022410f868f0d3600cc04683cb087e1a2c34a821700221a64086868d036e08ac1ab40118d2a1a2c10b8033011a0044144868d05ce0af2008c68504a618fc10b869900221a32173c40103f50af609d80870e6d0236046869a84fb02942e08792811b1a54345803304fa1a64086808d0d1a085e2648216838b112c3468389038909f61298685051209f409d80870e6e1a342618216811b0e24025808d09ee0c8c22542ab889612f42ca421f843e0224345421f8d2a00cc345869b043e0eb4052868f04d604341558698836f0e241b481b6843f1a3c00782bd021a1a6433e821f0d360aae13e82aa857b1a3c007867d0d1e0af410fc21f01490af634d82ab058a100459582bd04fa1a6412a868c85c70b1412d42bd85560b14200825b0d3208cc59581cb0bda1c5c28281b685570d54116c2ad051209c20e2c04b09ed06a62618511080219e20c0c44b0ab9052e04387f904bd034e0cb813b010e1fe439b403380661a02020c159008100ce345803301a60602099c10d004a113c245814b02661dc420a875081a71a2c01987770d3204341e88503074604cc227841501a500ce345868f001e19f434a868f0d1600cc0e281a9021a1a6413e869a838b08b40e2828e852302a434c428f8b661a6a0e2c6950d1e1a2c01982c50802132c13e8699051e0e2402582910b7e11ec2f685050a3a228c0e242918896245c306428f858a1004595868c84fb0b14200825b8a2217b2116c68b0d2a00cc342868f02b6096a025c04b06b9044e0ad84cb022614144bf421d835209aa109c4c70a05076e1ea874a806700cc34586b30d1e06062dc8180823f16e435240d3821a11e4239838f08860e8c02640ad80e605fc5a586750bc623e2023c2e30bd900ce34a80d30066011c37186f3004a1a642d982530db9011e06980a90066011c14681a90d2a) (ReplayFast.packedGroup 6 0x72a049c093061100a605f8023003e000c34a802902421a140ad819307fa1c0a0c9c15b070a064c35481bb046a09da0e2c43b02da0bca0c9c15b09960e1409c8193073a144437581a10a0e0d941fd86c71186133a0c9c31d087607343a64121824219f209ac43b0626140a090c685003e0a040e540298052064c33e80bf0d2a000c00f80230d0a0ff4165825b0d3210ec3004029817e008c00f80030d2a04d40c9812108761a6401486a50d4208bc0dd86770d5106ee0dc82f080531a6428881bb0cee04e434c81bd038a1b8401482f10dca085426741c582721e1a0dec7870dcd06ee09c87870db9064e0c9867c837304f413b4193803e05ee1458680826b1a5405f8023003e0b6400183f7026a05ec090843b0d320e74288804682f705ec35286a1073a08bc078869882f70fdc16c87c9027202640608817073a08fa09ac01f0d2a12cc015808c82430c74179822f0d41002e11a813d001502fe14780be823319d4502848c817f2d2405f40fd895606f2074c04506dd02fe34d80e9017e1a3c001801f13a20fe433e85150862048205fc0e90d0a03f4001869502b602fc34740fd803e008c340828b13a21e3a074c69b023203f43478695003e274434280e90cf9046608c801f13a204d42098425045504d600f813913a2008c2fa85410a5a0d3419f85148233007c4e880230cf61fa434a89af01fb007c34080fd06a9008e098869513ea008a03fc2f10ab201fc08c86f5021104c609a86988047008c340412382621a82011c17b026a1a640118123000504d600f81130055048e118869a81af00b4255813501ad008e00f8023050a1a540bd8003024610ec34c808d0a261a6c0c0c13300cd05ee2d98022828304b415f40238d0a008c3ee869480470504089801f00460b1c34a86710d3105060a0869502ba044c00f8023011a1a64289848d0b520a340a4cb4b0cf9050600f8113004602344e8869502721a6428984510a0504de21d8130826b29bc40681ba82670fdc33c41278d02048e14282f3101a04b417a411f84fe258c15180dd05a2203416f4113874a1a52088c5030a2a0bd4179811510f103c621d83a305ee145408a82be81df0b640a540cb887617c2064c7d50441031e1648b2080f31a542df847b0986126a00fc68b003e16cc064801e80bb03840b8404b8d4e022c388401f8d361a54001801f0d16017402580678b721a3a02ec7dd0d09007e345801f000616cc063404f80be1a3a01cc2ff03e9007e345800313a61a6c345803900061a540888067003e19f402e805f058a0ff4027885f090e095a02ec699045a1a142648233006a0174243807904ae21d442f83ed01960a0c077868c819703c4394405d806a1f544c889110bda179c1f685a504ae055402e811280f3092c01a8256803f019c33e801f0196146c2858197023e032c1cc822d0d0a00d4006c00d0f4618cc03c8155090a072c346849b037101e603c825c82271ca43a082830179032e33e83990196013c08940cb806a17b42f383fb07e216842e987e6803f19f40cb801f0a16146c08f822d0195047e16288e514a213e2065c01f07321a1401a80778f4618cc19480790912097200fc67d009e08b400f404f87fa032a00fc91107321f5400f83ed009e00d454580350bce169412c83fb06ca0dcc32d404f8faa0174389401f948617b417e8a1304ee013c01f801f0602041a033c68f024e047c282850b0a360ab412886990466115c03b8067045a1aa40d6820480cf0fdc09182c500ce118203bc3f705fe2cb4466813f058a01da08fc68f024e19f411682c516410446345800300721a5433e811102260ff41714113845a1a12088c4c30a2200d41ce825b0bce0fec1fe85a503ce0dcc12c40f18faa0172018c20503fa00fc0218497006103be1e9802d09d214ac40187d701db20d40f440e980e6044a064c003018f16c404d403980720a3401c85b307321a2c04d8002817f01d40c9405d809e033a01cc0390d16274c001403980721a02014c7d507a6013c014827680731a6c02e85b900710176345803900061a541cc868500a7132c01a815b148e142c28d87c504ba294442f866107fa18d2027c13704ed00e634d868b00721a5434780030eee19f408e83f708c2115c1d8804b009e1a2413b822301e1013e0f68137058a0fd459583788097147459140398d2a000c01c868b00961a0434d86990d1e0fdc02783b103da01740298123058a1184595806794a20de202ec4570d11014e13b85650472168c005404b8eee1a2a01cc0030023049c34540038006004426d804b0a05000e00884db007209ac00182850b62014c145867d04fe1a5401d841900ba0a34388871b0b9e018621885148077136c01d826f01e9014e01c80110006136c145827f050a0f8c0a480530bea1504296821d0a29014e26d805309da131c36840058f2217d2001c01100060a0413c80390022136c33e85b10676140c1358515088601840338005017e17d4282869508620f6c0a040bf8022136c01c80bf03b21b4205fc01109b600e428a846508c6018413580250d2a12c4222832301de02fc289824480cf009420e87cf067a0bdc27e84950a8e03141b6876d021e042c150806680c3004426d80390a060cec28a811100a605242fa84c70551000e01c801109b609ac00189aa80a7136c22184690f85000e00884db0a2a)))) (q (q (ReplayFast.packedGroup 6 0xab41428757001202ac39d81510362001a055c00f0006237c132845b0aca1d3a00bc801011a005c3b882550e4902363b085b30e29019e340869900061a54174800f1322019c469879f011a1a1c13f82c106621a6a04ac431081d023600786950ec219f429b833100e61622033c991001e000c17488050d32019c038c9c30cf9019e00780670516009c00b873a80cf000c34a800f0ec21d4c39587550a6e0cc4016843509d615a42a684b30ade103a02ec573066a04541784051809a072415240178c3e1e3a007c00f0ada1a54046819b0d0202540558285002e003c34a85130946019a00bc0950b72025400b80ab0d02000c00786950a26014434f85d1050a01c435785e7059a0adc07f87cf0e860fb4059806d0212017412f4071850a000c028800f0ada023434a851301fe011e26280b30cf9005e00b85b90d0202ac001800f0d2a144c02880170d3e0b64346805101a60b3434a800300a22ae4007401781560144007856d011a1a540388017008e02d200bc695001e15b40468051002e02d645086dc80e3228438b4047800601442e8800f0d2a011c166889a808f0a2c023401780a2003c2b6808d0d2a02d40558695001e000c2de80510ba20b6444d82c90e2e01c400b80e2816b228438c40ab800601442e8800f0d2a144c047861d11360b242dc8714812b0144007856d011a02d434a408f86b6000a038c695000620cc00740518d3616cc0288685001e1a544fa8695001e000c0ae89a302c6144c4398071051a1d840c886f280e3003c2b6808d0d2a057428980030b7a1f8c24640518d0a003c34a89f51322014434a815d001e144c377802310e60a3431386f280a301444c88695001e144c001856d011a0574257867d02c6023c3cd869502ba003c2b6808d0a2601c400185bd12b21d52047c69502ba003c2b6808d0a260aec36f873b00ae01c6257867c80af18841c0405180a21a1434a800f0432246a028c0230d2a1bfc02b87170ee21b94396815d00a2009c14687410d5a09345a540578dfe1a1400786950a260574439805700e21bbc14686f30a8a1e2a038c695001e144c001815d0ada02342de84350779015e34a800f0a26000c0ae81630ada023424685a90f3e052200bc80101b60f34066801701ad011e09c80c8801f1a6434a80f70a3a000c03880f7008e02fc00780570d2a147437e868102b2132c08c4057943a0a1411e80aa801f003c34785b9017d003e02b800f0d15015e33e8047017e015c14381a280af1a5407b851d008e02fc33e8057072e025405d86e302461d4c4c5808f0d1d048e05f8067008e0e241ea80570246000c1cc82e90dc61a5426580f7000616f42e8851d008e03fc1f6840107e60ffc09d850d031a11c202bc0bf032e015c03380f70006174434a851d017e0e6417487530992101417f849102aa052a02bc0bf0512048c00180f70ba21a5428e8047057a015c166868f080217aa091c0f70d2a14740918095017621ca091c69501ee147405f812300ce1a54001839905d212d43a94123817e0a2434a80f7008e000c15e82cd103503de34c8047015102560018ab30d29011e34c8095008e2cd400140958d2a02fc0238123024e04c404a80f70b721a5436d80030ba214742de8b0f0dce03fc1f883fb0a1a124431583b50ca611541958302812b025405f4131817e049c0918695008e1474001813101ee1b6c2dc8921047a0a140b884f10266050e31386868267099407f874307da03842f9813d021104c605f8123012b02543474127808e1a540018ab30d15048e00180470ba21a5428e899282431a8407ec143000d011e00180230226011a07bc15502b2048c12f40e78622154a00cc69509660b9406680fd0032036a05fc685017e000c34a82c9103502fe08986990006008c023c0010d3500a600185bd0f05008e001801f82c61a2a005c2f70546037443f40038006039c39980e7000603dc34a84cb017e007c011802904a20b640988511008e002c5148687099614441b2827905ae097c1fd81550342141c090400b8b7228a416c82510996144402385df0e3a002c3a1404787ee011a005c00b04ed03de00f8023005202fc34a80f70b72048c093869903521a3a093c123038903de001801f017e00a4091869501ee023434c85110301048e142868081ef10ec09340e7803e008c0148695017e000c07b81230cfa132c1fe8287039e04dc34c8511026606ec2dc87430aca039c0034123817e000c07b802300521a5400f82d90d56048c04686990cfa0ff40c9818f03770ae412d41938a2204ca0c7c5b9037a1d0c0adc75f0fb5048e16c86ab0876192409140f7817e008c014801f0d2a03dc265815b0a2219f4143808704e204e40aa88b5031e07e4178415b8052007c34c83330cf903de00180bf004600a400f82d90d2a1aac0e2808d0d321444099809381261a8435780950f29024e116872080531a140148093017e24fc001409380521a5405f8023003e024c0e280af0d32072c07b82a304ee04f432e40f78cee1a22049c003017e00a434a8023003e024c2618511073a0d9407b815b14c61bac28383fb0243070c36340f78242007a056c0f70549024e090815b09960e140568093025a04f4177804d074606e43a6409383260bdc21d874d0efa159415184390cae03841a68093000d064e11a816d04ee1d32090c68104fe) (q (ReplayFast.packedGroup 6 0x1a5400280010116014c305868080530004027401380021a3c2d886950052000c004801900021a3c3458013160a017a009c0050012004c34580190d2a0004347803100a600e42dc871080732c7400140318012006434a851b0a16144400185bd000a1a2c2e880010d1e022c2dc871105aa039c0eb401380260024018867d0072012c00c40398006002400c80050d2a0004347800f0d0208b438a871105aa1c3c38d83c7061a0b9407f87d705fa098a018c00513a600b6004868a8027002400c8003000a158434a851100261a6200cc00302c61d82009c5050396004c34086950992003c11984bd1702165a009c5050d02000c2de80010d1e0014007855d0a9a1a5c56284310b72004a00bc8ad0d190026000868f0b620004347869500ba0022009c71b078a1c5a004c0030b7a1a543c180090c4e1a02004c0130d361a1c00185bd0d2a1e0c004803f14521a2416c81cb0032003c00b842108221a642a1834c802f033c096813d002e013434c85390a4e072410882a48033000c2de8695000a1744288889b053e08ec1328066802f04b409e8785009a072405682008013000414680090cfa003c0028003006604e4140845302da0bc2009c0010d1d0026000800f0012024c1aa400980021a54265802d0d1d00061cc808f0002000c2de8695000a0e640048019002e132c34d8699135a004a000c003000a0e640048019002e1a1c34d86990f5a000200cc0310032000c2de8695000a1a0414d88330a8a00e43464019803227b434a84c3164900fe13280028063072c4f680198d36002600283f70d2a000c00484cb01fe146c28585d10bd22cec1cc82e9033a067c2448645027e199a004c0030ba20e64002869516760022002c0190d1e000c00c82e90d160014018800f0d3205b450e80f4800b011c00185d10d2a00143ac80310f9e00641748511113603fc1f683f300fa019c14a8695000a000c023851101fe01f41f6807900621f3c00780810d0a021c087803f09e50206001801905d200c40028695008e17443ac8511113603fc1f9807d13aa019e007806707c101f62658a63073e25fa033c00f00061a54320862d08fa153c0e084fa808f00c402389c30cfa003c34d86210066072a023c0310f9e0014007804700ce020420e85b300f9020639281ad050e021c08380e10419019e0018031001e019c31080330b6603e438840678d2a132c39282870a4209c2032c1ad0f0a0374085404780322782002c067008e00c43e780050d02003c2268684800b0a4401887cf001e011c34a8019000615b426180650dba1bcc310841d041214143c881f713c21b840418081000a083c1a280a708621992032c0650e0e1a6a032c0310f9e003c3c380470cfa019400780310d3610740e5807d8f9e1c9410481f713cd0196001804700ca09944e1871080cb00c4007874f0c420102023c00300ca00c400787cf008e1a64034c16d143a0bda023c28f0d2a144400780310f9e000c00c82e901fe0fb402387f9045a021c0a584a30dca042424183d500d1011e001828f0d2a130c28880ff00fa09e4023407d800600641748251051e174434a889b001e00c4261851101fe0fcc1ff8091059e01f414286be81231a54007864b0c9a18f4316815f0a0d01f633e869509861314059403180321a3c01880df0cf900c6033800f00621b6434c807d051e00c2046c2450e4900c601886850d2a019c0a3800f00ea23f43b78686806300c4033800f02f601f434c8a1d0c0100c6033800300320ba4007803100ce072c041c147004e0a04379862105e900c60a386dd0e4a20040184081828e1b7c39d828b006100163798621049e001203ec003066e1a52033c00300cb0d6c00cc0190d2a0176265802d8b722c94342401980321a02011c1cb00bd006600c802d0b721a1434a80230a22012e0018b050d1500b60168147001e1e1a018c6210fb100b600c800f00061a5401681630cfa1444045886f01fe0b1415783ed0b721c4c03c81530106069c3af812e805b16e4342868b001e0dac0e540198d0200b400c85b900061a145298686805b00c41e8800f0d3208cc141804b09d200b405e880301da0d0a025c031014a0eb434c831f009612f4270404b814a1a5429e868c803300643454031803200c42dc800300ba2c74025405d8e2a264439540318d320064018867d01161a2a018c113001e05ac33e83bb0e29006602f869900321c143434019800616f448940098d02003c047801707ee000c34a82e90032019c00488cd00da1e54342400980060ba400b808f0032002408981428013019c34c800f02da0fdc001826100121c5c3568795055a0a1407f88df0a0a00c4048808101f900260338699001e00243428a290f29002627480030e1e0984007816d0d4a1ac43ca82ad050a1d5c0048a5f00fa04840c3806500b901f600185d1001e125c3df899280cf1a64007816d0f6e19f200cc08f002e1a6434a828b00ce006403e84c905fe1784342407d80ce003c0b683f70006174438b82ad039e01f40778007132617a428282b902561d0200cc0270516003c0b680030b7a1a5412a84e9005a1c4401088350e1e001c38d809d003226b2033c003037e18da00bc68f00060ba403380170a5e1bca00bc699002e023434d80030b7a1a5426489ad0001005e00788050d32005c04689ed0d721dc439284e90f2a) (ReplayFast.packedGroup 6 0x1b740188699008e0004014834d005a0dfc150814f0eda081c2c84029824a074c57582a105a21db41204001887200041a682a3024a2bac0708007007200a2015c0df0d36014c34240118e221c74389400d8032002400880e5001a001401580e7007a1a64345860b0eed00460158005002203e4017c725005e1c52008c00d0056001407c80050d1e1c9438a80110c9e040c02f813b0a8604640428565000e01ec08b402b801a0394022804f0d3603fc39280050e321004015872303f6190a027c045001a03940138005009e01443bf86f300ea16b4321405180a2013e00287190e4a10045998642808b039400682810272011402784db05e9013e00680e5004e0114015800500aa013c34d82c902560fdc4b0405581ca0034022802b000a1c643928079009f013c0724045801a039434280450d3601641648055017d016600280590d1d011634d8685001a01fc0728027008a021e1fb897280ff190c07240598272016203cc3f70e46145c01386dd02720a04546806d076615340b0807e809f04e4140804f05e1016616c8099009f08d4279404581ca058400285c70ee9003600680050d1e041c33e80050c11003634d800d0d0a037c2008005152e19ba006c0e5008a0014006804f0d0a016401e8071010e04aa038c4db0246145202cc685000a016434781b30cf9016634280df07ee205c02c400d81ca011416c862701be01c400684db03b21a140608079010f0b2416c80c10f9e001407e824d02ee136c2818515054209ac22180c50ed901e63e784db024610f423a40718c4e0fdc342881712e60166344805385b206e4089403189a20fdc28b834f0bca0dd40f3803101d9004e00980db02510116022869b0d0a014612180de808b0014044868b00a6001407287cf00b20114342805100cb01c43bf4051800a01440478079089901460028747128a0fb409486270dcd01160028627002a01c434240158f9e1dfc38c87650dce00540958157143a27ac211401588721f3c0288657069a04640228065021e042c102801501c2025a02cc0530f9e0014072862700b2021c342869b011f022406081290d42022e3f986e0810f00143bf87190e8e1b9c442812880b3016434d87cf000a0224342811300f30efc16485d10b7a1bec4a283590a1e0fcc33383950769016631387cf000a1dfc38c80130256287400540138872014432b834d0232004c1be80e8809f0624047808b05b609fc18f8ad50122013a029c01100a6016400880df00f21c9403ec9c30d7101e62e88a31025e1a1202cc0df00f21a6a027c04f00b101e62e883f7000a022404e8a3101661a1406082b50dc21aa40c1812880a700142de80e500fa014c06a869b0ba20ce45948b35052e1c4c03c80ea80a716f400280e500fa021c029868f0d360fdc2e88993013a0a5c2828081131e021c38d80c30a52155c2a68007028a17ea040c039017600a2029c011010e037c0988053052e1e2c29480d90101014e04380790cae0d34009805300520a8c05585f6826316f42e88a3113260a5c28280eb025f0b2403540eb810e1c6c06185290102155c2a685fb08622b3c0038039005202ec06cc1af054101f6008800500fa035434d833901b22ca438940d98ba22cd44c985650a0a1d7c15188f701d6013405d870081ab09a43bf407d80fa1a6a04ec5d107ee28c43f082c90e2501f600284390d1e021c2e88a311326141403e873d0d5101f61fb868502fa01cc0aa80d915e9018e06a840d08e5017e16186c0807b112c03e810d007a0e2402f809d00c503fe0f980de8097008c02540b381fe1414059412d85ba1a62095c6e705ba1df2093c7cf09b611cc091c4db08861e1407a41218d0e0b24125865881430f2c22080a105da0e4a08cc40d08350456164872f13061b9a089c0c100ca026201ec44b021a00f2083c2370e29040e26686c081fb247433e40f98d1603de01a86c081df145c37d868480a301e4206805081db0fdc4ad89928063195401840c78a2e031a073c09b0d150046002801081cb00241aa40df800a1a3a06cc2fd005102ce002805b045e036405940dd859218da06dc3ed0182205c3a1405181ca07dc09e812d00a1012e02580d98162081206bc6f311621d3a069c14701e500ce2298b290065033e0ab819c803f007c34c40cd85ba1a02064c2c9017f257c437403782ae134a000c2d30001000e0018036817b10ac00040bb82f2000202dc05b000102d60b78000816710bc00040ad8daa0002055c1690001029e00186d2813b0cbc000409383a20002048c6bd0001023e25680008117157c0004087894e0002041c30b0001020626f800080fb10cc00040798c8e000203bc00303a9019e06c800080bf0a4c000405d82060002029c53f0001013e0b2800080970a64000404780061ff201fc4e3000100e618780008063000c182402d8a620002014c4930001008e2998000803f139400040198b5e0002009c3070001003e2738000801b136c19d40098b6e0002002c5b50001000e240800180020014001800907ae058a000c0010d1e1a2c011800d001e0584002826d0005003e0068023001e190a006c67d00121ccc00240098012000c00685df003d00360048003003200340148b0500590036004801900261a54014802d011619f400684b30061003634a80050002022c029867d006a01dc00686808063))) (q (ReplayFast.packedGroup 6 0x1304001801583560032001c0130022000c342802b077e00143e785d10bbe065c000803d002a1d1c0d24003801a004c2608685019e1a1400980110d32003400085d10b7e0c8450e816d003603d4165824307ea000c4378017128a029c1d085fb08620eda00bc2cb0ba201bc05b811d002d006e3af81dc802f00140d24013801a00440008013002e00c42a88027005200c4000805700360032013c0110026005c01880ef004d00c634c8681047a0a2c3864027828e009c006855100021e1c014c4bb0dc9009e34c814700d1005e0098025002e00640068001003716643b84017804a006c00983bf002d009634c868100221c141aa4017801a154400084bb0e2d004e0088685002e15b4012814700261ba43c380c900ae1e2a009c029077e00340a3855100321bcc013828b0e76004c114806d070500ae165800d0ba226fc1fa85090806071a014c019028e00a43c386f2805315b4002814700020b643c386e7013208d40508784804b003400b85510d0a004400d8025058e19f403782590b5207aa012c019000a003425c8551077e1ae43bf80730752011c018840f07be10dc203865f0cd5006e34280190036009437986a106c6037a012c01b0022006434280050d36174454b82cb083e17a4200836b0e5d006e00880190d0a0b643e7801b00721bca00dc7cf0696072a00bc68500221a640128a1d002e00a400d83cb028e1a6450e802500020b6401586f3000a1b9c060812108f20a04051838f043500ae00f823d005602a200dc78b0dd2007c11e801a8057287400d4029802e004434c86850d02001411e801f143a0094032801b8ba20b242f4886f14aa0d64282858f0a9a103c1ef81c6802f00443428017001a051c057869902da0094000832105b2006c379809907de072a00dc027000a013200bc00d0d0a1a640088001002e1d9c37484bf0051005e006801700221a6401280010642006c25f80290de6174416581f3128a21bc1fa86e7014e0f0c04a83b68053287402e832d00cd006e50e802500021dc435686e500de019c2b8838f0b161cb200bc69900221a0450e80408023005c00c80330052006c01980290396003400887250e461c441fe802b059a294452a85ed0a3e199c33980490aaa1b72024c00d08760004145801f047a012c024848b0fb500ae21d8711026a1f24300401183961c8c0158010809710ec4b740298066013c1aa80290d32014402986b90f4a077c0254053858e10ec1fe894d0bda012c2828515017a10c4556402980660d54027868500aa1e9c21d802900a6035a02ac699006610ec0298005010e1a3a014c43b01e200a40884053800209fc00f823d05f20b6c0a0404f809e00cc0288a1b0cf9014639287230d4a10ec0308a3e809f00cc34c843b004605b417b811d0282122c2c984ed06e2288a025c6f3127e1a82019c01901be00cc02786848067003406f804b0d0a0d54019827b02c21e2a019c3f7006606fc4a2404d801a00041458699003e08f402d805d004606d405881fe8097003406f80010096154425c8685009a1a340f280c706ee214c35c81e302fd013600680df009612e434288ad0099012e06f86850096013e06e869a80971a1406f8399009601f41cc83f700d6205c04781830d5101361cc80010ee2065403581668097000434c823d0095005e00680010972005a025c05b0d32007c025404786a21462022c67d000a27143474031801a01cc25c817d03c216aa009c00d097215d2007c0470019000600c800080071ac446c874480031a6c0048031001e0014009800300021a3c20081fb01a5004e00680130089011e36e87270e210116191869900060f5400087b3071200fc3f6827307ca2502018c0090006003c00280010d1e00b626d81f30d4a0e6c135871a8027000c26d826a801f004c00780008027001400084010d1d003e2c3868480071a6c004800f00020c94009800500060b2c16682b90e26056c3b7400387fa25140018a710d1d000e38c80030037032c34c401380020014236800d0b7e0ff442f82670e2229c4397400f8cfa1ccc000c0090d36000400783d50f9e0b64018802d0026136c031868501821a4c10f847306fa110c1a682130099004e009801b025a0034391803b84320bea00dc5d107aa1ecc1c48a1d007e09cc00d87d2805b004c0cb8045007600b2022c3d50faa105c041403b8026065c3e78005143a1c644b3811480630034000800f002613043e782d9000a1a3c34281010131004e009803b0d01004e01880130f9e003434c85510a2e12e406487c90f5d00c600680130d320f543e782d9016a001436e86e70132044c06082250f0a1b8409382b50bae083c43786df0a0a0a0413a809f0a9605340688203137e03ec08d401385b200143d98389143a10342e28b10801f002434d8001001e065c009868505ba0b240ab80310d6e05fc09583cf082e29b4041403182ae0b24018817f0cf900c650e80050f9e002c018401380261a1201ec2d90182044c0944013800a1f3c16c8012801f000434281cb001e0b2434083530e0a02fa007c1cb0f9e0b640078039800a1a843738113011500ae015813680631c644588742805b04ac38c400180120002015c0f1087600a6175800a8003000406f869b07ee263c342400f801e08bc02d827f036a06140a0834a800300ac06f8355023e1a6c21c8325010e) (q (ReplayFast.packedGroup 4 0x60008005001603dc081802f01c20a9c09d807b02320422003c01900060d54010800506aa000c04d8699000e03dc00e4007800a1a641aa80170006026c0078007002a004c00d4021804206643424021801a037c00585bf0f25007600e80118016043401182270159003e0068011011a1b742608565001d007e00d801d8d36002c06f800d006a00742df82e10935006e06f800d0642006c2df80e2801f037c00685bf14261c4c311800e8037002c1e581f080270004002800b017603dc081802f0025005e005801f04660a0c05c8021000d0056011803f0101004e09d8043010a024c08c401180020014073400f8bae01da005c0090089000e3458001801200440018001036e0d52000c00300220004007867d06aa062c00580150026006400d86f2802701c40378013016d005626d837b0c49003e006800b097200040088003001e0c84016868f02e60054348400f8d0a0d54005800300220d4c066807080171a14007800a80270474079400f82ea19f2005c6850006004401286990f9e136c00788b100161a22007c16d01e9000e00b800d0006004c00880270076003c0068147098204140e5400f804e065c3da800e804f00342608027019e1a12013c6850d3205b41b381ca8007000c00b401b8e4a00dc3b8401780321a6a001c00d0026) (ReplayFast.packedGroup 1 0x9000600043bb80df001a16fc4ac800b0d0a02940e540018032000c1aa8021000a0d54001809b000e1a640008011003d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479626 : (runProg 6 (evenMask 217) (s2479626,get4 s2479626 0) p2479626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h3 h28 h44 h58 h64 h94 h95 h122 h124 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479626 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z1126 u94 94),Z2348,(R (R Z3235 u64 64) u191 191)⟩,⟨Z472,Z1426,Z2541,(R u3 Z3899 3)⟩,⟨Z691,Z1729,(R u101 Z2742 101),Z4008⟩,⟨Z945,Z2050,Z2888,Z4139⟩⟩,⟨⟨Z181,(R (R Z1206 u8 8) u23 23),Z2373,Z3306⟩,⟨Z526,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z2627,Z3940⟩,⟨Z771,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2776,Z4029⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2923 57),Z4158⟩⟩,⟨⟨Z288,Z1228,Z2415,Z3522⟩,⟨Z580,Z1514,(R u60 Z2656 60),Z3962⟩,⟨Z800,Z1869,Z2799,Z4053⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R Z2222 u105 105) u123 123),(R u60 (R u57 Z3002 57) 60),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩⟩,⟨⟨(R u71 Z370 71),Z1341,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670⟩,⟨Z631,Z1620,Z2683,Z3983⟩,⟨Z891,(R u101 Z1935 101),Z2841,Z4077⟩,⟨Z1087,(R u37 Z2281 37),Z3167,Z1087⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1161 71),Z2356,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z479,Z1434,Z2560,(R u3 Z3907 3)⟩,⟨(R Z701 u94 94),Z1751,Z2755,Z4012⟩,⟨Z952,Z2054,Z2900,Z4143⟩⟩,⟨⟨Z185,Z1213,Z2377,(R Z3313 u124 124)⟩,⟨(R Z540 u67 67),Z1501,(R (R Z2642 u113 113) u123 123),Z3944⟩,⟨(R (R Z782 u8 8) u15 15),(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),Z2784,Z4034⟩,⟨Z1001,(R u122 Z2155 122),(R u57 Z2927 57),Z4164⟩⟩,⟨⟨(R u71 Z321 71),Z1234,Z2424,Z3551⟩,⟨Z591,Z1518,(R u60 Z2661 60),Z3968⟩,⟨Z804,(R u101 Z1892 101),Z2804,Z4059⟩,⟨Z1051,Z2254,(R u57 Z3012 57),Z1051⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z2465,Z3746⟩,⟨Z641,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2692,Z3991⟩,⟨Z897,(R u101 Z1939 101),Z2850,Z4107⟩,⟨(R Z1097 u150 150),(R u101 Z2317 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z1097 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1174 71),Z2362,Z3292⟩,⟨Z483,(R Z1444 u124 124),(R (R Z2567 u58 58) u178 178),(R u3 Z3923 3)⟩,⟨(R u71 Z733 71),Z1757,Z2764,Z4017⟩,⟨(R Z964 u67 67),(R Z2059 u103 103),Z2908,Z4148⟩⟩,⟨⟨(R Z189 u67 67),Z1220,Z2382,Z3380⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1505,Z2648,Z3952⟩,⟨Z790,Z1847,Z2791,Z4042⟩,⟨Z1008,(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),(R u122 (R u121 Z2978 121) 122),Z1008⟩⟩,⟨⟨(R u71 Z362 71),Z1288,(R Z2434 u103 103),Z3613⟩,⟨Z595,Z1554,(R u60 Z2665 60),Z3974⟩,⟨(R u65 Z849 65),(R u37 Z1906 37),Z2811,Z4064⟩,⟨Z1058,Z2262,(R u57 Z3106 57),Z1058⟩⟩,⟨⟨Z453,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2483,Z3816⟩,⟨Z652,(R (R Z1653 u94 94) u95 95),Z2700,Z3995⟩,⟨Z904,Z2011,Z2863,Z4112⟩,⟨Z1105,Z2332,(R u122 Z3196 122),Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1195,Z2369,Z3299⟩,⟨Z520,(R Z1469 u157 157),(R (R Z2616 u19 19) u179 179),(R u3 Z3931 3)⟩,⟨(R u71 Z746 71),(R Z1762 u97 97),Z2769,Z4025⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),Z2117,(R u57 Z2919 57),Z4153⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),Z1224,Z2409,Z3472⟩,⟨Z573,Z1510,(R u60 Z2652 60),Z3958⟩,⟨Z796,Z1859,Z2795,Z4046⟩,⟨Z1020,(R Z2218 u105 105),(R u122 (R u121 Z2982 121) 122),Z1020⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2444,Z3663⟩,⟨Z599,Z1606,Z2676,Z3979⟩,⟨Z877,(R u37 Z1913 37),Z2834,Z4072⟩,⟨(R Z1072 u69 69),(R Z2272 u124 124),(R u57 Z3116 57),(R Z1072 u69 69)⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1421,Z2487,Z3866⟩,⟨Z682,(R Z1657 u95 95),(R u37 Z2712 37),Z4000⟩,⟨Z909,(R (R Z2034 u8 8) u39 39),(R (R Z2884 u64 64) u184 184),Z4134⟩,⟨Z1114,Z2342,Z3231,Z1114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1127 u94 94),Z2349,(R (R Z3236 u64 64) u191 191)⟩,⟨Z473,Z1428,Z2547,(R u3 Z3901 3)⟩,⟨Z693,(R (R Z1734 u2 2) u33 33),(R (R Z2748 u113 113) u125 125),Z4009⟩,⟨Z947,Z2051,Z2889,Z4140⟩⟩,⟨⟨Z182,Z1209,Z2374,Z3310⟩,⟨Z529,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z2630,Z3941⟩,⟨Z774,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2780,Z4030⟩,⟨Z997,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2924 57),Z4160⟩⟩,⟨⟨Z290,Z1229,Z2418,Z3525⟩,⟨Z581,Z1515,(R u60 Z2658 60),Z3963⟩,⟨Z801,Z1870,Z2800,Z4056⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z2250,(R u60 (R u57 Z3003 57) 60),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩⟩,⟨⟨Z386,(R (R (R Z1363 u19 19) u28 28) u155 155),Z2462,Z3689⟩,⟨Z632,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2685,Z3984⟩,⟨Z892,(R u101 Z1936 101),Z2843,Z4078⟩,⟨Z1089,(R Z2299 u173 173),Z3178,Z1089⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1165 71),Z2358,(R (R Z3261 u95 95) u125 125)⟩,⟨Z480,Z1437,(R (R Z2562 u58 58) u178 178),(R u3 Z3909 3)⟩,⟨(R Z702 u94 94),Z1752,Z2758,Z4013⟩,⟨Z954,Z2055,Z2901,Z4145⟩⟩,⟨⟨Z186,Z1215,Z2378,Z3318⟩,⟨(R Z541 u67 67),Z1502,(R (R Z2644 u113 113) u123 123),Z3945⟩,⟨Z785,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),Z2786,Z4035⟩,⟨Z1002,(R Z2165 u105 105),(R u57 Z2928 57),Z4167⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1239 57),Z2427,Z3601⟩,⟨Z592,Z1519,(R u60 Z2662 60),Z3971⟩,⟨Z808,(R u101 Z1901 101),Z2805,Z4060⟩,⟨Z1053,Z2256,(R u57 Z3013 57),Z1053⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1375,Z2470,Z3752⟩,⟨Z644,Z1649,(R Z2695 u124 124),Z3992⟩,⟨Z901,(R u101 Z1940 101),(R Z2855 u103 103),Z4108⟩,⟨(R Z1100 u150 150),(R (R Z2325 u105 105) u125 125),(R (R Z3183 u58 58) u190 190),(R Z1100 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1177 u95 95),Z2365,Z3293⟩,⟨Z484,(R Z1446 u124 124),(R Z2590 u113 113),(R u3 Z3925 3)⟩,⟨(R u71 Z736 71),(R Z1759 u97 97),Z2766,Z4018⟩,⟨(R Z966 u67 67),(R Z2060 u103 103),Z2909,Z4149⟩⟩,⟨⟨(R Z190 u67 67),Z1221,Z2385,Z3415⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),Z1506,(R u60 Z2649 60),Z3953⟩,⟨Z791,Z1848,Z2792,Z4043⟩,⟨Z1017,(R (R (R (R Z2195 u11 11) u35 35) u44 44) u171 171),(R u122 (R u121 Z2979 121) 122),Z1017⟩⟩,⟨⟨(R u71 Z363 71),Z1296,Z2435,Z3632⟩,⟨Z596,Z1557,Z2666,Z3975⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1907 37),(R (R Z2829 u23 23) u39 39),Z4067⟩,⟨Z1064,Z2264,(R u57 Z3110 57),Z1064⟩⟩,⟨⟨Z456,(R (R Z1391 u89 89) u123 123),Z2484,Z3820⟩,⟨Z665,(R (R Z1654 u94 94) u95 95),(R u37 Z2703 37),Z3997⟩,⟨Z905,Z2022,Z2875,Z4113⟩,⟨Z1108,Z2335,(R u122 Z3201 122),Z1108⟩⟩⟩,⟨⟨⟨Z87,Z1197,Z2370,Z3300⟩,⟨Z522,(R Z1470 u157 157),(R (R (R Z2618 u19 19) u35 35) u179 179),(R u3 Z3935 3)⟩,⟨(R Z754 u95 95),(R Z1763 u97 97),Z2770,Z4026⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z2124,(R u57 Z2920 57),Z4154⟩⟩,⟨⟨Z284,Z1225,Z2411,Z3475⟩,⟨Z575,Z1511,Z2653,Z3959⟩,⟨Z797,Z1865,Z2796,Z4048⟩,⟨Z1021,(R (R Z2219 u105 105) u123 123),(R (R u122 Z2998 122) u124 124),Z1021⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨Z626,Z1608,Z2677,Z3980⟩,⟨Z879,(R u101 Z1932 101),Z2836,Z4073⟩,⟨(R Z1075 u69 69),(R Z2273 u124 124),(R u57 Z3117 57),(R Z1075 u69 69)⟩⟩,⟨⟨Z467,Z1422,(R u57 Z2490 57),Z3868⟩,⟨Z683,(R Z1658 u94 94),(R Z2722 u181 181),Z4001⟩,⟨Z912,(R (R Z2035 u8 8) u39 39),(R (R Z2885 u64 64) u184 184),Z4135⟩,⟨(R Z1123 u94 94),Z2343,(R (R Z3232 u64 64) u191 191),(R Z1123 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1128 u94 94),Z2351,(R (R Z3258 u123 123) u125 125)⟩,⟨Z477,Z1431,Z2548,(R u3 Z3903 3)⟩,⟨Z696,(R (R Z1735 u2 2) u33 33),Z2753,Z4010⟩,⟨Z948,Z2052,Z2895,Z4141⟩⟩,⟨⟨Z183,Z1210,Z2375,(R Z3311 u124 124)⟩,⟨Z535,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2639,Z3942⟩,⟨Z777,Z1818,Z2781,Z4032⟩,⟨Z998,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2925 57),Z4161⟩⟩,⟨⟨Z293,Z1230,Z2420,Z3546⟩,⟨Z586,Z1516,Z2659,Z3964⟩,⟨Z802,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2801,Z4057⟩,⟨(R (R (R Z1049 u5 5) u17 17) u23 23),Z2251,(R u57 Z3010 57),(R (R (R Z1049 u5 5) u17 17) u23 23)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z1364 u11 11) u28 28) u155 155),Z2463,Z3690⟩,⟨Z635,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2686,Z3987⟩,⟨Z894,(R u101 Z1937 101),Z2845,Z4105⟩,⟨Z1091,(R u101 Z2304 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1091⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1167 71),Z2359,(R (R Z3262 u95 95) u123 123)⟩,⟨Z481,(R Z1442 u124 124),(R (R Z2563 u58 58) u178 178),(R u3 Z3915 3)⟩,⟨(R Z703 u94 94),Z1753,Z2760,Z4015⟩,⟨Z958,Z2056,Z2906,Z4146⟩⟩,⟨⟨Z187,Z1217,Z2380,Z3324⟩,⟨(R Z545 u67 67),Z1503,(R (R Z2646 u113 113) u123 123),Z3948⟩,⟨Z787,(R (R (R Z1844 u4 4) u44 44) u164 164),Z2788,Z4038⟩,⟨Z1004,Z2170,(R (R (R u57 Z2929 57) u58 58) u185 185),Z1004⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1242 57),(R Z2430 u103 103),Z3602⟩,⟨Z593,Z1520,Z2663,Z3972⟩,⟨(R u65 Z840 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2806,Z4061⟩,⟨Z1054,Z2258,(R u57 Z3014 57),Z1054⟩⟩,⟨⟨Z440,(R (R Z1388 u89 89) u95 95),Z2476,Z3756⟩,⟨(R Z647 u69 69),Z1650,(R Z2697 u124 124),Z3993⟩,⟨Z902,(R u101 Z1941 101),Z2859,Z4109⟩,⟨(R Z1102 u150 150),Z2329,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1182,Z2366,Z3294⟩,⟨Z485,Z1447,Z2594,(R u3 Z3927 3)⟩,⟨(R u71 Z740 71),(R Z1760 u97 97),Z2767,Z4019⟩,⟨(R Z969 u67 67),(R u57 Z2067 57),Z2910,Z4151⟩⟩,⟨⟨(R Z191 u67 67),Z1222,Z2388,Z3420⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),Z1507,Z2650,Z3954⟩,⟨Z794,Z1853,Z2793,Z4044⟩,⟨Z1018,Z2203,(R u122 (R u121 Z2980 121) 122),Z1018⟩⟩,⟨⟨(R u71 Z364 71),Z1305,Z2437,Z3635⟩,⟨Z597,Z1560,(R u60 Z2667 60),Z3976⟩,⟨Z864,(R u37 Z1910 37),(R (R Z2830 u23 23) u39 39),Z4070⟩,⟨Z1067,Z2267,(R u57 Z3111 57),Z1067⟩⟩,⟨⟨Z459,(R (R Z1392 u95 95) u123 123),Z2485,Z3823⟩,⟨Z679,(R (R Z1655 u94 94) u95 95),(R u37 Z2706 37),Z3998⟩,⟨Z906,Z2025,(R (R Z2880 u64 64) u184 184),Z4132⟩,⟨Z1109,Z2339,(R (R Z3208 u94 94) u125 125),Z1109⟩⟩⟩,⟨⟨⟨Z178,Z1200,Z2371,Z3304⟩,⟨Z523,(R Z1471 u157 157),(R (R (R Z2619 u19 19) u35 35) u179 179),(R u3 Z3937 3)⟩,⟨Z758,Z1799,Z2771,Z4027⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),Z2126,(R u57 Z2921 57),Z4156⟩⟩,⟨⟨Z285,Z1226,Z2412,Z3491⟩,⟨Z577,Z1512,Z2654,Z3960⟩,⟨Z798,Z1867,Z2797,Z4049⟩,⟨Z1022,(R (R Z2220 u105 105) u123 123),(R u60 (R u57 Z3000 57) 60),Z1022⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666⟩,⟨Z628,Z1609,Z2679,Z3981⟩,⟨Z882,(R u101 Z1933 101),Z2837,Z4074⟩,⟨Z1076,Z2276,(R u57 Z3118 57),Z1076⟩⟩,⟨⟨Z469,Z1423,(R u57 Z2493 57),(R u3 Z3895 3)⟩,⟨Z685,Z1712,(R u101 Z2729 101),Z4002⟩,⟨Z914,Z2048,Z2886,Z4136⟩,⟨(R Z1124 u94 94),Z2345,(R (R Z3233 u64 64) u191 191),(R Z1124 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1158 71),Z2353,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z478,Z1432,Z2554,(R u3 Z3905 3)⟩,⟨(R Z699 u94 94),Z1750,Z2754,Z4011⟩,⟨Z950,Z2053,Z2896,Z4142⟩⟩,⟨⟨Z184,Z1212,Z2376,(R Z3312 u124 124)⟩,⟨Z538,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2641 u113 113) u123 123),Z3943⟩,⟨(R (R Z780 u8 8) u15 15),(R (R (R Z1839 u35 35) u44 44) u164 164),Z2783,Z4033⟩,⟨Z999,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2926 57),Z4163⟩⟩,⟨⟨(R u71 Z320 71),Z1231,Z2421,Z3548⟩,⟨Z588,Z1517,Z2660,Z3965⟩,⟨Z803,(R u101 Z1891 101),Z2802,Z4058⟩,⟨Z1050,Z2253,(R u57 Z3011 57),Z1050⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z2464,Z3743⟩,⟨Z637,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2689,Z3990⟩,⟨Z895,(R u101 Z1938 101),Z2847,Z4106⟩,⟨Z1094,(R u101 Z2311 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1094⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1171 71),Z2361,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z482,(R Z1443 u124 124),(R (R Z2565 u58 58) u178 178),(R u3 Z3921 3)⟩,⟨(R Z704 u94 94),Z1754,Z2762,Z4016⟩,⟨Z961,Z2057,Z2907,Z4147⟩⟩,⟨⟨(R Z188 u67 67),Z1219,Z2381,Z3328⟩,⟨Z546,Z1504,Z2647,Z3951⟩,⟨Z788,Z1845,Z2790,Z4041⟩,⟨Z1005,(R (R (R Z2193 u11 11) u44 44) u171 171),(R u122 (R u121 Z2977 121) 122),Z1005⟩⟩,⟨⟨(R u71 Z361 71),(R u57 Z1248 57),(R Z2432 u103 103),Z3604⟩,⟨Z594,Z1521,(R u60 Z2664 60),Z3973⟩,⟨(R u65 Z843 65),Z1905,Z2808,Z4063⟩,⟨Z1056,Z2260,(R u57 Z3015 57),Z1056⟩⟩,⟨⟨Z452,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2482,Z3813⟩,⟨(R Z651 u69 69),Z1651,(R Z2699 u124 124),Z3994⟩,⟨Z903,Z1957,Z2862,Z4110⟩,⟨Z1103,Z2330,(R u122 Z3195 122),Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1193,Z2368,Z3298⟩,⟨Z490,Z1450,(R (R Z2615 u35 35) u179 179),(R u3 Z3929 3)⟩,⟨(R u71 Z742 71),(R Z1761 u97 97),Z2768,Z4022⟩,⟨Z970,(R u57 Z2070 57),Z2911,Z4152⟩⟩,⟨⟨Z247,Z1223,(R (R Z2404 u15 15) u39 39),Z3470⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),Z1509,Z2651,Z3956⟩,⟨Z795,Z1854,Z2794,Z4045⟩,⟨Z1019,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2981 121) 122),Z1019⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2439,Z3661⟩,⟨Z598,Z1566,Z2674,Z3978⟩,⟨Z875,(R u37 Z1911 37),Z2833,Z4071⟩,⟨(R Z1070 u69 69),(R Z2270 u124 124),(R u57 Z3112 57),(R Z1070 u69 69)⟩⟩,⟨⟨(R (R Z461 u2 2) u9 9),(R (R (R Z1393 u89 89) u95 95) u123 123),Z2486,Z3854⟩,⟨Z680,(R (R Z1656 u94 94) u95 95),(R u37 Z2710 37),Z3999⟩,⟨Z907,Z2028,(R (R Z2881 u64 64) u184 184),Z4133⟩,⟨Z1112,Z2341,Z3211,Z1112⟩⟩⟩,⟨⟨⟨Z179,(R (R Z1205 u8 8) u23 23),Z2372,Z3305⟩,⟨Z525,(R (R (R Z1494 u89 89) u94 94) u95 95),Z2626,Z3939⟩,⟨Z770,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2773,Z4028⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),Z2135,(R u57 Z2922 57),Z4157⟩⟩,⟨⟨Z287,Z1227,Z2414,Z3521⟩,⟨Z579,Z1513,(R u60 Z2655 60),Z3961⟩,⟨Z799,Z1868,Z2798,Z4050⟩,⟨Z1023,(R Z2221 u123 123),(R u60 (R u57 Z3001 57) 60),Z1023⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1335 u89 89) u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668⟩,⟨Z629,Z1614,Z2680,Z3982⟩,⟨(R (R Z885 u2 2) u17 17),(R u101 Z1934 101),Z2839,Z4075⟩,⟨Z1077,(R u37 Z2278 37),Z3158,Z1077⟩⟩,⟨⟨Z470,Z1425,(R u57 Z2499 57),(R u3 Z3897 3)⟩,⟨Z687,Z1726,(R u101 Z2736 101),Z4005⟩,⟨Z916,Z2049,Z2887,Z4138⟩,⟨Z1125,Z2346,(R (R Z3234 u64 64) u191 191),Z1125⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479626 ok2479626)
