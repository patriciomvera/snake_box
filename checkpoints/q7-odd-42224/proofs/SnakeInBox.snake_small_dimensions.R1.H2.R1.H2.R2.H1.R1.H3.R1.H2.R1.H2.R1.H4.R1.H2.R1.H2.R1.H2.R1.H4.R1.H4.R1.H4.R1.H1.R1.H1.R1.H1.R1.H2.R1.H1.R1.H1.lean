import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2481797 : Store4 := (node (node (node (node (node (lf 1204357) (lf 106114751733905) (lf 14832853147) (lf 2089087)) (node (lf 118209782210711) (lf 105015911211163) (lf 123709890896033) (lf 3522881)) (node (lf 106113677893785) (lf 141300197744817) (lf 7047258153) (lf 2064508)) (node (lf 128104447402149) (lf 8707854109071898083468) (lf 1657384043480219696) (lf 126455917625396))) (node (node (lf 110512261111941) (lf 12282388627) (lf 105180088500219139439820828) (lf 9408965512754617893054)) (node (lf 87421711769747) (lf 68723570860085) (lf 15772475619) (lf 3391845)) (node (lf 12013887651) (lf 125907840344261) (lf 15906726115) (lf 139648178307096)) (node (lf 129204361732267) (lf 14698602707) (lf 1859795) (lf 117660227125306))) (node (node (lf 918828891648401540) (lf 1396180759832092722) (lf 139103053652125) (lf 3260685)) (node (lf 88521223397517) (lf 69823350956091) (lf 1062977070778040484) (lf 3375481)) (node (lf 99517145063557) (lf 15436792007) (lf 68726792429613) (lf 98967321215016)) (node (lf 95119232770189) (lf 14765695172) (lf 17114783927) (lf 123158724870216))) (node (node (lf 12013756563) (lf 106115288719529) (lf 140202699612319) (lf 3473717)) (node (lf 12819095703) (lf 140200551866527) (lf 9076870068535266394310) (lf 3441023)) (node (lf 127005875314855) (lf 1794253) (lf 8523735143) (lf 109962706092076)) (node (lf 16040452267) (lf 5839069209) (lf 17114816731) (lf 125359358771296)))) (node (node (node (lf 9463472261) (lf 864788446912512144) (lf 16846119067) (lf 14093884496544365527102)) (node (lf 963870386419851410) (lf 855786745484361882) (lf 1153045214564941984) (lf 3162443)) (node (lf 123708011454621) (lf 141300197630113) (lf 860201) (lf 94568200896536)) (node (lf 128104447385737) (lf 123709085556937) (lf 1007715) (lf 105565330604086))) (node (node (lf 110512261243017) (lf 1387141674136125476) (lf 139103053766869) (lf 141304224555201)) (node (lf 120407060603027) (lf 35738221977629) (lf 57731139264549) (lf 3359079)) (node (lf 55528357437477) (lf 125907571875973) (lf 16040943787) (lf 100066027552796)) (node (lf 129204361715875) (lf 1744981) (lf 2023543) (lf 138550948364346))) (node (node (lf 1433759) (lf 105015777091735) (lf 9298167940976811278492) (lf 3293467)) (node (lf 87971467575436) (lf 106115691405487) (lf 1892455) (lf 3473785)) (node (lf 125906229502117) (lf 128107132035271) (lf 139104127590605) (lf 109962437656616)) (node (lf 130303739076749) (lf 1108007568553951430) (lf 25233899624) (lf 139651399532616))) (node (node (lf 46732801155093) (lf 106115288703129) (lf 1843297) (lf 3424567)) (node (lf 1318945) (lf 9371810785588751483038) (lf 9076870068535266164902) (lf 1376296)) (node (lf 819750800968704162) (lf 1679437) (lf 140203773452463) (lf 125355869110316)) (node (lf 8781505959783715651750) (lf 6510256153) (lf 2072701) (lf 126459138850916)))) (node (node (node (lf 13221601413) (lf 3959857203) (lf 68725718605909) (lf 141304358887615)) (node (lf 828750302635278472) (lf 1126002723126591642) (lf 1859683) (lf 3342667)) (node (lf 123708011454609) (lf 1153027620231053472) (lf 128108608659625) (lf 105563317338136)) (node (lf 8560081976655523119240) (lf 123159329734856) (lf 13651140118577370775602) (lf 123157516910646))) (node (node (lf 86321394720901) (lf 101167217918116) (lf 139103322218709) (lf 141304157438144)) (node (lf 837756402579759250) (lf 68723839311901) (lf 13134568226422340206628) (lf 3375473)) (node (lf 99517145063587) (lf 125908377182341) (lf 8389501035) (lf 116558702215196)) (node (lf 1053937981860438178) (lf 5704818709) (lf 974903) (lf 117660629778496))) (node (node (lf 11879456905) (lf 9076653869361651925158) (lf 69825498701911) (lf 3408169)) (node (lf 120957017759884) (lf 106115691372703) (lf 1612353544764842082) (lf 3391869)) (node (lf 8412526040113757855906) (lf 114912455598217) (lf 1135037413930598604) (lf 125355600674856)) (node (lf 1062944631225090188) (lf 1108007568553853078) (lf 8389615707) (lf 126458065109076))) (node (node (lf 87421443301523) (lf 864792845495992472) (lf 6510338081) (lf 3522875)) (node (lf 1297089471455658008) (lf 1441187619047702576) (lf 7047274597) (lf 1523770)) (node (lf 1384489) (lf 14832771277) (lf 139654017630382) (lf 100067638165556)) (node (lf 4362477613) (lf 794697) (lf 14020088513050138345532) (lf 139653412798566)))) (node (node (node (lf 92918464454789) (lf 12148170915) (lf 68725987057693) (lf 9445881521099734106302)) (node (lf 828750302635278472) (lf 35738222026781) (lf 1594332549051351139) (lf 3211615)) (node (lf 12013838499) (lf 55531042054213) (lf 128108541313192) (lf 123155503644696)) (node (lf 1400875) (lf 5839167571) (lf 2023603) (lf 139650191573046))) (node (node (lf 95118293049477) (lf 12349513892) (lf 139103322218653) (lf 3449251)) (node (lf 18143888236565) (lf 68723570745373) (lf 130307766132933) (lf 3482023)) (node (lf 125906229436579) (lf 1026937276964839556) (lf 7315693613) (lf 126454307012636)) (node (lf 33538393350181) (lf 120960574963908) (lf 7986798647) (lf 138551351017536))) (node (node (lf 14027202705) (lf 9076653868811560468630) (lf 140202833862871) (lf 3260715)) (node (lf 14966595743) (lf 105015911309487) (lf 128108608413863) (lf 3539325)) (node (lf 100616656707747) (lf 1044945627757707400) (lf 1135037413527748780) (lf 98967589650476)) (node (lf 12819243183) (lf 6510272585) (lf 16980599019) (lf 125358687682646))) (node (node (lf 118208171548823) (lf 1531963) (lf 123710025212113) (lf 3375425)) (node (lf 106113677910169) (lf 1441187618913386528) (lf 7047274569) (lf 1753174)) (node (lf 162734700625961) (lf 13758931085) (lf 7315726385) (lf 116560312827956)) (node (lf 106114751783081) (lf 6376087579) (lf 140754468946156) (lf 106114751783081))))) (node (node (node (node (lf 1335429) (lf 864788446912544936) (lf 14967070931) (lf 14093884496544902529118)) (node (lf 819742003801809042) (lf 138001528610971) (lf 141302345474209) (lf 3547567)) (node (lf 123705863938201) (lf 141300197744801) (lf 7047258185) (lf 2080894)) (node (lf 101716168335497) (lf 1712209) (lf 1007735) (lf 138550545711156))) (node (node (lf 92919001391241) (lf 12550824099) (lf 123709890978005) (lf 141304359002337)) (node (lf 102815008792731) (lf 68723570860077) (lf 15504007331) (lf 3424613)) (node (lf 8338730055520019054755) (lf 112713432342661) (lf 16846266603) (lf 92369446043676)) (node (lf 102815948431523) (lf 14430134419) (lf 1859763) (lf 123157785346106))) (node (node (lf 918828892453707908) (lf 170432221601842) (lf 9298167940976811344076) (lf 3227925)) (node (lf 121506840682651) (lf 69823350956087) (lf 8707908163813707907236) (lf 3408249)) (node (lf 125906229469349) (lf 1646665) (lf 139104127639781) (lf 100066832859176)) (node (lf 130303739125925) (lf 1761367) (lf 16577781975) (lf 125357748158536))) (node (node (lf 14161240211) (lf 106115288719513) (lf 1008928926708973726) (lf 3522869)) (node (lf 14966579351) (lf 140200551833775) (lf 9076870068535266394278) (lf 3539327)) (node (lf 100617059360931) (lf 1925325) (lf 140203773485287) (lf 116559775957036)) (node (lf 12819226791) (lf 712729) (lf 17114816699) (lf 126458870415456)))) (node (node (node (lf 11074084997) (lf 864788446778294416) (lf 9224371956933029675162) (lf 14093884494345342271550)) (node (lf 1253401) (lf 1126004372998078634) (lf 9445746397716005126304) (lf 3195211)) (node (lf 106113677861009) (lf 869299194036617376) (lf 7047028777) (lf 98966247473176)) (node (lf 128105521225897) (lf 114912724066449) (lf 1007667) (lf 109963377180726))) (node (node (lf 900803498022609028) (lf 1387141674136125460) (lf 121510733455517) (lf 141304291885280)) (node (lf 120409073885339) (lf 68723839311925) (lf 55531981545509) (lf 3539303)) (node (lf 55528894308389) (lf 125908377247941) (lf 9224444023324234498218) (lf 102265050841116)) (node (lf 129205167055019) (lf 5704933397) (lf 1040503) (lf 139650460008506))) (node (node (lf 11678236816) (lf 101717107859607) (lf 9298154428528259072156) (lf 3522845)) (node (lf 120957017759898) (lf 106115691405471) (lf 61029942616163) (lf 3539321)) (node (lf 125905692565637) (lf 114912455614601) (lf 139104127590573) (lf 116559507521576)) (node (lf 792728653582860428) (lf 999917328870719638) (lf 2056315) (lf 117661971955796))) (node (node (lf 46732801187861) (lf 101716973658265) (lf 6510338141) (lf 3522871)) (node (lf 35736342732825) (lf 9371810785588483047582) (lf 9076870067985174806694) (lf 1409068)) (node (lf 1035923583082487970) (lf 5436448837) (lf 139654017663206) (lf 126455380754476)) (node (lf 1450033) (lf 696393) (lf 1711436586065690716) (lf 138553766936676)))) (node (node (node (lf 13221798021) (lf 3959873587) (lf 68725718605853) (lf 141304358756543)) (node (lf 87971199107208) (lf 9224227823600260169882) (lf 6913040483) (lf 3244369)) (node (lf 8265006124671624773776) (lf 9445602264933327044768) (lf 128108608430249) (lf 109961363914776)) (node (lf 8560118005452542083208) (lf 114912656949392) (lf 2056439) (lf 125356540198966))) (node (node (lf 95117487743109) (lf 12349513906) (lf 123709890928797) (lf 3187075)) (node (lf 981871590655615122) (lf 33538661785629) (lf 13134550210374361710628) (lf 3408241)) (node (lf 125905424130211) (lf 954875284611965060) (lf 68726792478821) (lf 117658213859356)) (node (lf 1053944579064430763) (lf 51132995510293) (lf 8523800679) (lf 123158187999296))) (node (node (lf 14026940553) (lf 9076653869361651925142) (lf 1576312652513886294) (lf 3424553)) (node (lf 10805829787) (lf 140200686117047) (lf 1612353545167503463) (lf 3416479)) (node (lf 8412490009117514285188) (lf 1044949476249747652) (lf 1135037413930598572) (lf 126455112319016)) (node (lf 1062946280693858444) (lf 6510272597) (lf 8389615675) (lf 138552693194836))) (node (node (lf 100615582834835) (lf 833265998702641304) (lf 53332689952801) (lf 3277117)) (node (lf 88521357631641) (lf 1441187619047702560) (lf 57731273498665) (lf 1572928)) (node (lf 162730942472228) (lf 15906513101) (lf 7449976937) (lf 102266661453876)) (node (lf 4362477609) (lf 794649) (lf 1711436585126035516) (lf 139654889193596)))) (node (node (node (lf 110510650499205) (lf 12148170899) (lf 68725718556749) (lf 9445881521099733975230)) (node (lf 101165808427144) (lf 68723839311931) (lf 15504023779) (lf 3318163)) (node (lf 15235063971) (lf 55531042086981) (lf 128108407095464) (lf 125354526933016)) (node (lf 163831125213227) (lf 14430150867) (lf 2056419) (lf 105565599039546))) (node (node (lf 112710479093893) (lf 1499191) (lf 139103053717709) (lf 3482023)) (node (lf 51129237069845) (lf 95507501207548606221221916) (lf 130307766132901) (lf 3359091)) (node (lf 99517413531813) (lf 127008023060679) (lf 8389501005) (lf 138548935098396)) (node (lf 59927477723173) (lf 14765695186) (lf 7986667575) (lf 139650862661696))) (node (node (lf 7674638256168252833928) (lf 106115288719541) (lf 123710025162911) (lf 3375413)) (node (lf 10671579287) (lf 105015911309471) (lf 131407143526567) (lf 3359103)) (node (lf 127004935774371) (lf 1044949476249747592) (lf 1957999) (lf 100067101294636)) (node (lf 16040468655) (lf 794711) (lf 16980599003) (lf 126458199326806))) (node (node (lf 118209782161559) (lf 94905178124558541550665770) (lf 141302345490653) (lf 3408193)) (node (lf 123705863954585) (lf 106115691389105) (lf 7047274537) (lf 1835104)) (node (lf 1333122667527872548) (lf 15906611405) (lf 1657385143260479568) (lf 117659824472116)) (node (lf 106114751766697) (lf 14967087323) (lf 140754468946140) (lf 106114751766697))))) (node (node (node (node (lf 1335443) (lf 797232803100295312) (lf 14967070875) (lf 14093884496544902529086)) (node (lf 963857191877664914) (lf 102816351084699) (lf 1153045214564942032) (lf 3178821)) (node (lf 106113677893777) (lf 141300197695665) (lf 7047258153) (lf 85772107743256)) (node (lf 128104984289445) (lf 6510223433) (lf 974947) (lf 139650057355316))) (node (node (lf 110511187435657) (lf 12550824083) (lf 139103322218715) (lf 141304359002305)) (node (lf 120407194837147) (lf 68723570860061) (lf 15772442787) (lf 3457381)) (node (lf 1351717) (lf 125908377215173) (lf 15906726059) (lf 94568469331996)) (node (lf 129204227498147) (lf 14698569875) (lf 1728691) (lf 125356808634426))) (node (node (lf 1302673) (lf 170432221659191) (lf 8265136760400524181660) (lf 3277077)) (node (lf 121506572230797) (lf 69823216705591) (lf 1044961022799544484) (lf 3424633)) (node (lf 125905424130181) (lf 114912455614661) (lf 130307900350637) (lf 102265856147496)) (node (lf 130303739125901) (lf 122609976631495) (lf 16577781943) (lf 126457259802696))) (node (node (lf 945853788618670227) (lf 101717107875993) (lf 1144037465621479582) (lf 3359031)) (node (lf 14966841503) (lf 140200551833759) (lf 8781695141208057757862) (lf 1245208)) (node (lf 127005875298467) (lf 1925339) (lf 131407411994799) (lf 117659287601196)) (node (lf 16040452263) (lf 6510256201) (lf 16846250171) (lf 138553498501216)))) (node (node (node (lf 13221568645) (lf 1466419) (lf 1810525) (lf 141304358985951)) (node (lf 88520954929289) (lf 1126004372998078618) (lf 1153045214564843680) (lf 3244363)) (node (lf 123705863905425) (lf 1153027620231119024) (lf 7047028777) (lf 100065759117336)) (node (lf 6789194545579406164104) (lf 123709085556881) (lf 811059) (lf 116560447045686))) (node (node (lf 900812294115631236) (lf 1387137825643986964) (lf 139103053766813) (lf 141304291885248)) (node (lf 102815008776339) (lf 35738221912093) (lf 59930430971941) (lf 3441003)) (node (lf 55528894341157) (lf 117111747289221) (lf 1941613) (lf 105563585773596)) (node (lf 129205167022243) (lf 6241820741) (lf 974951) (lf 109964048269376))) (node (node (lf 9731940489) (lf 105015642742935) (lf 9298167940976408625308) (lf 3326241)) (node (lf 990879889489084556) (lf 140200686117051) (lf 13208400242012188368994) (lf 3219847)) (node (lf 125906229436549) (lf 128106595147913) (lf 130307497500845) (lf 117659019165736)) (node (lf 1062946280693907620) (lf 1108007568553951382) (lf 8523849851) (lf 123159530176596))) (node (node (lf 1243039678521868309) (lf 106115288604825) (lf 53332690051105) (lf 3359035)) (node (lf 53330676293661) (lf 9371806279240076607646) (lf 1908841) (lf 1474612)) (node (lf 1035927981128999074) (lf 6241755205) (lf 131407344877742) (lf 138550008840236)) (node (lf 35737416605737) (lf 5704851481) (lf 1711436586065690684) (lf 139653278580836)))) (node (node (node (lf 882795696314450053) (lf 12282405043) (lf 68725987057749) (lf 140204578693311)) (node (lf 101165808427158) (lf 35738222026805) (lf 7181475939) (lf 3424597)) (node (lf 11208532131) (lf 1153027619828400288) (lf 128108474212521) (lf 116558433779736)) (node (lf 8560118009301034123400) (lf 123159329734800) (lf 2023651) (lf 126456051843126))) (node (node (lf 95118293082253) (lf 101167217918116) (lf 139103322218701) (lf 3285391)) (node (lf 981886983952621714) (lf 68723570810925) (lf 13134568224772871192612) (lf 3441009)) (node (lf 99517413499043) (lf 1026932878649892996) (lf 68726792478765) (lf 123155772080156)) (node (lf 1053944579064422562) (lf 12544200348022960848916) (lf 8523800663) (lf 125357211287616))) (node (node (lf 11879587985) (lf 9076626847213796245654) (lf 123710025195735) (lf 3457321)) (node (lf 10805829783) (lf 140200686117039) (lf 131407277777095) (lf 3441021)) (node (lf 8412526040113757855876) (lf 936859236700815496) (lf 1067481769849749676) (lf 138549740404776)) (node (lf 11879702699) (lf 712789) (lf 8523833403) (lf 139652204838996))) (node (node (lf 118207768879251) (lf 864792845495894168) (lf 6510321745) (lf 3326269)) (node (lf 106113677910173) (lf 11806208975238779502624) (lf 860263) (lf 1638472)) (node (lf 1333122667527872548) (lf 14832738501) (lf 7449976881) (lf 105565196386356)) (node (lf 97318524526761) (lf 598041) (lf 141304224653533) (lf 97318524526761)))) (node (node (node (lf 92919001325701) (lf 12550856883) (lf 68725718556701) (lf 9445881521099197104318)) (node (lf 1269787) (lf 33539064504365) (lf 15772459235) (lf 3309923)) (node (lf 11476983971) (lf 1459212463857270853) (lf 109412288176133265261609002) (lf 126454038577176)) (node (lf 96218878664867) (lf 14698586323) (lf 2056403) (lf 109963645616186))) (node (node (lf 112711552966797) (lf 170428463505458) (lf 121510330736797) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 1564735) (lf 130307497435301) (lf 3424627)) (node (lf 95119098552453) (lf 14362935495) (lf 8389500973) (lf 139648446742556)) (node (lf 97318390292645) (lf 14295908548) (lf 17114783975) (lf 116561655005256))) (node (node (lf 10403111059) (lf 101717107974313) (lf 140202833862815) (lf 3391797)) (node (lf 12819095707) (lf 140200551866551) (lf 127008828350631) (lf 3383707)) (node (lf 100617059377319) (lf 1044949476249731208) (lf 7449960551) (lf 102266124582956)) (node (lf 11745452199) (lf 6510272537) (lf 16980598971) (lf 138552827412566))) (node (node (lf 100615985488019) (lf 94905178124558541550665754) (lf 123710025212065) (lf 3440961)) (node (lf 123708011454623) (lf 106115691389089) (lf 860261) (lf 1867876)) (node (lf 97318121824421) (lf 14832738445) (lf 1657385143260479536) (lf 123157382692916)) (node (lf 97318390276241) (lf 14832853203) (lf 139105000063196) (lf 97318390276241))))) (node (node (node (node (lf 10872832132) (lf 864788446912544912) (lf 14698569883) (lf 14093884496544902398014)) (node (lf 963870386419859607) (lf 138001260044443) (lf 1013431976714698912) (lf 3227973)) (node (lf 123705863938193) (lf 141300197695649) (lf 860233) (lf 92369177608216)) (node (lf 128105521160357) (lf 1513262256791060552) (lf 974899) (lf 102266795671606))) (node (node (lf 110512261177481) (lf 1482805) (lf 123709890977949) (lf 141304358772929)) (node (lf 102814874558611) (lf 35738221977645) (lf 1876069) (lf 3539301)) (node (lf 29140078370853) (lf 117111478853765) (lf 16846282987) (lf 98966515908636)) (node (lf 129205167038635) (lf 981902380739747986) (lf 1126035161941164210) (lf 126456320278586))) (node (node (lf 1433745) (lf 105015777091751) (lf 9298167940976811344028) (lf 3326229)) (node (lf 121506840682637) (lf 106115691405495) (lf 1062975421309026468) (lf 3449251)) (node (lf 99517413499013) (lf 128106595147973) (lf 139104127639725) (lf 105564391079976)) (node (lf 130304007577765) (lf 122609976533143) (lf 16577650871) (lf 138551887888456))) (node (node (lf 29139004497941) (lf 106115288703145) (lf 1144036915530088606) (lf 3408183)) (node (lf 8191210140627843104918) (lf 7084410014100092207262) (lf 9076843046387410583718) (lf 1277980)) (node (lf 127005875364007) (lf 15705260236) (lf 140203773485231) (lf 123156845821996)) (node (lf 16040583343) (lf 794709) (lf 16846119099) (lf 139653010145376)))) (node (node (node (lf 11074117765) (lf 3691421747) (lf 68725987057755) (lf 141304358887647)) (node (lf 101715631349911) (lf 1126004372998013082) (lf 1153045214430625952) (lf 3260747)) (node (lf 123708011454617) (lf 1153027620231119008) (lf 128108608659657) (lf 102264782405656)) (node (lf 8560118009301034123428) (lf 123709085524113) (lf 679987) (lf 117659958689846))) (node (node (lf 147339658756109) (lf 1387141674136010772) (lf 123709890928845) (lf 141304291655872)) (node (lf 120409073868947) (lf 68723839311917) (lf 13134568226422340206660) (lf 3285391)) (node (lf 95119098552483) (lf 125907840311429) (lf 7315742821) (lf 109961632350236)) (node (lf 837765199746654370) (lf 6241820693) (lf 974935) (lf 116561118134336))) (node (node (lf 10805715081) (lf 7010591510958326464662) (lf 1826911) (lf 3375401)) (node (lf 120956816408716) (lf 106115691372719) (lf 13208400242012188368994) (lf 3375485)) (node (lf 6641602578041397330052) (lf 128107132035269) (lf 139104127393965) (lf 123156577386536)) (node (lf 1062946280693907596) (lf 1108003719927611542) (lf 8389615723) (lf 125358553464916))) (node (node (lf 1243039680132481045) (lf 864792845495992488) (lf 6510338129) (lf 3391803)) (node (lf 53330676293657) (lf 1581121) (lf 7047274597) (lf 1490998)) (node (lf 1035927981531660455) (lf 14027432133) (lf 139654017663150) (lf 139649520484396)) (node (lf 3288703017) (lf 696345) (lf 1711436586065559612) (lf 138553901154406)))) (node (node (node (lf 84122371432581) (lf 12550840499) (lf 68725987057741) (lf 9445881521099734106334)) (node (lf 101165338640520) (lf 35738222026797) (lf 7181492323) (lf 3277149)) (node (lf 11476967587) (lf 1613893) (lf 128108541542568) (lf 117657945423896)) (node (lf 8560118009301034107016) (lf 1728595) (lf 2023635) (lf 138550679928886))) (node (node (lf 112710479126669) (lf 12148162724) (lf 123709890863261) (lf 3350935)) (node (lf 1286173) (lf 68723570810909) (lf 13134568226422339960868) (lf 3457393)) (node (lf 125905692565667) (lf 1026937276696404100) (lf 8389501029) (lf 125354795368476)) (node (lf 1417261) (lf 121510330785989) (lf 8523800631) (lf 126456722931776))) (node (node (lf 14027071633) (lf 9076653869361651826838) (lf 140202833862875) (lf 3522857)) (node (lf 12819112095) (lf 140200686117023) (lf 131407277777063) (lf 3473789)) (node (lf 96218610196643) (lf 8560226109437932765320) (lf 1135037413930401964) (lf 139649252048936)) (node (lf 11879702695) (lf 5839167513) (lf 17114833147) (lf 123159664394326))) (node (node (lf 100615985504407) (lf 864792845361676440) (lf 6510321697) (lf 3350935)) (node (lf 123705863954589) (lf 1441187619047604256) (lf 7047274537) (lf 1736788)) (node (lf 162734700568612) (lf 15906480325) (lf 7449944113) (lf 109963242962996)) (node (lf 106114751783085) (lf 6376104027) (lf 1153060609606910172) (lf 106114751783085)))) (node (node (node (lf 110511187370117) (lf 12282388643) (lf 68725718491165) (lf 9445881518900173848766)) (node (lf 155037179543579) (lf 33539064504349) (lf 15369789603) (lf 3375461)) (node (lf 12013854883) (lf 117111747322053) (lf 16040960235) (lf 138548666662936)) (node (lf 102816082665643) (lf 14295916691) (lf 2056371) (lf 116560715481146))) (node (node (lf 918820095555379332) (lf 1396180759832092722) (lf 139103053717661) (lf 3383707)) (node (lf 85837127663781805736280076) (lf 35738356244535) (lf 1062977070778040516) (lf 3252619)) (node (lf 125905692598437) (lf 15436677319) (lf 68726792429645) (lf 94569274638376)) (node (lf 97318390292621) (lf 120960574963908) (lf 17114783959) (lf 117661166649416))) (node (node (lf 12013723795) (lf 101717107974297) (lf 140202699612375) (lf 3424565)) (node (lf 14966579355) (lf 140200551866543) (lf 131407143297191) (lf 3408255)) (node (lf 127005338443943) (lf 181426532859980) (lf 8523735147) (lf 105564659515436)) (node (lf 12819226795) (lf 712777) (lf 17114816747) (lf 139652339056726))) (node (node (lf 118209782145171) (lf 105015911276699) (lf 141302345474257) (lf 3473729)) (node (lf 88521223381137) (lf 141300197744825) (lf 7047258185) (lf 1884262)) (node (lf 92919941079177) (lf 15906480269) (lf 1657385142991847472) (lf 125356405981236)) (node (lf 106114751766673) (lf 16846135515) (lf 140754468831452) (lf 106114751766673))))))
set_option maxRecDepth 524288 in
private def p2481797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x273624d83250a1e13124e5c3b90bb2176c4d8c32b06cd26964d289b10a0e1cba4e2c145066213124ddc869091526c64d289b1124f1cd44dd8927138a1cca4e4c455138f0e841e449c58b860cec27684fd0a121cdc391849b09ce056c0af89c50e620fbc382802906b60d641c783290096001c22d83a3079127161cd888b064a0ee423c8352924f26ec27683d50e6213f428487370e46126c1928927028a13124e1c077009527060928228937f0b0c17849bd873a0ee24ddc4f50e7126e609984c0936f090442386ce936b127425f49b1934a0fc439783e707e60f6c39887050e660e6c4d8873909e21cdc4d9c325077926c61cd84ed0676170c4958075135e001c25184e702b6045439188ff0a0a1cda4d7c01f064e0d624d4c835135526964d489a50e6926a64d485c8935b004404983c706a926ae18f83b89353269c39e85a90b5a16bc2d887390e661ca422c89a90e0a01ec1e683d107360cec39883eb0e5d26a61fa83ef0e5e1cc419d888a934f16ac2e4468980aa076c02546338c661a241af49a5934a0fcc38249a58b9216a42d685af0b620f9c1f887390e661ca4398872f0736268e03d833b079d268610882950451267e24984b0933b0d04289833c933717342f6499990be17b24cbc6c70da9265628f856f03ce0784145460b81be101423246098c16160c30449938b0e162c3034991896620f4114498f8202040c3d9498d8b6e0b14120498b8b1617ba4c4c45b0095261e4bf804b130b028c16d828c92ff067c4bf4977833e25da4c1c325097d26062b0857a91831894460468b8d160d7a4bfc2d9051525f62e0825292f70b7c170804a92f311642df861a913b087c44e49778146012a4bac12f031925ce0d1829092e310fc4b7c39b077525b6081809292d702ac1b349698bba178c3f946378c6e1a42486c2c91219259e228860692cb1d6c4a7875e92c7034c4a2c28d0522035c4a2496183ea012a4afc5a1077525761c4848e92b717644acc5db06cd249e28a892692af0a9c14a875c92ab22cc367495385aa0b5c0254951832a04540cb48cb91961aa24a7c2c704a525360ae804a92970aac38f4937855624da4a4c2a705561db24a3c2250446001a4a2c1df009524fe2d8893e9287206c2e44941893612fa49fc5c9103608b249ec135046d24ee2a584c0927316b42d7875306761d3249bc2f911c608ba49ac37706ea17da499c161032524c62de861a925f1a942e4892d8c761b22495c33b0b860f3a494c5cd0a8217b2493c32511fe04cc492c00712470e7c1de492189ea247e34082f8923b174c2f7491b89be188248cc5930519245e35c86d6922b0c94262491382b2087c12a422d841e08b2488c49309e212ca487c2d30b821862486c2cb0095242e0ae890392060b3c484c59904ad241e0ec890581ae012a481c2cf049d24060fc815d0329192e31d86608c7b18f4325482190421a8247fc32511da131247ec1f9009523ee35988f98da61a8247bc133000d23d6098823091e7086411848f1873a0eea477c5f90bfe176441a48ed8b420ef2475c33b06b523a62df83cc90c713f42e4884305ed1a0634088630b91239e19d84e691cb152c2fc48e3903219ea470c59f0bf9237e135826d0ee9237627885c891b713d42e446a38d8e1a8a46cc6230f651966357865891af043c04c48d58e8e043c3a748d384d209ac3a348d18a2a09ac0a181929127150c44a42f591260bd2467c2430c9f211c32748cd8b3208ca465c6dd0d6123261628606918f0c5c1de48c58a8e20d2461c43f0bf523062eb85f8917f215417c48bd87360f3a45dc8530d6522e645986b0916f086c119489391261b6a335c63d0cd522d6119823904362282459c6dd0db522c636386e0915f17742d348ad85860902455c6c70d8922a624d851109c5229e10d88a58432001a451c0eb05f1228609c814d000d227e2278602913b0884003489b87360f3244cc43f0bf9225e37086698d8e19a244ac54906cd224e36e8678912310dc2138366911f0f8c3df488d8c7a198a445c39b079122261cf83ba910b131444284c0910f10742f7488586ee0cca441c10d009518fe31f86a909a5220609284c090ff084c15f824090fb16e4267858d048521ee20685ea90f300d40e9487784d608e243ac0f90216012a439c127045121c615a886f825a08a2436c0230e2521ae2c484ce90d303f4088804a90cf124c2674865841e08fa431c63d0d952186095822890bf20ac36a485d842208aa42dc42f06cd216642a82f290af17bc42ac67b10a71b4c3684851908e1b02427c3a50b4d2136267869f10971b7435448498cf2211e36e8664908b0bcc421c6c510831b1c33e483f896220f6330883b8d721a9241cc20f045520de31e8680906b10a4419c43b06cd20c6212843506cd20be022804705cd207e360863f103d20b61b2844a905718e432f48298ba617b2413c5ed104b1724411c6d110431b4c361481f8cca090240ec42506cd206e36188198da6197240bc06b04550a0614081ce902b177c2f083669027041c07b804a90230424188480f82620504003480d885a11041b348099012202e1ed83f10f7d20263eb83df0f81201e1ed83f30e2d20163e583db0f99200e27a8794900313d43f147ff87b60fc43df87cb0ffb0c941dc47fb8f1e0f6c3c847f989fa13d43f447f789fa1e4a3fac1f105e1) (ReplayFast.packedGroup 6 0xfac37a4add913a095256dc2bd0ab6181256cc0e1009512062408ac49567170c19d8ab308862b5e1fe83fb07912b560b089f70e352b161f386fa943b16ac50e448187de1b9424086f295670dd41b88352913f170c19d849b09c20f44293c55b113d1206240852707aa103415a853d0be61b4436986c3021e1f7c2d58aa1153e1d3247ec30f062a038447e4527821e149c54fc02904da026a54ec51306760d641e48317072e0ed2532c2d1059e012a293c10f081a149c55988d584c627ea293c40d056a14f42f986cf0dba1994532448187de103454e84690902149c5628ab3153e1c1c46a83eb07aa1d243a68ad38c4e16fc22c848d06e20e3c40a8aba95670ad4559874295a30f543c746398c7208a2567c12d024e1d42532c5b114c92b362d88794959710dc1b34ac991221c8a563c37b06cd2b1629384810e8e2a7c3c4465d8cba1b4c30fc6c31541149e2408a9d056a1034293861f0e8e2ace29e85090be61b4436c86d30d061b0c33185c90b0e21ca30fc627021e098c169830e8a4f17042408a9d07de0ad420687110e0e189c169861f0c36172c2f1870f0cbe280a240ca9d07de12042e08ab30a4e1c441698261158a186c2cf825102ba21a41874ac588fa117418989db840223f2293c265157a043c16989db062607e42938479156d149e2e0861d0c36167c293825102c215b2561c2e305ca012a560c38f09192af613285c107d60f543d687b10052116403d8099079a04342d289049567189c241871104ca0fac1ea87ad0f6200a4475c07b0131120654e83ef081a1204313847f11d61c42555c023013512065598371153a11e424083ef07d60f5455e8aab0f621efc136838f12a60c3a555c37108f212042df8aab0f5a2054014838f0c36185c0f3804b00f2024a555c48104da2aac55fc20106292aae136837109022aac1c981f90052235c03c804a957b1c443898717102a0e3c2df8abb92a6186a559ca9d07de0ad42068ab30e221c3429e820f0be61b4436c83d50da61a0c38b86c30cc61164115848d00d604244d24ab3953a1034475810f156608040fc8ab69573158c1b34931926215b255bc48d08ba012a475c2b50f1214f42d885f30da21b4c36185c907d60f5427684f50f5a1ec43db802911d52ad64118a589567043c558c26d06292abe011805a8c3f11641ea87168c3b187c2c9861c955b0fac3894aab84da254c1894aa987d61eb2416c36310592a761f38a9c954f16142584aa58046012a551c3850b012a761f787b3153a1c62550c5090b912a7e107812710ba196c36e86650b62090a226c3d50fad111e2268361088d275601089d4953b103415a853d0be61b6434186630da21b4c36183a90bd20fac1ea87c10fae2a742e484ed1002142419d874f04da00a41ad8371149a113254ec2b50b0e16c42d6887310e21e443f1874f0fc205844fb4a9b8456197e32f89970bdd2a6636e866504852a5e29481b0952b069c1b34a93825e068c0e54a918346048a547c0a701952a36013819495171b542f54a898b9a181a543c03501fe0342343c6bf0d0d2a1615e823e95070584540c029032929fe36286c70d69242e130890a94fb0f3c1e883a108c929ee3f885b90f3129e6268884b0d9d29de2e98a75883217ba539c267047129c615587ba8d231a441af4a6f90920bca536c217046d29ae0958a698a0205ea513c1b10525279624984f313ca289c2584a6784220a541154a65841e090a531c5970771298621f83ba94bf10a42054a5d88660f02482c25504a6078c4824a5b85a2012a52cc2a11239295e1de85a5046d295614d882894a708d4528c5a50779293e2c98250949b00a4080809a9497162c2c685f114931a942584a4780520d62522c33b13921384250836690bb083c4ef422d825608b232ac2a110b9192e3258654948717b445d85808b7716ec1204a418596028c1444a3f820a243251ec1ff03ee012a48bc5eb0d4b245c3524a3b8a6e17b251cc59d091e0dbc1dc4a378bae1c0a51ac0df016919a633e866913e924b649686548c7718ec32a4a3380ea0192518c16104a1194e329817a945f050c1338230945b052411b484186f2131a327c64f02f1194e4208652945701fc12a4a298b621e62346c68d06bd289e47c8650944b01ec1e74a23863213fc25b4a0b80ba282a510c07b04a5287e15e8250943b16b43f84a1b8b3614542604a1980f609941294a178a22130250ac08d0319284e03980069353256c2ec859d135128460ac8250941f0cac2634697852e0bc2347c6970c6b0d7c31a868e941b00f40e941b583ba04740da4a0b81b602d2504c59b093a20c42fb4a078652131231cc65f0cc218e431d86d50d4a17c42c484b094070a745014a05834e0742501c21110e526e624d8511137128064e2814513ff064c26084c506ee003419949fd828a23da441c0fb110527ee03d809493f301ec12a49f78936170c19d850f09cd27d62dc823e93df07c429e89ee93e7206c11549f18a22063a4f7c5d3057e17b44f6c85505e127ae2e285c70fa20f543ed49e98962279e2c485ec93cb13cc0ba49e3934a278640d8228937b10a44de4155843a0b1c146415182a2000c0aa49df856a08a24eec37b0a4a0d9a4edc10b040209b418949d9842e08c24ebc8230bd927560a2819293a7015402549d1829604dc00349cb8b3a272a4e7c32b0771)) (q (ReplayFast.packedGroup 6 0x9ec1148199024a073217dc28f0de60bec0ff81f7009603d45888263127f01dc04a42fb851e1bcc1f3844d16220bec03d898f04c60c2c04c802514c924c619d87b6851f120414786ea8953179428f852509521862493c11f0b4d1aa610786a18b622bca31bc2b705421caa254c59905150cce1f5879c851f0ccc14784a88987083c49844a987d60f461f7871286670a3c19983b187d61e2a199c5e9075218dc57183d1051e10342d8820f07d60ec43ce85d30542296458e86cf0da21b6421b842711221b7436986830d761b0c33185c90caa08a427683ab024a164424884a90f8615142618333007200340648a0b01250ec61f583d50f7e083c2f483a915c610341d8872f103e172c2e689270f910ec61d881f703fe1aa21d8c3eb112217940d38aed0b6219340e5852d0a8a04943e184fd0b9224fc36183b10da61a8425b46a980962434587464d9122069c2f28aed039d18de1478aa886bf0d7c31b864c87a30a3c17dc3eb07ce1f02147c4810de60a3c17d83d10d520fbc38443d1881a161c2c185b107a2207c08487288d5310343548b1d07de1c34107870f12630f541f787170e0a0adc035881f15fe172c493c627059a25e2354c6a907de1c32354c2270d5207ec139840d03f607fc1078109086e235c498830f0c4e0fbc387866514b1235e0ff81f7009624340518289034e2242354c109086e103411386a904e60c54185862711ae24c4176c047008a0bb246bc40d121a00d41f787210e0e17344488aa1034e1b140e786c70a5a2a2a354c109084e10dc20683a90bd21aa446b89311022189c1ea83ef0e421c5c38785cd14b20b144934931857a254c1ea83ef0e421c5c38785cd14b2249e36786d10dba1b4c36d86c30c0a17242ad856109da291438e48d7884e0424354890d1122069c2f28289051603144a3813d03951aa61c7802715f90bee37585e907522b8c17d83d196062b4c51442fb8bd20ea4571840d07a207ec17d882d163a1aa455983d516362c62354c3d103fe0bec55a85e9075220b42068ae303f607dc46b86a9162d235e31385e3156e11e4498861c8d53083c1ea8b0b0b9a207c025873308d2116c354481f856e01ac54d46a9934a249c39986c100f21b741e586a915ed0bee20685e907522b8c1e881fb03fe07dc0f580b705f6207c55983d511ae189c55b838308f2187456486d30da2296458d4ac98ab61acc361857f154213d456485630ea5235e1ea820f081a199452c87450f421eac5508509009601e422d86c107961b7419d86a912da1e9a40fc3d103f607dc0ff82fb0bd20ea45718b12869701e422d83ca85f717a41d48ae3081a0af418082fb121a012c55980e501c2123446b834b10020f2c2e483d5102f14243a64801841e207a1e8c80107a2205a58eca590da21b6436986830d86198c4d2806b0ca92c6e56987a09633083c3328a4c902f17a41d48ae3081a0c2c188826d0c4e205c58bc7290f321d0c15b85cd15422c5641185ee902f083c5858b150da21b6436986830d86198c4d282b7102d2c562e6820f081a17bc15b8af313492c2e39e8757056e27ce03589f315412bde19d873912db158426943d187a217a41d48ae310020c2c13688110c4e10344b68ab38f0e2acc3a1496d84da1034107896d0ccb1b3c36886dd0da619943618aa10e8a26343ab496d841e29643a28af315410f462f483a915c62004408847f061609b44b643cb8796165c1e8496d9122069c2f282890516031405180a7128e072c00589d1002625b41aa835d01120cec28b48018bd20ea43428801156b17a41d4882d12a6243452686d10db21b4c34186c30cc6269415b806b045619541078786949b103452c8af70f560adc4dbc5cd0bdd200621b83d50bd20ea434282bd081a20044db878f0f0e254c2e98a590f321b3c36886dd0da61b6c36186050b92156c2768803148b170c52249b7857a103410789b7041e0af452c8a4d0e8a207c5504a4d84da29324cbc5c306760f42400c5e9121a1a16571838f004a2bf41fd848d05fe026a147c28f162118ce3198684851f120437585e907521bcc5718801051e2ad40fd81f7132e16c45854b13961e012a4cbc5e90752111c20683e70e9e012c5508b0f0d8a265c3d14b0f81460a240df80c8956b2c2c2d88ab496170f9c3c84ab58bd20ea43798801051e2b8c585830b04da10341f3874f0f462ace55a8aa090030a3c2f483a9081a24344a98a29161e17241f3844d09da2acc4004b0f94520af4587428f8bd20ea42238ae303fe009401a805b06e2110c20080c885130a3c2cf8288945316ac5144b1187ce0fbc38c4b0f8d821b1436e86c70cca1b5452c88650f0d2c2e2238b0916160dec2214b0d841e27d2226c3e70899265e4cb8a589617111c584844306fa03244bbc977039d2c262008b0501922c1e01c8946960b0ffc200828c960716bc2d8878e88a31e8c3d584510f412c06025803501912bfe1f787210e1a17341078a9a95fb016c1be803508952bee4a385a695f30b341884af791221caa57ac0b708952bce54c86c095e30cec1e44aef8bca0d9a576c039018a251c14844cb80ea0f321ccc97b0c410e5e3038605089e132c2c8839707321ec403d83cc95d700342624ae984a6094403b894c95cf0574128465f8b9a197a572c51f06cd2b8e080810f088d12062408ade95c313d428387c495bf) (ReplayFast.packedGroup 6 0x17b4209841f0b9e1a32357c22305211ab62ce83bc8d3716941df44e98e4604ac39b44e589ca1654274468b815e001a33bc5db120119d633b86748c8f19dc32346498d361922320c6af0c81190e35f86428d071b3434546578d06195a2c8c6c70b2119be369866e8d3b1ae435b45918d7a164228ec6ad0a39126634e8498913f143c44f49f384ca2ba24d6c0091359261e10e898693df0abc4f747ff87ce1ffa4c7c42f147125fe2d688da91bb16b446e4901873a297a468c547140922c6278899e903f08744bf4811843224f2402c21313191b461308900898700a4468444d889a20121dac1e1152d0286379819901420ed426146c5871e012a31bc56110cd130e31b83e707aa130c20e8b1d131e1e8c3d086950f5617342d586dd0bde083410786d10f0e1b4c2e3826300f61b0c12980991022008c53246958c4e198e22c84888987269439586cb163a1a0c1d786630ca90ed637980a1076a130c1638311061609841f78b110e0a1c1c31382b7083a1c8428485cd0b562c542e444c3876a028437983ef16221c14386841d0985163e2e1833b09c10ed637983b504c60b1c18543b58142207c36285cd07d60f5445887290f1e1e2c15b841d00d61b742f7858f0da21b5436986c70d861a542e48aa1076a13b44018743062e275e19d8a469163173410786dd0dcd207e2c385830b621ca436ec41d103d1b1637980a107ce1b1436e8af90c4e1cd43c8874f056e083c4f946dd8f32083c58546c584da0c2c555890c81430284332466d82be07a2332c3ef0dc9070600c818c81431bcc0cc80a104c60c2c5438a6483431b144588604814b17142d340a18de6066436e8311061609b45628627014a1bbc0e08a29041e028433682c50e0502863a2850915422a1c36580a10d06195c0bb40a1824a04ac0e98a0d039a1e9401c80cb0142068402541c1945214b40e08a290f321d0c3c385cd13ae2a820e0c52d0cca07043784665841e1eac2e982a10cca17b20e0c2c515a5029652c81c0814302940508367000e27440d281cc834306840ce83670152001a4ebc2a113ad296652d80d08dbb1bcc0cc82bd157a0844336c5d314b20a842e982110caa196c36e866d15c709f404e80ca957b2af43784ad38422174c15085ed0db21a0c331865514b30a841d780cb14b2027436c827d0ce31a0c3384ac98dba19b255eca871219241e02a8906956f09440478258956b09dc1284ab3893e048a54ec58d0961246e48d8258953707f40254a5b807a2a6a4bbc007128e20b60d1828a838320b45438977007a00e40e08a5a92ef25dc0664a9b8072071452dc94705120a2c0558aee905b074c01a882c92cb1794145482d83a607345068039033e068c0d389470096001c1b380a300e20e940324481834a048a225c54d0a8a0d9a223c8b30d81066624081990dd50e5e10e875f04c608ec2e3807b12c90a3e07a804a83330a3c20681990de620b44c78397105a17a41d4844703ee07fc52d821d1536112c182804b13122a2a54dc0fd00952a2e1ea83ef0e2d26262e3808104a5112e2f483a9088e0e5c0fb81ff105a296c10e8b0508960dc41ea83ef091a262438b482d875217a41cb81f715c607fc54546858b3e186a1ffc3ff07f6186a1bec37b06fa073a1cbc397081a263c41685cd072e1a142f483a9081a0874582844b06f60df40e9812507de1c1415b806b0bde293642f822e905b0e5c206882d131f2c7435d482d872e1a142f483a9088e0874582844b06f60df40e7819f10d20c4431383ef0e411b6e2cf82508d0b17a41d4882d088e103416982c7149a1a1436d86d10b561b4c36188108db70b1c16982bd0bd20ea44168447081a293436786d50dba1b1c36d86950d0a17342d586051512113c53283eb07aa0fbc38987170e0a009c2e3806b0ac22a7438e43978bd20ea45718263072e0c2a408cb1d0b9214243a24685963a1eaa1cbc3a90bd2111c20682c714ca1a1458e833285f704940e54199851e0bec0cc839703f607dc0ff8a5b102210dc2068a9b1566189c4c74ab394b21b4436c86d30d061b0c331865500d21c1c2848aa1134e16bc3908717102a25e254dc1091517098c46bc93f0095224603d83ca90230e5c46b86f0872f0424206839710220c2c313826104c622444c7ca590da21b6436986830d86198c32a80690e421c1c498c509134d2246378864d11210e5e15e8109081a0e5c10885d30542296436786dd0cda09f404e80c9006a29921cbc2c7072e1aee1f7870e872f0b1c53283a90bd21a141994199851e0bec448898f05f606640ec8813051e0e5c02883d50f620fbc388807b01250e5e15e828f081a2b0c02587bb05b6039407085cd0b561e6c52c82110d9e1b441f583d507de1b7436987ad0f621c4435d86db0d86171c1e585c9072e24c2522c029013526764ce84e293bb16842ce852a83330bec448828f0332263e4c7864d0f35263e4488437051e103452c86d10db21b4c34186c30cc6195403487110206263c3dd85c1102a0f5455e87b10e8e116455086210b5a158c3db498f851e16ac55083d50e8e1ec413289fa8c9b087431cc5e5034e0a2a0ccc2fb051e0af44488427081a066429689dd0a8a1ed427e827b0f760b74561879b006a084415081cb024a18e213dc5cd134e208c2f54199881a19343cd82110ba60a8452c86cf0db21b74341866d0cc6))) (q (q (ReplayFast.packedGroup 6 0x1a7436788b309de15844c0846f0c0531be10f816504a931b6001816a98d7087c0034ba197421c641f687cc98d3063c028819298cf01ac03387149537076454d4c65856e0aa43dc4c638b9a29d2515c2211455318610b828c98bf206442982290b1617c262ec2ab121307cc178424f9212093a62dc0d313a531662f3836698af077c0f18122970b17842df8b8490830dfc4204c558436314e134823298a30c9c52b425784da08040fc8a65009601dc12b4c4f80e6025a5e5c5c517952f965f286c091df23bc3ae4c4d9046266a496c92d02f5312e4c5822898932084258493384ca24ca5e0c33b1781311e13280770131311604d80d5012d310e51b85fa988309542d288e8987f16142c68505025630f64f085c8987704ac25b428f820a0a3a5cfc509173e05843a24c39916e203a5cfc50709fa2e7a61bc49b13ee2ea42c7468585a61704187830d0d0a1a2261acc170bd930ce19d8bc6986316b427d85c8985f1b0442382448a6b173c29a85ec985b13bc6104c2b8d4a266a614c0470055309e60a85ee984b17342f54c2388b20f241e5859d0746020c070861a968f2d1c3024bd38a6e2f4a610cb2d0ac22d1a334c20f055619a260fc20f0cd608fa60ec8b31659306e2cb83bc9833103c2e885ee982f16242574c15881a0eea4cfc5370256267a342c0d501b21a12609c4af0b1217aa608c317077d303e29885cf0bd930361e083bb064e18461cf800685d318440f382e8981727443ae463789de16cc31b4c09828e001a603c99b05862162602c5890bdd1a16342825298070abc1784c01843e17140b2825890d721ac5964bff824e05ea5fec3cb079e29f42d280e513112fee09d823097f30e6c1dc4bf78942169a5fac3bd001a025a5f9c42907752fc619383bc967704ac59d4bef91c608aa5f6c5390af92fae107886097d3176c21485fa92b320d44ac4be78a3e186258ec42d06cd2a5e54b82428cd307cc1618669137d23be47788c51639225e44b8b2c97cb212c2684be38936139a5f0c65305f12f7e2d283ba965317fc5a28b290bf52f763c385d30f2d2f6e155829b0ee52ede14d8bb697b31a7433f4bd583ba2f524bbcbd712ed20b6111882c97af0894053828c97ab04740d848ad841e22b25e9c8fb095d253e10e894e9287250c1154bd18912123c22e86c4979f108c22b8488979b1ab41ba8b049797098c532825104a6059c4e14bc9842a097c12a4bc78b8e01ec45e4bc5835a048a5e1c12903de14e44f24bc188b2222a5dfc8bf0be52ef62ce83c89777159c30c4bb9933622ee45d857c976f0aac15787730eba2ed611c8147026a2c8a5d9c83b0dae17b25d8c5ed117615ea5d7c53702562eb62f6885f04512eae2a08b34975307940b44ba780fe0e8c49548a383e6228a5d2c213058a27d444b8b2e97470e9410d85a697431f0419d87d6973f1e944fb879c973b174c152888697371714251816509c52e660a48230972f0a6c1508774972b0b143024b93824a05da5c8c1eb0af91a3e1fa87bc88431a3c210497d85a625f25c7c41b0a7617aa5c6c2430ddd2e2e24d850f09812e261f786f696732ce43654b8790860bc25c2c3a10b4d2e0e24f84c6970300e400a4b7f8afa2df62ad852a96f7199437b4b79858207cc14a82f096ef16142e44b7583de04a4284817496e72c743af4b71964e1d625b7c5b10ee12db60f781f30ebd2dae10a825b04612da6108829504f92d9e14c80ed05e51a5e160869696cb211c40286ee96c718943814b61842a096c1194b5f824a05d25aec2370472085413a4b5b8c4a18a43f348d991b21eea5acc54b0bf92d5e2a586ea96ab051c11c4b3d852a2cf25a9c2c1165d2d4624f8006969f0af41854b4d8ac216cc301452f8a5e125425846098afe11cc3044b4b8642143c25f4b49809201141044b47917215f25a2c5d90a8617f25a1c8e304512d0618a830f05a228f259eca6705822cf259fc8e305e125664ac85fa967b238c1794b3b892613cc2584b398cae05e259bc5d5058216d259ac12909612cce25888fb91f615f2598c5d50b692cbe2ea8b2c92cf138427381e50add16d62da8966965b16cc2b0860496571764594c5db11292c9e2a7854706cd2c96034822a964722dc003445188a2264a590c33b09c22c7e2d083c88d2f07b434b4b1d8bf617fc2ec85db0a9e0d9a58dc1ef0b012c660f88580962f2c5c39282970e552c5e14c82ad0eb92c562de856309c102f620c80ed01792c4e3f085050e9d2c3e06d805d01112c2e01a81ca960b16741dd41838126060c04a4aff8ac612842954613891e184c243496183fa258257ec21d034604bc0ac81230b2a0954128807705b2012c01181fd03192bde163826315f20c2c0fb8a3d00ee2bda57cc1fb04da0c2a57bc21d049e094c2c985c50516068c0b54aef834625941b34aed844a18e41b34ae9871e016a569c3f30e192af640387d707c61c6254bc8190ccd297e2f3840a8f931e2c1fa870c8e431c841fa87c8911f297c447871294bf0f7c1fa871694b7296438c83f50f8129661f983f10e25291e1e583cd0b860cfa51cc49d0b4d283605585e702a928161bd8377077d24662f3868b0519240605182db05111b4e10e82dd0d9b178c14546c78032016a35fc1f703fe1ada35ec59912311ae629b875080e308941cf8071015a019235bc90d0096028c14444138be6) (ReplayFast.packedGroup 6 0x68c6918d1b000625cc0d18d171a46088c49e852d039e1afc15e8d270efe1fac3a88d2d8f6a1fa41558c3110862422693c00312e6068c68b8d23044624f4471894b050614b40e780dd03b2012c02c81d10236335c15e85370eaa1e0c3f78c3109261b04361884711f22c342598797062e1b4c2b8852b06ce10f41c04d1b9a5e292c51e8d2694970af469682dd19ae292c3a887530e8622c44108c989497346c4fa8a4b1a6310340684d1b9a361d52696ccd718fe287469587eb0fde2c2e58585c89a571b7c3f487810f6e34a662e8cfb0cf91b7e36f87bb1a421e12693ccd71a5e0b1c366890d062a09cc543840d143a28fc3f587ef180f25fc585c821116128fe2e486c311f2214c2f585890b9a12c43f648e3800625cc0d18d171a46088c49e89071616073c0e5852d024a03be51f80e9057a301c16f897b05ba204c07f80ef0e9e0fcc38340ef81de1fa43db87950b62349a077cd2b19ae267c07781f3149611d44714c0799ae03a415e8c7f1a52301c4094d2998fe335c06b80e9057a34a407f804b180f0b6468d8d2d0dbe1e043db87950556301a696cd2d0fe534be2ee88c29a5331fc6958d291a5b1eec3c28d210fe134ae3f283f30e3d34a663f8cd70dbe1fa43db8a1d1a4f07cc43146df8b9a2cb461086df03e623e463b87b498ff1d043a887550eae1d4c63f874697b310cc24349f5933e1eda077c99f03e6238c2c08bd901dd267e3ba87b50f1227d44cf4d1b8f7207cc68d4d258ea21d5c61687529a4704dc22581d09a43317433c867b116623e44cf87ed1a3b17345964a4b99ae347468f8a4b03e61d52525c2ab0be61b644468229041e292c3c94d1f83e61d0268ecd1b18be1dfc3a089e50f01317e15582f118be19ea68dc7550fd627943f74a0f826e153450740ef81de0bda68cc50b09fe1d424a5c1a3000625cc06686af087a0d9a471c7e50fc21d3c3be87910f660aac47140ef81de0bc44a5870a9a2f068c0018973044600f401a8367121a25ec25286af0bca03744c382eb18ae079c0e4852a9617068c0018973044604bc5498b0b007a0d9c25286af18ae345606e804a9a27000c4b985dd1a2310fc687cb270bf931fe1558c7e8cd31dfc3c987e90cd21ed2686c1d91a19335e66b850109ee1fa266bc75109de1d4a4fac20f19ae27d2686c6bf05d5342e35783668a17140428587c29a1314dc25b48e385e2238c5f54d078bf20dec2fd48e191c208da682c5830bd9340e40c8853131608aa680c217046525ce05585e7128e25ca67fc5dd19fb2d1444a85fc99f7142467cc6a3115633de258858515411b3616686cc99eb111c2da4cf38ac223ea621c439188533c6198869a99df04e411b4ced8bca33ae16481ab05151abe2f286ae99d306643c64ce7844a001a672c19f0395338e2f380ab05192596292896499c3041401880d095b30c5418781d900a22b62265c3a309952a3e0818a8e99bf1fb4161879299bb098c1294cdb826a3022548c223094604bc5484cd9993a0eea5e6cbcd18b1335e33586a6915b16dc45642938bca14941494cd58156297a5adc98315fb0c9447649a3946e10a42fb446f8b6611ba2acc5c71345154e2528b5a8417154c1b185588407080c023820a8a4f170c293459584c216524cfc4f7133d2bbe1328afc9403088c57749d593aa280253bc2a514ed32662d885c8986f143c61b40bd856202f2057c5e7015d32360fe8c8c978b170464c4a258b8e28925adc22317892d2e24d8b4a94670e8c5194963808a258a515c5c7145523665ad88d895ff177c57f4b1589422c5262cc5e518b1334e06880cb0072029c0034ae9806a2ba2668c11d02d5333e27b8ccd83e605d2665c1750c97192c1144cc98cae05d2663c1410469331662280889987013c0164cc1834e0a4265fc5470bf129be5378864997b217c2f94cbb921a0a2a63cc36f072500ce01980010026002c0de81c3051a016c1c080c301652466072840308c902be0578225000a00041b2891918f20a4265cc1610b8a2f8a63ac20118e9070610081c099670b1c10e8250991b04f40e048e78b8e036a2cac5130b8a058419d859509ce08040fc8cb28b2b0584289859511cd275628a89d48b2b168c2ca81610a2632324dac3250a2a26d25f1c51117c532de2a185f8996b14f43f54cb38b46262653289890095064e634802b032532c610e815d05b20942657c4410bfd32b62d283c8995704b429c88b092ab25545974ca98946056c2714ca784aa03841284ca584420212651c031019132861cf8c9f901e169411a4c9d887a10ac1b346a5877a0eec18b840d095e1a942f94c9b877a0eec1ba8334840f063c6348206993305741718250976714dc5d98c76992f063c00581949423087c50848cb919615f264ac5290525324e3c08c770efd324629e899a81b7017406d4c8f84022992646c251032a009c53242e982c2138c128825501c20ba2293c33b0b1e149c1e44c8b828a065a616c5cd0a6e30b247ac21911e9322629b8bb8990f17746304c858f6207c43b24c838f5e07c43b14c818f6e07c43b54c7f8a6e30ac63b4c7d86760d6263dc2c5165d31e60ef81b098ef14dc458407d8442299403e804a87bb31dc63c87cd07ba1f2a63cc3e907ae1f5a63bc7150e320f4c38b407d80fa094a63ac027032d036e06d808498e7115c2f0861a98e32fd4003446f8dae)) (q (ReplayFast.packedGroup 6 0xd340d18609000625cc68b8d230446128c0b28123026a04942e286d3059234e430985e9036e02dc3bf87790e821e1429b85010c5a11cc13d83e714020944206877d04ee040c4ae434d8346240404782230946059409181c703d6182400189731a2e348c09a81250b8a1b4c1648d390c2617a4316851b1736139c0ed88010d120cf41048a3f00b2169c1e2848d066e0f7429b8aa706990f763e783e70fc10cde3bf87410f0a14042e68336811f088c0d184a302ca048c09a85c50da60b2469c800312e6345c69181cf011e0f7419e851b1736265451f81e71802094403d827687bb023c0d18d17000625cc25181651a72348c2e2851b09cd0d363a8874b0e8e1d5c3a482ab1856288a047c1a30446128c0b28123026a34e468b81cf0b8a1b4c164808f067613ac4ca8a3f0b3a079c2ac8ab4811f0d341ee82230346128c2e289010c12345c0018973000a0e9c2d3808f0506033a047c5c502ca00146008251011e02121eec1a3000625cc1be80c31a150d360d18d17039e17140b284a30c2617a4304800312e6187c1be83dd06ce179428f8987173613ac5d0834d15d12e8600189730346345c6918d390c3e0df41b381cf0a3e146c5cd461f9a2e0342164cd170346000c4b986bf0592187c1638a0116fb0df4068461f8446068c68b800312e6348c30486131a721afc0e581350c3e0b2436680d106fa28045d08b7d05de1d2c0cc874097430bbc3e781990efd2df615e81cb024a073c29681b7016e14045be8d430f092df606882ef19d2199e28080d1081a073c29685eb16fa1b5433386a31536345230fc6cd0b0616242e687ed0eae140468a88f90c3d290616486090006068c68b86bf12e6184c2f480d107bb0df422142c9800625cc0d1860904462904366810902020a3c23282c9105a16742c983dd07862dfc5d083c896ff1b941f486f6968f14040d182ab1a520af441685cb0bda2ebc36a858d0d46345219bc7790a6e000c3bb833714460d9c35185e50d6a2dfa553c6d30a0214dc2f2864d0a560af42ad8c5f0afa17343598b4711f22a9a686c1a31a2e073c001897306ce280457f8d0c922f14dc2e5828b057a34fa19bc7790a6e0cdc3bb83811446103448b4b3b8a0233cc59d4c2f86f6033254dc58d0b0a08fa534c84b0c6d28fe2f285e30add238e42388ac9003076c2b74613800625cc0d18d171a46088c47185e30da60a2c15e82e11a6a184c3f587510f262c9c28485b1193207443608135108e21943bf461391c6088c0d185e3051625ec68b82e11a6a0af43698609000625cc27e8701164e07440e78125026a07ac48380590c261d0440087428c2713f453486cb19321e341f387910872184a471c00312e6068c68b8a3f0e062a6c28481eb11c6049449689a69537238c09786e891c7000c4b981a31a2e238c0e84a3f839e238e59387008c13344c380800312e6068c68b8d2311c634e43748223127a182454d84a3185e048c09281cf0a5a142468981b7016e28fc3bf84730f0a1b3436987750ee207cc4968c9888e70af430085ab1a8618b43ba8cfb04f607cc43186b50dc210342c080e915120e0c239844f09161df26a1c5ab0b9a0af413c82ef19f6269c13d8c4d0dc21b0c15d8a890c0a23e433983f70abe34241b68634947f068c68b88e31a721ba43048a9b039e14b42848a3f1a6e09ec20686f31a83243408280d0947f238c69c8d170dd2088c0d1800312e6348c54d84a3185e048c0928609039e14b428482bd147e317c3698d3f0f6a1e4c62e8843193134fe69486f298bf1fb469487ba947f1b34163890d145204146988a3e96fb214c69885ea8c13088c0d188e3094630bc0918a9b1a72345c374893d000625cc69181eb0d7e071c48386090a12128c0918125057a0344206843d16fa2bfc1b34b7d96fa317c3bf87ed18ba210c4d34c5f8a6e09ec62f878496fb1eec3da894b8a6e09ea304ca9b1a2e241c4a582830446068c47184a3185e048c0e386bf03d60af469c86e91a26000c4b98d230fd61ee42828d3f0da61fcc2d589a710c61b0436488b30d3a0344219843d0fca0d9c5be86089a7f068c54d8d17120e252c06e88e3000625cc11184a3185e048c0e38d0d15fe0d9c67bc43d01a130be54d82bd11c634e468b86e9044624f400189730346348c08a8165039607440f5852d185e33dc3c98509100316c44008c9899ef141409581750ca218ec47c86c919ed30be3bf87710a0a16c461785c89a7b122c37d4a698cae29a269dc2ab0f11345e0018973007a345c5004d3982b62a4269bc2ab1899278664c820f13c11ae63a881eb0d7e1d1c35c82ab09fa31343ab85e30da60a2c3a182bd170e3262626cc4d134d32260f586bf0e8e0aac2b08c889a6b258454948e391c62a6e416800312e62a6c5004d1b903608ba68ac1cf039614b409284b0953710f458248e39a2e344c4718d151536000c4b981a31a46088c49e8d1b039e072c296812514961b34315843301a1346e54d81a31a2e344c48381d90d7e252c06e804b00b218c431684330c25345668b8a9303fa241c0ec8d1512952a6e68b8d2f11c6252c06e8d1b15362a4a68dc223127a345c697800312e6068c6918cd71a3604940e581eb0d7e34ce15e8d270e821d543a98747055616b4696c68105e1349e15e86ed025634b43f54d1b844624f468b8d2f11c6252c06e800312e6) (ReplayFast.packedGroup 6 0x1d4c2b089a714fe15f213bcc31134e1fc2034c613034605bc3698d1701de24041b1856b07ba0f140f582fb057a20b42e585930b360a2400189731a4634d466b86090446133c1a48069081a0dec1ba837103a20454128825907d2335c28b827700f60d041a98337055617bc66486d88693068c00189731a2e348c309816f0da6240469a8cd7078a133c0f582fb057a20b42e58348899f1d5c3a8875319121d021a4c12503a214b436f834918621b0c36488530d3a17b42be82ab0ac21e12034ccd70bd231fc0f582bd00d2034462d81d7156d01a632583e900d21dfc3c087850a6e33cc4584069855624dc17c867b10a617b429b87cf00d21c6a1f4c7b50f6e1eec3578774878b068c68b80ef02de240417d82bd105a172c1b186d30ad60f7469a86130bd2182400189731a46072c1be8125022a04d463f81e90096034454380e910260f143d7871107d21eca1e2c1a3039604d409281cf0a5a07cc1e284cf082a1f3c5a38778899f068c0e58135024a073c29687e1168e1df21e2c5eb177e1b5415586a319250bee68b81a302de240469a86d301de0d8c30985e90c12000c4b98d2319ae15ac1ee82fb026a072c0e881eb0a5a0dec1b9862d099e0f143f68a1d10c6192e07480d0878b173461087e90fa2287443183e701d2123c3f142fb8bd20f1463f864b0a5a073c0f582fb099f1ed43db8c2d0f750bee29b82fb0efd0f1609281cb03d6133c1e286de8c97335c2f48d2b18fd0f7616383dc82df03bc1b181a31a2e088c0b786bf0d9a0df42b58d4107bb068c68b86bf03960454077837d03d20a3c068416f81de184c00189730346345c69183dd0c9605bc4838667025e34d40e880a3185d199e1ee86e882df068c54981cb0e8e046c0b7464b87ba184c2f4800312e6068c68b8d23105a0a242f180a31a6a1d1c3a187570586133c0e58125026a31fa267c1eb1a490f761ee813514d90f76309800312e6068c68b8d2304460f7436f834903e6133c09587710c961e141618c2c8c97000c4b981a31a2e348c1ee82230c261b7c0b881f319ae17a42f18d330515133e334877f0f261fb42f1828b057a31744248b0c87bb000c4b981a31a2e348c30983dd039e14b426781f30f322d1c15587930fd2083c3258cce899f05c466b87b50f6e1e244fa88b1092616e415e869f105a212c2f184cf0ac21eea1eec00312e6068c68b8d230c2607ac3cc8667105a178c1ee87b50f6e1eec357c53716750f763098d17000625cc0d18d2303d61e6411183dc85f705c466b8d2105f614dc3f4466783d61e6415e890713ea0aac62e867b1032214c1148d31131503be309800312e6068c68b8d2306ce280425286af0bca0af40518d3501de07440e7852b024a04d40f586bf03b2156c33386b919ae15c436989f50f320aac62e867b0cfe206434e82290afa083c29b87928f331dfc3c0853713c91ae607781a3000625cc1b386af0146023c68646678346000c4b983670d5e028c68b80ef039e1afc0e881351a6a129450086131a461d1c0b7823f0e8103be68b81a3000625cc1b386af014634d450082bd0c26348c11180ef0cce1d443a386bf0d9a0b240e587570ea6049435c46679a2e068c333813503961afc07786f28ccf345c0d1800312e60d9c35780a31a6a03bc3cc8d230dbe199a3ccc00312e6068c68b8d2319ae140416487b48dbf04940e586bf0f6a04ac3ba466781de14b4001897314020af430981a31a2e348c3338775047e1edc36f86d3133d199e00189730a5a345c0d18a01057a184c69182230d7e1b3416482c70cce243235ccc770b9a307434f46678cce1dfc3c987e90fda2c342e688968ccf041433388b10dfd199e34f88b30cce1e0468e87848ccf1a7c35c87950fe2173433346b99166211c5868d1d0f3103be001897306ce345c0d186af014634d407786e88d4f1b04327c847047905be3a8875302de049409a8c770e821a9c155888d1766162c114416f857a068c11181cb0246315c0f5816f0da634921e2c3491a421dfc616878486931fa4095878085f70bbc36f87e91a521e02077c34905de000c4b983670a5a345c0d186af014634d450086130bd2348c32783c501de241c17d464f8346129411181350246315c0b7824704710f166938a4a8693000c4b98a01057a09161a48245011e1bba104c2c91a72128c68b81a304460f14104861f847e187a104c1cb0246075c10443c5800625cc0d18d17047e023c1648047008a0bac500837b078a072c30fc1350dd90f1602a80d0848b07cc280864f047b09142c3823c8693000c4b981a31a2e348c37e423f811e0b24309800312e6068c68b8d2306920f14092812b03a21ed43c9852d0556083c11f82bd19be178c41643c58446068c00189731a2e348c30982c9011e0d241ee83c488e71984415883b0daa27a21eec2ab0a1227843c982ab0a6e33ec36a89170bd90f1616486f2870306643d743499a721ba211fc1cb03d60bc433c867b108e214c682823e811f34e4309800312e6068c68b8d230446023c1e286b90346023c0f5800312e6345c69182230946059409181250da60d243f685ab0a120d3649685c88693184c304800312e6068c68b8d230446128c0b281230b8a023c0e383c5069a07ac09286d30592001455385370a020d9c4008b9b09d60d1c19d834907020e9c20685a70b9617ac67c86d4878b)))) (q (q (q (ReplayFast.packedGroup 6 0x260c4de889287db175c14a87a105ba08741f6828c89af117c66a43ed81b60962041c3a30b4d006e2d5801b01061d5c2d785b10e9a1d0c16983ed0c4e11644bc859d13ea1f121f6c08318f90e2621e8ce08107006c17785a9193a0fb40418c5f0c4e0e242d685b10332135c1698b030f2a1e3422c84231377216c2ef85630c2d135e17781990c4e160c2c385a918e6122c4bc85e30bbe216c3e783070f3d0e2600d8c9d18be189c1c482d305aa135c58143898116006c64e8c5f07122dea3e8c3ef0fa1135e43486628713189c2d48c73091611644bc861d0bbe0e241b3448b8b5e1be21c4c59d08b2189c4c783890ad221a21b9c5df17a1020e1f68c9d00360bbc62f86270b62020c2ef85e106e6185416982d705aa0d9c0258869131e0e343c6819909150dce62f80830bc2177c2cf85b10b5a0fb464e801b05de16a426b89bb0332216c1b387d10f1a189c22c861d0ad221a41b9848c9377006c64e8c5f09ae020c2f085df0b3e16c42d685a907de1fcc31384590c3a1f443c683670ad20dcc4dd47f393622fe226bcc5f010617842ef85af07da327400d82ef06ce1fcc0cc84d68fe716bc62f80830bc2177c2ce87f314730fbc3e547f393620ee226bc42f0f95020e00d8c9d18be0fbc2d8808b0b52135c1698b030f1a0e6c04144d78b5e16b431385a912f2186c30c87db15721f2c22e856910d2135a1c4c3c9090a0e2419f408388b223a4313897905a60b5c16a808310d2017c34a8bcf1472216a26bc42f091e0e3402543ed993a006c2d484d70c4e16b42d785b107da1e5c3f787dd05a611644bc8c730c3a16742ef856906ce21a44c78af1185d0fb62d886270bae1fcc22c8ccf12f20b4c16b82d50f1a0fb4434804b15821e2a3f9c5d7157210d42eb86270bf5133e19d84ce89af1fcc64e4373871a0dcc1b7804b1282020426b82589573189c2d785ad0b522c0c3ed82d3121e31cc55c47f38b5e16ac3ef87f313c6337e1f787d493c710c44b744e989d2278a1abc33b0a1e126c1d083a3000e0d9c1948b4b06e61314005835699272eb452d4c1d97de17ba5e8c563121d2f064de8366968710fc5ac4ab7893e169a4e0c9c1098d230e21e8ab68037006c46183ef0e9527d62d7874d0b5224e41e448c38036327462f85af0e9a11642d4888b12721f161fa8748803716bc2d68c9d18be16a41f783f500361edc3d887af17821eb200dc3f507de16c42d785ad193a317c461801b0f7a1efc3e2839b0b5226544fa87c30e5e126c2198bf919260cac2d38b851839006e62f8c9d11860fbc2d885ad17a216a44ca89f500361f445a187e88037116419d899711160f244e4878d0f9e0e8c040850f13ee2c540b3816506ce012c00d800697a30aac2d785ad0f961f6c5d689950fb1230e1fa83ef11861ef466787c691870fbc2d785ad011616a44fa8cdf0c46230c5e88ccf0fa1230e2eb87cb11861cca667c623199d11ce239822899bf1f4c3f78bc10fb9333e2eb84310bf52f4631185d712f21164234833b1116133c1718731185a2f425a1cb430e7133261f983ef0f99329e3c687310ec61e7c16e8441085a2a9a193c327078132761f986fa99271e2c10f8221000e0cc41df4c8985560a5458587a912d208742d34bad8b06161c287849b139a260c092852d175931fe14a874498fb0fcc3a74abd81162af2632c31f06cd317e2d58702985f30bc3e34c5b8b0628ea342c685121d2f464098bd098af160c2c38bae985f0fb43e94c2d8f9a10e439847e78fce10e439e4b7d8e922df43e14c2b862e2fba611c1fd130d308624d813f098930762ef836697df10341e04bb390a6309a1dbc5a1076e131a5d0c12b0df92df60f9812b137d2d1e2c18a74968710cc59dc39b0ff92cd61ce8366907f20fc11443238fde0aac3db402180420c8c63e4b0b9a761e5a305c60b07992ba601e8b7c8ebf0e6c1de438b92921ee415a875e8037006c191838b06b92ade19683c0956b319439d82ab0e5929c653887f2954f19341b34a4b896a0c5c1e049f193fa27c251fc13d032200341e04a238a22126c4fe89d50325197e32f8228860f0a845d74303860e0c0c1294a2187423352500c5851401286628084b0940314e42808b34849727dc125899693eb161c03382a917de228a4f2c7970f1a10fc39449bf8b0e267e5a182f8932b160c2c382ab175d263619283c092e71f642a5876492bb1f4c64e873a925f0b044974937843a0952497c29505e524b615f82f0922f01ac53349018b8e087450c48fb854e1fd2473c0130669225e0fd80a08af315e417847f189fa32623f1c5ad104d1e6629d85f28f0b00e4067477d862e12da20fc53b083e17ca36fc53d0bd91b4e12888e7049d1ae601c80d085eb0bd4597411d823a05a2357c21504be08d2334c2150ccf097c119464b8b8e288230fc2bf16cd15ae0a48a6c8a2f04ec53944cf8b7e308a0bbc12b02ed0fa6155899a87bb13c458543c58c020baa1a4c9bf10aa266a19bc213131a21442e442fb84ce23d2164c4f50b5a24bc65542778a7232ac27788fa848b083c1144209994e32c40254069855e10545df40038446068c0018d39059201a42f1828b0dd20af412286f282df1dfc282874080d3000c0d18d170412187c0e84003800625cc0d18d171a4605bc36989011a6a335c1e281eb00d204d40e8852d05f62ce413b42fb8eae) (ReplayFast.packedGroup 6 0x25c43b784e88e5f05c43978b130fc21f34095839b118e0f92397c1710b0e1cd439784e901da05c41f88b7c8e5f02dc397473586762f1c43c87ce89af17a43eb8c5f0b620aa415382950e6a204c26b878c8e6b1f344b887349027297415485b118be0a9c14a88130e5f0fc43de89710e5d204e2eb833b0ab22f1c1d08ca7185e1d8c2fe82dd0a9e2a9a3ebc61514ba16bc3ec844d025614142d787d70b06161c40987dd05562c7e11483e510560c5c36a8c1c902704ac2828b0318be16bc58f83e5062e204c399876f83e61dba58fc2a9054e0a5439987650f4210fc1af489587e21eb208fc49b067630dc28789f7162a047c08a8b85112a2e2a30acac50c2925de0408ab507160b744bb8aff930e2b7600b8acd81fe024a53dcd0706cd185652e8c5f0b6216bc2d486150f621e241ff87ae8c2b297453d86150f9a16c43c68c5f06ae2a961f887bc86af0cec2ac850f13ee2c540b283568c2b29742d885a918be0ffc3c887ef0c1b0fc43c543ff8736290c24d807b079a22742d385df0c1a18541ff4a7b8b5e1f2c2d485ab0b5e16c462f8a7b154a1f74560cbad10112a960f985af0fae20242d789cd064a0494409876f0e6529ee64482ab05520a9c3ee873316861d92538c545098d297600c86e49207098c43a816712051c8613281610e422b72524c26502c2093a521c331077928fe0b082568037178400d43ff877a0eec1ff89b09473058412b8194945313ac1e38620943b29242f649e38bc62f5a4eac331137f052c263499d801a326a4a7c07b129d2646012809a927704fc49d4975812a026c03c8aa492d303fc0254857881a215a45dc1a715fd21e62c3812b03e61404665485b82c21fcc02585a30ad207f2409c43f07810d7e2f1802081e30d7c07847f3958627ca3f7c39b13650f962c2858713210f4e3f783d307ca1efa3f7c7cb07b21ef23e8c01701351f26012804a8f6f22ec2f647ab94f616cc2db87948edf0aa407689be8e4300741328161049e095455e890701211a3e28889d4899f007404b42498b060e0c0298a43072614b41b784c680432a1c4c3401b88be186a00cc5a9003621e400c85ad0b621c84313802115e21e5422c82d304c2186c30e859f0bbe1a3a010c5b10b52006c00c872110f2189c045824908b2008426787c88493189c2d4824916051c862d78019003616ac0458a29143a1f7c2ca87208db709840b08a2b0b2a288a347cbc50ad909260b082d304c20084127825108ba3292010c16105a6098436d861a803300842d687d1004221e450e85ad199e1fbc12487e9003216142c387f918b614dc36c86d5111a1a8c11584af00ce0c5c52e8738849300842d68879143a2bc422c85a90fa20e6c44589b3067d008601082490b620fbc3c643238bae188c30b4249804228a404588790b5216c4581845911160cec3e440218492008400d816110f216a419144d595161f2a1c6c3f50de907f64ce84ea804309240fe80190036058443c808b0b521a3c010839b0d8e1dbc2b184d507360e3455c476f8736006c0b085a9115213561fa84d50f851b1e1fa87c68d1f16bc3ee888f0b5e2b043ec868f0ac613541ce8367085e0c7c1e0468f8a2616bc56087d90b52138c2d084d58b0a13f429b86a4871b17841c642498b56337c2d585af0fbe006c0b08879011616a41248720871b216c3f942498a260cec27389c909420d9c217895e83fb006c0b088790b5207f41248323864611641c683ed87de1a3a1c6c51306762c7c27343238b5e28e2124cccf10f107f62d58cdf0b5616bc3ef89e310f1006600c81fd0b5a2b320fec5ab0032287457888790b5208ec64485ad0f6e0c8c14a86230f4e0b744bc4019803207f42d88b0a83fb16ac00c8a2910f2188c2d887890552310c394401990f2006c2d5808b0b5208ec3638a7119120fb404082dd003102061138081172e0aac3cd4081992e1ee200ccab50716020463e8459044e18842b18569102600645cb82ab0142308c3cd401987162ad43dc82950f5208744bb8987051a00e400c81fd01560e3402d408188b2222c1cd802102c2291c03f808109aa18841718ac30492204c0fe8c8d17b2001c029897489ab10cc2b484d50096204c0fe8bd9147e014c003812f03210fb62d787b105560fb2363c23b10f2006c2d5808b0b5217a43638c890c460fb44bc82dd0e7a188c621473d97a20aa414a872a8d8f17a423487bb05520a9c14a873d0fce1dbc3d589691a72261c08381fd006a033405580a7000e04f436388d1071b0e341b34cc98c4a175c3424c9d8fba0a843d04a5b8fa60a843cf487994b633223d1c7910f66322415482ab054e0a5439a87e50ece1e8c16e821d17ae34e4146864d000e02ac4c3813d10f20d9a644c2270b3616742eb85e319121ee45cb879a992f0a543d44c7d8f5e0aac3e94c2f8f5e0a543cf4bd18f360a7c39643ed8b5e0fb43d8487983fa153c43c4af18b5a16bc3ed48c5856617ec2fc88c50eb52af60b08c971139296e2d686ff0b621bbc55e8c5f0036022c2d48a5b004305841cd8ba70676144c1e484e7162a117c251800700420d9a560c5a9175a0cf45f14ab98a22126c4e28ab887db16bc2d685a916061f6c3ee816107d92ae644e85a689af0e6c1d487970f0e1ca44f2875b0bae17f42a7854709ae0d9a4fac50709fa1f0a3e2c3a9106a25723abc49b064a)) (q (ReplayFast.packedGroup 6 0x12402280f31232024c12c8c6d00591e46097896103191cd612387348edf03cc4b44767929a093a3a7c21d0516094439ec1dd19a1154e2ee821d0aa51c660d3852a8db703cc06445538e32177414581ad101a1892124c0a71601091e16086f082a3152c5c140378bba26142e3824705b2012c0a8855304922034055803701a105462ee81510236169c1d086db01a22d1401bc03706cd1b6e2ee86db10191cd60768b6705e61cbe39e87728e3710b4065471984b20a2c0ee816a8db7150c31785f88d2b17140b08bc900e6085412f868f901e08d2342c5cd056229d2331c1ed05f1190e3ee8007055e051c3b2420984ca05842e282ad05321d641048772896309940b085c505520a9c39e87250413087449b8a910962082231dc26502c2171401485131266065409281eb04520bc41068a1e896301cc25846258c5e17ea236c6f1058224bc2368a888c2b1f7459b87a88c17190c03645a9852a1bc22cac5c518dd161e4a48783055e1d62274c74105561d5226fc9570ee60a5c3ac448b888200ec06843e597b602043c1439798fe1d021c4c5dd0bf10d7e27384e509422002141c0a30b8a08744c3804b0506059c1284323865e005218cc5c502ce0b6412c4249901a032a11fc2a9045d070611a81411935019611083a300fe182c03241558bb22fda00cc0190b5a1bfa00cc2490032317c2d4838902c2122c22c8a5d00f6099462040198b620064377411f814e019200cc11f06be317c00c85830b520e240b0831905a60984127825100f61b6c2ca85a30b3e1c6438f871b0e2627d40aa8537070a2ec42ad8a28823f0d7c08f8c5f0b5e00642c185a90e2e1f743a6826502c208fc1698cb3149228441288c9d00e601dc42d8a3f0b460ebc003810b03822af40fe87d9001e13b42ad8537155e0e0c5d8423f8b5e047c3a680190e2e317c3d8823f057a0b743d08323101108fe00c85af047e1c5a1afc5b106be16a462f8b0300321c3408f8743072e1e2c1f88790872f0cec014851313ae2c541ad836f06ce117c4e3435f98be29741cb831994ba16a4245807b06be0e241328161145609542d2821f0ab20ebc1ff89f504ca135c0b08c5f0b6216ac2d487a30f9a1f0400387e106322b0c1f28c8d025a1d9a26bc3e7154912c6646800687ff01ec63843af8b460584347889c8713047c374435f94ba122c03d811f14921d3c1af837387e21d221afc07b1492047c49c8bc706af0f9c3a54323852a058413280290a2624cc0ca812503d62cfc4d0423f8b5e047c3a6816104ca317c2c285a914920944508807300ee168c003885b03fa1a3c646855b0fb232143b284fd0a7204b4599411f86ae0c8c11f8c5f023e189c17785b1003216a4581870d0f2e1164087869503321e345e789ba86af08fc62f82d3003216bc08f86270b5231cc1ab8263021e0c3a1abc62706e60b4c38b836708b225e430e856910d2263c5bd4323847e317c08f86270b6200642d4835716061c3422c810f06461234244856306e220721abc23f023e317c2eb86270b5e00641698979072e1c5a08fc11f049316c4377411f849208fc131835f089a16bc08f87dd0b060d5c2c38baf15821f621abc2490b5e08fc08f826306ae0d7e03d890313f50d5e3ee8c9d056e0ad4399876502022bda124c11f047e317c2d880190e1a1c7c0aa824918ae1c6a124c01919260d5a0aac2d305de0a8415b82b50e1e1c1438485e3141a0554520864d13c6207c1b380a3000e261c1478a3d01420e2438a411f847e317c2d885850b0e09241d7835f07fe1e4408f87930a0a04ac1148661107612c429688c0823f317c0b885b1023e18321ffcc5f047e18942eb85a905a601ec131890f19ba093c2d284df14490ebe1248c5f047e18942eb85b106be0e5c3c883af07ce1e321d7c971118a1ca21cbc26319910d7e1248c5f047e18942eb85b1003216a438682d306e6006c53d435796221c52124cc5f047e18942eb85af00322c0c38b82630d0908fe62f85b10b5e297411f82490f621e2422c807b11d2265c1cd82e38f5a0fac3d7424994ba317c2d885ab0b520d7c245839704922e8426b42498b5216ac2d88c5f14ba0d7c11f848b072e1bbc24d85a918be122c22c807b07fe0d5c47483cb0b4a167426b812505c6220c48d82bd049224242c185870cf62064429822b075e0fac2f787c6849314242c187d303e6317442b824885c715a417186208493121c124809289af161c11486610c7614246664397961601ec274435f847e297462f85a90bae188c24584590c2e158c2b488831062198a11fca5d18be16c42d785ab0b06161c2d4861506be1ec43c487b30f6a01ec282812b072e1ee411f822907ca20ac18b86d50bde103420a83c10f5d08fe3c48c89156a02041c582dd047e135a1cbc61506be1ed409585050f6616bc3d8839707ca0c5c3af872c872f0d7c3d98a5d18be0e5c396c3e70f5d0e5e2d787b10b621e2403d85a9073625c41e683bb0e5a1cf422f843b05660b74553839689d332244bb435f958a0d7a26bc9e315fe001a1afc7d70c2a297462f85b10b06161c26b835f09d21e4c3c687970a0a1cba274c6fb09d22a941f8850b0b06161c3e187c70e5f04ac58f44e986762f1c3e789950fa50d7e15582a916162ad4040838b05ba19344ae835e89af1f5c30a8a5d02e216c42c384d70e5e1e4c3c687910256) (ReplayFast.packedGroup 6 0x151c31783889583193c33c48e382261bb21ecc78f07b21e2a089c8e30f81015604d8c4500aa044a238c6cf0db222cc41b847115111b7610786dc89ff13fc29c838516312a56055842d0f0929d64238804948f09ac4614a4184d608ca4f1c26b074601d404b8029148d26563b8898f84d6253609d823883eb07d4672493d84d63402461cc390471019603286fa8c87190c6184851926608e2032c0650de5190e4288b0c8c1318242d2859d073a0e7c003828b11862a52226c28b15820a4208dc367168a1da2047c4a3044622ba032c85b006e2c04032808f0236207208fc0ed05620bca08dc7fb118a0b0c1ed87dd023e173442c811a823f29043ed87dd023e1f6428285c9159a0abc14d87650f4229b409a8643073e0eec21e842b07bb0d9c2f28a74823f047c3d0829b159a11344e68808823f085c2b582370eca11341578acc811f023c374411b934a33d4399408f932a0b0c032885b14821a9c04740ef8026001a032cb0110b600dc1cd806501de1d0c3aa87410586216439183bb077a10f4215840d06ce2b143a8811b0e8a0a6c4db864f0d9d046e1cd811f042e179411b81250026001c49e811b0e7e169c2a085c307ba1d4a077c06510b62c0401b894d01dd2166076841910b125364a68aa08fd31db414d875c81df0e6c3cb877107760ef4206837501de278c4db87930daa141445585c881df0ac414d82af0e521e1c3ad80ef023e085c604823680cb019437442eb808e0baa032c03710b60e6c5808b1105862904032898f1626172428585050fd2170c495833b077601e4445842908c92c4e07686cb106e07cc17b498f96220b0c520806515420e6c52180ed0d9620dc4e382f71a3e229c1dd83bd145a10a43b589b10b860552032c971134a1ce436085c300ca211c4c74b1192e20e6c3b88729077a0c5c4f187930a0a172436586c3106e23e45888a6d12ee04942e189110f292c4649c8b670f0d2c0653d881d132a0b0c60f86cb15412bfe1ed876494f700dc4718a7a959b173416187cc958b0ef4192837294f71bbc53d8700958714142e44a7b85860aac53d8c1f0db211ac4db49e3877a0c9430648e3806e1bbc16189e3006e216c4b886ef134a238c3604ac181ba02ca548c079079529f6112884e94f70b0c60f86e31511261e2ee8225014e2f5c14881a7033e261c06480cb007a2c7253ac225014e33041b34a6f8bba2d6421684410072052c468836694bb25342e44a41929a30c248dc01f123528a64028772943f085c08f8936941b166465649e381da0aa453749c783da0ab41784859856221624ddc06b1071216642c89b6932b00dc37749938b12312219ac0110669047e1128075023d263e1068240930f035c175471b81561c6a4bcc4e709c204545d44977842e25dc11b8491024a12ca4bbc217115d0dfe06885fd06fe01024b4c6c112af211c5c6494d85861a9a4a4c2c30ddd24e616182c10f0d24de4508236823f0e8c08f49339936004c1de4037806e1c0a48dc32902962e02489c21504ca244c48cc029003a08d409881430c22326a489cc4f0d1d00de01b86fa8c7f14dc4134037806e18fa474c51113fa24ca01bc0370f8205842e2826500f628ac48984cf000d18fe1ed88e90c7d243e0148359864a14541ac48e98b8e1be231fc7c1006e099431f80290fc122f6278885797ca172241fc3e70f9d1f8603d80968c7f00dc132833f0c7e20223d1c3db0fb11d5e2c58589107d1cd624e852a8e33128438c46db85e619e433d88b31032264c114468587b21f2a31fc07b17f900de37d80370de5137612f821510ad11b620383a6806f00dc374444d87e20f6c2e487bf0a0a23a43ec4173829a04e4492408f87e20f6c2e487db0f7e13b4282808e806f2a8433486cb106e00dc0b980b70e6905ce36188530d9620dc36088b3006e1b9c0b984dd089a0f94236444d82e6204c22644dd8ee62cdc3bd4173806e05cc1f283e709ba1bda309c3f10de913761cd8c150d86214c4db870082e725c442d4037843a199c31f8037154213741ed817289bb1b0c42984dd0d0a1e0a26ec6c310a60aa43f041738d9605cc3c0877b0b8a01ec1f38779117a0cec18cc3f10eed05ce41b80ed07ce0aa417982bd0dfe1bdc37c85c5043a01ec12c88bd073613744574037806e2a82047c7570fb100de1ed80370dcd01961d4839b02aa1e8c1dd40378dda087431f8065006e215c37c40658df21b0c42986cb043a171c03d80650dfe0c6436d81730c260f9c4db840d12de023a481cc3f0965023e3b1808f150e001c025803901e60342309c21d0632184c3b641738cae05ca36dc21d0632161c309c08f000e00e456e804b0aa7028c36d40378df208742ee89850bd2171c03d80650aa60c6402580ff0126005c0038c010c2600da474c14d02720c94492472f85321cba462c3db0ef5230624984f3175521e61ed87ca90d30f9c3bc485b87ce1bda42bc5c700f6013e04b8095009e241230ac43f160a17f2236c61508da26da418c12b134120761ed874c902710fc58286248cc70ab4331463f8c7e1ba23f0cc630e0118fe27d8c310c7e1b023e0c3db0df11e8e41a87308aa7171c3d187c10aa51f5e53386f08f9b1b0436588b3106e181c238c47105e51f0616d82d900961f24566417383da049c0b947b398b2251231fc5610c7d1e8e03d85c7067e289453e83cb0b4a))) (q (q (ReplayFast.packedGroup 6 0x7ac1328c8115061d82103c26505de06dc47d867b0fb6206416d82d9045e012c44181250046081c50fc24d013127b63bf878112db126c49d489f84ca21c41ea87db05b60b6402588830046026403d86690ef51c7627a84fd0e3901fe27685dd10e21fa428484f509fa141c3a987510e92171424d896d0e8201ac44f873f16b2152c4728941098211ec194813707aa001c03f874c913f23ec33c867b07aa22cc40c874d045601ec2c5889e92db097c58947e98a121c1a0d0c2470dca246c0b887e905520ab44b582090b9206843c047e980aa091c372891b04ca17742e486c10d9622cc41b888d05e207ac0f8896d00d608bc11581250b162cb4375881f0fd21bfc16d81610096008c0c6496d82e21bb44b5c25f163a2762125c1f11a59091e16186ef048e092c15e87e8920308741328a311202177439c863710051fa63f486e484970b0412586f092931ae4003424b84960af402a8871043a1fdc48dc6c50b91240621c8435084a2a9c392411b823621ac3b448038e6e2d6439247f78bba142427e87230ea210e4146886b168a25aa125c24b12910d2e43885c907aa13b428387f710061e3c1a5878a84970b0412586f0910f17241ea84f50f422e7c3d3424b8dca0af412587e992021e561ea86f8849702dc15e824b0d8b1b2c31dc6570af32e14374424b843a01542ee88710c020ea42e483d509da142427a84fd0a0e1d343a989eb0ea21d2432585590936092c19d8ba70b1e0e8422d8967016632521a5c02913ee0cec1ad815f06961b122b9c5c9034311ac36040558e02173402a82ab0af206843f4857307d115e61f782c300aa2eac37782c1057a0aac2bc83e90a6e18ec3ca870f0f4e1e9413283af14611e5615e82ab058215e41f485370fb618ee4db8411181e17345c7887108d213d42e486c111662d34341869907aa114a2bcc6d90daa20dc44688ab0b9213d427e85070fb61c743d3863b0f390f7609d86ea80ab0fbc2e68bab0f2a1b9438c805507ba06843f485ed0ae715cc2bc47e98d9e1b64459883707cb18142bb82f0834317342e4896d03410f7617783e5131e1fa202ac71910e2221c02a84fd0a0e24f439387590efe1ddc081800312360f7238cc2af03e227b4588405590e2221c2e685c90d821b0c4598853165a1814588855b00aa1c9c3ac878102062cdc2068427086e17ac1b3852d0bca1c6202ac5cd0b921b04459860512da09ac02a496d8b921b2c41b8b3f104d221e2e682b1110e1b3c36c86d5116620dc455860505e225362bb85c88f2b2eac43882bd05820b0c3ca83d5129a13d427e896d0f261c343c387290ee2287c3c7496d87d61f6c38e872b0f3a09940148b20929b21c42e486c310a62c444a68acb133614dc56a85c90d86214c4cd85370d82212c4b687da95970bbc56583e512521fa2565c171043a1c241328a610e4e1d640818ce30c9a2b2a530cb1d14c11c2638589290e112b563b987a504ba050c11c494d8e1a1dc4135894c8f2b2eac16182c1057a173444383d50d9e1b5445988ab0b9213d427e87950f4e24e45cf87a08f2b0fac1ea87db0f2a1e4c38687710f1e1e2c4fb889f042e09ac03a8cc702b6001a3edc3d5075208744f5871d04ca240412881610fb51c761f5871d15162b5438945738cf219f445988ab0c0a15cc2e44bad80f6227a5d5cba10dd12e162848b84974307cc550850916712b2e5658b36970b07cc0bc4b81883614fc2f549f98b8e27e2427c5e7000e251c4274a098a96282449d4b7d8896130254dca9b095d0f761ee800696b7005c02d4b43828e29b259fc57505e12cde0018cd287bb029c0658427086e0f72599c01f01350bd6160829905e92c86081809a963f170c590494d962225343ad4b1d916e29ea58cc1f117d92c5e267889c85072a1c14180ca9627276445b88a096230abc64848878562221a586c4110bdd02b6056804a960314f42b08bb8959b1d5400385dd022e0a2a562ca11000d28c62e28a3094f7203c66d873e94c3085411848718c020bbc438407f874601fc1e6486b888221aa510c21513c709741194929842a09745fd487187de21c233ac6750d21238e2168a2090e300dc37242e989360ebc174486b8a9217f2409c5dd0bf52026343831c8ff7151c0d381cc8f9b127426046db88821a3e2a785fc8c4b0aac380460d90e2150465e44ad89da13120b9c32502e6273223bc32502e6295a238c12514d900de01b870288d7158442588b310d51146097815b032100de01b86fa8483086c11a411390e2217c4944065873a2fca01bc6f300ca291c01b40559a022eda01bc05510b600dc12088c50dde0b0c22883db10121f745668471022617244cd87d909da14b45ad445185560f6c3ee424194f61bb20e0c3f10f8d044e2e687cd08e217244cd89b7095a11dc23586da811b1a3c1cf81c080ab238c42d806504d6340402a80370226189430682c3011a00a404d80e905e619e442388b304822014228408d91c6216c032880900ab09ac1cd8971077610a43fd881313c624642cc8219141a0f34003808d02822fc402a818d067e13640cb491984d61a3a409c0d908c9070611a814303811fee135809b012a007448c8075114918363fd826b07361834014809717e201d4453868e8c4b18941358239046604ec2d2821714c22c5a312c8130e4e1cbc15685dd0eb21894214843b06ce) (ReplayFast.packedGroup 6 0x4ee09d827487f314540a188fe811f023c1fc446d842616ea1fccce7115d0bae09482ea87cb125c26643ab81d6019c59e437f873e326a1a5ccdb0ed90bae0f68be085b70b0c42c42d98a2a23fa14bc5dd0bf90a0e19883c0848f00a400e8c9a80430fbc010423d84ba28c20e4c21713c5046e09d8a6c80c7018c23640558b560152010c5ab048e08f401083f9075621c412380550dce10e408d86e502060724175829705b20a0c10782db0baa0a541a586e30ce22b8a16dc2db0eb90d2e2ea829507c90b6612382d905d50a5e520826b043629ec11c41c987f21ba208dc1b703e20bc414b84df0e1e291c3a24021848e0d2c56086e50c0221c402a824700420fe41778499020610e425884fd03920dfc2ee871b0235072621c81030bba0bbc47d81c9127a1dfc38d8cfc89630d2c12382d8839310e408185e90e82085c0e48a8f01a208dc0078acc89330d2c1d583f9134a1b0442387230dca24f44568726869718044388055048e00841d583f905de1ca4386834b0e86040c21c86cb013e20dc47d837f0eb50fe612384b105d50dfe4c3800312910bae01086ee8393177410b85fd01a208dc065800f0392028c175837e8757091c1d5849909ba15cc56083f88ae70a6415685730e5d0fe626e83ab048e015417881f10aee1d143ae857305b60fe43b945778932091c2ea864f0d8217242bb86050dc619ac40245738e1e1d144c7875c89bb126412384b18a120b6224cc3ab0042091c386834b0f0e1b0436585d5053222cc41b860505e207cc0f885770e861d6c1fc89948757091c1d5823d8cf219f442388ab047a0d2e2e4850900420d2a1d5c021048e0eac03582a905e2242424c86e30dc22234455883906971c341a5874289330aa40358021048e0fe42bb86050b1608ac4ab865a87f30aa40358021134e1b2c44688390ddd0eae37283ab055a0084123805517420fe427e849905061d0224cc93d0e7e15ac3a843f9934e1b0442386e9047a027a1d5c021048e0bc41d586e485070a0c3ac43ab80aa07c403f809f127a1d6414182d98d4e269a04fc93d0ee101fe0f986e88043091c372807f00420b6433c867b0cfa2b244598819115612c404f8295110d027e45588870b9217541088b5314ce0eac27e86070c0a09f42c8855f07f2027c32484988963221c1ea86690baa2d4c1f58607089e1a5216cc02105d216a416c43978a2225b216dc4ed09ea13f43d3896d0f490b6612382e911f61b9416c826500aa0bbc17881eb05b613b427a850715062a9c09f893b032e126c3eb42db848e21c403f802105d20bcc07480550b921b0456486e708721bc42ea821115c50a0e27684f509fa27b2010c6e505b2099403f805510e20ea42ee80210cfa22ac4d289a702061fa427a89eb19622aac025402190e2015412386e500fe0b642ee860105d223ec14180210ae61bac40f839708721fa416d439785de12c439c402184ca13d427e850700421da43b0876b0052313c47442db950e012a141c05500fe091c17488fb10e21b9416c826505de0bc417987fb01d21724360884b072e0b6c21c86eb05061bfa16dc5dd043a099439289010e7234e440f82db009617140b08c8d142609521cbc2470ae50ba637286690dd90b6612382d905d219e433e88b31156221c1ea89a70baa2d4c1f584ed0a12181c30287530e921d34227855b163d0ba616c824705d216a448486e885d30b64372824705d20bc433483970a12246a174c6691a3d0b6603f86e500aa21c410e85dd1236142427a84fd0a0e1fdc39187530ea21d2416d82d9020610e42e2849b00962d1443585a7071e0d9c201848680ff1b94123807f129a0ba433c867b0cfa22cc40c88ab134e0f5444384f509fa141c2ea8607089e137448b86958ef61e043bb807b132d137626e86ff0f7e1f640b084c285d31b944a6826500aa01fc4c2824710e20bbc17881eb03e21a5427684f50a0e2a0c553813f1412065c17487d780522b8234ac9a70d96223434a806b0fad1a564d386c1116607c434a89290dd91a563ae875916a61a543b5494d8dca01fc4c28247129a0bc433c867d116622ac2e483d5110e0fac28484f509fa1d342ea87490ea62eb43a8494d83e625ac3a2865b1032175445986c3129a18124c2c6690e5d25ae0f981f10e8a25ac48b8d1e92d7097c530403386c200ca174c5c505d1219e2e28866929f14dc67d47218b8a1c82279c5b909e51fce2e087f2913f144c4eb4883842e2e62397c2ef0e5d054609b81508e3b171c38e4033808a00ca174c51105d1219e1308a38866f16dc19b446b8b6611aa306c2b50c190236135808c90cb171455c43ff87360ffa390c5110e4113ce27988669007171451f47e9843a2612397c0b70e5d1f6e2ee828c8e6f0ac45a3471d84c6253a384c51118410cd624f8a0e84130064432420780322a820d0c3431a3104761bc8334814b077408e40218bba029421c8020814b177440f821d10061cdc21a84250a960d9c0d3849d052211342958063014a15c203fc1a100fe0aa4156820702e21c244b584f504121e02103c7e90a1225ac3a0407f834213b4123805510e20bbc03f871d04ca13d427e889f00d6081c3fd82f10cf61f6c40c82db05b208bc0258883024a008c50f8c688ff7141c27a84ed0bba07ac5538a8316b204fc21a84250ff60d9a541c26509da1fe454189f4954f)) (q (ReplayFast.packedGroup 6 0x2eb628a8a069557042c5554bab80ba0252293c5130a4d2e9e0858b0c90cf144c0148866921f0c94487875f06812a061368a8091b7006446d4ba18936169a5cfc26916f5275e19d89d6955f0a6449649f390861fc24a8ca6513e5095e13681591422095c1678a6512a221d40268053155d2e6e25185c5043e169a22fc45f067e2f1a14fc211053e08a25ccc5dd113124f636586c3111a23e449e4b95921a0a320ddc1ef17fd06e60dd81b90af90c06136830113b601dc127466b8ac200643358447888e236a571c2a710dd2b6e0b28ae315b609425c7c15f00952e2e15b8c62970b0c3c0eb80d513a52e0e62a800696970804557444d800a068c001844c841706dc1054b478b8a096259fc39b0b86169a41cc12d180d13960eb8168850f1cfc2de428182b61392019c37106f600e405180c3147a2ba40e98281033e0a1c1428033009516463c385910e511f860f7857c8993019c15b8838839313240e4473f89921cfa37fc7e10dfd2536264894c8ebb1d7437f408f811e1bfa58fcb1f0dfd2cf665486fe946328c437f4b3799721bfa1cbc3970dfd05ce0b986fe88a3114437f435f86be1bfa3a7c4c90e9d23a647486fe92f325e437f4b2198661bfa2cac5950dfd05560aa86fe9007200c37f4af189922bc2454c8a90dfd0ebe1d786fe917722ec37f4abd957a1bfa3d5c4c90f55292652486fe9283250437f486590ca1bfa384c7090dfd227e44f86fe90cf219c37f47218e421bfa0fec1fd0dfd27c64f886fe9447288c37f4b1b8992335a58ccd390dfd149e29386fe8ab3156437f4b1597c61bfa2c7c58f0dfd259e4b386fe962330dc37f4b0d97961bfa583cb4b0dfd2b965c586fe95c72e6c37f4ae1962a1bfa336c66d0dfd26e64dc86fe939b273437f49f793ee1bfa495c92b0dfd059e0b386fe82bf057c37f44d989b21bfa0adc15b0dfd05960b286fe86770cec37f45698ad21bfa2b1c5630dfd15962b286fe8947128c37f416182c21bfa2dec5bd0dfd170e2e186fe8a23144437f45138a261bfa2e2c5c50dfd143e28786fe82d713240b5456d899215b2275c4eb0dfd139627286fe89c7138c37f44e789ce1bfa270c4e10dfd1fe626487f88ae313242b844db89b61bfa250c4a10dfd126e24d86fe868313241a0416d899205b219fc4c9067d146626485188ce70c4418781fb04e50aee33982ba95ab030c1444a7182921274538457f89fa15fa566c20f12852b2e2e98826928700644a149c9840e206c4e44ac184da26541878ab984022432553c889000d2a7636586c3111a23e443746df8ba61b7a547c02900f623ac485887482f3098c18581eb02f1207e2ee8af7103e21d2437c86f025a14e454e4a0983e62822541c02904da065a530c315061e07fc4864a4b84220a841144a4184da265251fc01d1915103e2e8840f0bd528e63458366946b14f458d48c98baa232236fc2a30dbd1b3610b86cc945f085c517494b883a252a50fc5bf0c311cf62d8882683ab06f40ea81b08393085433485dd190e0a2c0e4873d0da5287618a8c8f061d285e48588750121284e2a08826941f0abc2a08c34941303b415482f89403112c5c1487190a623e4094887093db0864098c131046d27ae41185f28ceb19d415d49e98896131a4e4c50900320ad4093853d13be162c41347e18936285a22fc02904ca1f8201bc01907420f244e4845f006d278e2028a3486f300441bc833893af0e8c03a83ce932f10644b54995862a0c34085890c90b3326c1de800110b1264e1088019052a250a303c0ab019e2c1c303498f8ed208a24c3c5df177523de16c8515138a23da47dc0190b5e1dea41ec3250032260c26384ed024a23ea3abccab107a24ea2c6c06506cd11ce23987570b1a2872335c5d51729044e15a8112848719ac1214209857a08224c2c4710f352166006885892db0e6c352496b8a7a0ae42f946938b9e14cc2f546878d0e1a4a4a6c5e305161cfc30c429b85820a6c2ba49498bca169a49ec2290b1a292a2bac5cd0b561b0436586c3116620dc429860505e215d44cd43e58aba0f9249dc211025a0a741144935834e1afc0e7491781da0ab417c490989fa3422481ccab14d21a7a47fc53711fd240600c84dc91ff006427e8757104d23ee68d85c891c70d841b2855491b323642fd48af8a021a8c4558a010b9122b642588470ac213dc43e4887963a2daa438c54113d12166662809690ab0f8c3d048499326209a3fdc70707c61d323fbc91111f21b0c46e47e987e61c3a3f2c1150232094227cc10d10ea00da268c5af09f213423ebc21504b609423e6c5450f991ece15f8a7710aa047a3d3c37b0aad1e660f88b19196a15f2179c2f310920822236c46d0ef51e0607586e68edb0174003476b85621b9a3b4c20f04221e1a3b0c0d705cd1d7649a8549128104ee11b813b04651d6e43583668eb31ad458c4753857e1e5a39fc52903c215b239dcd0715ca17e239cc73b086e1f92393c45f11c51c9629e8bbe8e4714f4034423d842a08f437f46e38bc61c0a353c14d046d106e20d87988ce31744586464f85361bc2324c5e51981181e06780cb007a00d43d944df8562137a2ddc3eb0eed1646001875a8aef0f541f587be849716ac27e824a89bf0aa43c1423f80d608fa26ec4fd0b91133602a86f68963008437b44998256240a24bc3eb0f8d09d610a825f0c95) (ReplayFast.packedGroup 6 0x279c25a472b856e106432f472994c20c34088890c8e0b1734223c447165918ae31585fa8797109421a836686b701ec4fb833b0796059c1ad4699821e2352342c20f02560adc54b82288ca709a4499809b133a294a319c40508c9175e1ce84230ff916d610a85c50b4d166e5a2875a8b2729d43a244418b860e6c5f1431d8c660c72204c5fb197e20d2176c8c30ee10a3e217842306cd095633e88ab0cf623e45bb84b2836b14f413d4187830e1bcc51b8187036a049420485dd051e110417684fb04aa0524010879f0ec607b4329869684ab28dc0c3828f0bba10240da82550883110401087788883050c010874a85db17642ed836705da06d40a48b2b160e102451b85dd00421e7c3de876307ea1a5c37286790cd229d43c642ed965617642ed8367160e102414ec5bb0ef10a3e51b81b5081217741138255024a0a3c160829513420084415874b0cfa04fc64182f0851f00843cf425582e2286a0c3c5db0bb20d9c2048b2b053a2dfc1478a370b3616cc0c385dd04aa1da427d82cf92d2172212ac59b030e05c40da85930b3e095403d828f16560a7451b859b0b66061c0da81250bb617742c9859f09f61724365888d07b61e84501829f0eca0bb4399425584c6095466e82cf02d50a3e14786ec85db1104657803d05d9166e2ed85d906ce2cac583829d081216d4552436f87aa1dea0b5c11502d5061e0c3895a829f0004002814e86432cdc0b08a2b0679061e147836f036a0514099800716560a742048a370bba166c2eb8187097e0c8455241878a2214540c0818713961ef451586848baf2cac2dac3e705390dbe595829d08120d5a171c5070e910a763148bda851f0a741f5829d05c60a3a197cc5506130fbc38342e3836a28dc2ee8139029a2e0c1f7870f0e26143c5d28b610e190a761478409146e17743cf829d0f7a143c5d28b610f190a760da8409029a04e40038c550d310a3e0da8139165610242cd84bf01de31545bd41b590da1bb417184090bae17642ee859b051e256c2a48841098e130419083750bfe06d4197829d0dd506d62c9859b03a607440fd8a3d06120c1440081b50a322dec275833d00f20252147c5db0bb20d9c2cd8549098213b4263832108121774147894304220cbe199879e851f166c2a484c706ea210417184090bb617742c9859f051e08443b48705195e0bb606780d114160c0a147c59b0a92130427684c706ea0dbc190884105c6102451b85ab0bae176c2ee82ed0dfe0cfc1978caf019e034414780f50c52282c2e4846512160f2c3608a9907b10cbe38285b5151e1ca419b832e8e53164c2cf89508b6b319c4d2881b0b690cbe394806b0f190bb6554859b0a92130427684c7065e0dd419082e3081228dc2d585d70bba172c2ce859f0bfe18a428c85c90d821b2c42388b3111a2d4c1768b7b161a2e32382c79f00d61caa176c04705da13e41478c670b6b1cc4592870485db2dec176826317190bb618582bd05da16d4512874d0f42280c3b24a2593f213645124b5386120c145bd8b5300a3014404d4b53805a026a554c59b0a921304263832f06ea0c8442082e30812175c2ec85dd0b2617fc0e981d103f628f40ff8309060a20040da8519005a2dec275833d00f20242171c4090bb617642cd82e306ce1ebc2a484c706422aa2171c2e3081221b451b85dd143700843bc879f0e962de4421893085c710242ed85d916a60d9c2a48a1b05c52d4e2048a370b56176c2ec85dd00420d9c3cf85490dfe111c5a949cb8ef21e7c335878c91c30fb4372486d92b6166c2a484c706ea238234cc3f50e2910262ec88351395101e20384090b4d1a0e1008c7510da065a1f2c69907ca1a0a5fdc38f022212325fbc14304810d6e22d804b0f920e3c1ad4bf3821e02524c1c50f0936260a5f1c33b0791015e244805709092f6e21a85fe94e705045394bd980ca0eec232843097a326a45e7c4310bf52d2e087848e882714dc2094a138b9a284a44bc2ef112d0c1e2e98306942b09b450a488784b6221a555c26d15552a3e0858b4a919316dc4644a1d84c62a3a37dc261143913e602384f88c5710c4616446988d218aa224c469089111162348444888711a4221462f88d218ba318c4690c610e562348394872311a41c8446588d21192231c46908c5123624686fa890f121c37d448989121bea242c4850df5123e24786fa821b043437d411182221bea07bc0f70df503ee07d86fa81fb03f437d445588aa1bea213c4270df5109621286fa8907120c37d442388461bea087c10f0df511fe23f86fa871f0e3c37d447d88fa1bea23cc4790df5116e22d86fa88bb117437d445788ae1bea22cc4590df511ee23d86fa885f10bc37d4437886e1bea21ac4350df510ce21986fa8207040c37d4107820e1bea21cc4390df510c621886fa8c47188c37d46278c4e1bea084c1090df518a631486fa9797012402286b68aff07cc2bf4bc98a86260a5e2c549160d2eee2e1833b09cd266609f86fe92cf0ad44cc48bb8a8e22ea4a0c4e112ce147c4a046098c120eea41ec49d10792ee61f986e4976f14dc280812b08e52ebe1348b548d7f1afc0e541bd837a1afa50ac87502ba28544854887836e221a404c5c519651a1e2e68826870f099c119436b86d60c743438386882713f42e488270d86162447c8853095e17cc20f8413083a2022479c26711e5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6449e85c88b37235c2cd86f48c571e2c08c87488b371bdc21f80b70dd625243f989a90c561f9c44c859b0f6a26242ae89ed10921d1a4c4c4fd0a5a1dd409683c1062e12dc47c86c3134d166e4d4843f0bae166a4aac59d0bb2176c63283be92a704cc26749498dee10fc497c96f0f811df63be831091af235c37b49058bb232da481c15f0319239e32b81ba91af0fc437986290c9616742ec85db06ce10fc50285fe917b27fc560446b89ea11aa45ac5c3079228342d0859d09d6029414548b182be2a02426c459096a2fec4a94845873609a445a885090072b5c4b747f38c522f423f6c40501be118a342c5b10d091e8e26e853709fa1b0c41388f9182d1df62ad8b9086f309ac0148378849b10e412645298a5213aa3b3c6290bfd1d8e2b186208c67037c319468d877e281447382368b9f127c11185a688a7173c2e8868c87cb0f9422946d3830e2e82368cb8506190b460b0851305a1192e3148bce81b7021406d8049144d15762188c0c89f3144c51244cf893e267222fc4a112910f362e7855d0f6d039603d8bc70b8e0e6c19f8bf5079a227432589f909f2078c07287c8880f24c438143798a2a065a1b0c6d30d790d564aa86de85a309841688a6513b62a321a7c4070815093631185fa82d7286c21880ef0781026612681e300961f2404c404f84be085402740d780ee012412f821501ae05ac11840d781ae01dc12f809482d7093c129816b0b890ce6092877c86031694169cbf1000d095e2588702832b21142e4418984ca1be40ca89f902c2117c42d8188832b1be403d8265162d06260c486f90b8e01ec1328195113a27e40ae816104ae241402586fb01ca0cfc4484257804602660868098832b1be403d8265099d062637c85c700f6099432585a503120f3404a845b021a1d9a0c4c6f900f629240c484930b5a22f20c4c6130df201ec524845f04ca192c2d1889d13b220fa0c0c9d9000d02e6365888d106e1b04564892f030202e453341818baa0b045b44119830200a450a807b0602065408c81330312095c2cb893303aa0f541f588d683ab2af43de41958602060450a80730016001a0c0c18107ce0d3a0c2c2d30e0506060c086d110ea099450b807713b60654126830a8303200c180826509da061454b8a1d0a2a0d044818339189e06041aa838306f20d843b1800706020494401812f0fe60af4163884d03aa1e8c29c8afe83ab22c43f681d50f49213634f88b307b629823f9c10b04ca0c2a3b1ca65072a001c1b88a6314210de64018a1d06820d541328c4f021e0e3c532898908fe298c562436184ca0b4c2e08ac4830309946278515060206040c284ed062e03bc08b834f143a200c180812506c2042c43a8a6503d2156c3d185ad09262134488436184ca29121a7c26514ed0ce6132880306022a5c50e851512061f2c1ed810f0df61d8c03b889d069e0de419c8a8f06c20dd43f98467090d1d8e132880306022a5c50e851512060d0408786fb00e60d544078007071e046409787f30ec61f52481c3410026240c3e583db021e2912481c32714ee2aac1aa837107291d8e3e7877912061d8a54bc6f5152e285c03d8abd87be1f2a54bc803067e2f1c54b86f495530f7c3bd4a9787be1be253bc10f0135285e1328a16942b0c04132817f0046299412746fb80520262180c3010df627fc50a498984ca0c4c62389da91af0994014802313121efa180c30102ba21d41328aab11ad0c061328301142a06340118a65061529863ef8b2f0f41219e1fd8462900709940b0880310ce063400e8023113a2c32433c80304ca219c0118189157a2c32433c8670216099404d486784ca2c3453285a50442087c52480ef013601ec433810f077a0f4a029c3c118f20114029809b012622244b78263011120861cd85bf104128fe08680fb009528ae086838f091909262f18bd712f60b7c17080ff04912896251815b1775287e38582a10e3d286e2188888943310c43148b050bf515d616185749427340438749ff83f221d24fbc49b0a222714140800693cf234c38882670e0d27660a28bac93a7126c26049cb84d22c4a43ec2610c521bec43e89a181fa276c18648d98a822682404c26102c22022041c21b01051f9e3f388d8815b08940568b94934b0adc62549a1825a11ca437c4fd10dd267628a89149313171c5328ae7131123ae2a085f289f323ac03d84f9120926061358bf691d310c42fb47218e4201cc4744969889e0e0c2424107820e012a4b1c2691169130e24d851102861314006826b147e130c04d8c4503ae274a328c15b000d05d6157812903da21c4328817492b716ac50948f5854620a245cc48906e212322f2c4350bed07564c088b9165d034e1338217061a0c3c4ed896301a6179414489d911ea07524a8ca1f08c5233e166883a918716c40bd487d94ca044437d417b89fa05ec2e4486d8546174c39e484989fa21064d3817b8d96195c0bd483b84ce0c3418780fd13b505ee09481ef02f520960a48ae4904311641e448018676146a2a8c36106ca15423b2c6c1108e212c43e42878bc6186c14582870c391d6e07e81110095160e29b894f0daa17ac2c1858909ba208450c462b8c4618aa399c5b110923262261c49b0286144426189fe8e6304241884177841e006446781768cc3209453b44b58b7e116430d4245848a1984415883b0daa) (ReplayFast.packedGroup 6 0x1aaa475c2af11d510861ce8ae886db0db4210492b8c4623a2338c39b1255106e4f9892c827f07ec09f40f1855e07c4338841b181e0be41f380f089f313e44eb800696d30c1404a49f9803a026a43fc10f1525035e2d8887e8133085412f818901ae09d404c89f896b30af434e8b9106152d560f38a3e90e30abc4384b5391f2214c61d8c2b0bd52d0e234831096832a4c10e8ba6965f2c1c1de47bb942a1eea596c9d50b4628b2595c21b14592ca610786ee964f06243c74249815609240018785000d2c9637286ef0de61f7e08c86e8894b1f742e687de834b12940d2852a962f20444b98b169633229c1194b17800e2bdc3cd4b138d36077c1df4b09828e3142583c147026a1842574c59d15ee113430841df9022077c11b49e98a8e0d9a0efc1470c2107660ef81d903951bae2ec8ae88d431a84375497393d21baa269c9730dd50fee26986ea805b00b43754137826e1baa09fc13f0dd507761fd86ea836f06dc0ee40db836e036a57fccdb0dd5238e0db88e28b3706dc2cd440988121baa08dc11b0dd5092612486ea8d1f1a3c37547298e521baa4eac9d50dd522ee45d86ea95f32ebc3754af796861baa226c44d0dd52bbe68886ea8d7f1afc375496192c21baa443c8870dd506f60de86ea829f06dc0a7499993321baa384c7090dd518e631c86ea88a311443754aed96321baa574ccbf0dd5207e40f86ea8ce719cc37546b98d721baa3d3c1b70f4d00ce01986ea926b24d437546078c0e1baa573cd0f0dd5120624086ea827704ec37541f583ea1baa3e6c7cd0dd5192632486ea95af2df43754397872e1baa441c8830dd51b6e36d86ea952b2a54375492992521baa2c3c1b70b0d1e163c286ea94df29bc37547918f221baa0a8c1510dd50e2e0db838a95932ba4375400380061baa28bc5170dd515ae2b586ea945b28b43754ac7964e1baa225c44b0dd52b1668a86ea905b20b43754335866a1baa101c1b7040502be0db80ae958306dc6424abd836e2f524e8c9d10dd52aee0db8b6c95732bb43754a9995f21baa51eca3d0dd52a5e57786ea86fb0df43754a9395ee1baa050c0a10dd52a3654986ea876b06dc1da464d8c9a1baa543ca870dd5234646886ea902320443754035806a1baa0e2c1c50dd506760ce86ea837f06fc37541f783ee1baa021c1b70085069e0d386ea834b06943754557836e155a0e3c1c70dd5151e2a386ea8a8b151437541c383861baa2aac1b70aa900e601c86ea8347068c37541fb83f61baa0a9c1b702a501060db8040840b06dc10241b1836e06c20d7c1b7035d06ce0db81b283a3074437541cf839e1baa01ec03d0dd515362a686ea8a9f153c37541cd839a1baa0e9c1d30dd504f609e86ea825f04bc3754135826a1baa0a3c1470dd5052e0a586ea83ff07fc3754823973a208c64c4a418bba0a2a3a7c2c70e9d265613589951572034a4f5c393091926be4f585c88903129424048e5807633da44bc8970dd522f6246848906e20e4a0d4c8e50dd5055e25281570352048a07cc26d009203e44ba419f833e1baa323c8bd148101b6323806c8397072c375497d8676170c28984f913ae26bc00340e583121d2c3a68749073601ec5908bf501ca22744be4a818f1206243a34a538ac21d92500cb0f011201145ca46098c121baa460c7dd11821f62109c4fb0b62084c2e446a1902205ac11b421384261a824f4c26916aa20445c14973947a0c42488cbb50dd51f563ee87d90f6225cc0c386290bf11826219860889a7134c4b1877889a70c942eb89e8805b00b400688ed13a904de22584c713aa04dc492447188e22442242c4fb0909090e27d85b109a6083c12147cb841e2e323ddca010dd51aae13488a114a5152e3ee87c716761f4a279c52d0a962a042be44d38d56134a242c4f3109612121a2c3ef07ea1f2c3d887bb0f5a0d143d747cb946e0fbc5e787cb0faa21341f6476589f616c43b285c8950708646774a8183de1baa538c1ef17d9299e0f88a6389fa247a530ca650619115622a8488875f0b441d74a07920a0f2a0a4c1490dd505360a6850f140d1d664578758949329c43754a2796b21baa4fec5ab0586111a267c39b073e184419e89fd099d28963178b28944710c42fe413f8a2a04fc5414a1d821e0e6c32948018942170c28f84eb1002138a50bc42f06cd277e10782b50cbe10342444739884e1ce2395c20f0e55259e29e896713bd209641286ea942b04dc3754a13936626341ce8ac6942314f415a8cbd10b9254631385e108ae25422dcc5b9153128360f78b0091cb061c47249ff827e1baa39cc367086a1ce24dfc53d0af90ebe1d78a308bc71dfc2818776890b1b0464c434588622fe42df84590c46222c1a284848733178c1cc499d937e1baa190cb410dd5058619081611445250624d894093130e0c69e49698bc60b3430c46e1912623a22a8c5cd0daa1ad437085eb0af6180c206896887f7178c221855107f62c240e986890c41232e28082df0c32156c2b488cb09e525465fd8aba83bb0ed40d781dd09c5215e24985ad0a06215a4a4c2c30e0524f63a1870d013e1e1a176c70d05da09ac3b842ed85da1d0a46bca130e1521264a8861c820f03dc08345298106229228cc0951986025a260c2150b42165c1cd839f073a228426084c713620c941988007067a14640b2852915651f9e27e8539025a)) (q (ReplayFast.packedGroup 6 0x31c38181dd0016052c142801b04fe1034106852d038e147c0f4816d01e610cc258818b09a611ec0498b0f116a0cec0d041dd803216dc3b841a18342074624b87d2834317342f589570d9d062e2cc81f50f6903ce5a180f2818f0d8c02382850802167c2cc85a30ace2c1c25581dd0a56219c2fa875f088501a601c801501a203242008285042e154c00d821d0b4a16642d181d103961afc296837b03d60d9c46885450a3e062c02381d7034201a40fa80c70c6212aa063c44317e21c0c37981e30a36031c16184e30c861d520fac40d0866077438184b10e8e1ee4280827a83bb011c583847b095506860238217081a16643ba816f0f0609ec3818b07095619b423d418b8072005406482850d7e154c00d8217043a04f60258103802e03ce137809a818f0aac206844317e217cc36c86d7111a1a740d0860880d300e400a80c9050a0744068840106f60d9c2a288d10a3e154c00d821d0d7e072c0f5852d04fe10342d2859f0b321ed43c987eb0ea212941a485f30e061b5c25486210d3a11ec0ee8bf10f86142c551401b92c204f40e540158ede01a40fa801b0202087410b80150dda062c08185a5018e1e243dc87b501e633643d740f3825a105450840c7842e040400a86ed00360e2c08180e9041a07c4063899f025a1c8c3f540c783e21694106899f025a1f3c5f883f10f85006e080801500d200740c580ff0206168c4ec8145018e0d9c3798557098e0cc431886f700aa1c0c4bd801b07a5031e01d8322802b062c08183d903fa062c406859f0bfa0f6403480e9042e0834063886b0029031e0c5880d00d2040c08085a306ce02ac0678011137a031c4ec8a250e4e0f4a063c59f031620342fe855507b100560f8801d0aaa00ec1bb8015024a10b43764069831601a41ec80c701d2083407981d9159e07c4216c2a7133d0f662cf8a9505f31b6c1b341d9842e1bb2079c0c700d2085c0c580e90b3e168c4358a6f06ce10b405580cf03e2003c00884c509da1bb400c82a7123d031e08086f280d3040437980f30206085c0c5876f01d201a43818055018e07642c386ed099a0fc419883290f79076601c819f02961e140e880ab07b1031e07480b7081a031c4ae82f9033e052c0ec8ad485f3161c0f8872480d3040c07f81010ede167c2cc897b00d22b540f082498c621862034c0f30206085c0c5876f01d20834124858703e21bb417c867b10321334198806910e614f43aa44cd83e20be433d8819041a168c34d80690a5a2702124c039033e052c12481d107b315341b340f381fe1dbc0748217041a13344bd85b9033e2b54124810102061dbc07980ff099a25ec106821701d216e40c583670076067c2cf863107b22124396c1db039d19b610b821d0b3e16643a087711a3e1e0c3bf86310a6e232a2dcc58703e20be433d88190dda2b3c11444cd831616943818cd90961080e00c8b6e8317062c101876f0356167c2d187ab0a561664266815f1152082c0fac03903e901a60f882f90cf62064439875500d21d2a266c2170202062c3b781ab0b3e168c3d5852b01fe040c07485a50b3218c41ec854509561c0c2d586f30b0e07c402a891f0a12290c3a544ab92f6261a1ecc52d041600e410e821703c618c42d886f307b205bc68f877f0956247a1ecc6f307b21294255c5b1042e167c2cc84e903e6232c4a48862894b1ed415587ea87b316c41ec87b50ea207cc284891e87b316c41ec87550e8e1fc427e87a30e661b0c48f84ab11f207ac56243d98a0a04ac4f041e38ee21e5c5858793176e1d0a0c5c2030ede06ac2cf85a30f5614ac1b280ff020603cc0748217043a16642a185470316078c4bd839915aa118c4b786ef03fa20fc2d887f114ce1b2c153865716ea1d020fec3e70b35078e2a1876f0356040c08087030c5e204c6978ad50962078c1ed88010f61062e3b781ab0b461eac10180ff0202166400e815f03fa13ac2718971031609e655a8702831725ec1cc866d078e062c04b42038ede06ac2cf85a30f5614ac29680ff0202088c10e820d011609e41ec870312f613342a18547040605c42dc84a5127916e64bf85b90d8113363b780ff07b21c0c4bd81030b32261c080863083eb04f40fa420382da080c0f443d98ede06ac2cf85a30f5614ac0818101042e0f6441c84cd0e5920e62a1854709621ed4164877487b30d9407981030c021194080821d0b4a16645f8833f11160f643178d2e894b20e43c943d98c020f641ed87b1094a27f23d5c76f0356040410e81e70aca159c56a87ab0e062f7c10e820d165e2de63c480210f192cbe579897e960f159c1cc41a183422a8a56cc0730a311eee19285d70f752ad625886f29567040c3734a2795b20252083c1fb062902060408107156918263a48beb0f15041e21980030c120eec30880390d720f04083801303b1248e0c38a2690cb0a9c432489f8652227a47bc325124623da27cc5c309f12196159859b0dcd133e59b8511093621944e284ce94db10cc37349c3947e026c04a80231385067610885d312cd058e0b1819d1565042608486e6896729b40928b07165e0eec18b840d180a12ca5bbc6f102560a7a5b6c2ef04da234c3a04829854a2472366c2a510510a1e31382170d9a0b34143819f08ba1d6c269401b8b7e006a574c62911d12ade4ea800693e7143c271492d84322ada355c3251246) (ReplayFast.packedGroup 6 0x87400a8033062207ac2cf8599003e186c3818009042e006c37480b700221ce42444011840614f455085090d9206d434e840d13121602004c0150036007c04480690e06085c38080090a5a0044599829d0b9a087410b81dd0036005415a899b0db2223415a820d104e08a4276809b003a031c5674011801214b400a801b003e022403487030e021734018821d042e077410681d9056a266c41386d9111a21cc11481250c5a13b42d1826d0416131428383290e9100263808017002a006c00f808900d21c0c10b859f041a168c2958285019603242068009001e004404d84c700b21dd45b6877f0252160a02cc11303321f3a018c017043a085c00a801b003e0224034870303ba0d941b1859f0b461bcc019830f062209b40f5803108860344065800f00220a14295852d0416131427685c90d921a7402c868707ce0ad43bc405989da1e5c3aa8a530b02143c1c287c68063087411180150036007c04480690e061bcc0198311061e09b4272801706c6167c2cc85a300621e5c3aa848d00b2016c0d5852b0726082c52989f28063087410b801b003e022400a80690e061bcc019830f04da00c43bc878d0e96049c4ef4031802a006c00f808900d21c0c3798033061e005c018805b802a00cc187826d0622007c00d848d00b20812018c59f0b4606ac295852d091210340cc827b0a122db200bc0890de6005c00d8015003e0d941b18033061e0c4413681db040a338402c84430919005e111801b076a00540448217043a1bcc00b80330d6e04f40c58770802f0d941b1801700623384221847f01360c1402d418b8ab615940ed876516da0c2a09ec21d0dde1c0410680150036007c04480690de6147c38185a302260ad409e840d033206d432f87cf09da220209ec51f0446006c1da855b002a168c67080d10d6e003c008856503b6131c121830b04da1d42079c7650dd101a6111859f0b3201a430d8621076a159c379836506c6189c35b844319c1022604481a1084e10dc1b3821d042e006c0c586ed0b4a007c00a859f0b32083409e870300d21d8c00c80f28343087410b801b03161bb42d280890206007c00a85990b463354068803b001e004401883670342131c28f8399027a1c0a0d0c5a519aa034401d83670062085c376859f0b3212c438180690ec60e642ad80190ff2172453f87988317169404481030b3e093412b4089802a02240c5843f0d360044068418b84ae085c00a80890e36122c1b3801f043a167c2cc820d00d21d8c10180f389ea0b3a044c2ef003e00542cf8599011212c438180690c62186a044c2170036012637683f10341007e00d8015042e16942cf8599041a168c00f82ef00921bb4079806901122fc408181d70022070434d840d0315075e2d2808902062fc400a8049042e006c376820d01a210340eb818b87e2062c3e341a18b4a2fc40d087c683af169452141c18076003c00884c70c622f9c2ab4089843a006c02482170dda03cc00a82250dee1c044e483e708b2117404483d507d6024c3a680290f7d03ce024821d003e006c00a85a501e504f6177838b027a2fc408186ef05861c640e0413d83e201541778b790fa614f41a440f38e0603cc01087d30f1a0b0c38c40f3820618cc06480110779012600f80150b4a012438180f30196028c5ec84b081e71c0c21f84b08093005438d848b06ce167c2d1806901e6183c024813d01a203242fa82850a5504f600a803103ea012a024c01500d21c6c245836701e6183c2cf824d003e006c10e821703e2168c023804903560e54231852b0a5a17d42a180d1135a080c4fa85c90d961b0c364888d11f21a74551877715c61f0a00fc01b002a085c10e820d0b461bcc09e81e303d2007c068800f0022075c314881283af1c0c0ee81d70b9a14f41248741056a044c41384ad0ea109260ee89c915422bcc3b841d78e0607743cb875515e6101a00fc0150de600cc0f48703042e088c0f1821d027a006c2cc820d0b46103421c842708f607d4233801f078e1cc413c804b03b6075c275824912fe06d43608797115a1d5213cc70303ba011c0b482cf049313b427a835e806700cc486401f884e10dc1b38439081a087410b870303ba169400d80150b3e16642d18093079e2b7400f833f121a012c39881ab03b6075c0f5852b09c614b427687030b921b2c361865710a630943c18bff0ea907d607185530012024a0f4c1e30de60054112821d0b3201a422c845d0c4e0224398896903b62b7402541e387ce085c376801b0b360054379813d0e020fc40d081bd93921d2a0d0c5a5041a2fc45ef8a43081a062e30687c2827b09b44fc410388660eea079c59f095217e2063c5a300162baa034c97b006709fc651401b842e00e42a9801501920a1400d821d00d200cc1ec8547126a031c09e40698072154c063804b00d2002c00a80d101920a1410b801b043a16942198bf111ca026c1c8826f037a016a019c0390aa600540648285043a031c025806901a2085c13f80f3001600e4019810302db1dd41c087b8820706f4269847f00b500ce200844300661bca079c04b0072006c1778102818f00e400a80d101921004142827f0b3e166406383d906ce10dc4728ac90066076c1248278818f005401c80c9050a03cc2a380c681e7167c2d1872d0a55031e10e82170072154c00a80d10192088c112806901de))) (q (q (ReplayFast.packedGroup 6 0xb86170870285af0b5c38142d585aa1c0a172c2e50e0510562b48702859b0b3438142dd85ba1c0a203c5bd0e050fde2f0870287cb177c38143d98b7e1c0a1e9c5c10e050f3e10f8ada852b0bbc14a434587c60d12072c26301c90f3629883cc848b000c12243cb80022b62040c38b01010f1e27b8a0c875f150c4004161818e05821d5c5b3088d0e66284886c860f084418343958a0a12621c4c1870dc10e1e13289c281330f0c04c43858a0a1ba21c0c50114e10df650a8ad685db0bb43a1437b8b4a24da1adc50f06b50de615a88d885e7000c1794371800627821b2c5e714f9058e50a816286c709ac4fc435f84c20eba1a4c2230899053624d814c8663050c1bc432380062eda182c49d17910a1e2ec828683ab12740ea4059884a016217cc21708410aae2e189d685531dc41218788854f07c45c387f0852b1e3c56087a108361f62143c5430e690a162fd85f90a8e0f2a12dc5970775095e57e88f6818f062459b83c30679021e22b8702804300841f786f700060fcc1f1838d018e07c412b80870a7a096c20684330f022efa12dc6f716761be212bc4311319021e1f983ef0dee00841fa838d07c6031c0f885d7064a000c00c854b0fba10cc21786e706ce03ac490808680430084062c2430df9008612b86e707de1bdc04586fd018a073401085db06ce153c30a42578dfa03ac001801914c607c403384fd13261bc406283ef0dee022c2ee81cc818f000c2eb844b018e10cc21786e706ce019c41e40c5818a1c020e6c06515de073412b83670a9e1b9437383f31256096c3814257839a2bbc37382570e061b9412dc3ab0de1095e2a38bb912550736577807106ce151c14b8a2307121b9c07681a70a8e000c00c82ef0c5e22ec27a891f032a07ac15e81cd05122ae402280b280e310ec3474003854e0aa4373862500062dec21f85a90bba2e6430386db13d1000e15486e700060a9c3128021101a2a1a001c29500061bc2010c5d90a8e226437b885b087200842ff80098c461c0a001c62505521b9c1538009000618e42a3897b1732095a001c2a90dce18942ee82a7000602ac17c400385521b9c00486250bba0a9c00182ab0fb60a444a2897b033e1c0c02584b100e21f1435c800684a7096c10a87d70da2094a02cc62900b10a06314830e84ff0ddc2ab42798d82093642381cf8dde00643e541cd839e0df40e6800f007d09262d684fb03da247a121c4fd00320a9c54e85c884571b2c36c87370b91082e451891f0cf6214c62d40c587e60f8c155801907de240408186cb0b161bdc37c888d0189082622c870283fb167c52741df8b4a077a0fac3bb17be077a0f4c39d08460eea0f1cb0f0125034606886e6821b0094086809a83b314f415a8a4d1335032e06586e6815b33ac05641d7893e04e448a41d58a8a27520e0c0a50a5506d603a8518835718a45038812834301ac20e82b71a05062e20684330ed626da0b6c42b0dcd042e2e28119001a21d40858167161a168c2d284e71486146a006c2630fa2026c586800d14a104f61048a98824710bc4e7411382ce138a062c0c5045503ce0cf875b0ce500462d6822707c60fd41f9808b16c200443818627027a172c2e980f3059a085c467894d096a0a1c2cb888f0e9a05ec4d987d881e71e84089879c8023089c00885cd09ea16b41f183f507e6111c15e812302da294c3c7878b01e60e6c10d83bb046e11dc20681250b061e4a0b6c2bd0e861d343a482c507362fc43a283bb000e1034211842f036a2ae2091c267107622dc0918c9f0775048e2068483036a07ec18540f38f1e1e2c003839b17e1004637683e307e62d8410c85e912fe1b04361884b116623e4429812301e61b9c2198811070e2a0c4b7801081e7158415c813511e603cc377413d8dda0fbc1f986f7027a16fc410833f022625442ef8c6517f210bc40a413d89ea0f8c1f9808b027a1e844bf86c311f2214c36f816d0fb214dc6038493095e049418b8a5682db223c5848b2b0f76001a09ec08b111e0fcc31385ad07c60b3410b88cf0e9a0a1c4a68aa10a7a05ec2cb86c30fb2214c43d87fc824713d42d685cd189a2d344db853b07ee0f92089c6271099040e27e863e81ab0ca44ce40c78ffa1eec2d0839f156d0316033808994da25ba043c50f0b860cec570894080d317241f184fd0fb1016e2bb81d480b3176c2fd404981160f8c26a403382b6048a018c0d512de021a00fcb3d0502170c19e401d86de1bda00dc3d50e99005e0878ab08013089411180070012005c00d808903f9005e04480090872204c31486f2802b09b40fc830a8013006c00485a50206085c024401191821d32004c089003e005410b8009002e0044019816c8023088c00d859f0b32007c00e8621076a156c00a8009002e10340088217011208740b68bcb051202ac062836706e200c4182826d16b6012c2b4897f09ea1b0c36488530d3a00ec29e85f30fc20ad45b6403b8f2e1d943aa4031842e022400a801f0012005c2cc801d0b3e05b4111801b0c420ed418581db0fa21ada00ec015003e002400b8089042e05b401889f9003900c61368217003b1bb43818015003e002400b80890036083400e87d307ce02dc39c401d881a0ad40cc865f024e1d2a00bc5a519aa034401d83668023022400a86f300660c3c136801b042e087413780110ef206f43e9401187ce) (ReplayFast.packedGroup 6 0x7dc3ad457382222afa2b8c2010a95157647180b684b71abc12f83c101de096c3f2400180020d5425583bd18ca326a146c6e305c20a3212cc6e305be0962146c0a30519156601a804a87f71de41928afd0bae0fec50a844b13aa2492285c18507a6111a257c4331521122e21989da86ff082422643618b4a0fbc37b8159043608641b0800683a7074c0e5436b8ea61ea21b0cbf107190d1e2cf85fa8673101c21583e5038213aa18fc49b080e274c2ab842b07ca13842bb833c85ef111c189841504090bce00c8b7710362b0a160c34b0471097601c80d084b3067c145418187460602125c89f09f1078e4588874832b08740ae83611961036e01a8039121a20b40038225014e2e5205ccbcd01a2032c5ef849f0072122a01bc70101b600dc05c86ec82df168425240b98c2616ac258843113ea172437e8243018a02e42ee8114818b10c408a859d099100de06d84b1006e10c44d486ed018a04520b5c36b095d02e605c86f0822b0194573403781b600dc074c1590dc900de25880db006e1bf437682ef01d203b42d583db0f820454377839b0312156417b818c822b0b0c17940e98bba10fc08a403781b61bf425885ab05de03a40b585c911ba2b0c1ed816f0e9a038c19d85c3006d05ae25880e90de20b04365816b106e23145b3839b087e0eea0c6c8dd15860f6c590874c82d70b0436086cb017222cc446843f166220c44b7874c81d303a41ed818881d303a4497413192de1be2074c93902e2022c2d5843f0ae603b427e819481b71c0425880e901b610fc1c683c10dca04740988ab301a104c6258843f05de0eec2ce811588fe17ea06dc0db01d21c04098816b022a142c2d584b103ea10c407683f104ba1e7208ac5ab022a271a0b5c4b102d60ab40c6843104961f0c1ef81e2831b05ac12c867909620e341f886e50f3a1d24489818c82d716ac25882ef13ea05ac076847f11de097614c819482d712c40b5825d06ce01c42cf86a084bb17642a38a2282d712c421888f0826303a4098816a84b30ab43fa416b8962085c11b837f12660e6c40781478ae21d32098c0db01d21c0425885ab0262271c33e88ab15861f0c1f883df0862078a098c4b115ee03a417c8c9a81b703a438084b10b560af4161813101b609643a189390f26177410b8c8705162b0c3658837046e045c0b580ed0cc6051c03881a71471096633481c9871a1b920e1c3f50dc9036e16082bd0962072433486e501b60fd43ce40db842a08dc334843f0bba321c1458297014e070c08b89650d1a2af42cb839b01b609620e4c43f057a0bbc49c85dd042e0a2c4098237022e11fc0b54131858603a438086ef05820af412e8215146207243ce88570f4903a6380813101d10bde24984f117c904c609883f3148e1b92098c4b1086215745ef813081d31c042d582f7063e137425889a9144614b421882f701d21b0c47c82ef16ba0f041c28338863f1c040748bb885ef03a437283f301d21b94258843107c6078e4b787d8822b19f44558ac30df903a607481150b7212c42d582ef0cd21d0c3c981ed0a0a17243658837122e1a5c21f878708fe204a074c1150962019421883c104b62f7c4af831718ca19a411b80e90f2604943fb41158b7212c411d82c30b7a10c40f883c112de0c9c18b831f009a1ba428486fd02520952074c55d1352288c11b851f022a13ac1a384e2809b0bdc17880e9055a03440658041009a078a2dec2c30b7212c403285ab07b61be44b780e3087e2c6c07682ad032916e6258806505de20440fa855d08760d9c2ec854708fe17e22dbca6d03e916d62d48af718c220b43268aa70d16285a2d4c59d18b210bc4d545a1823a03422cdc0a701950dfe000837e8b0f073c376457784120f6422b457187be1d222b7c20907b2222a254c3d309510fb61f68aac8ad3043c32945678a5a31322b2c6c70e3d158e4f387650e19154e08483148a970b5c16a804a8a77126c2da453187a606142264169894605a2292c3f707ca0d9a1dacabd076a138a251c4a3124d146e1f3887881c719c407184408a33059c0d744f787d61bda127c26d02020c520c6ca750f15056601086ec80ef05640148791031a01dc6238907049d13961ec82091135133601a80cc837f03340df8288899329b41dd44b585be0b740b444ad911a1322255c16d11e112a616e8446894b29b41e041d38a4a074a24fc1a3069202ac148449d8fda0a3222cc6e305ba116224cc7ed08b1125e032846481c7038c232448b814e001a222c55b08850d56053864880c7169c031828c858b1284215845709d6082419e40f7858a0d5202bc48900ae03dc02540b7816e1112224c0b70891010e05b8042807f02dc01f40b3816e02ca058c0b70161032606486e6819b033437340cf819e1b9a07bc0f70dcd10e621c86e6886f10dc3734427884e1b9a07ac0f50dcd00d601a86e6807300e43734105820a1b9a07fc0ff0dcd040608086e6887f10fc373403d807a1b9a21ec43d0dcd02ae05586e68187030c37340a381461b9a060c0c10dcd02a605486e6814f029c373447f8c0218ba234c60108d111ee300862c88cb180423244678c0215c2230c6010add1176300846688b3188438144578c2e1c0a226c61b0e05111e30c870288871874381443388ba1c0a216c6270e0510ae2b1870288431184381441b8ace1c0a16fc2df0e05)) (q (ReplayFast.packedGroup 6 0x3042114c6f303ce008406b878304760d84045813a81af16c437981e70dfa08a415780d704bf03ac53340d7813e1bcc37e8229055e16c453680d707810956157854110a617b42e888eb0a6a23e41b68a0e845308ec1b08021011604ec37641e78dca079c376809f072a1c043798003013e1bf43d18c2b0519079e04f804f04d6328412383bb01360a3c51f848308fa0f9420d88cd08ad072e126865a81f70d9c04380fb0ced027e379804f0dfa1bdc1f781cb146e00243728229048603841e183d904120624226825f057a10e415682a7013d03863ca86f6813f027c3b881e704d603820e5cb7b04521bdc38086fd0de60fac027825505e209ac1ec820909961bd4173880f039616b417542f184861bb2175c41d0dfa124c2778a7912d50b9e5598a4485331edc2c48bd284ab1c04379804f0dfa0b9c12186ed04d60a645598a4515bd08a65bd86fd009e09541e181890451072e13581ca8453096c101822884ab1bdc1f786e50dee0954173c3d503110a6620e82b116060a3627e8537135d095612d825484b30a3412c804a850b09e42e4425b87ba21da12acb0304531bb4105c27909b9079e0048a3707b2082412f8577089a10d40f38761105e27aa0cac20907b21b8c2bb81950899072e10480290a2613e419d8b1f032e0d8c257868881c30f641048577089a079c3b082e701c21bea07dc431143603ea0bac0870899035e18b87a28133234c11c405d8bbe0e32027c6e902ea1bf4379804f0dca03ac0e5820b0dfa141402780d70dca1bcc04c817501d20174004822905ba16d4363405d84161bf4282804f01ae1b94379809902ea03a412a805d0451095651b8bce845307cc07587a90532247c1f1838d0b5a177c3ee420b8dfa05d4379804f0dca03ac074820b03970ab40e5420b8dca0d8409d41cb8a020baa06bc6f3009e035c0ba405d87a6085437182dd09522bdc17c8c610c9a096441680070b4e01742b684db168d035e37e86e503e6141415880eb0415013e37e81750de6026406b822903d21414142804f146e00242188a1b11d225bc1e08ac7062e04a40bd82551606271c15e825a809f1e5c1e9804f03961abc039857f15fd0a160f987f111861b2c361883711f22abc0ef81f5077a10c414783170f5211c410b840708bd09d63718bce81af026437981750dfa08a433486ef0a0a0ac464c86c10d86211c47c885310e212cc06b86f0847f16144b68b0284531bcc04c86fd072a141448d40998dee0fbc37286fd0dee1bcc0ba8099001208fc380409984521bdc379817506361bf40f9828507b2082426f8099146e115c22682bd03ce0bc451f867f0d3a0e1204cc20903e609d417883eb0cfa22ac04c87c684eb0f6415e8275089a1b8c1b544df84120f64156829909be28dc12f8457084a1cea26fc2090f52085c37185bf0b8228fc16e83850f2e1ad445587f0850b1bf42828285025214e43ac88af180e156c33e8407138e0af422383d5146e1f72142c701146e0a1218dc6fd0dee1bcc0ba823f8562107429b85f30c761b62114c6fd0dee1bcc0ba831b001208a411f87828453002426f82290ded0c6e37e86f302ea16041ec8209063616bc3c18a3704be15dc2268435084a079c1b38a3f08560e1453f897e8b5f1bdc11fc019047d0c6e37e86f7056208a611483eb082616b418d82028b031bcc37e817511f61bb437b823f8cba04ac11f42e587a6115c2268a2b082a0b940254559854a1e6a12fc009146e08242bb848916aa11320bac6e90de6097c37e855902ea1b941f786f714da022458284e90aff1f742d7817a82eb14140ba455984be1bcc33286f70b6e03a2114c12b0451004e009804a83fb214c0fe85f289d300245e7425f84be1c0451b8009076710e42fd4385841212342bb83830ab615fa04cc7f107aa1e5c04c87dc869b07cc1a642c5880e0f94162425f8dfa1bcc12f838502ea1ba212fc6f30bd21bf412f86f7094a16dc18b83950f4613a412f86f7064716dc191439591f6072c101425f84be1ba2114c5050032000c2e486cb0d86223447c8853045208bc1ca83b3131512a637184a884bf1bf43798ab30646156409285810472097c37745818d8a1fc22acc53703e614142c1894f081a1b5435a80d114aa160401a8383090e10cc104804b0b7e0f543d041c58dc60712191c6f30dfa0c8c376431b8b5e23ec104869485c30a3412c855901a10946244809304122c3a0fec85311f2304c2f58693063617442e98674837f156c2bb419583ce0b84025415d84c2046416381bf032a1d6a042c185085a098408c83d301fa1d6c0ae890b04a207f4110853104120212307c415147d072e03d84e4833f042421682cd061d030e16e864c818300e44a340138dc620b40cf82590512089406180c1000e1a6c00981ca8c130c54187860785ae28f20dfc1fb04c20c2a051c0a3037d05be536816e8c0311341888521886628f2266c0191412210c55040fb891203ec058449f9262206c43942238a42147c2c741c58446127a066c0ab099a033448681c50511178616684468bbf0cec2b74455884a043c22a45dd8a9611322edc0870a610f3e1e780068bb3043c5138a768b831b8c221828b089a1cfc20345bf842e09622dec43d007a03422dcca7f137d0b46168823c8b432e54051804a84a706141e982528b3f0c8407a8105147a29822cbc30d061e) (ReplayFast.packedGroup 6 0x1722017c2170dc61bf428282270752005c57b82f9102203cc000841901da0ac411588370c7a047c15e8c61013a1a2c05e80bf15720da4037802f0c821912079c81115ee001a05dc6f3009e005c37e83a900b61bb2036cb210eed016e2828019000604ac2e484730d961b0c299853f111a214c430822f1832262c348841900d9014607f8258809f216c00bc05b002e013c0288a37085a0c3c0cf844308fa17ea028c04f085a005c2a5811100b60c5451b8bcf01761b94027811100b60142069c42d0282122c1b640bb860e012202dc017009e016c216826d0dca0bbc1a240858bf2341c042405b81761bf402d840717861ba202dc0bb002e013c2168a3700b6111c2fd8435010a17e205dc017009e10b451b805b0bf6109405d873b088502ee216843308fa134a042c51f0aa9016e00b8a37009e10b45e78b7b002e28dc027842d05fa0b3437e80bb010a016c22a85771172034c12f405b809e152c21680851456016c00b4085809e005c51b842d0109034e0698bc30eae2db2069cbc30e8902ee0278017085a0bf42a580bb1456016c22a88b90dd60d9a02dca37179e016a05dca37010b082404240b389fa1bf2042cbcf01c1005e00b870080bb0f641bf401780ba013c00b8261010a034a00bc01700ba013c21686fd017602cc0df89a101a7005c027842d061d02ce05d84fd085a034c10180b301e60ae407e8313021e0444144819506f2104c1f0877a81fb0ae4371842d01a614dc27e81eb0402276c0ca8433088611342ad8407137e1edc14c83cd04ee1acc2e8877b10a60f7c4b5841f083a0c72079c1fb0e5102ce21680d3017613f413680570dc610b40798673051603f42cc8175016502ee216810906da07ec05d830e802f005c027854b030a0b3402e842d0dfa15cc0dfc2670de2080c1144017809e017416b842d0dfa005c4ed8553017713f4133805786f21bb200bc04f085a0174166818505ae152c16a81fd002e15cc133820302221bf427e853709ba1b0c36488530d3a015c246840d070617ac2bd85cb037d005e2b9826713b6005c08882bd040600d437e853709ba1b0c42980bb05d617ac20680d081771c2c387876901750bae2e9885483fb013c2a5842d00ba07f42b9428986f21c2a13ec4fd06f108a62e982a5020507f637e804f00ba07f41f1822884ab00d4068422984ce06141048b03059a1e843bd85d3063507f61368267030a082458182cd0e1e287c2e98102833f0c3c18680fd0d11050621686e3089a16642e040b3885a1b8c079828b0512089405940bb8542174c40c866f10a6195413e85f1013a02ec20680ca80bb1c04374805d0dfa013c0948541085a253c60386d50d6a101c47a83810ab6050422386e30de105062a08129129e1b5447a82cd0de1017637486fd009e10b402e818504a61bb4103836b0d960db432b813b83d629aa02ec6fd0a6e0504282804f033e07f409d83ef0dee08a43b881e70f0e2f7415281030fc6017458142298a6e141421685b11542095436186c910a61a7436682eb0886156c2be848503d6105411442eb83ce0baa0fec141009e10b437e82cd0a9607f43c38bdd02760a940818b03060f0824183413b82762e220fec04f0a960b3437e8537011610b42d88aa10d86214c0fe86cd05d60c1e5fd838c85d7082442a41fd82762dea0cfc6fd0116013c113836b060e09cc1f7813b033e1e7a0a0c70106c607f402781410e1a1c1c21689c904a61c2a0a0c6e906a20d8c027810f03fa10b4175814104c60c3a175c2eb0df905060a0877086a307f41a8804e86c707f41b186e486db0424188436b82560adc47f4363809e10b41a8859704c61bba1a8c1850ddd0c6e150810283fb07f437442eb8a0a0de20fec1fd05cf230c37e42a78476072e0e5885c83fb07f43804275880e0f94215844683fb013c37e81fd04ea079c147870f054a174c2d88102851f10b408782690c1109d637486fd03fa1a14376425f88560d9a12ac505047616c42168aa10a6e1b0c36488530d3a1b3412f82cd0b2e09cc087825484bf0bcc3b941fd8476013c09d81fd085a097c5cf859684bf10b416b8a3d173e154a0fec04f047604ec37e86e90a0a04242d8842d154214dc364869d03fa095618881eb147a15f4219844483fb14dc28285b115421b0c365888d021210b417782bd059a0b5c16a8a3d04be02840fe8255081a082402b425f8ef2296c5f542558b622a843608847014211b43b94251885a043c1318185061d08f6203854b05ed00c610484e500621222114c75b0621079e21682cd042e16fc3ad83110a4217020a0c2690bb104ee02781090b6e10b409d82730ce6181c18a413b94da013c084842d02de129424780cb06a2094204fc2630b3d013e04f804f01f728dc27440d7839a1bb2034ca37001223a42a7854704ea03ea027c6f3009e079c01080d700d21e0c510879680d31bcc0f386fd013e013c03482b101d604ec2a08a6703e222fc682413b82b20ac41c683f5082616b449485df160501a60f3809f07521bcc0278a6d027605044b786fd09fa07c412a867b0d86300c034897f057a08f458141418de605640f3413b8de6079c1b080210116013c37689290275035e37981e70dfa16c411480d7055a097a06bc229013e1bcc0f3802101ae1e0c1b0804f0dfa29b429c84fd0fe21b0c47c89ed046e04940a084b70c22)))) (q (q (q (ReplayFast.packedGroup 6 0x18a4087826d132223f437d40fd8166002c2d580fc81db0f9c37686fd01da05d20b5c00b0b9a1bf451d86d50d4614e42b0849309de05ac5d841e18b9a2a24302844f0ab62c7a0e6c1e108c106e637e84ef0016158429c869f0d621b3c63b81b9133506fe2c7822317760794230419f994221420c6c00b0dfa0abc4ad416984ce328400581690e2606fc3df4169833e1c5c071c5c301c60cec40141558a0a32620a9c21518a504d637e850500160f6c64c87b10d821b0c1cd85c311f20ef418b897714ea1e6a095c6fd07b61ec43fb839b118d04a619d8978823f2f1c3bd4111831a1d2207fc0e30026110207ec23b050903b64328700809f002c017c0370de5005e21e832d1625004e0b684050195002e00b83f3005e002c00986fd009e005c07e80ed0dca2be413484190b060494453823081fb03b400580130dfa013c00b83f101fa2dfc38981f5161210344538237024a160a07ec02f0016004c37e804f04d22be411c8101024a04d404a8583081a1db406540ed8016004c01780bb85de279c05d85170e0d02ee58e80fe813b02743784013802e0fcc0094091822207fc08f8a3c8027013c00b86fd00261bb4095850500321724361885311f20f9c29b8583121214bc207841707e20c72009c013009e1bf400b86ed08320adc037c0190519004e027800b005e005c37e80bb012201bc38a870b0e0e07ec009809d0e1d004e1668013061501be07e809d020204a4076874500de0dca076c10101d904a63a5879f059a2a6207ec1010e821de4076ca99148a152c2de8391006a2a3a04ec5d300320c6a048c0910dc9004e16680f5020a004a048c02f04da1ba2036c54b061d013e027806d0e01021620384a10856138a036c00b005e2d8c51b8408801f1b044238586801703b437e80170252002c380802f16c60212005c00b0e0200bc5b1806c801703b40aa802f0dfa002c4618b610f2e2d8c007400b80162dfc00b400b81da05c40aa800b005d0216076817102aa0274203802f002e28dc042406d802e28dc036400f946e03f2005c269020208cc68082390432054c005800f012203440648401141502162fc85fb17d2021441a8253088e115c16b82d508c60e6c0b483ae81db03b437441bf9266091c07c809b13b6240c43a419f84ce05062898a4510ea07e40f140ed805e055400b80ed07e60502076c02f01da0552094c505025222bc2c186b508ea28d20aac6ed02aa1bf427e83790e0105560aa82b302ea1bf20cac74b02321e320bac01909ba1b2c361888d11f221ba0aac02f146e2d8c00b80fd16fe00bc04e80b3146e2d8c37e8019080e040404b817b0a72006426e86cb0d92223434e893b0e8a0b343be85e082830bbc38389e701ad047e2a580f5061d04461868315020a152a04ec09d1772005a07fc2ef0131027637e853901fe027437440ff8252301a07ec43f0bf5027604e802f01db09b406bc2fb14e62c8a04ec09d0df902fe014826d0202026a04ec2c90dd9025e080826d16c60c3c2b8824e805f1bcc00b8613002e0fcc372802f01ae02fc04e8017005209ac15683e70dee244c04b8d0119422fc4453891900ea0f6c14a40bf8de603b437e80bf013a00bc0b8801701ae089c5bd843f144227b407e83f305d903f63f886c90d3a13fc60686f481db1bcc0178a4701af027417886fc817f005c05f8bb8819f1c340108770817f00bc37e8017013a1bcc067826b07ce1bdc65080bf0c26005a067c85b0dda1c040798541025a083c076860c817f2fc458c409d8de602740178017017e03cc067892915a5033e0798a3701ae216a05fc6f3002e02fc01786fd0fe21b2c41b861f01fa033c08d87e8819f033c37640fd817a033e35487f08183001c1128354817f027405f804e80a30d9c05580510182033a04ec01707e6027438040f387b6062437740ed98560912061c24d0d9d02763798017005e1bf4372809d017b096c376409d89fa14dc00c800307ce0a3441384170832162c229860b128501c60b68366805f1ba404e80170dfa1bcc03881ed025200bc07682ad0a0a2f82036cd070bf215742fd402f805e01b437e8071002e17a41f383db0dee230c05e86690dc902f64f2896f0f1d01b6379807103da005c37e80bd01da0ab4282885b123e0064036870a817b1bf4038802f002e216c21f885b12de23ec0bd4071805e1bcc05d86f7017a030c372801701da28dc03886fd102219a40ef80fd0bfa10a41f8836701e62c241de8007062e086c11b81250fee101c0aa40f383e61e2c2d88863057a0afc3ce8ab901e503f62a380fd0bea07d207ec07112b1030e21f81f4817b00bc05d86f70de628dc05e80bf0dfa141400b80ed146e13340f980fd00da1cbc03885fd08520fc41a483670eee030c0d3820310c60af455c8301148101b6076891f07e216b447d806d040503f637e852d0a9e151c1b3842901fa25bc47d40fd83e6133428280ed1542218c48f86c9057a1cbc34e882d154630343bb40bf946e10fc08a40bd839a1c2a05dc3a9009d014602882e0805f00bc04ec3f3002d00be01786e880df071403785a5044a0b4a037c05113220962017c7010dca02ec33486e501761bcc02786fd00de00bc37e801700de14140ef88110c9e07d4206809d0daa22ac61883f10b923264581878b17e20aac003409d923a1bc2037c5050a820abc43886c3047e) (ReplayFast.packedGroup 6 0xfc498803d07de1b94360884700221c04314809f039d00f60328109007e0044027806b00ee1e0c01e82690192029c160406b801624c4360884700ca0424008809d0c5210e404f806b14521dc2035c26900d5027637e800b12621b2c32b85050f0609a45c9823880ef18a421c8812807b00f406d404f800a2dea01fc04f007e019408480770dd2004444b86ec80ef019408480110dfa001400584fd134e1b04459809d0eaa18a421c8767158e03345bd8745018a01dc464844f0911027604e887d0e01027600586fd09fa269c360884700ca0424008803f0b5600142588665013a2a6403b820f150900fe005803f01da1bf429b84fd00220194084800b000a12c413d840d0cca234c04c80cb175629ea076c01100ca1c0421c80ec80cb001403286f681db0164563876680cb1994027801112e60192035c6290ece0d1c18a81c70461019603286ed0dfa141400585ab0b921b2c446804f021e004403582f3045a2a4c377406581660194027800b000a12c400886fd013a13f4008804f018a002c06ec5ab05090316087811904c61d543148320813b043c3a0878311be041a03bc10f0e861e5c136810680cb002c4a586fc809f002c01fcab5000b0194002804f007e00441914065809e1bf429b800b007e14140028c4d05621bca027c04f000b0044002807712e60194376407794321c02024c591000d00160028049007e1bf429b8505001609ec206801103ea1bb2002c011009203dc0e4803f001624c4360884700222d8458487f3114e1e5c52988050f520be42d48077000a22dc0b581e9077a10bc6328ab909420bfc48682cb167e11745fd4077914e0d2c0038231034620b41a48cbb05220bfc2028bfa80930194024407380ce1b92032c03f0dfa141400589a70d86173429b8b52809305a40e4404780e62fca01fc6e90022002c37e80650092063427e803f0a6e011c0b7801102361bb2023c18d00161bf427e803f0a6e03b201fc6fd0016063427e8011006e1ee42188a1b13520c9c00380c5025e00fc3cd804704ca01da023c3370f1100fe008800b052e251c0d1882d152e153c14880dd12c20f145468047007d0126005809d00ca004437e84fd01fa14dc0ae804902df31340b785b7172e1dca0b7c2b10ab1012600585e908f61bf429b84fd0b5600444d3827b115610342a8856115da01240b5cb09154d057637e80fd0a6e13f4005809d01d903f6027809d802203f40ae816b110e0274376416b82d605ba0aec15d02df004428b86ec82bb00440ae816b8dfa002c2d5820a81fb1bf4008851701ee03f448041698fe61c02032c0110392019412d86ed0dfa013c29b800b13ea03b669b86f280cb072437e89f501da01940b48537021e00440058c4d056e0a9454c8773155624320b4c01102d203da083c629020d05a600580fd134d036e62c80da81fb1b04423870110fa073a07bc7830c5210c45f48b710bfd027604e86fc81db2acc0b7408d87be1bd2037c6e500af008437940498dca05643ba401180161bf405988410dd2012402b80ed00220d0c1f883f50dca01961338119011a28742d2885880af13dc008404980220fd4372801107e201241a180ed00ca015c15c80f680af043c0b740498022019405986fd07d603f2008c6e902d2015c0768267009201940b582b901da01bc02b804904ce05a4008800b00ca173405985ab0dfa14e451d86cf116605d41c683e30e7a0b443c7839b0a4e1244352417580de1b920b5cca1099100461d4822700ca05ac151801111ad05a602b80ed009205ec1f983db02d1012602b806f01da1ba400586fd0a7202cc032885b0b9a099c33287bd0e2a05ec168878d0e7a0ae415189a70f3e1b0410b88b30212144c2d580490b860cec0f08175169d05ee00586fd00ca29a40dc41758402276c0fc845b177a168207bc00b00ca02cc4ad86fc80df03b403781750dd209a403280b30dfa14e4650817b0ad2046437e85390166002c0328269194205ec3c5808b0bd211a44ca879d07b603dc0b4417b828202fc24982b90d4905d637480ed00de216c134810f02f501be076806501661bf40cf817500de070a0bac6fd016601940ba81c386f21d020cfc3790eed01be037818d821e2a7a037c00b00ca173437e853907b61bd405f82b9132e1064237806f12fa1dea0bac0ed0dfa02cc0328175021e09b40bdca450de905d61f380fd86f21de2076c0fd01da070c0bd834300ae09ac0cf405780ca02cc02b86fc81db03f4076800b00ca02cc2d586fd0a7205d4372817b03c60f8c3d8818d0111078e1578c4c82eb05d407e80ed001601942d586fd04d605ec65084c9031b0ae4209417b956a002a0bac6fd0dda090c37940fd80ca02cc0c6874681db2ee403286fd04fa291c37640d7801618dc37e406580ca035c0278b6105ce1bba06bc6e9009e019413380d680cb03b4376800b0b561bf40bd81c301fa0fc400583eb009e065408781750232098c3aa893f0c5210c4032848912de11720bac3f101fa0fac02781950e861e5c218812d92de0f7c59340ed8dda002c2d586fd02f603b407e81750dfa04b429c81e3009e240460386cb0d86223447c886f127621943aa88090f51078e3cb878d10ca10c43f3417581da03f4005803707de1b940ba862b0f5905d600583ef0dca00dc0ba87df0cca0f5454041758dfa0aa43a187970cca)) (q (ReplayFast.packedGroup 6 0x15920ebc2150cce075a16dc14506ce036c06241d78392093c0cf81a303ae05340a4861105aa2814291855680032d44000418183020002125c24b00010b661fd800085ab14ec000412382460002169c389000107560ea8000835706ac00040d581aa0002143c28700010b466788000818f031c00041d783ae0002165ca2f00010b26541800085872cb400042c19656000215fc4cf0001095e12b800085771aac00042af8f760002155c92d0001058e0b18000805b00b4000414b82960002154c9ff000104fe09f8000800b00143ea42a595fa0002151c9d100010a6e279800085332d5c00041498292000214bc397000106a60d48000852b2664000428d93aa000209bc13700010a26441800085070df4000427d942a000213dca13000109de524800084d7248c000426793660002132c709000105360a6800084c3173c000425f86f6000212dc95300010966198800084a71b4c000424f93060002126c9050001091e2608000848b1fbc000424393960002120c4c30001061e0c38000847f175c000423586b60002119c9f7000108c616c8000845b274c000422b904a0002114c7210001082e18280008403243c00041fd8d4e00020fccbc5000107d6288800083db22a400041e38dfe00020f0c49b0001077e4dc8000838f1d7400041c395ca00020dccb150001068e2878000833f2734000419b962200020bdc98d000105de225800082eb1f34000417387f200020b7c283000105ae23b800082d30d640004161914200020aec885000105460a8800082ab290c0004153876e00020a2c9b10001050e2b58000827726d4000413999fe000209ac335000104ce6058000825f2d14000412b9126000208ec7fd0001046e4e28000822b151400041118a860002083c4c50001040e25c800081ff12ec00040fd8266000207bc145000103ce09c800081db0ca400040db8a9a000206bc5490001034e195800081a312f400040cd897e0002062c4c7000102fe3ff8000817b050c00040bb864a000205cc515000102ce49f8a3c8147120423084ea80ef10b41fb85da80d700041af826102c1004600886ed00d61b9403b86ef0dd2142437986c5193101de000849b0a222714135814300ed027616d889480ef2604452823480d71bb4008806a80e3258c000406b8002258c3724065800209b408080f9012a25d44ed807502be27c2029c10f14da032c44480b913c6014c243405b8002126c4c1850f037d013e1fb808708460e741a7402f8002126c01740498dbe1bc201bc53d0572266a00bc001145a2cac541800703aa33c400b8070805f1314195831e8023000437681730719002e16680d2800b129c000c011000a002c2d586fd000200dc25883f305621b9463183f10daa22ac051802f03122b0c088402f8dde002c01b800105b60012008c04f0dee1bcc01780490022016c03287c10009019600585ab0002013c37e83c3178e1c7419f82f306860392008c049005e016c11d808b0dfa00040088b4105e62c9202dc1530dd900fe08c8263164201ec1e5859507fd00be005802f0b5602cc142402f8092001437e802f0eea1e241ed87b1073600fc282805b026a084c4c2812a80b725bc1cd83bd06ea002c2d58001000a004403584490cc210043cd821714662c5a01fc775000a00443a388d307ba090411a83f104320b4c3d6402f809200444b986ec800300fc00580010bd200ba000c001009e00fc37b800500161bf4035807700ca027469b802107d2016c28186e50daa22ac11d8005001616ac37e80f302210196000806505d1028e1ed800480932ee40024001809e00fc37b80050022002c00085e9087e00dc23f8b7280031bf400084f10926002c2d5804917ca2b0a024c6fd000213c400585ab050a01943728011017a1ba2000c005007e028c379800b00d61bf42d585050b920a6c02786f70022019402d80bb0ee21e1c0ef821715ee000402440bb8dfa002c2d5850514b9028e03b803f00ca1b94051806b0de6002c06183e88147002c01f806b000a16ac37e804f0dee0044374825b0eea1dc416183db0ef625f42f185c904f61b043618bef108e23e418b8a9a813b00fc3794077807e01ac29b86fc80d7002c01b87b8807f00fc032c3f3000900fe032806b013a1b9411d800b0b660044027810104c62d8440f811900ee1de458d81950f3e17542e483ab0d960af432b803f06150276372809d00d71b94032806b0022001405180bb07b602fc080874116da1dec1cd8247013502fe00586fd09e216cc14240a380ca1bf4278800b0b66124c3778be502a9019602780650dca01dc37b406580ca1b9404ec011000a002c234809e80ef10fc008810101a201dc08e89bd077e16745734077887e255408a4065800a019437486e5017e184a035c85b00090196027800500161bf428286f70dde1b940bb83db02021bb437c80ff1089013e1f38004807f04ec37e4035814628f2002c005006a1bda01ec3931a7900d6005800509621bcc0028b7b0dfa00fc282800b007a269c29b827b00d61034360884b01ae01940848011009e1bb410a80d1006a2c32027c00b000a12c4032803f0dfa141401e85cd134e22ac3618853170214dc2d5810304f61044035804f16ca1b02027c011009e0aea035c6c311f214141d68c3a809f004400586fd0cb218d424a855f0336147201ec00b00ca) (ReplayFast.packedGroup 6 0x1860f084e104ae046c59e8061067900b6380801f001a101c016801100320ad43b480650146032c2e486cb0d86223442988730dbe1d12051c0bb049e067c5f7852d024a17cc42f898e80cb00ac045825704da07d4032841907e21e2c50883db024a1efc02d868301f22e3c0f6406583ea00ac136825703c20404032833d0372138402d817f013500b600f800d080e0b34008802d014627241b940a3880e078412781a3033e25e419d826704f61694051402d83c2095c0fa802d08320fc43c58a1107b604943df8107018a25bc0698448805b07d4015826d04ae0784080806506160cf40dc84e102fa016a00fc01f0e01008e08780c0803f004400c800d003e00b401140c5873a0d9407a805182aa001a016c1e103ea0aa4016401f8022003400f8019008e014405581e103ea0aa408283f10dde0f6c3d6879d0f7e1ecc0b6896e80a3007c00c8407018a1bcc06580030b921b0c429805101cf13341b940518dc6101c01581e1038a014414680cf8c222bea062c1e103ea046c1548aed109e0412061c08708461222060c42d0dc60b34300401f803e0064011c0230157032c142406199ce2cfa028c52d01b604542f9840d0832014202fc1e109ce2ea427040238346067c055839d04cd007e203802b03c209b40fa811b055207ec0828197031e0e741fb802302be056c2d3854b009621d4003806100be1084073400d803e003438080110062027e0158257018d0036006802b003e16ac02380c70123032c033c91b0de5011e0cf827d02961844133400d8e02007c0088067056a17342d5802b04c617140398047021e0034048852d1336313436784ed11660f3a048c02b056a046412780cb018101ce015803f0232272440e406780ce14b400f802b007e004408c81e100e6014c15b8c4d019602ec11f813680e70464234809f056e31341ed881680cf007c015803f0232093c065833d03c20a345a0801104c6269c36586c3111a214c44e8067008e01cc048406788d22e2c04f402b80ce00ac5dc80fa81471b8c2158499052500ae372801100421bcc06183f30056019c0c2842d04ea028c1c687a702f5030e00880210de6019c01583f300ee05dc051406b873a184409a816504fa12041b3406780ce01aa058c187057e091c16a409d830e027409a821f02ca09f42408b35173502760f08299051a171430880070442094a035c6e5002200ac04e870100421bcc15a81e100d6028c296899b189a0f8c1c686d509da06fc45589310e99028e127838c813b0b9c1c640918b8a0784003816302ca028a039c133024a292a015c067005501be5b181a8805f0a64146802e805700ac3804067813a1b941c68057849e08fc0fc811106cd00be1608811000d00ae2f48011044e007c02b809d005601cc067870d0f1200bc00c82b5024a01bc117898f00ce002a037c8190d8620ac36a81e103ea046c07e861101221724283806e81230474206896b14d901ce09282a680df0e3438940578056049404e8011003e0aa403786ef044e09cc107807301960dc402b871080e70064216809101960adc61e406f834608fc055402b80561bba017c9c90e8500ae0cf809d003e0044113802b005e09c403786f300421c4c38381270a1a0dc2037c19f080e07840fa811b0326041c0ad80d30c22001c027833d09ca149402f85a6809f07d420381e100b61382017c02b013a004400f802f00632724374402f885a067c0fa802e80570274008801f00de067c113802b056e00c40658073159900c6216840703c207d408d810507ee0e740278423010e251c226840b05ae0184058402b885a067c20381e114da02440188273067a07d408d802b0ca2139a055c2a903c205dc066814507ca10ac0e08084813b201c1228a588103031408a8366803f1c04008801f013a02043778131032202ac098822d0a5a030c4cd4191841e07840c8802c826313b44d385750de502763778011003e027413080ab824a072a04ec011041e0274092827d02961bcc3088003015502760cf809d07b600440f08131020a13b44d386f3000615d2098c16d0261007e00f870080b707d40f081e3020e147c069855680a729b40bd8052803f1bbc008820f003e016c09281d90323049413e814b0c22132415b865f081a2a9a02dc19f0322016a06ec2b5018314f4626405b833e03740f081f5005b07a4082401f8022083c00f8265024a0764092872b02020f6c107827d029616f430884ab01560a84016836701821e82016c14b04fa1844154805b077a001c068802c84cb067c3094105820e05d40a2402d8b8601d426584ab01261194022802c8157197c206896f017d007e00f870080270e74055801314bd007e00f801104ca049408241d98b9a259a082c105052a1c3403381d8820b0a54386810507c609143c742958b9a083c4b34265803e0044130c19f03230ad429e8c4d0a0e1bd2082c88f0dea0fc4044401f803e1c0207ac5e704c1007e008801f05520b9c06e401f80220b9c00f80dd81ba032e28482e28153041c06284ed0acd007e0f081f502360a540fd81750a5a007c003802b056e31344cd85070db21c4c256878a803f07d400f845118521182015c26503ea05d40a281fb03c2046c0b680a9019603d4082802b0096057c0c842e7849e016c06d811506ce201c11f41d78556001a008c01103ae1bb2170c1490d5e))) (q (q (ReplayFast.packedGroup 6 0x2acc01c825d0192109c21b80b506ce2d240e9406580d2004c015800d0dee0194545801107d9019600686f707da2044028c22b01b6068c0f0814902ea0534203800706ce0fdc5d1402b80d202f443b800d003e01a400986f7007e07d40f080bd020e0ddc1ea84d500560d9c11183ec8057003437b840707ee0e84155806707d9004e034801300a200ac2d58079011e2a8428481ef0d96195c5af800d00ca2dea047c08f065e0582047c2ef01320c2203cc00d12e62dea032c2690471004e034800d096202f40f081f50dee0f541f580790026057412083d0802700fc0098065151501e633287b104961eb203ac6f703421b7436182070e8501a603486ed04061ba413c8aa080e704242168489021210b42198255147a152c1b6406f88b601e45b488bc806b066405081ff121a00d2034c069001a2b7c37b406b801a0a72034c043049600340704067880e0784104833b03020f22032c26d028101861fe80b6808f068c19d83a1008d017e20381e10dc6169c006805e8023068c0f0819b0b1e0044079842b04fe041a02fc2c904be0e8c053806305220b7c25a80850361015620384150189014600686f700aa1bca021c00d16f500fe05e81e28057003437b401f801a216a009c1e1034606fa008c5c303c2068c19d89790385003600681870026010c00f80110256288a00fc00d008604ac0584011801a061c009803f0086171400881e100c2007c015833d0876014410f821d06ce0444215852b0a3213aa028c00d0876061c01f80430b8a00440f0825302560d9c0a9842b0a5613ac08b8167035e0b7424e8458807f07841cd8051167d00ae009801f0056018404f80cb001a061c02f88fb00cd00ae0068043013e00440c3802b04c600fc5b1853108c60364022823c803f018418c800d0026007c032843f00c2027c07386f280cb004c03285a500a3087c110805080cb01840158013007e0cf4131809f001a010c2e2801f019610fc129812b0796042c0a98007024a059465986ed0b561724365888d07b60a7c3d0401f801a004c021801e80bf07845ef8b3e808717140c3839d08522e6c129822105a2001a009c00d0086004c07d405783c2044419c401380c2004c405401f830e17f4097801e808f078402f401f81ae0d9a009c043080e00340c381e107360554009808303ad004e015800d03c2010c2038047003e0e6c0aa8187167e004c008894700ae10ec1b38111085614ac032812104de06d4003406583c207d40ef81b680af2fe40978144803f095c00f4043801a010c218816f00ae0b245534057801a010c02b806500d2032c2d582850ef60f7c3bb4069943607840fa81e90256078c0ef80ef01990196006843112dd010e3e0800d030e07842e1839b167e0554294804303c200340c38b3f041a038c00883a90632219402dc49f0dd1010e0068013030e07d423f81c717d200b6126836680270034015801316c600b408780c305a500b60068013080e00b40218b63030e0784030833d00b6035c0888367073a10a41dc810300bf139c251805e80b700340c381e100b5018600680bb034607e41058bc080b717dc4d183391065010e0068b63080e00440c3802b03c2095c0fa811b012e0cf40e384e7008613841c881e5151e10ac2a5804b06ce1084226402d801a004c5b1802d01ae04441b38047885225ba016c00d030e17e200fc1e1034604a40cf4013801a061c3258013001a004401583a9003e00b440e8071118a21943b4849e805b038c00f800d0196004c2d58011030e00ac1d481e1167e0834038831910ca172436086cb111a21cc2c98742803f003400f80d70222163200fc1f504ae07840f181df019a03bc405802b0b86132c07c849680270034008818700560ea4121864b003e23144328013103a2ca424f4013801a061c325801f002200ac0f0825703ea046c323833d005a035c08885f50722004c0218a8f121a04e40f081f5023600440068187015e251c11981cd0515004e0808bc100260512016c1e103ea046c0c3802b03be17f40668429000e051455582250159007e1cd8155003d0046006809d001a00b4015801100d2078401782970532093c10180cb050a0c62016c43f04d500460068299030e288c008800d08fe06a2008c00d00220784017806f03ba0a6412782970155007e0f085c3011d00460f0802f0dd90036006801f005a011c008809f0de60064203805b043a0b74371891b03c213b4065824f033e0a2c4b281170769016e00c805b0eaa1ea4550881b1405016e4e480a30e8a032c0ce8125033d011e016801f013e00443798019008e013e065891a805b007c006802b04a21c0400f802d00e60042016c701003e00440158b41007e00b41ed8c9c805b011c04f80cb005600fc5a0833d00321724361885302161bc42e98c270b4a01aa00fc01f00220194380800d005a0184008801f04ae006403a86ef080e00ac42e804f024a28fc02d80c582be07b203ac82b10321b5436186df0b92141c3ce404f83c207d408d802b04ae101c42e812500b6013c0f68b3d067a001c03a818281830b140d1808481470ad400c89c90a7a2b2c3a2406d821e10b4136857300d90186008801f001a0184032c0310e0100b600f800d005a1c04008838b00ca028c1f886ef0f5a27bc3ce40658022272437480618dc6101c0f081f50236018402d80fd019d) (ReplayFast.packedGroup 6 0x25ac5688741003a1d9401182cd0ab61af4188844301be28f201bc019031900ce00c842d021e002c10483d9091222e40198af480370064128800d003213d42d685c90d82211c1d4842d006e006c0e782d880371b2434e86c310a60064005896b146a103400d4037801a08043744029804e0064087800b005200344bf86c310a600dc09f803d15261bdc0d08038807b00342e68075006b1d0452987708053003415280bb07520064005897f0d86214c01b82d9055e0adc05489b702961034308811c804f009c0148035001a1bdc01e86c312fd00f6005841d0032214c4b5882903ce1aea01ac029004e002c00684f50ac20bbc4d386c10d8622cc429803702922dac01a8b9d07de158c144870e806b00342b0878d0eca01043a582cb0f3d00a600c8029004e002c37b800d083a10b44bf86c310a60684414870b0ee60f5c16686e300ba1dea014c0350052002a01ac0270016107437b402782d6006411f80bb0016009c01a817b081a10bc01e89c9040e1b2c361888d10a6269409288ed010100f600683670a4a30c43618853105225ac3b981d5059a251c0d3828a806b009c005817b081a1bb415b89b70daa22ac1034027801a09141a0803502f61fec00c842f085a08fc05d80b902d20d4c01384790a96110c1b3851f027500d600585cd02f6103437682b7006a17ba014c6ed001a0adc01489b6806b0034014c6d51156236a00cc7c1048a216a005c03d00e21c0400c803d001600fc0068019007a002c27d810905de00a437b86ed014230c40f58b3880370e0c5a5400b803600d4005800d12fe1b0c42980488017002c37440358036042400685610a7a13d42d6897f01ba1c143648b6d16b1006e006810905de04fc01487410e9600d40cc874500e619ac3a186990035010663d800c807b006401e403f93921bb201ec02516f500c613c897e804b02ec2524019803201c400c83e7001a00943e9878304021d5427d897f0d96195c0dd8029820200a2012c031001a00fc131803d02e2040402180bb0d5a306c0bd84ab1666025404d874f087a282c0128041019100fe01e8171008600fc4e4801c808706f43bc403f820202ec12283bd0d5a05ec25585a5073e10f41b38a0119da024c01285a0807b00f412b86f6807b003427a853d0b5a1d2c3a080bb056a2fbc4d7403182021bdc014c0bb054a099c2de84ab073e0a8c040401987ce006437b401f873e097a00ec00d0ee21d0410987728023096c05d801080330914403401184620efc07b8610801b0044018800d008a004402180290dda0064048400d803e01140088043005200740c3800d0346013c379885b096208d4004803f007a0b941d3843317361f240258007071e03b41ae401f808a0074006801f0de612c400481a8808b00440218029001a00740c3823b00be0184022805509ae18a402886ed00ae0acc03183330422016a02bc50b0856015a02ac04500260f9c02c8012808b098c01481a300aa01140878629021a17140f08a65062608140b381db09c5011601480550346098c0c385c50dda01940c28b63007e14c443a89fb05ee01142318867080602fa032c0550566018411d800d07ce018e0ca879f0422127a030c1870b8a00340f0821d0e3a0b1c031405f803a007c015405780ee0d9a02ac1f90b8a00340f08299002609ac06a8061113a094a027c5c50442053c12981c3074a04aa00ec011003a00c63348042803b0044021800d003a1bdc018885b0de60064014804f005208d400d86c5040d00c600686f700aa16ea014c0c7005208a200ec04300220074006885b04a100760218011001a007402f81d100d60464018810f00c9007602b801100860464006801f046a00740338701056606f420e89b70daa22ac1ea82070e99019e087870100cb098c177800d0dee02cc050401d846a007202bc04300221bb438081190062003402b86f680bf0f9c02cc00d1549015e17781990202097402b401d801a007202bc26305de171405081f703fe2c3403e8c6a80ab015411a836e80ab0034434403f8b8a078420a811280732e743b94033885a0fdc0438a2b0bb9004600f800d00221bdc01980590012014401c83ef0dca00f41b340398012015c06084d9007100f60048407030e109404384890c1e115a01cc42b010a02941434033803e0044034802d030e078414b803f01ae044402c84070012015401c81b30066017c003814d06ce1094043844d105e1d8401e405f830e2e8c0954033817a078410c8032807300e440940598022003400f8ab5005b18a402c802d00a3061c06b85e4808f0acc4dd4039884a04aa015c629030e0eca009c62903510046380800d00d2004c01586f700721074023853d05720f5437c8011019626bc2d883b0808f00ac0348039001a1bdc02381430762032c41186f0808f01a4006801300561bdc20381e10346014414183f7008e1e5201cc01f00d2004c015806500e200e4033805f0dde0034034801f0056019403880390a7a1bdc04585b10dd22a841cc86cb00f21b0a02fc2c91566101c0f086e3042e07f411b805f000e03fc0418ba30b360cf421b833906cd019e034801f002600ac033806480f320dc42980f10f35019e038803900222c0c0a681a301160b24003821b116e08dc02f81250dde14f4033850907320d343cd406793ce27bc3a240398292050c1608811000e)) (q (ReplayFast.packedGroup 5 0x3ac00a800f0002158400b875500760b840f980bb05ea0fcc13b87a9047e0be40918366802f0034008800b0dca03ac27a80150b660ac403f891e802b1b945c4800f02e60e32008c6e5002e004400a801d17120d840f8801b00321c0200ec00d000a1d1c55d8a530f12085400c87b91712006e0c3843f046e17f400f80d1077d006600684f50ac216e44d340158022005c3728159001a00140138015030e13d42b0874718621b2434e829b0bfa17e423f843880231b9400880bd00160d8411b40118dca2e2400b86e5004e005421f80110719005e5bd8017001d0056002878300421ee2007c0e900171bcc002c00500e2008a002c00f000a0054128800d001e00540028031085a002c3bb806d003a0b34371805d15510056002800f0016004e006833f111e15bc4704005801a003c00a84fb0046006c00280130052269a009c00d0ac213ec0b8800b067e1ddc3c180190356061c3b985d500261ac414d8ae90539004e00688b307be00ac5a64005801a158427d81710b5a002c19f82ef00261f1c01d887f134e1ea436085d511660f7c3018005089e224200dc023002a003c00d402b889e22443bd401b801a16b400d8705057a003410386cb0cae043c27d817904f2081a00dc00d02e2002c19f877700320fac3bc83df023d005600d8014804f009c376401b8016023200ac00d001e1bb427a8023021e00543a68b270cd625fc3d086c1108e04f406e87dd0c52191a00ac01b0dd209b408c8015004e00ac087800b005a0ec40ca402d801a25fc365888d0d82011c23587d3057a0a0200ac027005a00543aa402d8c5211541694015801a25fc360826d021e11ac15e801512e900ae005802b01120742013c00d09ea037200dc0130e02003401684f500160adc00d810f004d00b6009800b00a60744029810f00160bbc013874b014207fc0378a3c804f00342d68a99057a1c12011c00b0391006e3a4801b07d61d2a00dc5cd0736269c5d986c2801f184c005c00b005a006c038801b001e046401186ed004e00bc1ab40278a36002c0d4829911aa01ec2e383030b46035444e402386860ea43768023004e00be00684f512fe00a647386ca804f00342d683db01c9008e00582a501760a640a880d51249003e006800f12fd006e5dc86e517121fcc0054001853200bc16082c30001006601a800c80171c04006802700360aec011803315e2003400c828f057614f400586f7083a0ae427a89ae8047009c00d800d04d2002c27a80230dd2244415c83c68047003412c813f03d60ae4580401b804e00a4006801b09ea16b400c85c90d860944006885300660064216810f001600dc37b841d0342) (ReplayFast.packedGroup 4 0x2000c002800f00222ce455040038006002400686cb0cae001c2bc4009800e0022000c003000200440a48237041a003c16740038016003c00885c90d96195c0018578800b001455d400d92fe0032000c669000100462d6800c801f13d40064009800a1d1a001c00307aa003400084f50b5a172437686c1108e06240e740038dee002c0068003000e13d42d6891a800f291c0004003801a00440078003086205ec4b78147001a0004007843103d20f040a282d300120eec5ef812b01a6286c0b7800709ea25bc0c3800b0b5a03f40ab838708ce27740d281ad03e224e4340804c80071ba4000800d0402004c37a801500061e5c1ef818880070004006800f081a002c376800304021bd419f84f50b5a172436188530d82212c0c585ef0ade16242688b26802b00340008201025a1bd2009c0130019003e0068011001e1ba2009c4f50b5a172436088470476161a008c17118621b2c32b85790015003e006800107e2080437a400196f61b94006800b002a000415680eb001e09241c681730dd100060008bb9001e004400940159772000401280128023052405d823f04ee23b416d4001801a16cc37280110002002c07582ad09ea07c448f4001801a0044372800b1712))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2481797 : (runProg 6 (evenMask 217) (s2481797,get4 s2481797 0) p2481797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h28 h44 h58 h64 h74 h94 h120 h122 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u56 := (R (R u3 Z3931 3) u120 120)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s2481797 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1225,(R u101 Z2311 101),Z3211⟩,⟨Z538,Z1487,Z2476,Z3619⟩,⟨Z796,Z1641,(R u56 Z2660 56),(R u3 Z3935 3)⟩,⟨Z1000,Z1957,(R (R u56 Z2885 56) u64 64),Z4029⟩⟩,⟨⟨Z183,(R u121 Z1277 121),Z2351,Z3263⟩,⟨Z626,Z1507,(R u121 Z2525 121),Z3776⟩,⟨(R u65 Z854 65),Z1750,(R u101 Z2732 101),Z3959⟩,⟨Z1053,(R u121 Z2102 121),(R u121 Z2942 121),Z4057⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1364 u11 11) u28 28),Z2375,Z3376⟩,⟨Z680,Z1557,(R Z2589 u122 122),Z3858⟩,⟨Z904,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2771,Z3981⟩,⟨Z1108,(R (R (R Z2169 u74 74) u108 108) u122 122),(R u121 Z3038 121),Z4107⟩⟩,⟨⟨(R u65 Z430 65),Z1425,Z2424,Z3568⟩,⟨(R u71 Z748 71),Z1595,Z2641,Z3883⟩,⟨Z952,(R u101 Z1891 101),(R u56 Z2811 56),Z4005⟩,⟨(R u71 Z1171 71),(R u44 Z2232 44),(R u121 Z3143 121),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1233 u120 120),(R u101 Z2322 101),(R Z3235 u64 64)⟩,⟨(R Z545 u67 67),(R Z1494 u94 94),(R Z2484 u108 108),Z3661⟩,⟨Z800,Z1652,(R u60 (R u56 Z2665 56) 60),Z3941⟩,⟨Z1012,Z2048,(R u57 Z2923 57),Z4035⟩⟩,⟨⟨Z187,(R (R Z1310 u28 28) u58 58),Z2361,Z3306⟩,⟨Z632,Z1512,Z2545,Z3784⟩,⟨Z877,Z1754,(R u101 Z2742 101),Z3963⟩,⟨Z1062,Z2117,Z2999,Z4063⟩⟩,⟨⟨(R u71 Z330 71),Z1373,Z2379,Z3447⟩,⟨(R (R Z699 u74 74) u94 94),Z1581,Z2594,Z3862⟩,⟨Z908,Z1850,Z2796,Z3987⟩,⟨Z1121,(R Z2217 u108 108),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4113⟩⟩,⟨⟨Z456,Z1432,Z2435,Z3575⟩,⟨Z758,Z1603,Z2645,(R u3 Z3899 3)⟩,⟨(R Z964 u67 67),Z1905,Z2850,Z4011⟩,⟨Z1177,(R u44 Z2236 44),Z3158,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z1242 57),Z2335,Z3246⟩,⟨(R Z593 u74 74),(R Z1498 u94 94),Z2488,Z3670⟩,⟨Z804,(R Z1656 u94 94),Z2677,Z3945⟩,⟨Z1019,(R (R Z2058 u103 103) u120 120),(R (R u57 Z2929 57) u58 58),Z4043⟩⟩,⟨⟨Z284,(R (R Z1336 u94 94) u122 122),Z2367,(R (R Z3316 u120 120) u124 124)⟩,⟨(R Z646 u69 69),Z1516,(R Z2563 u58 58),Z3826⟩,⟨Z892,Z1758,(R u56 Z2755 56),Z3971⟩,⟨(R Z1072 u69 69),(R u44 Z2132 44),(R u60 (R u57 Z3003 57) 60),Z4071⟩⟩,⟨⟨(R u71 Z366 71),Z1389,Z2388,Z3509⟩,⟨(R (R Z704 u74 74) u94 94),Z1585,(R (R Z2618 u19 19) u35 35),Z3874⟩,⟨Z912,Z1857,(R Z2800 u120 120),Z3993⟩,⟨(R Z1127 u94 94),(R Z2221 u108 108),(R u57 Z3111 57),Z4135⟩⟩,⟨⟨Z520,(R Z1443 u124 124),(R u44 Z2442 44),Z3596⟩,⟨(R (R Z780 u8 8) u15 15),(R (R Z1628 u28 28) u64 64),(R u60 Z2649 60),(R u3 Z3907 3)⟩,⟨Z970,(R u101 Z1933 101),(R (R Z2857 u103 103) u120 120),Z4017⟩,⟨(R u56 Z1197 56),(R u60 (R u44 Z2240 44) 60),(R Z3183 u58 58),Z4161⟩⟩⟩,⟨⟨⟨Z179,(R u121 Z1270 121),Z2345,Z3259⟩,⟨(R Z597 u108 108),Z1503,(R (R Z2511 u17 17) u33 33),Z3752⟩,⟨(R u65 Z845 65),Z1726,(R (R Z2698 u120 120) u124 124),Z3953⟩,⟨Z1023,(R u57 Z2067 57),(R u121 Z2938 121),Z4049⟩⟩,⟨⟨Z290,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2371,Z3333⟩,⟨Z653,Z1520,Z2579,Z3830⟩,⟨Z899,(R Z1763 u97 97),(R u56 Z2766 56),Z3975⟩,⟨Z1087,(R (R Z2164 u108 108) u122 122),(R u57 Z3014 57),Z4077⟩⟩,⟨⟨(R u71 Z370 71),Z1393,Z2414,Z3522⟩,⟨(R u71 Z740 71),Z1590,Z2630,Z3879⟩,⟨Z945,(R Z1868 u108 108),(R Z2805 u120 120),Z3999⟩,⟨(R u71 Z1163 71),(R u44 Z2228 44),(R u121 Z3136 121),Z4141⟩⟩,⟨⟨Z526,Z1447,Z2463,Z3614⟩,⟨Z790,(R (R Z1632 u28 28) u64 64),(R u60 Z2655 60),(R u3 Z3923 3)⟩,⟨(R (R (R Z995 u4 4) u19 19) u28 28),(R u101 Z1938 101),(R u56 Z2872 56),Z4025⟩,⟨Z1213,(R u37 Z2291 37),(R (R Z3206 u94 94) u122 122),Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1230 u120 120),(R u101 Z2313 101),(R Z3232 u64 64)⟩,⟨(R Z540 u67 67),Z1489,Z2477,Z3620⟩,⟨Z797,Z1642,(R u60 Z2661 60),(R u3 Z3937 3)⟩,⟨Z1004,Z2011,(R u57 Z2919 57),Z4032⟩⟩,⟨⟨Z184,(R u121 Z1279 121),Z2356,Z3293⟩,⟨Z628,Z1509,(R u121 Z2529 121),Z3778⟩,⟨Z859,Z1751,(R u101 Z2734 101),Z3960⟩,⟨Z1054,(R u121 Z2106 121),(R u121 Z2943 121),Z4058⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1365 u11 11) u19 19) u28 28),Z2376,Z3415⟩,⟨Z682,Z1560,Z2590,Z3859⟩,⟨Z905,Z1818,Z2784,Z3982⟩,⟨Z1109,Z2170,(R u121 Z3039 121),Z4108⟩⟩,⟨⟨(R u65 Z431 65),Z1426,(R Z2430 u103 103),Z3570⟩,⟨(R u71 Z749 71),Z1597,Z2642,Z3886⟩,⟨Z954,(R u101 Z1892 101),Z2843,Z4008⟩,⟨(R u71 Z1172 71),(R u60 (R u44 Z2233 44) 60),(R u121 Z3144 121),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1234 u120 120),Z2325,(R Z3236 u64 64)⟩,⟨Z546,(R Z1495 u94 94),Z2485,Z3663⟩,⟨Z801,(R Z1653 u94 94),(R u56 Z2666 56),Z3942⟩,⟨Z1014,Z2050,(R u57 Z2925 57),Z4038⟩⟩,⟨⟨(R Z189 u67 67),(R (R Z1311 u28 28) u58 58),Z2362,(R (R Z3311 u120 120) u124 124)⟩,⟨Z635,Z1513,Z2551,Z3792⟩,⟨Z879,Z1755,Z2748,Z3964⟩,⟨Z1064,(R u44 Z2121 44),(R u60 (R u57 Z3000 57) 60),Z4064⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1375,Z2380,Z3458⟩,⟨(R (R Z701 u74 74) u94 94),Z1582,Z2595,Z3864⟩,⟨Z909,Z1851,Z2797,Z3990⟩,⟨(R Z1123 u94 94),(R Z2218 u108 108),Z3105,Z4132⟩⟩,⟨⟨Z459,Z1434,(R u44 Z2436 44),Z3579⟩,⟨Z770,Z1604,Z2646,(R u3 Z3901 3)⟩,⟨(R Z966 u67 67),(R u37 Z1906 37),(R (R Z2853 u103 103) u120 120),Z4012⟩,⟨Z1182,(R u60 (R u44 Z2237 44) 60),(R (R Z3179 u58 58) u64 64),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u57 Z1248 57),Z2339,Z3247⟩,⟨(R (R Z594 u74 74) u108 108),Z1499,(R u57 Z2490 57),Z3691⟩,⟨Z808,Z1657,Z2683,Z3948⟩,⟨Z1020,(R (R Z2060 u103 103) u120 120),(R u121 Z2935 121),Z4044⟩⟩,⟨⟨Z285,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2368,Z3318⟩,⟨(R Z647 u69 69),Z1517,(R Z2565 u58 58),Z3827⟩,⟨Z894,(R Z1760 u97 97),Z2758,Z3972⟩,⟨(R Z1073 u69 69),Z2135,(R u57 Z3010 57),Z4072⟩⟩,⟨⟨(R u71 Z367 71),Z1390,(R (R Z2404 u15 15) u39 39),Z3510⟩,⟨(R u71 Z733 71),Z1586,(R (R Z2619 u19 19) u35 35),Z3875⟩,⟨Z913,(R Z1865 u108 108),(R Z2801 u120 120),Z3994⟩,⟨(R Z1128 u94 94),(R u44 Z2224 44),(R u57 Z3112 57),Z4138⟩⟩,⟨⟨Z522,(R Z1444 u124 124),Z2444,Z3602⟩,⟨Z785,(R (R Z1629 u28 28) u64 64),Z2651,(R u3 Z3909 3)⟩,⟨(R (R (R Z991 u4 4) u19 19) u28 28),(R u101 Z1934 101),(R u56 Z2860 56),Z4018⟩,⟨(R u56 Z1200 56),(R u60 (R u44 Z2242 44) 60),(R (R Z3184 u58 58) u64 64),Z4167⟩⟩⟩,⟨⟨⟨Z180,(R u121 Z1271 121),Z2346,Z3260⟩,⟨(R (R Z598 u74 74) u108 108),Z1504,(R u121 Z2516 121),Z3756⟩,⟨(R u65 Z847 65),Z1729,(R (R Z2699 u120 120) u124 124),Z3954⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R u121 Z2093 121),(R u121 Z2939 121),Z4050⟩⟩,⟨⟨Z291,Z1341,Z2372,Z3335⟩,⟨Z659,Z1521,Z2580,Z3833⟩,⟨Z901,Z1799,(R u56 Z2767 56),Z3978⟩,⟨Z1094,(R (R (R Z2166 u74 74) u108 108) u122 122),(R u57 Z3015 57),Z4078⟩⟩,⟨⟨Z386,Z1421,Z2415,Z3563⟩,⟨(R u71 Z742 71),Z1591,Z2633,Z3880⟩,⟨Z947,(R Z1869 u108 108),Z2806,Z4000⟩,⟨(R u71 Z1165 71),(R u60 (R u44 Z2229 44) 60),(R u121 Z3137 121),Z4142⟩⟩,⟨⟨Z529,Z1469,Z2464,Z3615⟩,⟨Z791,Z1637,(R u60 Z2656 60),(R u3 Z3925 3)⟩,⟨(R (R Z996 u4 4) u28 28),(R u101 Z1939 101),(R (R u56 Z2880 56) u64 64),Z4026⟩,⟨Z1219,(R u101 Z2304 101),(R (R Z3207 u94 94) u122 122),Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1231 u120 120),(R u101 Z2317 101),(R Z3233 u64 64)⟩,⟨(R Z541 u67 67),Z1490,(R Z2482 u108 108),Z3632⟩,⟨Z798,Z1650,(R u60 Z2662 60),Z3939⟩,⟨Z1009,(R u56 Z2028 56),(R u57 Z2920 57),Z4033⟩⟩,⟨⟨Z185,(R u121 Z1280 121),Z2358,Z3294⟩,⟨Z629,Z1510,(R u121 Z2532 121),Z3780⟩,⟨Z864,Z1752,(R u101 Z2736 101),Z3961⟩,⟨Z1056,(R u121 Z2109 121),(R u121 Z2944 121),Z4059⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1366 u11 11) u19 19) u28 28),Z2377,Z3417⟩,⟨Z687,Z1566,(R Z2591 u122 122),Z3860⟩,⟨Z906,Z1845,Z2786,Z3983⟩,⟨Z1112,Z2207,(R u121 Z3040 121),Z4109⟩⟩,⟨⟨(R Z436 u74 74),Z1428,(R Z2432 u103 103),Z3572⟩,⟨(R u71 Z751 71),Z1598,Z2643,(R u3 Z3895 3)⟩,⟨Z958,(R u101 Z1901 101),Z2845,Z4009⟩,⟨(R u71 Z1174 71),(R u44 Z2234 44),(R u121 Z3149 121),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1235,Z2329,Z3240⟩,⟨Z577,(R Z1496 u94 94),(R Z2486 u108 108),Z3665⟩,⟨Z802,(R Z1654 u94 94),(R u60 Z2667 60),Z3943⟩,⟨Z1017,Z2052,(R u57 Z2927 57),Z4041⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z1312 u28 28) u58 58),Z2365,(R (R Z3312 u120 120) u124 124)⟩,⟨Z637,Z1514,Z2554,Z3805⟩,⟨Z882,Z1756,Z2753,Z3965⟩,⟨Z1067,(R u44 Z2128 44),(R u60 (R u57 Z3001 57) 60),Z4067⟩⟩,⟨⟨(R u71 Z361 71),Z1384,Z2381,Z3475⟩,⟨(R Z702 u94 94),Z1583,(R Z2615 u35 35),Z3868⟩,⟨Z910,Z1854,Z2798,Z3991⟩,⟨(R Z1124 u94 94),(R Z2219 u108 108),(R u57 Z3106 57),Z4133⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1437,Z2439,Z3589⟩,⟨Z774,Z1605,Z2647,(R u3 Z3903 3)⟩,⟨(R Z967 u67 67),(R u37 Z1910 37),(R (R Z2855 u103 103) u120 120),Z4015⟩,⟨Z1193,(R u44 Z2238 44),(R (R Z3180 u58 58) u64 64),Z4157⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R u121 Z1265 121),Z2341,Z3253⟩,⟨(R (R Z595 u74 74) u108 108),Z1501,(R u57 Z2493 57),Z3710⟩,⟨(R u65 Z840 65),(R Z1658 u94 94),Z2689,Z3951⟩,⟨Z1021,(R (R Z2061 u103 103) u120 120),(R u121 Z2936 121),Z4045⟩⟩,⟨⟨Z287,(R (R Z1338 u74 74) u122 122),Z2369,Z3324⟩,⟨(R Z651 u69 69),Z1518,(R Z2566 u58 58),Z3828⟩,⟨Z895,(R Z1761 u97 97),Z2762,Z3973⟩,⟨(R Z1075 u69 69),(R Z2142 u58 58),(R u57 Z3011 57),Z4073⟩⟩,⟨⟨(R u71 Z368 71),Z1391,Z2409,Z3512⟩,⟨(R u71 Z736 71),Z1588,Z2626,Z3876⟩,⟨Z916,(R Z1866 u108 108),(R Z2802 u120 120),Z3997⟩,⟨(R u71 Z1158 71),(R u60 (R u44 Z2226 44) 60),(R u57 Z3118 57),Z4139⟩⟩,⟨⟨Z523,(R Z1445 u124 124),(R u44 Z2446 44),Z3604⟩,⟨Z787,(R Z1630 u64 64),(R u60 (R u56 Z2652 56) 60),(R u3 Z3915 3)⟩,⟨(R (R Z992 u19 19) u28 28),(R u101 Z1936 101),(R u56 Z2863 56),Z4019⟩,⟨Z1209,(R u60 (R u44 Z2243 44) 60),Z3198,Z1209⟩⟩⟩,⟨⟨⟨Z181,(R u121 Z1274 121),Z2348,Z3261⟩,⟨Z599,Z1505,(R u121 Z2519 121),Z3773⟩,⟨(R u65 Z849 65),(R (R Z1734 u2 2) u33 33),Z2722,Z3955⟩,⟨Z1050,(R u121 Z2096 121),(R u121 Z2940 121),Z4053⟩⟩,⟨⟨Z293,(R (R (R Z1362 u11 11) u19 19) u28 28),Z2373,Z3339⟩,⟨Z675,Z1553,Z2586,Z3837⟩,⟨Z902,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u56 Z2768 56),Z3979⟩,⟨Z1103,(R (R (R Z2167 u74 74) u108 108) u122 122),(R u121 Z3036 121),Z4105⟩⟩,⟨⟨(R u65 Z424 65),Z1422,Z2418,Z3564⟩,⟨(R u71 Z745 71),Z1592,Z2636,Z3881⟩,⟨Z948,(R Z1870 u108 108),(R u56 Z2807 56),Z4001⟩,⟨(R u71 Z1167 71),(R u44 Z2230 44),(R u121 Z3138 121),Z4145⟩⟩,⟨⟨Z531,Z1470,Z2465,Z3616⟩,⟨Z794,Z1638,(R u60 (R u56 Z2658 56) 60),(R u3 Z3927 3)⟩,⟨Z997,(R u101 Z1940 101),(R (R u56 Z2881 56) u64 64),Z4027⟩,⟨Z1220,(R u101 Z2307 101),(R (R Z3209 u94 94) u122 122),Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1232 u120 120),(R u101 Z2320 101),(R Z3234 u64 64)⟩,⟨(R Z544 u67 67),Z1493,(R Z2483 u108 108),Z3635⟩,⟨Z799,Z1651,(R u60 (R u56 Z2664 56) 60),Z3940⟩,⟨Z1011,(R (R Z2033 u8 8) u39 39),(R u57 Z2922 57),Z4034⟩⟩,⟨⟨Z186,Z1288,Z2359,Z3300⟩,⟨Z631,Z1511,Z2541,Z3783⟩,⟨Z875,Z1753,(R u101 Z2740 101),Z3962⟩,⟨Z1058,(R Z2112 u97 97),(R (R u121 Z2945 121) u122 122),Z4060⟩⟩,⟨⟨(R u71 Z321 71),Z1372,Z2378,Z3420⟩,⟨Z693,Z1580,(R Z2592 u122 122),Z3861⟩,⟨Z907,Z1847,Z2788,Z3984⟩,⟨Z1115,Z2214,(R u121 Z3041 121),Z4112⟩⟩,⟨⟨Z452,Z1431,(R Z2434 u103 103),Z3574⟩,⟨Z754,Z1600,Z2644,(R u3 Z3897 3)⟩,⟨Z961,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2847,Z4010⟩,⟨(R u71 Z1175 71),(R u60 (R u44 Z2235 44) 60),(R u121 Z3150 121),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1239 57),Z2332,Z3245⟩,⟨Z578,(R Z1497 u94 94),(R Z2487 u108 108),Z3666⟩,⟨Z803,(R Z1655 u94 94),Z2676,Z3944⟩,⟨Z1018,Z2055,(R u57 Z2928 57),Z4042⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R (R Z1314 u28 28) u58 58),Z2366,(R (R Z3315 u120 120) u124 124)⟩,⟨Z644,Z1515,(R Z2562 u58 58),Z3823⟩,⟨Z891,Z1757,(R u56 Z2754 56),Z3968⟩,⟨(R Z1070 u69 69),(R u44 Z2130 44),(R u60 (R u57 Z3002 57) 60),Z4070⟩⟩,⟨⟨(R u71 Z365 71),Z1388,Z2382,Z3508⟩,⟨(R (R Z703 u74 74) u94 94),Z1584,(R Z2616 u19 19),Z3873⟩,⟨Z911,Z1856,Z2799,Z3992⟩,⟨(R Z1126 u94 94),(R Z2220 u108 108),(R u57 Z3110 57),Z4134⟩⟩,⟨⟨(R (R Z464 u2 2) u9 9),(R Z1442 u124 124),(R u44 Z2440 44),Z3591⟩,⟨Z777,Z1606,(R u56 Z2648 56),(R u3 Z3905 3)⟩,⟨(R Z968 u67 67),(R u101 Z1932 101),(R (R Z2856 u103 103) u120 120),Z4016⟩,⟨(R u56 Z1195 56),(R u60 (R u44 Z2239 44) 60),(R (R Z3181 u58 58) u64 64),Z4160⟩⟩⟩,⟨⟨⟨Z178,(R u121 Z1268 121),Z2343,Z3258⟩,⟨(R (R Z596 u74 74) u108 108),Z1502,(R u57 Z2499 57),Z3746⟩,⟨(R u65 Z843 65),Z1712,(R (R Z2695 u120 120) u124 124),Z3952⟩,⟨Z1022,Z2064,(R u121 Z2937 121),Z4048⟩⟩,⟨⟨Z288,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2370,Z3328⟩,⟨Z652,Z1519,(R Z2567 u58 58),Z3829⟩,⟨Z897,(R Z1762 u97 97),(R u56 Z2764 56),Z3974⟩,⟨Z1076,Z2148,(R u57 Z3012 57),Z4074⟩⟩,⟨⟨(R u71 Z369 71),Z1392,Z2411,Z3515⟩,⟨(R u71 Z739 71),Z1589,Z2627,Z3877⟩,⟨Z944,Z1867,(R Z2803 u120 120),Z3998⟩,⟨(R u71 Z1161 71),(R u44 Z2227 44),(R u121 Z3132 121),Z4140⟩⟩,⟨⟨Z525,(R Z1446 u124 124),(R u44 Z2448 44),Z3613⟩,⟨Z788,(R (R Z1631 u28 28) u64 64),(R u56 Z2654 56),(R u3 Z3921 3)⟩,⟨(R (R (R Z994 u4 4) u19 19) u28 28),(R u101 Z1937 101),(R u56 Z2866 56),Z4022⟩,⟨Z1210,(R u37 Z2278 37),(R Z3205 u122 122),Z1210⟩⟩⟩,⟨⟨⟨Z182,(R u121 Z1276 121),Z2349,Z3262⟩,⟨(R (R (R Z621 u5 5) u9 9) u15 15),Z1506,(R u121 Z2523 121),Z3775⟩,⟨(R u65 Z851 65),Z1749,(R u101 Z2729 101),Z3958⟩,⟨Z1051,(R u121 Z2100 121),(R u121 Z2941 121),Z4056⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1363 u19 19) u28 28),Z2374,Z3341⟩,⟨Z676,Z1554,(R Z2588 u122 122),Z3854⟩,⟨Z903,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2770,Z3980⟩,⟨Z1105,(R (R Z2168 u74 74) u122 122),(R u121 Z3037 121),Z4106⟩⟩,⟨⟨(R u65 Z427 65),Z1423,Z2420,Z3566⟩,⟨(R u71 Z746 71),Z1594,Z2639,Z3882⟩,⟨Z950,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 Z2808 56),Z4002⟩,⟨(R u71 Z1169 71),(R u60 (R u44 Z2231 44) 60),(R u121 Z3142 121),Z4146⟩⟩,⟨⟨Z535,Z1485,Z2475,Z3617⟩,⟨Z795,Z1639,(R u56 Z2659 56),(R u3 Z3929 3)⟩,⟨Z999,(R u101 Z1941 101),(R (R u56 Z2884 56) u64 64),Z4028⟩,⟨Z1222,(R u101 Z2310 101),(R (R Z3210 u94 94) u122 122),Z1222⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2481797 ok2481797)
