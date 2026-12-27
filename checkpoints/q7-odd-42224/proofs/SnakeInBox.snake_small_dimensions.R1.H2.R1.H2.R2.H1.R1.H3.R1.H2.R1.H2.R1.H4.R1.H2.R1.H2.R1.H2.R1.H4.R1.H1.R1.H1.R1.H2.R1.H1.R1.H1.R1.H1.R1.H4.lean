import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (lf 10920688686960707141640) (lf 14295916691) (lf 679987)) (node (node (lf 1695889) (lf 13892911144) (lf 1695889) (lf 1695889)) (lf 132503030800529) (lf 68725718605909) (lf 141304224768189)) (node (node (lf 47832447000599) (lf 16644595832) (lf 47832447000599) (lf 47832447000599)) (lf 67623924883483) (lf 1062975421309026468) (lf 3522841)) (node (lf 53328528744465) (lf 12027664488512300269574) (lf 7315742821) (lf 3244369))) (node (node (node (lf 872488965) (lf 12214255623) (lf 872488965) (lf 872488965)) (lf 1400875) (lf 990909030104334484) (lf 8121147479)) (node (node (lf 82209907429036952849055752) (lf 117659824472116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12148170899) (lf 139103322218709) (lf 1720442135784570974)) (node (node (lf 1261025489527685140) (lf 16912449615) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 516155) (lf 9076870068535266164902) (lf 3424553)) (node (lf 12013887651) (lf 1794253) (lf 139104396091597) (lf 3277151))) (node (node (node (lf 188423) (lf 15301640199) (lf 188423) (lf 188423)) (lf 1351139265060618252) (lf 1843415) (lf 206716307161192)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (lf 846777897163571348) (lf 1843297) (lf 3219847)) (node (node (lf 6241394715) (lf 126458870415456) (lf 6241394715) (lf 6241394715)) (lf 105015575691422) (lf 15638257893) (lf 3408183)) (node (lf 55528894275589) (lf 14832771277) (lf 132507192058031) (lf 3424615))) (node (node (node (lf 11342520453) (lf 10201194520) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 1794139) (lf 1007707)) (node (node (lf 5704425477) (lf 1695811) (lf 5704425477) (lf 5704425477)) (lf 9076653869361651925142) (lf 15772459235) (lf 3211535)) (node (lf 6375858207) (lf 1859779) (lf 16175145129) (lf 3547567)) (node (lf 56628540153895) (lf 53331750395921) (lf 141303419314353) (lf 3424627)))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 8043744303020015894674) (lf 2023635)) (node (node (lf 1695903) (lf 125355600674856) (lf 1695903) (lf 1695903)) (lf 3691421747) (lf 68725987057749) (lf 141304224522429)) (node (node (lf 84023517438318590189256710) (lf 14228774996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105016045559979) (lf 61029942616103) (lf 3391773)) (node (lf 123156108132496) (lf 1630405) (lf 7584194661) (lf 3391829))) (node (node (node (lf 4630618117) (lf 1597447) (lf 4630618117) (lf 4630618117)) (lf 10994736881380318601250) (lf 12618104422856248672326) (lf 974903)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (lf 12550824099) (lf 1135030266232520908) (lf 1720439936224313406)) (node (node (lf 10268893333) (lf 125358553464916) (lf 10268893333) (lf 10268893333)) (lf 516143) (lf 66527500755045) (lf 3391789)) (node (lf 29139809902627) (lf 1794243) (lf 1135039063399416012) (lf 3375457))) (node (node (node (lf 1237127) (lf 16107044871) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 1761433) (lf 17249018103)) (node (node (lf 29138736029715) (lf 12482797626) (lf 29138736029715) (lf 29138736029715)) (lf 1499191) (lf 1585320401457348640) (lf 3326211)) (node (node (lf 1279039888104259596) (lf 126459138850916) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 21475344416) (lf 132506789404841) (lf 3522871)) (node (lf 99517145063557) (lf 8707854109071898083468) (lf 62129856946225) (lf 3211631))) (node (node (node (lf 139277) (lf 123155503644696) (lf 139277) (lf 139277)) (lf 401455) (lf 8255135771) (lf 16980599019)) (node (node (lf 117110136283283) (lf 14228676692) (lf 117110136283283) (lf 117110136283283)) (lf 101717107974313) (lf 1876069) (lf 3326223)) (node (lf 12819095703) (lf 11953868503918561476612) (lf 7449960547) (lf 3211591)) (node (lf 100616656707747) (lf 12396716465226540220432) (lf 9445818464107209818288) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (lf 101716168335497) (lf 1531274456545771540) (lf 2056371)) (node (node (lf 3288473613) (lf 138549740404776) (lf 3288473613) (lf 3288473613)) (lf 3959873587) (lf 8389402717) (lf 1153060609606779068)) (node (node (lf 100615985488019) (lf 15034081376) (lf 100615985488019) (lf 100615985488019)) (lf 9224218816401005428890) (lf 108203214782563847118798886) (lf 3522845)) (node (lf 2885984291) (lf 1044949476048404616) (lf 8389501029) (lf 3359063))) (node (node (node (lf 10000343173) (lf 1105999) (lf 10000343173) (lf 10000343173)) (lf 3288686629) (lf 14430134423) (lf 16712130791)) (node (node (lf 3422740499) (lf 12214362166) (lf 3422740499) (lf 3422740499)) (lf 169328347856932) (lf 6510338135) (lf 141304224686305)) (node (node (lf 1269787) (lf 138552693194836) (lf 1269787) (lf 1269787)) (lf 4228341815) (lf 66527500754985) (lf 3457327)) (node (lf 3557105701) (lf 5436448837) (lf 7584211051) (lf 3490145))) (node (node (node (lf 13745036271621) (lf 16912449543) (lf 13745036271621) (lf 13745036271621)) (lf 7449600047) (lf 2040021) (lf 16712016057)) (node (node (lf 46732801122323) (lf 116560715481146) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579116744491030) (lf 9445746397716005126304) (lf 3482023)) (node (node (lf 1279072873855746060) (lf 131956831289446) (lf 1279072873855746060) (lf 1279072873855746060)) (lf 1597507) (lf 136905372803301) (lf 3522875)) (node (lf 810740302977712260) (lf 778319) (lf 13577312605488510992464) (lf 3375473))) (node (node (node (lf 385041) (lf 136349643374616) (lf 385041) (lf 385041)) (lf 3288670225) (lf 14967070931) (lf 16846119099)) (node (node (lf 810731505810817156) (lf 15033983072) (lf 810731505810817156) (lf 810731505810817156)) (lf 136901614297257) (lf 107598382910851810972958756) (lf 3227927)) (node (lf 2214846489) (lf 15369674949) (lf 15906726059) (lf 3162443)) (node (lf 127005875298467) (lf 1728595) (lf 974947) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 11274616839) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 14295916741) (lf 1126035161941164210)) (node (node (lf 5435957257) (lf 13087703092) (lf 5435957257) (lf 5435957257)) (lf 3959840787) (lf 8389369933) (lf 8255299647)) (node (node (lf 1253401) (lf 16107044943) (lf 1253401) (lf 1253401)) (lf 16912982202) (lf 9076870068535266394310) (lf 3260711)) (node (lf 11208532131) (lf 876635) (lf 139104396091627) (lf 3359067))) (node (node (node (lf 13221666949) (lf 14362001415) (lf 13221666949) (lf 13221666949)) (lf 7315267621) (lf 15101255893) (lf 16577781943)) (node (node (lf 14161191059) (lf 116560447045686) (lf 14161191059) (lf 14161191059)) (lf 103916265447589) (lf 6376054815) (lf 141304157569248)) (node (node (lf 10404369013426501148690) (lf 131955757547606) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228309023) (lf 66528037642281) (lf 3473717)) (node (lf 55528894308389) (lf 7315497029) (lf 7449960495) (lf 3424613))) (node (node (node (lf 9739988966106397196292) (lf 100065759117336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040468655) (lf 1843353) (lf 8389615723)) (node (node (lf 29138736029701) (lf 126456320278586) (lf 29138736029701) (lf 29138736029701)) (lf 93696104730988573316399126) (lf 6778806307) (lf 3178761)) (node (node (lf 6375612447) (lf 138554572243056) (lf 6375612447) (lf 6375612447)) (lf 811075) (lf 136904835899561) (lf 3440961)) (node (lf 30239321546787) (lf 1827023) (lf 141303419363565) (lf 3482023))) (node (node (node (lf 9961593105864873607174) (lf 102265856147496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288670225) (lf 1810525) (lf 208915598884956)) (node (node (lf 30238247673875) (lf 15436636262) (lf 30238247673875) (lf 30238247673875)) (lf 1116994424628641944) (lf 130307497435301) (lf 3408153)) (node (lf 270353) (lf 125907840311429) (lf 1941613) (lf 3342667)) (node (lf 1384489) (lf 6107619411) (lf 1007699) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (lf 10920940892388331929636) (lf 14698602707) (lf 13651140118577370775602)) (node (node (lf 1302663) (lf 116559507521576) (lf 1302663) (lf 1302663)) (lf 97318457376912) (lf 6241869909) (lf 139105067180253)) (node (node (lf 47832446984211) (lf 16912449603) (lf 47832446984211) (lf 47832446984211)) (lf 11584834533905444192282) (lf 1062977070777794724) (lf 3195163)) (node (lf 6509830169) (lf 12027736546106338197510) (lf 8389501035) (lf 3342673))) (node (node (node (lf 1409359877) (lf 12214919222) (lf 1409359877) (lf 1409359877)) (lf 3959808043) (lf 1761367) (lf 8121147447)) (node (node (lf 11879456905) (lf 123157382692916) (lf 11879456905) (lf 11879456905)) (lf 12550856883) (lf 139103322218701) (lf 1720442135784570942)) (node (node (lf 1261021641035644936) (lf 16913129596) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228309039) (lf 9076870067985174806694) (lf 3457321)) (node (lf 8338730055520019054755) (lf 1925325) (lf 139104127590605) (lf 3293535))) (node (node (node (lf 319495) (lf 15301927012) (lf 319495) (lf 319495)) (lf 1351139265060569100) (lf 16711950551) (lf 25233924214)) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828761849185206420) (lf 53332690051105) (lf 3227907)) (node (node (lf 6241345549) (lf 131956428636256) (lf 6241345549) (lf 6241345549)) (lf 4228259873) (lf 128108608659625) (lf 3424567)) (node (lf 99517145063587) (lf 14832738501) (lf 1080995317913600174) (lf 3457383))) (node (node (node (lf 11342585993) (lf 13892780056) (lf 11342585993) (lf 11342585993)) (lf 16040452263) (lf 6376104027) (lf 1007675)) (node (node (lf 5704687637) (lf 1597519) (lf 5704687637) (lf 5704687637)) (lf 9076626847213796245654) (lf 15369789603) (lf 3244303)) (node (lf 12819112095) (lf 1613893) (lf 16712016041) (lf 3178821)) (node (lf 88858040197222780681601030) (lf 62128917192721) (lf 9445818464107210014928) (lf 3539315)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (lf 92919941079177) (lf 1744981) (lf 2023603)) (node (node (lf 1695919) (lf 126455112319016) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 6510321749) (lf 139104127525053)) (node (node (lf 84023517546408279781031942) (lf 14362001487) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 138001528627387) (lf 61029808365607) (lf 3440925)) (node (lf 123156108083344) (lf 1712327) (lf 68727060930637) (lf 3424597))) (node (node (node (lf 2483200005) (lf 1105987) (lf 2483200005) (lf 2483200005)) (lf 128654538793122) (lf 12618104422856248672278) (lf 7986798679)) (node (node (lf 1812111379) (lf 136351522422836) (lf 1812111379) (lf 1812111379)) (lf 12550824083) (lf 1826911) (lf 14093861976347205419070)) (node (node (lf 10268893321) (lf 126458065109076) (lf 10268893321) (lf 10268893321)) (lf 516127) (lf 57731273498665) (lf 3440941)) (node (lf 55528088969251) (lf 1925315) (lf 1135037413930598604) (lf 3408225))) (node (node (node (lf 1368199) (lf 16107233392) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 16711868569) (lf 17249018089)) (node (node (lf 46730922074131) (lf 13087752250) (lf 46730922074131) (lf 46730922074131)) (lf 30239992635415) (lf 1585320401457250336) (lf 3350935)) (node (node (lf 1279072873855795220) (lf 131956697071716) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 175926021586976) (lf 16712016103) (lf 3359035)) (node (lf 125906229469349) (lf 1695823) (lf 62129856913457) (lf 3285391))) (node (node (node (lf 106501) (lf 125354526933016) (lf 106501) (lf 106501)) (lf 3288719401) (lf 104576584825608357357961242) (lf 16980599003)) (node (node (lf 99516071190661) (lf 14362001475) (lf 99516071190661) (lf 99516071190661)) (lf 101717107974297) (lf 59930162274341) (lf 3490065)) (node (lf 1318945) (lf 11953940561512599404548) (lf 7449960491) (lf 3227975)) (node (lf 127004935774371) (lf 16174948557) (lf 9445818464106941382832) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (lf 128105521160359) (lf 1531270608053633044) (lf 1859795)) (node (node (lf 5435957261) (lf 100067638165556) (lf 5435957261) (lf 5435957261)) (lf 3691405347) (lf 68725718556749) (lf 1139548160517701820)) (node (node (lf 118209782145171) (lf 15302516836) (lf 118209782145171) (lf 118209782145171)) (lf 9224227823600260169882) (lf 108203214755541699262988326) (lf 3391779)) (node (lf 3422855203) (lf 647245) (lf 7315693645) (lf 3424599))) (node (node (node (lf 11074084997) (lf 1695879) (lf 11074084997) (lf 11074084997)) (lf 7315267627) (lf 14430036119) (lf 16712130775)) (node (node (lf 82814444134824463330082835) (lf 13087719478) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 169328347856916) (lf 53332690001951) (lf 141303956250849)) (node (node (lf 3959676955) (lf 123159664394326) (lf 3959676955) (lf 3959676955)) (lf 4228341807) (lf 66528037642341) (lf 3375413)) (node (lf 2751766533) (lf 6241787981) (lf 7584211047) (lf 3514795))) (node (node (node (lf 22541129293829) (lf 16912539772) (lf 22541129293829) (lf 22541129293829)) (lf 91277957943850287122169894) (lf 1745049) (lf 1153058410315186360)) (node (node (lf 1677893637) (lf 117660227125306) (lf 1677893637) (lf 1677893637)) (lf 11437512784544503578662) (lf 1859683) (lf 3514795)) (node (node (lf 1302559) (lf 136354877866086) (lf 1302559) (lf 1302559)) (lf 565315) (lf 16175145189) (lf 3350935)) (node (lf 1026913085091496068) (lf 909391) (lf 13577312605488510992432) (lf 3408241))) (node (node (node (lf 647185) (lf 138548666662936) (lf 647185) (lf 647185)) (lf 7583703081) (lf 14698569883) (lf 2072701)) (node (node (lf 954846693886673028) (lf 15301640259) (lf 954846693886673028) (lf 954846693886673028)) (lf 101716973658265) (lf 13134550210374361710628) (lf 3277079)) (node (lf 6509830175) (lf 14295801989) (lf 16846282987) (lf 3195211)) (node (lf 6715398561535624495238) (lf 5839167571) (lf 974931) (lf 3539321)))) (node (node (node (node (lf 1597603) (lf 11275395112) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 14295916693) (lf 2023543)) (node (node (lf 3288604689) (lf 12080242740) (lf 3288604689) (lf 3288604689)) (lf 12282405043) (lf 123709890978005) (lf 8255168575)) (node (node (lf 13745439023113) (lf 16107823216) (lf 13745439023113) (lf 13745439023113)) (lf 1564735) (lf 9076870068535266394278) (lf 3309863)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 139104127639781) (lf 3440987))) (node (node (node (lf 13221798021) (lf 14362402902) (lf 13221798021) (lf 13221798021)) (lf 7315267597) (lf 1761493) (lf 16577650871)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 101716973625493) (lf 105784551419033653416149022) (lf 141303889133792)) (node (node (lf 120409073868947) (lf 136353804124246) (lf 120409073868947) (lf 120409073868947)) (lf 105015911309487) (lf 13282196226605860044900) (lf 3506485)) (node (lf 3557072901) (lf 5167947789) (lf 7449927727) (lf 3457381))) (node (node (node (lf 9740061023700435124228) (lf 102264782405656) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11745452199) (lf 16711950489) (lf 8389615707)) (node (node (lf 46730922074117) (lf 131953878499386) (lf 46730922074117) (lf 46730922074117)) (lf 135802505339063) (lf 7181492323) (lf 3227913)) (node (node (lf 2080595991) (lf 138555109113976) (lf 2080595991) (lf 2080595991)) (lf 1614019) (lf 15638241449) (lf 3473729)) (node (lf 56627600613411) (lf 1958095) (lf 141303419363505) (lf 3539313))) (node (node (node (lf 1187975) (lf 11274838056) (lf 1187975) (lf 1187975)) (lf 7583703081) (lf 53332555817045) (lf 208915598770268)) (node (node (lf 47830433718291) (lf 16107044931) (lf 47830433718291) (lf 47830433718291)) (lf 1116994424494424216) (lf 1062977070778040516) (lf 3424537)) (node (lf 6509830161) (lf 125908377182341) (lf 62129722712165) (lf 3457357)) (node (lf 26940786663433) (lf 102157552558725185994768402) (lf 1007667) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (lf 10920940892388331929608) (lf 14430134419) (lf 2056439)) (node (node (lf 1433735) (lf 117659019165736) (lf 1433735) (lf 1433735)) (lf 131953275027600) (lf 8389369947) (lf 139105067180221)) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (lf 11585104751532957909034) (lf 1892455) (lf 3244315)) (node (lf 6509830161) (lf 15503909063) (lf 68727060930661) (lf 3227987))) (node (node (node (lf 2483101701) (lf 12482723847) (lf 2483101701) (lf 2483101701)) (lf 3959775267) (lf 52232641470487) (lf 974951)) (node (node (lf 11879587985) (lf 125356405981236) (lf 11879587985) (lf 11879587985)) (lf 12282388643) (lf 139103053717709) (lf 1720442135784439870)) (node (node (lf 1261025489527685128) (lf 117661971955796) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228309023) (lf 1908841) (lf 3522857)) (node (lf 1351717) (lf 1794255) (lf 1135039063399416036) (lf 3318163))) (node (node (node (lf 581639) (lf 15435874311) (lf 581639) (lf 581639)) (lf 3288719403) (lf 15101255833) (lf 206716307161192)) (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 53332689952801) (lf 3252619)) (node (node (lf 2214764557) (lf 136354475212896) (lf 2214764557) (lf 2214764557)) (lf 175926021586976) (lf 136905372803303) (lf 3473719)) (node (lf 125905424130211) (lf 15906480325) (lf 1076488969238724782) (lf 3506535))) (node (node (node (lf 11342651529) (lf 116558433779736) (lf 11342651529) (lf 11342651529)) (lf 16040583343) (lf 6241869851) (lf 8255266875)) (node (node (lf 46732801122309) (lf 1695939) (lf 46732801122309) (lf 46732801122309)) (lf 9076653869361651826838) (lf 15772475619) (lf 3260687)) (node (lf 10671579287) (lf 55531042086981) (lf 7449976939) (lf 3227973)) (node (lf 88859811084653856798556166) (lf 12396716473473078771788) (lf 9445818464107210014896) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (lf 128104447402149) (lf 46734814781461) (lf 2056419)) (node (node (lf 927837191354318982) (lf 131952670539816) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187619) (lf 68725987057741) (lf 1153060609606910172)) (node (node (lf 100615582834835) (lf 14362992726) (lf 100615582834835) (lf 100615582834835)) (lf 9224227824150620029098) (lf 61029808136231) (lf 3473693)) (node (lf 1335331) (lf 1630345) (lf 8389533805) (lf 3490133))) (node (node (node (lf 4630683653) (lf 1597575) (lf 4630683653) (lf 4630683653)) (lf 128655344124075) (lf 12618104419007622332438) (lf 7986798647)) (node (node (lf 3422724115) (lf 138550545711156) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 53332690034775) (lf 141304224751857)) (node (node (lf 10805780629) (lf 131955623329876) (lf 10805780629) (lf 10805780629)) (lf 34638576148527) (lf 66528037642343) (lf 3457325)) (node (lf 3557072931) (lf 1925339) (lf 1135039063399366860) (lf 3440993))) (node (node (node (lf 1630343) (lf 16643981319) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 1843413) (lf 141303956185273)) (node (node (lf 3556941843) (lf 12482895930) (lf 3556941843) (lf 3556941843)) (lf 34638307581975) (lf 1585320401323032608) (lf 3416479)) (node (node (lf 1279072873855795212) (lf 136354743648356) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 175926021586976) (lf 136904835915945) (lf 3391803)) (node (lf 125905424130181) (lf 663631) (lf 62129856716849) (lf 3309935))) (node (node (node (lf 630797) (lf 126454038577176) (lf 630797) (lf 630797)) (lf 7583703087) (lf 16846135515) (lf 16980598971)) (node (node (lf 117110136316053) (lf 14362894422) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297269) (lf 13134568226422340206660) (lf 3490067)) (node (lf 2214846489) (lf 14295867589) (lf 16040960235) (lf 3260743)) (node (lf 100617059377319) (lf 16175079633) (lf 9445818463007429755056) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 10200743943) (lf 1335431) (lf 1335431)) (lf 97318121808009) (lf 12544200348022960848916) (lf 1859763)) (node (node (lf 2214731785) (lf 102266661453876) (lf 2214731785) (lf 2214731785)) (lf 3691405331) (lf 6241820749) (lf 1153060608667254972)) (node (node (lf 118209782210711) (lf 15435874383) (lf 118209782210711) (lf 118209782210711)) (lf 139100906021045) (lf 128108608643239) (lf 3211559)) (node (lf 2886000675) (lf 745551) (lf 8389501005) (lf 3490135))) (node (node (node (lf 13221568645) (lf 14227767303) (lf 13221568645) (lf 13221568645)) (lf 2885984269) (lf 118211661586583) (lf 16712130743)) (node (node (lf 10134659219) (lf 12214460470) (lf 10134659219) (lf 10134659219)) (lf 169328347742228) (lf 6510338079) (lf 141304157634800)) (node (node (lf 3959644179) (lf 125358687682646) (lf 3959644179) (lf 3959644179)) (lf 4228341791) (lf 62129454227497) (lf 3391797)) (node (lf 6778331173) (lf 7315529805) (lf 7584210991) (lf 3539297))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 16711852185) (lf 2056315)) (node (node (lf 3556974613) (lf 123157785346106) (lf 3556974613) (lf 3556974613)) (lf 11437512784544503578646) (lf 6913040483) (lf 3547567)) (node (node (lf 2214846491) (lf 138553901154406) (lf 2214846491) (lf 2214846491)) (lf 581699) (lf 132506789388457) (lf 3375425)) (node (lf 1026919682161262724) (lf 1712335) (lf 13577312605488242360368) (lf 3441009))) (node (node (node (lf 647199) (lf 98967321215016) (lf 647199) (lf 647199)) (lf 401425) (lf 16846119067) (lf 1711436586065690716)) (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (lf 136901614280873) (lf 13134568224772871192612) (lf 3326231)) (node (lf 270361) (lf 15369543813) (lf 16040943787) (lf 3244363)) (node (lf 8486285992611741450374) (lf 6107603027) (lf 974899) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 12080021511) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 14832803989) (lf 991351)) (node (node (lf 5436088337) (lf 13893009460) (lf 5436088337) (lf 5436088337)) (lf 12550840499) (lf 139103322218715) (lf 7986733119)) (node (node (lf 10330320810210796666888) (lf 16643981391) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4228341815) (lf 8781695141208057757862) (lf 3326247)) (node (lf 11476983971) (lf 1695949) (lf 139104396091621) (lf 3211615))) (node (node (node (lf 1105927) (lf 15033171975) (lf 1105927) (lf 1105927)) (lf 1351106279309082636) (lf 16711868629) (lf 2039929)) (node (node (lf 12013723795) (lf 123157516910646) (lf 12013723795) (lf 12013723795)) (lf 103915996881045) (lf 123710025195679) (lf 3187075)) (node (node (lf 119857371898002) (lf 138552827412566) (lf 119857371898002) (lf 119857371898002)) (lf 105015911309471) (lf 132506789404901) (lf 3522869)) (node (lf 6778429477) (lf 7315628109) (lf 110620845065368920025317422) (lf 3539301))) (node (node (node (lf 92918464454789) (lf 10201096216) (lf 92918464454789) (lf 92918464454789)) (lf 12819226795) (lf 2039961) (lf 8389615675)) (node (node (lf 46732801155093) (lf 136351925076026) (lf 46732801155093) (lf 46732801155093)) (lf 7010591510958326464662) (lf 6913024035) (lf 3326217)) (node (lf 4228112407) (lf 1630403) (lf 16712081641) (lf 3506497)) (node (lf 30239724216359) (lf 1712209) (lf 141303419347177) (lf 3359091))) (node (node (node (lf 1302673) (lf 13087604776) (lf 1302673) (lf 1302673)) (lf 7583703057) (lf 68725987057755) (lf 141304224768237)) (node (node (lf 30238650343447) (lf 16107724912) (lf 30238650343447) (lf 30238650343447)) (lf 1531963) (lf 1062977070778040484) (lf 3473689)) (node (lf 794657) (lf 8412670172895966150788) (lf 68727060930667) (lf 3178833)) (node (lf 57727649128487) (lf 14430150867) (lf 811091) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (lf 10920940892388331913224) (lf 14698569875) (lf 2023651)) (node (node (lf 1433759) (lf 123156577386536) (lf 1433759) (lf 1433759)) (lf 1466419) (lf 53332555767885) (lf 141304224653501)) (node (node (lf 84022336846697872777953286) (lf 14227767375) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11585104751532957909018) (lf 61029942616135) (lf 3277083)) (node (lf 123156108132504) (lf 8486466157489704943750) (lf 62129722662989) (lf 3375445))) (node (node (node (lf 4630585349) (lf 12483354682) (lf 4630585349) (lf 4630585349)) (lf 7181131819) (lf 52232641372183) (lf 974935)) (node (node (lf 1204243) (lf 126455917625396) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 1008927827197329612) (lf 1720442135247568958)) (node (node (lf 1261025489527668744) (lf 123159530176596) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 516151) (lf 62129454243941) (lf 3195179)) (node (lf 2751766563) (lf 1925327) (lf 1080994218402152652) (lf 3342687))) (node (node (node (lf 1122439) (lf 15436144742) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 2040023) (lf 25233924200)) (node (node (lf 1677893651) (lf 138550679928886) (lf 1677893651) (lf 1677893651)) (lf 846777897163456660) (lf 1585320401457348688) (lf 3285391)) (node (node (lf 6241394701) (lf 138553498501216) (lf 6241394701) (lf 6241394701)) (lf 21475344432) (lf 16175145191) (lf 3506487)) (node (lf 125906229436579) (lf 15906611405) (lf 1974385) (lf 3211625))) (node (node (node (lf 1155085) (lf 117657945423896) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 6107586587) (lf 8255135803)) (node (node (lf 99516071190675) (lf 14227767363) (lf 99516071190675) (lf 99516071190675)) (lf 9076653868811560468630) (lf 15504007331) (lf 3293455)) (node (lf 12819095707) (lf 55531042021381) (lf 7315742763) (lf 3342661)) (node (lf 88859811120685952352403462) (lf 12396644407632502292496) (lf 8892402629997261095088) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (lf 101716705222823) (lf 1531274456545771588) (lf 2056403)) (node (node (lf 1187857) (lf 136350717116456) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 6510321741) (lf 1153060609606910140)) (node (node (lf 118209782161559) (lf 15033172047) (lf 118209782161559) (lf 118209782161559)) (lf 9224227824150620029082) (lf 108203214782563847118798918) (lf 3490077)) (node (lf 2617548835) (lf 1613961) (lf 68726792429645) (lf 3539285))) (node (node (node (lf 4630814725) (lf 1695751) (lf 4630814725) (lf 4630814725)) (lf 128655344099490) (lf 12618104422856248573974) (lf 7986667575)) (node (node (lf 1812127763) (lf 102266795671606) (lf 1812127763) (lf 1812127763)) (lf 1387137825643986964) (lf 6510338139) (lf 141304224751841)) (node (node (lf 6789122479188201341064) (lf 136353669906516) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638576148511) (lf 62129454243881) (lf 3522861)) (node (lf 55528894275619) (lf 1053962173398220994) (lf 1957999) (lf 3473761))) (node (node (node (lf 1122313) (lf 16644104312) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 15101239449) (lf 17249018041)) (node (node (lf 5704425491) (lf 13893058618) (lf 5704425491) (lf 5704425491)) (lf 65424633159703) (lf 17248821469) (lf 3449251)) (node (node (lf 1279072873453092876) (lf 138553766936676) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 21475229728) (lf 15638257833) (lf 3440955)) (node (lf 125906229436549) (lf 647239) (lf 62129454063665) (lf 3342703))) (node (node (node (lf 253969) (lf 131951596797976) (lf 253969) (lf 253969)) (lf 401449) (lf 14832853147) (lf 16846250171)) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (lf 101717107875993) (lf 13134568226422340206628) (lf 3211543)) (node (lf 270367) (lf 15369609413) (lf 16846266603) (lf 3342663)) (node (lf 127005875314855) (lf 132506252353681) (lf 1007735) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 10201653272) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 1531274456545656852) (lf 1728691)) (node (node (lf 3288473609) (lf 12080144436) (lf 3288473609) (lf 3288473609)) (lf 3959840803) (lf 8389369941) (lf 8255299679)) (node (node (lf 7895918115861830975622) (lf 15436734566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685099188) (lf 131407143526599) (lf 3227943)) (node (lf 87650737709102135901454371) (lf 876623) (lf 132507057873125) (lf 3539287))) (node (node (node (lf 11074183301) (lf 14228185172) (lf 11074183301) (lf 11074183301)) (lf 3288637453) (lf 9076798001593970114710) (lf 16577781975)) (node (node (lf 10403094675) (lf 13893025846) (lf 10403094675) (lf 10403094675)) (lf 103915996995749) (lf 6376087639) (lf 141304157634784)) (node (node (lf 6107389979) (lf 126458199326806) (lf 6107389979) (lf 6107389979)) (lf 4228309039) (lf 66527500738601) (lf 3424565)) (node (lf 29139809902597) (lf 6241755205) (lf 7449960551) (lf 3391845))) (node (node (node (lf 22541666230281) (lf 98966247473176) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 2040033) (lf 1024123)) (node (node (lf 5704458261) (lf 125356808634426) (lf 5704458261) (lf 5704458261)) (lf 11437512784544503480342) (lf 7181475939) (lf 3383707)) (node (node (lf 2214846487) (lf 136355548954736) (lf 2214846487) (lf 2214846487)) (lf 680003) (lf 16712016101) (lf 3408193)) (node (lf 1368103) (lf 1695943) (lf 13577312604388730732592) (lf 3457393))) (node (node (node (lf 647215) (lf 100066832859176) (lf 647215) (lf 647215)) (lf 925745) (lf 9224371956933029675162) (lf 208915598884972)) (node (node (lf 17044108140563) (lf 15435874371) (lf 17044108140563) (lf 17044108140563)) (lf 136901614182553) (lf 13134568226422339960868) (lf 3375385)) (node (lf 6509830169) (lf 125908377247941) (lf 9224444023324234498218) (lf 3260747)) (node (lf 8486322024707295297670) (lf 5704933395) (lf 1007715) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 12080701492) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 14295802005) (lf 8121147495)) (node (node (lf 5436219409) (lf 116560312827956) (lf 5436219409) (lf 5436219409)) (lf 12148170915) (lf 139103053766869) (lf 7449862207)) (node (node (lf 10330320810210796666888) (lf 16644694136) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4228341791) (lf 9076843046387410583718) (lf 3408169)) (node (lf 15235080355) (lf 1679555) (lf 132507057823949) (lf 3244383))) (node (node (node (lf 73735) (lf 15033491552) (lf 73735) (lf 73735)) (lf 1351139265060618276) (lf 14430150809) (lf 206716307161192)) (node (node (lf 14161207443) (lf 125356540198966) (lf 14161207443) (lf 14161207443)) (lf 846777897163571364) (lf 1004422578034032798) (lf 3195139)) (node (node (lf 2214813717) (lf 125359358771296) (lf 2214813717) (lf 2214813717)) (lf 105015844126878) (lf 136904835916005) (lf 3359031)) (node (lf 6778298373) (lf 100344827939109294114897932) (lf 132507192090855) (lf 3359079))) (node (node (node (lf 92919001325701) (lf 13087473688) (lf 92919001325701) (lf 92919001325701)) (lf 16040452267) (lf 1117015867253227672) (lf 1007723)) (node (node (lf 3556941829) (lf 138550948364346) (lf 3556941829) (lf 3556941829)) (lf 9076653869361651925158) (lf 15504023779) (lf 3162383)) (node (lf 6375596055) (lf 1728707) (lf 136905372803241) (lf 3522881)) (node (lf 56628003282983) (lf 62128917192781) (lf 141303419347121) (lf 3391859))) (node (node (node (lf 1433745) (lf 11274936360) (lf 1433745) (lf 1433745)) (lf 132503030849705) (lf 6510321755) (lf 141304224768221)) (node (node (lf 47830836387863) (lf 16643981379) (lf 47830836387863) (lf 47830836387863)) (lf 34638576050203) (lf 1044961022799544484) (lf 3490073)) (node (lf 2214797329) (lf 1630279) (lf 7584194667) (lf 3211601)) (node (lf 26940786647049) (lf 14698586323) (lf 811059) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58e229889e825b114c22c84490312058c10d82af124a1884096812f01ce00740f5892b0c131c440038a44825b278c09682c2855f278c386893307e6257416182af01ce07a400e418991d21c3447841638892116422989e312de039c4ae812f018606241f8860902c60b8415789250c420d3c4ca8a34855f1c3420988bd0f120abc36689470eae0c541a2831d11a9095609880f50132025c04a808f0046009c010804f003e0954517c453113e1c3422c88a2945b0d3c38cc7590d9f1b3c3f586428daf1d7c1a7425588a61b5c5298a25039609541428a2d13c61c64161895d09fe13f4073836f0b3a165c00e8319033a116452a89091262249c1d78491145d29563868911128e0ebc24b8a2f8ce228bc18d831294a724a43868459127d1b5e10f81cb08b21b5c528c70d127d293e32e8678949b122c0a84a338bf219e217fc021004e008c04a82fe8f6f181c27e42ff9476117422c8a29128a0fcc24582ff08251dde22e88aa80e3090c03886768e7f1f64400473792de0af4519472d86e213fa395c1e9054a0b8a388c4d50a5213ca36bc45312510b9630582e48d8f07a415282dc8d8324b4518892a85ff1e3c0a882298daa1c42038c80100df1f64396400792ee1eda001c7fd0f6d00060388097012a0144039806f004a008c01080070006000415a87330e6e1b5c367873f0e161cac0a88243047a11941de8567073608a43bb86c10d8e1bbc3838107021204e431782fe92bb0bcc4ae4a4b83860afa17fc29105fe0b4a157c591092e0abc1214a2d86b60d8427f49ad853e0afa38cc6130c2a138c00e80e701851c3651e848b13590b361f98412855f054439687d90e1901c6157806f00e201440298719059a025c04a8025004228b2524c3ed0bd926ee4ca834c8ebf1d7c4dd864094830dc42814a3d8916105a381c7f70e0528b61a2823d0eae1ca63fe8728940f281c39b4a2b81d228ca511c2a101ce0b02503c7ed0e5526b62668a070f111f764b887568e4f261c3f443018c2a13f2167c9ad0e1108a603880050e4e08a451142af80de01c402880530e320b341658001000628b40848a2b059e025c04a8073004a008c0108007000a0d143aa87570eb21b5c36686cf0fba1c2439487350fd6054412182af08ca159c511839b0d821ddc38a86c703ca1c1c09c8301147a13545208a45148f28ec438845110c929162948640948723a400e4a4187e6180a51ec579147a28d4432886b10aa215c1b8855b0396140a51ec48b0c8628f4438845710d128fe22c8886947b117422c894494771174229892e947314b43204a37906e24240464a3588ba114c321892e946710040614a3189aa1624293824309e21cac3dcc7ed0f71232e4658827003928ae04b8095004a008c0108a2b0e121ca40a883bd048528b603880050dde1b043938229144601bc038805100a61c641668097012a008c0108a2d145f05445158708945b01bc038805100a61c641668097012a009401083bd04861ca4515c6cd0eae0d12514c45d144f112449d4a258ab60bcc0e5821a84530e6409b822894471dcc381807300de001c0018139044e0e6a38cc0050006000408381e30de61f2c38c49fb93f60d1a510c9f30f51287e27184fe943b05d41a44a1b8e7e202437b4a1980f20e6c3708a178fee1dca50ac2df05c605a408b44198c26106427f4a1393520d3a508c327134326841a34a0f899228363ae87b18f661ec2505c4c914131fec503c7fd0f5528163ab834e940705d419383489403269c3e949ff8ba61a843e8c9f30fa127f615080e9058127c613b834e900f27c440349fb939a1a8a4fcc34d139b273440349d78ebe275c35247c18fda1f023a4c6d50e9127de2ac84fc93eb122c0be84c893e7202440349f18dae1d541a449ef857e0b04074896e93db1f043f6880c93d70a6c17049e98cda18624f3c7ed0fd5279626f85430a35278e150829f003927862d985d293bf12c426449dd8fd61b3c3ac89db84de27660ba834e93af1b5440949d5901a1d0e3f6874293a70a6c0f782df0a3e148427282650b85274621589cf901a1e4e3f68792939b20243aa473d8daa1cf24e5c7350ffa1be24e4c5790ced271e30186790fba20243fc49c58f1a1cea4e1c4970cf127060d2821e937f1f7430146d980f2016c36f87f50db11ba63b786cb80f21b2c37449bd83620ac24ddc6d50fe526e6182867704660d1a4dbc18306911e36369878c936b157c4d149b385160aca4d8c183135526be4d48348935b1ff43ab49ab869219e44d4c757134f1ff43fd43ef87de13424d2c2ed0ca5268e17a86528f7f20243df49a185a6267e3aa899d90121cfa4cdc00d002e074a4ccc55f0ca5265e1a489958fd6264e3f68758932305440a5806b026a04cc362c00900f21afc3fb86e08d87002436286c2931f1ce44c6c7d90f75262e14482b293131b543af49878ffa1e224c2c49d09460eba4c1c00907361b0c3f2877493031284346497f8d9e1cda4bec65d0ced25ee33b864112f31fec4bbc7fd0fd125d639f82d492e71fa44b8c7fd0e6925be0e181c9003925b62a481ef043925ae0cd822b07570eac00e496983c214442ff82d289670414259832512cf10ac30082d492cb0f7c24784cc895b11fc25684c892c7258c4a4852d1295258e299852912a1258618e895f84ee0d1a4aec2bf0582039c07581c30039) (q (ReplayFast.packedGroup 6 0x2b62384c6290e1112ce31784b28ee70f4c3b94ae186b22b82366c35b0d9929961ed8a648db300fc36c498586c22612522c61f148929b62948a6c94d30d745344a5985222962512c0651449079e02181e683c7010c0f141078082041a0f2c04303c90fee1ab83fa87d30f341f4436b86a60daa2dec3d30b7912ee1e884ba86d30d4c1b4405b807e016a02cc03f00b10e0e0228382870301141c043e7879a0f9a1f2c3cd07c9042e020810a8213010408449eb8c6a27aa08bc049022d07d602581f483e7012c0f941f7809607da204c35f0811170e1ed85c2897f0f6425f438786ba0e1a2e2c3db0b892bd612f8af4964b18dc1c2851894d70fcc080842a8dcb1b9403c4a17801229ac377439b8736285c3ce46bf8d7e00223a8c7610ea11d2e404874a9647195c30e87fb0ce92c8608982e0937f20244df47c98cde0c323b9c39b0b7a1dcc3fb87c8963f27cc3f341158c7604541704ad595aa0aca569cad30cf12c76413808d0546012402582dc904f233c4134b1b8a721dc258cc61f14712c5e25c84b7143125d64048974962b195c33c47cb8d7a1d8a372c7cb0dc92c4e236846f061d2c46310862311752c3e46a84b111a50df61ad837c961b0fcc2084b0b87b60f5c2904b09809601342904b078f221f9a3f5c3db07aa17aa3c4c7eb0fd21fb43fe87ff0f1219e42fc840e960b17cc2084b0387e610b2580c5910b1a252a57fc5390c812bf626f851895f7154c27d4a8380c22a0a57cc6570c3a2bde3fd8678904f209c0464af58aea08aa579c7ff0ce92bc632b86a48ecb1f943b24aef81ea0dfc21646db8fca1b6a576c2f5058d2bae15989c5938a1042574c6430fd21ff43c480e315aa2a4a573c65d1423124433c47798ef20e6a4f5c2ed13d51c7e26a852b14221c7c27749778af21a4a108c2e104220b9a3fdc7fb12ee190a572c9970c85296e56f8a5b0cf12b8e06e812695c3136c26e898295bf1224208499f863a0a441a2899f0e7d2b762fc841095b70a241584ad981fa03e43624ad783ae0b8a56ac60108212b4e52d84108f7719dc50085d68e7f040431782d48e031cfc3dd46fb8fda1bea36ac6d50e012b4613b88e88dc31b8403c49cb9396049a567c277158d2b3626a850e92bb2a2c322472392ba1c8a368c6d10e452b2e1f480790efa1fd436f4a9f83de2a7a564c1ef05bd2b1e0be88e991d2191a393c62107e6191439384108e431fb43904ac58a7a13f2561ca0d09992b0635689b4957f11e420b4abd82260b8a3bac77507351c7e001871e955b19a430686050ca6146428f86ad15592aee0eb82029573060c0904ab7821e0b8255ac31b05bd2ace3068ab18ab613f2557c10f05de0b82556c2630b852aae2a184fc955303742094a939526190a553c1e905bd2a96323812115471fc437fc7b30dfd261630684e1130a1a32550c37509fd2a7e17182df01ea0c6c54ec12115370d144c9c9930df52a6614589bc952f137c31b83850a82147a54ac62d03c20b4a549c97305652a462a18218951f13bc2fb8676942314ac0f0820293f717ec2fa89fa8e130a2450846cd8d9a1a3c1e18708951b060c5098676951725cc1584a81893e2a02544c0dd05691e464048790950f02dc237813c950b25e433b4a83839a086a540c3ff084129fe26f83710a8213fa53ec1cd06f613fa53dc5990bc529e630e864294ef16fc272851894eb0c9c1a345738ae6186213fc27f011929ce2cb84e109f51dc630e86408d7b1af43b8839a94e316cc25886a694df0a2c1584a6d89aa13ba535c7f70d7d29a62a7838694cf195c33b4a658ada170c132825f06191b3634a86910b321684366418b8c520c9c2d9852f12d1061e0c3807d03151aa61f9842a8d4f1aa42f786a694c7198c1824a618bea17ec3524a5f925a1ac44934a5d84c6096410e4a5b8ffe1e2e3f6878a94b318a419882d4947f16dc3504a358bf619e2518c479084128be1b884fa940b18ec17049ef870a10da4f1c4e309f91c3e3b9839a8da71b4c387473783960b0a386c4531461008625886a48003000404b80950046008451781488e1319a4366c66b075d09560e2821a80a7114c441405189be13ea000c0270046014c04a800100a2215404c845311061c3451f41898ffa1c22096c7dd0569007e22e888e800301440128027025a0004292854f0ab6158c436886b140a21c2000c051025a28d4438800110ae007c174825510b1007e028812d0002215c366801f102e217c4f18a3510e204c407a804f13de1cdc10d82c301d200740f5886d0c3e062252bc59d09f91b36028812d146a21c44328023004e025404c870d10d2110443383f308261e2436687e914ab18843214a53878a0f0c3464a5183de086a51ac051025a026404a8023004e114443284570e1a21a239ac2b505ff0bfc39a4a3188b2112449382cd126528be167834e825b00040964a058c3e13544b784f28edb1f2c3b646c18b661442096c12d0132025c04a80250046009c01085610a9e156c22984590d8125be3dd864112bb1b443f746c192ba25bc38686c092df250c518894092bb2944494412d813202540118027025a114c41b870d08b220fa474c995069d0bfe3668a04855f195c2c88676825b0bfc09682f305de224c12ac6230313025c04a8a2c825b0bfc09880f50132025c04a808f004a008c0138021009e007c12a812d145d) (ReplayFast.packedGroup 6 0x3cc05a82e105c62d4e13081f4969f0c8435788fd16a61d5429789f312822d6c49b438984f6111c5ac829b05da1abc1c481a5169a0b0c34380c5155a2bbe5a78183069e1d543ac89f30df62ae407a82e106362bbc5adc66300412bbe0da8934955b137c29f84fc8713111c1c4832104f62d6417686af0a960a6c47e87550eb21e444f98721155a0fcc331862700421a8c49f85af0a6a080c0eb82e315de1472556c29b107624d429a820303ae2854171800d002e02d40e982c287130c845ac853f053623f43ab8759130e1bec5ad82ed0d5e14fc26f829b169a0b0455681c7039e24441c487de96b7137c34086870c3213ec1f8836301ae104a556c2ed0a7e137c14d8b4d0582073c0628ab901ea0b841718261067e022407983898172186433e8aad071213ea5acc6af11462284331832113af189c25889d711f92d4e5a9829b05da09ec35788fd0eaa1d644f986fb0e42080c0eb82e301ea2d544a08b5781ae2ae25aac663166d2d4e4538b518c4a16cc33183210d46273447e4b4f836a24fa5a6c2ed16970a6c15f4b49864223f25a3c27b0d5e22f40c1866306420d343aa89f3088e008445d4b458a32147c13185c296870e1426f8a970a32098c2e181f30ada066427e400f90b60a640074b418d42273c2144b3f82fa0d3a59ec9710eae2b6619083468edb198c1908347139a2cda14cc28b06422b62007c85910ae003c31a82ed0ca614942ae854b0aae21bc436886b04e6054e26a8589036a13bc00187d313c1003e42c829b05da18d442d86af10d2198c190844710ce0fcc31384b10d4a204c40887510e621aa421480f505c20b8c130833f02a60a6428281f5002e003c0cc80f305850a6619086630532041c379876d07050a6614c80af060d2b0e561834a967716c438740218c4e008259cc17d09992cde31285b30d452cd6364876107052cce0f084d50a25232e00888ca96630f742eb48f1802223c2597c4af096a2862596c0570302049a0a3c3f3020210440a3812084e309c40348242965700643cc4b2987ee1042593c01b003200443d249d593aa1a8a56cc8fd0eae25c44de4a6b81ba0aca534c3df1431290e5218b0f14c1290e39f89d3888e234a482c26f068e0c1c3a6875691fb09bc1a341978592065a465c01b0032232a3fbc01b0fed065e0cb887910ee223c42a8291063a28743aa899d0e7e19962238884832f23f40cb88c510b211a61378175069e1d743d88457088e22f433288ba832f23f40cb885b10e20c7413783470eba1ec422b844710d2219c196c48b02fa277a0cbc19711f90c0e0ee832c832f09bc0cb88ff123a237418e80d702ea0d1c4cf87550eae1d6449d89870df611040938121128a11a42458b04832f115c223826f01ae05d41a787550eae1d643ae874b130e1bec3d881270242015402b810111a623ac485893305220c74181846903b2069c112819691e3006c00c87c288d3015c02a8291133a1d2c16988f1065b076456c430381ae122c20b8353099a0f340208469065a0c0a332c48b13bd11a606b848b099a105c1e6835315b10c0e07c80d70522002456c822306060c1423485f90cca104424a87789203264c09341978be2065a47ec8d110ca220c49788b902ea09bc4cf88f9888e249247ac62905a523c614881dd04460b4c2f7830491db24fc29b888691cb21fc43d86c491c723bc487883d0d891e9e136857d1431056632b87e70fe61fa44f98989134e2bc41a483470cf2056423184bb01361b2c3d348b3851220b4159889992e21d0243ec4e10c310aa615582a90751217e146828f0d85211e1e383c508411ff633887fd061d20fe26c89be906f19ec33b8485093219643ba480988de19c440482a9062120ce30b8420905b0a2416a482985120b4a404c67107521ff415583108a3b147430385208ffb04ec1d447f780321f8a3fac35b08411fb631c89d28fcb18bc535401d909600723efc83f0fbd1f6642987d88faf205c3eb47c3909e1f0a3d9c8230f651e9640f87a48fc720dc52147a390761e8a3cdc8470f351e6642187988f2b206c3ca47e187ae29a21d7c833075d1dee418877a8ea700f43a9435d809a0d721a8c82b06a10e1e1eb83868f0b20cc3c24383879e0e0a1c0c3cf07010e0e1aa838287030d541c043af905a0eba00dc01b075d004600883ae803300641d7401d91fa00723efc8f100391f66482801c8faf217c00e47c3920200723d9c8b300391e9644c801c8f4723b400e479b91f200723ccc8f500391e5643e801c8f0b239400e477b91c600723a9c82900390ea61d4801c86bb0d7400e435186a200721afc35f00390e7e1cf801c86b70d6c00e436186c20072004c75300111c763a9871c8deb1d4c37a46dd8ea61b7203cc7a500f11dae3d287a287f71f941fd47178fca1c5a378c7e50de11d863f2876a8e1f1fdc38746bf8fee1afa36fc7f50dbd1c963b087248e5f1d8439746eb8fda1baa373c7fd0dcd065e3fe81968e9b1ff43a640b38f6602ca050c7b301411cc63d98794877f1f641df42538fb2094a389c7d90fad1bb63ec87c28dc7202437146038fc6180a375c7e10c051b9e3ef860288d71e6c23546e38f3211aa1fdc78507f50efe3bd83be84a71cc412941978e26065a059c6ed0165028637580a080f31b9c03c46df8dbe01e2364c6e300f10026364800893a70ba44e94ad98082))) (q (q (ReplayFast.packedGroup 6 0x187432187f316b326245b6415f82e2057c0904b3d87ea118c2084b3b8962042a371c3f508f612bc3714afb87e60fdc50bca170215024e331815f012527fe1e983d10d41264633184b5012524162eb85d307be2cea199c663066616d435144ad83be13dc1b2870e801f003c256888e87df22041f746818b5e146a2e6c629020212c45ac45c181ba2e122bdc55d0ca512b643c88551106111c22b8885110e060c5b984b116c62042238c48b0991100e19086a487df004400d80190f290fae1908b54801f003c43988df12b6115c4a38447030624f419083c9900e2dca0cbc4570d71019e18d89ea801f065c00788dd00ce09bc455828b10e224bc06e8b3d05650e2e2d986250d410cd62e686a683bf15ec26b84ee83b703d409040f78b6215ec2e94093866a1a92033c8dd123e24744268871125e23fc049806712ae0e24137817501ae0d3c3aa87570eb227cc0c48729130e1bec39080f70c1a181432a86690cd61a14478832107d6088c4a681b50716080c10381d700ae0f244a9862503be076c35289910956122c26889448793151c5c7438b8a4a14ac2f185ed12a616bc2e082830d4e1a8c25585f307de2d1c4a2422386de2bea07bc0d7123e247442688ff0d1a15e42ce85990b42253447881b508c2090c11f827100da01ac1128223044e1de400486cb01ee04821c4c91f0d2a1a442cc85a10cd623c2033c09311ba247c438892f07121834334866b11e20e2c342827b06421db450e89530eae1d6c39480030e26031c4a685350b1206d42eb824300ce13da1c5c92f10e2237404983890cd2247c33588f10caa1a542bc85a3129a06d429a8273109a23fc1908b8911fa1d5c3ac872900061c84121823f09ee13bc1018225044600a42ff81e7120a2e1c38a4389918a0a6c48e884d11fe1a342bc827b02ea035c1a787570eb21d6c0c4872900061c843898389129a14d40da85d304e2090c11f84ef0406093c0368225044e13540f389910e2a120c387438984f605d4346891f0b46166c47884ad04f60d3c3aa89f30d02137c2a08619080611c449d83210cc62dcc31386a3128a16bc268838b0a31031e1b7854109f502ce29785b313fd024e46e8871125e024c4ab86b1128a2d243aa87570eb21d744f981890df61ec45b9818301ae122c55c8b2d029605442668133026a01b41f4810b0dea1e0a033c06706c60f741e4409390e2231446e891d109a24bc47f827b0712253429a8b490b1206d43ab87590eb61d7439480030e421c4c121823f09de13dc10185d70126089411185ff0bfa13541b381e70e2a1c6c35f8079018e02ca5c7c51b0a3e16bc1c286a3171b189c49d4b8b89de080c26981d70a352e2619085b316aa1f463e885d28f970c6c1a6438984f623743e5838889e319a42cd8692871324bc4388389034a09ec5c4868709e213f25c4c92f10e20e240d2827b0d0212b414d82c509be13fc27e80390cfa186405c80f297070884120438984f61a041c487cb8a8212b2340c63909590e265a48757130e0a6c1c486810d0e035c5a8895309be13ec30c836307e2104a1c4c91f07121a4c30686690cd613ec1b788f0871309ec5a487590df61d5c394891f0af219f42d1859b048608fc4788223044e0e2430c84f189be12b63b689528713118448e884d11fe100c49d817501ae09c403681210ef203fc365400f832e003c468886511720e2444f84ad11a2227c145886509e224b43e58929169206e43ee82b08fef00443fb4b6d864228723e5c59d062e1a52278c89f051609ec4de89710eae2762256c6af0d5a249c496827b03060d3c3ab897115310e2631a886511a20bb41c48653095a157449644ad91a221941c4863505da194c292890711ce09cc0ba834f0eae1d643ae872900061bec39087b116da01542a58557088e115c4958929124a249c26a8589036a12b44b2823f09e2089c3e5836887131abc3568927125a060c190827b069a1d544f98b7311f1003e0cb800f17060e225c3c1350d7d02ce09a80f701652e164d9832116fd2e0e1378b828247010401f8122970703740ba8b6a97030c844d9818316ff1f741a44b7d86fe16bc28c4b6b83621cd2234c32906561b221c4c197001e0e245b58469112a111c450826f08ae228c0c18b7b869e2de63aa89f316e52dde26a852b09dd2d861f486bd0ef911a600784690c6a0bb4329844708ae05d42ae8943127209bc1f98b6096d70e240cb800f16d62dc43ab898708ae111c46a88d316eb0fcc5a34b7184f627625b5c00f08d22dac5b8845711452c9e2d1859b164d2dc65b8875513e6111c4508b738cc60c840104b7184f62b62593c89d164d2dae223827b05da2b643aa89f316d52dbe0da84ee96d718d4329827b0cc60c843b6845716d52db614d8207040a06940eb82c305c6031407a812296d7152c49b802112812da616f82e302d22d9e05a811693af22dc00d801100321eca1c4c6af0d5a0e2446d89430cc60c8422389d712712d964c488fc87131abc0cb800f0712235413d8183088e2c3c1a7875d16c7122c3d884c896c30d3c5afc75716bb261c5a34b5987e62ae42158b4f8f221bda1c4c19707112d1e06b848b08210e26357800f04f60e243188635118222f40c18aef864227e45aa4389801e09ec3578b47088e2d64176829b07122d3c0d28b4d05861a1c0628aef0aae13f428184e306ea) (ReplayFast.packedGroup 6 0x60c41288c9119a1c3c3d784cb0f6a262463386e115af09f41a747af904a23244668c7313461d5463346eb88a2234422388d307e6117442d8183104a232446686eb0eea1d841c18c710f2e1e444c487a918ce268c26546eb8c4e197c2d88c151682204c408838313121ec43b08c6709960f8c36446e98866147a19ac57b0c96115c356864911b62354636817d104a232446687af07c60f7c22e844708a2216c46988d107e631cc3aa87a918ce132423d86eb0dd21e4c4068ad706560cd41a64ad78c4e31a450c83830cbe16c45a046e9888e234c313845111a2117442d8825119a31c4354838301fe1ba2375c3f30c4e209446488cd0b6631d4408880f101a1cc437687e50d5222bc07a80ff1432197c26d86eb0a220a1c56b4c758b6629c460a832b0cbe2862639c44711a6189c22888d108ba216c1ef83e3104a2324466879113e631c435480ff18d20e0c2d98a71182a0ca4534c65f14d131a63b787610d9611a42da86a68f5f132c3d487b5133a1e444f989890f5e16bc2d988d918e631a443c827b069d31ce28e837f18e3111c22888d311a2189c637c3f3085131a60eb81ef115e18a41938a6105a51ebe2658c690f5d31b622b8c6b888e2c3a634c71304ee1752633c32904da0d32632c0b1020d30e60c2834e94d3198450c4a4389ca18624d1c3e314d11736080873f0c0210aa2bdc45708ba216c52189a311b617342bd4a438c66234c46a861b0c6a2c3c4578101064e31822e6c5cd13a517f62fe84f48b9b290c17888af05ea22544d188db08ae235422e885b0b9a234418b8c3898c717b42f182590b89290e22b88d510f2117442d818314862dde137834e9487290c176889510f2117442d875712e206c406a82b4837306e45bb4c61936e1d543c889f318bf10ac62ec5f90041290e457845708ba216c46a8327136e1d544ce89f3088e290a4d1c27713453156318854d0ca52736506834c9347315443c845711aa158c22e844710b6234c0c189a3112a2734329845105e2234445785cd81ba17324e6c6351399268e0c189a513462736457863111b20c9c1a689cd14e1316e3ee82b298a7314c46a4c598b12174a62acc5518af11444684c5588ae23540be827b069e1d5c4c38c53888e234c1f98b4708ba216a628c9870821310e0c1834e9883060c1a64c39919e31042cc85a11872310c4654c4f8bf23052626c6690d1d312e4688c4988aa216a623c27714e922ce06e88b2988b09ec53a4c2f96e230bc2e94c438cd61a42620c68f0d2a19a461c4b4f88562d3c0904c39919e127c61c4c3f883e140a180c2f50396156461f8aed05861a1c18046cd8b3a1a3c366860d09f50f0e1e18502987f0bd40e585590586182c3294c3d83920eaa61dc4df0a3d30e625288ca986f108427c8692986b155452b4c33864a30c60b98348985f1c4c3ad490181b21cd41a7802512010a0612d8280985b00bc5544281833a08aa13fc28104fd30ae144832705a930a614d89eb05c60c6c0eb834d0a221bb43ad4c2782020482612c3810ec21dd2611c98916e1034e02a80d3024d30862fd86a2983f0a6c17582e2983b0a94153835a983703fc07d86c498330a4c14a86be8e3f06d438f4a13942619ea500ca671402174a60bc6fb0f59304e6098591131a200433b4c158c4e12c43504b7d8c4e1e444f9842916fa1a82609c59116dd3046318851f0a32098e13181f2934b18d44d24c07980e19e2607c2ed02db0a6c1614133826605b40a549b1891226c2606ca130cf11b8e09b86e298172a143214c09963e190a603c7ff0f16103a602c48915ed2fbe4878bee980720144ecc98913b130062f98b4689b32a5c46b4155863e05541a44297852e1364373415582aa0c1a5ffc24b0ee50cbe14880fd065d2ff60eb82de97f71dd426c86c297f3125c57c4bf784d60ca41a34bf58fd2269c4e14bf38b0619da5f8c5b90d452fbe41e88ef14312fb613c8beb82fe0d3a5f4c4930b1619d25f3c3cd07a2131a5cbcb9706d52f96093841700aa0daa5f1c77d07cd2ed626c8bb497c3163433b4bdf82462e2450c400f867221e40078b6310a92f764ca834697b718745494bd994f22f5e3f9898914392f560ba8ad093df18dc4f7442d8f2210b2181c2d306060b525e9c17f0d912f462718360979f265453c4bcd840e063c10245878cc60a4418344ad83ce0812197c32f05a9077e0ef84ad0b0e1c3a5e5c9230036004400c87d89793060c4cb4bc782ea26ea3fbc9090fed2f162ce868c978709bc5d64b2b96562f062ce85a3177f246c00d801100320072595c94b1226168400d801116552ef6454859d11492eee31086a8977303d41704bb1851629aa5d2c18311d10ce60078ba517610cde19c83370dc12ede42f8774976b06ac2774bb382ea2a925d8c85b175f277453c4bad82ea23a25d2cba5001d2eae0d28202920b175c48283e30dc12e9630e8ba50c852ea60be8348974f187429c8641174b1fcc4c48b489747080c0128204974311ec264403f808200fc0924b9f858a0b1c14d82f8973b0f341e985d497370ecc1d88416937714e413d89bb0c8d20fe1af83610c311d8e3bc86bd00121d8c14b883f06d52e661e683d109952e5e02a802f040d2e561ef8487098d2e4e20883b708252e4601786bf0e292e3e59e84ba97130d5c1a98412968718dc2a08b42970f015c0bf812696c7)) (q (ReplayFast.packedGroup 6 0x1860308375072133060f782e2997f06b43614cbd8b1a299a65dc3dd009e0e4208bc0bb022d32e614386e696f7189419485bb0d452c260be848b161129760be8b7a82ef249c0bb8a5c94970a7c5254cb5850a087a585c1a503962c2c49f473181ae1cc2659c36305992dee18a8b7b066932b6336829d062a0c3a52bc1cb14ad313e23c86909423251c35689428f83269c5084731892e2b4a1bec3c506f918ae49886ad12590fe61f9862b09621cc42d981d707f11cc62d986270fda1cc43e080f5101a0b8418d8a70972b0d9c36c4b7f84ba08aa5bec7ff16290cde31483370dc212d43524b0b89aa149c2774b0996fa13224d5c5850cae26aa52ec627124e24c42588a5c832f065c32949ab8cea18944d54a5d892228824d5c5b30f8b1fe43df87ec8e6312c42d987ed0f8a1f04398880d189e10aa16cc29106620b623f6c4d50a4e14422edc063043d09160c28343060a064412286c48a2f0c5419088dc82cb18ec258893a822f059408b44338922195c0be89aa871b2dfc15a435d854a0d720eac017001a0742051c2190146086a08fc1ef0a9a3154219811f03aa145c16f82dd0c2a147c1c6845d043a297408b85db196915ce07180d510c9145e2a681d518aa07bc13280470a3e01341c6845d043a28542ed8b94808f31540f7854d0a2e32cc02385db043907560f7854d0a362c2430a8cac823f1fb42a681ef001a005c08f8c490a360e3426f81d50435047e0f782a705be0c6c171810d02d203d400984330fda153462a8b0b0ae61acc356827f12da013c08f8869114608640d289ca823f047c4508cb71159047e08f886710e632de2588cab82fa195c2488a0a823f05dc06a811f0df61d644db4573854e0b7c13282e3017e32cc2b985c2886707bc2198abd854e2af2219c54d196231540f78cab043a29742ed81ef1966147c21982e305ba2e561518b95196b01f41424cb389ca170a658c1ef0a9a312428d84330c2a0b8a657c4df039a07141ae851e9957153462a81ef008e10cc17182dd0c2a0a9428d835d04ca00cc02e82190bb60a12023c04703de15345858c490a3e183430a84e705c60b7c41f816904ca017404647ed8a9a07bc585829b05c60b7c0248169195632bc2198c490a3e099430684e70fda023441f827f00ba25b2657c1ef05360b8c0248cad88ba2852655c1ef05360b7c1718169009215345858cab043a0e346248b950a9a07bc14d82e300922c2c16f8cab043a05a419d8063011932ae14d81ef05be0b8c0b4827f04ae02d41608c55067e0c540cb42e584f60d1a16ec2e505b932a648f859b0b4623c2653c91f0b42166447845218c6e153c1c28520994b19b43388bca935b071c4d64477880e02dc23b4ca395ba19d2322c5f50bfe001e003864488ff11fc25784c897f7135c5fd4c77890a31da391c2030e461912650c97914cd001e00384ee993f122c5744a5185de29420b0c249099a132404f81610d91327638b86c8993707bc31c82ef05bd32663f98642838325c43f48642835f06bc0e0885f0d7e325e06682b2992b14f40284c938b7e13945924c918b7e139428d44d9866a237429c84d903de21e226cc33511ba14cc26c4c8f87da17aa646c4df152e098c5924c8b812e02642eb4c89813202542654c878c3e14c43204bf384ce087232cc65917e532161a78757134e122458a4adf8b22235a519c9a7130e12245198ade990707740ec86c4988b26246224c81830612242644c7f8306008409286d5102528863528a2109911f463e886a298fb032c06d86be98f7120450c49d58c52147c28c81d70b5e27544144c798b66236a63bc65b0cf131d61a3834f18660c8c0c28a1898e709e461c49cb81aa05d44e582b498e318d4178899898db0ad415880d910bd31ae37086c90d7e217c06482b298d318d41788c5f8ab2194a62ec4891389316e1788c54938b03744e288050ffe1cf43c58ad4938b037451a867914d617e44e24335866a115c46a49d386520cac50c4335866a237c24889d298af15f462b47a784da1e9c50c8c578cb219da629c5b50b62286252dc48914b5274e26089d30846117442d833511be2c3c0c186571417282c33c4c5193e62bc2504ca090cf1312e0188037043531262a68520972b099419f4b7d98a21eaa5a0c9a714cd2b360548106943f149c31285b31599274662e84288f97124458a47af8aa2287a3a3ca67064e26ba375c5b31401192e34885dd0d2515ee62d89b6866b15ec32783348b9f1d643d687d5101a0d34353802102e606142da85b10cc2286448289a3077a131a2e5c7470e861cc44068c5e87f30b7c171831b01ea274435343358af61ab446d845711aa0cd41fc864b0dd60cac25a81730b96132c2e78c730eaa0d322e5c7a90f6a27cc4c486a70b960d32325c45718d6115c46a857b0d5a236c1ef864b172a132c46881831891192e62b87ab130e115c62943f98af6192c22b86ad0c92236c46a84af0f5e1f2c3d483f913a51f2e26584c7030611ec62543f987f2189c25786610f2227cc2158c15004203d42d9831b064e23644578b7d0c2a0b823d7c4af18e61ea422e845110b623440c18ba08dd70cd422b857b0d5a192446d88d508ba111c228885b11a62c3c46881830c4e0fcc37585b30f5e197c26d8c151026202c40889890dce1cc43d882870d521f9426580f5115e173c3e582e08f5f) (ReplayFast.packedGroup 6 0xb7c05e87850486177c2ee8cc496970bc4158891f19da1ce20a3c2e905360b0452582bf05c600dc0a34a5d834a06f444e82e9169526d6305861b0c6a247c3ee81a5037a227417482be92df233c50389170af2022c0448687048622743fe891f0c3e14a44cf88b705d20a6c19f82df05ba18ec2b089b5034a25ba4dac21b058601945b3499f8a52233c148831d0cc632343f387f30fd21d2c4c4898f80060c141a3823114d91ff62af8c71136a1fac45b863304ce24341c7886308b62974488438f82ea267a121c4d5037a090c4c784ee845b1cf45374147816a1e12003c579028e001a037ca870581001e336806f113a0a741868007123e1ab4116406f89aa01bc356891f0c4a14a41c7406f89aa01ba121c1bd0a52247c638845d088e22dc431890d05122b6c19387fc828f13542bc8687062a2274037c1bd1a5622dc56d873b0e721bfc3c6806f131a29b4277891f0a4a1fac22e844708a2099c431890d1212051c1214d2b98e2247c68cc6250fbb14a44b740078cda135430f8529071e227414e830d0fba069400347dd8116022415f82e906810e3e0de8006845b022c0448c710681068648d83a501160e9c110838f165608b411582810342066c2bc87dd110206d468c85ad122e34ac00187e91102022c04083d507b60a0c2f586ad190e247a695c08b010229b448f86ad1a530a0c3f54d19910206d42bc8547122e34642ae891e9a33220453680030fd2321a3eec7dd122e281e2a485ac8fbb19b42bc808b01121f74292855f123e281c44e83150c960afc1628a8705d234a2503c61f037a25be4b78a6c8fbb15e468c891f0d5a1fac6388267116e1f7444e81bd15b6281c11f47dd862a1f7268cc0170cda15e404580890c3e14a432087e9000629b40de889d062a0afc1748d191a530d041874d19874a022409e438f8af2246c1d3839d124634642d5838f1a4f247c692ca670ffe279c53c43bf8c3e190a1c7c3a7011608ac140819b044215e404083d507b61ebc2a88363077e22741c78881050609bc2f58d238d662444400c17d0922284a1c7c55105ea0e3c10d43bf8aa215e469185df0d66244453387f9100a20044f9873d0e5e349444084c5077e22da692c26f036208fa262c2f104310efe32b8b7b0c4a238441783271a3e2b6c3a386a315e209d411b85b7098613141df8b2e9a47022c04087eb04ce0a0c6388d21916e347e53a89a914cd34764f3863e9a37039c07587849a33246c1d3839d122e16ac1d3853d050216b268bc9111a2b060c3a3498f931e29ba542ca85190d27de27181c513ed344e0b48ccf011934461a389a9055d1f7617a8a4a85af1f744c542d185ae17d41684d0f93123102686c883125214dc4974be38c4e228235ec6bd17c52a2e1448a8a9a1732843b84d09929a255c2c2895a9a0f12dc3524d05915209ec43a4d03910e09ec4a14d018cae008267fccff1a022524297894a9a0314ac29a895099ff22244468527111533f606a81750e6933ee17a8c5499f31a3c1e3869099ef17bc33b4cf5866223d251ac971134e28d41594cf388d2037e06f885e99e3032c5944c25984a143a4bcc9790c8d3186210855318c133be4bc82ae99db26345364ceb8376217a674c1c70589094635282510d4106060c080570249328e4c389a71945339e2cb84fc8f9315c43e44ce3864e0c84457866d118e12441938321115e19b44638ce30962060c32a8a0a99c70c9c19088af0cda231c6718ce7088e2be44624ce7891210ec45c4ce58dca1bcc0854ce3864e22ea670c327117d31464db8c510ea9337e0db81a90d852f2e2cf85971795337626a896f16dd286e50d82d499b7298454a4c2b8c5230aa340c1d70d01332614483270af5318630984fa98530bb46144c538c4e314a612c35518492bee1ab8afa801b004c006411f8c72047a2d6c3d707b61472263c4890cae19e43fc89f3182a1e441f98627096210a43ff878b081e200c3d8802104a21aa40ae83d300821324263809d0d921d841c183b10dbe1df42d983e88b4b16941d185ac8b9f12c42e74c298c6a30a23b1c3530ec51e9e13e87a682c32e640b04c53896231820a3c0d7028d274631389d093470f4c62943cd879a268a4b3c62f12cd320e0218c828b9b18bc2e649698c5a25a260dc041183502ce31280b2962f0f4458b4b2f87a22cba612c3d118492bee0208afa867307e419c48e590322392658c2f1196132be2a18cae991b188c32046e38a823232333c6670dc50036338800c80c3156c03042d98c520b6208fc2f1023d2b1626f8ac4989318c462440c789be031a111c59f0445059631a8164957b18ec55e4ca58c763322649c547192532562ce8c949783166c5e048cb919e232a478c91f11e11f863378ca4809b01343f04387809a0e1a46ec33511b933660ce81f496ff03ac44cc1c905851ff644c873e85570c54348413b925e0ff449d400d82760aac00b800d075a1ff45bf831099af0a9c3e14cd583de18e461d4c25896212bc6124a838ab62a0a669c55b09f530ee2a18c3a99a3166c3474a15998e2852667c2a303da0cec16f4ccd86420cd20b3c167067d332e0628b08999310140898436981f07246078031043d32c631a8cb093a312c44e8416985c605a416f4cc78092012c17142858432028c1424cc5843200cc10e4aa7854a2a9a661c401016a10822bac5750625)))) (q (q (ReplayFast.packedGroup 6 0xf6c05d85510bce022c141891b01760f6c1ea80070aa2178c35989110d5a248c2f382670bbe227417a81cb08ba13f4431861518860b0c3ab80c5187e28cc48445df923602ec1ed83d5000e15442f186ad12461acc488820b18ba131c431844b121917760e58c34883f0a0c2f340bb883e218c1ed83d5000e246c05d85e704ce247c2d5c61d0069107e22c841e8a130a6c17582c2883f107c1ed83d5000e246c05d86b70bc513e608682e2886f190c3e087e888630a6c17582c0883f247c05d891b07b60f5400385e30d62179c30e891104ce06e60be8a2c834318ec55b40bb923e02ec49181b907aa001c1ed891b0d6217a4133861d0a4a0e941d3839d0c821fcc4c48ad9119619b44c08909034211e4347831515d222720d0c3d5000e0f6c48d86b1034217a220ec31d175106e648f85250c3a18fc0dc87f288370a740458089074e0c34187822b150e066c16243d984de2b1a0dcc9110176248c48f891b0c3a06e444e898902fa0e9404583a7073a0d3c1a4826f063622041908327119622dc3368315053a0c341748a4b04550efe18a82c08373244429288e1105e0f2c32087e70fe61fa44f989890e7a000c2a98913037a0ac415a85fb0bfe191427985930b0200b442f8775095e1a942348275187102ee48f80bb0cae246c30e8525037222042aa89130b2225ea0dcc6570a4a19043f489a70cf206e424b890883732444137844f006a218a0d0c3d507b2099c2f0834f02d613420cfc1850d9502ee2608673000e246c1ea83db0d6e02ec2f440bd83c20b4205dc91f0a4a022c04080bb1226155414140bb8c3a33bc31f406f89222be202fc29119e9001e1d2857900be247c0378525000e2f046858922800f01bc02f80071236244c0da891f122614942bc83d707b609bc30e86410fba1fcc3f489170e4a000c1018b6f03ae134c29186390a8e247c45b8623036a107a037c05f123e001c03789130a6e15e40da826f0c3a1f7432089170fe616b43928aba80df017c48f80070af20f5c1d283db1782248c13786571a3e2a1445b89170c722bf202fc0070af2246c1d283a700be244c5958bcb0aa207e40458081050609bc69187ea80bf001c0fc81a10af2246c1d2808b01120e9c1ce84e90b56017c2a280bd0c6a02ec176829b00de06e4342833f13d60b7c0fa8017033e066430c82c30862106c20441b98c6a0bb414d84e903f2022c0448b4d058200dc0e98199067e0b7a037c66d062a192c0378310817718d448b863d03f222740dc87bd13121cf454c88dd01760c6c47e40bb854619b41d2808b01120c4c09e80bb002e07d417340bd8a8a245c137871f116d017e27483a7073a16ac35681f9011602046944007910202f4003891f00be06842bc83a5074e0efc4918b2b0cfa1a1c30e86430fce267430e81d7083a07bc52e841f8fba245a20ec3a5011602241d3839d116e0d0419382d3050e0a4418688ca877f15e4693421184ea2862107c4c10d6d017e48d80bd000e247c2bc83a5074e017c4898b2b1a4a2f2a02fc20f0af20e9c1ce84e90b56017c108889c841f084c10787ea842306f40eb861d0fba245c2a481ef0fd622dc133870880bf15843f582670412017c108824387ae022c1ed861505360a7c28c81f6842318740eb808b01120afc1618315018a233c19f8321042222dc0f781e905c2245c07a80b50a521e140758bb310c5017e104826703ae182c30d82bf05860c54467805f116e0c74108c2911341017e30d81e9006a346c431403582ea28b2003c0bd034215e448d83a5074e157c01a892316561ab43f58209041e266462a860b122e001c4678243113a1ff415f40358abe15e41ea83db006a0bc417b820f116e218c2f586b31a2d00d61d3839d0ce616ac32b855f028e022c01a889d0396017c45b832703ee0a7c3d782c3083e117422b890910c626c4488414787ae0f6c3188afc80bf157c63481e90bbe1acc6078911077e1e1201ac3a7073a19cc2d5855f03ae15e420e8a670bbe1acc3fc8805122226744c486d5028e087c21b84c5116e07a43c2805f006a218c27f8183136e185418d804f8c6a013c09280f504211316144832711e910de32b855f07ae022c00b83bf116e07dc193863109be27521dfc3d707b2329410ac90d098e082e2288908828f0f5c1ea820b09f20e4205ec57912360e9c1ce80bd124616ac0a383bf034a07140e581cd0f0a227410a891f083a1acc4888a670ff220144f9873d15b622dc1788abd054e243416f831b1a01109618d8346877f248c1d3839d0b5615542bc83bf123e10742ef86b30432131448882f7116e3454431441d8aaa1fac63482671a410efe10a8922828f051c10a8649123d085650389170af232841df41478c3615e40a3891f1942190a0a3c5550fd6099c2bc8c691a4102f648d8a07122e06842bc83a5074e2cac00388cf12de02f445b81470c1618142128691133e247c2af87eb042a090c44e42158abe16741eb83d505ea0afc1608215039210741be8390884b22dc18e82910c5a15e4356891f0cc614a42124147919e0c7414885790cc6051c44e8ac1133e247a212cc8d1a3a1fa43ac874f131d051e31684d507ae0f640de8adb0e661ce44ce89f3137e263441482d507e213bc28480f50d5610dc212890c817b25bc4678a07122e15e40458089136a29740a3889d05160cfc5a582dd154e) (q (ReplayFast.packedGroup 6 0x11c1ce43d78c4e114447c85f507ae24ca1edc20b0c4e19921ebc18305ff09dc17f8a6a87ab10ec49d43b38cd219ac47843a788f21a4a1cec6e905c50b662f882d88683110449d42d98b1214d45b74215888e24ca105c2150416189c22384571265090e2e088dc842b1874313893b041611044a2420b836203540c1826f0e6907de26483b30995064e190834881170a8c17140818ac6254a003c0070102247c3128629122e1ce445b40818c3a001e003891f0116190a003c3d5083e001c48b8739116e18b40808007122e1ce445b8327042a0f5c1ed8c4903ae18b4044808105b2233a044c4b10b95001e10581f7000e18b422e8863032622dc31a821505e20fcc0c184b10846022418d8321119e0a8c1fc82e1122603d45b38b4f0486037444e41f7800e18b422e88630306201c538419389620c9c3f289cf14e1022e10a83d707b61f9c4ce8193123e07dc46783a7122e1ce462481d7010322dc040839d0fc2248c10a808b01120d04262889d05ea0c543f5841b0d250e9e0c9891f0fce267410a83a705e20bd417b88b7113a218c14483270e7e18b21d3c193123e18b4003842512220e9c45b87e713e60c9c53844258326247c221890d074e22dc00385b30fce27cc4ce83270d4617ec22d873f10c50e9e0c9891f08ba064c48f80070b66020449187f10f621fcc4c487e713e61e44470882f10c60e9c35789110306111c228890d1212319c2588c1514e21aa4265865f0cc205741e643a78326247c31a82150ac6194a0fbc193123e1f9c4f9899d042a001c1eb83db07d6245c39c8c490b5a22da0c9c7f31312001c0c9889d084a07dc45b83a712c2233a1d3c1f70102248c1ce87e1062a1a4c2bc808112460c5414e839d000e1fbc38985c7074e169c003827701020e743f0808b01120e9c1a0830d05021d3c48b852d13c11d3e3a782148fd702044918315053a001c2e38215074e0e743f541f78102248c00385c7042a0e9c1ce82e9053607dc46787e1062a1a4c3f5c2bf0396169a0fbc21505d21f9c4f982fd03ed10960c9889d000e1fcc4c487e713e6085421288cf04ee1b1445b82e903ef233c003808b01120fac19f89170c7207da362c31d068d10963f98989000e09dc0408923062a0e743f0842508350f2e0be89f08327064c00387f3131209dc1a7817508a6218a0c9c0070fe62624484895f0e7a262400388e1105e0f2c194832b04ee038c1a782b3056a05e40c9828f03761b123e0c63b05462aba3dec7f30f5f26244af4785830a2b5a384c1d701ea0b721d2c1c90bbd07de10a83d707b607bc16f86150a45065e08088b28103195c00380811226161433b88051312001c13b819714ea22da040c0810c0e001c33985c7042a0e9c1ce83a5039616a455840818ce608543848197074a072c17a8081042a156400385c701160e9c1ce85a9050a27dc0fb47098e12065c45b4709923e1c240038c8d0fe626246234215842a2202384c00707ae0f6c292852d15fa245a121c2151102072c2ac82f505860a7c150824315061e122d6c1d700bd065e3d7821511020e941748673000e171c38485250b5a245c2968197123d16b610a888103de16b2384c0070b1a195c38489170e72247c30e897a8e131c2400347af800e18d431c891f122e14b4384c5b3017709dc05d46878c3e25ea1d2c3a5119e22741908708874b1ebc18d8327116e0a8c1d289170c4a001c2d9821511021a1c48985850a4e299c68587f9123e1efc31a82f117fa1fb2343c3a5122e001c33982151102171c3438a670ffe279c58c891f0c6a0bc42ac8196874b001c10a888107ae07bc31c8739187616b448f89130a4a0e923d7c70911391ce610a888103de15342d647098e1222dc34387388e9f150c2d647398cae001c10a888107ae0f6c53387f913e62cdc48b81ef0b5a31242928d0b123d1c2632b800717c218a432b80070ff220144ce89f313121cf441486a314ea2b6c4c5824f04fa1c2238fc47915f11c2601588e1105e0f2c1a4882d105202a40ab818f831e1b1235bc58b093219ea1d2c5851a15085610a83a50d0f16340034215800e085448f83a50a72342a327c4b10d510e96491864f116e0e9434346b398461fca1d2c3a7074a0e7418d8321119619b415186b3061a0c3c1d383a50116022409e80170455037e06f82b48d670e9c1d2839d0642232c10a891f0c3a001c13d853911c220bc1e58315113a06c432087f313121cf41a782b5137a05e467946ab993a079a343c215123e001c342c27b0a722f74323467d99be217c06882b28c9f085448f80070a72188c3208c450fe519262fc838a8c5b111c48645e987e612c458445e18b0a347a2efc0eb058d17362d9852f04e602ea20fc45d10c5085610a83d588ae244210ac00704f611744318175088e24341a78757130e11445ba890883e731043aa899d0f2217320a3c19d03e502ee2c68a00810314fc0a34007810202ec32780bb000e246c1ea83db0aba178a040c5df122602ec31e800712360f541ed80810abe179c2f182670d5a1acc49189110b22344432b8d1f06360c8454688b711ba218c31a82a305c2043c10a4081810217a449140818176001c48d808b01020f541ed85e10a8a107a2f0c5df1226220448b852b09aa17822f4c0bb000e246c045808107aa0f6c35682830bd1178632b8c128bbf0204003891b07aa) (ReplayFast.packedGroup 6 0x2d4c1704acb996e24ea55dc4c712a92a1e4ad84c71451007e0b1801f02c628ec0be848b01c629c43ab8b7694e325c44c38ad493430a8c18682df04b7096c66c48f586aa0d5c47584b108511bce34986910b3a1aea0b1c6f3150d04ae0b1812a8de7112455b887508a626822ddc3cf06aa0fcc25887e9130e1f9c4f98a7100421a9c32f86610b761bcc47a4ab78a12190a55ac8a1193e249247ac3cf0fe21ec43f9898911e92abe58f8a788de705cc0c28a690dca2e4c3798acc939f09d41a748f5869a07dc265827916c122663f887b117ce0cac3f3879109621c9c5dd84c9159a061437884688c9f16742a984fc8a131fcc0cec9891485058e173819d061904ae173830d04b607d2026c63902c60a6c1758cc70c9e07bc60f82df02d2043c0868129025623d444c804d04ca170c28481c31879142631c81ef183e04a4284489989ce22641b046a98a6e18fa327c6a90c9e221c53c8163139e20f4477890f0fe61fa44c489a7043a251c32b86770cf22fdc1de8a9998ee19645bb877902de05e4365421d88620c5410e464f8d5229e4354844902c61f9c3c88a99155e03d43274ab189622eea327c45300de24f43278930955f2abc0b14a998fe626243f389f3155e04a4218831502fa2ddc54c4aaf8fe62624175829b0c722a4254cc88516e621e2548c2e106362ea2528c2eb0536331c18a866d08620e0e07380eb107d08765a488d482c70e0c35481631522228a0b1c3830d522ac40be821d112a198c1908449114212c4510848b02c5087617781ef0c72022c087812b1142114c2a7889f14a2087454c8aaf0fce18fa558c6a91523190c3f9873d13122a42557c2ef03de18e4151808b198e05a4086827f195e22a429988a4953312c43c889f317762dcc07a808b11292a4617781ef0c7201942a78a51043a069413382b1068e0a1c55a43838d520e0c543c8a3121e23bc41e88870c861fcc4c4873d17ee11ec37a8769145a0d243b7c27908d11da60b781790d911bd666f80de88f70a3c0668a9287071aa428282c9023211242298a87103a225c44d88751142227c25883f30c861f9c3f987f10f2226243d88a8317760e0c3b4876f0dea2a4423d8173030a2fdc52e447b899207dc23d870e952327cc32f8c15004215a41958c65137d2a1e22984490d52190c3f887b10fe6262408389a117ee327c4928907106a12c40be8a2d08b607dc26582791595041e1958c3081632b3408380b115252a0e2588c6e94bb0f3c59a4a5b80820114581883881bf037c1584a4384de2cfa513c3210c8e28564ca8ba8940f0c845d44a018d9211a4135834c93f329bc1828231068d27de0b984c8937b195c60246a9937a0bac14d863908ba25140be8a29147612c424584c90f521e444f986a916e603d446e8c1f05c207c418d89d51a020efc4ad49e18a2e0c5446e826f13f22dca4eac0e701d61f0a4e7c63901ce03ac09487df03e2307a4dec45308ba25144daca290962263a4d0c885110609162588244933f221426388828ca71ab4329499996f22ea24c7c8ab125e09161f9824481cb09bc5b540ad8cae122433c88050e7a1fe44f982b1056a02b414680e50d7e1b0c3708469096a2bc24c6c755175126160e181c90f8526060c185ef091226c434e8a0a9237292c160891b057d25be3348a42806700cc01d839092db189c49245a7802e169a2a2c5450d5a26924b0c6270f45248e0238be28dd307bc54186e8848b038c58440ab8156091248fc4a5121b004400d890c8d57010c35540478c3a011a48dc0370f85245e31389389227189c49949118c4e24f2486c0190fad2426191826d068d23e6008801900361e6247ac27f12d909560f48254848b05cc12248e18c4a18a446048cf8c52189c45d48b790e2189c51348b3823e1f9244ec56517fd22060c98141060d218e3138340900f05f45c24047900e189c0238a2910e11b463688204905f189c433480788ba011c31387fd888e219a3f5c4470fcb18943138936898b131459087c28a471584647404d8a46013428d47e18dfe04823a7c54309be29f437486188e73129431646e983de0d7461d46cd89be0dc45178a810b36168c366435d854e0d72366c0110032006c3d1462d8032004400d87de8beb00440e8437786f60ddc1d785f18032006c1ad45cb86e2325421d89388b4f07c450a445b84f6116a262c2a519ad116e29c88e8887b012402582dc884b013c10f441f849231aa20dc2771885001e0038d1287f3001c366427f800e09fa008c0070021006600380188037001c00d43db800e2c721ebc00713090236003808c873b32bc548420b81ba2ae2023c0470c3a189c49d8441073a011c30e894501ba18a44628b8111ba0a8c105439d8c3a011c31383d5125d082e30e80470416223c31488c5030618944a981ef0bea186c2bd82b306361cec17386ff03b5020624f84a511e1011e31480470c4e111c45d40478c4e18940238937087a110c495894101ba0e740408954873b17cc2f78a5a81031894023820b111618740408625008e189c49b8443128210f4495820b11160bc42fa861b0ca61ab40c182ff12a1011e22b839d008e111c313893318ba24f21cec4470c4e090e2288924808f189c30e861b0ce60f6c178854d0ca61ab4228839d0c5624e450880470306090a1cec44707ad011e0f782f1157a32c42a682a3199e))) (q (q (ReplayFast.packedGroup 6 0x1ede024804b0106021421e808b067d1dbe24b8607100a2c52386c83511ce241c38689308ecf2fe44a3472b88e61022386c7cb0c0e201237ac7f30c8102ae3f9873d01551b362a086cc815726cc0558a6e8d8f068c3f946718fe6181e4c4873d0b761bd41478c968b772fdc3b483490ede0d3a261c6710c3109560be8254877314c41dc864088e30c5415f43b9861226f449e439192b6131c49d43098962263a12ac805034726245bb416d813e132a095c2a3025504a61ee84cc814f12bc5d040918abe194a00fc45d003d013658b838a803f007c177825501220a6c026810d02520b24161404d81220a6c12a8945009a250400f82ef00ca029c07380eb05921f7c0f486c70e56086c18d86070a4a15840d182bf0c7e250c18487e70b6623544f986630d45029e12a804d003e0244224893308a6249c1f98945053620f4487894105de05b40d281cb059224fc05385290c7e1f9c3f489f30006269c5368711055e0ee42c08367128e0b0418a88d50cc60c8468387628593070c0e487de812309544a2883d11de243c0268941003e228c32187e70fe61fa43c889f313121cf41148987059203d4087893308a6249c5dd84b70972038c23d89b315260ad438685fb051a00bc5bd86c311c61c143b48139069e02440a442c9928a190c3f489870fe61cf43f389f30f7e20f4477890f128207e4164844912660e4406284530e1a249c1f98411172611ec2418a93056a17ec2ff828d005e2dec36180090d7e1dd43b387150b6e0dac0f185290a210e4649989450c861fa44c387f30e7a26243f387bf107a23bc48782ef08a60194493812f07e605ac0718ae906920d3c3868a93056a2e4c241831b04ce00bc2ff885f034a0b7410f877503ae14942db851086fb070c0e487e284ab11c400f825506f90e0e4ea82c286fb28ec2298a29096227d43d489f316e62374543889884ab11c400f804d0892114c12a892b126e12c41be88d910222dca1bec4b112562a1c55d4255803e0194229804d08920e1c14d82ef070612c449285bb161e0c84528817d09160df431f8529126a072c12a84c305850df619086630fce1fcc3f889f313121ec41f586a30696133449c85af04ce0f7410f85e7072207240e5837c8b77114c492806505360bbc0be848b0b7624f432b86790ffe200c3c589e70f6218fc26685250a520f741c8893506c6072c55a84168b770bbc18a84311496130e07380eb0f450e0e229829b05de2a4431f8b190a4a14a455885bb0986019414d82ef0f6e24b44948a25039609542ce83828f6f204451f438380960b0c3db8ab3070528fe1f98b7316122adc46b45bb947e234c2dd87a895630a6c1778ab1150e130e26183f3098e253c5848ab783962ad606282c29563249451f893509161eac0e589a7057e0c5458a893c95231f9c3f889f30f622a4451f8b7313ea2342548c7f10f621fa44d38a3f150e263c3e58930931f263c3f84a8785de0c542188a4b018a039c07587e307e62c2251fc9f5124926d607582c2902320444c7c7b113e911c62388a3b08e201342248453124a24ac483883511ce12c432187e70fe61fc44f989890f6205f423f8a2d0692132c0fb81070652027c5348a3f143102ae015828b0642198c3f387f30e962624183819301560d1a3fac35f0fe916ee4f9816288e311c454384710892102c55a8c9f15a911c620589b508e203d4224840b0c861f9c3c88ab11569141e583864288e3102c2388507145205944c7450788e21124026817d08162ad41f984b10b76327c303848b09921eac3d6898713ce103c31f8b1906c6149429488a5177a13ea238c40b136a1124205801f009a11c41518ab50b7612c41f9817d193e122c26488950642141a528c5250c7e1f9c4f9856114a212c458783eb1271294629285610c7e1f9c4f986a50d4e198c63c44718892019420582ef156a16ec25883f308e2332c097447185c20c6c25883f30a0e05ac23845078f521eb43c889f313ce10a435385070c7d289e3518b7b0b6e2cba4cfc5f70d2e14422ddcc9f114d100e11984ee82c7198c201401f88ba007a029c1cf038e1f7a00fc053110e20f4477890f009a250400f89450a62191c3f387f30fd227cc4c489a702c6251c32b8b7b162a126454c421d892e2c520b1c2eb0536087407380eb02521f7c1378b49068e235418d831505ba066415f405382c6014c0b1840b0b762244224899e8b77058c00f817d0916112444284b107e6132458487a9018a27cc2188b73062a21e20b1c45d02c5130e655893082c7007c02685bb02c6130c25889e11956256a4f0c50914f1130e2dd8a27009a007c2dd816314f21f9c3f989f31312130c037893c8987007c175829b0c76043c21f82e112620c6c57c8af109860d220b1c16314a224bc076817d13c210c2528c45307b224aa0b1c163144f24ec21f892e82c7058c31d893707b314c41ec416382c6112449b88d30a62289a2ddc04d14a22a442dd8899898e256a2ddc4b108460b2408c8a790fce1e445418a5b177616ec4de89550a62122c44c45bb8fce27cc68085bb12a92a465288a29003e0bac14d8a790fe626244de893d0c76043c5484a51803e0bac14d8ab702fa28a425883f313c2332c160416385d60a6c18a82c1057e04a460f819914a1007e0b1801f0eef11744a2401f82c6007c3bb4ad5898e22b2566c2a30116) (ReplayFast.packedGroup 6 0x63c67e82ff01ca0d3c18d832706560ca40d281ad037a06ec143828f110e1d6445e893f11c60bc437d86350ab2023c667804f19691dde5d8832112fe1d644af47678d2233e43bb4197910e31c445e819704290b5e5358ceb1511091600f816110d211540c7c17505ae0d2445e87550eae27cc4b88a6b151217ec59b8941023e06c444341618ece0cac19382450306037400f848b14e21d5c37c87ab069e063c55c816109911dde58984a68ecf091400f8487830603741a4857b0eaa1d5c3ac85fb0c020a24146828f13e625c44c386fb00421a945548a8905ee063c55c84b5005e285a129c5b504a50f7e24383df09991bbe25a89a28dcf15cc40346bf955a21b2122c455003e09143fe45878c7207bc4f2445588aa2514497848b0b0d1ab61b38aa88b0f007c22a8871128a24bc06e8183109a29c43ab86f90f56041c4db834f15721324193816182c212c4378810b051e1ab222ac01f08aa21a448788ef107a249c06e86430fe61fa44c4873d0daa261c54982b50c022aa4017885f02ea0d245168127012e11a222ac01f0c861fcc3f487f113121cf436a89870f62063c17b8107193e21944838183136e28b4194845501aa2a4c093828d0a17025c0128c6a88ab0c9c0c182b1056a31b4146828f01b211a435f809702da1bbc59d812486af0ca45b042f786ae0d4c4738aa910b9063e0208835041620520b5c5570a0613f41ba8bd0815330cc32c821118e9024e015882d0152024a09ac0eb039e0b1a049c347069220a404d8247031d007e00f82f70126251c09a843f02d624cc32b88bd064e2abc57886a3097212dc193864315f21fcc3f48989134e29d41a48a670136092c1de856517dd05ae22a8944826b0bdc04987770ece249a049c453012504be16482c68127117404940e78542039c161410994461f7a049c2f7124e007c45e83270206251432187e70fe61fa44ce874b13e626244c3809307e6042445182f3025e031407380eb08221f7c5258315069223540a08586825f0bcc0328327150e2354331829100be296435186e703ae03d4285812f128205ac2a78bf30699042617b8bb281270bdc081801f1776228c179809311aa0c5414e8a4b14462dfc3ef4093917a190c3f989890fce27cc3a5899d064e20f448781190cc60a4402f8a590d46024c1278349060e1da409a810897770bdc4938bb3803e22f414480e31525295e2a48a56835f1b8436481af01bd2d862668161013e037c3728707027208dc0a642f788a60bda388c1bb035a1afa17bc711003e22e419382f716c11c4622e87108bfb1ee43c585fd081d1c4617b801f17660c9c388843312b52ece46389bd11892e8645689bd11552ac622388a085ef117417b4a5789be295a4fbc4b513ed1ab606886ac889706141a6809f09990bde17b810308962ac444f83270bbe0c544688999089224922efc2f31496288c3f1837d0bbd2dd60e482c695630bdc1938711145212c45d48a0d13e92a461e983d10d4d112e17b844b0e2224ba225c2f715620c9c4bf875917510bde081801f11722a4417b8b7511262e044c7844b13da12c445d4b759522007c45c8447048a22ea548c01f1172007c0818b75112605f42458b81131e22bc3318a9114412e061798315053a292c1df8b7f01ce1eca5bacc9f11891d0e42f81ad0561178613d85e083170c9c0c541098de204220c5c74303152dbe3388a788ee72ad432043cd879a16f43b987cf07c21b2a5b5c32708652d964cb8640965314dc5a94b0792fe1ffc3e54aeb8a7e137c3188263168a166c5564ae586ea140a44cc5b3113127b6245817d144217e4583499f934629a435149698d4e1a9433089a2901f0344594480d83361eca3a1c743101a17ec54a480d8b6614bc59b874313da25a23a2c5990fed1d0e3a1880d0e8a1bb40f0852f133e2cda0c5c3270b661a9c409880f0e921bb40c5467d8cae122433c880513122fdc39e86c90cfa02b2356c3f715d51546356855094a30c9c57249cd89620cb44e6827b04d6122c193817d13ea28843d487ab0bf2197c33089f314a2261c353840f06ca1dca16bc0e305ae0d225b0c43312612d4e36386408e230c9c259469789aa14a432187e900061fcc4c487e713e61efc38883650d2e289c0c2827506991a5e32f869718492d2e0e381cf0f852cd61028ba300b12cbe0e381cf0f352c8604c84cc963b0e1431b854109be2d0c131864e8207114c0814b198fe6262419388fc8e73127c39c410388ba040a58bc673128628442a8c55107f1040e0818887003e22f41938b0f928a2bf655a86428207007c081845d15f92c1e3318b09066a03145434afd82fa21dc193888f1577265c53c410388ba040a558c0e31315067e0b9819e942b26bc58a44b3942a29e2081cab1064e2aec48e88ff125e122c0be8449127612c41f989f514421ea43da85fb133a1e444c48b0909660d34070827902052b56020804305a12aee5588327156f28543214ab596ca1fca558c01f118a22e453c87f10f6227d4548c4b1089222ea4eac1c713a92a1e14e83be84c7147c28c819904c513ce0d284f293d30a744f4416d813605b2081c2d305aa040c64143a7874e1322528c99d13e6336a51fc8c5117226f44634a3b839e071c3ca49d5839e1eca4c7c327064222ba49cc277145922663df89f30a2217dc1c54811837a0ad2324c6490855)) (q (ReplayFast.packedGroup 6 0x63e00f803310de017442b886910e20ac442a818f05760c6c193832110b2216c14d82e9062a32b415f80b705fd0aee42a848b018a190c3f887b10fd2261c3f989890fce27cc4ce881510ba112c20882bb0c0217e41f9886b0d4a1a8c43386970b5e21b429081d703de0b4c42c418f803e215442b818f064e0c8442c885b05d22a1a0c7c01f031d0bfe0e181c90fad0aee06284110bf21a9420b8363102a217464a886d144e2e6c59c42b1803e21c4321850910d1063e55b88688067007c434805d10ae063c0ed848b0065076e18d83270642216419a863505360bb44f582df062a0efc15f80b5033200dc3eb403380ba063c00f886910ae00cc42a82f503b500ce019805d031e007c43482b110d614d4430885d102a031413d87fd07e6173c3c58410856307e400f886900ba215c33982b105760c540c38335001e2d44172c68b0d7d0aee0fc80c50b8e2d3442c818b10da14fc57584df06fe13fc1b184170f0e2d0c3c88a8310cd0ac600f88690576076e4f684b10ff900ce02e818f003e21a442b81db0066215417a8a87043900ce435881510ba00cc18a895f066a1d543ab875d02fa199c2c4866313e61ca43d8896504e20442019c86b0a6a09ec0fc826310b2062c4368033058e0b1430a8611053a0a7c19a866305ca15e4347864d05623042172c6310a6a09ec3e885af0a960ac428c403390d61624019826385360bb4160403390d614d413d81f910b2062c43686310a960ac413184d309ce13bc0e987b900661f5459842b1902a2174430837f070a219c54187930b9d076e02e818f003e215c0ed830110a9076e02e818f003e21a442b81db048b0c5410ec335042326643fe41db83b62d3416288590c2a0a8414f818b0fae21b429f8aa083b709ec0fc85c7039e071c3eb82a105820bb442c818b10da2bac1bf83470eaa1e445418b1d10cd063e2e3801f10ae1aec0b0816b86360c9c190885910b60a8c3368315195a1a3c3488cf908de1f24486416190e203e63de864281331334093809917360fa402d86dd0f05002607c800882231a8c37786a480bb007c22a818f00ba2194493883511ce241c49881830cae058418d832706420cac19488b9066a18d415181db034a1c3444182f1199e1edc17080f5037a06b40dd8929022211a463586c30e7603243f041118c6a0cd415182e1011e09d41ed8a8d022215e40b541db90ca249c4988161064e22e41908335054618d418d870d11060bc466782e101ea2c1c0ed420b8cb208420edc32711720c8418d8865124e060c48388e7106a31b415884690c02023c1ed8115124a12c421587970f221b543d48c890249065e42f83fb137d058632b890711ce20d44db8c510eaa1d5c25789f312e2269c3518a67162a15941de87790eea31b40d681bb0012217c064857a80bb063c22a819700ba03740b0890f11de20f44a381a906360c9c190832b065222f419a86350546082c0d8888705e20b8407a81ad03762714249821d0df204840bf81db18d508764d3865909e1082e54481db92fe1ffc10e41b789022fba0d4c175015b125c50a405580aa049a02ec01f10d221cc43784c710ce18cc0d4831b064e0cac1948859036e157c17887b7199a2a9c2638867102a217443082a3199e0b8408a8113011a09fc3eb808f00ba270405641b789122c544028989102a2174430885518e6076a0d4c489162a200c3d887ff0f1620144c487f913e6195c40a885d10c22bc435184b5068e203c225824b015a1c443704197831e115400f81a9066a198c19081970b822ec4243817f02e21ccc4bf890f11de20f44a389f30ffe293c1998be90902267a0d4c18f08aa091418d832706560ca410582e50b8e1ae44a388bd0c6a0a8c0d48c6905e2316c49f82df128216140eb85b30f8a299a0d4c83d11de243c2e388871a060bfc0d481b70c56299c40289890e7a2fb4635462b81ba162c2be84f10eae2fb46358a1912fe12045be44f192e228d41598481176d0bfe32b80dd15121cd44bf817f0ffe2c545f48c5718f5082e22a818f048a0c6c193832b06520b9406e85c70d72317448188511242231c31a82a305fe224463482f118b6253c17082df0416255217fc18304f6310c39a89010eae1d640d489710df62cb4635420b81ea075c2d9820b0fda1bb437e42e58b8e1ae400f886110ba2054434887310b212241518b15100a262417288550f0a076e0ed80ac85cb18d463482f118b621ac16f886d03ae26aa0edc1b70cf9065e430885d102a21a44398657098e12244338b150ff220144ce89f313121cf435186a5166e0b942d784b510da215465888591316024c56d418f88aa007c339804f10ca063c315892d124e060c06a80e5110631c466488b8831f013c493801f10ca0ab422a8197062e060c0c7827706360c9c20d8cfd01aa22e43ac81b10c6a0a8c37d888305e2076c1704197809e249c00f8455032e1b9c19a4197924e21940c7831b064e22e433682a3061e04c4186863501aa060c13b841b01ca33f43ab8883037a062417889290296333c553847909e208aa0c7cba90eae25c406a818304ee0394441818f131622e20c7cba90eae25c408f82b3125616cc4fd412d8eca0da2027c455003e05843398869009e28444a180dd02ea04b419388bd18e20394443412d81ba065c13781b1025a0d12027c5c701ba09dc3bb833502ea) (ReplayFast.packedGroup 6 0x122c55c8c17030613242588447127901060208ce48197102c031801f0196036e26387fc819710cc24486570306076c26680db013e032a06dcc81096212240c18b9906560c9c32b8679100a1ffc36a878b007e33c408540cb8cf226a462140a79a1e1e3a02ac06300ba00cc0b2821f0916240c428889105da231c02a818303b2029c4ac827b07be08040ee834c814f240c42882ed118e015431e85c704de029a02ac1830f521ed44ce89f313121b54620805504f209ac19b405581b60152053c1d903061334053834d0eaa1d5c3ac8989133a27cc00186fb0e42044406d811b066e015c0c083e1019504463ac86fb0eae261c3aa89f303060d4c088421f8066007c43988550912095458a4165803e059445681db8912195c5044165915a215c0ed8c8080c7007c02e803317420efc1f1831b064e0c84195832902ce060c1c083090cae12244de8b15141628fc48e839111ba2014401816505360ba408a89890f62333c17083db069e106c089808f00c6099c4ab8985044a087c2aa894c8613256c4638a790fe61b541fd830912790fee174829b0c760b8407a8b5687c70b2c0b343bf803e00cc0b383bf112226f444743bf830609bc642826f030628b44ad42258d961e0c2448657099a0fa42c783fb15e5063e17386390c7624da0b3c873137a21c2099c657136100ce00f8033031e059c180818707c6035c0998175080a22f41a487590df6089413b8943158218cc1df422582ea0d243aa89f30e96267420288bd05ea07e425a8943081a0c5411244b5958218cc4998101153910360ba83490eae1ca43aa89f30e9626740fc840d044b2354331829100be0cbc531838f07d60ccc18386a5044a04dc0f284af89761dac38d440d8cda0a7454382bf0592072c05b893f06221624110823e880b18d408f8ac11282250c13b876d068a0cd43ab831500062d340e58b0b0b1224fa1f1c31b064e0c8445e8303866a0a6c3368315195a0f8c1864133910e05d409988bd04de0c0c1a243bf984e24ca181c17501ae1d6437d8757130e1d544f9899d107a23bc4878b8701a62a74257830301fa04043ce8b8f14c104ce06b800f877e0c5446a866302ea221c13783450eae06243aa89f3107a23bc339800f0d4611e434482cf026605444d2813700d201b42ae89a312850efe176829b0c6a19cc1318b4d006e03cc00b80b50172074c4f582e30aae09840fa89a509be27a430c867f001d0c060b3818f0066251453c87f313120c0418a8b6d11a90c060b38945006629e43f98989031e05d45b688d5053a2ddc1a4888706360c9c65688bd05d22a1c15f80b70591059e0c7803306020c540b381e1066907260e481c30039078624580d7064207820b3c18f06020efc01940c385360b0c0e481c3130a13140898405157a030c1308166877f0c5406b818305960c6c1908517131e190c516829b0bd21fcc13788d30daa21e431d812105d22ee20f0c18303c10c061df80330306063c165831b06420cd4656813101ae122c167814b04ee09bc38581890df61e2c3d581270602105a1f1c263016e0f8a165c18301ae122c0f0cba905961d743d8818303c2077219bca91060612bc2fd833687bf060c1a6875d0f620f7c05387590df600fc3aa8721040227dc26484b10cca27cc548899d0236267c22388ea87c718d41768b4d0f6e00dc0cd883e86a7060c596827915350b2e3ac875d0df61ec45908126840309f41f18ac283c312d44fb8a210f56261c56e41dd899a029c3aa87570eb227cc4c386fb022107660c184b513ee03f451087a90bf625d2065c0cb01b62a44103820103c207641658c7d0d861f1c3ba853b0cbe135c35186030aca103427a4111807e2a4420b8add17360d4c088411b83ba080408d82d0895f306418143bf891600cc1df8321064e0c6c0c784af118a237465684ef111e09bc26944ef85360ba454380b71235134e65681310306035c167c34f059e052a257c183070212bc13a8a2c895f060c32187f10f622e6419587e9130e1fcc36a8cf1099212c4193810b88d21bc40858b56877f12bc245803301ae213447f891d03062ea43aa87570eba27cc0c489870f62054420b8add014e27dc26683bb00d2044608883be895f00cc243c183157511560e5894c889716742aa85e687f70ec41da85fc877f0fa43bf877d0e1e1b7c32f8bf08703213401f8aa30c85063e019805d1146063c43a8381065a0c6c193832111260cd431a82f10546024604882e1115203d406b82771572264c621432d83060cb45068348865b0cb45584381831e00cc02e88a3030622ac53c87f30fd21fc436a8229130e1ec451680d7091628f40a8827700520262011c32b064e060c53c87f31312319c3f887b10fd2261c36a84c9099a33c425883e308d21bc408581250242008c36c4301804e026215dc25f0b89063e019805d1146063c06b84470bd22282122c6fb0eb22dda0edc4b11561063e019805d114622ac32187f10f621fa44c387f30daa26243f387bf0306226c40e80d709162d1c5c385e913ea048420b8cf113ee13341f88a01114212ac07a83b10eca1d8437889ef17ca0e0408588a70a6e2cca019c01f00ba215c434803310de063c0ed824510aa0bd456089ed0c6612c4433424590d2091406282b18bd21ff2122c1db10d209140ed886910ba098c2a8885910d605f422389cd10cd))))) (q (q (q (ReplayFast.packedGroup 6 0x32c511803282171ac432a866311ba0c541c4868f093a329a05ec459001101fe31c829b03de05a417182df0f6e1ac42a480bd16ce2a1c19f807f07da042a088c59d07ae30d2085c7b705be05a413f808d04ca17aa05ec63b053605a455e827f05fe086205cc9e901962a1c05c803706bd018e42d8873150e0c543368cad006e0c3405b819b0fad015615785910e0229b2019c1cb1475008e31c8ac8801f119c1fb81388013008c007840b00ba228c0318947062a2354331801f10d205d40198009110e0154477890f143a1d543ab8759133a1d2c4f9818913ce1a9405e88bd080a190c4a240bd81ae198c148832f060e1cfc53181370976089c11a879d02a2125438740638046007c434840b00ba228c004800f03520156443890f06360c8419383290656235445e829d062a0ba44a381750cae125c06b8679100a1ffc4c486d504521e2c1a78151161a09d403589330c760b8407a86d90239003e0118009110e102c02e88a3003e21a40078055128e00cc0d28063128a027e5eb864280c721a417a8b4d15da032c15f8175117a0cd430582a1158203cc4a182770eda0d244a087550a9a26742d68c4a80ab003c011801f035221a2007c0230012221c205805d11460c6c190832711aa22f414e805505d225145fc89470602069406540098046018c1378009128a2f7432140098046007c434840b00ba228c031800904de07e404f8947062a0cd40c380d7001e22f41c78214813f008c00f886900c606a2004c06300462c3c011809f036a24fc0d381b30816017445181a5169a22f403181f90012251c58b8551031625043188aad0a7e137c2cd85a30c5a02f419a866311fa1d5406dc99d13e6017c34086a2817b19ac14e89e914ca11cc28d8cad062209840a3400984de018c00f802310d223bc41e890f068e347c3aa87570af2160c2ca899d13e6269c5568af1162a250423180bd00121de2048c1c713c5018e00f802310d2102c02e88a30642235403183150121018e04f81a50816017401188a30642235414e8327117a0cac194831b003e21a402a89450c861fcc3f489890daa261c4d38063036606d40d3866d127e0b1437980c508f22e1c67888e2813f102c011801f10d200cc048c9470cae05d413784971819018e4a3832b06522be45f68659092606da02ac2ed169a18d44f5826305be00dc05a81990fbd008e205805d003e015401188570306018c45586430fe608a4516823701ae2932031c01f08160174011885700c60154456832d10ae0c6c1908327112a224c1518635013e21d41788090813f0cac19483270306226c44b80d7091609140d9826f034e0b3c5968121015e306c02040998eca2e5a011c09f003e026443880230965026604c809f80460b2a04cc09905da0bd4011806300aa069400f840b10e6215442c809f062a23f419a8755030e0a444ce81b506722a54172886a813f007c011821d00aa069414e82c5018a007c15840998046007c04c833503c2084204cc02300c601540d2801f01960b2c439402380c6015400f8321013e042c011885b11ba263c17480db10f1008e00f805500c6027c0858327034a0a7408881830702046c0928315058a031404c82e9116a008c462409983060e0402a888f10fe008e32187f30fd21fc436a89870f62049c012848b0306008c04c4125918e0ba4448411b80aa018c18d8327003e027c08581110236122c0d2829d062a0b140628cad0262060c13782ce8237256c06dc0d70306190c3f986d501b6049a088c01f10b221c417486430a122152085c32706420c6c0d2810b0222216c46e898f0306190c14d87f30586262411480c5069e08dc5264111819621cc184889082170c9c190831b0216216c46e81830d8e190a085c1a5053a032c439895b0216231c07a82e10c7618e41dc89548217190c3f986d50306049406dc1ff1459032e14e8470813f0c9c190831b034a0cd414e809f05ea0bb44638877062a32b416280cb09160c9c43b88c304f60314098885903060b3a065c551036a338204fc29d034a0b0c15f80c5062a21cc463817513d6122c07a8ab90df21bec0c4875902a208dc1a740638816017400f806310ae04cc205805d00c61224065806308160174193889306560ca404f889b003e215c02a82f101b621d204fc40b00ba018c244809f01972be4455409f8866102c02e806306422254193889305460c6c31a8055003e215c065887505c203d40d2810b114a035c04f410b8c6a0a8c0c1867318be1ae42ac881f0912131c58a88a1100a045436a827f0849032e193832b0652226c06d409f8912032a031c433013e018c02a832b06520c9c08584890ce6102c57c8a3f123a0ba406d888e82170bd41768433064e0ca419588b510ee036e0c18489098e2c5440287ff13121b543c58bed188633c40ff80410249027e339801f02ce018c00f82ed16d62162031c05500c6069404f40cb95721be44c38ca309d6105a04fc4890cae2be404f406380c619cc00f816680c7195c02a81a50c7a018c04fc9b10306122432b8321064e0ca419588dd053a076c1618b991902133406284b114662b4c3ab86f907ee310c55c809f0081018e00f80da80ab102c02e803300c60594065810b05ea0bb402a8327118d042e205805d0066018c0b280cb003e21cc165831b06420c9c46f88c7053a18d417080f501ae) (q (ReplayFast.packedGroup 6 0x22844538a550fe6262417a8a550fde1c4c296889b103a0cac1948009098205141a1811a828b1b7c3be832c823729540a287f2821f0a8c177802303f20c5408d80cb16fe292c5118799034a1e6c2c487dc80c70a8c42b82e900c500161808321000a21e444a85390c821fcc4c483650a7219043f787130fd2261c190831b10b60a6c17581a111a609ec41288c9119a0cac1948469019e209446488cd0669033e36d86410fe61c94067400586020c6c0388005027a21d468285390c821fcc4c4810f06cb05e45bb410f8636001409e889b103a0cac1948469027a21d415186db0a7219043f787130fd2261c3f987251136207444b810f066a033e07080cf0d8601645e6433587e61c9c5c98483134628642bf85d2821f1b6c29c86410fe61c94450810f0c760b9c0eb8b34827b0a8c3368315195a0bac218830d144610f406580eb03360ea409e808712d5090623c84830d26268c120400590aa14e432087ef0e261fcc392898904f6218440a8329064e16ec1a786db0e2e05e419a8004866f0fd4241846a80c719cc03180ca866b218440a832b06521b7c3be827b00121304196c5b30613174c2ea83b507cd0c060ec80bd10e10bd613e81e782f20d3a07cc0df04120aca002c21f00b200140f38ba2812b17e407c407183b201c44ad895905ea025404f81d912b62484481885106520cac08a42418af2174a08ac0dd0c861fcc36a873d131205d45718a9315120094120409580e2025445640f9972629a204ac09500e2256417a811501f10b960ba80d7024104560ec895b0c861fa44c387e713e61efc3c8892110a207e400484c106360c8419383290656237c4638125053a008c4aa85b30a5a045417286a1096e0fcc32187e9130e1fcc36a87e70f7e05d406b82cd154a049c5c980fb084e009c570850e822b008c4aa85b30f7e214c490890310a224f431d8115199e0b7c04681d7011e144444c86e50dc213743d08c7d171d07fe3f387f3133a262439e8c2b0692262c0ff8ada85eb01c417a40f983b203e44ad42f5817a21ca172c5b3063617dc34d85110e1219220edca550fd2261c3f9873d0fce1efc29685b306520c9c07181da83c333ac06f41598cae1f9c4f986a30fd2269c3f98989001213040f08347049605620f0cb150902124c32b86430fce1fcc4f9898915e21a8c1a384b90496082a038c07103c109ae4a985af0b0d095642e8c9b11ed0906146826a83b70fcc15982b50bfe0a34147851103c62e44209415f82be2cf45ef407184aa01c20c8c63905bd05164c489f080e301c432b89c30f5e201208ec81514b61f04412407197f20ca40ec800911fe213448e8871088a24ec1f98277197a163424b880514261cbc3b484970cae0474569802d019e051436180710322090204ac1d9012a076c4488851120624844ad8959042b14e40f6c6710c81076e04a81db123223ec44688490edd076e0ec81db103221ec43f888f042a037454989c50c86180424987f30fd207b439e8987185a2a2210ac1db017a21520edc1db0a72163468541db83b223fc426891d0edd02560ed889112b2085404a42cb88d20cac193831b01ae2a9407a82e703ae080c0d586c315f633c45c9848313a508560ec895b017714e43598640812b07640ed895b1122256429c86410fe6262413d88ad017621cc1a381d912b614e432087f30e4a26243f3879104f62554428831b06420c9c194832b11be231c14e82eb0c720b8416f834f01ea043c0eb893d040a2c0c04a8a5c83b7076c0f0c1d905e9076e0ec82cb03c207641658657017609ec10a82e503b222ac43889530602195c0ed834686030c6c190832711ba231414e863905d60b8416f810d03e22d2c1c142158cae02ec10a82e597ea2bfa10ac1d91156253468489530a6a21c448e884d04f6195c2f08a670f762314402863905360bac4c48347069e0c6c04e82df08d2075c24b86db042902ee0ec80bb05ca22444ad895905ff1acc64342e583b20b9417acbf912ad0b960ec81e105972fe444740bb83b2002405d889110a2240c490895b12b221cc297827b190e16cc3f387f30fde27cc4c487130baa174c1da8b770afe05bc0bc8bf714d228641c584b7088a24f205dc1d90cae0b2c2d981d90b9a223c29680ba859722344ab8bf5190d0ac60e58b4c852705d406b8a9c84f313b42e985d106ca09f435e426b90be31ac0b88ad684af2d64409425584ee300c65e41678b66149c0b340b98536169c54380b90a2a2da2122c31b131e19b414e8cad061a1a443478cf908de15c44eb42358cda0c54347869119f2166424e890c844f1b244ce87170e7e0b4414981e4844b195c398417182e22f4a10fcbcd0959087607182b484330c1410bc19503c908562c28675100a1c9459a42118f5e204a104c02f10bd08064d38cbc83ff055c04941ed934e315c27841538a5e054a0f0c65703bb2dc40edc9a91385076622b8008836f07b410485eb0bda16642e2403185360b7c1718169016a2614065833f01e6095c01882168367158413f81b303da08620d9c56104fe176c04641a983d208620d3c1cb0221062e34684d10cd612fa0c0c389094612744788ca71899044635881108267000c4c383f3197204ca0b3c27718b105962a780a2828f115c49d413387e60b3420780c501c2033c24a848305862fec279411d8cae125c603411b862a) (ReplayFast.packedGroup 6 0x1bec069875b0e261d5c00189870eaa27cc06b8a9d01fe03ec1f9891d11fe213400484c100e225345868b930a6a03dc23c820d09061a4c2da82150af209e2060c005014e24ec03883150cda02ec31c8505123a23fc4268099053609ec08c840b195a0c3408b80c104420b9c30c817501ae075c26f834d153a25343ad80ff04a604aa05dc0a704f6254c05d876d11b902ee0538953001201c400283150cda14bc2d9815f0d1e133c34940998642026405d88dc813300242208098817702ec0024099863601c465683150cda026431c850506520cac00484c10536001413d81190816045c17381d70182186426f81470a72190c39187e70fe61fa43f781a50f221b5439289870e260b1452d820517462e74062805717121b7c3be83090b62054c49a81750595051e04c863900e219b414d840b063632b4060861909be001408c811705ce075c053814712750306060872a828f029c48e88ff109a0264282832906562534095c535000a09ec0ba81470daa034c0954147800a035c29a83f304f61e3c3cb87db1726104407b848302a6286437e80570da104ae06b86d50e4a0b945c382030356306a04cc321013223740d888d881330c6c053800503f201c43368315195a04c404c863b025603d40a38164831f004400d883e828f190c3f986d505c902660fc831b00e20c5414d866d061a096c6568131014e001413d8119022e051c27481650a72190c3f387f30fd21fbc3c886d50e4a261c3898a5b173a06c40c783f301ae2e1c2098b93013211a20d8c2ff00090596038866d000a09ec4a985b30a5e05d40af80d70d2611e4167415f84f615e46174147863607e40388315053619b4186825b000a0464656811706520cac053827b0b8e33fc0a38953122a063c4a486430fce1fcc3f487ef0f221b544c3871301ee035c0a9c3f3170e2e4c0af81a10851051e053800504f60bfc0a9894c814f111c002807103b2189431e8627014e237419085f3143a1d5c5ae814681732d7c62040a785da0a6c13d81f9062a032c54380c502ca111c17680cb150e00dc31a87b70be6046405c81b112c2269405a86af13d624cc5a3831b014d059633686350fca2684221831b1282060c54e80f5159a066417140718b8e01c402386250c5218740b288ab1126229c0ee811f10e907760b285c700e2011c00285ef03ba22b20b2c5c700e21874314816511c2233c462835510ee33ec22186b882cb171c038861d0c4a186c14d8271171a254c1aa888f03de0ba455e82df02d226140b2833f04ca14820b2c2e903de059400343558b8e01c430e827112b617bc0ee800484e3171c038862706aa0d64138866486b3171c3f5807086ab00142e380710c4e111c2f781dd12790d0e22389228623233c22388c4800b0c44002861d0c4e28a219bc447119d0c46002861d0479051e0a3891284e3115c35c8cfa847b20bc223887084330a44331821900bd053618a829d0cda05e40348335018a0b140d28271047a15e41108693062211e4098814c866b19b40a8814908f204c434983110af22e0a196c4df062a014427f8ca9001a2d2a106c483092a0cb2087cb811125001605e85c7000a043a105c269041506de10681b684d7187c13540078546001a0d8c63903610cb6548899e817318e405c41b783de06da17ac3d307990a3e023809e806b188401a426b8a56337212ac04715d108d6358823484830c54277421f808e11ea10ac35917f5078e31d84c483c318e43a74007998e001a0efc04712b90606358818083b70c844cc41b1854a169a0d0c04514b905861798b7e828b182c374411d89421ce208dc59d1795043e0ec816081f321c429c885481c7257c13b87550eae27cc4b882b5056606f42fd89fb129a2cdc13540d18f7a1902067c0d100b30a3c159400586020c9c1908071000a216445780591702224c32187f313121cf417a806381c60acc1938821116222d40f0846880b30c9c43b85390c821fcc4c48b7702f20c9c45a882108d20c6c19088af0cda22c443b821511260c5465681310a7219043f787130fd2000c3f9872513ce09ec19580090982018c45d8327116a208419583290dbe1df423487170db61b8443b827b11620c242d986990d3e230410f8337163a0164670802503bd018e29c86410fde1c4c3f4898707e6033c5c9824108210016180832106360014071806301f223344648825042a21e4177810f0fe61cf415982870046068446c81db11a5043e3208a550a5a234c26c88d881f30c04002806306420c6c151810f05de1f04011811b0fce1fcc3c88989023a0bd418d806305de008c08d87e713e6038c3f9873d056617ec4ff828d0fd2261c3df81f906520c9c234871703c605142968255126e03e4166414581c60acc2ff814501f20b343608936828b0d5428982548237190452a852d126d043e32187f313120bd4058c0e30e7a0acc147828d056a0cac19481b103762392031c06304fa05e45164063902a2174430821510aa038c1958329064e11a437880630a5a14cc4368a5d10d607bc32180b115262a5c3f38601085a219a031c81510ba038c32087f30fd21cf44c382b301f21804209400586020cac1948321063601c400484c1000a018c42d88cd112a2094177829b088a008c46988d904ee295429688e90fde05e4389814480c70c8418d82a300c60bbc3e08023021e))) (q (q (ReplayFast.packedGroup 6 0x60c11381190c6a0bb45a6808f0536098c0628b69010e0d4c0cc81f50a8a04ac10a81d904f6249441a88e718822a7425887550eba03fc4f987b112ca25a2033c44700ce115c121406788a201e4120865700ce233c0ec8925110622e4193810108ae0864258808880cf090432b815f00f2046431a8b4d05da0a6c131803716d2066422b823d124a1f8c0bb80b500cd092e65b8924810f0bb431a829b16d2021c1308b6713d5057e223845702be090e228805c827304e40a4415f82be233c0ec807904960c5446e82530442090a129c45702be233c0ec8451124d057e03c815f0ac6092c22b863505e2194c2288215043201740028315124a061e11088dc82bf11441258457044e061c02ec92300ba057a0c3c457043201e41258315030e2374467822103b224920c3c457043201e408c824b0ce60c5404788dd030e26dc11083390eae249423c898703b2035c5824227844e220a125c24b08a2111c120424b88a2111c22b8079047a249465b8926848324c448881d8847b07644c0891284430c8411041ab85360ba40d5422783b2089c0238874844f00140ec888d0c4a18a4445854510ed054e0a9889e8443060c1e4421992260764493421582560764496420d837a33f2102c59f0a0507ee5338b15077a118c44e41dd88fa06c62ca85830ef106ae4fe891a82f3167c27d416581de03a43ef415382ea054a06dc62901b5057e44f892303b1054e06a8b84826f05d406a838c811304dc04481f303f60b420a7c3270202314a0a3c0ef01d2007209bc327020231fa095c96d000a245a091c4e119cd045645581bd1299044e3588bc481c700ec1ad407980f2291a070c26f1a2102f607780e90fad02ee5fc8872808b187405e4043808a010c28940ad8a5216443434079860222dc180845d047900c6148899d0e9627cc02f8a630d46093c2b582190b7a1c743e740298cae00242608005015a125c4e1816f02f21fe440287ff13e62624114878b0d461a9453a824b0dca01e437087a10e0e1f342de83990ad212ec1f989c7052a306409c80e1082a00a40a74005800a038c018828f006202ec002877711b900c605d8031000a22545b1803111560d0c0ec40e3817600c419583290642225407188dc81ef18e40f782e681c7001430e86430fe61b5406e81230232102c3f4898705ee1cf43f389f314d6030c08a40cf82b602bc02040c38bf627fa05dc005017605d430e8938817702ec00280d7006203dc02381d901861d5c4b8898b118a038c01880bb01ee0014061875712e2062402381d9123a23fc42682fd00d30cac06780d702ea0b5c382846900d205240a880fd890604e207bc8ab03b218943148893023e229a061c0b7000902ee00281750062030c05d828f137621d2061c0050062035c0ba832b065202ec30e86430fe61fa44c486d5130e00fc5c48b7710ea21fc08a40bb800a00c406b8175016e1d5c4c380b903b217cc0238923168e110c45140b99156039444740b782ea27c204cc2e9004502361748639198101c6174806d0c760afc1608a4b087a044c01b883e80b719b418a829d061a32b4174805b057e0b04525843d006e02dc1d5406d85d22812018c277000a16ac018405b85d20a0416e40318176141405c8423006202644628629001213041938005011a016c46e82910cc628743aa899d0e9627cc197830706661a9409b84af0431016e002817500620264462832704ee0d343aa89f3000a00c404c88c502ea035c193834d0eb21bec0938757130e1ca40c4829301fa01c418a829d0172108c3148009098223fc426808d066a01a4036806b12d22e3c3cf86db00b502ee01880990172108c4628953123a23fc13b80ba8183286c17240bb800a035c0ba85b30c520024260832705260d3407e87550eae27cc4c38b370d4e17e432f8661171e2e4c1cd40b980620264462808d123a213449d80b90a0a001408083f30c520c9c0ba80d705260b945a7827d04da1bdc25c8226817300c404c893b00620264462800502020c9c4a985b301721bdc17240b98c5226744f98c210e7d026619b81d88063023403880050232102c04c888f05d202e430d8625171a00c44a940b98132002405c8340806307bc0188a87018502e600280710132023444780b904ee0ba414d817501ae0a4c1a687550f7e27cc05d89530c722a7a05dc5b316aa1a9c46e84270196287c22a40b986360c8446e82411959026604681d90c4e111c4598884811f0c6c1908302811b01c4002811903f209ec046808f0c7a187432182f90fe6262404c80a782ea0d3204cc31b064e263c656829d0cda0c540658a87061a00dc05b880c811f023404780090c5222f400285f304f6035c5a38b090f1e1a74687408f811a023c3148310811f07641a0808d03b22314193800504f60404149408d84f60014053808d0be6187404780990172251204cc08d0c3a029c431408f811a18740538b8d053601c42e3840b06360c8428b88dd0cda110435d8766811b001404c8bc7014e0264046808f08820022047c8dd11fe213449d80050cc609ec0ba8a1d01ae2a743aa87570eb203fc4f98189130e1bec19986a50d462e1c25b820d1346105c1dd8150811b002422080bb014e213c04c893b01820cf419d808d011e001403883150cda09ec0ba80d7069a1d5c4c380f70a8232cc19640f7800a05d413d834d0eb2) (ReplayFast.packedGroup 6 0x8a439e87e713e629ac06180688223035c0a4814b047608dc23c8a890226229468c88a680c70c9c0318892821700ec30e86430fd2261c06b8b890fe61b540ba803f13120d24114873d000a246403488a881c30c54058803b0c3a190c3f986d513120024002817505ca0d2407a831b064e016c46186b1048902c601d861d0c861fcc4c480b102ea2db41a7826f10f102c6070803b0c3a190c3f986d5131205d406b8349069e049c04b80fb016221d207dcbaf0075038618a866d0076187432187f304522624004800502ea035c1a4831b195a04c40a584790d221ac45bb888c81a30ba40d940bb834a346205ac08708b2019e01d861d016a019c57e885480cf02d40338029000a21bc04386b10b3a069c2aa811110ae069410e897f0eb20d1c1338a48816b019c014800510de021c358803b064205ac42d88570cda044c23c8254811f1d0c361408186de0812014c029018101f601d861d0a660342014c0290102021a022cbcf007500a603e8045017600a203fcc090d4500a642c807f010e00ec30e86430fe600a40478856805300ec30e800510de00a432187e900061fcc4c487e70e9608d442d8663052200c453184d50a520d1c11884028053218442e881510e6195c01d80050c3a270c0ac87f90c8214a4018802880ff0014437803b0c3a021c29b86410fe6262403f810b10ae08d45a4885a80ff0384439404580fe011401d407f81f600ec30e807d010e21ac03f80b4811f15cc047410b90c2217440a860680ff001443786b10076187411a885b0cc601fc32087e70fe627cc4c486a3068e2d242d782670a46215203fc5290a6e21b442a82e900fd03ee05d806681cb004c00587d680fb01f4060c86501771164043407d810e116403e40b98c82023c3f9407d80761874002807d0642021c435885b10de08d405ac8570ae6029664c808f8e7a2042044c4130c022f6a03ec07d010f00ec30e801f0012219203ec07d01031164435407d88b200ec43980798c3a1fec1574067817600ee02e8067118a01e401d807d01122512033c03b0876017404088ab00f2019c01d808f089a25140c18371123a213449d84b101aa02e42ad808712ae167428181a519fa0ad409b827504d21cec19586df0f620292043c0d503060dc413b841b19fa1d643ae81a50df61ec453f812709960e1c65d408180ba01e4033803b011e11344a2818308160a6c04381ab111e09bc1a7875d0f6202d423c84a50102277c1d9893b027618ec43e40b580ba01e4033803b011e11344a2843b0de624ec3368186810f0174033803b011e11341b880870b3a154c2818a2f057a13840408c60814b1df405a408f80ba253403e808f115625140de80a4816b12c426581f707d1029603c817501aa1cd413a805d109a09a448e813706561b8438182b50e761ec436986ff01ca2e1401d843b139611fc090893b0db203ec0358138811f021c02e89450b8e01e40ba80670076017448e88ff087624ec5c684b103b6237418a81ab111e09bc0da834f0eaa1d5c3ae89f303121ca43d8814d099611fc0fb84c907d211e43bf804f0e1e15e432f823f0ad61a82043c05d128a255c35d805d007610ec49d84b100ce09dc03c8175010e02dc110875d11ba1ec43368c4f0991021e033805d0a2e0c541a58b7911b901f6226803a809f19b418a86928077019c02e8079125e00144ab804f0b3a154c01d88c5064e18a400486b107da0f5c2f6864f04ce06940ba83450eae25c454480c1115500ee02e892f000a255c027855300ce167403c803b128a00242f980470c4a2e3404788ab12a612ac0438385194900ee02e892f00f2035c0ba800512ae013c2a980670b3a213c35883ed03020f5c2f685e30c9e088c27d8267034a00ec60e807d11560c5c544866d0e7625fc08986d30eb211e424e8345029623c418d81310ae901f6033804f00ba24bc00289570aa6167435883d709f60d8c327803b03020fb42f685e304b2099c03c80d702ea145c04881a7062a0ae41a282830eae01f40528987067e078c55f818a809f0174497804f00ba23143148009064e01e406088ab051202d2060c07900ba00144ab86290012019c1938181062a237414880b588820304080893a809f0174497894d00ce01e405a88ab008e013c220893b07e6042c08a81368217017448e807906560ca40ba80dd037a03945448cfd13961cec13a878d0d5a1b6205ac05d129a24bc05a805d000a255c033807902ea035c1a487550eae1d644c386fb024e0484085894518020022085c0f5130e27cc06b829b123a213447f84410216060449d8b8d0d460c541f98b0d059a03ec46e8b9309060d9c3b182970b7216dc60d895300ae023444740b580ce0174497800512ae01e428b8181128a00242f9869d011f035c5844089829e0f52033c06700ba02244a2895b08762b2a044c44d00cd021e0488b4b15ca1f0a033c05d125e256c03c8067128a2604004406780ba24bc220805d12b6017449d83f3044a01e202ec44708a2017446781d91172249403c8457029e086202ec067023e019c31a82f108a201e42b1815f0fca076449580870482194c22b8215043201742d98183169a098c158837d125209dc05a84d50a4e30a2043c7e503b2114422b824b0431019e228844700f2019c113845702be086402e8087119e076449288b909620c9c13781f2810f)) (q (ReplayFast.packedGroup 6 0x5400580130c3618e431a863b109e20ec0cb831b05b600cc42981110fbe30246804111909e00540058013019602d608c844f016a1f8a065c01517b20392019c61b0c0a213c00a8013001620ec05780330fbe007c258817d01ca0a3c40f80cb062a06940888843148a34643f885790f620e9a088c315002a004c00587df02fa1bcc23c81108067213c05780150026077c250844f01ca0a3c0ba881f01960c5402781a50d2215e468c86b11086212c4dd803283bf0054005801302821f8a0cbc8230c6a213c0ef843d0c7202bc0cb82e9103607962988bc2832f213c4158831007a065a0efc43d0c6a213c31c80af0c3620ac418803d102e0bac177881f103614c40f641978192207a057c1e5015d057613285c48287011c32140af815e229c02e895303be21b2018c331006104de0238196804b0acc14682b5008e060c0908127069228b40ae8097004a107a057c143015e04da0fac327030102be0be805d12a602bc46081f38c4629420f2c4530285062e3f489a70fe626240c541a38c46007a0cac553145d056e1508a2a82af18bc605415581de0b1a057c0af028724ac0a0c00f016902be0578137889a2502057c05d12a602bc0378954815f130402e89530c3a007c4368183001224ac14d80af111604dc0748401087624dc0ed88d9062a19b4162814113be11e461b899a8283068c3da413780ba254c30e84c1015e222c004892b003e21b40c181371652252209bc88b00ba254c597845b04de2544563859d023f149452040af80ba254c260861d001224ac174811f01de03a43cd81c3019602ba08fc2e9150e02be46c80a186420602000c0010137197418e8291026d000632e831d0522188c320809b100a19e40008741133a1d343aa88808003197431186410136201433b8679077a0c7414882d505a605543aa875d0e960c1c182815b015e119412681950ace260c3878a19023e05040a187150efe00040f28aff03fa0f940504155863a0a4431182d50cba19dc33c83bd0d8a0d240ab8c770415026e18e82910c4626243a487510d8a0d24169830502aa091c04d81fd193a085a049c2910fce1fcc4ce874b13121cf40aa8adb01260aca0f3cbc90c85077633c81dd0ced05364d38003036a05320f1c537036a2ddc3ab8003134e05320efc91511ee2114064c17501aa011c53c828f17b628b43f9832b06520a3439e86d5056a142c093405981920162032c0650a9e086a0ecc4df155506f62ad8ae48317242435b81bd064a062a0decc5718ee1adc50c87a703cd06ce1b9836d0be1030e29980c283571d943c041a18cde1862089c657007618743f387f30fd227cc4c489a715e21a8c1a38a670b9207ea07dc03b0342215c07d885914f20c9c01d861d10c2217440a81fe81f7044c01d88690c3a019c31c81ab0a9e07bc21d851f0a3a219c30a85af14aa12c43f3879113e6305435385f9063603ec21541ab90aa00ec0d0885710c2217440a8b6e822700ec0d0885710d2187431e886110ba20541bf838510ce295425887e701561e444f9885b085e274407a831b064e216431c82a302250686434803b14f21fcc4c481ab10b60a74434817d17522ddc0d041ab8fe6262450341a789222be401d41a186360c9c42a809910b10646151819080cf019c432418f893e247a02ec63d00b9062e63b8347069205bc3d3418985360ba439b418794f200ea0c0c4b3007505e630684e1045e08ac12e830e82ef25cc15a41718cda1a420b5c5350f72279c16c864082bf33dc3204159885610a408281a0829f1a84353824914d105362c88a8e8277073c0e3835e827319e433d865d15bd04de3f387f30fd21d2c4c489a71371023e04781bb18d904ce1918269068d04ae1ff80b0823f0c7457389a91751045e1bb8178822b0f1c2d4408f90be0acc064808e80e30a8c1878071022e016a070c26901c1044e17080f705f50446507834882172f045958599129503f64d7867681f703d407b40e1812e09bc36c40dd94a6168c02840c3837a19140ef40b1875e00640c740639216018a04ac65904162fac50c40898c42141c637406d8c46190a034c1cf0589018e4758839143100be2ca867a801f00ec30e86430fe6262450e800f0076018c1908bf911bd003e01d861d0c861fcc4c48a1d00760cac194800f17f200ec30e86430fce27cc03180690fd2261c3f986d50e7a262442888ad120603745448a6b01120a34017806d18d605c41a7809715c501b61048a8880d327fc32b8920801f0bf414e80630076187432187e9130e1fcc11486d5131205d406b8bf905ca0d241a7803f024e248407a831b064e0cac1948097118e11a437287650e0e003c07d889100da24f4166802701860daa007c4951726003c0a54063812a018c01d861d0c861fcc4c48b6d00d2225204ac063016207e401d861d0c861fa44c387f30daa2624004800502ea035c5b682e506920d3c01f81271712236c46680f506360cac194898f012e069c04a829b05d2023403688d711b2234c06184d50a5204ca067c46902e2273a031c0e10cda0bf4058803b0c3a190c3f489870fe608a436a873d131200240ba80d705ca0d241a7803f024e03d418d832706560ca404b810b00c60a8c07b8111015e01a444d86e1019e1c0c07e8b0c8187025c5ca40698076187432187e9130e035c5c487f30daa05d401f89890692) (ReplayFast.packedGroup 6 0x3494043410382aa21a4007892704e2228c02e8945010e014c08180ad127e068c443812f0aaa059404881e902ea15e43a388bc8347021c02e894502aa21a408180ad127e195c0eb800f124e014c1378531190e2a143f983710aa615e43928bab0a0504be0438271114601744a2815510d2040c056893f001e249c02981a3011a185416182130e3e04ba056c6570159062e14d82e90585040e081893f02bf021c02e80791289040e0aa8869001e249c13888a30206221c0a6c1cb0411042619381130c85040e029801504e2228c0aa8869001e249c02e8945010e042445e81f102ca0dc40818a3115f10426137804b02aa21a40078927010e014c68f8579032902362a9872c80db195c4bd405384e2228c02e8945128601b402981cb050224fa029c8871286021c13888a300ba251403685390212023449381650b1a053449f805306e21004210847912f219ea075c3b106d206ac1f3408d82aa0992036c94301d6055413888a300ba251403688bd02be14e42968533110e044449f82e903de02340c48169040a2d9a0afc94300ba07cc4a2406d9286021c02e8945121e23bc41e862300da062c320406d810e01744a285250a5a14cc49f804b041213fc4938363092e1e2403640eb810e09c4451805d128a163430a829d01d60a6c46a88bd0cba188c4bd85390a66221c13e893e821309c44518017010e01744a289430212014c164893f110e0536299858d029a05ac3f487ff02bd0426084893f128601744a282818a6607ce0aa81f28213021c02e89451286163408485251a150426271815510d21cb4084427d8ab62a820d1c08704e2228c02e8945034a072c02a893e82ab01744a2861d003d04be1b8841908410476025861882071004005841881d70a7c15087de810f00ec0438887128e1874004892701d623541908b490eb2279c323868504fa250a075c61d0012249c081893f0c7a251c13888a30cda0c54379811d0b36138434781950d7501a60758068821b167410c4109801e249a081c087110e14dc30e81030c822774434408782aa04bc13888a3010e055408482b705920434046861f003d021e13888a302aa046417981a3058603b404341a384e2228c0aa829b025f068c45e410984e2228c1798a4b1446042409741f397aa21a20aac86902aa05d413888a305d207cc45e415590d2251c13888a302aa292c18a8b6311a909fe27185dc8063188c3318b6d0eaa1d6401889e70a5232320aac271114621a40078927128e055418a88d516c621a2084c271114603ac084415593fa1f7c164815484fb221c29888ed06e2085a11ac11103de0784200823483f707ec08882a50c3109e60628a8084e301744a28047003e09c443440b9808e14a405c4271907a23bc48780c882df0c7c0b7834884db2c7c51c4265801e21a2131c3fd03da186209dc4a5093e2efa005c00b027506ce00581b281c7002c07140d180160342130c00b04fd097600582a884b7002c1d4425380160d7a0a5c00b101103fe005839e81eb035455c40b580b61f5c12680b5003d016e01d805b14f102564c4841c80b7002c04a800f0fc6094c3f887b10fe626241af8361073e0ea41d5805b01ea1fd408e8183136e277c5b683270f46232c3d9863b13d103d6005822913120e7c1d483ab018a05d45b6814b0692232c098831b1959016e005800f0fc6094c36a8989073e0ea41d584790fea03140ba8b6d06920484465831b064e03d43d9805b16ee1e5204ac7d9012a1e8c00787e3087201bc3ef409580161fa44d387f30daa262400787e30ef61d4c1a88af914ce11e41de87f5018a05d401a8c7702420d2412480ff0129095618a817084a71e943bd875306a20322126c61d00750576282815c8323141415d40af832202ba0ecc1d9015d03ee07d80ae80cb019405740dd81ba02ba06dc0db015d092e53b80ae81ef03dc057408d811a02ba04cc099015d008e01180ae848f3354057424594ae02ba121cb1d015d09064b780ae847f27940574145828a02ba11ec5cb015d07860f080ae84771b340574235873a02ba118ccfb015d08be65780ae845714146314227964a02ba112cb45015d014602880ae84431b8c057421d992602ba10dcc91015d086656280ae842f325405740c7818e02ba10acb8b015d082653f80ae840b2a5c05741eb83d602ba0f8c1f1015d07fe1c280ae83fb16fc05741fb89ce02ba0f7c1ef015d07b631b80ae83bf152405741978a8602ba088c639015d03962a080ae8197151c057408b8a3602ba042c519015d020e282896280f71394057404b89be02ba019c505070d005629e80ae801700ec03d80850106005451b800b0066113c40b40338066188c01ec6430fe6262450140158816077a009c40b0281002e01e800b0066188c32187f31312012c1a4400b802a0394005801303061f7a025c327006500f60d18033904600f431a884f14f2208c042803305fa020c19f843d002a0c843f989890096207c1758a1d01c9012e01980498642198c3f387f30e7a26243a5828b13f100f601982fd10460214041804b00920cfc17382870536207c01d861d0642190c3f387f30e96262439e8a63068e08c4537403390460214041807b104e00cc024804b0076022c4158831007a032c60f82ef103e2dbc40d40cb8092012c15182e70636032c01d40339046020c03d8085104e)))) (q (q (ReplayFast.packedGroup 6 0x20d447380c8813f24c433688d10cd60874014809f02a5087600b8bc4813f00ec1268931043a1a5418a88d10d1a0c8400b809f005108762d08744843700ec0cc824d106a239c102c89f05721bd2101c92d14be1a3c3488cf90b32081204dc62301361902039c56100e5066e088823e81bb02bc342892c815f06640578119005200541418119005218740fc831b064e0c8419488b911a2037449886570c821fcc3f4897b134e2c541de8989027b20d447382bc81bb005400b8103027a2f1406e810d0336014c13840af8332187431e81f900ce087449486410fe61fa43928003134e0b3418d832706420ca419588b911a2044415781b504de24c410182070cda075c02b80cb043602bc164828705f62ed418a8976859b18740cc8772850f014c0af828c843b005410e828383460a0c473861d02261902141c931002e040c06e8282843b068c143804b04461fdc137821d006a2492143c32b0652005441a88e70c3a0e8423082831262195c32087f312f626245f682ce833320d4473863d03f2149429885391a1a24b402582230332068c1418931050e1fdc23082cd00ce29e43f987e9022626244d3832906562fb453382cf852e06c2166c19903550a1e29c892d0a6218f40fc8d0d0a4a06640d1821d03fa165c49285e704ce00d40d588648507005c0818bc501be081602987f6833314c431e81f91a1a012c29c892d0446149430e828312621674327805106ea066444f809101c6074446883211692198c3aa89f316b61a8c49285af044d074644f8315009e00340f941998096193c41a88e703f20ab40e88199040a0ae449287f314a90a0e298883511ce29e4140c6570fe61fa40898989134e0ca41958c73052e07720eac2b90fe5066e02581fd024629cc2cb866f0aee07540cd80e2845b10ec49a41c18536044430c40c786e2036c5408018806f18840e08a6e802f00dc00b866d045a031c0e381c5050108b6334866b051a0a0c01b81a5002e19b43068379039e13ec292803b049a19040a087f3113e08b446840c78cd219ac1468037002e19b430682870596031c0a088d104de1db4111892c859702340e581411105031e14186690cd6031c146408d8282227a031c06301190006031800083bb018c0ee40c980c60322049c0630125009603180248593018c355414f80c6053a070c06301c106c603181b08583018c4c141af80c606ba105c063041502a603180a8857b018c54c42bb80c629a215cc0630c0d067e031819e8157018c05542b780c61da2158c06318350aa60318904854f018c23442a580c6286214cc0630e1d0a5e03186ca852b018c370429380c61dd2148c0630d910a3e0318836850f19a4335828d050600dc00b860d051e05041438882851f0ab40fc81d0850f0dbc669423f83de08fa141c0170cd619a427485a3165600143fb42818282227c4688299110509b60a088d111062e9c49640f1932a2c6a059c26d07d500de30680370b460dbc28040378cd619a41464017850619a433583770c1a005c27d84ff0502168c01b81c7050d005e05986690cd60ddc3068501006e183c1478017038e006c25280f0806f19ac334860f006e00442528420851f19ac30786690c1a0ddc2808283050e129407f842101d20742143c66b0cd20a1a059c2830cd619a432a84e90af2168c5958019003600441f7827301ca03ec21d87a3096202ca141c55b0cd219ac1bb860d09f613fc0e58282851b006400d801101690a1e00c80b4850719a433583770c1e168c3418019002203c6210845301e10a0633586690c1a13ec27f85a304e3006c2fa426588e611d430c42158396039a04bc04b0396065c27e4089836a085203bc0e5009628ba03ac4e101b501ce0d185ec80c700ec0318097120d018e01d8397072a0e4c03b807500e6003c04488610892018a044c3d1079e022204bc453087603ec430890b0c42025a124c12f0d21056631781588187162406141178742045a038c13d00e1087e260845e8427130425441f38982129a0f8c4c10d75014e24e805283d3126c02941e58872014a0f1c44100a506ae22c805283470fb40294165897a014a0afc4a300a505562678052826f113c029412f8942014a081c6b100a503ee226805281eb0f1c1e140df83fa29ea004c6b10011036e2cd8a2e81b3168c0634097812e1b3c3d6409783062e62020c27712590026004803a803f0cc406d400980a600240c180470c861fc43d88b990fe61b5439e89890fce1e4408389b7145a01641248327003e23d407a80d50846049c04b8040803f014c023801f0011033e023801f830628b432187f3131226dc12481070fe21ec45cc86d5007e033c0238183145a09d432187f10f622e643f986d5007e1cf44c4802501b21d0c6354009808e007c029885d102a218432180ab0fe21ec43f982290e7a26243f389f3001203ec0be847f043e2ea459f810706ae0924247827514321b2453485b709b6037c60a81bb026d02363218af90fe61fa423e848d1312269c083820a810f0a9c27c4053825e040c02e8945010e0554434817500a6221c13781e3006a24fc102893280a704bc029827111460554434800f124e057c49f804b03960232097c15510d201744a2812f03ca221a097c05d128a021c09780ad127d04be13888a302aa21a4007892700a6072c2aa812f0af22902097c05d128a) (q (ReplayFast.packedGroup 6 0x6da017c8a108760232016c62314aa00b43f987e91312269c09980a9091a00ba0dbc89f001e215a0d0c03b0282068404e41b38b02164c14c410f918e21dc42c810f115d002e309840100160dc428041af8c1e19a433581b3084104ae00b811101ca012c112835d025604720d0c021117105ee3348cd082df19b400b88d6805b196c23e8af6804f0da40168027024d028e004821c810f005c348400785de04440cb81ef010e001c11780a282db32dc09b416b896203ea04fc4e3013d01ee088807b034105a62d1859b0031056622484530139050e13a81ae813b0504492404d8ee21fbc38987f313121f9c4f985b30c3e257c13b83290656175436b85d3076a02742bf82bb009900960128013125a23ec4248137019221ba012c013125a05640a187f30daa1cf44c488fb10920354012415f84f20ad20acc45310dd055e02380d502ea190c3f987e913121cf44d3834f056a0acc2fd82390ced05162008252827f004c229892c827b09d41348290820b003c01440ff85122f6a071c327022500861938021131903762ce8692804312c4311899d0f2227cc01086a714c217e41698429049e14340ac84b10c4627cc01086430fe21ec4330899d15aa108c3c888f50d4e197c4b3810514c20b4c12785f90852143417a817b09950336258816c816703a407780fe815700240f8409f8ab61cb2049c11103de07840cd8197046a05140b4840104b20984117828480ff072c091405185e60852018c12f0d1900ae23e82a480030054468802b000224b4468889f106a239c13683210cc600c445c807d008e066c2d7807e8063011c04986428003005444f8047106a239c00080ab0c85000601889310cba005444f863d008e20d447380af0642220c00088b900a21a8c2d7819b02d50146190828b1026202c4c48751134e0d1c531823312f900c633980af013e220c0af81df0346037a015c015113e011c38c8031002a227c4688047005625fc4b887ff0fd21904292852912522b64468816f002a20d4473831707f224c45278c770932082a015c015113e0a2c41a88e714de26cc01580cd06420d2409f8663060e1d344058b7b197e0ada018c015113e234402380b31259005600a8041006224c4496858d0076014429686ea806300ec00a892d00a214b40188017027a0c5407180dd0d2104f600a8041125a01443b688d081bb166c567815e810b05d436b4051810a00c4025803b002a039406e8883039601440ec84ff10ca0f1430e813d002e166c020828702ea1a441a783150eaa23444f9866306421a8c2d7819b044e22e41c78924827b15e4072804b126216a432b856d0336089c45c81571249037601d8015125a00c4042813d0af2163449880e311a20c8406e413d810a00c409e893101b206dc3f989890062005c0e8859b0fee014c34883150379074601880e3037b2d2446841b78076005458d892c827b00ec00a892d006204f45a087d2827b14e413985d30b5e328402580e5044e24943108afe826b060c49c408580760054018808503fe04d2032c9ad00c904d631e821f00a204d44414085807618f4018813d11060214028821e810b00c409e8883039607640258197002a07b4042856d044904f601d8015026b24b4073c53904e62b1a032ca23026a1f8a00ac13d11a20c8400a8ab50505005609e88d1064201940188553012200ec00a8625055a220c16581bd02461f8c11581a303ce039a09ec0650062154c01d801501c624c409e85311106072c091822b00de068a073c86505e6039a09ec03100ca038c49886570076154c00a862500da1dc42ca87e70fe61fa44f98989134e2dec09e88830396048c11587cb0345038e00b83150d1d0196018859d126207d401d4015806206dc432845d125e0144441801503fa167449840518096072c179827d00ca039c0f587e2802b06dc432845d125e00c40258223002a0ab427e80510122072c0718883015e07f4498809f002e074446881f303b6101c49281c1048507f6057883511ce0a0414141b7806206dc1228931046224bc0e581d903eb15e469241b7910609bc01d80af03322e92018c05d006205ae497808b80f224a2018c029126205ac2e381f5055600c41018669050e027a018c16b036e24c444181df00ba24bc2e38929062a234404f8031050e22e403d81fd022207bc04542ab92620aac18a80a111a10aae0fa888303060174497893114f21fcc4c4834906360c8419388d1117219b403841f5925201744978537036e05ac1378ba5015d06de02e892f125214a41558865036e09bc5d282ae82bf014c0af87f6836f220c0db88b903ea0aba0dbc1b7055f0aac432805d125e24a4294861f02d6171c32087f30fd226244d382af1262027c16482870cd2080a0dbc2cd05d20a6c155886500ba24bc49485290c3e05ac31f87f30fd21fc44c489a70f62060c1578931013e0b2415f847906fa06dc4ef8abd12490b36155886500ba24bc49485290c3e05ac1ee81a30c7e1fa43f889a70f62060c15784cd08f2027a164c31516da23420b5c2c9007501f603e892881d714cc3b8816b0fe61fa43ea8725000616240da8273040e13dc2eb8c8b004e03aa164c92d008224a4014853317590aae08c80288507093401d81990c8108fe1268af0813f00ec498821d005229e43f98989013e08fc5b6889f0556234211fc03b02a7) (ReplayFast.packedGroup 6 0x141a38755133a007c52c81ed011902f649888d10642187431e8001005e1d7c1a389b704f6297a05cc11307d1027627181c70e5900de085811b12b100be292803b0a6214dc29c861d013a00bc01b884111e602e445281d50c8502e604f894f196e03ec056409f853602b44a58111084600ec0fc801902d602e41ff866b03f6016c2298a8100560dcc0c181d3058a0c5404f40b980760064056816b0c3a02e4125824106fe0fc4214819d0f2d02e60948019015a0a34252804f03b6235a036c3ff0cd6070201bc02f007614e42988525009601b405e80370266256402480d901b604aa01bc02f00da02f401d8531009600dc03b83710412012408d81c7028a016c0e0846d084100de04e802f00da02f401d85310096044403b82090b3a046c0d288ad07fe00dc06988de80db00ec05c803b0a6201b404e40d38546130a036c0770af200ec53387ff13ce2952017c06d005e208445880d3017a035e03180fa81a700ec29c88c30a62231c10b8371017101b604e803b0a7214dc298894b117e00ec0108019129e23cc036409d807614dc298852501a624d402580d7127a0274517857904de200407d40d7807614c429b80d3126a14e411e80b881a710ec05ec03b017305040cc40af81d203bc3d1408d924a040445c405381ae035444f401982060064029821d0076023407d8029020a054c44f408d8032040c029808c813f18741378b770eaa27cc0b1803511a5023610e80fb017901ce30e8a2c803304a407d808d020602f4081808d015a006401d809f015e227c44180730052099c106409f820a023600c8103043a027c14340198076040c05c821d0b3a04bc14380d30282023441a88e7030a220c00c817b034a099c67e81ab0055034e05c8103043a04bc0a08014817303ec05c8103017b041400a40b9807603ec0568105113e00a406a80b8815b041449440a18a5214c4444409f8206068c06580de80030004497409780ba22aa016c893005a22b2002c8b9000a230a009c03b0026220c04b8879062a224403780fa812f028400980fb1105024e0cb81ef009604440f08a7d012d016e07680e901de016c05e407b875a102403d408381a60ac200dc01d1119004600d80108033155409140118032004402ac05b0fad007602e895700aa256409f886f003a04dc012800f02ea22a4496829d0106230c1748023033e0c6c18580930cae2c0407e408380ba255c02a8959003a23ec036c6230211015609f886f001e24b407d805500ba07c202ac13700ba255c01288a9062a0a7409f886f001e24b4336825504921a3c0b9813a803b01544378137003a256404f88a9062a06f200ec05d12ae04cc02a886f05e619cc09b8083015a007403685a5031e03b405440ad826e0a7402a816110dd020e02a886f00ba255c02880ad129501b602e8957010601744ab861f023e01b2041c5250122020a08fc05510de04dc2bc809f11520a74580805102c200742ad8090813f0174012895680ab027c4a584d500ba255c04181c912b2187c47d800f0c821fa400189a700aa2c040df84ed051e19ec1db812c813f047c0ba809e823f01740998956813f072c02e89570392256430f800f125a027c0a3818911861d1c1938579023e2d9204fc00f125a072c04f41c980ba255c01288a9001e24b40e4817505d2230c19381d103e203ea0e8c13700ba255c01288a9062a19b430f82550d1e04ec2cd81d0839304dc02e8957004a003c454892d062a067a09bc1370142236a0cfca4b13fa051c0cf41bd85e60e940de4137815204dc43788db064228743ac89e7039107460418b648393017453c8956837b292c511801c833f0724163418f83960a74161418583aa321a0bdc1a30aa617b20b8c015113d050e18a829d04aa33e43478b130f9223e2089c2970f05025614f8ce880cf09dc29986d68093073c0728aa0805700ac42d83210302039a018c03b009229e2015c11310e6039c01d863d00ce205442e814310ae02ac53c87f313120ae45d4885506360c9c42c82a302e202544358031005505c633681710d1e1f240c741738f920c6c0c041438076039c0898873062a19b453c87f3131205f45d48b7706360c9c42a807110b104a62cc85a10519044e01d865701ce093421b4063807629e407c87e9134e1fcc4c48657049a018c0ee819f069d03e63f389f30cae2dec194811281cf03ec033409788020514117809e810f00ec5e78a748057021c437809710aa09ec01d863d01f2093440a885d10e62bfc68586d70fe61fa42c5857d030a05cc4c489a717ee00ac58a408790de021c439818704021fa2043c03b0c7a07c403380e7010e05ec0c740e790de00ec12681bd02fa019c18a81cb10b609dc5778208812b00ec0be824d102a217453c8a2d0fe6262439e810706920ca4190885b062a050c42b403182fa00ec126859d0aaa00c442b8009014629e451684790fe2099c3d881290bd900c62ce8067062a072c13f885b017a198c190818b0062216404a8812812f215404b859d03a1025e01d80e710dd00c6126803b0d46005c03381df0062040c43785b30d0a025c42a41df80ce07440e581d9166e21bc2aa8a4083a3019c01d885504de2b1c2988076837b190c3f98989079604ca0dbc05d14f222aa099c025115102a60a0892c805f00ec58c8a78805b207444b805d115600bc01681ab01f6))) (q (q (ReplayFast.packedGroup 6 0x11fc02c80c5024e052403580e080b30a741628275034a0a540d98a6c80af26dc0264053808e009422988bf064e00ec01fc4870055008e0238025004600fc026c453005500fe01d863d030629e43f987f113121b543d8803f00920c9c671898f08760c5445d84b113be132c0fb847900a50126243803a808b292c4fe805b16ea02d2011c047004a00ec174829b08a6008c015831b090d00de013803b0c3a011401b801900921aa432085330035012600c802900561fcc4c48175016e2ddc00d40378076009c01b80290056009430e863d14f2060c3f387f30fe21e444f989890daa1ec401f8049084612c45b989df11ea132c0fb8479009a014e34881f10b8e014659f8ba9019a09a419580b8809b00ec30e86550cda06bc1288879018a016c0908b87031a020a024c029004a10ec015803b030629e43f9898916ee2212022c889007600a40158047008a02841378ba4808b060c024894b004a032c21d80451269012601d863d0b8e26ec0f8831b064205bc0a188d6808b00ec010809f117d00de014802b007618740128315002605d45bb87550eb227cc4f386a911ae03ec190802516b608b2014c4530049009e01d861d008a009c44886410fe626245218048804f01144a780250076187432087ef0e261fcc36a81f910a2102c014804d16ca1b5c195832704ce231c0928167027a25643b2856108a621cc027805b0316069401b8d190b26009a027c1c3035100a601d861d005201345b240458076253c01285290a6e22440268029008901360ba845310e500a618d83270052231a024c0fb000d01164cb81868083011402085c7005e011e07d8024808b00ec2bc8479164501060f48006807b012c0e0403980e600ea01bc61f0c1100ce21d823a8063012c024402f89d200da014c29b013100960828000803f02cc42340158076055c00a890310a2032200ac01f004a005402380190146060c3218479145a1fcc39e822901aa054411b82b4803f05d40238938802b005447988410191005606a804701490036000800f005500261d18116800f050400040058c3e14c45a94001800200ec045800511ce000401d861d01f2190a002c007106a239c00080c1000a002419582a7052e023c4bf87ff14ce31dc0d84009800a000406088e7106a00343ab80091681003650e80c08013160c2ca86570eaa1d5c4f98971134e08fc047867908c60a4a003c001018205fc41a88e7000a0ab40298275069e1cd43ab81bb035a25c44d38a3500b2299c63b8659077a0b02002c03b0002195c30e88e7106a00144418a79005e1fcc3f480f912f626244d38679077a0af2002c03b01821874002803d1171001644f81cb000219cc01d863d02e21ad400282190bb2066a002c89f03120004339803b0c7a05c435a855500fe072c10780d1034602043fb8165000a078c4924005839600ec00086570c3a108c019864315f201843f48479134e19dc2bc8091156611dc3f1400191ce20d4498800111a200144418009003202a4020800d005600a400380871171001e01d8159000e14b4026400d801a227c01d8931001200640548015018624a200ac01f064e22e418d803b1262002400c804101520014441800111a2187400a852d01090056151866d022203dc123811d086a02fc03d80150811007e01d8931001200640548bcf12bd003602289310002234418a8005110600242ef802b003e006402080a6801300ec018802900120032018c03b11ce20d4064889f0302007e498800111a20c5400288830cda0c6c1938071117100261338005110624c400088d10cda00ec473801f008200642ce85550012033c05185ed0bca00ac1e081f3075a11bc01881c5039a2bd412e831302ba001c22481a0806319b461a810d0c2a06440ae8312803f24c400288830002234413b889f03960c5414e82c502e219b40548a5f0b3a177413f855501ba03d428181f30072052c2378178802b012c0cd81110b86099412f833b0625003630e81b8800b24c400088d10cda00ec002892904360c5400680eb04050036137800111a2086c14e8931062a0054017803b0c3a18f400286410fd2000c3f987250daa26240148929106a060c0f88c410b8e0ca41958327117200c400f81b5001900c618a8015005e187432087f10f621fa400187f30e4a19b426684cb08f212c4027864b124a15e42ec863b04d6022200fc01f034a0b140628b870171007e1038057017100361d883b509ed0016017803b0c3a239c41a8205126200044688315053a0034018801f000a025405a403180ca0afc4d681cf00a9001600280a9001a00c445c801f05d603ca018c27b007603c453a401f92620004468803b062a0a740178069178600aa006c9310002234400a803b0c7a00140f883150cda00340b481550d250016498801902fa00bc01d861d16a5000601d8321000a121c01d863d05fa000449880050156227c0f8802b0052007c44182cb0bba0144179827f0c2a26d43f1401f80762784002c03b05fa24c400c801f000a07e41364005807618f417e800114be0c841088883005200ec31e82fd0002039c00c8a5f0642198c30e86a307d616bc0cd8277000a0d1c3aa899d00be075c0188a25113d007e498803b0c7a0bf40008a5f064202f4441807d04ae00ec00c863d05fa000452f83210cc6187435183eb0b5e065c025819b04ee) (ReplayFast.packedGroup 5 0x8421f893c803f03ec5b5802e8013002400a802a801301740168037001201dc032807f00620514001801f0ade16a2004c4530096032c01e80090536044401c807f00e60514008800304ca096c2368cc302b500f6023805100a5000e01e800280130024001407f813a000a03ec093000500c6018800280ef01dc001400b8016000a00bc017000501ee06e800280f3031c001407580ea000a039ca73000501c613f800280d70654001406981b2000a033c10d0005012e025800280cb039400140638412000a030c1890005017e225800280b3275400140338066000a02bcb270005008e0118bbc80ab166c001405389fe000a028c1cf0005013e0e38002809b168c001404786f6000a022c4e10005010e2aa800280831674001403f8396000a01cc371000500de456881d01ad00d61ff80d2805b00b4026402f9042018a016c02d115a256c01a802f01f500d60a68002805f231c010893d005e000a016c03b005a29e43f9898913b6000c32b87e9134e00d40e589c903b100d60718876805f039404e8220804713a4001c03b004601e40014029912e2074031400f90b200544494003807602b4011800f000621aa007c02311e621040078935006a2be453c8499090a1fcc3f48989134e2874195820a801f008c03781e4800710fc0b689348003003c0008029053a0a6c01c8479007600bc001813900861fea017c03b00720464014829f0542015400780010c2a0dec0e7850109fe1494017812f093e2b3c5e0402f8052046414f82a100aa073c30a800f00020dec27f85250a0200e40ba803b0c7a0a6c14e8ad1007e07a4020802f006e236a01fc29f0542015402d803e808710ec588403f853a0c6414f86170c2a0dec0e7850109fe0b1c00f865104262e7c1d68555022900e60078001023200a414f82a100aa016c1b98832806f230c04d8956805300540148895006e06dc3f98989012e00e409980190306064a01cc277002a06dc4ec87f2805300541518893064e00a201bc015006e0a8c0164037802a22541908029802a2f5c0db4027802a2282012c0151159008e0238025000600a40158015114a00ec53c87f10f621fcc4c4843b002a20740c188a10962132c0fb803b0c3a019c0284003804e00ec30e8025006e011c011800305d2114c022802b062a060c01f832906560c8446b88251192291403380390fe2007413382750f621584027829508fe016c0d980bb031500fe01d802508a600fa001c027006e008c023802500a600ec294861d09aa29143f387bf00861fc43d887e900061fcc11486d5131207e4156810700ae0c6c19483270642263c65688b1021e0c54098818311d2)) (q (ReplayFast.packedGroup 4 0x189401f802d001e01c402d8061058a0c54004400f801e01fc02d400f80c2231c193804880170034001802b0076002c0128019002a003c1ec8874801f000c015800b004a006400a81b70fe21ec43f989890fce27cc40e88970306189421d80270962132c0fb83dd020e0d3c1338275029e16bc02f400b81f600ac00a80288007000c0034009931e2ada001c45300ba003c00488ff0016005c03e8003112e00744b98a788007002c007804b00da000c02680550021002e0048903034e03ea004c03b0056005407d800f0012044400b804b00ee013402a800b003e0a6c03680b0803f15e430e881d0046015c139853908c200d432388950fce1fbc4f9871306662644154400b80aa013400b807d009621d403683ee8007005c0058002801f03ec007885d11fe22c400f8903002e012c010803111d50076156803900ca018c0348075034a057c138400f807603ec004800f00c6012c032806908760074027802f004201640748078805f02bc019401d887601dc02a8069007206941388279005e224c0bb8a78801f002400e802b007e003c0d28021006e2a2c53c4037807e012c00b88a100630004131402f804200cc45080c501fd0076015800900ce007430e8134803f03ec00f806f11fd007e339801e805b010c00e401f8076002400f88c701f6) (ReplayFast.packedGroup 2 0xe114c0018625007600ac0008175000a14b413b86d6800b000c002801a8003003407d8003001600ac01d81a70002002400b800f00f60f64009400f8016069c015800100120104252849f002201140354009800600ec1ec88908003000c01d80010b8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h58 h63 h64 h100 h108 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z991 u28 28),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z322 71),Z3989,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1227,Z2335,Z3188⟩,⟨⟨Z503,Z4098,Z503,Z503⟩,Z1467,(R Z2592 u122 122),Z3439⟩,⟨Z776,(R Z1787 u36 36),(R u22 Z2760 22),Z3691⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3905,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1023,(R Z2168 u122 122),(R u57 Z3002 57)⟩,⟨⟨Z360,Z4026,Z360,Z360⟩,(R u121 Z1271 121),Z2367,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4128,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u63 (R u32 Z1557 32) 63),Z2645,Z3510⟩,⟨(R u65 Z854 65),(R u101 Z1891 101),Z2793,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3927,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u22 Z1100 22) u30 30),(R u108 (R u100 Z2254 100) 108),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z431 65),Z4045,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1337 u122 122),Z2435,Z3320⟩,⟨⟨(R u14 Z656 14),Z4148,(R u14 Z656 14),(R u14 Z656 14)⟩,(R (R Z1604 u96 96) u127 127),(R u100 Z2676 100),Z3574⟩,⟨Z884,(R u101 Z1933 101),Z2839,Z3787⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3949,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u71 Z1172 71),Z2276,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u14 Z458 14),Z4082,(R u14 Z458 14),(R u14 Z458 14)⟩,Z1390,(R u121 Z2519 121),Z3384⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1704 65) 101),(R u100 Z2692 100),Z3620⟩,⟨Z926,Z2026,Z2903,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z997,Z2112,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z331 71),Z3993,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1239 57),Z2341,Z3200⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,Z1475,Z2601,Z3452⟩,⟨(R (R Z808 u78 78) u96 96),(R u108 (R u100 Z1846 100) 108),(R u22 Z2766 22),Z3708⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3912,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1049 u5 5),(R Z2191 u44 44),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u1 Z389 1),Z4030,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1279 121),(R Z2379 u78 78),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u108 Z576 108),Z4134,(R u108 Z576 108),(R u108 Z576 108)⟩,(R u63 (R u32 Z1562 32) 63),Z2649,Z3528⟩,⟨Z866,(R u101 Z1898 101),(R Z2803 u86 86),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3931,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1137 7),(R u108 (R u100 Z2258 100) 108),(R u108 Z3084 108)⟩,⟨⟨Z443,Z4051,Z443,Z443⟩,Z1341,(R (R Z2458 u44 44) u64 64),Z3327⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4153,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2680,Z3579⟩,⟨Z904,Z1957,Z2863,Z3820⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z3953,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u32 (R u22 Z1184 22) 32),(R u37 Z2296 37),(R u121 Z3136 121)⟩,⟨⟨Z476,Z4086,Z476,Z476⟩,Z1422,Z2541,Z3390⟩,⟨(R u71 Z748 71),(R Z1734 u36 36),(R u37 Z2712 37),Z3644⟩,⟨Z945,(R Z2034 u36 36),Z2909,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1004,(R (R Z2140 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z337 7),Z3997,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 Z1248 57),(R u14 Z2345 14),(R Z3207 u122 122)⟩,⟨⟨Z531,Z4119,Z531,Z531⟩,Z1498,Z2616,Z3458⟩,⟨(R u1 Z817 1),(R u100 Z1867 100),(R u22 Z2771 22),Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3919,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u22 Z1077 22),(R u108 Z2200 108),(R u121 Z3027 121)⟩,⟨⟨(R u1 Z401 1),Z4036,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u63 Z2388 63),Z3304⟩,⟨⟨Z599,Z4138,Z599,Z599⟩,(R u63 Z1566 63),Z2656,Z3540⟩,⟨(R u22 Z875 22),(R u37 Z1906 37),(R u63 Z2808 63),Z3762⟩⟩,⟨⟨⟨Z152,Z3935,Z152,Z152⟩,(R u7 Z1149 7),(R u108 (R u100 Z2263 100) 108),(R u108 Z3098 108)⟩,⟨⟨Z450,Z4056,Z450,Z450⟩,(R Z1362 u28 28),Z2485,Z3335⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4158,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,Z1659,Z2684,Z3596⟩,⟨(R Z911 u86 86),(R u37 (R u7 Z1973 7) 37),(R Z2880 u64 64),Z3826⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3957,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u22 Z1194 22),(R u101 Z2313 101),(R u121 Z3150 121)⟩,⟨⟨(R Z487 u78 78),Z4090,(R Z487 u78 78),(R Z487 u78 78)⟩,Z1429,Z2564,Z3425⟩,⟨(R u32 Z764 32),(R u100 Z1752 100),(R u101 Z2736 101),Z3661⟩,⟨Z958,Z2064,(R u57 Z2920 57),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1018,(R u108 Z2145 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z341 7),Z4021,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1254 57),(R u14 Z2349 14),(R u63 Z3226 63)⟩,⟨⟨Z546,Z4124,Z546,Z546⟩,(R (R (R Z1550 u78 78) u86 86) u96 96),Z2641,Z3503⟩,⟨(R u65 Z840 65),(R u37 Z1885 37),Z2781,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3923,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u22 Z1089 22),(R u108 Z2250 108),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z422 65),Z4041,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1325,(R u63 Z2401 63),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R Z625 u5 5),Z4143,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u63 Z1572 63),Z2665,Z3568⟩,⟨Z879,(R u37 Z1911 37),(R u63 Z2821 63),Z3778⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3943,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u71 Z1165 71),(R u108 (R u100 Z2267 100) 108),(R u57 Z3110 57)⟩,⟨⟨Z454,Z4060,Z454,Z454⟩,Z1367,(R u57 Z2497 57),Z3351⟩,⟨⟨(R u7 Z714 7),Z4163,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2688,Z3616⟩,⟨Z919,(R u101 (R u71 Z1999 71) 101),Z2887,Z3830⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3983,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u32 Z1199 32),Z2329,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z496,Z4094,Z496,Z496⟩,(R Z1445 u96 96),Z2586,Z3433⟩,⟨(R u32 (R u14 Z772 14) 32),Z1757,Z2753,Z3670⟩,⟨Z970,(R u57 Z2076 57),(R u57 Z2924 57),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z992 u28 28),(R u121 Z2102 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z327 71),Z3990,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1229 u86 86) u96 96),(R u14 Z2336 14),Z3192⟩,⟨⟨Z509,Z4099,Z509,Z509⟩,(R Z1468 u30 30),(R Z2593 u122 122),Z3443⟩,⟨(R u32 Z777 32),(R Z1788 u36 36),(R u22 Z2762 22),Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3906,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u22 Z1025 22),Z2170,(R u57 Z3003 57)⟩,⟨⟨(R u71 Z366 71),Z4027,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1274 121),Z2369,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4129,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u32 Z1558 32),Z2646,Z3512⟩,⟨Z859,(R u101 Z1892 101),Z2796,Z3755⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3928,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u22 Z1102 22) u30 30),(R u108 Z2255 108),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z436,Z4046,Z436,Z436⟩,(R Z1338 u122 122),Z2439,Z3321⟩,⟨⟨(R u14 Z661 14),Z4149,(R u14 Z661 14),(R u14 Z661 14)⟩,(R u32 Z1614 32),Z2677,Z3575⟩,⟨Z892,(R u101 Z1936 101),(R Z2856 u127 127),Z3789⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3950,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u71 Z1174 71),(R u37 Z2278 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u14 Z459 14),Z4083,(R u14 Z459 14),(R u14 Z459 14)⟩,Z1391,(R u121 Z2523 121),Z3385⟩,⟨(R u71 Z739 71),Z1712,(R u100 Z2693 100),Z3632⟩,⟨Z938,Z2031,Z2906,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,Z999,Z2117,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z332 71),Z3994,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1242 57),(R u14 Z2342 14),Z3204⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,Z1477,Z2607,Z3454⟩,⟨(R (R Z810 u78 78) u96 96),(R u108 (R u100 Z1849 100) 108),Z2767,Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3913,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1072 u69 69) u86 86),(R Z2193 u44 44),(R u57 Z3013 57)⟩,⟨⟨(R u1 Z392 1),Z4031,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1280 121),Z2382,(R u63 Z3237 63)⟩,⟨⟨(R u108 Z581 108),Z4135,(R u108 Z581 108),(R u108 Z581 108)⟩,(R u63 (R u32 Z1563 32) 63),Z2651,Z3530⟩,⟨Z868,(R u101 Z1899 101),(R Z2804 u86 86),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3932,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1139 7),(R u108 Z2259 108),(R u108 Z3095 108)⟩,⟨⟨Z444,Z4052,Z444,Z444⟩,Z1355,(R (R Z2460 u44 44) u64 64),Z3328⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4154,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u100 Z2681 100),Z3589⟩,⟨Z905,Z1958,Z2866,Z3823⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z3954,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u32 Z1187 32),Z2299,(R u121 Z3137 121)⟩,⟨⟨Z480,Z4087,Z480,Z480⟩,Z1423,Z2560,Z3397⟩,⟨Z758,(R Z1735 u36 36),(R u37 Z2716 37),Z3645⟩,⟨Z947,(R u100 Z2049 100),Z2910,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1005,(R (R Z2141 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z338 7),Z4017,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1250 57),Z2346,(R Z3209 u122 122)⟩,⟨⟨Z535,Z4121,Z535,Z535⟩,Z1499,Z2618,Z3479⟩,⟨(R u1 Z819 1),(R u37 Z1873 37),(R u22 Z2772 22),Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3920,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u22 Z1080 22),(R u108 Z2205 108),(R u121 Z3028 121)⟩,⟨⟨Z410,Z4037,Z410,Z410⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2389,Z3307⟩,⟨⟨(R u14 Z602 14),Z4140,(R u14 Z602 14),(R u14 Z602 14)⟩,(R u63 Z1568 63),Z2658,Z3563⟩,⟨(R u22 Z876 22),(R u37 Z1907 37),(R u63 Z2811 63),Z3763⟩⟩,⟨⟨⟨Z153,Z3936,Z153,Z153⟩,Z1151,(R u108 (R u100 Z2264 100) 108),(R Z3100 u122 122)⟩,⟨⟨(R u14 Z451 14),Z4057,(R u14 Z451 14),(R u14 Z451 14)⟩,(R Z1363 u28 28),Z2488,Z3337⟩,⟨⟨Z705,Z4159,Z705,Z705⟩,(R u37 (R u1 Z1666 1) 37),(R u100 Z2685 100),Z3613⟩,⟨(R Z913 u86 86),(R u37 (R u7 Z1974 7) 37),(R Z2881 u64 64),Z3827⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3958,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u22 Z1195 22),(R u101 Z2320 101),Z3158⟩,⟨⟨(R Z488 u78 78),Z4091,(R Z488 u78 78),(R Z488 u78 78)⟩,Z1434,(R Z2565 u58 58),Z3427⟩,⟨(R u32 Z768 32),(R u100 Z1753 100),(R u101 Z2740 101),Z3663⟩,⟨Z964,(R u57 Z2067 57),(R u57 Z2921 57),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3900,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1020,(R u108 Z2147 108),Z2999⟩,⟨⟨(R u7 Z342 7),Z4023,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1265 121),Z2356,(R u63 Z3227 63)⟩,⟨⟨Z548,Z4125,Z548,Z548⟩,Z1553,Z2642,Z3505⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),Z2784,Z3737⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3924,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u22 Z1092 22),(R u108 (R u100 Z2251 100) 108),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z424 65),Z4042,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1328,Z2404,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z644,Z4144,Z644,Z644⟩,Z1590,(R Z2668 u36 36),Z3569⟩,⟨(R u22 Z881 22),(R u37 Z1912 37),(R u63 Z2824 63),Z3780⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3944,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u71 Z1167 71),(R u108 Z2268 108),(R u57 Z3111 57)⟩,⟨⟨Z455,Z4061,Z455,Z455⟩,Z1374,(R u57 Z2499 57),Z3353⟩,⟨⟨(R u7 Z716 7),Z4165,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R u65 Z1692 65) 101),(R u100 Z2689 100),Z3617⟩,⟨Z921,(R u101 (R u71 Z2000 71) 101),Z2894,Z3832⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3985,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u32 Z1200 32),Z2330,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z497,Z4095,Z497,Z497⟩,(R Z1446 u96 96),(R Z2588 u122 122),Z3434⟩,⟨(R u14 Z773 14),Z1758,Z2754,Z3675⟩,⟨Z976,Z2086,(R u57 Z2925 57),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z995 u28 28),(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z328 71),Z3991,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1232 u86 86) u96 96),(R u14 Z2339 14),Z3193⟩,⟨⟨Z512,Z4100,Z512,Z512⟩,(R Z1469 u30 30),Z2594,Z3445⟩,⟨(R u32 Z778 32),(R u100 Z1799 100),Z2764,Z3701⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3907,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z1028 22),Z2183,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u71 Z368 71),Z4028,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1276 121),Z2372,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4132,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u32 Z1559 32),Z2647,Z3515⟩,⟨Z864,(R u101 Z1895 101),(R Z2801 u86 86),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3929,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1132 7),(R u108 Z2256 108),(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨Z440,Z4047,Z440,Z440⟩,(R Z1339 u122 122),Z2444,Z3322⟩,⟨⟨(R u14 Z663 14),Z4150,(R u14 Z663 14),(R u14 Z663 14)⟩,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2678,Z3577⟩,⟨Z894,(R u101 Z1937 101),(R Z2858 u127 127),Z3791⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3951,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1175 71),(R u37 Z2285 37),(R u57 Z3123 57)⟩,⟨⟨Z460,Z4084,Z460,Z460⟩,Z1392,(R u121 Z2525 121),Z3386⟩,⟨(R u71 Z742 71),Z1729,(R u37 Z2703 37),Z3635⟩,⟨Z940,(R Z2032 u36 36),Z2907,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1000,Z2126,(R u121 Z2939 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3995,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1244 57),Z2343,(R Z3205 u122 122)⟩,⟨⟨Z522,Z4117,Z522,Z522⟩,Z1495,Z2613,Z3455⟩,⟨Z811,(R u108 (R u100 Z1853 100) 108),(R u22 Z2768 22),Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3914,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1073 u69 69) u86 86),(R Z2194 u44 44),(R u57 Z3014 57)⟩,⟨⟨(R u1 Z395 1),Z4032,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1288,Z2383,Z3301⟩,⟨⟨(R u108 Z585 108),Z4136,(R u108 Z585 108),(R u108 Z585 108)⟩,Z1564,Z2652,Z3531⟩,⟨(R u22 Z869 22),(R u101 Z1901 101),(R Z2805 u86 86),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3933,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1141 7),(R u108 (R u100 Z2260 100) 108),Z3096⟩,⟨⟨(R u14 Z446 14),Z4054,(R u14 Z446 14),(R u14 Z446 14)⟩,Z1358,(R (R Z2461 u44 44) u64 64),Z3331⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4155,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2682,Z3591⟩,⟨Z906,(R u37 (R u7 Z1962 7) 37),Z2869,Z3824⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z3955,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u32 Z1191 32),(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨⟨Z482,Z4088,Z482,Z482⟩,Z1424,(R Z2562 u58 58),Z3408⟩,⟨(R u14 Z759 14),(R u100 Z1749 100),(R u101 Z2729 101),Z3647⟩,⟨Z948,(R u100 Z2054 100),Z2911,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3895,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1008,(R Z2142 u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z339 7),Z4018,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1251 57),(R u14 Z2347 14),(R Z3210 u122 122)⟩,⟨⟨Z538,Z4122,Z538,Z538⟩,Z1533,Z2624,Z3500⟩,⟨(R u1 Z823 1),(R u37 Z1879 37),(R u22 Z2773 22),Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3921,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u22 Z1082 22),Z2211,(R u121 Z3029 121)⟩,⟨⟨(R u65 Z415 65),Z4039,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u63 Z2392 63),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R u14 Z605 14),Z4141,(R u14 Z605 14),(R u14 Z605 14)⟩,(R u63 Z1569 63),Z2660,Z3564⟩,⟨(R u22 Z877 22),(R u37 Z1908 37),(R u63 Z2815 63),Z3764⟩⟩,⟨⟨⟨Z155,Z3940,Z155,Z155⟩,(R u71 Z1161 71),(R u108 Z2265 108),Z3105⟩,⟨⟨(R u14 Z452 14),Z4058,(R u14 Z452 14),(R u14 Z452 14)⟩,(R Z1364 u28 28),(R u57 Z2490 57),Z3339⟩,⟨⟨(R u7 Z707 7),Z4160,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2686,Z3614⟩,⟨(R Z915 u86 86),(R u101 (R u71 Z1988 71) 101),(R Z2884 u64 64),Z3828⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3981,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u32 (R u22 Z1196 22) 32),(R u101 Z2322 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z493,Z4092,Z493,Z493⟩,Z1435,(R Z2566 u58 58),Z3430⟩,⟨(R u32 (R u14 Z770 14) 32),(R u100 Z1754 100),(R u101 Z2742 101),Z3665⟩,⟨Z966,(R u57 Z2070 57),(R u57 Z2922 57),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3903,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1021,(R u108 Z2156 108),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u7 Z343 7),Z4024,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1268 121),Z2358,(R u63 Z3230 63)⟩,⟨⟨(R Z567 u28 28),Z4126,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u32 Z1554 32),Z2643,Z3506⟩,⟨(R u65 Z849 65),(R u101 Z1889 101),Z2790,Z3752⟩⟩,⟨⟨⟨Z88,Z3925,Z88,Z88⟩,(R (R u22 Z1097 22) u30 30),(R u108 Z2252 108),Z3052⟩,⟨⟨(R u65 Z427 65),Z4043,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1331,Z2412,Z3318⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4145,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1591,Z2674,Z3570⟩,⟨(R u22 Z882 22),(R u37 Z1913 37),Z2829,Z3783⟩⟩,⟨⟨⟨Z179,Z3946,Z179,Z179⟩,(R u71 Z1169 71),(R u108 (R u100 Z2269 100) 108),(R u57 Z3112 57)⟩,⟨⟨Z456,Z4062,Z456,Z456⟩,Z1388,(R u57 Z2503 57),Z3359⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),(R u100 Z2690 100),Z3618⟩,⟨Z922,Z2011,Z2896,Z3833⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3986,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u32 Z1202 32),Z2332,Z3186⟩,⟨⟨Z499,Z4096,Z499,Z499⟩,Z1447,(R Z2589 u122 122),Z3436⟩,⟨(R u32 (R u14 Z774 14) 32),Z1763,Z2755,Z3689⟩,⟨Z977,(R u121 Z2093 121),(R u57 Z2926 57),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z996 u28 28),(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z330 71),Z3992,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1235,Z2340,Z3199⟩,⟨⟨Z514,Z4114,Z514,Z514⟩,(R Z1470 u30 30),Z2600,Z3446⟩,⟨(R (R Z807 u78 78) u96 96),Z1817,Z2765,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z1032 22),Z2188,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z387,Z4029,Z387,Z387⟩,(R u121 Z1277 121),(R Z2377 u78 78),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4133,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u63 (R u32 Z1560 32) 63),Z2648,Z3519⟩,⟨(R u22 Z865 22),(R u101 Z1896 101),(R Z2802 u86 86),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3930,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1135 7),(R u108 (R u100 Z2257 100) 108),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u14 Z441 14),Z4048,(R u14 Z441 14),(R u14 Z441 14)⟩,(R Z1340 u122 122),(R (R Z2456 u44 44) u64 64),Z3324⟩,⟨⟨(R u14 Z667 14),Z4151,(R u14 Z667 14),(R u14 Z667 14)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u100 Z2679 100),Z3578⟩,⟨Z899,(R u101 Z1939 101),Z2859,Z3794⟩⟩,⟨⟨⟨Z247,Z3952,Z247,Z247⟩,Z1182,(R u37 Z2294 37),(R u57 Z3124 57)⟩,⟨⟨Z469,Z4085,Z469,Z469⟩,Z1393,(R u121 Z2529 121),Z3388⟩,⟨(R u71 Z745 71),Z1732,(R u37 Z2710 37),Z3641⟩,⟨Z943,(R Z2033 u36 36),Z2908,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,(R (R Z2138 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨Z334,Z3996,Z334,Z334⟩,(R u57 Z1245 57),(R u14 Z2344 14),(R Z3206 u122 122)⟩,⟨⟨Z529,Z4118,Z529,Z529⟩,Z1496,Z2615,Z3456⟩,⟨(R u1 Z814 1),(R u108 (R u100 Z1859 100) 108),Z2770,Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3918,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1074 u69 69) u86 86),(R Z2195 u44 44),(R u57 Z3015 57)⟩,⟨⟨(R u1 Z398 1),Z4034,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1309 u28 28) u30 30),(R u63 Z2385 63),Z3302⟩,⟨⟨Z593,Z4137,Z593,Z593⟩,Z1565,Z2654,Z3534⟩,⟨Z873,(R u101 (R Z1904 u69 69) 101),Z2806,Z3761⟩⟩,⟨⟨⟨Z141,Z3934,Z141,Z141⟩,(R u7 Z1148 7),(R u108 Z2262 108),(R u108 Z3097 108)⟩,⟨⟨(R u14 Z447 14),Z4055,(R u14 Z447 14),(R u14 Z447 14)⟩,Z1361,(R u108 Z2473 108),Z3333⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4156,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u100 Z2683 100),Z3593⟩,⟨Z910,(R u37 (R u7 Z1971 7) 37),Z2878,Z3825⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3956,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u32 (R u22 Z1193 22) 32),(R u101 Z2311 101),(R u121 Z3149 121)⟩,⟨⟨Z486,Z4089,Z486,Z486⟩,Z1428,(R Z2563 u58 58),Z3424⟩,⟨(R u32 (R u14 Z761 14) 32),(R u100 Z1750 100),(R u101 Z2734 101),Z3651⟩,⟨Z952,Z2057,(R u57 Z2919 57),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1017,(R (R Z2143 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z340 7),Z4020,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1253 57),(R u14 Z2348 14),(R u63 Z3225 63)⟩,⟨⟨Z541,Z4123,Z541,Z541⟩,(R (R (R Z1547 u78 78) u86 86) u96 96),Z2632,Z3501⟩,⟨Z833,(R u37 Z1880 37),Z2780,Z3724⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3922,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u22 Z1088 22),Z2222,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z418 65),Z4040,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1319,(R u63 Z2394 63),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u14 Z609 14),Z4142,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u63 Z1571 63),Z2662,Z3566⟩,⟨Z878,(R u37 Z1910 37),(R u63 Z2817 63),Z3776⟩⟩,⟨⟨⟨Z158,Z3942,Z158,Z158⟩,(R u71 Z1163 71),(R u108 (R u100 Z2266 100) 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u14 Z453 14),Z4059,(R u14 Z453 14),(R u14 Z453 14)⟩,(R Z1366 u28 28),(R u57 Z2493 57),Z3341⟩,⟨⟨(R u7 Z710 7),Z4162,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1677 1) 37),(R u100 Z2687 100),Z3615⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),(R Z2885 u64 64),Z3829⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3982,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u32 (R u22 Z1197 22) 32),Z2325,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z494,Z4093,Z494,Z494⟩,Z1440,(R Z2567 u58 58),Z3432⟩,⟨(R u14 Z771 14),Z1755,Z2748,Z3666⟩,⟨Z969,(R u57 Z2074 57),(R u57 Z2923 57),Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3904,Z35,Z35⟩,Z1022,(R u108 Z2158 108),(R u57 Z3001 57)⟩,⟨⟨(R u7 Z344 7),Z4025,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1270 121),Z2361,(R u63 Z3231 63)⟩,⟨⟨(R Z568 u44 44),Z4127,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u32 Z1556 32),Z2644,Z3509⟩,⟨(R u65 Z853 65),(R u101 Z1890 101),Z2791,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3926,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u22 Z1098 22) u30 30),(R u108 Z2253 108),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4044,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1336 u122 122),(R Z2434 u127 127),Z3319⟩,⟨⟨(R u14 Z653 14),Z4147,(R u14 Z653 14),(R u14 Z653 14)⟩,(R (R Z1603 u96 96) u127 127),Z2675,Z3572⟩,⟨(R u22 Z883 22),Z1931,Z2833,Z3784⟩⟩,⟨⟨⟨Z181,Z3947,Z181,Z181⟩,(R u71 Z1171 71),(R u108 Z2272 108),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u14 Z457 14),Z4063,(R u14 Z457 14),(R u14 Z457 14)⟩,Z1389,(R u121 Z2516 121),Z3382⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1703 65) 101),Z2691,Z3619⟩,⟨Z924,Z2025,Z2900,Z3835⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3988,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1215,(R u14 Z2333 14),Z3187⟩,⟨⟨Z500,Z4097,Z500,Z500⟩,Z1461,(R Z2591 u122 122),Z3437⟩,⟨(R u32 Z775 32),Z1765,(R u22 Z2757 22),Z3690⟩,⟨Z982,(R u121 Z2096 121),(R u57 Z2927 57),Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
