import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s1717780 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751783085) (lf 68725987057693) (lf 3424627)) (node (lf 14027071633) (lf 68723839311917) (lf 61029808365639) (lf 123155503644696)) (node (lf 85837127663781805736280084) (lf 55530236715013) (lf 1007667) (lf 13087752250)) (node (lf 99517145063557) (lf 53331750363153) (lf 3522857) (lf 15033417824))) (node (node (lf 13221666949) (lf 417811) (lf 8265136760400524181660) (lf 3408255)) (node (lf 99516071190675) (lf 139101174472885) (lf 1908937) (lf 123155772080156)) (node (lf 14966595743) (lf 99135754527523827993837576) (lf 8523833451) (lf 123158187999296)) (node (lf 97318121824421) (lf 102762974708232082422267924) (lf 3375425) (lf 97318121824421))) (node (node (lf 92919001325701) (lf 319511) (lf 106389051217826615441096736) (lf 12483354682)) (node (lf 204823) (lf 8523341855) (lf 16980484331) (lf 125355600674856)) (node (lf 88521223381137) (lf 1679555) (lf 139104060407996) (lf 1597542)) (node (lf 1053944579064422562) (lf 1540282755110715414) (lf 3490133) (lf 1053944579064422562))) (node (node (lf 1433745) (lf 855787295844155546) (lf 6913024035) (lf 16912449543)) (node (lf 119307817394313) (lf 869299194305052832) (lf 13503516619794991923246) (lf 11543756844)) (node (lf 55528088969251) (lf 15906513101) (lf 3449251) (lf 15034081376)) (node (lf 7449600047) (lf 15101272217) (lf 3391845) (lf 7449600047)))) (node (node (node (lf 1597573) (lf 106114751766697) (lf 139103322218715) (lf 3449251)) (node (lf 10134659219) (lf 68723570810909) (lf 13208364209916567142438) (lf 10201579544)) (node (lf 121506840682645) (lf 117111478853765) (lf 13651140117477859147826) (lf 116560715481146)) (node (lf 125906229502117) (lf 14027399313) (lf 3424565) (lf 16912449638))) (node (node (lf 188423) (lf 3557072917) (lf 1826911) (lf 3539327)) (node (lf 117110136283283) (lf 103915996946589) (lf 1925227) (lf 10470015004)) (node (lf 14966841503) (lf 119310502109321) (lf 8255135803) (lf 12885934144)) (node (lf 1044928033423917192) (lf 119311307415701) (lf 3408201) (lf 1044928033423917192))) (node (node (lf 110512261243017) (lf 434201) (lf 123709890961617) (lf 1105987)) (node (lf 83573018345606) (lf 105565935583406) (lf 16980484325) (lf 98967589650476)) (node (lf 123708011454621) (lf 1925327) (lf 14093889002893577404478) (lf 1597566)) (node (lf 130304007577771) (lf 5973385241) (lf 3424599) (lf 130304007577771))) (node (node (lf 1433759) (lf 35738222026781) (lf 107598678076773038304280612) (lf 85772107743256)) (node (lf 972865490711134344) (lf 106115489988768) (lf 15906709681) (lf 13087703092)) (node (lf 55528357437477) (lf 14832738445) (lf 3162383) (lf 16912449615)) (node (lf 11745452199) (lf 104576584825608357357961242) (lf 3359079) (lf 11745452199)))) (node (node (node (lf 1597587) (lf 106114751733905) (lf 139103322218709) (lf 3391869)) (node (lf 46732801122323) (lf 106115557187741) (lf 57731273498665) (lf 102265050841116)) (node (lf 4228128799) (lf 1630279) (lf 7852564565) (lf 138550948364346)) (node (lf 1368103) (lf 6107603027) (lf 3359031) (lf 1368103))) (node (node (lf 1237127) (lf 12617949332) (lf 8523604059) (lf 10470088732)) (node (lf 99516071190661) (lf 9298010295745849426076) (lf 15906726059) (lf 105564391079976)) (node (lf 53328528777233) (lf 8560226109437932765320) (lf 114852675792889672658288700) (lf 1695939)) (node (lf 32438747504683) (lf 118761551593620) (lf 3195211) (lf 32438747504683))) (node (node (lf 24740957921293) (lf 3557105689) (lf 1013431976714764496) (lf 1695879)) (node (lf 13745439023113) (lf 1581121) (lf 16980484269) (lf 13087637548)) (node (lf 8264866511433774596240) (lf 1053962173398220994) (lf 70927023841377) (lf 123158724870216)) (node (lf 130304812916909) (lf 53332287332425) (lf 3359067) (lf 130304812916909))) (node (node (lf 1140957193) (lf 68723570860085) (lf 107598678076773038304034852) (lf 102264782405656)) (node (lf 32437539397651) (lf 811075) (lf 130857723101360) (lf 116560312827956)) (node (lf 55528894275589) (lf 778319) (lf 3326223) (lf 123159530176596)) (node (lf 16040452263) (lf 1810525) (lf 3506535) (lf 16040452263)))) (node (node (node (lf 10000343173) (lf 7084346957107568115856) (lf 139103053717709) (lf 3506557)) (node (lf 46731190509573) (lf 139100906021045) (lf 15638241481) (lf 109961632350236)) (node (lf 6375858207) (lf 44535120453701) (lf 1900760) (lf 109964048269376)) (node (lf 95668720124038) (lf 1744981) (lf 3359035) (lf 95668720124038))) (node (node (lf 40134925950981) (lf 417831) (lf 1843297) (lf 11543830572)) (node (lf 117110136348821) (lf 8523358271) (lf 68726792429645) (lf 11274936360)) (node (lf 106113677910173) (lf 745551) (lf 139104127525053) (lf 15033983072)) (node (lf 102815948431523) (lf 1540282755513466950) (lf 3375445) (lf 102815948431523))) (node (node (lf 647215) (lf 94905178124558541550665754) (lf 6913040483) (lf 15033491552)) (node (lf 84628054144109948558278664) (lf 4362477601) (lf 9298226494919463764140) (lf 123156845821996)) (node (lf 11476967587) (lf 6241755205) (lf 3227907) (lf 13422805064)) (node (lf 3288719403) (lf 15101272277) (lf 3440993) (lf 3288719403))) (node (node (lf 10805715081) (lf 35738221977645) (lf 129757943210180) (lf 109961363914776)) (node (lf 981871590655615122) (lf 46734412161093) (lf 958563) (lf 138550545711156)) (node (lf 125905692565667) (lf 1827023) (lf 3522845) (lf 14228111444)) (node (lf 35737416605737) (lf 68725718605909) (lf 3309935) (lf 35737416605737))))) (node (node (node (node (lf 1106053) (lf 106114751783081) (lf 68725718556749) (lf 3506547)) (node (lf 14027202705) (lf 68723839311901) (lf 13208364209916567371846) (lf 125354526933016)) (node (lf 85837127663781805736230924) (lf 55531042086981) (lf 811091) (lf 109963645616186)) (node (lf 125906229469349) (lf 12396576851988690042896) (lf 3440941) (lf 15301656676))) (node (node (lf 13221798021) (lf 3959840803) (lf 9298167940976811344028) (lf 3441023)) (node (lf 117108257235091) (lf 106115557073053) (lf 1908905) (lf 125354795368476)) (node (lf 12819095707) (lf 99135754527527676485877768) (lf 8523833435) (lf 125357211287616)) (node (lf 97318121808009) (lf 102762974726248130400518164) (lf 3522881) (lf 97318121808009))) (node (node (lf 110512261111941) (lf 1396149972701069334) (lf 106390194929471084095537184) (lf 12885426183)) (node (lf 188435) (lf 96114251527134608856825886) (lf 15906726061) (lf 11275124776)) (node (lf 106113677893785) (lf 1794253) (lf 139104060407996) (lf 16912449603)) (node (lf 1417261) (lf 1777753) (lf 3539285) (lf 1417261))) (node (node (lf 1695889) (lf 103366643761306) (lf 1876069) (lf 16912539772)) (node (lf 720660063086346376) (lf 106115624304816) (lf 16040943791) (lf 102266661453876)) (node (lf 55528357404707) (lf 14832738501) (lf 3514795) (lf 15301640271)) (node (lf 11879702695) (lf 14564270233) (lf 3424613) (lf 11879702695)))) (node (node (node (lf 1204359) (lf 11879686313) (lf 139103053766869) (lf 3187075)) (node (lf 10403094675) (lf 68723570745373) (lf 13208364209366475784230) (lf 92369446043676)) (node (lf 8117414157133615890572) (lf 7822338331541218279556) (lf 8389566565) (lf 123157785346106)) (node (lf 125905692565637) (lf 15101206673) (lf 3473717) (lf 1032294))) (node (node (lf 319495) (lf 93091568025196665124454420) (lf 6510338139) (lf 10200743943)) (node (lf 86321931657349) (lf 139100905971885) (lf 7449976939) (lf 94569274638376)) (node (lf 8191210140627843104918) (lf 119311039013001) (lf 2072701) (lf 13422362691)) (node (lf 1044931881915957384) (lf 121510330671253) (lf 3424585) (lf 1044931881915957384))) (node (node (lf 6198790635083801870468) (lf 532521) (lf 123709890961569) (lf 13422362631)) (node (lf 86871553228934) (lf 105565935583390) (lf 15906676941) (lf 102266124582956)) (node (lf 106113677861009) (lf 1794243) (lf 14093889002893577273406) (lf 13422420040)) (node (lf 130303739125925) (lf 6510288969) (lf 3473751) (lf 130303739125925))) (node (node (lf 1695903) (lf 68723839311931) (lf 107598382910851810972958756) (lf 92369177608216)) (node (lf 972865490711117960) (lf 1597507) (lf 15638077617) (lf 109963242962996)) (node (lf 55528894308389) (lf 15906480269) (lf 3211535) (lf 16913129596)) (node (lf 12819226795) (lf 14967087323) (lf 3408231) (lf 12819226795)))) (node (node (node (lf 1597603) (lf 12953460905) (lf 123709890928797) (lf 3416479)) (node (lf 29139004497941) (lf 139101174472891) (lf 57731273269289) (lf 105563585773596)) (node (lf 6375612447) (lf 6912811079) (lf 7852564533) (lf 12483280954)) (node (lf 6912548903) (lf 5704933395) (lf 3473719) (lf 6912548903))) (node (node (lf 1368199) (lf 12148048020) (lf 8523603999) (lf 11274616839)) (node (lf 117108257235077) (lf 1564735) (lf 130857723322538) (lf 11274838056)) (node (lf 53330676293661) (lf 8560262138234951729288) (lf 114852675792889672121417788) (lf 14227767363)) (node (lf 32438613270563) (lf 120960574849172) (lf 3244363) (lf 32438613270563))) (node (node (lf 918820095555379332) (lf 4362412057) (lf 1013431976714764448) (lf 14227767303)) (node (lf 1677910037) (lf 35738356260897) (lf 15906480301) (lf 109962706092076)) (node (lf 1335331) (lf 5436448837) (lf 70927023841345) (lf 125357748158536)) (node (lf 8707709976289488486564) (lf 53332287332377) (lf 3318163) (lf 8707709976289488486564))) (node (node (lf 5435957257) (lf 33539064438813) (lf 130307766132933) (lf 105563317338136)) (node (lf 50031738724379) (lf 1614019) (lf 130857454665904) (lf 123157382692916)) (node (lf 99517145063587) (lf 909391) (lf 3522841) (lf 125358553464916)) (node (lf 16040583343) (lf 53332555817045) (lf 3539303) (lf 16040583343)))) (node (node (node (lf 11074084997) (lf 434227) (lf 139103053717661) (lf 3539325)) (node (lf 46732801187861) (lf 139100906021021) (lf 15638241449) (lf 10469629980)) (node (lf 10805829787) (lf 57729796874311) (lf 8523849851) (lf 12885549120)) (node (lf 1384489) (lf 102762974726248130400632900) (lf 3522875) (lf 1384489))) (node (node (lf 40134926016521) (lf 417815) (lf 53332690051153) (lf 12080021511)) (node (lf 117110136283269) (lf 69823350956079) (lf 68726792429613) (lf 13892911144)) (node (lf 123705863954589) (lf 876623) (lf 16980476124) (lf 15301640259)) (node (lf 129204227498147) (lf 1540282755513466902) (lf 3391829) (lf 129204227498147))) (node (node (lf 9961593105864873607174) (lf 105016045559963) (lf 7181475939) (lf 15301640199)) (node (lf 119307280507017) (lf 8657575985) (lf 1957999) (lf 125355869110316)) (node (lf 11476983971) (lf 5167947789) (lf 3252619) (lf 14227767375)) (node (lf 4228259887) (lf 14564368585) (lf 3490145) (lf 4228259887))) (node (node (lf 11879456905) (lf 35738221977629) (lf 129757943210148) (lf 10201194520)) (node (lf 1286173) (lf 55530505183301) (lf 958547) (lf 12080627764)) (node (lf 125906229436579) (lf 1958095) (lf 3178785) (lf 125359358771296)) (node (lf 26941055115281) (lf 53332555767885) (lf 3482023) (lf 26941055115281))))) (node (node (node (node (lf 1204357) (lf 11879702697) (lf 68725718556701) (lf 3539315)) (node (lf 1204243) (lf 33538661785629) (lf 13208364209916567371814) (lf 10201382936)) (node (lf 103914386186389) (lf 55531042021381) (lf 811059) (lf 12482895930)) (node (lf 125905424130181) (lf 14027432137) (lf 3522861) (lf 138553766936676))) (node (node (lf 1105927) (lf 1482805) (lf 9298154428528259072156) (lf 3473791)) (node (lf 99516339626131) (lf 139101174472877) (lf 15638012073) (lf 10469818396)) (node (lf 12819095703) (lf 119311039013061) (lf 8523833403) (lf 12885737536)) (node (lf 792726454291169416) (lf 121510599237829) (lf 3547567) (lf 792726454291169416))) (node (node (lf 92919001391241) (lf 532533) (lf 106390194929471083827036192) (lf 12886007872)) (node (lf 253975) (lf 106115691405487) (lf 139104127639781) (lf 138549740404776)) (node (lf 123705863938201) (lf 1925325) (lf 70927023726687) (lf 16913031292)) (node (lf 90673421238059478307651620) (lf 6510288981) (lf 3359063) (lf 90673421238059478307651620))) (node (node (lf 1302663) (lf 104466155389082) (lf 59930162520101) (lf 1032199)) (node (lf 972865490711134356) (lf 106115624304800) (lf 131407344681134) (lf 105565196386356)) (node (lf 55528894275619) (lf 15906480325) (lf 3547567) (lf 15302516836)) (node (lf 12819243183) (lf 1008925627771322520) (lf 3457381) (lf 12819243183)))) (node (node (node (lf 1335431) (lf 106114751766673) (lf 139103053766813) (lf 3219847)) (node (lf 84672462880915) (lf 106115557187765) (lf 1908841) (lf 94568469331996)) (node (lf 1302559) (lf 8412634141899923931268) (lf 8389566549) (lf 125356808634426)) (node (lf 125906229436549) (lf 8265082710607389065360) (lf 3506485) (lf 16912466044))) (node (node (lf 581639) (lf 103915996881045) (lf 69825498701915) (lf 10201653272)) (node (lf 99516339658901) (lf 139100905971869) (lf 7181459499) (lf 98967321215016)) (node (lf 1318945) (lf 8560262142083443769540) (lf 114852675792889672658419804) (lf 13423370312)) (node (lf 1044931881915941000) (lf 120960776315076) (lf 3457353) (lf 1044931881915941000))) (node (node (lf 7379382255801213173892) (lf 532505) (lf 123709890896033) (lf 13422878792)) (node (lf 1253401) (lf 105565935485086) (lf 15906676909) (lf 105564659515436)) (node (lf 123708011454617) (lf 1925315) (lf 14093889002892771967038) (lf 13893173320)) (node (lf 130304812884139) (lf 6510288921) (lf 3490135) (lf 130304812884139))) (node (node (lf 1695919) (lf 33539064504365) (lf 107598678058756990325784612) (lf 94568200896536)) (node (lf 1269787) (lf 565315) (lf 130857723298000) (lf 12080242740)) (node (lf 55528088969221) (lf 663631) (lf 3260687) (lf 1032271)) (node (lf 16040452267) (lf 14832853147) (lf 3424615) (lf 16040452267)))) (node (node (node (lf 873787397950718084) (lf 11879653521) (lf 139103322218701) (lf 3441021)) (node (lf 46731190542357) (lf 103916399665325) (lf 57731139051561) (lf 10469531676)) (node (lf 4228112407) (lf 113263053914246) (lf 7852433461) (lf 12885450816)) (node (lf 6912532515) (lf 745555) (lf 3506487) (lf 6912532515))) (node (node (lf 1630343) (lf 103366241058964) (lf 123160269275294) (lf 11275395112)) (node (lf 117110136316053) (lf 4362592315) (lf 1941613) (lf 13087604776)) (node (lf 53330676293649) (lf 8560262142083443769480) (lf 114852565098911132447113276) (lf 14228676692)) (node (lf 58827831877675) (lf 5973368855) (lf 3342667) (lf 58827831877675))) (node (node (lf 647185) (lf 94902964506261946789871642) (lf 1013431976446263456) (lf 14228185172)) (node (lf 2214797335) (lf 4362592305) (lf 139104127590605) (lf 13892943916)) (node (lf 87650737709102135901454371) (lf 6241787981) (lf 70927023611969) (lf 13422608456)) (node (lf 8707709976289488486540) (lf 48933972287513) (lf 3375457) (lf 8707709976289488486540))) (node (node (lf 5436088337) (lf 68723570860077) (lf 130307766132901) (lf 10201096216)) (node (lf 10404368998033204142098) (lf 1630403) (lf 129757943038128) (lf 125356405981236)) (node (lf 125905424130211) (lf 1712335) (lf 3326235) (lf 14227914836)) (node (lf 1450033) (lf 68725987057755) (lf 3211631) (lf 1450033)))) (node (node (node (lf 13221568645) (lf 3959857203) (lf 139103053652125) (lf 3359103)) (node (lf 46732801122309) (lf 106115557138605) (lf 15638241481) (lf 13892812828)) (node (lf 10805829783) (lf 44535120453641) (lf 8389615707) (lf 13893107776)) (node (lf 22542605918217) (lf 102762089264516544363790356) (lf 3277119) (lf 22542605918217))) (node (node (lf 40134926082057) (lf 516135) (lf 70925010329681) (lf 12080701492)) (node (lf 7822122132367603810436) (lf 8523341883) (lf 59930162339885) (lf 116559507521576)) (node (lf 106113677910169) (lf 12175328519692063703106) (lf 16980476092) (lf 15302418532)) (node (lf 1053937981860438178) (lf 1540279456575832086) (lf 3424597) (lf 1053937981860438178))) (node (node (lf 1187975) (lf 104466222637226) (lf 6778806307) (lf 15301927012)) (node (lf 88520954912905) (lf 96718788228421268288176160) (lf 69826438324327) (lf 11543560236)) (node (lf 93469629776035) (lf 14027432133) (lf 3326211) (lf 14228774996)) (node (lf 7449485359) (lf 14564368537) (lf 3514795) (lf 7449485359))) (node (node (lf 14026940553) (lf 68723839311925) (lf 127558718357668) (lf 13892780056)) (node (lf 33537319477269) (lf 55531042054213) (lf 1007715) (lf 105565599039546)) (node (lf 99517413531813) (lf 1712209) (lf 3359011) (lf 15033221216)) (node (lf 35737416605713) (lf 68725987057749) (lf 3359091) (lf 35737416605713))))) (node (node (node (node (lf 1335429) (lf 12953460911) (lf 123709890978005) (lf 3252619)) (node (lf 1543675923) (lf 68723570810925) (lf 13208337187768711561254) (lf 138548666662936)) (node (lf 121506572230805) (lf 125908377215173) (lf 679987) (lf 13893058618)) (node (lf 99517413499013) (lf 15101206733) (lf 3375413) (lf 15301853284))) (node (node (lf 73735) (lf 4094074901) (lf 9298167940976408625308) (lf 3506559)) (node (lf 117108525670547) (lf 139101174472861) (lf 15638012073) (lf 138548935098396)) (node (lf 14966579351) (lf 128107132035269) (lf 8255266875) (lf 138551351017536)) (node (lf 1044931881915957412) (lf 121510599237781) (lf 3375433) (lf 1044931881915957412))) (node (node (lf 110512261177481) (lf 434217) (lf 123710025212065) (lf 1597447)) (node (lf 87421443301523) (lf 106115691405471) (lf 139104127639725) (lf 11275321384)) (node (lf 106113677893777) (lf 1794255) (lf 14093889002893577404510) (lf 1032259)) (node (lf 90673421238059478307602444) (lf 5973385289) (lf 3408215) (lf 90673421238059478307602444))) (node (node (lf 1433735) (lf 1548349) (lf 107598678076773038304280644) (lf 1106046)) (node (lf 972861642219094152) (lf 106115624206496) (lf 16040960209) (lf 12080144436)) (node (lf 29140078370853) (lf 15906611405) (lf 3211529) (lf 1695846)) (node (lf 16040468655) (lf 1794139) (lf 3506533) (lf 16040468655)))) (node (node (node (lf 1335443) (lf 12953460909) (lf 123709890928845) (lf 3375485)) (node (lf 1220629) (lf 106115557187757) (lf 57731273498697) (lf 98966515908636)) (node (lf 2214846487) (lf 8412670172895966150788) (lf 8389566517) (lf 12483084346)) (node (lf 8412490009117514285188) (lf 696403) (lf 3522869) (lf 8412490009117514285188))) (node (node (lf 1122439) (lf 12617949348) (lf 8523620447) (lf 10469212167)) (node (lf 117108525703317) (lf 7084401006900703232156) (lf 16040960235) (lf 102265856147496)) (node (lf 53328528777241) (lf 7969930299079227113608) (lf 114852675792889672658419772) (lf 1695811)) (node (lf 1400875) (lf 120960776315028) (lf 3490121) (lf 1400875))) (node (node (lf 7379454313395251101828) (lf 335897) (lf 123709622460577) (lf 1695751)) (node (lf 18143619768341) (lf 105015844126878) (lf 16980484301) (lf 11543273516)) (node (lf 123708011454609) (lf 1925339) (lf 14093884496544365527102) (lf 116561655005256)) (node (lf 130304007577765) (lf 5973286937) (lf 3539287) (lf 130304007577765))) (node (node (lf 927837191354318982) (lf 33539064504349) (lf 107598678076771388835266596) (lf 98966247473176)) (node (lf 32437673631771) (lf 680003) (lf 130857723297968) (lf 13893009460)) (node (lf 55528894341157) (lf 647239) (lf 3293455) (lf 1695870)) (node (lf 12819226791) (lf 122060556427418) (lf 3457383) (lf 12819226791)))) (node (node (node (lf 2483200005) (lf 12953460881) (lf 139103322218653) (lf 3473789)) (node (lf 46732801155093) (lf 103916399665309) (lf 1908965) (lf 13087506460)) (node (lf 6375596055) (lf 1646665) (lf 1908953) (lf 13087801408)) (node (lf 6912598055) (lf 679955) (lf 3522871) (lf 6912598055))) (node (node (lf 1122313) (lf 103366241058964) (lf 122610177917086) (lf 11543085063)) (node (lf 99516339626117) (lf 69823350956091) (lf 68726792478821) (lf 109962437656616)) (node (lf 87045020344130017658339344) (lf 647245) (lf 114852675792886373586534460) (lf 15033172035)) (node (lf 102816082665643) (lf 6376022039) (lf 3178833) (lf 102816082665643))) (node (node (lf 647199) (lf 94905178124558541550665770) (lf 1013430876934635680) (lf 15033171975)) (node (lf 2214797333) (lf 4362575905) (lf 139104127590573) (lf 116559775957036)) (node (lf 11208532131) (lf 7315529805) (lf 3195139) (lf 138551887888456)) (node (lf 8707709976289488437388) (lf 53332287234073) (lf 3408225) (lf 8707709976289488437388))) (node (node (lf 10805715085) (lf 68723570860061) (lf 128108474179749) (lf 13087473688)) (node (lf 87421711769747) (lf 1613893) (lf 1007733) (lf 12080431156)) (node (lf 99517413499043) (lf 1695943) (lf 3440925) (lf 138552693194836)) (node (lf 35737416622125) (lf 53332555816989) (lf 3285391) (lf 35737416622125)))) (node (node (node (lf 11074183301) (lf 483379) (lf 9298167940976811344076) (lf 3383707)) (node (lf 86321931657363) (lf 106115557138589) (lf 15638241449) (lf 116558702215196)) (node (lf 12819112095) (lf 99135754527527676485877828) (lf 8389615675) (lf 116561118134336)) (node (lf 89464347790445215167578120) (lf 102762974726248130400632852) (lf 3350935) (lf 89464347790445215167578120))) (node (node (lf 79790579942186610048679940) (lf 516119) (lf 106390194929471084095537232) (lf 12482723847)) (node (lf 1237015) (lf 8523341871) (lf 15906726117) (lf 123156577386536)) (node (lf 123708011454623) (lf 1695949) (lf 16980345020) (lf 835651)) (node (lf 1053944579064430763) (lf 1540282755513368598) (lf 3473749) (lf 1053944579064430763))) (node (node (lf 1302673) (lf 104466222637210) (lf 7181492323) (lf 1106022)) (node (lf 119307280490633) (lf 106115557105825) (lf 69826438291503) (lf 138550008840236)) (node (lf 1351717) (lf 14832771277) (lf 3350935) (lf 15033172047)) (node (lf 7449468967) (lf 15101272265) (lf 3375461) (lf 7449468967))) (node (node (lf 11879587985) (lf 35738221912093) (lf 57731273252903) (lf 116558433779736)) (node (lf 51131384569877) (lf 46734143692805) (lf 1007699) (lf 12482797626)) (node (lf 125905692598437) (lf 53331750395977) (lf 3391779) (lf 138553498501216)) (node (lf 35737416572945) (lf 53332555767837) (lf 3391859) (lf 35737416572945))))))
set_option maxRecDepth 524288 in
private def p1717780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16942c045858b4a16122bec6090af916ae30485aa8adf184c2b7455d8c2615722e6c5dd0b9916be2ee85ae8ba317ec2f745ad8bf616b21f4c61f07d1055630f81548a13180c284457f8c0a14222bec6010a1115be2ff850887d317441f441558afa05522aec57f02a9016e2b7805a80031574000431987960c622fec5110bf92136106884e867b0dcc19e484985e221b2400c51110dd046e035811a8fdf20043f747a589221e922fac3c90be9042e20e810a9043154442647f98a1e2242270c4a5112510de24d8820886b0dcc270403f804e00fa185c2f30615013e017804e809700bc025404d805e01321c6c3750719032e01880ca833300cc0cc430d85e60c321bcc379086d0c561bc843485eb0bd418a44e586f61392064c03101911eb6017888481bb00bc06e4107820e2122242c459090917d61c780c1077516c6198874c8aaf155c000459b85fa0c822ccc5a50b350b2e30f859880ff01fc3fc41bb8c3e1eb20aec1bb02b90b26165806905910cf619e84e10b6218342fa436986ce0da40ea460b90c214c21afc35f06ce13c22bdc28904e21a422b4c43308621f4218cc43f06320ee209bc05b026e15a4305857a9167136c27748b180c2017c16748af86f20dd422a456d8a3614c2161c2c30ada016a456c4b50a5922ae0b586da91530fb412f48a78e1622962178712909f017c0a7884f051e0ba2451c51b0a950c3e179830e91430e3c1cf489d89b613ca188c3111139227e0a1814d0845227617b832c913705bc0b386c09133026c33447f584221fd23cbc3450f2d225e1bd837509e5109e1c783bc8847109c1a18422912b061423d4893842a011c0d54891843a09c4115442b872a10ac1dc488f8a3615442a5488d863e0ee4445c5c50b4d2226060812f0776172622185618ac21722443c4cf0a75037603c801901ba012a442c079003203740264883803608da440c5e90c1d1ec63d8839e90ff128c28c487d880214c22dac5b5067921ee25a84f490f312843fb487787e214fa1b5c51506d521d620d83ae90e70e04191483390d620cc2984871853e08da437c38f078e0bf41d087fb08cd21b622f84610c0d21ae28683fd073d21a6250886787be1462432c4ff073d1f8e17e87e290c7143429a886190660e7a42fc313090d0806106820100dd201e29685e5900e17922b9c29d045d15962b285728ad715ac02d485d85421f522dbc0b904610e0e1c1805b0b6e182c2b4485b8b460b722d9c5b306791f8e22c84668bfb11641c783a10fc617f42dc4859892e1e1a2fec61f0bf9215e04d885587fe150e1e8854290a70bf43f6454385fa0e721b5c0970741042e15381430a860dac085485188f61e1a427c061041a0b3c173484d8a1a146c21783fd0a96209e4138530901f142c407484b88160eca2e2c61f0b89212604583ed01f117de0a5821105cd1676146822e8adb15b42fb859c908f127c0c281a8908b0a8429f4843829a115a420c20500dd20fe25f8478907b085c103806e9077146c2974839871e0eea039c32100e60c7a41bc52504ad05160a181450e4120d60f881e7035520ce30a85bd8c1216f211ac0b5046920c610981ac905f0c1c23c482d89921c8a3fec2c50ff9207e217854a8237046c12f8263023e207a415c4a70fed20a620d82a70a7d209e3de860e904b084c0abc1ab02ae06b2411c3dd015e039a13cc27904fa1b7a410c20b02fe06b240fc1eb00dd204e0bb8812903b132423d481b896a20661f8853a902f082c0d6481586ca0d8c29d4813855608ba408c3e10a31203e28d84bb0a5d20363d184869017147c29848098f4611b2403c5fb0c2d2016183847c900705341f080e890030bcc17a83328fff1e8423647fd858e01ba3fdc5e50bf616fa3fcc1e5023e01ba19ac37506ee0cd23fbc3e30a3115e62b285788feb080c03745e18c2617823f9c173045d1fc6268853c8fdf0cd4199835d061d15862b085d88fdb0e3c1d047eb8512101429a47c3814208c22ddc7c30b75135e26b853c8fd305f436d47e787b61f9625385188e6b1cd400a47e3871e144428447018caa1d7403745838b06178e30485e28c831c0432080148fc3084c0d547df842613ca3eec4970a311f6e24f85188b43168416e47d9899214f23ebc7bd0ba91f5605a82308fa7093438c47d180b60cf42b5860d0b611f3e17b83b08f9b125c23d441387b2104c1d747cb87b21f2a3e3c7c70a311f2e20883ae8f93092c35b45db8bba176a3e3c47707611f1622186118c221f0e30985d68c3b02a411845a18b4218722f6c6090bd9165e2b285968f83127c23d47bf87fe04cc22147bd8c3e18723ddc5ed0c12188a3dcc42f08851ede31187b58c1217222d0c61f0b41163e2b2858e8f67142429885fd0c3e183a3d8c5630b191ebe20285308f5b17f42844571842604f4173455f80b6157c2b847ab8802110a2e0c4cd08f5158e2b185c08f53184c30847a785420b8a3d2c45902d2064c23484850f47177c2f4c61f0bd1164630f85908ab7000402d85570c1a15aa2acc0010ab615623d0c58b0f3f17ec2f245a38aca168a3cec6130b75181e000833d0ab2181c2d9479b882214ea3ccc2a10a791e5e1a784248b1315842c447958716085427947938e061c34384879185fa0e6a1a6c34d00290e8e06083cd07790e761ce84fb07450fde1fb842b08851e3e122824d0cdd) (ReplayFast.packedGroup 6 0xee418f832108520df4068845107c219c2129c1fb07b210441d687cb08e60d9401084a1061907ee0fd879b0e1107ee12981fa824304841bc44338b7e1e7c2d685b90bd2171422c831308ce0ee424180730956137c2b442af89461aba0fdc38f055e123438681790e0e18fc37f87050a761c4c38783f1082a102422c84a1082e07ec38185b90b7e12a417e83c7062617142f485ad0f3e119c1dc8483063e01cc218843309be0d5e1ab87d0855f0e641c78819055d105e1c7839902f21c0c1e38792855f05e428c83c307c20f7c38786710e061e4c06083130a4e16e2129c84b11b21abc24f847b030605fc15784170a7505e60bc88ef0ce105e60bc87c704a61b8c28a87090166028c320425382f21f1c05880a10c8105e60bc82530e22142c47d425382f21f3435787c7092e1c3428985110dc61c2405a867104a623ce29e84c111e614fa0bcc7c711de19c44828907016a02bc371850f0a261c4438687d909920abc0bc847a920f23bc33880070e12145428886e30e1a05ec23e847b06ca1fdc185490591de19c448087090a1a145428887110dc61c34150890382f608ba480c3dd0a3123be3e6824f0d5d1f3625188ef0e1a144438485130dc61f1c05a80a90f9a142c388822f05421bf447fc24d0ce123ce383840b11e523be47787090a1a145438886e3030623b2477c5190f8e0ea41ee847d0ce2060c12486e28f8f1f1c38485150a221b8c38688ef11ee1aba477c7c70e121434388851511de1b8a47ec5cd0be123ee24b870c91f30f843ee42538542094c37e48f7830608ca425c53f0a7a102426247cd830205cc32047c790960ec41ee86710f8e1c3428587110a261b8c31887cc91df092c31886fc9097212c3e3870d0a261b8c28587110e0e20540fd84c10a7614f41d282a10dfa222643f824b0d5d212e3e3870d0a161c4428986e308160ebc1ee8671108a1f3612686fc8f8f1f1c371850f0e221f34205884e8f9b1f1c371850f0e2213143e687c7109611dc371850f0e22131428c83a50a75212e3e386e30a1e1c4442584c5092e11e2262c707098a13540fd47c7846608c4444829f0dfa060c35787c707ba094c33848eb8e160f0c477488991d61c4434888f711f20ec41e183dd0ce21c2c20084fb0e26229c2a8888891f31c2c20084fb060e11dc381851907961c4c45383dd0aa2222433848f787b21f1a475c63111d523d6262853c91e710640fd48f1830608da477c8a7088523b624d881c91d7060c35788d984961bf2135c26b11b121862868095080a21842d948e98a220bf424a85430ff611c20f4c1e902b606f2420c2151081239e0be8295045d239612786c491c7093c25186c491c317442c948df80420c3246ec395072e181a46dc45308ae10a41be83b911160c8a46cc26704fa0a0414186e30d961a441178177116f22dc11848d785ee11e230bc3d309761e7c30b852e91ab10bc2a348d387ca1462468c20f053a0ba21e9c4bb0e89033e30c85db0c2a16f430785c507fa0f4c286838f019e232439c86a9011e19da467c4670a060e6a466c6d905461a82465c68d0d6a16923f6c3c90fd91ebe28683d307fa1ebc29648c987922282067c3fd071e10bc43583bb019e110a463c08f074123161e9886a87d303cc1f447af8c2a16f41ce41178c2a16f41cd410f821e045c2214695816e029430045b38a3e09dc3d745598a06121a22ec5b308ba1562317c62f0d2a1f422b9c1890ae5230e15e854891830e441cd48bf8d420aa436c48bd8d42029405b80148b6b1d8c39d865b0fa1149e2e283bc86b313fc293852906b216d245dc76b00260024008860c8e2f13243b284cf0026002438b48b989921b6a45bc0a5016e190245ac0a5016e1822455c6d903121dea216c2a1055a1a4a1acc39f06b20e821f4c39107e610b41f441138222044c2a5489385de0bc40dd48858d762212448c6250ba2120a2bec57d0c45221600480130022174a437c4a10e051966004865890db059c455484f899214ea3a4c459092211a22d4c5e10b511a5e2688696886b1bbc21a474582d211a23a0c79d0e711cf605286048e730f4c04a83ff073d1cd62a387b707711cc6153866887f70fcc1fd85b48e5b11642434677853e08c20fdc0090ced05560d9846102a901460fd8051038d1a5e36a84cf00121a5a38bc0110bdd17e61c9839e886b004c00880090c05016e02d85f908691ba60bb822e856b0ad4368c525103d1ad605282308b3712542cd46978022004c2d24677802600443204659802600442fd46558362156a328c6fd0e222114371464984960934335464788fa11ec31cc365061518c615082308c3f1a2c0b586a28c27128428c411b80ca046a00ac6590029183633186128c1318b430646058c8a1822301c63d0c09180632a87348bff197c30145fb8c6218022f7c65d0bfd177633385fa8ba718d42f745a58c7217722cfc64d0ba50096012859e85d7192417542f586ee0bd21a8c6510b49004e0098350801300241a8401180220d4200ac7390029184e3a280148c1b19dc00a46098e2e0052302c6e90029180e3a080148c031a5c00a45ff8e7a00522fdc749002917be35a80148bbb1b4400a45d38e5a00522d2c7310029167e323801486970d2c00a42eb85d600521a0c34100290bce17980148003167c00045758b3e15d202dc5d300b5155e30685568b03)) (q (ReplayFast.packedGroup 6 0x2296068871100b60924371824d0dfa16a4357860f0c2a1ef42de88a310fe229448a491980b6093448286fc922f0344388851b00b60924371824d0dfa16a435781790f3a1ea415788310a5e21fc2a88905122b1c2c1ec86770e1120c602d82490dc6093437e85a90d5e231441848b784ce16a435780d10e220a2c14386910dc605cc45b48c58b521abc0688711030605f4462491386160d143a449058b52084c35748fb80360132478c79d1191231636584bb0e1919de33b838f00b60344388817911922314202870b0d220524478467780b6023c04a8676855f16a415748f1853e0ba20c5c20f099a11e423d84f503160d7418546778cee1a42470c8e1090d23be0fd88c8914f1ed428d86230a951f5e2a587d708851c1625b81610c0d18fe0608313084d16a6127805b80b61c0c250867100b61fdc3814417824a0b3a02dc671082e016c357451d88ce16a418f44ab8a3a10ac48b853080b7016c43f42bf8322057c0d3405b8e260c5c068871102f20f0c1f083dd0e161c242a883fd120a0e3c133805b11de0e6c24f82f711e21b8c14386cb02fe11f202dc3dd0e120e3c068871107c21c2c1fe87130aa2229c1e1851b02f218fc38285b90b7a17143de86150bb220e41dc888f0a8e14b447d810f06260afc255838100b523c61ee8709071e034438883e10e160ff41e1817911de0e7c04788f0921f0f8443f48a787c2229a47dc70b01a21c441e183dd114e1c241fe843e91df034438883e107ba1c2c487870891b7128c0d348d98bd61e741cd4417882e19c2170c2b3025a0b8220bc4170e1d222e1c783cb0626183c30a85c50bd216f41de842b090e0e6c06187cf85fe114e17c8848882f236418b80d10e22246420b870908a61c2c47784170e12236c18b84930626246420b870908a6229c38583cb11f6050c3e7888a91f71c2c18980d10e221c4c453851b0aa20f2c0bc83b105ee222c09687c504ce15ec11886e2911703ac0728037017e0c8444583be88a7066c0a6851908a6101c46d80eb07620074027805f00fa0de422a48db816a091c371445388ae0ebc1d680b306ba125c186441792320c4c249819301a21c441c783c712261c2c0a6841707e2101446d84530d2200dc0758803013e049c06544178a320c4c18b841711f5244e1e3838f0626124c0c9831701a21c440bc843907fa105c3868915122524661e183e10e160f74384838f01a21c44249831703260c4c1fe84170e1a24540bc891387360bdc48c85cb1225246638583130926064c068871102f2174424384fd092e11e438988a7096a15441dc852d122f1ea42e348f391e610fa48ac38f062616e42e28913914e0ee220bc46308b2105c24389118ba216fa487c3fd082d24361f883ae9217023c0754833871e0ff441947c58f8a14c2308c6110a61242601b81aa920f060c23d47cb8f96175a482c38f0e160ff40bc8713114e146c298860f0c2a18642e285bd11ff176c18c839a91e715841dc48ef87e210041d780af0d21222624b847c90df121c425c8fd077d135623e847b09aa0c2a219c43308f116ee15682308a4716ec1cd45218a42148a40dc38f0771206618f84830bd2169a291c5230fa11f360568230898b02cc1d8801d01cd034626286fd01a223fa3c9c50308dd1d2624b847906ba079e27a84ed03ce13920b5c16b0e91034606888790e05034638784c50dfa034438483dd1111034618b839901a21c3437fc497099211e423d88150867008c185419d891e11640ce40d185fa123c23180d10e160f441cc831702f218fc37f87050e26229c189838f111a0ee41bf85c7086617843c9881b0fc51f2e3ce839e898b1f2c068870b098a19c41e68253091a128c24b84a10d5e1c34381870f007a0c4c4798709071e0bf419085a70b8a0e8a3e5c4c50ce2094c15086e309460944357419d8b8e172c2f085ad0ba211b4190819d090d190624185f10bda173431183b909fe2352262c0d104a61c2c25186af048e1b8c1508231045e211429e808f016a057c23a83f1096a1c2438688e910dd0c9e0a3821105d1094e38786410dc6094c38186410dc603443858519114e0c4c19382a70d22131404d80930e120f7433844c5878605e4124867107ba1c2420dc3ff0ca10c9e1e1853f0a7a0fc4193841b0e12026c1c78691077210342e384c50f3a105a20dc3dd083619c40498690864f0fc41e181790ca21c241ee83268ca30e3c1cf81fb077119060688179054214641e1853f07e208c438788a7011e0e9c384838f073e16e42e285f5077219c418983e30e0511ce15087d884a71fdc19341fb8f3a171a068c4730e1a07ec28c83df0e060344247870e83f7123443480d18e1e1c4c239870d04a61c241c781fb02f218fc37f87050e060f1c06882fd096a14f429d82a507e21b2c3c984bd086511ce24b81fb10960a84371851907c20c9a129c1fb0a560b44208865104a60c9e124867084a710441ec814d08ae146429d83ad0f960d84239832711bd07ee12981fb0e12149e1ec851883f71c3c0fd84b50c820f7c381852701a3123c06846418a32094e0fd84b5091a094c384864110961c34387886f01a311641c78179078e034417e83f10f8f119c3cdc7fb0735190638781fb0a72094c384848d096a128438180d10a4f132438640d1878e0c4c1c7817908b20bf440084670bbe179c2e285af077a) (ReplayFast.packedGroup 6 0x12bc272806903e604620edc8eb03320e2403481ef02330b9c171829f02a1010e10984a70a320f7c1ed82af106206b402188c481af129c28c83c3071e035421787290ede199c0ed8213045e0b8c16c81730ffa0b140cc84e081ab0e3c16180d701aa0464435456590d21a0223fc281101d0e8e200866885af10bc28d83fd078a0ae441082d70fad0b0e1e6850d07fa0b0a179c50d0c150b0e22185d50bae17143ce883901a62322129c365061d04660fd88388207143c28586f481b3092437d40a5875e0eb405482f2811709343944071894e07d406782530fca14641e183db07be022c03880fb01b2016c081811905c60acc1618173030205f4465823104ea029434a88bd10421772161c1f5019e0b0c16c4119853e0b6c08c82490de10b6e12486f28233099c12481190df5040e0fa80cf0a320f0c06c805b120a05cc0c0817d0206099c12687210e3e1ca408cc2bd1041040e28f80fb0462232c04780a50d2a22f413a86050a1a0b6c41940d981b2093408140d98522036419382e30eba1ff2081c90502e6060414b873c81b30a4419382e305661ff43b787610aa22182067c02f006606aa038c08b094e14641ef83db04a61f9412682490e8201c437886f30d1e14341c787390b7217142fa842f0df501c6253851907be0f6c1e1815f030605f403887810ee21a843bd86d90a360e3c04a840509760a2c43140718a320f0c067838f00e1033e3bc869f0ee61b5c28d8551085e04bc200850b05161f12038c50d07fa01c435486a30d1a146c2a884bb019d01c61fe850d049a025409787390b72170c2df85bd0b2217142b285790f3e18543d3876d0cca1e2c3c386e101820e8c22c84bb0516036423481030a6a01c423f85010a3e04623d3c5b90a36154411f47418a320f0c48287210e3e1a4c0c1817d071e0ff404a87230d9a1ca425d828b0a36218a045c4a70a320f7c1ed83c304a61f94490824d01162414390871f0e521a4c0c1838f018210bc39183bb0a221d042e3408b92421f9412984a70a320f6c1ef81f5123a165c0b9818102fa1e9c1508631124602f429e808b058a098c25881bc8b2f0924253851907be0f6c1e1863d0de20b0c37986fb0d1e0e3c060842f008e025409783bb00b6173c15e821f0aca165c12180d903222422491c7a7054222c4174811f02a124863f28253094e14641ed83df03ea24741268249123e24140b98181055a1cf639e8230923f129c28c82a70a7e0b8c1748327021218c431e82c30ffa0b6248ec78d0eee1dfc1c7842f049a09242fa87270df2171c0b9818103061e7430687850a221ce43538899853e1ad2129c6890fca129c28c83db0cfe094c43dc5110a2a1a0c0c1866e84a7129c28c83c307b619fc1ef868110f61a1c1c7867d0c5a1f940af81f504a60b6c339804700b6087c16c82a1054e19bc33482d501360ffc3d842d985c60ba4458811f00de07bc0f981ab065613ca129c4a70a320f0c1ed867f07be1a0443d868704a61a14217838f0cfa18b43f281f51132149402d80470ce60b643c782990a7e08c41f8808f0f971f2c221404785260b8c3fe82c5008e246e0d5891982ae066244cc42f071e057c11f85870baa207c31086270b9a20e411d856f08b21a0c0c1866f0f1e19cc16a853f05d20fc4096844285ab099c15388990455094e0fa82b305aa0af4339825305260b8a11fc42f047d21ee21781f50a1a0ff428d855110f608fe2e287bd107208fc40f487b8baa183c21f852d06fa21ea113c86b044e14c2478c50d10652186286851b085e0ff440f87d70c42035c47845b38a1a16ca161c2490ddd076e14f828d0d52218402d41198182090c2fa81db02320b0a48bc2a9046d24163c7887c8fcb07d425381ad034e1f9419588eb89ea13cc0f884af09c923161178233053e02f4007819900d207bc0a882e6916f1ea440740cf819e14b2452c21f057a090a43ec6e5049219ca34ec33f06ea0ddc34e832c9063129c02381ac8f57155440f4703809e03a2072c0e5003203a2357c247048a1ac234ec01d061d19de20288c88127026c049867e84f70a2413d87268cb3146c43e46418a36188431387a90bb61904285880f0a62100436c46418d061dec097842f0f5516a634e865889fb17b431185f10b9a0ee427f854682830c4c1e5842f0c8213f4281873481ef027c04680e301ee0504037454180d601b4167445d88b6117208ec0eb023a039a297c41d099e150209cc14702710abe10981a6827304e403741798ab20ee2068c8d7063d016e02d80d10e25016e02d82490dc616a4357826702f21b2c0be822e82f3099c02d82490dc622dc11740d180b6093437e85a90d5e084c2d486af09460abc2eb88a505661c0c06887110a3605e4418852f0c2a16f402d82490dc6093437e80d10e22146417182e7053e04b434886770e120f6447584010e1520c602d82490dc6093437e85a90d5e12d443f88c5120a20c2157c8a505661c0c02d82490dc6093437e85a90d5e034438881790f52245c157883b096a21fc462890589ea0b9c19587ad0465229648c82af0e0603443888179114a246c418883a8e07016c12486e3049a1bf42d486af01a21c4443f8551120a0f0c385870f07b20f7c38487030cee07ec31f491b80b6092437185a90d5e0334068871102f2229441d84b510fe231427a807d0656245611980190099))) (q (q (ReplayFast.packedGroup 6 0x168612386c68afb0f64123887f0d8d147606580e8831f101c2078012816f144c180817108d902a61ec85dd0a3a063c05480b706c6028c2bcc0d90d1102a62ee83d9015215764348362831f177436382470df602a4125855d04661ca414e818e8acb18742ee451d885214722aec2470c3a1bea28ec6c70bba0f64123851c8a4f092c363451d8df602a41d884e7846611de23b85188853127c29344218ede004c00885dc80e31ad43f980710bb90ece22c848f08d10b16162826302b206f21d4c7b711a90d5e3d4852c85af0b8c172820302710b26124823d849e1ab210ac6c1048e1bd20cbc49f0fb6060c47b819708fa11ec1d48638832f008423e413b916e188209ac48f0e5904162e283b881e70e0422240d3891e116442f40c98482121a05ec5a10946010c28c83c309ce07d410a820b120a034c0828841021a02f401581910192057c0b98181030603cc33c86890d0a19cc33686090d060c4c15c8197048206542478459026a08f41ec867f0a2204ec213423d87860f94340861d085e155413383bf05ae171c45b8686826b021433a867b07860bdc17e83010cfe155c1ec80a90ad61a041d98381085e155409a83f111e613fc3eb40f3894614643e9808b0aba1a5422c848f062600ac1e1824d0182065c0ca8239047a1c5438d8605010a08142bc83d90c3a15f4133842f077e15642e785c70b961ed426e85990bc216b4311888f0e4e0a64216805b0a4a0964079829708d601cc1ab831e852f0bec1808606840b116424782fd0a2218fc09dc56508d90416322824d0c59034e38e824d0cf902f625185a1120a139c10a85190786010c05e80c902be060c06986830cf21a243428673091e116418982b9090e17ac2f885ed0bc2173431181050d020f6433f812b85fa14442364105885e1eac27f83b881a70f0c3e9808b0aba0c4c34a848f08b2034c24385790be20f642e6857d085e03041df40d386260bf4288848f08b2034a064c915035102f625185a1120a139c102820b03ea14641e180430332068400780070fe608cc064808f0a3a1f4c045855d0626175c46980bd0af20ab414b813b020a0e3c21082c90a1a04ac21483b90b8e1e743f682f705fa11f434a45d786260f0c1ec83a90afa11f4217824d0e46123c22c80c110dd147613380c90a320f0c33c86890d0a19cc18982b90a3a0f641d480b90d0211f4334842f0aaa0b5c3438641111d14763398689057214641e188d3017a19fc1568297027604141c786870592154c0958429114e0ee2069c4870bd617c43ce85cd0fda034c21344e7894614642d080430bae0f64273837d070e1474482818311ee11f4010830a89cf13d427384f28a3b128c28c85d707b20f0c2d080430c161f4c2bc855d0a3a1a5612687228a3b0bf42888313091e116428e8819096a22ca305c6790cfe1a0c342860b0a220bf4189848f08b2136c28e84b509dd182e33c867f0d061a1417e8313091e116440c45d78946010c0d345a18946010c1098519009a069e0d384ef09e60d841c681f180c216820d3c4e709ea175c03081f1034d175e2728345071a168603e891a89cf12bc27384e511d601840d3c83511f6069a227c51b0aa2151a040c4ef09e60d84040838c809b084c22781a70356006c02680610f2a0e2c27284af09e9113e10988eb089e0e2c17381ef0332001c02681568abb09343924163843e11640ca81b302c6121c2ae85ea8b2f0ef42e685088b230e3c202809510c515f612687208af3093438f42af868a0aba2b2c5cd0bcd090e47082428ab30c4c060884b090514de29a86150b7a178c4674533850e05bc11544e18a221f8a1b1c3b1075e0d8c1864421849a1c9a16cc48f08b20bf42de85e30a860b56236808f02be08ca113c5590779011e29b84f70a65010e023804301b2011c12480470086241411384a705b20b5437842d981aa1be4109891f0b2d03561e6855101a9089e0238043094e219c16d40478aca1a24021866f05b2129c3c7887d042614641ed867f008e089a15dc2bb09be152216ac3db0a31089e10d842f071e0f1411f85870b72175430782270d0e0b541f883ff0e6214fa16ac515073e110c114812d05aa0ba2023c67d0c5a129c28d85250d0e011c02d42278a2a146c1fe822685b31a24253851907b619fc1c78515078619f43168555085e1544339868704261a14023821b00b60b6429282bd054e19a404d83ff073e19442dc87bd037612042a7434f82660ffc3e542d7854219cc15680d7026619a205bc4a710cd01c605b807081ab10bc06a42c3857a1b42157c34f0841046614b823081af099c14c805b056a0adc2d04071830208da021c043049a01c425380430a320f6c2b286890cfe154416b4071894e010c28c83db078601c412685650d0e1a24342867f0aaa0ae41c7811901ae1a0c22c81db00b60a64473853f045e08c433683f102e6023c45a839f0cd2170c099827f10b5076e2aa8525056a087c2be41198a2221ec476868281af060c40e4043894e14641ef83db0232076c06b80430e421c9c38f838f085e17d42e3879d0586144439c82af085a21da161c723105a241a157c38f11921ce4047842d0461076e021867281af0464253851907be0f6c021872101ae1c7a021c4a70a320f7c02140d78aa2035a08cc4a70a320f7c39480438426010c0b981db0356138419584f309ea) (ReplayFast.packedGroup 6 0x125c0d4819706521f6a0e2c1f902ce0712229c2450e3907360e486bb039a10f612386ee839b0a3448141cb84ce0a1c48186ee8393126c1098896838307240e088968033037c00c804a8383056c0e584a30d76092c123871d0b3a1bba0adc06d069207040df815902b607240e6832711b6091c35d442986ea0dec25184f2864f08bc37742d791de17d213ec291064e1ff416b41df84fa04520eec1df03ba067a210c24704961b92209c0bf065d0fa628d881e87a714f41b3853e807700ec43943a189e60d8427741e18a9607842a342ed89760bf4176438384260ba21acc4c10a790d4e2008133085e0f2c3eb4319899612fc45d42f582ee061c30642f389a6130c45d42ef89961d220b5c51302d504561fe850d0aa2146c298860f0f7a23541e285c5071e10bc30a85bd073618642ed8319103e078441c811506e600a4221843f00ea0d4c1c142d98a220b6206bc55501ad0bb62868536852f0bb414b42d5879e156211fc3c5047d0ad61b8856884ff142c30b4205879e081212ac3c511e1088e00384d484230bbc46e42038d3618ba0f1c50f0a6506ce1e3863e82eb142c1e941558a520fa208ec22302a9046e24784e081ef1a7419a40db8aaa0ad206cc05f0235034605688b4818f134445c40bf806a0bd2054c1eb03e612ca000c55d0001029e06680bc813b0aac3f8408d85fa14f429f84b507e21e6c3f1407188b214441c78313078e0bf42438911074100de1e38313071e144422c848f05fa11b42ef85e70b8a16bc2b183bd06420e8405f8037011e039a000c68900e21de408e83c30a2e0f8c1f0878103c6000437d80d90d8e092c394808d0a2214343c3878d02f6063431880a10bb9023606c86c704961ca43ac878b0926078c04680a704ce0272053c0710ef20e3c3c582310f86007c05685dd0d5205ec1ff8787073e029c2dc409d8f160c4c0388779071e0a7c150828d0d521e3438983ff10d6147c32885b90b7e0bcc431843d014e16b425a80d10f0d02363ac878b0926064c03887790eda199404782310c62099c146829d0f1a1c4c37083fd0a3e222c29a84b509761e1c0c6891308f100061e1851707c6078c0af878b0eb20c4c1f0878100e21de41c786670ede1db4332874704361454122824701521ca43638787030a05d40bf85dd0dc2021416a80c7008a037c0d180e101b6023417482e701da099c15987fd0e26000404d809d0d520a9c3c683fd0a3e09642cc85c30b9e15fc1cd842b08a5000628a822b0b0e1634165856304b209541d0835903660bfc00040c780e21de428a821b071e199c3b781ab04060844037813d018e03dc07186a9011e0a1413f42d58a2a057c0d0819903de0b9c171814304ce1aa404d827f87fe1ec411541e38eb201c43bc878b04fe1b1c06c86fb01521e1c0d6c47d08f60d9418580070083010442381ad03c60662054c515071e116424780a881b31d640388779032e1e1c28882fd01b109fe0388779071e091c12586fb0e5208cc117859d011e02b413382a1053a1c4c354878d0dc2147c2028863096a12ec428411d8d1201c43bc838f10fe1b1c123824b0df61ca413f83c7023a08cc117859d011e02b413382a1053a1c4c354878d0dc2147c202842110c5047643f86c70f16124c0388779078e0e3c0af87dd0f0e144422c82fd023909fe3098758845306ec2ef40d981b201c43bc83c7062e0e3c3c582290466023c05883a10b72029c32387868453057c0c1878708b2123c08ec0a70bbe11b206cc0710ef20f1c1c7878b091a127c3c3851108b20bf405385b90bbe0b541d040a985fa029c2dc85df074208a423640a7862617142f483bd048204d2038c0710152029c36380d90d120f7400280b30082131405dc11d0195029e05480a6817317a409a40a9815201c405d8232815301c4011801f07620f7434480a90302182a054c0710046007c1d883dd0af1022e24e880480e301c4363808b049e1a22045c0710d8e022c053c2470df5022e05480af00e21b1c118829f04961ca2038c0a9011609fc18b84130d1201c405380b901b1029e054808b04fe0c5c209868904660362038c0a9011609fc18b84130d1211dc2ee80a706c60364038829f08521ca223bc0a9011609fc18b84130d1205cc06c441387ba02bc1b1427f8eb2069e1ed8612811702a404580af0179022e05484130fb60f740d3808b0d1102a623b827f0df602a41228729034f084c0d344c7898e14f20d3c4a30a320f6c1ee81a688ef09fc2d086fa884312ec42c851884ff108413f878d05421ca412586c710fe10a61ee852684ff108421486e10aca08cc2ae868907ba0ec413f84bb08ed09fe35480a90f0209fc21085650466157434483dd07620bdc0af84010f1615f4363824b0e520a34389851f0c7211de23b87868c731164285846f0bcb179429a457d87ba060c41583628abb03342ae4565816a1a242aec24f017a1b1a214c29d0e5210a411980b50a4f0934344442982fa149a210c61d046208bc2ee80b502e6182c344427f84ce108437d827f0ac910861338289050a1e34370853f0a7a131c2058419084109fe1338231045e05dc0ac86e1051609fc139878d0e52016c29f826304ba0b1c08340a9815215f437d855d02f608cc05a86890852182e12786c68abb157436383d910fd15761ec824f0d1202d42ae45d7853214fa2adc0390ab5)) (q (ReplayFast.packedGroup 6 0x56430245658e321c7c2aec41b06261c922acc54b0e4e0e3c21783ff067e1b4437e8131073e15643724329847e0f0c2aa824b0d7a1a2c15c83ff02660f8c19486b70d5a10bc1c7854b0fae1b1427b834f8a4a0d3c02d8559811e01b211fc3dd047e151e35f824b0e4108fe07d83c3019a0f8c35785470e36190c38f87190dca10bc05685bb0e4e154428d83fd0a1a08fc19f85d50225151e1f183c304961af415c85550d6e152c2a386c48a97143429b4549830e174a20ec443083a10fa2a3c6b70d860c4c1ba87b50c46036c02d829b0a8314fc1e9853d081a13044424537885e0ff419f83e88a670c1423645298db60bf43694527831a05ec2e9452386c6008c1d844f18a22214a276c4a3102d135641c84d489c300bc07344d9815e21d226ac3bf06261d3a16cc2d90bb1134e1e287be874f1a7c1d3837487ef036c37141bd837a0fdc3e844d188b212440ba44cd853208ba24cc499105d13161cb8087077912ce0af81830ef6144422c848f05fa2024069441b8a2a026c20d44298aaa1bac378868f085e10a224dc1730302005223bc17303021802229c6a70f0a0d3c0c1808f04651116058823288830a0c08a419d8a22067221ec45905fa1e6c2364429862604cc1ff85c906e9067617e819c82270784221843f0226107603a8136874f1a94189869886f70a2c08a4377885e1532098c3ff01362282055c0ab0c0503ce09880f286eb10bc40d4029805200b4213436b81b61a421aac0db0e2109e613c86f905021b221a9c42f071e045435387570f0a04cc1ff851105fa148c22143518a360d4a1a4c42f0da21edc41c43298aaa1af4345842f0a2a0ca21a3c1150d790cfe1c786210c4e1e742e688fe866b146c200850f0f890ca61c78328866308cc0c08362807f0c84039803e8653026c1a7432788320b36004801305990c260a5813d00dd0bce07583b1003a0d8a170c41d06150b360088608858b0f141e5874e822f045c2b642bb87fe110215bc7a108dd0ad620c827d80220024009801484bf004c2cf425382361fec0d7423589421ada0d7c3d5035d086620881ca8417082c35b848f0d85082e24a84910ea9080644d886d0d55006600c827c83ff00643fa418f8032063a09cc019027107e600c8840801300640044011803200420f4c0190401004e00c801280ff006403f41d1803220f20e7c0190ff901be00c806e839b09e439382870d9900861d68021075d072e1d683af102a237a0e4c53d09a21aaa041c07d010606aa0dec44306aa11120d7c2fd06d50686149853c82d7060407b415b86260ee207fc2c504bd03f607f80fd088503de058823680d702b4438401986f60dd400c815b0e3a13b425186bb01ee1dac035853c81ef0dec1ba801902b61c7427684a30d7603dc3b284f1041e1b543b3845909421d3424681f902e9056e0ad84a304961aea0adc01906ea0dec27640f780320dd41bd849709d901b614c823080d70a8421e4063885e207c17084428033056c1a3834900321d9438b84cd06321b543b7843d092e1464035875d00da04543b0881100c501b61a38349067e099c14581cb046208bc2d4801f0d6a0d42035c3dd00c7093c33e401982b60d2419f846301ee136400c84e9087a018c125871c80c70d1c03582a105d20b8c127867d0f86050c07c8349045e0b142a0401988c60d2419f84d9033612d41bb806d00c60dd41bd84f304321d9c24881930a32091c3778845054218c411783a7003e00643ae8253038a16c207bc15b068e134417981a10ece12d4285849108b2064c07b81af0e9a093c189867d090e17ac2f0816b07661bbc0af8234835f066c25081af048e1f5437740f788c612d43ae81c50e9a128407b81bd07c61bbc124867c838b1164189880d023506f61ba837b094213cc0e7822e835f0ddc031837507b60cb419a8309009506a628583fd0347201c08d41a1868e0bcc25a81d10ede099c285872f0c9e0dd41bd851b03421d84279848d09421d9c3a68459048e1bbc14a829d0e0e1c7415b85531076183c30d86150f7a168c2f182bb1146152408d846709ba1d7417d83d9115e0ad409681ff05b90686133850b0aa220ec30786150f7a178c3b3816b0dde0a5414e870701b61c720adc6bb02b6082c214415b8d76056c1ba837b0946068c3b587df112e1c740d082450dde071411741a386920cfc29584d903921c741a4833f0a5613640d186ef037e065a0d1c2d108a5056e0ad8349067e136424d81c90e3a09143778183035211f20adc76702b60d1c1a48717035e1c1c0de871d03d2087c29f876f0946149444b81cd094613241bb837510fe0f0c11782310346060404783a70eba094c2fe833105fa1d320f4c1bd0e3a091437781c5867e0d1c1a482ad0b520004251889703ea093433e890f0ec204cc06b41bd86ea0dec0e241af80d606f40f486ef04c606bc4228107046106be0d7825c83d30dd41bd82450e3a071625187de837f20ac05e41bd85260a640e6871c835f01b403582cc82b70d1c0368349035e056c26886970e2e06fc0de8159096a07a435d8767038a091c19341f98bbe17a40c9885e838b099c14982990e3a1bbc0b58583038907a6251837506f61f7c38e81c1039b091437741c185321fca0adc349067e056c0e084d9069201b40de81e902b20734031837506f6222424b84530dde06a410c84f28353) (q (ReplayFast.packedGroup 6 0xb440e641fd852a062411741bd85fa06f429641cd849a07320fbc5410d1507b627b886483bf02f435641db83da13920e6c0230496070605e866a82b3128c2e0411984921a0207bc52f0a7e14f420684c1059903d6056891681af063411b4047860e0ec2011c001008e008c06b80f70de602d41ee80f481af008c06b877f0e42011c07b86f310fe146c3b881590c1e14341e183e302321df20acc11302b214342a9856d1076101425a88bf08fe1dec251890682331d441898771071e171421384a30476090406484b3035a1dea020c0070081035e06b804710fe008c02383c307c603dc37981190e1607043bd87510ee20e3c292821f0a221df4064c313091e11642b785970bd603220e0c49f0306088c0208015036b028411941138fe6044a08cc1c10532044e0b580fb8f86005207bc023048a1c82020c49f008103d6415823303060cc2011c02301af011c024c3dd10fd008e023882b00461c7c15c80d70eee155402380490de20fa431087a901ee1d3c1a8869f05521b5c23f81970ee5012601182450e3d008e06b802304ce012408a87268093011c415802304ce035c12282c5022a011c37c80490a22065c3c24049871e10bc3ab87690e860ae42aa804900b60d54292821f0692076c314833f018603142cc83ff07e620dc12c84ad01ea15d41fd4049871e10bc2aa811906a6118c2294023808e03ec01182350dc9008e1e2804701ae03ec0ef821b0e4e14341fe851b0aa2033408a827b039a044c02484a7086e13b405f802282270e3c21786430e361c6419f88d5036a044a0dec1bd0c29077e10d87270a1a0ff428d85510c861c6c06683c307c61c64217838f022a14dc19f844f03c209ec160841d036b17542e281bb05b20dd207dc3c501ae011c12280fb0882011c06b824501f60ff428d81b5057215540fb842f071e04542a583e90fae09ac0ef8621025a239c3ce86eb10d6012448541f78d1e1fcc0b587c30bf5077e135811904f106f62f185bd0f260e6a0dac3e30786155415c81b5037a077c08a854b04d6239c37541bd85720f8c1e18555022a152c14086d2836b091407dc6f90fe605ac3e1860c81b7023c11b40d7808e0a0c07d871f04ba099c15c85550eb61ccc329842f048a1bc4156829905561a7c02d86d70266149410f80db01ae18a431381fd03ee16642ed883704b206d407781bc84bb03ec023871f01ee091437840fb808e21fc12e80fb008e0f0c1f182690dca10b41ff838f0e321c941898375032e171c391879d0a221e42134c42f0e3209a42ae869284d3145410d829b0dfa14941c7871909461c9418983750b8e15bc22c8723105a225442782e108f1097613483c304b909a643f804684bb03ec02382350dca14541f18719071e1f643928723091e023207dc0470506011c12e887f0572091413480fa84bb0974023887f07c6091416e82ad05320dac31385cd074d0b7634786eb05360fdc31385cd06ea0c4c37b425d808e0974141c3c310fd097615c804704ba1fcc3e1816b0f9a17ec134c42f06390976023825d048a21fc07dc0fb07c610a437b425d848a10d434740f78fe61f0c300847701ed08d63f987c302d618120acc28304d604643504047808e151a087c6270c4a03ce2e685d102b1011e0798047021e1abc37280b50762139c28c84a102f3148c11941598796124c1898178824711ac27c8470808f03cc2aa812304961b1415c851b02b21a2c200828307d20d4431086b70f5214c4023850b096a1264360415981e6092c35786ad016a0ae409186c50aaa043c08c826b085e0fa431385cd02b213ec28586c10d860ec418386b70796056a0acc6c5057215541f486210f52146c0ac41d98e86146c4494159921a14c2091c55501e6043c12582b90d5e1ab405a812300b610bc29280db043e18a431385a30b32176c26c868b026609a416e825704b203bc0ac86ab10260aac11b861d0a9105660ec81330c661acc35c81b503fa06f41e582350a31048e05a806c81f3097407c826281e7048c07982bd0dfa0acc38f86af0dca04640ac869285b3120439240f382461c7c08780f30e4e15441fe850d085e0f141c783e90a96188431387190f3a17342ed84a1062103ce09186b1021e0b6435786e50e3e146424b84a10e461c64162851101e50b6609186930d5e1b9421687cc8247043c12581230d5e1ab416c86bc863b0ffc09985550fae13dc27f834e85b30ffc2aa85190d86125c25086c105b21ada091c24b0d16048c36286af0d5a0464135834680e716ac039412384961a2c35784850d59024628a80910bf103e609180f885b30b6418e4311887e0e6c1ba837d062110d6297853f0a7a10342608434890b02b42dd4119815a0462194c19309090c7621784d280471fbc0118332863705b429942b582f606342ff410f87ba043a11fc40b056907760c980d2821f151c11f83c306521ac438f869307c61c6421785650dca03cc27c872503260c4c249837511fa121a079c569071e0ffc07985510e4e1c9418983750b8e06743ce8723105a0e6c24b88d681e710bc1ff86430e2a1c6c2a5833f0ab21c9c368881f0a9a16e42e185bd0dfa17142c085d905320dd441c843f01e608bc087837f06360c740af81dd0a4115a615982bd0dfa05660ac8727022a099c145822f04621b340c380a102ee18120acc29900da08bc12e80a10162) (ReplayFast.packedGroup 6 0x40e68179042601343be80f1017a0f7402280e106b61dd41738267039e04541fa878903e609742728345071903c610981570356066441a81ef01020b9a026c811009903be10e8525037500fe285803f09a1033e17482e30296073a059c52504b220dc07780f10ca9027602480130d7a21e43a7809d0ee6125c3ba881100021dc413c8193085e0c6c08784c905321dda04ec6bd01521bc43ba80cf0eea1de443c874f062607742f585f10bda17842e68623016605343b882c5085e0a641dc877709f60a8404e853d0dae12d411a40cf841e1b5c35e80a90de21de443c874f092a1164067826705421ddc28d850b04fe020c2a883f10ee20f8440884eb1085033e10b82070e0204f40868065041e1b5c0fa86bd0ef221e43a782e5039e049438480cf01cb039438140cf8a4a064c22c8169092a194c399875b07860f843b880af085e0c4c0ee88a5070a058c2f985f10186137c2c085af033e00ec2ad40b385d2234415086d709a21dda054c2470d79028e2a8813b0531004e1ee8519092e128400e80b50025020e1a8803f89761792009c0130d86091c37b401387ba000428c84970942020c00e80f3075a028c059808f091a085422c803f0c061bac356831303ba17ac2f885e10b9a004c17986f9029a063c0ba86c9109a083c261804f05d20b9c401828f0152105a009c1530dda18ec20882850832102c37986c900260f2c217816909520dac21583b9018613ec14b846c807f116410d803f05e60a1420c840b048e18cc35c82ef110a174c35b868b0d560c4c1e5842f0952054c082403f87e208642078407007e02de12386c4807f00fc1338289050e15ec2fd80f90d1900fe28d85130436116412386330d721acc44285d30d6e0c4c2548153007e064412080b70b8e05742f583e909060bec1808211019d05760af815d0401033e28d87b30a8a0f0205bc5130bc215bc05b80ce81e702cc18683ab102a0d74421824305e61e1437a86a30ef6040c07942f385e61b1412386f885e70e5417982470d150e5637986eb0d5a07743dd829885e7142c12380f30d7d090e3c1877d0f121bdc352851301e500761b183b1000a0072079c299051218843d4829a815f10bc2c980f30b29020e057814305e501261fb80490105033e1cb839504220a5c0dc403f8436116418980d3048617ac2f885ed018617842b785af0c4602dc1da8395076e155c2a7856709ba0a5c01f40839056084c251890f019e0e84279838d00c2020c022891886ef034c3d183b2819f20ac10984a3121e033c1ad877109b6099c3bb87790aa20ddc31087a90ef210bc2a8851b094614641e1874f0eea0c4c0a08735091e13ec3b9883b04f212d418d43f7905601243a7877510fe084c251890f0ef20f0c0678771085e0c4c1ad82930e1214941fa84db0a9e189c31285cd0ba20ee426a85030482122a1fac3a1010213cc17388b107190e16448854e86b70b8c174830903e60202142c2a50fe10416289816f050a0fa411582fb0602161c1088104838f220429a4123897a071c1ad812286eb14944614355870a079a157c3db07be0aba1a9c5d9009505e60bc802306e905e61fa86b106aa05e41a943f5921e02f21f9c22b0b1a158c12f43e98a261ffc11543758ce6029c12786b082f30dd40bc871e803b007405d4375804623e4011872306ea057c119808f0e4a243c43486b10e320e9e0c9807086eb1c941f0803710d21c621b5c42f077d0c9e2058326837b143425d81bc86ab1ac412386e486a7093c3394351892a05d205dc0bb01cd0d3e01884e085a70b4c09b43498816221205cc0b90b4d0cfe28785130f090cd60f781988667025428686768663130438b432d84921bda080c3ff02010ca612f831d83f6056a0fcc1f9094613d2183c1cd00010b7618382dd08da1c14233431b886611ea183c3f9118102fe00580030c1101f6282846e80970f343dc401b87b6127405f830706660cb403e804b00362012045c1830115098e25882628633093c35b42f58992213c28c83a508f10bbe35f83d9043108e617a86de814b008405241cd839a0bbc1688023121e0b4411c42ef8f1e07360e682ef05a205e601183dd016a23e4434817885df02ac125c1cd05a2008c125890f0d7906e625c846681f306e407c408d891e0232170c55105dd061624782e0808306140204131878a04c20bfc3c506e905660bf8158811b1444046431187960cfa178c3f509550bbe144833485c3144421e42dd85e2117216cc3c50835071624781c48573144418d42a989220ca2098c51502610a6e2a88658853315441f4409f815a027a11fc411047d0a5626483188503087402d425f878e13c2004c0110012097a13dc8e50d0d09e61a282ee84d71aac15486b504d30604117425d89e613d426084e4839b02f432440ab84ba02ac0e6425d817a07361688649039a08e635784210d5907360e6823910d21f2211cc269039a0e3c1e3823909ee146c292825d00b620442668299091a023429e847504d508e61e381cd07c21f7413582fd006e057c119808f00e208e42fe426b84961b02134c24b0d85097612586c48157243c0e6409f813e02aa07ac17d01e9056e1c783c702b5093603781f309e5036e0af80da80e3123c038423b8306149a11ac45909221d120c0c23502fa05cc0c085a4846b1aac0c381770ba5088e05e86c4839b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c840e687808123013407d80ad0ef6116404886f30efe0a8408986bf09221f54318853d0ee2023c25a880101dd03ee34080fb049e21fc35f40fb8efe0244379868101f6041412786be820b0a8403c40fb81f60f9207fc12905c903ee07d80910de61dfc1508359047d03ee04886f3108a1dfa06bc13d006902b63bf80910de60a843e18903002a035c04886f3016203ea055c4e3005d02460828771012202ac3c04091820a1dfc3c0877101221c8408c877b0a2a02b407f805b043a21e43a8853f04ce0a9415386d90d4205bc04d83f2815b02b4077c8790ea102b63bd83f1015a1b6415280e700b60e3c28a82fd078e0e6c2dc80ef08b20132085c26f045502b61c7816f10f21d441e3818500990246390809100b60a4c3ec40918ee2213c1f887210a2a087405680910d02025c3ec82a50a721b64085822b0b1a158c464410b82be059c3e086be815b099c13684d70db102463b8810b009a08741f885150cae1d7c0a38751012208ac0a980ad0db1042e047809b0d420a9c085840d11ea09f2048c3c7071e149410e85150b0e16342e281bb0ac6056c1cd809108621f3a0a9c15f02ce1afc24f81ac828f12743fb8118820b041434083dd10fe04ee12386be820b089416d40f38b8a17a411340e7800602fc09e806e8007000c08240cf800603ca03dc00300f501e60018078817f000c06740bb800607e2052c003014902ce00183088033000c00c409f800607fa037c00303d1019e001834a80cb000c1a6405d80060d0201ac00303a100ce00181ce805f000c037400d84e602ca005c4050a1a026c144800b045616342c485630c2a07b429a400b8a02141c43140038066000c006800b006a00bc0d3859e805f003400580030bba00340058003005e183401a85d3039a181405d860910ba051a017c00b001a000c01a805d0ba601940178031849e1822017c00d0016000c05f8015085e00bc01883dd104603a407385fb025a02d4170860280cb002c00680030bb901760068003001602fc1e58014806b055400680030016017403380650e0202ec30488790b3e174c01a813b0bde013404f8147848e180a04fc00d0006002c05f8015044a027c2fd83ff06260034001800b017e00541e88001046210bc047865108e61434306413b801a000c005805d00ce019438088790b3e091c301800d0016000c1c782fd0a2202fc00a83d1044a027c2fd83ff073616e42f480e383ba013201ac267001a002c00180bb0c12017403380650e02174c05f8015005e00c418b814707a2091c301809f051a0a8414e85fb00b618342d283ff0a3e00d417682df0bde125c071822d0c8d00d605f805d006a0c5c1c6800d0006002c00a83d1028e099c14682a1053a016c30685a50a3e0bb4001800d001617bc033849709ea13cc25f84e481770034001800b017502fe019800d0006002c0aa8031005e200c30480bb849e174a01ac0330c6a02ec006803507c202fa05dc065068600d405d836106ce0de42284035806a033409d40358c5a0034001800b002a054c30080350c9a02ec25a8667099e132c331865d009a146c2a881a8806b02ec1b08365006a00bc1f1832e82ab0034001800b0c0a07342ee415381760d941b383dd075900ce0068003001600cc30281cd0ccd051e249865e8177019c032805d005e002c33381cd0c8a00cc31a81470e02054c31e824f0c5a0f7405a80ba82a7199c0e681530c8904ee33381cd0c8a00cc09d8634828f051c32f41538066091c31a41478cce07340aa864d0c8a054c0a38033074e18d20aac34509420d520a9c08f0cce073432280330c6a003405f8667039a1914019863500160034001802f0062200c1a7801507860c4c0bf819d028f09e432e413b801a02fe12780be8067128c019802f0fc1027e0a1802f001a00c404f80e2827307cc2724123854a131a083c3fd1015041617482e5041a073a07fc2930a7d03ce148807b028e04e40e7813a80f70b941748217039d013603d86f7009a091c3614079894a084c17182e900f2055c19a81aa80f3047c03c832b04990136251851901e620ac02640f380f60cb434240f189920a9c29e40ad854a1f6203dc07b060e1c9203dc0f10efa02b4342807b051a1c3c15087890a3e0a7436e829f0d4a099c47c887910221e0c3aa878b091a0af404e8405078e0bb2078c0ad0d0a01ec146870f05421e2414e86dd04ce03c41ee8775022a1e2a078c5190002125c15e80a30f0501ee03d80ad819a093c05e86c280ff01b426682c7020e098c07f407b8cbe03cc34287c301e2054c03d877d020a1b743618169056621e404e875504160f44056807f0286033c352870f07fe09cc3c5852505da1e24118853d011e12d447440ad820a14443e1815310f2082c3aa865f01e603c403d877d0dba1b0c0b482b30e7e0ba40fa81d1042e1e2c16381250e1e087c29280e5085e0e3c0ae80e3011e02b412f86a50b72170c2df827302aa0b2c3de81bb0b0a1e7c12b81230a9e116c0d8833c82bb013c06f888280f7053440883e105d2079403d806f025213ac22a407b80be01ec28e41538fe605ac2ff41058f061f0c08240f382a6084c17140f18f861ba407880f282a71b0c0a9824f0d09054e172865f061204ee10382e2820b0ad448180f281f316f41a940f3846e02c42ff40f1830e05dc2ff408181c220d4040404d8cbe) (ReplayFast.packedGroup 6 0x1de0eb81d300ee047c09b41838152092c38f4157827e053c0174113864a079a054c157022602a404e82b310f2084c25185f70ae20b9c28c8133005e038441a83a1033e13ca089c11302af1bc43bc815703061af406c8709057a02740c740d9851a01ec17180d90069063e127867e83071de410982e3051a1c2415e809d0179055e159809d0cfe093c05e86bc826f07ac0174133828a1462089c2490cfd000e147800305c6053c0194111871e0f1c1cf401b8036044207fc01b035503d600d860681e3006c09b40ef80360a5a073c01b07f502b600d87d08133006c2af4091803615aa045c01b1091016618386cc80ab060c3f4403d830606d200dc01b00aa1d2a00dc4a100361d6c1c78059007a1da41b8837306de146400083c30a361cd202cc03d0ed200042a880550e96015e082861280ab013400d875b06e20dcc1b783c702b601542e586b90ba2124c04c4055862e03c4376801b0eb601340cb80f4803700f43b480e7022603c437680e706760ce419b805900ae01541b8837306de006c3a58001009a0f2c27e8141015a124c0d64047816a0f7400e401b807a1da407886ed003619ec02387630a161f5413380b507b6039c1b8837300020ebc28d844f07e2209a023c0b507b6011a00dc0f10dda0cec19c833700b2015c02a80cd012216d4045801a8123013407383cd07b60dc41b780c1077e172c2e88519091a0242073c0e70276146407886ed10fe1ae425080ef016a0072077c24f0cf5024622c809081cf04ec3ee40df82aa054c0c7403d809a03bc37680df007a03fc250874b0796039a07fc0e707861462073c04d007a039c3b18459012217c42e680ff0eb603bc376837106de0efc060867b07ba02d4309801c81ff0dc41b783c51035039e01e804d01de1bb41b8836f01ce1d6c1c783c50772171c3ce80ff0ec6123c28884910e961ae4415887f0cf60c1c39c871b085a01e207fc04d06e20dbc01e80e70eb60f141c783b90b8a175407786ed06760ce419b805900ae01541b687d908e60ab438d820302660aea073c04d01ce1d8c24784910e961f9c35c40e7809a03bc37680df800211cc073403d81fe0c1c38d804d01de1bb4150803d0cf605140a68519000e13ac174403d809a03bc376833b06720cdc02c805700aa055c1e1810502761d2c3ad803d01be06b635c81970b69055e02680ef0dda1c6c150837106de146411782310a7a211423a808f07e2051c3b1875b0a220f2432840ff8eda013407786ed039a1c6c150853f02e6055c07f83788357142c16e411182220b4a041c50b01050276066809c82a310e40a841a98872107a0d3c43907c9067e21c838c833310e418a41918872108a003c455000d063e228800682eb115c003414f829e001a09fc13f000d05ce204800682d7101c00341678896001a0a6c14d000d058e226800682bb112400341598716001a0abc447000d05561c3800682a7103c0034149882a001a0a3c411000d05161f0800682770f6400341298292001a08cc293042602fa089c5510ed904161ef800681e30134077c0f101de1d8c12381050d7103be07780f18cf6094405e86b881df03bc07882470d7103c61b8836f093e204400381130ed214641ee875b05b203c434d41138eda2044003837106e6113c3138879120217343a5815b0eb504164878007094621e4480874b058a037c3ad40fb802a016a07ac0df0ec503be38d81cd0ed9039e0e6871a81bf0dcc1b7836d08b2123c17e8818815b116424780908133064c244403d86e20dbc1b6803d09260c8c2d385c50bd20ee4281809186de0dcc2414023860e05e200ac28f01cd001e00a86bf000e091c3794015817a02443508015038603d43798023048a1c840a288cd05d1008e00a8209004502460268099000e1bcc10d8091017a0a0c3c0851b10561d4425189010ee2026c00640998ef6056400ac015000e1bca040c1730465014614f85b68033116411483b2802b006400a404982860b9a00cc13b02320acc251882b0a32091439082130ae217dc1738081005d005636c82470d7e092434082450e4202442518213009221e4480851907860054028877b04f20c6c25a84bf00161a840a1801905ce04e41fa4051848a1c84124868110f2091c35f84a3120200541c7851907861d4410d80910a1e12ec00586a100321c2c28f80c9009900560b781530ef5003e28787ea801b0bf42fe4007815a1a0400681130d7e1f0c0078015000e0132007c0ad0d0200340588230801b0134006800f015a1a0402886bf093608cc251851901be20940114051801a001e056868110f2001c0288770800f001c05a83dd046605ec1b14051815a1a0443c8751000e024432b87370ebe0e64028877b092e05ec3234051878e14340c98313092611640ee819d038a01c417e85eb097213143ce85e105720b72006c0ad0d0200340da844500290036006877b0122014425d86d902fa0a742a34051815a1a0402688790ea20c4c24784590122142c0af846906ee177c2f4848309b602b4340804d10f2064c35f84a300460a3410983f4801b057c13380ad0d02024432b87370ebe118c0c188ab0d7e01340c980010046146c146829f00b61a8410f82bd013a125c43c801304f214341c784050a320c6c1e184b50a6a218c307861b01320b2c08e858500a20032056c0cd049e02f435f40918122)) (q (ReplayFast.packedGroup 6 0x38c04f826b0d16052402686c5036607ec199409f81d203ec04f814705d2055c3d681ef03490526091884502e6052444241118306097c2df879f01d2046c09584b502be04640b0807700c5038e074866b01f608ba05cc0e902e2060c047824f001a1a1c068850d0cd2101408885b90b7a17a430a80e30d0601340b384930326029c2d9805a802f02e400b40198032005a001c003002d01de03b8016802b005400b41718dd2005a03fc1c300fd048e091801682db0a1400b416783fa005a0b2c7f1002d058e0c5801682c3234400b415d8ae6005a0a3c209002d04fe0e182b0827b130c00b410b82ee005a084c187002d03ee0be801681d70a8c00b40e9853a005a053c3130b8a17a40ad85450911003e28a851f080a0e742e185bd0b1e185408580a708ca003a053c5bd0c2a16e40b281710a2a147c10e800f037612dc25c80a6811303a404480ea818f1c8c063870c81ef02cc17340f1854221140c7853c81bb023c04d86310cdd02ee15380f681270aac00b406980c201a40a8400d8d12073433980bb01ba015c33c88450cde0a4c338821d0a4a0a9c334804d01e20f0c09d867f01261bfc006868281e321fc123866a81bb14fc05dc0f101ba130434481cd0ce614f4150866f048e19ac05d84a3042601a412e40f181ba130434481cd0ce6057443f853d0cd60a84123866e81bb05cc0a482cc81a7062400b40c7835a1e1205cc2b3057a0b8c147805a81470af413a80a28093142c28d84bb0a690106109806f0d0e0e640df8757094610bc189815b0b8e172c2f085d101721e140cb8041007a09e416c830b005e1a9c41f84f30272012205cc0d3057e04aa037c399037e03340d3887e80a7136c018c4f3074200be0f8819e80330a741f888d10062060c44f80b9032200bc09f814f02ae058c0b3805b00de0b8c026800103d608bc2b982310a4a0da40af817d030e037418780530826075425a80c70d0e1a0c33c850d071e087c00c40c7849e1adc360838f0792061205cc29d0dd204a444c8109046e061c05c4031853a1ba40e187d50c3a08bc0c08187006102e602e8067035100f601e804c810f02e42cd403d807a19bc07884a3047900f607884a30d5a1bec01e86f5018e03ec04383dd07861bc4099c313033a05fa078c03d0dea1164063848f0df6073437280f10cde03ec043890107861bc4217831305fa0e3c0bf888d0b9606741be85d10d5a120c109889c81e30334099403d81e202f409e86fb085e013413c8497018e0c5c48086f1007a0c6c0ad86f9096a171c28d855107fa14341ab40f18fba0f0c09e86fb039a125c06383170c761ab411e866f1202013437f86f103261be4217838f0a36154408a810f02b6207c0f085c5058203c209ec4970a3205143378133849e077a063c6eb018e19bc021c0430591049e479843f09f61842063c6eb07c6031a08cc20f002d040e20c888681f7051404340c980be04f409380e4810f1bec02681cd0dca21fc28c86ad010e1be406482bd00b60a4c0d084e9017d021e37a81cd0dca031c0ee85eb0bc2040c2688087002e0af407d40c98dea031c0e686e5009a21fc142809d0d5a005c0b48036810f0134000851b08b2146424680c70dce18ec43f809d0d5a0bf41e3838f006e0774064816d0bd6088404340c78c261baa043c79d0bc2021a05ac6ad049e19ba053c393072203d2043c1b901fd01ae09482e880c70b94171813f006901663e18268802f016435580a7002d01661278016807b21e437f40178cda005c02680630dae00f435581930dc20734366887900b21b4c25a81c5018d005e336801707c61b4c36f80630dae05141fe83c30a1a00f435586cf0c6e01340c98313092601ac04082f705fe0be4043860f016a125c370851b115a11e205ac5510dc1021e2e285e901e610ac24380c301150206249831303260e3c1cd85b90b7e17142f480f30b5a10ac24380c3063e0c84230845f06fe00e407a406b871e1b4c36d852911b2077200bc6df00c61b5c336803d0d5601340c986cf0c6e21e428c86d3092e00041e383130db6067403881c5006e056c2138017010e12e425b8161086203d2031c66d007a1aac48084a1092e011c12386c880b306840cd86ca807b128c01e4055828e072a01ec04d026600f437081cd1056146436686d307ba046418986d7071e1bfc365817f0db6087c29285cd08b21444284403d8266013436f803d00aa240436b40558dc2142c23183fd10f21b4c29483d1071e10bc18e839a807b1b7c09986db00c6015402c803d0b3a01ac02086e10d961a342d282770102045405a86d680c7013436f81330d92143c00081cd0aa2146c21786cd1056240436982c50dae056c10983fd022a0c442e282670baa018a0cdc8790da6087c066819b0dc2073429282bd0d9a0274009838f078e073c36f86ff0db6144406441cf90f21b4c15e81cd0d9a02741e3838f0a4a087c28680c90db6125c28c814507fa1544161842f062106de27984f5095e04e2008c14902e600420dac6a9022a1a9a085c21d021504ae22c848f025506c633782710d0d03f61cb80c3077503c61fe85b90baa21ac03a844301fa03c20d6c2930a7e0684454833080eb01d422141ab89820d220c7c4c1064d01d603a843e826f0534173402f851e064409f814f00de00cc01781b706d209841f68424813f0b8c172813f013d) (ReplayFast.packedGroup 6 0x1340b7800b000a081402c400b844a00140214009800e00140e0400780020c1c0bc8005049e1a1c02680070cf200ac33f80f1048e00f2003c04d09221164002830702f202ec334816d0c260f0c1ed867f071e037428883ff073e16fc3cf82470e8a00f425a8798800b008c002849710f22404054804d0a321bfc1e18145000209e418d84bf000e002401a810d00161b143ab86610e8622ec2498193085e0c4c1f3815b0b9616b42e8803b0912121c26f84dd09f2026405680e705f20202005c005092e21e428c814504f2240418d84b502c600041e180a9019a154428d83fd0a1a14b430786190b8a1ef42ed802907fa146c2a8842f022a207c221807503c20a2c00d4009800a125c480887904f20c6c0008519028a1bfc0548009033e018402f814b01ee0664167807b019e096c133819107de045414a4009800a125c43c804d0a32051413c800712020c6c25f816300021bfc054801909e604b40a184db0272076c1718267036a002401e80d900b6002c2a8850d0536183c3de837480171494362875703260af4217810f0a9d00261338225013604fc13280ed020215dc2de8130800f084c017801909e602cc0708834800b00142518001039a05e443c887f0426051400380f70166084c48d8019008a067c1a281390741001e002887f028a084c43c84a3000e0b9c07088350061001e002887f028a084c43c84a303e600c2002c879000a008c003800900b6007401b800b0eae1b143c682bd013a00ac026400b8a1600b4013803d0016046417482e302860acc009809d0cca1d1c3ac80150d51009e0138010806f1e1c3c282bd013a0454016c27104ea004401e401d8012016c0038023000a099c00e87870f0a0af408a809c803b002402d80070046001400e803d0022013410580270eae1b143c68065057a0272013c0a300010076133800900b6001c0118005067e02dc00580eb0026000200ac2fd07a20172009c2bd0aa2027408386150b7a091c35b88570d15002e0b7851f00020af42a8809d048e0ff435b83d1037900260038023000a033c00a80090152002c01680bf042e00ca005c28d007a226c10a82470d6e1b1434583d10976002a004c023002a001c06683dd1202004c026848d0566011c00e802d007a023c133821b067e226c115858b0f3e002422c8469097602da004c2470d81001e01180cd000e004c00082b3057a016c149802c800f008c026800501520b1400387870ea6196c39d86c10926064c2178313015e056c2e585ad0ba200ec243848909f2118422f84df048e002445280c50186024404c855701ce0bfc0404009807a0a84008852b05a2016c06385d700fe0682003c023015201340028007007a091c10586c70d6e10bc189803705b2226c34580eb0391001e026820b01520a8400386c70d6e10bc19480db006d001e1508011015214440268459058a009c0c98169000e1d64395842f071e211429e83d307e212d4260800908d21e943e383e70bbe179c26e8305060617142b180fd073e03d4047811d00da016a003c01100ca0132002c023028a03340a68519010e04dc17482b3002600140ac88b1000e05d4067829307d61e5c212813906bd00160a28519010e04dc0a680a101ca032c002804f0111028602f812501c9021e0a6803509d60324003402d85ca035c05f402b879604ca013c02d004e00ac043864a8127125c25186c080cb05a401bc12b0bce16bc2ef85c505fa0c4c01b83c7071e056c0a2831f0876061202ec09b001d01661248678804b09243354019836e0b9a008c065004603a40b880a50162028400888790b3d004600c81830022019405280a1004603a40b8805d01a202c42fd83ff078a009417580930a220bf4026808100b102960498065004603a40b8805d01a200640c1808f002219a407f815f014a19e442a85bf0f3e04ac02640a580ba008c074817101fe03ec335815f0032060c008806501a219a41ff80930a22023c1e2838f073e16e42df85e90f3e013422c8491055211a426d84b502321284277409380ba008c074817100ca03fc0ae81090d0602842f7405d8046017406680e9002204640b084a10c26024c1718079027a047c09c84f307120544127826a8127017401180e90232058425082e309ea13bc08f8389015604e202ec0190306017428880010022033401180e900ca023c0d3851902ca058405c812d07fa1544033405d804603fc127805c80cf03e44644065804603a4118405d81a603ec36040198032024c0b2401980220414084810b004603a400c87d50c3a029411c85dd00ce017403286090b6e0f0c28d85510b5204bc200842f0fae0acc08c82e2820b0c1c0bc80ff81d208ba071c3a30d0d027e127868680e3093c3344039892a0bf40c981dd0626071403885eb010e067425c84c50f3a178401c80fe80230044309809e8173238c343409f804603a4118808f045e03ec04f804d02e2038c0b280190292044400fc3190cf1004601180e902e204141178231003e02e42cf801102ae1d5a05cc02301d208c409d8145020a02e2008c02302460044422415780460464001805b043e03a4035809f009a1164000851b0276060c2888145020a0e3c05c81bb0cf21a642dc8332829304ec052409f860e05e4074823100ae027c0ae86c101c6051e127868281c705340b040b9860e05e40c180010172))) (q (q (ReplayFast.packedGroup 5 0x5401e8003012e016c12f85b90b8617140ec858f00521fe400780bd0c3d00261248009007a093c0068317060e05e400f86a30d8204a4009401f832e1a2c14f8899047608ba004c01f001a0f541cc8019000e000428d8317004e008c0044027800e00341ea83990002146c18b8005028e008e13c831b096a164200fc005092e128c00f81470d81007e02684a3091a00341ea8019000e0c1c0bc82fd003e094404b86b30c66008c08c801500061a2c007805a8047025c22c82fd02de12ec1f4850704a5007e006804d000e00f400884bb003b046c2ef85c503650066003830702f2099c016806300b600cc0a7807a801b0004003830702f2003430983db0152143402b83fd0a5600142a88019003a025c011805b004e0a2400f4027819e06d40338267025a01ea011c005005a007e12880bd068d0076112830702f2184c1ed80a900ae001c2958005022a06c4144805b019e19a200cc30702f2003430983db0152015c0038005007a004400c80d506f619a200cc30702f2015c00385510a36184c1ed80a9019e0a7c02d8231005a023c12a4015860e05e408c80eb00d5002e18381790022046400182810079001e005800700ae003600280bd003d002e002801510fe09ec1838179002a01340058463000e015c002800d00aa02a41ea8018802b002c003830702f2001409d80a9002a008c00e800c80471a1c00ec09504be16e42e281b3009900560028015013e001c002824f00190056026830702f2001c00a8005000e00341838179027602a41e1800b00330e3c04682a10035005600286870d4e1b141248129007a004e14f83828017001c02b80050026125c28c813b0dfe002a009c019001300140114007800a001c0048013002a0074011c0bd0d81007600380090026005400cc005028d00561838179092e1bfc42787d9099214641538479055e044a009c30702f200240548001009a0014343804111c9002600280090017027c1114009800e001400a80090016146424b81468017001c00a8009060e05e4002800b0a76132434188450025002e00380150012001420583a50662002a009c2510079002e28b8479028d0026360809305e9001e00380090016004c18381790152005400c8419108a006e124803c8033092401e82a1108a06ac29e4015860e05e400284a310fe084c1ed8829020600bc00c806904b9004e1838179009a1164004800700021b142518213037e10bc3ab848f00a60b52005c009000e002c03786c480170e64004830702f20014005803d0542004c43f8079034d004e1838179000e0024005803d05421444000884507e207dc04a842f05ad002e183817902da) (ReplayFast.packedGroup 4 0xe00d830702f2002c0548051000e000c0098401001a003c026848f0002154418b80050282136c00a80710d16128c0184015800e000c0098401060e05e4002821300e21a2a009c007001e004425d830702f20134006850b0002000c2a8851b0a5a18542f183b302be1674051805a80170134003800f0a16000400185510a360034183817907fa002c01e80110976068a005c2fd07fa142c2a8851b012e002c2a187af023216fc2de84b50f3e1854095856d02be099c174807705c5003e0268001000e000c2a8800d0a360c5c1838179000a093c0498519034e006c028800f025e10041eb83130182012c2b0836a801f0f5c18b868b06260304109803106d6136c1d44003860e05e40028003015204ec28c8497001e051c049400f860e05e400180a9001a0c5c09d8519092e00240a9816b07e2123443f804d003200040038005001e004401e82470049003e22c850b0a3612ec01f8049110a18cc307861509520f3c18980c10b8a17a42f18135077e0ef4233819508620e5c0774009875a0084186834302aa037c09081748007001c0068009000612ec00e804c801712ec17e850d012e05bc00581af0a0e140c15b81e2801705bc25d85c30b7e163c3cf807d03c5000e006800905fa118c183817907aa001c28680010a56001400881190016)) (q (ReplayFast.packedGroup 3 0x2b417880d90a1e02d2007c119002d00260018005001619ac00380010a36003418b8019001e19fc09d804d0a32125c341800908b2091c1f8803d01060042007c01900060014005866b0c56001c000851b001a0c5c18381790732143402683130926003c341849704f2064c18d84b5097e0b341f3801305ee0be417f847d048e00f40c6817b0c12021444c808b0cd2121c20281c68027064c249838f078e143433a862b002a16e44638012802b0c4c1c783c70a1a17a405380f3090e122408b883b018a117c26f84030c2a01cc05640138a1a16e4123839b007a1014118829f0cd1003e1e386750c5600e2005c0050179) (q (ReplayFast.packedGroup 1 0x1544006800b0cd6124c0a084dd09be0c4c1e5842f0cea18ac28d852b060e05e40c9810f05320b0c15982c100b6033c33480e3001e0a2c093837f0702) (ReplayFast.packedGroup 0 0x4d0002001400180070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717780 : (runProg 6 (evenMask 217) (s1717780,get4 s1717780 0) p1717780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h43 h120 h122 h123 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1717780 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1210,Z2345,Z3837⟩,⟨(R u71 Z369 71),Z1515,Z2606,Z3953⟩,⟨Z675,Z1728,(R u57 Z2925 57),Z4052⟩,⟨Z904,Z2029,Z3515,(R Z4152 u127 127)⟩⟩,⟨⟨(R u65 Z70 65),(R u57 (R u27 Z1251 27) 57),Z2377,Z3882⟩,⟨Z469,Z1539,(R u124 (R u120 Z2690 120) 124),Z3973⟩,⟨(R u71 Z740 71),Z1842,(R u57 Z3116 57),Z4072⟩,⟨Z997,Z2141,Z3614,Z997⟩⟩,⟨⟨Z181,(R u28 (R u27 Z1349 27) 28),Z2457,Z3908⟩,⟨(R u43 (R u27 Z503 27) 43),(R u27 Z1572 27),(R u120 Z2781 120),Z3993⟩,⟨Z795,(R u101 Z1890 101),(R (R Z3209 u122 122) u125 125),(R Z4094 u115 115)⟩,⟨(R Z1075 u69 69),(R (R u43 Z2196 43) u59 59),Z3713,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1497 u125 125),(R u57 Z2503 57),Z3935⟩,⟨Z590,(R Z1653 u92 92),(R Z2829 u56 56),(R Z4016 u127 127)⟩,⟨Z868,(R u101 Z1934 101),Z3333,Z4119⟩,⟨(R u7 Z1149 7),(R u124 Z2268 124),Z3776,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1219,Z2358,Z3861⟩,⟨(R u65 Z415 65),Z1519,(R Z2619 u59 59),(R Z3959 u127 127)⟩,⟨Z691,Z1753,(R (R u57 Z2929 57) u59 59),Z4056⟩,⟨Z908,(R u120 Z2056 120),Z3566,(R Z4160 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u28 Z1302 28),Z2382,Z3886⟩,⟨Z476,Z1543,Z2700,(R Z3979 u127 127)⟩,⟨(R u71 Z751 71),Z1859,(R u57 Z3124 57),(R Z4078 u127 127)⟩,⟨(R Z1020 u92 92),Z2158,Z3653,(R Z1020 u92 92)⟩⟩,⟨⟨Z187,(R u28 (R u27 Z1397 27) 28),Z2472,Z3913⟩,⟨(R (R Z543 u91 91) u107 107),(R (R Z1601 u91 91) u127 127),(R u120 Z2790 120),Z3999⟩,⟨Z800,(R u101 Z1896 101),(R Z3233 u59 59),(R Z4102 u127 127)⟩,⟨Z1106,(R u43 Z2227 43),Z3719,Z1106⟩⟩,⟨⟨(R u71 Z330 71),Z1503,Z2563,Z3939⟩,⟨(R Z597 u92 92),(R (R Z1658 u92 92) u128 128),(R u120 Z2898 120),Z4021⟩,⟨Z877,(R u101 Z1940 101),Z3382,Z4128⟩,⟨(R u71 Z1167 71),Z2299,Z3784,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1225,Z2367,Z3874⟩,⟨Z450,Z1529,Z2651,Z3964⟩,⟨(R u7 Z713 7),Z1765,(R u57 Z2954 57),Z4063⟩,⟨Z917,(R u57 Z2070 57),Z3572,Z917⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u43 Z2394 43),Z3898⟩,⟨Z480,Z1551,(R u101 Z2736 101),Z3984⟩,⟨Z773,Z1867,Z3181,Z4084⟩,⟨Z1025,(R (R Z2167 u105 105) u122 122),Z3663,Z1025⟩⟩,⟨⟨Z261,(R u28 Z1408 28),(R Z2482 u128 128),Z3920⟩,⟨Z548,Z1606,(R u120 Z2794 120),Z4004⟩,⟨Z806,(R u101 (R Z1904 u69 69) 101),Z3267,Z4107⟩,⟨Z1117,Z2234,Z3733,Z1117⟩⟩,⟨⟨(R u7 Z335 7),Z1507,Z2567,Z3944⟩,⟨Z605,(R u37 (R u1 Z1678 1) 37),(R (R u120 Z2909 120) u128 128),Z4025⟩,⟨Z884,(R u37 (R u7 Z1973 7) 37),Z3390,Z4133⟩,⟨(R u71 Z1174 71),Z2329,Z3791,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1229,Z2372,Z3878⟩,⟨Z458,Z1533,(R u120 Z2685 120),Z3968⟩,⟨(R u7 Z725 7),Z1819,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),Z4067⟩,⟨(R (R Z969 u91 91) u115 115),Z2117,Z3589,(R (R Z969 u91 91) u115 115)⟩⟩,⟨⟨Z157,(R u28 (R u27 Z1343 27) 28),Z2435,Z3902⟩,⟨Z485,(R u27 Z1560 27),Z2770,Z3988⟩,⟨Z787,(R u37 Z1879 37),Z3204,Z4090⟩,⟨Z1054,(R (R u43 Z2191 43) u59 59),Z3707,Z1054⟩⟩,⟨⟨(R u7 Z316 7),Z1470,(R u57 Z2490 57),Z3926⟩,⟨Z568,(R u28 Z1623 28),Z2804,Z4010⟩,⟨(R u65 Z843 65),(R u37 Z1910 37),Z3321,(R Z4113 u127 127)⟩,⟨(R u7 Z1132 7),(R u124 Z2261 124),Z3760,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z365 71),Z1511,(R (R Z2588 u113 113) u122 122),Z3948⟩,⟨(R Z647 u69 69),Z1723,(R u57 Z2916 57),Z4032⟩,⟨Z897,(R u101 (R u71 Z1999 71) 101),Z3458,(R Z4139 u127 127)⟩,⟨Z1193,Z2335,Z3824,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1213,Z2346,Z3840⟩,⟨(R u71 Z370 71),Z1516,(R Z2615 u59 59),Z3954⟩,⟨Z678,Z1729,(R u57 Z2926 57),Z4053⟩,⟨Z905,(R Z2034 u56 56),Z3530,(R Z4153 u115 115)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1253 57),Z2378,Z3883⟩,⟨Z470,Z1540,(R u124 (R u120 Z2691 120) 124),Z3974⟩,⟨(R u71 Z745 71),Z1843,(R u57 Z3117 57),Z4073⟩,⟨Z1008,Z2143,Z3619,Z1008⟩⟩,⟨⟨Z183,(R (R u27 Z1367 27) u59 59),Z2458,Z3909⟩,⟨(R u43 (R u27 Z509 27) 43),Z1577,(R u120 Z2783 120),(R Z3994 u115 115)⟩,⟨Z796,(R u101 Z1891 101),(R (R Z3210 u122 122) u128 128),Z4099⟩,⟨Z1076,Z2223,Z3715,Z1076⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1498 u89 89) u125 125),Z2541,Z3936⟩,⟨(R Z593 u92 92),(R (R Z1654 u92 92) u128 128),(R u120 Z2836 120),Z4018⟩,⟨Z871,(R u101 Z1936 101),Z3337,Z4120⟩,⟨(R u71 Z1161 71),(R u124 Z2269 124),Z3778,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1221 120),Z2361,Z3866⟩,⟨(R u65 Z418 65),Z1520,(R Z2620 u59 59),Z3960⟩,⟨Z704,Z1760,(R u57 Z2951 57),Z4058⟩,⟨Z909,(R u120 Z2057 120),Z3568,(R (R Z4161 u115 115) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1313,(R u43 Z2383 43),Z3895⟩,⟨Z477,Z1544,(R u37 Z2703 37),Z3980⟩,⟨Z754,Z1862,Z3158,Z4079⟩,⟨(R Z1021 u92 92),Z2161,Z3654,(R Z1021 u92 92)⟩⟩,⟨⟨Z188,(R u28 (R u27 Z1399 27) 28),Z2474,Z3915⟩,⟨(R (R Z545 u91 91) u107 107),(R (R Z1602 u91 91) u127 127),(R u120 Z2791 120),Z4001⟩,⟨Z801,(R u101 Z1898 101),(R Z3234 u59 59),Z4103⟩,⟨Z1109,(R u43 Z2228 43),Z3721,Z1109⟩⟩,⟨⟨(R u71 Z331 71),Z1504,Z2564,Z3940⟩,⟨(R Z598 u92 92),Z1659,(R u120 Z2904 120),Z4022⟩,⟨Z879,(R u101 Z1941 101),Z3384,Z4129⟩,⟨(R u71 Z1169 71),(R u101 Z2304 101),Z3786,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z1226 120),Z2368,Z3875⟩,⟨Z452,Z1530,Z2657,Z3965⟩,⟨(R u7 Z714 7),(R u43 Z1773 43),(R u57 Z2955 57),(R Z4064 u127 127)⟩,⟨(R u27 Z926 27),(R u57 Z2074 57),Z3577,(R u27 Z926 27)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u43 Z2401 43),Z3899⟩,⟨Z481,Z1553,(R (R Z2748 u113 113) u125 125),Z3985⟩,⟨Z774,Z1868,Z3182,Z4085⟩,⟨Z1028,(R (R Z2168 u105 105) u122 122),Z3665,Z1028⟩⟩,⟨⟨(R Z295 u69 69),(R u28 Z1411 28),(R Z2484 u128 128),Z3921⟩,⟨(R u28 Z549 28),Z1609,(R u120 Z2795 120),Z4005⟩,⟨Z811,(R u37 Z1906 37),Z3268,Z4108⟩,⟨Z1124,Z2236,Z3756,Z1124⟩⟩,⟨⟨(R u7 Z341 7),Z1508,Z2579,Z3945⟩,⟨Z609,(R u101 (R u65 Z1692 65) 101),(R (R u120 Z2910 120) u128 128),Z4027⟩,⟨Z892,(R u37 (R u7 Z1974 7) 37),Z3439,Z4134⟩,⟨(R u71 Z1175 71),Z2330,Z3792,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 (R u27 Z1239 27) 57),Z2374,Z3879⟩,⟨Z459,Z1536,(R u120 Z2686 120),Z3969⟩,⟨(R u71 Z733 71),Z1824,(R u57 Z3106 57),Z4068⟩,⟨Z970,Z2138,Z3596,Z970⟩⟩,⟨⟨Z160,(R u28 (R u27 Z1344 27) 28),Z2437,Z3903⟩,⟨Z486,Z1562,Z2771,Z3989⟩,⟨Z788,(R u37 Z1880 37),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4091⟩,⟨Z1056,(R (R u43 Z2193 43) u59 59),Z3708,Z1056⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1476,(R u57 Z2493 57),Z3927⟩,⟨Z581,(R u28 Z1624 28),Z2806,Z4011⟩,⟨(R u65 Z849 65),(R u37 Z1912 37),Z3322,Z4114⟩,⟨(R u7 Z1137 7),(R u124 Z2263 124),Z3762,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1512,(R (R Z2589 u113 113) u122 122),Z3949⟩,⟨Z652,Z1724,(R u57 Z2917 57),(R Z4033 u127 127)⟩,⟨Z899,(R u101 (R u71 Z2000 71) 101),Z3469,Z4147⟩,⟨Z1194,Z2340,Z3830,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z1215 120),Z2348,Z3841⟩,⟨Z387,Z1517,(R Z2616 u59 59),(R Z3955 u115 115)⟩,⟨Z684,Z1732,(R u57 Z2927 57),Z4054⟩,⟨Z906,(R u120 Z2049 120),Z3534,Z4156⟩⟩,⟨⟨Z88,Z1288,Z2380,Z3884⟩,⟨Z472,Z1541,(R u120 Z2692 120),(R Z3975 u115 115)⟩,⟨(R u71 Z748 71),Z1855,(R u57 Z3118 57),(R Z4074 u115 115)⟩,⟨(R Z1017 u92 92),Z2154,Z3620,(R Z1017 u92 92)⟩⟩,⟨⟨Z184,(R u28 (R u27 Z1395 27) 28),Z2460,Z3910⟩,⟨(R u43 (R u27 Z512 27) 43),Z1581,Z2784,Z3997⟩,⟨Z797,(R u101 Z1892 101),Z3219,Z4100⟩,⟨Z1098,(R u43 Z2224 43),Z3716,Z1098⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1499 u89 89) u125 125),Z2548,(R Z3937 u127 127)⟩,⟨(R Z595 u92 92),(R (R Z1655 u92 92) u128 128),(R (R Z2858 u115 115) u127 127),Z4019⟩,⟨Z873,(R u101 Z1937 101),Z3339,Z4121⟩,⟨(R u71 Z1163 71),(R Z2271 u107 107),Z3780,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1222,Z2365,Z3868⟩,⟨(R (R Z436 u89 89) u105 105),Z1527,Z2647,Z3961⟩,⟨Z705,Z1761,(R u57 Z2952 57),Z4059⟩,⟨Z910,Z2059,Z3569,(R Z4167 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1331,Z2385,Z3896⟩,⟨Z478,Z1545,(R u37 Z2719 37),Z3981⟩,⟨Z758,Z1865,Z3179,Z4080⟩,⟨(R Z1022 u92 92),(R (R Z2164 u105 105) u122 122),Z3656,(R Z1022 u92 92)⟩⟩,⟨⟨Z189,(R u28 (R u27 Z1400 27) 28),Z2476,Z3916⟩,⟨Z546,(R (R Z1604 u91 91) u127 127),(R u120 Z2792 120),Z4002⟩,⟨Z803,(R u101 Z1899 101),(R Z3236 u59 59),Z4104⟩,⟨Z1111,(R u43 Z2230 43),Z3722,Z1111⟩⟩,⟨⟨(R u71 Z332 71),Z1505,Z2565,Z3941⟩,⟨Z599,(R u37 (R u1 Z1666 1) 37),(R (R u120 Z2906 120) u128 128),Z4023⟩,⟨Z880,(R u37 (R u7 Z1962 7) 37),Z3386,(R Z4130 u127 127)⟩,⟨(R u71 Z1171 71),(R u101 Z2311 101),Z3787,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z1227 120),Z2369,Z3876⟩,⟨Z453,Z1531,Z2663,Z3966⟩,⟨(R u7 Z722 7),(R (R Z1817 u107 107) u115 115),(R u57 Z2956 57),Z4065⟩,⟨(R u27 Z932 27),(R u57 (R u43 Z2076 43) 57),Z3578,(R u27 Z932 27)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1339 u89 89) u122 122),(R (R Z2433 u107 107) u127 127),Z3900⟩,⟨Z482,(R u27 Z1554 27),Z2753,Z3986⟩,⟨Z778,Z1869,Z3183,Z4086⟩,⟨Z1032,(R u43 Z2174 43),Z3670,Z1032⟩⟩,⟨⟨(R u7 Z306 7),Z1468,(R Z2486 u128 128),Z3922⟩,⟨(R u28 Z552 28),(R u28 Z1611 28),Z2796,Z4007⟩,⟨Z833,(R u37 Z1907 37),Z3274,(R Z4109 u115 115)⟩,⟨Z1126,Z2238,Z3758,Z1126⟩⟩,⟨⟨(R u7 Z343 7),Z1509,Z2580,Z3946⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2911 120) u128 128),Z4028⟩,⟨Z894,(R u101 (R u71 Z1988 71) 101),Z3449,(R Z4135 u115 115)⟩,⟨Z1182,Z2332,Z3820,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1242 57),Z2375,Z3880⟩,⟨Z460,Z1537,(R u124 Z2687 124),Z3970⟩,⟨(R u71 Z736 71),Z1825,(R u57 Z3111 57),Z4069⟩,⟨Z973,Z2139,Z3610,Z973⟩⟩,⟨⟨Z161,(R u28 (R u27 Z1346 27) 28),Z2443,Z3904⟩,⟨Z488,(R u27 Z1566 27),Z2772,Z3990⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4092⟩,⟨(R Z1072 u69 69),(R (R u43 Z2194 43) u59 59),Z3710,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1495 u89 89) u125 125),(R u57 Z2497 57),Z3928⟩,⟨Z583,Z1630,Z2817,(R Z4012 u115 115)⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1932 101),Z3327,Z4115⟩,⟨(R u7 Z1139 7),(R u124 Z2265 124),Z3763,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1513,(R (R Z2591 u113 113) u122 122),Z3950⟩,⟨Z664,Z1726,(R u57 Z2923 57),Z4050⟩,⟨Z901,Z2011,Z3477,(R Z4148 u115 115)⟩,⟨Z1196,Z2341,Z3833,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z1217 120),Z2356,Z3854⟩,⟨(R u1 Z389 1),Z1518,(R Z2618 u59 59),Z3958⟩,⟨Z685,Z1752,(R u57 Z2928 57),Z4055⟩,⟨Z907,(R u120 Z2051 120),Z3563,(R Z4157 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u28 Z1300 28),Z2381,Z3885⟩,⟨Z473,Z1542,(R u124 Z2693 124),Z3978⟩,⟨(R u71 Z749 71),Z1856,(R u57 Z3123 57),Z4077⟩,⟨(R Z1018 u92 92),Z2156,Z3652,(R Z1018 u92 92)⟩⟩,⟨⟨Z186,(R u28 (R u27 Z1396 27) 28),Z2465,Z3912⟩,⟨Z520,Z1582,Z2788,(R Z3998 u127 127)⟩,⟨Z798,(R u101 Z1895 101),(R Z3232 u59 59),(R Z4101 u127 127)⟩,⟨Z1102,(R u43 Z2225 43),Z3718,Z1102⟩⟩,⟨⟨(R u71 Z328 71),Z1500,Z2562,(R Z3938 u127 127)⟩,⟨(R Z596 u92 92),(R (R Z1657 u92 92) u128 128),(R u120 Z2888 120),Z4020⟩,⟨Z875,(R u101 Z1939 101),Z3352,(R Z4123 u115 115)⟩,⟨(R u71 Z1165 71),Z2276,Z3782,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z1223 120),Z2366,Z3873⟩,⟨Z440,Z1528,Z2650,Z3962⟩,⟨(R u7 Z710 7),Z1763,(R u57 Z2953 57),(R Z4060 u115 115)⟩,⟨Z913,(R u57 (R u43 Z2067 43) 57),Z3570,Z913⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u43 Z2388 43),Z3897⟩,⟨Z479,Z1547,(R u101 Z2729 101),Z3983⟩,⟨Z771,Z1866,Z3180,Z4082⟩,⟨Z1023,(R (R Z2166 u105 105) u122 122),Z3658,Z1023⟩⟩,⟨⟨Z190,(R u28 (R u27 Z1402 27) 28),Z2479,Z3918⟩,⟨Z547,(R (R Z1605 u91 91) u127 127),(R u120 Z2793 120),Z4003⟩,⟨Z804,(R u101 Z1901 101),(R Z3237 u59 59),Z4105⟩,⟨Z1115,(R u43 Z2232 43),Z3724,Z1115⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1506,Z2566,Z3942⟩,⟨Z602,(R u37 (R u1 Z1677 1) 37),(R (R u120 Z2907 120) u128 128),Z4024⟩,⟨Z882,(R u37 (R u7 Z1971 7) 37),Z3388,(R Z4131 u127 127)⟩,⟨(R u71 Z1172 71),(R (R Z2325 u105 105) u125 125),Z3789,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1228 120),Z2371,Z3877⟩,⟨Z456,Z1532,(R u124 (R u120 Z2684 120) 124),Z3967⟩,⟨(R u7 Z723 7),Z1818,(R u124 (R u123 Z3086 123) 124),Z4066⟩,⟨(R u27 Z935 27),(R u57 (R u43 Z2080 43) 57),Z3579,(R u27 Z935 27)⟩⟩,⟨⟨Z141,(R (R Z1340 u92 92) u122 122),(R (R Z2434 u107 107) u127 127),Z3901⟩,⟨Z483,Z1557,Z2758,Z3987⟩,⟨Z779,(R u37 Z1873 37),Z3184,Z4089⟩,⟨Z1051,(R u43 Z2183 43),Z3689,Z1051⟩⟩,⟨⟨(R u7 Z315 7),Z1469,(R Z2487 u128 128),Z3925⟩,⟨(R u28 Z558 28),(R u28 Z1618 28),Z2797,Z4008⟩,⟨(R u65 Z840 65),(R u37 Z1908 37),Z3319,Z4112⟩,⟨Z1128,Z2241,Z3759,Z1128⟩⟩,⟨⟨(R u71 Z362 71),Z1510,Z2583,Z3947⟩,⟨Z626,Z1712,(R u57 Z2915 57),(R Z4029 u115 115)⟩,⟨Z895,(R u101 (R u71 Z1997 71) 101),Z3454,Z4138⟩,⟨Z1184,Z2333,Z3823,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 (R u27 Z1248 27) 57),Z2376,Z3881⟩,⟨Z467,Z1538,(R u124 Z2688 124),Z3971⟩,⟨(R u71 Z739 71),Z1839,(R u57 Z3112 57),Z4070⟩,⟨Z993,Z2140,Z3613,Z993⟩⟩,⟨⟨Z162,(R u28 (R u27 Z1347 27) 28),Z2456,Z3907⟩,⟨Z493,(R u27 Z1571 27),(R u120 Z2780 120),Z3992⟩,⟨Z794,(R u101 Z1889 101),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4093 u115 115)⟩,⟨(R Z1073 u69 69),(R (R u43 Z2195 43) u59 59),Z3712,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1496 u89 89) u125 125),(R u57 Z2499 57),(R Z3930 u115 115)⟩,⟨Z587,Z1646,Z2824,Z4015⟩,⟨Z864,(R u101 Z1933 101),Z3328,Z4118⟩,⟨(R u7 Z1148 7),(R u124 Z2266 124),Z3775,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1514,Z2604,Z3951⟩,⟨Z671,Z1727,(R u57 Z2924 57),Z4051⟩,⟨Z903,Z2022,Z3479,Z4151⟩,⟨Z1199,Z2342,Z3835,Z1199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717780 ok1717780)
