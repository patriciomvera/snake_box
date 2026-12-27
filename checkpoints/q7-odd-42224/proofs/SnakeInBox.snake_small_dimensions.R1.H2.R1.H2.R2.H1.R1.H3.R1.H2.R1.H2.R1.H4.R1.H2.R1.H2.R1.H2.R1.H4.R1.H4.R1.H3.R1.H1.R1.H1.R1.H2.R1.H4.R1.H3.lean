import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3506547) (lf 141839281831940) (lf 141839281831940)) (lf 10920940892388331929636) (lf 15436792007) (lf 139104127639725)) (node (lf 3288473609) (lf 8781505959783715651750) (lf 48933972369477) (lf 7852433461)) (node (lf 14563877001) (lf 12282405033) (lf 16980336797) (lf 3227927)) (node (lf 123708011454609) (lf 35738356244535) (lf 1062975421309026468) (lf 3162439))) (node (node (node (lf 13221601413) (lf 102264782405656) (lf 13221601413) (lf 13221601413)) (lf 102816082665643) (lf 8560262142083443769540) (lf 16040943847)) (node (lf 46730922074131) (lf 12953460909) (lf 52232775720983) (lf 1007675)) (node (lf 1286173) (lf 94905178124557991190806554) (lf 1135030265628426396) (lf 3522845)) (node (lf 55528894275619) (lf 106115691372703) (lf 9076870068535266394310) (lf 3342675))) (node (node (node (lf 9740205152083120300036) (lf 1753174) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 90671650296583557193433100) (lf 15906513101) (lf 974965)) (node (lf 117110136283283) (lf 12550840499) (lf 48934106505241) (lf 1024097)) (node (lf 10805829783) (lf 68723570860085) (lf 12986944728738332016672) (lf 3309867)) (node (lf 125905424130181) (lf 106115557105825) (lf 15638257833) (lf 3490139))) (node (node (lf 95117487743109) (lf 7449485359) (lf 15101206673) (lf 2056439)) (node (lf 118208171548823) (lf 12685058213) (lf 977398781112287384) (lf 3482023)) (node (lf 53328528777233) (lf 139100906021045) (lf 15772475619) (lf 3408183)) (node (lf 10847144907794660253730) (lf 125908377215173) (lf 9224444023324234498218) (lf 3359079)))) (node (node (node (node (lf 10872832132) (lf 3187075) (lf 10872832132) (lf 10872832132)) (lf 11879653543) (lf 48933166964745) (lf 16980484301)) (node (lf 14026940557) (lf 35737416605737) (lf 12544182333624451366932) (lf 974903)) (node (lf 32437539397651) (lf 12282306713) (lf 16980385997) (lf 3408153)) (node (lf 87650737709102135901454371) (lf 4362592287) (lf 61029808136231) (lf 3342663))) (node (node (node (lf 1122313) (lf 1409068) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 8560262142083443769480) (lf 16040960233)) (node (lf 29139004497941) (lf 12953460881) (lf 103367511405016791359471638) (lf 16980598971)) (node (lf 10478020867438799962132) (lf 138001260044443) (lf 6510338079) (lf 3359011)) (node (lf 29139809902597) (lf 860289795624386718) (lf 9076870068535266164902) (lf 3473749))) (node (node (node (lf 110512261177481) (lf 1884262) (lf 110512261177481) (lf 110512261177481)) (lf 130304007577771) (lf 1941709) (lf 958515)) (node (lf 99516339626117) (lf 12282388643) (lf 53332287234073) (lf 3195139)) (node (lf 12819095703) (lf 35738221977645) (lf 15101272225) (lf 3440941)) (node (lf 125906229436549) (lf 46734412161093) (lf 128108474212521) (lf 3318163))) (node (node (lf 918820095555379332) (lf 7449468967) (lf 6107603027) (lf 2056419)) (node (lf 118209782210711) (lf 1499191) (lf 12765696389844703002650) (lf 3383707)) (node (lf 87046201075363972919787536) (lf 106115557138605) (lf 57731139264581) (lf 3522871)) (node (lf 127005875298467) (lf 125908377182341) (lf 68726792478765) (lf 3539303)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 1400875) (lf 99135754491495030974873608) (lf 139104127590573)) (node (lf 7674638256168252833928) (lf 11215908654132681342992) (lf 12544308436063486509076) (lf 16577781975)) (node (lf 102815008792731) (lf 12953395353) (lf 14295867549) (lf 3162395)) (node (lf 11476983971) (lf 4228341807) (lf 108203214782563847118569510) (lf 3162443))) (node (node (node (lf 22541666164741) (lf 1490998) (lf 22541666164741) (lf 22541666164741)) (lf 1053944579064422562) (lf 1925325) (lf 15906709681)) (node (lf 46732801155093) (lf 3959857203) (lf 9076770979996205891734) (lf 14020088513050675347516)) (node (lf 10805813403) (lf 9224227824150619963546) (lf 123710025195735) (lf 3227943)) (node (lf 55528894341157) (lf 4362592289) (lf 57731273498665) (lf 3408215))) (node (node (lf 900812294652502148) (lf 130303739076749) (lf 53331750363153) (lf 974899)) (node (lf 1237015) (lf 1482805) (lf 123709622509769) (lf 3293443)) (node (lf 1318945) (lf 68723570810925) (lf 7181475939) (lf 3309873)) (node (lf 1368103) (lf 55530236715013) (lf 7315742763) (lf 3195235))) (node (node (lf 1302673) (lf 11879702695) (lf 12470404365078758055954) (lf 1859763)) (node (lf 10330320810210796666888) (lf 11437512784544503578646) (lf 1794203) (lf 3211535)) (node (lf 123705863954585) (lf 139101174472877) (lf 107598382910851810972958756) (lf 3473723)) (node (lf 1384489) (lf 1630279) (lf 68726792233005) (lf 3309933)))) (node (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (lf 32438747488291) (lf 114912455614661) (lf 1957999)) (node (lf 10403111059) (lf 12953460911) (lf 14564368533) (lf 1024123)) (node (lf 120409073901723) (lf 34638576050203) (lf 1008926177527169180) (lf 3326235)) (node (lf 24741763391523) (lf 106115691405495) (lf 131407143526567) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 1572928) (lf 40133852274697) (lf 40133852274697)) (lf 59926403964965) (lf 7315497029) (lf 1071986469257216176)) (node (lf 46732801122309) (lf 3691405347) (lf 53332287348821) (lf 909407)) (node (lf 2214846487) (lf 35738222026805) (lf 123160269373598) (lf 3424553)) (node (lf 125905692565667) (lf 12953575601) (lf 15638257893) (lf 3539287))) (node (node (lf 24740957888517) (lf 8707709976289488437388) (lf 15101206733) (lf 811091)) (node (lf 47832446984211) (lf 11363716796102272647188) (lf 123709622493337) (lf 3416479)) (node (lf 18143888220177) (lf 106115557187757) (lf 13060772241828668530722) (lf 3473717)) (node (lf 56628003282983) (lf 11953940561512800755716) (lf 16846266603) (lf 3424613))) (node (node (lf 1187857) (lf 16040452267) (lf 14698602707) (lf 8389566549)) (node (lf 10330573015638421438472) (lf 12819292311) (lf 16980386011) (lf 3326223)) (node (lf 123708011454621) (lf 139100905906333) (lf 130307497435301) (lf 3408193)) (node (lf 57727649128487) (lf 179227241136199) (lf 16980484331) (lf 3482023))))) (node (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (lf 10920940888539839889416) (lf 1646665) (lf 16980484325)) (node (lf 3288604689) (lf 1450033) (lf 46734814781461) (lf 2023543)) (node (lf 7969714099905612644488) (lf 12282405017) (lf 15101239501) (lf 3277079)) (node (lf 8264866511433774596240) (lf 4362592315) (lf 1062977070777794724) (lf 3211591))) (node (node (node (lf 11074183301) (lf 1245208) (lf 11074183301) (lf 11074183301)) (lf 129204361732267) (lf 7969930299079227113608) (lf 16040943791)) (node (lf 29139004465171) (lf 11879686289) (lf 52232641470487) (lf 8255135803)) (node (lf 18143888236565) (lf 105015911276699) (lf 1826911) (lf 3178785)) (node (lf 29140078370853) (lf 105015911309487) (lf 9076870068535266394278) (lf 3375445))) (node (node (node (lf 110510650499205) (lf 1835104) (lf 110510650499205) (lf 110510650499205)) (lf 90673421238059478307651620) (lf 1679557) (lf 1007733)) (node (lf 86321931657349) (lf 12148170915) (lf 53332287332425) (lf 1024065)) (node (lf 10671579287) (lf 33539064438813) (lf 15101321425) (lf 3326251)) (node (lf 99517413499013) (lf 12953460897) (lf 128108608430249) (lf 3211615))) (node (node (lf 95118293082253) (lf 3154468903) (lf 1008921229187940496) (lf 2023651)) (node (lf 118209782161559) (lf 12685058197) (lf 1008925627771322520) (lf 3514795)) (node (lf 35736342700049) (lf 103916399599773) (lf 15504007331) (lf 3424567)) (node (lf 100617059377319) (lf 125907571875973) (lf 1941613) (lf 3408231)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 15637749927) (lf 48933166948361) (lf 16980484269)) (node (lf 10805715081) (lf 26941055115281) (lf 12544308436063486623764) (lf 7986798679)) (node (lf 50031738724379) (lf 12953493673) (lf 15101173917) (lf 3424537)) (node (lf 11208532131) (lf 34638576148527) (lf 108203214782563847118798918) (lf 3408201))) (node (node (node (lf 13745036271621) (lf 116560312827956) (lf 13745036271621) (lf 13745036271621)) (lf 129205167022243) (lf 8560262142083443753096) (lf 16040960209)) (node (lf 46731190542357) (lf 7084346957107568115856) (lf 9076798002144061571270) (lf 16846250171)) (node (lf 10478020865789331144716) (lf 7010609527555859234970) (lf 6376087639) (lf 3391779)) (node (lf 55528894308389) (lf 1581121) (lf 9076870067985174806694) (lf 3490133))) (node (node (node (lf 110512261243017) (lf 2064508) (lf 110512261243017) (lf 110512261243017)) (lf 103915460059301) (lf 1679501) (lf 1007735)) (node (lf 117110136348821) (lf 12282388627) (lf 12691792317210438467608) (lf 3227907)) (node (lf 14966579351) (lf 35738221977629) (lf 15101206689) (lf 3457325)) (node (lf 6641602578041397330052) (lf 55530505183301) (lf 15638012073) (lf 3342687))) (node (node (lf 918828891648401540) (lf 7449600047) (lf 5704933395) (lf 2056403)) (node (lf 819742003801809042) (lf 34638307581975) (lf 1827035) (lf 3178761)) (node (lf 88521357631641) (lf 106115557138589) (lf 59930162520101) (lf 3359035)) (node (lf 819750800968704162) (lf 954875284611965060) (lf 68726792429645) (lf 3178857)))) (node (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (lf 32438747504683) (lf 99135754527523827993837576) (lf 130307497500845)) (node (lf 1812127763) (lf 106114751783085) (lf 14564368595) (lf 16577781943)) (node (lf 102814874558611) (lf 105565331554456) (lf 16980287645) (lf 3195163)) (node (lf 12013854883) (lf 4228341791) (lf 131407277777095) (lf 3195211))) (node (node (node (lf 40133852209157) (lf 117660227125306) (lf 40133852209157) (lf 40133852209157)) (lf 1417261) (lf 1925339) (lf 15906513073)) (node (lf 29139004465157) (lf 3557187619) (lf 9076798002144061472918) (lf 16980484285)) (node (lf 10537361557) (lf 9224218816401005428890) (lf 123710025195679) (lf 3309863)) (node (lf 55528357404677) (lf 4362575921) (lf 57731273269289) (lf 3424599))) (node (node (lf 1155085) (lf 6936768500368374268044) (lf 1513262256791060496) (lf 1007715)) (node (lf 30238247673875) (lf 11363464594523139899412) (lf 123709622509721) (lf 3326211)) (node (lf 18144022470681) (lf 68723570810909) (lf 6778806307) (lf 3375413)) (node (lf 30239321546787) (lf 55531042086981) (lf 7449960491) (lf 3228003))) (node (node (lf 1433745) (lf 16040468655) (lf 14430150867) (lf 1728691)) (node (lf 10330573015638421454868) (lf 11437512780695877238806) (lf 14967070931) (lf 3244303)) (node (lf 123708011454623) (lf 139101174472861) (lf 107598678058756990325784612) (lf 3506491)) (node (lf 22542605918217) (lf 56630687899719) (lf 13429720636300764741676) (lf 3211631)))) (node (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 10994736874783114616866) (lf 119311039013063) (lf 7449960551)) (node (lf 7748434236364146507923) (lf 106114751766697) (lf 14295802005) (lf 8389615675)) (node (lf 120409073868947) (lf 94905178124558541550665770) (lf 1135030266031145116) (lf 3375389)) (node (lf 29139809902627) (lf 106115691405487) (lf 135805726941383) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 138551351017536) (lf 40134926016521) (lf 40134926016521)) (lf 59926403964941) (lf 7315496973) (lf 130857723101360)) (node (lf 86321931657363) (lf 3691405331) (lf 48934106603593) (lf 909375)) (node (lf 4228128799) (lf 35738222026797) (lf 122610177982622) (lf 3457321)) (node (lf 125906229436579) (lf 12953575585) (lf 128108608659657) (lf 3227993))) (node (node (lf 42333143932933) (lf 1433647) (lf 15101206729) (lf 811059)) (node (lf 10256777031044749778962) (lf 93091568025196665124454420) (lf 119311307448473) (lf 3424517)) (node (lf 35736342732825) (lf 106115557187741) (lf 15504023779) (lf 3506485)) (node (lf 56628540153895) (lf 117111747322053) (lf 15906726059) (lf 3457381))) (node (node (lf 2214731789) (lf 12819226791) (lf 14430134419) (lf 8389566517)) (node (lf 10805780631) (lf 12282290327) (lf 15101288605) (lf 3490065)) (node (lf 106113677861009) (lf 7084401006900703232156) (lf 1062977070778040516) (lf 3440961)) (node (lf 57727112241161) (lf 127008023060679) (lf 15906726061) (lf 3359091))))) (node (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (lf 10920940892388331929608) (lf 40136939708425) (lf 15906676941)) (node (lf 5436088337) (lf 26941189365801) (lf 48933972254741) (lf 974951)) (node (lf 1269787) (lf 12953510057) (lf 16980386005) (lf 3326231)) (node (lf 2617548835) (lf 4362592311) (lf 1892455) (lf 3227975))) (node (node (node (lf 13221666949) (lf 1277980) (lf 13221666949) (lf 13221666949)) (lf 102815948431523) (lf 8560226109437932765320) (lf 16040911023)) (node (lf 46731190509587) (lf 12953460905) (lf 103367511432038939215151174) (lf 16980599019)) (node (lf 18143888236557) (lf 105015911211163) (lf 6510338139) (lf 3244321)) (node (lf 24741763391493) (lf 105015911309471) (lf 8781695141208057757862) (lf 3391829))) (node (node (node (lf 110511187370117) (lf 138553498501216) (lf 110511187370117) (lf 110511187370117)) (lf 90673421238059478307602444) (lf 15906480325) (lf 958563)) (node (lf 99516339658901) (lf 12148170899) (lf 53332287332377) (lf 794689)) (node (lf 12819095707) (lf 68723570860077) (lf 15101321377) (lf 3375405)) (node (lf 125906229502117) (lf 869299194305052832) (lf 15638241481) (lf 3244383))) (node (node (lf 95118293049477) (lf 7449468971) (lf 1728595) (lf 2023635)) (node (lf 118208171532435) (lf 12148056213) (lf 1794139) (lf 3522821)) (node (lf 53328528744465) (lf 139100906021037) (lf 15772442787) (lf 3473719)) (node (lf 127005338443943) (lf 125908377247941) (lf 68726792478821) (lf 3424615)))) (node (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (lf 15637749925) (lf 57729259970569) (lf 15906480301)) (node (lf 11879456905) (lf 35737416605713) (lf 102762974708232082422267924) (lf 7986798647)) (node (lf 10404368998033204142098) (lf 12953493657) (lf 16980385949) (lf 3490073)) (node (lf 11476967587) (lf 34638576148511) (lf 108203214782563847118798886) (lf 3457353))) (node (node (node (lf 22541129293829) (lf 1474612) (lf 22541129293829) (lf 22541129293829)) (lf 837765199746654370) (lf 181426532859980) (lf 16040960177)) (node (lf 29138736029701) (lf 1466419) (lf 8191327264458147414166) (lf 16846119099)) (node (lf 10478020867438799912972) (lf 9224227824150620029098) (lf 6376054815) (lf 3457315)) (node (lf 55528088969221) (lf 4362592317) (lf 1908841) (lf 3539285))) (node (node (lf 756688309946753156) (lf 130303739125901) (lf 15906480269) (lf 974947)) (node (lf 117110136283269) (lf 12550824099) (lf 123709622509781) (lf 3252619)) (node (lf 14966841503) (lf 68723839311925) (lf 1013431976446263456) (lf 3522861)) (node (lf 8412490009117514285188) (lf 55531042054213) (lf 1049465172316979368) (lf 3408225))) (node (node (lf 918828892453707908) (lf 91277957943850287122169894) (lf 6107619411) (lf 2056371)) (node (lf 963870386419859607) (lf 11437260579116744491030) (lf 1794259) (lf 3227913)) (node (lf 106113677910173) (lf 139101174472885) (lf 107598678076773038304280644) (lf 3391803)) (node (lf 1035923583082487970) (lf 1026932878649892996) (lf 68726792429613) (lf 3211625)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3473789) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 32438613270563) (lf 99135754527527676485877768) (lf 139104127393965)) (node (lf 82814444134824463330082835) (lf 11879702701) (lf 14295916741) (lf 16577650871)) (node (lf 120409073885339) (lf 100067639099544) (lf 16980222109) (lf 3244315)) (node (lf 8338730055520019054755) (lf 4228309039) (lf 128108608413863) (lf 3244363))) (node (node (node (lf 40134925950981) (lf 1523770) (lf 40134925950981) (lf 40134925950981)) (lf 26941055131685) (lf 15705260236) (lf 130857723298000)) (node (lf 46731190509573) (lf 3557187603) (lf 9076798001593970114710) (lf 139105000063164)) (node (lf 10537361549) (lf 9224227823600260169882) (lf 123710025162911) (lf 3375401)) (node (lf 55528894275589) (lf 11806208975238779502624) (lf 57731139051561) (lf 3473751))) (node (node (lf 24740152582149) (lf 8707709976289488486564) (lf 123709085556937) (lf 1007699)) (node (lf 30238650343447) (lf 11363716799950764785700) (lf 119311441666201) (lf 3350935)) (node (lf 35736342749213) (lf 68723570745373) (lf 7181492323) (lf 3391797)) (node (lf 56627600613411) (lf 46734412128261) (lf 16040960235) (lf 3375461))) (node (node (lf 1433759) (lf 11745452199) (lf 14698586323) (lf 1126035161941164210)) (node (lf 10330573011789929414664) (lf 11437512784544503480342) (lf 16846151899) (lf 3260687)) (node (lf 106113677893785) (lf 139100905971885) (lf 107598678076771388835266596) (lf 3350935)) (node (lf 57727112241189) (lf 179226167279687) (lf 13429788191944845393964) (lf 3285391)))) (node (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (lf 10994736881380318601250) (lf 119310502109321) (lf 7449927727)) (node (lf 1220629) (lf 11879686313) (lf 972894631594852500) (lf 1007723)) (node (lf 981871590655615122) (lf 94905178124558541550665754) (lf 1135030266031079580) (lf 3391773)) (node (lf 55528088969251) (lf 106115691405471) (lf 131407143297191) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 1638472) (lf 40134926082057) (lf 40134926082057)) (lf 59927477723173) (lf 14027432133) (lf 130857454665904)) (node (lf 117108257235091) (lf 3959840803) (lf 48934106603545) (lf 778303)) (node (lf 2080595991) (lf 33539064504365) (lf 1843297) (lf 3506473)) (node (lf 125905692598437) (lf 12953559217) (lf 128108608659625) (lf 3342681))) (node (node (lf 42334217805837) (lf 3288719399) (lf 123709085524113) (lf 679987)) (node (lf 10256777044239291965458) (lf 11363716799950764670996) (lf 123709622395033) (lf 3449251)) (node (lf 53328528777241) (lf 139101174472891) (lf 15772459235) (lf 3522869)) (node (lf 56628540137507) (lf 125907840344261) (lf 16846282987) (lf 3506533))) (node (node (lf 3288473613) (lf 16040452263) (lf 14698569875) (lf 7852564565)) (node (lf 119307280490633) (lf 9076653868811560468630) (lf 16980336853) (lf 3358995)) (node (lf 123705863905425) (lf 9298010295745849426076) (lf 1062977070778040484) (lf 3547567)) (node (lf 57727112224777) (lf 14362935495) (lf 139104127639781) (lf 3391859))))) (node (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 10920940892388331913224) (lf 44535120453641) (lf 15906676909)) (node (lf 82209907429036952849055752) (lf 35737416622125) (lf 12544308436063486623812) (lf 974935)) (node (lf 32437673631771) (lf 12953510041) (lf 15101239453) (lf 3375385)) (node (lf 2886000675) (lf 4362592303) (lf 61029808365607) (lf 3260743))) (node (node (node (lf 13221798021) (lf 1376296) (lf 13221798021) (lf 13221798021)) (lf 129205167038635) (lf 8560262138234951729288) (lf 131407344877742)) (node (lf 46732801122323) (lf 11879653521) (lf 103367511432038939215151126) (lf 16980599003)) (node (lf 85835946946058649289785356) (lf 102816351084699) (lf 6510338135) (lf 3277089)) (node (lf 55528357437477) (lf 864796144030826654) (lf 9076843046387410583718) (lf 3424597))) (node (node (node (lf 110511187435657) (lf 1867876) (lf 110511187435657) (lf 110511187435657)) (lf 97318390292645) (lf 13758931085) (lf 958547)) (node (lf 117108257235077) (lf 12550856883) (lf 48933972287513) (lf 3187075)) (node (lf 14966579355) (lf 68723570860061) (lf 15101272273) (lf 3391789)) (node (lf 125905692565637) (lf 1613893) (lf 15638241449) (lf 3277151))) (node (node (lf 112711552966797) (lf 4228243495) (lf 5839167571) (lf 2023603)) (node (lf 118209782145171) (lf 846776247694688404) (lf 6376087579) (lf 3547567)) (node (lf 87046201075363972919820304) (lf 139100906021021) (lf 1876069) (lf 3506487)) (node (lf 127005875314855) (lf 125907840311429) (lf 59930565189677) (lf 3457383)))) (node (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 57730333745161) (lf 139104127590605)) (node (lf 14027202705) (lf 35737416572945) (lf 12544308434414017740820) (lf 7986667575)) (node (lf 87421711769747) (lf 12148088985) (lf 16980287693) (lf 3522841)) (node (lf 12013838499) (lf 4228341815) (lf 108203214755541699262988326) (lf 3490121))) (node (node (node (lf 40133315338245) (lf 102266795671606) (lf 40133315338245) (lf 40133315338245)) (lf 1053937981860438178) (lf 1794253) (lf 15906709713)) (node (lf 46730922074117) (lf 3691421747) (lf 9076798002144061571222) (lf 2072701)) (node (lf 88521223397517) (lf 9224227824150620029082) (lf 12913153249393756520478) (lf 3211559)) (node (lf 29140078338053) (lf 4362592305) (lf 57731273498697) (lf 3359063))) (node (node (lf 900803498022609028) (lf 103915728511141) (lf 1712209) (lf 974931)) (node (lf 7822122132367603810436) (lf 12550824083) (lf 119311441764553) (lf 3285391)) (node (lf 8191210140627843104918) (lf 33538661785629) (lf 6913040483) (lf 3359023)) (node (lf 8412526037914533249156) (lf 46734143692805) (lf 1925227) (lf 3514795))) (node (node (lf 148437157003280) (lf 11879702699) (lf 5839151123) (lf 1859795)) (node (lf 1253401) (lf 11437512784544503578662) (lf 2056411) (lf 3162383)) (node (lf 106113677910169) (lf 106115557073053) (lf 107598678076773038304280612) (lf 3440955)) (node (lf 1035927981531652258) (lf 1026937276964839556) (lf 59930162339885) (lf 3228009)))) (node (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (lf 58827831877675) (lf 99135754527527676485861384) (lf 9298226494919463764140)) (node (lf 10403094675) (lf 11879702697) (lf 14564368581) (lf 2056315)) (node (lf 102815008776339) (lf 105565197238424) (lf 1135030266031145164) (lf 3293467)) (node (lf 1351717) (lf 4228309023) (lf 131407143526599) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 138550948364346) (lf 22541666230281) (lf 22541666230281)) (lf 59926672416811) (lf 5436448837) (lf 130857723297968)) (node (lf 46732801187861) (lf 3959873587) (lf 1777753) (lf 1007727)) (node (lf 6936696433977169445004) (lf 1548349) (lf 123160269373654) (lf 3408169)) (node (lf 99517413499043) (lf 106115691421873) (lf 1621353597059760200) (lf 3490135))) (node (node (lf 24740957921293) (lf 8707709976289488486540) (lf 14027432137) (lf 1007667)) (node (lf 47832447000599) (lf 11363716799950764785684) (lf 123709622493385) (lf 3391749)) (node (lf 35736342749209) (lf 106115557187765) (lf 6913024035) (lf 3424565)) (node (lf 30239724216359) (lf 55531042021381) (lf 15906726115) (lf 3391845))) (node (node (lf 11678236816) (lf 12819226795) (lf 14295916691) (lf 8389566565)) (node (lf 10330573015638421454856) (lf 12282388647) (lf 15101288661) (lf 3293455)) (node (lf 106113677893777) (lf 139100905971869) (lf 107598678076773038304034852) (lf 3375425)) (node (lf 26940786663433) (lf 179227241021511) (lf 15906726117) (lf 3309935)))) (node (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (lf 96218878664867) (lf 128107668906121) (lf 1648378493627318318)) (node (lf 15944596496403) (lf 106114751766673) (lf 1761367) (lf 1007707)) (node (lf 981886983818403986) (lf 94905178115550791936065562) (lf 1135026967093543068) (lf 3490077)) (node (lf 29140078338083) (lf 106115691372719) (lf 135805189808295) (lf 3211601))) (node (node (node (lf 9740205143287027277828) (lf 1736788) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 59926403915789) (lf 1712333) (lf 129757943038128)) (node (lf 99516339626131) (lf 12282405043) (lf 53332287348761) (lf 14093861976347205419070)) (node (lf 4228112407) (lf 33539064504349) (lf 6510338081) (lf 3522857)) (node (lf 125906229469349) (lf 12953559201) (lf 15638257865) (lf 3359067))) (node (node (lf 86321394720901) (lf 4228259887) (lf 14027399313) (lf 111830139851395718072385586)) (node (lf 87421443301523) (lf 12685058227) (lf 1008925627905638552) (lf 3457285)) (node (lf 35736342732817) (lf 103916399665325) (lf 15369789603) (lf 3359031)) (node (lf 56628540203047) (lf 112713432342661) (lf 16040943787) (lf 3539301))) (node (node (lf 2214731785) (lf 16040583343) (lf 1744981) (lf 7852564533)) (node (lf 14563942553) (lf 12953510069) (lf 14698586269) (lf 3211543)) (node (lf 123708011454617) (lf 1564735) (lf 1044961022799544484) (lf 3178821)) (node (lf 10920688686960707141640) (lf 15436677319) (lf 130307900350637) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x157c0ca49a58cb60b62375c81b0dd50a56151829500ed1fce355832c8d97043400086cb0e291e4e216861f0f26202c3f948c391860b5a4d1c4490896095a4d0c0e30959267616383631339267e163899d8d56089c196499b887e112431d49998c0e160a4cbc2a908c218ea4cac1930ce914b6296852b112d264e2418486932301bc37788090e451fd630381bd0b051bd60398071075112ce0708535095b12b433284b286631fd437a432b866219b4195487d854205dc43e498f855e24324c6c4f1131604dc03288d4931713bc278832e90fb117c43e498982a20f124c3c1210a3d261616c89838e760802241c659090615ca4c0c467091525fe31e863f089225f62ea843492f713b427584aa92f3110c21f842092ef0e841cf807692eb253436e82d492e70abc43f4851886221424b5c96b0ae925c6163835b065d25be23384a88a4317142bd451b8a4210bc28d496d8ca2193c4ae496b878e10aa4b4c55b0aba189a4b3c5df045d25960e0857c92c70ac41a082da92c3035c07a495f81a603d2376c8050dd923fe33586b509da23fa4aec2d712b722142454959889601a23cdc79b0859221e160835f05cd1d5633d84c5016203e4443875492af153c2d8890b126a15ba4aac0f911120b5a4a9c2b106720b5a48fc681123d254615782f2929f127433982e6929b19dc32b865b0d621f6c2b745558aaa155c42a494b8cf2122a4a4c6550915251e1578900928b03540698860928706ac499c2af05b121b61a0886c8f4b0f3449947558eaa1e944a0c2d911871974245473b91861cea472c6790d622394245492181ae1a3c1784815853e0a4c03b47db902a1f6a387c4c912411c2e403870a8dcf1b9c38746f18de201ba426c88901f11ba6374868f01ae2132370c6e10e751ce64038738927f0714173493d888e160249dc5b90af924e605589208f2b1e542164937910e1e9249ac7d70e6d24ce2a7856c9263038c258492f816e24aa496c5730cb21232495c4c3124d24a61e688bc924f0f34244492182ba2482492c3c70911248e2638921807a03e248fc0b109192476152863e8f2f172c31f46cf885a1b3c3cb491b80ce096248cc1d707160bba48bc275032208c2386c7cf0e1924562ae88568eaf0f8c2bf46dd8eae1d6436e86e110261f6c489c6b10ca615ba488c33d056221fa3fdc1710ff5243e2ad869107f616ec2d3490d8d1a076c177490b8b62076c100490983b616cc10149078d6a110c47049058d0202c416e47af90361eba481c2c707320cba480c67b06a20b5247fc4490bb610d204bc09711fb13c408e48fb8ab60f842dd857e91f317e431a48f78c4215842d048f58a6211e425548f390ca203214bc29700ed23c62fb855d0af5031e063849c8f230aa414c80768d8f1b1c3c8842c91df0ac419c82d491db202c36448eb8d420c6a474c85f05a9239e41681ab108d239640987a7900e1e9a471c689071e0bc21d2c3a300ee04441d2832e874708841d1402b805a00ac41348c787c215ea187c3fb096900ae015830f104522ee2af857c91271e4c216471f86be0cba1d1c3a306591b8e371871e8db30894199434d8736231a187c30f005e20f4006800f00fe0204455882d061220c4157834d05a61d5436c877911250d361a68349109620a436288430b9622ea10ec241048a174410e48b7848a22dc3d348e18d4a1a9c21a48df910a123246ec6c31095236e112825491b31b1442148d7910a0b6a46ac2cf059a0022469c82d0d0220fa468c55b0af51c76408871c919f180c2be48cd853a182c31f48bb8c160a7445d47878fea1e1a465c3fb0d2212c240ac7f91029232642f8572918f0e7403b48c58fb61fe43d448c38dc21d62390c6e70e41230640a874b8ff21d2a3ebc8110fad20de1aa8343106d22fe30586b4884f10a4213843d07dd02f6337855f017a127245ec467091922ee22d863e91730d4c358471390161c4a3a3c8110e8d22de4038748916b184435a48b389221de2458c2c1066522be26e8842915b209c455c311107102f605e8008915309142ba87490fb3201c3ec48a7854a18da452c30f104d228e26a884091430a9431e43818702219a44fc4430af5227622185809137219439a489981e61d7e3af881b0e0d225e037842d0de22256405879291270e141da481988e612c23f2c8070fc91da637387688287206c40c4099828602640754891903e1d8e40387628f67207c40387b2911f076c2c6475d8dce1d72446c4730955222e07a88898eaa221e4088708910b1eac3ad47fb82fa01da375c7fb0cbd010603780410dde2024375488381960b9a440c06304b11be63c486d580de1b5437c487f83460b5243ec063012121ee1a8887983620b5206fc0df013507be0c881ee90ef0f1c24648758c0e07142be487383560b52438c2b10d620b5c437c84f10251eae37187aa90db0ac416b486b84b2095c0c68230901f204440748698d1a153c0d381db0ade16343ea87e190361f82433c68d0512076c1da82ef0eee219640d875e839b000c00381cc90c704b409480590212041c430c00100de1b2440586f08d9b0004365c6cd0d95217e3ac885d8ff21f6a42dc2af05ad216640887a490af13e4284843490ab000421686cb100a1e52429c36d0d692146219851e909f1b743ab484d8ebe0bc2248c8110ea90c961b1832504ad122624486470921) (ReplayFast.packedGroup 6 0x1a7e538857a8d3b1a7434f4a7f88ce129234fc69f112d29f62b0867494f719642ba49e78162279a53cc63f0c6a09cc3134a7781521c3a4b4c63f0c6a09cc4b449df8356277a53ac65d0c9e2832539c44314e3009c1f54873855e21ca537c885125529b635286b48ebf0bcc3af80f494d7119c24584a510b21ec2534c0b110052316462848693db02c44f64a67926e03ca532c6eb0ea5298e286837a94c305740794a5f8c061ad448386690af529763bd83b4837306e40e38008919f171c4674a5b8c9e119c235858f0d921e0c1fa4a598cfa0f342da892b118a15da153c275054d295e33f81b505b10a9e0c8822e852f0a9c14b4a55855e0e1417849ed8cfa06ac4f6865b0cb2237c16c49ed8cfa06ac4f64a5388b610aa528c1db121a1644527c74f0ec9064e0c981ea8f93110c3e44a238bce288a526c46d08de2152525c2c905960022524c2b905761b22523c1a71216255c39a8649136d29161f0857f0cde127243fc87f03461d64370890894870dbc1e24a41807a16cc34681db121220441798205034a28fe1458944947b17b44ee4a3b84fa07aa51cc93701e928de2b68659090d28d618e809306360c742e8810d0e321e6a519c0ab02b6248a518c0e708f6232a45ec4bd11791cb639687a8945f0b141618008945b041c0a98128929713144a5438d871a0e2c36f4a2b88fa0b1433a4a2980ba225a274c10b09d1289e30c8634944b204c3d3848891030a7c4404a238aa22772510c6230c7509a61348261040104e609c80f4943f15442b64919856e2462501c2b701aa280a50ec7950aa61b3250dc0d107e212d250cc5bf142f1a4c2b181e90b451d463eb885907ae06b44964321871e0c82148c751052117ce2f987f1885a1fc250ac469090d284e09e831c9423156c2dd857c941f00e407c430f8d220c3a506c2ef131a0bc2505c3f50b1d28262af8580940f17141f54a05806206b41034a03871a0bc2500c28b040d27fe01b815901f127f630484348fa70a0c1e2477f856226ea363c397072a1bc21ecc79b0d8e1b4c3bf82bd0fa60f62292c0b112a513a6234852509d127ee233846b112b225406e49919322059a4fcc2bd033a154c24186ea93ef12dc24449f58d421baa4f9c469091514861ee852093e30f742dd857a93df1a1c42049ed8ae61f7c3ee875d0f560b6432e891e93d7034417e49e9898e273a4f3c9051112248a4ecc9d90961279634287858f0a0acc1fa82d90b16278e3a7875893c30e1c1c486de93bf153c2d8856e927302ac49c870910b224aa4eec1a70add276e3d7870693b303a429c84aa93af1314055848a93ab001406749d387c615ea4e8c3cd0ae5256e23384c512b5273e2da83cd1259273640082d88a5314942948896939700dc0b280f8939308542ab8188938f00c410149c5897a260204ac46b01a602524e1c28b00ae09124e0c46b091526fe10a831a937b032405f800893771a0405882d6937312bc23c8434935716d44d545d38ba600060008741043526de432890c936b0e3c34482b711c6263417746d1816a01641e78035034a1b424c6c1d7131926ce06b8892935b084c430498d83a625124b8c7670f1e12a2449c0f50e0e2194471481b928a075c14282049023074c0cc82028df31be41fc480b8afe15f422283ea88a30854475408780ae11440434809834e081a403c68905dd201611287f30869200e15787c105ae200624887608fff12b4257869107fd1ff62ae86748ff3011c22f80908fdf0454356897085670acc15a86cc8f7f1ab43df832e8fcf0d64149829f0fa11f4e2a986ea8fa30d3403b811106551f3e16683328f9319ac24e47c1855e0bc22d4c2af05dd16962d286630b511efe08d80088f77095c3dbc5fb08691dd61b1898c874b0d8c1d24381856e0e02323c68f0c8d1b4e3ba86d28e871dd43a147198eea1c62382c7750e0910b63e4842c80df1f2403740018f92000238bc7c90e2d156640285588f4320143f74799900a1eea398c8050e611c0640287008f0b20143c246fb90161bea3c0c80b11251b2640586c88dcb2024372471190121c423bec8090f0100563be80148e7f1df439f474d8efa1d32394c8070e511b6e40386da8dfb204437e46ef90221bba368c8110da11db6408876c8def1f3c37b40878f9e021a3c7c7cf0f6d1e363e7878e8de71fe437946d78ff21b5a3a7c7f90fcd1cb63fc878c89d3206c274426d903609b20c4c81b0311025640d80948cbf200432f472b9006197a394c7ff0cbd1bf63fe865e8ab31f4c2ac46fb8fa21562274c7bf09d11bde3e084e888e31e84238442d8f3210b2136c74f04d9062639481888de71cb40c446ef8e56062204ac6fd0129021e37d808680df1bdc03746e58dde01ba36fc6f300dd005637280148db71b6c00a46d78dbe0052368c6d70029000636880008da71b4c00048638686218a496c67d12590e9616383a492db19044b64939898624e236ec6770db90e0619d838090d316c44344647897a26b2241c647090521ee33b887a92c719ec4b14971873225c2436c67b10d90e8e16383a291c70adc47141ef84ea07ba4b3c27912cd025e09980969363153c2c649af8d220fec2d049ad88ce035c2534331866201ba476c0db112b000447686fe8f8714bc21688950f8520ce06b88328d931b2400049ab879a104a4d4c1db04051dae40d876a934f)) (q (ReplayFast.packedGroup 6 0x10d44cec6a515b1091e41f8b311072091c41a899d15f70a84414499d898a02c419e896c848f20fc26286d9109602c43448831166220e432786510c820d741cc8247133e1fbe41481a304930b643ad87ab160d091e3448831166220e41cc883f0db2212c1ae82c70d520cb4058868510921a1c168864f0ca219043f7882513ae1eb43ae86e705b21c3c0d588e7107a2ca41538247049228423f7c7ef1297145421a46d9966220e44a5834106a60d4441a882510521a2441886d9073226743f78afa929702c434388410d0a212432786510d0626ec3ad87ab1296210c59b8b2e96730a0c0ff4b3787f61344599caa111ea2ccc59ac44308692cc63618b3088ab0f7c22a8420966716fc22d842096632364425850909f2141428686870d0a2124420883f086a2094058834b15422cbe4b68b2d898e20f256fc6510c822b7c1034161909221044188131107e20f41fd81609657181c49d4b299092210441e890f108d222644482d8964f20fc4128513109505860b0888c964b0f3448f4b2386ba1ad23dfc6d30f1112961f984a48ddb1efc19742b385660b4a01fc6ed007d2c860dd81c9163f11dc0044b1d8aa6062258dc19103d52c660d182d2962f00fc37686de962b076c1764807856e201a589c1ab04052c4634a888c81fb03f400b804c95570aec06982f291d31db43b04845835623a44ef47bb855e0b52309c251000a01dc0888a9a85eb04fc07942ed85ea1944176425184a2201430946d98d82210a128c363000a1b6411287e704a21eea41dc88901e5184e1288225000a1b641b18ae904ae1f9c30986a9155620ec28586c510892c3e32d864d05dd1e16342854f040e281401b878513c124f61c2893c961b02c4411493d9216226c4c748058d8620e2128c0050db20d8c033825110091f3e12b82530bc6065c2b74613859a08941b1832d0666051412880050db20a543dd45658bfe184a1d3c2af1241094611280050db20d8c166806700c610d41a685650f9e1aac0a283a5074e24f413f82510bc12c2e30a860108691eee12b860d0f75184e30984349613112435a4807871e201a159c0b305651b661b181150d5a235436c4b078162122a3a8c0af0ea12c161cd832a888318f42208636960708ac3e74b0183760b9a57fc279065505960b2803701ed2bf63558229873608a41964a378bda0f3451b4afb8a1610d24a0c8591281281e2c0857d0886281a3e7c6ab0f9d2be62f68af78d321ac257ac5f70af92bce2808515155a29b421a4af18d5a045419747f38bb61fca556c5150a022ab2577c5f90d692bb6198870301b92bae0d4819b0d99297639c8a5c901316d4404416189d605824f1c5b113c529563448a54884f013421349e38a9e1a340ed894313c6163a574c60d0f6d2b0611385fb0c421782553c0b708ce12e44ae4a838d56176c19a49df8cfe277a4a1c67f12850256050809494b7196452d49f98cfa27e251bc679146d21fe157887e92831a044a04a698cfa2a9a528c68114d125263468a508c87190c4a449d986962a0a0b0c69513b1021e0b080868fa30d6c3e84805859a201254cc67b158121ce33f8872947b16ec54c46a38cee28f2292c6810a4913a635184e893930af44e440958576025208dc6ad02351e962d787a492631a54498493b8ab624ea4f8c55b13e11486302852091030dbc4404ac98d2a2b22550c5bf15412a8e3018aa295571aac55542778cc2198c13b827f0bc12b9e3318603124a15ea572c36d14bd292601b8031149127361578681016227341794ae392421cae3b4872a95c313ac29d4adf8e760b5256ec73f04012b6e113833295b3180435a4ad781ae12fc5304ad58fb61ac255dc1db15752b4e01d803510c12b4633f83d1036a15ca55dc5b30f6904c641f84731081018603080030032092c123832f012204c408e47bf87360ccc0c6822e85a70b4c32482dc8237046c1678007000610cc3df8abb06652b3e1e6848c8e5b1cb42434acd8ce612aa565c0ab12552b2623d80e709692b1e1e583d110a92b161e6867d0ae52ae60a684b48f1f18fc55c863c8cbf12a43c7865e9587119c05588e4946f1ac440987a70fb228da560c35103620b6a02fc05f026d1e9633e87a4957f127422183ec957b177c19a4445888a18fa55dc277045d2ae62ea8626956f0d841b68835070620e255ac0ad006603e2559c5610c4216aa558c01b07dd2a0626385b51501073e0018007039d1c7e160871e8bfb17f43078434955f1824556c5f908692aae3568434927b09dc13d8194889b113449e4aa986860c724aec68112b9293e52782f2954f123432c856c943b154450e49a5934a15ca130c26104ba1632552c0a305ad2a8e2dc88d08463096412985fb046105b60bb816c954318842b089ae953f18842b085a2953b1df43ce416d82da01da54dc137089601aa54cc55b121e28ec4d74a978ca61ac254ac29d0c6d222e25e80d7055e02c444589ba9527075c0e98860949f07cc07a443d8542181c2bd857d0c7e071c21e83ea8f6b1a3406b84c107e61ed4254865d0cb20bcc527858e8f6b1a343dc87b50ed21d3c179865b0b1d292652486f0952313ac4bf4a8f85e62a3632e84a8833b17940ce8854951703d4544c0a1015e1b22543ca4905e52a16332849c950702a40ad884d05b92a061e689ec8e5b1cb420b489991321f02538c44307dd) (q (ReplayFast.packedGroup 6 0x129623384bb09492e4648a88ce971f153c2d889dc971b102c2474b8b802e00945294b8982c61bc245dc1bb11752e1e01083ea937b26f44124b8190522e044124b77815e2dda5c2c6070c7d2e0e23d80e7095d2e0612889bc96ff0844121499b9346112c4cd827910d5276e4b789db01e926764ce894a96fb09e43134b7b84ce16325bcc75b0f5627125bbc03101f12cfe23586ea91672cfc55142dd8512068c1da88b305b92dd6234846b02191806300822704a925061e984888ee31d2c3b842b589222502053c2b5014d2c861f088fb164212725b9c8c90f752dc601d8a9288e31b4c23848df844e095a322c7d90f4e29ec2434185830a078205cc0b907ae237c3224b6f81720f5c3228b67910a1222053c0a716cd191605c8a568ae315c43228576828b0cb40a2833296db13f45604b6b8cf6212a37ec3e30b051ade35b86fc955b2ab435a4b6988ce11ac06d49c18d02029c4e04145828a04724c9c4c313252d9e235895c9363076c4d84b6583b6201a46dc1b711b52d660d68b58890b16c44c7854f0ec212443eb8943090a15ca3f8c3fb0d2216ec2ad8a3b168917d63f885f4959b199c5664b63816e216a5b0c02107d91efe3df83f696bf21245aec5b3107928ee2d385a1031628ea308c6110d052d6e0e182e696b30f5c2b94b43968620fa5abc1c9037600225aac78b08252d4e0d882d296a312e441f49298cfa24a25a7c5cb154923be15888ee954b117c214416b822205aa159c2b3056a2a925a6c54f0b621a8a3e4c7c9086907b63548365058e07b25a5c681016e29aa5a4c6c110952d1e23f88d2918b153c1e688c50ae52d0e33e884691df299447746838d521a0a461c68109222164461416b82d604da0f6cb4303d92d1630185c50af92d0e17e8191065907b617e832d04ea07b24c0c0b713012bae0aa815f0dbd0ace57582b29683149c53f42b385660b5259fc4431679264e0d583cd0fae21644c9892a967b2a8c30183eb004e24ea59dc113026d28d6301893a9427284c51a4a7d8d4a29f2328c5630ca12ce600c802708492cde012857e916b0dc445a40c787d2031a1a5c0b7104905860b0882306961a24599c30710612cc6154863e965f0d4c41241c787d2071c2c0416f82f605bc03b401b893a006c55f4a958b822a52574cae910512cae30285f7086927464a588248d070d9435a40bb818602ec004408f811e18da328c1e90b4d19363fe8ac08c83011c03b434b86961a24418434b82c20d2c1848822869720e441383a511ba0584411868710821a1442482d10ca21a0c32085c313a2211c47382d50eb22174282883f06962cac41e434b8c9a19041a54b2b89a60fec59949d18d0e1a1442486830ace2cec28284030c062a8c49d80270a120faa1d2c8d910710d2e2da89d085470cdc1a583490672209441488350c161aa41d282a300c6095c113894b8a02252a592cac10afd2b7e227863a95830f9421a4a11895a21024cbc55f0ce925b6290843491eb0aa422f897e91132c24402c4fd08691fbe27c84348e1f182422b86348de7221432746dd827e03da36cc18b03d5193e2638b248b7b0754379424981a220620f3c98b086905860f3884b02c2209c3448831060a20120f3c6d90d060584413868510921a1c4208689106209240f3883d098e02c418288390b7a20d419c896c8b7b0584413868910620c1441c86d90d061a144248687108209240f3883d098e193c32882c70d52170c4dd875b0f56247c59283c7108e16f42ad88d10cea11e42fe45c386961156286882483cf079c2e184d114620fec47a85a70ac2158c21a845500111b6641f85050493210c344883102c2209c18286c51071091e27e850f08690586343824710820584266870f108505860b08249108e0b444738687048e11fc0988689106221043428849166220e432886830c821b64325883d007a1c3c42185030a0e13dc21a88250c420d4c16a8adf0dba1d6414185e30bda1b8431d89971052080c2a181d1095e03a44bb807704460a02387c6c102c1192e55085bf0c951b662d685b5107a2a84325c3fb111a25e4275843489eb13d433a416184920b444738687048e11fc34486850ca21a0c320884b02c22c9c28280a9108622243874161909611fc420883d099e14140b0444d8ac21aac5604249848e1a1432586830c8221242ad8249106a11341a085b90db21d6442786e110261ac436085e31086231c49d850309ee20f40cb8435007a2a7c31081d1167218da36cc6510c82244416a8829032e2caa226c249106a1a1c420824708fe1a2434286510d0619044258505164e210c054833f05ae1d6c386870f107a133c0b042498d0a21242ad8687048e11fc098868910621a0c16386750d561ab421a83e5089216e42bd42478c9e1944320883f01622cbc42184c50fde091c41f86d910961a144248b3110720b441b88249032e239c2ad86110b02284412c8021089a0faa124c83f165e210c26280b10c9e19443208248965f1b644258b3110722cdc5978828966f02c43288641166d091e41f86d9109602c459888390ca219041238843165e20a459bc1a305b21b64425868910621a1c42086851092193c341875b0f562cdc4238b3b098e247c1e38aa29677211c4208849107a2ca41fd84d10b7607a447a8a31001217f41f188d0966f1a0c5408b3710792cbe1b8850909f2) (ReplayFast.packedGroup 6 0xeac1d2850d11b9011e01f884907560e94361884b008e20f422d85bf02bf012c5ca86348097188442b4047908e049441683ab074a20fc46985b50d86212c0d585c3079a011c1ea875b0f56115432c83cd175d00fe4238125105a234c1d58823074a16142a7803f0d86212c0af88310b860aac151804b0b96116c52988cd078e20a40d887bb0ea61d64432885d14aa15d406885e30c6a29e4218862307de1fec5c58102854704944168823107e16142a7803f05560eac1d285c311a620f41ff8b9f079a0a8c5ac8841036212cc414829707661d4c181885a876720fc3058125105a05841d583a50b860e1446988650fc2050c2d48a5501a212b429185890b161afc32a830310b60ecc3ad87ab081212322c4c4ad0c32150c31d43b38c16058442d875b0f1a1eac1d985890d7e195424743b38b16104430c8ade85570eac1d285c3107e1374269883d10820a8e181892882bf208c4238309007d011e2b9885f07a900fe092882d104e00fc418838517620ecc49e403f9046049441683ab074a20fc469882703560aac2d8854f0b0a1b0c42582a307aa1d4c3ac884f0ed61b8442e877b1682277c2b985e3078e0f4c1e6883d008e143441180e30d2a20942f18125105a0eac1d2884b174200fc1198683106a0e0c35082b1063a0c6c08585d10be900fe41283ab10520dec14482c7040e08040e881d905fa0dfc1da815f007e2baa023c125105a0eac41183a5107e116c46988410802119c2118029008a011c1038283051220a425088350a1a0d9428484f912b2237c21a44a18d4223ba1eac2d3060702dc22a42ab896e1374269883d1082119c46241e1806a2dc2092c3ab05a2049441f8155074906ce2a7872b121905563618505109504960928689166d04965a588d9105a208c361884b17322e8419b837706c20dd4412883517062124452830305c220c451a815480570adc475831d0426085410b8109020e042c01583b502be2bac09288970e621b342f781e1036609143a5876480570adc475821504261ddc3bd886503c21cbc39986c900de02d402c81b307ae00ac36d4155856e20a4144884911b214f423f8b43108e0aac3b787730ed61db43b187a70dc61ddc40e88e3100e24641da815502be2bac03787010fee2da439485510c3e1afc1ea8109014a2ed434e43d596d22a4c06d80b507ae128424642ab9052211c0d3847f16860adc14488d911d60c741098215042e0424083810b0dfe1964155815f15d6048c09288970d9a0f542f788b7091d0aae41481a7051207c41d583b50eee1de43bd88650e3a1d1c39c8807115220f42df845b0f9601e44e185e30c7e0aac31a47cb8f962a4a454c8090da22dc237fc2b7063a041c08488eb042a211c0d3847f16860a2446c86ff076a057c45446ff856e208c3bb877910ca1bac471846508ce2da406888410dfe134c46586c90da220f25c1c6c31096208c46c88a5060620c45d08361106a0adc2c2837510520ddc41283371732208c29e83ab03e20a2448683810ec21d940aa815f0eda216437088eb063a084c10a82170212042c0918aeb112e1e6436683d5034a1b44244890b107a132c4238b9b093e100235cc7e30f62162c35c8a7e915323ac18e8213042a085c084810b024a1bc4364889707aa17bc4544b738bd615b25a5c385166f20c4416830310452c1e09e809315d9202e1738b371015078615b86a103c2201a3e5c059016a04b237bc11b16ad1a760aa8aeb0f321f2c34e889708d21bda3e5cb4b0daa1f2c5838896969711a429589f3091e0f342654b078a5e0f4c233848e847319f411c4061885e01824c9c67d1325121633e8484918b16bc462464b899e192a4d8c1611695260634689b0897312e44c04ae389722c1a3c2c5b10f0908e62d7823880c301c403049938b6a264a1a4c68f15c50b761a482dc96b319fc5b948ef82c223ba462c67d1189192e348864a8c8b19f432240b98cfa02e25a5c4b91695211633f8844927b06ac49e489982c22262401c161100526761bc899c968319f45ac49b18b6226c24c0c68113012c1e3438b40939b05844e64a518d022c1a345c16114a118061b28600894b1a2c2524b4f80922d3a46dc35f11b51f060b087c08b5305842d444b389a612ca349c69517051946349865096471aa45914b61888e2d8258dc27516352eee32c848e97731a4c4244bb781d201da5dac05d02552ece0ad80ab01e5299e3058682925312ec33e885b110a24a2391c4c702b602ac53389288e23043438887229713216424549f982ae2e224f4c2af1375249e25d89288f3f131c49342ab84e60aaa2bbc3830d420f342da803d098e236429e8289034e202439a87370e7a1ce442c87d70f1a1dec4f48577082e0ed44fc8a890bde058c3cf8452972f1aa45cb4bb1931e20044394baf816e123a5d6c421175710a44bc8ab08a5b14b425348878386221a5d4c70901e9078618d818703c1081601e8204974f19642c64ba58c7a18fc2fc8626974706fc5c84239879a153c3b687d704720c6a5d0c50909f210d45578a6c84731e9411c8572973f212420185ad0b5e211c3018b9d122a25941f5843108b229e25cec5c70c0624542bd41b7838606dc0044b9b89ba180c22d85c5122a29e443a84290c7e18d4023862305552e6634b86a1106a2e5e1b086b5172b13e45574b938b66209a4d0c4d31341)))) (q (q (ReplayFast.packedGroup 6 0x2942146c8dd17420cdc1ba8377105220941468301104d0a3601f80ab02b6119c14483b517121de2143c83f00561b1442184d11082119c4f7845b096e237401f80ef07560eb41d886bd047220b40af80b1120a11043a9875b00521ebc3d58a7f123e0fc41e384250b960c5a11cc383106a1b1426e884282bf20b442388e70362057c41341638c9621220abc8bb16ae1bf4004415587f628c42df8651084210a400483df156101f603e812c8057236446e8ba111b2055401f802b105a23741d5883f074a055c4138163106a14943ad87ab105a20fc058883d098e08e44238925173908e6058879e82c7055c41388dd005620b41d583a5107e0cdc41e803f06ca20a40b18847173a29cc5c841638162131c0d883cd16ce0b4a0abc02b105a00fc41f80b1107a131c469833702c20ce424f88dd007a2a0411c883507061a84158852512aa1d4c3ad875902b6055c0b188650ed61c34370882506360c7407a8379012620a410b8213042a27e45768a410e261bec5ba86ea84730d941b38829104a068c4ec402b91b200ac5d088dc8057237441e803f066e2adc1ba8377105220940ad852b11ba141401f883d11ba2adc1b0883506ea20a41bb882502b6211c3508337107e2d0c26383cd015600ac143828d09121e8c3d6876b0e42218c15e89be805702ac1e684c702b60cec35083b50eee1de43bd876b10b21c2c2468bb301f21974019831d04720c6c083802b042a27ea19dc03d06750ce646e86c510862e842bb882d11ba00fc2c1882906f220940ad80a90a0a0fac41a8577105a0ac419c883d007e210426088d30966255401e88268b0715dc1f588dd075608cc53144b38aee20b41f58835096620f401f88410982237441f88d308ce1494058875b173a1eac43b457791b223745d083eb106a0e0c46e84b3107a00fc19b837506ee20a4412815b0a572e8c4138289076a1dec3858a330b050fae46c88dd1742137441689ef11ba12cc41e803f1082130419b836506ce20a4412815b01520fac282883f11a622cc23388c305ba21244ae882707e6196c5cf86b887d71374416803f11ba0d9c41280a9096620f442084c113de1af4282883f11a622cc1f58a6a8967236446e803f107a2104423852b105a12cc41a858308ce1bcc29244b3908e14ac41684b3108223742bb85838a0a20fa2bbc03f107a2374233864f0b861eb43ae8905032e06c4414829d0a1218043f7452b91b2237428288dd0966211c41e803f108220fc5d08377104a1c8c06b8301106113765cb88dc8967236446e89ef0a0a209c423883d11ba00fc41f8b4311b22a044168ba1172e0cdc1ba88350aee20a2252c5db06650cee19d828914ba2022250c0a90883213416944098c0a160a1f5c3f310910f5606680c100110ece2f885e90f350e2635587fc870f1b943ce845286971ab433a43038d5a2b02100c0d710ca1ebc10042ab8152200a100ca8d1241057e41485cb119904962ae8af4807f0eac1d28155007d012e2ad85b9127615ec3288047804e002201fc125105a05841d58823074a20fc469803f0d86212c3018915008e065c5c88b450b0224ec41383c71092068c4148611133a20d441283830d4202dc4a987530eb621940a187ab131e20c4247883f08ca119c1008840808f1b0c425803f107e049441681610756208c1d28603122a2e842e188d30a7a0f543a9875b02861b8c3d58047080613742e2845b168a15ec31f8635078e09cc12786190ff620a42a6850d0a46209405b848f0912195423386bf09960ec41c483870f7a04b402b86d4808f1b0c425803f07560e943018915008e171c5ce896507d610c422c8635009629e2023c125105a0eac1d2883f0d86212c2e183d50ea6219401f8827008e057c418898f054722cc424415f808e0494416882307560e9441f88d30d86212c2e183d5007e057c32c8653107a1d64370875b0f561d4c0a1883f02c20a8c42088b310920ffc5af850d1342209429180b70d7e123c24585870816080a151c6590eb61eac3a987af0976029c24383c707920f3c5518849094a14ac2aa415f907a208c1d583a50d86212c01f815f1082134c151893111660ffa151c83d024a20b41d583a5107e234c361884b0b860f543ac86e10eb61eac01f8465094222cc41a8b5f0a1a18444128829016e0a24247848b0816081a100c4d301c61a543018931095e0ffc29185b9167a1afc22c8a2682bf049441683ab074a20fc46986c31096170c1ea875b0f56119c25d83030915011e41e8125105a0eac1d2883f11a61b0c42585c307aa1d64370875b0f5600fc1c188350c22143441488b3104a0a244248b5f016e081c1008035007607544f086cd08d62e344e0403f87560e9401f8849008e209c2e088dd0546116c0af42a3824a20b41d583a511ba00fc4248047104e170442382a3036220a430588cd152a116431087ee85470aac092882d104605841d583a5107e234c46e85c307aa1d4c432803f008e209c184883114aa03441c285a903a21d6c3d58143108e20f41e688490b820d2c4208691153e0ecc1518baf10490ece23286550ffe148c29885350d7e10d414b861908810d2e4118125105a0eac1d2883f008e209c1848831108e20f446e85c312520a8c1a542ab824a20b441f882307560e9446988dd0b860f543ad87ab108e20f41e684b709a6210423384868547) (q (ReplayFast.packedGroup 6 0x188442445978b2e21222b1c5631091164e2c988488b3f167c42446918d2221222e0c5c1109117362c285cc8b7716ec42445bf8b7e21220f7c58503dd16ae2d588488b4b169442445a38b4621222d3c5a7109116862d088488b37166c42445998b3221222b0c5611091156e2ad88488803161420046278b0a189a1ffc58507fd16e62dc88488dff17dc31a46fd854a171c31f46fb878a0a6c18a46f3867e2d8a372c03d135102b60568a568dbb198445f46db8cf620b2364c27f0c4d1b161a988c28d870e64163832c8d7b0dc456c46b985620d0416a4565910a258a097c16d0aca088409782568d470ac418f44a1899200f42504101884a0404210409590ca246436f86cd0212025234fc0d502a603ca34ec76112411a0e408881a888f057425042f58fae203c48942678b7e188431b41998332069442a41858042111c1f7400f81ae02c415781610f461eb443287af0eba1b9c1d382f312de0b6407a80f305ea099c527800f00fe010403783f30e66061232dc161056227d2327c6770c9e2d321d7c3af0cab1a9412346538d420c744758107021226b226ec4dd0c9f17b456a464b91d620d2236c46f08da29345638b7287b7178c10440db85e60bbc09f80da85570f6c21a41f381ae0aaa0c2c1f3030916460ec85908c9313b433a46238cfe21e230fc5c514bd14ae23380d70a561c1c384886510b20bcc32489d6840b16cc102458f87e616cc0ed82af02c20b543a9875910ca1f84370890d05e6163c4848397072a03642ab8ad2811b0234039845f0f1d18461c78802880b250c3ac885d0dc216d40d5867f0a9e278c48484050ae5180633f88c905b50c0e35583028beb117c31e45c38d5619d22c4c1a3055e076c4c189008b0f0ac40d8833d05a9160e1a687f28aef089c3f382568acb0d8c0b68221160914ae0558ad6845708ac19645258bf229b228fc42f0866185a26ec5b50d4512ce2e38b84894b2d5c47d44558fb615c2228c5c5154910260d58206827704ec36e43eb8c0a18fa1dac83b10b50ec6054885a875f2bbc44442dd85ba216a1d6c0d711310e960cb8932870b1c2407b438383aa06221c0c85906f702ac33c89c486f30abc158882e84db084c13642018d1e0802024c049084907de34d81f686ef1cec0ff43618aea0f5c365433b8562257219cc4430c1e234218bcb0912fa1ad2189c199060307544e442f582760bd2170c0b113d212f416ec0d710750af62d88b4d034e2b743ef428f8aca20a2146c0c916b50a2650e8572850f0af422842738c061ad2127c6ab0949067650a8a1d0ae606742b642398d562b6a105c447170d082634f857c83ef0ac4532886c83c70f74204415f8b9618f20aac4490a3d00ae015815511b9056e17782f103be07744a241558a0a236201fc65b0ae900ae46e802b080600fc41f81550ace180c2e281e310620e1446c845b17422454286863f0c6a0cdc5a28825050609cc0cb824f02b60ed441487770ef221942488905105a057c45d8ba30c92209c0f5892110ce2ca20f1c8dd03c6209428688d883c7236441f803f0156056c090802b02aa171446e86030756116c5d089150c7e18d419b8b450a4215ec1418197049e009c52581e3105a0dec48286a90eb6213c371877b09f20ed4094843506fe041455e41e391ba05540158915168a0b845d04155907e23745a1815511b21154418803f01de0eac189815f807e056c015868911b2116c46e838517322e8419b836106ea20d441482090d6608e41da877702861afc30c86350b9616fc41383811091055646e88d908aa00fc41f820b105a058446e88d90b8600ac22d815f120a213c3bd875910ba1d6c371870d0ea61f8405881e3050e0ba45a1884702b60ed4141828910821a540aa88490a9e07dc07880d1051a20a4305863f0b5a172c1308827051e2c1c094428d88b608e455786090bf214c44dc41f78a9e0a0c0b08029051a20a4305863f0c7616b42e586190b1a07dc413428d85ba08e441385e30b9625aa144c03f097a0ce2105c8dd041620941bb8ba111b1082e46c883f007e02ac0ad88dd03c60a1c5a1802b08b62e645d0833706c20dd441a88290416082414684bd10820554424850909f21acc21a82390b9e0ed43bb877902861c7435f8129025a28b430e810b05110a3601f802b11ba20fc5a1828703c62e841b0883506ea20a4104845b04160cdc5cc80ab02b60a3442081551092142427c86b3086a173c11c83b50eee1de40a1871d10b21afc0968a2d13e61874144c0571451082619b845b02b608243bc86b3076a08e614182890c7e172c413420b8d0a27bc0aa88488413216438e853d0156142427c89c5145a04a40968435021601742e787c283c720fc46e802b007e08e441688d908b6057c0f185c31209078e01f802b11ba20fc143837f070620d411c882d07562364058845b02be0b1c28688250d7a1aec1d7815b1686211c20180ef0eb61d6438686e110ba082425e884102aa078c42480d101d2153c3c280f1104e00a42e58297085618fc1e385e30ae908263ad87ab0e1a1d4c3d7815f107e20b40588161168603bc1d589d9176600a406881e3108222f453f83c707e2108a0f1c69502aa0bf418b820b03c608245d24287907e2d0c46e802b007e12dc362884308b613444208467050e0a34416815f0b860c0219cc467007e0c06482875b0f56) (ReplayFast.packedGroup 6 0x15f62ad857c913b03cc44e80f4923f069c5a689350d1d027e0e9882f131a027c07b81531525045e1678789022e01da05ac0b507ae2eec5a048fd869a0f12196c32d06660e7447e49158ec228320d6c1ad138d244e0b08950921f0744399471586fe263a273c02d040d0c861c786a1056e0004366832111d61c54273833f021924361a6832c921705cc29a854c91f7172c152897e91f301e40ad48f78212042c42a48ef87fa16823cbc29d0f2d23b634883fb12f50a5614a863a91cb05cc0c080768b33166433a48dd86ba2bba139c36d09ea09ca468c1db007a1a3c1028811034a0a1451f48cd86b605e41e248cb88c218ea44dc1db056e1a3c44d82ee90e31a6c43848438b96210a16ec67b06a60b720c6c55b0c42049447885f70d561784226889f031a011a45dc55b07c213dc29088f108690f762df88af08b61ce434883fb117e0f744bd84349117116c2df84d107f62eac45f47f5830205cc3fa47f7824a2c9237fc4730d220fec3fb85bf11750afe15f8bb90ce90e2e31086fe85c3060415483c485af058434082b105ae1d4c4328a0312b62484170888b0716227603f89908e57119c25d848a89eb22240dfc8e109ea195444e81970d5219a4284872b037e145441a883f1046209419f815d13ce148441e4379961a20fa0dfc72b06f213d432a81bf11a622740cb86a50d520c1c41a883116ca1d84248881b13a11cae0df882c86f306fc41688cb11c21cac284837909ea19540df88d3113a065c3548835107e20f415888cd0a2a209419f82db0eb61c3453b88c8919b02c4464437991c206fc41688cb0e5613d432a81bf11a622740cb86a90d2e0de42848835107e20c441e88df071e130c19f881b016e2a9c3a9875b1006029c432876b0e1a1eac403831d14ee12240e98107079e23b244fc003000e072a27ac8e1104e171c4658669113d06fe27a88d1119a22740e281bb037e065c5ab882710520c3441182ff1062237434785b891bb0c3441186a9106a0e3c15b868911c21a5c335866d0e6a21943b582f101a2237404d81051552237e28a882491bb1cf438687350ed61cdc263809d137a27fc36886e489eb13d446648d985fe20c2468c655107d233646586a70d4a19a459a857a91971a9435389fc913b1a9c334889c91930c1c411489d8bfa2274470483385fe20e2410c80705e620cc41044f58b8a20f2279c4f309e9117622e81810a9922fe1fd84d1084122ee22d84d70a620fec39c82ab0841129626b84a48b7716ec2ad88c69087116c31f47f580ee1e44312863c833b19dc0ce446d8cee11b2372c343065109862d8826082b71a340ad41b38d1a06ca26ec67709b91a3e2d986e485eb19dc17a452b8d1e14aa0fbc16103ed12160d584848d7319ec35c45878cfe161a29ec5c70fe9138e29e84e289bf14f426f41838a7a060a28ec53d0a39146629e85188a2f14f428b44638a7a118a29cc53d0a7114de29e85368a3714f428d454d8a9a210a0bec17d108506060c0884282e305c4421417382e6210a298c531108513ee27d884289f313e442144f789ee210a2a4c549108505fe0bf8842899b133442144d389a6210a268c4d11085152e2a588428a8f151c421446188c2210a22ec45d1085116e22d88428a8b151442145438a86210a29ac535108514ce299884288b3116442145038a06210a285c50b1085142628488428a0f141c421450d8a1a210a26cc4d910851416282884282f305e442144d789ae210a45cc07500e21f4245bc62111f1183e307872a91670a941e248a98d220fec2d348a5964620d2311c34f0c4502f62e280bd118d2226015883889b7106c20c849c817b0f8426d80bc910f033444348798ea62194403412780a6049a3abc80f10b20d5432145c98b921d5a138c2710db121de221843f0855219e2af800890c7156c33a47bb8cf622e2252c4a501821eea42fc6030e61215e267870a909b0f8439748498d4a158431085e09077170415285f90c4218da194c287065120be07c80f502b22512164c56317720b2433a481b85620cfc16a47fd81d605060a4814107891e261a6832e87eb0d3c5a9425f867e0b6a040c1db055e0584179898f027e242c589825f01022c5a130c1db0a9e0abc34081610162273449989e3130a035c06a87530eb20fd43f086e10f12098458980370da91fee003822504a2051217ecbb905f91a0e23986910ce9194e13881ea86530d0c3294327869e2c62192c73f0dce27fc01e868301e901861b1843f08920194088881513460964192822106520c9c03080768fef133c25547f181522982024c5cb08be01223f7c0a90fcf0d4c42d47cb8a461afa364c679016e0d4c32b82db0eb6213c3d588130c87190c35846578cae197447245858b0a1b223e1c58516f902362c2808c84cf099c42444a5894a212219cc33910911ef647b88488097012c42447bb964221220f6c58503d91e7e51d88488f3b1fc4424478f967a21223c2ca7d10911dee54a88488ca31944424444d889a2122187c30f10911de655988488eef161453c4773935e21223a3c8d110911cee51e88488e732a844244733953e2122398c93b10911cbe55188488e5727c4424472994322122391ca1710911c7647d88488e27243c424470b919621220f2c1e5109116762ce88488b2b165442441e983d221221fdc3fb1091189631288488c43))) (q (ReplayFast.packedGroup 6 0x178c55784e509f213b4275851b042e161c4e1824500ba0ca43c985290eda207435f4587907e1a8415b86890e8a1d2443288e301a20c3c420846716a21bac2b486448a3723ac3b88242865b048405c882d046600ac41c83570582146c1aa884b0d520ebc59185f9155e046c278898b065a1bb41cd82e7061a2754117453f8cee2be228dc0b9105a0b04015883906ae08cc00a88470b6a20f40fd81f903ea16b40ed81d703a2146c41f830d075e058c411884b108219dc34c85ed0d62205c373874d1386091412180590422027c25f84f70a0623d421a86ab1219146e41682c1005620e41ab8121108e11fc33e80d910820c3441180ab0a27035c25e8a391389036645483fb111619a42b185a50a36259c18b811b065902e61198015108e16d441e802b107216b40ed81d1055e0c8442580b9108222a41fd87390cd219c42b185a50c32259c0b1883f1116252c4128623069e02dc3a9875b0ed6050c37180d9106a0d7419984f1062d0366344838f0d420ca435f853f025902e60ed8015108e0c8442582af005620e434481f903ea075c05c883f0a260ebc4be8825066e0d7431188350ea61d641c786a10ed6050c3a5831b0d7e2aa41948217021609142f78792817300ac41c8015108e076c2d685b5107a0c8442582af03a611fc23386d3017217cc4e388250a4e0dcc06c87b90eba161c41a86a915591bde55786b481b31a2457180d90f7d1b4e5a885f388b622dc2acc4f90947142421a4321908e009e33f82af0d3217b4190887a802b277c4de81db0ab600ac41c81f903ea16b40e981d705d207c44fa8015106a009c41488750c0e0a841ac863f062a11840bf88fc804f20d43568699005620e401384f7107e19e427d84f1104a0d5435888170eba1d344a38243105a08441ab88b088770d5c37b4439905a1b6c157890106430d4410ec84f10261ac2013c233106a1a642728567005620e434485ad0bc60ecc2f485f10e861e543d085590b6e100c190882d0db60abc48083510ea61d64375874b043a1ab4217855b0e8e15f4104802711aa1a0c4208507149a0164412432186ae1bdc2be401593ea277c34c89bd09ca076c2ad81fb03f207d42d681d3056e0e3c190880d102e21943b5875d0e9a238c35c80d1105a21d44148345063a04140498a0d048a178c1d987470afa1b4c1e38b57002a0b1423e809d01350c861c782b7005620e44fa89df0d3226f427281db0ab6159c34481fb03ea16b40e981d703a22854432876b0286238c251882910ea181c150882d0db618dc1a086b90c3223ac18e87590d7e024c09e86b10ba217cc10d8321087210ec3a086d70e2e02cc08644a390ca238c3b5838f056e1a642728567005620e434483450e2623ac18e882d0db6085c09e84a30be21ac2251c1430f2a1e4c36785590d7e1f1c32d84a30a5d28561c782b713ea277c34c89bd09ca10bc0ed855b0ace00ac41c81f903ea16b40e887450ea61ae4416887510520d1438988e30ec21db44758217141a09142f185f10f2a1e842db840309ee0822506c38f065227f627d88248e2710bc2ad80d113fa2104348871308f214c425784cd107e082433c8a0b8bc61ac24fec0d713f30c3441149f58d82277a4f8c80d102e1dac3a689e1865209124efc9bd086610bc0ed855b005620e40fa85ad03a2212c5728a5f0c0620b412384f90a020d7415782090e2626a24dec5ad03b607444de89db8ab62cac46389da937b277c36089df005620e42d681db1096297c19c89bc93bf076c4ef85ad1656278421a89e388861d1a4f0c55b08620e2c22d820893bf16b40ed81d111762cac4edc7471582276639986210d220ff42d249c7869e2a9a4e0c4bd13b526fe43a882890ef158c004478785620cfc55341bd837a20a22c9c44310ee164c211417182e21532381c2b7071e23aa2abc0dd112a1c0c2ab81d50f0e282a4ccc999105122461d98a75072a1b52396c6a1071e2d9444886be8d8f1a241cb86c715262a1a243c5b5098e0f3442c87d70ea2121a009c03d0b6a131c1e6872d082e1e2c42c87d70ea2004a243c013090d26f61b9851893730a0c10349af86b220a24d6c1db0d1a0bcc58a82b9072a0e5c3638a49151526a6469882d104a20fc41a8841067e24f24d0c681127922fe22d85bf117d26764b3822d04ea168a4c2c3711051260e05483f48f03179c2f78780927711ac234885484d709ac5bd408f811e118a0f4c56303d22ee4394893a8a27144c41f48ff92a220c2267c9f310a908ae35582cd04550106020839502b50516354867308f211ec47f814488db1964236419d8d22133a0bdc17b05520242009c65908d62dcc0ce400d801a004c101488d85762cfa267c473099e22324bec5270a0922361fd870b029622322e1c5610b85052e0a58538801f119c25e800f09150ca602c8057056e0ca24b5c30b104d259621584cf080123de02c88f69033133440c48f780ba23da4b1c6c109ad256e25e85ed15852566291854c92a71d6c3ac87ab10ba29a24a8c82700560c1441c493d897202dc46b493b87fa16aa49ac4610121097e158825e92530f2444b48a38a9e16bc562417d914620f20b8c17d02e201da099c30b05820d6c09983fd08b618d431e83b90fe504ce16085a50db207ac581813305cd249614589908b93046419544a788b618d206cc46f01b2129a0e0c1c10b91) (q (ReplayFast.packedGroup 6 0x217401f8a9885af02c416b46ef86aa256a250c1a3094106ce0d386a10b62153c33e81db16ca0e3c15b87610eca06cc3a8874f14b6085437744a182ba0d3c2504793805210223bdc5eb07a62a5c2ba47278bda1b22006c5b1001909860d5826085bb02a416e466b8b8e0492052c46b014a122a057c3d7015e24b21afc66b06be1c9c38f8b1e8eeb19dc2b947718cf2121c39b43758d4a1af2198c375105108ce1988828846308c4414416582ca20a20a1c1431051008e011882881b308cc06c443b846610ea3a4c23313390a5614a88288e8b1e5c41441c7838e20a23a1ca6710511c9e44388288e3f1fec41447178466227a35ec6bd105104be0978828889b113441446dd8dba20a2389c77b10511bee37d882880c3018441445778aee20a228fc2330a3d073611981cc8deb08cc54d44b3896620a2376cb0b105114f629e8828847308e441441b7836e20a20f6c1ed1051094612888288da724fc41446bf8f9e20a208dc2330235191638f8828887b10f441442a784660a9a0dcc1b91051185e44088288c2b2054414460d934620a2305c23312cd181e3ba88288bff267c41445fb90fa20a21d1c3a31051018e03188288447088c414424d849a20a2149c293105101b6119806c844f089c41445f38bfe20a22e4c2330c2d01960328828844b0894414429b853620a20e5c233039501ae119806a845f08cc117422d846608b22c3c86b1051095e12b882880cf019c414425584aa20a212cc25910510df6119837c8ad717ec41445298c1620a21b2c36510510d7e1af88288387070c414424b849620a214ec29d10510a7e14f882886df0dbc414436386c620a21b4c369105109b642c87d7091619644ee4269806e28020d2c7e104d20a140ec826b04d904ee0ed803d0d1e23441028811034a2c5414582850d9a04ec36f45138d8e0bb2050c0a112bd142646d882889eb0dfc47c834c897f289435841a18d021a6c24487ad0f4e1d7440981a104bd06d6054867b100506860d0856b0f7506863d388130f4606840da868102c21a6c15887bb0dd617942f5893a86eb13d445a43718fbe1eb405b89ce84430884414425384a620a21acc46916d21c143cd4331902a290a148c45b0b8a18fa006c1db130206ac3f4875d0ed21cfc4a1800d010101be037829085430b0c58042318c2a0dc4150899a84530dd4414421f88b616fc3fa41f98b8e08220e2c1c5105107d6303882882e3116c0b841cf86621c9c0b44195873a17220b6ca890f05059615083590789017649b805c82c7116c45787f502ab13ac2a6409f8e5e2db4151405d81ae12f407a401d8a9a242c2988791119a055431f401583ea16b40ed81f1005620e400a88470b6a20f402e88290542007441682af013e208c0a1884b0d82116c0bf88af152215320a1c2a106e2182c2f983af04ce18dc31f894b0c4a115c22f816f086a01dc1e284ed09d60e740a4830f1351027e174802181de0c5200ec015108e00ac41c805d10520a842da883d03f616b40ed81d105d207c41b481cf106a007418688230042210434883fb08f6058c2d2883f1116186431284c5013e0f141d480e51571027e350838f005620e4344815102da2094055889301f2034438384b502861f2a010c003106a1a841c782b7005620e41b482a10d120ba407789210ec6207c01085a50c321afc291852708b61fd42a683c509ae1bd4538804d08490086015883906d20a8434483f1051a20fc1d780c108ee212c26d86c10c7e140c27b87b6803b076c2d681fb002a211c2da883d00ba073c41a838f056e20a4015883906d20a8434481d303ae07440db81950ce2199c1618a2f1152169c2d1800b061a21041f88625104608c406b8921051a019400e80210ece20fc412894f0e1a12dc26b8165013d06560db8835071e00ac41c81f9001221dc0ca88a9043e08a4420428d88ce035c49084bd12e108a641a802b10720da415082e905ce0c3404e882301ae224c25b84bf08b623942a683c5029a0ea20fcc835056e0da41508005061a208c0fc884107f616941738625003a08c20fcc9210ece1c340058005051a0b9c412809d07aa20bc25e883e839f20a40158839061a208c0e786c114ce212a0e7c44d0542116c31f860b0c1a212c21a84fb104a073c27b883e839f211c33b847f111602ac289884080470d6415080671236008c0e780bf1675008e15083591236019c12880090046018409b41338d82222a062c699056e0e3c1a288e311d20c7205cc09d0196270441f405d817220b400a88470b6a20f4015883903f207d42d681db00ba20941b580c515e6212a062c2e9018a0e3c41a802b026620e2062c847045220d41a280c5118214fa114c02b10720ba4099c6c105820dac28384fb0a16222c28484350bb218841148132818b211c2f68699005620e41b582b7068a14fc122880d00a621943b588e3063a041436081790a0e222c09b8841018a035c411450988b613ec2858635065b188421a405d802a211c0fc81f5065a20d41c7834300ba212c2f689f10a7d017619688350d420e3c05c882d002a211c2da883d005620e434485ad03b607441b683af107e017435a86690cc2238445485a70b46142442083f10c32149c571851b8f661afa02ec015108e02e4416802b10720db41d78b43065a20d41a186a1071e0adc2da883d0d1207e40fa81db03ae) (ReplayFast.packedGroup 6 0xb3c1a5c6c109ed0c7e2778674863320f42da8846859f16b45ae884b005a1cbc301809f07ca1884047838a84370a6413a86390832169210bc60513c5085622d83fb09a20f74214804d11da23d20fcc50110490786163834a834b13fc41241a186a225ca09ec22111ca1bea030c31b063a086c085842c80430b4419b835106a60d04412802100c1030e0d5837f111200b442585610c421a6409e834d106a1ae407187530422030c43285e10b521984487413d88c20aa431d40e38682069435c40c38b7e20f42d686210ac206ac15785cf02c208442f086610d5620d41a086b90ea61d6c3ac88650ed61e3437085a90f82246418e81d103a604f404985ab03c20fc410382830c76113c20883d10186000201fc03f01c602dc4fe40e38f461d4c41e83cd124e21040718823098e1222071c4790a6200b4425867709a61ffc071883110b613ec597403f907a0f34016884b10ca07e441184fb09da13ac4128b2f016e00fc4448215106a068425b84bb10821ffc06880e311c620c210ac17f02ca0c1c188834d1062209c23082af035616d42a684b70c0100fe05b86770bda06c41fa803f0eb2123c42e8a7a83f30f34016884b1502131c4a888310f3627f2016c4f9005907564a9875b0eb21eac42e848d0ae90636312863682d318fc31d85cd0c4904ae05580a9105502be22d863c80b3085410b8854805b222401685ad155e02bc15281890c7e20f422c8435107614142d78059108d02be557802d104e02bc09588470b6a20f40ea84a2825700b42d683390a0a10d40ea878e815f16b42d88b5d108e116c30f8291164609cc198877712d20cdc1b98791106a20b428288f107ce2094158883f11a60f1c05b82db0eb61eac244848f096e119c4858840805b1434016882480ff23942a58a20805b128c2fc8505107e02bc0168827031220f42638311104501662fc84310aba07e2016c5f90d4a214c4168505107e234c16788470d6a1af419b802d078e23c439785c5107a131c205887f1666208a016c5f90d4a214c4168505107e02dc16786bd0346234c591883504be1d64370875b0f561b8c3a9876b05621ad419b88470b9e0eac247865908ce11a4235802d00fe1b9402c839107262ed444b407f83460a2c02b812d00fe081a02cc1070ed620b415881a303e21b941c78391063220c436f818d07061b32016c0590dae04ac0968035006200b4083816909961e6439242cf8bf21a94429882d0a0a20fc05b816111a6173c0d582cf106a1a84158833f04be1d4c3ad87590ed61eac42e83670cb2153c4248211063e042c084848f079a0f4c1eb83d886cf196c2408572859f17e459140af894617e405788a483ab116c2df88b6834b1d4c3b5870283130a9442140af894617e43528853105a0cfc16788230562141441f80b711a6173c35e81a5108e06c416d86010ea61d6c3ac883d0f56217422d80af13e624b405289c507a628744208855111608540c488fb03aa209a0d2c33f056202dc0b085cf0aba0f9c16d87530eb61d6437187ab0dc228b44f9848909160f1c32c88f10e5e171c2e28827107a09a40d28928859f128c3528505107e20b446980b7059e211c35e855d06ce097c1f3c1970346233c41343678ea61d6c43287ab0912122c1e3846508ce23c439788410b8e17141ff84d31262209c1b1cb6510610b3e2518505107e20b405b88d302fe173c2b382cf130a2bec18383c510620c441bf885b0676209c3ae846711ce0dc45d888410e7220f2167c567105a0ac441f80b711a606c416d86010ea61d6c3ac883d0f56217422d89f3125a23ec1e983d7014a122c41387950d9a28742338215031221040ea888a849715442f3856e84830cdc1b9824b10b508ce01e89b282d702c425e84670cae2572029c2cf059a014c00440c383c22804549405380a614041b38515086a19b4577405380a62d24283405f8f7e0a6411788b880a70b04469802b04661d0406182c7107220b4425883106b6017c1a883c511560a0c5a48827034625cc3ac874b0f7e22e40b5821100a6090202fc35b00be0d32191c6710af60f9c104405f8646017a119c36300ca030c0b58741026e0c8c015823310711d060ba88888197032c41246d59106209234dc69b0ede204c18d831d0d62084c08581070da9123632c856909191c9e0d887268c030f3433f82db0c021d6c32c87ab159d01260248076885b10b43a043f5816e0fd2137c35b0cc2199c3c4890d022209bc03b487795c21532374c6e9101921d61b7882480230044589486b84fa083a42bc5071049092e0548824831b15743018bb90b72217c3108849031a1c8c3a4824a905f05e441248298e8608a240ec8350356206a40ac8e502c91a4e26686928aef0b0c4cb435f88ea0d7a09dc47310ad02ee2e38a5e814300f4050813a80c3208c41a817504a202ec303800900ca04dc08a8061086a15ac2bb4607859e044c11c813700c6019c1a68607086908a629482290d6a00ac352883904622382401c1a70bda0d5417a47fb87320592229c4d11215021604284528f9f0b1406086d287d711641f547bf8f2223323dbc22104a9185e0d181f50c2d1ece1c78bb08c2f0d6c0cb81a30c2e2bec1a6812f07891e861578830812b02544fd479b81620d4c244888513d11e5e1c788348dab1b541d94751909e204c29f403f836217b43d687a90eba))))) (q (q (q (ReplayFast.packedGroup 6 0x16b405b81e916c620d43a9875b0eb2213c1ae89af10ca1eac37088131096068c48985a90d821a6409f837f072a1eec39585e30bd217c4420801d042e07fc141828b0c6e225c31084e50869085e01e840f06b2122a00ec5ad08b20fac3fa8283003a07fc25b840d091107f62ad8217041102e619b808d16ba156c00b883f005620e42d6827306ae212c41a86790d3202e440b86b1042e0f6a05cc0150ed2201a01bc0d7097a1a244b780b90f7200dc01887691556144a0dfca2f16ae06fa0f4c80710021bca0f0c02b061a20e2070c4fb0a1610d205ec80710022442046c08d106200540158839017a156c2018567002e16b40f885b70fd61df41fb81e103d22104594817d07f61dcc39c827d0db2078c21a84790e160384320845100ed07a641f81e903fa0b3c41641fd95c61ee43b48527106226c44038825106a0d6c52f8b4883d320c40f8845b005a22bc186838b02c6212c469882d12fe2cac21a802105062bec31a859312e6068c014837683c3100c05e85670b6e1fac3be83f70fda02344188689002a005c41f802b107216b441181e1108212f408780d7105a25bc13987b90f62212c373876910b21b0417982ed06f60ae41cb8395151222720f0c1f10e761e74002884b0d8208520dfc9a70011023616585ad017a07f40158839002e156c2908841037e13b404641bf965610d42be87470c4207a4023408d9772156c0f08835011a00b40b1884b072620fc41184bd08ce156c15f882d06f20d2a046cbb90ab606fc33a808d0c062d22165c5ad017a2ee42ad82cb063e0b6c2ad8521165610d43a38419071506fe0df8b488727156c290845b071613bc21a4383907e19e441183790aca22f218fc2cb017a2ee42d6855b0a421ef421a82db88fa0c7a0fecbb90ab60fec3b9865103fa0024525847b159219d427985dd12d907f62ad877307f60f8c3a3857f0c562ce2087c2af002a02c406b84bd139a07f43af40bd805620e400b85ad017a09cc42586c104e6212c41f8383021e0b6c1aa81f515f60a42087c825021e13ec595410f86d6055c1488271000602fc3c88afb021e1bd216dc83f0706116c139884b02420b6c428877685b7116c34c86790bc62cac35888130f4e0e44420837b05b6208c457887687231344298854c8707116c139884b0d3219e40a8817f02e605e44118791104a02ac148863d0bc607d42fb87c30b0a0d5417f86b11062203440b88650e422d940948835020a0d5c19543638d6223cc5b242db88b619e42f18b2b0d6214cc409854d0f4e22bc1bd882284e3117c59840bd802e00ac41c85ad017a1abc13886c10d0a116c0bf88af0a9a148c2758b2b11ea25fc3bb86350532214430c85df0fa220d4183872d106109c6416801711a620fc01588390b5a208c1bc82711082119c25e86c105b620d41a5c2b10682257216dc4bd05b62bec0d1835116f2241216dc45b052218f42f181f50bee189c0d1858500ea1b243df882484e320b40f88271106a0c5434c83990d820b26268845b12161efc3c888250c7e0d4c2f181f50d6221bc193427190461a641a0877f109e204c36084d108b6242c3c88193941618fa05ec82d11a620fc425802d0c06297c1988b23066e0dcc0d18835104a0ac405b893d05b61d4c3ad88650ed61c34371836305d20c1c4118019098a05744e58a2d16ee029c372839115d9023633889d31495006641184c50fe1005e2d68271032616c442383e111e20b2400b82471095005e1f0834b03e2023400b804d070602f200bc0170032258c522434b92ca1092164c1930b62211c2d682c904e10b3e1398b4885930f844788457086a116c27e8b48832709c416484f708b60b3c4118271059200ac41c85ad0326141c28288bb12fe2094425884715f60d5434c86770bda1ac440b875d05fe0a3e4c1882c832709c4164828f005620e42d6883103e21bfc45d897f108e140c14c834b032610d2167c2710592135c147802b107216b40f8817f059e20c422d88bb02c6211c37f88770a0610d41a580750327064c39942cf80560c1c41c42c996920a3c2d6850f059207443998804859309c44268847005620e42d683af130a1954287836d105a0d7441a8337051e0b3c1b386710ce620c4164874909fa2abc4248434859f00ac41c83af06da20b41ae8835066e0a3c423836710620ebc1ae89850b5a143c167866f08ea2abc21a862110921c8c3a442cf8f0a091a147c02b107209c42d68667059e1a445dc8831002a0a3c423834b0d82212c1d7833706ba0db441a882d06cf21e4439434b89ae087c22d85070a0a21dc2a68825109613dc2818147029a1a6433b897f086a0a0c57d86210bda069c1aa86350d622a0c4068817106a1dac3a6838f13c10a3e5dc871d0b76065c2f1834b094a13dc2fe828f0726212a1a5c3e10d821cbc42542cf8cc609c42d685b1108e231c3018b2b0696212a0e3c5f3038d09c618c82cf005616b40f8883916ba0d9c1f386c10e8e0fa42be855b081618dc1388afb07fa072c348818b0b45102e3a3862109ee2b021f3c3190b5a2d741b3857d005620e40f88b5707ce0f9627b83e484e318dc2d285a1177209c21f2c7470afa156c56089db0c4218dc1f285a10f2209c41fe85350d250f9e18c86c1059d0f963308bb907bb2c6c2f043d9868a20d21c9c8310d3210e21c1c34b16550d9e18c8b2b0632) (ReplayFast.packedGroup 6 0x476090811c823f048408f4137826e20921afc50d10490d6e285882480c7018c412406580ca2092064c0c9104905d60ba882486b30d6c412434b86e620921a4c36b104902fe05f882480cf019c41243458a22209208ac115104904d609a882482230444412411382262092050c4c701410d0e1a2869a810306ac04040138cfa004a194c677090d09b633e826c863f0d0c19442d780560b5a05ac67d01690c0633c864285ef1a2441041e98d0207a216dc6790ef50b66342872c859f06ac1b842cd868221c2165c68d11350afe33c8756851b12f4561427d8dfe222a137c6810de5099633d87e684c319fc40e4251950209820b8c8af02e106d61a981b484631a344474229816e1b1210cc68116c507de33d81f6842f10c411841fd859a1c7a0fdc5b90715079e33c89f283c70a7425941c78aba071a0c9c5c503c505f6160835e82ef261436e416d8bf221220aac2650ba503a634a80e90a6a12ba0a2c44f0a81050e34183fc827f0ebc19b802d104602a40ae80b90ea61d6c18086e3048e04a409685cf11ed04ce41383c7026604fc1f48319108e00b4425850709ee209421a86210c6e178c57481a706aa15c43ed853e827f04cc1f68143027e2d5a0a1c55b09ee1fda09fc57907c904ce22c8444825f253417a89148203178c2f686b510950386055815d02590366457845b02fe055205ec4f707c217144788503086902e60548326812b20b442d8830811f023c31a405f95e2209201bc62b0c520402011c66d05cd005e01588390046208c00b805e803b189413d85a4802f00dc41280231046007442385b1002e2d0c41f802b10720c642018161016e0c1c4188015055e250c0f487530eb6213c41a88650f56204c17982ef01a20dfc04a86c10972212c420817d06ba05143854095843e00b40b2884b165e14fa01bc037106a008c411802b1072007442385b1063216b41838831002a02541838831056e211c186882d11ce0d9c0a183411095025641a805300bf0c344164053867a0d9a01bc023104600ac41c8175003a211c2d88017063216b4029835b02da116c44588af02c621dc07088f502221aac3c4402383e2007442385b1005620e418c8095105a02e4160835701b200dc22680230d5a045402f878880472bec5748435025e008a02fc121170209441ab81770bf6181c0218008806f00ac41c801d108e025406c813f0b5a005c18c85b1017202f44188015105a20fc01b8133108100de360821f08b600dc1a683b904e218f42ea80e0806f20c41ab82c103e223343df82e1053209bc08888b9065e2c6c33486ab0b4e017c1f880370c2503662d6802b002e007418c88470b62025405c80bd1062005441f8839104a03640bc869903262104295821f0dde05920c9c01d108e16c418c8017111600ac41c801d108e025405c85ad002e0c642d880bd1062005406c86c102f320b41ab82c110962c8c4c58aae81b320fc412882d06ae0b041bf834d0772117c31e817910821a4444586c1109620a435481450b3203620bcc52b01ae00b4176884b07021d8205ec833105902e604a802b107202e405e410f85fe20b205cc02b1072005c41f801d108e025408784c5106a005415b838f100e1d843b3876d10b21c340bc89cb106a20b424483d70d82212c09f80b9045105e6055882502db1b0409fc13f1095043e41a86a1012a20b400e88470b62005c5a1883f005620e418c8403111627bc420846705fe20c400a82b7071e0a341a4810f07ee154c0b6410f897a119c077882106921d8442c848c812b03bc00e88470b62005c5a1883f005620e418c816106f206ac04a821f005a222c425884108ce043c25e883102f220d40fb8569070505e61cc816506a217b439382d3104a1d6446687bf0e960a0c5bf88b8812b00ac41c801701de0de4360884b02f21d0c09f8825064e1d6c3d58017107e12e404a4179803a211c00b883f01de0de426281ab02c22d0c41a86a105620b643a9875b0f5612343758467012b0254420413f92960dcc2924095802e20fc262801d108e06ac077837902c216c45a1802b10720c6424f87390d82212c09f82e902f220d435082b105b21d4c3ad870d0dc61eac4e5848d0dd6252c41287f102ba0cfc5b780f9025228b404a81fb160e086458e417986ba1aa416383991612079a09fc1f105a20c5205cc6e510490236230863e803b02345ae80170b5a007442583390f1d00760158839003a20c446485ad002e02345ae802b1072007441880b90d320bfc416883f066e156c21e81a3120a19e44278813141607f205cc01d1062005c046802b10722d742d680b8817b236441640b994be212c34c8bb90ab620fc41e830705fe208c416803d098e02c405c843d06a2068c36089050eb61d64427870d0dc2204c07a813f01a202f452582f7064618b42d1413f907e297c4258679078a25dc2308192817b0a0c1dc81ff03a20bf205cc4c7007a0544491870909221b144368825106a185c3aa8178803b0234015883916ba005c2d68015003a297c42580b9017a0d5441f86990cf2156c0fe85e316561ac4406881710ca1d744038973106a20b4160843b101502f62ad843c8173209452f884b0ab61b0428584fb1656082200ec015005620e400b80b911a620b400e882506b60dbc05e8834803b02e4416801711a60cdc00a883f011a00ac41c8b5d107a)) (q (ReplayFast.packedGroup 6 0x65c1e388d3107e20d441682b1016e097c4d0875b10821eac34883fb13ee25ea012c02306da234c1a5898506ba0cdc01785bf005a009434883fb006e135425b8823108e20fc41a882d02ba04ac3bf82b103620cec4aa82b50eb6119401487090f9a1eac079848901a20f1c18784250a46051201bc97b12f20dba012c84100460db41a5898506ba0cdc0168847107e20d441682b103622682011c089005e00941fd8023075e00b404f802f004a0fec1f880230c3e0ebc5a1802d107e0c3441181f9015621043438036811300bc012802301be022406f86a70b7e0b0427884ed13161e2433a83b908be165c31e40df8d4e199c2cd84f113161e241dc838a81130224294802f004a0fec01183af005a037c15681f9107e21044e3882c81cb0a9c30585a281bf008c35380df00e204643c440df805e00943c880230d4e262c1a6838b0b2e192204fc08b03f1022601186a70d6900de2938b5114d5009601186a7004a13c40fc86b517721a44332866708660ebc017861f0b7e00b401b84df175a117c31587890b4a245c045830b011200142134037804600940fc86910cce0ebc017802d061a022c4c5834d07720e2c18680230d4e009427881f90d6a1a44333802f0c3e0ebc2df802d0c5600dc5d6841d030a05ec3c4808a808b07a441a402580461a9c21983af005e1ad429481f909e213b42758025054e011402480890d86027c17d830e813f00b417f808a811300bc1d785bf005a07ac329807300ea00741e2832b02420c3407f80fb0e16022a024c56313290116012802309d613b41d7802f0c3e00b418281e5008a12d40248077169e0c4426f40498d4e1ad42948433054e07e40ca802d0616022a022c2a5008a01240a08076809301c418880ec808b0a94217897b09aa0112012c0230d4e13ac27686b5085e0ebc017861f0b7e00b42d286250c5a18ac5d68025060a0c4426f830f008b1ff400180e507de0122012c0230d4e00bc30f83af0b7e1ad42d2862b175a12dc2d385630c4a13ac27681f9005a0094183882309be0574564830f001203445db804305fe109409583c701e61c2442c8489107d009601186a7005e187c1d785bf0d6a16943158bad09e2169c33885290866158c312822f066618b427584ed03f210bc01680450012009403b8089061a1ff425a84de811302240a484b5011720fc42088350f0e20b2044c3c502de0c52012cb3900e2010c1d48425078a00940b782e70629011600183ef084a0114038808b07520f12022c00300ee013407e80de804700bc2df8023008a000c0448525086a115c304870f04e20f6c3128443084a013418381eb0d6a19a433085a6811300bc2df8525086a115c30488df04e218fc31a844315f62c2433686970d520222011c6f70ac600bc30f85bf0cda198434b86a90d4a10d422b860911be085c138890707b618d40448651084210942d3879f01fa07440118053908e209c41a883100a620b2044c619075e00bc01683f107f6167404f4045875e00bc2df802d001201140448525086a115c30488df07be09c431f863515f6186458486690cda198434b86a90b4e0fc404fc1d505fe027a0eac83f108220d441886870a4e2b8c1c7851a813f00bc30f83af0b7e00b4183897710460bf426f815d02560344215802901e21c24248828f108d02262df808908ae10d435286210bf205b446e863704ea08b457d40898b7e00b445b84350c120f7c1ed863f0c6a194c2ce830709be1082022c02f0c3e0ebc2df802d0e720fec21a84570c12237c1ef8635084a10841ed863f0c4a00a402284b715f6022445481eb05fe2544411812b105a239c0ae834f088102263348316805f0224017808e810f00ec1458086811f20b41b683ae805f023c044802f0632209c41d8246805f02240478847107a00bc41883af0696261401688ff09422322017c3af06ba20d4158898503620d2c19b867f005a188c1c786a10ea61d6c3ac876b10ba1c0c55482870496084c084810702162b1c2b885ef046e0a241c9802f010d023e016809f0c0616e419c8621011d02261b2883d059e0f9c21782a3168600b4423883f104e23fc15282af03aa0f6c0fc8463016e24ac1f680890f5a261412c875d07490756016883f09860f340ea831106f1075629481b10bc6075449943ed836202dc495834f11ad0f9e16783e592d620b2167c83d06ca1a9c15182cf107e07e41f280ab13f220b21f2c83f005a20b4423836d1052069c0808a58859f00b40fc83e5107e130c4238a81059e0f9c41143e5907e02dc0fc426d9052214c2f1826c86cb20f41b285f9005a1a94429883b054620b4423883f104e2a0441183e512561eb41f3c75d12862cca1f2c5f90d4a02dc1a586b486cb0d9421a883f054600b4304843f11be20f442383db104e0c3449c882287b7170448e4365907a20b441f82a31686211c21a83cd005a182446f892f016e1eb43d4875d10ba0f6c10b836515f610fc225863f04b216b40cb89a487b700b446f892f0f5a1d741fa43938de2225c3c08a1e871716fc2fa43838b7e129a1c0c3f30982104a0efc1df13210df6260896086e7200c42b437190ca1ebc547414b829612c209cc4c7007a04e44914297822608e20c1c1490ffd057e14b815e824304840c1436f824214621b5c1210a390d9e090837c819f0484067406d824201b2034c12100d1) (q (ReplayFast.packedGroup 6 0x2ac41889fd15d2247c4b5400b805a002c41f801d003616b42dc85c1005e15ac02e830d0d2201344258823104e211c41e81a70ee20ca401e82030f1607444d583f10ef100be2248435001620fc00e801b0b7200b4186804d0b8216b427584ed13fa00bc348884b00920fc44118827108e20f425a80ab065200f40688ba8809b2cb441140499096208c4138847107a0ca41e6803d16a900be016830d001620fc02180fe803b002c00e827d00b900762df80e5001620fc224802d0bee156c3b98043061a10d407f89fc80370c2c00580e508920bfc00e85f70ab6017434885a3086a13bc276804900350076186830b001620fc072802d003a18f4227809e803b00b4005883f06162bec17f83bd0892212c2e485d70bb20ee4319879101ca0174348890b0b4612dc00d822b0d32209c423883d004a0c6451b400b861600bc09985d900160b142eb84770cea1a0c060856b0bee03940e6801d05ce16941de80af07f900be09985d900160b142eb868305fe176c2b585f70b7e1704017400b85fe04cc2ed856b0bb217dc00586670d220c2c02685bf005f0c3407e802e809b002c348866705fe04cc2b585f701ca00742d283fd08b6087c26b863d0a9a1e44186814d028e2a0c017c827106200b442b8837109620d40178015100e211c3b0880f0a7d00be15b838f1046211c42083730d39007617f80e50892167c017865303d618f400e854b0a8e116c07983c4805f167c348866705fe04cc2ed85d90bee0394002818b005e01342a384990c7a0ef4173404d8cca199c55f830d013a03f441880fb104d00be27b845b09ae23d4026842880170bfc09985d70bb213dc0728449018a002c2d1802f023e135c00d88f5000a012424a80cf009b0c34026402f87fa11cc024830b0037194c017400b818a0bfc09985db0bae15ac2ec85f701ca178c01685ad0c6218bc2df85c10b2a0ff4266830d08e61a0c485883101d61ffc16082c30d121514004800b019a127400d8b61012201dc140837f1096208c4138847004a0dcc0d3812f0e6e09a2062c2ff0266176c2eb856b0bb217dc3de87790b5a18bc2df85c1028a07ac16180490d060c3441880fd104e03ec42b847f005a212c4118131106a050c06b8123018905160e88075061a03ac40c8857005a20c40a28675055a0b0417b87611096209c4018846828b13dc03a853b092615340a8814388fe00b44258823104e04c4423883d01ae13041b9803d070904ce224813281cb11242ea80e5026713dc21a40e58baa112421a883f02562224186830b05fe18ac31685d50c52112401684eb09de13b44fe88231062209c05581330c4a1fd4344805d0a9a0e4434884b7107a00f40a183c506fe03940fa8319108e0ca41e687090f16104c50d80f481cb02ac41388310bc617241aa82bf0ab615dc32b87610e1228ac07281eb05de0bc44ff81bf001626320a1c2df06d219d42ad85c882672224185883f104e0bfc41889fd09e213ac09586790c56178c09984b70a9a0efc1dd88e504f21a641958141906a0d1c1b1413393fa20fc444830d104602ac185882705fe20c4278812b0c5618b42ea85e300ba189c12d827f04f204cc1df832b106a0d1c5b281210ec104ce1c883c5107a0cdc1b481210cae1d8439b8a40825700b4425412190b2203c180411f8b96116c450411d93fa10d208cc6270c79033e22d85bf0855017641f80cf06ae0b04021843315fa1fcc2c188e5073a118429d805d0a99033e18682ff005a033c07fc5e301db212c41a834701bd033e22489fd019e15ac21a40cf889200b44fe8831086a17dc4258847106a210401288230a7e0e3c15b86e880e701cc03883a905c1017618684e10a8e1524224802d06ae0b0402184330baa1fcc2c1824f130e0ee409a863d083e0242021c44906ae0c3416082ff005a10d427584ef09e213b427b89fd13160ccc3c4883f07360ee41dd839d08c2153407684e100ba033c0028043045e0934048405d8236026c126809d012200a442588411062208c02e837a819f002406782250542172207ec35708922434199807108c20604278853b012e153417384e110ae047421a85f7039a15aa079c691000e0d24079898705c604cc54240fb907a20d44208823098208ca079c349066e178c27b883f061a037e425884110461a64146402f8c7a18dc003802f09d613b406f845b0a9611842a380f3078a0da416f88630a3d03ce1a6827b075207ac0a48563095e23ba06fc007169100be31e8007005e07ac13d80df01e60d241b5845b05be10d42b081430f7903ce003863d078a2d242a540df930e145c1a4854b078900be31e844f0c6e001c2b182c3031610d42d085f7005e116c1fe8683107e0c3404fc84b0113211c41e88270026208a017c36b0a2e0d2436a402587b2212a011c835067a20b2003c023005e16fc3598025006e001c45b8246806f0a640c64007805e00942df80230d6609c44c2835d00ee001c116816d048d001e01b802d005e009427e819d0a6e143c01186b306960d742df80070ac610d408f862102da099c3948191076e0f042d285a3029e106c54280d1013a20c4017884d00460d7419b8847011e20d433f8610806f009427e80230d6626141ae802f0b7e0aac24d84950c4205b445b821b09b608b40c885a4804b00bc011836d06960d7419b802d004a183c42f872f06de) (ReplayFast.packedGroup 6 0x23c011802f107a22240808847025e209c48f88d8825f008c060c30b111101de034883f0082215a034c02f107a04040478699108e17b4034835501f901a642380230082023c0808889005e20f4077847f009a01a41e685ed05fe20bc1858831104e069c18c803d0ae21dc440488110faa1f7c3ee8269050a1ebc373878d082e26ac2278077093e191c270895880ef0fe437c8783151204e2034c5ed0b5e1e943ea87df05fe0c2c43286e70e7e20c40508826805f0104034883f005e030428184f7065900be0478041111201a441f885706aa01dc017882680d30104444810101de023c34c88470bda1abc011806906aa037c13e864f12d501a6444802305fe20c4185882700d20104096c02706b627f4196838280d3211c0d3804108b6023c2f6867710d2255c30c828300d1040644489f9004501de020802300ee0622047c12b00831b040208823005620e401182d1108e212c1b6808f000e014c5a184c50086057408f85b1025e236442380070b620b441b6804301561a140ed81b3106a05e4354837f020209b452387610e120a1417780f90d3e292208fc02b12d620e2021c1330d4a2742020c1e10047010434c88470bda20b4011834f0cfe010c411821d051d010e0158839105a010402188468223140c06c832d018102d6013818880830104425882d00460d3c42381b1005620e441f8053000e0d7441a80b5027e2ccc070c7b3108d02d6416884b005620e4020805306ba20d4423802d00460d3c33f88ff071e015c41180a9048205743a9875b0ed61b8c18f812c80af00ac4564041909620b4011834f108e06c433f802b107200b4003854f008216c41fa875b0eb21b8c3d5885d171e02d451185ef00ae208c26280e113ae051411d865d0b79015e077830702da20c2020c847005a20b4011802b1072001c08f80b7069e06c433f882711fe0abc49987530eb6219438686e30622208c262869f01c22dbc22380570081008e0888023107e1b0442b4111905a008c0158839064220c423f83510d32211c2f6867f043a06c4169830706f1008e015883910960d2c0118053875e20fa011c84b005a014c418802b1072212c088882d108e001c18385b1104613144f683d307ae05ec423854f105a19fc41a802312220ac442287530bce0c4c49d865a80a7212c08882e9005620e41a581f1000e076c0b88052822320b4088884b064223fa088c82d11fe00ac41c8827108e06c433f802d0696001c18883af0a9e208c41f8379028213143a9875b0eb21eac42e894113e604440bdc34b02e31aa409941118ed6219441682af108e06c433f8161106a008c350838f11c60c74509888d050e280c1b0406590ea0a7c30a82930222045c032813682df20c4128882282db02dc2d88943080a1d4c3ad875910ca1eac370885d016a02020b5c9e50f29057e1bf8988829f1abc59341498622209a0a3c2b7071a056a0a2c0ab014a133a0a1c82d0cfe0ebc41e814106f229bc41f4141905a23fc1bc893282671ad40fc8aae823f06c433f83ed0cba047a097c54f15960f343d687a90e422174451856d047e08f4070406580ca002208fc4c31189003e420882d1062003c41f40ff853603ca07ec6770156131c1e684be81f720bc1ac83c481e720bc43a83c481db150c31d40eb90061cda072c129020a0caa067c1e1104503360138842818b211c33e8319107a0f345dd87748183009c1c1400f81621a0400740af863e0382034c0270c75007e12b8255003e01a204fc17f0a99024631b8027805a212c0488b2b108e19dc57485e31112002c41e801b105a0d440d8802712ea16d447f40919112002c04f801b108e0244416409f801600b442585e303ea2cac27b89fd107e027c00d882c813f19e41aa80b700ba213c4098af680bb216c19388fe801700b442585e308b6002c41686db00ba07d459585c5017a0d4427584ef09e2036441f837910460b340b58835108213441c8845d121623941a687910c7a1a6413c82c9066a209c33881c111a90176016884b00161b6c416845b0bc6017427784f109ee27f428f80d9107e0de41a98823059a05ac41a8841135e13441c88903121623941dd831515fe057a02ec847005a212c00586db105a11242f18ae9086a06c41a885d512ea047c41385b104fa210402e882302d620fc42b8751051d0176016884b001620b45748043804e2cca005c02d10961124072800b00ee017441f811f008619e4413884705fe20c40ed809f15d2261c15e882f06921f4a04fc5e309de13c44fe851f0c8a1a640a0409189ee00fc41f4043803603942fb84490bc600b422d80770b8a20fc31e829911ca04744c384eb072205c402180ec80bb116c072805d0b8a0ee431e405d81ca047c005805d104e16c4423405d86fe0eec18682ff00ee2d0c072811f08b6002c2f1802d0d0a01744138391109620c44118ae9108e076c4348a47169a187414587d50fbe219439f82ef05da06b415c894480ef039408f800b005a13dc42b80bd104e212c5748355005f1a64327884680370c34005802d003620fc27b885712d6212c34c8b2b108e20f4574854f003b0d5426e401b8016178c016804d003607d400e830b10962cac411883d104e27f41aa80ab02421d8438487370142236200ec00b16ba25aa00dc04d0016178c016884b1046211c41e87a5079a1f743d5848905fe)))) (q (q (ReplayFast.packedGroup 6 0x20f401f8197041a019c451806880ff007401580971071007e009835f1095004e0098081005620e400e801f135e208c47f883101560e64024882d11ce0d4c169881502ca1d6c11081510dc60392024c02b1065004e07581f105d20c54013801f010203ac4118013005620e400e89af108e19f457d804908b6010431d863f0fc616b42df87d70a9e15bc0cb82550442089c3134049805620e400e8afb104602ac07581f101021abc00f88470cfa02240268319107a01242278407079a0ca431f816909121d8438485cd102a1ea44ff869f06fa0dfc42e86f90ada075c5874013858202ac3448699005620e400e88470bc62bec009883d08b6010431d87e30fca186442c881f06f62104268807f02ca15341bf87ca80ff2bec4d788e5077601fc110898b0c1a10d2009c02b1072007457d88470bd6178c0f88403098e00f40098329089e1c243c5863f12460df44d585cd010a2a741fc40eb810200ac41c882701d60c2c41640eb9046209c34c88470cfa00ac41c87ef109e204c3dd85e30312013441e83cd0f35020600f8081003a212c27c86ec810300ac41c8b231095007e423867d106a0204095801f105a02dc13082cd10461d4c3ad87590bc617942f58a810f5621741bd806f907a00ac41c8847035619f400e884115f609f422d854f0b6218ec5a0865b0c3211a40b5401f906a04ac1a380810d42211c33e802b1072033c00f828d0d6203f4420880d107a2364432801116ca222a00fc01d019e02ac015883906d220d409583470102211c2f185e50bd62bec17f807310621a2407587070e361cd400f876f0ec61f9448c88e3100e0104037801503a6013450289ff1289007e00e80cf068e00ac41c836905fe20c407587a306f62104055871b145a1f5415b838f15f61a84381831d0422042c12a801f0d9e065c22c87c7018a18ec297827d0c320b62075c2b7071e1a24350801d10ca1dac48c880703a6018204bc84b06ea1562040c8470cfa04ac08f882d016e21b416687530bca17ac3b588ff00ef0ac419f86a1003a0e3c0f4870304c6040203ac1c301920b9a020c45b0c7618fc30c89810b7d0046444885700ea0c1c03a8041012e0c34473882d01de211c41880770ea61d6443286e110ba03ac20181110a9e16c40ed808100221dd2075c8470082007403a8097061a20b40bf883100ee1d4c3b58865055e140c34c83530cfe05844738319107a03ac27b8975086a179407b8835071e038c40389190203061c03040f782ca1c5422640eb8bd604ba03ec34d02c901de1a9887280eb215c00e807700fa0bfc4168075106a025c1a980411046211c0d580a905a61d6442e86e10eb61b8c3a987e102c2135c1d58afb08b613dc013897f0c7616b42df86190a9e162c2c6877507e207641e3842300de1e4a03ac4d7135e0e642ff8075102a0e8c27b87c880fb01dc04b8041003a208c418807d106a03ac416836915f6116c03984f70a06009c31d801f0bbe10d2075c38f068e03840da80d101ae04ec420407d906201dc26b80970082007442389af020220b40be8afb08b613dc281802712fe18ec21a85090b5a16fc30c85df07aa153c4c08255093a1f8c0cb83c70fae1dd203bc0970d32010423f801d00fa20b4067836910ae20f417f883115f603ac41a8073068e03dc4208131099a13dc281801b086a007c03f8223078a0ea403b818281ef0e3c15b803d0982035c4d989210ec21d9c3b6870d063a048c07b40eb803a01f4416836910ae2bec02081f109ee140c00d8435044e1134075801e80fb215c423804103560c6404b83ab003a0d4c411883d015200f4169875b0eb21c3437186e10812080c0e8825d0202049c41a806f945a01bc0ac807c824f26bc1cc82c702ca20540a883a301e219844f5410185a201040f88314812f14144254075935e0e6440a80750442025c19540eb88c2173431f40cd8d5607f2056c2f305da0aec363408f80ce10d2020c82711120c440204077803a05342a183a904fe0a52020c01d053a04ac47f895112d6033441e8041003a140c27b8ae9086a1884389406993b210d2020c82d055e208c344801d053a1a64423867708fe153c2d780690082215c3f7835301521d4c3ad875910ca1dac37586e310ba2b4403b883509ea22cc09e815106561afc082812680ef0e3c471880700ee0c72020c8470b5e153c15786990cee007419b8875135e010405488350ea61d640fb838f10ca1dac42e81b50b520c74568807781a60774085847080d3211c2d7854f055e1a2434c8677003a130406b83f30f6a197c0ee806900ee03fc1bf83a704021d943a987d50e9e02b42c5861b08d901de1a982dd02be07ca034c01d066e21d44d7879703e5010619b83b110e900be4bd814b0955008e413884b003a00ac41c898500ae0a6c4238529105200bc0a1819704b2112c011402f805620e400e8529130a1d1422b802391c21ad200ec02f107a008c444830b104e023c18c810100ee010442088d9108e17b434c8355034e04bc2608687007a03ac06b801d101209a403486590aa20a14296412f8cee0f2c22a86b080d30bd43d84041805e008c020888900d220fc097830b104e0c6442381a7011e01dc1aa883d02021a642f68677099a11cc34884f70a060dcc35884350ec2205c409874d0fb2270c2b883c707a212741ea82c30b8620d44da88d8825f) (q (ReplayFast.packedGroup 6 0x5c0028125085e004c08f80c6800b02244188037106a0e3c15b80151046212c4448013107e005c002884112421d8442c837b13f900de01b804100b7004c092811f0282038c22180688083022401bc88900020d5c01b82c10026049408f8041019a046c06540378b7e2224000801502460d5c4258013107e005c0928041000a0d5408d80df0bc6038200ac0c10003212c41680c5023a00dc41a882710620e3c1a082af0d32004c41f86791112005c08f808d016e08640f482cd0ea61d6442781d703a600543b586e10e060c742e88109021604bc0258061000220f41e4805b006a06a436b412f83460d0c2f8823709ce0162046c141023e005c0098125011a0d6c071408d802e116c0978056806f0474413882d002620fc33c88891062005c08f8141006e239418a8089107a02340d0875b0f5604cc21a845902961e440a180b70e562104269890a828705040448133086a005c1ad4133823e049431089d90d560f72046cafb011a01f2044c017024a116c09780890869048e00b89fc810b047c042411d885e20b44188699002620fc4448017024a047c010831502c627f410c884f10261eec2f180e2818b005c44480c50b820a940a58013024a031e01380e2818b0a9400b80270269025e16280bf0285011e01f8046800b16fc00240858026049404b4005824600140b5404b88b62bec01f863e802f005c5a44047810a082c12c401d823a1c5c0254013802e004c00e884b018a1b0401382e911fe07c41688125023e05b4023811c818b05d4444404780d21c8c38b80468027004c00bc0071111004e444884b002e007416886c1023e049426c80bd02ee004c062817907fa1e7c33280c70396062c27b813282f305dc26c811f024a11cc06381cb031e062c34184ef026503161d588aa802f212c0ba801d02f220c4411817b0d82009c41e811f032e251c3ac86e1002e047c0928069114e188427b80c4802f209c0b68017007a26e431b417b8d8202f20bcc6c102ef009c08e417590961b04009401d803a2222087c2a912690076087801c801b219c0064171832600320b7c1c7001902f605e800c82db102c006416b842a00320b4c3230019057e37e800c82af19ac00640bb817600320a5c3eb001905160de800c82871b4c00641419656003209fc1b9001904f60e2800c82770cc4006413585220032099c9db001904c6139800c825f07ec00641278c3e0032092c55b0019048e39d800c823f16e4006411d8e620032025c04b00190446181800c8203078c00640fd8c9a003207bca09001903ae29e800c81cb0e2400640e384120032070c1570019033e092800c819b202c00640cb96ae0032063c0c700190316560800c8187281c00640b195ce003204bc43d0019023e52f800c81131484006408593320032040c1c9001901fe2e2800c80ef0f8c006406f87d20032034c57b0019019e2c0800c80cb157c00640498aba0032020c9bf001900fe0fa800c8057171c00640238c06003200fc3e100190076425888907ca20b40f886c109ee00342ad801d0b7206ec3fb401d801a16e44ed8b2b006e07aa008c00d01960a843e78009038e0d140084013801a16e40fa8afb081618da006c0131112003400e884b130a014a008c1a5086900360088013004607c40158839003a211c425800d01de131400f80ab000e05dc41486850b6220b44738a8102de09444f682b507ae1f8c384801901a200fc41a8261067e1e1c3ad80a70dc628b42ab403f873207b200fc01d005620e4009884b130a010a006c01310960044011802b1072211c41180cf105a0034183883102da001a006c01d019e20b40b080110026008c4738823005620e44258985108e19f40ba83070f4220c457d8007078a153c2d8837f131e12143b082b50fae264c24186b70019004e36080118026004441f4013803a00ac41c801302fe007c020835f109601240f8830710620784416884715f6059403e802106fe018c5d887f9089a00fc02bc35b0869010600e801303c20124473802b10720c1c418882d108e02dc4a187530eb61d6442787e10f562174409807f0d321eec57d80c50bc6010200fc013005620e4599801d005620e400f88750026078441a804911ce20b415886a102fe211c33e838f00ae212c1a086b901c603843a98759109e0844432876b10ba204c47182db15f60f1435885e31426030c12b84e5011d015e1af801f802620d401588391666004c0f0882d003e04aa024c0570025007e423867d016e09bc3a982cd0ed617942f58076802700ac41c8013105e007403288310ff6019441888ff1046007c423867d106a012441680b110da0b3454087530eb61d642f185e50bd61eac42e89c500dd0196174802b1072004c417801d10ea019c0f88069062a0b045c0835b13fa10d43558227019a0a5c11c8065036e04d41294069804e20d4033802b107200744238afb00d2116c020863f0fd216fc3b48b6480d300ac41c8013003a2bec03381f1003e01a4227863b0c7e17341ad89fd065901a60f8808880cf00ac41c8013003a21d4413829b01fe019c41a834d004e018c12b822706b60472033c823104e00ac41c8013105e0074185882d0162007c423834110da0b5c3a98759108221943b5885d100e1c0c0e8821100ce2ba401f845b0721019e0158839003a21d414d830b105a211c0c4825504ae) (ReplayFast.packedGroup 6 0x3a429880e70f2210d4003801300620d9c17c83c4802714c40a084730d2a05bc09f8a4b00ce03f42ee80ec800b00044118003107a254401e882d16ba002c1d58857107e0de4026800506a2068c22089050eb61d6438686e1027201041034005801600fc57d8875003200141cf83a112ee1184031829504ae177c2c3400f801604ac18a800b001e009c2a5815e801f000436d86990d5e20b441882af1046000c41e800f0fde02a41a987530eb6213c432870d0f56204c00f8841002620fc026879b0f76079c34f8015078e0f3c1e480eb02b617a41ca889680270004152800b0056052c418800307fe004c2668017106a0d9c47188b301a22064256814d0a620ea40a082770869007e00087af015205841f980d7098207cc1be837109521a7c00a8395006607742378860802f002c00b834d08c2009c0af40178002002c26682a50296000c1ff802709ee02440af84350a861aac2ef8acd095a026419a4013854a00ac0018145007e03ac08088a708c2005a007c1f1054a1b6c34c882d10620abc4118161000620f400583ab001e0d4442b883f06f201344f487530eb61d64432876b0f561d2c0f3801f106a0e3c471801314060c7414380d3021a00dc365871900aa020c0d783b30489007e00089e90eb61c343a98865055e0eac07d837f069a13d434585a900f22ad406a81de80332bec0794017800201bc0ab804f10d6189a00ac159141d003e080846100560c4407f887512ee003a009c001105a23fc157882300260ed44aa875301a600e40198865028e056c36682eb033e2722007c0170031002e000800b000620f4261882d16922d1c34280230276005459180b7069e20d415886a1003e003c18489511726068c12f87530eb61dac3f084e906261eac052848909160f241e7865900b21b3435180870636041c13586de801f00040118b23106a00544188311001e209a00fc001105a20d4158834f016e20f4261847f07fe138c41184a11376022c19d88270eb6119401587ab016200ba00cc003054a0062005c00b060e2d2400582e90006208c416883d003e23fa018c2c701c9002e0008b49001620b41888003107a20c44138053055e0d2c1ae8985106a068c1c78b650ec21d94248876d0dc20c9c48480b300761b92005cb490006002c4168823107a209c00fc14f094204ea005cb49003e20b4411883f106202a40ae8001000620f426483ff017600ac01182a509fa143c1ae800b0c7e20d424b8463071e01c444c83ad0a720344508401f96920d2c05d4019828a00ac023401780020a940018875007e03ac0a2825900de095403181ef009e083a007c1db03d1000e007830d00060c1c0074003905a00044188017107e003c00183110046209c00a8b2303b60112007c00f005a000a007c00f0262000a007c003002e00640248841104620b441f84b9001e1eb44a8875d017204ea00cc017093e007c1748823105a254441f8379009200040ae84c50006008c021813b16460cdc19381a3106a230c05384410ea61d6c384803106261b8c00c8a2d1129012600a80028087049c001401f802e234c001802300fe023c09d8b23066e0d2c411882d106220fc41a8241071e1d4c3ad876b0dc602ba00bc01f000601fc005c0230a1e01a427e80068007212c5a48017017a00045a4800300161002001cb49115e000c22d807f12f2027c2758986803b23941e187b6802f000400b883f1692000c00e845b00fe0d5400580df0bc604d431a82990c4e10c42198986801701fc22d84d112161e44005863e802f2d2405e401392a20252001c003061a2d24001885711a6212c4168001115e007402180d908b601fc4bf82830f22242c200842900520c1c00081a31062076c1bb81a080072d24024884b003a004c012800105fe20c400e8013106a0adc03f896b069220bc34c807316ca0e3c3b0876d063a04141ad802701c2000c05f8016802701fc1a4882f0026020406582e5022604dc1ad802704e201aa024cb491096007441688230086068c1a886db017a116c41f8379120a1d6c3d58027138a04d442084530f21010e05a8826800b0e64002401d80fe012a00bc06b026d004e00082c100fe0d240678171086a1ab408a832f0f120e6c1dc845f0231002604b867100ca01d40044007809210d2000c889000e0bfc00040079112001c00940158696010a009c889169220b44258015003a005c1d58351000225440d1883d002620fc174882306f2131c01e89e7120a1d4c3ad87590ed61c343d586e10e9604e407a81e701a2047c34c805f0082016c0ff837f0732015c41a85f10562284a02fc351120a1d6c3d586c906f6029c1d9870501b9016e0008951002601040ff81d105fa015c52585e302d1015e121824504c601ec4c84041850a249200ec01d111100de3888166803b0054042400590ea00142ff8056802b222400a8017860e000200ac84b105a00044a881f1002620fc41180150d2e005c0d18351120a1d6c42787ab102600dc1bd87bb1082178c1fd801c802b212c416800100260de42df88d3024a0054425882d002e0d444118013107e00044a881a3120a1d6c3d586c106f2234c5dc81250cea119401b837b091e21041e388be806f1b0409640178d8222242df804a802b292c1638077106a01a42f182cc800b0b1c1cc835900bd000600b802d11120004186800500b6))) (q (ReplayFast.packedGroup 5 0x141ab82c10b660b9c04e800d107e131c33c800f0da2048442c83250be217a405281e709161fa40cc85550cba08c434786bb136e1cd2006c00506ae0b0417386c107aa009c002835705820b9c24d80f68013000441780050692208c0038003107a2aec1608857107e131c4208009032e020417280cb0d1e11ec089809b0e6a1cf409b835b01a22194386806b00f226b2004c0050692215c160800305ce02fc064800d0036030a003c001000a04f41b4803f15f6095412c8211000e002441a8b65068e1d843b68702801300040028369007e04f457d8255003a0884113807d0c4e232a003c00506d204f400180090022001a009c96b0009003e00085b30ec21c2439b80a0801700040ed8835004a2d941c787610eca0b2c3b686e10e0608d410240078416019a002c005060e0004005882d000a001c41882af02fe03bc0b08003107a0eac016884b16d60d4c0078311104e2e4c0ed85890342068c43f828b050a1d4c3ad858f005200d443286e3108202b44c784d301a20e5c08186df039e027438080db012604a2007c001000e00b4425835316d620c4157817f000620f4188803f15f6209c5c9800f106a059403e89af06fe0e6c1ce8461131e0a543b086270922089c16a819704a9003e00083530d320abc5b2838f0ec212443b682650566206c381831d0166028c3e2819b02aa041c08582d912920fcc2974007800e0524000835f16d6212c418800316ba16240d082830ea621944c7837f01f62d9441a400780020d7c5b5884b10620abc0bf8311007e2bec43a8019104e00841bf898f0ec212443b682d5032e096412a8063042201f43254005801604ac00086db1046000c41e800f12a200f44168b5d05d2002c00280a906a6001c41f804d04521c2409c80f50026068c02e805f0eb61eac0f34013800200f405482290e1203e40a8801501ea04e43f18353014e0ba40b087fb003e20d4576833b0c3a07645d34007800220b40028353104602a436d8003107a254401e83ff002e054400381a300ba11043ad84b709821c3442080f10d2a0922003c001001605cc3c88151105a208c0548003107a254401e83ff007e001c42084c112aa11041588197106a26bc00e40078d2a133458888190a0614c40738435000e004a00bc001105a00141a988230152002c36d86af000620f44a8803d16ba005c42083f30982007c0d1805d08821d6c3ac815302b21e343708381082a080c21b81d9070d007e00084c107e60d4c054803d02c200fc57d87fb106a0ac443689550ea61d6c0a981590fc21e341c08415089e10dc31d83870c32164200bc0010016000c1ff8695099a11cc58888190a06) (q (ReplayFast.packedGroup 2 0x14001883d1062208c55d80071082002c004800d032e020417280cb0d1e014439a87370e7a219442c870d001e20fc26386790da202ac0f382bf091627fc09c8890801f00141ab811b08f60b042668503093a01b421a811115fa23940878116801b000436080131062208c00386af000620f4005800906aa) (ReplayFast.packedGroup 1 0x1112000417f800480030004002813110950006002830d0002004c0f886c10d5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h63 h64 h92 h110 h120 h122 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3840,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z992 u28 28),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2788⟩,⟨(R u7 Z340 7),Z1177,Z2119,(R u57 Z2956 57)⟩,⟨(R u92 Z592 92),(R u92 Z1422 92),(R u110 Z2365 110),Z3425⟩,⟨Z804,Z1554,(R Z2592 u122 122),Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1051,Z1865,(R u120 Z2833 120)⟩,⟨Z444,(R u120 Z1223 120),Z2177,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z652,Z1473,(R u110 Z2381 110),Z3458⟩,⟨Z873,Z1585,Z2641,Z3706⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z4144 u60 60) u124 124),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1097,(R u101 Z1934 101),(R u57 Z2914 57)⟩,⟨Z476,(R u121 Z1268 121),Z2232,(R u64 (R u63 Z3267 63) 64)⟩,⟨(R u71 Z736 71),Z1507,(R Z2457 u46 46),Z3524⟩,⟨Z906,Z1646,(R u120 Z2680 120),Z3739⟩⟩,⟨⟨Z285,(R u7 Z1139 7),(R u120 Z2057 120),(R u121 Z2935 121)⟩,⟨Z526,(R u92 Z1325 92),(R Z2273 u124 124),Z3335⟩,⟨Z773,Z1533,(R u121 Z2525 121),Z3574⟩,⟨(R Z940 u3 3),Z1752,Z2748,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3866,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u92 Z1001 92),Z1827,(R u120 Z2793 120)⟩,⟨(R u71 Z364 71),Z1193,(R Z2139 u46 46),(R u63 (R u57 Z3012 57) 63)⟩,⟨Z605,(R u92 Z1428 92),(R u110 Z2369 110),Z3433⟩,⟨Z833,(R u63 Z1563 63),Z2613,Z3651⟩⟩,⟨⟨⟨Z141,(R (R Z4014 u60 60) u124 124),Z141,Z141⟩,Z1064,Z1869,(R u120 Z2886 120)⟩,⟨Z452,(R u120 Z1228 120),Z2194,(R u121 Z3138 121)⟩,⟨(R Z675 u46 46),Z1493,(R u63 Z2392 63),Z3477⟩,⟨Z878,(R Z1605 u127 127),Z2645,Z3712⟩⟩,⟨⟨⟨Z186,(R (R Z4159 u60 60) u124 124),Z186,Z186⟩,Z1106,(R u110 (R u101 Z1939 101) 110),(R u57 Z2918 57)⟩,⟨Z483,(R u121 Z1276 121),Z2241,Z3319⟩,⟨(R u71 Z748 71),Z1511,(R u110 Z2474 110),Z3530⟩,⟨Z910,Z1723,Z2689,Z3756⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1148 7),(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨Z538,Z1341,(R Z2299 u46 46),Z3341⟩,⟨Z783,Z1537,Z2544,Z3579⟩,⟨Z958,Z1758,Z2762,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1023,Z1841,Z2797⟩,⟨Z386,(R Z1206 u56 56),(R Z2143 u46 46),(R u121 Z3039 121)⟩,⟨Z628,(R u92 Z1437 92),(R u110 Z2373 110),Z3441⟩,⟨(R u65 Z849 65),(R u63 Z1568 63),Z2619,Z3661⟩⟩,⟨⟨⟨Z155,(R (R Z4047 u60 60) u124 124),Z155,Z155⟩,(R Z1075 u69 69),(R u101 Z1892 101),(R u120 Z2898 120)⟩,⟨Z456,(R u57 Z1242 57),Z2220,(R Z3183 u46 46)⟩,⟨(R u110 Z682 110),Z1497,Z2409,Z3501⟩,⟨Z882,(R u64 Z1616 64),Z2651,Z3718⟩⟩,⟨⟨(R Z191 u67 67),Z1121,Z2029,(R u57 Z2922 57)⟩,⟨Z493,Z1288,Z2254,Z3325⟩,⟨Z758,Z1518,(R u57 Z2493 57),Z3550⟩,⟨Z917,Z1728,(R u37 Z2710 37),Z3767⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1161 71),(R Z2086 u33 33),(R u121 Z2943 121)⟩,⟨(R Z567 u28 28),(R Z1364 u28 28),(R u110 (R u101 Z2311 101) 110),Z3384⟩,⟨Z791,Z1541,Z2564,Z3594⟩,⟨Z970,Z1765,Z2773,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1034,Z1845,Z2806⟩,⟨(R u65 Z424 65),(R u120 Z1217 120),(R u110 Z2156 110),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z641,Z1461,(R u110 Z2377 110),Z3449⟩,⟨Z865,Z1580,Z2633,Z3668⟩⟩,⟨⟨⟨Z159,(R (R Z4076 u60 60) u124 124),Z159,Z159⟩,Z1083,(R u37 Z1911 37),(R u120 Z2908 120)⟩,⟨Z460,(R u57 Z1250 57),Z2224,(R u64 (R u63 Z3219 63) 64)⟩,⟨(R u7 Z710 7),Z1501,(R (R Z2432 u103 103) u127 127),Z3510⟩,⟨Z897,(R u92 Z1637 92),(R u120 Z2674 120),Z3724⟩⟩,⟨⟨Z264,Z1128,(R u120 Z2051 120),(R u57 Z2926 57)⟩,⟨Z509,(R Z1312 u28 28),Z2262,Z3331⟩,⟨Z769,Z1528,(R Z2511 u33 33),Z3568⟩,⟨Z924,(R Z1735 u33 33),(R u101 Z2734 101),Z3778⟩⟩,⟨⟨Z334,(R u71 Z1171 71),(R u121 Z2102 121),(R u57 Z2952 57)⟩,⟨(R Z572 u28 28),(R u92 Z1373 92),(R u110 Z2358 110),Z3390⟩,⟨Z800,Z1546,Z2586,Z3615⟩,⟨Z977,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u120 Z2781 120),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z994 u28 28),Z1818,(R u120 Z2790 120)⟩,⟨(R u7 Z342 7),Z1182,Z2126,Z2999⟩,⟨Z594,(R u92 Z1423 92),(R u110 Z2366 110),Z3427⟩,⟨Z806,(R u63 Z1557 63),(R Z2593 u122 122),Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3957 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1053,Z1866,(R u120 Z2836 120)⟩,⟨Z446,(R u120 Z1224 120),Z2183,(R u57 Z3124 57)⟩,⟨Z653,Z1485,Z2382,Z3469⟩,⟨Z875,Z1590,Z2642,Z3707⟩⟩,⟨⟨⟨Z180,(R (R Z4150 u60 60) u124 124),Z180,Z180⟩,Z1098,(R u110 (R u101 Z1936 101) 110),(R u57 Z2915 57)⟩,⟨Z477,(R u121 Z1270 121),Z2234,(R u64 (R u63 Z3268 63) 64)⟩,⟨(R u71 Z742 71),Z1508,(R u110 Z2463 110),Z3525⟩,⟨Z907,(R u92 Z1649 92),Z2683,Z3752⟩⟩,⟨⟨Z287,(R u7 Z1141 7),(R Z2059 u103 103),(R u121 Z2936 121)⟩,⟨Z529,(R u92 Z1326 92),(R Z2275 u124 124),Z3337⟩,⟨Z775,Z1534,(R u121 Z2529 121),Z3575⟩,⟨Z948,Z1754,Z2753,Z3786⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,(R u92 Z1005 92),Z1833,(R u120 Z2794 120)⟩,⟨(R u71 Z365 71),Z1194,(R Z2140 u46 46),(R u57 Z3013 57)⟩,⟨Z609,(R u92 Z1431 92),(R u110 Z2370 110),Z3434⟩,⟨(R u65 Z840 65),Z1564,Z2615,Z3653⟩⟩,⟨⟨⟨Z152,Z4025,Z152,Z152⟩,Z1067,Z1870,(R u120 Z2888 120)⟩,⟨Z453,Z1229,Z2217,(R u121 Z3149 121)⟩,⟨(R Z677 u46 46),Z1494,(R u63 Z2394 63),Z3479⟩,⟨Z879,Z1606,Z2646,Z3713⟩⟩,⟨⟨⟨Z187,(R (R Z4165 u60 60) u124 124),Z187,Z187⟩,Z1107,(R u110 (R u101 Z1940 101) 110),(R u57 Z2919 57)⟩,⟨Z485,(R u121 Z1277 121),(R Z2248 u60 60),Z3321⟩,⟨(R u71 Z749 71),Z1512,(R u110 Z2476 110),Z3531⟩,⟨Z911,Z1724,(R u120 Z2692 120),Z3757⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1149 7),(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨(R Z540 u67 67),Z1358,(R u110 (R u101 Z2304 101) 110),Z3351⟩,⟨Z785,Z1538,Z2548,Z3589⟩,⟨(R Z964 u67 67),(R Z1760 u97 97),Z2770,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1025,Z1842,Z2798⟩,⟨(R u1 Z398 1),Z1210,(R u110 Z2144 110),(R u121 Z3040 121)⟩,⟨Z631,(R (R u92 Z1443 92) u124 124),(R u110 Z2374 110),Z3443⟩,⟨(R u65 Z851 65),(R u63 Z1569 63),Z2626,Z3663⟩⟩,⟨⟨⟨Z156,Z4057,Z156,Z156⟩,Z1076,(R u101 Z1901 101),(R u120 Z2901 120)⟩,⟨Z457,(R u57 Z1244 57),Z2221,(R u110 Z3204 110)⟩,⟨(R u110 Z685 110),Z1498,Z2412,Z3505⟩,⟨Z883,(R u64 Z1621 64),Z2657,Z3719⟩⟩,⟨⟨Z247,Z1123,(R (R Z2035 u39 39) u56 56),(R u57 Z2923 57)⟩,⟨Z496,(R Z1309 u28 28),Z2256,Z3327⟩,⟨Z759,Z1519,(R u57 Z2497 57),Z3563⟩,⟨Z919,Z1729,(R u37 Z2716 37),Z3769⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1165 71),(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨(R Z569 u28 28),(R Z1365 u28 28),(R u101 Z2313 101),Z3385⟩,⟨Z794,Z1542,Z2565,Z3595⟩,⟨Z973,Z1773,(R Z2776 u56 56),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1046 u5 5),Z1849,(R u63 Z2817 63)⟩,⟨Z436,Z1219,(R u110 Z2161 110),(R u57 Z3112 57)⟩,⟨Z644,Z1469,(R u110 Z2378 110),Z3451⟩,⟨Z866,Z1581,Z2637,Z3670⟩⟩,⟨⟨⟨Z160,Z4077,Z160,Z160⟩,Z1086,(R u37 Z1915 37),(R (R u120 Z2909 120) u128 128)⟩,⟨Z467,(R u57 Z1251 57),Z2225,(R u64 (R u63 Z3220 63) 64)⟩,⟨(R u7 Z713 7),Z1502,(R (R Z2434 u103 103) u127 127),Z3512⟩,⟨Z899,(R u92 Z1638 92),Z2676,Z3727⟩⟩,⟨⟨Z265,Z1129,(R u120 Z2054 120),(R u57 Z2927 57)⟩,⟨(R Z515 u3 3),Z1313,Z2264,Z3332⟩,⟨Z770,Z1529,(R u121 Z2516 121),Z3569⟩,⟨Z926,Z1749,(R u101 Z2736 101),Z3780⟩⟩,⟨⟨(R u7 Z336 7),(R u71 Z1172 71),(R u121 Z2106 121),(R u57 Z2953 57)⟩,⟨(R u92 Z578 92),(R u92 Z1375 92),(R u110 Z2359 110),Z3397⟩,⟨Z801,Z1547,(R Z2588 u122 122),Z3616⟩,⟨Z980,Z1799,(R u120 Z2783 120),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z995 u28 28),Z1822,(R u120 Z2791 120)⟩,⟨(R u7 Z343 7),Z1183,Z2132,(R u63 (R u57 Z3010 57) 63)⟩,⟨Z599,(R u92 Z1425 92),(R u110 Z2367 110),Z3430⟩,⟨(R u1 Z814 1),(R u63 Z1560 63),Z2594,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3977 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1054,Z1867,(R u120 Z2839 120)⟩,⟨Z447,(R u120 Z1226 120),Z2191,(R u121 Z3136 121)⟩,⟨Z654,Z1487,(R u63 Z2385 63),Z3471⟩,⟨Z876,Z1591,Z2643,Z3708⟩⟩,⟨⟨⟨Z182,Z4151,Z182,Z182⟩,Z1102,(R u101 Z1937 101),(R u57 Z2916 57)⟩,⟨Z478,(R u121 Z1271 121),Z2236,(R u64 (R u63 Z3274 63) 64)⟩,⟨(R u71 Z745 71),Z1509,(R u110 Z2465 110),Z3527⟩,⟨Z908,(R Z1656 u128 128),(R u120 Z2685 120),Z3753⟩⟩,⟨⟨Z290,(R u7 Z1145 7),Z2064,(R u121 Z2937 121)⟩,⟨Z532,(R u92 Z1328 92),Z2276,Z3338⟩,⟨Z776,Z1535,(R u121 Z2532 121),Z3577⟩,⟨Z950,Z1755,Z2758,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1011 92),Z1834,(R u120 Z2795 120)⟩,⟨(R u71 Z366 71),Z1196,Z2141,(R u57 Z3014 57)⟩,⟨(R Z621 u5 5),(R u92 Z1432 92),(R u110 Z2371 110),Z3437⟩,⟨(R u65 Z843 65),Z1565,Z2616,Z3656⟩⟩,⟨⟨⟨Z153,(R (R Z4031 u60 60) u124 124),Z153,Z153⟩,(R Z1070 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2889 120)⟩,⟨Z454,Z1235,Z2218,(R u121 Z3150 121)⟩,⟨(R Z678 u46 46),Z1495,(R u63 Z2401 63),Z3483⟩,⟨Z880,(R u64 Z1610 64),Z2647,Z3715⟩⟩,⟨⟨(R Z188 u67 67),Z1112,(R u101 Z1941 101),(R u57 Z2920 57)⟩,⟨Z486,(R u121 Z1279 121),Z2250,Z3322⟩,⟨(R u71 Z751 71),Z1513,(R Z2486 u128 128),Z3534⟩,⟨Z913,Z1726,(R Z2697 u124 124),Z3759⟩⟩,⟨⟨(R Z298 u69 69),Z1151,(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨(R Z544 u67 67),(R Z1362 u28 28),(R u110 (R u101 Z2307 101) 110),Z3353⟩,⟨Z787,Z1539,Z2562,Z3591⟩,⟨(R Z966 u67 67),(R Z1761 u97 97),Z2771,Z3794⟩⟩⟩,⟨⟨⟨⟨Z61,Z3877,Z61,Z61⟩,Z1028,Z1843,Z2799⟩,⟨Z410,(R u120 Z1212 120),(R u110 Z2148 110),(R u121 Z3041 121)⟩,⟨Z635,(R (R u92 Z1444 92) u124 124),(R u110 Z2375 110),Z3445⟩,⟨Z859,(R u63 Z1571 63),Z2630,Z3665⟩⟩,⟨⟨⟨Z157,(R (R Z4062 u60 60) u124 124),Z157,Z157⟩,Z1077,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u120 Z2906 120) u128 128)⟩,⟨Z458,(R u57 Z1245 57),Z2222,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u110 Z687 110),Z1499,Z2415,Z3508⟩,⟨Z884,(R Z1627 u28 28),Z2663,Z3721⟩⟩,⟨⟨Z259,Z1124,Z2048,(R u57 Z2924 57)⟩,⟨Z499,(R Z1310 u28 28),Z2258,Z3328⟩,⟨Z761,Z1520,(R u57 Z2499 57),Z3564⟩,⟨Z921,Z1730,(R u101 Z2729 101),Z3775⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1167 71),(R u121 Z2096 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z570 u28 28),(R Z1366 u28 28),(R u101 Z2316 101),Z3386⟩,⟨Z796,Z1544,Z2566,Z3613⟩,⟨Z974,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2777 u56 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1049 u5 5),Z1859,(R u63 Z2824 63)⟩,⟨Z440,(R u120 Z1221 120),(R Z2167 u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R Z647 u69 69),Z1470,(R u110 Z2379 110),Z3452⟩,⟨Z868,Z1582,Z2639,Z3689⟩⟩,⟨⟨⟨Z161,(R (R Z4111 u60 60) u124 124),Z161,Z161⟩,Z1094,(R u101 Z1932 101),(R (R u120 Z2910 120) u128 128)⟩,⟨Z470,(R u57 Z1253 57),Z2227,(R u64 (R u63 Z3221 63) 64)⟩,⟨(R u7 Z716 7),Z1505,Z2435,Z3514⟩,⟨Z903,(R u92 Z1643 92),Z2677,Z3732⟩⟩,⟨⟨Z267,(R u7 Z1135 7),Z2055,(R u57 Z2928 57)⟩,⟨(R Z519 u3 3),(R Z1314 u28 28),Z2267,Z3333⟩,⟨Z771,Z1530,(R u121 Z2519 121),Z3570⟩,⟨Z932,Z1750,(R u101 Z2740 101),Z3782⟩⟩,⟨⟨(R u7 Z337 7),(R u71 Z1174 71),(R u121 Z2109 121),(R u57 Z2954 57)⟩,⟨Z587,Z1393,(R u110 Z2361 110),Z3401⟩,⟨Z802,Z1551,(R Z2589 u122 122),Z3620⟩,⟨Z986,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2784,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z996 u28 28),Z1825,(R u120 Z2792 120)⟩,⟨Z360,Z1184,(R Z2138 u46 46),(R u63 (R u57 Z3011 57) 63)⟩,⟨Z602,(R u92 Z1426 92),(R u110 Z2368 110),Z3432⟩,⟨(R u1 Z823 1),(R u63 Z1562 63),Z2607,Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3996 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1058,Z1868,(R (R Z2858 u103 103) u127 127)⟩,⟨Z450,(R u120 Z1227 120),Z2193,(R u121 Z3137 121)⟩,⟨Z673,Z1490,(R u63 Z2388 63),Z3472⟩,⟨Z877,(R Z1604 u127 127),Z2644,Z3710⟩⟩,⟨⟨⟨Z185,(R (R Z4155 u60 60) u124 124),Z185,Z185⟩,Z1103,(R u101 Z1938 101),(R u57 Z2917 57)⟩,⟨Z481,(R u121 Z1274 121),Z2238,Z3318⟩,⟨(R u71 Z746 71),Z1510,(R u110 Z2472 110),Z3528⟩,⟨Z909,Z1712,(R u120 Z2686 120),Z3754⟩⟩,⟨⟨Z293,(R u7 Z1146 7),(R u57 Z2067 57),(R u121 Z2938 121)⟩,⟨Z535,(R Z1339 u122 122),(R u37 Z2291 37),Z3339⟩,⟨Z782,Z1536,Z2541,Z3578⟩,⟨Z952,Z1757,Z2760,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,Z1838,Z2796⟩,⟨(R u71 Z370 71),Z1199,(R Z2142 u46 46),(R u57 Z3015 57)⟩,⟨Z626,(R u92 Z1434 92),(R u110 Z2372 110),Z3439⟩,⟨(R u65 Z845 65),(R u63 Z1566 63),Z2618,Z3658⟩⟩,⟨⟨⟨Z154,Z4034,Z154,Z154⟩,(R Z1072 u69 69),(R u101 Z1891 101),(R u120 Z2897 120)⟩,⟨Z455,(R u57 Z1239 57),Z2219,Z3158⟩,⟨Z680,Z1496,(R Z2404 u39 39),Z3500⟩,⟨Z881,(R u64 Z1615 64),Z2650,Z3716⟩⟩,⟨⟨(R Z189 u67 67),Z1113,Z2011,(R u57 Z2921 57)⟩,⟨Z488,(R u121 Z1280 121),Z2251,Z3324⟩,⟨Z754,Z1517,(R u57 Z2490 57),Z3536⟩,⟨Z914,Z1727,Z2700,Z3763⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1158 71),(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨Z546,(R Z1363 u28 28),(R u110 (R u101 Z2310 101) 110),Z3382⟩,⟨Z790,Z1540,Z2563,Z3593⟩,⟨(R Z969 u67 67),(R Z1763 u97 97),Z2772,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1032,Z1844,Z2804⟩,⟨(R u65 Z418 65),(R u120 Z1215 120),(R u110 Z2154 110),Z3105⟩,⟨Z637,(R (R u92 Z1446 92) u124 124),(R u110 Z2376 110),Z3447⟩,⟨Z864,(R u63 Z1572 63),Z2632,Z3666⟩⟩,⟨⟨⟨Z158,Z4063,Z158,Z158⟩,Z1080,(R u37 Z1906 37),(R (R u120 Z2907 120) u128 128)⟩,⟨Z459,(R u57 Z1248 57),Z2223,(R u64 (R u63 Z3213 63) 64)⟩,⟨Z699,Z1500,(R (R Z2429 u103 103) u127 127),Z3509⟩,⟨Z895,Z1634,(R (R Z2668 u56 56) u60 60),Z3722⟩⟩,⟨⟨Z261,Z1126,(R u120 Z2049 120),(R u57 Z2925 57)⟩,⟨Z503,(R Z1311 u28 28),Z2260,Z3330⟩,⟨Z764,Z1527,(R u57 Z2503 57),Z3566⟩,⟨Z922,Z1732,(R u101 Z2732 101),Z3776⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1169 71),(R u121 Z2100 121),(R u57 Z2951 57)⟩,⟨(R Z571 u28 28),(R u92 Z1369 92),(R u110 Z2356 110),Z3388⟩,⟨Z798,Z1545,Z2567,Z3614⟩,⟨Z976,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2780 120),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1050,Z1864,(R (R Z2829 u39 39) u56 56)⟩,⟨Z441,Z1222,Z2170,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R Z650 u69 69),Z1472,(R u110 Z2380 110),Z3456⟩,⟨Z869,Z1584,Z2640,Z3690⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4137 u60 60) u124 124),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1095,(R u110 (R u101 Z1933 101) 110),(R (R u120 Z2911 120) u128 128)⟩,⟨Z472,(R u121 Z1265 121),Z2230,(R u63 Z3237 63)⟩,⟨(R u7 Z722 7),Z1506,(R u64 Z2445 64),Z3515⟩,⟨Z905,(R u92 Z1644 92),(R u120 Z2679 120),Z3733⟩⟩,⟨⟨Z284,(R u7 Z1137 7),(R u120 Z2056 120),(R u57 Z2929 57)⟩,⟨Z520,(R u92 Z1315 92),(R Z2272 u124 124),Z3334⟩,⟨Z772,Z1531,(R u121 Z2523 121),Z3572⟩,⟨Z935,Z1751,(R u101 Z2742 101),Z3783⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1175 71),Z2117,(R u57 Z2955 57)⟩,⟨(R u92 Z591 92),(R u92 Z1421 92),(R u110 Z2362 110),Z3424⟩,⟨Z803,Z1553,(R Z2591 u122 122),Z3632⟩,⟨(R Z991 u28 28),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2786,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
