import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2275482 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88521223381137) (lf 4228341791) (lf 123709622460577)) (node (node (lf 918828892453707908) (lf 3539297) (lf 918828892453707908) (lf 918828892453707908)) (lf 22542605918217) (lf 48933703852041) (lf 16040960235)) (node (node (lf 30238247673875) (lf 15033491552) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 132506252353681) (lf 9445818463007429755056)) (node (node (lf 102815008776339) (lf 117659958689846) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091735) (lf 136904298930377) (lf 1157563659344281792))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (lf 11208532131) (lf 4362592305) (lf 7315726373)) (node (node (lf 9731940489) (lf 3285391) (lf 9731940489) (lf 9731940489)) (lf 97318121824393) (lf 8560262142083443753096) (lf 139104127639725)) (node (node (lf 118209782145171) (lf 131951596797976) (lf 118209782145171) (lf 118209782145171)) (lf 26941055115281) (lf 12544200349672429731908) (lf 2072757)) (node (node (lf 121506572181645) (lf 131954281152576) (lf 121506572181645) (lf 121506572181645)) (lf 101717107974313) (lf 122060556427418) (lf 3547567))) (node (node (node (lf 1630343) (lf 3195211) (lf 1630343) (lf 1630343)) (lf 99517145063557) (lf 1153027619828400288) (lf 1071984270166769830)) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102815948431523) (lf 14832771277) (lf 110620845065368920025317422)) (node (node (lf 84626873552489231146975240) (lf 11274936360) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 97318390276241) (lf 122609976533143) (lf 141303956185273)) (node (node (lf 10805829787) (lf 131954818023496) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 123709890928797) (lf 3375385))) (node (node (node (lf 110512261177481) (lf 3359063) (lf 110512261177481) (lf 110512261177481)) (lf 100616656707747) (lf 117111747289221) (lf 132506789404873)) (node (node (lf 99516339626131) (lf 3506559) (lf 99516339626131) (lf 99516339626131)) (lf 130303739125901) (lf 53331750395977) (lf 13577312605488242360368)) (node (node (lf 119309428072601) (lf 1474627) (lf 119309428072601) (lf 119309428072601)) (lf 12416622757) (lf 48933972287513) (lf 7449862207)) (node (node (lf 53328528777241) (lf 126458199326806) (lf 53328528777241) (lf 53328528777241)) (lf 8389091357) (lf 123710025162911) (lf 3326247)))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 1597573) (lf 1597573)) (lf 123705863938193) (lf 106115691405495) (lf 9445746397716005126304)) (node (node (lf 1433745) (lf 3457381) (lf 1433745) (lf 1433745)) (lf 57727112241161) (lf 99135754527527676485877768) (lf 1941613)) (node (node (lf 47832447000599) (lf 2031751) (lf 47832447000599) (lf 47832447000599)) (lf 11745452199) (lf 5839167571) (lf 974899)) (node (node (lf 981886983952621714) (lf 16644489270) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465954168998) (lf 9150593986187843240136) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 4362477601) (lf 1603338648525766692)) (node (node (lf 10805715081) (lf 3408241) (lf 10805715081) (lf 10805715081)) (lf 8560118009301034123428) (lf 1794253) (lf 1135039063399416012)) (node (node (lf 7896026205551489900678) (lf 100066027552796) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 62125695639569) (lf 12544200349672429617172) (lf 974935)) (node (node (lf 990878240020267148) (lf 1695939) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115288719513) (lf 53332555816989) (lf 3211535))) (node (node (node (lf 22541666230281) (lf 3342667) (lf 22541666230281) (lf 22541666230281)) (lf 810742502000967812) (lf 811075) (lf 1908841)) (node (node (lf 84672462880915) (lf 3375485) (lf 84672462880915) (lf 84672462880915)) (lf 129205167055019) (lf 14832738445) (lf 1080995317913796814)) (node (node (lf 84628054252200188107194376) (lf 126455112319016) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 132503030833297) (lf 118761685827734) (lf 8389615723)) (node (node (lf 10671579287) (lf 14362992726) (lf 10671579287) (lf 10671579287)) (lf 9150449853405433495704) (lf 9298167940976811344028) (lf 3490073))) (node (node (node (lf 7379454313395251101828) (lf 3490135) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005875314855) (lf 56630687899719) (lf 128108608430249)) (node (node (lf 99516071190661) (lf 10469212167) (lf 99516071190661) (lf 99516071190661)) (lf 1062946280693907620) (lf 62128917192777) (lf 132507192107217)) (node (node (lf 7969822186296669536392) (lf 1695924) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 123709622509769) (lf 1720442135247568958)) (node (node (lf 53328528744465) (lf 131956428636256) (lf 53328528744465) (lf 53328528744465)) (lf 1423172670513840156) (lf 1843297) (lf 3457321)))) (node (node (node (node (lf 1597587) (lf 3244349) (lf 1597587) (lf 1597587)) (lf 123708011454617) (lf 106115691372703) (lf 876643)) (node (node (lf 927837191354318982) (lf 3408231) (lf 927837191354318982) (lf 927837191354318982)) (lf 89464347826477860678582308) (lf 119310502125705) (lf 7315742765)) (node (node (lf 87421443301523) (lf 102264782405656) (lf 87421443301523) (lf 87421443301523)) (lf 16040452263) (lf 102157552558725185994768402) (lf 811091)) (node (node (lf 85837127537679366701088780) (lf 16644522042) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 104465886920854) (lf 9150593986187843141784) (lf 3260675))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (lf 3020234789) (lf 141300197744825) (lf 108203214782563847118798918)) (node (node (lf 14027071633) (lf 3506545) (lf 14027071633) (lf 14027071633)) (lf 8560118009301034107016) (lf 1925339) (lf 1957999)) (node (node (lf 13745439023113) (lf 126454307012636) (lf 13745439023113) (lf 13745439023113)) (lf 91882494649641645491191824) (lf 48934106587159) (lf 7986667575)) (node (node (lf 4228128799) (lf 15436636262) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 53332555767837) (lf 3326223))) (node (node (node (lf 84122371432581) (lf 3342673) (lf 84122371432581) (lf 84122371432581)) (lf 30239724216359) (lf 46734412161093) (lf 62129454243913)) (node (node (lf 46731190509587) (lf 3473789) (lf 46731190509587) (lf 46731190509587)) (lf 1417261) (lf 647239) (lf 1974385)) (node (node (lf 101715631349911) (lf 12081004588) (lf 101715631349911) (lf 101715631349911)) (lf 132504104607889) (lf 53332287348821) (lf 1007707)) (node (node (lf 14966579351) (lf 16913129596) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 53332690034775) (lf 3326235))) (node (node (node (lf 95117487743109) (lf 3277151) (lf 95117487743109) (lf 95117487743109)) (lf 127005875364007) (lf 127008023060679) (lf 136904835670185)) (node (node (lf 117108525670533) (lf 12885426183) (lf 117108525670533) (lf 117108525670533)) (lf 1433647) (lf 101553310987325458780586000) (lf 132507057856689)) (node (node (lf 32437673615379) (lf 15436513382) (lf 32437673615379) (lf 32437673615379)) (lf 34638307581975) (lf 119311441666201) (lf 141304224751809)) (node (node (lf 87046200935750735069642768) (lf 138553901154406) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356211759) (lf 12986944728738332016672) (lf 3309867)))) (node (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (lf 2886000675) (lf 864796144030826654) (lf 7315677253)) (node (node (lf 5435957257) (lf 3539303) (lf 5435957257) (lf 5435957257)) (lf 89464347826477860678565896) (lf 7969930299079227113608) (lf 68727060930605)) (node (node (lf 118208171548823) (lf 116558433779736) (lf 118208171548823) (lf 118208171548823)) (lf 26941189365801) (lf 46734814781461) (lf 2072825)) (node (node (lf 121506572230797) (lf 116561118134336) (lf 121506572230797) (lf 121506572230797)) (lf 31339772715033) (lf 104576584825608357357961242) (lf 3350935))) (node (node (node (lf 581639) (lf 3457353) (lf 581639) (lf 581639)) (lf 99517145063587) (lf 1153027620231119024) (lf 128108608413863)) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (lf 10994736881380318609451) (lf 7315529805) (lf 7584210991)) (node (node (lf 31338296188949) (lf 12080971816) (lf 31338296188949) (lf 31338296188949)) (lf 106114751783081) (lf 103367511432038939215052822) (lf 16712016089)) (node (node (lf 4228112407) (lf 16912449603) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 68725718556701) (lf 3211543))) (node (node (node (lf 110511187370117) (lf 3424597) (lf 110511187370117) (lf 110511187370117)) (lf 56628540203047) (lf 5704884293) (lf 7584161833)) (node (node (lf 10182728842672787832836) (lf 3383707) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 90673421184014633310388236) (lf 1695943) (lf 62129722499121)) (node (node (lf 119309428007063) (lf 138550008840236) (lf 119309428007063) (lf 119309428007063)) (lf 3691405347) (lf 53332287348761) (lf 1711436586065690716)) (node (node (lf 35736342749209) (lf 131955623329876) (lf 35736342749209) (lf 35736342749209)) (lf 104466155389082) (lf 6376087639) (lf 3391779))) (node (node (node (lf 112711552835717) (lf 3440993) (lf 112711552835717) (lf 112711552835717)) (lf 8486322024707295297670) (lf 1646665) (lf 1117024664621220008)) (node (node (lf 7822230220957683957892) (lf 1695879) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228243499) (lf 132506252353741) (lf 9445818464107210014896)) (node (node (lf 102815008792731) (lf 105565330604086) (lf 102815008792731) (lf 102815008792731)) (lf 93696104703966975552176150) (lf 123709622493337) (lf 141303956250817)) (node (lf 123705863954589) (lf 4362592287) (lf 123709890961617) (lf 3309873))))) (node (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (lf 106113677893785) (lf 4228309039) (lf 9445746397716005191888)) (node (node (lf 385041) (lf 3375461) (lf 385041) (lf 385041)) (lf 57727112241189) (lf 99135754527527676485877828) (lf 15906726059)) (node (node (lf 47830433718291) (lf 15436144742) (lf 47830433718291) (lf 47830433718291)) (lf 11879702695) (lf 8855446076609906966728) (lf 1007735)) (node (node (lf 120409073901723) (lf 123157516910646) (lf 120409073901723) (lf 120409073901723)) (lf 101717107859607) (lf 123709622395033) (lf 1157563659344150720))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (lf 11476967587) (lf 4362592289) (lf 7315431461)) (node (node (lf 10805715085) (lf 3309935) (lf 10805715085) (lf 10805715085)) (lf 101716168335497) (lf 12175328519692063703106) (lf 139104396091565)) (node (node (lf 118209782210711) (lf 16644243480) (lf 118209782210711) (lf 118209782210711)) (lf 62125695672361) (lf 12544200349672429731860) (lf 1745077)) (node (node (lf 720662262378037388) (lf 16644571200) (lf 720662262378037388) (lf 720662262378037388)) (lf 101717107974297) (lf 1810525) (lf 3227913))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 565315) (lf 127558852591782)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (lf 129204227498147) (lf 15906513101) (lf 132507192090855)) (node (node (lf 84628054252200188107210772) (lf 116559507521576) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132503030833321) (lf 122060287959238) (lf 141303956054201)) (node (node (lf 10805829783) (lf 16644636744) (lf 10805829783) (lf 10805829783)) (lf 7084382990303170461848) (lf 123709890863261) (lf 3408153))) (node (node (node (lf 110512261243017) (lf 3408215) (lf 110512261243017) (lf 110512261243017)) (lf 127004935774371) (lf 954873085387358340) (lf 132506789404841)) (node (node (lf 117108525670547) (lf 3539327) (lf 117108525670547) (lf 117108525670547)) (lf 130304007577765) (lf 62127843418185) (lf 13577312604388730732592)) (node (node (lf 119309428007049) (lf 1597620) (lf 119309428007049) (lf 119309428007049)) (lf 12416622741) (lf 53332287234073) (lf 1720442135784570974)) (node (node (lf 53328528777233) (lf 131955757547606) (lf 53328528777233) (lf 53328528777233)) (lf 8389140525) (lf 1008928926708908190) (lf 3375401)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 106115691405487) (lf 9445746397715736690848)) (node (node (lf 1302663) (lf 3506533) (lf 1302663) (lf 1302663)) (lf 31338833158153) (lf 99135754527527676485861384) (lf 7584194667)) (node (node (lf 47832447049751) (lf 16912539772) (lf 47832447049751) (lf 47832447049751)) (lf 12819226795) (lf 6107603027) (lf 1007715)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 104465954168982) (lf 8265118743802991411352) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (lf 24741763391523) (lf 11806208975238511067168) (lf 1603340847549022244)) (node (node (lf 11879456905) (lf 3441009) (lf 11879456905) (lf 11879456905)) (lf 8560081976655523119240) (lf 1925325) (lf 1135039063399415980)) (node (node (lf 7896026205551422750854) (lf 109961632350236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 62126769446929) (lf 14564368533) (lf 974903)) (node (node (lf 990879889489035404) (lf 14228676692) (lf 990879889489035404) (lf 990879889489035404)) (lf 136902151184567) (lf 68725718605909) (lf 3244303))) (node (node (node (lf 40134926016521) (lf 3178833) (lf 40134926016521) (lf 40134926016521)) (lf 1368103) (lf 1614019) (lf 7584161895)) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (lf 129205167022243) (lf 15906480269) (lf 1080995317913600174)) (node (node (lf 88520954929301) (lf 131952670539816) (lf 88520954929301) (lf 88520954929301)) (lf 106114751733905) (lf 999917878962077846) (lf 8389615707)) (node (node (lf 12819095707) (lf 15034081376) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 9298154428528259072156) (lf 3522841))) (node (node (node (lf 7379454317793297612932) (lf 3539287) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 100617059360931) (lf 98530627489893313900199942) (lf 136905372803273)) (node (node (lf 117108257235077) (lf 1474567) (lf 117108257235077) (lf 117108257235077)) (lf 1062946280693907596) (lf 53331750363153) (lf 132507192107185)) (node (node (lf 7969822190145161576584) (lf 14228553812) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638441930791) (lf 136904298930391) (lf 1720439936224313406)) (node (node (lf 53330676293657) (lf 16644833376) (lf 53330676293657) (lf 53330676293657)) (lf 1423205655862673436) (lf 53332690018385) (lf 3506473)))) (node (node (node (node (lf 1597603) (lf 3277117) (lf 1597603) (lf 1597603)) (lf 123708011454609) (lf 105015911309487) (lf 811043)) (node (node (lf 1187857) (lf 3424615) (lf 1187857) (lf 1187857)) (lf 89464347790445215167578120) (lf 119311039013001) (lf 8389533805)) (node (node (lf 100615582834835) (lf 105563317338136) (lf 100615582834835) (lf 100615582834835)) (lf 16040583343) (lf 1744981) (lf 811059)) (node (node (lf 88521223397517) (lf 13087801408) (lf 88521223397517) (lf 88521223397517)) (lf 1515577) (lf 9150593986187708924056) (lf 3285391))) (node (node (node (lf 73735) (lf 3375433) (lf 73735) (lf 73735)) (lf 2751766533) (lf 141300197744817) (lf 108203214782563847118798886)) (node (node (lf 14027202705) (lf 3539313) (lf 14027202705) (lf 14027202705)) (lf 32438747488291) (lf 1053962173398220994) (lf 7584211051)) (node (node (lf 31337759301653) (lf 131951865233436) (lf 31337759301653) (lf 31337759301653)) (lf 97318524526761) (lf 103367511432038939215151174) (lf 17249018089)) (node (node (lf 6375612447) (lf 16107724912) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 68725987057741) (lf 3391763))) (node (node (node (lf 92918464454789) (lf 3227987) (lf 92918464454789) (lf 92918464454789)) (lf 56628003282983) (lf 5167980613) (lf 62129454243881)) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (lf 26941055131685) (lf 778319) (lf 62129856946225)) (node (node (lf 119307817394327) (lf 116559775957036) (lf 119307817394327) (lf 119307817394327)) (lf 8855234388183685070992) (lf 48934106603593) (lf 1007675)) (node (node (lf 14966841503) (lf 117661971955796) (lf 14966841503) (lf 14966841503)) (lf 104466155389082) (lf 6510338139) (lf 3522845))) (node (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (lf 6715398561535624495238) (lf 7896134315035445444742) (lf 1117024664621465800)) (node (node (lf 7822122132367603810436) (lf 12886007872) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719399) (lf 101553901283135817486237712) (lf 132507057660081)) (node (node (lf 10404224882845128286226) (lf 16107602032) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 93694038668630720082395158) (lf 136903762043033) (lf 141304224686273)) (node (node (lf 87046201075363972919820304) (lf 16644964464) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356211743) (lf 12986944727638820388896) (lf 3326251)))) (node (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (lf 6644097059) (lf 860289795624386718) (lf 7315677221)) (node (node (lf 3288604689) (lf 3359083) (lf 3288604689) (lf 3288604689)) (lf 97318121824421) (lf 8560226109437932765320) (lf 8389501005)) (node (node (lf 118209782161559) (lf 117657945423896) (lf 118209782161559) (lf 118209782161559)) (lf 35737416622121) (lf 51133264076869) (lf 2040021)) (node (node (lf 88521223348365) (lf 117660629778496) (lf 88521223348365) (lf 88521223348365)) (lf 35737953443865) (lf 14967087323) (lf 3449251))) (node (node (node (lf 1122439) (lf 3490121) (lf 1122439) (lf 1122439)) (lf 99517413499043) (lf 1153027620231119008) (lf 131407143297191)) (node (node (lf 3422724115) (lf 3473779) (lf 3422724115) (lf 3422724115)) (lf 10994736881380318601250) (lf 6241755205) (lf 7449960551)) (node (node (lf 31337759285257) (lf 100066832859176) (lf 31337759285257) (lf 31337759285257)) (lf 132503030849705) (lf 122610110881991) (lf 16712016057)) (node (node (lf 6375596055) (lf 16913031292) (lf 6375596055) (lf 6375596055)) (lf 106115288604825) (lf 123709890978005) (lf 3227927))) (node (node (node (lf 110512261111941) (lf 3473749) (lf 110512261111941) (lf 110512261111941)) (lf 88859811084653856798556166) (lf 5704818693) (lf 7047028777)) (node (node (lf 86321931657363) (lf 3408255) (lf 86321931657363) (lf 86321931657363)) (lf 97318390292645) (lf 1827023) (lf 13577312605488510992464)) (node (node (lf 88520954912905) (lf 12215287862) (lf 88520954912905) (lf 88520954912905)) (lf 3691405331) (lf 48934106505241) (lf 17249050861)) (node (node (lf 53328528793625) (lf 16644735060) (lf 53328528793625) (lf 53328528793625)) (lf 12550750362) (lf 6376054815) (lf 3309861))) (node (node (node (lf 112711552966797) (lf 3473761) (lf 112711552966797) (lf 112711552966797)) (lf 1384489) (lf 44535120453701) (lf 1925227)) (node (node (lf 7822230220957885309060) (lf 14227767303) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7449468971) (lf 132506252353737) (lf 8892402629997261095088)) (node (node (lf 102814874558611) (lf 12214362166) (lf 102814874558611) (lf 102814874558611)) (lf 93696104730989123407757334) (lf 136903762026697) (lf 141303956119745)) (node (lf 106113677910169) (lf 34638576148527) (lf 141302345474265) (lf 3277107))))) (node (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (lf 123705863938201) (lf 4228309023) (lf 8302034753247350751392)) (node (node (lf 9961593105864873607174) (lf 3391845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 31339370061863) (lf 99135754491495030974873608) (lf 16040943787)) (node (node (lf 30238650343447) (lf 16107233392) (lf 30238650343447) (lf 30238650343447)) (lf 12819243183) (lf 8265082710607389065360) (lf 974947)) (node (node (lf 120409073868947) (lf 126456051843126) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 136904298930329) (lf 1157563658807279808))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (lf 11476983971) (lf 35738356228145) (lf 1603340847951921220)) (node (node (lf 11879456909) (lf 3342703) (lf 11879456909) (lf 11879456909)) (lf 97318121808009) (lf 1695949) (lf 132507057627309)) (node (node (lf 6715326495144419672198) (lf 138548666662936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737416572945) (lf 12544182333624451366932) (lf 138555109834932)) (node (node (lf 990879889489084564) (lf 138551351017536) (lf 990879889489084564) (lf 990879889489084564)) (lf 136901614297269) (lf 53332555817045) (lf 3326221))) (node (node (node (lf 22541666164741) (lf 3260747) (lf 22541666164741) (lf 22541666164741)) (lf 774711505958748292) (lf 581699) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 129205167038635) (lf 14832738501) (lf 132507192090799)) (node (node (lf 84628054252196339615170568) (lf 117659019165736) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106114751766673) (lf 999917878962077846) (lf 1153058409375531192)) (node (node (lf 12819112095) (lf 138551887888456) (lf 12819112095) (lf 12819112095)) (lf 9150449853405433594024) (lf 121510330736797) (lf 3424537))) (node (node (node (lf 6198790635083801870468) (lf 3424599) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 100617059377319) (lf 954875284410613892) (lf 136904835915977)) (node (node (lf 86321931657349) (lf 10200743943) (lf 86321931657349) (lf 86321931657349)) (lf 130303739076749) (lf 62128917192781) (lf 132507192107241)) (node (node (lf 6789122479188201341064) (lf 13423247432) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148056213) (lf 119311441764553) (lf 1720442135784570942)) (node (node (lf 53330676293661) (lf 16644751446) (lf 53330676293661) (lf 53330676293661)) (lf 8389140509) (lf 1008928926440472734) (lf 3408169)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 106115691405471) (lf 9445746396616225063072)) (node (node (lf 1433759) (lf 3539301) (lf 1433759) (lf 1433759)) (lf 57727649128457) (lf 119311039013063) (lf 68727060930667)) (node (node (lf 84023517438318590189256710) (lf 12080840728) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040452267) (lf 5704933395) (lf 1007699)) (node (node (lf 2214830101) (lf 105565599039546) (lf 2214830101) (lf 2214830101)) (lf 101167352037526) (lf 9150593986187843240088) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (lf 2751766563) (lf 106115691389105) (lf 1603340847951675428)) (node (node (lf 14026940553) (lf 3457393) (lf 14026940553) (lf 14026940553)) (lf 8560118005452542083208) (lf 1794243) (lf 1135037413930401964)) (node (node (lf 1253401) (lf 116558702215196) (lf 1253401) (lf 1253401)) (lf 91880723694654925561987088) (lf 990910679573102740) (lf 7986798679)) (node (node (lf 1302559) (lf 14362894422) (lf 1302559) (lf 1302559)) (lf 101717107875993) (lf 53332555767885) (lf 3260687))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 40134926082057) (lf 40134926082057)) (lf 30239321546787) (lf 1630403) (lf 7047274569)) (node (node (lf 15944596496403) (lf 3416479) (lf 15944596496403) (lf 15944596496403)) (lf 1053937981860438178) (lf 8707854109071898083468) (lf 1080995317645164718)) (node (node (lf 84122774184073) (lf 16644374568) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607913) (lf 122060220711062) (lf 8389615675)) (node (node (lf 14966579355) (lf 2031695) (lf 14966579355) (lf 14966579355)) (lf 4228341803) (lf 9298167940976408625308) (lf 3195163))) (node (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (lf 127005338427555) (lf 98531217785703672605851654) (lf 136905372803241)) (node (node (lf 117110136316053) (lf 1474695) (lf 117110136316053) (lf 117110136316053)) (lf 1062944631225090188) (lf 62127843385361) (lf 141303419363505)) (node (node (lf 7969822190145161560200) (lf 14362771542) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638441930775) (lf 123709622509721) (lf 14093861976347205419070)) (node (node (lf 53330676293649) (lf 131956831289446) (lf 53330676293649) (lf 53330676293649)) (lf 1564735) (lf 12986944728738600517712) (lf 3522857)))) (node (node (node (node (lf 873787397950718084) (lf 3326269) (lf 873787397950718084) (lf 873787397950718084)) (lf 8264866511433774596240) (lf 105015911309471) (lf 7315726435)) (node (node (lf 2214731785) (lf 3457383) (lf 2214731785) (lf 2214731785)) (lf 89464347826474012186542088) (lf 128107668906121) (lf 7584194605)) (node (node (lf 118207768879251) (lf 13087473688) (lf 118207768879251) (lf 118207768879251)) (lf 8781505959783715651750) (lf 51133264076883) (lf 679987)) (node (node (lf 121506840682651) (lf 109964048269376) (lf 121506840682651) (lf 121506840682651)) (lf 35737953558569) (lf 1794139) (lf 3293443))) (node (node (node (lf 188423) (lf 3408201) (lf 188423) (lf 188423)) (lf 10773096719422698307588) (lf 141300197744801) (lf 108203214755541699262988326)) (node (node (lf 7674638256168252833928) (lf 3359091) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994520702001000833058) (lf 5436448837) (lf 7584211047)) (node (node (lf 31338296188951) (lf 16644276252) (lf 31338296188951) (lf 31338296188951)) (lf 106114751783085) (lf 103367511432038939215151126) (lf 17249018073)) (node (node (lf 2080595991) (lf 2031683) (lf 2080595991) (lf 2080595991)) (lf 106115288703129) (lf 68725987057693) (lf 3178773))) (node (node (node (lf 110510650499205) (lf 3375445) (lf 110510650499205) (lf 110510650499205)) (lf 56628540153895) (lf 5704851525) (lf 57731273269289)) (node (node (lf 46730922074117) (lf 3539325) (lf 46730922074117) (lf 46730922074117)) (lf 3288703013) (lf 909391) (lf 62129856913457)) (node (node (lf 101715094462601) (lf 117659287601196) (lf 101715094462601) (lf 101715094462601)) (lf 8855301943827497287824) (lf 48934106603545) (lf 2072701)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (lf 12752216234) (lf 6510338135) (lf 3522847))) (node (node (node (lf 112711552868493) (lf 3375457) (lf 112711552868493) (lf 112711552868493)) (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 1080992019110232232)) (node (node (lf 7822230220957885309074) (lf 1597447) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4228259887) (lf 101553901350691461298487312) (lf 141303419117745)) (node (node (lf 10404368998033204142098) (lf 2031796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 93696104730989123407855654) (lf 123709622493385) (lf 141304224555201)) (node (node (lf 88521357631641) (lf 138554572243056) (lf 88521357631641) (lf 88521357631641)) (lf 4362592311) (lf 141302345490653) (lf 3522861)))) (node (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (lf 3422904355) (lf 1581121) (lf 6644342821)) (node (node (lf 5436088337) (lf 3391851) (lf 5436088337) (lf 5436088337)) (lf 92919941079177) (lf 8560262138234951729288) (lf 8389500973)) (node (node (lf 100615985488019) (lf 123155503644696) (lf 100615985488019) (lf 100615985488019)) (lf 62125695688745) (lf 51133264076821) (lf 2039989)) (node (node (lf 121506840682645) (lf 123158187999296) (lf 121506840682645) (lf 121506840682645)) (lf 1405158271937331240) (lf 14832853147) (lf 3482023))) (node (node (node (lf 1237127) (lf 3539273) (lf 1237127) (lf 1237127)) (lf 99517413531813) (lf 1153027620231053472) (lf 130857454854342)) (node (node (lf 3422740499) (lf 3506547) (lf 3422740499) (lf 3422740499)) (lf 96218878664867) (lf 7315497029) (lf 7449960495)) (node (node (lf 31338296188937) (lf 105564391079976) (lf 31338296188937) (lf 31338296188937)) (lf 132504104607919) (lf 122610110881943) (lf 16711884985)) (node (node (lf 6375858207) (lf 116561655005256) (lf 6375858207) (lf 6375858207)) (lf 136902151184553) (lf 123709890977949) (lf 3277079))) (node (node (node (lf 92919001391241) (lf 3490133) (lf 92919001391241) (lf 92919001391241)) (lf 88859811120685952352403462) (lf 117111747322053) (lf 62129453998121)) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (lf 95119232770189) (lf 1958095) (lf 13577312605488510992432)) (node (node (lf 101715094446217) (lf 12483723322) (lf 101715094446217) (lf 101715094446217)) (lf 11289668611578869858322) (lf 53332287332425) (lf 8255299679)) (node (node (lf 53330676293663) (lf 138552693194836) (lf 53330676293663) (lf 53330676293663)) (lf 8389140539) (lf 105784551419033653416149022) (lf 3211559))) (node (node (node (lf 918820095555379332) (lf 3490145) (lf 918820095555379332) (lf 918820095555379332)) (lf 26940786663461) (lf 44535120453641) (lf 7449976939)) (node (node (lf 1237015) (lf 14228185172) (lf 1237015) (lf 1237015)) (lf 4228243495) (lf 123709085524113) (lf 9445818464107209818288)) (node (node (lf 120407060603027) (lf 109963377180726) (lf 120407060603027) (lf 120407060603027)) (lf 93696104730988573316399126) (lf 119311307448473) (lf 141303419248833)) (node (lf 123705863954585) (lf 34638576148511) (lf 123709890961569) (lf 3359031))))) (node (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (lf 106113677893777) (lf 96111964126363120197550110) (lf 9445746397716005191840)) (node (node (lf 1302673) (lf 3424613) (lf 1302673) (lf 1302673)) (lf 57728185999399) (lf 99135754527523827993837576) (lf 130857723322538)) (node (node (lf 47830836387863) (lf 2031623) (lf 47830836387863) (lf 47830836387863)) (lf 16040468655) (lf 8855446076609906966672) (lf 974931)) (node (node (lf 981871590655615122) (lf 131953610063926) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 136903761928345) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (lf 93469629776035) (lf 4362543153) (lf 1603340847951921188)) (node (node (lf 14026940557) (lf 3375473) (lf 14026940557) (lf 14026940557)) (lf 6789194545579406164104) (lf 1679555) (lf 139104127393965)) (node (node (lf 7895918115861830975622) (lf 12080873500) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 62126769446953) (lf 12544200348022960848916) (lf 974951)) (node (node (lf 990879889489084556) (lf 13423370312) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115288719529) (lf 68725987057755) (lf 3162383))) (node (node (node (lf 40133852209157) (lf 3293515) (lf 40133852209157) (lf 40133852209157)) (lf 810740302977712260) (lf 680003) (lf 130857387475110)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 102816082649251) (lf 15906611405) (lf 132507192058031)) (node (node (lf 84628054252200188107210760) (lf 123156577386536) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 132504104607917) (lf 122060287959190) (lf 1024123)) (node (node (lf 14966595743) (lf 14228774996) (lf 14966595743) (lf 14966595743)) (lf 9150418326558640242840) (lf 9298167940976811344076) (lf 3473689))) (node (node (node (lf 7379382255801213173892) (lf 3473751) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005338443943) (lf 1630279) (lf 136904835915945)) (node (node (lf 99516339658901) (lf 10201653272) (lf 99516339658901) (lf 99516339658901)) (lf 792728653582860428) (lf 53331750395921) (lf 141303419363565)) (node (node (lf 7969822190145161576596) (lf 1474639) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167217803412) (lf 119311441764505) (lf 1720442135784439870)) (node (node (lf 35736342700049) (lf 138552827412566) (lf 35736342700049) (lf 35736342700049)) (lf 8388976669) (lf 1004422578034032798) (lf 3424553)))) (node (node (node (node (lf 1335443) (lf 3195197) (lf 1335443) (lf 1335443)) (lf 123705863905425) (lf 106115691372719) (lf 843875)) (node (node (lf 1695903) (lf 3359079) (lf 1695903) (lf 1695903)) (lf 89462576903014139050622984) (lf 128107668906183) (lf 8389501035)) (node (node (lf 84023517546408279781031942) (lf 100065759117336) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819226791) (lf 6107619411) (lf 1007667)) (node (node (lf 6241394717) (lf 117660227125306) (lf 6241394717) (lf 6241394717)) (lf 855785096552431766) (lf 9150562459341049888920) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 3260743) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 24741763391493) (lf 106115691389089) (lf 1892455)) (node (node (lf 11879587985) (lf 3482023) (lf 11879587985) (lf 11879587985)) (lf 8560118009301034123400) (lf 1925315) (lf 1135039063399170220)) (node (node (lf 18143619768341) (lf 117658213859356) (lf 18143619768341) (lf 18143619768341)) (lf 91882494582086001678942224) (lf 1761367) (lf 7986798647)) (node (node (lf 2214846487) (lf 15033983072) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 68725987057749) (lf 3293455))) (node (node (node (lf 79791760533807327459983364) (lf 3244369) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56627600613411) (lf 1613893) (lf 7047274537)) (node (node (lf 46730922074131) (lf 3441021) (lf 46730922074131) (lf 46730922074131)) (lf 1053944579064422562) (lf 663631) (lf 1076488969238724782)) (node (node (lf 88520954929289) (lf 138549740404776) (lf 88520954929289) (lf 88520954929289)) (lf 132503030800529) (lf 1777753) (lf 1007723)) (node (node (lf 12819095703) (lf 2031823) (lf 12819095703) (lf 12819095703)) (lf 94905178124557991190806554) (lf 1826911) (lf 3277083))) (node (node (node (lf 9887797112474236461060) (lf 3391835) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875298467) (lf 98531217821735768159698950) (lf 132506789159081)) (node (node (lf 99516339626117) (lf 12214255623) (lf 99516339626117) (lf 99516339626117)) (lf 1062946280693858444) (lf 62128917192721) (lf 141303419347177)) (node (node (lf 1269787) (lf 15033860192) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 136903762043081) (lf 141304224751857)) (node (node (lf 87045020344130017658339344) (lf 16644882534) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4362592315) (lf 12986944728738600517664) (lf 3195179)))) (node (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (lf 1335331) (lf 864796144299262110) (lf 7047241797)) (node (node (lf 3288473609) (lf 3506535) (lf 3288473609) (lf 3288473609)) (lf 89464347826477860678582280) (lf 8560262142083443769540) (lf 68727060930637)) (node (node (lf 100615985504407) (lf 13892780056) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 51132995624981) (lf 13651140118577370775602)) (node (node (lf 86322065875085) (lf 12885549120) (lf 86322065875085) (lf 86322065875085)) (lf 35737953558553) (lf 6376104027) (lf 3326211))) (node (node (node (lf 319495) (lf 3424585) (lf 319495) (lf 319495)) (lf 95119098552483) (lf 869299194036617376) (lf 108203214782563847118569510)) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (lf 10994736874783114616866) (lf 6241787981) (lf 62129856897071)) (node (node (lf 18143619751945) (lf 138548935098396) (lf 18143619751945) (lf 18143619751945)) (lf 132503030849709) (lf 103367511405016791359471638) (lf 17249018041)) (node (node (lf 6375596059) (lf 2031811) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 68725718556749) (lf 3277077))) (node (node (node (lf 92919001325701) (lf 3391829) (lf 92919001325701) (lf 92919001325701)) (lf 56628540137507) (lf 46734143692805) (lf 7584161865)) (node (node (lf 46731190509573) (lf 3359103) (lf 46731190509573) (lf 46731190509573)) (lf 7315234853) (lf 1712335) (lf 62129856716849)) (node (node (lf 119307280507017) (lf 16644407340) (lf 119307280507017) (lf 119307280507017)) (lf 3959873587) (lf 53332287348809) (lf 8389501021)) (node (node (lf 18144022470681) (lf 126458065109076) (lf 18144022470681) (lf 18144022470681)) (lf 12752216218) (lf 6510338079) (lf 3178785))) (node (node (node (lf 95118293049477) (lf 3408225) (lf 95118293049477) (lf 95118293049477)) (lf 8486322024707362447494) (lf 8486466157489704943750) (lf 1117020816129196200)) (node (node (lf 7822230218758660702340) (lf 13422878792) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449485359) (lf 132505178579145) (lf 9445818464107210014928)) (node (node (lf 87421711769747) (lf 16912908412) (lf 87421711769747) (lf 87421711769747)) (lf 93696104730989123407855638) (lf 136904298930389) (lf 141303956250849)) (node (node (lf 106113677910173) (lf 16913465468) (lf 106113677910173) (lf 106113677910173)) (lf 4362592303) (lf 141302345490641) (lf 3178801)))) (node (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (lf 87650737709102135901454371) (lf 4362592313) (lf 7315726405)) (node (node (lf 5436219409) (lf 3211631) (lf 5436219409) (lf 5436219409)) (lf 128104447402149) (lf 8560262142083443769480) (lf 132507057873069)) (node (node (lf 118208171532435) (lf 126454038577176) (lf 118208171532435) (lf 118208171532435)) (lf 62126769446959) (lf 51132995510293) (lf 2072789)) (node (node (lf 121506840682637) (lf 126456722931776) (lf 121506840682637) (lf 121506840682637)) (lf 106115288719541) (lf 14967070875) (lf 3514795))) (node (node (node (lf 1368199) (lf 3162443) (lf 1368199) (lf 1368199)) (lf 95119098552453) (lf 9445602264933327044768) (lf 130857454854310)) (node (node (lf 5570224147) (lf 3539315) (lf 5570224147) (lf 5570224147)) (lf 102816082665643) (lf 14027432133) (lf 7449927727)) (node (node (lf 48930482233353) (lf 109962437656616) (lf 48930482233353) (lf 48930482233353)) (lf 106114751766697) (lf 119311441649815) (lf 141303956185305)) (node (node (lf 86441664369572614550798358) (lf 117661166649416) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184537) (lf 121510733455517) (lf 3326231))) (node (node (node (lf 110511187435657) (lf 3539285) (lf 110511187435657) (lf 110511187435657)) (lf 96218610196643) (lf 117111478853765) (lf 136905372803303)) (node (node (lf 117108257235091) (lf 3473791) (lf 117108257235091) (lf 117108257235091)) (lf 130303739125925) (lf 1712209) (lf 13577312605488510795824)) (node (node (lf 119309428007061) (lf 12886376512) (lf 119309428007061) (lf 119309428007061)) (lf 101716973625493) (lf 53332287332377) (lf 7986864191)) (node (node (lf 18143888220177) (lf 123159664394326) (lf 18143888220177) (lf 18143888220177)) (lf 8389091373) (lf 123710025195735) (lf 3309863))) (node (node (node (lf 918828891648401540) (lf 3514795) (lf 918828891648401540) (lf 918828891648401540)) (lf 31338833174565) (lf 44535120437257) (lf 109412288176133265261609002)) (node (node (lf 17044108140563) (lf 14362402902) (lf 17044108140563) (lf 17044108140563)) (lf 7449468967) (lf 132505178546321) (lf 9445818464106941382832)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (lf 105015777091751) (lf 136903762026649) (lf 1157563659344281824)) (node (lf 123708011454623) (lf 4228341815) (lf 123709890896033) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p2275482 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172e0c585ca97430eec2204b9f88e2150a5cec0db0222059a5cdc3ed07a92e6638885190c512e5e08a8546972b1424291464589ba13643224aa587160e2408b8aa49727119c5be4b91822605925c7cb7f07112e36132838897171bfc38084c70d0212ca5c4c02901f12e1e0e78090970b166c2a14b83898a130424b4b818d6228fa5bfc411081e02425bec44f092d2dee225844d092d2de61a58a7896ef046c0b54b7580ba02d25b9c4dd09ae1bfa5b8c70d0a41173628485368b93173425485c896df03f42e7854696db1a141664b6b846e0b041734b69846e098c5b3c2c1044d2d960bd81a496c7099c363863e96c30d3c03082ae8ba3143c2e8853296bf233c3ac4b5d8e8e1d9a5adc073040206aa3c3c8c50f0e00025acc71d12bd2d5e084814490cb21944af4b5581fa14da5a9c10102891e8e46087a296a3161c33880630941219638e89a28f3717bc3cd886494fb0e9c53e43b987720d9a0adc0a9003e056c0334b4f8ad6151a5a6c88f11912d2e336876f0e892d261d98366909321242514b47851e092c1c84b458e8a1c741e14b438c1e193c5798b1b0c4d2d06275848894ff0e341c5830f14fd2cfe2a384910a992cf643c85f29677161c3388b3980c6127259bc5af0a452cd633585810e892cce386852296630414080878e9633115458c4b2f8b9e1532596c1090e620dda1e9c17907a52cae234863496530d1419a8090865b0cb43fbc7f701091f2e3e58624952307842f948898eb21f2e54888888f8b230c3e247a18f421f2a3d4c7a901092c9e2348b258c1e18c23f4c1cd03111e763ce87e89647021442588c50f4d2c8613483888fcf230c3f34b0381a62c0a58fc0fd07da0e2a529ca530be52c7612584670c8528ce090838c9087210c25148579466215a58dc8850fc92c663078624962f046c2a44b1588aa195c3164b138abe07ac0a14b118b622c2a587c6290e221492585c55d16152c3622a8a74961711542944b0982360e2a583c3ed07112c0e0f08b02960b1584581c04d02912c0610181aa95ff0eb41c5414f829e0a9a422c26107111e4e251879310892bf603d82ee87f709441fd83748f9321fc3e44a15942a1f12518c1fd14612bee32e84e909112be608d838c95ef1cbc12a837495eb02241a2841b087d2bce327825505212bc612a86550529218646c886095df10241eb48178f5a228440b4aed8d8618f2575c5df0a852ba608b809095cf28644644ae58676024241fc351067a02423c4c789107e128a571c11b15292b8635a85d50ed12b7e23b866908e52b7634086cb06260c341ea49fd8e560fd435a865313f92b6e04b809508552b660e6859f0bc51dae284853485570aa415583ad003a028403347698ed61c0c3b44ad78e121c3c3b34ad580e62b32569c311060e0aba568c8cf10b3230c42c4acf8e560ffc1bb4acd957e0244565c179082a0f5a55fc2bf157d2b2618782ae951f0ecc5474ac78d6a1b6a562c4710a992b0e0bd80c8958321042514abf88260f5255ec237054d2aee16083da950b102c5424ab98baa1d9a0e0c1c1153f0f5c1ed81c5153d2ade1998090956b1c844fb4ab388260242558c26508260e1a557c3c10ce22a82556c8d711912aae157822105612aa62d785f2954f10241c54aa584ca0242551c2c105d12a862c38744953f0c2c0484a9d8d6a18ca54dc6890df52a6611e8a9786860ac2417c8a1105d2a56238854895271d1438c8784952322bc4684a8f867e08f41584a8d8882071421c4a8b84c20e32544c015150f112c226849c950b10340484a83911222bc42d4a7d84ca29f2540c30514ff07140484a7d881e0e1a53dc4d709b2127a3e9c7a10fa529e619c8090910b23344424a7785620abc1108248897f127c24e84bf08c91e6e3cd887894eb14242924a7388e2190a3e6c8c70f992946528885694e30cfc11e83b3054d1fbe46387ee935726ac00a4a6f89f6127a536c3c1076e25d2535c5870b0627aa502c9a711ee2812443c8c3110d29a61da83b71279299e4af897714cb1dc44ba4a638b0e15c44f24a61869a1bfa52fc76314bb235c43a4a5b839a061a52cc3ff0ecd1ff63fe88d90f81295e04284a30f52231c4204a5587120e340e7812694a7208c43ec87f10f9232e4658a51919a21da527ca211151293646b88a69127230c44948078f42201a525c5b103ca17ba46bc8d911ad29261cd842a948f224c46188dc948b0724063812494871ad436e4a418baa17ba51fc5cf0ec528f646e88019186200251dc2690c8528e629a8a3791ba28d64618864946723343e14a31841e024245ac8b50e2d28be0bc83d6945b168c3ac4a2b80e60bba3d8c8310f3302143cc87b0945316d42f74a2780e602d2512c22504f1288e0ff8213012121762b989be8f3f1e7c42e42cf85de0bac11182ce944323344654a1f876610e250ec72f0c1e08c412a86270c66286e441888f91b2223a50cc8d90ff9285e002800f04892856461881e8f1f0004042878b118e1ea23c6c0010f1e1e32509c8af111120963d088249423233442b4a0f8002128c3c688c110852836280834f0dfd282e3fe83768fef1e9c46287f694130f441754a07841207e40484a058472090400a4a038cc609a41574a018e3a25ca4ffc4550a4112be257801493fb09541ca86330e260dd235bc2590d6e18ca4fdc5350e2a0dda4fcc3971219) (q (ReplayFast.packedGroup 6 0xd5260eca4d0db9306e18986ca98330eac60bc441087610445944c158a7e0e32609c035006605125ffcbff0a91304623386b10c79303e1fb83f90f29302e279878910952b7606985b118162b72606c8851069302e3e18a11161530263a983ef157126ce4b489b2980f08c43134c0587120e340e780c3024d24561cd832703d624542154c0394222ff2600c8610f812ffe09184db0a8522c643e88b097fb157c06985b10a452fee187827497f31d4c55c4bf7801e001c0794bf58ea62f9248ac82310fa207c41b87c5073624521c1c643070615225f9c63d0c860c443654bf18ec628dc2994bef88aa18a25f6c5a50b5a21225f5c4df0c11290e44288a914852fa627584e116712f9e43e85f295731ca455c4be58e4e1ad43b24be38f2a20b42364be18e5e09543278bda97bf20dc4554bdd84aa2f6e307863497a31ac431f4b9d906e23725bdc6650c7d240e00489029673174c2eb8a5695bf01240f481488cbb013432e829895830e640a4814300922c0a4ddc045052926de28685229367004c0088009112926c639582510d720dd44d7ca3d0ec926b64fb89ab8e4225d24d4c0ef01c222724d3c6951629264e2728a5692c7196c5e8491583d6157c026865d09d22c14245851f0be5242e46b8764920b0ffc395835707322b3c1ba890184a22402481c01300222272480c24d160523fe38c88fd8e3a25da22bc4570a5123e640288690a6d23de19186e291eb0934115829491e713443d8846e91cf08c414c48d98e560dd2095c1c9018e04aa466c07305cd231e18f868d14ad231620483a9086e2ca408b838a9187017c27f80b4917b22f41eb48c182f210541ec48bf866a0d141e9ca8507a6024245ec1850959070617582e70d3e004c00482468117022c0e048bb8e622ce200ac905002922be48088ae915b242c45648a191ce228244ec9091139226e479889a912b23b444a48b991fa26aa43fc8ff10fd21ce481887290df23dc43748b789b22b7a40cc03110311136020844c90db0c4c5bd45e3807e178a23bc4d908ed11ce26c847288eb136423a44b391f221b2237c4d108dd11b6268846c88d71344235446f888a11ba236c44508d911ae222846a8027004c2594009801212ca008c011096500564d98014915f26bc00a48ad93760052450c915002922764db80149137264c00a489592c6005243fc9ad002921ce4d8801490df269c00a486d9352005240cc8f5002912b62568014889b113400a44a7894e0052225c44b00291e5e40c8796902b206440a47f390321fca3f0c8190fc11f4640c87d08f7f20643df47a590321e92251c873094502164398084800321cc000479191421e42288c8c10a211eee46087ba905b23044164829918e2b023c5c8c70f15203e463880e8f4f23143d34827918a20a20dfc827037d1fb641387ec8feb209c3fa47d591861f5241bc8c3106d1ece46687b28f5f23343d747ab919a1eaa10fc8cd043d030646680c090172334405486990fe21a241dc87f1075214e45788ac908f22bc44a4839915e20e233fc8d90cfd166646c85988e2f22ec38b47fb917a1c5a3ecc8bf0e2d1f5645c87168f6722dc38b467f913619fa3d7c89d0cfd166643685988f5721bc2cc451190a61442251c84709450d763fd835c843f1f6410f41bf8faa06fa060c7b3018102163d780848f4f1e9c04247958f560212000c79500011e463c880008f2f1e5c0004b7b8d021b9c365447b8aae11ea552c3ad15492cc65b98b7a960700d45984af5810e2bd2420c4d510812b762ae8b02950f137456e41c1811e070225fca87097d28763278a1c9673155459c46b78e5e1ada5b1c1f517392d863378b6095bf113456f4acf86ae2b3a12ec03704b9096e01b825a8a23111c28844f3899e13ca360c4d50d81177626985dc809f00cc027446f807211ba236c03908d911ae01c846a89e3133c27844f5899e13d2087c035021d043601a810c966b198c5b14a258eee2cd2034c03b00d1019601d806480cf00ec033450589ae1412283c4d70a0d140e26b8502824f00f4093412b807a04aa092c03d024904a601e81288bc70c245124277807e09da13ac03f04e909ce01f827284f300fc13c44db89b6178a231c44b08c51b2626e86c88d97137436546cd89ba1b322f3c4db0bcd179626d85e488ef113423b4473889a11ca367c4dd0d9d11d6226847480d700ec0354b6d861a2db20adc03b02b52b6626d8ad8948b00f45224bd98d6a2f5e307863297ab11c431e4b398a12042429a481788e22ce23d6c7ad0109101e40b8406931f04244c7478b8f1600025e9c053054d2f4622a8486979f095414a4bcd82ba02d2406c82710192a060578a80979704841c548b591b222d219bc349066e02425e4c2c107a9289e02f8a26913f0b0c113484189461b0442088c7113d2f1e1e882e6978b173c2a14bc382460e2a5e0c38904ca288a5dfc4c709920baa5dec091177700f401f83869773018c0b64bb7858a0f525dac18707ad2ece2ed85d914ad2ec63b287590d621a2437e4baf973214823ebc7d7010911ee2f6847b0a652eb6358864683df02140f787d78f4e23143eb4bab8112021c20d4a0b91b2282a2a5c4710a95205e40b80848f5b22843d64ba9868e081c5134ba78b3a0f5a513c4ff144d2e2e03981a296f72dec5c54465889611925d2cb7b08ca12825d1c3ed0879) (ReplayFast.packedGroup 6 0xd341d982a89ad71b0c31f499199762642413c827109513260fb809080ff06940d184c900fd35a657b82550e2618ca6b3c1d50291359618b82ae9ac70d0c37c4d6183aa10fa6afc459191135763258d3a9ab7008403348c78ef6082c220469786561a5c4634d59877a1dec3a24d5783d20ca40a386e310a61f1a3c7c251049a1e3a65cccb9028d35560e881249aa703f423385489aa31cbc084855b08d2354429b87150e220de466586349aa31cbc4358867100e211c1bc87130c6933b61cc8cec9a9f07ac2af85af0bdd353666187a89a9716043bb84fb092e127c0118065015202ac651860b0b362cc26a4c1eb1572051c3d088e294bb1d9c52e85ee9a8f1a3c1168a0e9a8b1d9451e837a9a871cbc08484690b99307660e87649a83236c44286249a7f05145efc0cf01aa1e2a1f9c6e317be122a1f8c3f307e20e6440387ed052a0a5c119822d064a2c0c3d48d3d99860de269dcbe50d6a307269cc625181a120a69bc66d0ef21d1269ac1d30a8d34ce1f681d5086d346635a8d189a63211c42d4d11840e07dc5bf8d109a5f199c51d4d2d8c4a34ae38587589a53032c0b64d2787ee0fe452b4d258d721acc52b4d238d1e295a690c01f00520ab268fc023005a0ab268ec1e11451346e18984169937326c2454c958d26115432b8c8902763252674cce910ed2aa634984e916322aa443e888a9a332f94523863688f721f423d85209a2f1d6446585ec964b192c39386b516492f663258bd8964f1ca435a8b269a2b1c7466c42ab86860aac37d82e904ca09a434286ce85570d0c15582ee9a27337429c4d11965210e2687c4e90be134362a4854303a2030c0924d0b900e2202684c4c508c9341e36b89930e9e1d92678c805100221a446e8cf094730e241c683ed01fa28e43b44d0588ee15bc23a4d038a7e190a67dc74f19f5340628485328c63120c3188cff911e20ca67ecc49056933ee3a88a5699f3010c18b82a699ef1d443b1499389de264a67ac1090ab22cb438a85348c571c443154cf3911e18c2678c5350e1a2ae2677c4670a7133b638a870718b5339e326860f19cd33ae34a86dc99d328442914a4983d62922673c86310ce221441c88470c52121c1408634992718c444b889310d2237429980fb8e1a32d207ac0f5000a03ea53cc3bd19ca324c5bf81f714f210e2672c20706961102671c5090a4614cc670ca1110c52a0e3128a830a41337e0f08142997f11a465f4cdd90d2225a43dc83910f5336e1cd83270cb933661ee895c99af080407c4cd590a620824c6c98d0e3a31ca669c4f70999334622a865b16162a0c3164ccf82f60f5a650cb2d194222ea572c34f15c92f065e0843e953b223c54e43a5874a25da583c24b160d1ec6235882d1085094e319863104a61ec42354ccd83860492665c84710053326387876495d30ea45bf8389071609c45744cc787460e32662c2cb044d330e1ac835b0f1533061188b42997f1cbc32a8cbf0e261c4457b8ca10a6532fe3978255072a18d444c8897100e21a457b87150a6532f62af879b117532ee38e895c99731f1443c4cb7868e10f265ac7290baa1d8a608c72910c2235c2998c110ec5325e1cc8c9699670eac1c54cb1868e1102657c69d180d04be2af812e995b190c31e8cab862209ca654c525194f215c0a24ca588aa196c31287110a41328e3bb84fb0b021832650c8691009297e52f85ec993f15542d787591192233c469886110b221f40974c9d82422a5253ac55514e932262af85af19121d6264dc83910b52e562aa8b949933157c27781e915512ffe238863d0c862ffc18884b10d9504be2d785090e52175459b8535025e17ba64bc3ff06ae2fe451e8b2c992b16bc2748759091620dc4674c9387562dfc21d4c9192ca19944b84c8f90b2221c316862504521c441b380cb0a4932362af8b3699170d5c1ff8af7147a2fd2644c8cf10b214a2643c3451455321603981aa8d8b1b1437e4c83836a05d2640c1af037617ba17fc2ff05ee0a4263fc1af028931f617b884098f7184431243fb86ae0fea1fec357020a0ff263cc8430c261e3263bc0fd08ce153263ac26f0c7d317662e8436961f2214508845b04662c3a639c3dd12bd31c61ff876498df0ffc1e743318ff20cc2636c50b0a4131ae35e876498d3076c082814698cf10dc5e18b2898cb16dc34b875898c70ca404e86e298c3133c26985ec98bf133c26a86da9893184c6244c5d94562dfa616c39f088230b421d422b845609341484c5b86ea24041bb4c59808a08cc14c4c578092097414b43fd87fa0dda62ac0cf0a492c8e59184f098a71b74358868698a3173c3b342d986420a620efc04903be0522037c06f05b1313e18b843c989b03f41c54c4b880a100c3d44c49845a189a623c04903ce0522622c1e30be500661488019052d310e2d285ee988300d40198146987f133c26a86e0896f12dc25a8528987b133c26985f0897b12f429444bb8a4612ec292418f831e148a61dc44708861492200c753186e10040a145998a1616942e98598987317544b644018ea606ec2004c37836206cc3b341f38fae07ca61ac4d509a61d8a619c7530bae1002618c24306cd30be1f78bf4985b104441f4c2b87da1d92614c3ed086d309e07e8548984b1ad439387629847142c2d285228d171acc34586dc880310043b34c218e52279260fc08d010e))) (q (ReplayFast.packedGroup 6 0x364438e842513aa1de44b9877b12de023c11486710e3625ac2af85af0e8e141c4b686930eb2233c443891912e211c4321829d097d246e21b831509911296338849d092e0184252489b91361de400a449386160b32212c3930ce20c5c6748d910e8a153c2bd85810ade23fc48d84251396345c38e83170726153c674896912da25bc249896b0b5e141c4b949cb9a2e0e4c4e58ce50872271c5424d178e3a27524e5c39319ca10e41f68a851392366c4e54ce9807600fc15749e990ea21843b544258ce20e4c3a2857b0e3a23fc2b785810a9e36444f4842512da25ac6cd896e987309a468249e98e3a246c476896914f2257a48dc8ff0ce20e4c3a285811b221c744b783930e3a1d142b7891b1b2614244b6491b9b261c7449383930e3a1d142a78bfd10b221e448d491d881210e248dcc391a39246634988a092271cac62587a90bae1d9a450c60f0c96189a249c43908822eac0e28091061e0c4c15784930dfd136667485ee86db0abc5558278823b1ca42ea886111ae1dac1b68ab8811f19c41c9808f023a27a449084d90e8a15ec2c0856f1232247448d8719124a1b4e2d785078e8e17542838cb50dae1b4c68b450791b62384510887d0eb21b642f644d98e6a047445089e91242023c1c983170ce20aa41258d95123619c420e87710ef6249448e87470baa136438d89190d2614242d7850689b3246c394867109b1228608e89e9124219c418b83930562016c154824b1b1a15bc38d871912322494450891f084e244c3bd891d1b2f16bc5a7c6930e8e365a48bc72717b1228648b826904c6099c5a788a093d304740478671062e0e4c15882a913d21de46cac427122527a61c98a25123a19c43a2857b0ade124c48c891b0a121c6449285af0e021a2445787470baa141e3ac8c1111910476338831707260ac41548d8d0a0e1c6438e811d0e8a16042b7849312ee25cc6c9896d12de1c043448747193d047638e83930e36016c01f86710e6a27a408e88ff13aa098413288951b2a02424f4c77912e526764ce877913d1366e39487470baa16bc55c8a5d11b604e45088b949b3326643bc89d88a0f0e4c338831705620aa46c6850711fe016c01f871d13aa25a41308265012222541c98d959b2a10546398cba8a0f023c47f871d0a0d297e394810907fe0df451e8ab88a0f0e4c38d86710e8e141c3a285810ade2d32283c77b072619c418b82b10552363452f8506969b25ac4b7896d0d26327a52fc24b04c2098c4c1c7470e36260c395896b12de25c42d78a5e93071d1c4bf8983130a16bc3938a5f8d6a1a4c26b8b4d0eb1141e02d88950e8e1dec1c9871b13be25a44b5896f12b616bc395850712da175464f86d30db2297a283c95b0e561d1c125856f169e099c34989710a0e1d626cbc7590e4e141a5a7c03f04f2024408f8a9493bf00fc1328969121f2dfc48749d593f2257a487cd95012122be38086ff062217ae34086ce8a0f1ad4464888f09ad03ee2ea86b509ae225c449886911ba03ec29a408f87260c5c33882a905623634213871b011d0df61ab83ff06f913663a289131236247c6ac87790e32247449089250d6a1d1c65a8a4709af183c3258632811f0e4c338808f121e153c3a2850709b21c6438e895f1ab21de426b8919124a2474490872b0e8e16bc34987590bd6247c2388a9503a2150a283c54f0a0e35644cc89130aaa266a283c507115e27542ac89d2915f157c2aa89de8a0f246448e8551123513661c98671007e023c487854f0e8a1c6438e811d0122099c4af8d590ef2135c48c891f124a2474490872b0e8e1a4c2d785eb0eb1135e38e8d930abe25ba252cd590ef2141a047c54f00b600fc33882610e36023c1328091023b129426b84d90bee125a047c71b1b2e023c44d8913023a157c2aa838b133a266c0e98b4e811f023c2a78d5916fe2f0c1c5811d10fe15444574d97811e266445c8b7f1b2b04741c5490f8a9e243c4bc8d591306157c38d897e93f327e44ad4d938e361c744b54d918e3a24326c7c67100c60ac26c6c6711b1701841584d8193261b5c33f41c983d60e6c6c041278392049a563c6c30c8d17ae46888531192235c32586b5158e17ac3b14d8984de0e326c3c06902d536160b3801f02d517de011846489bb11c454a8bd50a86190c5f9803d09ba0c442f085f70956024424f849700aa11926c1c3e5124d324e27e84a0971316e45ca464587c2249a123c005001e091a248c66704d2191438d871d147618fc1c6838900820c4c0e78091055a1244089811b00ba11cc157858715022e240b642ad855202ac15644918cce09a438e8a3b071218fc189864500820e340e7809109221d1438d8719192632ec6c1834116d20aa4157802100c2113409084729b07360c365877716c2249c4b7895112d624344b289770d3a115406987471911360e258868507b6031c0c3449180820e3429f849114aa0ab41578005001e0d041244c93879609a41c486670c7e0e340e7871d1a36107449383e114cd1246248847297e311a439485570baa324c385871117e136060268563029131463868c510b4135fe185830f044d35f606285a09af72ccc3ac4d798a4a1c4431245a98b52174c2f74d7784960a9a63cc61118f135d61dd834b06722dfc048838f822e0e3a6b9c3ad022e05aa6b8c16d038605a2264c207099135be3618bd49adb) (q (ReplayFast.packedGroup 6 0x18d21b6c38d039e0e22099c891112e28444348a75026617321b5c47515ca048c5e181d30a9904f66978269008204f209dc66d07261d1429d808f19d204ec38e89d51a5e09a409ecc1508e504ee3368393011e04f426f813a827b1c0445786fe827719b41c98745027615ac2bb854f011e1c7409e86b10df21a244b6896512e225ac22a84690c9a183c69c413d92da25944b8896b08aa1ca4234864d0c1e18c209dc66d07261d142a7808f0e3a1c6c38c836b0e02137c486813992ee25944b7897112d611542d7864d027217cc43b8879142220dc585813b091504e622a813d02721b4a1b5c08f0cda0e4c3a2836d0e36162c38c871d19d211d429d88af0dfe180426185050112021c05680a7056214f41b580290d5a12c42e381ab094225da29ec39315560abc1588a7705be14f41c58121112914f620b838507b62b642a6436d8a7a1be437f84c30a0a02241b6453d915e1c044e48089062214f24e4c6cf095614141b6c0ad06d922be34086e90d9e22bc044853d95a6356c154453b8cda0e4c3bc8745069a33a4047871b0e3a14ec29e856b1b2225ac47f896f0e8e256c395896516e6110421c860107da0c4c35884c90eca249c46d80d314222c424c1c3ed0871180637c86ff098602c4282453d8726023c29d871b0cda0d34674877916e61d142c5853d166a288c1c98779088114f61a6853d05520abc01080670112283428086cf0d021c0229ec34d115e1804280843f061e09e40038067155514ee336834d19d21de45b987450a7615ac5e0847316fe34bc4c18501115e0e3229dc71b0cda0d34674877916e61d142c5853b0a7a14fc4c181231a5e10fc1c488af04ca02c40484983869a33a45b9840f16fe0e141578643015a17ae38085eb0dfd14f61c68c390a9914ee336834d19d21de45b987450a7a14ec659838d1a5e2dfc45780b10881256622a84e90da7326c58544a590d2222a250cd8312bd000e0058003001a225201fc03d007e0e321b5c34100a608fc158413595ce1d62047c08f0e8e23fa047cd910e3a1b4c047813512d90a8638d896a81eb156451c408f81ea1c744ad872b13aa1b4c2f4808f0ce20e4c2b7871b0e8a25ac47f87790b5e25cc34987591192235c5c0897113060dac57040f58da617a46c8871d0ce20e4c38d8d9b01ea25a44b582a111da12844b6856f15262b945e181231a6912866c886d30e3a04d638d896b0abe14bc09a42a1872619c467489690e3617a42af82a1197623fc3aa8a390f0a25b42b784a500b60ac4157802d04ca128427f8091096710545e144a5872633a44b484a50242048c44a8aab04c201845598388894b2ac42a3838b082a024426d806109fe12a45d242a198e623fa07acd9b0da6364438e808f0ce20e4c38c82a112b2157c5de8ce91ab2367451c8d5d094a08dc259826501e912ce4e5838d1392048425940f5846e1de438d85e90ce20a74649856f14f62a24090890f0716151c043843515b2136c064859b01ea01cc0d344a5872619c467482a91b1a09844ef887f089a129c22584a49abb271c6ce44a58ade12926acc3930ce2016c158823f13a12ef638c833f13a325dc4e3c3df12a1256638c871b083a36644ee8959086634744e349598e321c6c4ee838904d23562150ccbb072610241c48d9b0ef219c438c841d0e361b4c6c8871d011e367c2b78bc3054225644ee89c71a3a3662150c26506960a8453d8bbc92b325646ae8409071209a44b8495988120e241328269007e1c644e889f513e202444ac834b1b19368626f80430935367e1c981278812049c1c54d9d8e3225da6cdc3930e361b4c6c8871d0ce21d142a78d958ade04d2093caef018f031c093413591fe25b4394813512d5356668e89d6992717a45a68972939733a44e546d387261b4c38d871d0ce236544b78a250b0235643a2896912e213741348d2f1a3618fc1c4838d0082104c36581cf14aa12ac048800508ca01846494d1b84d218fc1c4838d039e346a369c71d0ce225bc36989d49b2b1c74047896f0726289447f8d5d92e6347639386b50d26192c57086dd07da229c1c4888f0496135a527c6930b5e1b745278758970311c45ea8b810a85338639383f70d7e1d9226cc1e50b621362570c7470d26357251cc72902691b4e2c08d58884b0ffc5fc41358baa14242128139026a1b4c59b44258ab216bc212408f8e3a023a212c5ef10ea21dc4308a110ed604cc5ca439d8a121cb42ea8ae10d6a092c51c408f811e10941ce8d90971f16e45a749f9899210da4e3c71b0ce233a44e389f913ad2b8635a872909ae03ec44980fd11ba0e2c1f68ae093f309a44e5c2af00c22e3a4acc6b50e4e08a41c4838b049608844e588ad047e256426b86951122221445049cb81fa157c09080c713ce17543b58a3511ba32d43a98aef197520be41787790ee227d2417c9a10ede2692404c7770ef62682369cce10ed5141e4cd877913c50e761ce89730ef2109c4af439d91fe109c3a3871b12d61b441b4867108f209ec4af839d0ef620244b7882f0abe16bc283896d08d615bc3498bff0eb225c4464888f1649023e2128d91011e0c5c33883930e3a27e44ea87790ef625cc369802d00b60abc1258a67139625b42b7898308e212724e5c7470a5e1c6c5a646d38e3a10944ea877912e61dec4b789f914ce272c2a7857b0ade25ac369896c9397) (ReplayFast.packedGroup 6 0x1a4c2318965099a2c542d188889bbf0b040068db305d622fc11b8dd9183e37766d68bc89bb7257c1ca895a9bb308ec3534dd38aaa374a6e4c3ab14ed1a8655d8dc90d42375e47f89f69bab131c0d34dd38a12042429b4dd18e261c141ba4dcf87da2f226e6c88f11ae2c94612846717892dbe5b787669b9337246d982c105da08ec4bb4dcb860e1b2a6e4c2c11b660bb411d8dc49b8f0ec457c4dc58e3225d26e1c72312e936ce6d98bc8956f00345b58341156d37063918dbf8e3625d2511c9f30d2627da4a5c74717ca288c46d494992962b844a44dbd8e8e2f926ddc973064e24e2353c2c107aa0f6c0e58db3001a2aec19b86a703811976486897312ca197449c4db98e8e2ae26dbc42b03d624326dac4730c8d36ce160800d157601ec0398013150a0f6c0e58acd083235fc18982e50d0d1a9e160800d046e23341ed8d7f03960242350c6a70d42004a0e0c2eb0d4a07026d8c97317ca25c26d6c3051b5927b66d8864f0cb227b26d8c94b0c9625226d7c2c1001a35fc1738dad917e10626d5c6930c592d06110822504da23341e9404b80962d0246cc3ff11b12aee0bf8aba961f035458749b7819e26da6d4c329063a2ce26d3c40b07b1369637f84c30df1368e2d785289b3f35744ad4d9b80ee0bba6cac71d12b5363e3b383010ec536360f48049028d0b2620582c907a935a61de8d689b0328445108d7a9adf19bc2824d69869a11026aec71d1311356e0bf83d69ab31a0c1ea4b878076110421d830501562e1a6abc0dd040a2d926a8c07305d5352e2da81e50baa155c52e4d4386da0e24113830b082d1f5e1d4838a83e31f5c0f84d3596362c52698c60f0e56095432786351132224c40388dd1a0b2b5c57b48e78cb6239a3fec1470ffa0dea1f8c2550e5e01341f88d049a4b1c6c4ee4d1787ae341e5f383da9a0b0954397804d100e1fb457b837b15e20a5c1ac8233064a0c6c5814bd184962f4267ac2c50d3e1b0c3434ced8b0a0f0455845a182fe1682674c3bb00ba0592267c4cf1a0d0e762a8839c997f01246744959872a32fa3d8c55d12b11abe22287b0830b002c0c246ab8d5612ac35744dd8ad21372249c4cf092533a62778d5698b70e6462d40fb8e5a03ea554c65115512fa60198be8977b1cb45de4c518e0e31424acc65712b104762a8811c99bf13546924993899e264a4fdc73113f51e3e01b878e888f111c6764cb38e6233d264dc72f1ad12ece2698bb29673134c59c47b189a61ec209dc55b0275297e3a98a5e921f002c4874a7f807e29fa571c57115c52c9e3258b26992b154c6a14c938cd6352a623c39b188d22f61cc88bc94eb0d0453a4b198c9a2c621bec72b06f912461d7849098e704b468b499d8782363a4c6cd15131916663a8859891e700e4479408b810e022a404c809133930e63308d6e9207273c4814c158082341245bc041116d11de020847688eb010423a4bff844a09d25f4c049008a35323eccb2d100e1f625f3c30b08312f6e15f83d497a7183c28484690aa6115431a8bc19a6214925dec55308d21424307864d08aa18a4441888b10c220ec3cf8537090e149407e8043019605a25d2c7ed05212dce3368744969b02a40344b2b858a0f6a573c1cf02512b6626f8be6956704242ac8cde942b28540a14ab18cda1ddc3a248bd84aa19546a846d992ca1bb44b644938db2360216fc60f0c9a189a16dc071000a00b401082db05be0f5c05a84cd032a061a0c2c185001e001425888bd09260f6a53dc34b1b1529e6078889c94ef10241c44a75847e2f4a247c54d091e151a142c28512e929ce3348a728f6317542e987b094ab1a4c3ac4a39912623745fa4a23910a2462506c03f14a911ce020847293bf2dfc5e180908edf09942098388850b0a143b788fe9393326c290457b818e0e2a142c965050a153c2bd8d94850b364c4ef89c912722834648839311fe34742d78285169d283628989c913be259449c85e90da20e4c38c89770e8e16bc5a68bff12e22d3c1428d1c93bf04b4047896493971dc453c405380a60ac24e4c12d113625d404789c912c91dbe3b78d9293930a8438c876f12ed22be21c843b0672132244dc95b073224e23b7c5630e8e3252376c6510d6a2fc231dc0d3162114ee4678887162904ce131863e800714ec68b8d9102661ddc3b7808f00061c744b7896d12ee25942b18a39054118c63268bda8007364c47f853b00061c7420f895e8007023c00185778e3a2592155c5cf14b9000e0998777000604e638e896e800736442b087470a76023c2d7813911b62384510887d0eb21a2438e800312be16bc336839303d6353c1f185f30b9e254426f834305561bec11f8237112a0484376838d0a8e18ec68241398cda18c4358857709aa36443a3871b0266023c44d87270d7e1aec3b385610eee1dbc38e896111d62fa409c46318e8e04cc29d866d0eca1c9c318857711351bb6090854c8c631c9c376863111371c744b846318cda1b441c9826914060aa401086310e3a28cc44a82370da70f8c4a8463192be08e41c6812111351806326860f17dd15de134863e8a7b13ac0f685f2894305ec0d4436b8c9a183c59541338a7604cc68b413b8c1e193422a8d43094a18a2099c13b0cda0e4c3a2854f011e1c7438d813d12d2000c572836b06da092c486897112da25944b584550c9a183c39384690266)))) (q (q (ReplayFast.packedGroup 6 0x6340c7494988aa1a4c290894795a21d6249ec0e706cd22c637188b11a1d246e1128272824f049c4c846e199aa1b82485cc0d090d23660118064918f04241b948c184aa0dca457c23f1b35228611e8b4891130d5c46c47b18baa2ae469985ee8e1316bc4448b188d9b0ebc15446c986b604041bc46a7939e1c744b4459799ca2a14457448586da1dbc04844538b0215ac239431d8cce2a4a0aec0f716d2057418e83558e3a24e218ec15d01ee114c24286a5063a0d544b9431d8e3a057607b82e3063a2da46d982c102ba1b444ba823b0b2e0b9a0aec2c11b66114c4ba823b05da1a944f940f7801a0b046d9845301ee23041e98dcf02b91a860dc81428cbb25c434984c3948622821e9c3370d4a0baa0aecdb3058203dc4608ab70d4227b40ae823b05ce0bb438e83170d1227cc3a38d3b13dd05760ae822912e60b9c18b87b082bb1c244b940f788a612ac350800d058236cc32e88bf05d60b9c34486a5045208ec36480f707da05744a5898682bb25cc4b886b511421cbc3a3890b110503de1608db3001a22fc173823b0442114c17584c3177e3704003800f12360c541e984c9016a06ac0ae80f68cbb114c350800d058236cc35386cd0cba2a044638237156e0bb40bc8dd4918f1b346d982c10d42114c353893d0d4a231c176493d8cba0c5c1f689488cbb0b045b582eb0d4a1972366c6a70d4200341608db307b205e455b893d12760fd436688c705cd1b3618b833712911a9e36686a717911b363668453058236cc17582e70d4a251a353c6cd08a600341608db3150225e435382ed098e1a940d580e712e51a9e366823b0d4e25ca4bcc00d15021b342298dc1000e0b046d9800f12f20bb411d80f712e6068c0bc833692f309ec3528c1f1b591b3613d82c11b661b3411d82e7044e0c0c13b46cd8d4200341608db30d9a2a1c4b8832712b60fd457046cd9bb60b046d986a10d9a0bac3448979064e26824bcc27b0da227b44cf89791142183c12a872f153a220a366cddb0d420c5c4d04453801a2aec1608db300262f241ed817908a60bac3438337060a261436649a192e2256c3498b42930b114c16083db02f20b8c6ee44539b660b04006898504760b9c45f82c1130a08ec1138bc91b660b9c18b83db02f2114c4d086a11b5e09bc1bf8d1d133d26166d982c1001a114c4c28a8784520b9c45f895e930b114c4af89a10d122f241f686a1063a2a1a4a5c94b13092a1e54388a112e12a1e44188d71b7a25c24d0c453001a2aec009869f1b660b044d088bf05ce251e11d897288a72aec009869f08a627cc55d80130d3e114c50048fb940227ca229cabb00261a7c6d982c107b605e455b8bc90d42114c32e82e3127208ec6d7465d8cba231e11d89388cbb0fb416082e7062e2522229c6a117920fb419384530cba1c743d8cae112e11c264a589708cbb114c6d982c107b605e455b8bc90d4225d419382c10476089c6bf827706fe34744f744539576004c34f835486f71964119845b1b550dce1bd870906e50d5618e8b691b660b0432e845305ce089c18183548cbb0b8c18e8089010e10645e444538476114c4ba4597983e36bc5e444859b660b0417682210cb9114e110845285c70b04460800d090a0cdc137822704760c745b4859712e60b8c49c4597858209bc1138dc104761a843aa8724890b0b04137822704762da46e08abb1b660bac0e08597090a19e45438c748b2f2aec160826f044e08ec5b48db303820bac35087551b82314c392448585820bac1378227047608a45b489731b6a24e2229c2e3063b0b046d9800d117e0b9c11d8975058236cc0068abb16d222fc173823b03820c741758b41118e2a1c39d863e863b1a843a3800d058236cc45f82e704762aec5b481c112e6306c0068dc1000e003c1608db3117e0b9c11d8abb0d421d546ec81ab01ee2da40e082eb16820c7426184530efe165c43687330c7d114e21e8441179a2a1218ecc1b001a3704003800f058236cc45f82e704762aec35087551bb206ac07b88c516d2070417586891682004c5e4867b0d020fb4542831d016a140c5bd8974863b024c065804300be18fc323864908ce0c742298943128e24fc2d787b088a725bc6f188db106a377c36b896515f612142ae844311f625fc229872b1b521d9a6efc8a90dc613a44b2431d92de378c45486dd0db613942748ddf063a24fa6f1ca210eb216bc4b54ddf91b61d943b4872b09a6175c2e988ef12f6295a6eccbbf0b8d306e00684c908162f222cbc007001e06ac21b83bf01ed0b8e32e82e30b2e199431f868117920b0455d823b046e36cc0e08c1a8b2f36cc6e086a1045208ec11b8abb0582197417181c11b6a1a246ed865911d625844b3895f12d636ec4ad89650e8e1cac1fa8b15183a220c44688870d721acc46b88250fda233c5ae842b05321d6463281b30b2e025452b4db58d123724629865912be25ac6dd8965162a223444387ed1156336c36e890d0d62371c6da4c538cca2a1c31f465d9b82003455d82c11b6608ec11b82290d420bac18b88bf1bb2377c4b986930cb225ac3a3865d07da0c141aa80b318a6199431f86430d6211c460e8de18e5225b2629c96b0d26001c4b28de1162a004c44388ab18a5197618b862f046e08ec1148bb70712372c1c983b118ea19946488d350cb937761608db305d600346ee4de192d6) (q (ReplayFast.packedGroup 6 0x25bc70f871d13192776125893293b31544525498d92be387c38d898c92670dac2ab84691a2524c649889330dda24aa4c6c96b13ba01a470f83b113b238f45288665152600fc4bb898d0da60f946f4892694a336bc4b2897712da11542d785d50a1211ec2908a511c2527760348e1f0762276471e811b162e11c4716838b0a8e0fb42e7896b019625944bb85af16ba2c2c3cf88e093b324e40348e1f1c7a335c1d889d915260ec4673803f12ee263436983e51c2a2afc4938415171527660348e1f1c7a335c1d88dc70cd627644b88973073a25b24ecc9d713b2277471fc3271a39371e0348e1f19ae339e6d78ce712e1335e1d8811b1c5a2c5c02084751b8e0e2c2a3830f03a636b413a809102d6003c0038cd69c7b1c6470f4e3b8746046c71685491b12037471cc0e9089927a63918e3713ca17541d189db040224d40f285b10aa227a271bc3a3023638b46c48e009c6b024c56641f582f207d2719c60f0c9e32ba718c99107ba27da717c3e5126938b608d8df382d2059c0548a7e99ff137c2f94c438ba6310a5e0c36b19fe121a199c237054e0ccc1a08090915b142422a8bc1164d1c5e423871690df17540658df301ca036c437846919c61c642d788ac9c2717547094631871a092c3184e1b92da25944b589270baa386a715c6ed13b11b6636c89729c53302423488e110d22f8a713c6ed0029389657282b09c3f387c4d14e238472090445c4e218472090443f4e1f92ea38161008e0512692cbe3868b2e99c31d9467086bb16711d76385875d0c652fee5fd8cc69c3b1c744a64e1b88d207942d8879b17c538661f282011269339e4b6896512d61754284846919ce14ca709c5af1c25339e4b5845519cd385e1c68bfb071524b649a857f125938561ea838917ff0c245ff4b2f965e1d9a0f7cd8f0bde17b461b809d03dd384e5ae84230bdd07d60fa81a29c2300d401c85389b5b00ec6d64b8b944e0242005c00b02f62e2c0484e0f862622da680c0e511292f8e2ea8d0089a313445f14e0d845a1e32705c795181e0c6c21546d38da625da704c455110a28445d78b0a9c0f07742f74dff99b225da4f4c5ef10ea218446b876b01fa0e2c1f68db9156901a64f4871d1bfe24d470289a28043021c0e28165004201a2702c7211c070f944fb4e0181ba03a444e4dff93d21c744d182018e4227dc07383a307c60f741b389571322090c1004dfd8e46276a6fdc9dd1a971d1c6a54def8b7225225fcc5d517f228dc3b549538baa302447088690ed627741f1895293d337bc4ba89e912dd37e66c788410ec527a62bf85870762153c4af896d12ca25ac2ea88ff0b5e11ec6dc83ed08460e2c2f780fd13d111ee28488db11c22844434847a9bef00fc56648ad81b603944564df581b6039443f4df381b6039445c420192120574566889d040201cc6f8c17b034537be2b989749bdb08e4120889c967b048456140238e0e113c0118521093e216426f8b3c9a870e8413482391a8537ae010802d093528360078a0c9bd3289c5664de7875a09a41c34c1b84d2306a6f2cda51205378e1a887009bbf09a460d82ae898b13142e3401d803a05926eec20d03f602426b1c6631ac537664ab86a50d3e240a6eac11502d1373e1e085730e8904660b3816d023201740484dbd88e219942b987450e3632b42a4800702aa12fa6dac0e501b6227255eca7506822af444e4a27869208045134db384de190a5e4c55d179136be6d785510aba26fa6d7c9d30aae26f26d6c05f012136a638384550aba14826cdc72b0e5226026bac0571b0a05a45408029054d35961348dc69aab12ac2328b509a67199c33884749a2309a433383af1a5e2a4c59a804108e60db45b0809097df1c1432d8bee8c73371c31c8b169a1f1ddc32f87449a071c9c39489e099e32f2c44e48b78c8e22dc31f4a7981c629e2633c6890c49317626f86fc98a713cc2f640138022004c2254c1986a213fc59844618b8a118257dc7df04b928361378a0c854716bc57d41d188ea150a092c471152a190c2a181d1024a0a8c00284be982f306460b41b98372051a622c22104e51a9e6aa85428b2f1a9c2cb44858d4e12120aec6a702b903de35380f687a71a9c1e942e38d4e0b8a5c3c6a7170d2de63538b7883831a9c0e04c2d8d4e36b260fc6a718b927e635389f898371a9c6ba49cb8d4e272a487c6a7121d277e35389de98331a9c68844c98d4e132260bc6a718312ba63538ae895cb1a9c5724c0d8d4e319a603c6a718592f363538c1680131a9c00440118d4e0042594c6a7165122fe35388be80271a9c00948c58d4e23125bfc6a716fd2a063538a80954b1a9c55243378d4e0cda53fc6a714fd20fe353883e95ab1a9c56a4a318d4e28c254fc6a7153d2b363538acc950b1a9c54240918d4e0242503c6a7140d2f2638387030b5e25225b5c1d3039e151a296c07b05ce2efc01481aa88c303c4230852c9683284c3124afb928e3232568c0ad01660aba55dc66b0e892ade681838c950f1c145434a9d8cb2189a543c6950cb2301a521c4711925273e58d8628934315844e147bb8f76043a4cfc7a1104a0e341c480fd07da051c21580431ac904f61d7813d0e89261e2ea8cf08dc31b84215498589de31123edc797106108d600087db046925e607780770351231e12588c692d309545ec494b8752063e1018436831b) (ReplayFast.packedGroup 6 0x1bd63dc88b9017224a41ca83f502b200ec096892d11fe1d1c2d78b5d11c6236c4038a2107c623c43ac83dd0d1232ec38e81e512c225c44b989510cbe057444a8077078a25942388dbd00b2159c24f86f505dd0f162ae865b078924b61ca83f50e3a25dc5ae8d3111c6119c4038c27118124ae2a8898c92530fd438e89770e8e16bc5ae88db1442295245cc71901711d7640088dd1006211c12a86530eba2f92437c3f50d6a1da447188df100e211c4fe47f982f62cac00847b981721d5e01d8d94817302e44d1471f84aa2f5a36cc255111115f617982f7099f33241ba4151813e021426787f9065d02e60a880b883bb08ec551415187ca26b205cc935129a05443ab803b117226ac4ed83f5139a26d44f289f70baa154428487470b5e36e452e88e311b623840ee81ed0852201c3f68a11144221a459b85210eb227ec05c801b0c46187c3c7829083eb0fd4327860f15ee326c35f8af302aa0c946a6415192ea039c3ab83f502b2276c4d589f70e8e16bc0fa8b5d0b9e2e5c1ee83e31322255c0ae8547113a090c0a8836683eb27dc48480e711b628841f1875912ae0f743448a23132207940ae889d048601dc17781f5066d1516307864f04aa14bc57b88c106b603f408685450f72119c6618635143605522b3c4bf005a12720aac2330db105460aa81510989152e46b8a1908e2152c07e837306ee092c3878bad0ec9079606d886e82b307942bf89eb03ca15fc0ac89a288a309541b54159807605640f285130ace15f42bf892d13120fd422889e51386352c4fb44518e3e07960f2813913d60796432854f0076079449d894307ea25342b98587128a24fc49c81630e42253a0f2c1590a9e00ec4ca85730b0e1c64494845107ea0e540f2445187ca262a0f2c97b03ca274c6fd89bc83cb07942d883e51372279c4e285d50a1227644ac8a5d10ea220443b874f0ea2235c4128a110ed210ac22885209253153c494892d126e24bc49583f502c525ee0f2897b12fe26044be85b10baa14242f78a5d10ea220443b874f0ea2218446b882514222f8c3b4842b0a4211a4228c32708a231f24cac159135638bc4fb48f1806a00dc1b94757807626220acc1590e4615fc4ba415982b204e40ac89ea83df1d5c290415982b2161c2b9818b0a9e00ec09689bf132e23c44cc899b132a14242ea89d7134a1d1c2d7847b03de21dc50889fe93af1c640ac49bf8b0e15cc2a78d950e321c744b6896b131b0fd44b2816312ed056601d815912ab253445cc9a3072a26220acc9a300760d3c0ac854f007625d4073898906ce22e453185d50e4227dc6dc83dd07c6238c470899112ae201c434824310e603f44fd48b981ce0d9c2c4872113ee0f741f1899112ae090c0ae889d10df045456147db8fb611b23dbc74718ca337a1e2c455142238245858521045a08cc28687910f6e03621b0c6430c7a088465541598e7a05620b1c5d50b5e11ec6dc416190b61c2c5a0415982b2268a0afc6b1049619020acc03b078a05640b1816102be21bc4ab872106c227dc26283dd132221ce561815d113921be1f18ab48db3116c31444c580ee06ac0d1802f0b3a1312226ca1911ae34121a7c3f513110cee41a848680d309c43638b7a80770cec38e89a3067626341d68069069e00ec02e8723089a38ec1348aa506da383c048444d931a0d3c02e833b075a01a422680dd022621ca226c069131a0d3c0318475162e27ac031805d00ae00ec1d68daf13ca27bc525889d04c212121a7c33b00d21c8c1a789e913d50d3e2268069131a0eb419d86d9007e21bc23b834f13d6279445c89ee92a715444ed48b993b60eb41ce89f2869f0eb4337834f097e0904158486f875a046c7168b17151638e2384c64d138511364f58069131a0eb423a8b17007e0cec22689e513de1c244de839d13811c2637689f2889b0eb436c844d069e37b415846d981ba044c0b4434f875a2b941a7811714fe35ca226c9ef0c9227942ea89c3075a113438480cb01ba21bc07e811712662b9436c486f875a331c545824b17a622e2384c3ad1ae205a457280fd022624cc36cc24b054e08a45de8e22889b03a41208d7102d22b9407e89dd054d0cee4af8069131a25d4226833b12dd1b363368a96889b0eb401f844d1a210cee4ba898d00d225c438d896b0d9a010c02b805d00c611d44b28b170aba0cec70d46cd931a0eb44ba803f00d21b3423b86d9155e19c459d8a93097e127c01686f513391b664b5896d0aa20eb44b889650db2386c5de866d14a208a408b8e248d9b0eb408d8b1702d634cc23a8a7f0a8e021c05780b109b60ac45a884a9005a119219dc069131a2e2c1d68975007e21bc07e8113022e02443b78cbb07de0cec549864913ae27844e989bf13c611542748c2f173a122a19dc76f19760fbc3a98265169619b419d86cd0e122fe44a9823711711c264f089d3137e21fc4f382370e121a744aa486f875a2a2c437887394fe059a437c0db1bea21bc43949d78baa30245fc88e113ae21a46734d138cda344a673c76b19cd29461d68a5108ee05a454580e51bea21cc2258b3b10dd113613483ad02362c5c5198de7151635d42264b8b875a38b406d8b8a9a272b941574ce78a7211a44de4cd781d622725c5c3ad023638b458b8a8b01ca1132528c11301b605a2525c9c313b638a44c846d98db225c24c6ce1f0e3a))) (q (q (ReplayFast.packedGroup 6 0x38ba3ddc55f0b5e1eea4cac24f1246157c0f5890713ee1d1c2d783e507ba255c4c88935047a265443a888110ee235c4128a210eca10ac3ac86b1062e1a245118afd0dfa1be45158d6e932b255c4da85af0e8e29742e984d304f617cc26f83eb125227cc1a1897b02a2236c51087590d121bf41748701058a0afc33186ce92f71d1c40d881d11ae28845d849298e8e29742e9897b0d2624a44c9caad0eb1047e01d88b9023e248c127899312991eee62185f3096a1a6c347809910861eec0a349939c06241c4fb895707ea26241f78991126a24244da89cd03d60fdc1fc8421051a256671a87cd8b5e1d1c2af87a90f9a12d443a8877142228844db875902e61a6c347859914ad12d63cc88510b5e1d1c62185f307d6295c279868f089b115405cc0b90eb10fae34d84b516bd0a362d787470d2619643ac8a4f11a61d8443e8d4e823f00ec45c87831246047c127c3e313ed047e4a68e03132607ac483855f023e206c40e881f1046235c5088a210fce21f42268c43136a27dc4f987470b5e1d943ac89b70be61ac433e868909be12e437e86f70946212418b86491146316417f82910d82093c3cb411f926a264c5248325063638c40f589070abe25d414683690792047c46d88e1144221f461e8c43132a26d44fb85af12b20fac3ac411f9c6227dc6dc895713ca05744d48367048622740bd8ac3199e047c683486f87ba2642146ca4906360c940f589070abe0a3446d88e1144221f461e8c43132a26d44fb85af0eb221bc1f5c5f30972348a146c3cb14920c6c1928907089a26543b385d70f5a204c1f589b503d6241c524831b064a11343b385d70f5a1ef43d4876515720a344cb85af0ece175c2e9844d0abe32246c08cd108b221dc3a785f2851b16bc2eb831b064a07ac2af80cf17be043c14689978cfa1a6c59c428d8eb2235446787a1110e051c1468c48932b1d1c4fb4993929a26360f589070abe0c9c4da89f714921d1c2d7881b103a29744bd88d71442174c632892882a321bc0a84981861a0b3a4bfc5cd180205124beca150855244e2268c5b12861c3c489497b865613bc529842a88ff157c2f98c431036207440f88d714221f1423f495983d6175c437810514ba21d43878a0a88ff157c620844d029214a459984b7088611fa4a2c251051e04c41b949439986316a3d3cb3914ae33ec2f7850b0f5621da23fc47f12521d3a315c65b1c1112d625a84b90c551d3e279884d109620a43d3874f18d51b864b9827b1b760e6c0f5855f12ce25844758a49122a206c40e882312ca235c508887d188617cc2f784df09ca13bc2ea86e1125225b44b88c910e1a15bc2388b7d0a4124ee01d89228c671e6459c885118a50bf617e863292531d944948766926f2b341a48a2a8d7b1af44214931808a05223fbc66702791b8632986e0865f1fdc19745ad8b5a13942f949298bae337a3d7ccfb14ae337c30887ae8eaf3144291415182a21d923a8c14919f210aa38bc7510ba61d9a2bbc5cd105611b201dc03b027304e44f543b981ae149a0afc15f0ec908fe3078716807700ec3918dbf00750796498892e807700ec0b1cd9313b505665e88764807724a401d8b58817318ac467403b925222e401d857702c615442ae88ff07ca02e40ac83c1078a24ec1dc88ed12ca2abc03186710f0a1b3411f8237126e2a220b1c92911fe0f9405c892911fe16bc3a3803b0aee1d5c1fa83c103ca05642ea850902c636e452e88db03aa1c745088965166e018c69441e5817224a41e2803b117215dc1e089430772079455780630ce21e141a186cd155608fc49b889483cb00ec05c88b9125215dc1e2894311fe079468a43b981ce08f41dc41e5878223fc38e81e502ba259444a805701ca08fc26286cd03aa0c744b98aa912e1250e47f83e3127f1c744a8493b8e3a1b4a49bc0db1ba918ae44388590c5614822bbc5870ae6153c6ca83f511fe05640b18576925322e405c89291c06268a494c929134524b611e8366925324a4495ca6d12ea08f41b380e7126924a64fb83e312ad22e638c89aa90df175c7034151885617cc17b815083db07b4215809f0be5113626a84d30ed102e605c813911710e561ca83f5089a21ba45cc0b913d51bd61ed81cf17cd04361ea86f507b502e605c871b02191efe4c986c1108222942738798821b370c05cc10d16b202e23dcc0fd0a8d0436086835501711d7666f8cfb0ec9043605c810d07ca23fa37ac1cb030d1b8635a83270baa175c21586e1103613a427784e5111e235c129870b19c115160748c30889b1d7437a870f15ed043608680b9078b1c74493410d8172364c3dc80b9089a175408681598e3a25b2086c1590a8a23fc38e85cf025a23ac4b08971021a2e7c4b2410d8b5e1d1c1ca83f50aba0f143ff88770a7a04343ac88cf10b2221c652410d8baa175c2e984d30d1e1a6c59c884904a21efc1ba837306b604322a2c5d70b9e0e541fa812d11fe1d1c2d7871d11d6258445c84790c9e15143ff88031442211c3ac8bdd0d1e1a6c35748b98c5e173c0e846f58d6a194c5f2875d148e326a226c8b90f720fd405c815912521bd422688ff0b5e2d7446d88e1142221a443e871d12e225cc4b6865f0aa2142449585ed0a422f8c26f8b92889b0e541fa862f089a11dc42a88750e3a25dc4b9896d0b5e1544284892b0bda148433584df16f9) (ReplayFast.packedGroup 6 0x2594026853d09c2047c6db831b04fa1ff4119822d16050c963aa87470da633641f289270abe07ac4b3896111da23ac2d78229064907b611682330abe07ac2d7814705ee1f14067881f10f21e340f68e0a80a7107401d82f302a224342d7808304520fb41f783f512ba256c1c4838b0496123449c876f108a09a44b88b4f12e619b402980c707ad014e4768bc302422b940488053112912361fa895b07da0e2c07e838904960fe41fb896712c223ac3a3842107d7157c2d7822d05ee2f7c3d48d8d00921f0c3e38a210f3a1d64310829685ef157c2d783ea82a3054448642f38b5e1d1c3aa8083083a00ec28984b907260bdc0f5855f0e3a1e0c483867d07c629742e785d50d2e25341d089b51312255c4f2832f13e60bcc1a186bd03da2b6c43a888110ee235c3d08a210eca051c3ac86b101fa1a246b186fd0a9a151c2468474865f16bc3a3892918ca232c2d642f38e8e29742ea89e512ae175c26985cf0eaa10743c1803b13e60d0c35e842b065e0bcc07e854d0a8e164c337848d051d1af64118ad912f51a5e2d7874703d6157c52e85d709a60e4c1ee83e307ca1c744838755083a09ec4c683c913221d1c11489b51212255c49a89f3064b2b34119822d126e024c344875911aa233c4128859064a382a346c9a9126919f625c871d0cfa0fd44c483a1129919f620e803b010612e417b871d07c60f9421083ef04f60f244c883ed04520f5c1f6890912ae24d45db817f051a240c4f986a5126d12f638e89228973020c114871d07ca0f8c1ee8367096b2644259c957132a24d21f5cb130f8628446c086230a510c964db878c85ef1c7420e893a8107107404142f385e60bdc6a2428f8e8e1bfc38086b10d12264c3b24285946e2b5a0fac1eb0abe21d44408a1911ae20943d08a4902e607d208fc55f1036207c08f87c502e507d6192831b122505ce06a8930823f235c50c8c5b12261c3c1ad83590eca1e3435e4083823e22e438e803b121a020c0a8c285073625cc0018938810725dc2d7803b121a07ac4b3896111d623b404183ed07ea0fbc1fc83f712b632ec0a883af07160e243b780fd049609a44b88b4f12e612cc44087a11626034c3698959124d05464bb890d127205441f783f512b60fdc1fc83ed12ee16bc3a381eb0abe259c4b088eb10ea220443b88610f421fb45088a21136e1d641f2842107d625b40fa828f1b1a319434687ad0f4e1f3c0b943eb8abe0faa0a8c15112e636ec14644b38da207ac2af896712c223ac4768d4f0baa25b45e18999012105461fa895b07de32ec1fb83f903d6157c0a843eb8baa14245ca8535026203f45a3428f92b607ac2af896712c223ac29781f51b1a1f320fac0fd021e0e443de824b0f5a012414741518da2259c4b088eb11da25dc36983e5124e38d425a408392ee16bc3a3803b121a07ac2af896712c223ac52e83e30ba6175c4a881f5010609ec23f85f309be0fac49489730cda0d0c380897b0d12264c0a8447f92ee1d1c4b3896111d621d4440887711ae209451087651b6e1d6435883170d121a5c4b9866d0df10bfe4bb890d0abe16bc0f5896111d60bfc4b985ad12510bfe1d7895b12ee24342af85af07ca249c1f1866d0e7a025a041c977121a37fc2d789390dc211fc17f808312b50bfe17f847f921a25dc2d786e10da21d1c1ee855f03d629742eb83e512ce258447588751102235c41287651b6e0bdc19287cc85ff24344bb85af0dc21d1c2af81eb14ba0f8c4a883e5124e175c47685f309be265c4bd8acb066d07d64bb8747007624342af85af03d629742ea896d07ca249c6ff83e312a2259c4b088eb11da1e140fa866d049e256c39a809792a20d0c13d86d102ba25dc3a3890d03d629742ea896d0bae259c4b088eb05fe21d4440887711ae20943d08a210eca36dc3ac82f70d120cbc04b8149028e032c07e8ac3115e225217fc34304f61b443a38a5d0bae174c2e785f309be266c6db81ed02a20cbc47182f3100e1ee41b9424f8cda09ec368874703d629742eb83af0ede093c43a888111ae20943b28db705ee0cbc04984b30121093e3b7834304f61d1c0f58a5d0ba617cc26f899b02a2238c46d899f144209a43ac86890df61b3c1628d51159907d64bb8747121a157c2d781eb14ba175c2e9896712c223ac49c82ff010621d444088771432235c4128a1114421d946db8759064a0c6c33e891314ae035425e40838da225dc3a3890d0abe16bc0f58a5d0bae174c4b3896111d617cc127881b103a207c50c888f11ae221451087e70eca1d6433e84b90946228c0fa8c7d0d82020c4a2847e849f24342af81eb12ee16bc368874714ba175c12742ff92721b444bb8747121a157c2d781eb14ba0f742eb83e512ce258447589a512721b444bb8747121a157c2d781eb14ba17542eb85d312ce258447585f31372206c40e881f11ae284451087c50fce1d944db875909721eec04182ff0cb61d3a4dcc90d0abe07ac4bb85af12721b4412749a5910220946db832506361f324cdc7471036207446b8a210eca1d643588a9a932f24344bb81eb0b5e1b442af824f92ce25844758db703da0c6c25a411f917225d408f824f072624ec1cd89f710de27dc4ab894d047a0d9c717899582ba26a208fc03b11721e0c4ba811f132a093c4cb4999812612d24cbc3f507da27dc4ab8989047a0e841b388451352)) (q (ReplayFast.packedGroup 6 0x1e84443824b18920e4412e80fd0fba1f7c5ef80850092050209bc65911aa233c46887ed10b2221c4298c59052e3124371804908ca1ea42db845917be1e2c2868526806700cc09f8137096e119200cc7470032250419382e38cb2107a00cc355011e014c2f480191b220f8c1ee83e519761a4c1e282050e3a25440ae847f03e2168c32c803083e305740d581a500ee05ec44a405182f60c940d240318e8e1d641938c1d0d72232446a88d111ae20943f6885308561b8c61b809d03e200cc01b8296803302cc02983ed07ea006401888e511de16141d8838b0712045c089827104de20640488a3100a205b407283e511d100661fa80b3011e0f8c6ca83ed064e1d1c6c883b1007e0e2c1c48117049609c40488093181e1e8c34982e30cb200642db85ab009d0b8e38e8960809f0fdc1fc87a90fde0fbc1938d2719be1a2c30888a7115219fc4428cfc80331a4c3ac88d5119e23443f68859110e214c00c82970dc6013c2408ca4816702cc171894f13ea27c41ca83a51315109e026829685c70d54500871d12e202cc38e82e307620c9c570890d0e8e0c9c04786b50846109a232c049009a2c8a213c6530cba1a4c30786dd114e22cc454888f0f42221451084d7050318943ac82810a36147c0a4441f986a293461f43258b7a170c3fc42f7872a262a059c35501661c744b982e392e20e544ad42838b8606aa059c71d12721c744bb871d12e21c7471f8972811f023c4ba87210165093e3378ae51b160242059c0b3011e27dc1cd894d12ea0e4c1f18957047a0d9c04783e312ea0f741f284b482330d9c49a841d1352350c1f184b2811f23fc20e871d016604b41cd8939000625cc047896518e60e4c08c866704d218fc1c486b107da1a4c32b842682331074059871d12e204b41cd8939000625cc1278c72816702cc17b811912ea2ad4192841d12a90466029841f01660a0c17b83930a261614687871905c6199c38e897312ee1a4c3a3811912ca018c476848d055e18fc18b86b115a61b2c3b28a310956237c0b688531a421b7c23284df16a112362c2871d11da099c1318a31091a05b208cc0530726161438c86670e3a25dc68789730d2611e432b88ed084e1ac431e863f08e6099c1318a31091a0462213c747084e3072171c0b3083a1c7417142f7883a12f44ea428385ee134c1418975156a0c961c983e312ae08f4192428389a60bdc0298ced0e3a25cc4b8841f0e3a0a0c6ce44d385ee107c48f89230006248438c828312490bde059841d05c61c744aa42e39bb624e2145c05d02d902ce14582f703ea0b8c289841d00a60e4c4ba803f04d216146768d651a5e12443338473040a018c5bd816d1a360abc6e58d21090a02cc6aa42e385ee0b8c4ba435d911e18c2171c2f70e3225dc17b897105ee014c0fa828b19da107c141897285170bdc0fa841f051624e41718053072625d42c28d0f0c5e1c644bb8747007e25944b98dbb192219643498c1d0d622dec63a8271091a0d72171c053072625d42c28d0f0e3225dc1f1895105c625b408d84b99b1238b4246c47f1b050b8e2a987470a120f9449389731292168c66c82e308fe2d6c6fb447f81b63402145c2f712e20bdc4ba80530e3225dc20f828b12ea0e4c4b28283144a25ca145c2f703ea11e423a897500a6161458b8939072619544b684550aa611a45de828b04fe2f021f5c243047622721aec5831462059c0b681171b590cbe38e89ee864b0d9c0738e2e85ef0bdc01d431b8cde29ba17fc1f507ca0f8c495895685ef07d438e8e1885e7193c4a642838c961a4c3a384271a75093e1c984271a3907d66c8892283df07bc58c41ed89622ed20acc55308d2173466e863682a308c434a84c2823f37b44a6410f82260e2a07fc1e70f5102f650c88d702b22222029c1390003014c4ba800111fd025e06780ff12f9020e0a8897480a7000401dc71d15690006179897505e610742d7803b121a157c0008053072633641f2892707c61d540418939075e256c05e87430f0a1d0404b40bd85e6107404189390b5e1d1c01d890d03d6157c0008a5d0ba6175c029839319b21d5423f82fe81070bcc20e803b121a014c1c9800112ce258447585af010609ec37083c30da20da42d7874703d6157c52e85d70baa08cc11680bd0f2e1e443c688510f7a043c0f68049009a382c40e8823144221f43ac85f30d3613ca000c2f312ea0bcc20e83f512b6014c1c9803b121a020c1d7893907ea0fbc2af81eb12ce258447585af0e8e08cc11680bd0f220d740008c9f0a12175430d85ef10fa1fea000c22d04661d1c05e878d181e1e443de83f907ea157c0008881021e1e846c640bd8abe16bc067850d136e0bdc42a8859017a233c45a861b0eb100066a787610b5e157c0f585f3188608b411983f507ee0fe421087470f2e1e44000878d10621ef43ef8c0f021e363429e84e707d61f042358c7904ba0a0c679405385e625d420e803b05e624342af81eb12ce258447688eb0b5e1d1c3aa815100a60f941f18a5d124e336436985d50bae174c4b6811f12720cbc4b9866d0686093c4ad80970e6a11fc67f828e823f0bcc20e85af0e8e00ec48681eb0abe014c52e85d512da175c2e7815119b2020c370832512b6047c2b78547148a1bd41eb411f8b5e107401d82f3121a157c0f5815112c223ac0fa85f30e8e29742e989670106) (ReplayFast.packedGroup 6 0x1f641ac835b008e259427d849706361c0435285f6808f1554326813b008e0e020f8c54f0e7a16042b5896512da193409d83810452010c366404192b60fd4317808f00a6107423a85430a9201042f08a451a2e32ea023c047046907be00c8053075e1c745128ab112ca153c2b5845512da14240dd8855110607ba0ddc46910c22d541ae413d8032014c6768d90826f19b43bb83af144a04f207bc71d12e61c744bb86930e8e04dc07b812d0e3a006404780530a262584475896712e2199c0f8895b07ea06ec47188db11c2201c5088885144221a463287590b5607e412d896d04ba259409284dd0e8909762b084550cae35e431280cf01aa31e212dc5090aaa04241b98b1d0a6d07e638e84530ad6190c463896c83e3199c38e88ed083a0ebc248826914760e241b6863f08a60c4c3a286cb082e0244436868507c6254456a834105d504de07b871d12ee00640fc83af03e103de38e89770e3a03dc00c8053121a25c42c283c107ca1b4c4938d15040a2da409b40f792ee006402981f91a2a0ebc07b4219810a1ebc3f882b506b208641ba41e78c4a31ec3098dd110521f7412d40698d66337c41481050fba01a41bb41bb92b60fd400c81f912e2199c1f2892712ce23ac4b083e30d261d1c047876516ba1ac435986b90b9e079c63287590b4616ac414882b01fe097419586d50dae1edc5d981bb12da11bc1718bd512c90b8e2b084551a72120c3898a0b106509761fa89710032023c029842b10362084430885305c6195c4b2846d04b90b8e33388ed0dc60d5426f8605140e099c31f40ff83b203fa0f3c5cf0d721ac44ad83f5003225c433388eb12c209ec0478053119223544678825106e216444381e708560cac36a86d706aa0f0c4b282e30a96176c4b643c38ac2115458a848b0c4a35e40238613019e08d21aac4530c79079e467888710b223244ad83f512e2259c4758961011e014c0ec81e705c61ea42b084550cae18946bc861317bd0b8e43088eb12b62594268825d8b02152c6e9896c83f31a4c3a3801900a61ad4325860f12b60fd45f288db11be221442388531632189459286db12ca113c23384df0ce2160424b41f18d261d1c00c808f0c5e192c30781f115c236c421488e311b6237c41287a1110a288442389190c4a1d645ec82290a3e146c125875083e30fd42108d1d12b507062a98b0c81ef18bc1f286d3121a249c2c280f7040a04de23f816d03e2015c192889480331c6400c88fe80d707545f5401980320d52034c37306b2096a020c5430a92173c07e8b5d147a2b3a00cc05300321ddc20e8137025a010432f871d11da01ac512858109f60f0c03483e519b21b4c4938acd140e0d2465185bd166101ae00c813700821c7432f812d00a61ddc289841d07ca336436989270382114c0358b448383057432f8cad0cbe1ddc035c1c111da2afc5668a070a020d2403980b5051e01ac00f85a303e10706476877707da0fbc65d8bb71ab626cc35284f90b8601ec38084cd066e118c0bc81f9005606920afc86b146a201c46e815f06e5010609b812d00a600643bb841d038219ac2c08c93008211dc5a2871d07c625441f28cd9124e2b3417184fb0cd61ddc1a4820904ba0a3a171c77707da0fbc65d8d5b05c5070623a813700a6023c0e0871d12e22584475896712ca256c32783f107ea22f4471896d16ba15ac5e241c188ea04dc02980190eee0f9438e897111da2594493864f07c61584026895119b205741c0896d0ad62bac0e0438188aa14242348487106a284444281ee83830b8c1c08e17082610540908a0701220cdc56a88950a0207021d2c7c302890e0657582e3070215220e0c0b5003e07041cac3d103450b8e4768bb7136613e42e1807b0c0618342f08a07057e0f4a12ec5a3194504de00c80530e3a24341f1895111da0f9466c892702ba081423f81f10b7a170c19289b3112a0b1403b81c1034605e419b40b38e3a24342c283b11a1d006647f8a0106aa1d1c19382e3003202cc3178395026e0c9c3a3808f0e3a258447586930cb20974019cc1d08561ae40ec81e700661edc2d5875884bb1964047881b103a2864442841f012e23c44774097864e196441088530dc620744428c4906f6207c3f38747183a1ae401987590b563194359808f00a617a404b88491052210c3f0884d078a315c27840338cb20c9c04780530bd2235446788d1104a1fb442c888710a610ac62486e303b2079c0198297006e02143ef825d074a107e22184490c490f1632c881b103a2864442837b18921e34080835b06ed0e9646488d5143220943f6842b18b207640f389430f5104de0598019072a1a4c1b483dd19761d1c1f283270c5e023c02985e90e3a258447586d3124e196460e86b30d7204dc63287590b560f141d28233012d0f164b08789109623ac47683271c6a295c27881d90dc6335421541378cb20c9c46a88cf104a221c2158c4903b2079c0428afb026d025e3a383270cb2307435c86b3011e15840268455074a0fcc11684e309da0f143ac85ab1086295c3c681d9012d0f1646488d5119e235c412883716ba10ac2438bb303b223ca1d2cd3519b50e5600c80b307ea365434983ef1976108c1f183f907ee0fd41f6874707ca0c9c317808f00a617a432c871d12c223b447586d3124e0e4609f8c650eb216ac71a804e827f196446a88cf026e))))) (q (q (q (ReplayFast.packedGroup 6 0x1441f580f703f2057a0ecc05107d504fe34d8624807f00644ba8ab50032248c70c8974805f00fc6e2802e827724240bd8ccf07b60c2c1628a070832069c02881d300f635f44814069873624e2027c3a1071500fe390802e806715542e68147009a01240f3402f80d21b4420e80330e061c1c393872b005e25dc4ba895b12e2378402789390cce0ebc01f8d1a82331a4c2b089490b6e097201fc3af04d2124433388ed0da21dbc1c6803f15a22adc321831d08e2150450389650c0a15842d18948809f00bc6ff802f0da200cc4bb83e5124e013c1f1895102ba3784393897111da1cac4ad89750a261a4c08c8c9112ca15bc2388c9d112a2b3402a849f0ace127427e80b10056131208cc65900d20e6c19387290e4e1c142b0804d0231013e1fb83f90da200cc3af83ed00d20e6c193802f11d6259c4b0872b12b625dc39387050e061a4c146865907c61b7421188b3115204fc3d0888518ca1d6431285ab0a3e146c623804e8233115431283f3111a222c44384ed104a20ec455842b090e1b740ec86b911e500be36880330e56357436880330e4e1c1c38180690e3a27dc61089ef005e253413483a1146637b443783a104d200fc1568669138615844a485b9023100be38e89f710de1c74368803300d21c0c4fb83e5126a0e6c19389b51212241c61087070e0a04ec1f18957096605745118659167a22741f58077157e2b34049835d13860154017844f0c4a22344438825119e22ac21587590dba07642d587b686bb0f9449a89090ac224544a489eb0b46281c0d5413b80d20e6c19386d1006627dc3938a23051a04ea034c0691b8a1c84034c1f500d21cac394872706d625d41ae898886d707d4034872b0e4e1c744bb895b12e237841d8811b0ae612e21aec71d13ee30844f78e370ada298c4f58bc9138506be0d78c370e1e0dda07bcdb501ed06de46b8a190d72094426741b591ae28640db81b515ae0dda034c6d100d10b6e25482da8637154c18d4151864605421aac55d1c11096e397825a846b154411a42018cd208021a7cc610c650b6e04382da868315646a443338e621f62195c4d50f7d0c7e2ab847a863719341c043158e4e34620a8c64f02a10c263838b2e85ff154c45642f7874e377a171cbbb18190ad620189b082b31cb40ac428f889231e2141c72d126500860e78020850315cc31c403f807e121212dc64f0e3d08d63948be284331cc4228400d801a0cca100c571102d07c63938968821f0e8c08741e78072134209ec72d06d504963bc8d6881ff0834674409981ce11fa047c3b5127901ae184891a807b00f4091809080d300644d58033803227dc018c01913e621bc09e83e30032255c4ba803307ca24d4018823d121204b420e878100a60f2c25980410742288c0af81f900d2192432589ef00d6281c13383130c7d01ae0d281ab148a01dc4394069803225d41d08989025a1d1c289806b0eb201a42a785610aaa146c4e189e5011e27bc3348124811f2f943078d4080d31d1c3ac85ab18ca00644c489cd120e26d404783e304f6107404c832b063e10a40f8806911c6236c3d08807110a086407f81e680d327bc3a387590b5631944c489cd120e26d413d8b5d0eca1d742ed8069035a27943ff841914222214133825d14e6270a0f8c5ab0e8e2f9430788e311b61e8440388850432189407fc1050a3e050a04cc5ab0032273448389b50e8e023c69d8c1d0d661ae441480ff0856206c40e881f1042286444287c510a6079c03486e30a3e02640a4406b8032241c4da808f07c61d1c13d80531192235446788d11432218446b8825106e2164443885316ba2f943b285cf13de1ac403586d7078607c2035c42b00d61b8a0fcc15d121216f42e1832512062274162807707b60b9c0e58c2c82bf05744848d5b07aa333c15f82c5113a281c0af890283e3270c3348bd504b6279209ec13d006107be15f831482bf01dc141413d87ea0fbc00c8975132226241d0809787ca0f8c020c957096624b2019c03100320bfa018c01913ee00644f98019129a00c402083270e8e006404780530bd226d448389cd1446196409d8097006504ee32c874707ca24d44e68907136a242419383ed07de0fd41fb83f9132226241f184230722255a018c019129a006404780530bd227344ba8a23124619641f183dd07ca255c4c88935132a0804102815d13120fd401885a31aae03de0d580771139010602080f7003227da07bc01901ee27ca09bc5b70d361d6207bc62f13da00644a686930c1e1ad43a3808f064e2b8436e84c30846229c45988a9111e1e844428a2105022f62020c0f70082253c17b89f4808300644f98041069e2b8207bc01913ee00644f98019124625d41d18d1d00830c9c4a640198e3223fc07b813d0032014c3bb8041008e1c74476895b12e20f944938b35140e04dc2b58d150da633d40af860b0c0e13e409d415f91da281c2f085df012226cc28085c30c1904ee2de89b2826f014c476808f07ea0f944938019166a281c3a3866d0eee25b409b847309f6328c36985a306860a3a09bc1090c7a057c35889af04b5011e38e813712e1010607b81ef0c5e04f43a380190cda014c6768777011e1c744ad83f507ca249c1f18d150da60d0c0f88047008213ec38086ff0d4a1a7c36789b30626356a023c34311d62584307862f04f6144c4b684770a12) (q (ReplayFast.packedGroup 6 0x1a2211c6930cae1892081c5350a66040c3ed429983d201242f9809f0531108609b8455012d10662cf87e8882f04542a44415888210e41068a84882736146c343f98cd62a8216fc13d14360b7a0a5c14b01863332009c45f08ba004a1fbc64512ed041e1ff810687eb1d4c63843f38b721d6446980d30f3e14a21f8c60f08aa196c4e78af087df035422b435d8a120d7460187c287c7195421343d3839a0f5a1e4c0ab011213fc2f543c590f20062071c5af0e561d1c2ea85090046042465e88bb080a100c0f4886b10c61ea44038a11191a035407143c3901e0fa21e0c7cb0eb10ebe3a4868f0eb10e5e27f86fe872b175429c439188162f6a1c1c69d08990e065428d5886ff0b1445f82ea86d7132415f8da686bb034c55942cb85960f52124c4a909621ab2088c005001e044412480dd02c90d2644788d7122e2c1c5f242f58ec61da417a8cfa86870e7c1c441b9836206e21a0c2cf00e60242193c24f0d5106a60d480a303490c965178090850b1d643858a9c83a3164c0e8403b807623fc4ba42838a8e30542a6425f942209660698b8884af132c481421b8b9e3282104c061093507e657b8ccb17c107ae307833283b3142c29141c983621a82071cbdf1986038c3d9415f8c9e38cc1188ba51119013e090804e8277167c52d40f1872e07244c440e38e0a086c1bc40d984be089a04bc051051e18a46a38624807f0edc337803e810725c4238896c80a71ed406c40518b5631b201fc063153100c61ba837704b2095c58140198ab22902000c01913560002017cba71205000600c89750e4600644ed89f70062014c4378001003200bc4f9872713de198461084710e5626244ba890907c60f944ab84b3126a2cf41f583670c8624dc1bf86a5050500c600c89750032276c00c89f700a200fc1f1803110dd00fe0288019007e0f9449a812d083a0f241f183dd12ae26444ca832480a3006401789f300020f941f1886f12ae24d427d890915aa12cc0ae8acd04120d2405a805100aa2272011c1090ab2175404b40198e3223f407180830e3a1c6c000856f007e25ac017801912e61c9c395866b11da25bc4b8895b03d616bc2af8cd907ca1b4c2388c9d124e057444a8023093a015456640e38e3a1c6c07840838e361c74000803f025a25ac017801912e61c9c3958de1144a25c44ad83af14850006041800112e9025e4c38b2d050a32ca000c7210001020e38c8000808f00ac1b340358d060f6a000c047027600d402389f710de025c023813b000200d64c4872b00a60ab2000c04713ee21bc02389f7027627ac4a683e312ae270c32d8909006a0f9449a89750e4612cc4ed8b3d005e00042d7845507d627cc3828da910b624dc5098c66806b011c01f89f7027627ac1f189571386158c0f589cd136a04b44f28c210b22175401a83e500a6020c4f7893513b627cc67a80e30506240c20a85bf0bca1682071c15d0b8a01ec23080e28277011c718804703b20c9c4ba89f707c637f4018c957047a262439589f7083a00c41f28343126a12cc0ae815f027607e444e897900ee2f1a193c1d9012f011c04b897485072edc6ad890281c7227407184a0812f0e84023809713ed07660238975008e27dc01f81d907c6255c096841d07920c9a0ecc04712ea011c4fb81d91bfa0f8c4ab8909005e0f9414189f3126a12cc20a8413167a0cdc503809107d601cc1ca88cc83b3011c01f89f7025a10740ec83c907c625d44ab832787ca24d4259832586ce0fac09dc32502750ab66e189da85070f8c1f28957126a12cc0af41d9808e25d40238dfd184227dc484803112ea0f941f189350966255c0af841508260cdc0488a0700e607645e381a2817b1cac05e41c9883a31ca078c96b1bc20062034c0f1035500d62ea803500d1011e38d8046820f235c50c875316de2b3a041c65b0d260c9c27488b080d301342ac85d503d61ca41cd87470c9e11a45f886bb0d7e01a427084eb0106349c52b81070681020e2e885a70f3501a62f8887b091100d601a80370505011e01f812d008e01a438e896b12ee25944b7802f0032158422a85af03d6020c4b987070e4e1cac290866d12e2256c42f8269075e267a034c047007e0d7438287070e3a01a44b588eb12c2259c4bb8965127225bc026856108aa196c2d781eb1b52272442f885b10b213843d08a1310f207240b98bef0c4a310c0678d46808f0ab41b58d9300321c9c395871d008e256a1b5c71d12d600bc4b942ad807e0ab41b5835d0e061c1438387270e561c7447f896b11d625844b38965127237844b8895b08aa08cc116804d0ac2196c2b5865f1a1e0e0c2338487106a28444428a210a4a14843128137019e16ac3478a0e86d700fc156835d0e4e1cac38e896b12ca24e46f0897112b601342b0856b0cbe343c1c1846708aa196c4858bee86bb00646c942ad9b2600bc50040eb81be335a016c02d089500fe01f82ad12e900fe38d803e802b03ac00a403f855a00fc4b5431d8b8a16fc3fc42ad807e0a366c98dfc84bb1c744f940b38e3a276a04cc039006e18d201fc03f0e5602644ba89231c0a262204cc03f0e561c9c383802f0e3a24344b9895b1bc225c41d8811b0ae602cc6c48b1712de11c4716854712ca032c04c85cf0aba1364493403f803225d455a886f003200fc4ba80191246014c1f2893501ce08141f1895702ba) (ReplayFast.packedGroup 6 0x198421b84110c7201cc17382c30d5212a42638189034d1c7e1d0823904c221141b686390cc60184153470f88e215a424b46558caa2732009c4fb0aea177c23884f10026125a36ac4fb0e01195638e896685eb024431984d10dfd0a1662f82f483771cb40dd40318e5e00c2071c0f501c506c63498284835f06c40d7445f8caa117a0dbc72b036d008e3988022836b1cac0da414f8776053a232c3bb08c91a5e1d48696872b1ca41ca460b838a1b52145c3bb0515105e2b8841687eb1cac1fa44438e56110a229c3a908a507461d381d086d71de41b545e98bd21dfa2c4c5e90b11164e2f485928b1b17a42c642158bd208522e3c5e90b8d162e2f4858a8a0b17a428245038bd2140a26dc5e909b517262f485c88273182c09c46058c0a04e2304c6090271181e30381388c07180c09c460d8c1a04e2107c20f0271084e109813883fb07f409c41ff83fe04e22efc5df027116f62de81388b7716ec09c45fd8bfa04e2108c211027115b62b681388ad315a409c45ff8bfe04e22fcc5f902711406280813889fb13f409c44fb89f604e22f0c5e1027117d62fa813889f313e409c45c38b8604e22e0c5c10271081610281388e071df409c45fb8bf604e22bcc579027116162c281388df71dec09c456b8ad604e2105c20b02711bd63ba81388aeb15d409c468588e2120a25ac4b50ade1a122c0c581027102f61ff80bc8dc30ed42a2442182e62c1406784208d0b11c4271c4e3001e186a0a7c66504ca053c53e44658d0a119236fc85b0e16284c211452788aa149c38884228daf0cfc50f46d583860e2a369c88f122d18c62388d0c863b05ec18e41a9835218c40d246cf8472098c2618d6c8d9b001c0078b490e4603ca145c20d05151b1e1818c448d870e8c07f863907151b0613483a716c2171631c85c4847f045c20942198a1208fc10c46bd87321b62355c5b9128e0962353c231134d1a5e34b81fb83f618ca20bc471082d15962b284d28d4301740b546998c5e0f5a34bc2d70872103c33246858b8a017431c42d7875210ec22083510c710b5616b82d50db90e3e1dd8433071e198a33fc4ed11e519f608b80908aaf235c2b78dcd096a155a33bc267012119d6204891d015f10ec18181c3015e0242339c82f166e2022334c5550b990b1e228841503f6190206cc2c701b1043600782c102ba0432230c2d10d55074623081d088a71184229415388c2054a228c46108a11136230844c864b118419243c588c20f121fcc46107f1064e23081928277118409d437f88c20dfa1c0c4610701004e2308012805b1184016441588c210521a0c4610681093e230824e8ccf118468945e588c21792332c4611bb90bde23082f68b2f11842cb466388c22de2330c461183d197e23089f88cbb11844e5465388c2277a264c4610991138623084e08c8f1184572464588c2301a321c461179919062308b28895b1184256463f88c22a22257c461095d129e23084a68c7b1184462463988c22dfa31bc461150118d62308aa4866f118419b463388c220fa318c461153d18be2308a8481231184048452d860609ca16dc4610982131c03b8179032a2ca429682ef14120afc16d80908c53175c61b85ee8c4315942a142098cde13fc104461b8d4e15221e0c5cf0ed905862d7865708aa1a4c0b0870d0e220f0209dc62f027510a63178428879318bc1e442838c5e0a0a197c62f1c2902f605e832e8be32bb4197413382660cba0f2c62f03c90d861b0832e8bd738dc19745e598360cba2f1ca0d065d1716590832e8b7f18bc681428185020cba2d6cdb3065d0806100832e85ef0bdc19745a7916e0cba2d0c62f17fd16463fb832e8b0733d41974563958a0cba2abcb81065d152e571832e8a7b2b1c197453797aa0cba299cbf3065d13c661c832e89df35ac19744e998220cba271ccad065d1386574832e89bb327419744d998ea0cba26bcb35065d135651d832e89a72a54197426d84da0cba138c271065d099e133832e84c7098c197426f84de0cba238c471065d1346363832e899b1b0c197426984d20cba262c62f0ce9130e331832e897b199c19744b98cd20cba25bc62f0ced12d6332832e8943198419744918c5e178a13bc62f04ed09d6317827484f318bc13c448d8c8e0cba244c641065d121631f832e8907190c19744818c7a0cba23bc62f08ed11fe31786ce88f718bc33944758c5e11d2232ca03065d118e32f832e82c311542ae85af12920584290446191da1c7448441d98b56076220cc78d0831117e0268bce83d307a42f9441990220fa2062c0c50831114e031811b08a629f46ee445d89de0ca619486e2850b234c445828488af175443088d70a6a36e407e83ed0fad054e6ee815314f90bd666f82f50db9114e2b88b7688a3110421d8345150911361d58c16864b2a141c88324865f0cbc4b843c587f2081c2648a8507890fe621d844106a22a121b5c3bf07f10c7618e81a4832713241b582bf03260baa225c74b0b4e1d62224c69911ed06de20181b688871d4c52c432b8d8222942e985d7065621042d985f303d21e620ebc10503ae050a1e2c33d08710c9e2d88a9083a3110421d841116f1061e42c83c482770e2c01e8bc316f210dc109884517962bbc1ea81ed030e04ec16684a903a20c9c177442b81ba2e42214c3a3001e044c5fd838a884f221c211406980ee))) (q (ReplayFast.packedGroup 6 0x1744b2808101b6017400a86c31409036e00a824100c6114c338871b0b0e11dc2b3408184f600540e886c312e901761d68081023629f402e8a8b0cca05ac0b2857302b1020600a827b01f6044c0e883ad01f6045c040815302ae03e412085bf0b0a15fc2a780fd002a08a406d8e2b08d21734252860081f3198c3bc8667070a10fa06dc0fb02260054710896c81030ac4040820d0279020607d81170cc60eb40408639086d020600a83ad02da00a407d81170cc6044c23c824103ca020444e847b155502060a781e5002a0eb40b6802901f6045c331811304820a2c14f8dc913220204073865d01b608dc4e8408181f6045c33180150052044c23c80f9047a08e4253808081f3005401480fb02261c6c07c40818a0602045ba428b875a2aac38e871b01b603e20f2c3ad1a6e005407d811304f6074608f8974829f0eb407d81170cc6053c1c282af029a11e4120847b0df607420a7c3ad022e198c21b40fb875a29f4332805d02d603ec4f2814f0af2276c1d68a7d0cca01740b280cb0482053417f89f2829f03ec1d68a7d0cca01740b284790a56162207dc54f00ba15fc07d858480bb00541d6829d00ba18e41c340fb94fa19941d6816501f61de416140fb848203ec71589d281f70eb4545824108f2005401480db03ca16c42df80cb01f611a42ea8ce281b737d406d8e2681f70054014887f0d8625b2075ca6310ba270a00ac01503a20ce40a7401581f60c54125826104ca0a2c12080150e061bec37a80eb1b6a27dc4f98b8f1269005600a872114c9005607d831504960984132828b0cca0e3c1ca8241083a0eb400a89f7105e0e746924015848203ec18a824b04c209941458665071e0e54396874705ee0564065841d0ef200546cc85510a1219cc22b885485ef03ec18a824b04c209941458665071e0e542ea82410da21bb461285e911be211c17b8063133a35cc3314395848210744f28df50ee2141c37d892f13ce16d45a7438f875a046c35087bc851719941d6828b0cfa059a18ac3ad071e0a9c158c05d027b18e431a40ff8e0627ca07dc3ad01fe018c07d838f054d03ee07f8a630482161c535806302a6153c1d6824b04ca04f407e8117049e03ec4f9413d84c20eb40ac816481ff0eb409e86390866017415382b104c20e1439f80ff02b338044ba413d82b209041d68b0908ca092c57f80fd022e055c33182b10e7e270c2a7866305621cfc4f28469027a225c4348394827b198c158873f027a27920acc241075a16142b687030af21bd44e189e513e6276c4fb84690e8e194435a831508ca092c626815888cb0eb41c7838702ae0a9a18ac241075a0fb431c8433062a01746bb42f7922e2702075c0eb13b509061d682690bca090417b82a68483090417bc05d09c109062f2846504d20eb4270808905ee1b0c11c824115f212ba17bc2f7097a25d2257c4af0d96169a0fec20f03fa024206fc2630d09005606f80148be30f142f8847309f61bdc37f842d1ab1072e0e5863289f315d427d860c895312a427c86090fb7074c2f347d985ea18223ebca6b17711f3e27d86f68bdf0eec1a68436831f0ed40c74339867219921d4c3a90bdd1f36125837119de12223d6ca5d075302742f643038d62122211fc3a90c721bec1088585087e08fc048830307111b363818211087d05361d3834d029a1c0c21c414d8e061eb2006c8a1047a0ecc36682611516053408b800c812b050c04a81448f97100c3b244a3873208c47198b1b08bd0be61d3826914ed060634c81810121087651083af110a1c2c34d84a30e9e1e043f887c7043a093415c82f906e91f1e3c6828f045a0d64126821e8e170ebc62487590e1618940aa84590f011f16317843c8f7f08cc4dd47bd8c722e3432947bb8e0632c2361c0dd02261b0a36ac66b0da91ee635a8c250db6173c26f86028c170e7c322891d0c1618ca3dbc62f07a91ed60ff85e1027100c604980308f5f181c260813881170ecc21c843b0116198a3d6c639042607423d4c47309010c2e17782e901460c2a3d3c0e716010c2e0e2830a8f472604175479d895212c4354479b88e22e123ccc5690c0516a62d487828f2b0ed4163479388120e7c22884390c16190219bc3370df91e3e0ff82130121125e12a804d08be0f8c47a822f06320c8413a43c9892e127c1e488d887a7118c3bc83bd07560efc25a84fb05ea04e4306859b1832179c31783d28f17082c21e430b861602423c4c4510872084c3174785867e1bfc6d2850501620492387c5810ad611ca33ac675154d18861038c84835305fc0d4423f810e08fa2cfc59f09b517de27d84a10ad211c417a870f0c1a127c5c185f685eb1c0c10981ff05e9004e23886210942004a04ac09503e5195600089a288431954210432b8caa0caa071c65501c51e0e32a8c0a812f195404b47818caa283a018c6550061046632a8118851f195414744078caa101a3bfc65517d10cb632a832c8efb19545f6477b8caa1e3a223c655088d094e32a825283e719540f947778caa316a3bac65518951dbe32a8a568947195425147698caa1e4a3b0c65510511d7e32a88488ebb19543d440858caa02123a8c65512011d3e32a88428e9319543ca47438caa2b023a0c655120909d632a8b028443088413a46979876142425d8bb28cc3084c31c42d791120de44c7891085871a5c16b418982ba) (q (ReplayFast.packedGroup 6 0x1c2a019c8ff06020efc486808312b625946488305021225cc1de89390cb21cac1c9841d12c223ac3a38693050a1bec6c985550d56249c105831f0b9e176c30381390b46137c3ac88c911aa234443081b70f42214c2e680330dc6026c0f3431f8a121d1c34986ab0aaa042432c872b117613a44318a350f82220c4648b0f11ba312463287590ece1d8c6c785ab080a1acc04a8315819e1e02142c74702121cac01185d50ab2100c2028cbf03ce14e44318867146a288442988dd0eb2112c2d98284860b0ef41df84b512d90c06041895b12e610744b2830114ce1bec3a3872b060a324438d896b0b5e1a4c3ac88c90aae013c4b643058602107453387470df625cc35a8d930b5e1a4c3ac88c911ae373465a896c86031d1464889650106256c338893912e600ec6c980ad84aa365c056408392e6259438c89770106324433889390d261ccc6c983010e8e05446e68127119211343ac85b9124d0c064b980830ce224e438c87331b2625b44bb83ab02a234741ce8127062e11343c4812387ee2572041c3ab0e3225dc4b987451b261bec2d786930e8e1d644648301009e25b404184d30a8614cc09184b109b50c061ce8dcd12d90bf63bc8aba85f31c74000895f075611e409284750df6150c3a285e1098a18cc21c81c58df60eac207878f088102ee1f6890d009a364c2b0865b08aa11e401d896111d60da41cc872b0176183c23a88bd07e225b411982690c36152405b80fd11821ffc5088885027d02ee1f6890d1b2600ec4b088eb08c6071413480bb06260c3c24242698e7a04942b541c5873201342b0865b08aa11e44b088eb12da11cc2848109090632a412580d5019e0dcc3ff8a11110a14842db809681770da41f6804d0ac2196c13d845509c6119c4b180bb01262dac04840bb906620d450c8a11110a2c3c0e187770a4a1c4c05d813e824b049408d8938824b196c01d8d9302c225cc3bc855d0b5e11544b088eb024a1d1c4ad872b0392049c1a38441087207541f681c514ba0bfc2e98b0b0a421c442868269046608b409f8797110e233c0e842698392049c3a3865b0aba16bc3158b9910ee236c44385f30eca233c26f86b10eb21a2419b41c98e8e15742d782310705049601d8d93023624e40b089730ef20b0c4868125124e0f1422689c712b904966c982f915b9046e01d8d9302c225cc3bc855d0b5e11e438d841d11d60ef41a680f905fa049448680030b160da42c887bd0c1e193439380930236113449381e101a618ec1f0885510be0bfc44787a104d20724203412592b61cac17e890d0076364c0b089730cda0d343bc855d0b5e11e4092843903aa0fb417f863b124e0f14264895d06261e144e342ff8e8e215442c88d7119e21e43b287590be61ac43448c5c85fb00ec3a38d9302c225cc336834d0ef215742d78455002a373c4b68d9b0a121754290831f10b221e43d842f98076364c0b089730ef209ec1f083e71322049c1638347121a247444d42f79b260e4c1df8add12190b7e21d84411756073c182809085631d7c10b879685431d541fb818b077a0f7c4938127067e0564349874d056223243ac85af05410ac635a83bd11ae0d2415841598df60562158c3f51b3d0a966c088da853f174c67b428b8b4a1482134c30105f909962c88d9482d3059c5a6816884c300344c440bd8ea602f2120c77b06f1079603583d483b7076c20281e4846f16d454841e5820a06d42eb81be839b07342cf41d1875e1d6434d875e83871c44286813f827e025a0c4c3590831044633182a50221027e36e809f0db505ae2e7860482b3082c22041578c6610f20a7c7030876053c21c40af815e10e20a9c1c30121053e0ff8632829b1c0c10585c109f1027e04f832c827709bc250868481bf12e406f4127927e255a08dc9c7123a264207dc67514ed03e61de8b72815b095434986590e8e07c45a7888f1126168c45388dd0f71013e28485510baa13a2006c975129a013c11e89570caa003413280ad0f1e0e9c07c80fb0235013e32a894d001a02b44ba826101b6248c39089f7024e2794027814f1321049e39089f70e8e1c8c4ed814d1692288c355868c815b25d44a6800d04c219541d380ad01b604ec39089f702a6053c09341538e4227dc4f28477049608a411e829d053e255c34e82df13861c8c2c68566827726b4027899112ea253432a800d04c2053c11e80fb12ad013e4ba894d0caa0e9c3de800d04ca03e405680db0812197c02787230e4210dc08f80a30275053e1f0868d169104f6381878f087d046e21b8409132100364ba894d0caa0e9c006823d12ae29dc08d400d8caa25341d380f901b60a9c00683670e460e9c4d4801f01e628cc60240a98b9e04e2006c655129a03e406d8007074e0a9c39089f705521c7c53b8067132202a4050800d07be255a006c00f0e420e9c0068ce505de1bbc0c440f98caa02b44a689ab13ee0d344f983a7062e3472056c65501b6253407c80ad12ae0be408dc99101f70f7c4d640ad874e1714368833f074e09a40448a75071a03ec519889d157a08dc44f80a9014202b4365848d0a8214fc1778b870eb61aa42f484c70c0903ee1d38269180a22844ba40f9929a27cc261826912ea0e841b686470552047c519865509861b0423984d4805700ac0b640db929a005432a4081874615b4716405d874637ca00ac08101b6) (ReplayFast.packedGroup 6 0x279435884710911008e3a385a30002268c39583c5076a248c0a68759004623244f288d708e20c0c3b2414d829a16f42e185f7120613342f84281899a240a13fc3e7007509e60848555194e2e52134c68513c9099610585bd02fe069c0398698846b08d451b8424847f04243988289050e094401b855918d217446c6876e83fb15544bf41bb84aa1b4a001c71d00050636555827882b30634514413d8aa21ec2091c4a7095a171a083c1fd02710416001897481f313f430240bb9b1e0ea43ae40ad8c86049a04dc5af0eb100ce39584050eea1dec69e40038002257c4b088eb0e3200ec6c98747020a24340018965006615bc2c087350e7a25b40718c9f12b61a4c34e8973024e0d1c226891d0245000e082890d0076364c000895f08f2041c37d809b015a24e405d897301f219b41a6800304d21c3c4b68159124e096442a8a190376099426b8483021204f412583ed06e506ee43085090ac232540dd895a82b300044af80ad1272041c05d8973069a026c0ac40bb815a24e404d800112be041c37d8d93020a24342b0845508f200ec3a388eb0d260fcc493859712ba0a8413284bd0e8a09a4387896d09060704084824b0ffe0df2056c00112be041c37d8d93020a24342b0845500761d1c475865b009a02b439c82690e1e25b46f080bb0b4616e4493820b047e25cc0e08891106a236c593848b0902137c3588a3f0c1108fe083800112be00ec6c980bb0b72249c105809b0df60f144ae8441068e271a0d9c0d5062902ee000895f015a09a44b681070e1e1ce4082890d009a196c04d86fb1b26158401d896111d6090408d812509be1f9441a897312c611a417a84830496110418b8347052608c409340ad820a2434026827b013600044af81070df6364c2b0803b12c223ac3a2823f0482046c26f87c3106a258c23380ad12da1ed42a480fd024a25cc319846305f2256c44d80bb1ac2051a092c4550e8e1a4c4a487590e22109c46740ad9b260414486856100761d1c284846908c625244b9409b8002257c08386fb1b26041448685610076258447583930e7a0ef41d5873b1272256c02681251432218411f824109be046c3e187e5106a258c233809b12da22ec0d988bd0b9e25cc17a8138813701342b084e30a92095407e83e3015a026c0a3411b8cb6158422a8a11110a2c3c08d4241809a196c2b084551392122c41a8a11110a2c3c0e1423f809a196c2b0845512c223ac2d185b70b72249c105860d09be122c41a8a11110a2c3c0e18c55012d0496026865b0ac211544b088eb1066049424585a30b72137c493820b0c19049632d856108aa215444183ef0237070c29041079b260414486856100761d1c000895f12c223ac08d85af02c2049449c897307261cdc39e83ab05ee196c0e4895b124e049c39580bb01c632dc1a3896d03aa081c192895d07fe041c17f87c11106232421041058002257c11f83bf024a041211fc9650b0e00ca0e0c4550a12284444281c10a42014421180d5019e16dc14741b388aa195c39881090a122584475804d1952035406780d3124e082c11f885510be216c43087a11072284c29a81470916108c0d984ed0e26090211fc4550a1214842d185b7012e220c4458861107614d424585cf09be182210cc347024d04162c28104838b013432b856112c619fc2454105806600ec6c98105050625cc0b08284820b041410c803308f20ec40928015047e1d1413f84c506a20714366427f80761d1c00a83b1006604943a286491b26118c14082c712e625b44ae82fd07be16e4093844d124d0866019847912b600ec6c984550002257c1df81250df608443a28649043225cc3498301097a24e43a382c712ba0c7c40088870c5a1a9c0938af5082603f41be827f159d0c7e3498211060b2374467872b07fe2d743ac85cf0b46181a163c93912e61a4c10882c7024e1a9c44388cf11561d6422485a309be1832180c97308f2131437d83bf06020a844ae4301858e165c09383e7124d0866000895f077e00cc09286fb0422364c01d83f912b61bec3a2846301f224e4019847908ea25743a68357043225b416f854884331cbc10c42fd8aa6142422a85210dbe2522142c6fb02090a0e3bc8104806700cc082c00112bd00ae24f84bf093a02c4015403392ca00cc08284fb0ef219ac47f82fd0756256c07c893907260dac14183c908ce2f8444c888f100e1b644c88285110638cc093428589f619ac3bc83470daa1bfc340839108fd0a0e27d87790cd6364c17e83ab12b60e4c1b5890d01f212d41e982f512da257409c835707fe086a082c96500661de46c9841d11fe0bf41d5895b01f224e41c9836b121a1b444b088eb0abe16bc180896d096a1cbc3a3828501fa041414185490b9e119c5f08891112e224c510887d11ba0ebc09b83a91b1e0d3a142c2550e5e157c4b088eb060a100c1ff8405063e1b241bc871506b20cb43e18284865b193c2af896111d628444428b0f17fa38cc20c431f8e8e16bc2af87ff100a28843e4887d075e04dc6c6834e860b1d1c39785af11821ffc40188011442211c46e83af026e2f843578b5c8603258447580e2850b3634056c2550e5e0de44608359080610143ba877f1a7d020e2ed85550d2e2f7c3ae403391fe364c4b98301077a24e4019808312b609545a785af0df602b20f3c5af1422221451089b70896)))) (q (q (ReplayFast.packedGroup 6 0xafe538812680e701cc09342bd85c2049a15bc2dd024d0a8619a812685270b14093428985ca049a143c2d10d5901de03b8126850b0b040934279867e049a122c2d1048909a6168835284af0b441664247859e049a121c2ed024d08fe175812680f701ec093423d85d2049a11dc2ef024d08be34f812683df1a9409341e38476049a0eec243024d06fe11e812683770d1409341b98b5e28444428baf1b4506d602482d8835f0954026845f092e0f8c47a822f11820c8418c878d03721d220d4c03306e506560678b52831f0774093403187da00c431741779472245a0a6c2bf024d051e1738126828308441da81378f76049a042c0850661042e0dd8882820f11c4241853704961ac426740d7864633aa066c639087102fe1ab88b480f313ec25082f480eb128429b40719442284422c8b71026d019627d8106806f235c50c85d7080a32040da81af037d008e0848bdf0aed00665ef882a802f215c00b40058006001200bc1090aaa0512002c975002e19644f980011346008c093865b13860a24143864904aa092c13d8019006e0194491800504d101961da8cb10cca13442424005800a26443a983ff06ae00044d183470e560da40968b2d1002237403884890d621db42e785d509f60bd409c843d0c1215d45d58d0900ca126a038c72b08ce01a46fe403784aa192414382890cb227cc32d89c30046005c00c812704960fac4c883ff06ae00044d1872b006e22741138685057a2794391848313b6119c0348923076a199465840698a120424596855511f100de4c883570dc2248c1348109165a201443487230906276c233866880532d9c44e4019824e00044d187951246160c1a3801909f61c0435186a513ee240c13289350e46276c2fb85b901a609e44f24019824e00044d1879512460d1c395824b006e006421e868503aa27942ea85590212051c3e08a1910c2235c29a8cb30e1a0a1200cc1270002268c3ca8923068e18bc27f87010d4601e44fb40178cb227cc00089a30046049c1a3865b13861cac14482870c920954125803704f61c0c3b989f702ee160c0348029126a25d403880170b2a174c00c8903185210dc3918b5d0c5e276c46d80750a1628444618bfd124501c600089a30ee627dc3818347086a1c8c4ed8001134626d405f80711245005e143865913e600044d187030ee627dc13d824b04aa1924395865b1386008c0938177005224d44ba80690e8e0d1c4da828904a200dc00c8c29086e0534317868f0d36005c0498b391bf1006600089a3076a248c0f0868513ca15640848cb9003101e64da872313b601c60718268804b07741f582ef05d2009444e82bf06ce01e40388431120602440c183d6804b0fac0ee82ef004a2272014c0011346160c1a3815d019a035c070890302fe042c44e807705de00a40d1410b999e1a64206840b190e002c4ca824681c30d1c03d8afd0216091c0708df082170d1c57e807b02ba2274016802919a60b6c0d140d78002268c03485830ee627dc34486a5029a240c1f68d5a819b0d1c06640698ee627dc38183470b4616d42d7893513b601a4066c193099210d437381ee80d3057453c8069063a227200bc8db004600044d18177079619644f9877313ee1d1c381872b136a093401b86150c3e1a3c34d875f102a005c3d9835b0f0225d41f488db142216d439183b913b502fe1da80d7086d005e32c865b004605dc30a861f0002268c4f9877313ee1a3c34d801704aa26d43a7882d08da1d844718807024e1c0c1a3872b050e00dc38a83770eea02fc4ba80cd12460ed461480d787221992066c1e30e9e238443488e30f420a24143823f1b1a05042af80cd0a2102fe4da869b0d1e1d7c40a800107960fa200bc8db0002268c4f9877313ee1d1c093872b136a09541268251006e03f41b8836f0f6602fc3c0801701ae24d40ae889d031e25d206bc0bf01fa26d43a788e110fa236c5088001134627cc3b989f70e8e1c0c4e185b50216279428884d301ae153c294410b8e561754298810b0f5a0d3a0c7c93509662b0a0bbc001134619644f9877313ee1d1c3818023024e196c4e1872b136a0a1c3248255049a0944125899106ae0ffc1f0897502ee168c0a686150d1e1a6c0c788410ebe0fd43e887f311c6236c15b8807101a1ecc1e78acf017e320a0c7c3570e56174c22188e311b6201c3d98acf0a1e142c07e89e50aca276a0bbc00113462644381834704aa092c49a868513ca325c491808f01ce080c3d3848509de0fac17281a509a205dc1a0402384960954324865b138625d432c89f30046063c00089a30e061dcc4fb869d0e8e1a144f2872313b616bc3ac804f1191063e0c7827f1269063e4ba803b0eaa0b4400089a3031e0a0c34c83db06a213fc1038701034e09243418256831f00044d183df132205e4319817f031e132426882c91bc9063e0bc8633078a062c21e818f07a21a341af8226831f05e431981ab031e133416486ff014e02420c7c1a902f2240c31984f709961c02011c9750cb6270c32c89f3050e192412a827f126a00ec00089a30b46092c3a3869d00460fb41ff8991032a1c0c3ac88c910c2235c1eb81790c66063c4918269050b1cac2ea8559196a1ac43e641958002268c1eb819502f2055a011c69d0b461cac0a6802305070f7c4c8414d8e8e00044d187030eb2232446b8db90eca) (q (ReplayFast.packedGroup 6 0x27cc00089a3008e1dcc4fb800907c20ce2023c0010006268c0178923020a002419c865913e600ec00e803d87c2264200ec3b503f500260048991000600bc491827b0cb227cc3278dc113b600044d182e90c9200741c4877313ee0f7c0f281051312023c1758361082e119c11a89e4803b0024001802f124600044d182030cb227cc161833f007a007408283b50882072c21d403d843211041da8104803b080c08283b501ce0b7c0d1801d00fd0026001802f124600044d1827b0cb227cc3278dc113b60ba432483cb001204141da808f0076045c3a3869d06561d64464804f13ca11c42a58360805f09ec001865913e6193c00089a305d2370408282d3008e00ec3aa803d060601e4132817f005e1a6203cc2191bb2240c0c980e0805f062c259815d040e0cc4162802f00aa048a01ec0030002268c13d865913e6011c01d87470c923704174864f05a600f44c483990e56276c34e807913ca097c19587591192286446b810680f31d544c48907136a14bc071870300f213ec08b83450c5e10b41c786ff0d020a1c1ce84a8808f000c13d864900023704174864f0cb227cc169803d13120e6400289db13460ce40238089007608dc4f2835d0e0601e41f382e4846f000c32c89f30c9e00044d182e91b8211c411b825f8e0617da11bc003000219644f982d30c923704174864f007a26241cc803b0e8e276c19c80d3136a11e42af832b03c20234347869b0293187c6d1885f10b21e8443c81df0b5208da046c1e10abe034c1f98d81089e1f0c43b81491b4208da044c9db0672034c39583ed0c5e10c421684ff0e021bfc34486b1011227942fb855f065600ec3a382a50ec9022608488b906e627dc12f87fe808f0ce44c48105025a276c08b835d13ca11c413980890816011a044c117008e0224046833d042a10da139cbf706c20d9a023c2730d0900f608289a313b60e7c1c88409154e29dc195827104de0b5c19c81e101a6061c4f28471007a33c427f80551bd6011c24d42d7934610241cf865f159618ca169c10504f6000c32c89f30c9e37044ed800113460ba4324899105a60b5c4c4839f135a0f8419c83ab0c8a0eb41f686390822103c21984ff05de27946dc88db11c22844434887d025d0bbe1cf83ab0c8a11c4278813b13520d9c6f58537048a1b9c17743ad873e10dc1ef821887571324103840f02a50b5e0018dc113b61964169832b0abe26443278005073222243ff880510022844510887d11ba05d416b432b8b5e00ea16bc1050a52187c6bd8ab482eb2884508880b07fe0d5c395855f0ea6241c4da80d301aa033c16b87b30a2e00ec5ae8c3307ea0ebc0ba82fb06550b5e38886130c22185c3cb877d0a410b4e4c88753020a000c32c89f30c9e37044ed80011346241c4da82e908f21c0c03c85f71842279428483ab131200141ab83ff073201a419982d3003311b4309801885a71554284812d05ae0ccc3ff8a1105a50eae3818644874f01344914345945e0d121d0c88906e62e6c4c8439d8b7a170c481430786260c1c21b40eb81d6037408a8b97039a03221cac5690bbe04e21c8c39f0e061914330814e871f13fc6f142e98006196c4e14169822a05a20f2c21912960ba431c4107820e1a141f681e4871b0ed421d438980061c0c32a438780061c0437e84b709a10e162ef879882a70e241c5827102a50e0e3c785ff0d890dfe1088ba086fb18443488626802316f42e18010868b1c0c1a24371800619521b6c003129905d63a3835707fe31bc38b81750fa207421b5c0cb01ce2c4419c42d38e22185c29242af8b5e0aba102c205067106f616985d70925027e0de809e86bf170419c423385c215ea0e1c885142216bc0dc85210466070a105c20b0673000c49a41ed8e061e3c17241178e060ce40a7410f881229dc55384e1021e09c4137811707aa08340f68257059d0d4e065851f06ce08a46d540e98972018c06f84170c7d015e074805702d90cbe5108885195e1a7469542ff874610aa16dc3e9035f20543af40f7809a0e640ca81ae80f7102419740098006248c4c8820302ba03dc6da802f113a01dc0d1817f05b6002411782fe805f05ec17681a300e601ec317802e81ef05746da8b6501ed0d461e18774869322145088b0f032a025a1a3c60d0c12177c2c7409d813a13d21a2c6330f150d0610581aa867f0d441038bab08790ce6317821307f10abe2ae838283f707ec20a83510c5d07ee21d81fb082906360c682ae81a314340688522830f061c5ca4243831e0294121433788ce258a028c455009a15843f287eb1422221408d8b0f0f9201446248c7b0b6e06543c042d18d261aaa0e2c4550389049e0c78990805300a40934025804a049a070c0e1024d0996132812682230b4408843358f46049a198c621024d0cb63ca8126864b1e4c093430b8616049a18fc545024d0c763708126821b043409343158dae049a0c9c193024d0c0e2c181268603114409342db85b6049a17fc37f024d0be61c8812684930b4412442f785a2285a03fc2d100fd0bbe1a0812685db2cac093403f807e049a07bc0f7024d0bae1f581268017002c09342e9944e049a0aec15d024d0b9e4508126830b0b440c242e5996e049a171ccb1024d0b86171812685bb190409342d9977e049a167c63d024d0b361688b6c858f2edc09342c59752049a160ca8f024d) (ReplayFast.packedGroup 6 0x18ca0ccc4c7117206640d2c7230b95066645c824900110616001892302f7000c4ba894d00060e6c1cc89a307222622094c66f050e0b9c0ad82be80cb005c08b87031172000c10581b105c500860e9806501ce00841b340178e0604a400384b1059235641c0878f081a14042f38017027104a645c812902cb000c09ac03d13ed04a6263800302fe015411789028163000c4f2855503e9015645c80030361005e1da80030b1e17e42fe84c70e0622e400384b10d0235641c080350b9610b409186ff092a02d2003c4c7022e0e4c381801d0c1622e400189030b3616742dd817f174e0f6c34c80b3081610b4217840d0a0204e4094858f002e02c4003805504ae0af405a40178006061406482bd019602d402189f713ca26240fa801704b102c625682870509029e37f81b90b36029c27d85ff0a0217e421e862f061e106c0e785470f51029e39181b90b3a1bfc45c8199026a141405380b1032e0d8c22041359172367c2cd86ff0df201ac0d28165049204d20b2c24b000618bc187841b0356073c1da85631322279452f81f4826b000c0d288b90332167437c86890b46092c21e843902fa05940bd83930122051c13681dd095a032407e89f707421d1c09a41b98dfe137c2d188b9000606e427d85ff0e4602cc22083b5039727dc0e0c9b5120e270c4a6824103e906e639185c683630a0c4fb41ab89fe1bcc5468090834f0eec0ac8440834b12841cb41a380e6064a0d0c5cf01fa158a0cfc4a10f9d027e35a88c911a2223c46b88530d6e309404f8be4833b156c5ab416d8ac2013463f8b0481cb0444176405980b203940b6419b880610143d080948317062c10a40f3831603ca0ccc18b0b9101f60c5807c832f068c19c4193834e0ce20c7c1a50671060e2e1833882ff16f419c417d83ee0ce2039c073067105ee0cf833882f3068419c407780ee0ce2072c0e5067103be077833882d3066c19c4165833a0ce20aec20706710566101833881cf039c19c412b82fe0ce2093c1970671048e0cc8338823b05e419c411382fa0ce2088c17b067103de2b080f680a30e6402840bb8c5202ea011c7310045043e3a683048207384408140378e5600da04acc130129026604c8252804b1c74012410b8aa6070207dc11104f103c6201857c81db1c0c3ec40718b6e01c2034c73100d103ae3a382d08027004c12f40d78cb2035a032ca6b00c903a6285828a81c3157c19340418e3a0102014c1bf0051015e1db805681bb0e7c07d40db8c6e0c2a05bc56107dd02be38e84b2811f000c6ec40898e3a0baa03fc0f100fd002638e800881030a6c363407f98e6268a03cc00313850176001890680a7000c4da404b873e0d0c057838a807f253408f8b4880570d34381837e805309e40a3401b93ca037c23884b91c02018c1db8a63040235c401580e90cee347a004c009076a1952008c77b0521002e238849880131c844fb800b001227cc02e8989002203741b38229037e2464085894c80231c844fb831f00ba002c00482eb113a24f419c89f707ca0f844d1899100f2043413c879d031d002e00d8e01001227cc02e875506ce0c7c5118229037e0bac4a68723001626443a683e107ba0ce44d18029002219e41b084730ada05a2008c20306ce105c0238a6b02ce2d8c0958091034a068c1838011056e0a24343402993b6196405b8907136a04b40b085af0136270c0d888cf082e1e7c44389e506f6312428489530f0e014c291400b8caa0d9c175872313b608a43aa8009144627cc19682f903021994043800b067217a42dc8747008e1d6429d89c280371c844fb81e3127a0ce4004803d03c61c84003800f050a00a4136810d07b6060c3ce824301210026004872103c627dc49e83390036032c07689db0002268c0a082190e8e00fc1f08991003a063c37786e70d12120404d88c9119e013c42c89e506d611c44e1403f8282017410c81e30096270c01f803d00f30a1417c8277044d012e2dc8b0b10b6284c58c83e10d12049a00dc00903c60d9a004c655009600fc4a684791c021b4402e8989120e26d40a08219063a0d9c004889d04521cac3908723016e27dc4ed8747065601e44f289530baa142403d876b01fa03240b7807f10ea21dc50c88d7023a166450881b9084a087400d852280ff14242ea8747027a17b41d488db144201c43d583af0f0501ee4308a3510ea237409e40798a5e03aa025ce0100ba262448389b5138600044d1814104320b9c18e8367129a2274114872b05d21c8439189f713b61d1c22a832b0aba0d5405c883510ee236c347869b0c5204f44f28115019207342a6846712c6012c021816503aa199462182f10edd01764d589f700ba039c19c80db04f60e8c1f283e11346264403d810e80bb017432a404794d6011a02fc1ab0671017639189db00f226ac4fb83a301b613840dd820d06ce1104167822905d6264408980c905fe00243a6805d0086017c050854f138601fc4f280810b5e0d540e68835066e153203fc9c30a9e276c29785090b1205042fd834113e637bc19c407981b609ec1d1836708520baa023c05f041e05b2017c73106ae1f52004c6490002370417480031346276c32c864f13e600bc49180090672041402383890ee627dc3a3807913220f9c03f89e50a1217544a9804f10aa21d40ac407f8606086420b80750dce009203cc0030cb2))) (q (q (ReplayFast.packedGroup 6 0xe4405c8a190f421fb46cf80f71c39004e00182ad00760f9c00a84fb06e200740968003007604141c8820b1b3e1cac05c8e1d02f602b4250801313ca02c4084802101da173c45d886b10c61e844038885159e2644032813f06ed01961058703083a0fb4201840500ca02dc04a4021802a0dc4381800300761d54010818302fe0a040cf40ad8462005427d83710e0600ec34e8755143a2d0c35883170dfa10f405980070492074c056860c81731c0c1d9834d03b900761b88003124600540828703000600ec3aa801d0361015e700856d02ce015c08a889c80c71d4c05f406198460ac202ac8d71432110c0d08ace80370da402a4015820a097401d83e7000604146fe801b04f60414000886500761d1c34e8003002a07d404d81c91192233c46989c310c22164443887d1c6604bc25089e508e201846cf839f0b5a1a341b38483048a09c46f584ff0ca50186001801b007607244e1869d0e8e026c46788871c66216400a81f511922184469887d025e279425088d7143209ec3aa836907321cac08381b080370414000886500761d1c34e8003002a07d402e805306da09840cc872313b60cac2af809b01c6232446789e511ae221c00d86cf09861a341b3822901720abc26b844f138614dc23886b104120fd401c89908037000c39189db069a003434e8b19138619bc00d8063023e04441eb869900c20632031c66f00060d9c6b68a7b0d1a08943db404f888210e40ae862e80371d540d8401591f609fc001800110ca04141da815901ce0d9c114803b0d3a1d1c00a8e1d0e46276c04d81c91192233c4e188871c66128402789e502ca11c41b040158e8e1a7400183b5002a0d3439185ef1852276c04d82af1192270c46b866f00c62ae40c6801a82fb16bc0be4199876638720c0c455038505f6442841f01e104760dd82dd054204740c0817d032d055620e8154831b2b240c6417d80ee22720b2c5710bd504a610d89e4818b01cc0d180c500bd042e32c89e50aaa241c09689c30b1e013422a810b10c620d445d848b0b9e04a20afc71d0012248a0abc367031e04446f6415581ce29a41b3414184f608140738a690fad04fe1b98713000a32ba09ac4a1090904c611882910fc61f9450c88851ba232ba094c4df027103f64428a110e2214340aa813e81e328844428d2d0eb20ebc22c874b0e9a0b6a066c11d0cc502de065818e815b15a42f3402b815a198401540b38c12001c37e40a7810a022c3bd81310351022e3bd807f052d021656f8b370e820d44223407f81e20212032c11d0416055a02ac4a1020d00e634c811d012100c6056817d02ba0b74066402b887210ec150878e8043001c230401793e6195c4e140078006195400380210209001e08288b9000627dc381807f098e04a4003802b002e06e44a6839113120954018808f0b96057c1058c4e806316740bf83d70079005e09481b9000e000c1798017022e000c38188b90062086409a81dc8063045c02a401787da10bc1da839f0056000c09481b909f6001c381807f0d1222e43938017129a0e546eb8d9f136a07d40478255143a330471986bf0642220c4468a190fda0dd41b987bf06b209d2015c8b90b760d7c6eb83e7011d00863818031076a00ac0104031851a001c0018709029e001c381807f0d12168c45c800313ee26d40fa89c30c1e2c6422a8a831106222c38a8a190f3e02dc294839101a6367c0bf808f094606c44a680310115001e381807f098e1a242d188b900061c8c0598065014e192437884c3000e12c411785cb03ba0e441da8d9f029e27dc4da890703ea25344e1823100a2046c0268295106a092c4b184670a79001e263800312061c8c0598065014e22e426382870282053c2d1800300fe130c324859b02fe001c4fb81370072111423381f5129a270c2a680d30236013407e83a4829f000c4d081f4826f000c4fb89b5120e07d44a689c302361154026833a800f22e4003816480cb1c8c3818129098e22e427d84a10dfe086400982490b960192053c14f076a04dc3818723016604a42d188b90006029c37f84df0395061600181c0814f000c45c8703026e08640a7839f098e0a1c2168129090a029c16581b0829f1c0c09488b90006045c0a786ff036208620a7c7030e46131c45c86f30bfe07740cc82e2826f1c8c3818129098e22e41d9834d03ba1bfc2e585ff09620a1c17140a78a5a029a094c4c700061a0409485bb120504a634084c70006240c37380b3007604a41b883b507661ba4372807f0b46000c2cd817f136a241c0fa894d01a604dc17a801702720e542a789c3009a0ba408d84550f8620d42438c77028904de0bf859d00761a0423f8313061a0f6401e4129917204a42638681050d04a6094813706e104a60018313029e195203fc07f072606142638129020904de3c781368253000c34086e50dd622e409482a906221ba423f865505ea073203fc1051172131c0d2807f06e20a1c0a04129850e06fa03fc1a5035606141c984c71172000c03f8703069a07943c785ff0dfe04a4143830f0629079645c81cd850e04da0d2c1ab030a0e4c26388b9000612c40e6897500fe1c0c1a681a503bb082c22041cd830a00ac1b841b98cde13ec3818a6080ff01fc49141ab830a09ec001800c833309242e54185800619541c4818507260414010c1990422053c220833d0042) (ReplayFast.packedGroup 6 0x1b40c8404581a61cac2dc87470eaa0004432800b0d121a4c511801d0432045c02289c309f600a437e889111261ac450888dd04b227942b48047009e0b9409c83ed0781013e10c878f085e0e0c0a68ba705b2240a023c00110ca1a4c00e8747147e180a022c00110ca002c3aa8a2304321a4c00e869b0d12241c4da827b08f2158402682410236137c3e188350e022c140ce8963096e0274413846e804300ec01c8003003f0da42dc87471b820004432800b129a248c13c80d3020a0ecc17c8117003e1e3c47d86ab0eb230a44f288c9119e235c42c888717ca149c01089c2807f2864005815f0d7a015201cc99107c200ea00fc00110ca002c3448693003a007a019c27109a204d2016c24b02ee098a014c4fb0dfa1c04358825b0941009e170821302a5007e0df827907660c5406d8440803b1bec07f401786f20dcc1ad8032802b0db4001800110ca002c13c803b0e8e1d5400989b5120e276c130800d1246038c4f280170da21a4c0b080150bd2026c4e188c908e2235c08282e70766032c22089830546052c1844017920e26d44ed8013124600ec13080e313ca157c39585af0002219400582790e8e23ec00b84c3020a0b9c0df83b30d9e35b4160868d04ce007c0f080f3018600742c9815b0a8e30a4155401d849e2cfc0e381d3086d005e48389b513b6004c491803b04c2038c4f2800d00022194005801708f211d42c981051a1a0b9a00bc8fb13b6004c491855f007616bc006800110ca002c13c8747138619bc08282e7037e0ecc6b682c1019629ec248805b005208f4344808f03de026c6c0807d119e236c0b4812702f221646148756802b183c3a3800b0d26192c04f809a8027002c004c0090209002e0018dc10016270c00986d1002e241c4da800110ca1a544ed803b0e8e0584082801504f6054419186a707be19e4441888b110e26441f388d71076233c455820b18ca1d6422480d70d16168c2d584df09da1ac466f874f0ec206b4416801d004e26241cf8a770812136413884370d1a0244052805e804f1cac3ba8b5c803b173c2ed860513ca11bc2a7856d074e258a00ac03b07ce00ec4a680150026002c4e189db020a05843aa800110ca082c00e80271246158409285a30362055c1b2868d04c603641138039069610dc15383d10142064a013c16104162534082875501ce055411c8057036227940ab85a305f9002e082871d00160f9c4d640238aaa14245968ca100d20ccc3ff85d908da1844508882b09761d82005c0031b82002a00ac00110ca003e1d98104801700044328015041600ec00986d1020a00fc13d815107be26440288047001e357406e8a7708122a9c1378271086e1a3413480a501560d9c27e805f032e0bdc01685fb0016031a007c00110ca00544ed8105007e09ec01d89b5120e004c1ef899100a2011c4918659064608c40a8820b0e8e11e434a800f13ca0e6401186b90d6601141b380271192235446788610fda216445d81b50456020a022c10907321cac48389b50e8e032c3468217008a232446a88cf10c21fb442c88bb036a020a023ca6b008d003e1b48051020a00ec009803f07be264432c832302a209ec0008865002a15a402389230732013c00740478416039c02c804706ce091411187b680a3276c082803b136a241c009803f07be264432c8323046205440008865002a1d1c23c869507260ed41cf892313121cac027800f13ca155408480230d621ae4359848d08ce173443588630fda2214510832f045618b428f80448047004c32c832301ae008c45987ed0455003e2b484710c3612340078111059a0f6a013c1090e56004c1ef823102a209ec3a3869518ca1d642d185ab00be009c122821700461ae435981b30089008e08485550026035c02888a710c2008a022c555064631943ac85ab0ec21d7c41587a50fe611b415d85cd03fa21ac02480450fea01ba028c72b00261964191869501ae30740cd88b2809f09ec125806b173604c201fc00110ca041400a820b0076004c368894d001a05041d9801d09720f7c4c88021009e00fc08880c915ce0f5a027c68d06ca098c09980d9198a1b2a010c4b90ad211c4318868506ce0a742b3401d800221941d980130e8e0f7c4c8801d11ae2f941f68c29019a0f5a00ec0130c961ad444188a7003900560018014803b0b5448c40159b82004c368803b0eaa17a448389b50e8e0004432869513b616bc04d88c9119e234446988d7110e214c43e8105002a08c432c8449150e32bc624845d01ae0df427287110d722ce45ae83ed003a248c2af82a317be02ea00ec159071900560008865020a004c34a803b0e8e276c04d88d310fa233c42c88c911ae218436887550bd2241c4da894d04c200341d9801509720074491812f13ca11c406f868d1692120c29b80810d62013c1fa8990803b0004432894d076605640738155034e03ec01f40158e56234442988cf110e232446b888f00261d1c34a86b50c1e192c48c8c250d6e1b7436d829f0379004e47d8105000637f401d83e7020a005401d801d06e2004c03c812d0a26053c010845500ba014c38180030d3a0e4410580b902f6367c70e823105d20134316805111ce23d4441888d111606d418c88610f4220ec245896309be019429788bb0b1e02a2032c46f11e620ac5ef816c80430174029869d0c9a2c641f38883111a)) (q (ReplayFast.packedGroup 6 0x221c624855f0b5e21644db81e711b61cac43b862911921f943e187ff0732000400580d5012e029c3c885190532204c30e806307d100262898015000f001c6e08162800f000c01d801300120984003801f0079001e004894d0016004c003800d12ea06fc000886505ce09e413087470726082c02081dd01de1a346148437132200740168d7f057e0aa420d8087039e074c0338b3f097227943078bf50a1200bc46e40098026248c003839912ea2624004803500790026003801312460e644c489750002219400580190046003a003c00b0012000c00088650042002c0038989004e041400cc0190649009e003898904c200ec0108029020a003e4c889b512461d1c3aa800110ca082c0058391073e27cc511802b0cb21d6407888cf10c622a442c8887004e00e44e1800f030605fc2fd85f5120619ec01f855513ca11c42a1403f90b2221c01c89c30cb231241bd8907136a002c4db8c8f0f2e11643af81d90a16032c1b3822901122a7426e870513ca176408140398ac23292014c0071312098401d8021020a008e2d1899112461d5400088650416002c1c8839f13e6288c32c802310aa220c4538353004e003c4e184550ac235e2013c6590d6a246436e831704fa10dc1f681768047002c0008865072227cc2d189911246235c013800f13861584011402791ae223c5fa891707da092c1a1400f873e082c01385e3001d009e1cf820b004e15a431c80c501f1008e000886500160e444f9839f0b56168c13d8907136a248c3a3820b138619e40268029106a258c233802306362fd44f283ed05c1008e1cf85ad001f1a3402f818f00e618e4119400780761d546e0800b000221940108007001e1c9400cc20b015e008c0c1817f12060a4c07283d5011210c41b3400f820a26441ab803b0eaa000443280070e06288c00e8907136a248c3a3800f0cb2322c01c89c30032279401f87c110aa220c45388c918920dec3ac8c650b56011428d85150a3a31ec3b4878110e2040456787ff1002030446e81710bba110a022c00110ca001c00e803b06f619643aa8703144631241ab8747056a241c4da892300420114067851f012d0116395874318c61d040f9880111ba100201cc3570e8e0ad464583ff0e56158409285ab00521ffc41a83fd165a0712014c56108aa1964023400f93220d5c1ff800110ca001c00e8369124600ec3a380210416002c4a6827905ce0ecc0df80ef0d1a10dc6bf802d08360afc1548087039e074c033848f097200e44f2400786d2000443280210416002c007827b000e0c041e380af0046060c0bf89030526043407282ed023a022409181468047017c0c78077022204ac086889c800f248c00088650042082c005899107fe0d5c0118029000e023c02284fb0c120e5409440459322008c0058029011e001c007803b1b82000443280210416053c1a384df009d008e011810480532644007800110ca002c10c804509f600a438088990942201c36c404580022194010820b0016086421e800f04f60da401d814f009e137c37e8701008a12dc0c1817f050101166e083470c1201143ed404f9246270c026845505d209ec48389b5030a122c2db883d106a1e841a440458002219400582190c120e1c2f0841a8047003c48389b5124600ec3a3875504ba288c645804508f200644f2803f009e2324516401986ae0ffc284802300d20064199404f80760974022800f0cb21d54511835707fe1cac4da892300022194010820b007e15a444188a70c1a043c1bd84df10020ca43bb404586ae003c01d8747056a322c32c827b0e56241c4da89231b82000443280210416270c33c810b08aa158429781250b5601140e283fd0ffe011e508888501fa0462022cc8b017a20ca007c94d00022194010820b001609e40078440807314240f540218006008401d80391312041401ac00110ca102449185b90e8e1d54005832507220e7c00e8a2314ee1aac12589e5169e009a010c003020a248c0698021007600e400088650016011402380350e06001c047804f09f60e1405889e504b2042442a885f10c21e8445d81430b9e0754304404f808e002c01c803b0042248c0228035011e001c6e0800110ca1c0c0698907136a09ec2dc8755030a053c17489c3026e137c23e811b068e1f0c6b340359246034c39585b90e8e1d54000886504ba03ac3ac89e51192233c46b8859110e149c4e1856900a600d41eb86a90816131c3c78050808f00e401d802112460114069872b0b721d1c0008865009e0074355875913ca232446a88cf111e235c3e98859110e07c42938047138615a4238805307ae01442fa854280a7223c0f88369148a134a028c3ed0c5e2d7427e816a809f00e401d80211246011400088650016013c10c805109f600a437e87011122192425088850c1e189c114823d029a0a4c23f40518002219400582191246034c48389b5004209ec01d85b90eaa06140a782e9138604dc26f847d08aa046c38083870a521ffc3e184b703da216c0ef81d7033a0fb450988f30c4a09446e8404f81a61cac2dc87470eaa3704000886500160974075875913ca232446a88cf111e235c3e98859110e07c429389c30ad2011c027879b0b9613043d787b50b9e0b745d18b5c809f15a4303860d0bc213f416e87c4808f0004432800b03aa07fc3c782dd081605341eb823f02de) (ReplayFast.packedGroup 6 0x1b82058c01d800306e2002c00682190002004c4918007000a034c2d781e1030e2794004827b0e8e0f840828991073e0c942048a77086e2f0c5e582c70316022401280a30d121b9c0a38c890b42115403a89c2801b004c4918007000a034c2d780010052157c48389b500121d1c3aa89f30bd2288c32c82a303ce0414383850b10ee236c31489850096337c61540018026248c003800501a616bc0f0818713ca241c4da800913120e6456e89c3001a1b44007801107c20002008c009000e2b74069802903c2157c2d787470c92193c238808d0d1e0522007c009000e2b7406980290abe16bc47188db11c21e845088a2110fa077c61183af0f060382000c72b01a600a4003855f001216bc3a3800b000228445108b0f0386079c0688bfd18460ebc0e8828f0c461c543c087f3049a087c15c82fb0f950006004800707322b7439580d3005207842af800100161ffc3e187e510ee077c0eb814302e6038403f81010ea213cc1488e0d109d003600387470eaa288c04d800711aa232400989230abe234c43e8009073216bc01b872b119e21644db88d110a6221c50c8907136a1d544f98a230cb206dc1bd845d18921dec13a8016800b002c00f800500620e7c0824005800e004c491855f120e26d4004827b0b5e2624071839913ca003c368800d05d20014327801b004226d400380131246157c4c48009073209ec00789070da2003400d864f000a0ba407189e50b5e1d1c000800b002a1ffc4028a11144221f400e400d80120e6439580070abe16bc000800b0022003400c8181009a090427587ff0f861f94011400f8012004c49183990e56001c2af8907136a16bc3a3875513e6288c32c81e701361ffc3e1887711b62324467800f0c5232640db888701aa033c3a48c490f19007e00580070026248c2af8907136a00242d787470eaa144c2f48219003e00b4013839301ea25d44f2802f01961a3401481e30066024c039823b0d12079c644889110ee115446d802a806718e4329826b068500be0058219000e0d9c0448a331796048418784090c7210d4064807300be044c2e3808f0956091a016c00b0026248c004827b000e1d1c174864f020a0e7c019868d06ce00b404488db11c22844510886910fa04bc04d89e50d1200ba019c13b0bc500b6082839f0012193c174800b06ce00d4044808f051200cc089890f02ba065a013c00b0eaa001c2f482190026248c2af8907136a00242d78513020a00b447188db11c21fb45088a2100e22c3c434887d136e0ebc09789e50072009a016c755000e17a408280131246157c48389b5001216bc000800b005a2844510817d023601c458789b7075e1a244e180350073032c030868c806b0e7c0058219000e004c491855f001209ec2d7874706ce022401789e50e52175403d8db9163e1daa017c21914662f2c1878221081218e403a84f100e60cd2016c755000e17a4082839f0016086400989230abe00242d787470a2622443e187e5106a21dc09e89e5004e032c3468adf005200ac23c804d12c6164c6a98144805727943688907136a001c4e1813b0c1e1c9c31480990d761afc1a74029800e1d1c34d8d5e804f0e7c005800706ce08a40448a33179604841258639086a032414a80730226010c02f80b50982171a00fc755000e17a436880131246157c48389b5001216bc000800b13121cac1cc801f0cb60604026824109d61ffc3e187e511b6008e634819500fe3164045401f8eaa001c2f486d1120e26d400989231312038c4f280090732157c13d85af13860034002864f0036007c010c0150ffe28446c0861f0a51007e4da80070026248c2af898900120e643aa85e90da2241c006801b0c9e00144e180e313ca09ec00a8d0b003d006e0048005000e16bc3a380010016238c46d88071422288403888890035007e00489b5120e004c4918755000e17a43688989001a193c00289c301c627941cc855f04f616bc3a38001001600543ff8a111442007603881750037026c1d783e90c3e204c0748768802b1cac444801b132100360048399000e157c000800b002200640068875110221dc50c87a1002900660048399000e157c000800b11c6236c3d08807002b28445878084801b0044006869b0d1e00241cc800701c61cac2af85af0e8e00040058629002a28445108b0f136e323461181d10e2a1d843a78781102a20ac3e383e908d60f3415983f503f2210200ac3990e56001c00587ff0f862b7c1a783fb08060fa438b81ae8023003400483990e56001c2af87470002002c06a80cf002221d4440887710fa286446b87a10fda076c50881c3014e18643118519009236343fd836f0529004606780d5001a00241cc872b000e157c2d787470002002c00888e311b6237440387ed03861864311851905321f543a081888023033c06a872b000e157c00485af0e8e000431480150c2608b41ac80110f6622145cc4015819e035434d868f000e157c2d7874717be1e042e980ba80231f943ff83990e56001c005829900fe0042006c00907321cac003855f0b5e1d1c000800b03ce026c3ff87c30fca21dc46d88cf0c5221644db800f01aa003405384e703d1003e00387470136233c42c80090732157c000800b1912116c042400d8012001c3a3809b119e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2275482 : (runProg 6 (evenMask 217) (s2275482,get4 s2275482 0) p2275482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h30 h50 h60 h63 h64 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2275482 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z795,(R u63 Z1569 63),Z2479⟩,⟨⟨(R Z298 u69 69),Z3764,(R Z298 u69 69),(R Z298 u69 69)⟩,Z973,Z1836,(R u101 Z2729 101)⟩,⟨⟨Z496,Z3926,Z496,Z496⟩,(R u7 Z1149 7),Z2057,Z2911⟩,⟨⟨Z637,Z4042,Z637,Z637⟩,Z1373,Z2266,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z840 65),(R u30 Z1608 30),(R u50 Z2554 50)⟩,⟨⟨(R u71 Z361 71),Z3823,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1002,Z1870,Z2788⟩,⟨⟨Z535,Z3956,Z535,Z535⟩,Z1194,(R Z2138 u58 58),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z696,Z4075,Z696,Z696⟩,Z1422,(R (R Z2325 u105 105) u125 125),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z904,(R Z1658 u94 94),(R Z2643 u113 113)⟩,⟨⟨Z410,Z3854,Z410,Z410⟩,Z1054,(R u101 Z1933 101),Z2829⟩,⟨⟨Z567,Z3988,Z567,Z567⟩,Z1220,Z2214,Z3096⟩,⟨⟨(R u71 Z733 71),Z4110,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1440,Z2368,Z3432⟩⟩,⟨⟨⟨Z186,Z3716,Z186,Z186⟩,Z945,Z1756,Z2679⟩,⟨⟨Z472,Z3885,Z472,Z472⟩,Z1112,Z2022,(R Z2884 u64 64)⟩,⟨⟨Z591,(R Z4020 u26 26),Z591,Z591⟩,(R u122 Z1329 122),Z2238,(R u63 Z3231 63)⟩,⟨⟨Z771,Z4142,Z771,Z771⟩,(R u30 Z1510 30),Z2415,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R u65 Z23 65),(R u65 Z23 65)⟩,Z799,Z1580,Z2485⟩,⟨⟨(R u71 Z321 71),Z3780,(R u71 Z321 71),(R u71 Z321 71)⟩,Z980,Z1843,Z2753⟩,⟨⟨Z503,(R Z3934 u60 60),Z503,Z503⟩,(R u71 Z1167 71),(R u57 Z2067 57),(R u57 Z2922 57)⟩,⟨⟨(R Z651 u69 69),(R Z4047 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1389 u89 89) u123 123),Z2270,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,Z864,(R u30 Z1620 30),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u71 Z365 71),Z3827,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1018,(R u101 Z1891 101),(R Z2800 u114 114)⟩,⟨⟨Z544,Z3963,Z544,Z544⟩,Z1201,(R Z2143 u58 58),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z703 u94 94),Z4084,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1426,Z2333,Z3384⟩⟩,⟨⟨⟨Z158,Z3670,Z158,Z158⟩,(R Z915 u114 114),(R u37 (R u1 Z1678 1) 37),Z2647⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3873,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1064,(R u101 Z1940 101),(R Z2853 u127 127)⟩,⟨⟨Z572,Z3994,Z572,Z572⟩,Z1224,(R (R Z2220 u105 105) u123 123),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z742 71),Z4117,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1445,Z2378,Z3437⟩⟩,⟨⟨⟨Z190,Z3722,Z190,Z190⟩,Z952,Z1773,Z2683⟩,⟨⟨Z480,Z3897,Z480,Z480⟩,(R Z1124 u94 94),Z2028,Z2888⟩,⟨⟨Z596,(R Z4024 u26 26),Z596,Z596⟩,Z1341,Z2254,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z776,Z4149,Z776,Z776⟩,(R u30 (R Z1521 u26 26) 30),Z2435,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3601,(R u65 Z32 65),(R u65 Z32 65)⟩,Z803,Z1585,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3786,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z992,Z1853,(R u50 Z2760 50)⟩,⟨⟨Z520,Z3944,Z520,Z520⟩,(R u71 Z1174 71),Z2086,(R u57 Z2926 57)⟩,⟨⟨Z674,(R Z4062 u60 60),Z674,Z674⟩,(R (R Z1393 u89 89) u123 123),Z2274,Z3323⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,(R u50 Z877 50),Z1639,Z2615⟩,⟨⟨(R u71 Z369 71),Z3831,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1022,(R u101 Z1901 101),Z2806⟩,⟨⟨Z548,Z3975,Z548,Z548⟩,Z1206,Z2174,(R u57 Z3015 57)⟩,⟨⟨(R u7 Z713 7),Z4094,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1430,Z2342,Z3390⟩⟩,⟨⟨⟨Z178,Z3696,Z178,Z178⟩,Z922,Z1723,Z2653⟩,⟨⟨Z447,Z3877,Z447,Z447⟩,Z1076,(R u37 (R u7 Z1971 7) 37),Z2859⟩,⟨⟨Z578,(R Z3999 u26 26),Z578,Z578⟩,Z1228,Z2224,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u71 Z749 71),Z4129,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1487,Z2383,Z3449⟩⟩,⟨⟨⟨Z285,Z3754,Z285,Z285⟩,Z961,Z1799,Z2693⟩,⟨⟨Z484,Z3909,Z484,Z484⟩,Z1129,Z2033,Z2898⟩,⟨⟨Z611,(R Z4029 u26 26),Z611,Z611⟩,Z1358,Z2258,Z3303⟩,⟨⟨Z780,Z4160,Z780,Z780⟩,Z1558,(R Z2460 u64 64),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z823 1),(R Z1604 u127 127),(R u50 Z2547 50)⟩,⟨⟨(R u7 Z341 7),Z3792,(R u7 Z341 7),(R u7 Z341 7)⟩,Z996,Z1866,Z2768⟩,⟨⟨Z526,Z3951,Z526,Z526⟩,Z1183,Z2126,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z687,Z4070,Z687,Z687⟩,Z1402,Z2299,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3656,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z892,(R Z1654 u94 94),Z2630⟩,⟨⟨(R u1 Z389 1),Z3837,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1047 u5 5),(R u37 Z1908 37),(R u63 Z2815 63)⟩,⟨⟨Z558,(R Z3981 u26 26),Z558,Z558⟩,Z1213,Z2195,(R u122 Z3092 122)⟩,⟨⟨(R u7 Z722 7),Z4099,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1435,Z2348,Z3424⟩⟩,⟨⟨⟨Z182,Z3710,Z182,Z182⟩,Z935,(R u50 Z1729 50),(R u50 Z2660 50)⟩,⟨⟨(R Z461 u26 26),Z3881,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1099,(R u101 (R u71 Z1997 71) 101),Z2875⟩,⟨⟨Z582,Z4015,Z582,Z582⟩,(R u57 Z1250 57),Z2230,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z764,Z4136,Z764,Z764⟩,(R (R Z1497 u94 94) u125 125),(R u63 Z2394 63),Z3479⟩⟩,⟨⟨⟨Z292,Z3760,Z292,Z292⟩,Z969,Z1818,(R Z2699 u114 114)⟩,⟨⟨Z491,Z3920,Z491,Z491⟩,(R u7 Z1143 7),Z2051,Z2907⟩,⟨⟨Z628,Z4035,Z628,Z628⟩,Z1365,Z2262,Z3308⟩,⟨Z788,(R u63 Z1563 63),Z2472,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,Z796,(R u63 Z1571 63),Z2482⟩,⟨⟨(R u7 Z305 7),Z3775,(R u7 Z305 7),(R u7 Z305 7)⟩,Z974,Z1839,(R u101 Z2736 101)⟩,⟨⟨Z497,Z3930,Z497,Z497⟩,(R u71 Z1161 71),Z2058,(R u57 Z2919 57)⟩,⟨⟨Z641,Z4043,Z641,Z641⟩,Z1375,Z2267,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z843 65),(R u30 Z1609 30),(R u50 Z2560 50)⟩,⟨⟨(R u71 Z362 71),Z3824,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1004,(R u37 (R Z1888 u5 5) 37),Z2794⟩,⟨⟨Z538,(R Z3957 u60 60),Z538,Z538⟩,Z1195,(R Z2140 u58 58),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R Z699 u94 94),(R Z4076 u60 60),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1423,Z2329,Z3353⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,Z907,(R u37 (R u1 Z1666 1) 37),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z415 65),Z3861,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1056,(R u101 Z1934 101),Z2833⟩,⟨⟨Z569,Z3990,Z569,Z569⟩,Z1221,(R (R Z2217 u105 105) u123 123),Z3097⟩,⟨⟨(R u71 Z736 71),(R Z4111 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1441,Z2370,Z3433⟩⟩,⟨⟨⟨Z187,Z3718,Z187,Z187⟩,Z947,(R Z1762 u114 114),Z2680⟩,⟨⟨Z473,Z3886,Z473,Z473⟩,Z1115,Z2023,(R Z2885 u64 64)⟩,⟨⟨Z592,(R Z4021 u26 26),Z592,Z592⟩,(R u122 Z1330 122),Z2241,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z773,Z4143,Z773,Z773⟩,(R u30 Z1515 30),(R Z2432 u127 127),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,Z800,Z1581,Z2486⟩,⟨⟨(R u71 Z327 71),Z3782,(R u71 Z327 71),(R u71 Z327 71)⟩,Z984,Z1844,(R u50 Z2754 50)⟩,⟨⟨Z512,Z3936,Z512,Z512⟩,(R u71 Z1169 71),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨Z652,Z4048,Z652,Z652⟩,(R (R Z1390 u89 89) u123 123),Z2271,Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,Z865,(R Z1631 u64 64),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u71 Z366 71),Z3828,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1019,(R u101 Z1892 101),(R Z2801 u114 114)⟩,⟨⟨Z545,Z3968,Z545,Z545⟩,Z1202,(R u122 Z2159 122),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R Z704 u94 94),Z4086,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1427,Z2335,Z3385⟩⟩,⟨⟨⟨Z160,Z3689,Z160,Z160⟩,Z917,(R u101 (R u65 Z1692 65) 101),(R u50 Z2648 50)⟩,⟨⟨Z440,Z3874,Z440,Z440⟩,Z1067,(R u101 Z1941 101),(R Z2856 u127 127)⟩,⟨⟨Z573,Z3995,Z573,Z573⟩,Z1225,(R Z2221 u123 123),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z745 71),Z4119,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1447,Z2380,Z3439⟩⟩,⟨⟨⟨Z191,Z3724,Z191,Z191⟩,Z954,Z1787,Z2690⟩,⟨⟨Z481,(R Z3903 u26 26),Z481,Z481⟩,(R Z1126 u94 94),Z2029,Z2889⟩,⟨⟨Z597,(R Z4025 u26 26),Z597,Z597⟩,Z1346,Z2255,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z777,(R Z4150 u60 60),Z777,Z777⟩,(R u30 (R Z1525 u26 26) 30),Z2440,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3602,(R u65 Z33 65),(R u65 Z33 65)⟩,Z804,Z1590,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z334,Z3787,Z334,Z334⟩,Z993,Z1862,(R u50 Z2764 50)⟩,⟨⟨Z522,Z3945,Z522,Z522⟩,(R u71 Z1175 71),Z2117,(R u57 Z2927 57)⟩,⟨⟨Z680,Z4066,Z680,Z680⟩,Z1394,Z2275,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3652,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u50 Z880 50),Z1641,Z2616⟩,⟨⟨(R u71 Z370 71),Z3832,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1034,(R u101 (R Z1904 u69 69) 101),(R u63 Z2808 63)⟩,⟨⟨Z549,Z3976,Z549,Z549⟩,Z1209,Z2191,(R u122 Z3089 122)⟩,⟨⟨(R u7 Z714 7),Z4096,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1431,Z2343,Z3403⟩⟩,⟨⟨⟨Z179,Z3701,Z179,Z179⟩,Z924,(R u50 Z1724 50),Z2654⟩,⟨⟨Z453,Z3878,Z453,Z453⟩,Z1077,(R u37 (R u7 Z1973 7) 37),Z2863⟩,⟨⟨Z579,Z4008,Z579,Z579⟩,Z1231,Z2225,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u71 Z751 71),Z4132,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1494 u89 89) u94 94),(R u63 Z2385 63),Z3458⟩⟩,⟨⟨⟨Z287,Z3756,Z287,Z287⟩,Z964,Z1813,(R Z2694 u114 114)⟩,⟨⟨Z488,Z3910,Z488,Z488⟩,(R u7 Z1135 7),Z2034,Z2901⟩,⟨⟨(R Z620 u5 5),(R Z4030 u26 26),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1362,Z2259,Z3305⟩,⟨⟨Z782,(R Z4162 u60 60),Z782,Z782⟩,Z1559,(R Z2461 u64 64),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z827 1),(R Z1605 u127 127),(R u50 Z2548 50)⟩,⟨⟨(R u7 Z342 7),Z3801,(R u7 Z342 7),(R u7 Z342 7)⟩,Z997,Z1867,(R u50 Z2770 50)⟩,⟨⟨Z529,Z3952,Z529,Z529⟩,Z1187,Z2128,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z689,Z4071,Z689,Z689⟩,Z1411,(R u101 Z2304 101),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3658,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z895,(R Z1655 u94 94),Z2639⟩,⟨⟨(R u1 Z395 1),Z3839,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1049 u5 5),(R u37 Z1910 37),(R u63 Z2817 63)⟩,⟨⟨Z560,Z3982,Z560,Z560⟩,Z1215,Z2201,(R u122 Z3093 122)⟩,⟨⟨(R u7 Z723 7),Z4100,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1437,Z2356,Z3425⟩⟩,⟨⟨⟨Z183,Z3712,Z183,Z183⟩,Z940,(R u50 Z1732 50),(R u50 Z2663 50)⟩,⟨⟨Z467,Z3882,Z467,Z467⟩,Z1103,(R u101 (R u71 Z1999 71) 101),(R Z2880 u64 64)⟩,⟨⟨Z583,(R Z4017 u26 26),Z583,Z583⟩,(R u57 Z1251 57),Z2232,(R u122 Z3195 122)⟩,⟨⟨Z765,(R Z4137 u60 60),Z765,Z765⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u63 Z2401 63),Z3495⟩⟩,⟨⟨⟨Z293,Z3761,Z293,Z293⟩,Z970,Z1819,Z2700⟩,⟨⟨Z492,Z3921,Z492,Z492⟩,(R u7 Z1145 7),Z2054,Z2908⟩,⟨⟨Z631,Z4036,Z631,Z631⟩,Z1366,Z2263,Z3309⟩,⟨Z790,Z1564,Z2473,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,Z797,(R u63 Z1572 63),Z2483⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3776,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z975,Z1841,(R u101 Z2742 101)⟩,⟨⟨Z499,Z3932,Z499,Z499⟩,(R u71 Z1163 71),Z2059,(R u57 Z2920 57)⟩,⟨⟨Z644,Z4045,Z644,Z644⟩,Z1384,Z2268,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z849 65),Z1611,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u71 Z363 71),Z3825,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1008,(R u101 Z1889 101),Z2795⟩,⟨⟨Z540,Z3958,Z540,Z540⟩,Z1199,(R Z2141 u58 58),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨(R Z701 u94 94),Z4077,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1424,Z2330,Z3380⟩⟩,⟨⟨⟨Z155,Z3666,Z155,Z155⟩,(R Z913 u114 114),(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z418 65),Z3866,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1058,(R u101 Z1936 101),Z2836⟩,⟨⟨Z570,Z3991,Z570,Z570⟩,Z1222,(R Z2218 u105 105),(R Z3103 u123 123)⟩,⟨⟨(R u71 Z739 71),Z4112,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1442,Z2373,Z3434⟩⟩,⟨⟨⟨Z188,Z3719,Z188,Z188⟩,Z948,(R Z1763 u114 114),Z2681⟩,⟨⟨Z477,Z3895,Z477,Z477⟩,Z1121,Z2025,Z2886⟩,⟨⟨Z593,(R Z4022 u26 26),Z593,Z593⟩,(R u122 Z1334 122),Z2251,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z774,(R Z4144 u60 60),Z774,Z774⟩,(R u30 Z1516 30),(R Z2433 u127 127),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,Z801,Z1582,Z2487⟩,⟨⟨(R u71 Z330 71),Z3783,(R u71 Z330 71),(R u71 Z330 71)⟩,Z989,Z1849,Z2755⟩,⟨⟨Z515,(R Z3942 u26 26),Z515,Z515⟩,(R u71 Z1171 71),(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨(R u30 Z664 30),Z4050,(R u30 Z664 30),(R u30 Z664 30)⟩,(R (R Z1391 u89 89) u123 123),Z2272,Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u50 Z868 50),Z1637,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u71 Z367 71),Z3829,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1020,(R u101 Z1898 101),(R Z2804 u114 114)⟩,⟨⟨Z546,Z3971,Z546,Z546⟩,Z1203,(R Z2165 u105 105),(R u57 Z3013 57)⟩,⟨⟨Z705,Z4088,Z705,Z705⟩,Z1428,Z2340,Z3386⟩⟩,⟨⟨⟨Z161,Z3690,Z161,Z161⟩,Z919,(R u101 (R u65 Z1698 65) 101),(R u50 Z2650 50)⟩,⟨⟨Z441,Z3875,Z441,Z441⟩,(R Z1072 u69 69),Z1957,(R Z2857 u127 127)⟩,⟨⟨Z574,(R Z3996 u60 60),Z574,Z574⟩,Z1226,(R (R Z2222 u105 105) u123 123),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z746 71),(R Z4126 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u30 Z1449 30),Z2381,Z3443⟩⟩,⟨⟨⟨Z247,Z3733,Z247,Z247⟩,Z956,Z1788,Z2691⟩,⟨⟨Z482,(R Z3904 u26 26),Z482,Z482⟩,(R Z1127 u94 94),Z2030,Z2894⟩,⟨⟨Z598,(R Z4026 u26 26),Z598,Z598⟩,Z1347,Z2256,(R u63 Z3237 63)⟩,⟨⟨Z778,Z4158,Z778,Z778⟩,Z1553,(R Z2456 u64 64),Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3604,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z806,Z1591,(R u50 Z2542 50)⟩,⟨⟨(R u7 Z339 7),Z3789,(R u7 Z339 7),(R u7 Z339 7)⟩,Z994,Z1864,(R u50 Z2766 50)⟩,⟨⟨Z523,Z3947,Z523,Z523⟩,Z1177,Z2118,(R u57 Z2928 57)⟩,⟨⟨Z682,Z4067,Z682,Z682⟩,Z1399,Z2276,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3653,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z885 u26 26),Z1642,Z2618⟩,⟨⟨Z386,Z3833,Z386,Z386⟩,(R Z1044 u5 5),(R u37 Z1906 37),(R u63 Z2811 63)⟩,⟨⟨Z552,(R Z3977 u60 60),Z552,Z552⟩,Z1210,Z2193,(R u122 Z3090 122)⟩,⟨⟨(R u7 Z716 7),(R Z4097 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1432,Z2345,Z3412⟩⟩,⟨⟨⟨Z180,Z3707,Z180,Z180⟩,Z926,(R u50 Z1726 50),Z2657⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,(R u30 Z1087 30),(R u37 (R u7 Z1974 7) 37),Z2866⟩,⟨⟨Z580,Z4009,Z580,Z580⟩,Z1233,Z2227,Z3158⟩,⟨⟨Z758,Z4133,Z758,Z758⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u63 Z2388 63),Z3467⟩⟩,⟨⟨⟨Z289,Z3758,Z289,Z289⟩,Z966,Z1814,(R Z2696 u114 114)⟩,⟨⟨Z489,Z3912,Z489,Z489⟩,(R u7 Z1137 7),Z2035,Z2905⟩,⟨⟨(R Z621 u5 5),(R (R Z4031 u26 26) u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1363,Z2260,Z3306⟩,⟨⟨Z785,Z4163,Z785,Z785⟩,(R u63 Z1560 63),Z2464,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z828 1),Z1606,(R u50 Z2551 50)⟩,⟨⟨(R u7 Z343 7),Z3803,(R u7 Z343 7),(R u7 Z343 7)⟩,Z999,Z1868,(R u50 Z2771 50)⟩,⟨⟨Z531,Z3953,Z531,Z531⟩,Z1189,Z2130,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z691,Z4072,Z691,Z691⟩,(R (R Z1416 u26 26) u60 60),(R u101 Z2311 101),Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3660,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z901,(R Z1656 u94 94),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z401 1),Z3840,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1050,(R u37 Z1911 37),(R u63 Z2821 63)⟩,⟨⟨Z563,Z3984,Z563,Z563⟩,Z1217,Z2203,(R u122 Z3094 122)⟩,⟨⟨(R u7 Z725 7),Z4105,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1438,Z2359,Z3427⟩⟩,⟨⟨⟨Z184,Z3713,Z184,Z184⟩,Z943,Z1749,Z2666⟩,⟨⟨Z469,Z3883,Z469,Z469⟩,Z1108,(R u101 (R u71 Z2000 71) 101),(R Z2881 u64 64)⟩,⟨⟨Z586,(R Z4018 u26 26),Z586,Z586⟩,(R Z1256 u26 26),Z2234,(R u63 Z3225 63)⟩,⟨⟨Z768,Z4138,Z768,Z768⟩,(R u30 Z1504 30),Z2404,Z3500⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3762,(R Z295 u69 69),(R Z295 u69 69)⟩,Z971,Z1825,(R u37 Z2703 37)⟩,⟨⟨Z493,Z3922,Z493,Z493⟩,(R u7 Z1146 7),Z2055,Z2909⟩,⟨⟨Z632,Z4038,Z632,Z632⟩,Z1367,Z2264,Z3310⟩,⟨Z791,Z1565,Z2474,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,Z798,Z1574,Z2484⟩,⟨⟨(R u71 Z320 71),Z3778,(R u71 Z320 71),(R u71 Z320 71)⟩,Z979,Z1842,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z500,(R Z3933 u60 60),Z500,Z500⟩,(R u71 Z1165 71),Z2061,(R u57 Z2921 57)⟩,⟨⟨(R Z647 u69 69),Z4046,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1388 u89 89),Z2269,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z859 u89 89) u113 113),(R u30 Z1617 30),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u71 Z364 71),Z3826,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1017,(R u101 Z1890 101),Z2799⟩,⟨⟨Z541,(R Z3962 u26 26),Z541,Z541⟩,Z1200,(R Z2142 u58 58),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z702 u94 94),Z4080,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1425,Z2332,Z3382⟩⟩,⟨⟨⟨Z156,Z3668,Z156,Z156⟩,(R Z914 u114 114),(R u37 (R u1 Z1677 1) 37),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z424 65),Z3868,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1060,(R u101 Z1939 101),Z2839⟩,⟨⟨Z571,Z3992,Z571,Z571⟩,Z1223,(R (R Z2219 u105 105) u123 123),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u71 Z740 71),Z4115,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1444,Z2376,Z3436⟩⟩,⟨⟨⟨Z189,Z3721,Z189,Z189⟩,Z950,Z1765,Z2682⟩,⟨⟨Z478,Z3896,Z478,Z478⟩,(R Z1123 u94 94),Z2026,Z2887⟩,⟨⟨Z595,(R Z4023 u26 26),Z595,Z595⟩,(R (R Z1335 u89 89) u94 94),Z2253,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z775,Z4145,Z775,Z775⟩,(R u30 Z1520 30),(R Z2434 u127 127),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3599,(R u65 Z31 65),(R u65 Z31 65)⟩,Z802,Z1584,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u71 Z331 71),Z3784,(R u71 Z331 71),(R u71 Z331 71)⟩,Z991,Z1852,(R u50 Z2758 50)⟩,⟨⟨Z519,Z3943,Z519,Z519⟩,(R u71 Z1172 71),(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨(R u30 Z668 30),Z4057,(R u30 Z668 30),(R u30 Z668 30)⟩,(R Z1392 u123 123),Z2273,Z3322⟩⟩,⟨⟨⟨Z87,Z3647,Z87,Z87⟩,Z876,Z1638,Z2594⟩,⟨⟨(R u71 Z368 71),Z3830,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1021,(R u101 Z1899 101),(R Z2805 u114 114)⟩,⟨⟨Z547,Z3972,Z547,Z547⟩,Z1205,Z2170,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z710 7),Z4090,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1429,Z2341,Z3388⟩⟩,⟨⟨⟨Z163,Z3691,Z163,Z163⟩,Z921,Z1712,(R u50 Z2651 50)⟩,⟨⟨Z444,Z3876,Z444,Z444⟩,(R Z1075 u69 69),(R u37 (R u7 Z1962 7) 37),(R Z2858 u127 127)⟩,⟨⟨Z577,Z3997,Z577,Z577⟩,Z1227,Z2223,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u71 Z748 71),(R Z4127 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1473,Z2382,Z3446⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3735,(R Z269 u5 5),(R Z269 u5 5)⟩,Z958,Z1791,Z2692⟩,⟨⟨Z483,Z3905,Z483,Z483⟩,(R Z1128 u94 94),Z2031,Z2896⟩,⟨⟨Z599,(R Z4027 u26 26),Z599,Z599⟩,Z1355,Z2257,Z3301⟩,⟨⟨Z779,(R Z4159 u60 60),Z779,Z779⟩,(R u63 Z1557 63),(R Z2458 u64 64),Z3519⟩⟩⟩,⟨⟨⟨⟨Z35,Z3610,Z35,Z35⟩,Z811,(R Z1603 u127 127),(R u50 Z2544 50)⟩,⟨⟨(R u7 Z340 7),Z3791,(R u7 Z340 7),(R u7 Z340 7)⟩,Z995,Z1865,Z2767⟩,⟨⟨Z525,Z3950,Z525,Z525⟩,Z1182,Z2124,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z683,Z4068,Z683,Z683⟩,Z1400,(R u37 Z2278 37),Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3654,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z891,(R Z1653 u94 94),Z2619⟩,⟨⟨Z387,Z3835,Z387,Z387⟩,(R Z1046 u5 5),(R u37 Z1907 37),Z2813⟩,⟨⟨Z557,Z3978,Z557,Z557⟩,Z1212,Z2194,(R u122 Z3091 122)⟩,⟨⟨(R u7 Z720 7),(R Z4098 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1434,Z2346,Z3417⟩⟩,⟨⟨⟨Z181,Z3708,Z181,Z181⟩,Z932,Z1727,(R u50 Z2659 50)⟩,⟨⟨Z458,Z3880,Z458,Z458⟩,(R u30 Z1094 30),(R u101 (R u71 Z1988 71) 101),Z2869⟩,⟨⟨Z581,(R Z4014 u60 60),Z581,Z581⟩,(R u57 Z1248 57),Z2228,(R u30 Z3178 30)⟩,⟨⟨Z759,Z4135,Z759,Z759⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u63 Z2392 63),Z3469⟩⟩,⟨⟨⟨Z290,Z3759,Z290,Z290⟩,Z968,Z1817,(R Z2697 u114 114)⟩,⟨⟨Z490,Z3916,Z490,Z490⟩,(R u7 Z1139 7),Z2049,Z2906⟩,⟨⟨Z626,(R Z4032 u26 26),Z626,Z626⟩,Z1364,Z2261,Z3307⟩,⟨⟨Z787,(R Z4165 u60 60),Z787,Z787⟩,(R u63 Z1562 63),Z2469,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,Z833,(R u30 Z1607 30),(R u50 Z2553 50)⟩,⟨⟨(R u7 Z344 7),Z3820,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1000,Z1869,Z2783⟩,⟨⟨Z532,Z3955,Z532,Z532⟩,Z1191,Z2135,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z693,Z4074,Z693,Z693⟩,Z1421,(R u101 Z2317 101),Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3661,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z902,Z1657,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z402 1),Z3841,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1051,(R u101 Z1932 101),(R u63 Z2824 63)⟩,⟨⟨Z564,Z3987,Z564,Z564⟩,Z1219,Z2205,Z3095⟩,⟨⟨Z728,Z4106,Z728,Z728⟩,Z1439,Z2362,Z3430⟩⟩,⟨⟨⟨Z185,Z3715,Z185,Z185⟩,Z944,Z1753,Z2678⟩,⟨⟨Z470,Z3884,Z470,Z470⟩,Z1109,Z2011,(R Z2883 u64 64)⟩,⟨⟨Z588,(R Z4019 u26 26),Z588,Z588⟩,Z1328,Z2236,(R u63 Z3229 63)⟩,⟨⟨Z769,Z4140,Z769,Z769⟩,(R u30 Z1509 30),Z2409,Z3505⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3763,(R Z296 u69 69),(R Z296 u69 69)⟩,Z972,Z1831,Z2722⟩,⟨⟨Z494,Z3924,Z494,Z494⟩,(R u7 Z1148 7),Z2056,Z2910⟩,⟨⟨Z635,Z4041,Z635,Z635⟩,Z1372,Z2265,(R Z3311 u127 127)⟩,⟨Z794,(R u63 Z1566 63),Z2476,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2275482 ok2275482)
