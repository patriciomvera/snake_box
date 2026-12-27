import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2486810 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522835) (lf 155653) (lf 155653)) (lf 123708011454623) (lf 69823216705583) (lf 123710025195735)) (node (node (lf 1433759) (lf 3408201) (lf 1433759) (lf 1433759)) (lf 96768164659336) (lf 127008023060679) (lf 130857454854310)) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 123709085556881) (lf 69826572574823)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 119311307448473) (lf 8255266875))) (node (node (node (lf 10000343173) (lf 3522845) (lf 10000343173) (lf 10000343173)) (lf 2886000675) (lf 140200551866543) (lf 6510321753)) (node (node (lf 11879456905) (lf 3375445) (lf 11879456905) (lf 11879456905)) (lf 129204361732267) (lf 114912455614601) (lf 16175145189)) (node (node (lf 118209782161559) (lf 3506557) (lf 118209782161559) (lf 118209782161559)) (lf 132503030833297) (lf 48933972369477) (lf 1144045712696983726)) (node (node (lf 121506572230797) (lf 138553901154406) (lf 121506572230797) (lf 121506572230797)) (lf 68723570860085) (lf 14967070875) (lf 140203773386943))) (node (node (node (lf 9731907717) (lf 3391797) (lf 9731907717) (lf 9731907717)) (lf 11611185315) (lf 106115691421857) (lf 6913040483)) (node (node (lf 1220629) (lf 3277151) (lf 1220629) (lf 1220629)) (lf 90673421238059478307602444) (lf 5436448837) (lf 62129722712109)) (node (node (lf 84628054252200188107194376) (lf 102265050841116) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339638464533) (lf 103366625961301253300994070) (lf 1007735)) (node (lf 4228112407) (lf 106115557187741) (lf 68725718556701) (lf 1729451533659799616))) (node (node (node (lf 9887797121270329483268) (lf 3350935) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1324087980348203042) (lf 11953940561512800755716) (lf 15369543845)) (node (node (lf 99516071190675) (lf 3424615) (lf 99516071190675) (lf 99516071190675)) (lf 3154468903) (lf 13758931085) (lf 130307900350637)) (node (node (lf 1269787) (lf 117659824472116) (lf 1269787) (lf 1269787)) (lf 93696104730989123407855654) (lf 48934106603545) (lf 1745077)) (node (lf 53330676293663) (lf 9298023808194401697964) (lf 139103053717709) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3375385) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 106115691405495) (lf 123710025162911)) (node (node (lf 2214731789) (lf 3195211) (lf 2214731789) (lf 2214731789)) (lf 127555161342088) (lf 1646665) (lf 1908841)) (node (node (lf 47830836387863) (lf 3539315) (lf 47830836387863) (lf 47830836387863)) (lf 11216124826914795126800) (lf 132505178546321) (lf 13503521126143666995246)) (node (node (lf 18143888236557) (lf 139650862661696) (lf 18143888236557) (lf 18143888236557)) (lf 104466222637226) (lf 977398781112287384) (lf 8389615709))) (node (node (node (lf 11074117765) (lf 3178789) (lf 11074117765) (lf 11074117765)) (lf 11476967587) (lf 7084410014100092207262) (lf 123710025212113)) (node (node (lf 14027202705) (lf 3490133) (lf 14027202705) (lf 14027202705)) (lf 102816082649251) (lf 7969930299079227113608) (lf 1925227)) (node (node (lf 118209782210711) (lf 3408255) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607889) (lf 12544200349672429731860) (lf 132507192107241)) (node (node (lf 121508719730837) (lf 2080894) (lf 121508719730837) (lf 121508719730837)) (lf 35738221977645) (lf 68725987057755) (lf 140203706269886))) (node (node (node (lf 13490004101) (lf 3522869) (lf 13490004101) (lf 13490004101)) (lf 12148121765) (lf 869299194305052832) (lf 6913024035)) (node (node (lf 29139004465171) (lf 3440993) (lf 29139004465171) (lf 29139004465171)) (lf 130304812884133) (lf 7315497029) (lf 68727060930661)) (node (node (lf 88520954929289) (lf 139648446742556) (lf 88520954929289) (lf 88520954929289)) (lf 11363446580124630417428) (lf 122610110881991) (lf 1007715)) (node (lf 10805829783) (lf 103916399599773) (lf 123709890978005) (lf 3195139))) (node (node (node (lf 112710479126669) (lf 3522881) (lf 112710479126669) (lf 112710479126669)) (lf 15503515811) (lf 125907571875973) (lf 57731273252903)) (node (node (lf 99516339658901) (lf 3178857) (lf 99516339658901) (lf 99516339658901)) (lf 7449600047) (lf 8707854109071898083468) (lf 132507057823917)) (node (node (lf 32437673615379) (lf 139650057355316) (lf 32437673615379) (lf 32437673615379)) (lf 93696104730988573316399126) (lf 53332287332425) (lf 8523800631)) (node (lf 53328528777233) (lf 35738356244535) (lf 9298167940976811344028) (lf 3211529)))) (node (node (node (node (lf 2483101701) (lf 3162395) (lf 2483101701) (lf 2483101701)) (lf 123705863905425) (lf 106115691372719) (lf 140202699579551)) (node (node (lf 5435957257) (lf 3342667) (lf 5435957257) (lf 5435957257)) (lf 58827026571307) (lf 57730333745221) (lf 62129454227529)) (node (node (lf 10256632915856673923090) (lf 3187075) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12953460911) (lf 1080978823225868432) (lf 132507192090799)) (node (node (lf 85835946946058649289785356) (lf 126458199326806) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 104466155389082) (lf 6241869907) (lf 139104127525053))) (node (node (node (lf 13221798021) (lf 3309863) (lf 13221798021) (lf 13221798021)) (lf 29140078338083) (lf 35738356260897) (lf 123709890961617)) (node (node (lf 1812127763) (lf 3424599) (lf 1812127763) (lf 1812127763)) (lf 1053937981860438178) (lf 8560262142083443753096) (lf 7181459499)) (node (node (lf 1253401) (lf 3244417) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 14832836821) (lf 132507057856721)) (node (lf 8117414157133615939732) (lf 68723839311917) (lf 53332555767885) (lf 8523849793))) (node (node (node (lf 13490135177) (lf 3506487) (lf 13490135177) (lf 13490135177)) (lf 15369412773) (lf 46734412161093) (lf 59930162274341)) (node (node (lf 46731190542357) (lf 3375461) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486564) (lf 7315496973) (lf 68726792429645)) (node (node (lf 119307280490633) (lf 131952938975276) (lf 119307280490633) (lf 119307280490633)) (lf 103366241058964) (lf 999917878962077846) (lf 811059)) (node (lf 12819095707) (lf 106115557138589) (lf 121510733455517) (lf 3285391))) (node (node (node (lf 112711552966797) (lf 3227973) (lf 112711552966797) (lf 112711552966797)) (lf 127005875298467) (lf 954875284611965060) (lf 108202919607636519910162470)) (node (node (lf 117110136316053) (lf 3211631) (lf 117110136316053) (lf 117110136316053)) (lf 16040468655) (lf 62128917192777) (lf 139104127590573)) (node (node (lf 102815008792731) (lf 126456051843126) (lf 102815008792731) (lf 102815008792731)) (lf 12752183446) (lf 123709622509781) (lf 13798732086115580952630)) (node (lf 53330676293649) (lf 35738356211759) (lf 53332690034775) (lf 3162383)))) (node (node (node (node (lf 2483200005) (lf 3326235) (lf 2483200005) (lf 2483200005)) (lf 8264866511433774596240) (lf 140200686117023) (lf 1843297)) (node (node (lf 10805715085) (lf 3342673) (lf 10805715085) (lf 10805715085)) (lf 58827831894059) (lf 99135754527523827993837576) (lf 132506789404873)) (node (node (lf 100615582834835) (lf 3391869) (lf 100615582834835) (lf 100615582834835)) (lf 11879686289) (lf 6107619411) (lf 140203773485287)) (node (node (lf 85837127663781805736230924) (lf 1835104) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738222026781) (lf 6376087579) (lf 8523833439))) (node (node (node (lf 40133852274697) (lf 3522861) (lf 40133852274697) (lf 40133852274697)) (lf 55528894341157) (lf 4362575905) (lf 1013431976714764448)) (node (node (lf 10134659219) (lf 3244381) (lf 10134659219) (lf 10134659219)) (lf 26941055131685) (lf 1925325) (lf 16040943787)) (node (node (lf 84628054144109948558278664) (lf 116558433779736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3959840803) (lf 990910679573102740) (lf 1085498367919587504)) (node (lf 4228128799) (lf 68723570810909) (lf 53332555702301) (lf 8389533793))) (node (node (node (lf 24740957921293) (lf 3440955) (lf 24740957921293) (lf 24740957921293)) (lf 1368103) (lf 55530236715013) (lf 13134568224772871192612)) (node (node (lf 29139004465157) (lf 3506533) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488437388) (lf 15906513101) (lf 110016382146554406048989228)) (node (node (lf 972865490711134356) (lf 100067638165556) (lf 972865490711134356) (lf 972865490711134356)) (lf 34638307581975) (lf 122060220711062) (lf 2072789)) (node (lf 14966841503) (lf 139101174472861) (lf 123709890928797) (lf 3449251))) (node (node (node (lf 385055) (lf 3227975) (lf 385055) (lf 385055)) (lf 11208532105) (lf 1630279) (lf 131407277777095)) (node (node (lf 7822230220957885309074) (lf 3408241) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819226791) (lf 123709085556937) (lf 8855504637150434525356)) (node (node (lf 120409073885339) (lf 105565599039546) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558581) (lf 123709622509721) (lf 8389615675)) (node (lf 106113677910173) (lf 69823350956063) (lf 69825364418591) (lf 3293455))))) (node (node (node (node (node (lf 141839281831940) (lf 3211543) (lf 141839281831940) (lf 141839281831940)) (lf 88521223381137) (lf 69823216672815) (lf 140202833862875)) (node (node (lf 11678236816) (lf 3457353) (lf 11678236816) (lf 11678236816)) (lf 127555161342116) (lf 14362935495) (lf 1071984270166769830)) (node (node (lf 30238247673875) (lf 3424627) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622125) (lf 132505178579089) (lf 62129856897071)) (node (node (lf 981886983952629915) (lf 131954281152576) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124558541550665770) (lf 123709622395033) (lf 8255135803))) (node (node (node (lf 11074084997) (lf 3178785) (lf 11074084997) (lf 11074084997)) (lf 6644129827) (lf 140200551866527) (lf 6510321697)) (node (node (lf 14026940553) (lf 3391829) (lf 14026940553) (lf 14026940553)) (lf 102815948431523) (lf 128107668906183) (lf 15638241481)) (node (node (lf 100615985488019) (lf 3539325) (lf 100615985488019) (lf 100615985488019)) (lf 12953460881) (lf 51132995624981) (lf 1974385)) (node (node (lf 121506840682637) (lf 139653412798566) (lf 121506840682637) (lf 121506840682637)) (lf 33539064438813) (lf 122060556427418) (lf 17114710238))) (node (node (node (lf 110510650499205) (lf 3424565) (lf 110510650499205) (lf 110510650499205)) (lf 12148056227) (lf 869299194305052832) (lf 7181475939)) (node (node (lf 15944596496403) (lf 3318163) (lf 15944596496403) (lf 15944596496403)) (lf 130303739125925) (lf 6241787981) (lf 68726792478821)) (node (node (lf 88520954929301) (lf 105563585773596) (lf 88520954929301) (lf 88520954929301)) (lf 93089501971846011145191444) (lf 103367511432038939215151126) (lf 974947)) (node (lf 6375596055) (lf 139101174472891) (lf 68725718491165) (lf 1729450434148171840))) (node (node (node (lf 86321394720901) (lf 3375425) (lf 86321394720901) (lf 86321394720901)) (lf 1324114368627269666) (lf 117111747322053) (lf 1062977070777794724)) (node (node (lf 117108257235091) (lf 3457383) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 15906611405) (lf 139104127639725)) (node (node (lf 32437673631771) (lf 131953475846196) (lf 32437673631771) (lf 32437673631771)) (lf 93696104730989123407855638) (lf 53332287348809) (lf 138553767657652)) (node (lf 18143888220177) (lf 9298023808194401697948) (lf 121510330736797) (lf 3522821)))) (node (node (node (node (lf 10872832132) (lf 3408153) (lf 10872832132) (lf 10872832132)) (lf 123705863938193) (lf 106115691405487) (lf 140202833862815)) (node (node (lf 3288473613) (lf 3244363) (lf 3288473613) (lf 3288473613)) (lf 127555161325704) (lf 40136939708425) (lf 62129454243941)) (node (node (lf 47832447000599) (lf 3228023) (lf 47832447000599) (lf 47832447000599)) (lf 11879702701) (lf 132506252353681) (lf 13503584177088541573166)) (node (node (lf 15944730714125) (lf 117661166649416) (lf 15944730714125) (lf 15944730714125)) (lf 104466222637210) (lf 1008925627771322520) (lf 14020088513050138345532))) (node (node (node (lf 13221601413) (lf 3227941) (lf 13221601413) (lf 13221601413)) (lf 11476983971) (lf 9371810785588483047582) (lf 123710025212065)) (node (node (lf 7674638256168252833928) (lf 3539285) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167055019) (lf 8560226109437932765320) (lf 7449976939)) (node (node (lf 819742003801809042) (lf 3441023) (lf 819742003801809042) (lf 819742003801809042)) (lf 3691421747) (lf 12544182333624451366932) (lf 132507192107217)) (node (node (lf 121508719730829) (lf 139654889193596) (lf 121508719730829) (lf 121508719730829)) (lf 35738221977629) (lf 68725718605909) (lf 140203706269886))) (node (node (node (lf 10268844169) (lf 3359031) (lf 10268844169) (lf 10268844169)) (lf 11611185285) (lf 106115624206496) (lf 1876069)) (node (node (lf 46732801122323) (lf 3490145) (lf 46732801122323) (lf 46732801122323)) (lf 130303739076749) (lf 5167947789) (lf 62129722662989)) (node (node (lf 119307817394327) (lf 98967589650476) (lf 119307817394327) (lf 119307817394327)) (lf 11363464594523139899412) (lf 122610110881943) (lf 1007699)) (node (lf 12819112095) (lf 139100906021037) (lf 139103322218715) (lf 3227907))) (node (node (node (lf 112711552868493) (lf 3547567) (lf 112711552868493) (lf 112711552868493)) (lf 12282355879) (lf 117111747289221) (lf 61029808365607)) (node (node (lf 117108525703317) (lf 3359083) (lf 117108525703317) (lf 117108525703317)) (lf 11879702699) (lf 1712209) (lf 139104396091597)) (node (node (lf 10404368998033204142098) (lf 102266795671606) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 53332287332377) (lf 7986798679)) (node (lf 53330676293661) (lf 35738356244527) (lf 9298154428528259072156) (lf 3326217)))) (node (node (node (node (lf 4630585349) (lf 3195163) (lf 4630585349) (lf 4630585349)) (lf 123708011454617) (lf 106115691372703) (lf 1008928926708973726)) (node (node (lf 3288604689) (lf 3440973) (lf 3288604689) (lf 3288604689)) (lf 32438613270563) (lf 57729259970569) (lf 1621357445551784008)) (node (node (lf 10256777031044749778962) (lf 3219847) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16174686383) (lf 5839167571) (lf 140203907735783)) (node (node (lf 85837127663781805736280084) (lf 131955757547606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 8255152219) (lf 139104060407996))) (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357404707) (lf 4362592317) (lf 123709890896033)) (node (node (lf 5570224147) (lf 3473751) (lf 5570224147) (lf 5570224147)) (lf 1053944579064430763) (lf 876621) (lf 109412288176133265261609002)) (node (node (lf 31337759285257) (lf 98966247473176) (lf 31337759285257) (lf 31337759285257)) (lf 3959873587) (lf 14564368533) (lf 132507057856689)) (node (lf 8117414157133615939724) (lf 68723839311901) (lf 68725987057749) (lf 8523751521))) (node (node (node (lf 900803498022609028) (lf 3522871) (lf 900803498022609028) (lf 900803498022609028)) (lf 15369281669) (lf 55530505183301) (lf 13134568226422340206660)) (node (node (lf 29138736029701) (lf 3391845) (lf 29138736029701) (lf 29138736029701)) (lf 8707655931444491223180) (lf 100344827939109294114897932) (lf 68726792429613)) (node (node (lf 119307817394313) (lf 1409068) (lf 119307817394313) (lf 119307817394313)) (lf 1499191) (lf 122060287959190) (lf 679987)) (node (lf 14966579355) (lf 139101174472885) (lf 139103053766813) (lf 3293443))) (node (node (node (lf 918820095555379332) (lf 3260741) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875364007) (lf 1026932878649892996) (lf 108203214755541699262988326)) (node (node (lf 99516339626117) (lf 3285391) (lf 99516339626117) (lf 99516339626117)) (lf 11745452199) (lf 53331750363153) (lf 130307497500845)) (node (node (lf 120407194837147) (lf 131953610063926) (lf 120407194837147) (lf 120407194837147)) (lf 12282282134) (lf 119311441764553) (lf 8523849851)) (node (lf 87046200935750735069642768) (lf 35738356211743) (lf 69825498701911) (lf 3211535)))) (node (node (node (node (lf 4630683653) (lf 3375389) (lf 4630683653) (lf 4630683653)) (lf 1335331) (lf 105015911309487) (lf 53332690051105)) (node (node (lf 11879456909) (lf 3227987) (lf 11879456909) (lf 11879456909)) (lf 58827831861283) (lf 99135754527527676485877768) (lf 16175145191)) (node (node (lf 118207768879251) (lf 3416479) (lf 118207768879251) (lf 118207768879251)) (lf 16174686381) (lf 5839151123) (lf 140203773452463)) (node (node (lf 88521223397525) (lf 139653010145376) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311931) (lf 6107586587) (lf 8523735135))) (node (node (node (lf 1188963496839159812) (lf 3178801) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 55528357404677) (lf 4362477601) (lf 1013431976714698912)) (node (node (lf 10403094675) (lf 3277149) (lf 10403094675) (lf 10403094675)) (lf 24741897609229) (lf 1925339) (lf 130857723322538)) (node (node (lf 84628054252200188107210772) (lf 1245208) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1482805) (lf 1761367) (lf 1085498367919390896)) (node (lf 2080595991) (lf 68723570745373) (lf 68725987057693) (lf 8389533761))) (node (node (node (lf 24740957888517) (lf 3473723) (lf 24740957888517) (lf 24740957888517)) (lf 30239724199971) (lf 55531042086981) (lf 13134568226422339960868)) (node (node (lf 46732801187861) (lf 3539301) (lf 46732801187861) (lf 46732801187861)) (lf 1433647) (lf 14027432077) (lf 132507057873125)) (node (node (lf 972861642219094152) (lf 102266661453876) (lf 972861642219094152) (lf 972861642219094152)) (lf 65425170161687) (lf 1777753) (lf 2072757)) (node (lf 1318945) (lf 103915996946589) (lf 139103322218701) (lf 3457285))) (node (node (node (lf 148437157003280) (lf 3260743) (lf 148437157003280) (lf 148437157003280)) (lf 15637733541) (lf 56630687899719) (lf 128108608413863)) (node (node (lf 7822230218758660702340) (lf 3457393) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452263) (lf 132505178579145) (lf 9298226494919463764140)) (node (node (lf 120407194820755) (lf 1523770) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813337) (lf 119311441666201) (lf 8523833451)) (node (lf 123705863954589) (lf 34638576148527) (lf 12913153249393756520478) (lf 3326223))))) (node (node (node (node (node (lf 1204357) (lf 3277079) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 96114251527134608856825886) (lf 123710025195679)) (node (node (lf 1187857) (lf 3490121) (lf 1187857) (lf 1187857)) (lf 1044931881714614408) (lf 15436677319) (lf 127558852591782)) (node (node (lf 47830433718291) (lf 3473779) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605713) (lf 132506252353737) (lf 69826438324327)) (node (node (lf 981886983952621714) (lf 1572928) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124558541550665754) (lf 1008925627905638600) (lf 114248139091603012690067514))) (node (node (node (lf 13221568645) (lf 3359011) (lf 13221568645) (lf 13221568645)) (lf 87650737709102135901454371) (lf 140200551833775) (lf 106389051217826615441096736)) (node (node (lf 11879587985) (lf 3424597) (lf 11879587985) (lf 11879587985)) (lf 129204227498147) (lf 128107668971721) (lf 16175145161)) (node (node (lf 118208171532435) (lf 3359103) (lf 118208171532435) (lf 118208171532435)) (lf 16174817457) (lf 51132995510293) (lf 7584211053)) (node (node (lf 103914386137229) (lf 1966192) (lf 103914386137229) (lf 103914386137229)) (lf 68723570860077) (lf 1810525) (lf 17114710206))) (node (node (node (lf 10268778629) (lf 3473717) (lf 10268778629) (lf 10268778629)) (lf 15369281699) (lf 106115624304816) (lf 6778806307)) (node (node (lf 29138736029715) (lf 3342687) (lf 29138736029715) (lf 29138736029715)) (lf 130304812884139) (lf 7315529805) (lf 59930565189677)) (node (node (lf 84122774184073) (lf 1277980) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608782372) (lf 103367511405016791359471638) (lf 974931)) (node (lf 6375858207) (lf 103916399665325) (lf 105180088500219139439820828) (lf 3162371))) (node (node (node (lf 95117487743109) (lf 3408193) (lf 95117487743109) (lf 95117487743109)) (lf 11745419427) (lf 112713432342661) (lf 1892455)) (node (node (lf 99516339626131) (lf 3506535) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 14832738445) (lf 139104396091621)) (node (node (lf 32437539397651) (lf 1474612) (lf 32437539397651) (lf 32437539397651)) (lf 93696104703966975552176150) (lf 53332287348761) (lf 8523800679)) (node (lf 35736342732825) (lf 9298010295745849426076) (lf 139103053652125) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3490073) (lf 1089541) (lf 1089541)) (lf 123708011454621) (lf 106115691405471) (lf 140202699612375)) (node (node (lf 2214731785) (lf 3260747) (lf 2214731785) (lf 2214731785)) (lf 1400875) (lf 44535120453641) (lf 57731273498697)) (node (node (lf 47832446984211) (lf 3252619) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783085) (lf 1080987069898653896) (lf 132507192090855)) (node (node (lf 51129237069845) (lf 1638472) (lf 51129237069845) (lf 51129237069845)) (lf 855787295844155546) (lf 1794139) (lf 16980484317))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (lf 93469629776035) (lf 9371806279240076607646) (lf 123710025179345)) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (lf 129205167022243) (lf 8560262138234951729288) (lf 7315742763)) (node (node (lf 963857191877664914) (lf 3473791) (lf 963857191877664914) (lf 963857191877664914)) (lf 3959857203) (lf 12544200348022960848916) (lf 132507192107185)) (node (lf 6936696433977169445004) (lf 68723839311925) (lf 51133398294557) (lf 8523849841))) (node (node (node (lf 110511187435657) (lf 3408183) (lf 110511187435657) (lf 110511187435657)) (lf 15369347237) (lf 106115489988768) (lf 57731139264581)) (node (node (lf 15944596496389) (lf 3514795) (lf 15944596496389) (lf 15944596496389)) (lf 130304812884109) (lf 7315628109) (lf 62129722662957)) (node (node (lf 119307280507017) (lf 102266124582956) (lf 119307280507017) (lf 119307280507017)) (lf 11363464596172608667668) (lf 122609976533143) (lf 1007667)) (node (lf 14966595743) (lf 139100906021021) (lf 123709890977949) (lf 3252619))) (node (node (node (lf 95118293049477) (lf 3178821) (lf 95118293049477) (lf 95118293049477)) (lf 15503581351) (lf 125908377182341) (lf 108203214782563847118798918)) (node (node (lf 99516071190661) (lf 3441003) (lf 99516071190661) (lf 99516071190661)) (lf 11879702695) (lf 53331750395977) (lf 139104396091565)) (node (node (lf 10404369013426501148690) (lf 105565330604086) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104465886920854) (lf 48933972287513) (lf 7986798647)) (node (lf 35736342700049) (lf 35738356244511) (lf 9298167940976408625308) (lf 3178765)))) (node (node (node (node (lf 2483134469) (lf 3244315) (lf 2483134469) (lf 2483134469)) (lf 123708011454609) (lf 140200686117047) (lf 1144037465621479582)) (node (node (lf 5436088337) (lf 3457357) (lf 5436088337) (lf 5436088337)) (lf 58827831877675) (lf 99135754527527676485877828) (lf 132506789404901)) (node (node (lf 10256777044239291965458) (lf 3277179) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 132504104607919) (lf 6107603027) (lf 132507192058031)) (node (node (lf 85837127663781805736280076) (lf 1753174) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738222026805) (lf 6241869851) (lf 2089087))) (node (node (node (lf 1122313) (lf 3440941) (lf 1122313) (lf 1122313)) (lf 55528894275619) (lf 4362592313) (lf 123709622460577)) (node (node (lf 5570256915) (lf 3490135) (lf 5570256915) (lf 5570256915)) (lf 1053944579064422562) (lf 181426532859980) (lf 16040960235)) (node (node (lf 48930482233353) (lf 100065759117336) (lf 48930482233353) (lf 48930482233353)) (lf 3691405347) (lf 121510330671253) (lf 132507057660081)) (node (lf 8117414157133615890572) (lf 33538661785629) (lf 53332555767837) (lf 8523751489))) (node (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (lf 99517413499013) (lf 55531042054213) (lf 13134568226422340206628)) (node (node (lf 46730922074117) (lf 3424613) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488486540) (lf 14027432133) (lf 59930162339885)) (node (node (lf 720660063086346376) (lf 138550008840236) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638441930791) (lf 118761685827734) (lf 13651140118577370775602)) (node (lf 12819095703) (lf 106115557073053) (lf 123709890928845) (lf 3326211))) (node (node (node (lf 918828891648401540) (lf 3162439) (lf 918828891648401540) (lf 918828891648401540)) (lf 1035927981531652258) (lf 1026937276696404100) (lf 108203214782563847118569510)) (node (node (lf 117108525670533) (lf 3309935) (lf 117108525670533) (lf 117108525670533)) (lf 12819226795) (lf 62127843385361) (lf 139104127393965)) (node (node (lf 102814874558611) (lf 1490998) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 119311441764505) (lf 8389615723)) (node (lf 87046201075363972919820304) (lf 69823350956087) (lf 53332690001951) (lf 3244303)))) (node (node (node (node (lf 4630814725) (lf 3440925) (lf 4630814725) (lf 4630814725)) (lf 2617548835) (lf 105015911309471) (lf 6510338129)) (node (node (lf 14026940557) (lf 3277139) (lf 14026940557) (lf 14026940557)) (lf 10994736874783114616866) (lf 99135754527527676485861384) (lf 15638257865)) (node (node (lf 100615985504407) (lf 3441021) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766673) (lf 12470404365078758055954) (lf 1080995317913796782)) (node (node (lf 121506840682651) (lf 1867876) (lf 121506840682651) (lf 121506840682651)) (lf 33539064504365) (lf 14967087323) (lf 8523604031))) (node (node (node (lf 1188989885118226436) (lf 3211569) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 55528894275589) (lf 96716463925156082222497824) (lf 1013431976446263456)) (node (node (lf 10403111059) (lf 3211615) (lf 10403111059) (lf 10403111059)) (lf 90673421238059478307651620) (lf 15705260236) (lf 1941613)) (node (node (lf 84628054252196339615170568) (lf 94568469331996) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 31339638579237) (lf 48934106488855) (lf 1085498367650955440)) (node (lf 4228112411) (lf 106115557187765) (lf 68725718556749) (lf 8389402689))) (node (node (node (lf 42334217805837) (lf 3522875) (lf 42334217805837) (lf 42334217805837)) (lf 56628540137507) (lf 55531042021381) (lf 15906676901)) (node (node (lf 46732801122309) (lf 3359079) (lf 46732801122309) (lf 46732801122309)) (lf 3288719403) (lf 14832738501) (lf 139104396091627)) (node (node (lf 972865490711134344) (lf 105565196386356) (lf 972865490711134344) (lf 972865490711134344)) (lf 65424633159703) (lf 53332287348821) (lf 1876181)) (node (lf 18144022470681) (lf 139100905906333) (lf 123709890863261) (lf 3482023))) (node (node (node (lf 1302673) (lf 3342663) (lf 1302673) (lf 1302673)) (lf 11879637129) (lf 179226167279687) (lf 131407143297191)) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040583343) (lf 114912724066449) (lf 1957999)) (node (node (lf 120409073901723) (lf 138550948364346) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 123709622493385) (lf 8523833435)) (node (lf 106113677910169) (lf 34638576148511) (lf 12913288357932669026334) (lf 3358995))))) (node (node (node (node (node (lf 1335429) (lf 3326231) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 96114251522628260181950494) (lf 140202833862871)) (node (node (lf 1140957193) (lf 3162443) (lf 1140957193) (lf 1140957193)) (lf 127554490237064) (lf 15436792007) (lf 130857387475110)) (node (node (lf 30238650343447) (lf 3506547) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446957) (lf 123709085524113) (lf 69826438291503)) (node (node (lf 1286173) (lf 138551351017536) (lf 1286173) (lf 1286173)) (lf 94905178115550791936065562) (lf 1008925627905638552) (lf 2072701))) (node (node (node (lf 10000375941) (lf 3522851) (lf 10000375941) (lf 10000375941)) (lf 11208532131) (lf 140200551833759) (lf 123710025212121)) (node (node (lf 14027071633) (lf 3473749) (lf 14027071633) (lf 14027071633)) (lf 129205167038635) (lf 8560262142083443769540) (lf 1080992019110461640)) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (lf 16174686353) (lf 12544200349672429731908) (lf 111225344864161882050265136)) (node (node (lf 121506572181645) (lf 2064508) (lf 121506572181645) (lf 121506572181645)) (lf 68723570860061) (lf 53332555817045) (lf 17114579134))) (node (node (node (lf 110511187370117) (lf 3506485) (lf 110511187370117) (lf 110511187370117)) (lf 99517413499043) (lf 106115624304800) (lf 7181492323)) (node (node (lf 46730922074131) (lf 3408225) (lf 46730922074131) (lf 46730922074131)) (lf 103915460010125) (lf 6241755205) (lf 68726792478765)) (node (node (lf 119307280507029) (lf 138548935098396) (lf 119307280507029) (lf 119307280507029)) (lf 11363464596172608782356) (lf 103367511432038939215052822) (lf 974899)) (node (lf 10805829787) (lf 103916399665309) (lf 105181121531399715726917660) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 3440961) (lf 95118293082253) (lf 95118293082253)) (lf 12282290339) (lf 117111478853765) (lf 57731273482279)) (node (node (lf 86321931657349) (lf 3539303) (lf 86321931657349) (lf 86321931657349)) (lf 7449468967) (lf 15906480269) (lf 132507057823949)) (node (node (lf 50031738724379) (lf 138550545711156) (lf 50031738724379) (lf 50031738724379)) (lf 93696104730989123407757334) (lf 48934106505241) (lf 8523800663)) (node (lf 53328528777241) (lf 1564735) (lf 8265136760400524181660) (lf 3178761)))) (node (node (node (node (lf 872488965) (lf 3522841) (lf 872488965) (lf 872488965)) (lf 106113677861009) (lf 140200686117051) (lf 122610245099679)) (node (node (lf 3288473609) (lf 3293515) (lf 3288473609) (lf 3288473609)) (lf 32438747504683) (lf 57729259986953) (lf 62129454243913)) (node (node (lf 47832447049751) (lf 3449251) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849709) (lf 1008921229187940496) (lf 140203907735787)) (node (node (lf 51129505521677) (lf 1736788) (lf 51129505521677) (lf 51129505521677)) (lf 103366643761306) (lf 6376104027) (lf 16980484285))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13221666949) (lf 13221666949)) (lf 1351717) (lf 1581121) (lf 123710025113761)) (node (node (lf 1543675923) (lf 3408215) (lf 1543675923) (lf 1543675923)) (lf 837765199746654370) (lf 8560262142083443769480) (lf 7449960491)) (node (node (lf 963870386419851410) (lf 3211649) (lf 963870386419851410) (lf 963870386419851410)) (lf 3557187619) (lf 12544200349672429617172) (lf 132507191877809)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 68725718605853) (lf 8523849825))) (node (node (node (lf 13490069641) (lf 3473719) (lf 13490069641) (lf 13490069641)) (lf 12148056197) (lf 1613893) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3539297) (lf 29139004497941) (lf 29139004497941)) (lf 6936768500368374268044) (lf 6241755149) (lf 68727060930605)) (node (node (lf 88520954912905) (lf 105564659515436) (lf 88520954912905) (lf 88520954912905)) (lf 12685058213) (lf 122060287959238) (lf 811091)) (node (lf 10671579287) (lf 106115557138605) (lf 139103053766869) (lf 3260675))) (node (node (node (lf 112710479093893) (lf 3195205) (lf 112710479093893) (lf 112710479093893)) (lf 15503646887) (lf 1026937276964864197) (lf 108203214782563847118798886)) (node (node (lf 117108257235077) (lf 3309933) (lf 117108257235077) (lf 117108257235077)) (lf 12819243183) (lf 62127843418185) (lf 132507057627309)) (node (node (lf 87421711769747) (lf 117659958689846) (lf 87421711769747) (lf 87421711769747)) (lf 12752183462) (lf 53332287234073) (lf 7986667575)) (node (lf 53330676293657) (lf 69823350956091) (lf 1826911) (lf 3244301)))) (node (node (node (node (lf 4630618117) (lf 3277083) (lf 4630618117) (lf 4630618117)) (lf 7084274890716363292816) (lf 140200686117039) (lf 1144036915530088606)) (node (node (lf 9731940489) (lf 3178833) (lf 9731940489) (lf 9731940489)) (lf 32438747488291) (lf 99135164195684672269221896) (lf 15638257893)) (node (node (lf 87421443301523) (lf 3375485) (lf 87421443301523) (lf 87421443301523)) (lf 12953460909) (lf 5704933395) (lf 140203907735727)) (node (node (lf 85837127663780156267462668) (lf 139652339056726) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35738222026797) (lf 8255168603) (lf 8523833455))) (node (node (node (lf 40133852209157) (lf 3457325) (lf 40133852209157) (lf 40133852209157)) (lf 29140078338053) (lf 4362592289) (lf 1013431976714764496)) (node (node (lf 82814444134824463330082835) (lf 3539287) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1417261) (lf 1794253) (lf 15906726059)) (node (node (lf 84626873552489231146975240) (lf 105563317338136) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3691405331) (lf 14832803989) (lf 1085498367919587536)) (node (lf 2214846491) (lf 68723570810925) (lf 68725987057741) (lf 8523620417))) (node (node (node (lf 24740152582149) (lf 3391803) (lf 24740152582149) (lf 24740152582149)) (lf 8412526040113556504708) (lf 46734143692805) (lf 13134550210374361710628)) (node (node (lf 46732801155093) (lf 3457381) (lf 46732801155093) (lf 46732801155093)) (lf 8707709974640019669132) (lf 14832771277) (lf 68726792233005)) (node (node (lf 7969714099905612644488) (lf 139649520484396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772698647) (lf 999917878962077846) (lf 2072805)) (node (lf 14966579351) (lf 139101174472877) (lf 139103322218709) (lf 3350935))) (node (node (node (lf 918828892453707908) (lf 3211591) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879637157) (lf 1026937276964839556) (lf 108203214782563297027211302)) (node (node (lf 7822122132367603810436) (lf 3342703) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 12396716473473078755344) (lf 9298240007368016167116)) (node (node (lf 120407060603027) (lf 138550679928886) (lf 120407060603027) (lf 120407060603027)) (lf 104465886920854) (lf 123709622509769) (lf 8389615707)) (node (lf 88521357631641) (lf 69823350956079) (lf 69825364451415) (lf 3260687)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3490077) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2885984291) (lf 140200551866551) (lf 6510338081)) (node (node (lf 10805715081) (lf 3342675) (lf 10805715081) (lf 10805715081)) (lf 102816082665643) (lf 119311039013063) (lf 132506789388489)) (node (node (lf 118208171548823) (lf 3473789) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607917) (lf 1744981) (lf 1144046262788374702)) (node (node (lf 121506572230805) (lf 1884262) (lf 121506572230805) (lf 121506572230805)) (lf 33539064504349) (lf 14832853147) (lf 115457101795695841518534718))) (node (node (node (lf 84122371432581) (lf 3375413) (lf 84122371432581) (lf 84122371432581)) (lf 10773348923200854310916) (lf 106115691421873) (lf 1013430876934635680)) (node (node (lf 84672462880915) (lf 3244383) (lf 84672462880915) (lf 84672462880915)) (lf 90673421238057828838834188) (lf 1679437) (lf 62129722712165)) (node (node (lf 84628054252200188107210760) (lf 98966515908636) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339638579221) (lf 103367511432038939215151174) (lf 1085497268139327664)) (node (lf 6375596059) (lf 106115557187757) (lf 51132995575837) (lf 7584096321))) (node (node (node (lf 9887797112474236461060) (lf 3277119) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628540203047) (lf 11953868503918762827780) (lf 130307497435301)) (node (node (lf 86321931657363) (lf 3408231) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 15906480325) (lf 132507057873069)) (node (node (lf 972865490711117960) (lf 116560312827956) (lf 972865490711117960) (lf 972865490711117960)) (lf 93694038668630720082395158) (lf 48934106603593) (lf 1876149)) (node (lf 35736342749209) (lf 7084401006900703232156) (lf 139103322218653) (lf 3490053))) (node (node (node (lf 1433745) (lf 3375433) (lf 1433745) (lf 1433745)) (lf 11879620745) (lf 179227241021511) (lf 130857454854342)) (node (node (lf 7822230220957885309060) (lf 3359091) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8781505959783715651750) (lf 132506252353741) (lf 62129856929895)) (node (node (lf 120409073868947) (lf 139650460008506) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542169) (lf 123709622493337) (lf 8523833403)) (node (lf 123705863954585) (lf 69823216705591) (lf 12913288357382577635358) (lf 3391763))))))
set_option maxRecDepth 524288 in
private def p2486810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17b6136871b0d0117a62f684b70bd12d761b7826b010604741b84b5b8e8e1d145994b59864a112a5abc44f09612d5635c82b096a7090415182ce96a3090413482a304592d3e13687150d012d361938b4b809e0a225a4c32d07420d2a5a3c7130d321a022f8c5190be214fa5a2c067040606d25a1c9110f8a000a438c90d10e12d06085813c967f01441444b3d8202151259dc7130cfd2ce619580cf165d2cde18b8444966b027c010814f00a52cce1a389f70a512cc61d689889123224425a4b2f868e210409b4b2d8ad6035c595c141165321041a34b27865a0e541a34b2586560d92591c37306e20be45154b2187a20d4258fc74d0ea21e2c4078654963b144c2af84550a5628c43294b1b80a212b258cc68f08ae2c5c339866d04ba1bfc4de4b178c8e19244de4b158b6614a2589c74b0a512c461958ace961f041c08189ca961b0cac1a449d987422762585c25906e52c261bf834c93bf11544ef4b0786922c163a98528953b1e2c54e85289607042c3b78362947b11ec33949ff84ce27fa46bc31d061a020a407ca3d11ad1f963f2880e8fe71fcc03d4b019082050257fc47b15fb19043364afb93920d2a57cc0bb03092bde137836e93f3049c1b9488b911612d2451c9f91145277e320865291ff1904289876b0a56277c450892711fd2bd609085548c37186c09d4af388aa1a4432d4af18ad607bc09d480d817a2032577c0db15db16d45724aeb8cae1d3c2954ae58ad22b92574c5ef0c492b9e22a8a1c95cb11542974ae382020dc2570c3dd0f252b7e06b852a95bb04841b84adb864a1cfa0a4c14905012b66133836e911b22ec3e8c4b50fa22232421c2f304560ad2406c1cf03091f76466880c8fb3210c42287d90fba247446b878b0e92195216bc3cb054e0b5a4f9c1ff13e52b5e090837295ab1a5c1414ad381ae0d32456c92711592b46204838a959f0edc1a24acd841e0c8c225440780f6101c42fc7f711e6217a565c1cd159302940414ac78c0e1e8a562c6dd0e6d2b0e386867e958318042a74abf823a020a55ec31301052aee137868495731a9439f4ab786520c540414ab58a12020a559c4150f4d221e05282f101051f1e3e3888709692ac6196839506892abe1b18361021a097c556c25d13952aae243869d09052aa62898542954f12640488494954b035c2b683470ea614aa551c77f07052a864e48344953f1c5c189873c953b2474452c90f11492a6e18b8a8095331da41ff8362952f207c0418a9582e210741c5481f853e207a549c2f905112a462408558951f222425a4a8d86660fa41c2481f88360e223f0c7e1103d2a2e1cb897c948b0e545224a898842108c0414a8790920d2a542c6070f4d2a0e120822c950309041404a7f85460e3a53ec6a5149d28ce2058a3294f70c442224a79838e0e2c1c78a538396294a53bc30b010529d63ad89a694e7107c1b84a7188420e22537c7bd134d29b627c863e94d714142c1863e94d30ea41ca894c94cf1ecc4d44a65882e10640414a638512089c1454a6188120dc252fc9f70a55297615182d094b70c4c1444a59863609341454a5787ce0e2a52ac9f70695294e17a808294a309141434a4f86361bb439f42178c6e18fc0e68216949b092418d828a9497109c1b84a4984de0a1a523c7130f4921ee479887a948b0fa421e4a4389021552520c8a90a5528fe4e98672903b2294487881c947b23f448f4a3b889a072c2224a3984ce0dca51bc4150f4928d64e48656946710340414a3191ae23f44534a2f8f72269a514c26b145128b61778a2b8396020a514c41106d9289e188826b051120863f28820906f23f441b4a258622020a47cc8f911a7246c4694a2385160a241138256944312bc25684d508ed287e1dc85bb03312876289852a9437181c2a94a19877217043c54a1789021a1250ac4df0e7d200e40188139226204a507c31704920a024c1ca0f062e0c6c4c14a0f929e0c944a843438756283c1a189b710c9284e2c080e302b528461268280941f0eac21e4a0d8a0a12ba505c581131d20d61608659106a235648788d494130c9439c4a078af62652502c3250e79074e0e98180940704ec425c84b124e2022500c07b096a1fcc489888893ff0dbc1b981d50259232e46688ca91c3243c47048538fca214a4fec16107092496493892492571a5c34048b19256243c45848498fca21224fdc13d108321044fcc91b101527de454884693eb08bc14549f38422020a4f8c8ff0ea927be19281fd089527b603d803d0fe224443f347fb80ce0b623ebc07b0fae1fea4f5c3b713d308e41a249e7845609d24f2c201042a020a4f1c6bd0f152786193804b0511277e289875493bb0cb43c5834713b726ec48e48a98fc222a24ecc32d068d275e16c82d504520ad248cc91b12312756285863a93a7234446ec92711b92746493884a939f1a84193828b01461cfa4e6c1990326016c0b281631397000c03d87c912261fca3f7c199032601840b287ef0f9b000c3e5c7cd0f95272642289c791fa235a4e2c32b068d21a63f28868938704041b149c19236228a4dfc07d00fe10a24dec003096a1f2c486888a93771f6442149b98a160c9c39e47d580061f5c3ea49b7923621024dac31b0e7120ee03d83090fe2244441d49b3841607ec04149b18f421cea4d7c69b04de0a224d6c37912c924ce1bc837d1265) (ReplayFast.packedGroup 6 0xcdc3e443218642140c5cd4c7d883e2ec263dc6fd0cd931e618f83d5089131de18f83cf089931d6329874f0a4d31ce1c280b118e30e0c1c286ad18df05ac40c889091e30f3c4784c6d913e2142635c127148528762b08a1c98d3220c4534c678ac22df2632c16303ba064a631cb6d088d31862b58b1498bf0ff41fd87de98bb2474452852e98b7247445285268ff70c743fd4c598a2e14aa478c447089a0c74532488991e21c2216fc2df1111311619981071889315e3a7867298ab1c3c3d14c53911619143e648ef87360e844ae46d98db212d4477488d902605aa0dec387070606f40b545c5911a1712628c41506e1313e0dd8384989b00e40a040fb889a03ec2234c4b83da1f7a624c6070c75311e3a587810f0630ac4484c4587fa0d8a60ecc19183a1b2c43a4c43882a0dba620c6cb0d7e194444887d50a2e031c2954c3f89fe18ea61ec6f5097930ee282863a9873026c2264c37865a2f7a61ac3e70f4930ce6128529186330ac45d48f391221f1c3ea886d067223cc2304c2f899214ba616c875185714a4263852a91771f4445d85c698531f244174c2783be070c09d4c258a2a163c2944c2381ae2c9a610cba103e9307e295845d0f91307660c865b08b621d2496c92d113619b212ac25506a1306e1eb8c0c81f7104c55b40bb817603ea60cc6bf0c86195260bc5150b4e14a260ac06b13ad304e3b3899498230b0415e805f052a303e3e387ec981b1134223841311ad2be60da8af90365302e12c8c0982020dda43cc879120611f41a4866d11362112603c8d31101301646d86569807271c32a4c01820204f25ffc0b902592ff6289856b15e2150c5fdc8ad10112fe64e0852e97ef15ac06885b50a5122c6458853e97eb115432b461b8216144c2b5883f108e22b43ee88a90c352fce320867297e304041af461b90c2186c2944bef8eae26725f6c1d103b2168a5f5c3d717d31bb43c94be792120d223fcc2930c921fe23fac51702061fd24a8c95117cb1bac25e4be38b3205aa5f0c0f301ca002a5efc0d7068d2f763668af297b7040454c4bd98d5e2f3e001883305392c662f787a6952f0a3c4e54a8f88ae14ba493c851113e151248dc76906c1245638c867e9227073c05e812e9223142c31f490f8a161cfa486c3c90ff5242e19588eb068e24264db884c920f18042d14905883e0e42481c32f06621f32466c8cd0715240620f838891fb010405548fb8c8627c2479c64513e123b60af81550aea04ba475c32b06c5238e1958360919b05fc005482996861f34414888b0da208fa461c76d163122d61e48a9690c31dbc5e7481990c22062403c861100d1fae43087ea896b230c25a407b918601ea001c8c300051f3e47987ce90e723cc4394771921a1dc228ec90d0a3920ae486882a90f3243443c487592262a3a3e4c9130f9121be489886e8fc724443f1482d922220b2408c911102121ae4888874844b21ac11240b790d602da00fc86b003d20e64358838911f243c44748279236209a3f8c91b0fe1215e48d88568fa723343e9489f919a22d2442c8cd11091ff647e87fc8fb723f43ed489d91fa23ea44dc8fd11c5220e47e8882904b249c41247f9924e1fe23fac9270fe91e1648a87848ee3242c3b84755920a1d5244ac9070ea9224e4848754911f240c3aa482792021d52359c8ed0d65209647586b28a3b226c28e4801913e14723ffc89d0a39134e44984d28ffb225426944b5911e12d2112c82704491fe64128224816f200405b47f58ffa02da3f8c7ff016d01ee3fc807a8fc71fc403d47df8fea01ea00fc7e3003d1f6e3ed801e8fa71f7c00f40038fa6000a3e7c7cf00052c662288b18955f1dac55749cd8746273259cc37b16712f3e2b08bce948b0de45224b4d8d4a2d325c1c69717050b5e37182d695330ccc54c4a598d4229625a7c69b169d279e17989e696ab0bdc5aa4bd78a0e020a5eac41508952f4e303863897a3120433f4bcf8a26042c2a147f78fee01ea3e4c7c900052f360208280854b0a94168485d90d621725e5c385107e21564938854945b02945164a77863229da5e4c12706e11f16001823f0f8a24444144bc78c0e14142bb863693e3249c4f8430f86420c3c0414bc585460e2208bc117017d1f2e0b580030f962052444c4b50e12222448988f0978701140ae4bc180962d840af84e5004e01da5dfc12906e12c165828346977b138c27282d497771c5c39d4bb98d7a2e8a5dbc1210aa12ed61e48bb3854e0e225d8c70f0f492ebe38b87a4975b135c271873a97571ba43314ba9809605525d3c18107152e96350873e8bef17e42fb8a0097471c4c39c4ba180f61fc44888822973f1ba45c1485f8e321e922abc4810aad1016202885f00f51fde47987f6973b019c0d64b9b8dde1cea5ccc3bf081e11225cbc6990e261cf25cac1db08912e4e0c385ea9723013c0554b8f8e1e1b7c39d4b8d94ca020c1868448971712042a74b89822e05625c3c1d5017d2e1608d8552970709343314b81889e03042964b7f852a0e0a5bec5130a512dee135836e96f31cf439f84e30d6a12f25bbc02d01f92dd62ce854e96e7137426b84a696e301440af4b6f888e11340ea8a2496db104c2088082963f2c7c3ec834496d7181c2a74b69864628925b3c425084e020a5b2c12102b92d8e1378ad696c3012c0554b5796ae19625afc5130a89)) (q (ReplayFast.packedGroup 6 0x358a6a4c7691a911fee1ea87fa92a337544a84a7980fa29e2681c6991a0537563718c3c97cf0cac06b8be706c9224e5818853112532ae2e08caa9ba7167430b4dd18c82144c23d855f08aa19cc66accd50a55373e2af847b0a26190434684550cae234446c88ad110a22a42a284990a56040401a80c102b537364f888d09b970a9c1c74ca5872a0fa44854565821615946524dc980fa012c097815c9b8f116411e86569653159c5944dc58a1618f431b80a516f1370e320868d0ca935661ee86e30f2523362ad856f0ac624ec57a899482ff05fc0048005097623346ac838e9b831a3c23d8cc49b7f0e846df840912f5331645688dd198a15126dfc393076e36f62218dbb862e254a6dcc26f1b5136de3518da71b6b0c8c69f46f18de20b626d9c23912a536c606b8daf88aa14aa6d6c40906dd2f361258bcc8947156425185529b5735c414182410015285e137869d142d36a634b8684944f289c13583111b52008c1414da980fe014c5134da796da2efc041441b84d6106c1b74da587b2368e2f287929b4308e43668d4e9b3f0f645124b3787ae2cda6cec32300820a2a6cdc2d905a60efc15a4d9992ca0dec4ba4d9784d21a026cac303102d2fce3468bf293ff00244ff4d93852a20926c8c8ad0a7d363e093855897eb1a343208bf4947b1a343208a3c9b1b0d5c3394d4388a611644de493786e607541b749339a8624cc49b4d8b88aa11ec3468641180d362622a8c749b0f15146c2c89f11291ace37f82950d65360e28985c101a22a7224ec45509e212745724d81913e2362641c76d19060da26bfc6cd04722bec6a74d7d8eda11ec0858ccf0cd935ee1f387a698eb1e2c48e88a511aa31d26bcc3b704720d2a6bbc5cd0b4535d623580329ae709ac212836e9ae30a0c01182889adf0c640208d6d84960a2a62bcc570a8935ae23d84949ad3012423484aa9acf09bc1b94d3d84621f3205ec0bd1a7935960e4844a9ac701246b0c2530515285650a84769abf12ac6aec4df08ed356e1e08cfb0885356617a82b09aaf10242224bf794aa2fda6aac41506de112c6a9c26b19f5354620b8bae9a9f19043458654926b1af439f4933926624d26a2c3db06a1350e6a18d4512d9350e1bf8d429a9b020c532844b039a1e9a6a5c6b50e41352619983ff06d1351e320868b0cdd35164ae837b126d350e49989589a8301441454d3f809e0a2a40bc7f7102e28040b58781070901be073806f035d34f60e7812c9a771a0425186869a73034c01b81408533222c14c87de9a6f180c3d3467b8cf6121269ac02508ed34ce2e08c669a630a0c05082869273036c06789389a5f094c122800a9a5b26dc48c83450e9a1e2a695c32d0ef22f2c5674ac9838e2b22694c6eb0dba12f2693c2f505f208b2692c3a307090a9636f82a49a4710542224d218a56347e3a786529a3b09641404c538c86314a68dc32306222db40418375823a0dd268cc1191425345e09085750aa934565a1886d08bd344e38d84170f49344608e815c9a1f057c0e4815a9a1b09bc144815f02b6072455e4d0b8d362cea684c2350f99341e3898ac69a0b0b6416786df056933ee1048cfa9a071c345e84d01864a0a0a67fc70d0d0133f61f38b9499f707e40414cf98a0a1cf267bc6e9049a2e0c16c802b0eba13842384ab5972e33c455a4cf5840a1132679ca37082a111c22283f9110d33c638987a303b21e92677c6a50e7933b63a4878a99d7013c2554ce984b20a1a673c565027d27ee2b0810b0656035c4fd8bde99cb22f42fe4ce393a223741b28673020211e42aa4ce188ae14aa66fc76d0216159c23d8cdf0a8a1d4c3a783651907320c3394cdf8eda22dc459885311360d943a8867299bb0d9466dc7530a8933663b6810b08f62d7a66bc0c701aa1f22603c653180e125266ac89b114d31ee2f78c7a96130dfc06781e516022c221fcc1c906e10fde1fb83f91401334e010802d050d31a6125806d05b20b3c35b82b4893b31a424e4afd8d161d943808afc95ff1d9c3808afe99a31c4c3434ccf9946151a328c89313e221244508917069614b4328878a9407280c4754ccd8aaa153c0eb80b902551fb626e847680bf1f8c3f6805e9997057c664c0b9025d331e289853e998b1d3c33649f593ea195a661c74f0cb13306468864118c7237433642f18e7e1cdc178872096532ca409d40ff93ee2b9207cc0f9000a03fa512ccbf18c62db40fc8a25088932fe1048cbd8646113265dc365109604f265cc5130a5214fc65bc9c1115d32d644f88469967035c4854cb18ca632be5188526995b08e41a64cab83ca14a4451813a995327c441f4ca78a862fec09d4ca583ce04ea651c89f11c931ee63d87a29943223c48e4b158ad62c5264fc3ad0736256a58ac32b01ae0dec58a8c9d93ee0d1a64dc1ef06fe2cb264cc2f905f61e9264bc7450a26145c33987c910ee11f2647c2f3191d32560698c890282202c4db89c10692007456f4c93847a0d22644c01100263222648c175071531b65818c6d10c1323e11582b0957b0c9c55e4c41846a08f46204c8d8ada03440f2837f075604ec552880a99170cac1fa8362954b26dc4e08aa49913297c1a44c87839204aa642c5050961320e44d884e9903175427f863e97af18e431f860b17ad31fe2e486030c7109ce5b6836f06e209cc55f4b9b8a32146c4de4503866a) (ReplayFast.packedGroup 6 0xe841db897b12a60c5c5cc4db58f7a348e3ab89a6891b1efc4d2435f86be16a473d8e711332267c3ac89a71c862674691898d0d1a1744192876d12ea2f540ed856f174610543a18747146e395c3d386fd041217bc4a280cf0b7638bc1a3883f108e23743ee88cb02761894080848d06da09643384d238eda25d42b985d1064a395c69186a5146e013c284873f1b6a1c3c25882c908c61bea721ce7b06be267c3b689751aa739c420a85a91aa60c9472b8bd50d4228dc3d380a70e7e1c3c3068dbf8dce12f26a9ce8b13312e8e1dc8dbf1c86354c4a245a9932a1dac4cf435f9d0a39ec73887430e821d1c4cc8759134e3a044ba80f50eba267474583250d361c4c5d18dff0f4a1e8c5e886810d7a0f9c207860d131a09644bd84bd0d521b7c4a9823913d620fc42289bb13a221544e3891d06be0e0c32c878b02060a4c2d48d429d171d642e8ce89134d03d61c983b907420edc4a2897b12a6103c5a88c91062e002c07a824b00da0b3c153829f19f617440da4e898f722692743c60d1a513a1673d8e711d0726543b789751d0309bc6214e7f93921962263c4c7092939f620f83769cf726144cc8e798f7a389a73bc7bf130939d61e6838a9ce70e4c1ca897b083e0e2c05e83769ce32a1c4d44c498c0e31242808e6f8b4612f2536c5d50afa29b2734c7450e8e39a2736c5770c7939ae2408b6a9cd317041dc8b329ccf0f644a24e5b8a0a396a5c5c5771715399627f84bc9cc7263c4cf84850ed639864ca86070ae2153a72fc5db1cbb172c25e4e5b8e261a6439b446788ce14e272cc6eb09f61cda72bcb670f4e1e943088e558e2e020a728c4850a9d39364d98bd6980727dc71d499b9336177c4a449a3908a1af4601499793461dac4cb4e41817a0e2a4d0c7130d0125de4d0876d12ed38ee2b68db092e325c43b68e3a92e325c43b789909c771dac4b749818382101a4b6c96d0eda2602598c1ad036a167c0c240438086119427e84b093572cc44d54a8786761d0c3a387650ed21d9c4cf899512ea09bc4fc836f126e390471d89851b5a10445b68b6912f6279454389a71c862b544ce87630ae2394472a89531af2393436982390182033c48e894511aa176432c844f0a7139563b2899f0ed225d41378767132a27e44d38dab0d36394e3d689a49ca31da44ba8765133e09bc1b783e70ece26544fc87410e8e20fc4dd8855123a0e0c726828d1c9f2a0c4a94e4d8ece26543a085710eba267436987ad0f1626942d2891095072f34541800a950f38ec4c28e410ed225d43b2899f04de0dbc20889e5126e2da43b38995142e26343a287470eb21d5c4c7899d089a306c06b856d1b620e4c4a988ab04722a1a71dce3d0eca267c3b489750ece265413789f91c9a0dfc50b898d0e8a1d1c3ac8757131e26742b68e3b17bd393613783a907560e544a9894512f62d4445a8e49979a002a56acd2f15a939064cc8e491c81392e3d789a69c931d944cf8767132a1da44ba8a17131a15bc1378373020224dc1b789f90e8a1d1c3ac8757131e267406b8db1115621243f28e47130a36b45b68b6912f61ecc4d2869b1b5634c44a9822f073a0d2a723c0d706fe2bc2722c7b71331390e1d683a1130a36b44bd4e41934e38fe3d78998804b00942394e3d8f62269a71dc9f71b6138e61ec844c9c6f1edc4c24e35938e194a719c7450ada380a718c0a301520a22717c7470772079c59548038b9a33da08ac0b102d6200c08a4e2d8d7a38644bd4e2b88f21262234c4690015178e2b6898c8ba3178c2e884bc9c53049c45a800b04962432713c759134d389622784aa9c47156c2934e21818a034c3ea4e1f821632ca70ec47b0a7d386e08c83729c33177c1e687929bdf092c6f74e1784920d4248dc333123538562ba854e9c2704042ac4a3f8c8211ec51f89de9c231a841288d009c1f0ea419583791543368411c8aa09c1b0cac1bc83449c0f070409d436786ce1d1c1af4841908204ea038c3c9054601c47038171071d382e3a8874306c138265a187e6978b035c49d4071879201c45e24e0794ee2d4a53fc2d5059e1af41178654885726744d286c9134d0b2e1958b0280e30a8c53f83c900e2019c25e8a3315120e3c0e888b50856349c17e82cb0d75246e1ff891a9c0b21041a64a7f879205e453f4b8d87aa06cc0338b8c9c07035c2944e0188160e326ffc73d09b21ce2695c3a5047234aa6fec6db0e1e1cea6fdc5b31bc937e60bc81b29bef16cc2974df5865a35e26f9c325089137c636e87929bdf01b416c4ded80f623d2155c40b05560e226f5c44d088e0ca45324de98da63622583c9c1160d379e192844c9bcb0edc36982391bc71de45a489db0f1537860bc838a9bbf1adc1c44ddd8c0e18f40518a649bb7181c5c24ba18c0e15e431c41f3974207ca425c84b06c5322e3b48c8a9bb31bbc36f84bc9baf0a9c36f870d0d75373e2da80db0a2615745994cf782f2168a655c0d1195512762b4849c99670dec6594c23863633da3fac37f1845031e06387f4992f1d3c64b4d0d8d3634326bec76b1b9d33662b38d7c893b1a4424e4a0386f6280a644c0dd19112f9e1bd8be6994b0de46524cc58ed63312634c00718d12c261d58b0895ff1a2c57f49fb86f627ea213c55f19b10fe621383f88ff30ce43fc47f5866e1fd25e6c3191799277e34689de9ad31a8c6b44d638d46))) (q (q (ReplayFast.packedGroup 6 0x269c13f899d0a82267c3b68975130a045454389a90b52181c27887450e8e25fc4c78bdf108e22a471d87bb131a2694352868692ff22e42a0899f0eda25d44c28115150e26a42d486070a3e15c47318553025225b455e86a519f125b63b889a6917309fc4ce8541133e1db44ba8985022a2a1c4d485a90c0e13c43a287410e8e1d64542898f07ce107c2128b6701ae2f7c4bd8085107e211c4dd88550fc222a44338385070638ec4c685770a0e18f431b81db136616942ed85cb087a251429684bd05ba31940b3845b0d52280213fc541133e1db44ba8115150e26a42d4860709e21d1c3ab89a711721d744c780d717be211c4dd88a9123a25b44d2870f0e2e09fc4c6856d1c6639a42d289451366275431d8b6709fe25de69b84bc84ff1a843a287410aee141431b85a50a5a1e2c22786bd0cc6321413f873e92db25dc4c248b98eae269c2a0899f0eda25d44c28115150e26a42d486070f76269435086878f5226e45b3454191722a1c2a089a909e204543a3898512ea263c5ef8847115225b44ce86970d0e1a0438989a512ef1eec691496d92ea1dbc4ca8a8713521d1471d898d12af15dc735468784b21d1c5ef883f13a204543b789950d0e19f43038d7b1c260d9a45cca87135226143ac89a7117215044ba876f150e26a408a8ac713291a1e56381148b8f1a1c55586808a8339c42a08985134e171c08a89158f76341c4d245c784de269c2e38483122a1a6c3b84915934e1a0c45cc7130ee31eec4d245c7822a1eec34e89a50e26141467889b9153e020a2a0c1151ce21e1c1a9866509e2186454387450e821d1c2a0853b0eb22a1450b8771131e0f9c20f8b67131a22e406b8bdf12f602142b6883f108e2d6c42a88a907060e1461585950532058c2e34541930a0454738826f09e21d143a08747132a1d644c780d70ac22f7c5ad883f108e26ec2d288551152219c56f844f0a820f9c20f8b6712f60e140b089570d3a013c28384b1168e245434089a50f4218ec2d181db013212f421e84e90dea0c1c4a949578e8a26342418e3b1b52267248ac7191a7515063a2899509e239c43ac898f0ac21d1c5ef884711522b7c227883f115a045413787a70f4a34dc2f7860b0e321c6c25e80830eae14044ce8455131a1a7402784ab08f230242a048ef8d121a4434187131349169e38c868689e304542d384f112da0eb4477897689e32a1c27889a88b4f169c4c2890d875a269a2d3c5a7022a23be54389a9130a25d41d583a9072a1dbc4a2895312f626542ef8d591c32181c37a8cf70979169e54385a709e226aa1afc33b06be23bc1d6897886bf0d7c4c344f1930a0eb427845a7822a2a1c3c384f10b4d0b0e16188c987560e544a047fb8bbe26cc3c987570c761404054809d0df206d40d98c69017513c627889848b4f0e4c30c898907560ea41ca89491336255c4bf8b51116a082c18c8067036605e40ba800b049623f416b8501097913f634d89a086bf0e544be42c392f20e7c4a1411586be39c44cc898f01ae15ac161899f0eda25d408a898506b62d6c2d985b5134e367c4a241158586267c3b689750b5214ec738835f131e035c4cc856b0e821d1c3de84f117be2d6c41f88470b6a169c42a87dd1c8e13f41f3841f12f60e140dd811489fb26641af898f0e8e39c4161899f0eda25d43de84f117be211c3ee8e47020216a409884fd090a162c2aa44fd8f7a269c3df89a51cae0c9c28486a50f4e3a1c39f44f1934e0e4c1d583a9072a25144a9897b083e2ecc03888b519220e2c18c800b02f2092c25e86f512190b0e738835f131e035c4cc856b0e8a1d1c6da899d058613c45ef8b5b107e211c2d985b513a222a44d389451c760f644c68d13144a1a744ba876f132a120448a868509fa09643d3855907ce2fc2278c2c31ce20d7c4c780d7133215ac3a28747072613c44d38e6918c20e841db8945115625ec4a98849081e2d4464883170692002c117806d059e0a7c67d8b9889e339c41af898f01ae26642b582c306b625d43b78995072636d44ce81310e8a1d0c3a38ab5131a38ec22a88ab114e229442489c711920d24117823912a60c5c278840f14ca25ec1cf89450ff61af437686530d222692278cd13148e1e9c22489a50bde076c67d84f1128a16d43124ab59a260e4c19d869d0902245427e87a70832103c5328b6912f60e7c1ce894512a633ec7218c6900ce2e3405d81b489fb18443068083097a013c27e84ab09be13743c9435b872633ca161ce7113320d7c4c78db5133a15ac3a28747130a07bc64a8c3d12ea0b0c64d8bdf108e26ec3ee88a910ce391c71d810706b61efc4c6843d134a0c040478ab505b627b2161ce7113320d7c4c78985187a25d43b789950f7a269c0f78db5133a035c2b587450e861d1c1c983ab07520e544a2895312f639cc54483190586263471d84551156229c42487e5138e0d240a0822f006a243414586bd0d12194a161ca8906322d4434e804f090235bc14589150016390c0ba838f05861e4a739c999148e1232721c5d31c53179425e4c3d8f7a269c6da899d02621d143a38c3d17be211c4548e3b131a1efc4d28a4719e22af42128ab4987b09bc1c983ab07520e54739894512a625ec20f8bb316a222d473e838b063238a40bc8c3c9b6b035c2b587450e8e1a5c2f68db5130a1d5c4d38e690b6625145998cfb1c5f) (ReplayFast.packedGroup 6 0x26ae6ec895293431ef44c2499b8dce265e36d84bc906b18343d14743802e25d43b789950eda267c13f8e77134a1c4c67887a30c1a34a43a186810e6e1ce464c80a901051d0e00b89750eda19c634d899e8a6f390c4a243ed82b2057c08f804b0105017e10180828007000c47a401784fe010c49d898500be04841b983ed002d132e3de899887db099c021893b00be2d8c4cf812114e625ec2ad85750af615e44c7898d133221ac1ca804312761d143a3808500fa012c14d894503d6036c2da8529115222ac42388d910420d2c0cc87bf045e00544d28abd05161a844ce89df047208d426887ee8537080c0aa829781ce037c0054017808624ec02f812110d6012c0ae801701eb08444cc4017808624ec02f886b16c6005c2428af4815b34a439d4017808624ec02f812100a205745b1899f14e625ec1ca80a5002e08bc14586a50919005e021893b024201440ae8203128a0294053808503b6056c060826704b21d143a187410e8e0d2c41f8847108a215446e87e11152271c07a800b09e202b407183e7131e0e141c185b502ce058c29681990996005c14c87cd052e0a6c50040f581820144077802d005e358c4c7828b095226742da86890d4a11e40c989a50ce2059c0b18703183a1fca02fc043127616a402f89a70a6e0474435804b10b61dc202fc3ed1332010c49d85a9132e09bc4ca874301ea14dc08e811910d6021402582111322216c4a989a5060e266c2bf8583028e263c4c684831b52169c4ce86910d9a115458e883501b6015402f89449337010c49d85a90a6e0474435804b10b6269413781191322254c108807f132e0cec3a3815f01820d2c42289c7133626342418da9133a1d645ee898e93371a745eb8cd30bbe175c07e43ed808624ec2d4899707da29ba4cbc26f06e608bc137811910d6012c4c88d3112a61a5c477c23913390fb6021893b0b5203d41f68537023a05343df89a510b72af44d745379ace16a21f6c5a904de010c49d87430e8e21ac1f6804b131a120c6d4899d11de1d644c784550cae236c46c884911520d2c57780c10a6e25121f6c043127616a4137886b132a1d143a3869d00a20a2471880a50962057c22780c10eb20d2c4c788470aba290202fc7410e8e061c72181af036a05841e6897b101a163402f834b01ba032c42d8385070e0fac1f682931395216e3a1885910b6235441b865908b6304202fc7430e821d1c41f884510aa20dc4e38385058219641f583ed0996005c02f4991979a0c64540800a92af1cdc0548738916b175425e40f5875625141c983a9072a03d44a9897b1c86107c5d940f587520e5407a895312f6039c06f8b51001503d61c983a9072a254c07a897a84e309c4342486b96ce2d723ecc26714a11a1e1298063006500fe01f815e8a83013429bc20302bd11ae230847f10d621b213fc27f13521da44ba435b8e8a11542b4852684ff010c4d4893b0eca1d9c4cf8b63132903d65a288b480c3265c3b287671321010e19d8a8701ea0dfc6cc89a9130a105413f85a9150a03d419d8d99150e26a41bf898506b6105456c827f0b5213c400681310e8a1d044cc8541133a010c4c780d70ad611ac4d385b318c22a74455842b0da21b0c3698821064a2f544a9844503b60fe41ea83bf128a08644bd8a1f032602140308167181d11ae07a8043131e035c2a0899d13320cec6cc8a8713520dfc4c2835b082a1d143a38cf3166e0f644a9894504722fda021c0f506fe261419d827f1b322a1c4d485a9133e26642a086870eb2010c4c685d1064a2f544ce868d134e105456c84f10e8e1e9c51b8d511cae18343878cfb0132029c25e8945019e16ec235822f04960d2c4a986d30fb111ae23580411b3a00cc394853709d1010e2b9841515b213c43d38a370c1a174472b870f0d4a010c25e454181ea266419d8d99150e26a41bf8985082a2b6413f85a909e204c43a2874104a615044c6856f12ae263c06b8757134e2e8c2d98a9d0f721af44d2832517aa1a844e783f9144e020a4abc27f01ea0cec6cc837f1aa6261245cc7b913311fee30687a68d0f2e8c713454195b213c4129836f04d636da278cbc9001509fe54380f513520dfc4c2833b1d02366208ac69b177103d613f8115150e26a407a85a9133e181c3b68ab312e903d613f8115150e26a409887450e8e03d44c780d71d06255c4c6856d09e2267471d88ab10922f7c2a089a71c5e39a410689448a830e4c4d4860706761e8c5428d130e321c4c2078a6512f61fec1cf894489e303d44c78115150e26a413f8e830c0e255c4c687410e8e1a5c2f689e50eae269c7178bdf107e211c42a88a91c6616943d187190f4e0f9c2078a6512f627f462440f584fe045454389a902621d1c74187590c0e15c44d3854f01ea12044c6875d156615044a280cf068e13c434d8713137229943d444f1933a269c4d2842b0d2213c22a0c571041a17645e944f18c0e15c42a987430e8221144dd89c7123a194c3c5844f0b4a14e45e980b9040204aa13fc115150e15044d485a90c0e13c43a287410e8e261413f899d1172269c343898f17be211c4dd88a9123a38ec3dd898d134a15dc35285050c6e16943c586bd0da61cfc4bfc31b12a51a1e34388b90a82267c3b68975130a045454389a90b52181c28f85711cc6154c4b681290e2e1a9428280831b8a172431b46879172)) (q (ReplayFast.packedGroup 6 0x1d1c1414d1f9a3e14b208fc11f02b939c648e88d513bd39ae025815e9cd31a6c42d8271008a002a731c99f1c7f1a345f74b0b91ba2c2c5f9433d8abe11546be8341067a23fa506c6a5141938e61248d449c6b144c2af8e1c9ba31a346e84ba789762e9a651c55f08f62d7c65186749c6700840178c8483db07b43f94e2f866625ea5fccbf910152ef65de89469c5700ac2384e1397c225126eec9531bba25126fcc6e90e7d37760388be09bb71a844ce4bbd81e6002a4ebcbbd09ca2eb417b89d697f72d7c5fd813c986330c45894dd9926e2af41404cf78ba633da44cc7eb11313716481851d13e136de28b89f09b6b1b8c15382d09b67174c6fc4db188b614ba583c9b7160d36a628989f09b1b1d4c19783311b621f243f4803c98ff0cc463f4d4581d2351264ec0cb193a31626acca351c19354e23d868d0c82209c6c388df1b1935263ea88009a7709646a44d1b82b604046a4421d843a098a52fc0dd08ba297c68d4d2381ba117468d89f70a5d31fe0658c7e9a3703746494c5981963162689c2870d0a00d47154a87879a2a1a67cc59d1709333e1c48ccf071d25364aa839b129933c6289851702253356450852697d30f745f44ccf83a2060212ac0ed04a932be08f8550993f05d46e584bc98ff145c5994c7380da0b5a52ec24714b928865108031095931a606d89c498c300ac2394a8782f22a1a627c8a70e9238d2624c55d131d30f6346898c9873038408c815a98272af4193811d16463442524ca13181d1f6634b8d2f149111a64ce86a3095a1f642344bf78d4a2fda607c0ef00152d6e1968b5a981328f42b1847b199d2fde28484ae97e304840ad8159013e2c8a5ebc88f10b12f4e39e89a4815f146c05785449773090453b828097670c640414aff8a26115466a8afe82df05bc05f4ba387320e5449f41f7808a07dc185824b174309ac1404b9d9c6e2662130c7c9105e09820fbc04501ce07da5ccc04b040605520fbc15500bf07dc02f4b7d8c821154657865696b732a45584b05936e27045824b5182ea2e740414b31875624f2543c5d3036106b659881d1035929a62da80db16f9290630a855892cf29a44ad839712950d7e64f835f12cd289607080ed0015265e4cc89850f6e26a245cc26f0d361a123a3c243049e002a3a2cc4f18e5008e011803109551d0660989a88bdb1054566886a8bd71c4c2e3435b82ea02fa08ac499154e00ea050c0690369010e2758494802f010c00b893b014216a44cf87650eda26a44ba841515b90286021893b002e1d1c4d480a11a261d0a050c74713521d144d380431276005c3a08a250a7602844ce85eb140e15d42bc898d131e26642d987b906b6269445287131bd624742f683930f1610fc08a45eb944a1d1c4d480431276005c2f589a50e2637ac2f6841714ca10fc02583ed0d3605741458a6302362d6a3fdc509172d17b6520844a8bd728943a389a9008624ec00b833b0bd6299454389990c0e376c5e98ddd0c7a057c3d185010e3212f45608c7f0b9a19f433c8cd301f917ae51287471352217c3fd84bd150e26643038bd309ae18f2050ca250e8e26a43a289a7008624ec00b80a1083222e44d285ed0bd522e655b89968bd7005c3a389a9014210645b48745002e1d1c4d480a114ca2894021893b089a1d7445c811b150e26643038bd31bba18f40af87a30a0206a42f58ac10cfa2b52543c745145d22e6021893b0e8e26a4512801701421d144d3815d1bba22e2050ca250e8e26a400b844b014226943898a41956e18443d440a1944a1d144d38043127602842f6c579117102863a389a9144a005c22580431276028408f8b688143057434b85ed014128963a389a9008624ec00b89950ede25d420a89e50895285e08e8a4a93cb09bc68d49978e261a5441a87391bfe265a48acdff09791d1e3a289a7008624ec3b38995148215e471f4745808624ec00b8a171a261d0c3ab899d144a25d43b78995171a24542ad8a07131a11545a88419081e29943a280c101b62a1c4a2811b07b230e45984745802e1d143a3852b115621245b4844d07260f5c6d9834a922b0cec00b80431276285c68987430eae28944ba876f171a147c4ca89e5133226743a38b510832299448a811b16d20fb422680c107260f5c1ec8953128a03f411c802d06963674423869d11522bbc4c649158086245449d4b51944a25d43b78995002e010c49d8a171a261d0c5a84b8d8eb2263a47cc8f90e4d289600b80431276285c689874314492d8e06d894496b700b40054b5188961e9c3088b688143112c3d380a10c22020a512c41508960dc408e8b68942f010c49d80170e8a1d1c4d487690ece25d44ca812104fe25ec5a38c1b142e254c4ce839d047229042ad85750af6263c4c68455144a2db45438a5f0695290600b804312761da44ba8767132a04845208b47841e2d165b68370956b0ca439f4a17802e010c49d89a90ed225d450b8b6d0d2e012c5404a878182036c0aa8945014238e250bc0431276285c4d44a8184de346c1444a51808a057a520c37102ba289e0258b6c944b010c49d8a178ed225d43b38995024227f6137836c922b012c0ae4743841e07f4041427f8242298200bc01712ea1dbc4ca876d133e2614021893b04fe1d0c4cc89e5122a269a4f2c6070f461c6438d89f31cbe2e823a1c9850e8629ba4dac69b1369) (ReplayFast.packedGroup 6 0xd3253ec071079206d47398e86912f1b5c363889086271ed44d282f10f2a0dfc73489650eca1d044cf8d6704de1a6c44b8127062529ae1e48bb51bc212f244bcd6704de1a6c0938ddd0e8e34c23f1c7e3112e13da527c6470cd9216e08589d1115a216a4f9c0cf121522d6630853890b7336c58147b18b1e146429f479994fa254a3cbc5c91169119e0718c0e85e30bc419ec7591c7903be077846685e31ec44d387570f6a26943ca842f1276265c178899f0d3638f419e85830a0a1e5c39b873d1a522af42e581ff14d50cf669f8965002e1e54217893b132e263c3da89a51c7a1e6c178899f0d36267419e898d0f3225d442d823912a61bb452789b50a1613fc3868715010612f44f985cb0c0a1e4c31c83dd0af225144ca80db15cd216e49d8d3f12ca005c3ca842f132e263c3da89a505e21e644ba83f51c7a1e6c4cf869b067a2a1c41f89d1124a238c12c8ae110b61d2467f86810dfa1c543cb879f13e613fc2f784bd0b9618e242dcae11a7e259449d80170f2a10bc4cb898f067a1ed44d28e3d0f362a1c41f89d105e21e644ba8c8b02020fd44718259133e1a6c42d899519fe1a042a987970c02399242dc93b1a7e259400b8795085e265c4c787b5134a0bc43cc8975133a263422a8e3d0f360cf42898ae710b62d8a570cd3f12ca005c4c7833d12761e5421789970f6a2694178879912ea0fd471e879b150e20fc4e888e304b2267c34d857909061a1242dcd3f12ca24ec00b8795085e265c4c7833d0f6a269471e879b150e21144e3899d0cb22ac47164799933e1a6c3cc885b04de34341b9804502420464241827100151e5e386871513e6397c31f47559bae0f2c62584779cba1e4a178c99d131e1ed44d28d3f12ca005c19e8795085e24ec4cb86650c821ec44d3875512ea1e6c5ad879700a21a942828c85149e113c4a982391c1a20fc42289d1138e322c32c81010d7a1cdc17884b90e2211dc4f98e3302ad1e5e3ca8d3f12ca24ec00b898f067a1ed44d286650c822d6c21789970f3626342428e6308aa1e5c6ac89950472254c3768e9b107e271406d8ae112893a6e69f896513a2322c08085549c130f2c3c94b5b885e265c3cd898f0b0615e44c689951cc61e5a3cdc39507520eac4bd8953128a1bb470c479788aa3564573823901b6254c4a286ed15c11d563da89a51a7e1e54217893b132e1ec44d3899d0cca2d6c3cd80510d4a14143cb87548f372d6c49d86651a7e263c4b2898d090a398c22a8af5132a35f42af847b0f3608f411a887f1142045462c8e0896b724ec32086651a7e263c4b28795085e265c2ad85830af226344ca8e6308aa11ec3cd887f1142234424c8aa718b2371c32b803b046a38223cdc47b0c82005c3cd4ab18efe2d6a543cab1069a25ec06080db128a081c70c8a871a5100fe077803e9d331d844c74e978b9a12f274ac6d10ca5155e2bb855690970df44258c269d2715dc2424e918c0233da1adc12706b53a2e14b8e8a9d030ccc3bf8e811235347e06d83ab1389318e22d86cb1a3d2df63ad896494d30f341e5893c819b09ec631401f819a007a51fc68d16f90d7e1d8835e8d831dac51f46b38d821aca2aec55d14d1136626b84d90f2521e600b88788ef71dcc3bd4d538ed6354a328c0170ca1224e3b7889298c709bc631401f88b2007a5adc01716b52bfe2af8afe86bf0ecc1af4e7b879239ea42dc58310b5328e3b58ca298131dac6044b5187922d4251fc68d147d37063b58dc08d671e043594a03802e280a485c017121539ce1e48e72993b0cc464e468780821a1a70fc76f1c3d329600b8ca49ba31dac6e84be7802e2f9a6f1c3a11bc532ce00b8cb29b670f346d94db5879636d271ac76b1c692fde0278bf6947b1dac51e4a5d878a297264fc3c9193d322e1bc8c8a9753083c5d448eb802e23aa471c01711c53a3e1e78e1698c313846304e8d81960cc41a34ddd8252020a613c1e501a204ea4a0cc27184a28023bec945078e254c6ee8e1686bf10bc1cd835f129a38e44a0477b8ef61df4618c74b18613a2e0da8e8780da002a573c55f138a27dc5734b3d8a262b9c4508b0b88f622b459e8b0a904705ac408882283db077c0f64e8586562f7a741c55f15cd312e2ed86f50f252b862ef8ae0977b077c6254947928e03945de4e81870608841314e7b80e206d40d8806d02ea002a739c175036217342ee8c9e9cd30cf41bf89651a7f1d6c71e4c6384d609dc602c73d0e7e1b74390401f80b608ec01b801f1809304e3528abd141a09ac141416f824605ba506c6a5157a34fc04144f195b213c219ec7b1134e0cf44ba875b13590cf63da89a51276391419e8799141a160c0288d0c941b09bc1b98121023204742418e6890b715e424188b88f3309bc1b98937028a216a19ece450f6a1ec44d389a51276304c3aa898d067a2fba3aac58300a228340ad8121090d0cf64cf86411c8a1ec44d3875b12ca24ec2448e6308aa0cf42428341067e195c46889c7115a1d544ca857915e91d562898e350f321d52609c7b1134e1d5c0608e450f6a1ec44d3875b134a24ec4ce833d131a160c02886a50a0a1e5e7198a4f1826288a19ec99f0c821ec44d3875b12ca24ec2448e63090a39cc57a899508f60cf42af8ae70f2e318c4504e738c8224ec722855b0af2265423d8ae711421e6e45688dd1c6a1e6c33643138626)))) (q (q (q (ReplayFast.packedGroup 6 0x262a3dbc3f112e91d061f38a850f4a1c4c4b887a70bde10dc050842f026224cc094874112b21edc06b84350a26329c04289808e830f9c54287a50e2625c43d385ef014210bc098893312ca20744814431814210bc098893307ce10c41d983b1075a258c49f8959150a10d41058d7b12c21e9469b85ef0a261584085876f0e1e12f465385dd0e8125465fb8434929b0284217813112660f9c4b18973150a035c6bd8993138a17bc49ec83f115a218240ec0d70a26042c65347b5936617744ea477b90162bc221ac7a70f4a182c72a40a1825226a4050897b07d20f9c3de87bb086a25d44cc89a5150a0f6e69b83c792061e9c3d285130ac2182c38b870f03a712f41b880830262040405e8bff195625144d985dd00d301a40d740e587b6061c0e9824901ca0d42079c9a50f4e1e9469b860b01e50ab655e8b9083a71d1c4ff819b9c260d42079c7170e1e26cc04184bd0bba01a457c40a1825226a421b8433086a1eec3de83e70142066c1e280f2833f16840e940f3928a26644d280f3120605842898561072232ac080810b12ea39f463e8c8e83370e2c0b080f3928a266406885c11206064c40e8c6681430f9c0c380a1056e1df2050c0f3078e0e2c0b883891bc2061c4cc87b505520ab425e89b30106177405040f3878e0e2c0b8838919220304079819f033604c44cc800b134a2a14481822b0552020c4ea80bd0a2615842f78e7d0ef625d2483c6b9191d0df61be897492072a144ca47b7950a25ba3dac79907121e6e5aa87a48f330f1c4a2477b82161dbc65347418182035c49f8e7b1295138619c829315450996132822c88ef25341d88a8a8877138471543f7865a32a44ec43f581ba08dc1a643ef8f9a240c1188ace85e31a94178434394d237c43c986ed12a2378449e42f180a2293216fc36106c6097c12e8b0e842f1d4432c41299c7a1d6471e8757131e1ed44d28e3d05be0bc4094897506fa0fd47228505042e25142ef875b12ca1d543cd8e1f1c1a26544dd857710ce18fc31b81db0c0210f469483ee842f1ed44d282df12ea1da472285051c7a0fd4178837d030e07940688d3f12ca1d54195879b1c1a0d0c189883f13a20d8412c8505026210bc1f78d29169a172c10b43138ab615dc425810b132904a64c787b5134a38f416f82f1062610ec0948d3f12ca005c72280d70f361864282875515a620fc42389bb124a22a443383f7128a177c31f863703b617bc21e830107de1a94694873d0c021bf44ca879f0ac21dea1fbc2f1131e34fc4b283131c7a39143da89a50f360b7c282875515a626ec4338845138e211c3ee80d7025210ec4ce81e5087a11dc4ca83f7133e1d0409b81010a0a0fbc69486010aa51d06320803507de1af43528b5688ef0bc42b08b0887df0c0455c4129931e0c4c3da89a51c7a0b7c1788d3f12ca3914282875502521e6c569412985e20b7c71e898f0f6a269421d83e707de25ec69f89651c8a035c282875508ee25140f28313133a211c42287dd138e1d042b0899507ee0dc44cf81010252190409b80350d4a2af4258873f089e1af432c4741908e1f744c78ae3184d10ee4c78313133a1ed44d28e3d05be122417887950ab61edc4cc85050aee26543a085130f3234fc4b2875501ae1e6c569883f108e21144dd8855115a1f74454883710ce380c56f8c2b0b4a117458489450ef62fa44a9890703b610ec61d85ef0a8604145b1897b065a2ac41c2859518a52d8e70c86bd1a520b0402a8db2920f2a1c09d843d0212241a584c51305e22b4c42388a915be117470185a501ae30ac4dd88670fba1ed44d28e3d05be12240f28b09184e16b421e81050212314c558897b120e254c3768e08920f023c18189ec8f33263c16f87b7133215dc4ca85130f2a1d043da89a50a0a156c1898e3d05e210cc21b879d1a7e25943aa80d715a62a1c41f8847006a22b44548cc715be11e422786a509551d564b2899d04721e6223bc3cd1c323784694446584ce002a1fbc48118d61a6413884a7095e002c2328d3487bf033c4e2433d8a0a2fdc10b42df9c7a1d6419e8d3f12ca11dc4c68e3d05e210bc4c78b9d0f6a15b406b89a50f361d5c4ce845505be25ec1f7877f065a1fd441f884710aa22a41c2852f02c216943c989071a510b7e69f8965085e2e7471e898f0f6a26943cd82f106fe263419e8757133a1154552880b0ada11dc1ef8945184e0b7c08089530dda1e4c3aa84850aaa189c2ac43df9c323a44694433d867a0e4c1788d3f12ca0dfc4c68e3d085e263c5ce87b50ada035c1fb897b07de1dfc19687f5107e211c42289bb10aa22a44e38867070a0e0c1ef895307ba25140f28163165610f401c894185ba20ea1efc97b0c3225944c7898d0f0e0adc14a83df030e2fbc06b856d0472115471d852f0e9e145432c86d511750fde71e8d3f12ca263c1c9898d05e20f2c1e68953128a2fbc16fc1e501ae15b43da837f002e08e422a8b09069a2a9401b8039108e211440589291152271c71d852f1b1a2bac3a5874f0a2a16fc34686590d8a0fdc1a1830305be25043cf44779c7a1d5c722899d1a7e25941788995131a38f423b897b171a2d6e2898c030fe911de4ce8d3f12ca265471e8b8d05e20dfc4c68e3d0f6a144c4d28e3b0f3622ac4248ad3045e08e44a9831b0dda0f2c6258db508ed2c060f280cf14052b860678a879602) (ReplayFast.packedGroup 6 0x1ae43fa8845138e3684727467997de269a2abc60712ca035c4ba8e85196620fc42388450202274444288a9138e24442ab85590aa6238c4d389a5131a156c12c87570f46267433c84550d222bac1178d1289a3020c5448bae89470c4c16e84d1014225944b989a7133207bc35684a30e26291c41a841f1a5225ec3fa89bb10ce10f4180869b0e71128e05082dd134e0c4c4b280d709a225cc4cc86ad1cae02143ab899d03de147c098899f0c821dec24485090eaa2a1c569883f108e21144dd88550fba22a44e388671c8e25bc21e8101083e0c043da84a312f61af43c68d29065a19642d1845d02c200f41c287eb188d1ed63068d2913611dee06b89990a3e04c42c58485131a155422a8101154a1dea356c1ef12ca02844ba8981065620fc4dd8c9b13a2219c01a88e3087a096418082890d4a1a6c58444d18c0e341c4888a8503aa2b1c38b8083020231544b289a70a061d5c72f8945133a2f1c4c6845519190b763b884cb0626181c6838ac7150a1c5c488810103aa02844b280d70f6a07942e0890b010625d4042841f12f61de43fa832d107e211c4dd88550fc2219c48e838507060664632843d0f16059c16e86ad09a228023dacc550f0e2514401850317390c4e3ad89a70ee2132c1898a850c0e1d7c4ce8e570f6a156c2b6855315f226323dac60718aa2b1c38b8e570a0625142e08d07150a1ed42bb8b908f6b0344242898d0ab2115408088a30a5d140e4d987b51d2e2752189c75b134e1dc43ad8a6f13321d6c4d38ac70e2e04c43af8d0712022a1430387230a76147c189855b0ada154c4c681d50a0a1a9455e808302561cfc02780051aba3212189c9750a060c4a480cac7150a1c5c483890113662512483c7170c0e12142ac81d50106241c4a24c2781a234ca60fc7130d362af4718873c981f142455c48a39146309a251c5530ab2128c2c5849f0e7d300e516809f05112ed60418b670e361e925cecb67086925de63e841f12ed2e462a98af986d62d32488c9110ab124ce0cc84d10f15003e00787ee89471564251848492233a4c2a94313932a25d44bd83330b82269406881e5014210bc4818ac71a0e1c5c4cf831308521db429481cb114222ac48089d10fca263457c81408a07140c4ca884b8a26042c65545038b82269406881e5014214ec5428ac71a0e108c54486fd133e2af4042876d062632ac2948107114222ac4e888dd10d21f94410843d02820664425883b001e097c16f8e0b1266140c43b484b8b82034429488a113a21db4042898b153a1d3402d82de8627267c3b6860701421d4c488884b090a0404189855293171af43698ddb121d244605087530ab2040442542ad9316180c3058083157a142c488858913261a94156870f121e139c25e408f8fea20fc4b988471152035c3ee89bb10ce215419680a112a626644ca81ef1936391c60b8513087a023c0828109185636525b5c7810f0630c25b1c23915e516c62d88db092d70cac196896a90b71dbc42d4b57839610a25aac48d13310fde3bc83f6920314143038e6c9007132c3b88803014225944ba89011966265408086070aee154a4c0c9651d0a25d2401c981128a341c40149818142258e4ca890192ca387c4ba4803885e14ec3038b5503b6258c401898111dd200e303880312022b1a5aac48516d6156c0508b0992ca25d44c6899f002e035c742832b107e2cac4e88af9807200dc16f4af1838617f2111c76f0445224e20f836e84471de42b0851302160ccc1b18c6d1126213442b89c10706088c1c24ab199ae307a545c65908ba1f2a534c6e70d3e1cda4c0c60713011ac634489b8844716640df86b1044617f445e8cd71859264e35289b8931730ec2c4863893032b1c38782fd085226cc0e889631aee12f24b9c56b1331258e2ee8c3e920f26cc4ea85cd0f6a240638784bc91df265454284cb134d028609480a113511d061968b3288671bd46d140a1886e10cc3a0837f0142207406b8561002e144c1f3896312e921f64808e7d04d621f448387a481430f9c4778437014123be2b58971132902864ca8433014121f61c482a713fa1c743d243438f4a2fa43878e42814325cc050874101ae0dfc1f3887d0f7e25d44d2896f101626dc5828ad30fea16942da897b06861d5c477487d92e60f9c3a080d706fe005c1f883f306563a14595883f108e23743ee88a90276305c1ac87bf1af61e944d2860d0c221bf438787130e2e12f44cf8083097e021450087d70c8e21f24b9c3e712e32a144cc496f95c604ea4b1c7a70bde2b8c653487d90fa24ca4b0c05913d91d065be80a088d71ae417b871c814302844d344318a2a14a2203c06505a50fae3068cf6838b16d40c940a1825226a4265843107ce10dc05080d706fe005c3d385ef1206144c2b08ca702020fac1f3843101420eb4481837f0f4e17bc00b80d7086e15842898ca7020a04040e2860b0252101c3bc87f5065a0fdc41f884716562ccc64a88ad115216ac2de8c53198e14ac58b848b08d5101e1a9897b080e39f40428c9901050fae1f58a7312f507160e2874092a306e4703494d9d0632dc71a40a181422592218c43107d225d2218c431099524ce33b866f091e11f2218c7bb08611d060dc81c1194d10c64bd84310e82253240ec0d71d0a15843dbc10b10811d061f38a850f4a1c4c24387b70e82156c2b6856112a2)) (q (ReplayFast.packedGroup 6 0x1b4c11c834d108a271c2f58bf70ff6121a2f5c98d0906370c45c899e8aaf16943cb8c7d1bfa25ec6f2899c8a07003c4c7875909a3269c3dd89a7001e269415cc4cb0a76263c15c84d11a0e121216ec43705b90fc61228282878f0d645f942dd81e6003c4a98975128a269c0f283af0aae267436987bb134a10944b28017019e0cac21c82390f7a0f1c41f8847108a26644e887dd106e0b74475813702760d941f383f107e600d412c82890602240c160856700b62582268c607178e31543cb43678f4a0d9c3d342b99cc2263a079c00f131e1d644d380f3001e13444c740f38572269c2ab899d0f7a254c4d3842512ca10bc4cc85eb12f60f8419687bb0ee203cc5ce83c70a0517ae4cc8953134e10944b282390da6003c4c7841f0ee223bc3d28b9d12ee1bf4389820b190229b44cf855b131a0dc43468dc308f6040466288d08aaf003c3ae898e8a07082c4dc87a113a913462ec84ca857310dc15c44a38ec2259221cc2391c1910de0078b8c857329bc15c44338da60c4e11c8dc285730ae44a98999086e003c4c7897505ba269c3b08965065623ac42689b713d61d744ce42b9801e254c4ba89a713320ec416e831312f60fa41998779084a2594475884d13a226dc42b886316220ae41c14425801e3a6215cc2b908790c4e007897513320b744d3877112a6263c3b08965002e0cac1e3875d0626267430586d3047227ac268883f108a26e44e889c70f420d9412c87a5086a1c4c5a6899f1b8626321f5c7a51a6e10d4387832707b736fc48743c78d4a1a6c350898d133e2674369823913d60dde4e48dc286cf17bc37e8cd886871edc4e24335953e393216ec98f0202042c4ca85711435003e094800f13510ab611e8d0883db09ac212837683a7074c598894a83a70ebc1d4893e8143283437b400f83a6003c1c9813103da0eac1d48395128a254c4bd82ad132a0b742b0800f01ae028421c8334867301c464883890716002c14f8171176637ba19ac10b14050b764ba841f152a32441a1812d10f90ab61f5843300e212f464f800b049631ca0f6cb7d03a7269c00781d3075a25920e9c00f067603941d9839b12f60ec43be41278082092c019400f825226a4007837f01ca1dc4007837f01ca049c26541338b163942093c37d017a35cc047875f06fe2e7403e850b024e04cc4cf826f183d04ce2b085130a76147c332876b090e074c4c6847b0d1a115459e8b0b026621fc24c41d3864e01f4506804f181e1a941278d5e824f2e741938d73011e039448189950c0e341c4888c550a060404093836b128a1d1c5a681e501a21704140898d006a15b422a8bf9027102f61bf8964811f1d7c4ce400f811e2d5416e89950ac2144c04789a503a6269c050800f055a19e406b80170c3202f420f8b6712f602143fa832d16b61d0441f884714be215445687dd115230ac0f689f1070a19143218595137a04140b28c33155107b66238b6b0fd6079401e8140817b26542b0851301ae005c69b87a70bde182c0f6899f10be2ed472f84bd13fa01a64ca8131020202f45ff8ca703b60794034894483db26542b08513002e04c4320868b03da20fc46887f51b4225ec4a98a7307963902047c0a105ba003c15680d7002e265419a8999011e25ec20f8338811f0cd44cc82dd132a158428981d3134e003c06b832d0e82373c2d2894517d2023a19cc7a70bde2b8c5fe433585ba26540e989a70142003c1568679066a1c4c52387a3083e180c4bd8d2916b6396c4c6433585ba26540e989a70142003c1568679090e0cd44cf41ed8f4e1e942f786fd03d90cd65ce850b01ae0cd420f897b0fea2d6c423898d1152013c3528e2514390cd61938d370f4e34a42f78c0f129a2632156c33b12c5074e3b881d3099507b645688dd0a86302c33741d3801e035c19d82dd0142147c0988963132a2e74289856100fe0f6c20f897b0e8216942e0894504160ab2007c00f01cb29d44b2400f8ee2132c4b2800f0d3607b44ba800f0e2626e45ce400f83da25d45ce807f001e03444a280e518aa140a072c00f01a2251416e81ed12ea2e744ca85610ebe26740988603078e1e8420f897b0ef21ac4105807d00fe147c0728953157a0ab44c9898b0b4a36244c6400f8ebe26744cf864105ba16a40f68975173a01fc04289950ac2144c0e98c550f4e140c20f894512f607942e08c270ef22a7445088ab0da61b444f887e510420ce40a0800f0331074e16e81ed12ea2e7403e807f132a15842898603066a1c3c3d081d2866b0b744ca875f133a267c2f7894d131a07b44ba8993173907b616e89950ac2186405081291096088c085894512f60c4c2f78861116e214c1b3825903da0c262f5899e83db0b744ca80a10ac2212c4a281290c32088c4bd83130bde31b419a875f133a144c43088af13820cdc558883d021622dc4298367123221a430584d1041601fc042874d0e46147c09881ed01aa1f3412f8bbd157a0ab421e85a50612262c3c5431398aa1e8c3d387170a062a220f6c76f0216158428980a110c231b465388b7115e0cdc19a885313822ac41b3825f03d90b762518b5505ba19e4189896501ae128c05086070aae1ab45c58a85083e26944c6897b0ada115434887f5108e211445489c71c762bac690851518811ab6303867912ca24440938a850f462d9c212841f06d626944cf871d12f6) (ReplayFast.packedGroup 6 0x19d2548cc5901ba314a3bec47b0ed62d7c6c089de88031dfc20087070ef92a3e45688dd18ad0aa618e87eb03fa235a132c2a904c92a161918b60950300241518071199d1f161d187c494fb15cc2a74137806a04da520caf5024215e45204a6d8d4a14246754a6b819e293e1dc89c4949317bc3cf4a478e2e105c3d44a438b82036c1dc874d0696211c4dd88a9123a241e589878a8e9b1d343a98a9c8ccb1994483487d8cca21f2050c665014111ae332846a933f342c4cf48039006267a27ec4fd133d0fae1f5899e946b2b0c4cf4a318cca301250dcd97133d27f66dc899e8fb31f644cf49e593ca267a2d4c6650b5124ae495899e93e72bdc4cf49b5936a267a030c66500c1169e2d3899e84e309c44cf49eb9502267a4f3cd67133d171e2e3899e93ab2b544cf49d39522267a4dccc23133d26ce5e8899e9363340c4cf49af99fe267a4cbca47133d09ce139899e93272d3c4cf498b9706267a4c0cb97133d25de55d899e92e7290c4cf426d84da267a33ec67d133d09a6134899e890312044cf47158e2a267a38dc71b133d1c6638c899e8e1b1c344cf426f84de267a34bc697133d1a7634e899e8d331a644cf496f8cca279a38ec6650e3909d633282748d071a0c4cf46818d02267a342c685133d19fe33f899e8e271c4c4cf44878cca121a390c6650e411a9e33286a6890b19942424963935e267a34ac695133d2586627852692970ed455047378db61cda4a0c325174910c62d58430927f0e7c63444db89b61442496c0d31925244611c834c921f0f0c3f58447064628ca0abc04b02ad241e17e8720920b0ee42e08b0491df01440908b4711dd240e046849a82971d0c0a58a2892030ab444548ef8af62d9218ec44d088e0c7451948b9865a0e841a2483d87820ca41048cfb146620f2194c44706521132458ca33010605c473a4329865228ca451c3d919e921f6284807f0d4a1cf46a58c0e90c708142254861808a35821f8c26707e1217e00b8dc490971c8c3b840c782ca031a420c10703ba04ea1a6c34d17b920f618a844482671134223841316d102861b88ddd177e2da4221821515b22f245688389174e06040cf82b1096e04cc05082d8906b1b2434886529063079c570480380a21a7414347fb80a215d40908a391492056a1a4c54f158218344cb407b8216035c1958017114222ac4e888ad10921f94165836516be0d2409e813b12a20b94008808d13da01ec23d883104391fd600b832d0efe27c23f5c44d088a083c519477d8efa1e7c3a788b08f8b1dfc1c28aa302c6059454b47b7841e11323dac8d3104e371c3cdc51b0a322e6c6a18e948f2f28f44e98dc28efb24b43cf41c184720ed4268834b08a6116441f8b9b1b21044e1b283610382044a0a1c1430172321a231c46309791dee6cc810b13e51d5612c88e28def3684358c9c9080d1ab603489a88d370bd435d45eb8ef227c22b2c0cf0ac9155e2a484828a0703545474427996a109a268ca350695132e2f78cc688ef32843c542b38a121cf2116c2b3045910de2f98546886b05943e644258dfe293a203c32d04720e741a243db80d224ea1bbc36f169a2d9a1b3c4b709761bea1a6ca311d050cf61338bb886731a846fc433588ee261c4a783a512f104b60e4812c86430944350828a85bb089c1b7421184221d0c4cb42b99bda1c2a10fc79b120907be373873e83cb087c3e241df90822712034c43700d103ce125840680d3269c3b889a703de1ef44cc800f01e6077c212896505ba079406782b9030e1c8c1d682b7173a01a4042841f12f61de419689d9107e26ec42a886707060e1421e8163128107be00780f303be269c212896505ba079406782b9030e0f9c3de899900d334dc18d89a7084a10bc3d28b9d00d21c3c38b83e3097a1bbc60a40698f4a1c4c24387a70bde1c3c4ca842512ca0eb400b800f131e10bc09881ef0f2e2e743058977131a159c1b8810100d21d4c59442dd81e6077c007898f0262251419a84cb0bb20c6c16e8b9d0416142c4ea8b8f0f42180c19084bc85bb0b743d383390c162ffc1b843398f4a1c5c5ce85d9136634dc03381af101a0dc219ac00f05710b7620f83c914d61bbc19c41df801e263c3ac89a70ee225d426889a7084a077c4b241ef85ba0cf20efc32b075a03cc18d899502161dbc0ef81ef045e383441f89d116060d941f38259169a10d426541ef8d4a0cac085876f001e263c141828b04b200d41b2884d10a226dc3ee89c5019e251416e899903de339a16ec6a50a0a15f42ec833483bf0cac1d6831b132a042c3b7800f131e04c44c684830ace0d344ce82dd0596242c42688510182034c06289b710ae1f7444f8345045e08d43e6881506ce00d409f81db03be07bc4cc8b01128a176453e897b0ef20e140b5859b0b32150a1b3c28b05021a2434d899f04b2337a16ec3e705ba1a2434d899f0c820d9a1a6c24d0dd21a8452c89cf0cc611b4029433d863614142be833d171e1e5a16ec3e71676267c320868d06cd03ce21b89a70a0603cc4a9800f131e0b743b089650f7a26643b88945019e0ebc007898f0bd615f44c6848307d6267c5ce83270a16262c2ab83db133a08e41bb834c87d709bc66843db973a1a841ed83eb0c06168c1f3841f02c225ec3bc832d17962c9a2f5c945019e17aa1edc50b064e1a846fe83da8bd71d745ce899d064e))) (q (q (ReplayFast.packedGroup 6 0x2d9c54482fd16ad358607a85070c79357e283863e99230c1418187de96a30f2406f8c9115121084211820316a1355e31d86390a0a16226a8c57d1a97141431f4d3f896e13fc31d81d90c2d023604689ec9a6f2f2c31d4b718b062dc269ac17d071934ce28d810d0a85347e18a867104da0a0a68bc3110e85344e0d8802703653436134800a973300645cc4d0b80a216040af4bb98426112a0a2c3cf1d1e09245aa82671472051408e8bb8989704ec625813c9a131f1c3f34d0784de36b2202c35905ca033c4e288470fba210409e81df011a1012681c0ab0e7e139c03b4d0189fe11c267fc2150402020c38a826d125533de0338ac6964b005c5924ceb9326020a673c3d3194332b46504cdb96da2dec6d34cc18e7e1cec33886fd08f633046e142ed85da09d266cc6a50a0a12c252dc26d14b52e6636a86c5046626f259dc0e102322cea0b7c11901be2e640b780828d03096434047d993ce04643ec4cd78e1e3154305830e8417082c0414973820225ca091c41302460db257bc60315ed334610086090c79333e193887c953f1a9454f4cb58b061414109863f0c7a16745bcc6a5064a2de261dc08505bd1c9e31c84d70c7903ee07d8c3b194113d627a872694f311142238a7916d132b65b68215026532ae42a87c4994f05940b389bc99431114223820116d1327e20c8b689937120c33f4c99849209bc338831b05052ae618d8ab8992f080410a88d714ca111264ac7131369324e16c82d10132294a646c5770c6d0c3e187873a9917080410a808291631a9439c42ab878637c42f382ab1161321e28284ae990b142c31e4a4982020d6452485529393272421946358a1618d456044e98a161cea23ac06b09d211d401880071b3527763bc89dc97d31a945f44c81809e0a1263ecabd0e7931ce1dc834298d70efc18e8445042a28ca602c121042605740268b6d15b918562d08614894f141434c857709022f2c253863f095e2dcc69a4bcb842a08045e54a7d890229f434c8c0481870594061819290f721ec46047378e1a1cda630c0970501315e22f88711115313e00b832d068e20fc4e88c450c362c0c40e89fb07f6312e0468c20988f144c2af8528978b2f144c74c4189fe18fa61fc9fd04de27e424145f78a2630ac2fb4c3b842a2db2254c507095130ce3038c318af2153a616c325088930a610080829847141c10a863c8487090c1338ad9126e2db45b4804f0501129e2408577094d307e28284a6982b118c2584c0b8baa18fa602c5050afa180424089b108c6129a5fec50b14c92fe631c80a70c6d2fde3038c5497e7176c3c94be98a0a1cfa5eec4af095a135425e4bd18c6e18fc0e682151797020c55b87150e792f1e2c182130c7d1f161d187c485bf1db416f4bbf87fe3a0203dc37b00f51dee19d877a88031dac200434386f60d0a0efc37b03bd2c2e1dc8b0a87ef005c1fb4bb586f2347a3b3c76b1c3915961bd8564886f1d9c21b4b638d9a2d8a10fc41f043d20761bd881c974b1a945d24a85841e2a12165c37b059529a627d8a6888730ea421c4b9f86f63a121afc78706bd084603f821093331a845cf40ef8b0203ba30cc7651351161630c85848b1718642c545878c32161a10cc6190431179e30c85e68a1f1864287450d8c32143230ac6190c29184e30c86128bd318642f4463d8c7a266231dc63b133118e631c89988c6f18dc4cc463f8c7e266210ac215133107ee0fd899883ff07fc4cc420184022662300c601133117362e689988b97172c4cc45c98b922662109c213133115c62b889988af315e44cc45778aee26622c1c583133118b631689988c6718cc4cc46318c62266231ac6351331140628089988a17142c4cc462f8c5e2662283c5071331141628289988c5718ac4cc46298c522662304c6091331182e30589988c0b18144cc46038c062662303c607133113fe27f89988bab17544cc45dd8bba26622edc5db133113e627c89988bb317644cc4207840e2662105c20b1331177e2ef89988c4f189c4cc457f8afe26622ebc5d71331083610689988afb15f44cc4ac58e1a2b125d9c3c316792ebe2408684974f0ed44f44ba5864a2cfa36cc9010db12d1618f8b44973b012c56041498e8609ac0a48a2892c7289c4b1483588aa14b43a788348e170c5c1e7844485530efc154400380061c2a5cbc11914e52e46025886a971f1a946a04b8b90860b4a0c8c05503212e0e32086d3074a1de42e08b6b18ea37a454e878b0e9a237c22e8923192e0a4c119822496d724644e083bb0b82241a5b2c24304d219c46804b5b84d213f25aac00700120d443b080f6969f09a440145eb866617aa5a3c20f1cd52d166f58445041e299259ec3250fd52cee5d48b4493d71a7402889ea966319046e68dc2964f09bc5a68b6d13e50ba6174870a89bb137426b84b09617036c2e08b32961335440414b018b8237a257cc1fd156d2bde38987a295c719c43414ae188f219b256ac70d0d752b4e33883250dba1c3439c47c589c21f12568cb690895098e48d8a9904c6040c61447fb8ff6121468b49578e2619c43d287a30e72255c0ec8a8905de2d9c2144ac983aa07242244ac794660e2a175c3c308120e2456881331aae0bac5644ac387861faa513ca2713e52b065b6844a95770ed4656475587ce1d52558c08501052a861378802952f0e7c1a54a9586ae) (ReplayFast.packedGroup 6 0x14cc1d5812912d114ce0908add083a106c041804b14e608440aa853302522522299c12114720a5a286c7bf0b0501ae25c84df00d62e2a21bc0ed086d13164358937179a0cf4005443780ca049a1f8c48312ed0dd632f873e8663358c0548d6886171a8443042c795ae09ac0b7427f86162e8213ec0451ad909de13383f1126e2af2139c50b0d4d089e196850c834b2f0431f414b88a61b5460340619142157200ec061131a0694102801d01d6342a00ec1a5003a052c3a389651a5e2674139864100c226344778995131e144c13b8297044e09045d28953134a3684468827d082a10244d487f512f509f60d2827715b20a5a13bc1a5040a01844c6805104fe2dc408e8b6910c608a65b6841506d62d3453341a5803a052c3a389651a5e2674139864100c22634477899500a208bc4a281a512f609dc4c7851301b6052441f88470fea22a44d4855d082a08a213bc01d02961d1c4b2832d1a5e2674030898d04e6147c13b80c1101a089c1208ba512a614344d2427780c226342c08d0b1146084c1358ba51ae6299a0d2c14b00c2263400e81a5001609dc01685810836228a13bc01d029610244a2874700c226340288b7704fe09dc13e427f94521d0c0aa427780c226344778995131e144c00e814b0e8e259413985a9020209dc62485f30aba32dc2a1427780a208a6109858311f90696204801d00c22634114822707122e9444983c3029b36444d2414b80c22634477899500a200741178b3b1a3204644b2898f14521d0c4b181550182037c4a2855d115621240a48a6112f505261968a9680c3007411782730912121403087fb024209fc5148149147225ec3a1815d02aa156c2bc80c1005a263c5128297001613c44b2894518a2336c6c783e70826005c196839f0b6a26a40428a410bde0d2c3bf858d107e211c42a892511520e143cf852f02c61c14383845114010186244801d045e09cc1a981a50202046408e8b6900c2156c0a5814d132a16a43a3847b12ca34bc4ce86410d1a07044c7857f04ee002c10d824114c6254c3538bd5135217cc21b8c09115e22cc4698883113619542198dc7098a19b436289a70e0e2e6c6cf8bb304c225144bd8331019205943f8427784ee09f62f689a884ef00741258953001a0184139822f034a04042ad85a9132a0464697899d0382263c2bf874712ca11ec0a5811d16d21ecc21b89a5116e22bc42e88d30866269c6cf8bb3089625144bd83e716da0cb404287c4838311ec5af8d8117e901865138061041e27aa030c06116da23f2030c27702be069408e8b6917aa09cc030801d005a03040d2811d16d204640808489090a08bc1a98995119a1d1c00589a908f6259410d8241048a298c2f9843712a62674344894d115e22cc3208c09131e234c44d80eb0caa371c33689450d561c1c0e0833104c109de0af81a5023a2da408c88fd06d60a2413b80fb0a16264431f81a9178109de00e802d034a046424482730016091435341a594521d0c0a4815d003a28a43a181a506da09dc22541a5932a09f42bf898f0a26007451487430292055462889a90ab60304117827307ce2db4204808512f606944d28aff133a0944126824512ca254c14d832d073a25141a5883f108e21544548ce10f8906965b68323003a28a43a1814902aa00b407d863516c20b1c0d28ac084fb28a43a1814902aa122429985848293007413c804b16da0db200ec01d132a27940a4827d02ba0dd42f68a670af110fe503898c86eb00740a489e504fa05540ae837504ce04cc2f68273064a112c5c7828b08121a2435080c1072626a4406898d144a25ec4ca899d12ca15e43208455065a134411c89530f5e0f5c4d3401d8292279413e815501820dd412c813304e621f44b18371087e0a2c00e8abf134a26343508dd113392b0603b84e51a7d2afe13e814913ca057443e8d88803b09f40a489e502ba21f42bf898f04fa052409982730bda0dd44f2815502ba156c43e896306e210fc145868908122db41f3876b0182099c12c83930a2626a44c68a25053625ec380847b12ca25143bf8675065a239c46f884910ba2704413834b070a14ac61586490c8e0074653427d86ea0524025827d1581258e028858302b921f61398149026617b44b1887d08960c94533487d96da10fc43e8a6692c714ec4f2814912c62afc5b6804b0b0a057255fc9e506e1289e02589eb96da2d724b1c96306e927961ba826b13c90dd60a48133173a2da421f837492c70524135826708ce258c022815513cb04741b58acd0105258e4b18149134a002c08c832517522b024b1c7230bda299a0a4cd17029123f62258d1116d1228e3a18b47157e0562406c467131d14361ce8d7e84e709bc4f28b9d144e09cc59d874684e709cc10787d9045e09bc4f98ad7082a1434120880d0eb227944b18d0702660f94075815f14ce15fa406c9e512c627ac3b189a51146365a286c26f15ae27cc20a8373023209cc107807f0fb208bc4f289631a0e27ac005802d0052092c47e815f1b2a1c7c25c84bb0a1a20342bf8631035e26946cbc99d12ca26344ca898f12a6251406d834c9b2b09bc2e34d91935236363d689a69b1315fc4c74a6794ce26925cec28102922e72264c53909aa1d7423944c58992131424a4d6781ea07fc04149718af225c43d18bf91ace18e26bdcbf90c7235de3d187a71acf)) (q (ReplayFast.packedGroup 6 0x157c289847b0a7616a41ad810116be22bc4e08daf024e311a021c045003a261409489a9002a14ec550848700be160c43580f5095200bc0af400180c2010c035800b008a092c13f80011ace019402f89a480cb0c6c5c7405f803a39da000c045003a261402f899d0ebe2964246800080bf26341258045003a261409489a9002a017c032876114e6224c20f80010202096413780b79632302202fc04304fe017c4a28015131e144c2af8455016e0a0412c826f147a374446f80db13822594293875b0b82269a05bc043003a261418d8a77134a1efc0ff40658c9601140218061003a261409489a90ec20004032831b091901963b08045049609fc02f828104fa09bc353806507f2020a032c0651a0a1d641f1406b808600744c28129135221ac07a806b1cf2005429d801d130a04a44d48e1b04de010c43580f5131a046418c804b131e16140ad80c10576267452c848c80d7010c08c801d130a04a44d481ed00be251443580f500962e5c4bd80151426263c035822f049225942ae80db13ee0522035c01d130a04a44d4886b008604640f680f514962834246404380c200744c281291352005429d804302322e5c435897b00960c6414d815502ba251406080e101c620341cc8965000216142ae81eb0b6a22ac4248821029206641178055051612945b04061803a261409489a9172202da021c00b0222002c1258045003a261409489a910d6264418c825904de010c12a875f086e0f143b0806a8087263400a847b0a7616a400e8985025226a44358d6f0d12120c022896500022334021898f0b0a05740af8101052e2a3c03089448087005423d853b0b5235bc3448045007e119c0aa810100862a3c43f4111803a261409489a910d6005429d824b1542121c022827f003a261403e8331141a123413940b78012099c262403b8c06172c31d4001800203d40ff808304fe092c135833d1c36002a000c001025221ac4d4400192ca00ec000826f1c362642000c583131a15fc4c7807d067a00540008273133a002c08c8e1b02aa09640608dd08003160c4c6801508f604a44d4857f131e156c03e833d0632021415b801702620d4c3258a59049a2694140868f04b202dc080815514e60a6c060897b128a0b0c65c8c470386228445588dd109219cc33a81490c921c0c3fb87df100a20ac0888001047d0b0e32581278b8219e205bc319049a0a0412c8a59134a1a3c00a847b0a26156c03e833d16be328c54788b711661bfc43f88a1113619cc3a8864900860554539829b018225ec4a2852b188e30ac22b85ad162e329c05b40438ab601f419e83190232051c0058065024e02ac2278042807701f419e8319010a259400b801502620d6c0af8101023203041618a59049a1f64140828b04b21a243518467131e002c14b898d134a144c651800d00ca251423d855f0dfe02ac54784eb10fe228424d8c47185600ec2d68d0885870d6c08c807d067a0b0c1378e4885870d6c08c807d067a002c139c31904e50aee6be8dd1045e3472139cd6f00ca084405541a581ea012c055815f034a069c31f42118a0e09ca0fbc87519c907960288583190d060e5368031141905be0b381631401053e5368a0d0a122af41ba40ad8ea21d241c24015932a04840a7857b002a12144f34015932a053c2ba857b0ab60e6c19a83e7030607dc09085590bde076410889f9058e09ac0b780c101c204a44c6898f135225144b28a730f4218340f585b512f602b446788c7109220844e08149033200540f24211932a048451c800b132a04842ac8045001a0cd40ec85ef132a053c2ba857b0ab60e6c1f3818303ee048451c8129131a263c4d48a7316ce1e84306897b053625140f580ad118e270446781e506761ef407241e5931e16d44b280db15de2c4c06d832d0b6a212442e8821029206640e2816507060aec0f240ad8b6a07ac3df8625134a1ef42758abd0159053e4ca8af5132a0b0c0908a3900162e141af8bf1029e30e456b826f0ff62c8c0538203010a030412c8335039628b40ed839b030607dc094848512ca263c4d4894514e61e842da897b0422267420e86890d162f4a20ec641065a005c24284790ce6239c46f884910422704469834b045e08e411a823d18261fbc63189a4858726541618af4815b02b44d342c3866a0d7c516899517e2053c016828b0d1203b40068ad704de1fec0908b230406021406082590396076c1cd818303ee11e42428c131ac604a44ce8965131e26a44a289a50c82005c53985b50ce625ec47388df065a089c161435f866a2654090815d00a2012c56b826b04de0d7c041439b866a2654090857915ae09ac137835b1646020c4b1835f83b212145db435b809603d40ae433595ba2652161c84910422704469834b18c608d43f742118d460a2c33084b0830700744c2406b80d611ba0b7cbf10af204840b780bf1b1e07442d0861514e6060a0fbc121147200741c9835f03ee1d6c4c38a251c2e0d444a783350e8e0eec1ad894283ef0d7c090801d12ba07dc4bc8add14e6106c20e89890106012c108815d1c6e15e20fbc35f024228e400e8381073a0b0c0fb894e86bf0e4c0908a3906be0e041cc839b072e14cc5d181f712cd14ce3ad8955128e385a1afc1210a6604a44d48a730eb60d7c4be4533824228e4299895b12ce23240fbc2c703ee002a299c12114e6) (ReplayFast.packedGroup 6 0x26a441f88470efe215449287dd11520e141c18139036e0a3c14a87d7118a23dc384879f0bee309430f85fa800300344d2800104de19c40314001800200744c2800d007e269409489a9002a14ec243804300be263402886a500c609ac0358a170045026e2ae80db14a9008e3528abd141a020c0118a2280d700344d2805f131a1a94031826b000200fc00a853b090e010c00e8985025226a450b8c130ec22af4041824f0a122854536405f8002003402f89a5007e005429d8487008626742d48953003a26144bd8397025226a424488cd08f601ac12c826b147a237c47288d3113e17c404d8965142e2af404187610096263c2c282bb0d822fd40578b98813728f4472889f11be234c47388490d1a11ec3208239065a0c4c6e3834b0daa1b1405788910faa0a4c112406b803a261409489a91c36005429d84870002003402f88cd134a00fc021899d0b52254c4bd839710d60dcc1b78085009604041f38dd9045e1d1c0e08965131e01ac3698e2680d70cb4346847b0f2e0c4c4688855115a33142a2854705ce1d2c2fa8b7f0571017e4d2803f002a14ec2438043133a16a400e8985025226a4030898d00be21ac1b9804b064e142c0808dd9034a08bc2ad857f0382263a031c01d130a04a44d489e110d5018635281e480bf09644ce80150a7616a44a9801d130a04a44d4847b147a237c47289c111a6227c43583270a1606942ad857f131e144c36084551d062fd471a86d50d8a149c05780190466163c4de404380c2018c02f806104d6359c3508277003a261409489a910d6010c02583270a160dac430873f01560a6c373807680c7018413586a1003a261409489a910d601f40a740618d4209dc70d8d2f001601146ec405f8d4209dc4bd801d130a04a44d480150a7621ac021804b064e0dac190828b12ca08bc02f875d0b09017e14d894502ba056c05380c1101a1cfc2da86bd0dca378c4d340438d4200744c28129135221ac1b8804b064e0464697828a807f269400e8985025226a400a853b14e6106c5cb8893083e026c4358101023a0964133826f008a0c9c2438183131a010c01f830b1339010e4d4841f134a142c07a87a7043e02ac031819e807f04a405b89a880471424011400d8002254c00e8985025226a400a853b001a08bc01f8b971126026c697825904de09e413d8031133a121c3668797131a1434256403f800200744c2800d0e4604a44d4886b009600fc0218009023200143258257144a01ac0aa403f803a261409489a910d6012c000895312f60e5c006822f060e005429d87471a5e25944ce80170d9a00fc0058029005a02940aa815f0202156c03089f300be2dc42bf898d131e365c2898af308aa061c0d688d111b623641f088ad107222a43c38aa9057a0b04293858f052a133c45d40a5803a261409489a900d621aa01fc9531a5e267400e898512ca04a44d4886b009625ec00a8a39020200fc11380c100c2057c035c7bf01e9018600b8397060e01844c68a0b0a2601aa030c55b0d9a1df43df8d88807f00744c2872312da00744c281291352099c00a853b10d634bc4b285c70dfa2b6438c87a1007e1a746018e3100c2390c3df863a80c325ec1968953130a0e5c11789450eb2263c5bb80db16e20d2c4fb855c807f261442589a70f7e08bc01f899d131a1a444a986cd130a0c1c07a85df0eb218ec4c784eb11f22bca01fc7591b2d0036000801d130a04a44d480150a7600346b9809b007e09bc4018e1b09060184005403f807e1c8c00e898500871dc433c403f802a14ec2d48953003a261404d897b072e010c2898129135221ac02583070c9600fc03587bb01c9026e00e8985025226a45cb8465112501ae36682391b42236c41c82c111b222a44688641010a0cb411389f10182037406d87831822251422d84cf1c461502021c01d130a04a44d4886b009635cc4a980150a76263c02182870502386c4498aab014a002c4bd806100d6282c68584690ec20304037c22712c901ae00e8985025226a46b98893002a14ec435804b050e2aac03087230eba1a9a030c5a70459010e4c7801d130a04a44d4886b0096099c005880d023201bc0ad400d803a261409489a9001a21aa01fc98d0e46267435386cd19d21b02006c0150a7600040218483131a01144a9800d04de27f4140899d014a026c03584b7007e147c2378061006625940608910807f00744c2898f007e01be3df857e80d70114006826f0502026c00e8985025226a400a853b0086120c2d38007097a01ac4c7880d1ae901ae002807d003a261409489a9001a09bc4498185002a14ec00080430906169c25e895313fa26740228281014a147c02f806112ca08e46cb85dd00dd0186391801d130a1d6c4b6400d80be03d40008043131a1a3c00a847b0a7616a4022872312a604c4030815f02aa156c2bf8101131e2d7c45788b3113e2704469888311361094035800d12c901ae00a875f0eb62674215877c801b144c347847b0a7616a40068da1133a01ac4a28687089e149c62c8495022a13bc3f488750f92164c1978649112901ae06d82c3188d0186347801508f614ec2d48085001a001c4a9801d130a04a44d480c101da0a5c4068965128a074c2af8061028e29cc1b8837312f60f9c12c8227024e144c2948cb91142215446e8a8f0ce619d40e18649015a1c0c21a87de80c3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a844c6899d0c8211540a7409793520bac4bd8d9f128a0e7c3c383e716da0214667898d021219e203cc3d7166e1bb460d8cf316da324c05380cc807f00fc175897a807f26943c3893b12ca035c01f8415166e254c1138678807f25943c3893b01ae00fc33c406b825a30a42254021816e02b402f8001127600844b280f7131e2f141b78415081225ec0c28111007e267403c898d0d4601aa03cc0ad016e000402f802101ee263c4b28bc506de2db449d818507ce1054204897b022200fc4ce81ad12a6021403c8096835b093463081ac812f259419689a9073a299c1a58ca1107e211c1ec8855128a1f1402d8457006e1f4a03cc05f015a02dc010896501ee263c0008bc506de24ec0c28111134a1a3c2b683e7082a10244bd803f133a26a4380877f065a2db4042801706a608bc140809f012e028c0d68953046e08c45338ca107b225143e2885910ae2294494879f0bde18ec03c85a50e9e380a03cc8e1111e19bc28985150a2e1f3413088bf00f217ea0d6c3d70de100fe4d28965044e00fc4a94111881225ec1968b6d02222d344ce8d9f131a19043468455128a053c1cf895309a2306c1eb86ed045e324a0c2c965081225ec196841516da269c1d081ad131a15b4093899d0c821a3422a84d1045e0a0c0c285a5028906b65b68415169a05320c2c98d0d122674353864108aa053c4a98beb134e05142d985c101f6056e1ea8944829f0e740a3c23909a105161d08779131a1a244ce86a70c82379422a87230ca231d426885150a2e04e636186d10db103de07b8e26825b085422541118d421b94718873e8213033c196864104721a341a5801f195620fa07bc02112ca02dc056805f000224ec07b895306de104c5b684150822102404289a912f604b408c8215195a0f544a281390c76033c31f85ef0ab615c42be89950c2e263425d847b02221c840828109028a0a0c34484010fbe049c344899d0d4e1904156873b13462d220a2c2c9061e394a09cce3101462844108412d882a26a44a985310f5e10545b684130baa172410a84bd13521eb44d2850b0dbe18f418786170d7227e454141118f5e033c1d0832d002e11ec2a388b7116621243f28883069608bc14182810d1200d4200849b093204e404a84c103ba1eb43f140f79b5a04444ce80f716da1054093c9a90f5e1eb44d281238d42142c39e873f0d6a199207bc2b70f0e03dc22287af07ca35544d4411192ca0edc28f80171276190436981111b5a25ec19687790246234446d88d510aa27c4424891d1bea1e2c06780d3018a164442f8801102a388414981bc8247259411c86410c960adc1898655131a1a241418d7100d60b7412b411182220dbc20a81198f5e26a2088c2b70f0e04444b282390a761b4c32582b70f0e005c4d487ad134a03ec08c841316da10242208b4d0a160f944c685d90d1a18ec66083670c2d04661b6844b025a08540e480050012095c1408c1300a5044620a889301ef112c222820d07c900860108e98815f15843698d828043000449d80b700421d1c4fc89950ac209444ce822f00be310c30c89a906de0dcc5b68101038226345a68229134a1eb4047cce7134d008605b8c43135202b402f800112760a0c3ad82810d12269c3b980af0ec2263c0108e8f06a22c844a98393011e25141b7811916da013c4c640218ec2263c3ad89a7188626a449d8be11c26008407b89f9024602e44ca8a290ac2144c61380831142013c04f80a3115a26342c487670f5e17bc31e40af816e02b4000800705021d6c4d38283188624ec1218dad00a625ec0578953074a04441e889450ebe254c4c689a713521dcc344899d1d3204662b68b00822332fc5aa40af879e32fc0a240ad800224ec056805f000224ec1928317134a254c088811904b21d6c4b28bef002e02bc6d089a911a2237451b86fd1a8d04760e785a2823324dc5b440af8676368411c88db05d62124057897a822304644d48b690826269c19289a502221ee43054119934e0c947294111934a269c3d680e38f4e26a2070c6050c7502de00080ad1275017e000893b00be02b64c2800f0086128c4c7405f815a017c4c640ad84de1a744f9806b88262db45b48b4a80bf00040068489015a2674035876100be254c24480ad133a24ec4b2823913e6341c4bd841513521dfc1f3899d0d221b344b2832d073a3644057883f108a21544e384e1070a306432d8d9f08a611646538944815f25941ce832d06961ecc0678e67194102b613789f30d2e30fc5b68d2f1a6101ae000800d00be254c683897b00d627cc20a89a912ca1d6c6c640a5908e211445489c71a4101ae4c7832d04720e745e28afb16c5018e3d689a880bf09bc1b784151b221c8c01fc3d714ce3282006c26f000224ec4d28671001a326418d8965008626145938dab13f20fc2006c9a50ce209bc0068937157a0a0c3a389f9007e261409489a907d60ddc241403f8ce22c9c1f8400d92a62694338826f000224ec4b2800d008626145938325050635c44f984151352017c01f87591c95017e4ff848313fa095a01fc571007d010e094837f0d5900fe338826f064a03ec4fc8d7113e61104005837319b609c4718854d0c7900364b28017134a19c4137893b131e2f1400789851a0e2c9c192897b131a0a241418d7113e60e74196856d06e600d4117805307ce1054080834b010a) (ReplayFast.packedGroup 6 0x11540a3433d8c0e1ea219bc6e912a5096e1fd825b11c509ee282827a866b181c4b8424d8d4609346a04331881a34d2197c31f077e1122190c3170b3a18f218dc3ff0f3d0c66289810b1606158449343178a0a2f1a189c7730da61e2a185c5cb05df176c25e42eb877e08342e6817919ee06ca173c3b51b9d0b7608580d70ac22fea163c565019e3812161c76d19c50aee11c809a85730cb41cf8dce853709344a942978e7a37fc2878e3100fe028c143ca6304e909fe32386b2812b0254481427b9ace18f213bc33307fe2a8a139cbab12a509c63b689d111ba19d433986fd186a382a137c76b08f622b446e8c7b1c6909ae18f895284cf159c2a14261877e254a12ac6df19ad093e17787a4847f08fc3a1841714f5090e1eb8952847f111c64f844c845b33cc4d44229819e2aea09fc0390936025409f4225915a14644f885970ecd087e27b8899022908462b8854e83e31b1436a887483c307840f887f28417145c28a89bc801b00344ba41ed87461dfc69284e1194d07960fd820a83a7141468041cf867607266cc893a838715bc49d41c1804225d20dec2390cb506de4f6840305bd06b668b890e833f09b459f419b877a29e20c2c723130622c20c0c74f0f35056e2be8c1e829b0fcc1b1401b88be006c0098140825b01440964145809628ca099c4c90c7d049e38987aa82470f9c4cb41198eea1ddc44540f3866e36da059c5bd185d028622380a1088902b61098583180a111c226841508262db40548d611ba618fa050c201156d023e338873c80f3291c645863a80c7141431b405f80f638ea020c0b30216147201fc03f070a16542cd8476807f216442a888f122e16443c54021815a02dc010826b004600cc4d48041191600fc124827904f6093c04787ad089604cc4d28b6d07a2142c681403f816e00841358041191600cc4d4802304ce02b402f800112761d6c4d38063132a00fc4bd807901f6394a03cc75b134e01e46458063132a336c3b0898f07a225141e7895300fa26a43ad89a70ee61eb422589a50246304c4ce898d0ada1a34580406393521d6c4d387730ec2263c2b0806307260f3c1e88953128a02bc6c1899d0f5a1af422589a5139e2db2031c75b01f60532020c02314ea00cc08c403f804602dc66d802104d602b402f800108120ef46ad8bc90ebe1d843ad84430e8e02640504033804600841358259016e02b402f8001127610540318033179213c43a380411b3a1a2401f407987260e9c0cd403f882a1d6c4d38761131e01ac2b5870b088a35544a983bd128a25ec06885d117060c844ce403380c600fc2f7807d016e008c6288101015a0084135841500d6017c3ad8259000226545ff86131d1e00cc4d28bd5013e0c844ce83671812303c4c64063816e1054056802104d631446b28082807f2acc05b4033816e008c20a875b134e02b4010826b00f1008e010826b016e02b402f80010066263c01f84150046018c079806b024e1e9a096c6a30515049e03e826b0c2612ec38e8a3681e700841358083015a02dc01f841501e604460e6844a81e702dc559803e80c709ac03180831bba18442ac85530ae61212031c415088a10544d2806307ae269c3d387b90c0d018e03e826704d610545e487a70896183467d8181043e1d641f24023882a00cc4c7826704d62f5461683f90106029c04f875d00c61a946078c130592095c0188023156612c42a4848680c72594019898f082a30b41358bd519f60fe4041875d133a190449d8945019e01ac00b826704b22634346806309e22f24559860d033e28dc37e870f0cde12f4473884901e6254c10f823901ef05244bd40f3877e210c37780f280c7263420a87a7132a17bc604810118a100fe000805f015a02dc010803304d624ec4d48063007e03dc03587571c9503de49d8033007e2db43ab8127134d00fe4c78965133a03dc71389a9131e09ac088898d090a1ebc1c982591916112c1f3836b16da1024042850b12f604b44a280cf028a00fc4ca4145865a1a343b98641002e28f447388df109221744138b49070a2a8c28c851b046a0ab40b1829909661ed2096c3d50bb2254c31f86d3047215c43cb89948223044408c806a8223333c5b640f7931e1d644d389a90f5e03ea031c00100be02b405b80210066018c066cb8d134d018e03189a4807f15c42aa4033807e00cc4d28d91006600fc4d3826b082a269403cc44b0f72322a019c03f134e24ec4b280d70a3e099c135825900f210545ea83f919f6322c041894501f215ac053809f019a304c145898d0d4226746e88995179200cc27840cd845e09ec49a8a4280672f541fc8083013e02640538c8b19f617a420a8c2d18260a2c01986a108de12dc25c84df030211d410f83e480f326a401f89a71276259413587af13521dcc06b80fb0726322c2258b6d0812048c667850b12f626744c6832d0c8215b4346845500f2053c2e0809782b6254a03cc99d131a1154346832d028a24d463a403f92ca09ac49d803f00f2254c066806b082a025a066c0d705d625ec03c8953019a367c4a2839f065a09ac07b8bd515663534053809f0e7e0a2c694822f0c1a042604d899481ef035c175897b00f2254c0668d9f128a1e1c13580971462112c05380830392073433c85b5073e0cb411c81490136211c4ca88a915ca15642a9849f1319033619686890d4a)) (q (ReplayFast.packedGroup 6 0x20fc42a827682df0e7c19680db0d56263405ec32517d101a63c386790eb2084c034824304d61132034c965065a263c06d82390d5626342828b79062d008e69484bd0bb62fcc6d2875708ee0e4c1e183d3128a26744bd896504720cb40118213062e31044c6855b0afe263c06d86aa8047176c3ab899d17e60f4c4b283c312f60cb423b82391b4a25141c984bf003226a449d80cf069620fc423884510aa22a44e380690eb2263c05e80d5004607b205ec5db08ee1d5c4ce8239065a0d2c42289c700d220fc25f80191352156c2b6836f188226343fa864106d501e60108d9880470ffc011897480d3190c362865480770e0c692828f02dd006601d80190c0634a200cc069003201e45fe87a680d300ec2e58d288077093c00c80bd04260d6c01d82ef003201a405e80790c162adc041873b0f422b3205ec0190eb2093c0348c8b0b1201e405e860b0dbf2adc5f44589849e00640348c8b00760d6c177424f8032142c53287a70c162c2205ec0790c7e181c2c44069862a2eea00cc0190dc21b7c2ed84ff1882093c3ad8d671276261405e8068849f1c5c127873a8dbf0d6c25e80190dbd1b8e3018d7a8dc3006469486df8c06172c6bd401986b61b7c3018be50eb2006410fc93b130a003c4c7401992ae1b7c30389950f0e19e43ac898f0dbe160c09885ef0e4626344a68e35115e234c10f801917e91b7e1ad86df09fe142c31887a70f461c5c04181d11cdd1b7e4c286df06b62e34007893b01ea18ec01d82ee8dbf0d6c1858d770c751b6606b85610a261d3459943118622110a360c12913511aee00b876912b11ae6294824b059d1ace09489848bd31de442c891d07060e143c5828f02ce058c2f446b18a0a2602356caf7135119363a7864d0a5509c611c82708d5711541a584d1108e1d3c4548dae8d0f15ec02886a5136212041a48bdc8ceb036c55d4673896a20ca337c2071289199602580b91b911986489838e8cbf36ec32dc243089903ae075894486e3172c1b845d98bb225122e2c57d06d6352a263c20d12890ca635282b281430ca405044c38f62171426184c6849b36ec12640ed81da2942327c78111f518d620784468c3f0bf46b346199b76152230bc3b91289185649e8b9e8bef18fc31d86010b1117d63868a0883df13fc0f7454f8ae2172430086391916153c2f9c485132517c606b85c1077214bc4fb8b9e8bdb0ffc4bd45e98fae225a213c427173d171e54887f48b531b4c22a80d70472085c71d87530e9e39fc6bc421784721b4c45588a71092271c10b8d788b4f035c1bd8c4e865328cc10a8328815f0eec057459b880e25ea266c3bd16791256368845b0b7a33b432c414d821e05321afc4550ad2164a138c6d31485000e23d832b0c82005c3ca83a9047210e46ac883f08b2274446e827106c619b412e825f021a000a10fc68d08aa19042af847b065e09bc1af84cd10fe2a9c10f84948b2f0a1c144405f8ace144c02f459381b6082a2c7c0cf18e514d600382b505a5060e03e8c0f14da060c6ae402f8a6a00bc3f645858f66269206ac45d01aa2baa197c5130c8211541378cd4863f0c7c4a9424d849a254a175c32f12a50ade175895284fb09f44a941a5856e0692032c06512a516064eb89528ae7325c4a9430f861e254a2b7cb5112a5095612a89528a9331ac4a945419572254a29fcc9512a514ce64989528a632a044a9452994ee254a290cb4512a5144638589528a1b262c4a944f7936a254a18ec31d12a513c64dc895286cf0adc1b343398672254a274cdd512a5137e4cc8952899f372c4a944c99c72254a178c2f112a513167458952898335144a9407180e2254a259ce8f12a512c653f895282ff0adc0bf42a5854a254a256cb3712a512a615b8c8e894b30344a9449f98f2254a24dc8f112a5126646b895288ef2fac4a9447596a6254a16bc2d712a511be40f895288d32a6c4a94465949a254a22fca0f12a510de15b8a2280cf019c4a942a18542254a186c30d12a501de15b8076854f0a9c4a942cd859a254a162c2c512a510d63718952883b1b844a9441b856e1bea209c2b70df101b6036895285470a8c4a943dd87ba254a03ac2b700e90ac615b82b0855f0adc15742d385a6254a16ac2d512a510463798952881b1bd44a94257856e095a168c2d112a50b6616c895287cb0adc1f244098dbe254a200c6ef12a50fe6376895285930b244a943cb8796254a1e2c3c512a5092e1258952848309044a94247848e254a124c24912a50f561ea895287930f244a943cf879e254a1f9ca5d12a50fc61f38c3b14650fae2bc863887c731743c543e185fa1c720eec51301a20ccc1a9839f06861dec4fd81e303ba0fec64489ec84171de42e0852f11562294424891d041605221ebc0cf06f6242a1dfc63d0c72135c288420b8416193c50c420b914a24744508235047a005c3bc832d143227c436186d104150a7e14f8952835b06b4561439b846a08f45e742cf859e254a154c2a912a50e6628a8cf1100e224205cc15d0172057a1cbc21306ff31dc4a943779ace310218fc6f507ae0c7c4eb8bea829713b40a543759b0a14fa1b9c33313e10dc6300863886df1d3c29085170a2a2404268435f8c820d7a1b6c6b116c50dae282869917950d7e4ef826f11a10d6e36e870f0d7631543d282f50c16020c55e84e8829f0cb40a741478c82) (ReplayFast.packedGroup 6 0x265219ac4550abe23fa197c3c505460fcc23a838f0d7a01540b089df032e208446d4309824e091c26089450ebe26743ad89a706a20f3c3b086b3130a263c4d482f106122d6a093c2f1144a049c2598984824f1d6c4d38129135228943af899d099225fc4a28761131e0c2427e899f0ce209b4241846504fa012c00580830236184405f81d1024d0c262e0812913522634242868d0f7a30cc1848994836b06d44a243098abe0cba175c76f0666223a15bc71505f21a0a14ec6c51b2509c648d8909127d09be130838884ab25141ea81b0841b15dc300863c8417142455a4207874a25ea0f8c5d3128902861de80a083db117c6dd8843059d05be38684f6828f0a7c6458dbc82470ef42234121930a018c3b840b787060e1414e81670ce5018e19d8985135a000a019c3a103da22e2001c6b31352018c090800317ee15e430384bd09fe18f431b8d6709c61c5c39d8a2d0679000e35989a9000600cc4ba4003824202dc243800300c22632001c0b700c6000c25e84ff132a048435989a9130a005c00c89a708f61a340708401028e239c424812301021c5c18741478d1a11ec320866d0dfa25fc39d41239ace100432084ff002e25fc39d86fd0cda239444f812306de310431d898f0ab6132a091c5d50bba263c5da894481c308e44e48b10816f018c00184bd130a1acc4d480b701c220fc4e888e304b20c22070c439080214fa05bc6b3024626a2001c6b313521c3c62a860b157a000c33886b11935000e35989a917620f9c62a860b130a04844ca80b712ea1aa4391848700c22634346800304aa102428582ef0105018e35989a9130a180c07081471276003c4c785c90afa018a0a3c5050d6626a43018583153e09ea070c6b31352008c4c781210afe0382090c6b313520f6c4c240e18b921b8a011c98d08aa147c011883f10fe03840608bc501b6251410385cd01ee26542af81210c7613ac28581470d6626a457b868d1ad5051e0a3897b02f20f045634147880e0f54135824e8243173430185a1135206c435983d50782166a07bc60107d50386450883f131a115400c89a713b23a0c4bd899501c224ec2d4800f0ada261429782b70b822512070c6010032269c4ec897b0af2154c0908975065627146bc83ad0c2e0adc4c24023931a115400c89a713a2008c49d80e10b4a17342ce894501b6051c07b89a90d660aa44bd820b0ab6157c4ca85530202048454c897481ef2634011893b15ee12143468641186603da0a3c0db0da608e433a8217108a14b44e38cc281c3008c49d88ad01c225ec0a3821302de20f44a2416f8032269c39183b901b605bc2f78601132a38d4573800c82df18ec31c850b0ab628cc13882ea828f1acc4d48af7066a1a3432080f784de2652070c0231276005c00c89a70ef20cb407086b313522bdc19a86411b522652070c32d0032269c1d0802312760384203834704d6036c4a283d519e90386011893b042600644d38779074221544e884551376247407b802112ea041411c832501c104162de86d10f1503de4dd891d108a271c42388a90032269c1d084550b1a12545fa8af7135203dc31c8601132a144c741855f0b8d03de22a855b0af2265428985c71d0503864dd891d108e22a4109832d0ef20e84127844b07aa0f9c4a2838511d6170406d8a1902c614b43618398804721544e884550b1a005c00c89a70b52003c06b856d130a00844ba832b0be2251410682b7093e17341ea897b07ce0e843bc89d9188a0e144718383193a21140b0816b044206cc40a87cd00aa0ab401b87da80331c8c3c380230b1a172c3ab8147085e11dc4ce801901ee07c449787c2803300644d480e112761d644c780230b96051c3ad896500f211dc0b7897b073a30dc42388a9107e1dfc5e28757133a1634282810506d619043fa851307b22652082c489115a0cb400b863f0c76156c2bb85ef132a144c50e8aa9020a30ac52f864f11e503de01185cb028e1d6c070893b12ca01e43ac8bc508ee1d5c4ce8239131e03dc4c6894508aa15b455d80a5814a211c42288a9138e193432c45898e2a1ce225fcb7b19150f663008c8c82570344067895e81ef008c2e5814707b208343c980e10eb211dc25b80190bee142c39a84bf089216840bc817302ee2db46ab842d025617cc2ac40e1828e084c07b83d901c10dc64ce89951b16263207bc3710af2008c2e58147062e1d6c3ac84770eae25144ce8965132a26344c7823901b63a0c455816f109203da070c1470046172c3c9844d156e1cd4070416f82de051a1b8c0230b961d5c0a384770eb61d64109831706e218e43028ab7096e18fc28585a1097e25144ce8965132a26344c7823901b63a0c455844d10920f0c07b44bf87b206cc6898074851319c4282806100a21cf433e828886ef0a4c14a89bc86df15fc1bb435b8ce21cfa011c0191352008c359414780321acc4d440699ace15e41f6402380461a246948325017a1cfc4c684ff097a38fc56940238046051c034894485df1c4434d424f842611320a3c5df07b237c2034c0230dba1d6c4b28759131e036c034802112ea0c9456980bd065626342b6893b04262ecc4bd844d073e090c3ab8147133901a6034897b02df0f0c050406980461b743ad89650eb2263c00c89a90f0e0e7c034893b0cf205bc11782390042090c13581cf12ea0b4461b828d03db))) (q (q (ReplayFast.packedGroup 6 0x168c0e3844a823b075c08e4117897a05ec08b41cb86b61e3c0184183862a162207cc0f90b9e178456984bc81f31d5c01883d30b4a399c12183c307260c7c34c801901f212040c1857b0ab624ec4ce898f12f625940f3812b00f230dc196823916562c1c42380351016231c454813b0a5e040422789d3095617bc153418396ea2dcc2ee40f9932a00c41e98e6704860f0c1c98019133a263c4bd8965065a0aea05fc4bb01020ac41984031863e08ac34c803104161e4c2cf8ac7064a1ce422684450e2a072c5b6842c806300c418f8325089a11140e5869901f21cf42508475017d03e638a867d169a020a05fc5090e6a28ec0414031863e1a6433f871500621d0c6f34031863e1a6433f87150d0a0c94018827914762832018c759063e1a643ab867f017e1cac19284ab1aba00c414540bf863e1a64342875904561d6c33f8269064a1c543ab80190d361e4c07c859f0b3a060c05f85590016161c0248a210515060e19281831592020a155c98f132a25ec15c896484570aac18f869905e60abc34c822b0cfa0eac72c84bc85e70c7c34c867f063e1c3437042ab8eb20c7c34c82ab055f26bc37042ab8d321b5428484fb097a1c3436e83ab05561ce417982af04d51b5634c8ac50daa12f2370c4bd09f61b56375835a8b731b542dc805d08a61ff218fc759063d1b161ff877f10aa249413b84e10f3e0a5414787c91111196e1928674863f0c7c4c68b7d096e1d5c00c8723133a263c006832506561b041ad869b0a1e1ac4053865a8d830cac1928019131e15a422a83f90d62399c0528675178902961fc82390d7a0294355c32b161a0d2c1ce86aa8d6308e406d8aed076a295234dce6703e21e4a33ac20508990c7e569831f097a0f4c37584d906b719c456d431f931a25944c78757133a12f43758675063e0f2c13584d906b519d600c86eb0d362bbc455884901b608e40a486750d5725ec1e18b3d00f224ea34dce670b8e1e4a34ac5a50b6a19e6733879285671a6415946738a062b8a31ac57106d6154a137c14704dd185e2118abd0842020c1d1804f0652165c28141b380ce06ca308c25f184114c61d1858c873303ac2ec853885470e64151853102f20e3a306c5671681182e4e888ad19b9181e37e858c8c071bf42c044cf82ea133a023c04701ce057a2f9cae10aa102ae027850700ce02aa1f0c59b07c2038a2f4c403189507ee31c8bf903f6020a2f3c5030bbd179655e8cee8bbf19c433f42198a5216320c3c187043117760c385e687cb061c1f240fd830e03f203bc18700ed01ce0c3807281f3061c07c41b3836625120d7c1af128906c60d8894487bb0f744a241fb83f625122e9c5df128917362ee89448b9717344a241f983f22512033c0671289068e0d18944835706ac4a241a7834e2512036c06d1289039e0738944835306a44a2420984122512102c20512890f361e6894487830f044a243d187a2251206fc0df128903a607489448b8f17944a2417982f225120cec19d128906860d0894482e705cc4a2417182e225120bbc177128905d60ba8944885b1e5421645a78f2a1c822d0c7950e3d166e3d189a88b1b1e944d445818f5226a22b9c60b135115be38c89a8884310844d44423884626a220cc4191351105e20b89a88abb18344d4453f8c2226a2299c71b1351103e20789a8882b10544d445298e2e26a2290c70f1351140e38989a8883f1e844d443a3883e26a201dc3a300750d761d285e883bb15840ee432786ba2922155c2ab0031060e1938182807f1ddc01f44fd801e169a1cdc239073508963b58224897312e42c0437b86a61dea163c37b058d0c663b7831885bb005c16e44db87422772265c5611b0501ee2b0807a89930dec53543c98b6a0f221d9c3330765129e53e84a6853b1e0414e414d8ede053213dc58304f50f5e1dc83d6898b157c3be44c181b62412197c249065d0ca61938328863f12e418f412d84a204b224fc76f1a65126e2c18d60892b1a5439b44758ce2296a232ca2d0a650c76130831c880315b4281433992fe0ce21f9c327181d0fae0388e0c80f30cec03c43ab8dba2b521bec37d1309027604e84da875301c42d285c913ba036c4c742e385c62f620f2c1e512890e562e1893286df180c4d442a789d61892038c90d00e21d64101c98f001e24ea038c90d075625141ca83a907260dbc03e806712f601c415384350a520b52038c6c107520e541d58945121a0dbc4bd820300ce36cc71483a9072a0eac4a2836f12f615bc1018071072613121b7c39512f60eac4a283a907260fac0b8808306de1b021f5c3ab128a243473a8a890d810f6e1d0898f178a16cc4ee415b8c82370c32a8659131a1a24227815a87ab08e41db8b1113b60c4a1e4c0d103ce0662190c5830a0a084c19043c58a761224028843f1a82047e5b481fd023d0d161fa8e8d1a7a0d121d9c3e906c10eb64b782d287330f244a2436f853e29c21b5c60713510d1e192824e847f08fc4d4433d81ae2e3219ac96512ea36644e2432f879e36ec16743098aba2bbc21f42f18c6a299a123c0010eb6269c093c9a50ee226141e787870f7236442b9849a80031d6c4d38001130a0f3c29089a90f5e0e5a000c1270eb6269c12384c1128a0c24078898f0b8203043af899d000225d409483b313520bc44bf8b5b131a1214197897b06661de43de83351866) (ReplayFast.packedGroup 6 0x44cd899d1356008c4c283b10ef21e2c4918869122e274400684e3097a1ad403180210d4a09e42f289750e7a190404085730eda0ccc1f483b3060217ac13d803f06c6097c21e893b04a201045de406b8d7a169400c89a70002266c4ce89ab004626141d887790f16247446a891710aa274400684e3097a1ad43548063131a008413c89750d1a19046e1876d06660fa45468653046608ec01f83630162114c4de40238006259400084e30032075a001c00d0032269c000899b133a138c25e86b51356018c35e85a500060edc11c80fb163e26343468278801b00644d38001133626744d580630b4a1c8c35980fb00d625941db83d505720032000c06300021acc07d820d00d6267401189648003172c2ce8019134e018c35e817b12ea072c2cd89850002038c4b283a3075225ea0bdc019134e17244c785cb0b3a018c35e85a502f626542cd80e300020f9c4b283b901b631a4485884713760404454891d0aa6156c483417b8b3a166c2e4898f0a2614ec2e5859d0032269c031872b000214a44b2832b1616156c31e8d6702f5043e08781f6841b03ec00c89a700c61af42d28337133616742e485cb131e08344b2800100d6166a106c3bb01b6136c4bd8207137624743c58773081e038a103c9c5038106ae4c780db1276087c3a68bdf161626ec3a5891d143103ee00c89a700c61af42d28505040e259407d833713361a7c3ae83b70b3a167c190898f178a24ec26d86d912f626542bb820d184633446458a33156e1cf417b839081f700644d3820712ca018c35e85a501f617241b38321178a09ac26d854912f503ee27184bd0d6a0a9a011c5c90046263a035c06b072e138c0d580190ebe0d9a035ce990ebe01ac07d8c3d133903ee10f806b00c61af42d28019134e24ec4ce898d0ee619044ef84551962234446c8c750ea627444548393080214bc07d80d112ea172c4d5811107e2066a035c67100d5087e2f1893a840f0004153406b8ec200042718019064a082c39e8b930c6612ec129400189c61ad400c82070e5a1ad439484e30032000403582fb055612f42e4821e84a324ec007898480d70944141406380c61ca4396801909c61ad4035825105060bec0108207048e095c155cc8b06fd094e103837e80d7018c395872d0d6a1ca401084e300320724155834717720bf403584bd0b9626341578a8500960b34145841b04a601da157c9650032269c17e82130e5628cc04181d90c7a156c2bf83e5066e25ec4c7899d051311542c9428785fa169c2cb81c780960c52035cba500a20a1c14440638042071c15582a700d6121401081c703920064271806305560c945dc86bd0b4a269c25e898d12ca17242e5898f01b60abc3b98a19123a229462389950af22dd2157c3470032103c18a83e50a160b3454242ab92ea26b44c242078ebe106a0e3c1c70032138c031875f040d0946128841b0491081e20d8246838f018c035802109c6006412b8325040e322c319873d0d42071c20d82f90a21081e15383250032112c1bf841b0d420944708820705f2001c13a40638042138c00c84bb00c6072412b81d7864a075c105c4c707a21132031c6db09c600841578409097601ac00c820b0e661cc403182ab03ae19ba155c4e309761b6c01082af00d6102410587330e62018c0d58019057618f427186bd0d6626344ce836b05621d844ca8159131e040426241ab80320aac1a340638042138c2d2801900c60d1c5dc821307260bcc2bf8b9303562d8415c83158832105c04142f3842618f40d281d905e5082e01086db055e102425d806b09c6169400c820b064a0d1c5dc82130e7a0e4c285863114660aac1f281a902b20754179c083082e0ae64d3898d133a2594189880f0865082e105862905710ac63b08b9301d1082e105873d157a0ac415dc62705731acc2cd42b18c7a1acc2b942af8d4a0a9c12b820b005d0a9e3528505140900be2c1805116e200bc66c4005800a0114140802d02be05542bc812e84af0df449d406392ca25d4031899c841707fc3198c7c80d701ac20484bb041619c401084e3003209e415387350c66142c3188a1b0d6611342258a33055e002c15581c904ae0f9468f80df1712020a157cd7104da020c0ea8bc303920aae0eb83d0854f19c439e83250d6509e6338859b0b1a18a40ec8c7c80d7138c115820b0032138c20d897f0ce20084153828304da09a43598549191601ac39e842d089a0dfc31486310a0a075404b81c904f205642a889a7101a26344bd899512ca267422a855f0b250a9e01082c9049207241a386b28417197427186db041619c4141826d04561cf435986290c66142c31885050896020c0ea867f04f3154c241422b8d5a12f2105c325157a1acc2b9859a840f1cf4145850b00a5075e3b08b928397105407141c78d4a384420d84b3166a117a0bdc9950ac224ea08ec9a7132a24ec3b984ca8223081c4d340318062140c2c68419156e105c04182b30b3608ac2ae84830bbd03e64bd839d12c900c618f8699022200c46948a088063044418f869900622adc159873d01061a641368683094211d2018c0f9023a03e418f8bed02f61d64018417b8c1e274a018c03107a6399c1e1831f00322c9c4f781c90555044607c81cb0e2a0c7c28480830e5e13ec38684bd17da044407c8715063e072c284808309f61c3425e8bed0e5e)) (q (ReplayFast.packedGroup 6 0x82c2e1803a881b0dac4ca4139801e0c541f0813906320f3c6cc4139801e0c5410a840f12f60f9c1f0836b0bde267420689950382080c085876f066621344288c6d113e263c24f85430a32128c4db818d11721b2409c440d801e103c4bd8779062a085420f83e106d6156c4ca85610ace07044c6898f0406141c194884d0c7e10ac48c85a50bb20e9c3c543e18ae6003c206800f06d615cc209831504aa103c4bd877907c20e9449d8215133a1b4c5b4824f06a219942bf898f132a263428984550bce17041e887628827105425f8ad087c32674007857307c21036568821312750f8600a89650ae62da42a4897b06d60c5410a8319012e095449d828986a219942bf898f0512263212ac2150ab6199449d418d87421de44db8857123227641c2878b018205840c685a504a90ec63bb877518ad0dd6263809708910dc62b7858c867f0f3c10984d2860f175462042bd8a0e2f1a10ec57d0b1a038c299856f0ae60dbc6458083097a141c605420387ce103c7178b0283ff172425e41f38202042c31a89948247103c091412198a60cfa074c36b0aee308c0d340898ae618e200ac2471275003e0078759001e267401081210945003e0748015130a263c007893b003226944ce802112ea02242bc800d0b120c2c2b78e0f16f9022600a8985131e00844ba80e9003226943c38995011203920bac1750b3616e40ff85be81131dbc183899d0d9a003c49d807104720de47078439065620fc42289d1106e271c0a682bd05822d8c4c6808900b601640ba83e706c20d8c1708221021a272a0bac0e30b1a15cc2dc4089933a10e44dd88671276104c4bd8a45051e02240f940e9802a26144c7899d001e24ec00c89a5048e00844b2801700e203a406d8975135a2ed441f88dd02ea0dac2bc800d01c6162437e83e70616242c2b781010c821a2c2f94175801e24ec01080e9048e25944ba8bb5107e27444d680db00e200644d28787132a144c573898d0b0601440ba820308b611741b8821d12f50dc600b832b0c8227c44e88ca50c9e0ecc3c1810d056309744de4203976a20fc00b832b0a2619044f8868b108a271c42388a911ba036c29586530a5a1afc36587250b5a19b43e8853d194a1e120bac5830d3a05d42cd85b90ade07fc185863882eb091c4b289750656005c2b985b90b1a0f9c340836081d300641ee85d30f2610d420684bd06de168c0bc81730b36038c1f08533085100564c28203131e177c074857906d614ec00a8985134e05d44c687bb134a03d42e741758a7600542bc836b09121eec4d280f5001a038c29885290a06178421440e98042269c4c2899d0762178c4d289750242259407485c102ea2634282808100c21794243850282eb2654244859f06ea120c344868d0ae60dbc2818a35157a2452074c9950a262674369866f01d22dc44c684830abe13140ba83750b4a18ec275837105610dd62cf868d056105d63b785ef0ae618b43138abd02ea25ec1998779011e190423d8374811f140c04745e798b61e2a262c159020213142f345e38f7626121a8c0510b06332c4b141758f320d440d881750e8d177e4ce85df1309178624282ba81eb03d464244ef8a0a13bc5f445df8406008412389650243269c09089748b9f173c298c36b001a14c407145cf86d6003407182fd16ae10a42dfc1d512c513de28184f6867f11542898017163a32c4329833f0f1237322dcc5830a6615bc6b380830616357a2cfc5130abe167a10ec3cb043a359c0ae81011226295c475459f8da611544b08de884f714840064081810209ea2c4c36b001a18e430f80e28b0f1424041455185f2020a298c2fd0846020a284c42104310ace15982cc805f00bc18b40778afe01da25fc415097d04be2b9812e89df000431b427b8ae609ea276c41505c90df6192867106f9138e263840f0782111a269c44d088e106424c44a181c611242b984988827174c1e687930cde00642c186390c7e15cc26c85070826020c2108dde88eb1ad44d943ab9596111215ac3150895001e00382b50d710a9612e87f8854316fc02e8451185613bc45284d28347035c0d1423f848608fa0d3c31501c5068e03d8c66834309ac15282d105b20a840d181a70342019c036808308922e1c00543a98ba619e21d1c4e505b10e7655b87b687230c94105438987a20814223844d08322ada1bfc41f0c7505c6563817101050df6281873d0a160b32198c5ef0c050c861048082863f139c039430d888a111c1868c8a8633085465e42d586460c5210ec421043900a616a82d1005201ca179c2130c790bb6109804b062a0b962258b6905bb15cc07142cd862a094215dc5790ae632ba158c5030b350abe27685b8855726f465387831a490a7e1b580e284f315c44ca4257934a2674348898c84a719fc006848284a3140c2c64233882a112a10ec29f071108460038cd305da2182106c0d70a26042c18c8b5f05ba22dc644884910a61184586836510da0b94416821c833f067c3a141d78bb215c426388b5036906960ec81d50aa505ee000873880ef2ee41f28a330a160692035c671135d018e1f280771466142c54240238ae61602006c36b0b35000e1b582108003138c00c8001097a1ad435b800d0006259401180630a62166c315862706d61d844c78b9304a21e64074866102b1018e4bd806b0a0a1af42d28019134e) (ReplayFast.packedGroup 6 0x5941818aac815f1a9430b850903ba038a045c0af0eb626144b28043127626740368965015e003c0458759130a07041bc8439107e27440ba88eb0202238c42289c7115a08e400b898f02921224352815704be09740da8995087e06cc294855303bb157429f8d2907e6020a0dac379087220fc4e888eb1376219c19580711892144c0a6810d14be1f343e48c9103c210f20d9c6410b1a166c2f781d9157a1ce435e8d290caa157433489951892331a0bac3e707d225ec1e681750a4214dc3c9838b02f234a20bac3e70b19055e352898f002e140c12886870b360ca44ca85ef03b2020c6248cc708f20ada0a4c1c1131a2fd4338850304a2286c2cd83e701ce076447588e3157a040412c808f1bfe19cc28780a70aae055a045c985091a003a036c00f133a02bc4c2814900da26941fc84f70eb607044b289ad02ea0f2c4bd8b8d00e21db40f585b5176a036c41f8847137627443f08867076607140cc8a4504be058c045883a82eb010c49d81c1065601c40f589a512fe0fe43c987590b4a263c5da80db1b9e211c4ca87e1115206641848aef00aa263416c80510d4a090412584dd001633e42ee406d934a25fc1fc83dd0f26171c0f884bd0042148403687390e76163435289bf0a1d05264c287bf001d01b61ee82a300da133c005406d80da092c16b41398aba274a073c0e701be002a057c9a7130a1ef4007406f8ad228fa007c99d001e02bc00c89a503ba0e4c1e98e670292090c1e1897b0272322c25f844103f601bc6cc81b480df2674095806e827302bc3ac800f015e13b40a4899d05ca07741f383d31cce04ac1e1897b048600644d28965036636644c7836b001a0db409c898d0aee18e20a4c0af133a003c49d81ad03ba399c4bd82130cbe00745be8149131e15fc2eb86390ae60dac56886650629052611c8019134a036c0a48227108a271c5b1898d02ea258c5b8857306d633220eec319062a07720fdc5330b190776063858c836b0a7c4ca896512ea07cc06784070dee242c41f8847108a087445687dd138e038c4c685ef04dd017e4ca896512ea263c02f81dc836726544b28975131e03e470f418992f626544b28975131e03e427e413986162594113856e817706cc05d81b4826b26544b289750346263a057c0af134d04866dd837480d315e403481a903f503d610a857f0cc903c606885c10ada11541f140c7888e11141008886815f031c05780e2818f267400780af004207041f3840f08320c544bd8b690ef203c40638995063203d4090840d079d03d604b820b12ca36641658909080d031e042897b0042070418c839301ea04841e78e9900771b4c199877901a217041ae878b114a245c491892110aa031c4108383070a31941498295051e273401d87f30312116c3e4852f047604d43e94121872625ec199877912ca36641f2801707ae13240f9883f1376263c4e88855123a0d841c18a19020a048207ac20b12ca366407a412184420b8436180b681eb0214074898d01ea15c42ec8bf881eb0e8400b813106661de44c78bc50ada115461b8cb3154a327441f88471376041c4268855115224741b0838308620414170881681e3003c207897b0ef20c5410a841916d2267405780211276093c24d8393131a03c44ca82550cca15fc4c7851308aa03d414485c112ca179c36983ce81eb26744c684550a2607043b78393001e103c4bd83330ef210645b4809704161b4c4b285e7047216ac2de8b3106fa269412b836d069a0374065812081e3267400780af062a126c4c6841916d2093c1c9804b081e25ec3bc84170af201a407a8bf90182269421585a503521e2c48e88a511aa20d4406898f14c603c400183e50cf611a2057c00f0ae62da405784bf046502be1f0800f0ae62da41b5899d027202bc222844b0726131c4ca8d990a220ef4369897b0ef2132c74c40af82720f842b9836b001e2da42f7899d0382265408582030da60d943bc83a5091e02bc4c7849f0ec215f41c0857316d20dbc4b283e50472101c224884503b6322c31789c7167210d401a89a51a9e10a224fc99d001e0f8409c85ef06d615cc5b4820306ca1de44ca848f015e263c1c081c1131a159c3b0896507ca2e542c7448f933a003c2f7836b0ae62da41f08365074a07043698995098e11241e8896509fa08e4203898f107e21142ec88ad138e123c6a889a51a9e0872247c99d04721b4c0e0876f0216003c4c6856701c2150c1be874f04ae19521b2c6d3132a07043b7810b085e25ec0cd8965076e18541958239131e27a441f884513a2271c5818365082610142b3898d043a121c6d0815b1349104e26383c10891080e1b5899d001e0f8409c899503821dbc085857316d20dbc2f7851106ea25941dc80cf0c2a0dec19584c9131e20fc42388451376274445687dd138e24741b2820312f61de4137898d0afa104c041821d0c8209742f5851b086a2694215868b1a9e136c329823d0b86345221ac529054d10a61b8869d1829104e10a85070c7e16945bc842b0f1509be3b7810b0ace183424f85430a8e00e4247848b0e9e317c156865684070984137413987c215cc1b5800f16d22674207897b0ef204e410189951b32082c206c0af1d31080e007840f12f604e41d2899d0da61de418a808507ce0f842b98b69081a07041018333109a26dc42b8919080e0e0c3c58965052a)))) (q (q (q (ReplayFast.packedGroup 6 0x259449c824300ba08bc11e814908921634071846b039a0b3c04c818682930cac207897b127e20fc4e880d512750176345832b0c822c3441f8847108a274445489c715de195c22e893b00ba035430340ef9b76090c4d2893b07f211dc09a80ef01fe162c242822f16ea0b6427285dc81df03bc1f981dd034d042600d823f00d903561f38c3b06290346281826b056502d604b8dbb0ce9029e036801b011f025c6dd81b480bb15ac3458641161a211c422861b1152271c2d88c171832035443c888a8037023c00785d100ba01b400d85030ce20c9439e82cd014e028c226834f0515023e3ad805c80d7140c19282b280bb259405a808f00ba0ed44ce8239001e269c01081c103921b4c2dd8d2d109a01aa02ec99d003601b400789a703820cac02e80d112f6103c1288e8881a3263c19585bb0da60ed411c87791bc61e2c06080d90192245c491891f10aa208441c814905260a543e680d1131a0abc1558ca718be07a402c819481a3014434e8a0b1a16343c5b4819e811f02d44ce8965047200840e0808f03c20724068408f934e01b400782050212263c075808e821301b4102800f021225ec1e0801f05e104264d3800f133a37ec060808f9d12006c036800f0ce2140c192808f1bfe0acc39c844b0a1e0d9c20c8ba9168e166c2a5861281a320fc4e8806b934e006c036800f0f7226943388503064a37fc39c841b00d61d5412840b581a202d44b2800f133a24ec01081c103922e341148847119622a43f087dd107e27441da8239058e0cac06781e70b6a15ac35883c9038a2cb463f8d231082305c02c809113da204c3e4825b02d903460368e67036a0c8c5b4831503f2042205ac06d016a06b44bd40b5829625941968b8d00bb0ed44ce8239003601b4007851f0d62026c4c68995087e014434e848114420f1200dc05d001e006c2e8403b84fe2384212401b80da006c01d897b081e066a01dc05d134e003c036801b064a07c405a893b038226743208e99077616ec0f386d30ef21e2c491882101862484465891d114a245c2b580d101e210c46fb83c90b6231944c6845d00b208241bb803b0dfa20941fd8a0084130c9435283290e7a0c542758ae90b01080e1998c5f05bd07c61e881b5888a1134104831480bb1d6c00d401f864a06d200dc99d016a01b4007801f0036016e4b283b5047219040e089a70042072449d81e10da603842dd81e7019e211c42289bb0fc222a44e3891d0332062c32c878b00b6017428f83b08037006c0f5c965038226344d380210392038200dc9650472122400d89a51b42236c42481e192ca07044d3802103922c4200dc96504721904192893b0382269c01081c90da60edc588883f108e21144dd87dd1152271c48e86590316147c00d80c501a607ac3bc878b0b6e0a9468a401b83c2006c0f5c1b512f5006e00b85eb1bc616442db862303be0d0c00d810310e61ffa0f0c1b512f61de4310878a836b103c1e085090892038c0e6832083172f144c7856b0b66241a00fc0b500da003c4ce818b036a25941da8239002e19044c6893b038200840e481c30d1a007c19e81e706562e9c41884d103be20fc01c848b13a223741e382de836b2674007806d016a062c4b282391cce08b407f81b5134903fe4b28759131a25d436081b3178a263c34a80fe831725940c589a503820cac0da80210392252a0dac9651b42236c42482391cce08b43ac81b392ca07040e48bc51619062e4b281c1004207243ac832b127608e400b8641178a263c355856b107e211c30d89d1115226542d88c1701de07742cd80e30dfa0f9c207831506c20d8c4bd808504be041c14e8a0081df105c10c40b5933a003c03680ef016a062c0d989a50f7229d20d9c389099a26344d383bb0b7625ec36987790f16247446a89df1d31062e3ad80b482eb062c2228af9088d01be11c85b50d621d4c03740b5801e02d43dc89a700da259405a8175133a06b44bd822701b62e320bac00f145e052e0ba806c816b26744b280ef00da003c4c689a503820c9405a83b50296269c36984330b76235448e878b0ef225ec20789ef159a161a0a5c99d12ca003c195806d064a02d43588b8c816b0cac34680170c8208140ba86750896269c1c983c107ce1b4c21980e112f600fc46888d50ef221542f5891d07060e143c58295016a16cc31085b70fa2052c3ff418b88320e7418a41099cce111a077c99d01de2694007806d02122df45174109803a25d40c58239076a368419588db10920d2c3dc80db019903be007806d0316014400e83250d4a022c2cb806d064a11145c7834f00da00744ba85290b020c943528739088a2e3c1178051001e259421b832b01de14241f240ef87261e4469480ef0aba04244c7418b82ea0074028820502ae17420bac2051cce111c16a867482af0c94352808b089501b603689848297237451e88ad10aa190423d814b066608941ab83550a8a151c3a5851b0c3a0e0c603845906ed052615f818b070d02463f488bd007a17fc048862480db003c537875b00d902be0a68aae81172a4c2cb406d92ca010c49d806d133a003c0458a6f171a259405781c106f20cac35882e7131a2654343848c815f07044b280db0b6a08e400b83af03d60de470783eb0656269441f884713761ac417389d10fc2219c4c68995038a066402d8059015e25ec52283b302c6) (ReplayFast.packedGroup 6 0x195202dc671076a005c004805d17a2016c27f8c8b04da060c4d7841a80bb005c2ad8571132a0dec085879d0a85016e338863917a217bc285805b132a042c133405b8c1233aa020c0cf06560ed411c801713e21964249849110822a1c09e81e3031e01043ef82bf0522222a019c99d12ca006c01280090ee60704195802d131e04a44c28033134901664ce896500360094004877303820cac016898f0042269436987870472005c09489850c82016402d893b03c207ac0e480cf107e211c422857d054e02f446e89250fba271c37e86b500020d9c0ad84631aa211e42438cd903b619dc193813680b326744b280090ee60cac016898f00670c943c3803d00ee0d1a016c6d301b628644ed8d78804b269c5c689a7133a269400c8965003600240948985006201bc4c685b501b60ed411c81c100420cac355809b107e211c4ca89d10fba1f84012893b1b3215ac42083c91a4620c402c81b6804b1a941928009035a10fc0288ba5078a25ec21b8259005a346a00dc99d12ca08e40048129130a26940e08021064a0cac00d89a700ba131c032898f0bb235444c68025159e00cc41f897b13a2104c1e087eb07ce28cc49d850b059609e431f40258bb235440e4857f01d60c1c29c802502bd00ce00483ff076e0cac4ce8239159e0f5407080331a5620fc2ca828f13a221545df8a99105e02c40dd888c80cb0024094898500ba131c4d289650036269c1db8773133a1b4c0e0832b064a008403281c9089a112c1e083e712f601b45b8898d0122026446888db11aa2154424891d154613846bc81050f160a5406580dd0b5626f204cc99d001204a44c284c716e2263422a8325089a0f044bd844b07ce0edc3b986d3065608e400b86590c86191404c80cb01ba1f3440a809f122e04143c585ab1115027e42a86c5070a06fc5f14099847211543698659037a19c46f182170c9a1694741855b132a18e40ac83ed0a9a0ada048c99d08aa259411c80170012190415c868d1662148c0a7406d898e0c9422681c912ca03040d480e71af20c5c4238845131a22a44e384331d0619c41348995135e15e407b8c41097901960048129130a131c1958325133a08e456783d5107e16942d585bd13a201944bd841307821fac1f38a331276142c2d482cb0c7e26342bb899480cb267411c832b159e20fc4e8800907fe2a640198d2b052a02c40dd8c6e80bb006c01fc9a7007b1ebc004401b92ca07041958009025226144d283250042267411c80191cce00c433a87590c8224ec0e480ff131e2f140d9856b107e211c42289d11152271c2d88c17003600f451983f107e61174052403d9cce11241c5819d02f234a43c9401b90aa27444b2832b133a08e400b800912f603e43bf83ff15320e143a280f309c23114545400f8aba038a004c06d003602644b2800900ba006c036800f133a029c3dc802100f2033c1dc81e70b7626944ba8335107e211c4dd87dd0fc224742b2819302c200f44bd840f04c20e2a01ec0cf03ce287c1dc85bb03260cac00b87790186136c0b383950d7a1b0c27b88750fa219043f485eb0ffe0d7c2b58b2d1a46021c01e4009814e259449d80d100da017400d800f133a002400787b900b900264d281c10042263c1358175055225ec00481db041e1d0c0fe84410a5216042f7803f0d1219c43528485131a019435e873b0a1e135c25b84d50c2615d42aa81430a71019632087790772005c2dd878b122e248c48e89210bd6208446a88cb1b8e194c32a8453045e08d4032834103261fbc0b2816709e61f3c3ff85630c4901962dd877907721e2c48b88dd13a20cac00b84db0182032404887cf04b2201451e8112807f1ce439e8dff059201942874009855225ec3bc832b02ea09ac4c783b9002e16ec22583e7062a0214025809f0d1219c43528641131a002401f86bd0d861b44084881b107e23446e3813b0182057c5d4855b0aea04044ca847b1aa6320c12e818082770d2c11782350502329c4b7819700aa0b4a084c6410ef2215446e85eb070a0e0c0b2816702c60a64500851d04be28f201fc7790772005c3c5803f122e247442a88d5070a0e0c329865502ca058c22982ad05310026135817508960c54025809f0d4a19c4344841708320f9c3bc83b90b76042436186d10276293c45c80c1045e23b4048800904e904ee320832b107e21144e88855138e238c1c28dc704ba329a084c32b002e136c0c680c1109a270c5d440d19276006c03680d1055225ea068c05d001e267400d806d1d1209ac0ba802106be263402886a5171e0344164859701df14a439c409f81160a2c16484f680bb006c02e806d013309246dd83cf0a221134207831508ca026404f832f0d6e07b2048c1751b760a04025831508961d0c0a9852905fe0b1439d850f09aa2eb429c405d9c4e269c084801b00da029c007899d00ba03bc048898e81df090c20a84a5039607ec1d54091839225d46dd85b512ca24e4121893b026a0244117823501de0dc4071855d09d212f41d1879281df0cac2da856b1a46079c1f3840f062a280c4bd808502060e7c49f8b43165a211c3f388a915de00f2048c32b0b6a15ac69181a303ce2c3458388471016231c454814102762104577852f0b62305c01a80910202263422788750d3a120409c86a90956136425e405d8486263c11689750b6a03bc0e487231b76)) (q (ReplayFast.packedGroup 6 0x26344e88855123609dc12c828d08be0cbc1688049009e0c7a018c0090252261400d86bd006100a60048129130a006c49d80290067197c4d3402d865a0e7c004877f00360ffc138827705c200b2014c01b001204a44c282011916085424c89a7048600cc2ed803f0f1a00a201fc0090252261400d824305ea0c32019c99d001200140948985003603944d38019134a090c16d839f186e21144e3883f13a20cec3c986bd03820d4c1ff8e1f007e00cc348898d00be15dc02e403f873e30dc42289c7065a00243bf899d107e21544e883ff04e209dc70f83850442059c0198bbf04c620bc11e8c1c806700241ff899d13be00ca018c2491b760f3c2888465089900be1218ca0805b088405b40059c4e016400486b3003626944bf805b005a15fc109801d0552112c183802f03822634018803503fe0012018c99d003602d41cb82a912f60ccc017896512fe084c22583e7068e0e4c004801d0d7615fc18387730c821a342428031132a11ec01f88d1122e371c00285a50f161b0c3688041147a320c46f8101104e05640c0821b08cd0106199825f04ba02dc5cd8bd6800b15fc00d80090c72076421682f9000a11cc29c84670482349a01fc47b133a1a34320833300121dcc00d885511ba27c45518a3d0cda146c28c86af04be0974171839b1a8603642684031805e15fc1098307003625fc22582a9003a153c4d584bd0062385400d800903b218a421682fd061d00c60188008805f084c0174035881205ba018c63903b20bbc216402d934a006c4bf805b0382008449d876112ca3664195802d0a0a00fc2be86a5017a13bc1dc80cf000226ac2e28d510c02076c4ca8487021612bc01a8b2e805b259449d8d99003625fc4c6802d006201044ca856700da131c22640418ce2006c2b880410a9e26ac0b784bc806319c400d800904c200c4032897b107e26541ff89d10ae2238c02082590a9e26bc25e402d92ca0cac49d8d9900121da400d897f0ee6267428f86410d1a12140378995011a00b426483b9019e20fc423884513a221544f887e1138e371c03b897b07e237cc0a381db071a12c40b0819080ef0ffc54c891b00ee0e12046c99d0d1a190419580090ee6006c1c9809704c200c4067897b107e21141fb83ff13a221544e383d711c60e146e38077820609740b38d4880df26743468641065600243b487730036159c085847b19be361c12e806500da04841f382cb10b6213c41f88d1113624b43368705030101b61dc858f19fa0dea032c01b00120e4c04b82610bda0dea016c5710059016e4d28019134d01062ea84ff17a100c61c983df012d00b666681d6804b00243d78009025226144d3802d134e00242c2801b001204a44c28243004a24ec010898f1b7626741fc84770d2a1d6c09a8031090a162c07f8b75045e0b6427285dd034212f2018c0090252261400d847707f2090c6dd818507e6150427d80310a6e1c442568a2b0cbd00c600d80090bba00a425d82f70b4d009600487af004a00240948985134e00b60188584804b263c4ce802508aa1a3432080090252261400d8dbb0912091c4b281c1134e00b44d286a7016a036c2da8aef093a229c01a89c713e900b600d8009025226141218dbb048e25944ce86c108ee2ecc25c80b5095a197c1078a53005100960048129130a006c3d989a5134e2634010826b0d4a090c01880510116111200dc01b00121eb4713801b00b2269c0128a75001204a44c280210382263c016898d003626744b2823916c60cac46888db10aa21240d98213035a25ec07c877f07fe0d2c1c280c101b6058473385d3036100b60208e27134e1d6c0164033933a1904004870106661dfc3b4885511ba2494019838515fa1e7c28a816308fa21ec2fd402d931e00840e089a7005a00240948985003626744b28239076a0cac06d834b107e21144e889c71b421a74012805b0392084c2c18051035a2dc44b180b912f603f40808d3b19a5016e0048129130a1a7401683b503821224032893b00b626542bb805d12f60f0c18c89b31466031a032c129130a084c0d6896317b625ea02ec9731531016e1958009133a144c30a8e1f13f620742b08a5f0bf2100c04640598f5a0022020c0090f5a006a016c01b00121eb47138009025226144d380250752174c733898f098e006c391899d14ea07040108965047200b449d8bc50366072441f8847108a27443ee89c71b421a7402089950ac20b2c08589510bd101064d98475175e0bec2d0402d930a0af45b78962804b006c3d980088037269400d8e99004a26340208009005a1dcc4ce86d300b20eec0784025804a263c3b0801a807f131c2ec8d50804b0094282803f008204c4004802d0ee626743698787003601641dd85c1023a1e2c253857719a2245c3b28ab7124a070427782a70bde028437e831b12f50166012803f0722006a020c03f1276006c74c8025196a263400d834707a200b43c384cd0222084c0048773133a1b4c22a85c10626247446a89df16ca01644ca855f00810166512857902b203b408d800a8083144c2f3403f8d660022019c77f06e500b653a801a804b00fc00d833b16f9006e4d28009004a1dcc4ce86d30f0e006c4b28239025226140e08021065600b44c78059006624ec0f081c9107e211c42287af07aa22b43ee8837138e16942d785c30b8a263402d874f0082) (ReplayFast.packedGroup 6 0x7d2006caf116bd001e014806b000e261401a89a7007e1dc2003c01b006a01ac4d380070022003402e80e30832103c109802516d20f94127400d934e00440358007042600d400a869d0b06011c0068b9309ba1c9c0268573062a0392023c36f0936069a008c007006a01ac02380590022173425e856f00ba166a008c059008e001c0358213006a004402ec08d04260dac2b9848315a2107c33f4011806a01ac2cd80e3002218ea02cc04700d6001c1098035007e0dbc2e5863b013a01ac109803506de172c31d80e3062a028c054808d14c6017407380d0808f01ac0238006801b00d403582bd178e0c5427c8371097900261b785cb0c71001e4ba8965065600544c7806b006a00fc4d2893b039200244c6856d000e17041dc84c90be22c2c4dd844f0e9624743c586bd0d9e029a003c00912ca24ec0e48059002a2f1401a806b131e00fc4d28975098e138c4bd83a109fa26541b580070d9e136c2d2863b006a01ac006829f002315bc18a85010979001e01a8006801300d403580e90d3a12244b28015178a072449d89750656005c4c78995026a144c2b0810b00f616f456f800908f211fc342887704b221bc5f38cbb0022010202cc975065600d40358015131e0dbc07183e7081e0c544bd80850ef20e841118c371966265441f88470202274442a88a90272238c1c18385131a0b841108161161e168c2d28400806b00a400d89a70f5a02344b289a70d6601ac4d28325013e031c02c8035017601dc04c81c9089a112c031809100d2172c24182b7085a01f4302817300ea18e40d780e702a2298a05dc08d00d6269419280c7097a02c42fa409992ca269c03586b3134a016401a83b7011a00544c7897500ee25ec1ff80990b4a172c000859d01b6018c1ad890b127618c4080855302690266359807712f612ec4b289a700d6269402c8035076e023419280c7013e264c04c8063177203c421680df022d02664ba83ff131a00544c7806b1276087c2fb8b9f1c3e32cc275883f108e265408089d110aa2214300855904ee138423c828f04c6115c01b849680ef00544c7897512ca269c03589a500b200d41db808d013224ec5cf88471152087c5e2899300ee1694000859d026a14bc1ad844f0a1618c401980830aa604940524077934a264c035808d134e259402c80350132027c00a85f70a1601da04cc06307820d1a03bc3251466020c209860500ed01664d2832500d602344ba8015131e01642828be9196a0edc00080b1127634dc1ec85ef0c2a2652032c0b901f900fe2818671007e141403280990455016e017805a80ef168c5f6817d07ca37ca01acdbb0186023400a80c7005e017c01a8077132610ec23882610a69018e19280c7068e2ee4048806280ff322c07040598a0a09ac017873e807f140c129400780d6138c03f81e5002a025c6de80ed08320c5401f805900ce001c25e85cb017501a64c9842d03b201a206cc40b062102ae6dd812101560c52023c4c70b06014405c8047001601545a7406b8052269c4d089a71c963a240468503064a01ac39c80b10cfe0364241407f8a6601fa076c015018636ec07680a681e30c9402ec08d0122343402e405b80b603b621d82d880ff09b403f40e583f6020a070c40f04c21282016c02d1349010e49d8043130903662ae859a81a305dc0d740cd878205fa002c21100090026004820c8193250400240c783de0012061c29b000902de12680048163266c00240a78a1a0012052cd2f000902860968004813f33fc0024099892a0012048c8610009023634b800480ff24ac002407789e20012037c33900090196534800480bf137c002405d93aa001202dc2730009016620e800480ab0914002404f8d3e0012020c00908c100fe2088004807b11b400240338cc60012018c0090d2500be19b8004805b1a8400240298eae0012013c6a3000900960028697053636ec14581c70895006e3af8004802b1d7400240098c96001600280090199001601e80048013147c0128005800a263c00a80090252261400d802d004e03944d3802f039d009e0168015001204a44c2801b0ee607040108dbb03920f3c01884b30492030401980290b8225ec1d3878b122e248c42a882104ee0a3419782d100aa139c013819900e6076c03f807d085a110a019c01b005a005401081c9001204a44c28dbb041500b60048129130a006c10980330036091c4b2899d001204a44c2877303820084195802d01b617041dc803f12f601644d28cb5131a11542c9855b0abe265402086410d1a194426885150a2e08d411e804f0d8620a2027ce711431010600d800902522614109804f1b760104225404f800203dc4d540418ce2060c0d2842c807f006c0048129007e2612016c01b001204a405a8984802b006c00a800902522614016803f84260c72016c97b003600541238965001204a44c282130382197c4d380b5133a036c49f85c1107e136c42a86c30da200b200ac01b001204a44c28015098e025c6dd844c805300240948985003600a44b280a1024d00a649d80090ee62674094898500b213244d289bb123a286435e80bd043e263422a85f0802b005400d8009025218644c2401592f6267401485c1002a259406d89d909b620fc36186d110aa00b40e04015874e1704004877f133a04a44c2801b002a09241e781c11b7600c43c580f1122e))) (q (q (ReplayFast.packedGroup 6 0x1c005804912f6259400789a50032269c00e83b712ea24ec03c8005131a1214217800303e6265423d856700620094485884707fa0fec01bc7dd189500c649d81f3134a00644d3896500f2034c062801f107e0fbc49887c0803f001c00b89d1115a182c62285450a8e097428c85fd1c42231200ec00f134a00c4005c021001600a46c6400b801e002c00f89a5006e007200fc029134e1eb40038015042600144d2801d005a196c1928bb90122031c0458471009601d400f80e70352054402a8639050607642a8401f800e0c945dc808b0096031c01f8213003e029401c81af0002172c0bd80c9097a1c44318842d03aa056201cc1d102ee020c05882fd1411007e0198283000202c417c81af02e610b200ec01d1349002e010800b002300a44d3400b8f5a001c3b9896512ea0cac0e4893b000a26344d2800b0992033c41f8847137627443ee88a9123a00544c7821f0be2286421888410072113c22b845100be0b7c36384031401002e4d283250ee625944ba832b039224ec00b8005131a003c217800b076e00544c78bc5043e2e7c41f8847108a274442a88a9106e10c4028897b07fe2a6400f8c45070a1384081816b00221f2c40c8057012608dc44b82c080a3001c5cf88470fba20fc4e8832b085e104c1f38a3307e232cc47180851a72041c308403d8afe0e6407585d9007a04ca027c36b18610106109802d134a01045ac404d800e10bc1f3831501aa0d8404286111a71012600784e280830c940204047876e1e1c217810b00da0dec59283e507021012020c3150a16032439e800106fd00c6017802d00de142c18a82dd00610076003826b005e00b4037800b003a030c13e80c70a160a0c03983ac8073078c6264037803200b4031400b80de142c01680b50242025c5b6800a804f001c23d868f152a3702007c029001d007e003896503820cac01081c9127600940ef8b2b107e040c01c803713a2080c16f87cd06b208c43fc400f945e003a009c0071b76030c10280971b7a0c540258067050225bc167400f8052009c4d2800f003a0102007c021000e26944b2893b00f200144c681c3004e269c24289750656004c1dc85bb019e079c264834303be2cac41f8847132a040401b89d11196035400780b1019213ac31285ef0ab1004e00389a712ca009c4d28013076e25d4195893b00f200144c681c3003e011c41f884713761f74454891d002a263c2c58bc50312062c02485b318fe2c54200843101661b1c3a782b1058501260038965131a070c49d8485131e162c5e281891bee124c6008554808f269c4b289a500260edc4ba893b173e00d2020c007000a00b41928041052e14a43a14041800e0014016832508960a5c29082868027025c016800b8016004a01fc007040a0f0406c8443028a165a009c005134a0c9400940278052392a009c0c3134a00b402d400b800e0c940028097005e017c06182d9007a0b44033896f00a60a12002c029134e001c009800b007e084c0028015004e0cfc09180470776263c24385c100922694367897b132a1de4289878b123a22942c18b7117020132013c03f0f5a001c00a8040800b00fc00a801d000e004c10985830016009c00240478026084c2c1800b06d618e43938047172501360138b1a800b01445b8800500c901060208487134a0126009858300160c5c282804f16e60bcc2ce8b928083004c2c189a5062e1414020403f803600fa020ccd100021b7a01fc0150026002c01f893b12ca263c09583b90b8201044d2804900420722024c98f12ca03a44ca81350ac2144c36c87410d9e25ec03f826108dd010600589650772005449d812b131e004c01f8505009e01e410388471152309c4ca857706d633446118637000200c201fc7ad0ee60054009800b127626944b2898f025614141dc8079040e211c4dd88a9123a309c50c89950d7a15dc66886de804b24ec01083348027269c009800b004a265400d89650772070400a80270656263c04d822f1a820c947444025934e004c01f800b0026009c02880b70f5e1ee401289a4807f15ec028811f01410096003801d02ea0c941f285090b2d004e4d3801b0042001c00585bb0912072400a8965077224e449d8975131e079c58a8335065615ac2f88b05165a1d2c28b8515108e26ec0ef884d00261f8448e810707920e540c98041010e21b44388811040605b2005c0250016131c4d3803f01d201240748583098e00845b8835103520222024c0ad06a21064223403f996a394a005c01b004a269c49d803f0042002c4d280150f5a138c07481888017008426380150a0a02f407d80b10c7618040058188807f00fc4d284c70f5a02aa01fc02f0179009601289a700420814744800700a2055a012c01b004900c655b80ef010500960108007007e00d428f8489039200944d3893b12ca25ec08889750b66035c2b5801712d61de41ed8c3709fa1ebc58a8b0518fe1ee436386d7107e1d3c28a884d11be1f1c25a887510aa311447488f510ee31c423e82e9006219b2012c1c9007e00d44d3893b12ca25ec06b856b13b21ee442389a51152009402f403f934e1ebc3dc801f1349002e06680a5000e05e406684bb004e0f0401f80bf00162da4024828504ea12a4700403f82f212ec01383c104ca05c41918c8109520e3a01ac015131d00962278df6800f008400340119046) (ReplayFast.packedGroup 5 0x1a01ec5bd006900ee2d580348073144c01a403784ba001a018c667000d00ae2af8034804f037401a40258a4e00d2011c485000d007e23d8006803b170401a401981b600d200ac0150032017a000c00f0102007455e800117d1007600780070a0a160c030863706d6121a00cc1d300dd004e00780070186011401583ad050900464d387bd0015003e00d800300862592005c0031309001635980038036008400c800b12ca005c002898d001e25d40098041003a0ed4001898f01b6007c4ca8011000e157c289847b0d9e17045b582a1153a32e445787750eee043c5af401f800e0064007800b003d000e003800500821c8c1098485000615fc17680f502ba02e409783be803b001c020801312ea0cac1098017000a26342428029134e0ee400e898f01b6170401189950a26157c6238b0b1142237401382a912f61de43928a9c80470dac2bc86390e4e2dd45c9401d800e00142428003042603d46dd82b48027001c4ba832b0426005c002898d0052269c020868f00260edc367801d131e00944ca847b0a26157c17684e312f61de401d8031153a16ac2de87d11182003445b88af1166212442989c1104e226c44e8b490a5608bc461810d0fe205a4011825904be19ac1408a01060213d2011c00706d2328c1f386fd00462b42006c00d198d00c6003855f0a2611ec098801701820374065815502022d7c6c388af1166192448c888316861e2c3f3852502290096003801f800a1214027401d8426001401e401980420044003893b000a263400c898f0ada00744b2897506560724007800b0be217042608457026a213406a829e8033259449d801d12ea0064005800f000e00144c68485000626542b3847b03e6005c71384c907ae20fc1f388ad1b820cc42a3401d800e25944ba832b039224ec007800b002e00144c680290092269c4bd83a1003a263c2b68b9f084e20fc423803913290076003800f0052269c4b2800b009225ec1d0897506560724002898d00321a3c49d8017090a10bc28f800303e6265423d856719be097c04786cf00760074012890b1652211c0dc8036803b001c66f825d0ace11ec3bc83a1002e034c062801f0f9a202443f89170f16130c45b8853027e080a00cc02112ca003c4d28019134e24ec03c800b000a26342178975003a0edc01880cf0992211c454803f131e087c2f885c108621f0422881ab125e1b1c43a403f800e25940078019134e132441f89d1001600144c68485000626542b38325008d00c64b2800f134a00644d3801d076e25d4195893b00f2002c00b8005131a01244bd8031131e087c0c48b9f107e211c01cc9d10fba3114026829e8063)) (q (ReplayFast.packedGroup 3 0x26b403889b7138224641f58055004a08bc2278041006604644f1402f8016001400f802b0072259419589ad00e2005c01e803b0f1200bc42688af029a011c00681f7117e00fc6548054805f002c4b2832b135a01c400b89b7104e012c0298042802b0014071800500160f9c21184211562001a004c00500ae2694027836b04f6002439384bc80270054017805f12fe004a006c00d0069001e0578006801f0aec00740578cde003a02ac3450069014e1fa803480a3311c01a404f8af2003a026cbb50069000e001834880973a3401a404998fe00d2023c0071c6a00d2022cb330069010e58b80068083114401a403f8c8e) (q (ReplayFast.packedGroup 2 0x64026801d108e22a40288995009e09ec0078003097a2af40634007801600144d28001131a00b44b2832b135a01c400b8009132a00e4015801f005e01140248027004a219442688af1102011c2f7801512f61de41f483b3000e00dc18287d5148a231404a800d0062166417588590709009600589650656) (ReplayFast.packedGroup 1 0xd80210052002c4d387bb001600144d28011134e25d44b2802d0002008c4c68013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486810 : (runProg 6 (evenMask 217) (s2486810,get4 s2486810 0) p2486810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h122 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486810 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3410,(R u1 Z5 1),(R u1 Z5 1)⟩,Z794,Z1568,Z2409⟩,⟨⟨(R u71 Z330 71),Z3653,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u84 Z1017 84) u92 92),Z1799,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z493,Z3835,Z493,Z493⟩,Z1182,Z2052,Z2811⟩,⟨⟨(R Z647 u69 69),Z4074,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1447,Z2264,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z823 1),Z1594,(R u64 Z2447 64)⟩,⟨⟨(R u71 Z366 71),Z3707,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1053,Z1851,(R u84 Z2686 84)⟩,⟨⟨Z529,Z3878,Z529,Z529⟩,Z1224,Z2119,(R Z2858 u103 103)⟩,⟨⟨Z687,Z4160,Z687,Z687⟩,Z1507,(R u101 Z2317 101),Z3257⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3564,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z891 84),Z1635,(R u57 Z2490 57)⟩,⟨⟨Z440,Z3754,Z440,Z440⟩,Z1102,(R u37 Z1906 37),Z2757⟩,⟨⟨Z572,Z3964,Z572,Z572⟩,Z1302,Z2192,(R u57 Z2919 57)⟩,⟨(R u7 Z722 7),Z1529,Z2348,(R u64 (R Z3289 u60 60) 64)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3613,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z938 u3 3) u20 20),(R Z1735 u33 33),(R u122 Z2587 122)⟩,⟨⟨Z469,Z3787,Z469,Z469⟩,(R u7 Z1141 7),(R u101 Z1938 101),Z2786⟩,⟨⟨Z599,Z4026,Z599,Z599⟩,Z1363,Z2227,(R u122 (R u121 Z2982 121) 122)⟩,⟨Z768,Z1548,Z2372,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3432,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,Z1580,Z2415⟩,⟨⟨(R u7 Z336 7),Z3663,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R u84 Z1021 84) u92 92),Z1818,Z2647⟩,⟨⟨Z500,Z3841,Z500,Z500⟩,(R Z1205 u20 20),Z2056,(R Z2829 u39 39)⟩,⟨⟨Z654,Z4078,Z654,Z654⟩,(R (R Z1495 u89 89) u125 125),(R Z2273 u124 124),(R u64 Z3161 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z843 65),Z1600,Z2463⟩,⟨⟨(R u71 Z370 71),Z3713,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1060,Z1866,Z2700⟩,⟨⟨Z538,Z3882,Z538,Z538⟩,Z1228,(R Z2140 u58 58),Z2886⟩,⟨⟨Z697,(R (R Z4166 u60 60) u124 124),Z697,Z697⟩,Z1511,Z2332,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3570,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z901 84),(R Z1656 u128 128),(R u57 Z2503 57)⟩,⟨⟨Z446,Z3760,Z446,Z446⟩,Z1120,(R u37 Z1911 37),Z2764⟩,⟨⟨Z577,Z3979,Z577,Z577⟩,(R Z1312 u58 58),Z2201,(R u57 Z2923 57)⟩,⟨(R u71 Z736 71),Z1534,Z2356,Z3319⟩⟩,⟨⟨⟨Z288,Z3619,Z288,Z288⟩,(R u84 Z947 84),Z1754,Z2604⟩,⟨⟨Z478,Z3793,Z478,Z478⟩,(R u7 Z1149 7),Z1957,Z2792⟩,⟨⟨Z611,Z4033,Z611,Z611⟩,Z1367,Z2234,(R u57 Z3012 57)⟩,⟨Z773,Z1554,Z2378,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3441,(R u1 Z38 1),(R u1 Z38 1)⟩,Z802,Z1584,Z2427⟩,⟨⟨(R u7 Z341 7),Z3670,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1027,Z1832,Z2659⟩,⟨⟨(R Z514 u3 3),Z3866,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u84 Z1213 84),(R Z2060 u103 103),Z2836⟩,⟨⟨Z673,Z4142,Z673,Z673⟩,(R (R Z1499 u89 89) u125 125),(R u37 Z2281 37),Z3204⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R u65 Z71 65),(R u65 Z71 65)⟩,Z869,Z1609,Z2472⟩,⟨⟨(R u1 Z398 1),Z3719,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1072 u69 69),Z1870,(R u37 Z2719 37)⟩,⟨⟨Z546,Z3889,Z546,Z546⟩,(R u57 Z1245 57),(R u122 Z2155 122),Z2897⟩,⟨Z701,Z1515,Z2340,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3578,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z905 84),Z1723,Z2560⟩,⟨⟨Z453,Z3775,Z453,Z453⟩,Z1124,(R u37 Z1915 37),Z2770⟩,⟨⟨Z587,Z4013,Z587,Z587⟩,(R (R Z1335 u89 89) u92 92),(R Z2218 u105 105),(R u57 Z2927 57)⟩,⟨(R u71 Z745 71),Z1538,Z2362,Z3324⟩⟩,⟨⟨⟨Z293,Z3635,Z293,Z293⟩,Z958,(R Z1760 u97 97),Z2617⟩,⟨⟨Z482,Z3820,Z482,Z482⟩,(R u71 Z1165 71),Z2028,Z2797⟩,⟨⟨Z628,Z4045,Z628,Z628⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2250,(R Z3024 u60 60)⟩,⟨Z778,Z1558,Z2383,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3449,(R u1 Z43 1),(R u1 Z43 1)⟩,Z806,Z1589,Z2435⟩,⟨⟨(R u71 Z362 71),Z3696,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1038,Z1842,Z2679⟩,⟨⟨Z522,Z3874,Z522,Z522⟩,(R u84 Z1220 84),(R u57 Z2076 57),Z2843⟩,⟨⟨Z678,(R (R Z4150 u60 60) u124 124),Z678,Z678⟩,Z1503,(R u37 Z2291 37),(R u64 Z3214 64)⟩⟩,⟨⟨⟨Z159,Z3534,Z159,Z159⟩,Z882,(R u64 Z1622 64),(R Z2484 u128 128)⟩,⟨⟨(R u65 Z415 65),Z3745,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1077,(R u101 Z1892 101),(R u101 Z2742 101)⟩,⟨⟨Z568,Z3951,Z568,Z568⟩,(R u57 Z1253 57),(R Z2165 u105 105),(R Z2907 u128 128)⟩,⟨(R u7 Z713 7),Z1519,Z2344,(R u64 Z3278 64)⟩⟩,⟨⟨⟨Z261,Z3593,Z261,Z261⟩,Z917,Z1728,(R Z2566 u58 58)⟩,⟨⟨Z457,Z3782,Z457,Z457⟩,Z1128,(R u101 Z1934 101),Z2776⟩,⟨⟨(R Z595 u92 92),Z4017,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1358,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u71 Z751 71),Z1542,Z2368,Z3333⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3645,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z999 84),Z1765,Z2626⟩,⟨⟨Z489,Z3827,Z489,Z489⟩,(R u71 Z1172 71),Z2048,Z2802⟩,⟨⟨Z635,Z4050,Z635,Z635⟩,Z1395,Z2256,(R u57 Z3112 57)⟩,⟨Z787,Z1563,Z2401,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3424,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z795,Z1571,Z2411⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3656,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R u84 Z1018 84) u92 92),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2643 u113 113)⟩,⟨⟨Z496,Z3837,Z496,Z496⟩,Z1184,Z2053,Z2813⟩,⟨⟨(R Z649 u69 69),Z4075,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1469,Z2267,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z830 1),Z1595,(R u64 Z2451 64)⟩,⟨⟨(R u71 Z367 71),Z3708,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1054,Z1852,(R u84 Z2689 84)⟩,⟨⟨Z531,Z3879,Z531,Z531⟩,(R u84 Z1225 84),Z2124,Z2859⟩,⟨⟨Z693,Z4161,Z693,Z693⟩,Z1508,(R (R Z2325 u105 105) u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z180,Z3566,Z180,Z180⟩,(R u84 Z892 84),(R Z1653 u92 92),(R u57 Z2493 57)⟩,⟨⟨Z441,Z3756,Z441,Z441⟩,Z1109,(R u37 Z1907 37),Z2758⟩,⟨⟨Z573,Z3965,Z573,Z573⟩,Z1309,Z2193,(R u57 Z2920 57)⟩,⟨(R u7 Z723 7),Z1530,Z2349,(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨⟨Z284,Z3614,Z284,Z284⟩,(R (R Z940 u3 3) u20 20),Z1749,(R Z2590 u113 113)⟩,⟨⟨Z470,Z3789,Z470,Z470⟩,(R u7 Z1145 7),(R u101 Z1939 101),Z2788⟩,⟨⟨Z602,Z4030,Z602,Z602⟩,Z1364,Z2228,(R (R u122 Z2998 122) u124 124)⟩,⟨Z769,Z1549,Z2373,Z3338⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3433,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z799,Z1581,Z2418⟩,⟨⟨(R u7 Z337 7),Z3665,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u84 Z1022 84) u92 92),Z1822,Z2648⟩,⟨⟨Z503,Z3853,Z503,Z503⟩,(R u84 Z1209 84),Z2057,(R Z2830 u39 39)⟩,⟨⟨Z657,Z4106,Z657,Z657⟩,(R (R Z1496 u89 89) u125 125),(R Z2275 u124 124),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z849 65),Z1604,Z2465⟩,⟨⟨Z386,Z3715,Z386,Z386⟩,Z1064,Z1867,(R u37 Z2703 37)⟩,⟨⟨(R Z540 u67 67),Z3883,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u57 Z1239 57),(R Z2141 u58 58),Z2888⟩,⟨⟨Z698,Z4167,Z698,Z698⟩,Z1512,Z2335,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3572,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z902 84),(R (R Z1657 u92 92) u128 128),Z2541⟩,⟨⟨Z450,Z3762,Z450,Z450⟩,Z1121,(R u37 Z1912 37),Z2765⟩,⟨⟨Z579,Z3999,Z579,Z579⟩,(R Z1313 u58 58),Z2203,(R u57 Z2924 57)⟩,⟨(R u71 Z739 71),Z1535,Z2358,Z3321⟩⟩,⟨⟨⟨Z289,Z3620,Z289,Z289⟩,(R u84 Z948 84),Z1756,Z2607⟩,⟨⟨Z479,Z3801,Z479,Z479⟩,(R u71 Z1158 71),Z2011,Z2793⟩,⟨⟨(R Z621 u5 5),Z4034,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1384,Z2236,(R u57 Z3013 57)⟩,⟨Z774,Z1555,Z2380,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3443,(R u1 Z39 1),(R u1 Z39 1)⟩,Z803,Z1585,(R Z2430 u103 103)⟩,⟨⟨(R u7 Z342 7),Z3674,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1028,Z1834,(R (R Z2673 u20 20) u60 60)⟩,⟨⟨(R Z515 u3 3),Z3868,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u84 Z1215 84),(R u57 Z2067 57),Z2837⟩,⟨⟨Z675,Z4143,Z675,Z675⟩,Z1500,(R u37 Z2284 37),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨Z87,Z3524,Z87,Z87⟩,Z871,(R u64 Z1610 64),Z2476⟩,⟨⟨(R u1 Z402 1),Z3721,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1073 u69 69),(R u37 Z1876 37),Z2722⟩,⟨⟨Z560,Z3942,Z560,Z560⟩,(R u57 Z1248 57),(R u122 Z2159 122),Z2898⟩,⟨Z702,Z1516,Z2341,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3579,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z906 84),Z1724,(R Z2562 u58 58)⟩,⟨⟨Z454,Z3776,Z454,Z454⟩,Z1125,Z1931,Z2771⟩,⟨⟨Z590,(R (R Z4014 u60 60) u124 124),Z590,Z590⟩,Z1341,(R (R Z2219 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨(R u71 Z746 71),Z1539,Z2365,Z3325⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3637,(R Z295 u69 69),(R Z295 u69 69)⟩,Z961,(R Z1761 u97 97),Z2618⟩,⟨⟨Z483,Z3823,Z483,Z483⟩,(R u71 Z1167 71),Z2029,Z2798⟩,⟨⟨Z629,Z4046,Z629,Z629⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2251,(R u57 Z3106 57)⟩,⟨Z780,Z1559,Z2388,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3451,(R u1 Z44 1),(R u1 Z44 1)⟩,Z811,Z1590,Z2439⟩,⟨⟨(R u71 Z363 71),Z3701,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1041,Z1843,(R u84 Z2680 84)⟩,⟨⟨Z523,Z3875,Z523,Z523⟩,(R u84 Z1221 84),(R u57 Z2080 57),Z2850⟩,⟨⟨Z679,Z4152,Z679,Z679⟩,Z1504,(R u37 Z2294 37),(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3545,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z883,(R u64 Z1626 64),(R Z2485 u128 128)⟩,⟨⟨(R u65 Z418 65),Z3746,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1082,(R u101 Z1901 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z569,(R (R Z3957 u60 60) u124 124),Z569,Z569⟩,Z1288,Z2170,(R Z2909 u128 128)⟩,⟨(R u7 Z716 7),Z1520,Z2345,(R u64 Z3279 64)⟩⟩,⟨⟨⟨Z264,Z3594,Z264,Z264⟩,Z928,Z1729,(R Z2567 u58 58)⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,Z1129,(R u101 Z1935 101),Z2780⟩,⟨⟨(R Z596 u92 92),Z4018,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1360,Z2223,(R u122 (R u121 Z2979 121) 122)⟩,⟨Z758,Z1543,Z2369,Z3334⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3647,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u84 Z1000 84),Z1773,Z2630⟩,⟨⟨Z490,Z3829,Z490,Z490⟩,(R u71 Z1174 71),Z2049,Z2804⟩,⟨⟨Z638,(R (R Z4062 u60 60) u124 124),Z638,Z638⟩,Z1397,Z2258,(R u57 Z3116 57)⟩,⟨Z788,Z1564,(R Z2404 u39 39),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,Z1577,Z2412⟩,⟨⟨Z334,Z3658,Z334,Z334⟩,(R u84 Z1019 84),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z497,Z3839,Z497,Z497⟩,Z1196,Z2054,Z2817⟩,⟨⟨(R Z651 u69 69),(R (R Z4076 u60 60) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1470,(R Z2270 u124 124),Z3129⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3477,(R u65 Z65 65),(R u65 Z65 65)⟩,Z833,Z1597,Z2457⟩,⟨⟨(R u71 Z368 71),Z3710,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1056,Z1861,(R u84 Z2692 84)⟩,⟨⟨Z532,Z3880,Z532,Z532⟩,(R u84 Z1226 84),Z2135,(R u64 Z2861 64)⟩,⟨⟨Z695,(R (R Z4162 u60 60) u124 124),Z695,Z695⟩,Z1509,Z2329,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3568,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z894 84),(R (R Z1654 u92 92) u128 128),(R u57 Z2497 57)⟩,⟨⟨Z443,Z3757,Z443,Z443⟩,Z1111,(R u37 Z1908 37),Z2760⟩,⟨⟨Z574,(R (R Z3977 u60 60) u124 124),Z574,Z574⟩,(R Z1310 u58 58),Z2194,(R u57 Z2921 57)⟩,⟨(R u7 Z725 7),Z1531,Z2351,Z3317⟩⟩,⟨⟨⟨Z285,Z3615,Z285,Z285⟩,(R u84 Z944 84),Z1751,Z2594⟩,⟨⟨Z472,Z3791,Z472,Z472⟩,(R u7 Z1146 7),(R u101 Z1940 101),Z2790⟩,⟨⟨Z605,(R (R Z4031 u60 60) u124 124),Z605,Z605⟩,Z1365,Z2230,(R u57 Z3010 57)⟩,⟨Z770,Z1551,Z2375,Z3339⟩⟩⟩,⟨⟨⟨⟨Z35,Z3437,Z35,Z35⟩,Z800,Z1582,Z2420⟩,⟨⟨(R u7 Z339 7),Z3666,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1023,Z1825,Z2650⟩,⟨⟨Z509,Z3854,Z509,Z509⟩,Z1210,(R Z2058 u103 103),Z2833⟩,⟨⟨Z659,(R (R Z4111 u60 60) u124 124),Z659,Z659⟩,(R Z1497 u125 125),Z2276,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z859 u89 89) u113 113),Z1605,Z2466⟩,⟨⟨Z387,Z3716,Z387,Z387⟩,Z1067,Z1868,(R u37 Z2710 37)⟩,⟨⟨(R Z541 u67 67),Z3884,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u57 Z1242 57),(R Z2142 u58 58),Z2889⟩,⟨Z699,Z1513,Z2336,(R u64 Z3266 64)⟩⟩,⟨⟨⟨Z185,Z3574,Z185,Z185⟩,(R u84 Z903 84),(R (R Z1658 u92 92) u128 128),Z2544⟩,⟨⟨Z451,Z3763,Z451,Z451⟩,Z1122,(R u37 Z1913 37),Z2766⟩,⟨⟨Z581,Z4001,Z581,Z581⟩,(R Z1314 u58 58),Z2214,(R u57 Z2925 57)⟩,⟨(R u71 Z740 71),Z1536,Z2359,Z3322⟩⟩,⟨⟨⟨Z290,Z3632,Z290,Z290⟩,(R u84 Z950 84),Z1758,Z2615⟩,⟨⟨Z480,Z3805,Z480,Z480⟩,(R u71 Z1161 71),Z2022,Z2794⟩,⟨⟨(R Z625 u5 5),Z4035,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1388 u89 89) u92 92),Z2238,(R u57 Z3014 57)⟩,⟨Z775,Z1556,Z2381,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3445,(R u1 Z41 1),(R u1 Z41 1)⟩,Z804,Z1586,(R Z2432 u103 103)⟩,⟨⟨(R u7 Z343 7),Z3675,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1032,Z1839,Z2674⟩,⟨⟨(R Z519 u3 3),Z3870,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1217,(R u57 Z2070 57),Z2839⟩,⟨⟨Z676,(R (R Z4144 u60 60) u124 124),Z676,Z676⟩,Z1501,(R u37 Z2285 37),Z3211⟩⟩,⟨⟨⟨Z141,Z3530,Z141,Z141⟩,Z873,(R u64 Z1613 64),Z2479⟩,⟨⟨(R u1 Z405 1),Z3722,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1075 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2729 101)⟩,⟨⟨Z564,Z3943,Z564,Z564⟩,(R u57 Z1250 57),Z2161,Z2901⟩,⟨Z704,Z1517,Z2342,(R u64 Z3273 64)⟩⟩,⟨⟨⟨Z247,Z3589,Z247,Z247⟩,Z907,Z1726,(R Z2563 u58 58)⟩,⟨⟨Z455,Z3778,Z455,Z455⟩,Z1126,(R u101 Z1932 101),Z2772⟩,⟨⟨(R Z593 u92 92),Z4015,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1346,(R (R Z2220 u105 105) u123 123),(R (R u57 Z2929 57) u58 58)⟩,⟨(R u71 Z748 71),Z1540,Z2366,Z3327⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3642,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z969 u67 67),(R Z1762 u97 97),Z2619⟩,⟨⟨Z484,Z3824,Z484,Z484⟩,(R u71 Z1169 71),Z2030,Z2799⟩,⟨⟨Z631,(R (R Z4047 u60 60) u124 124),Z631,Z631⟩,(R (R Z1392 u92 92) u123 123),Z2253,(R u57 Z3110 57)⟩,⟨Z782,Z1560,Z2389,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3454,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z814 1),Z1591,(R u64 Z2443 64)⟩,⟨⟨(R u71 Z364 71),Z3703,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1046 u5 5),Z1844,(R u84 Z2683 84)⟩,⟨⟨Z525,Z3876,Z525,Z525⟩,Z1222,(R Z2086 u33 33),(R Z2855 u103 103)⟩,⟨⟨Z682,(R (R Z4155 u60 60) u124 124),Z682,Z682⟩,Z1505,(R u101 Z2304 101),(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3546,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z884,Z1627,(R Z2486 u128 128)⟩,⟨⟨(R u65 Z424 65),Z3752,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1098,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2753⟩,⟨⟨Z570,Z3961,Z570,Z570⟩,Z1290,Z2179,(R Z2910 u128 128)⟩,⟨(R u7 Z719 7),Z1527,Z2346,(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z267,Z3596,Z267,Z267⟩,Z932,Z1732,(R u122 Z2585 122)⟩,⟨⟨Z460,Z3784,Z460,Z460⟩,(R u7 Z1132 7),(R u101 Z1936 101),Z2781⟩,⟨⟨(R Z597 u92 92),Z4019,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1361,Z2224,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z759,Z1546,Z2370,Z3335⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3651,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1002 84),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2639⟩,⟨⟨Z491,Z3830,Z491,Z491⟩,(R u71 Z1175 71),Z2050,Z2806⟩,⟨⟨Z641,Z4063,Z641,Z641⟩,Z1400,Z2260,(R u57 Z3117 57)⟩,⟨Z790,Z1565,(R Z2406 u39 39),Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3430,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1579,Z2414⟩,⟨⟨(R u7 Z335 7),Z3661,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R u84 Z1020 84) u92 92),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z499,Z3840,Z499,Z499⟩,Z1197,Z2055,Z2824⟩,⟨⟨Z652,Z4077,Z652,Z652⟩,Z1472,(R Z2272 u124 124),Z3158⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3486,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z840 65),Z1598,Z2462⟩,⟨⟨(R u71 Z369 71),Z3712,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1058,Z1865,(R Z2694 u124 124)⟩,⟨⟨Z535,Z3881,Z535,Z535⟩,(R u84 Z1227 84),(R Z2138 u58 58),Z2882⟩,⟨⟨Z696,(R (R Z4165 u60 60) u124 124),Z696,Z696⟩,Z1510,Z2330,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z182,Z3569,Z182,Z182⟩,Z895,(R (R Z1655 u92 92) u128 128),(R u57 Z2499 57)⟩,⟨⟨Z444,Z3759,Z444,Z444⟩,Z1119,(R u37 Z1910 37),Z2762⟩,⟨⟨Z576,Z3978,Z576,Z576⟩,(R Z1311 u58 58),Z2195,(R u57 Z2922 57)⟩,⟨(R u71 Z733 71),Z1532,Z2353,Z3318⟩⟩,⟨⟨⟨Z287,Z3616,Z287,Z287⟩,(R u84 Z945 84),Z1753,Z2598⟩,⟨⟨Z477,Z3792,Z477,Z477⟩,(R u7 Z1148 7),(R u101 Z1941 101),Z2791⟩,⟨⟨Z609,Z4032,Z609,Z609⟩,Z1366,Z2232,(R u57 Z3011 57)⟩,⟨Z771,Z1553,Z2377,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3439,(R u1 Z36 1),(R u1 Z36 1)⟩,Z801,Z1583,Z2421⟩,⟨⟨(R u7 Z340 7),Z3668,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1025,Z1828,Z2653⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,Z1212,(R Z2059 u103 103),Z2834⟩,⟨⟨Z667,(R (R Z4137 u60 60) u124 124),Z667,Z667⟩,(R (R Z1498 u89 89) u125 125),(R u37 Z2278 37),(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R u65 Z70 65),(R u65 Z70 65)⟩,Z864,Z1606,Z2470⟩,⟨⟨(R u1 Z389 1),Z3718,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1070 u69 69),Z1869,(R u37 Z2716 37)⟩,⟨⟨(R Z545 u67 67),Z3888,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u57 Z1244 57),(R Z2143 u58 58),Z2895⟩,⟨Z700,Z1514,Z2339,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3577,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z904 84),Z1712,Z2548⟩,⟨⟨Z452,Z3764,Z452,Z452⟩,Z1123,(R u37 Z1914 37),Z2768⟩,⟨⟨Z583,Z4002,Z583,Z583⟩,(R u122 Z1332 122),(R (R Z2217 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨(R u71 Z742 71),Z1537,Z2361,Z3323⟩⟩,⟨⟨⟨Z291,Z3633,Z291,Z291⟩,(R u84 Z952 84),(R Z1759 u97 97),Z2616⟩,⟨⟨Z481,Z3816,Z481,Z481⟩,(R u71 Z1163 71),Z2023,Z2795⟩,⟨⟨Z626,Z4042,Z626,Z626⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2241,(R u57 Z3015 57)⟩,⟨Z777,Z1557,Z2382,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3446,(R u1 Z42 1),(R u1 Z42 1)⟩,Z805,Z1588,(R Z2434 u103 103)⟩,⟨⟨(R u71 Z361 71),Z3689,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1034,Z1840,(R u84 Z2677 84)⟩,⟨⟨Z520,Z3873,Z520,Z520⟩,(R u84 Z1219 84),(R u57 Z2074 57),Z2841⟩,⟨⟨Z677,Z4146,Z677,Z677⟩,Z1502,(R u37 Z2290 37),(R u64 Z3213 64)⟩⟩,⟨⟨⟨Z156,Z3531,Z156,Z156⟩,Z881,(R u64 Z1616 64),(R Z2482 u128 128)⟩,⟨⟨Z410,Z3724,Z410,Z410⟩,Z1076,(R u101 Z1891 101),(R u101 Z2736 101)⟩,⟨⟨Z567,Z3945,Z567,Z567⟩,(R u57 Z1251 57),(R u122 Z2162 122),(R Z2906 u128 128)⟩,⟨(R u7 Z707 7),Z1518,Z2343,(R u64 Z3274 64)⟩⟩,⟨⟨⟨Z259,Z3591,Z259,Z259⟩,Z915,Z1727,(R Z2565 u58 58)⟩,⟨⟨Z456,Z3780,Z456,Z456⟩,Z1127,(R u101 Z1933 101),Z2773⟩,⟨⟨Z594,Z4016,Z594,Z594⟩,Z1349,(R Z2221 u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u71 Z749 71),Z1541,Z2367,Z3328⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3644,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z997 84),(R Z1763 u97 97),Z2620⟩,⟨⟨Z488,Z3825,Z488,Z488⟩,(R u71 Z1171 71),(R Z2035 u39 39),Z2800⟩,⟨⟨Z632,Z4048,Z632,Z632⟩,(R (R Z1393 u89 89) u123 123),Z2254,(R u57 Z3111 57)⟩,⟨Z785,Z1562,Z2394,Z3386⟩⟩⟩,⟨⟨⟨⟨Z61,Z3456,Z61,Z61⟩,(R u1 Z817 1),Z1592,(R u64 Z2445 64)⟩,⟨⟨(R u71 Z365 71),Z3706,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1051,Z1849,Z2685⟩,⟨⟨Z526,Z3877,Z526,Z526⟩,Z1223,Z2117,(R Z2856 u103 103)⟩,⟨⟨Z685,(R (R Z4159 u60 60) u124 124),Z685,Z685⟩,Z1506,(R u101 Z2311 101),Z3237⟩⟩,⟨⟨⟨Z178,Z3563,Z178,Z178⟩,(R Z887 u20 20),Z1634,(R Z2487 u128 128)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3753,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1101,Z1905,Z2754⟩,⟨⟨Z571,Z3962,Z571,Z571⟩,Z1291,Z2191,(R Z2911 u128 128)⟩,⟨(R u7 Z720 7),Z1528,Z2347,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3610,(R Z269 u5 5),(R Z269 u5 5)⟩,Z935,(R Z1734 u33 33),Z2586⟩,⟨⟨Z467,Z3786,Z467,Z467⟩,(R u7 Z1139 7),(R u101 Z1937 101),Z2783⟩,⟨⟨(R Z598 u92 92),Z4025,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1362,Z2225,(R u122 (R u121 Z2981 121) 122)⟩,⟨Z764,Z1547,Z2371,Z3336⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3652,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1008 84),(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z492,Z3833,Z492,Z492⟩,Z1177,Z2051,Z2807⟩,⟨⟨Z644,Z4064,Z644,Z644⟩,Z1406,Z2262,(R u57 Z3118 57)⟩,⟨Z791,Z1566,(R Z2408 u39 39),Z3403⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486810 ok2486810)
