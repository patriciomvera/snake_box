import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2296212 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14228185172) (lf 286739) (lf 286739)) (lf 1044931881915941000) (lf 101553310987325458780586000) (lf 62129856716849)) (node (node (lf 1543675923) (lf 13892943916) (lf 1543675923) (lf 1543675923)) (lf 11879702701) (lf 103972048137830297584173080) (lf 16712081633)) (node (node (lf 10404368998033204142098) (lf 15034081376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844155546) (lf 53332690001951) (lf 3391803)) (node (lf 15100813465) (lf 98531217821735768159698950) (lf 8121032745) (lf 3359079))) (node (node (node (lf 13745036271621) (lf 10200973336) (lf 13745036271621) (lf 13745036271621)) (lf 1053937981860438178) (lf 12544200349672429731860) (lf 1007667)) (node (node (lf 46732801187861) (lf 15033172020) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 123709622395033) (lf 3547567)) (node (node (lf 121506572230805) (lf 126458199326806) (lf 121506572230805) (lf 121506572230805)) (lf 11658900734477227884572) (lf 53332287299617) (lf 3375433)) (node (lf 3557072931) (lf 119310502125705) (lf 1925227) (lf 3482023))) (node (node (node (lf 9887797121271134789636) (lf 10469408796) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8707709976289488486564) (lf 103367511432038939215151174) (lf 8121032793)) (node (node (lf 118209782161559) (lf 138550679928886) (lf 118209782161559) (lf 118209782161559)) (lf 3691405351) (lf 53332555816989) (lf 3244315)) (node (lf 4228112411) (lf 11732412989545260630046) (lf 7315431461) (lf 3195219)) (node (lf 56628540137507) (lf 1925339) (lf 7584194605) (lf 3391869))) (node (node (node (lf 927837191354318982) (lf 11274838056) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 53332287348809) (lf 14020088513050138345532)) (node (node (lf 88520954929289) (lf 15033172035) (lf 88520954929289) (lf 88520954929289)) (lf 8120623145) (lf 139103053766813) (lf 3309867)) (node (lf 53328528793625) (lf 680003) (lf 1071984270166769830) (lf 3359067)) (node (lf 2751782949) (lf 1695823) (lf 1135039063399170220) (lf 11274616839)))) (node (node (node (node (lf 2483200005) (lf 15033491552) (lf 2483200005) (lf 2483200005)) (lf 58827831861283) (lf 8855446076609906966728) (lf 13577312605488510992432)) (node (node (lf 1220629) (lf 126455380754476) (lf 1220629) (lf 1220629)) (lf 11879686313) (lf 119311441764505) (lf 138555110064352)) (node (node (lf 119857371906203) (lf 16107823216) (lf 119857371906203) (lf 119857371906203)) (lf 103366643761306) (lf 105784551419033653416149022) (lf 3162431)) (node (lf 2885984291) (lf 1035945575865442438) (lf 66527500509225) (lf 3506535))) (node (node (node (lf 79790579942186610048679940) (lf 109961363914776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 121510599237829) (lf 8121147495)) (node (node (lf 14228324501) (lf 16912449588) (lf 14228324501) (lf 14228324501)) (lf 3959840803) (lf 8265118743802991411352) (lf 3211535)) (node (node (lf 121508719730837) (lf 126458870415456) (lf 121508719730837) (lf 121508719730837)) (lf 103916399599773) (lf 12986944728738332016672) (lf 3490121)) (node (lf 3557105701) (lf 8560262142083443769540) (lf 13355992209000642732074) (lf 3539315))) (node (node (node (lf 112160656195725) (lf 13892812828) (lf 112160656195725) (lf 112160656195725)) (lf 8707709976289488437388) (lf 119311441649815) (lf 1024123)) (node (node (lf 963870386419851398) (lf 13893058618) (lf 963870386419851398) (lf 963870386419851398)) (lf 34638307581975) (lf 68725987057749) (lf 3178785)) (node (lf 6375858207) (lf 12819292335) (lf 195720049623076) (lf 3375445)) (node (lf 100616656707747) (lf 7315497029) (lf 8389501005) (lf 3506557))) (node (node (node (lf 5435957257) (lf 116559507521576) (lf 5435957257) (lf 5435957257)) (lf 1450033) (lf 48934106505241) (lf 16980353213)) (node (node (lf 119307280490633) (lf 16912449603) (lf 119307280490633) (lf 119307280490633)) (lf 8120606745) (lf 139103053717709) (lf 3178801)) (node (lf 10625473221738958618640) (lf 5704851525) (lf 7047274569) (lf 3342687)) (node (lf 26940786647049) (lf 909391) (lf 7584211047) (lf 425991)))) (node (node (node (node (lf 188423) (lf 16107233392) (lf 188423) (lf 188423)) (lf 102816082665643) (lf 6107603027) (lf 16175194289)) (node (node (lf 46731190509587) (lf 12214255668) (lf 46731190509587) (lf 46731190509587)) (lf 16174686381) (lf 136903762043081) (lf 3252619)) (node (node (lf 15944730714125) (lf 16913129596) (lf 15944730714125) (lf 15944730714125)) (lf 33539064504349) (lf 1843297) (lf 3547567)) (node (lf 1351843) (lf 57729796874309) (lf 136904835915945) (lf 3211631))) (node (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 59927477723173) (lf 990910679573102740) (lf 974935)) (node (node (lf 47832447000599) (lf 12214460470) (lf 47832447000599) (lf 47832447000599)) (lf 3557187605) (lf 6376087579) (lf 3326223)) (node (node (lf 8117414157133615939724) (lf 131956831289446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 16980091037) (lf 15101305041) (lf 3260747)) (node (lf 3557072901) (lf 8560262142083443769480) (lf 1925291) (lf 3424633))) (node (node (node (lf 9961593105864873607174) (lf 126454307012636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 118761685827734) (lf 1007723)) (node (node (lf 2214797335) (lf 126456320278586) (lf 2214797335) (lf 2214797335)) (lf 12752183462) (lf 68725987057693) (lf 3326245)) (node (lf 12819095707) (lf 1564861) (lf 61029942616135) (lf 3490133)) (node (lf 127005875314855) (lf 14832771277) (lf 139104127639725) (lf 3408255))) (node (node (node (lf 82209907429036952849055752) (lf 131952670539816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695672361) (lf 53332287332377) (lf 1720442135784570974)) (node (node (lf 972865490711134344) (lf 123158724870216) (lf 972865490711134344) (lf 972865490711134344)) (lf 1531963) (lf 9298167940976811344028) (lf 3391797)) (node (lf 15100813471) (lf 97926090784102505085681668) (lf 62129454243881) (lf 3490145)) (node (lf 128104447402149) (lf 1958095) (lf 7449927727) (lf 12482723847)))) (node (node (node (node (lf 1237127) (lf 16912539772) (lf 1237127) (lf 1237127)) (lf 129205167038635) (lf 102157552558725185994768402) (lf 1007735)) (node (node (lf 29138736029701) (lf 647220) (lf 29138736029701) (lf 29138736029701)) (lf 16174686353) (lf 136903762026697) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 131955623329876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 33538661785629) (lf 53332690018385) (lf 3211591)) (node (lf 1351717) (lf 99135754491495030974873608) (lf 132506789159081) (lf 3375473))) (node (node (node (lf 24740957921293) (lf 136349643374616) (lf 24740957921293) (lf 24740957921293)) (lf 130303739125901) (lf 1761367) (lf 7986667575)) (node (node (lf 84023517438318590189256710) (lf 123157516910646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557072917) (lf 14967070875) (lf 3326231)) (node (node (lf 2214846487) (lf 138554572243056) (lf 2214846487) (lf 2214846487)) (lf 4228341807) (lf 1892515) (lf 3211601)) (node (lf 1368103) (lf 1794253) (lf 8389501035) (lf 3539321))) (node (node (node (lf 1302663) (lf 94569274638376) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 53332287348821) (lf 2072701)) (node (node (lf 84628054144109948558278664) (lf 13422362691) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3691421737) (lf 123709890978005) (lf 3408169)) (node (lf 14966841503) (lf 1450145) (lf 108203214782563847118569510) (lf 3473751)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 1135039063399416012) (lf 3539327))) (node (node (node (lf 10805715081) (lf 100067101294636) (lf 10805715081) (lf 10805715081)) (lf 11216124826914795126824) (lf 66526963769417) (lf 1720439936224313406)) (node (node (lf 32437539397651) (lf 138551887888456) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124558541550665754) (lf 1826911) (lf 3522869)) (node (lf 10805813393) (lf 1630279) (lf 8121098345) (lf 3424613)) (node (lf 1044931881915957412) (lf 53331750395921) (lf 1076488969238724782) (lf 1695751))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001415) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 101553901283135817486237712) (lf 62129722499121)) (node (node (lf 1812111379) (lf 116559775957036) (lf 1812111379) (lf 1812111379)) (lf 11879702697) (lf 123709622509781) (lf 2040049)) (node (node (lf 10404369013426501148690) (lf 15435874383) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104466222637226) (lf 6510338079) (lf 3440955)) (node (lf 15100813457) (lf 127008023060679) (lf 7047028777) (lf 3408231))) (node (node (node (lf 40133852209157) (lf 100065759117336) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064430763) (lf 12544182333624451366932) (lf 679987)) (node (node (lf 46732801122309) (lf 15435874356) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 136904298930329) (lf 3326217)) (node (node (lf 121506572230797) (lf 131955757547606) (lf 121506572230797) (lf 121506572230797)) (lf 12685107373) (lf 12986944728738600517712) (lf 3408201)) (node (lf 29140078370853) (lf 128106595147913) (lf 7449976939) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 8707655931444491223180) (lf 103367511432038939215151126) (lf 1693419988264484952)) (node (node (lf 118209782210711) (lf 12482797626) (lf 118209782210711) (lf 118209782210711)) (lf 4228309031) (lf 68725718605909) (lf 3293467)) (node (lf 6375596059) (lf 12819325111) (lf 195720318353476) (lf 3227987)) (node (lf 56628540203047) (lf 128657491869900) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 1187857) (lf 109962437656616) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 66526963769431) (lf 14020088513050138345532)) (node (node (lf 119307817394327) (lf 15435874371) (lf 119307817394327) (lf 119307817394327)) (lf 8120623129) (lf 123709890928845) (lf 3326251)) (node (lf 53328528777241) (lf 1613893) (lf 1908841) (lf 3391835)) (node (lf 22542605918217) (lf 663631) (lf 1957999) (lf 11275395112)))) (node (node (node (node (lf 4630683653) (lf 15435874311) (lf 4630683653) (lf 4630683653)) (lf 10994736874783114616866) (lf 8855378520966094717072) (lf 13577312605488510795824)) (node (node (lf 29138736029715) (lf 131952938975276) (lf 29138736029715) (lf 29138736029715)) (lf 97318390276241) (lf 123709622509769) (lf 3187075)) (node (node (lf 119859250970779) (lf 16643981391) (lf 119859250970779) (lf 119859250970779)) (lf 104466155389082) (lf 123710025195735) (lf 3277119)) (node (lf 2886000675) (lf 1646665) (lf 136905372803303) (lf 3539303))) (node (node (node (lf 92919001391241) (lf 10201194520) (lf 92919001391241) (lf 92919001391241)) (lf 26941055131685) (lf 121510599237781) (lf 8121147479)) (node (node (lf 14228357269) (lf 102266795671606) (lf 14228357269) (lf 14228357269)) (lf 3959840787) (lf 9150593986187708924056) (lf 3244303)) (node (node (lf 6936696433977169445004) (lf 131956428636256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021037) (lf 12986944727638820388896) (lf 3162443)) (node (lf 2751766533) (lf 7969930299079227113608) (lf 1941739) (lf 3252619))) (node (node (node (lf 112161729937549) (lf 116558702215196) (lf 112161729937549) (lf 112161729937549)) (lf 1433647) (lf 122060287959238) (lf 8389615723)) (node (node (lf 1253401) (lf 116560715481146) (lf 1253401) (lf 1253401)) (lf 93696104730988573316399126) (lf 53332555767837) (lf 3277089)) (node (lf 10805829783) (lf 12819292319) (lf 195720318058532) (lf 3391829)) (node (lf 127004935774371) (lf 5167947789) (lf 8389500973) (lf 3539325))) (node (node (node (lf 3288604689) (lf 117659019165736) (lf 3288604689) (lf 3288604689)) (lf 62125695688749) (lf 66526426882073) (lf 139104060407996)) (node (node (lf 720660063086346376) (lf 13893173320) (lf 720660063086346376) (lf 720660063086346376)) (lf 8120508441) (lf 121510330736797) (lf 3211569)) (node (lf 10805829789) (lf 4899512325) (lf 7047274537) (lf 3375457)) (node (lf 7046832169) (lf 1712335) (lf 62129856897071) (lf 1105972)))) (node (node (node (node (lf 319495) (lf 16643981319) (lf 319495) (lf 319495)) (lf 129204361732267) (lf 5704933395) (lf 16175177961)) (node (node (lf 46732801122323) (lf 12482723892) (lf 46732801122323) (lf 46732801122323)) (lf 11879653521) (lf 119311441666201) (lf 3285391)) (node (node (lf 51129237069845) (lf 117661971955796) (lf 51129237069845) (lf 51129237069845)) (lf 68723570860085) (lf 53332690051161) (lf 3178821)) (node (lf 11476983971) (lf 57730333745221) (lf 128108608430249) (lf 3285391))) (node (node (node (lf 900803498022609030) (lf 123155503644696) (lf 900803498022609030) (lf 900803498022609030)) (lf 90673421238059478307651620) (lf 120960776315028) (lf 974903)) (node (node (lf 47832446984211) (lf 13893025846) (lf 47832446984211) (lf 47832446984211)) (lf 29140480991253) (lf 104576584825608357357961242) (lf 3440913)) (node (node (lf 8117414155484147122316) (lf 136354877866086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905906333) (lf 15101304993) (lf 3293515)) (node (lf 88253503491431971867082756) (lf 8560262142083443753096) (lf 1941613) (lf 3449251))) (node (node (node (lf 1187975) (lf 131951865233436) (lf 1187975) (lf 1187975)) (lf 7449468971) (lf 999917878962077846) (lf 1007707)) (node (node (lf 2214797333) (lf 131953878499386) (lf 2214797333) (lf 2214797333)) (lf 12752183446) (lf 68725718556749) (lf 3211559)) (node (lf 14966579355) (lf 1564849) (lf 13208400242012188368966) (lf 3359063)) (node (lf 100617059360931) (lf 14027432077) (lf 139104396091565) (lf 3441023))) (node (node (node (lf 9731940489) (lf 136350717116456) (lf 9731940489) (lf 9731940489)) (lf 62125695672337) (lf 66526426865737) (lf 1720442135784570942)) (node (node (lf 972865490711117960) (lf 126457259802696) (lf 972865490711117960) (lf 972865490711117960)) (lf 34638710399019) (lf 9298167940976811278492) (lf 3424565)) (node (lf 88521223381137) (lf 117111747322053) (lf 66527500755017) (lf 3514795)) (node (lf 97318121824393) (lf 1712209) (lf 110620845065368920025317422) (lf 12483354682)))) (node (node (node (node (lf 1368199) (lf 85772107743256) (lf 1368199) (lf 1368199)) (lf 102816082649251) (lf 1744981) (lf 974931)) (node (node (lf 46732801155093) (lf 1695796) (lf 46732801155093) (lf 46732801155093)) (lf 8855234388183685070992) (lf 119311307448473) (lf 3416479)) (node (node (lf 85837127663781805736230924) (lf 136353669906516) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570810925) (lf 53332689952801) (lf 3227975)) (node (lf 29139809902627) (lf 99135754527523827993837576) (lf 136904835670185) (lf 3408241))) (node (node (node (lf 24740957888517) (lf 138548666662936) (lf 24740957888517) (lf 24740957888517)) (lf 130304007577741) (lf 52232775721043) (lf 2039929)) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33538661720085) (lf 1810525) (lf 3473689)) (node (node (lf 4228128799) (lf 138555109113976) (lf 4228128799) (lf 4228128799)) (lf 4228341791) (lf 1925283) (lf 3244369)) (node (lf 56627600613411) (lf 1925325) (lf 7315742765) (lf 3187075))) (node (node (node (lf 1433735) (lf 11274715176) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 48934106603593) (lf 1711436586065690716)) (node (node (lf 88520954929301) (lf 1695811) (lf 88520954929301) (lf 88520954929301)) (lf 3691421721) (lf 123709890977949) (lf 3162411)) (node (lf 8191210140627843104918) (lf 104466222547104) (lf 13208400242012120989734) (lf 3490135)) (node (lf 8486322024707295297670) (lf 15906611405) (lf 1135039063399415980) (lf 10200743943))) (node (node (node (lf 11879456905) (lf 102266124582956) (lf 11879456905) (lf 11879456905)) (lf 11216124826914795094032) (lf 53332287234073) (lf 2072825)) (node (node (lf 50031738724379) (lf 14228774996) (lf 50031738724379) (lf 50031738724379)) (lf 94905178115550791936065562) (lf 53332690034775) (lf 3359031)) (node (lf 15100813469) (lf 56630687899719) (lf 7584161865) (lf 3457381)) (node (lf 8560081976655523119240) (lf 62128917192777) (lf 1974385) (lf 1105999))))) (node (node (node (node (node (lf 1335431) (lf 14362402902) (lf 1335431) (lf 1335431)) (lf 32438613270563) (lf 123709085524113) (lf 62129454063665)) (node (node (lf 1812127763) (lf 117659287601196) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 119311441764553) (lf 2040033)) (node (node (lf 102815008792731) (lf 15436734566) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637210) (lf 6376087639) (lf 3522875)) (node (lf 1335331) (lf 963883583378350214) (lf 66528037642313) (lf 3424615))) (node (node (node (lf 40133852274697) (lf 102264782405656) (lf 40133852274697) (lf 40133852274697)) (lf 1053944578930204834) (lf 12544200348022960848916) (lf 1666398940255895602)) (node (node (lf 117108525703317) (lf 16107044916) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 136903761928345) (lf 3178765)) (node (node (lf 121506840682645) (lf 136353804124246) (lf 121506840682645) (lf 121506840682645)) (lf 12685107357) (lf 12986944728738600517664) (lf 3424585)) (node (lf 3020234789) (lf 128107668971721) (lf 7315742763) (lf 3391859))) (node (node (node (lf 112710479126669) (lf 102265050841116) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488486540) (lf 103367511405016791359471638) (lf 16712016089)) (node (node (lf 819742003801809030) (lf 109963645616186) (lf 819742003801809030) (lf 819742003801809030)) (lf 4228309015) (lf 68725718605853) (lf 3326235)) (node (lf 4228112407) (lf 12819325103) (lf 195720318353444) (lf 3277139)) (node (lf 88858040197222780681601030) (lf 5436448837) (lf 68727060930605) (lf 3441021))) (node (node (node (lf 5435957261) (lf 11274936360) (lf 5435957261) (lf 5435957261)) (lf 16040583343) (lf 53332287348761) (lf 1711436585126035516)) (node (node (lf 119307280507017) (lf 16107044931) (lf 119307280507017) (lf 119307280507017)) (lf 3557105689) (lf 123709890928797) (lf 3457325)) (node (lf 53328528777233) (lf 46734412161093) (lf 7584161895) (lf 3211615)) (node (lf 3288670247) (lf 647239) (lf 62129856929895) (lf 11543085063)))) (node (node (node (node (lf 4630814725) (lf 15436144742) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318601250) (lf 8855446076609906966672) (lf 13577312605488242360368)) (node (node (lf 46730922074131) (lf 136350985551916) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 136904298930391) (lf 3195139)) (node (node (lf 1286173) (lf 16644694136) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 123710025162911) (lf 3309887)) (node (lf 11208532131) (lf 44535120453701) (lf 132506789404841) (lf 3359083))) (node (node (node (lf 110511187435657) (lf 13892780056) (lf 110511187435657) (lf 110511187435657)) (lf 33538393350181) (lf 121510330671253) (lf 8121147447)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 4094074931) (lf 6241869907) (lf 3260687)) (node (node (lf 8117288054694580748428) (lf 136354475212896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12684992669) (lf 15101321437) (lf 3195211)) (node (lf 3557138469) (lf 8560226109437932765320) (lf 15906726059) (lf 3375481))) (node (node (node (lf 112161730035853) (lf 117658213859356) (lf 112161730035853) (lf 112161730035853)) (lf 3288719399) (lf 999917878962077846) (lf 8389615707)) (node (node (lf 18143619768341) (lf 117660227125306) (lf 18143619768341) (lf 18143619768341)) (lf 105015642742935) (lf 68725987057741) (lf 3326241)) (node (lf 12819112095) (lf 105015911309487) (lf 1603340847951675428) (lf 3424597)) (node (lf 100617059377319) (lf 7315628109) (lf 7315497005) (lf 3359103))) (node (node (node (lf 5436088337) (lf 123156577386536) (lf 5436088337) (lf 5436088337)) (lf 62125695688745) (lf 53332287332425) (lf 8255299647)) (node (node (lf 972865490711134356) (lf 116561655005256) (lf 972865490711134356) (lf 972865490711134356)) (lf 1405152774043533336) (lf 139103053717661) (lf 3326257)) (node (lf 10805829785) (lf 5704884293) (lf 66528037642343) (lf 3408225)) (node (lf 89464347790445215167578120) (lf 1695943) (lf 7584210991) (lf 12214255623)))) (node (node (node (node (lf 581639) (lf 16644104312) (lf 581639) (lf 581639)) (lf 102815948431523) (lf 6107619411) (lf 16175177937)) (node (node (lf 29139004497941) (lf 548916) (lf 29139004497941) (lf 29139004497941)) (lf 16174686377) (lf 136903762043033) (lf 3293443)) (node (node (lf 51131384602653) (lf 123159530176596) (lf 51131384602653) (lf 51131384602653)) (lf 68723570860077) (lf 53332690051153) (lf 3227973)) (node (lf 1368227) (lf 99135754527527676485877828) (lf 136905372803273) (lf 3309935))) (node (node (node (lf 900812294115631238) (lf 126454038577176) (lf 900812294115631238) (lf 900812294115631238)) (lf 90673421238059478307602444) (lf 118761551593620) (lf 7986798679)) (node (node (lf 47832447049751) (lf 116560447045686) (lf 47832447049751) (lf 47832447049751)) (lf 4094074917) (lf 14967087323) (lf 3211543)) (node (node (lf 8117414157133615890572) (lf 138553901154406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1564735) (lf 8302034753247350751392) (lf 3342667)) (node (lf 95119098552483) (lf 12175328519692063703106) (lf 7584194667) (lf 3473785))) (node (node (node (lf 1302673) (lf 136349911810076) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 122060220711062) (lf 1007675)) (node (node (lf 1677893641) (lf 136351925076026) (lf 1677893641) (lf 1677893641)) (lf 12282282134) (lf 68725718556701) (lf 3227943)) (node (lf 12819095703) (lf 1564833) (lf 13208400242012188368934) (lf 3408215)) (node (lf 127005875298467) (lf 14832738501) (lf 132507057627309) (lf 3473791))) (node (node (node (lf 10805715085) (lf 138549740404776) (lf 10805715085) (lf 10805715085)) (lf 62125695639569) (lf 48933972287513) (lf 1720442135784439870)) (node (node (lf 1269787) (lf 131954818023496) (lf 1269787) (lf 1269787)) (lf 34638710399003) (lf 9298154428528259072156) (lf 3473717)) (node (lf 10805813401) (lf 13691846853) (lf 66527500754985) (lf 3375461)) (node (lf 128104447385737) (lf 53331750395977) (lf 1080995317913796814) (lf 13422362631)))) (node (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 129205167055019) (lf 46734814781461) (lf 974899)) (node (node (lf 29139004465157) (lf 14227767348) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 136903762026649) (lf 3449251)) (node (node (lf 88521223397517) (lf 138552693194836) (lf 88521223397517) (lf 88521223397517)) (lf 68723570810909) (lf 53332555800657) (lf 3293511)) (node (lf 2751766563) (lf 99135754527527676485877768) (lf 1117024664621465800) (lf 3441009))) (node (node (node (lf 42334217805837) (lf 92369446043676) (lf 42334217805837) (lf 42334217805837)) (lf 130303739076749) (lf 48934106587207) (lf 8121147497)) (node (node (lf 100615985504407) (lf 131953610063926) (lf 100615985504407) (lf 100615985504407)) (lf 11363464594523139899412) (lf 53332555817045) (lf 3522841)) (node (lf 6375612447) (lf 4228309039) (lf 15705358498) (lf 3293521)) (node (lf 56628003282983) (lf 1794255) (lf 8389533805) (lf 3219847))) (node (node (node (lf 1433759) (lf 100066832859176) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 66526426882133) (lf 1711436586065690684)) (node (node (lf 84122774184073) (lf 14227767363) (lf 84122774184073) (lf 84122774184073)) (lf 8120623157) (lf 139103053766869) (lf 3195179)) (node (lf 1318945) (lf 565315) (lf 15638257863) (lf 3539287)) (node (lf 1384489) (lf 14832738445) (lf 1080994218401956012) (lf 10201653272))) (node (node (node (lf 14026940553) (lf 109962706092076) (lf 14026940553) (lf 14026940553)) (lf 11216124826914660876304) (lf 66526963769369) (lf 2072817)) (node (node (lf 50029859659795) (lf 14362992726) (lf 50029859659795) (lf 50029859659795)) (lf 94905178124557991190806554) (lf 6510338139) (lf 3227961)) (node (lf 10805780625) (lf 98530627489893313900199942) (lf 7584161833) (lf 3506533)) (node (lf 1044928033423917192) (lf 53331750363153) (lf 62129856946225) (lf 1695879))))) (node (node (node (node (node (lf 1327238) (lf 15033171975) (lf 1327238) (lf 1327238)) (lf 58827831877675) (lf 132505178546321) (lf 13577312605488510992464)) (node (node (lf 5570256915) (lf 123156845821996) (lf 5570256915) (lf 5570256915)) (lf 16174686383) (lf 136903762043093) (lf 1974497)) (node (node (lf 120409073885339) (lf 16107044943) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844155546) (lf 6376054815) (lf 3326269)) (node (lf 2617548835) (lf 1035941177416278150) (lf 62129453998121) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 10201096216) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064422562) (lf 12544200349672429617172) (lf 991351)) (node (node (lf 10470228117) (lf 16643981364) (lf 10470228117) (lf 10470228117)) (lf 3691405331) (lf 9150593986187843240136) (lf 3162383)) (node (node (lf 121506572181645) (lf 138552827412566) (lf 121506572181645) (lf 121506572181645)) (lf 16980091067) (lf 12986944728738600452128) (lf 3457353)) (node (lf 29139809902597) (lf 128107668906121) (lf 7449960491) (lf 3424627))) (node (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (lf 8707709974640019669132) (lf 103367511432038939215052822) (lf 16712007896)) (node (node (lf 963857191877664902) (lf 12482895930) (lf 963857191877664902) (lf 963857191877664902)) (lf 3691307031) (lf 53332555767885) (lf 3522845)) (node (lf 6375596055) (lf 12819325087) (lf 1603340847951675428) (lf 3342675)) (node (lf 96218610196643) (lf 6241787981) (lf 62129722466349) (lf 3473789))) (node (node (node (lf 2214731785) (lf 13892911144) (lf 2214731785) (lf 2214731785)) (lf 8781505959783715651750) (lf 66526426882121) (lf 16980484285)) (node (node (lf 119307817394325) (lf 16643981379) (lf 119307817394325) (lf 119307817394325)) (lf 8120606761) (lf 123709890863261) (lf 3522861)) (node (lf 53328528744465) (lf 5167980613) (lf 8121032807) (lf 3318163)) (node (lf 3288670245) (lf 778319) (lf 7584211051) (lf 11543830572)))) (node (node (node (node (lf 73735) (lf 16107044871) (lf 73735) (lf 73735)) (lf 96218878664867) (lf 5839167571) (lf 13577312604388730732592)) (node (node (lf 29139004465171) (lf 138550008840236) (lf 29139004465171) (lf 29139004465171)) (lf 11879686289) (lf 123709622509721) (lf 3227907)) (node (node (lf 18143888236565) (lf 16912449615) (lf 18143888236565) (lf 18143888236565)) (lf 33539064504365) (lf 1008928926708908190) (lf 3350935)) (node (lf 11476967587) (lf 57729259987013) (lf 136904835915977) (lf 3391851))) (node (node (node (lf 110512261177481) (lf 116558433779736) (lf 110512261177481) (lf 110512261177481)) (lf 59927477755949) (lf 120960776315076) (lf 974951)) (node (node (lf 47830836387863) (lf 109963377180726) (lf 47830836387863) (lf 47830836387863)) (lf 3557187621) (lf 6376087635) (lf 3293455)) (node (node (lf 8117414157133615939732) (lf 138553498501216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16980091053) (lf 15101305049) (lf 3244363)) (node (lf 3020201989) (lf 8560262138234951729288) (lf 1958123) (lf 3408249))) (node (node (node (lf 385041) (lf 123155772080156) (lf 385041) (lf 385041)) (lf 4228259887) (lf 122060287959190) (lf 8389615675)) (node (node (lf 1677910037) (lf 123157785346106) (lf 1677910037) (lf 1677910037)) (lf 104465886920854) (lf 53332555702301) (lf 3309861)) (node (lf 10671579287) (lf 860289795624386718) (lf 1892455) (lf 3473749)) (node (lf 127005338443943) (lf 14027432133) (lf 132507057873069) (lf 3383707))) (node (node (node (lf 5436219409) (lf 126455112319016) (lf 5436219409) (lf 5436219409)) (lf 26941055115281) (lf 66526963769429) (lf 7449862207)) (node (node (lf 972861642219094152) (lf 117661166649416) (lf 972861642219094152) (lf 972861642219094152)) (lf 1405189058061467672) (lf 9298167940976811344076) (lf 3375413)) (node (lf 123705863954585) (lf 5704818693) (lf 62129454243913) (lf 3440993)) (node (lf 92919941079177) (lf 1827023) (lf 7449960551) (lf 12214919222)))) (node (node (node (node (lf 1122439) (lf 16912449543) (lf 1122439) (lf 1122439)) (lf 129204227498147) (lf 5839151123) (lf 8892402629997261095088)) (node (node (lf 46731190542357) (lf 13422362676) (lf 46731190542357) (lf 46731190542357)) (lf 132503030800529) (lf 123709622493337) (lf 3326211)) (node (node (lf 85837127663781805736280084) (lf 126458065109076) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860061) (lf 53332690051105) (lf 3342661)) (node (lf 1400995) (lf 99135164195684672269221896) (lf 136905372803241) (lf 3342703))) (node (node (node (lf 1155085) (lf 131951596797976) (lf 1155085) (lf 1155085)) (lf 95119232770189) (lf 120960574849172) (lf 7986798647)) (node (node (lf 84022336846697872777953286) (lf 117659958689846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4094074901) (lf 14832853147) (lf 3227927)) (node (node (lf 1302559) (lf 136355548954736) (lf 1302559) (lf 1302559)) (lf 4228341815) (lf 1925351) (lf 3178833)) (node (lf 11544076450) (lf 1695949) (lf 62129722712109) (lf 3506553))) (node (node (node (lf 1433745) (lf 138548935098396) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 1777753) (lf 8255135803)) (node (node (lf 2214797321) (lf 138550948364346) (lf 2214797321) (lf 2214797321)) (lf 104465886920854) (lf 68725718491165) (lf 3309863)) (node (lf 14966579351) (lf 1548449) (lf 13208400238713586106406) (lf 3424599)) (node (lf 127005875364007) (lf 15906480325) (lf 139104127393965) (lf 3506559))) (node (node (node (lf 11879456909) (lf 11543150636) (lf 11879456909) (lf 11879456909)) (lf 11215841098488869093392) (lf 66526426865689) (lf 1720442135247568958)) (node (node (lf 32437673631771) (lf 136352864600136) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550665770) (lf 9298167940976408625308) (lf 3506485)) (node (lf 123705863938201) (lf 14228750533) (lf 57731273269289) (lf 3391845)) (node (lf 792726454291169416) (lf 62128917192781) (lf 1080995317913600174) (lf 13422878792)))) (node (node (node (node (lf 1122313) (lf 94568200896536) (lf 1122313) (lf 1122313)) (lf 129205167022243) (lf 12544200349672429731908) (lf 1007699)) (node (node (lf 46731190509573) (lf 14362001460) (lf 46731190509573) (lf 46731190509573)) (lf 3959857203) (lf 136904298930377) (lf 3514795)) (node (node (lf 121506840682651) (lf 123159664394326) (lf 121506840682651) (lf 121506840682651)) (lf 68723570745373) (lf 53332555735073) (lf 3342663)) (node (lf 3020202019) (lf 99135754527527676485861384) (lf 1080992019110232232) (lf 3457393))) (node (node (node (lf 9887797112474236461060) (lf 94568469331996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6936768500368374268044) (lf 52232775721031) (lf 8121147481)) (node (node (lf 118208171548823) (lf 136351656640566) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 68725987057755) (lf 3195163)) (node (lf 2080595991) (lf 4228309023) (lf 7046996005) (lf 3342673)) (node (lf 56628540153895) (lf 1925327) (lf 7584194637) (lf 3375485))) (node (node (node (lf 1695919) (lf 102265856147496) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 48934106603545) (lf 1711436586065559612)) (node (node (lf 119307280507029) (lf 14362001475) (lf 119307280507029) (lf 119307280507029)) (lf 3691323417) (lf 121510733455517) (lf 3244331)) (node (lf 53328528793629) (lf 581699) (lf 128108608413863) (lf 3227993)) (node (lf 26940786663461) (lf 15906480269) (lf 1135037413930401964) (lf 10470088732))) (node (node (node (lf 7674638256168252833928) (lf 11543371820) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524526761) (lf 66526426767385) (lf 2072801)) (node (node (lf 10404224882845128286226) (lf 15033172047) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911211163) (lf 6510338135) (lf 3359035)) (node (lf 123705863905425) (lf 98531217785703672605851654) (lf 8121032777) (lf 3539301)) (node (lf 1044931881915957384) (lf 62128917192721) (lf 62129856913489) (lf 14227767303))))))
set_option maxRecDepth 524288 in
private def p2296212 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d2589c62b0c852c46021817302691c563d58714961f18ac2bc8642961b00c40ff4b0b8f621ecc3ce4b09894a166c01883b2960f199415d854493eb27d43e04b0592ce1efa581c5970c8d01261ee80489603193c57fc4d10cbd1cd639a83b495fb158c3234afb87fa0e72505c2d505a6098450543a1889e0e8422a4af9839a0b4257bca9f14f2197a57ac31314552bce00f819903ed2bc6310866315df1dec2a24aed942a150a575c4a50b360ebe01883ae953f1324210450b8706142c54f4ae98c3e1082573c3690a852b961fd839e95c713e422a4ae18cc62b7e53c842095bb197456dc9a50c1d2b660e489b0860304141804ad786f6155a56ac28f050201824a8c27712a20142569c77b0a852b460b1852a9453196c3bdca290ef51af62de865c8d431a8435e4acf8d520142566c29512992b2e1bd855292c3258415e415382a6042a559c5d715652b2612c82228eef0744168469b8d361dda563c64312a7254c2a2472f8e5e0ed2562c0c108a12b0e1b4857b0a992b0624a8646957f028455ec4cb157711b455d49e986d227a255dc369084d2ae619a82d0956f0304169473183920b42349c3b50d261cc255ac1b90aad2ace02382489563053c0854aaf81820b52556c5630a852aae318864909fe132433a8a510cbd1dde3bb85449553137421b4aa78f9e1d4a552c34306092a8e25b81088e171ab43c9870a954315e42de864312aa197254fc5370785142e285844a953b02f4030498993121bfa54dc7cd0f9e1bba142c28500c12a6629c8006952f00c44dc4a95800e0a540188a4c850f0a64143806095270304227472b8706112a345c68b0e560ed2517c0c1145d2a462f484ff0ced2a3e3de868c951b0ffc3074a8b8c921972544c29f06260af43a8865c950f1ecc3e249498c6617a42b88948950b168c2a14a8382a612e42874a81881e110a53fc39b00d20e5253ec1b903a224cc33cc62f0aa919de33c86190ced29ee32a82f68c3b1874310867484c706a4453425b84c6096c0ff4a798f8a29de3d9874c94c30a245304a75803202f40038061039206d413f81f694e708541814a6584222992531c21114c529c6141835b14df09840ff4a6d8bd2181a535c5b30cd529a6180816b04220182533c72d076929961a6830294c704140304a61836a07da52fc2150611291e0528a46942f0d1450b4a5d85ba22aa520c4ff0ce905361828309029a290234ec69d0ef2152252dc215060d29662cd8a57893e191a52ac33505a5294e33d883a94a326743df4a4f82ea03c2526c1ff031a08024dbc9b70f01292e1a182d294930a140ff4a4789da10ca522c53b0785290e250817701e1261e4c382bc9483097c0304a3f85ba217251ec67b10e928ee0ca8006947328bc41a4a37821a02aa51ac5390b390dde1bb83aa94671a6c518c7af0c8528be1c18450945b19242e5865c9457193c32f4a23944627ba4dcc1ff13720802372c2350dca1972514c7a10f8d289e2cd8a258932191a511c3b1075e0dcc2064a218ace152250fc1c9000d287616e88b8943725842a44a19847e09041ef8048942f0d1c0304a158ef61e843a74a138036001a508c1cd140d283e0038a0d83920b3a505c14d00c128260e482d4940f0d241674a05815603aa501c283039a07fa500c3eb07da0ec2363c6a10d8d1b963e387a10dc9254e4a9877693ff0a0c03049fd8f3627ee3e1877693f308040ff818d036d27de2a687770d361e6c30749f58d361db429549f3894a27c62cd864693df0ec41d783cf06ed27b6252864693d711744f4c40f0845279e18e84d50cc5279635a89e38f7a1afa4f0c4570c8d277e408800693bb205400349a7934e1d2a4edc4bb0865276614482951115275e3f5800693ab1f9c00349d392ba1eba4e8c4a50936246a4e7c80111f601824e6c7b30ef1272e3f98006939312840c080f0938f21c43418872938b0a540ff49c39152270633d88a6937f12942498924937b19c44ce876a93770f541ba49b9831a001a4dbc7cf0f3126d619b86748bd717ac2f289b380a20ed435487bd0e5926c616882d502aa031a4d7c36308691dc63b98770935b127432349ab8a4a26a63e089a78f861db24d2c96b0f35268e33889a1933a1e623c2c7b30f09267e3ba899d8f9e1f324cdc7850f661f4a4ccc197000d265e3d987b0932b1e042aa499389fe14924c8c4ed0cd5263e22187578fa6139e3d9875689b7139c26d83c2931b1a8437c498b8c4a197c3d189898f9e1efa4c3c69f0ded261626a865e93070664100498187ba01324bfc7a30c4925f602182488d631c7c34cc0510d321ac24bdc2dd112d25e6268852492ef064c0ed497586c6108a4b9c5cb0a8925c6207862492df125447747518de61f1234fc69f0ea125b61248245031e089a4b5c7c30f8125a63ba89678f9e1e0237dc7cf0df5259606088ee8d23000c347c6910d1d258e2a289618dea257e3d0877a92bb1f0c3a5495b80060ed434787ab0e5d25661e084f48de71a7437949578c9e197234bc0030d321a5a4aac7c112a71f0c3d746f18f5e1f0c37849518d4e1eec374494f86520bfc122494d8b1a07440ff494b918a232c1b4841e929306fc2aa49478c7202c423284448387070c2f58554928b130427d85249287250c231847911dd250e48f846711e12506231847d106124fe4898463122924f62bc85671261) (q (ReplayFast.packedGroup 6 0x56c030444d818211325b7c06116c7006400d82ce82b702f40ad812101d92d065928b5116730b9c4334b2585ce1f8a101c8c91649049e196817b06b60cb40bd84bb066a0ba417386870a6214bc54a829f0c9e0c4c57a87bf0f821f3c3e186ff0f5e0be417b80f504062d8c0218127167203cc0768017168203045a8803111fa2424475862b08ba141a5b1c64f0256091411f80890b6606645444a95868623243f9882510be2a545a84b39905a1f745a84a97806203ca2bac9550cb5047e08f85fb152d0f4632c8688823f0b9c08f8291051221c208fc32d0cb2106c5c68123023e11bc4048b62823f196420d82e9023e0b9c25d83d1002e006c3f988110fc625340ff8af5101a158c59c43d18cb2106c174811f05ce0cb45c684bb07a20d6c5b28825106e20741898af50f821f0c3138b5d0f5e2dbc5b8864287a3196420d82e9023e0b9c1968b8d0c760d245a8817900861a241e8807f0aea209440e8313005e2d722bac65908362e345a8817900fe0cd417384bb0c4e2d14016886d10be0c4c57a8aab0f8221ac3e180c10f5e0b54321857503aa001a1e8c3d10c2a13bc1e0896c823f0cb41a1835b16ca1f7408f4b6388ae2e445c98a69018205d41ad80f1005a2d4252dc6290ada190a091c50b02462e1a3c9c31d06262112092c1090609048e5c481250f2612ec16e812311562bd43e087c30f5e22bc23986870c4e22f4283c5850c85048e45987ef0cb2106c5b2832302462d3c144835b142e14bc26dc02b16c5048e19188b30fde136c10c812314b62d3c1ad8a170a622d12282c5070a0a26ca52dc28f05020c8c0308a1714b52e865bb841e82470ca409141258a162e845c3411f82f2049408f4ba18c4e1e4c534865908362e3427884bb05ba0ba45a78b89115e1fbc5b28ba111560c4c57a87c10f861ebc321858516ba22f25d0c32d05120d6c58f8a168ed31c3c3b44b9f8a460e342204a6988e611bc47846c980a205a435387bb0d911e4e285879314d22e225cec05700aa0d3a5abc5e911a129a65c38659083612845b28b4f16ae00c407980ab00620a24196812706b6001c5348b9b84c229825ccc03116c52e5e2f48554970b12ec57a8b85063a2d9a27ac3b7077a13d2531c4a116ca1014016807f00862d8a52dc10514b51e4e5318a968e171c2c02846ad8f261ab254bc6590c761a22534c1b5149a298411f859312ed298e54b8b88823f13c41968b8d14c6047c5344b958bc615825c9c46f08ee20ca54bca9700622d3a54bca97169d2e3e09583dd0095296e52d800694c72e3c53183db09dd2e46237845d123d298e5c684f1171e13bc1ee812b14c609125c7c4b706092e361db83bd09dd2e2e46784ff11992a5e14a8599152d2e2616e82e910452e1e16e8878970b136c42249958f9e26525c1c21906052d0e3e787a31685048e091830896ef10742a44a9580862d12285c2e90a160c6c25d8a950c92189c32f87c10f861ebc5bb8b830c860b9c2bf8862888b103c210438f815a0304435840f088a0e3c20f4b4190ce0cd41a18b5106a2217c0398b4105f12e0e2398b8185ce218a5bbc31b16ba11cc237868711e12d7614a84bb0c92197c3e087c30f5e189c32182dd16ba23ac41487f7115e2ddc4dcc7f70ac626e25aec4bb0c92197c31387c10f861ebc5ae4b7f8c460ac42104b7d87e20fb42b04b7b949a2de6406800696ef00ac5bacb51166128ce51987c0930326045a24a958c4e2a5418d84bb0f621ecc3e28b738b96199254ac687152a20b43ee883308de0b741738643104620745b78b718ace20d25b7c295129a07445b6c02f16d72d441684b69805e2be40304a958636293e20d82e7149e2da4321846f0d0e2024436859915292da632c8b650ac62da40188295152f07fc00d8a9696d30b9c3f1886710d62d3c2498b54949f12ec207845d149d2d9e324865e96cb05d40c084f096c702ac0794a4f8c92197c3df87c50f9e1ecc3d1874d16c5142e174831b0976106c32c850b106e1924313865f0f7e1f043e287cf0f861ecc3d187af0e9a2d7c47a8b65149e248c2078b6388420ac43124a4f85ce21c401882dd117a124c5b180c1149e13c25b2c46f08ba24ac4918b6385ba0b9c45e887116c3030401889c896bf189c2398b5d8afe190a285c4bb0a151de625a844a8a170c6c3bc448b8182124c01880f087ab122c41685930706142c1ea83d1075128e651c86270bd22c843384b5b835a2c5a5acc21f06112d5e00c801713912d5606080f116a700b41698b5186960d240304b4f85ba0b9c42e4589803600742b045758aea16242b9886e8aeb218c2ba88f2969b0ba4173881c93ff0a4c4ff4b4b80622d2606080f0968f0b744594b45805601fa4acc3bb12b12d0e20e86248c7b18f42a24b4181ea04aa3bcc5c50cca1f143d98779035a15e42a24b3d864a0c12599c46f167a2ccc3214b3f8f621ebc3d987c30f8a1d2c32f861f083d2cf63e287b30e9a1f043e187af0c860ae430d84209677103c2224b398f8218a45194b378b8a151259ac3fb0c1d2cce30c865e89ef0b9c43644f189ee0ee42784b3185a20734597c061165b02f41694b2b83a20b5a594c0c1164f074416a4b258fe60182543ca870cbd2c8e1b183b2964313e42274b1f8086001c58ec1b5042a08fa58dc297163300bc0ff4b17853e0c4c15e44fb882a13ec2204b158c92) (ReplayFast.packedGroup 6 0xd600b80348067005c019440b87d6102a206c3eb081910261f58408818f006406340c980320322062c019018914fe12e897683b3006c0ec41db8036076a296cb91127d143e1f7850e88a70fc42fa434787e217da0c4c3f10bf104860908aa281ef0fbc54140a98452047c05483470f260ba429f845708e611bc22e863f0c8206244168b89169a206c5c984f5104a20a426a80a1053e193c57a87bf0f961f3c38886ff0f021f3437c8b17033203dc19a8687106e28e40618b69040207dc2c9852c831318fc22e846f08e6115c17387930d6a1c2c26a818910ce21ac5aa886283131174239845708360624324865f0f7e1f3c3e6845317322adc4774453866a2c5427c853507d6114c2028b508313115c5c88b4b14d103de32782f705f22c5433985a70312094c07b80fb07ce082c28487690dc51c2e41e8847109e2d8442646b585ba106c5a78b99115d14fe35a84d501421e4c385874b0c92197c3e287b30e9a109c32187cb0e221be45bf853f05791d2e30c861b024d1c2e3d887af0f661f0c3e2874b0d7f2ba432f46b585ce0ba416e8793108a206c421883d053e193c3858af50f7e1f3c3d186270f82022435a8687109e1afc4b88ab710991afe424833516a22aac01586bf10991f0657a87c10f861ebc32187c50f661d343e587110df22c5c29f84268e17193c264884f0c4e1a1c35acaa110a50e3e0158b50868f02a408f832305ba0d6c19a8343068a0d1c5a78b891166210c0308627063a1354050802b0c92197c3df87c10f961f143e787c30e221ecc3e687af0df21d3458a84f90d6a115c239846f115e0e3c45c46b58c862dfc2b1898305790ebe1c183ae8d5b1ab4028425f80062a3c35a40a9823e106c196825f05d22e241ad882d01511aa6339860904da19c4304814904ea1a36385834081530cb40548b508c2b073c13345d98d1a000a12fc32d023e032c16e82e706b60cd412f83ef07d622cc54a86a90c9e0c4c48086870a6a189c48484571541097e196835b05ce19643f2825f16a20d241a580430262042c1dc83c112da176430a47e78e021f0c3e8461580860cd4065832d0c7619643448615152a2d14354886c84bf19643f2832d06b60cd416e8b4f11560c4c35488b90d0e097c02187e708e622bc0188a4302aa01845cd80068fcf1a1c45e86270c9e2a82354c3130c9e0a7c264846f15ea1efc3e087cb0f8a1f3c3e187110f661bfc3d786f90e9a0be407a86a9011204ba3f2c32d06b60d0c50b8b1f169d1d4e1b4839a8bb31a1c2ec472d80562982395c6070c1e179c13a89b28e0b1c44382425f8262097c0a8810b07720f042ec425f826209140a8825f069d1b763e786fe8153010c05446bf818203aa354c4c906262c5c213853f16651a3e59f86428a6715cc32140a9815204d2298c7cf12fd142e051850782020f76001868f0d810e3e202853482530ed42f9872d0f7a1e42091c99d0f59047e285811f05d2207c2858123023e04a41c786a887431ec43248a86871f22043f38b5105260f72094c129107e0c7432c841b09e222043f384bb0d0e14c429986490cbe1f043e187af05ce21641c7881f08ee0e821c7c98116e904a62838129097604341c786a991021f9c1ee82930506018405e8a0e825304a4283452f89f2112a094c4bb021a0e3c20d865916ca0d6c1868325025221ec57a87c10f861ebc35486870a5e03cc07680c105ce221442c845d00621d4a354c4bb021a0e3c32c841b16ca0d6c192887b15ea1f043e187af061a18ec44382e708de216434480cb0c4e293c5ae450785d2207a1eec2e710b10e3e44087e710fe1f9419a834316a221ec03186490c4e0a7c1898af50f7e1f3c37f87cd14f60be43398b150b4e094c0a184b100a21aa43de86bf0dba0404000820a823f048c08f838f05120f745a644f588ba11dc41844db81860b4a1eec41b0cb20e3c144828116ca0a3c5a084f513722cba1eac3db07ba09121c7c38f0cb2106c27a895909e2141c3c98b8505d21efc3e087cb103620943e787c30e22028414f87810f9a1ebc37c82bd03320ba4173881d0fba189c32484db0cb2106c27a84f10d0e14bc41b83a108e611743208829106228e40618b6907aa07dc296c83503722e5a283c38f09b6196420d84f1064614cc1ad44db86860cd432c841b09ea25642788b850f7e1f043e787c30f9a1ebc32486270ce62c5427c86870742115c239845d08ee20a441888370bd21cac41a43a18c4e190c1748579106d0e3e32c841b09ea256427884bb16ca0e3c1ad83230d0e14c4297852d170a1f043e287c30f661ebc3a684db074211741738a9310d50e86313864305ce158c41e88710142161421084271702103c1b1886b076603041d044db8f821f0c3d7868706b60c3420d89b909b6141c239845d1732114e4778b2901820e1c22945078a0e1d4e313864915422d7c47a4507806229d44e4438f883619645b289b909ea13c425d833506861e4c5a88a630a0e1924313865f0f7e1f043e282e70f9e1f0c3d9883d10c61d4c3e687af0e9a02842398b150842190c27c840f071e21ac247844e9373006400b8a048a0f0d0c32c841b16ca13d44ac84f10056298c5c287c10f861ebc31385070c86115c239845d12ca03c2283cb5f1371056e2398506824f2b7c32f411f8246047c093828905020a3c5a08b39169a05ec297852d164a))) (q (q (ReplayFast.packedGroup 6 0x158c2c788d10b7a196c3df87c50f8e259c4e68bff8e8a2ffc2a24c19951626943044c17866a2d7a60acc0f0b96304e4af87c70cb9304631884ff0ce12e6632e89a50c0d2dde2368427167a0d944d946c588da132432f87c5139a29dc3df83690b062aec3628bf3083e17242dc86230c36104c5bb8735173206ac34b4c0f8b961f92066c47101991b161b485830a85169617c808505ee0be42d281010d8a1cd25f9c41109862fcc32f4c0d8b8a09c456e49bd937a148a605c45f0992196c3df87c50f922a9c53b877101993026443832d109d301e420832d10ed2fde23884c917ee196a602c7270e9d300e22f84448bd7183c30483ff07ee17aa066c4c9081e18c427f8a9f088603342924c0189920fec32d839f0e4a1f125ffc5e90c5e18240ef855497fb225c2c788a297f711c454f4bf981f62e9a5fbc7c514ee109a5fac04b026927ae4ae808913d52fce3e28a77083d2fc6209842297df13e458a41478272051c29247918f2217ca5f6c4190a612616327831713090aa6154873297d70a440544be9969a20824bec97d06b52f9e4fd836f035615225f2c3370ce5050617d82f7028204025f1c411083d2f8640788e513652f7e23f88ec97bb179c3394bdb86b6136c56a4bd9827e0be25ebc3e307ce148a5eac36106ba107a5e9c3e307d2181a5e8c1990a8925d604489748bcb17942a9497d92fa2d42046c5bf0b6a150439a8697082602342114bcf92220f0a2e9c5d30bae2f3648483c2979718ac5404bc990ee175c2e88ade978f0cfc19e8ace978b06a42a24bc3833a15125e0c1650a552efe0b4852a949f183c52783ff159d2ef60c682d085570aac209873297772e7c15288ac977312f42924bb7880614aa5dac3e307d218325d9c3e307ce14a25d8c3f7098e148a5d7c5d90da52eb633f867d12552eae1b0835d08452ea60c289d6974f104425e84fd09652e96198866a827b04ec09e867497470fa41f38670973f0d842984b9b8bce19c2599c6550a062cca5ccc19d16ee14c2527c60f0c120fdc5274b918caa0ce42f68672970f2d045c38548971b104c2984b8786da1c425c2c8750cf621ca5c0c86707852dfe3a087d296eb16fc3974b718362152250dca1b05792da6341893896c306343c34b5f83720b425aec33506b52d5617288a6969717a43178670968316d42a24b3d882212f42104b398bce16d43044b33867619d2597c9a10c112cb629c89dc8893112416a4b29866a29d2592c3330cd5030e0618450963f15ac2a24b1b88061a2c39b4b1393f61c8a56fc89b07852aae16882d502aa031a551c8b307852a564ae8a86951f27f43044a8994d61512061c0c30a1e112a543c471012e132c2104a838caa290253ac655141d299e198813493ef09c42e083fb13ed298e25e84c70e69293e2f3871094870d8c1bc8394948318c45204a398922163c3234a0f8c5e17a43394a058d2a1c6c1bf49e58b0626e61b4854893031c943e9497f89fa140c4d9426f8afa151201cc26f007208d24bbc413084125c649a85390f0d1aee39386ba92db20d429c878092b30fdc4d947538b061d4a49fc5a71013000c370820a9003042c09847fb810a04044f280b8896312c428347e5834a15123efc2710c1d1f761f286b107011f3e02a829a8f9b160443647c3829e03223e0c1b503920b5416880bd069a0184015828b03ed1ef61a1832306b62cb456a47bb85120d6a3d9c90108fa20b23d4c7a912011ec6475847912011eae45c847d10451ea623188fc85ff0c8c17f8353048901fe016840700fd17e608385f885430a84151869086030f6421b428186460a0414783008f4f13f427f86930d5e14c23d2c5bd10e10c0650b830100c11e8e332865d098a135c325872e8f4312dc184479f835220f23c7c64f15111e3640480068f0f206400347818fba001a3b9c7ef000d1da640080068ecf201400347638fbe001a3b0c7e3000d1d7e3fb80068eb71fec003474d803a001a29fc01b0a7d0e261f68388870b0fb41c2438787da0e1a387c7fd000d0e061f2838086ff0f941bf437d87ca0df21c0c35f07010dfe1af837e86fb0d7c1be47078e1e1c1a376c70f0dd91b8e38786e28da31c3c36846cd8e1e1b32362c70f0d891ae638786b88d471c3c35143b58ece0ed2028c76700a1000e3b380028d871d9c361473d8ece1cf238ec7670e3910663d584188e971eac3af46fd8f561bf236ac7ab0da91ade3d586b68e371eac38d46ab8f7a1aaa388c7bd14cd17663de85d88d4f1eec35347098f761c2236dc7bb0db51b9e38886e68e831ecc3a047258f661c92399c7c30e651c2e3e1870a8dff1f0c37f47018f861c023a3c7730eb51ca63b987288e8b1e843cf47438f421e1a393c7a10e4d16a63e785a889671f3c25946258f5218923a0c7a70c491cce3d286248b531e342d4470b8f1e16a2259c76109651bfe3b184b288331d0c20c46b38e8e1062357c74508311aae3a08418876b1ccc1da40718d6601c2028c6af00a11a9e35380508d2b1aac02840038d2a000a37cc461173d04a61f481288d6b118c58941c38c6e070a2fcc343167917de2cc8b1a8beb159c2a241c58026071205bc011016d10661b0841888070f8c20145f387d217ca284c3e70a110dc61ae83708053003c0144381802a0e021bfc01506fd0df600a837c88030f8c20040bb802202ea05cc0110171) (ReplayFast.packedGroup 6 0x289c3238591070e2f125cac38b07f6161c1c28b9513412ffe23884c90a492f1624380c4896b12d42874b2f8b7206744ad494b965e19ca2cac9fb0a850e6650785e9165d0b1e1cc885f058e231405b88ab0cf6235c319894b0ac616542c788d311a216f40df85e90aaa1e0c4fd8bfe9297209416389ed11891aa64ce8c1087330b1c46289f310490b1e412839910be31e416388d10b22252c46686a90c8d252e1638c9111a10b1e05b88ab0c6e0e2c33d88d70ad2252c56088cd08c20dec4d688cb099230ec5e28749058e2a9c59d494b8b2e3254469894b18a223324a5c3fb0cf6235c2b484951296321264cc54316272c4c1ca4c058c9a13ec602865e992f0da42648ad30cc9325633d88d70b2e16f44694c93837206640fc4c91892a323e2c88646991b05d4645c0a501d931ee326865e873302dc63d88aa83d30e640f4854c99130cd4643c15d06b53216324865b134a29b263dc2d91125252e2648c8511951aa633d88d708ae128c24e88cf1196103c4a586a898f31a144674c0592d61d525e2cc3b0aae1d0c3a74adb84e22b6a576c5bd17892b6e56d866492970da42bd838b0b7a106c2648aed12952bde2f685e713652b2e20784c915ed26ae207809b153d1a064d5865e816f02dc3408439180a2b2a628c67b11ae16f431885630b22166c46888c507f60dec6284c05816e209444982e518e6217a600c3fb0ade29b2582c16312f12b2e3f989b0933f16442b046818d021aa634188d28d0323344cf88cb0d02231424886a90c8d1a0633d88d70c921a1446780b7104a1a0406a49a3980a0e7a06ac5bd06d215ec5fb80d51801267e33d88d7119a192434288cf0fe6121c32385630d5223141fd899f0b2223441c385bd0bd218bc2258a6d09f2268a4cfc8cd090e191c35485fb18f2167a354c5630cf6235c32482bf0fe2231c4c0858f10be23442de85e90c5e2ffc3ba89cd133a1e743544981892227c23abc57d178902de34280b68b1716f44cf8b05151502de340867b11ae233c2c584a5092a127446288cd119613243418b8b11a60fec291876d12ba30ea040c081016d162e323858b01821a0c22888d3159631ea2c5c6470ac6233c340867b11ae1d5c468858b0b1e164446988c510be0fec2de8981190e0c345c58c891353196c4d48522991312ec26884c9108a232c052817501e604d40398034990f233c1fd88cd0cf6235c3f888c3118e19745cc8add0f7e1f1c3e48251133a1d143b88b8b148231dc291813b099a12fc39549818cf6192446b47578d0619ec46b864911a6191c46789810eae2312642c4bb09a210cc05288449907105c35b80b698eb15943178c7498cb15945cb4acb8abe0b524cfc6310bd22b2a340c99f0d0a233c340882508ae23142368461119623340608ab7089e0d2c622c50f18370ee425a8c1e933f1a0c4698681104a115c32389818b1e23444c08c4518c91a0622b867b11ae1a044698685119e192423d88c50c8e158c2cd858f0b7a217c4688c1b0c5e17a4289899e955b0d8c556468188ae1a04467847b118a32062ca8646933f2ffc4cf86708aeb15d43214c7f8ef619923abc511130218bc2f480ad018223345c5837b08c230443ab844698fb0d8c2a14c45857e19ec46b86350b7a166c42f85630fe2231c5ff8775139a26743ce85e90c921aa25ffc5450352224a4c0c67b11ae153c2b18c7b119a18d44c0859b10be16f43428b8b0bd2192433887d10faa27ec3a18bfe930323243f9898102fa282a4c0c54f18f62334462837b0c6a19ec46b85631302115c251849d119e232c1fd84c918fa0e7400f80eb01122e2c6224c7d8cf6235c46584c9081e1c8c4ae894a93030dec33d88d701e21a1400f88cf08c20fec2f48649073a26046084c7b892a19ec46b87f30d0a233c22883870746166c078885f02ea306c268884498f314e44e54c37986e111a312c6250a6226343a487bf057a10942a0866298ef0fec29440c588a2112c0ab80c498eb17a42a94c738392272a638c9a70a49263e16882d5066a02b44c7867698df07444d84c6d898e0d945d88c6b934e107a62fc65118bd31a620784408cf307fc0dc81d10cf22342633c3950aa6259c3904b758b6a2dd2632c0c11199318e2f48a0f0cee19444bf4c6187f616fc1b38a6d13fa150a62fc6531365317627f897f0fba316e1b3839498b31f443eb87d513f61ca43a28549073e18340cc801f04d207da62bc4dd08653156329867096bf259c5af495987fe25625afcb5f0aa9260e4c18548963f06a458f41e38ad2078a4dbc9b70c19314e2e0860898a317a4627ca6d136f26dc2a941e38eaa1d644fd87270e8615241cd81e30aad31362a987890f0a1d1c3e984411897187c6084c49939a2b9a623c1a90a91311620784210882310e4ae87549883150c50a841e987f0d8c2174c3d8ba20f0a2d5c5ab0bb930ee207841b118a116c4a54c398c8a10ba61bc7470f1130d65978c10937726ec2194c3387720dd2618cb8b0a49198624d84348c1719844d2860a985f22ac32788c0985b0c2c181832502111d063a087c49857121c225429784ba064c1104285852e0a12614c37d0e361cba613c5550aa606f43584c258b6a256a358c6b106f9308e0a580c4984302942194c1f86ea10ba54ecb5105a20b4c0eb8a9c8fcb16ec3f24c1d882a105c4ad49a18ce226843034c1b8c92)) (q (ReplayFast.packedGroup 6 0x275a660c8bd197f0b6c452468189a2058c3404cbd92d628b265dc5e90f7e259c65a4cb989fe17a465a87890f0a1d1c3e98c4b088532de1528337059532d62b28554996732cc22f891508ca244a22fc47108be247a659c82f106611644184cb190461a1445c847108ca22d461d88b69957115c4f84ca98b360806018820098f70d841ae84249717166c5a9c02f040129564ac86010b5127260a780c68c7f029424d84308a3b1f8c4338b8b0a3a21cc5a68b4f018218fc5a989c88c7f14744398b4d169e030431f8b8b08ae21b42378869158a3234517844f06f220f443784f918f621c433e88750c92134418e865f0f7e267452a867498f713e42f48c7b0faa1d0c63a4c7b94aa19da28ecb8b08ae18ec33d86850d06271c43a886d0f4a19243238a390ac621bc31785e9189a196c289851d134131363e387450f7e26742b285e914da14643384b8b88ae218c6268b8b18f6191c4394c7b88ae1f8c5a780c1158a0e1c3b08c6b83aa0b525c5c863189a115c5c58b4f10e6271c342886d08da31ac4344035806a03c2635c85d0c6619ec341887518d61e943248a8b0cb60c7425d883d18e702946424c6b8ec221d432487e30f7e2674635844b0aba0e1a635c4f90ce217a429c886e989b2d3440e887308f61a144364b8b8182115c3f182d508a22d5e2af838693971bdc379869f0f8a1afa4d8c5c50f1d18460e889cb05a21644323858904ca07442c8887b0cf218440ff458983a216444cf8589070a12944d84aff89a21a0252ec64915fd272e2c886470892074433c81ff04b6184443dc537068d11260e88449133d19e600b8a988c7b21241e1438f98d6148a101c37b0c62118427f8c4c82332ba432d41158c9616e432e408d8a8202342088422810b02dc46a8c7b1962021418c887b051218f446b8203119e02dc46a8a5d023231cc08a8031071e190c3d689670cfa234c33c85931396234233cc1ff0cf207445ab49cb8232272a1c7c0b711aa158c2b381ff03a2234208accb10406233c52e8c730232021431e88d7016e2354462857f0c861ebc3db895d0ee2045455f88ca822b2314467867d11a60fec6548115071e2e2c63b4ca9919e32a42918b8b89f22a4c5c54a5d816e297446a4ca9919e115c244849b171623141eec3fb0a450e3e46784570912126c5c58c771189021608c8cb11952209431e88d70406233c04284bb016e235416e88ab18e60f7432187ad0f5e259c4fd838f0a8a16cc65587f110f532ae31e88d70b821fce33e88d28fe30cbc335438f996218f446b80b7033206b443d82890cfa234c1c787f111a10e3e46487f303a21ddc1c781f687bb02dc1ee88d4995302dc17488d498630a4c1418b5100c20b5e05e82d6939717a42aa81b914c2272a566c0c1091211423f8c5e90aaa06e40fc81f70c3b00c42ce4085996202dc46a82dd05d222ac4128119010a0f762bf85670af2231446888d300622b3208cc0b70c4e2352042ccb10406233c05b88d505ba22ac174882518e6190c3d687b90f5e1edc553899d131a1b1c4ae8771010a2adc05b88d51962080c46782dd11560ba44128c730c861edc3b8811902ba30c208cc0b711aa32c410188cf05ba22ac174882518e6190c3d68aa7133a1ee44c686c70f5e25743db8771010a27ec1ee8295051204621eec0b711aa32c410188cf05ba22ac174882518e6190c3d789fb0c7a235c1ad867d065e0466469887b0b8206b42a240859962080c46780b711aa0b7445582e9104a31cc46487f30fe2230c19a8b51052605f40158ca9119a2e2c52085250c3a148c30f865302be0fcc2218b45015a00dc0758089057a04640d081b1010a0f740814ca9818203ac0788089092612244628abb119531ce05b88d511921fcc22b847908c623144668031018232aa31ec203119e32c405b88d5063a134463982e9104a32a414a828911a621ec2de81ad0cca1f144e6899705ba18f465988aa995302dc46a8203119e0ba44128c7309a20c746588ca911a616f433287c5132e0b744558627196532a665880b711aa080c46782e9104a31cc05b88d51952234431484d1063a2d9c3e2899714ba32ce05b88d511921fcc35a8643119a115c23c80c1118a00c4655ccab01e205f45a84ca989a202dc46a831d11921fcc5b387c5132e1ad416e82e9119a22ac41280c103a225341c782d698e702dc46a8cb10afe159c2bc88c511a2234c6398c7b85d22092639c295016e2354018894d14b9080e65880b711aa0b7417488ab104a19fc46b831d18f6080c2bf85670af2231446888d300622532101cc7b040600c463981ff03ee272c2cc819914c2234c43d85bd0d1f2bbc516420383021a3c65480b711aa231423388cd0182113c50880f10a1a00ac1014ca98c9202dc46a862715421a1c469468f816e235422b848f0942125c46688c5119618ac2bf836909aa1a3a63dc8c90fe60a4c1418b5100c202f465444c5898a31ea658c85f016e0b9c46a4caf898213f42914cad8e260dc2655c0c1195328344e54ca7817a03c2652c0f3029603ba651c24f0a56149403781490d293286128824d0aa9327e0d08690993b06a42a64c9b82f205ac0304b8f971e04ba034c06900ce14a264ac7af13eb27ec60742c793ea199205bc0b711560b1c16d88929923121c3234c85890e10ca1ccc565073131e62de8a8a98a31dec5454c3b890e) (ReplayFast.packedGroup 6 0x11c43418a2703a226046584a138b36339450f46a993c21aa455249e18d06166c33d8a1313c207e2552c59b19ca2c6c5528199143f287c0fc4b1b8b36226c6618b60954b11c414f8c1893c32c6c49c468186a61a02384c6a911520c3c44746a986260c5443b468185a2182e00d8a1e875b19ec5138cd3123a0eb41a9839919f50eb633d8a27123a0b440e88399122d07ce2cd89e1016e0d0c16886830b3619ec513898f0b12040c1d6849109b607cc305891d19f60e6466941f3839a0a4c0f98a0116dd182e305834305a2073400d86a9073222944848bff00c21a0442946a986860b440e681d10036228c4828bff00c22144340cb8b063a1aa40cc86231831182e1a182d1039a006c33d891100c21c241498b8a875b0d0c16980ad05a2074400d859b0cf6289c4c7858902060e24552830d064a0c8c3408a130992033c32f889f19ea2484442884d0f96026c2f485c502c61a845fb860b01b20d8c1f9801f07591a0648e8913109613fc3404aa586860b4c4e48aa4818f052c0634cb985262d42658c51119720c4c04d8cb0997333344524cb19596248c1cc89209833026c2648cf696c333945b04a57805e2d424c7cc190b36263c52b8611125130662c4859b14ae339a4c7c10314b2263a5ffc343064a0b4c16881cd19fa0a4c030814f1549263e33d892f19aa0e6631785e90b7a15941cc8609066a1e641688967037232d22c4c59b0b12295c41945898d062ffc41b8c19106a0744513882f0a22166c4c08647106232cc27f840f131e178c2c4498f8c62263a60cca27105e14444c0883119660ab24d2c5bd099218244d2865a97ff208c4108511130220c433d883b144e2ffc4178cb30e921efc2078c18986b15942f48c3499571ccc3e88c10983319242648cce97ff20c42888a270cf620bc659883b0c92335a54fc4c9056a0ae43328a79153d0e6632485bd0731033e31884ff019d2db619b8a82937b19ec460470d8b7a3062354c09709aa049a300c7c5139a152a067c40f019e034c0688bff153d033e23284c9019d0ade4c088b6819f14943b5876d154e257454080cf18050ab6207863509fe2db42f481b9131d040e3008cab020626f213dc5bd19be1df44e6869f0f8a0462081ccb104d209ec58d81990d0a0ab408182b7068316f46288cde8207066408185bd0f1d040e0cc8cb904d233fc51382bf0b36339405b82d1037207bc0e68103068233f4500845709221aa21a0c84b022f132466341038bd218bc324816309a20c7432f87bf0f9626744c686c7141e19c415e8117049e052427e82a302060d04361870c99ff289c2cd8ce50332240448a809b197216f43c780b705a206e40e68cfd109e13546634cfd864a326c1ad4cb98c920cd41a18a0f016e33843ec42ad84d21a1467d8cb9055a24a267dca27055a245a65cc199013611c42648cb9016e0d0c168818d03a22de267cc62319ed32e658b831313952db62f48631196a32e43c280ad0fa60b4c19a8a909637166c672867b12222c6c49a81d116c32db40ff4b1b9222166c672862f0bd21c2419a834316a202dc0178a7503fe1f544d3c1b90e8632d2384cb6105a109ee13d86eb8d0619ec49c427b99621a1413482ad04f609f2156c59b19ca07440ff8b7d16d909f6341893084f7289c6698cd5099211c4324809b057e06641c581dd0c5e269c0ae816100d609ec1f384fd0dd61d2453b87c50cb6197c2e585b90b920ab413e8b9f19f11bae31784c908e2192404d8bd517f6109c311836d163633dc189831b04fa1bac37487110e1217bc339824f068133de4e582bc96371f643e8898d12d60af432d831b0b7233e413e427b8c5e1324324826919ee2f5459e842706da09ec3e887d712d61dc432d8bd70a4616e458d427b8c5e2e8c33882510bde09ec67cc6ed0e6933de324874914ee26743e28b150cbe0cd4186835a97ff310c54049a7944e334c66a8471130233d427f89ab134e2ffa67ac683124532c66588ccb8d062292658c63b1386289c44e8685114211c426485fd1302227a300ccab0d0633043428ce70c7632c44e189f108ae12642488ce90c023322658ccab0d063304342867b0b3609a467282db196223044f884990922332c6644cf38cf61e1a678c67b123933be19b8a7499db1a0c4ef4ceb8cf624ba674c8b505b62272673c8a105b622e2672c017003607fa671c76b154e2a02670c98d162d2a5654a875499bf16f466d4cdd8c662f1c56785030ce9107632d87c5139a152c20e898a99b715942a24cd98d0620da66bc63109fe2a9c4ce8a81058a2902667ca9f056e197a2fec64909fe17f24dec9bd19571a0c41b8cab130220c44f88499093e20bc419867b1076180632484ff099217f66678c110c0217f44d44ccf8fa21f5c4b587710cb6180c2914cc78b7a19246634c658c5e31924dec59b04d226f40fc8683114a0b6c6674cd58d0624aa669c6831231334645c81c90f19333e45e81c913bd26f6655859b04d207e44de8a138cf6284a354c90111f61aa447e4a1391520b6c46081c90f0d26f6342859b04d207e44de8a12999b2274450889f0b7a302a4dec649144e07240e58981199218c4665889d1142228c2648c0b09fe17a44de4ccb85b622d435488b8999322dc16d889e937b180c4de4cc78cb632ee3178cba8d5319244d58c0b0e9217f43544cc591360b6c4594cc38392)))) (q (q (q (ReplayFast.packedGroup 6 0x108c43a84dd09d214dc5c044238af60fec23d86490b7a196c4d487c50f8e1f2428187250e8a1dc4303852b0bce17b40b38c5c818702ec2bd83fb08f614442ae84230a4613fc43580c30cf61c8c43a896b0c9216f432d455d8af61db44fd896b0cf6341443a4423817621bc2bd88610fc221941fd847b0a22157439284e7018621ac211863109fe1f54294874502c2035c0b380d10d76058c1cf844310ea20f41b3841506622bdc33585b30c0d1aee32485bd099a12fc57b89a081870e2c24380c3148610ba2aec3fb08f60e2c28887d3084632442ae80c2884721843f0886510d618c427f852902c2059c51e84cd097e2bdc5c540c3890e030c12dcc33085d02ee4348cfb1479023623d89a30a55008e12d8a03134a033c1c58a3b0a2215bc0468cf90046121c61d8019003a1142011c54f004633fc6784023802633942b785e90c5e0fec23d82bf01362bcc5d58c6106d2008c55d89a70846319c536860d0c3e104c1f285b5049a19c4531897f0a06145c35c802501760e7c35d80d895e715bc2f483fb08f61d3c393895f0e8a18341348369073e2bcc2a44d03897619aa011c79b0f3a25744fd87250046263a046c0cf1406269451d808d0bd218bc00c82cf149632d419a80b71a031e143e98a74811b15bc1fd8c6f0af60fec23d838b0a2218bc2f48cf9196a1e0c3c4896712ba27ec394879914da008c61d8cf0804715ec04d83691756319c1cf8549002a0f9401181a1011933fe1fd89170ade31ba501c60b1475096e12d8a03019e0e2c51d8511101a30ec48b8cfb0cf319ec49a425b940628ec2fd8591089219e412d887a940728ec0658c59019e280c51d4cf987f633946378ce98cf6249a664c5c1160a27f45364c6f8bd219242de8a6d17321e6c15a89fb19bd280e0658a0319ca201456c87669407032c5014c5983a22aaa1c2c01d0709280e4068ad916f100ce02b80331405136e5a884db00c12e561a182d0934b032c51d80cf0f4a216c4d287eb0716144461d889d19f61aa21a6c1cd069a0b424d2c7eb113e339463788a28f4b28ec3d282e50cf622a432487eb019e33ec2de889d1922227c3188ce509fe228c5ca81d513ad1e9617287eb019e2a640ee838b0bf6167a13dc42f099222720f2c32f10ed033e51d863b04f631643d281e508ae1264248889d113e033c4e141e584f628ec62c87a510b618ec4d2889d144a158c5fe89c30c5e17a42de81e5196a1e0c4b389fb0f32337c0f3860883cb16f40f281e10c1227f466f49a584f628ec62c87a510b618ec323856317fa17a44e186490992331c0f289a48f4b0b943d2886f0b1e19ec43a8a2510d21a0451c886a8f4b17a431782e50f4a259c4ce8cb5037228f43248ab9141d1e9617285fb0eea1efc33d88750f4a340c66f4c5990c60b9444b427b9476032c081889704f62ebe33d88f8960b06b42e08cda84f7184406581030a221fdc58288ef187623b404d847111b21fd40ee82bf11e617a426486490aca16f4663827b134a09340c381b1153e07142098bae987732442438591070e2c6e6158c1b01852c1632487f70872119427f83850b7a2c1460885e30bd223cc0e8899e960b1fdc47587d10fae25ac3b88a8b160a0c4c4238bff016d28ee0658cff154a040c51d8b1a954b2a9416d82e9117d2a9645382e3112128ee1c58cff019619ec67c8d0111221fac5528cfb19d230ec66483850b7a19243f5857b09fe18cc1fd89a10bc628ec4cf4aa58196316433d8cf9154a33946834d0185b61fbc065867b19f233fc68484c91a0233a43188c3b19913426065867b19f216f4324865b0196316433d8cf907f611ec3e487710a4613fc683ccc9192233ec6744d0185b622b43f688b10fde032c33d8cf90c920fec23d8cff0992133425f8ce91876332427f8d010f7e1f244ce8771182214a40b0816715ed340627f82db08f6340463b876d13f615ec682c5bd0a8a340e15a8a8a9a0313fc2de88b1115a13343f68167097e058457b864907f615ec4d04c5999fe032c2c88aa519ca332462c82db0fde30ec6748cfb0cf633e262cccff0b222a946728cc90c76032c3f58c3b19d233ec4e149a78faa269c62c4cff99fe224416f885a99ff0b6c172885c99f711ec32480d499f32dbc4544ce58ade17a41014a5194a229d265eccbd0fa1333e2b485568b53081c2d44ccd954e1102224c4490c8d330e1fe8528996315a456b4cab866a3126398878098330d9c1b5895a97ef0b540aa82d093470da406b80d313452dbe5b7883a971719243384b6f85b6230258dc8af05b6225a552c8a305b622ea54ac36907f6268e4d18aba94b31d1c3be49618b8206b44b08cda858f11ec1fd82c6943f2b4c33149e1863626ee0d682bc931f15ec6244435937610d240cc01900360b52163c16309a20b1a2c4c5bd1826337a22fc7eb15b2275a15bc73113ad040e15b81030c921aa215bc1030c92162416d845f144e33c415b8a5919d5117e081864913790ade2c481030c92195405b89810c3e1864288845f068619ec16988191222249c0568bff09fe2a0454a8856820716244c7810313c20b6c15b82db144e33a434089bc93c31624081898f130233244f08a13944e22724f0c6810d5319ec454468188ca033a1d6c5e9195507ce67c81268207263c2c481030b3607cc1d6868113c21aa450981b5143e1c3c5b04a1f875a) (ReplayFast.packedGroup 6 0x2d6c44843d38b960694372426590f20c2c3f788b3026a04bc5e583b907be0f4c33e88c1179e22ac558826502a20d6c14a868310ba22fc143c2e71121099618a87ef11660a1c030835b0d0e1a0c13288bf0c2e189c2b18a2d0f8a265c321845701da1eaa5e7ca17020a0a1c1ad4bcb86162fd25dac67504ae19c25d9c345043a0c0a4ccc67d11810c2e448830b116a26645d3c53b0ee51d4618d85cb035a1d42185c67d061623024ccc4eb09be2a8a3a8c64f162e1d44331430b823e1a0c45f40f788a230ac00c80f713320c2a0d3c649022a2a2c32f85c9097e26ca0cdc1a703361a425c0c5d50b9e2f3a5bbc02b01d51e9e5cf87a6855b11641564a958c5e31324fbc1a513ed1f062368a948abb0d7c2ae46a7800a1f02224c5910891178626486490cbe1efc4ce8c1108b22a9c207863109fe11043e28a77083e1f243b886f91482095c540814507d20044292852300da1a5438d837f078a1a9c39b85e90805176e2ed83bb0bc11e9e1f387a68e572f4c395460387c6180a5b8cc7b16ed17ae5da85ea96d72ecc65149f78b0e27da5b0c35d18312a562bd8a9496af116466b4b558ad2325a57bc3e915ed25661f18958960311b4636450587ce14124bfc3e712fd288e5008a228abb0f9c2ae4acb88b22b2a579c57115d92b661b08c1c9573241c5f04a0b9032282a543c00515b129f618b8b00935711c44d54a578c9a2fca32bc65717f129562b48ae6948718cc65b4a3b8ca62e9a501c45d17951f7600a87dc934f1a1466a40bb818602ea2e9c5d10ba5269646483c2934724341e148d580362d5a1c4c01d07110e1e00e83868bcb02dc46a41d98822104c34b85e48327064c0ec45e58e3e1cd41be85e492fb02244d748658ef6198a090c1510241032602a802b019203c23d2c36b16e11c7644b8ce5113d180e3018a5488170f3c20546d78ad2151235dc30b029e30b2358c45708f6118441c8ac5124916a6196897c89571cc44ee40d18046030c05d8a3b011a0ba4068838b07f615ec59685fb12661674664888d051207940694161965a24ca06bc303042a2772068c2e911ee03440b089330bd215942558775160a2234499862f01ae072453e87850fa619c45c586770caa24ec19a88d5065e2e0c29e44ab92ce267453e8ab90ced0586486881502c1034647b890d102a242c40984ff0a0624940f280d7111a0344499836589560a4c14184da81a317a42b28b0519921dd44e683ff12ce1e7463a80d10d6107960e489dc81af243440a89dd0e62295c53040d383f206d44ee408d8046030c05d8a3b114e226444a889b08fa189c046889706ca034c2d980d7113a15e40f285c10b7e16d432188770f5a1ebc1448967133a257435d855d18ea16a235dc89b0fd619c433b861f0caa0cd4543889306b621045328c9a8abb13fc27e8c2881a7229c23e889706ca189c44d87e9112a22642bc80d30c8622743da87450c1209a42ae85a98956228a2aec5790c4e190c3da87450c0e0ffc1fb86090f5e27ec3d6899d12ce2a9c15f8cb50aa617d465081b9030e318c0e283350dae0b3c38e8051015a0df4260c503150112ae0e8859316c10d9644d87eb0bd2228c0b0c1d10b260582069c6270af2190c3da87450f5e27ec3d6899d0836225c44a88990c0e0fdc06986710ca2194c2a285430d16003465640d38a361454069416185a232e45b040d7914e11f428884ab1082058c06780d7064e0cbc44988770caa189c3f48895113215e40f280d30c86130426787ad0f6a26743a28b331722293c1398af70b5226ca06bc8a71a06034e31385790c861eb43db89670ee2149427c84ff113e12142258379070631d445140d18b8209ac30440cf8a221572046c023114e11f444d87eb018602ec51d8511011a2274069816102c6035c0b380d110820d945ff8893019e16cc255c4ab0abb17ec34444ab86622642067c8a70b0a0fec5368799133a033a1b2c89b0fd61fa444a889917fe224c32a858507f6189c32187ad0f6e2a9c4ce872917220e7c1ce83670fba13fc6088443082a2bda069c8a708fa034c255836503cb16f42e081e5115112ae28885fb0d12229c23e80d30b0a0fec31384ab0b66190c3db87711a0614aa255c47d06cb228c0e8858507f6189c44d87eb0fd2225444c86430f6e1ed439487710e8a14a430385030bce17b462e806316d5034e453858507f6296c2f488a70c4e1eb43db87b5133a1dc43a2852b0a5229b430683cd09fa140c2d980d306ca22a42e284d1180d0d963f4889511320c9c197889310ee2e4413985b71365034e25d80d31082134433588a881a7226c3f58bff1126033e53a8335056d023601188a70b0a0fec1c5862708fa1fac28880cb083612ac32187af0f6e27ec3948771019e227c046854f070e034c297852881a70fec01188a708fa161431386430f6a1d1451d80c301761ebc4ae89fb0f6e1ca43b880cf113e02342f4860d04d229b43d6899d11361fac3f48895113205740b0816301ae034c0b38841073e2cf45ff836511262e4453a89b3066a16dc603835a819f11f42c286270c861edc3b887ad154e13fc54080d118ed02361fd8895113210e406783810e320da404684c7097a1c442da8542819f0da41ca40c385d62d5205dc87305d2216a011ca3b019e1e944d2802307f615ec05d8c6f147902ee43087e110ca21bc05d80c30976)) (q (ReplayFast.packedGroup 6 0x89c24888eb0b7a174a011c867044e236c3fc83ed07c20fbc48285910c8e1a14480802311fa30ac24a849111f620b447584c90845008e43385910d0a240458088b30c92191c11385bd0046196c26488fb093a20b416d889a8047219c2c883f107da1a1448084ff160222cc31986490c8e115c4cf81cb00460c3411388db0ff2017c1df87bf0f9226743b88b1518222ed419a833f066e179c46483031136088414e82890a620d6c20a815d12b214a206ac2270aca16f41c787f907c21924545862f0bd20d0460c87bf173206b44b3899d00de32845a58a0f02922542011c02301aa24141138649141e1f444b586bc80470cd401181b905860b44459402381aa24141138117105a008c3674117822e1b3e3428900822f089c1f683ef0d9e23f4615811711f51b3e43382270bc2339447d88eb093a166c50040d590ce089c5808591116616f432386850c922a2c48087bf01aa23f45ab88fb093a331441640d590ce0fb42c88685120219243238457044e0fbc6158981092a23ec47580d51059000e00186cf0365219e1c7886696fb0e3c43381d116f92d1e1bd844096030e3c43381d10b222df24d2c56d19f1170e1b685428337170c0cd44f389e60b42484c5c50cb90e3e1c789a48e1f0ffc0b285288c7b05d41ad43b7821a04221c7c89b071e0b64459438f91360e3c48483b6871f226c47e838f076f0b9441643998c3e2d2a1c7c39908ae129424e84a311d623ec480840f1136089c1fd8587076e236c3fc83e10c6213fc58081a905320da44408549071e1dd43be84bb097a18f455387290ee22b0c221839f0a5217b42f3813900d226ca31ec2270b6616f4592891087330e641dec67b12210e661db889b0c76089c1de830d062617940ba8343172a0d6c1348399120a13ce0ea870e877b226c32381a90ac6089c2de8aef15150ede44d8227077a0efc1db863d0cf6244418e8685120213cc268864916ce1f2c3e2898d139a0b9416c882d1166242447e81a9168e17842be8afb011223ec1b1849d08612d1e11385bd159623ec24e86470ac629e657882bc92130fb41f7844d892a11320cdc19b0e5d1ece2be8c148bbf0da42de841f14f2196a113c5df044d14ce0568446844f0fc41f58227121214cc30b889b0f660a5443347b385ce24323d8c3ed07de120c2254533921a24244d288670b1a166414a89050c521a1c33e89010f6214cc48887ad0f5e1edc4b58771113626741f683bd077e0edc16e82e9116620b43d98a2d16ce220426884c90c7a23ec1968acd168e23f23d9c99d07da0fbc1868b470f6526964d2890c968f192452083350f52325c1ad49a585ce226a3d9ccb911f91ea627f8a4119121492113c5df121a089c2d9890907da0fbc2c086870c4e1ecc2a289fb0f5e1ea432147b38352226a2efc6831211174e2648a2914a9089e48482270d062432113c9090bbe089c43385b30c2632b448285670c520a340fc81ff033217d444d89fb05d21ebc41686430d0e00c43d842279136242430988670ba6089c16e88b303a224142b386430d0e1eca2e9c6290c5a335a113c7af12d627ec48485df077a174c5c08867051a089c2d983bf076e2a2c1868313063a269431e8b4703a20d0c482835b060e159c08e8bd099f3241429c870e8f67115c67c87b3140300c45004cf98a660b7466bc90503a222ca65cc0c108a9177e65c83bf076e177a65cc67d121132de2338642995b16345be422780be0efc1138197044114ce47587b10a65089e11382150e1d328e22588fc8f53115c22587a8992f0ef41df83b7030205d448084d10c79089e02f83bf032e089a63dc1b9155d2a3e2e08b050aca2a3a637cc91144a0e12561cac30af627343ce83fb0c0d31b64388581126d318642d8581114d0c2e1858cda98bb06a44514c4d8afa06ac1b78afa987b07541684c3b969e30ce16c88be948b0da445747018c62227a140c329042a1c045228005042a0a02617c967133a31d45a583790a5d30b604d88389853124c3e1425f8146024c12f8080983b0b9c43a4c198bd21c325e8c245047e16cc5e84a3f90e628fc42d4c0790e206a44524bf9926e16f449d4bf589ca14d25f9c649148102360468820948b064411f47018e0229125f0c5d7187929160238a4497a7229450788a2974f2e9c2b5857d12612e9e438856510dd2e762be858311e92bee2de854c94bf0dcc275842e929f009c57d470389ba13a455147018652041c52f43cd868a0c1a185c5e9151d0a661b489f6808b1a0c45f804502ea2e24448426592aa28b2022c04505220d6c132804505220c2c3f788b3142e010c098894f020e17542e78aa284cb0c2c132812f01ea011409a8043115619f4460889106260a7c61782910bf61fbc45988ad06b61a1c341833502a222e445f82f900c2189c38186dd0e02092c4cb87bf0fa219745b386730cea0f3425f85a30a2604a4143c5670c850996022867d1182224414887ef0d0622fc05488b5014a2e22022c26506160a1c09a8045025e0a641ad8b9d020e2e9c5514bcf899211bc2ba428784ca0a6433e88c10d0e1a0c45f828710ba22e4044887911220c6c5c480a5005627e445a85cb035a158c2cc8a6909922bc467b4bcb866a2c52558c57f15cd1d4626487508f57132421342658fde22cc13288ab142e2f3c182426584ca022443c867d11820c5451687cb131a) (ReplayFast.packedGroup 6 0x2f6e0b28cc297b3008c3c64bd189fe31a2502c3e51409200e00880151676200a3b4c0230ed12e06052876888ab143c22a4b5f86d227ec6234b2d86d227ec4ae8ba1157515363bd854c95ff21ac2f0886895db2ed4094867094ff192457f45a597b21692380c0b70e010e6e0608a0916f100a61cd8a7f005128a63a68acc816f189c05b49e5949a277230cc1d111f502de05b86190c5e24ca46ac1d111f607fa3fcc7f91119219e61e89dc8ff30fb442a4619816e2cb21f7cab712490f1e0be816d00c102de1e380b716be2df45f084950182114400e838701ef0b4c1f7889b005a03c205bc3c70cf61a0c34280b701ee1254243883711aa20ea07bcb81193232b4252849d0c62244c67a87f911dd02de1e3867b0d061a1430c886701ee20dc49c892b101e241c4728633117a323c2af8a391626271c66988f5016e0c4c36248d5906620bc51c87f9105103de433867b0d0a191c51c85630b22279407b8aed11aa28a431988b8945328a457648d58182114446a8aae95db0f1c64d881c81ef1a1433d83c710ce279418980b701ee20cc3198b13117103de342867b078e219c4f28313016e191c2c88563147203dc5898a298c6618645ef885d0b7a28a45764b138182292a07bc68517a220a407b87f9105d279632385910ac628e41e38875107624bc47c863303520fec460855f0182247422889e508da0da41bc8b1290cf219c5ed867b19463262656c631123d328e3238c8f0ac618c44358c9b95da16f46284bdb8cf632641e38b8117b60c4c18d80b7172a006c464817d0f7a18c44424c998c62249a64bc88d0baa173c4d14c898912291a642c0ed01e602fc015806098e7029421a4c5983ca0b52618c3fb1931306601889ee97ff125456247f988da1fe25fdcbfb08b211b44774bfb922611844764173805a05ca5fac02d00c105ce0b980f297c318bc31988ba97bf12ec26484d1116a31cc4214bdb8c6618c445b4bd18c66208a5e0c5910b360e1a2afc55f19212e0631888308abf2b342af8aae96fb18bc318892096bf18bc41a4b5788ee2f7a5a8c5d113452cc63988b78919b249c18988cc9613247418988ca91d723ac00d8b9496032c04314862b12412c06492863512652b5627483c2953b15e42bf88f494bf041c1e14a5586e60f0a50bc1cd00c1282e2428a5e94030c4442b49ff8806148a4fec1d5155526f643785390ec126960dc8335059d244631a8922921b22f431c8922850306b40d488588047008c140436580460d92482c02313fd24060118be08b53008c2d448fd804633f247dc023186123ae0118bfe89b7008c26d48db8046326a464c02315390a1601182849167008c56a46a780461a9a1e1c02307851ef601187bc9137008c5a8487b80462cc2424c02314150536011814c8ffb008c50b4061804601823fcc61b0c3213242ef47b1825604d425b810a89530d8c218444981a622321e3c449078d123626e84e9134511263198449137a18cc22487b10c6222dc24388b50136123445c84570c3618643fc44498f62115c17286310c5e11244378921090e123448b8929013619e4011862f0c4e186c30c84c9024e0c7418988510bca20645ff44498f620b9431880cb0892123462c886a88931ff442485910f62032c254849108921a0c019887a8953106c3d880cb020612a23fec7b10ffa121c440c5390ed11ff606587b10cf621243fe88678c6233d23fec1d10c62189c30c87fd123a244c48a8b95092211242f288ed0bc60c4c1fd857b0b7a2e62424c0230cf61ec422b82e50c62186c30c886b10da21d4243886901361324093830d063a0c4c18d883d10be21645ca83431032075c64d8bda905b16d44d947fd890e2aaa3fcc4c917f6049c53b830d063a1f14421865b008a16f445e47b18d0a18bc3d8827d0c5e1ec406889288f631fe417287b088eb11c423a88f08ff31a141728c8f01a221b23f8c8bb0a721dca3d8cc8f0d0621c2367c5910b1e218a34bc5b30fe1174e2c78a2481ef121c5ca83430abe03da1f7c35505a50fb6011828113b90f1e317862702c10efe4908c85122d0ef629283c70a51089e49985971261008e0118227121a18bc3198905160222ca113c6270045047e23986428047008c488867f077e0fb41f78ca3077a24341138901023e118c58743bf88ae0ef4486811f077e190a279c5911359108e24a844a87e329544fe860687d727ec58243e1865619aa08fc11f121a0ef601183bc877f269411343a98caa0be2110c3ff1781047e08f83350f5a26741138221119229d467c4221823e0d0c110438f82ea1eea08fc11f044322cc16e889a823f089c27989050bd215b45af87ac81ab022c04c86968047008c486889b01aa0ba441640d59136089c2fd80230cb21a2448686270c92219c3fe83eb07de060406a88fb023e14d422b8aa10636220408bc2890151035611385fb00461964344818111362434313864910ce0fac1f7849717ea212418e82dd1542035445989050f622df42c988fd08ce23aa066c0310869017e2de8579179d008e36782270046219c1f683eb0c9217a402f88fd19ca304447587d10b3627ec06688fb09320ea41b185bd0aca150a066c649044e008c2f4805f11fa30443eb87710e8e1f444ae8ce511d6219c1f5840f08b21324066841f105a0d8c584405f87da0fbc22583ed07de30ac47d86490046))) (q (q (ReplayFast.packedGroup 6 0x34743e887d7037206fc4b587471a5e369c5ca80ad11a6323453e88529b6f167c6484db385b2229213eccd3093a13cc13e86830dd61a144d38db319ea32444c08bc108a2112c05f8c449b6712745f987d10fae25ac3a38db51b6623d26dac49d13e136ce317846106f6369c0568c8d10a6333652e831d1149308e20b841515b22d846b34a01835a0c6450d82bd06ce0dac3778ad919991c5e56f853b13ad036e06d8c228dc71b8c3c98a008dc722a418b88408b9b0dc410686e30e2d0f2e2e682350796151a1ccc631154e26741cc4be58caa2f926d8c4d50cb61f2404b869f084d19b633685309b5f1dbc4c94dad82c629fa6d5c5e1134d2b4e569865a84db09d413689b29b53171418f86648e77192c2dc865a8e2b1c5439d46bf92ba25ac35f4da789fe111a69fc81f1a7e206a0a1c33b05f2050c33a4d3d8b9634f21e6c26103ed0ca619488db04220f326d2c57915f5087e10f83029b4727ec3d78775133a259c63a8b4b087e190a6d0c33905ee094c3394d9f890e10ba6cec5c1061502d62218441016a281260bc967133a319460b8a0e9b37259c4a44d998ce219dc1278c5e9b2f160c6074d9589a20a2a6c9c1c904fd364633d888c9b1f126c2194d8d8b02305265cc62b197131f663e843696a3175c5a842c78b7a0b1a667c2c9199d362e2e586d7835a1b5a64fc1b1193d36265e084509b0f0dbc4ad4d8585ca21b269cc4c71a71360e14e829f115506760ce85d8988715b42aa49e993d2310c6a44ba3974619244874b2f898615245978542829b041c099812f008605326c0c199144132de2bf8cb697c7228c1c1889e8987130c5f1499388ca264a6bfc193060535f62618411024d2a1e0d6868e8ecb359421b46ab90322a1a284c5090d561d922c3cd7d10de161c4794d7d8ade15c44314d7b811210d26bcc1b918c935de6b28430950f2a1c0034d758cde155258dc487163511a623d8469123d1a3e2e5868e848735941ba83d704850a162cc8285149935ce0e982ce90cf219c4994d71933a2ed26b7cd6502591da64418769109534fe69f8824920324043354d6d8b7a19746b5c7c5139a09ba34ec56b0d3935a600a80130aad359e2e485429ac7249c060883a8b63283c0b0453d918619545dd41978b62065c29e4d458b7a358a691c49500f134660c3800283b3103c0ec4bd784e23512596c46d1659111622c844497a311645e843af8b260eba39fcbd70e7d076630d81d8980b348c68c4b5f8b062d7a312c0b70c4904a61f4812895af12fc602458b8ade162a185c565061518d631a8ad694ff0c7453f43f18ade0fc24cac62f1329347631a8d1c986f18d461b4cc98aca33225e8c63117a109fe002827e875f124c1d74219865608626a4c6351a91281600a8a04996318d46584a2f890a28ba358c4790d612dde0be8b769a6714446994c3b83ba30ea6b2c3d906e9170e2df85c281af035c4464b63815a2cea43dcb6310f5356e6ad88d089a7134c2e4865a95cf2b9c44b4d6386d235862bd854293d3116c4f44d5f8bae2a8a6aec2db10b91a7632f869d0f89356e68488509ab327ec5734d5786ba150a6aacd0710a135162b88d4496a716641428b53039a07e25a9c599050a2d4c0304d4f8af6353a6a9c3690b7a15ec5698a8a9aa300ac0794d4f86d216f46098afa9a9b283c0918a5a9a970d7c2a94d49881e116c5a345958af211cc1b486430b2a1eba386c5e90aca1c326a3c1d504b904961e081249a8b06942e0830a9a8706344ee4d41881e11742104d3f80461e0269ec3690c03180432d49ff81a2229239fc69912fe1cfc4ff4d3b84aa15525f6c2a117d908662e8821904812f665ec884e9a730db42134d37898e0fdc2954d358ca613f433a4d3388fa2e4c4174d31893a10ca0fdc1b5039607ea687cd0f1099291e24e8a469a5f22ec45e88b719ca22ba696ca4d13ad34ae44f8981112d34a642389811099349e2b385529a4b11bc2bf8b2c97e3024c5f84d2387d20f9c33b4d218bd22a3a68fc1b50ee534763ea874315af15dc56b43f989fe11841ee430991d219245cf410986060424184412992b217cc094879707f21a624cac5e91329346e0cc8cda9a332bdc62f86728173103c20980b892ef024c4bb410982a2042268bc88b0046277a68ac58f13d90fb61f685e49103220448b4ad589ba2b5267ec06b19f90e8e1d183869a27118c22c891a87330e642214d118182282451449a58c86048c5a545738ae60dec4d24cc39986190a4d2c6430f5a14ce553853313492c861bc8c750f0a1f4c5908b4a986f32c4230837b186d343e428885319ca211a686c88510fa33944454d0b828a110a684c8891a0f008c5bc4bdf97be228a682c56b181d340e0c2820a87db0fb44464079818203bc076807910912c962768b2499ff25ac52e4cfd80de14a25dcc4fd17710a2e519865e84ff06d40fb827f0516018267dca4d0f1933e667289188e3b1c744524cd799ca277a369c5d90da607124d2c99d134933162b38a3299871dc43db49a5954e259c220861f0cea26942ab4cb986f615cc2ab4cad866a2ada50bcb63142e0b3a1d0c3a10c85078e1b481e29947215424e884a9937249424e891284bb0c0c168819384ba064a64cc35f06c2237c27f844098d3195414f8530988f004400a844697eb005c5fa4be18b02190a222c4cb014211125efc53913ad) (ReplayFast.packedGroup 6 0x257459e87b50e8a1edc3b887ad133a013c48188e310162ec434b815d0a3e0b9c43786bf02ca214235fc8a3016e0cb468388d10caa19d419a87ba8a3f2bdc3388d9915d2147c3064697844e24c40cd8933014e245c23788a3016e190c3db87710c9602243d7895d167a1ed43a287ad133a013c48188e31016149429484c907fe24d434b86be8c97029c45180b7122e066c499846f0c861edc3b887ad133a013c599850311a2192c6aa46f1993e1cba325c4cb1b51013e0538917033624cc23782271262022445180b71206238c4448adb0c861eb43d787b7154e26744ae8771167a192c4688a9f126a0c9c5358a8505d220d4027850317621bc4388865117351bc6451871906fe2f44378404f9016238c48188a3044e24c4174883508de02dc32187af12ba2cf43da87450f6e1dc43d6899d009e1afc27f86f08d7f2ec45a4404f809e1afa5a4caf71b321822542c22712620fec54f8935064e11bc45180b70c861ebc4ae8b3d0f6a1d143db87711206238c405860f0c0e09a413582731692140c63b815d150a0d6a5a4c5e716e2131c57b464b814e245c0cd893308de0224113864b11112b6e0cd8933044e24f254fc2271262228c264831b0b8a199417482dd0f8a20d445d8a77162635044904a7f85ce21ba378c92105ba2c4c45d46bf84e6293a326c4931691192e451830f053e02dc49e81ad0c861bc415e419b814e245c195864d094a066c2cd803113020e244f7419b922e228c33d89351a5e1324044886f0c96234414f8af50f9626340cd464b90de228c33d89351a5e245c2648089044e24c40558d07111217140d186650f96263415e8621053a2b2c45d8b131241066e4518c5d0579049e26482271262228c48188e31016066c09386230c3b317467b419b8c3a1324310861f0c9633dc0cd8a9e8c9b19ec49a8d2f0cf624d404484238c921324479846d044e24c41fd86bf0eda148c27c83871596108c490461d8c9a35f2094c31b0b8a2b6a053c32b0252187449980a711a2022445180a510a219ec49a8a7d14fe1f2c230898d11e6289c6d98b168253029c468861d126604a445183130cf104a6094832b14ff029c468861d1266022445180a510a226b433d893514fa1efc3e5899d131a2c5c53f8db398ba21ba53fc921090e228c05b839b178222ec22584f9136904a6195861d126636cc05388d1044e24c445188e310160294428867909fe195405b84d114fa0d5c53f8cff0f7e1f2419d8165154e26743b88a051822148c27d85e7025136ce05388d1044e24c46d989350c9e1af43e487710656029442884d107f136ce30e8a198cf624ca30ec8a3014e234414f8227143220d4052885116f20c4417382dd10de22ec1cd81c91242118c451863b011224c458787b9131a0af40cc81ad11120a24530861d03f1286617488a2814f029c195c835044e034449840a796f202940538089065622ec0ca8b948d4f07245ca432b91460a7416e89331112228c4288227126219ec49a85d304371f2c4c689e0824b0d6c1e3816d038e086c092845304cd029e45180b71a0e21445bc80a7042a0cac49a831d0d4e24cc24e8db311760a7416c886f06460a240da8b1d143201d40398a5d0e5a1eec07887bf03720cd405686fb059536ce10a832316f70d0c18146a791460b9c16e86a68657228c1958a730cf624cc542c2dd068622ea113c8a3044e21bc34182e7126528ce1748834928b0b7445142279146089c45d868305ba24ca113c227106a228c1748db2844f25141138db2928b0a54018859916f5089e479857f0c760e1c358822710a20afc45185fb016e240c471880b0c861eb43d787b7154e26744fd896b0ee20e6c4908dc5128a1924519494589fe2f6c5208c11176a1a340af81450a5225141de8da715da0e345424dc594fa28ce33e8934844f0a5445185fb016e370446886551466158c11385970b320e1c47986b10c861eb43d7899d12d6371431e830d06620cb449a8a2d1111371619a8a411b870e6c4904a33852a2dec14a88a3016e2034018802b070e23cc44d863d0d060c34198832d12661ac449a88890afe28cc5164dc1864a0d0c31e4d2f9a5e228a6dfc8db0652084408e82449b7b122421942fb853e0bea5f6c0b717d936ee2e287de936b19544da4909862a24226dcc685126536de34389289b671a0c4994daf9ad6196a6d4c15f0a4935c653b8dae9ac317844904d5b8d0a24a22efc40f0bbd262617c89890cb934be18d831d0626356a353c86f0d4e22ea533c0a514cd347623083fd0a4533fe3248b671ae21efa65ec5fb127925562de8d608c7f255433244eb89d60dcc31f44b98062164c0fe41538972054a634c0b718d1174e2688da884fb174c68240f784fa1a0c07b4c23892a11425f9c0bd06960b4a432ccbd17e5174e2e5886484bb27ec39987a5184503de48c8d1d0ba6347424e881104ba03dc45e8db310e103de06080f684bb269c491825d014a214c45283570dd5289616c88bc86af2fcc18e8cff0fa10976452892310e234744d384ff126218bc24e881105b222f451286eb0ac62c5460387d113f625ac607854911160d8c21884bb15ea234c3de834306ae097268ec67b127221c468e8d2f0abe36cc45e4d2f9272269c24e8cf517e61f444b58d2f18e6214a697cccd127134764d388f5093a21c4498862f1b6e33d45f9846106f6)) (q (ReplayFast.packedGroup 6 0x29c499880d11460b9c437812911e605344908463044e24c402784bb016e238c40584ff02a202b40c9891709da13a426e88510786168458787ad0f6e2a9c4ce87710886148c292861f082a057c5da89588327118c1138931114602dc5018aa70f5a32f43214151901a228c053893305ce21bc0a6892109fe118c01882271262013c25d80b71496284446883c70caa03ac07880890856245c6a0874914ee25744ce876f0f5e19c429185ff0c85053601880c10c9a28441e341299146029c49982e710de089c498804f097602dc1fd84790b0a190c3db87710a4613fc6e140a78cf2013c0538227126212944798495124212ec094876d07f104a602780a7093a144432c84f10976228c4b58af511a22e5452583430bf223ac0c986ba814f18ec15f80cb044e24c4451890311c619ec49a812910de16f457e86470b3623cc0a680a702a20bbc3b688510dfa25ac18e87a282a304a443786470b3623cc33d8afd18e60536113893107f624d42de804f09761444451891709e2263c3e2879d15ea183c46882691b8104a633d8935009e12ec113893118ba19242de8dae814f23cc1c3804f0976089c4988acd014d049e19787bd14ca0f1a08cc429085a03ca053c3f91241019e033852a809f0cac08c8933009e029c6988916814f04644998679023224cc451814d009e132415980a7117605444378129094a093c42880a1024e0a8c30e424f901a05d40b980ed113602f45bc824f00c104a60a8886f0232029c45d804f12660acc26482271262228c0a6838711e6161c1fd812911120e8c468814f0f921dc429184f90bc2113449043a3972a0d0c1918d7e82a3029c45d804f05660e6c6b040a7809e046449982b309920534451829d05b221bc0538851014233dc0cc815111120a24654842282a31324451814d053a013c15980a710a202844e589e0814f228c02782b305b221bc1138931014e0c9419688d11112053c2e287c51ac20aec4c788f2814f05d4451804f023224cc15982d910de0a74264814d101a04bc07a80a7066a054432489050cbe1efc3e587c90e0a26743b882f90f5223444908345092a3212053c175009e046449982b3101a029c07684951ac10ace451880d061a0c74189831b10a223444448175162204bc3fe810511660d6a0a7c4c914550536159891708b2053c41a81191266115c0a688f3009e248445189810c8e21bc16c88bb01822b141d180ee8567115c0278432849f074c168414f823224cc027847108ca0efa0a6c1191266013c2368461077d0466027811908fa118c2378835124236f448b4119844e18ec28883d1126a046448b88a3016e089c49e86430f5e27ec0278c7d029e214411389310b66170459288888233228c05b8227126224f432187af13f6170c4518227127a053c42889310232093c15981a1036202dc32187af12ba2cf44fd890311c6202c0a6854317e230920a6c14f10a224d44518331033206b44448c5d10de0a2455987ad009e20341b488f3075217441e1814d11a231a4174840f106a0aec49043a9829e2e9442842bb82ea00c424980f28567228c05b82271262190c3d7895d167a27ec3d68aa71206238c2a48b8706d21c641bf848b17a22482127c8a3044e24c449e8119126a053c42880b70662190c3d789fb0f5a1b74027809b106a05d40978a8901ea228c15d81ad18ba0acc444886f071e342419a83a911a1046605b86430f5e25ac4fd895d099216f458384c90b7a04620a7c227127a053c127891687931a541e489b2849f11bc45180a1099602dc11389310c861ebc4ae8abf11e6350449089fb0b862cf457487b50e8a1eb44ce890311c6202c17488350926145c0af81650a3e2bdc28d860d0ce6181c127882c8a2f228c05b86430f6e1dc429284f905ba2a4c45d414f914628cc45180b7044e24c449e804f1b7a248423186430f6a1d143db87710f5a267448188e31016053c24d88f303370fec65783f909fe133c2948bdb02be2bdc6cc860c829f228c05b8227126224f423186430f5e27ec027814f126a10c462b83631146066c2a381ad11120cbc480419b8b661704335832f1111053e1138931114616f426882e9063a199441a87c5132e0b9c35a886f05ba145c49040e3878e038c50840a7825e0d6c0a7890480d700ac44d8b30809f066c4998227126232f40538917033624cc23788a3016e190c3db87710d2e13fc490804f00d614ac26588510916317443788a305d20b7441a8517873622ea245c8a3016e190c3d789fb05ba152445d836905ce23cc43782e9106a05d4245406b814e228c05b819b1266089c498891708de190c325869709fe248404487af12ba2cf44fd87ad133a240c471880b07fe14544bb806b11a22e444ac86950793327c5a0406b91460b7445d8b131465013e451819b12660ba40538917033624cc23788a3016e089c49886430f5e257404486970a2e109c4bb851b0c962cf43da87450f5a2674027890311c6202c35f88511a0e23445bc8b91030a1b240358a4f0c1a168c1e48d868d7f029c48b819b126611bc04488a3016e190c3d7895d0d2e145c2138ae902ba192c59e87b50e8a1eb44ce804f02ca0b9c45180b70452089c498890311c62034405886f022e24d419787bb066a19cc2f68af712a20f2452746978c96029c45180b7122e066c499846f0112089c49886430f5e) (ReplayFast.packedGroup 6 0x118427f852307ea34742928577040617bc2f88911120e203c3aa84e70fa619d400d86c915720b7c20a86ff05ea1a320f1c92308c20dec48881e317a11a5e27c84ff1856248a0cacb95032a277a2edc3130bb6234a322c2d910e118661498b4480b7234c30c805a8213085401181088bb70c7418d88530046222a092c4ff1b59016e02d8343172a277c3988d4680b7016c49b88a5083622f466082d9106e177c43884f3066a277c2ed80230512049230cc8d3114a277c33d893705ba0b9c45e86a710e1016e4ef8195172a016c45245f994e6001a2efc93701ee20da2d7c4e909ba2f32002c00517d50536002814c824f001409340e3800a038a092c005024916a60028dbe865300141944117800a045a142c0050509161e0028b528adf001434b4561800a18621e3c005078d153e0028c8489b700142fc4365800a0d92215c0051209108e00285a8877f001447e43a9800a23ea1cdc00509b50dde00288da865700142b042ef800a22ca09ec0050f7902a600280a88253001444d40a7800a1ff2030c00500c1016e16e88bc80b3135433240538396122a022c5bd1231007642180451179006e281813d0a49001e002800680331354050831d00320af437b86f30d3e1f145748662803318843118ae0802f13242bd83690b7a108c30f8ad2800b04a400b8645000a016409480170b361d7c02d854f08561e3400e801919ca0caa00bc05b00b2153c002842b0f1a04a400e80190036005c3af8ce50bbd005e00d83bf0856014c02c82ef081a04a400e8017094a0ec200dc00500b2006c00b812903fe0a244ea854f0cf61e1c32485c506ee029c3af437780b2040c09440a7800a10ac3c680590a9e016c2f480a70c6e007400c83fb19ca15bc3b38ae31341016e02c82ef0252016c00e801b0b0e16bc1a34059885604a4029801d002e001402c83770ebe12641cd84b50d06288a1cdc00508561e3402c839b0ece13fc09480a70c721d840df83a90cf617a43c38b8b0faa1d0c6324377800a04a41d4837719e50ea61d4812886ef01641bb80050ec2160c1c5839b0ece04a4215878d077e029c00e801b07f618cc3248ce509fe0dd42de89a9097626842f18c3909150e6e094801d0032121c2284377800a10ac3c6801d0032115c230832b88a21d9a02cc0050ec2016c02c8053139e0cac3af8129003a001400c867b19da1e1c1cd878106ee177e611876686ef1924002842b0f1a132423685de8657001409480a70d060cac1df842b00a6103400e801706ed04a609488148a9f0bbc40843a38a9e0e8a092c54f0249065e2a78196809f345402744b98972013a35fcb27009d07ee0fd804e8d77153c68746979532013a33cca2f009d192e635804e8c331864027461d93fa013a30ac54f160118463bb804e8c1b153c5be45ff9656013a1d7c3af009d17e646a804e8abf157c02745c38d9e013a279c4f3009d167e61e804e8b3b323c02745938a9e2e9a1b2c365009d16462a78bd28b1f1844027458d9472013a2c3c99f009d1586464804e8a7f185402741d783ae013a0e7c1cf009d072e0e5804e83ab075402743838706013a29cc539009d07460e8804e8a6f153c2cf451f8b1a013a28bc591009d13c62c9804e896b163c02744938a9e14fa0edc54f03b5122e2b0804e88a7153c22944718a9e24f222ac537009d0e262a783888313153c0c4444d8a9e16721c3c54f070d0f6e4a6804e87af0f5c1ed842e88470da423684c918810efe21584230fc60efc094881500a6007400b844d0fee166c51184a502051136215844d100a108c3f180050f1a0efc1dd88110252205402d801d00360d1c672899f1019113621583b900b2007400c8454885704a434288148847029c16c87ea8657129419543bf825217ec40a83a9800a33b21cdc2df014d0cae16f878085df04a440a85970036005c4e241298252029a159c4ff1369093e0b3852a82530b743f540a790321fba035c567045a1512027c04f125219fc0358129126501ae03582b3126101ae49a88a306560bbc16e82e7117621bc035808916f22cc40e480a7114620341a1889b11a200ac39681f7111206644d8406b809e24a4053818111460b7445d82e710de093c406806b01e50cae053805511462034173886f128a22ec44d80bd141a2de2177c8a3101a241453f42b3809e36da14bc1570069093e14b88a3009e24a405384a312660b9c4378497122e20340c0824f126a045c0d68888852f228c0278929014e128c49982e710de125c48b880d0302093c49a811711120a5c3d789fb12e6013c49480a7094624cc250857f11e50a5e0278929014e128c49988a3091e248425088f3016e32da127c04f0cfe24a2113c64f1211064e14b82d082a30c8c1ad4129809e356a053c835009e24a445182e91b71013e195804f1146029c45d82dd05b224cc4378129006212946da867b122e24d45b280f30c9202246978acb13022482094c8f30252245c0a88935044e24c402784bb0b7a263c3e286490cb5054645180a711760b7450c412991e60e1c45180a711760b744998151025219e20a8c8a3014e22ec16e8933093a013c28889211856114405f84b482531924113893107f6013c25d846109fe16f44d440a79146029c49982e710de04a449a839b1242118c1138931009e12ec451893d0b7a2c3c3d789fb12d6151415a86648253))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8021e2c3c506e21c5420043c382fa354210ec21d11410e9e0be832a85ab32545f0426582520b4a10ec88700920c6c16a88b9043a0e9c496864904ca0f0c51683cf0f9617fc4c68a4b0252233c5bb808916b509960248265079f0c6c2b38a8684cb0304024864904ca0f0c27883c08787012418d886d0f9a30521e0c03109b5099648f8049063602dc4788265196d0e9e4d38887043a0e9c478857b035a012418d86490682353c48a84f3182a21b21d3c4a5035a012418d8341046312d4323421d910e08c410e892b125a051447880490b8a0c6c628857b035a2cdc024437583a217dc094861085ab0b541ba82db10650dd6253837505b221b21bac887035a0124495831b0682012418d84f3122a24ac024859d094a19246a788f085ab0b7410ec6831259016618e8058806b02f401a41938626255a08cc049134e1af43df8967133a283c1618c6481d3258c15e40e7930223c2024c04911410336060864b000d01e62448078809b159c2b74049925e33ac49682d50092221c06683b90782137416e82e905ce22e4419886d035a2eb42fd85790b8201342ee83630cd6151c1868327119e0a7c05b877f13f626343d782bd0c86022422b8c5681bf0d0c0c98b7a819b33ac2968049125e0b54675892d09ee221c49680b701be03341e18a5507b20f3c0d68a1d11e215fc1b180e7144234444fd89431461039e2b0832b02fa2d12066c45501be221c49680cd094e22e2066c0b71a22247c07385670cd22eb40668b051b462dec32a88ce819b10a421680b7019a2c146d181190caa0f1c10e88ce81cf344448f8bad01ce16b4582877513f61ebc2b680b70cce190c5bd84e7119d039e2b680b70cd60c9c4678655053e10ec32183eb0f5d037e07484b115a9013621784370936039c05280df081201343c68a0d0c3204a2074c67d01d10bf61e380f081d324b421784370936037c074800705fa27e416e842b11720d2c50642fd925a11343258a1c809324bc16a8ceb0a660bf4436804915aa12a449682fd10da02dc50e832f0cd6175c2d982890cfa24ac4968127119e19541ba842f074e1e321bac3630a76074425c83748a7715e4688891f1b46150a299cceb0a5b08c4496443f8c2235e416843a7839207dc0fc83a7146901262e88b25065e19ac17e886d125a0b7417488b9106601243dd843d82520d2c01582139b261e32024c289078e05f41098049048910ee48f843b16961f443ea87330e8610f463a443b887610fc399878318e9139e32a899d18d210ec5a544b18a761e32254c1b50f190c160538304894f0b7449644758c2200ac09443978a5a053453442fd85ce24b216acceb125a0b9c16a40a3853e028c0508093101212c417e42d599d624b443682d504630ba4419422d846208b430442d599d624b450e8ceb125a24bc5d682d5072e1ebc4fd87ad133a245423a891f081e2c146348887024e233a23acb13119e32b453a4397922a296c2968a6905ba053445c42d5922a24b405b82dd11720cac0e8817d00560b5426d80c109e2247c25388f1196e03cc1b489eb0f5d0e3e1ad8305020a10aa17ac7c3171d0b7e05e8060856731a43ba8b04837b0c4415e419587d61e0a0a2c83305ca040c43640c5871611d432485bd06d236c44278d530c7622846c283130bca23ac67340b1816232445e08685163502c62438c9104062f040628c2b017e1a1462240af883602bc24e8499106e23d40568203124602c445e8a4b11a6229415986be815f246405682030b3a24444918647144e158c47a86eb134e0dec23084ff028a214c05781950a6606f2101c4871b1232420a2ca27028906f641b80b11179051627f862f0c9202b447a837b028a259c4ce8675066a0b4c66788bc828b1efc6664139863a2972057c7bf0ed623d41bd89a709fe18bc375864902722d1c6a48da709f6188c0a28b670cba133417a87d50e8602bc43885770c6a080c0de82de815f02b448c810d032a20dc05880af117a23ac4694195893a32320a2c1e3114904e6086876b0e9223d41bd8439134e13fc31786eb0c92139c3e986750ce204e419a85ef072e0c340a288710952222c4ec838f114a1ea441b89ab032a2462254c31b11490e5e37586490c5e269c27f84e70fa619c42f7867502721efc47a837b1b56246432f819589fe192427387d3176a1dac39084bb097e13340ca8ab9106e01a41fe849d014a12a41cb42b386f6269c23284ff0c5e1bac3248dad06260a7c6d58ad712320acc3b587bf15ea197426680af1b4e1d7427387050fa6050c6d086710bde0652057c85306f613fc317890711ca02b405888bd05ea1f643ea87050e86169419a8339059e02bc0dc85ef0ab50bd627f862f176a19c416fc5ef015d0ace37589a709fe11941bd862f0c922a9c4ce8da70cea0acc056833505a622f20f1c5db13bd065627f8aa70ed612fc2668ab902ce14a41fe88f5093227c445282e510e104e619f8138828b078c42989230aee080c2f785f108c20dec27f86491222241c40788e505be12fc2668711015e369c3ac84e70e4e1f4c4a7867519ba2ae409cc8bd0676065446940af91ca241c388891908c218ec09c852907fa2ae405781450bbd04e60568907101e057409c8acf02ce20dc24e8c8a85bf248c2bb82030bde17c4230837b09fe244429185251a3a0fd416f8da709f604e455c42df9246) (ReplayFast.packedGroup 6 0x16b60898b7484db044c13645a5822636622c5c113165d15de089895a8ae7044c62f456182261a322adc1130d91076608981d88a83044c4a841a78226069a29dc11316c114d60898a628a67044c631452d82262b62288c113184d143e08986c48a1b044c5e34507822626ca282c113170d0ed608983b489ef044c34544ef82261a4a273c1130e211396089873489c7044c34c44db82261ab226cc113159d0146089805089a7044c39744c582261a52261cc2d123512c619a833705a22242254cb9116660fec1ca839f004e1f72253c05d0f9d128e1f383aa89430e6c0948af8822715bc089889884bb0974500449f8c5e15ca05ac6390169125e3278988891f19546d041438caa050a241c0130da5120618d8a8688eb05d453344698c62369a08cc5990231116e0be8618887b18cc5f2443b8c6626d221ac057078d0bc617886e2885b144434444298a2213ba206c51108191096288850e809314d4024417f82fe01220c1c183009105be0b7804882e305c4024442389b201220c0c18100911016241804887d7123c02443e9894201221f3c40500910f96286804887c7138c02443db89ca01220bbc17700910f4634380488783125c0244397894601220bdc17b00910bb633f8048855f0c9c335425d822614e43ad421d87062f120a2c49f0091044e089890b07ca02dc341890718ea1e143e983e707d22e2c0a242138d0a01220a2c67b121d044e05b856702261e143e98145120e19f45d14145816e159c08982e910561e0c4fd8b0510fe1e143e983e707d20f941f18c4f05ba16f4458890f024e231c32a8b4a82330a54586411387ca0fa42a940e787ea133429540e3891210d202cc1a906810126071868300b221b445082d911720b94419821d1256039c0ba83c7109e012448a8119119e2e541d181d680930124450805910da0b9441980e702ea213c18e892b09aa02840d485bd0afa03a657880e881cf24ac073805910da228416c88b905ca20cc10e8229009204f4467811306b6302408c8915130a02843e5898d03522c5a08cc0e31142016443682e5106626b42b1804911420c4c14f864f016e0164436821d045223fc4708807035216f463c834112c62c5c3df87c5096a027404786dd133a27344788da115f62d045e1880916c203ec17d41138092038c02c886d11420b6445c82e51066087409e88cf06260a7c327892b016e238440383350252018c08989ad0ac606a463c83410f7e1f142af84b50dba26744e6891f11e2368458a8afb16820d9c28241139256245402c886d01c6228416c88b906960d2402482e51066087409e88cf0626193c0d485bd1a9e1e3c478808917ea129407940e780b221b445082d911720b94419821d17e60bba071c05910da24b417388a080b3038c419805901ce24b2062c6130845016602c80e31066012408186831142339c478892b172a233c0628313122a044c28b8c911555044e4788049070e109202cc21d022624b414480588227038c41982e319a10166071883300b2213c10e822900921a0c4508ce7125607340e88c0906ee23ac1ad88cf066a0c4c53a87d112d610a2071c78d0092016410e88a101c6044c45c8bd9119e0c4c16e892d036a05140fc81190a2d051610e804900b2228408988b917b2233c18982dd125a04640e5411380b2213c10e80e3045230240ba843d06b5038e144821c80b30874254821d051201644968145195233541098059125a163c1c3821d051222840a2842d122a127458d8397123d016631d805907a2012202cc43b11e2084c0a283c1043a0a241f58049057e032c02c81dd11fe238440386490c861eb43dc87af0dba259c4c689fb12d60bb448a88a1063a197c54584c5022a12ec26b872f07b6344415787a5123e0d8c2a082a119720af412e80890226062c21882fb01c604f446743db88ea0f6a157c14507d6084c1e080590092190c3d7896b03ba238447f80cb057e10ec47882ed122a228418e811513f619244038a211a220abc0d0825d123d0bb632187af12d6257432484d506d2134c39d828b09861cbc18e86fd05d910ee10e8289028a00c421d892b0b3233ea21dc213028a0f041f5804900b2190c3d7896b11420c7463c42139172084c49682dd1141084e0a2821d0512084c2798915134e10b645080a1009213540a280590b7a00640cc8ca911e20da42168426842722e44508049063a04660248649023105164198ce70092051449681030d06163c45088f1070e24ac18e8213122a109658d858b123d084e02488a1063a354a0a2c83301cf0ba445040599142115c02c891501ce24b417482dd106622e46888943006205140b68ca6828b00c4109821c81cf016448a84570b3a039c4788387028a20cc2348b1b19cd05164d38457028a032c02c89150b3a18ec024831d11fe23841cb891f09021d2c3d187bf0c9230ba1cbc049063a039c478859d0b1601220a2c5bd0091039e6da814480b3012418e841b09aa02841cb892d01ce247c659845b11e2269c21285bd00b1109648f840f043a1f2c3e2898d14ee10941b18aeb0712163c45c829d057a0a240cc8ca881cf012426a831d01cd10b650a895481cf01244d385bd0cca1f144e68d4501cd0e5e20d82dd17260e5c45c43c18ac6159c2bf83c111e110a663c80488813070428343eb8c5218ac316891f1172030435f43d98b32)) (q (ReplayFast.packedGroup 6 0x2fe432e40c5911a196406a84d110aa05e421689dd01a606d406240d580c61794189829f0c9202dc4098af50f7e1b744ce814305ee123c33985a700a21b84681800681331194092409594a2089a045c8a70636106c05b88391026239c2e582cf172a179414f864f036e1dd43bf89cd0dba14c44c687c516b6198c04a8099011612b45f686b30d8203541028140836f229c0d682290dae151447b856303f20b7c5de81b6859f229c18d883906920c0c1d482cf015a172c18d80b709fe120454587bf154e2674223855117150ea619a88648607229c0d6831b06050d2645381ad06361194181c3d1068224da17ec873085607945fb42f183a213c430882df869604a42158b1885af229c2f285fb12762fe42a2877b03250ace22280a1130d0976072887283eb01845fa817f094603c41bc8b6283e72e044254191800e06441d441ef93f617d20c6c64903e505361a582d681ef0a7c27d40e5875206642b780f704ba053444b80e5031a23b44d6867b0d0607c447c88f5172a0d0418988c481cb0ea40fa81ef01ca191a0c6c25d031a030424a8a1105f9063612e814d01ee23bc2078897075215bc3af818d036a2e5443e8683118a0acc47a414d8ade00c40a6859b144e12941c489ee84bb03dc47b825d02ea0b7c052867e85bf0ea4453856f01ee23dc0a689251236103c4ee818d036a04644468937160a1dd4255834318d2179212ec3a9114e03dc47b814d124a066442a825d0bca0b7c48d840f014206f463486ee85bf0ea4453829f01ee23dc2b782df011227740c681b50232223427d893685bf03dc47b849b05be0f0c1a4887a84bb27741a183a901ee23dc0cc856f031e06341818119061a0c9c3448936837b0a7c0de40f781ee030450881ef14120f1c33480f081ef0e2c1d481990ade1a1405680bd085603dc22b80e504ba249430a837b114e0bc448d83c113ba06d4526888d089a11a43aa89fb1b1619f449d425d8d0a03dc341856f0c1a0e5c24e8457015a0ea40cc825d19f20bc61bd8b3b14b20b362b489b884bb03dc34280bd08560e5c1d481990ade326c1b48569113e15243be89cd0d3e1f1455f884d1b8219ec2f28927119a053a07bc62d01ee05f42d740f78d0a02f4215838b0ade0b3412e80f713ba0a8e2268a4c81ef0b3412e83a901e6022434280bd085606642b780cb054607c45ca85e501ee029433d866d036a1c24241868d09fe248a07bc5e5075206642b780ab083619ec17880070e620cd407b848399ca0d0449342a3949a19b212ec0f3160615bc30683a901121a1405e842b015a0e2c1c38199057e07744738813124a1ac44ee837b114e06140da8a4d09fe11a4446856313d21d543ac8c37123627ec3a180a50a8a1e942a988550b4617c412e82a309050b3634280bd08561a2c16681ff07a20e2c2b7821308991a363468341124627a448c468d9ac627a448e468b875202f421581990ade0f441ad82ed042624dc1868689868224ea342ca11078e07bc0788c590d0a0e5a0f7c3a903de00ac09482ce8d0b1a0c504856f0cdb335c3b34669892a2772318c9bf12de23da305c03107d203c2091c64302462a0a1d4c60b07510b7e1e383c305be03b21d4c3a903ee18b601585af825221ea2d0c3d1126d14a6042884489f70c3c4b044cf914e179449d8bf90f1d110e1e083db184105be0bf816f00c10fd6410831310750efe1f48a96871f0f0c05340b3882e02cc22142c980da156c29242c5933a19b41bf8c110e32194427342af85ba016a143c29506b502d631d842c80b7016c31d842d016a225c21c838500b622a4143833711260cd431682e105860b14171885b10420a5432484ff196e30dc3d687af0a3e26744b58c110bc6122c0e783c7077e0d6c420830d14b902d602d88a9050e0cdc449833509fe118c31682e105c6216c4108031016a229414a8599055e0d6c19189f8855f05740ba83c7108218c44bc8567198502d631d80ce80b70b84157868908c60a1c19a833705920b8c31684cf0c861edc3b887ad154e0abc1de87af12ba267419e833f0fe613fc623843919320c9c33e838f0a4601b4028879509f6246402d866b0b5e16842f98c110c3e15cc1fa80b489f701b4207841f0df202d21c7c67d064e12ec1c788530996246402d866a877b19f441b42af88c618b426786430f6a1d143db877105c60b24143833d067e0cdc27f83bd0cd201b41ff84bb0a52183c0b285b3055e16cc5d28844899f0b742bc868480db01b429243bd89fe1eb45538c47087232643db8771133a1a1c50280b509f6312c2f38af712b20ef429184cf0ab51a1e27f87ad154e311c21c8c990f6a1d143db8771133a0e660cd855b18ed0b2616482dd0d090e3e0ba838e85930a1c27f846314b615b43d6839905922652143c2dd050e192434388a8850f15bc231862d14821f4c4cb82868d1319f443846878ade0b7423186870f5a267454886848d0f296c342c67d114919fe018849b01e501b603685228cd313fc67e466788f2190a332c08913c118e60e88b948c6b11e42bf828a886b19340608435109118c60e78a488c330c544ab449f88ce13fc24f4183862a19243d9417182e2060c0304613824619c201ac055006917fe060818101e217760168129156d1746079802d0655085e10b85d10481176e2e88d5e8227044c378419b8226066a1e4c1130791) (ReplayFast.packedGroup 6 0x19243398b150bda13e427e850318560de423a860f0e560d9c266865b0f8a1c944e681e888eb2c5428184fd0c9219cc2f6879b0f3a25ac392865b099a144c4a78c0487bf22940df838b18021c741ddcc2f0f3106fe44b8c81037d0d260368bb50e7d09ee2ec850c837f225c11888a50bd218ec4e18649042609ec44888970692229444f8d2b10b6164c0df85bd1292331c3c184bb099227ec44e854306c6367a1a4cc110faa1d0c1a4864686b3116420f43498b36252442d427b914a191c5fe867b1152158c10986490b7a305c3ba87bf0a86196c1b184bb04f50cee32484c9034a34f212ac8b5014a012c5928c570bb502560ee80950b7a193c12a8213016e0a7c0c987bf0f8e259c4ce8b9f0e8a159419d4255842616f432782550f321efc600865b112e132450942558bd2267460b8254867730041ac4255887a224204ac5650b7a193c18a85e909020254347870d01a62e643f48255066e0cec0cf806f069207121dcc67b10ad0db6197815883b30da41b681d886ef0ba416e881b0322210a1acc62f1ad22ccc32a85e9172231d41118c11059e0df41aac71b0b59065e5bd81970c71095e435881d159a21a2117c191159a21aa112c4af095a148a111c4fd18a901ae117806a83a712f420f407790ea21ac40e883d191221a202dc2571a75012e198804b00ee016c44b82e9024b0b74173882901bf22bc0c8886280b7016c092867d01bd05ce1398a8c81bf16ac4c8405b809604942758a0b00b60bb2063c4c3154a208202dc3bb01be016c33e83b909da26441ef80c706aa0d2c40040c787760ee400380c70c3a114c0b9813106b6042c39884a682e70ddc1ac81d304cd031e5648223044a0d6c0638d7281bf037c02dc63b0986016a025c9c1009605cc0ee867b060105ce33d808b0985012e0928a47024a0294276807711ee11d44e884eb02e6012a28ac1ad12a513ee34d8754895717a41be871f0e3612ac536860900de0fdc271833f0a6512ae2db85c70aba3154269407780ee049632c812510d20a6c251ccf112350a6e173889c824b049448d829b105e10de174889c8537064412cc8b503470b7444e41258cb233c203bc2ed095619ec05b84ed024a02ec1808c8908ea19f40d182e708f22d3c438886b00ee1614672885f0c861eb44ce8b9116661a1c031832a83470494180867d09da11d401b8c8902b224dc43989251876068c1388ce500ee179418784370fb21b9c2e0823480ef0cc46e08b7b00ee096414d443795060cd4433430181762d3441c4125816e13b40ac81dd0602128c261808b0cfa0ba441b83fb0b0a190c3d687b90f6e04944ce898d0e5223ac412830f053e2ccc27d8437011226ea27dc0b70cfa20dc4758825172210e41988363072a1284031817905261f74594835a824b20c4092800689872a945c4883886030cc42768c8908ea05d40528191025e1f0c5bb8301009512ae176867d0cf612ac45288a701a220840c88c8900b7224402d889e895719ec05d882107160294276876508e9128e23d84791071126e3da874518022f7a17bc08b117d06de0d6854682b306dc0ac82f710f1073e0e78b0c8907145430343a989a22b421c6c73b0cb6172427243498daa1312181c4131ace162a17ec57f0cce2cb43d742cf8c120b3c30342f785ba21da153c2a717190b7e5fa864c83eb103c1f48057005a07d44ba80f285af074427882de859f01bc2a0428192ce10fa130c1b90aaa074212ec5e918ea150c1c6860682b3056443b422789fa194c5dc8bb500da006c2ad4159836e0b9c174815910b107f624c823083bf06fc579896918c906de113888b036e03440ef41e58c9217f461a41df911a084c12e888d0c92207c0fe88830992089c44581e510b216f400b857d0cb621f43df87c50f8e12944b389cd0e8a08c42f48c6519be077c304420589ba10ba0fec81f044e222c12e8205111a079443b82130c92216413081fd0eea2bca0fec99d03fa366c43c426190b226b425a85bd10fa0fec13082d910f109864d684b510fa1274324855f110a13fc23089db135109766c8888e844f1a0c4464205814a20fc43b831d011222340f2821309a229743e5898d135a158c14085bd14f107f62f48141182222120f2c205111a07942cd85971782158c109888b0bd218bc43e83fb1a1a125433d888f0b7a192429789a083cb364444681b7040a223c0c888790c6e19240f28883093a32446378683110a089c44584ff006216f42f4856513420fcc1d841e583ca132432480170b7a331c43e865b037200c43e281fd139a346a113c6831a190816446820510fa12942ce4205911a13cc44181b71b22223c00b81e58d06222a0dbc213111905660c8881e828303042448acd070e113c55b8aaf086a09840ac8bf4824b10e4672861c81ab06f42f2408b90e6079404540d3997631e2062c30d06260d6c1a185e4811721cc0b082fd114e022c48d825d09860b4441c80c5114e0d0c2f2829f12760c4c06a88f70ad20da450d819901a607e206ac34302520b7c2fb802f0ac624dc0fb819905ad034e226867d1276034c26483d081a70c4c32788f70ac6204c47383690c4a287c50d8411082616e42e481128117097441c808b12760316176867d01a224da045c8a710e60bf40b0825d01160b4419a81290686179418980c50c920d0c2f2865907a224dc59487d112d6))) (q (q (ReplayFast.packedGroup 6 0x2af447a40d5814224dc0fb80d5117a0a7437581f9063a1f2c3e2898d14ee0b6415e887103322afc4f088f513b232a20fcc1390dd503560c8887103ee028449b81a90dd60c7452e85e10f96248c4c68b1301a907de109893683df191445e4195832a31920b6cd0118c9017602e816d0a9d07161088158831f132c27f855481ef06840d8880881df07dc0fc8031089901de11f8158805f15bc22b846f08f2118c173802f05ba072445b88b5115e2d3c01880770c8203bc05f88af08561dcc5268285117a0614456845701ee056468f827f0372124c0698c6511821e0c197821713f6090438185b3155a10ba07bc5e9016e2c146648d210eea0fdc28c826b12ce267433881c50446194426940ef8062323407780f1108602241e3816d0ee60a0c0e3828504fe07dc45e8159031e2c1407b89cd11561f141a285d304ce23041938bb308a507260c8886910d6218c0a08678805f0b7423e863b10460c04017882506863122017c47d128211e4414807705ba208c025883b0c9e18ec1808365005e05642e581ad182617d2017c7810e620724250834b005e09fa03bc2dd08c611f423c846f08ae0aec03b883b0aa2208a03bc2e705ba07bc188807703220ddc12a88c083df0b7417382b5061a12644608255115e2d3c4558843006219f418c88bd02b20a2468f877303ee085429c81b9048231942d981ef0f0512660c8886b1626217a15dc2dd08c611e4189831d0932156417382dd0b8e06441bb88b7115e029415d45c78a3a21aa2acc31d06260b7423e863b1046209418088eb10351266231846f119634cc4898b131169071638d86d506fa07142ac40ff882213f432986270932190c2f687ad0f5e1edc4ce8a3b12ba1dc400d8323167a074c0368525098a278c005810f01061a4415480fe8b8b189c2f4856d093116de3288bdc8b5f0c6c3b444ab895620ea006c00d104102e620880b90d7213922d5c55b1a6d12ae33d8597107109de2f486330f5a1ed44b3899d0e8a31d40e1822306fa12ac38f871b0dda16b4303860907fe09da1aac3550701165e2a884c38c76130a2a8c04b05e319ec41c404b85da1f6c4138551009620bc699867d106e2fa40cb88250b2e16ac17886430f5a1ebc4ce89fb17222ccc3088335025234d4031850509b116ae33e883705da012c6998a5b0f5a26745f481970b5620922cbcbe9032e2094176867d106e012c4178d330b2e296c3d6899d0b5732ac53a459790420bb42cb82f18b0a0bc22cbc1d10332154432187b70e5206b40ac828903f207dc278801f10520da457244db84e2314a21fc2e710410ef62e087de809720840258b4c84c315b427f86551349012e02581291891012e0258829052600bc13081d109e207fa130c04b105219f441b802f052601540cb88250caa0bb42a883bd182e1dd43cc82610b8205646c9878084c317a42bc85f50c0e066428c81f70ce2266c13043bd8af215443218d4d0f5a0cd4140404b877a15441768197104a15fc23c86430f5a267459987b50e8a1edc3b8872912ce106c3ed88271722012c2cb85bf0b6a10fc1fd84db12fe141c3658c77195e05a22cbc3fb03ba183c2a0843f80c604a421f404b85da0fec3ed8827045217040258c010c0e183c40d85e704e6066c65787dd09c6316c27242f185e220a20cbc327032d163e2fc81588b172f5c2b7457189ea20ba261c4c310411546314896c84a3183c12886068a2318a469344998c26190a206c5710bd20fec1ff84ff0a061442066c0cd12490ec621c83890d06084c3758ce511f2166c1d88103094a30621d8c8f90aa210e408183738932166c575803106e60ec420680c982fa03222aacc71088915462c7863b01ca084c3758ce5020623e229dcb7f169507962de81e483b729340ed452f8d0620dc00b81031051143622c87a88a032f0464844eb8b8a1822257c627198a28b2256c5850ccd129e2808d0a88d715fc44b42c589fe26745538c11044619dc310861f058a1102219c2a5066e29ea1efc405185d00360a288a708fa0bb4006406f87a22292006c145114e22a4324847708d6227c23f847d08ae0f4445285bd17be051445385e9185e15e43ba87990bea150c3048607001a01bc1e24323976a01b426c429183762e5a0a2cccb042602ce35480d110420514059849d002e22720dfc4c90cb5051631d89c3037e225c248889f093222741488821028a192460585bd19950a4644b84a5037d07a62de8b3482a30a440ac40db86460562059c2130166208434189fe816702cc0df86a90d0622941098017113a0fec2de864907be157c44f846109fe26a425d84d118422102059c213037e1aa434188a5002e22741fd85bd01660e2c32483df0b3a216c14b80db113e118427f89a9097613444208175191a02943e18d6f0861036e32488910c6606fc00b889d07f616f42bd863b03d2113c19b80bf0bca036c25d865b0f8e1f243a287710c0e2cd46dd866f04d205642938323190d036e219842f01b60d8c4fb815905de054214bc29708eb306c212429780aa05b414b40b38d520cd444881bf112a1fa41098683114a18cc324857b0b7a0fec1ef859d10b607a444f8a4108c213fc3e887d7135226844fd8747099a12fc2f38bc3016614ec2bb81ab0a8d07a600b889d0b7a192444a87e903d21f444b5865b097613446de80a5108107a61fd85bd0af6) (ReplayFast.packedGroup 6 0x3474292815d027600d40398b6719fe1efc3e585610592138c26286dd133a263458b879718220274047810f0be61a4410482fa80e7031418d828e80cf14642a98649019616f4241865b03fa1f244d687710ac6051403382bf0abe0e140db81a900e60224052850b01d106de43183f904ad019e28c8483028a26b42b185bd0c92154c32d87c5139a355c3e487710f8e1d140fe806702ba05d4137831d03fe0fe41fd81e91732149c295850309fa09d42e340678a32120c0a289ad0ac619242a985bd0cb61f243b887c70e8a1f144e6872503fa0a5c3df863b07ba019c229831d0636179413780a500461d844d78c9c80cf02dc2de8d57133a07f432481ff07f20fec0f48b9904a209a41ad8335162a34d428182750fc221ac0db8c2b0a3a15041bc8067073909d616c8c9d04ea1fb41b38af683ff07fc43143dd8a32120c0a289ad0ac619242a985bd0cb61f243b887c70e8a1f144e687bf03fa0c342de83dd035232744be80e887bb0c3405b899d0b7a1f8443183f907f607a44358251036e036c072852904de2ccc2a0851d044106de2de864907f62e642f383f910d61f846ab81b704e614741b3897f07b9154e25d84d1184209ba28cc6830126120c27945018a0230aa241c5e90c5e19242de85650a32150c3ba89cd133a1f143ce86710906196a28cc5550aca16f42f4862f0c920d8c1ae85190cb6331c3df87c70f922a540098967133a1d143b881e50036154c3388a0f0446181c2f5837d0a361c6c5b545558b7a1924600879b13f625ac4aa865b06c6146625d84d108621286052826e8887039413743ed804609ba1edc03104510eee1ed826e8773110c13740bd81ca05d4052849d01da02f414787b10c7a010c09443a7835235b2181c31d09aa0284074424788de028459e41ab827a036c12383c6816327ec4ae84c90162107c0d5830282f705ec1374377862e255a0f8c19703e2185a105c20b05f50b562c082d486a315fc333434587f611e41cf432f8c4e2e42194c181027907d602a81f484df2104137885505ce0ddc41e426f87720514341885304de20f43cf864906520cbc15f850b1ad90cbe137883d05b2210a194c26f107a0b9440d426f84260ee413788470d06214c00b884b0b7a18ec32483291036328c27986bb07763002194c68301a2214a137c3b904de07f4425898113e6128440d426f8d06214c1dc85bd0b360e2c69486490bd209bc60882690fa21f544fd874319b6324c632426f8c9216f461a418b8d060c7442a85fb061a1e4c18d818b027a0b7400e418b861a1e4c18d83c7068a163a0a7c31b02a20c4c186832f000a05d413788250316053c52f8328865f1a0c1f6426f82ea0cbc412417d8a8a09bc059c57b10c501ce2de86470426158c0598aef00e501ee1d3813c80e7084c31d81930bca2e54525832b03aa02f40be80f3027a01cc2e9876280e705d4195807b00e637043d8800706a2167a285c31d06361e4c4218b95027a142c0eb83c68a171a0c42981dd03be0cb442144a18d022132229c3130289111e2e5801887c30b640a2437b832222da0ddc56b1ad20dec65885530376168c29641ff85b222ba0edc1db03fd0f563ed87ed03221f821d1c2e90d06022a1b9c09310e10246209809108410cce6b88c0283b30dbc0ec4217842a001a0acc21702b10426084815883f707ec0ac4127824e0562197c5a902b100160028158865b0e8c0ac43298652056217fcb5102b1090e121815885eb0f840ac42ef9a3e056210cc21902b109fe13f81588047008c0ac42bb8f760562147c2ef02b10a3617f815885130f540ac413d827a0562054c0a902b10a1658e815884ab1cb40ac424997060562123ca6502b109165308158845308a44fc40438086056211cc23902b108de11b8158841f083c0ac423b8476056211ec23d02b1085610a815884830ccc0ac423f85120562108c24702b107e61228158808f011c0ac41f78bae05620dac24102b1065e12481588317173c0ac414f8baa056208fc1b502b1045e1468158821b0a3c0ac40e5865a0562058c4c912ba27ec5d087aa813311cc2bf8369167e047a049c099106e024c49b82e9114902be2158b5c8133064445e80991149026e08b81588133024c16e8936812718ec04c809b106e024c42980d51149026e45280cb013218ec0fb88530426026404d80cb0c7602bc2f281030cf623d449c84c90626053c3e28a77157502be4758cc0813302646608cd30162248c10984ff114a026448680af106e024c2798853071207e41b987bf11ea2a9c1bd8461088d026631d80e50bca334c05889230322065c47588371272229442980990425039666980b101ca22f40c886aa81cb18ec19b8cbf0bbd02c64c080b0812718ec41b80e5117a062c19285e501260cdc2ef40938c76062c19285e5066224e441b80e5117a229408680930425062e10986eb0c922294108863b106e039445e829d02ea043426480930bca345c18d85e10cbe248c3e58495131a2784044805d078610ac053835a81271324324829d106e02dc472880f066e0c4c0a785e10f7e1f2c3e286fb0dba26744c68a7705f210cc0a18d350ff6290c0c580930ea20af455d89d9033232a447a40938126142a108c63b106e03940ba8cd30bbe029424e867f066a0f0c07680b10f760bd20fbc8a5106e025c49b82130dd604e43e2810314ee)) (q (ReplayFast.packedGroup 6 0x9ba098c13104dd04b6096826e826704cc137412f825e09ba120c24104dd05ae0b5826e8087010c137417982f209ba0bac17504dd0d16276826e864b0c941374331866209ba023c04704dd041e083826e820b0414137411d823a09ba191c01b064506ee30d81ba84c318bc20641f18c5e14ea08bc11703e1097e317826081ef06b407b40118022097a02bc62b00ad0cb63148c4285f716141a242df8afa136a05cc36101710a46317829083a710440e942998c9219ca14bc353079909d61f485fe8067064401942578d06325a129c46b024509460a28c608127024c636418f8b02063a115c253127d082647b868311e9080e4098683101d07fe66c883883df239c34188e4827f04fc3fd41e98e8219720f1c4710add03fe25e80fe838f111455f863082ff064c091410982122772079c3e901e504d609a826e81e700b40bf80f2836f032c0ee830083170b94091414f8196053c0c541959876048a0c7cb9d0d06160c47b418589c209ba0bec4df04dd049644b817d0249037e16e82e701bd05f606582e9001905de34182e502ed05be0b783eb0a9d05de1d18aa482bf16ec2a24137826e05261708890826f07745a74123828a229a087c0b70c662242074c37310ea21a400b886281cb1a0c1b9409588ae11742ff886a80af118c0914055835a111a01ac3af116d009e13e80cc804718ec3418035004e0dcc0498145180e19ec49c8649134e132402a802306360cec6d5827d11ea18c411840238c761a0c06a826f02ea0dcc0728023051e02541ad40238d0618ec06a867b1272269c2648649016e203c1b980cb026e008c22b84a5092a23d44918b5f09fe1db43e880e880471a0c31d80d504de19ec49c89a70992008c05f892303c61782011c63b0d0605d4076808903c633b45b380230f9633842f24055806a009c0a2805500ae18ec4d3868301aa09bc33d89390c9205d4407809311ca0dcc0878dab0a1e33d447a82df03dd043e34181e2812b04a451240278cf600d40a280b70426009c32485bd037e1efc3e287c712ce26744e68745012a15942f48b0515e635a45a58a0f14da1824281805b07fe150204ac213004e16f401a8649037e1f243b887c5139a29dc3df899d154e005c2648145016e106c31d8095021e191c2b184b50b86355c3fa88ef17f631345e184ff12ee006c2ec8322821f02dc06584570c62200c00d84ff088a03a65da82c8815700c40fd8006812b084c0138035028a2b042de8649037e1f144e680170eae170a013c213006a009c055809510ea0a6402788f8812b02ac027809501d102ae0a281ad0b8217a40ca8bd7151e2b0c0dc887504d223e42cd8b0c804f23a440b8213006a051405b802712e215942f4810f0c8e166c47c806708da0fec1b483f10b6616d42df80ab003e0e7c3c387210e4606144ce895d13f6088c5f8813b8f4a15da055c41b047e06443c3811f048a124c0e381b5078e153c07280aa821f129424a806681d3249c24a859c804f043c4f68875028a02f41098035028a205c474887511f22d7c391857d06d211b41fd839506f21f443cd876d016e009c5ff8066804f0fec1cf80270c76032c03d85e509522e4459980e8821f21d431d8145027617940878875065a02f209dc035042621d40a280b70d06032c32a829f027614dc16c88c10292103c1d64149924e05062ee8434827715f44748817016e12d447c8b5f08da0fec1b487230eda1e6c3e8839f09522e44599802701d313fc1cc40c582ee09ba052c22b0a06180a04ac43900ce25c2039c4ff08b217a4222818f02ca1d2453b815f133a1dbc6088a9117620cf42b94035806a0512033c8f919ca249a01ac073012a00d41c5849d18e500d601a867b012a0e2c039849d00ce077431d8213052e032c13780a50bca031421c844f1ac602f2062c683127223a440b858303520e2c05b849d124e03a46bd81bc814b025403380350cf6084c3418939018a249c67280a5021f0b6403d88c081d3118437786f70dea26743b88745033502961fd8583035207742e080a50779031601a867b00ce2c4c05ec2d9118102961c5879b13f605f204ac073006a02540fe8bae812b00d437585e9006a019c16c80950d06019c0ee8593035202dc03980350c7619ec47488c10282084c4938bd709fe0cb42f280bd0caa0a7c1378c110a761f643e887d5082a105c4c689fb0e8606f458f8b41052202742df8576812b19ec40b4073806a33c2033c03519e219ec01a887509e6127401a82130762249c4c082030a0202fc23a40358c761a0c01a84a5093a12541cb88ed1232326c672856e808b05241674035842618ec01a80670bca02546698145032222d40ee87ff0d06192402280730f7e1f143e38967133a27343a2859d0bd215945a58b050386140c1674095806a18ec66980670bca21a40a28683008a06a42be8aef00e7192435e81390b5d019e0a2803500ce334c04a859c80cf00d44348453006a334c32483a6806b1a0c324863b019614642a9806706e6177c01a81fd00e617942298b670f960514603898d162e25f434e407383fa1a0c1b9856b0a3205142408073065a22f201ac683006a22f4039c1450d060b641b940358d060dcc5ce88f5101e239428c85530c7626b429b855f028a301c1c2870112461a5c01a876d12d627d409c8af504de17940ba813c806b118415f86490196) (ReplayFast.packedGroup 6 0x14c05d8105861e05d45388105045102ee22c80b7057a022407580ad0f862a04097812b0eba2a9c25d80370dce1dac29186050469014e22c84ff11ce1bbc37b8aa70ee22f445d88379058a178c02989dc81070e0c041808f94a620e2041c439137e3062036c4d706ce1534331403d8cfa0faa013c03d00de00f4013806d011d0206174828880db19240c6805587a20dca01ec03d004e189c31d8055114a0204324831f09a218d444b806d1042003405d8aa5095e0dd2036c31f145a1f144cb86270c92134431a88970b9613ac42d8251029211c45e786b517c601b2040c055031d01b644e8acd113d0156013803d0c4e18ec0d68319011e172c32483cf09a20ba40c6863506e60b7401783d500aa0e9c2b1806d01022d340b280c68103037c04181c910b901b632481390f921dc426887bf133a006c553835709fe33fc0368a05098a158423486b701021e3a047c0270c760b9c1748373011e031c02584c0811f0b9c047867d075d00f601e88a507a2009c0f485cb007a2294313863b0406208400680bb154a01c432187af12d62a2c30c830d02ee224a038c56706ea094a012c167004a0ff403842098bde1c2a101c027007a07a432485cb0c4e05d4101885b04a205245e7889d09420b5422b846301da030444f420382ea19243138191073a2244157889f009a2f3c1d68397113907ae244838f050d07a601e818f914a044633e88a8807b009c01e8649031a0dcc08883d0831b0c6c6c64111804e189c01e831b145a1f144cb835105d20b741e7837302222074411816586ea20a2088c627063628b43e2899706a206b416e87bf079e172c0ba80df02220acc20889bc822300bc3248627099218040c682b1168500f601382e7004e04441b982dd02ca00f20bbc343069a0a4c143416582ca05dc41d416585d21542088c02706e6023c16e803c811f064403cc67d10e900f646083310039009e09184e1126e048c013841d02ca0f440f489370b960c640d6813909a21f144e682e505b220e42188209007a2bc4195854b0ac6063c016840706c627441d9403d83d204e43e5898d05b210c4104891b05ca20e43e289cd0dce1efc26886490b960c640d680b7040607bc4f08089013a023c03c899d09fe30445da803d03d62f0c3f283a2807b267411982350b4e00f40888aed082a12ca104c2e510720c642f080cc83d324dc324831904fa13441e84165893a0a540918027083a0bdc14e8937138e0f44324821b1236172c18c81ad016e080c09c84d10f7e1f2c3e287c9133a26344e6877113c20224047828304121a3c0f4854b07220e4c4d4801b044a14ac27f815d02ca249420c84c50912092c2a74295804e10744e38937093a0f4409182950cb20c640d684d10d1e0ef42b183da8437172c050821b13cd138627080e480f301e449244eb8b32020e14a83da804f048c041802709c3008c2704027804e048c20e808303ba0c0418d8a2d05b210c43e289cd1a0a0cec6cb82088677246c250817513a21742013c123083a020c01382130636192417284c9067607fc13e804f0411009e091841d010624dc16c843107a20c6c32485e105ca13240138838883b1bac20e44e185ca07fa20ec10107d5081e669891a820319f449b408386e60f4409184df07d60c6c32480e505ee0a741b989c7052a022c0d680b7145a031c3df87cb0f8a05d436e899d131a27344f0841d123610441048d8b0a3e020c2f28325050e029c015822881070cdc2198143087a123c17c8d35040e17cc04181010d861e5220ec6490b96132420e44df8cfa0dca058c3690161047608e830688b7010c22d420189e20802248c191075d0fae5b4893a850713c433f83c70506073a1cec46f08f222742088896852705ac1fc410585260412159c869032222d200cc457063206b400c83eb073a0acc2488926873b06b41ce801911f110ae01884f113a219fc652842b039d136e170801c89830ba441d44b585ce12a61758820893b022c063449581be225a241c023127511d601182f688e3172c18f84d118fe3412064c191019111ae0178450874f172c18f84d1074d11462b38629158d076e53781da83f707ec4ee4147828e1302223c19903ba0bdc65488ae886b227c33c8896886322fc34188bc885313ec5404425810a224a0a9c1530261105e17388928607013c40e40d5860603540ff4303835215f42de83028823128433f428985da20ea059c18f01660dca0b8c34301b60aec1a68170821704d4095817d0215085e02181350256041c2148217051110360a9804887af0eec1e084a107ad07de19a812900c616ac602404783ee011a182c56d0bd2296c58584ea820b0c14082806087f305e403043498f5a26743db877100360d22049ca9d012615ec47b41cf839e0f1a1f5c29f053a235c31c88c087d335dc09a43d787ae0e121eec5e90add0f5e6b28134879b2d5c23988288763268c1d88aa2877b24ec47b812316e61dec6c543b185ba2b7a1d7c8c105ba22a21d6c6490ae90e9e31f86428743189c1d0430f8bca0c3c0914149969e052442d43a38bb21e421cec1ad01422af418c898687332af44e983508263010c0984397897612846de438589420eec21840458bd21efc3e38967133a1d140e18b4b008a283a1acc3d7183d055e228815708490d4e207835884df16f46b581be808f011c0cb412b8256)))) (q (q (q (ReplayFast.packedGroup 6 0x192401380190bf6078c2e0803101d60c7c35e815f0f8a13c44e680070452072c13484b915ba06641f98b231b4902be01c8649004e17ec00c81e30c4e02bc1d38aa101d60c6c44b40af8072192400c80270b82049407585d3152a15ba029c0190306009c00c86270bf6078c02986430f5e27ec035856e80a7006401c8125004e170431385fb03c619240c7818108ba182c2b781910072192401380190bf60f3c02987e9112a224444f899d033e02fc2c8830d015d063e5e78183913a05ce16e82b280d700e432480190c4e009c550806b060903f601c8019079e003407e40658c8615bc3da87450f5e27ec3d68967004e00642fd81e30b82097201cc03900ca22a417680270b820064313849b06a1019600c82e7003205cc040817302c205cc032812082e7009c2fd801903c606b42e0862712a60d4201cc03902e605de17688a881fb006431380270bf6078c32187b50e8a1ebc4fd85c10bd2114430480fd0c0d05ce00c82e70072019400c82e9051204840b0c19105da21d2090c2ed118100e6013858b0072009c090885b112206440464121804e00642e081ad08d615ba081c03510b900e600c897b00320abc15f80270bf6078c31d85c10072068c03287e9112a216c454889f090a15bc0b08199018e05dc44981030a860d8c330842f040a275c27481210761040e01380190bf6078c2e08775139a259c4ce879d18ca070c0b9810282ef009c2f480190bf6078c313863b0b82195419b816d129606e413480ee82430c9c5ac8121043d058601380190bf6078c2e08d9d19b609ac1398775139a259c4ce879d18ca040e53682c307ee14ca032c2dd003100e600c82af004e17ec0f186270b8211bc32187af13f6355c01c87e900a309dc2b74039804e170400c85fb03c6189c23785150c85006601c82130072014409180270032008c032857b09010296068882e812f0344297406581a220a2028c051042600e2028c12300a2019401383fb199225c2032c67b0071014601c8019175d00fe2bd8bae8073058401380190bf6024c2408122803300fc028801903fa00e2028cbd7004d00fe01c8213004e00e401181030077034440e4019807e009c00c8649063e1af43e289cd03d200e41098039031e006601c8213007233c401c802700322f5c027803f099619ec255858d02c6025c01d401980720064109403b8666249a00cc0390076009c01f85c1024633c451e867b003208c201dc039007e00ec091862f004e15942f4838b160a332469087750efa0ffc1fb826b12ce267434f8d6918ea352c111816506fa111443482b3020500ee091862f004e15942f48b050eea259c6b48d4b00c900e601f838b004e17040b08649063e1af43e587c50f8e1b9c4e687450072106c02881a504e215f40c18bc305be0f4c11987e50a8e0f2c2f6803b0b99014601c841b02c200fc18f838b014a01440afc649004e1af43e289cd0b8217a42b285890e1a2e6407ec543035e09cc1e2405182c221cc17b808b0072106c3248027007e0c7c35e87cb131a048c063829d0cca10aa01cc1610c92009c01f831f0d7a1f1c3a287c5139a1f2c37387bf1026239c1c585c1123605dc0d282710afa060c6068039189a2f0c16f82330796057c2f6820d0dbe1b84348873d00a20ed407e8a3b080105de01f81611236192417b81770245067e3198649004e1af43df899d0b121c3450782a7033e06bc139827a82ef0a7410d40a585ee05843248027007e0c7c35e881311ce02942b7416182ee069401385c104e20c2c0b040f381e60caa0bbc93b05da239c40982f7024615bc032c0271992348458283ff07ee09ac3ba8967133a31941618532807f05dc1098027007e106c101803f01162a94082403f807e246a029c0270aca17a42e087750f321efc112403f82ee05ec01380530c92170409181ad06361af43e587c50f8e263437389cd0e8a08b4138857d189a2f0c3f28dbb05be060c3728233079617b4032803f041a1b6c352422d824621cc17b849d053a19941df4177804e162c0bb818f00a5089666f822d1515063e0138649024606b418d8589031e0344047418f809e040a0bbc02702ee063a101cbd702460774180833b1875063e01380530c92170448d81bf0f8a27340c781e98afa303a0c7c0270b82014c324891b037e204c47382f702c2029631987c70e8a1f144e687bf133a259c01386490b8217a42b28cdf1696070c304860704460292029c0530426014c0c6c2ed1275014e029818d0046048c05b8027071607f466485e90aca348458283ff07ee09ac3ba8aa712ce26746b48c751a96088c299816506fa13fc60885a50c3e129c2328a52831b014c01381778b16009c068810590e620e4075c1750821014e01380d1004e014c1c580bb0ade009c5eb8176817715f42b2808f860621ca029c08f02460e2c0ee80bb02ee13c404181ad016e009c0278175006224ec48d82f7124a344c198829d00a603ac08282bc81d713fc0d680b7004e170404480eb015a10a20bbc123035a02dc01385c1199217a466d8d2107fe0fdc3ba826b154e259c4ce8c751ad2352c111853302ca0df427f8c110b4a187c19f84a705ee116467841658e321c7c27384e30ca2140c5a540bb804e158c2b28083011e009c2b2856303ba048c0d680b7071617040c8804f02ea00c449d891b05ee2494198829d09fe) (ReplayFast.packedGroup 6 0x19d407c80fb0a1100a60018183004d000e0138003024a000c42d800306e600640a8803b0992009c23780a9029e0f1c57f83a1169e159c06081d7140d000e00c803b0992009c23786490c4e000c014808306d20d4417e87af12ba25ac5ea8abb03a600241c686d1175206ca041c0270076000c01483730106225c00c81510b32208404a837511210256264846f0c92189c2b38bcf0c8616cc2dc85c90f5a1ebc3db896712ba1dc46b48bd50692157428885e30be2185c4bf83f3049d020e01482e3104100a600c84c908de1924313809b05d20b7441180290bc218d41d088311052159c1b24029863a0c4c0b58179104a0d34030400380761324013846f0c920dcc3138019019606440418095012e15fc1b4835105fa2f3c3d687af0f6e16e42e486fb12ce26744ae896b0e521dc43f488951122006c1a98abb083e074c15380090c4602e41c684e700061a8c38c8323030e00a41658d750701025e0418896812b0064047c1510b3200c4696408380320544264846f0c92189c04d814f0c6a0e8406f85630ace073a03cc77900cb055c225403b807604441b9403b86e601e4032802706e6020c174803a810706444cc406585ba009a01dc5971075009e01380650076271a032c06501ca009c03b8097014901de03280e5004e19ec068883a80e70d3452582bb02960fe2032c0270939017616d8122804f032c09180270cb2192402e89c710e621843f088690bf616f426481bf01d21efc3e287c70f9202ec027899d14ee27343a2877114da17a454a8a0f1696337c304851b12ee327c5b5405d804e017407280651102048c2de86490992005c0df87bf0f8a1f244ce8a770ee201cc0e3859c80e7006411f84430a1a18c42ce4065804e017407285bd003208fc32486590246159403287ff0566011409c8a8b088605d458482bb014e010c10b828503e501962b285bd0322006411f86490992005c0df8cc70f8a004c4e68045088e337a02ec027123615bc09182f7053a132440988e70c9202dc032837300ba053c236836916aa2d9c4c58a570b7217243e28413139a044c16640658c9200642de8565008a06fa02ec8f7003208fc1b981191a860f62013cb85004e15ba01fcbf10caa00640518d390a9206c42bb403d93ba00de0e58244804f128c0138569006e048c05b8369007a03941fd85e907e2319c2df85b5002a0d7c33d8475007e132c55f874914ee259c3b781c3044225fc291403f803208fc091844302ea0d6c19a803f0bca029c02182850f0d00fe1b480b70ad217a41fd8c6706be00541f885b50b7e19540b6843d03821f444ae89fb0556074c09d403d804e0da42b48019047e0e2c01b812305ee24ec33e8373089a0fec01e80a109962afc3e0874f003e257c4c1403d86da064411f817506b6076c00f802b073e029c39085e5133a33ba013cb85007200642518027047e00c4278804f03f5009e01c8191003208fc0138123006200f425289bf11ce204c17b893b081e13fc039829d06da07c40ba865506b617940ed80a7074a116a01ec0310322006411f8027024600fc050803d0cf6166c654881711d223044f7819900e601741c4403d807e132c00c8123014208fc01385fb006e239c40982f700e6249402e81990362068407781b918ca1e0c3c4878512ba1dc43e98ae90122088413d8a0e806f00dc23684a2806f128c01c80cb08b22e1401b84f1009e020c492403788b200e422b8123007e02842658457007e00f4013803700ba33a449240378322006411f85fb0246066465480ef127606e4249836d18ca06d403b878b12ce16cc01b86c70f3229b415a85210235017601f8019004e17a401e8123016e014c2d980650b360bdc49d836d011e179451b805d0786018405381c5060e19ac25b83b6811f06f454d843c80cb00c400c823f13de29343a640538bd2336c1858775139a259c4ce879d18ea352c6b48ca1044629b41be83f707fe059201fc191003208fc2218175057600e401880f103b605542cd89dd023e0a5c1f6834e807b006401385fb0196158c2b2803d047e02ac01f88f6807b023c0594039975e23da013c03d06e50066013858b0072009c00c85fb03c6025400c8627004e02bc2fd81e300ca014a057c039004e00642fd81e3015e120400640af80a6006423c8457015e0e2c01c80270bf604b418f819101fa15ba096c181077612841c283d7078635942058325081a04b207ec0390c92009c00c86bd0f7e26744b385fb079e164463282c3112102be02980390c92009c00c85fb03c6189c2e080af0c862a843d7831b13f62ac444e40af88fe11cc046c89d00d705cc417405380a6006403581250836006405f808d01fa02ba035c053003201ac092cb4d10b502fe44b82e9105102be01c80190c7602bc18d8315017e224a057c0390c92009c00c863b0d7a031c3df82d70501023601c8027015e0c6c04640af8072192401380190c4e2a84017800c80d7014c01c86490032189c013806b154202bc1e688ec80d7009c00c86270bf6078c01c80530c760c6c18a800d1126190c3d789fb00d602fe31c80c6815f00e432480270032189c31d8aa1018e00341e782e906ca15c2029c039004e00642fd81e3092a014c05780958902216a029c019004e17ec0f18039092a192431385c1031e014c42d88690636052404a8aa0815f02bc1e0841b0072)) (q (ReplayFast.packedGroup 6 0xbac0028627000611bc5f087ad133a192426487b70ee2006c3d7895d17aa25ac4b38581075a17242dc805f0fb6089c058838d09ce0d24366873909fe1574418803d00fa018c094839b05a22ad40eb407d88062efa01ec03d00050156091802b107206dc001402b8056000e324841b000a009c001862700bd00ae0158627000a11bc5f087b70ee21eb44ce864909921604145830d075a17242dc85b30f5e196400c842d02a2053c09b850d00aa0c5c035c89f1626105a02ac00508de189c32484c9003625745ea896b00be032c00c817506b60cd40948d3500c6010c1c684f7032e1b3439b819902d234945db403d800a189c237864909921604145830d00be136a015c0050cb2048c015814f085900ae09182631026239c00284c90c921784287865f124a18c43e5898d05b222fc58980c10bca2c5c04480a102ea03b2002c02b000a00f4109891a807b084c01e8005093a001401e80c3107100f6002818d000a015417b803d00d600142f2833702460c74050829d0cb2204c473801907a226145fc84cf0f7e125c0d081b10dba267407c8433045610f2035c0050032048c01e831d01420154439823f05ee0a74324818101b60aec04a83350d7a1efc3e587c5133a26344e68a0f057a35140cc820111ed00f6002801900aa21cc32c818108860aec1e88095066a2fe43fc85e502fe1efc3e2899d14ea00f44c788f6807b00c401e4055800a00640918181187604f42f2831304c6192432c83d1012a133c2c48d4f011203cc47b400d825e041c08440058056001414d802b000a02340158437000b003417582e71042003417382e111220f44452862700aa00143d6405582b6024c5f0400592ce0034173800505c222441e888a502ee16f42c086270f5e27ec0358ae70f5e25743d68aa702f609d444f845d03ea0caa006c0050c4e18ec00c844302f601f4324805507a20dcc006885b01020c0406f832904ea217c435831308ba2a82006c6490032064415d809b001a0cd46a6808105ae02fa02ac07d000a05ec00c84430c76031c0a482bb047e0f4404d88a50102225c02a889313ae029c0218284810316f4313859480ab0cd400c80310c1605544eb805504fd01f603e81610101025e17488a880fb0bb41d74055837205b40e540058056001414d805480d717a466f81e119690156002802b113a0ba40354005800a12d403e80050056015426a86490c4e18ec2bc85bd0cb60eb406387bf08ee0f3427a8c1706ca207203ec081000b189c00c800503ba160403e864909aa05241738329084a0c5c14580990127117444b8275113d01f605180058302024c03e8097000a015442d819111221fa432480190b7a196c022856e800b006418e80a9000a026c134810d06e60524386832a812f0f440f1409389aa01f60bb816105ba0482037c23f0401012631383390be20a62015c02b077201f2015c07d004600ac024818d00de0252036c5c900d901be3248123063a008c1318d6c8093012401582e700dd012601580a505ce024c0ee85bd012e0524449831706ee1efc4b3899d0f8a2734024842307c61c5a024c07d0b7a189c1e081810056275c05585f5065607541f380488157192431385bd0b0206040f081e718ca2b740ea83f3009312c45f78048814b00ac051c2e702ed024e04b809302ee16f43248627112e224c18b837715421efc233889f07be2f7a04bc01900fa00ac0ee83290291024e173802a80fb01f40498122812b084c2d0409380560774109830080fb01f4254802a8107006421783591aca084203ec02b03ba2d32015c02b10b60154015807d004621cc2bc86270302006417688750b7a1f845a7813d10be0c4c14f81930f7e1f1c36e899d0e8a050c19783dd059d01f6015881d00fa00ac42d802b169901f643980a31aba0512015c055005601f40188213003203ac0418123031a277418e8037048a06e40694083830200c407582130bf6006405286490106275c01b8245037231940698785061a1f4c15d83350b21020e3248191003208fc2fd831d0d7a0b743df82ef12ce08046bc80ee805701542fd807d0426024c0c88097021e0bb40158bf911ce204c17b893b02460a7418e8c790f7e1f1436e899d139a020c2f2833708662e4424b85b701f203dc2a240838032060417682131276192406d82bb066a16c2015c07d0322043c04b818100aa17ec109841b014a19242de80831122225c015889306ee0c5c3df8aa108ce0252015c019047e036c15d80a70056275c15185388107015403e85fb0426024c04b80a50b7a19240c8810f003208fc20d831d05ba037c35e8aa10fda1efc3e384670dba26743a2837b0156360c0428143091e0b3c2f185e901060cd4057816f0a7e083c3b940af832208fc1e08773039600dc12a80dd089e0f94030820f0a7d020e324831d0d7a1efc5508467010502ae0c881810032036c15d8335141e1fc2052c2ed092101f603e80a50146048c1768b6e814b01f4040c08102ed01f603e80a30426031a051c213011501f631d80550b7a192400c80c700fa0ba40b8882503261efc60b856e80fb15e431385bd0c9200640068171075a2a8444984bb061a0c5c0bd82bb066a04a46a6815303a2028c20289d7009201f412240a390420b8c22f8890812f006422180c507ad02563138649062e0cdc15280838dba2674298814305f2) (ReplayFast.packedGroup 6 0x5043fa403d8022189c002846f0af2190c3d6899d16662e443d78be70f6e1dc4265822112ba2f5404889fb01fe13640ce8504807300b401c4035805a1fa401680350022189c002846f0af2190c3d7895d002e132c5ea8891055e00f4002801108de189c2bc86430f5e257400b84cb17aa03fc01680910f5a259c00c83fb073200fc17e809f0bd234641964039800622a201ac137002100b60088627000a11bc2bc86430f6e1dc400b84cb04421ebc4ae8bd5012227ec3d6899d12ce091c05084451a722ba400d802b005a0afc1ea8af7079219cc5c8805b010a126431c881c805b00442bc801700560014313846f0c861eb44ce84cb0f6e1dc43d7895d01422ba400d842706c634e42228abf048e08845ea809113f6259c01c8af7079219cc02d833d1046040c4574017806a208401a87e9112a0044313800508de15e432187ad133a006401a801702ea04f44498b331722110c3db877112ce03fc0164035802e00440018035008f012c41d40358032110c00b82bf00560f540088627000a11bc2bc86430f6e1dc43d6899d12ce05d40c8813d10c2217c07f8b91166600b60fb835b021a0a3c0a681b918ca0caa00bc0350022001400b88910c4e11bc2bc86430f5a2674016865517222ccc5dd843d08760cdc6a685e709fa004400282af0fd200f44ac803f8022189c002846f0af2190c3db87290f5e0da46ac8355072900f60088005055e189c237857900a2190a01ac01711220b84008402d802e006444983ed13ad005e0088627000a11bc2bc86430f5a00ac01c8019002e09043d789fb12ba267436e802d0caa2e445998bbb01fe00d40cc81a1009e208c42e817505760cd453a85b70cea01bc522803e806b0044313800508de15e432187ad005600b400c801704821ebc4fd899d0c7628fc16e854910460d8c1b481750576037c19a8a7500ae00d2016c011005600e400c8017048200b401e8199009e22ac42e823f0432011c5518185020e208c0ba82bb0262029a027c2dd002100f6002801108de189c2bc86430f5e257459e8d39175627ec3dc898d000600645a0854909a613941b782a10e0e0c8415e402d8032005c12082b9002200b45c4403985ba0f52016c1750022189c002846f0af2190c3d789fb011200642a4814905ba0da415d88af1156029c02183c316ee30a4095402b85ce004200bc5fb000a02d4008c00300221bac002841b000601dc008814505ca004433d8017003200440a2802b0142001420d800300ee06a441d81ab0bca06f437786f70d3e2afc00c81ab0bca195447c8c17009d00ae002841b000601dc008814505ca004433d8003000a20ec016804f005611b401c402d8032106c00880170cf6000c41d8175027a179432a800500ee05140d4802d00720b3460b8774805b004400b867b000620ec0ba84a5007a03c40168264807b000c00282ad1ac500ae00c841b0022005c33d8003107605d409e85e511d2205c2218005028a02dc03b832b009e043401c835b16be0cd43b687d11a6a2e4459981f6802f004433d8011028a001420d8003017a01da008c0050022106c00180c300ed004600c81230022028400284cb0836000c03b82631072239c49d8017024e179433e8655037a24dc37786f70dea15f455386570d3e257c2828abb0e32305c02f40178006048c002841b186601da008c8390836006409180b7000a000c03b82631276204c4738c3b024e19f42f289370caa0a7c2be801713f62d7c5a088f70056004425e84c70a6a141438c80550fae1f543a3874300be00f42a4405f90720014066837f17a101562be86551072048c05b881311ce00145c88b3309c609b44ac8063065617a45a5855d136d00ae0ba8d13124a177432640118032048c002841b000601dc40988e7002e27ec41c893b187619f449b857d024e179414f865505b202dc131854900561f5c3ea87470ee21d0c01e80cd028e004201ec57d05220764399401192ba195405b8005081e13fc54082a900221082015c0190246001420d800300ee204c4738017127620e461d81270bca195433e893705b202dc5c88b33005624940668cad141d00ae4ae8655016e001420784ff05521084164801119c5005e00b87d1000624ec41c80190836048c00280771876049c2f286550cfa24dc0158d130a262d2c066402b800a005c26384bd000624ec41c80190836048c03b8c3b024e179405b87d1166619f449b8b910f361db436c87830afa05d4131836d1026239c0fb835b04d20a3c59c814d0a0e06e463281ed019a13fc03440178006106c091800500ee30ec41c841b000624ec33e8937000a1e0c00b8d13124a033463d8c64802f000c49d88390032049c2f28123016e00143e88b330cfa24dc5c8876d1026239c11382c903ee13fc1f74003800600ac0a282e5000600ac0a281a90d0618ec002864901aa005c13781fe802f00ac0a2800302ea0b6401e802b000600640a281a90d0618ec00284c9027a17941898af50bc21f2c4c68b170112005c6918922802f000c00c802b028a06a431d813d0bca00142648af50f96263458b80890626178432480170b1218c4027896501d900f6001802b028a06a431d80050c9210c43f680170b7a15f4457869b009e1e0c3cd87d114da09845a5402b8056000c02a82eb000a1924264862708de000c2c0828b007a0c74410403d8006))) (q (q (ReplayFast.packedGroup 6 0x14313863b003200bc5a782dd047e00a4460867d03c60dcc32187ad12ce00943138005003219f40f186430f6a1d143db87710e521eb44ce836d0fda08fc0008021115e066c45b848905de1dcc01b8159003e1c0c61f82fa80530b745a78005005e189c00080190c92134418e8d950c6a159c01080de804b31940dc82ef01dd0086177806e803b04dc0048627000a0064448885b009a0abc11f889f09120084454836d0cfa0dcc2b7801d095a225c01889d7023e293412281b918ca1e0c4fd8493036a16cc5e48aad040900761b985e9000a0abc42d87e9000200643d687b504ee26743a2843d180210942d9801c8043002442d80050c4e000432484d10ade00841b985bd075a2a5432d4021800a00640108479011e225a010c001000a134400c823f0c4e0eb41d085b3061a0c5c212801d93ae002e10a811f03690026004802905d2011c31d8301000a00bc31380010c92134418e8d950c6a159c0f18375017d0026002882100120bac06884de8013001400c8029104211f400081630c4e22a426882eb10b603444528071075a0e8432185b3061a0c5c3db84250ee20d0c31c8b950752264c15d8249069a0fcc44f8189073601d408b400180020d7c00488e703de008c33d88e9002e16f4005856518ea25a46ab400b80062374011882706ba0d7c002800b03fa236423d8c30802f0514456829d016e209c002800311ba0d741b0835f11d20c2432485bd0eea1ccc2a189550eaa159446c8947043a237a004c003000223741ae8361000a00643138009068a00f433e882703c611f432187ad0f5e27ec2a185b305ea230c634889480130004474889500120036173886080130004004889503220ba441340098c92189c000836106be22b42b785670012355c3ba89670a620b042ab400980020024430856f003208fc45680050c4e0d742d985bd06e6003429e87750f5a288417183510332209c1ec88d8801b00040048861000a22b415788df0006237400c8443001a005c41384a103d5005e00082e31159002617088ac800300140008009003a034400b401d80020bac00484df0002034400240178cf60402008ca270d06013a004c0170012004200bc0010012005c002808b01a20392005c1fd0d06158c0598c6f0066074402540098002025c00082eb00020ba400b80190002001423e86270c76110c3f4885b085a01c432187ad0f5e1edc4ce877117be00744498b33009200b400483ad0b92002c283806302520ada005c005003213f469a8525066a057415d40098c4e0004002847d10b601c432187af0f5a267400c80cb003a224c0168049166627ec3dc86a1132e17ec2218003097e133428384f700c6059c35286e90e2604a413c82bb02d6285c05680090082009405f83711b02161a004c02101b2002c0048a20805b25ac32486270b7204542f7820905e60a6200ec443068601ca00bc017003a22441718000803b0ba40004017803200042218005002e034400e401780ba0002008c12305ca0002006c44302d605e414780a700c2071408e81f8800300340008551057e000c01e889d05660b9c01c4001801a15bc31780190886000c00280110fb620ec32480170c7610fc2b3881d104208fc2168d3f07ea00bc32183a10f5a1ee43d784bb097e133436e899d18d226344b58049166604540d384ef076a018c3708129057605ac50b80610002044c3578b17011200b2000c001010e082a016c1cd000a006421c849f1822272441485e30266161c11b8266802f00143248003105e20e40ff85bd002e207451388291802305c3cc401783fe20e409186490352162422980168023003400c8443000a05d409e80110046128401f4011803200340ba813d057e15bc3178443000600143ff891d0566232c008863b085a05441ad83350252018c021807f11da11e41a887ad0f6e26743b8804916660a6458a855b0bde039c4bf401180062474091820716120162006c00d0076130c006803b000600f412c400d8ade003441d8823002200a631d80c6802319243ed8019024607fc0ef85bd0aca01140c98d3e801b15bc0148005004600340088035055e0b7401640358032110c01a8004802304dc006c56f0052128401181750032110c0018005001e005401581230c920a74008810510e623dc15d842d066a00342f2831300a212ec09783e901ea122464d82f90fce2db2028c3130ad20a7400286490c5e2bd44c587bf0f8a1bec36e899d139a0be45998b6d1a6a1e9409f808708120b2a006c4a1004605d4221800d014e05f40218257051a04aa014c003105e22d448e80510c760b84014405180060014091820703be009a027c1d10a2e00cc637804b891611541a3403f885a05441ad81290696010c085403d868a00642218175094204d43b284a1068a363a01dc01505e200e41a280190246110c0ba84a1004604d433582ff047208f411d8aa904860b6408240398cb2000c2514035819e0072016c4a110b6227c07580e28053001406780288057204c01187da802f006469f4015917e008c411401180460652007c4831075000e002841b0006003c01d802b114a19f4002841b0006003c01d802b1151003e00280d1005a20840078035005a064442d400f806a00440018047006a005c0088627000a11bc2bc86430f6e1ca43d68aa7003200e40938425007a005400788030ea6) (ReplayFast.packedGroup 5 0x38416940118012048c00581a900022c4c006c661010a02240de400b8012006409180b70002001404580e5001617a42b2867b001a1924268831d02721c3406985bd0f7e1f1c3e48013049a2a544ce87450ee2006c167400d81ca001443a8a27070e019c243807904b60192005c0090116008c0728123002207f440e8863147a0004002831d058d001e0048003000a001c48d802707c222d2003c009000a001c00a80d10861001e2b780090246001c16c867b01ca159400280090002006416d800f0056192409c85bd0089001e004812305b215bc0048005003221cc11f800b06da040433e800d1072001c47b844d19ca249424489dd023e11240ac8493091a020a003c009001a20e42b78019001604040918873000200c40038085066e05b40dc824513b9001e004800313a200641b6867d0ade043c00380c9014e035a003c01900120db41c58101087200743ba800709ba0422003c019001200c400189d1047e001c17a842f149a16cc556401d8aca17a40028019047e259c4ce8c7518ca088c1be81b90e3603bc2d6819900a50036004805c80170024439881302460a742b7810f0002000c002893b0c920c7409c87bf0f921b744ce877105b620e400e88f70ad2002c0428337091e10cc21e843b05f217bc07c80f700da1e9a005c00911ee0004002893b09a2192400c823f01b610b400684890012006406d823f13ba047c10a800b01061e8412b401d8012048c16d883910e600c40048019047e0014216859913c9003649284610f510026004801d112a007c41381910019007e00482e91129007600488ad05ba2252004c0030012007401282b305ce007a012c01d05ba007e001889c803b00740048005000200640c8801f0ade0094014812705ce021433e886b0caa0dcc23184ff0b8900a600f80250712159c0c880050c4e000401484630c861ebc4b58139183900a6173822e804b000c21c8acd070e0b9c1c581c8803f00640028001004a22a4093867d084a229432a801f0042227c231825e804312240608b211599007e00c8025115219f44528001024e10943f4819110b616040028627003e227c2318b0f0f5a1edc3da8aa7133a1dc43a280210336225a012c7e90322216c2c080050c4e000432484d1004a00a444f846309fe1ad424f83ad03ca16e42e483488053064442d80050c4e000421c8489018201ac2278a7d09f21efc4ce8bcb156d0096000800509a2192400c819110b61604313807b084a0c5c6ca863508c610d2010c0050c4e2ccc15f80cb00020e2c3f488a5113e0cbc23184ff0e1e001427f8a05098a11a46418440803f03043258a28803b0074173801d0012)) (q (ReplayFast.packedGroup 3 0x7fc007831d0681004600380090316002a006c56f000e002c0ee80090246003449d83010032002408085e9000a204c005856b024606a40008127010a1954188829f0042249427f8c1103e21f643e887d5131a27ec3a182bd163e2d04148809d0b7e14b2006c56f0012001c091800b035202dc00080050c92134418e81390d3a1efc3e287c9154e259c4e68771163e17241728839001a23dc1c3836b159a249427f81bb0df10036003856f00120064091800b05ca20e4002800102721f243b887cb131a06a42688649063a1a741b18011124a0e2427f8357066a004c09e800c8027002400189d1000a057429383f30756) (ReplayFast.packedGroup 2 0x120004473867b0002000c46e800911ce008c413814503de005c172800a8003000c0048007123633c40018009000e246c0a28005004e06a410380010c920c746b64007801a19ec004800d004615bc0038123001606a400880090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296212 : (runProg 6 (evenMask 217) (s2296212,get4 s2296212 0) p2296212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h50 h58 h63 h64 h66 h73 h90 h96 h113 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296212 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3922,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1022 u92 92),Z2033,Z2869⟩,⟨⟨(R u1 Z389 1),Z4007,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u96 Z1210 96),Z2246,(R u128 Z3307 128)⟩,⟨⟨(R Z621 u5 5),Z4119,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1494 u89 89),Z2389,Z3591⟩,⟨(R u96 Z803 96),Z1791,(R u50 Z2662 50),Z3784⟩⟩,⟨⟨⟨Z152,(R Z3942 u90 90),Z152,Z152⟩,(R Z1072 u69 69),(R Z2140 u58 58),(R u57 Z2925 57)⟩,⟨⟨Z459,(R Z4027 u90 90),Z459,Z459⟩,(R u57 Z1244 57),Z2267,Z3339⟩,⟨⟨Z685,Z4142,Z685,Z685⟩,(R Z1524 u32 32),Z2453,Z3652⟩,⟨(R u50 Z873 50),Z1853,Z2700,Z3830⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z3962 u90 90),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1124,Z2191,(R u28 Z3072 28)⟩,⟨⟨Z529,Z4048,Z529,Z529⟩,(R u28 Z1343 28),Z2333,Z3445⟩,⟨(R u7 Z719 7),(R Z1574 u32 32),(R u50 Z2560 50),Z3699⟩,⟨Z932,(R u101 Z1901 101),(R u50 Z2766 50),Z3874⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3985,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),Z2228,(R Z3182 u64 64)⟩,⟨⟨Z577,Z4089,Z577,Z577⟩,(R u28 Z1403 28),Z2365,Z3524⟩,⟨Z765,(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z3733⟩,⟨(R u28 Z972 28),Z1958,(R Z2805 u114 114),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3926,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1041,Z2058,(R Z2881 u64 64)⟩,⟨⟨Z440,Z4012,Z440,Z440⟩,(R u96 Z1219 96),Z2253,(R u128 (R Z3311 u127 127) 128)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4125,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R Z1498 u89 89) u125 125),Z2404,Z3606⟩,⟨(R u1 Z817 1),(R Z1817 u97 97),Z2667,Z3791⟩⟩,⟨⟨⟨Z162,Z3948,Z162,Z162⟩,Z1076,Z2154,(R u57 Z3001 57)⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R Z4032 u90 90),(R (R (R Z490 u66 66) u73 73) u90 90),(R (R (R Z490 u66 66) u73 73) u90 90)⟩,(R u57 Z1253 57),Z2271,Z3384⟩,⟨⟨Z697,Z4148,Z697,Z697⟩,Z1534,(R Z2460 u64 64),Z3658⟩,⟨(R u50 Z879 50),Z1865,(R Z2722 u49 49),Z3841⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3970,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1128,Z2205,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z545 u73 73),Z4055,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1358,Z2341,Z3469⟩,⟨(R u7 Z725 7),(R u96 Z1584 96),(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3707⟩,⟨Z945,(R u37 Z1911 37),(R u50 Z2770 50),Z3878⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3990,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1182,Z2232,(R u128 Z3200 128)⟩,⟨⟨Z587,Z4099,Z587,Z587⟩,(R u28 Z1410 28),Z2372,Z3545⟩,⟨(R Z779 u32 32),(R u50 Z1726 50),(R u50 Z2650 50),Z3757⟩,⟨Z982,(R u37 (R u7 Z1974 7) 37),(R u63 Z2811 63),(R Z3903 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3932,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1051,(R u57 Z2070 57),(R u128 Z2894 128)⟩,⟨⟨Z447,(R Z4017 u90 90),Z447,Z447⟩,(R u96 Z1223 96),Z2257,Z3322⟩,⟨⟨Z657,Z4129,Z657,Z657⟩,Z1506,Z2435,Z3620⟩,⟨(R u113 (R u65 Z847 65) 113),Z1830,Z2682,Z3820⟩⟩,⟨⟨⟨Z187,Z3952,Z187,Z187⟩,Z1094,(R Z2165 u105 105),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z503,Z4039,Z503,Z503⟩,(R u28 Z1291 28),(R u37 Z2291 37),Z3390⟩,⟨⟨Z702,Z4158,Z702,Z702⟩,(R u96 Z1542 96),(R u128 Z2475 128),Z3666⟩,⟨(R u50 Z884 50),Z1869,(R u113 (R u101 Z2745 101) 113),Z3860⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3975,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1139 7),(R (R Z2220 u105 105) u123 123),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u28 Z552 28),Z4060,(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2345,Z3496⟩,⟨(R u71 Z745 71),(R u128 (R u96 Z1636 96) 128),Z2600,Z3713⟩,⟨Z952,(R u101 Z1933 101),Z2788,Z3882⟩⟩,⟨⟨⟨Z360,Z3995,Z360,Z360⟩,Z1195,Z2236,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R Z597 u92 92),Z4107,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1447,Z2378,Z3564⟩,⟨(R u96 Z794 96),Z1734,Z2654,Z3762⟩,⟨Z1000,(R u101 (R u71 Z2000 71) 101),(R u63 Z2824 63),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3936,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1058,Z2086,(R u57 Z2919 57)⟩,⟨⟨Z454,(R Z4023 u90 90),Z454,Z454⟩,(R u96 Z1228 96),Z2263,Z3328⟩,⟨⟨Z677,Z4136,Z677,Z677⟩,Z1517,Z2440,Z3644⟩,⟨Z864,Z1841,Z2692,Z3826⟩⟩,⟨⟨⟨Z261,Z3957,Z261,Z261⟩,Z1112,Z2170,(R u57 Z3015 57)⟩,⟨⟨Z515,Z4043,Z515,Z515⟩,(R u28 Z1302 28),(R u101 Z2317 101),Z3430⟩,⟨⟨(R u7 Z710 7),Z4163,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u63 Z1568 63),(R u121 (R u113 Z2529 113) 121),Z3690⟩,⟨Z917,(R u101 Z1891 101),(R u50 Z2758 50),Z3864⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3980,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1158 71),Z2224,Z3158⟩,⟨⟨Z568,Z4079,Z568,Z568⟩,(R u28 Z1396 28),Z2356,Z3509⟩,⟨(R u71 Z751 71),(R u128 (R u96 Z1652 96) 128),Z2619,Z3721⟩,⟨Z966,(R u101 Z1938 101),(R Z2800 u114 114),Z3886⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4000,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1204 u32 32),Z2240,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z605,Z4112,Z605,Z605⟩,Z1470,Z2382,Z3570⟩,⟨(R u96 Z798 96),Z1765,(R u50 Z2658 50),Z3778⟩,⟨(R Z1018 u92 92),Z2026,(R Z2858 u127 127),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3923,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1023,Z2034,Z2875⟩,⟨⟨(R u1 Z392 1),Z4008,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u96 Z1213 96),Z2250,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R Z625 u5 5),Z4122,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1495 u89 89) u125 125),(R u63 Z2392 63),Z3593⟩,⟨(R u96 Z804 96),Z1799,(R u50 Z2663 50),Z3786⟩⟩,⟨⟨⟨Z156,Z3943,Z156,Z156⟩,(R Z1073 u69 69),(R Z2141 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z460,(R Z4029 u90 90),Z460,Z460⟩,(R u57 Z1245 57),Z2268,Z3359⟩,⟨⟨Z687,Z4143,Z687,Z687⟩,(R u96 Z1528 96),(R Z2456 u64 64),Z3653⟩,⟨Z875,Z1854,(R u37 Z2703 37),Z3833⟩⟩,⟨⟨⟨Z287,Z3963,Z287,Z287⟩,Z1125,Z2193,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z538,Z4051,Z538,Z538⟩,(R u28 Z1346 28),Z2335,Z3447⟩,⟨(R u7 Z720 7),(R u96 Z1580 96),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3701⟩,⟨Z935,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2767,Z3875⟩⟩,⟨⟨⟨Z334,Z3987,Z334,Z334⟩,(R u71 Z1174 71),Z2229,(R Z3183 u58 58)⟩,⟨⟨Z579,Z4093,Z579,Z579⟩,(R u28 Z1404 28),Z2366,Z3525⟩,⟨Z771,Z1712,Z2647,Z3735⟩,⟨Z973,(R u37 (R u7 Z1962 7) 37),Z2806,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3929,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1046 u5 5),Z2060,(R Z2883 u64 64)⟩,⟨⟨Z443,Z4013,Z443,Z443⟩,Z1220,Z2254,Z3318⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4126,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R (R Z1499 u89 89) u125 125),Z2409,Z3610⟩,⟨(R u1 Z823 1),Z1818,Z2678,Z3792⟩⟩,⟨⟨⟨Z184,Z3949,Z184,Z184⟩,Z1077,Z2156,(R u57 Z3002 57)⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z4034,(R (R (R Z491 u66 66) u73 73) u90 90),(R (R (R Z491 u66 66) u73 73) u90 90)⟩,(R u57 Z1254 57),Z2275,Z3385⟩,⟨⟨Z699,Z4149,Z699,Z699⟩,Z1535,(R Z2461 u64 64),Z3661⟩,⟨(R u50 Z880 50),Z1866,(R u113 (R u101 Z2732 101) 113),Z3854⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3971,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1129,(R (R Z2217 u105 105) u123 123),(R u57 Z3110 57)⟩,⟨⟨Z546,Z4056,Z546,Z546⟩,Z1367,Z2342,Z3472⟩,⟨(R u71 Z736 71),(R u96 Z1585 96),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3708⟩,⟨Z947,(R u37 Z1912 37),(R u50 Z2771 50),Z3879⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3991,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1186,Z2233,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z593 u92 92),Z4104,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u28 Z1414 28),Z2373,Z3546⟩,⟨(R u96 Z787 96),(R u50 Z1728 50),(R u50 Z2651 50),Z3758⟩,⟨(R u28 Z988 28),(R u101 (R u71 Z1988 71) 101),Z2813,(R Z3904 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3933,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1053,(R u57 Z2074 57),(R u128 Z2896 128)⟩,⟨⟨Z450,(R Z4018 u90 90),Z450,Z450⟩,(R u96 Z1225 96),Z2258,Z3324⟩,⟨⟨Z659,Z4132,Z659,Z659⟩,Z1507,Z2436,Z3632⟩,⟨(R u65 Z849 65),Z1832,Z2683,Z3823⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3953,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1098,(R (R Z2166 u105 105) u122 122),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z509,Z4040,Z509,Z509⟩,Z1296,Z2299,Z3394⟩,⟨⟨Z703,Z4159,Z703,Z703⟩,Z1546,(R u128 Z2477 128),Z3668⟩,⟨Z885,Z1870,Z2753,Z3861⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3976,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1145 7),(R Z2221 u123 123),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u28 Z558 28),Z4061,(R u28 Z558 28),(R u28 Z558 28)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2346,Z3500⟩,⟨(R u71 Z746 71),(R u128 (R u96 Z1641 96) 128),(R Z2615 u49 49),Z3716⟩,⟨Z954,(R u101 Z1935 101),Z2794,Z3883⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3996,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1198,Z2237,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R Z598 u92 92),Z4109,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1449,Z2379,Z3566⟩,⟨Z795,Z1749,Z2655,Z3763⟩,⟨Z1002,Z2011,Z2829,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1060,Z2117,(R u57 Z2921 57)⟩,⟨⟨Z456,(R Z4024 u90 90),Z456,Z456⟩,Z1231,Z2264,Z3331⟩,⟨⟨Z678,Z4137,Z678,Z678⟩,Z1518,Z2444,Z3645⟩,⟨Z866,Z1842,Z2693,Z3827⟩⟩,⟨⟨⟨Z264,Z3958,Z264,Z264⟩,Z1118,Z2171,Z3052⟩,⟨⟨Z519,Z4045,Z519,Z519⟩,Z1305,Z2329,Z3436⟩,⟨⟨(R u7 Z713 7),Z4165,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u63 Z1569 63),(R u121 (R u113 Z2532 113) 121),Z3691⟩,⟨Z921,(R u101 Z1892 101),(R u50 Z2760 50),Z3866⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3981 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1165 71),Z2225,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z573,Z4082,Z573,Z573⟩,(R u28 Z1397 28),Z2359,Z3517⟩,⟨Z754,(R u96 (R Z1653 u92 92) 96),(R Z2620 u49 49),Z3722⟩,⟨Z969,(R u101 Z1939 101),(R Z2801 u114 114),Z3895⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4001,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1207 u32 32),Z2241,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨Z609,Z4115,Z609,Z609⟩,Z1472,Z2383,Z3572⟩,⟨(R u96 Z800 96),Z1773,(R u50 Z2659 50),Z3780⟩,⟨Z1019,Z2028,Z2859,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3924,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,Z2055,Z2878⟩,⟨⟨(R u1 Z398 1),Z4009,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1215,Z2251,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨Z628,Z4123,Z628,Z628⟩,(R (R Z1496 u89 89) u125 125),(R u63 Z2394 63),Z3596⟩,⟨Z811,(R Z1813 u97 97),Z2664,Z3787⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,(R Z1074 u69 69),(R Z2142 u58 58),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨Z479,(R Z4030 u90 90),Z479,Z479⟩,(R u57 Z1248 57),Z2269,Z3372⟩,⟨⟨Z691,Z4144,Z691,Z691⟩,(R u96 Z1529 96),(R Z2458 u64 64),Z3654⟩,⟨(R u50 Z877 50),Z1861,(R u37 Z2710 37),Z3835⟩⟩,⟨⟨⟨Z288,Z3964,Z288,Z288⟩,Z1126,Z2194,(R u128 Z3095 128)⟩,⟨⟨(R Z540 u73 73),Z4053,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u28 Z1347 28),Z2339,Z3449⟩,⟨(R u7 Z722 7),(R u96 Z1581 96),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3703⟩,⟨Z938,(R u37 Z1906 37),Z2768,Z3876⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3988,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1175 71),Z2230,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z581,Z4095,Z581,Z581⟩,(R u28 Z1408 28),Z2368,Z3531⟩,⟨Z773,Z1723,(R u50 Z2648 50),Z3752⟩,⟨(R u28 Z975 28),(R u37 (R u7 Z1971 7) 37),Z2807,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1049 u5 5),Z2061,(R Z2884 u64 64)⟩,⟨⟨Z444,Z4014,Z444,Z444⟩,Z1221,Z2255,Z3319⟩,⟨⟨Z652,Z4127,Z652,Z652⟩,Z1500,Z2415,Z3611⟩,⟨(R u65 Z840 65),Z1819,Z2680,Z3801⟩⟩,⟨⟨⟨Z185,Z3950,Z185,Z185⟩,Z1087,Z2161,(R u57 Z3003 57)⟩,⟨⟨Z493,Z4036,Z493,Z493⟩,(R u28 Z1289 28),(R u37 Z2281 37),Z3386⟩,⟨⟨Z700,Z4150,Z700,Z700⟩,(R u96 Z1540 96),(R u128 Z2464 128),Z3663⟩,⟨(R u50 Z882 50),Z1867,(R u101 Z2736 101),Z3858⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3972,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u7 Z1135 7),(R Z2218 u105 105),(R u57 Z3111 57)⟩,⟨⟨Z547,Z4057,Z547,Z547⟩,Z1384,Z2343,Z3475⟩,⟨(R u71 Z739 71),Z1590,(R (R u50 Z2567 50) u58 58),Z3710⟩,⟨Z948,(R u37 Z1913 37),(R u50 Z2772 50),Z3880⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3992,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1189,Z2234,(R u63 Z3226 63)⟩,⟨⟨(R Z595 u92 92),Z4105,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R u28 Z1415 28) u32 32),Z2374,Z3551⟩,⟨(R u96 Z790 96),(R u50 Z1729 50),Z2652,Z3759⟩,⟨Z993,(R u101 (R u71 Z1997 71) 101),(R u63 Z2815 63),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3934,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1054,(R u57 Z2076 57),(R u128 Z2899 128)⟩,⟨⟨Z452,(R Z4020 u90 90),Z452,Z452⟩,(R u96 Z1226 96),Z2259,Z3325⟩,⟨⟨Z668,Z4133,Z668,Z668⟩,Z1509,Z2437,Z3635⟩,⟨(R u113 (R u65 Z853 65) 113),Z1839,Z2690,Z3824⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3955,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1102,(R (R Z2167 u105 105) u122 122),(R u57 Z3013 57)⟩,⟨⟨Z512,Z4041,Z512,Z512⟩,(R u28 Z1299 28),(R u101 Z2304 101),Z3424⟩,⟨⟨Z704,Z4160,Z704,Z704⟩,Z1553,Z2483,Z3670⟩,⟨Z891,(R u37 (R Z1888 u5 5) 37),(R u50 Z2754 50),Z3862⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3977,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1146 7),(R (R Z2222 u105 105) u123 123),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u28 Z560 28),Z4062,(R u28 Z560 28),(R u28 Z560 28)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2348,Z3501⟩,⟨(R u71 Z748 71),(R u128 (R u96 Z1642 96) 128),(R Z2616 u49 49),Z3718⟩,⟨Z958,(R u101 Z1936 101),Z2795,Z3884⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3997,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1201,Z2238,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z599,Z4110,Z599,Z599⟩,Z1450,Z2380,Z3568⟩,⟨(R u96 Z796 96),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2656,Z3775⟩,⟨Z1012,Z2022,(R Z2853 u127 127),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3940,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1064,Z2126,(R u57 Z2922 57)⟩,⟨⟨Z457,(R Z4025 u90 90),Z457,Z457⟩,(R u57 Z1239 57),Z2265,Z3333⟩,⟨⟨Z680,Z4138,Z680,Z680⟩,Z1519,Z2446,Z3649⟩,⟨(R u50 Z868 50),Z1843,(R Z2694 u114 114),Z3828⟩⟩,⟨⟨⟨Z267,Z3960,Z267,Z267⟩,Z1121,Z2172,(R u28 Z3061 28)⟩,⟨⟨Z525,Z4046,Z525,Z525⟩,(R Z1313 u58 58),Z2330,Z3439⟩,⟨(R u7 Z714 7),(R u63 Z1571 63),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3694⟩,⟨Z924,(R u101 Z1895 101),(R u50 Z2764 50),Z3868⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3982,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),Z2226,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z574,Z4085,Z574,Z574⟩,(R u28 Z1398 28),Z2361,Z3519⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),(R u113 Z2623 113),Z3724⟩,⟨Z970,(R u101 Z1940 101),(R Z2802 u114 114),Z3896⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4005,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1208 u32 32),Z2242,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨Z612,Z4117,Z612,Z612⟩,Z1473,(R u63 Z2385 63),Z3583⟩,⟨(R u96 Z801 96),Z1787,(R u50 Z2660 50),Z3782⟩,⟨(R Z1020 u92 92),Z2029,Z2863,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3925,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1032,Z2056,(R Z2880 u64 64)⟩,⟨⟨(R u1 Z405 1),Z4010,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u96 Z1217 96),Z2252,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z635,Z4124,Z635,Z635⟩,(R Z1497 u125 125),(R u63 Z2401 63),Z3604⟩,⟨(R u1 Z814 1),(R Z1814 u97 97),Z2666,Z3789⟩⟩,⟨⟨⟨Z160,Z3946,Z160,Z160⟩,(R Z1075 u69 69),(R Z2143 u58 58),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R Z4031 u90 90),(R (R (R Z487 u66 66) u73 73) u90 90),(R (R (R Z487 u66 66) u73 73) u90 90)⟩,(R u57 Z1251 57),Z2270,Z3382⟩,⟨⟨Z696,Z4145,Z696,Z696⟩,(R u96 Z1530 96),(R Z2459 u64 64),Z3656⟩,⟨Z878,Z1864,(R u37 Z2716 37),Z3837⟩⟩,⟨⟨⟨Z293,Z3968,Z293,Z293⟩,Z1127,Z2195,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z541 u73 73),Z4054,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u28 Z1349 28),Z2340,Z3458⟩,⟨(R u7 Z723 7),(R u96 Z1582 96),(R u50 (R Z2564 u49 49) 50),Z3706⟩,⟨Z944,(R u37 Z1907 37),Z2769,Z3877⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3989,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1177,Z2231,(R u128 Z3199 128)⟩,⟨⟨Z585,Z4097,Z585,Z585⟩,(R u28 Z1409 28),Z2370,Z3534⟩,⟨Z776,(R u50 Z1724 50),(R u50 Z2649 50),Z3756⟩,⟨(R u28 Z981 28),(R u37 (R u7 Z1973 7) 37),(R u63 Z2808 63),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3931,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1050,(R u57 Z2067 57),(R Z2885 u64 64)⟩,⟨⟨Z446,Z4015,Z446,Z446⟩,(R u96 Z1222 96),Z2256,Z3321⟩,⟨⟨Z653,Z4128,Z653,Z653⟩,Z1505,(R Z2432 u127 127),Z3613⟩,⟨(R u65 Z843 65),Z1821,Z2681,Z3803⟩⟩,⟨⟨⟨Z186,Z3951,Z186,Z186⟩,Z1091,(R (R Z2164 u105 105) u122 122),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z500,Z4038,Z500,Z500⟩,(R u28 Z1290 28),(R u37 Z2287 37),Z3388⟩,⟨⟨Z701,Z4151,Z701,Z701⟩,(R u96 Z1541 96),(R u128 Z2473 128),Z3665⟩,⟨(R u50 Z883 50),Z1868,(R u113 (R u101 Z2738 101) 113),Z3859⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3973,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1137 7),(R (R Z2219 u105 105) u123 123),(R u57 Z3112 57)⟩,⟨⟨(R u28 Z549 28),Z4058,(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R Z1388 u89 89) u92 92),Z2344,Z3495⟩,⟨(R u71 Z742 71),(R Z1605 u127 127),Z2594,Z3712⟩,⟨Z950,(R u101 Z1932 101),Z2783,Z3881⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3994,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1194,Z2235,(R u63 Z3231 63)⟩,⟨⟨(R Z596 u92 92),Z4106,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R u28 Z1419 28) u32 32),Z2376,Z3563⟩,⟨Z791,(R u50 Z1732 50),Z2653,Z3760⟩,⟨Z999,(R u101 (R u71 Z1999 71) 101),(R u63 Z2817 63),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3935,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1056,(R u57 Z2080 57),Z2908⟩,⟨⟨Z453,(R Z4022 u90 90),Z453,Z453⟩,Z1227,Z2262,Z3327⟩,⟨⟨Z675,Z4135,Z675,Z675⟩,Z1510,Z2439,Z3641⟩,⟨(R u113 (R u65 Z856 65) 113),Z1840,Z2691,Z3825⟩⟩,⟨⟨⟨Z247,Z3956,Z247,Z247⟩,Z1108,(R (R Z2168 u105 105) u122 122),(R u57 Z3014 57)⟩,⟨⟨Z514,Z4042,Z514,Z514⟩,(R u28 Z1300 28),(R u101 Z2311 101),Z3425⟩,⟨⟨Z705,Z4162,Z705,Z705⟩,(R u63 Z1566 63),(R u121 (R u113 Z2525 113) 121),Z3689⟩,⟨(R (R (R Z915 u66 66) u90 90) u114 114),(R u101 Z1889 101),Z2757,Z3863⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3978,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),Z2223,(R u57 Z3124 57)⟩,⟨⟨(R u28 Z563 28),Z4063,(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R Z1392 u92 92) u123 123),Z2349,Z3505⟩,⟨(R u71 Z749 71),(R u128 (R u96 Z1648 96) 128),(R Z2618 u49 49),Z3719⟩,⟨Z961,(R u101 Z1937 101),Z2799,Z3885⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z3999 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1203 u32 32),Z2239,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z602,Z4111,Z602,Z602⟩,Z1469,Z2381,Z3569⟩,⟨Z797,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2657,Z3776⟩,⟨(R Z1017 u92 92),Z2025,(R Z2856 u127 127),Z3916⟩⟩⟩,⟨⟨⟨⟨Z141,Z3941,Z141,Z141⟩,Z1067,(R Z2138 u58 58),(R u57 Z2924 57)⟩,⟨⟨Z458,(R Z4026 u90 90),Z458,Z458⟩,(R u57 Z1242 57),Z2266,Z3337⟩,⟨⟨Z682,Z4140,Z682,Z682⟩,Z1520,Z2450,Z3651⟩,⟨(R u50 Z871 50),Z1844,(R Z2696 u114 114),Z3829⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3961,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1123,Z2175,(R u28 Z3062 28)⟩,⟨⟨Z526,Z4047,Z526,Z526⟩,Z1341,Z2332,Z3443⟩,⟨(R u7 Z716 7),(R u63 Z1572 63),(R u50 Z2557 50),Z3696⟩,⟨Z926,(R u101 Z1896 101),(R u50 Z2765 50),Z3873⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3983,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1169 71),Z2227,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z576,Z4087,Z576,Z576⟩,(R u28 Z1402 28),Z2362,Z3521⟩,⟨Z762,(R u37 (R u1 Z1672 1) 37),Z2630,Z3727⟩,⟨Z971,(R u101 Z1941 101),(R Z2804 u114 114),Z3898⟩⟩,⟨⟨⟨Z386,Z4006,Z386,Z386⟩,Z1209,Z2243,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R Z620 u5 5),Z4118,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1487,(R u63 Z2388 63),Z3589⟩,⟨Z802,Z1788,(R u50 Z2661 50),Z3783⟩,⟨(R Z1021 u92 92),Z2031,Z2865,Z3921⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296212 ok2296212)
