import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1695828) (lf 286739) (lf 286739)) (lf 32438747504683) (lf 1827023) (lf 9445872513900345000124)) (node (lf 14027071633) (lf 3691421747) (lf 1135030266232406172) (lf 3326247)) (node (lf 10404369013426501148690) (lf 68723570860077) (lf 9076843046387410583718) (lf 3473785)) (node (lf 123705863938193) (lf 9371810785588751483038) (lf 1153052362330144976) (lf 105564659515436))) (node (node (lf 4630814725) (lf 59926672416805) (lf 5704818709) (lf 9445881521099733975230)) (node (lf 29139004497941) (lf 12550824099) (lf 123710025212113) (lf 3522871)) (node (lf 121506572230805) (lf 103916399665325) (lf 7449960491) (lf 10201653272)) (node (lf 8338730055520019054755) (lf 565315) (lf 2056439) (lf 117659824472116))) (node (node (lf 1368199) (lf 7449600047) (lf 696393) (lf 3285391)) (node (lf 1237015) (lf 1396149973036711958) (lf 15504023779) (lf 3244363)) (node (lf 6375612447) (lf 7084401006900703232156) (lf 130307900350637) (lf 15033491552)) (node (lf 11611185285) (lf 963883583311200390) (lf 17114783927) (lf 123157785346106))) (node (node (lf 385055) (lf 106114751783085) (lf 68725718605909) (lf 3178773)) (node (lf 2214797335) (lf 138001260044443) (lf 9003074085041039229124) (lf 3178861)) (node (lf 35736342732825) (lf 106115691405487) (lf 17114718443) (lf 123155503644696)) (node (lf 15503581351) (lf 7315497029) (lf 16980598971) (lf 14362894422)))) (node (node (node (node (lf 1335429) (lf 16913129596) (lf 1335429) (lf 1335429)) (lf 102816082665643) (lf 15101206673) (lf 2089087)) (node (lf 1812111379) (lf 3959873587) (lf 140202833862875) (lf 3244337)) (node (lf 102815008776339) (lf 68723839311925) (lf 7047274597) (lf 3375485)) (node (lf 123708011454617) (lf 35738356162593) (lf 1153052362061512880) (lf 13892943916))) (node (node (lf 13221568645) (lf 6936768500368374268044) (lf 1108007568553951430) (lf 17249067261)) (node (lf 46732801187861) (lf 1387141674136125476) (lf 123709890896033) (lf 3522875)) (node (lf 121506572181645) (lf 139100906021037) (lf 1941613) (lf 12080021511)) (node (lf 55528894275619) (lf 1630403) (lf 2056419) (lf 105565330604086))) (node (node (lf 10268778629) (lf 16040468655) (lf 598041) (lf 3416479)) (node (lf 84023517438318590189256710) (lf 855784546461073558) (lf 15504007331) (lf 3424597)) (node (lf 10805829783) (lf 35738356244535) (lf 15906676909) (lf 85772107743256)) (node (lf 15369281669) (lf 12175328519692063703106) (lf 3080296) (lf 13087801408))) (node (node (lf 1433745) (lf 12953460911) (lf 68725718556701) (lf 3162395)) (node (lf 88520954912905) (lf 9224227824150619963546) (lf 9003074083391570215076) (lf 3309935)) (node (lf 53330676293649) (lf 106115691372703) (lf 17114718383) (lf 98966515908636)) (node (lf 11879637157) (lf 15906513101) (lf 16846250171) (lf 16912449603)))) (node (node (node (node (lf 1335443) (lf 15435874388) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 14698602707) (lf 1720444884832075838)) (node (lf 10134659219) (lf 3959840787) (lf 140202833862815) (lf 3375413)) (node (lf 981886983952621714) (lf 33538661785629) (lf 15638257893) (lf 3473789)) (node (lf 2885984291) (lf 106115691421873) (lf 811059) (lf 139649520484396))) (node (node (lf 13221666949) (lf 8707709974640019669132) (lf 1108007568553853078) (lf 17249050849)) (node (lf 99516071190675) (lf 846776247694688404) (lf 9445746397716005126304) (lf 3440961)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 68726792429613) (lf 12483354682)) (node (lf 55528894275589) (lf 55531042054213) (lf 1859763) (lf 123157516910646))) (node (node (lf 24740957921293) (lf 12819226791) (lf 6376087579) (lf 3547567)) (node (lf 118208171548823) (lf 1107989974220062870) (lf 59930430972003) (lf 3277151)) (node (lf 12819095707) (lf 35738356211759) (lf 139104127590573) (lf 102264782405656)) (node (lf 1368103) (lf 1794255) (lf 8389615707) (lf 117660629778496))) (node (node (lf 1187857) (lf 106114751766673) (lf 123709890977949) (lf 3522845)) (node (lf 84122707067016) (lf 35738222026805) (lf 61029808365607) (lf 3391859)) (node (lf 123705863954589) (lf 105015911309487) (lf 9372022478413690945710) (lf 13087506460)) (node (lf 15637717129) (lf 13758931085) (lf 1711436586065690684) (lf 688200)))) (node (node (node (node (lf 1089541) (lf 126458199326806) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 5704933445) (lf 140204310388927)) (node (lf 7748434236364146507923) (lf 12148170899) (lf 9371950412022486253726) (lf 3522869)) (node (lf 51129505521685) (lf 106115557187765) (lf 1925227) (lf 3408255)) (node (lf 12013838499) (lf 1153027620231151776) (lf 2056437) (lf 12080185396))) (node (node (lf 319495) (lf 7449485359) (lf 794711) (lf 3195139)) (node (lf 99516071190661) (lf 9002857884217955877012) (lf 6913040483) (lf 3211591)) (node (lf 1302559) (lf 103915996946589) (lf 15906726117) (lf 1105992)) (node (lf 15369281699) (lf 97926090784102505085681668) (lf 16980549813) (lf 12482838586))) (node (node (lf 95118293049477) (lf 35737416622125) (lf 14832853147) (lf 3244303)) (node (lf 6715326495144419672198) (lf 94905178124558541550665754) (lf 13134568226422340206660) (lf 3391845)) (node (lf 14966841503) (lf 69823216705591) (lf 69826438324327) (lf 10201194520)) (node (lf 11745419427) (lf 1925339) (lf 8523833403) (lf 1597512))) (node (node (lf 10805715081) (lf 1581233) (lf 139103322218653) (lf 3178789)) (node (lf 32437673631771) (lf 33539064504365) (lf 128108608413863) (lf 3375481)) (node (lf 88521223381137) (lf 140200551866527) (lf 16040960177) (lf 138548935098396)) (node (lf 127554490237064) (lf 778319) (lf 141304224768189) (lf 15435874376))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15034081376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438613270563) (lf 1958095) (lf 9445872513899808129212)) (node (lf 14027202705) (lf 3959857203) (lf 1826911) (lf 3195179)) (node (lf 102815008792731) (lf 68723570860061) (lf 9076870068535266164902) (lf 3539321)) (node (lf 123708011454621) (lf 9371810785588483047582) (lf 1153052362330144944) (lf 13087637548))) (node (node (lf 78582687194285503361908741) (lf 97318390292621) (lf 12544200348022960848916) (lf 9445881521099197104318)) (node (lf 46732801155093) (lf 12550824083) (lf 141302345490653) (lf 3359035)) (node (lf 121506572230797) (lf 103916399665309) (lf 16040960235) (lf 10470088732)) (node (lf 1351717) (lf 680003) (lf 2023651) (lf 125356405981236))) (node (node (lf 1630343) (lf 11879702699) (lf 696345) (lf 3293443)) (node (lf 47832447000599) (lf 1396149973036613654) (lf 15772459235) (lf 3260747)) (node (lf 2080595991) (lf 9298023808194401632412) (lf 139104127639725) (lf 15301927012)) (node (lf 15369347237) (lf 1035941177349128326) (lf 16577781975) (lf 125356808634426))) (node (node (lf 9961593105864873607174) (lf 11879702701) (lf 68725718605853) (lf 3162391)) (node (lf 88520954929301) (lf 7010609527555859234970) (lf 9003074085041039229092) (lf 3342701)) (node (lf 35736342732817) (lf 106115691405471) (lf 16040943791) (lf 125354526933016)) (node (lf 15503646887) (lf 7315628109) (lf 17114816747) (lf 15301640259)))) (node (node (node (node (lf 1597573) (lf 14362001492) (lf 1597573) (lf 1597573)) (lf 129204361732267) (lf 1728595) (lf 69827243663455)) (node (lf 3422724115) (lf 3691405347) (lf 123710025195679) (lf 3260721)) (node (lf 120409073868947) (lf 35738221912093) (lf 57731273498697) (lf 3391869)) (node (lf 123708011454609) (lf 1441187619047702576) (lf 1153051262549885104) (lf 11543412780))) (node (node (lf 10000375941) (lf 8707709976289488486564) (lf 999917328870719638) (lf 17249067233)) (node (lf 46732801122309) (lf 1387141674136125460) (lf 141302345375905) (lf 3350935)) (node (lf 121508719730837) (lf 139100906021021) (lf 68726792478821) (lf 12080701492)) (node (lf 29140078338053) (lf 1728707) (lf 2056403) (lf 13087719478))) (node (node (lf 10268844169) (lf 11745452199) (lf 1794139) (lf 3449251)) (node (lf 100615582834835) (lf 1107989974220161190) (lf 15772442787) (lf 3178845)) (node (lf 12819112095) (lf 35738356244527) (lf 16980484301) (lf 94568200896536)) (node (lf 99517413499013) (lf 1695949) (lf 2056315) (lf 12885491776))) (node (node (lf 1302663) (lf 12953460909) (lf 68725718491165) (lf 3195163)) (node (lf 720660063086346376) (lf 9224218816401005428890) (lf 9003074085041038983332) (lf 3342703)) (node (lf 87046200935750735069642768) (lf 140200686117047) (lf 140203773485287) (lf 100066027552796)) (node (lf 11208532105) (lf 14027432077) (lf 16846119099) (lf 16913031292)))) (node (node (node (node (lf 1597587) (lf 16912449620) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 14430134419) (lf 1720444884831944766)) (node (lf 10403094675) (lf 12282405043) (lf 140202699612375) (lf 3391797)) (node (lf 1286173) (lf 68723570810925) (lf 15638257893) (lf 3539325)) (node (lf 2886000675) (lf 106115691421857) (lf 679987) (lf 102266661453876))) (node (node (lf 13221798021) (lf 8707709976289488437388) (lf 9076798001593970114710) (lf 17249050817)) (node (lf 99516339626131) (lf 1098981675319574692) (lf 1153045214564843680) (lf 3522881)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 59930162339885) (lf 12885426183)) (node (lf 10773348923200854310916) (lf 55530236715013) (lf 1728691) (lf 138550679928886))) (node (node (lf 24740957888517) (lf 16040452263) (lf 14967087323) (lf 3383707)) (node (lf 118209782161559) (lf 1531963) (lf 57731139264549) (lf 3293535)) (node (lf 14966579355) (lf 69823350956087) (lf 139104127393965) (lf 105563317338136)) (node (lf 56628540137507) (lf 1925327) (lf 8389615675) (lf 123158187999296))) (node (node (lf 3288604689) (lf 12953460909) (lf 139103053766813) (lf 3178785)) (node (lf 87971199107208) (lf 35738222026797) (lf 13208364209916567371846) (lf 3424627)) (node (lf 106113677910169) (lf 105015911309471) (lf 16040960233) (lf 10469572636)) (node (lf 96768164659336) (lf 15906611405) (lf 1711436586065559612) (lf 14362001480)))) (node (node (node (node (lf 4630618117) (lf 138552827412566) (lf 4630618117) (lf 4630618117)) (lf 26941055131685) (lf 5704933397) (lf 140203773386943)) (node (lf 1220629) (lf 12550856883) (lf 1843297) (lf 3359031)) (node (lf 85835946946058649289785356) (lf 106115557187757) (lf 7449976939) (lf 3441023)) (node (lf 15235063971) (lf 9445602264933595480224) (lf 2007267) (lf 12080242740))) (node (node (lf 581639) (lf 3154468903) (lf 712777) (lf 3219847)) (node (lf 99516339626117) (lf 1098981675319459988) (lf 7181475939) (lf 3342663)) (node (lf 2214846491) (lf 139100905971885) (lf 16980484331) (lf 688135)) (node (lf 99517413499043) (lf 125358017388738) (lf 16443547829) (lf 13893058618))) (node (node (lf 112711552966797) (lf 35737416605713) (lf 14967070875) (lf 3260687)) (node (lf 7896026205551422750854) (lf 94905178124558541550600218) (lf 13134568226422340206628) (lf 3424613)) (node (lf 1318945) (lf 69823216705583) (lf 69826438291503) (lf 13892780056)) (node (lf 12282290339) (lf 1053962173398220994) (lf 17114833147) (lf 688195))) (node (node (lf 11879456905) (lf 1450129) (lf 139103053652125) (lf 3211559)) (node (lf 32437539397651) (lf 33539064504349) (lf 9076870068535266394310) (lf 3408249)) (node (lf 106113677893785) (lf 140200551833775) (lf 16040927409) (lf 98967589650476)) (node (lf 127555161342088) (lf 909391) (lf 139104127525053) (lf 16912449608))))) (node (node (node (node (node (lf 1106053) (lf 15302516836) (lf 1106053) (lf 1106053)) (lf 58827831877675) (lf 15101206733) (lf 9335178535360133824700)) (node (lf 7674638256168252833928) (lf 3557187619) (lf 105784551419033653416149022) (lf 3309867)) (node (lf 102814874558611) (lf 35738221977645) (lf 9076870067985174806694) (lf 3187075)) (node (lf 106113677861009) (lf 9371806279240076607646) (lf 1071986469257216176) (lf 11543314476))) (node (node (lf 10000343173) (lf 103915460059277) (lf 1761367) (lf 9445881518900173848766)) (node (lf 29139004465157) (lf 1482805) (lf 123710025212065) (lf 3391803)) (node (lf 88521223348365) (lf 139100906021045) (lf 15906726059) (lf 11543085063)) (node (lf 29140078338083) (lf 811075) (lf 2023635) (lf 138550545711156))) (node (node (lf 1122313) (lf 11879702695) (lf 794697) (lf 3326211)) (node (lf 47832446984211) (lf 105015642841255) (lf 15369789603) (lf 3342667)) (node (lf 6375596059) (lf 9298010295745849426076) (lf 16980484325) (lf 16912449543)) (node (lf 12148056197) (lf 745539) (lf 16577781943) (lf 138550948364346))) (node (node (lf 1187975) (lf 12953460911) (lf 68725987057749) (lf 3211543)) (node (lf 84122774184073) (lf 9224227824150620029098) (lf 8707908163813707907236) (lf 3211631)) (node (lf 53330676293661) (lf 140200686117051) (lf 17114718439) (lf 138548666662936)) (node (lf 127005875364007) (lf 14027432133) (lf 17114816731) (lf 15302418532)))) (node (node (node (node (lf 1204359) (lf 15033172052) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 5839167571) (lf 69826438225983)) (node (lf 5570207763) (lf 3691405331) (lf 140202833862871) (lf 3309873)) (node (lf 837756402579759250) (lf 68723839311917) (lf 7047274569) (lf 3416479)) (node (lf 7084274890716363292816) (lf 1441187619047702560) (lf 1007715) (lf 123156845821996))) (node (node (lf 13221601413) (lf 8707655931444491223180) (lf 1108007568553951382) (lf 17249067201)) (node (lf 83418980732527781374738436) (lf 1387137825643986964) (lf 1153045214564942032) (lf 3375425)) (node (lf 121508719730829) (lf 106115557138605) (lf 68726792478765) (lf 12214255623)) (node (lf 55528894341157) (lf 1859779) (lf 2056371) (lf 12214403126))) (node (node (lf 684626317392527492) (lf 12819226795) (lf 6376104027) (lf 3457285)) (node (lf 118207768879251) (lf 1107989974220161174) (lf 8634112179769926238370) (lf 3277149)) (node (lf 14966595743) (lf 35738356244511) (lf 16980484269) (lf 98966247473176)) (node (lf 125906229502117) (lf 1794253) (lf 8523849851) (lf 13893107776))) (node (node (lf 1433735) (lf 11879686289) (lf 105180088500219139439820828) (lf 3277083)) (node (lf 720660063086346376) (lf 9224227823600260169882) (lf 1892455) (lf 3482023)) (node (lf 88521357631641) (lf 140200686117039) (lf 140203773485231) (lf 102265050841116)) (node (lf 11879637129) (lf 14832738501) (lf 2072701) (lf 647240)))) (node (node (node (node (lf 1597603) (lf 17046683732) (lf 1597603) (lf 1597603)) (lf 1053944579064430763) (lf 14698569875) (lf 1720444884026638398)) (node (lf 14161191059) (lf 12550840499) (lf 140202699579551) (lf 3424565)) (node (lf 18143888236565) (lf 68723570810909) (lf 1908967) (lf 3359103)) (node (lf 11208532131) (lf 869299194305052832) (lf 1666398938913718322) (lf 105565196386356))) (node (node (lf 7231862348606289805445) (lf 3288719403) (lf 5839167561) (lf 17248821441)) (node (lf 86321931657349) (lf 1098981675319574676) (lf 1153045214430625952) (lf 3547567)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 68726792233005) (lf 12886007872)) (node (lf 11611185315) (lf 55531042086981) (lf 9224480056518695862450) (lf 105565599039546))) (node (node (lf 95118293082253) (lf 16040583343) (lf 14832853203) (lf 3162383)) (node (lf 118209782145171) (lf 94902964506261946789871642) (lf 59930430971941) (lf 3318163)) (node (lf 12819095703) (lf 69823350956079) (lf 9298226494919463764140) (lf 13087473688)) (node (lf 56628540203047) (lf 1794243) (lf 8523833451) (lf 138551351017536))) (node (node (lf 10805715085) (lf 11879686289) (lf 139103322218701) (lf 3277089)) (node (lf 87971199090824) (lf 35738222026781) (lf 13208364209916567371814) (lf 3539315)) (node (lf 123705863954585) (lf 140200551866551) (lf 17248936173) (lf 13892812828)) (node (lf 127555161342116) (lf 14832738445) (lf 14020088513050138345532) (lf 15033172040)))) (node (node (node (node (lf 2483200005) (lf 138553498501216) (lf 2483200005) (lf 2483200005)) (lf 59926672416811) (lf 51132995624981) (lf 9445881521099734106334)) (node (lf 29139004465171) (lf 12282388643) (lf 6510338141) (lf 3408183)) (node (lf 85837127663780156267462668) (lf 106115557187741) (lf 7315742763) (lf 3539327)) (node (lf 11476983971) (lf 1153027620231053472) (lf 2007251) (lf 13893009460))) (node (node (lf 1122439) (lf 7449468971) (lf 712729) (lf 3227907)) (node (lf 702645114753925252) (lf 1499191) (lf 7181492323) (lf 3162443)) (node (lf 2214846487) (lf 139100905971869) (lf 15906726061) (lf 1106004)) (node (lf 125906229436579) (lf 112163408068740) (lf 17114783975) (lf 12482936890))) (node (node (lf 918820095555379332) (lf 1369121227842879504) (lf 9224371956933029675162) (lf 3293455)) (node (lf 1253401) (lf 105016045559979) (lf 13134550210374361710628) (lf 3457381)) (node (lf 35736342749213) (lf 69823216705567) (lf 13503516619794991923246) (lf 10201235480)) (node (lf 15503515811) (lf 1679437) (lf 16980599019) (lf 1597524))) (node (node (lf 14026940553) (lf 12953460881) (lf 1135030266232520860) (lf 3227943)) (node (lf 50031738724379) (lf 68723570860085) (lf 9076870068535266394278) (lf 3424633)) (node (lf 123705863938201) (lf 140200551833759) (lf 15906709713) (lf 100067101294636)) (node (lf 127555161325704) (lf 1712335) (lf 9445872513900345131228) (lf 17046683720))))) (node (node (node (node (node (lf 1204357) (lf 16912449615) (lf 1204357) (lf 1204357)) (lf 10994736874783114616866) (lf 14027432081) (lf 9445872510601273245884)) (node (lf 1543675923) (lf 3557187603) (lf 123710025195735) (lf 3178801)) (node (lf 120409073885339) (lf 35738221977629) (lf 1908841) (lf 3219847)) (node (lf 123705863905425) (lf 1581121) (lf 1153052362329948336) (lf 11543371820))) (node (node (lf 11074084997) (lf 130303739076749) (lf 6376054807) (lf 9408965512754617893054)) (node (lf 46731190509573) (lf 33538661720085) (lf 123710025113761) (lf 3440955)) (node (lf 121506840682645) (lf 103916399599773) (lf 9224444023324234498218) (lf 11543830572)) (node (lf 55528357404707) (lf 1614019) (lf 2023603) (lf 102266795671606))) (node (node (lf 9731907717) (lf 12819243183) (lf 794649) (lf 3350935)) (node (lf 47832447049751) (lf 105015642742935) (lf 15772475619) (lf 3342675)) (node (lf 10805829787) (lf 1564735) (lf 15906676941) (lf 16912539772)) (node (lf 15369412773) (lf 876635) (lf 16577650871) (lf 139650460008506))) (node (node (lf 1302673) (lf 1450159) (lf 68725718556749) (lf 3227927)) (node (lf 88520954929289) (lf 9224227824150620029082) (lf 9003056068993060733092) (lf 3285391)) (node (lf 53330676293657) (lf 106115691372719) (lf 16040911023) (lf 94568469331996)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 17114816699) (lf 15435874371)))) (node (node (node (node (lf 1335431) (lf 15301640276) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 102157552558725185994768402) (lf 1720444884832075870)) (node (lf 1812127763) (lf 3959840803) (lf 123710025162911) (lf 3326257)) (node (lf 981871590655615122) (lf 68723839311901) (lf 7047258185) (lf 3441021)) (node (lf 2617548835) (lf 11806208975238779502624) (lf 1007667) (lf 138550008840236))) (node (node (lf 11074183301) (lf 8707709976289488486540) (lf 1108003719927611542) (lf 141304358772929)) (node (lf 86321931657363) (lf 1387141674136010772) (lf 1153045214564941984) (lf 3408193)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 68726792429645) (lf 12214919222)) (node (lf 55528357404677) (lf 55530505183301) (lf 1859795) (lf 12214501430))) (node (node (lf 1155085) (lf 16040452267) (lf 6241869851) (lf 3482023)) (node (lf 100615985504407) (lf 1107986125593821334) (lf 1876069) (lf 3211615)) (node (lf 10671579287) (lf 69823350956091) (lf 15906480301) (lf 100065759117336)) (node (lf 125906229436549) (lf 1925325) (lf 8389615723) (lf 12885590080))) (node (node (lf 927837191354318982) (lf 1450157) (lf 139103322218715) (lf 3326235)) (node (lf 87971199107220) (lf 1548349) (lf 61029942616103) (lf 3359091)) (node (lf 106113677910173) (lf 140200686117023) (lf 140203773452463) (lf 105563585773596)) (node (lf 15637733513) (lf 15906480325) (lf 1711436586065690716) (lf 1695816)))) (node (node (node (node (lf 873787397950718084) (lf 125358687682646) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064422562) (lf 6241820755) (lf 141304358985967)) (node (lf 10403111059) (lf 12148170915) (lf 8265145767599913156766) (lf 3473717)) (node (lf 51129505521691) (lf 68723570745373) (lf 1908965) (lf 3383707)) (node (lf 11476967587) (lf 1153027620231151792) (lf 2023669) (lf 13087703092))) (node (node (lf 188423) (lf 3288719399) (lf 712789) (lf 3162371)) (node (lf 99516339658901) (lf 1098977826827436180) (lf 1859683) (lf 3178821)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 13429720636300764741676) (lf 589831)) (node (lf 12148056227) (lf 55531042021381) (lf 16980549861) (lf 13087752250))) (node (node (lf 112711552868493) (lf 1450033) (lf 16846135515) (lf 3211535)) (node (lf 118209782210711) (lf 94905178124558541550665770) (lf 57731139018789) (lf 3342687)) (node (lf 14966579351) (lf 69823350956063) (lf 1957999) (lf 10201137176)) (node (lf 10847144907794593103878) (lf 1925315) (lf 8523833435) (lf 589891))) (node (node (lf 14026940557) (lf 12953460881) (lf 123709890863261) (lf 3293473)) (node (lf 1269787) (lf 68723839311931) (lf 13208337187768711561254) (lf 3252619)) (node (lf 123708011454623) (lf 140200551866543) (lf 16040960209) (lf 10469670940)) (node (lf 1044931881714614408) (lf 15906480269) (lf 1711436585126035516) (lf 15301640264)))) (node (node (node (node (lf 4630683653) (lf 138553901154406) (lf 4630683653) (lf 4630683653)) (lf 59926403964965) (lf 6241820693) (lf 9445881521099734106302)) (node (lf 46732801122323) (lf 12282388627) (lf 6510321697) (lf 3424567)) (node (lf 103914654638235) (lf 139101174472891) (lf 7449960547) (lf 10200743943)) (node (lf 15235113123) (lf 1153027620096835744) (lf 2007219) (lf 12080283700))) (node (node (lf 1237127) (lf 7449468967) (lf 794709) (lf 3252619)) (node (lf 810733704834072708) (lf 1396149973036711974) (lf 6913024035) (lf 3195211)) (node (lf 4228128799) (lf 139100905906333) (lf 139104127639781) (lf 14362402902)) (node (lf 12148121765) (lf 98530627489893313900199942) (lf 17114783959) (lf 117660227125306))) (node (node (lf 918828892453707908) (lf 11879702701) (lf 1810525) (lf 3326223)) (node (lf 18143619768341) (lf 105015911211163) (lf 13134568224772871192612) (lf 3359079)) (node (lf 53330676293663) (lf 106115691405495) (lf 16040943847) (lf 117657945423896)) (node (lf 12282355879) (lf 6241755205) (lf 16980599003) (lf 14362001475))) (node (node (lf 11879587985) (lf 1466419) (lf 1135028616763637916) (lf 3309863)) (node (lf 10404368998033204142098) (lf 33539064438813) (lf 8781695141208057757862) (lf 3449251)) (node (lf 106113677893777) (lf 7084410014100092207262) (lf 17248919729) (lf 102266124582956)) (node (lf 1400875) (lf 1695943) (lf 9445872513900345131196) (lf 688207))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe21ebc3d7002d 0x161a410c50903c6 0x60420484b10c36 0x11943b987f50c56) (w 0x9d42f9845f08d2 0xdf43e5806f0612 0x1ce43f7836b06f6 0x179420283da9047)) (q (w 0x187c2c388258bc6 0x98e31582630ad2 0x209e0c0817100dd 0x18ac25888250c41) (w 0x7c60f88232904b 0x124403784090969 0x1f641318827104a 0x170431587390fde))) (q (q (w 0x2140f8858a84c7 0x9d402a84090672 0x208c413806f0f32 0x1fbc131837b06fa) (w 0x11a43b9845f0e72 0x7c623287f50c56 0x1a1a131c1bf0465 0x18c12e86550e0a)) (q (w 0xe340ea80730d0f 0x1a6c35882bf0716 0x1be437e86530c96 0x209613785829047) (w 0x1bec414c70d0d25 0x1c2c38686fa9057 0x17c4417c5c9105b 0x20ce2e982f71063)))) (q (q (q (w 0x191600186470c89 0xb041e480c50d8a 0x163c2e785d107be 0x17c42fb81af034e) (w 0x1b6438584db09b2 0x1bec32986490d36 0x12e428485c90df2 0x17c2062c30d0a62)) (q (w 0x10dc3f848358ba6 0x1a5241cc7f3106f 0x16fc41c483b8c96 0x79a41fc61d107b) (w 0x21060fd81fd032a 0x17fa421c3d908fd 0x1bdc36048458662 0x211e00183c90c7a))) (q (q (w 0x2126237847507b5 0x21243fa843f0fe1 0x15842a285fd1097 0x1fdc3ec87ef107e) (w 0x20fc2b287f90a12 0x1ace32886b2909b 0x212a427c2810555 0x1b72425c7ef0fb2)) (q (w 0x214e34b88518dda 0x18f6001863f0c79 0xa043dc83750f59 0x1c1c32b463f8506) (w 0x215600180630c72 0x133242bc0d30fe5 0x1f42c5419b8336 0x71c28b827b03fa))))) (q (q (q (q (w 0x212e2b0884a899b 0x1ab442cc7170d35 0x1c5c36f485b857e 0x1f2c1b287b890bb) (w 0x7440d181f490bf 0x1b7c36c84f509b6 0x1be437d86530c92 0x1fdc3fc85c90972)) (q (w 0x14a42b985790a8a 0x15942ab884b0bfa 0x1fca425c84d107e 0x1f641e184370852) (w 0x1fc42ce87390fde 0x212c2cb883f0aca 0x1dcc02a822c9097 0x213629482570f0a))) (q (q (w 0x14c43c281f10fe1 0x1c2c2f885f30a52 0x174c2e486fb0c92 0x1f2c1ba87b905ee) (w 0x102425841f186d6 0x56c0b387f510c3 0x71c15b4167871a 0x1fd40b28773016e)) (q (w 0x16ec1c6815b10c2 0x17cc22f81670eae 0x1924325870b0d62 0xa4c2e486fb0dfa) (w 0x68c4264165868e 0xe2c08b81ff0436 0xaa42f885f3071a 0x1c2c35882d905ae)))) (q (q (q (w 0x192432586a30d26 0x1be437d86fd0ca6 0x5943cc82830b92 0x1bc1a381f10fee) (w 0x174c3f7873906fa 0x1f2c1ba87b905ee 0x209c430416586d6 0x119423487f50ee6)) (q (w 0x59e22f87390fde 0x1abc0f8c70d0e15 0x65c10b4465871a 0xaaa0cbc233045e) (w 0x20ec38748278506 0x218629884da909b 0x15a42e081650c41 0x59642587fb107e))) (q (q (w 0x218e2a481cd09c5 0x9e4037804b1081 0x8741c5484186de 0x1c2c35882d70be2) (w 0x194c324864b0d46 0x1be437d86fd1046 0x1f2c1bf81390b92 0x1eb414087ed0e6e)) (q (w 0xd1c17e85d305a6 0x194c37c85c88273 0x28c3f848658d36 0x1bec32486930556) (w 0xa0442087570b92 0x4e43f787390f5a 0x15943fc85690c42 0x1fec17e8165107e)))))) (q (q (q (q (q (w 0x9e40fa40a39096 0x5dc0c5806e9083 0x28e41e80a290cf 0x1d5a434c19d03cd) (w 0x68c06f81f70096 0xaac1c681d104f6 0x1ac415f82c10552 0x1924325869b0d26)) (q (w 0x1be437d86fd0ca6 0x1bc3e583090b92 0x1fbc1a3837906ca 0x188206fc2810e72) (w 0x1ee406f883d907a 0x1fec41f85690146 0x1e640b287ad1096 0x37e0d682a88147))) (q (q (w 0x31c1df486b8626 0x1ae425c806309e6 0x145c31d87f70cae 0x7540e980030c72) (w 0x1cdc16082bf010e 0x1a6c36f87ed0fae 0x172437c80c78ca6 0xdbc00e806f00e2)) (q (w 0x1fbc17e81390556 0xd1c3d682810e72 0x1be400e80c68273 0x1c418485c90556) (w 0xde41b2806f0f96 0x1ce43f781390f72 0x31e1a387ad0502 0x4e617e830910bd)))) (q (q (q (w 0x1eb414080c70551 0x1bec2e440c78272 0x31c09cc6930c92 0x155c3cc80a3107a) (w 0x15943fc81650ad2 0x28e42587fb107e 0x1ac41c6813d1045 0x1a6c16086fd0c96)) (q (w 0x1ba063c6f90ca6 0x1ee43b9837900aa 0xbbc17b830f0466 0x1cdc3c281bf018e) (w 0xd1c39c87ef0fda 0x18c323865e8d27 0x4f403986bb0c8f 0x3141c6838b077e))) (q (q (w 0x1cdc1608693061a 0x1a6c1a387ed0fae 0x192c35886f90ca6 0x59c3f840c58dfa) (w 0x15411941678be6 0xc3c3c28773037e 0x1bc0b382ef061a 0x163c14487b906f2)) (q (w 0x13cc27a81d5018a 0x15cc28b87f70972 0x1b7c39c87ef0af6 0x194c37d86490e16) (w 0x1fe42b485c90df2 0x17ba062c5570aca 0xb7c294813308be 0x7dc114823300f2))))) (q (q (q (q (w 0x1e143b981bf00aa 0x59c177830d061e 0x7441bc806f04f6 0x164414484f50f72) (w 0x59e39c87ef0b1e 0x71c3fb84b910c1 0x95c0fa83bf8346 0x1fb439b838b018e)) (q (w 0x1ac437d86490db2 0xafc0e886fd0c96 0x31e37c86530d36 0x83409780b3002d) (w 0x1e4023822905be 0x9bc03781f700aa 0x1e143b98379037e 0xbdc186830f0f72))) (q (q (w 0xafc0e880c705de 0x1fbc3ec80c502ce 0x1a6c1a385570e72 0x1c2c37c86530dbe) (w 0x1fe42e486fb0c92 0x1dca062c5690aca 0xbbc181839f02fe 0x6fc1df8784818f)) (q (w 0x5a0b3c7f903e6 0x16bc2d984130342 0x1fcc3c28433077e 0x1d5c1cf80c3065a) (w 0x640b3804b00f2 0x195c31d86390006 0x7fc047814300c6 0x74c06382d705b2)))) (q (q (q (w 0xafc06081d103aa 0x9f42e982890582 0xd9403787b900e2 0x1b6406287cb06de) (w 0x194c324869b0d46 0x18642e486f90df6 0x1fb43eb8737068e 0x1fbc3ec83c30ad2)) (q (w 0x662b287f90e72 0x3163ab843d0fe5 0x5943d680191079 0x28c42587fb107e) (w 0x28e37785948033 0xef2063c18700dd 0x11a42f9416587de 0x139c0b284e282cf))) (q (q (w 0x2e40588017098a 0x5962dd87390fb2 0xef20e9c4291071 0xfbc2bc81fd0092) (w 0x14243fb84e709c6 0x159400c85070ff2 0x74a0eac83f0fb2 0xf0c0ea85a30b5e)) (q (w 0x159439c87ef0fb2 0x10dc3f941d5907e 0x165c2ce81d283ff 0x16fc066843083a7) (w 0x7240dc80171072 0x1f641e181d303aa 0x14243fb87390fde 0x6441f85650ff2))))))) (q (q (q (q (q (q (w 0x74e38b87088033 0x7562ca85f30dde 0xf6a1dfc6510d31 0x162a279c47708e2) (w 0x152413a823300ee 0x15ee37f869e80ef 0xa7c00b46198e36 0x130428984fc8c77)) (q (w 0x192e37f86fc8c93 0x1c52329c6ff0e35 0x1944350465f8e2e 0x1a8642d838a8d27) (w 0xf2432b87070d7d 0xd6430946b980c6 0x1b7e0a9810e8d77 0x198a38dc5b109cd))) (q (q (w 0x16e440946638e0a 0x20e628b87f69047 0x5a41ec2790b05 0x1b6a41fc7b70e62) (w 0x200403746db8dfe 0x142426e484b8e7a 0x71c3fb485b8972 0x1f7400b485f8f32)) (q (w 0x218628485c88fbb 0x1e02436c8290d5d 0xad2437c26f04f2 0x17fa438c2990162) (w 0xa5c15948738a9a 0x21de0db82b290eb 0x1ba36cc70d0db1 0x1944338487984ca)))) (q (q (q (w 0x9940ef81fa8ca3 0x21ee1b382c88ce3 0x91c43ec14b00dd 0x22062d382d090ff) (w 0x21ee0ef887b06ce 0xafa1b1c36300dd 0x170430f48838502 0xa04156488586d6)) (q (w 0xa0409c82ac910f 0x76c14e82ce855b 0x1c4637687109113 0x17ca445c4370ebd) (w 0x14c42f8488d8ba6 0x193c380488f8b9a 0x187a327c6dd0b92 0x176c2fe47018aca))) (q (q (w 0x224e19d82b29123 0xfb42fe48958b72 0xdf4166489787de 0x9bc0fe48998b82) (w 0x1514271489b837e 0x16e40dd8892913b 0x227e2a884e29127 0x1382450c1bb0571)) (q (w 0x93403748a38982 0xa8c1508016914b 0x9bc0e181fc914f 0xc14184878e9153) (w 0x22b60ef806e9157 0x6560fd819503f9 0x22be1b6836f00dd 0x22c618282f10efd))))) (q (q (q (q (w 0x1774459c5df07b5 0x22de1ba82cc916b 0x1ba45cc32b0c01 0x52c452425f84be) (w 0xd8a452c2e705d6 0x834175436386c2 0x18ee14e863a9177 0x22f624685bf0c41)) (q (w 0x22fe1bb837900dd 0xb92460c2f30f89 0xc8417348c386e2 0x231e35f83c8918b) (w 0xb9a461c2091185 0x230c037810306e6 0x23262c785f29187 0x181a465c63110e5))) (q (q (w 0xb02301c6030b32 0x1bfc364460786b2 0x15a413385888d93 0x233e318880c919b) (w 0x184a429c8530551 0x176416b48d18b1e 0x146c28f84d891a7 0x14ec2a588b291ab)) (q (w 0x432459c6030c02 0x1bfc387410d82a2 0x23662e685f091af 0xaa246dc4b909b5) (w 0x1ba46ec28305e2 0x12ca46fc07f0492 0x9f443c48e18812 0x1c062ed870090f3)))) (q (q (q (w 0x238e2b281e309f9 0x1a8a472c26700dd 0xd4c1c541d383a6 0x16dc2a285fc91cf) (w 0x23ae068842c91d3 0x23b63b984410eed 0x2b431b87050cc1 0x9dc1ce40ad8006)) (q (w 0x11640874661830a 0xc4c15448ef8126 0x20ae41582a891e3 0x22cc2ff83ed1169) (w 0x136c2c685f09167 0x204421b8818916b 0xaea479c5c50b8e 0x7d2158c2b10b3e))) (q (q (w 0x34c16742bb8a26 0x3cc012863a91eb 0x23de06982cf01de 0xef2063c175018d) (w 0x138c27383ef0052 0x17f247cc1c903f2 0x16dc2d484c31092 0x53e0a781109093)) (q (w 0x23ee125819d042d 0x1b341e486410d85 0x39e07381f28c83 0x138a361c0d30599) (w 0x11043fe46cd8a26 0x53a47fc5db11fb 0x34c2174097812e 0x240625c84d8829f)))))) (q (q (q (q (q (w 0xf22481c1610719 0xbd448146c18d82 0x241e06a82ce920b 0xaca484c3470599) (w 0xf942c5490b838e 0x243e32b8062921b 0x23fe2ed88ff1029 0x1b72488c1390555)) (q (w 0x98403746dd8e22 0xec4480471184e2 0x209e17e88269203 0x242a489c28111e1) (w 0x12fc423490b8b76 0x1b7426d44bf897a 0x2d405780168dbb 0x223617e888c922b))) (q (q (w 0xb3c166825110f9 0xa0c17882aa90fb 0xa5419082b8922f 0x1b1636283c89233) (w 0x1e401280e90099 0x165c2a585fc81d3 0x159427d491b8b42 0x8dc15f491d8b7a)) (q (w 0x1c1431b8002923f 0x1540bc81368c6f 0x248e2e686129243 0x13f2492c2c703f5) (w 0x165c2cd81e10ace 0x24a60828130924f 0x8a2495c20d0341 0x138a496c1b5041a)))) (q (q (q (w 0x15c2497c5b70392 0x17ca498c4c10986 0x1ba34ac69511ae 0x9e41ce47318e62) (w 0x2476260891c91af 0x125a34ac6950555 0x34c067862108a6 0x170416582d10b5a)) (q (w 0xd1409580ea85a3 0xe741cc829b03da 0x1bc0678173059a 0x170433082d103be) (w 0xf3423e42d186d6 0x5ec46b447d8902 0x244a240c5ed08fa 0x1a4416b85f5043e))) (q (q (w 0x1bfc38b86a70e1e 0x304160869f0d36 0x12c1cf812b01d6 0x1f0403785d304ee) (w 0xd1c1b2836d06de 0xb443d882810902 0xc4c10c845f054a 0x5ec31688030e82)) (q (w 0x1f4c3b085ed08fa 0x166c272421f8886 0xff42c442d189d6 0x12c07a44818806) (w 0xdbc1b6806f092f 0x9e428b8481073a 0xf407544818c5a 0x4ac24084eb807e))))) (q (q (q (q (w 0x12063168279073e 0x187210fc43f043d 0xf3c42145f58b2e 0x1d0622087ca8d3f) (w 0xd14037812b09d5 0xe7c1b2836d06de 0x11043ab44eb873a 0x102425484eb0ec3)) (q (w 0x18ac2f682a507fa 0x219c25943fd84f2 0x200e2b4862b0fa7 0x188e31285a10c45) (w 0xe72312c62b1006 0x9e43158625094a 0x200e246888a8c4b 0x18963ad87210c49))) (q (q (w 0x200c312836d0fa5 0xff431587210eb6 0x12c04246258432 0x161c24085548eb7) (w 0x1d6c275840307a6 0xd941a28477025a 0x18940c4839d073e 0x18ac3a0827907fa)) (q (w 0x110c10c85ed054a 0x78c47b421f843e 0xdec1be806e87a7 0x120618e876a87fb) (w 0x13ae1b4836700dd 0x189622a84530851 0x1f4e1a385570c21 0x11f21e9c5c307a5)))) (q (q (q (w 0xd12401c17b0312 0x77c165484386be 0x4b4204875a9117 0xd9c1b4834500de) (w 0x4b613c818906be 0xb3416580cf1159 0x141c0e881f4915b 0x244c2e482bf0346)) (q (w 0x4b41a387ad0502 0x200c31a839f073a 0x1fbc3ab87390fea 0xa9413c8441087e) (w 0x1c5c34d82190bda 0x1c2c38686fb0e12 0x17cc38986b50d32 0x4b622f83130b9a))) (q (q (w 0x23f234dc02909cd 0x34c216412d825a 0x87c096874091ef 0x1304272412d8886) (w 0x229c175421f8386 0x188a453c0590246 0x62c43388af0ad2 0x14f42c34867894a)) (q (w 0x44c23f49338ac2 0x1edc279876c926b 0xc6c1b2839a8f6f 0x24de2a785868737) (w 0xb9a49cc055025d 0xb8a22bc45708b2 0x196a171c2e90b5a 0x245409742e98dce)))))))) (q (q (q (q (q (q (q (w 0x40c171820d0446 0xf4423f465b80de 0x17342f943cb8796 0x1edc3e3831507a3) (w 0x10c23dbc45f111a 0x209a215c42b0b4a 0x1ad434c88ed0152 0x1a522d2c88d0e26)) (q (w 0x22f234ac3150152 0xb4245ec62f06ca 0x192248ac5490386 0x1c14339493b8b86) (w 0x10fc3fa493d8caa 0x24f403147f58882 0x18b42b28582927b 0x8bc19388a6927f))) (q (q (w 0x14f4279820f0bd2 0x1fbc3ec84f30e72 0xd8c32d48a78882 0x1fbc453826104e2) (w 0xc6c22087d90e72 0x173445e87fc8cb7 0x196c3b986950b96 0xa042f6880308be)) (q (w 0x196e22084370fe6 0xa4097809701d9 0x150427283bd00b2 0x165425b84d30fee) (w 0x141c04d841b0346 0x1a642e488270552 0x1c3435a86ef0df6 0x11c419984f30e2e)))) (q (q (q (w 0x1c24385871308ee 0x174c17e888d0b4a 0x1fbc3ec865b0f72 0x1fd422f82810882) (w 0x25e2f687411006 0x25c20dc4410f59 0x12de2218756812f 0x25e04b84d38882)) (q (w 0x162a272c4410f71 0x11043c244f38a2e 0xb4204bc12d012e 0xfcc2c345418a92) (w 0x20b42f7465b87ce 0x1bbe2b0861e8d33 0x1c2e2f4820f05c9 0xc9c385482d8536))) (q (q (w 0x18d41cf48a78536 0x1cc245ec1830666 0x34c21547318f76 0x1d0413588bc9283) (w 0x15a42c348bd8fea 0x10dc42b80f29287 0x17b4401804b0882 0xf405f80ea90af)) (q (w 0x2516006803f000a 0x25141e5885709d5 0x215e15285ed1006 0xf4c06983c30861) (w 0x10dc3ec87f30b8e 0x128c15289450882 0x11f44018857073a 0x1f1a1e9c5ed0796))))) (q (q (q (q (w 0x169439844318b4a 0x128e1b4836706be 0x128c0c5863511c1 0x1c5421889230906) (w 0x117c3db87090e2e 0x17b41e5869f08fa 0x128e1af836b068e 0x188401f85ad0599)) (q (w 0x129421885c110ce 0x18d41cb839d0636 0x17b41e5847d08be 0x110c3a843cb8946) (w 0x213415744318b4a 0x1d2418a80a90be6 0xfd411981a30886 0xa6c22b847f07e6))) (q (q (w 0x128c2f6845f0636 0x10c41e585cd07a6 0x8ba1e5c3d308be 0x18821e9c3f307ea) (w 0x35c16644578b5a 0x9ac1e540d78b8e 0xf2e04b88bd0e82 0x1a0c07f8001040d)) (q (w 0x18c32b87070cd6 0x148411e814508a2 0x234c16c86111246 0x1c2438b86a30e2a) (w 0x173414182fd111a 0x13ac3c8877f00e2 0x1c941a3836b06be 0x128e3c487270f0e)))) (q (q (q (w 0x1240f6863b0591 0x99403780cf01d6 0x1e242f6880304ee 0xe6409587830e4e) (w 0x128c2f68803073a 0x1d2a251c45f0226 0x128e25184a58886 0x128c31a843f0f19)) (q (w 0xe74421839e8947 0x17b415284a51006 0x17b423e86350946 0xf2c3c0886f0946) (w 0x19d204bc12d012e 0x13f2096c68b0dce 0x1b921e5c42d0b5e 0xf242ae86bf0e0e))) (q (q (w 0x128e2f482e488fb 0x97a252c20d05c9 0x1c5c051425f84ea 0x1c1437085368147) (w 0x6821e4c3c90d7a 0x1fc43f463b898a 0x195e38b86a280ff 0xccc1cf86350fe9)) (q (w 0x19d635a86a88cd7 0x13d2335c66b0e81 0x194c30846838aae 0x11c0f946538dfa) (w 0x18e631c80028d17 0xe6a34fc35f0729 0xe6e3a088fd0c5a 0x18a34ac4690d29)))))) (q (q (q (q (q (w 0x1a543b942e985d2 0x1eb422085cd0502 0x1a7c335839b0882 0x12ba1cdc7410636) (w 0x13aa317c62f091a 0x34c16680f30096 0x9fc14087a70b8e 0x18bc3e385cd0d2a)) (q (w 0x10c43dd87c10f7e 0x10dc47684690b4a 0x18b41ce427f887e 0xe6c13f443186d6) (w 0x9fe3a080970cd6 0x3a2090c12111dd 0xea41e140e9807a 0xf0e20185708737))) (q (q (w 0x12621e0c3a90781 0xeb40cd44018802 0xeee1d383ba8337 0x21a20f3c04103cd) (w 0xfc06c44998496 0x36e01f80da81b3 0xef201ec03d0099 0xa5c449404d874e)) (q (w 0x15c620188de877b 0x249a201c4031261 0x16ec43145a58a2a 0x32601b80c88c5f) (w 0x12121dcc3a10771 0xfec2ae448587f2 0x103e1d1840e8abb 0x20820ebc03903ad)))) (q (q (q (w 0x145c454466b8a1e 0x181e14486068d3f 0x87a351c50911b5 0xeb4424421f8a26) (w 0x1ad61d388b28d53 0x11f225fc3a5097d 0xa6c461447d87f6 0x1afe00588f88d7b)) (q (w 0x8a001c6430005 0x196403140238c9a 0x193632a80628c87 0x103a031c65d00c5) (w 0x1bc42ca440f8d8e 0x196637985948cab 0x8a2cac6f50b29 0x1c3435240238dda))) (q (q (w 0x195638686548cbb 0x19a232cc6ff0cb1 0x1c1432646698e0a 0x18e638386388c9b) (w 0x199a352c707118d 0x1bdc33e46678dee 0x1b1e36a86d28cfb 0xa33bc6d50ced)) (q (w 0x1b5403140038daa 0x19be355866e80c7 0x1a3a340c6ab0d01 0xeb400b468f8d56) (w 0xe9e1d38016875b 0x5a1d5c3ab002d 0xf5400b43a98752 0x1aae3ec801687ab))))) (q (q (q (q (w 0x5a369c783002d 0x1dc400b46d58fca 0x1b9e3f080168dcb 0x5a376c797002d) (w 0x1eac00b46f18f92 0x1bd63aa80168de7 0xf6a00bc7eb002d 0x2c1ed40138026)) (q (w 0x5600a83da8017 0xf021cdc3ff0735 0x10424c43c187fe 0xea602183a887b7) (w 0x1b4a1ffc7390d55 0x1d0c36a44998e4e 0x1b4e39186e48d57 0x1f7236ac73f0dcd))) (q (q (w 0x1cac37646e58e7a 0x1bb639a86f08dcf 0x1bd2378c72f0de5 0x1d1c00b46f38e42) (w 0x1af619386bc802f 0x19e4360852f0365 0x1b920d9c6370c7a 0x83c00586798026)) (q (w 0xf5237ac801041a 0x168c28146f78216 0xa0416044ff89fe 0x1bf615082ea8a07) (w 0xd8c037810305c5 0x98618d826104e2 0x18f20f7c1ef0595 0xf5237fc285050e)))) (q (q (q (w 0xe6a382c2a30542 0x1c1e215842d0b86 0x1c3622384450ead 0x31421d84490ebd) (w 0x1eb4224874e818b 0x1c5e2f5845c8e2b 0x140c15588290d39 0x111c3a747218502)) (q (w 0xa8c3858012888f 0x83425180148e17 0x1c8e13583948947 0x1bc025826d03e5) (w 0xb3c16580cf06e2 0x6d40ed81a10b46 0x1b5a392c29b041a 0x113424280730c8e))) (q (q (w 0xe341c585f30282 0x197c35981f11246 0x173437c87030df6 0x16f42b584fa8e4f) (w 0xbd4185877e8ad7 0x138c1f7804c8e5f 0xbcc3b643ef89ce 0x2152397c72f0ece)) (q (w 0x5433c42018402 0x5400986d28cf3 0x54009883e8e63 0x180c2ee85df0aa6) (w 0x197c30847358c02 0x4c00a84988e7b 0x177c2a9800a8e7f 0x1d0e30086030bba))))))) (q (q (q (q (q (q (w 0xe0018685040d 0x30430342078a42 0xa6405982b48d0b 0xcfc3cf83bd0dca) (w 0x1eec3a18734877b 0x4c00586ec8e6b 0x2c37346ed802a 0x1aaa3a1c0150026)) (q (w 0x2c39f47558026 0x1dc63c4854b0e7f 0x1d0a3c1c54d0c05 0x21b41c647438f3a) (w 0x1cc600587308f0f 0x1e1e48b834f0f0d 0x2412376c7cd0dd9 0x2c33c478d869e))) (q (q (w 0x1e461b488788cf3 0x28a3c3c2f10f0d 0x183a1d1c3a3074a 0x184a3cbc3fb07f2) (w 0x121209fc13f0282 0xa4c15a46cf8d9e 0x2cc05d86f28f3b 0x1eae05d883e8de7)) (q (w 0x1b023dbc2930565 0x2c3aa47bb8dfe 0x1514402854b002a 0x19e640086788eab) (w 0x197c25784830c25 0x2c00980168f83 0x5a3e3c809002a 0x1e441cc47c980b2)))) (q (q (q (w 0x10442da4791873e 0x1906320846c8b6b 0x18423e6c4490fe1 0xbf43ca47d986b2) (w 0xa5c3d547dd85ee 0x1eae15982b10532 0x18723f0c27304fd 0x11f23f2c5610bc6)) (q (w 0x4ec16c47eb8472 0x174c18181669007 0x2ec05986e4900b 0xd34401838c9013) (w 0x208624189229007 0x1382421c4c10c5d 0x2cc15c48498b3a 0x19bc362484d8672))) (q (q (w 0xb5c16c851d01fe 0x9cc196839e8cdf 0x15b62b6861e90af 0x9d613a8407126d) (w 0x101e145828d0c71 0x362431c58f0c21 0xc8415940d98292 0xb02433c1bf052a)) (q (w 0x1c82434c28106a6 0x239243fc30706a6 0x674109488d84f6 0x21fe054887e8427) (w 0x224e151810505cd 0x84a252c2a10949 0xbdc3c942138496 0x145c44e424b8612))))) (q (q (q (q (w 0x22a60e382b0913b 0x22ce06084830e0d 0x20fa45ec4c10a01 0xe7a461c1c5036e) (w 0x1dfa463c17f04ee 0xcc02647358e6a 0x160412483c291b7 0x2dc15a42498b16)) (q (w 0x17542eb86b891bf 0x175e46d84e08bab 0xe5a44ac1bf1129 0xc341c548db8e22) (w 0x115e22b82cc91c3 0x8cc1148525042d 0xa401981f8842f 0x9401781f88a4b))) (q (q (w 0x23be29586c091cb 0x5fc0b784eb11b5 0x5240a6845691b7 0x115e2e885f2829b) (w 0x23e630886190585 0x23f614b8299107d 0x249e2e7852d0be1 0x187a498c2810551)) (q (w 0x15942de861d02b2 0x2476288891c926f 0xe641cb814d0ae1 0xe7a2b8c36b0b82) (w 0x71c3d5494782f6 0xc4c18b87930eda 0xfc402647ab85de 0x87c11983f1805a)))) (q (q (q (w 0x1e4a4a4c5490386 0x1eae18987ab0b76 0x13f20b7c16f00dd 0x5ba4a5c55f098e) (w 0x1444421416f82fe 0x25362db84e09087 0x18f24a7c5110982 0x164426e49518352)) (q (w 0x27415549538552 0x6a40d886ff0c72 0x1ee422087bc92ab 0x18a42de870092af) (w 0x78c2e282ca8e03 0x256e33e864292b3 0x3d407881491119 0x1b0a0a4c1e303f6))) (q (q (w 0x1adc1dc495d8b8e 0x11ac47743b98c6e 0x232431e85f108c6 0x274052858f050a) (w 0x18de18a82af0552 0x223a22bc46308ad 0x7440f946b78dba 0x173c29585f091df)) (q (w 0x1054049845c92bf 0x258617f82d8882b 0x6f62dd81bd10e9 0x16d62f285bf0b69) (w 0x21d612682510341 0x258e2f085eb0f8d 0x1cc2164c8810591 0xa5446247318eea)))))) (q (q (q (q (q (w 0x6e41d485008eeb 0x241a440c4c10392 0xc1c3ea48c5853e 0x2843ae4907862a) (w 0x1ec0fc49658152 0xa741d4407b83ea 0x13e627c839a92cf 0x25a6077802501e5)) (q (w 0x13a24b5c5e50c41 0x151435a85ff0b52 0x8d442a496d8b6e 0x5a41c482d70322) (w 0xe2619c82b082d3 0x25be1b685690c3d 0xb9a4b8c30d111d 0x25ce2f08295064a))) (q (q (w 0x7f243bc29710ed 0x156c30849758392 0x69431e455b86aa 0x25e60e081fc92ef) (w 0x25ee0fa802703f5 0xdee0ef837b0595 0x2ce14c80b3056d 0x25f601f8041059d)) (q (w 0x1d943a683090ea5 0xb3c0aa82ca8ea7 0xebc1d9884692ff 0xa438d82b6875f) (w 0x41409a471b804a 0x3542194981864e 0x77427e40d58826 0x13040f344338992)))) (q (q (q (w 0xc40fe84e7048a 0x96004802511ca 0xe5c1cc826502dd 0x9dc02381fc9307) (w 0x26162d98428808f 0xa6c0ef83710595 0x1ec01e81f8930f 0x13ac06b806e9313)) (q (w 0x1a401e867081af 0xf0602183c09317 0x9944c5802703e9 0x22f2132c67103be) (w 0x231c27546718a26 0x70434548bd9306 0xd7c14d82ca8d17 0x78c2e2867086bf))) (q (q (w 0x168c2cb84e2918f 0x12e428584da9307 0xecc0d884dc9317 0x12c06d80f28767) (w 0x83c17540db80ce 0x2e40e282b689bb 0x7f412281e6931b 0x165c2d183ee848b)) (q (w 0x26461268382931f 0x23f2021c0430735 0x17a44b1439b852a 0x13e602084f891fb) (w 0x15aa39fc7890e7d 0x2dc379456b898e 0x1e262a2894e8de7 0x231206ac5c701a9))))) (q (q (q (q (w 0x15343b848c58b8e 0x213614c884c8ee3 0x1b3244ec5b71139 0x171c0a746cd8982) (w 0xdee2e0837a829f 0x24024a7c62d12dd 0x9b4345450b8a16 0x5361be814c8d17)) (q (w 0x22023d5c3010f55 0x25f443e48818a26 0x128e15084a290fb 0x236a1dcc3a10771) (w 0xe841d748db8666 0x52628a8148875f 0x1c920a6c5c10299 0x9bc4a44725801e))) (q (q (w 0x16be2d788489203 0x149a38bc1070e2d 0x2126107853d0abe 0x25262a7853d0f8d) (w 0x258e17581591321 0xa8426481b51255 0x24f649e816a9257 0x2c4191817d1251)) (q (w 0xd61dd80348647 0xeee2f5810705cd 0x138a494c43f0f5d 0x17a437e496f8a72) (w 0x1ec40bd84468dfb 0x178c37744478306 0xe6413e88ae8ddf 0x24a43d84991873e)))) (q (q (q (w 0x184c120860e8f63 0x24a602c82328483 0x264e31685610c45 0x1ec24cac53b0c05) (w 0x1ec613c839f0c6a 0x223a4cbc1070265 0x1a8a4ccc83b0e1e 0x111c3d8499b90a2)) (q (w 0x16241f48582888f 0x1ec62d6894e87d3 0x22ea4cec36105c5 0xc9c08385eb0e0a) (w 0x22ee05286fe8e0b 0x20a40f888c90555 0x267e1ac82be9193 0x26862ff83f30c01))) (q (q (w 0x21d412a82270a4d 0x17a40a886bd0706 0xd8c45f84cb0dfa 0xa8402d8055002a) (w 0x3c0048705064e 0x97c4964227841a 0x268e08184cb801e 0x20ae2e482811055)) (q (w 0x128a495c1dd1255 0x1c14193805b044e 0x4ca113c00f0012 0x1c6430844a387e6) (w 0x214438788b4934b 0x1bf24d3c6971076 0x83411380151346 0xc9c00780090e0a))))))))) (q (q (q (q (q (q (q (q (w 0x89c4d182e28dfb 0x213a171c327041a 0x40c251470590da 0x1fc0da84cb0462) (w 0x83411382e3125a 0x89e37e8327001e 0x8c612f854f045d 0xb8e4bf898700dd)) (q (w 0x20c2251c1d10d41 0x21944cf44cb8a12 0x193c35146a18512 0x266c34b464f8a12) (w 0x136e42984da8dfb 0x2102429c3bf11b9 0xafa432c517038e 0x2002496c28106a6))) (q (q (w 0x1ae23f7c7ef0882 0xc2446c480184b6 0x266e144899e930f 0x8ca4cfc1bf0561) (w 0x24a24d1c1c10056 0x14c441849298382 0x26ae21280c49353 0x24662dd81cd1231)) (q (w 0x180a4d6c3250569 0xb3a4d7c4790656 0x71c44e49b18196 0x26d605c82b09367) (w 0x26de2dc80b70f39 0x17da45dc8bb055d 0x16409a49b988d6 0x63c42a49bb8176)))) (q (q (q (w 0x26f601e81f290ab 0x1b0a4dfc17b0e45 0xe2a361c5c70536 0xcf44db49c18692) (w 0x270e17989c0936f 0xb3a4e2c2f10719 0xd3c4e249c78536 0x27262088716938b)) (q (w 0x212626385e91091 0x1f603e808303f5 0x130444086bf1311 0xc243b749898a26) (w 0x1e02483c9070ef2 0x272e45587d50626 0x4bc09b84590221 0x1be3f7806e8223))) (q (q (w 0x1af21b1c7ef06c5 0x1fbc45244598fde 0x31e3f780c68d7b 0x1ad2354c7ef0d51) (w 0x1fbc43c46b58fde 0x21f63f7887c90f3 0x22b212fc7ef04bd 0x1fbc45748a58fde)) (q (w 0x22be3f788be915b 0x1fa1fec7ef07f9 0x1fbc275407f8fde 0x563f7801489d7) (w 0x1c92130c7ef04c1 0x1fbc38847258fde 0x1c2e3f7870a8e23 0x2a009c7ef0025))))) (q (q (q (q (w 0x1fbc3c8400b8fde 0x22363f7888c8f23 0x5220b7c7ef02dd 0x1fbc46d41498fde) (w 0x22f63f788bc917f 0x25b206bc7ef01ad 0x1fbc4c848db8fde 0x8c63f7823092db)) (q (w 0xb8a113c7ef044d 0x159427e42e38fde 0x1fec43987848fdf 0x27361a386209323) (w 0x18042a184730cf1 0x203423c8776939f 0xfc02082c893a3 0x15c62b8888493a7))) (q (q (w 0x187c24a856900dd 0xffa24ac3fd0c42 0x269c1544885802a 0x22de14d88b6934f) (w 0x2c00980150da9 0x259e14f896693ab 0x18024ebc1e30ce2 0x25ec4b349d98c52)) (q (w 0x14062d881e30a02 0x1dbe3da82fb0edd 0x276e3e782f10f79 0x204a41fc2f1107d) (w 0x1f124eec7cf0612 0x111c3b549df85e2 0xc1c178876c888f 0x277c3ea476f8ede)))) (q (q (q (w 0x1f7418487b493bf 0x14123eec2a513be 0x110c3e645058782 0x1fc01781f293bf) (w 0x2786024896901e2 0x3aa35fc5130d7d 0xb3c28088e500fe 0x140602481e30592)) (q (w 0x1ba0afc15f02d1 0xb2c16681e5019e 0x22920b4c97d07fa 0x160a472c97d07fa) (w 0x1412041c5810106 0xca42ff45058ade 0x4c00a86aa8adf 0x5e403746ab8016))) (q (q (w 0x1fdc4a8864293c7 0x279639b87d70fda 0x3d4068804b00dd 0x70c44f49e781de) (w 0x1454412489f8b6e 0x6140b9806e904b 0x1b7636e85f093d3 0xb224f5c0550221)) (q (w 0x259c16749ed83c6 0xb3e0f185010ce2 0x139a338c17901d9 0x2240af49ef8062) (w 0x78c35f89d682bf 0xaba35fc59f0b62 0x2d437249d7860e 0x2d400b49f1815e)))))) (q (q (q (q (q (w 0x21b446e49f3815e 0x90423e860e90db 0x183e2dc89ac8483 0x151402680330d99) (w 0x1f743d249ad8f12 0x20fc373424b8496 0x1e4c179877a907f 0xc343bd48b19162)) (q (w 0x1b92455c8ab0f4a 0xfb44d649f580b2 0x22ee45d82a8935b 0x27de0ae81630c85) (w 0x4ba4fcc0b50dcd 0x1da2088c11102a2 0x1dbc3c949fb8616 0x1e4e2a587428edf))) (q (q (w 0x34082893900dd 0x24e62a28604801b 0x8ca2b7c5e10add 0x19544d249fd84be) (w 0x13d225ec4bd0ab2 0x278a2acc58d0c16 0x182e075816d82da 0xe2a338c04b0ce1)) (q (w 0x1acc16c89c502be 0x176437c87030cae 0x741788283069e 0x12405a860a82bf) (w 0x269605c82b68c17 0x278e0db81c50dc9 0xe2c03982591279 0x97c0f949ff871a)))) (q (q (q (w 0x21b44e24a01836a 0x23f647e86bc90db 0x259e2d98967029d 0x21f2501c6590d4d) (w 0x34c07880ef00f2 0xc941594a058b8e 0xbd43b74a078b72 0x2826190878e8edf)) (q (w 0xefc48b815f11b9 0x2e41d4415f8e06 0xca43bd4a0b8162 0x163c2c684da941b) (w 0x120c1a3861289b7 0x274c4e38380941f 0xfc020806b00da 0x1063258860807f))) (q (q (w 0x3c21c0c7f51019 0xaba3fac0b10196 0xa1c056480d835a 0xec442d49c7850a) (w 0xd4c1a787a68763 0x28462a8856e90b7 0x284e009800b07fd 0x183a50ac14b0705)) (q (w 0x72c372460f852a 0xdc01c82c2942f 0x286623283d0806f 0x286250dc0a9109d) (w 0x169c4c24a19861e 0x287611f82be930b 0xe3250fc1cb0571 0xc1c05487058e0a))))) (q (q (q (q (w 0x8e443182be9443 0x13740094863846e 0x19e2511c2a3020a 0x3442154a258a76) (w 0x28a619f8782944f 0x3040e885570795 0x1c6428188830c22 0xbdc3bf43cb8d3a)) (q (w 0x22cc4914a2b8f1e 0x28b642c865f0582 0x2612459c8b30c25 0x26340fe81f309f2) (w 0xfe430a4a2f8092 0x16e446f43f987f6 0x1b944f189b487f7 0x1fc246fc87710e2))) (q (q (w 0x26d621f8445888a 0xe0a518c2810d29 0x1294175887502a2 0x16642cf859b041a) (w 0x190c4aa88ba841b 0x19142074383921e 0x12964cc886a881f 0x128a322c92f0099)) (q (w 0x1240fe81f904ae 0x2c415b44a3838a 0x26d41c048758532 0x8e409f893c8703) (w 0x21a2497c38d00e6 0x27fc09e813f0c32 0xf4230cc353071a 0x1a44384884f083e)))) (q (q (q (w 0x24b4278861092ab 0xd4c42c865f0146 0x1a4c49644f18502 0x6cc25f818f0b2a) (w 0x7404f846108ce 0x213c30c898707a2 0x1a4435687091262 0xc241a984bd09e2)) (q (w 0x12f62e682810d2a 0x215225fc5b1056d 0xe344418073046e 0x7428180870716) (w 0xe2605b838889e3 0x165623d85530c09 0x1e22302c473132d 0x1eea30cc8e9135a))) (q (q (w 0x20a446482ab08c2 0x1eee2348a188f13 0x1e260f889270f11 0x22e2400c9271001) (w 0x11cc4e448558bc2 0xe8426f87e29173 0xa4c44a43a1874a 0x18042f08734874b)) (q (w 0x25fc44681f28e6b 0x65e12781968fc7 0xf4e1e983f50cb6 0xfd615882270de5) (w 0x162a32dc0bb002d 0x8e447c46f38a92 0x73415948c9846e 0xa5450348f98642))))))) (q (q (q (q (q (q (w 0x21dc32d8778925b 0x2ce3bc80b30562 0x32c43885970599 0xf54087465b8526) (w 0xb9c17280cf033a 0x2dc05c82cd0596 0xacc15885970b32 0x67632d89d30526)) (q (w 0x6fc0db81c50931 0x265e1928a088933 0x206a369c1c50da5 0x17ca4ccc6c3086e) (w 0x1aa444e49ad88c2 0xc3c0b349c98a8a 0xe260df838882cf 0x281e02189410fe5))) (q (q (w 0x1dcc4b883890f09 0x20e40b24a098fee 0x96c1c74165899e 0x2e405883aa871f) (w 0x28140a7803f1112 0x286614985c701a6 0xe3a519c5a30a4d 0x282a1c7c30b02c6)) (q (w 0x34c5028a191112 0xffa505c2930b8e 0x1ee4192887110ee 0x2bc4fc4a198b72) (w 0x151435484e093f3 0x28d62db86310a2e 0x151451a88970c89 0x165c2d186310a2e)))) (q (q (q (w 0x91429245a18b42 0x149631889c8848b 0x149244bc8710931 0x10d440d49c9838e) (w 0x4f42784a3781a6 0x288c2f480129473 0x28ee23884771447 0x1076427841d0be5)) (q (w 0x28f60828a3b0261 0x4c402c81050dcd 0x75a51fc227026e 0x290e16b8a418326) (w 0x1d0a522c1411279 0x11e442a4a4788de 0x26842a18a4690ab 0xb4c2f0856f0e6a))) (q (q (w 0xc2c39f42d38ef6 0x268429f846f0e62 0x1cc229fc5ff0c02 0xcfc301473588de) (w 0xcec3c2473f88f2 0x21544fd82d29493 0x154c30142d385de 0x2c44249fb88ea)) (q (w 0x177c4fd88858026 0x17b44c887850bba 0x178442a853e9323 0x19ec0eb453f85de) (w 0x15342b7467b8d4a 0x1544354889e8adf 0x227e2e388f48aa3 0x23d6233852f0bdd))))) (q (q (q (q (w 0x292e51f84770e85 0x206223fc3e708fd 0xfd240cc2cb03c6 0x1d343a4874b037e) (w 0x67432d849887eb 0x229c4fc8a4a8933 0x1dec0be83bb0e4a 0xa6c1fa84990ed2)) (q (w 0x1db41c48a2a87eb 0xfd412587510933 0x92a392c38705de 0x12661c382f70932) (w 0x1c9a3a4c9590fcd 0x126c21b838b0472 0x184438186b30702 0x1c9e2e686f90cbe))) (q (q (w 0xac405c80b1002d 0x1e3c0df89971256 0x213c51c89308e97 0x1acc1df8869071a) (w 0x1f9e37c870310b2 0x27e04f82870555 0x11bc3b3882d0e61 0x24b2416c47908ea)) (q (w 0x2832434c5b9112e 0x12c0f94897864a 0x25262a689489257 0x22da4cbc32d133d) (w 0xe1c12548b78b82 0x27e605b89f88497 0x26ea506c5b71421 0x169c35f49bb8672)))) (q (q (q (w 0x1afe2ed89d88b4f 0x1dba4ecc3271445 0xcac302476f8226 0x165619f85948c0b) (w 0x28ea47cc5bb11f1 0x18b44b64a11864e 0x5a62e2816892db 0x182a007c00f1401)) (q (w 0xc9c51e460b800a 0x960e480249403 0xb3a171c97d05c5 0x1428042cf8a26) (w 0x12562e084948a03 0x32289c00513c1 0xc9c51f400d864e 0x2646318899093c3))) (q (q (w 0x126229fca0d0a7d 0x25f43f14499861e 0x25f60e28a2e8fc7 0xf2a400c30d1001) (w 0xe1c3b743cb8b86 0x23e614a88f88edf 0xb8a472c5c111c9 0x171416742e38536)) (q (w 0x14062e28500859f 0x126229fc5b70a7d 0xc4c3c44499861a 0x200612c88008f13) (w 0x2912153c2a709e1 0x13c61c6838b00e6 0x283619583290ecd 0xa242ec8a431335)))))) (q (q (q (q (q (w 0xac405c839a9447 0x1dfc0df833b112a 0xbd4185876f0ea2 0x4fc2c782c08737) (w 0xa541fd476f827a 0x230c15843fb8656 0x22563b7893c8eff 0x206614d895d1031)) (q (w 0xae4461c9ef07dd 0xe9410982c8945f 0xbc04983d68427 0xacc15a887713a6) (w 0xb944b985b90426 0x84e2f08325052a 0xad609b80590de1 0x29c211801b0239))) (q (q (w 0x75414684070202 0xf1c28f8485081a 0x1b4433686e90aba 0x8e41748063121e) (w 0x1b24308861311ce 0x1c3c32f86b30ca2 0x5740b187090e26 0xc3c3dd846902ce)) (q (w 0x6e2e683810936 0x288c2ae86810dd5 0x234c308823f0a42 0x216432b865f1336) (w 0x103450140a78512 0x148428f848511a6 0x1844309855d078e 0x1a4c33a8a228203)))) (q (q (q (w 0x1bac33f81010e3a 0x96432380630dae 0xe3c1c6838b02ba 0x13da080c0a70d5a) (w 0x7fa01cc03b0072 0xe1c505803b8882 0x7563b0811d8c12 0x8fe28685090fed)) (q (w 0xe9605c81cf056d 0x1fe21ebca050fe5 0x2dc1eb44f78882 0xa4c47684370882) (w 0x52402582e287af 0x1f020a4c5c503c6 0x24c4436869102b6 0x1cfa171c5d906a6))) (q (q (w 0x11dc005451f8a9a 0x1c2420e45c588e2 0x17342058a2d0d22 0x8dc44a440b8502) (w 0x239c1c6888300e6 0xc24357869d0e32 0xce01983a6883b 0x1bc025892501e5)) (q (w 0xdcc1b8888d018e 0x19b6261896e818f 0x1ada340c2271011 0x20841e546b78a62) (w 0x173434888290cbe 0x176445986068797 0x6ca36bc65f10b2 0x261c4af8457050e))))) (q (q (q (q (w 0xc2441481f10556 0x1bae0d481b1035a 0x58405083070e09 0x1c1605087208de3) (w 0x1cfe11388091231 0x1e1e0b080a10f0d 0x1ada3ddc7191245 0x14b436247c1835a)) (q (w 0x164426f452d8a6a 0x21b6149895c9043 0x1734298850f1061 0x204c48cc7f11167) (w 0x1d4443687be924b 0x1eb445987b28f7f 0x22ce1a9892503aa 0x196c0ce81bb142d))) (q (q (w 0x1d743de878b0642 0x22cc1a7834703aa 0xc8c11382b4833b 0x6ee3b5817d016e) (w 0xad63d684410f5d 0x1eca0cec353033a 0xc8e1a9881303aa 0xa941a783470e49)) (q (w 0x1c96191830f061a 0x1d3c42d81bb0ef9 0xc8c186830f0e4a 0x6761a9819d05de) (w 0x142428789590ff1 0xc8e22087fa8377 0x172437d81f112e2 0x1dae14d81ba8e4b)))) (q (q (q (w 0x1c9428787b90f5a 0xd4c1a78347124a 0x89c4fc89e08efb 0x216e3bd876902fa) (w 0x6a40d986c30fbd 0x6ce25c83b10766 0x6cc3efc6c30fe5 0xe63b584b90072)) (q (w 0x1e5c35286cf0481 0xa6c24d80390e92 0x27c21b85cd0f2e 0x59c47a846110b6) (w 0x17344af88d907a2 0x1be432f885d06ae 0x7c436c8703077e 0xd1c3b585c90df6))) (q (q (w 0xd3c3b084e50646 0x202a01cc19d0efa 0x1fc436181b38876 0xe4120c75d0f7a) (w 0xd4c15a834f068e 0x1e94187885a8073 0xad645582190496 0x27cc09b8a010f91)) (q (w 0xc24483817d044e 0x92c4558753056a 0xe1c0ce803905de 0x1fdc220880e8073) (w 0x137a01cc039033b 0x21ac15785910842 0x1c4c38783bf0db6 0x1186298888f035a)))))))) (q (q (q (q (q (q (q (w 0xabc21184d70b91 0x164c1df86c90c96 0x108e34a87130e1e 0x135e28489591021) (w 0x59c23480a90845 0x1d843ae44238b9a 0xbbc18483f489bf 0x17344b883d102ce)) (q (w 0x172437d81f11332 0xe422f83470ed6 0xd3c27284df0702 0x10dc36188168b27) (w 0xd3c1a385930f86 0x164e1a9841b09be 0xf44177830f07e9 0x172437d81f112e2))) (q (q (w 0x117c1a382a509ae 0x204c40783810072 0x1ebc1a787bd0536 0x17221fac3530b26) (w 0x17cc387864b0376 0x17341fa879f13ba 0x1ef43d788130536 0xe422f8593101e)) (q (w 0xd3c1a38381070e 0x33c087403986a6 0x21dc05c86f70426 0xc9430789730cb6) (w 0x6ee4e989b70b72 0x6ee0dd84370f7d 0x84e3bd88970f05 0xd1c36184350f41)))) (q (q (q (w 0x165c46543f58f32 0x1e140388329114a 0x1cdc39c81ad0706 0x110415787ed0fae) (w 0xd5c1c083f50152 0xefc14d85e106aa 0xd1c3b585c90e06 0x27ec523821287eb)) (q (w 0xb943bd820f0c62 0xfd417783070616 0xa6c2f083470702 0xeec4ca87928427) (w 0x18c423c832b135e 0xeec3b343f58ed2 0x2654301854d0ee2 0x10844a943bb941a))) (q (q (w 0x20b41dd44d7855e 0x18c426b81ad141a 0x1c0c1df829b0702 0x1dac2e486fb0db2) (w 0x20b431883ba89af 0xfd426b830505de 0xa6c1a383810426 0xd3c01c87610376)) (q (w 0x11043fb4039868e 0xd3c27280390377 0x90201cc3530836 0xd1c1a987af069e) (w 0x7543a640398072 0x172428787568427 0x1d9410983090e4e 0xe438f87590ec6))))) (q (q (q (q (w 0x90622087988427 0x108c3fd43bb83aa 0x6ec1dd83070882 0x108e06388188777) (w 0x141c284843711e6 0xd226bc72b0b92 0x1b9c02481c100b2 0x89c23b8a1113f2)) (q (w 0x135c39388ab056a 0x1e943cd87290ed2 0x84c01c838103aa 0xfc21140358776) (w 0x141c284843711e6 0x4b40b5403f8b92 0x1cc09f812d84ba 0x18441c5838d0472))) (q (q (w 0x17341848461056b 0x154392878e8847 0xdcc03784090eb6 0x5f43a3899906e2) (w 0x135e28787fa88c3 0x11861c5825708c2 0x1fec0248a3701d5 0x89c4f98a01002e)) (q (w 0x1de40be84611156 0x1c0c32f86b30846 0xd4152803f0df2 0xe0424d8609070e) (w 0xd61dd82130072 0x172428783d70f31 0x1ca41258726807f 0x1be432f83f90f4a)))) (q (q (q (w 0xffa01fc03f03aa 0x34c46288890a02 0x141c33587f90fe6 0x10dc479850f0a12) (w 0x13c2075c5c90a12 0x24bc30841d58472 0x108c3a287c50bb2 0x197c35983f90716)) (q (w 0x1f7407586f90e06 0x126c1c38035007e 0xeec10980390702 0x8841d840358376) (w 0x163c09f403f8a16 0x84e4ff838d0552 0x2642110c6830b05 0x1cd21d8c5b91492))) (q (q (w 0x47412043bb8a76 0xf5e05489d6823b 0x18c43b9851f0f09 0x184411c89e48847) (w 0x6c42c7816302ba 0xe2c1c6809f0882 0x2a418383d70556 0x234439b84f087af)) (q (w 0x126c0d682590552 0x1186211838b07f2 0x110423083050845 0x1acc1df811d07ae) (w 0x3ac37c87030cbe 0x1d8401a80390702 0x29c00d40358376 0x1c9c38485c90a12)))))) (q (q (q (q (q (w 0x6e2e6830f02ce 0x4da075c5cd02cd 0x21241ff80590b8a 0x5f405b82271402) (w 0x1e643dc87850ff2 0xec43cc411d8ee6 0xec601a841a82cf 0x28a01fc03f0ff5)) (q (w 0x12141db840d080e 0x15741e384bb11aa 0x197c24d8613007e 0x14cc26c403f8fd2) (w 0xed62c685d5076a 0x1ba41da803f0c21 0xba4031890f0da2 0xe2c1c6825902ba))) (q (q (w 0x1c0c359830b071e 0xfe442c80370db2 0x3ac3f486f90cbe 0xfe2e486fb03e2) (w 0x58c0ae88630d0d 0xfe401b838b071a 0x219c106801680c7 0x6fc15880b90162)) (q (w 0x83418387a4841b 0x18c17782f50f8a 0x7c4075803f0f1e 0x1bec42c865f0d66) (w 0xe1c2e486f90e06 0xf14242403f8c12 0x248c174801b0da2 0x216432f803707f2)))) (q (q (q (w 0x6e07584370e12 0xe3412c815d0ff6 0xc2c24d838f0716 0x7c407587fa841b) (w 0x83610682e98d5e 0x6c38482390e79 0x5743fd85cd01d6 0x126c1c5838d02c6)) (q (w 0x1d2c3d2401b85d2 0xc3c18387c5103e 0x143c106801b05ea 0xe2a00dc03f0a12) (w 0xfe4491861103aa 0x216432f86b3006e 0xfe2e686f90e06 0x197c01b83f91129))) (q (q (w 0x223c12c870910b2 0x3ae1c5838d00e6 0x184409f82390259 0xce408e412d80e6) (w 0xb0a0eac7990f0a 0x19dc0eb816b027a 0x974344868d0cfa 0x198c339420d80e6)) (q (w 0x184464816b0192 0x1954145828d041a 0xf4446c841709a2 0x1c7438c869303e2) (w 0xe3403980eb025a 0x172428485cd0716 0x752075c03f086e 0x25c41e8841f109e))))) (q (q (q (q (w 0x1abc053882903e2 0x142428780eb0d5a 0x173401f85c911da 0xe243c7403f8936) (w 0x197c3d2876f13fe 0x201c37c87e710b2 0xe343bc87450fd2 0x5ae26b85c881d7)) (q (w 0x5ac38186b301d5 0x1e6201fc49b007e 0x7c418484411412 0x3ae01f85c90df6) (w 0x3ac284850f0239 0xbbc18682f70612 0xe0400d8323007e 0xec401c80350ec2))) (q (q (w 0x197c35880628037 0xfe348883b10b2 0x25f421586851431 0xed430981ff0906) (w 0x1e643eb80430b72 0xdc37d86d909da 0x1be432f83f910b2 0x9640ae85090b92)) (q (w 0xe2c1c6838f04ae 0x197c35983bf07ae 0x14242e486f90e06 0x1ee405c860e81d7) (w 0xa24080411d9432 0x40eb41018bb2 0x27dc333867d0192 0x1ac415f838b046e)))) (q (q (q (w 0x1a4441d843710b2 0x288443f884f02ba 0x4743cc82810152 0x3ac3f687370202) (w 0x1d841c0849b0882 0x600d83b10072 0x216432f86b300c5 0x59a031c6f90e06)) (q (w 0x1724287803f1436 0xe41c0800100c6 0x902000c01b0762 0xc1c185839b10d2) (w 0x6c3b0800105de 0xe343b789fe8003 0x1c0c42c865f0d66 0x197c01b83f90df2))) (q (q (w 0x284a01fc6f910b2 0x7842b3894b0866 0x102420285c300de 0x1fcc39c8487091e) (w 0x11e43fc84af096a 0x1424287843702fa 0xfc2e488ed0a0e 0x1d841c0849b0c62)) (q (w 0x400d83b10072 0x163c48f893c807f 0xe34039812d0ede 0x1acc01b83f90716) (w 0x1be438188590cbe 0x1724287842281d7 0xe0424d803f01d6 0x400d83b10072))))))) (q (q (q (q (q (q (w 0x1db4369892c807f 0xfec05b877e81d7 0x16e4438887701d6 0x41c4b1871681d7) (w 0x26542a583f50e86 0x17844d7859f0b3a 0x1da445882d308f2 0xc14179863101d6)) (q (w 0x3ae17783870432 0x1d8407584410845 0x6c0008609006a 0x60dd803f0702) (w 0x1fc200dc925101d 0xfe40580358876 0x18c3d780eb9416 0xe1c3f8850f0b92))) (q (q (w 0x1baa031c30f0c12 0xe3431b83d10232 0x1bec35983bf03e2 0x1fc2080c30f0e06) (w 0x4762e481198a1e 0x6c031879f0202 0x1cec3ff8813061e 0x3aa00dc80f0fb6)) (q (w 0x262a031c609070e 0x234c1c5821b043a 0x195c05386b30db2 0x172437c87030df6) (w 0x1fc414485d90a1e 0xc943de80630f5e 0x203c00d85b911be 0x22ec12c89f680c7)))) (q (q (q (w 0x1acc1df838b071a 0x3ac381811c81d7 0x1ffc031879f035a 0x18e40787db0e76) (w 0x3ae2dc833b11bd 0x255c408809b0291 0x163c2ec85590556 0x8dc11c86110c2a)) (q (w 0x58c0ae89450d0e 0xefc1c5838d02b6 0x1c0c42e865f0d66 0x1e7c08985c90df2) (w 0x1eba080c7ff0e76 0x4642e481010fce 0x18c3c580eb0f3e 0x203c3ed873b0ffe))) (q (q (w 0x21a43cf40638036 0xbbc183830b0736 0x1d7401c801b00c6 0x28044fa401b8002) (w 0x18e11389f1026e 0x248c278806113fd 0x1c24389865f0d66 0xe41c0849b111e)) (q (w 0x6c407873b0ffe 0xad2030c0011026 0x1be4381865f0d66 0xe0424d8061023a) (w 0x173400d880f0072 0x1e2a030c0011026 0x2774186879f0712 0x1d741c3881300c2))))) (q (q (q (q (w 0x186000801b0eee 0x3ae2dc833d11bd 0x197c35983bf0425 0x143c2e486f90e06) (w 0xe0424d81ad0fe2 0x203c39d87ff0072 0x1ddc03080eb0f3e 0xe6000875d0036)) (q (w 0xe43c588cf1451 0xe0403084790936 0xe6000801b0eee 0x276c17780630f15) (w 0x3ac3cf8039060a 0x1ddc0be806108f2 0xe1c000875d0036 0x6ac3c440018702))) (q (q (w 0xf4429a841f055e 0x23c200dc1f111b2 0xe631e86ff034a 0xe405581ab055d) (w 0x1ee43ef87ac8073 0xd1c3b084370882 0x1fca030c353069e 0x1b0c01d40638882)) (q (w 0x110439c80c68157 0x20a400d40ab8156 0x216401b841d0037 0x28c414089550746) (w 0x59415b40378b9a 0x1e6442f85bb052a 0x1fb2075c7ad006e 0x110407581018882)))) (q (q (q (w 0x133c1c0849b0156 0x18400085170ec2 0x6c24187ba8157 0x282c1678799140e) (w 0x1cdc3eb873901a6 0xe1c21b84410fe6 0x4043b080010c12 0x59425f83ee8037)) (q (w 0x1e6442f84a30b76 0x1eb43dc80370512 0x2ac00d84410202 0x1d8426783810936) (w 0xc8c03080010a2e 0xde06386c28037 0x23b43fc83271201 0x126c2058a31097a))) (q (q (w 0x1cdc3f687d70b9a 0x145c39c80370f5a 0xde1c087610002 0x401b88f90f31) (w 0x25a405783fe806f 0x2ae069888901de 0x102c4aa84bd014d 0x23b40be80ab0f5a)) (q (w 0x173424d82830d2a 0x1f5c39c84370fe6 0x31e22087370fda 0x16ec3178165097d) (w 0xdc3dc80c70f32 0x1e142a481c31306 0xe0421b84410fe6 0x18400085170ec2)))))) (q (q (q (q (q (w 0x191200dc3230036 0x23a423a8a350a2e 0x18c42a286a90bc2 0x17841958938806f) (w 0x1eb2030c4790b6e 0x1e640d180ab05c6 0x16840be84790f72 0x18431889c90a4a)) (q (w 0x10dc22087f30ee6 0x6c3b080010702 0x15441a086b480c3 0x16dc4e48a350a2e) (w 0xe1c01b86310a8a 0x44c00d80010702 0x175c271401b80c2 0x8cc1f88540806f))) (q (q (w 0x145c2a481c304de 0x242a030c2ef1156 0x2ca055c2ef052a 0x16ec17781c70932) (w 0xc3446040ab8156 0x72c4fe40b39456 0x2762002c00500b2 0x23f2063c98100b6)) (q (w 0x4d4098805b00aa 0x4062f484dc81d7 0x17fa08ec1d90341 0x21541dd412d8a8a) (w 0x17842ff86011342 0x80c46941498c62 0x17444d64163851e 0x119c29a85f682cb)))) (q (q (q (w 0x5ae2dd83ee82cf 0x120d0c1bf0571 0x2ec50f41ab8a9e 0x7560df884c8377) (w 0x20720ebc45b0dbd 0x28a20ecc77908ee 0x6fc15942038c52 0x11942f8420d8526)) (q (w 0x3fe14880fe8427 0x1d52120c14b06fd 0xa0c3d3428b8a76 0x1f42c4428d8502) (w 0x1f62b28515111a 0x4c2147c62910e5 0x2542148c13500ea 0x6e40fa42ab8362))) (q (q (w 0xb0e29e800a856b 0xcfc2ca89cf0bfd 0xb8e2a3858a85a7 0x9661a8825911c1) (w 0x440cf81d705d9 0x61e0c38380833f 0x75e0e3851703f9 0xe2c11a821d0d0d)) (q (w 0x195c35982d71006 0x172441886f90e06 0xc043da42e98ba6 0x2ce05987d50f02) (w 0x912179c1e10a09 0x145447142458052 0x145c379432b8b82 0x3e0ed800e8683))))) (q (q (q (w 0x896176822505cd 0xbb61e683d90aa9 0x14541c7c5bd0fdd 0xb5c11e86108737) (w 0x2084154423d86b6 0x1c4c38783bf0db6 0x26721adc531111e 0xe8e193816f0412)) (q (w 0xa0c0d682f90551 0xb640a2861285f3 0x52c088414586ba 0xa5e14b88a08223) (w 0x8c21aec3130949 0x16c09a82e10206 0x9342934135864e 0x17643ec42318c3e))) (q (q (w 0xec61ac86d685c3 0x269c26d85910db9 0xeee182880c876b 0x15b2061c0c30e09) (w 0xa3415443c58bc6 0x38c04880d8878f 0x21c0c7820681b3 0x181c4cd88d30c22)) (q (w 0x38e11e801d06b2 0x14840c880890005 0x7446982d90c22 0x3ec1004003847a) (w 0x176416c88d301f2 0xe5c0c283628113 0xf9873e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,125352848924696),(1,34896852981155190941511212437272016878963886563334),(2,71333560148281487013421189),(5,128657491853445),(6,463042169349179571497212215443),(7,824253850504642696),(9,128657491853459),(10,128657491853475),(11,1134996176338190460),(12,9445881521098122797128),(13,572003886282801176),(17,128450877253388956818538501),(18,9003056068990107558021),(25,887299847174111366),(26,712788),(27,9003074085041039229132),(28,65969186582495076837594343561932980230),(29,1753173),(30,83572548509828),(31,1753172),(32,28253675621),(33,1884359),(35,1044941227429077125),(38,13691822212),(48,1135033012258873405),(49,14362001493),(55,95668115996806),(59,77379812776014148785176721),(61,127554490237073),(62,77380661335236643044597894),(63,105015240040582),(65,1153052362330144913),(68,234974296769479821985978733210093401540263387787739140),(75,995364242830393397),(79,1387155418501259283),(81,1860053722890649650),(83,1022576860345961826778983391287),(85,76170776059743046537289756),(86,1703885825068828578298268649308164),(89,1135012671697289277),(97,26296424243129542303260697),(98,1753240),(99,66498963701488990584733843),(100,10256777031044749778962),(106,999917328065290387),(107,64986884071755370049175686),(108,100066363891861),(109,7896026206651068596369),(111,11363649245956354228269),(113,285875021662148324810427388638745753214757267080126470),(115,6494001601654664929431),(116,10805747849),(117,36557583440134051293880069368828706940),(124,77378373745328265163382918),(127,85232590962505042110939163),(128,8670816494189718904986),(134,860289793879400594),(136,472949921383442106664977842316),(140,7047258196),(142,8338730058269066559651),(144,121506639339669),(150,9445872513900345073852),(154,621512398205347041073496752262),(156,2531432),(159,1720444884831445023),(162,945881095376892745279219318815),(164,9335151503313787641884),(166,1153061704621629599),(167,968389381894627481),(175,7646782886665987351421507783270406),(177,94905362591999278646140963),(178,1711436583985127484),(179,14020088492707092594733),(180,9408879909723054481552),(181,8560320698772861780100),(182,783714856385847430),(183,869290396399935622),(195,10805780625),(202,127555161317512),(203,4848080273700389191806966281101452),(205,1053968771944571045),(206,1867876),(207,619038634411056911275171012764),(208,9002857884217955950740),(213,61964385046268110909448325),(217,14361985097),(221,73751411787513495148535941),(222,125906699329699),(233,3121467),(234,1098977826491834515),(235,125906229526664),(236,9298154421375527026716),(243,1035927981531652258),(247,9076847527444163739785),(248,3416445),(255,14361993288),(257,1148557007965757597),(262,1098981675453817005),(265,37783433354935644885319712),(267,465521676315952699018382164108),(271,1062976521021980845),(272,7261736534742595565677902786478118),(274,75564874330933331513000077),(275,102815948365981),(280,5192928283521803768455752859795631),(286,945881095376892745279219318831),(287,15301681255),(288,7084410014100092207265),(290,70126183927231591683997829),(292,77380624464303882124443856),(293,1135009372758876221),(300,11806479192865353621549),(303,97318390186118),(304,58337570675921678262050950),(305,8707709979038468907148),(306,1044941228704391320),(314,1153052360249286801),(319,435807185773713844138603446325),(325,139104127500388),(326,102266795630643),(327,9408979025752925634733),(328,8117414155484147122321),(331,9002857884217620324500),(339,3568541194861193425228125765881074310231269382),(341,119989614136321549866778630),(342,468404601373360148),(344,103366241058964),(346,1044961019443855523),(349,1040457419816485028),(353,1067472972145860741),(356,104465886920854),(359,8523427186984063516806),(360,1062977070777794724),(361,77380587633871623086645332),(368,1720444884026351671),(369,9445777926760882086064),(372,20771296997876383748600649995941707782),(374,1135037413527871660),(377,9408947490108965830831),(380,1387164214527172653),(401,16912449621),(405,140203236540599),(416,1153047412648313005),(429,314474552636898127638983712804),(430,4686036000204541804589),(431,1107991623756079270),(433,869299743993495686),(445,140200014921903),(448,224),(449,419244659132234346855631746457575073382406),(452,99517413433497),(455,1148545463832297638),(461,140203236540582),(464,1603406818917769252),(465,58337570657900681810362502),(466,9003042531802677977221),(467,887298196832829572),(468,109412279795844),(469,950348591616016516),(470,1022406185653944452),(471,2150185509078721673959301611405318),(472,124829523920991754945781815),(473,107598235323386771469148165),(474,37782916828106973583417380),(476,207996898847158477818741964804),(477,11363649248705133256724),(478,76473560880942321618288692),(479,3547445),(480,1753287),(481,1144045712696983726),(482,9445881518899972260015),(483,11364032118995359801380),(484,269902968788186869195566759980),(485,6267839041529993332169660101484597),(488,1711437685778513980),(489,5192881236963685159697925245632685),(490,986377388634980484),(493,126456052408487),(500,1153052362061488304),(503,9003056068993060470916),(504,1613965),(510,1148522920622030982),(511,89070240825416),(512,1144036915530088606),(513,1144045712361414830),(519,1825629815405912092242252031639556),(522,9224371956933029175443),(525,12214509622),(533,122060220711062),(536,1148524020133920928),(546,794708),(547,869298094389772316),(555,1711436583984922653),(556,75564763632451740893315206),(574,33551602663466231138893870),(575,1135028616763678876),(576,7121294495598011400220),(578,12913153249393756520478),(586,77380661420831975677231238),(587,87971199090833),(603,10201243720),(613,4612235516962468044860),(614,1153051262348337297),(617,1245269),(623,1245208),(629,869299743725060230),(633,1153051262348558512),(635,15435874389),(636,15637995687),(639,1071984270166769830),(641,1396149973036736534),(649,860278798561755269),(662,123315045777652445849600045),(671,77380587539285586490171453),(685,14093884496543895527471),(686,1648378493627318318),(693,1148547113166889158),(695,1153060609203855533),(696,77380661420819881385189510),(701,3449143),(722,16443564207),(723,127008962437299),(727,1062977070777917636),(730,9408938480160462266546),(762,9445881521099666997470),(769,1153060608667254972),(770,9335038892430503157900),(771,1396185707433091094),(773,783712657094131845),(780,9445872513900345090277),(785,1153061708313116862),(786,1108007019066613958),(795,63144577091456966753701091441725644806),(796,14499438098204019703812),(797,8449410519962276364451),(798,14647012050793696116740),(799,1148522913172201523),(800,2150173130585465956269840052797468),(801,14610172612439680614406),(803,15089787958356128956422),(804,1108016365720871078),(805,3449209),(806,14351918195407746891782),(807,59380540940324),(808,3547421),(809,1697926886695223358),(810,1878068121400131634),(811,3383611),(812,1896082519909613618),(814,3416379),(815,3383679),(816,1153027620230865041),(820,3186971),(822,1099007517265797284),(823,234973840395912376422046390803157348393671558875545618),(824,707149264204234897),(826,3547451),(828,128657491853396),(829,2150187984958800258229001829802018),(832,6899897530218219479124),(835,23575861470594266571079686),(837,95118897062021),(839,3350833),(841,3547447),(842,4612235504314728464413),(844,1697925787183579228),(845,73753035317191151377784965),(847,15369347208),(848,572014331240570918),(849,1603340847884836900),(853,1053967671761666148),(857,3547457),(859,314474552747727231760134938660),(860,2150158270771006118235229424582662),(861,14093884496543291498551),(862,619026846056096037842839535750),(863,1148557009576755388),(864,14610298737421724516418),(866,15053020595190753755202),(867,3318111),(870,1099008066954502308),(874,963859390498111574),(876,3416421),(877,3449189),(882,89070240825428),(883,810737003167514676),(886,1053962173263904832),(887,1153061708850094270),(888,2398355982999265452057),(890,8043699253277296517204),(894,1391671665398423588),(896,140204712976574),(899,999917328870326406),(901,65893984296366659362726035),(902,1245281),(904,869292046472691846),(906,12215058486),(909,73753035317166412366160005),(912,2287666511357753344020),(913,869299194305028256),(919,837764099160416317),(920,1053962173263609884),(927,8449451058406706356308),(928,12885598272),(929,1053962173263806516),(938,1139541013557887076),(941,7674638256168789745804),(944,10201243672),(954,9224227823600461521050),(963,4685765761137155219481),(966,11806488200064876650521),(968,9445602263833748177030),(974,1098981675453816980),(981,1031426577638334509),(984,1148553157863170223),(987,1098981675453816996),(992,314474552747727231760135004205),(995,1135035763589218428),(998,688153),(1001,1720506462113882234),(1006,1135012671696379957),(1008,477897147109416773485173669941),(1009,9076622340864584482952),(1010,1153061708850094302),(1013,33551602663466231138893873),(1018,824258247879975048),(1024,517249968732870609721648218416342255255558),(1025,792376530320781445275872280607),(1026,1711436583582261277),(1028,815240603533221972),(1030,11363649245956354187284),(1041,134702322122836),(1042,1153052362330136749),(1043,1387177408666705940),(1044,3416373),(1045,468407350286786596),(1047,3121256),(1048,563017030879215676),(1049,563009334029066299),(1050,1711436585125773371),(1051,712776),(1052,15637184584),(1053,3449141),(1054,1153052362330144961),(1055,56221692169610204904169533),(1056,127556302192804),(1057,127008962420909),(1058,77380587633871627314798773),(1059,2150158270771006118228631549427716),(1061,95668115996756),(1063,1387141674270367764),(1064,3481957),(1065,1950094376739184676),(1067,1153027619627049120),(1068,3383607),(1070,3383655),(1072,25233776741),(1074,125907034874022),(1078,968378385771700377),(1079,11878793260),(1082,1098977825887821971),(1084,106114751643782),(1085,106115154436246),(1086,9076622340864248823952),(1088,9076838541684244783250),(1089,1396149973036736550),(1090,128657491853384),(1091,1387138925356941332),(1093,1107989974220161199),(1094,11879563398),(1095,14020097521898190503981),(1096,9445881522748867313884),(1097,9224227824150619857043),(1100,1148518522240098454),(1101,127555496943752),(1102,139103590695076),(1103,968374537145335961),(1105,9003074085041173471428),(1106,74355948493304302486552710),(1107,8670825501389309190301),(1108,125906699329684),(1109,1135006073687121981),(1110,1148524020670529670),(1111,1148522920890466438),(1112,837768498280669245),(1114,940942028867007175288410308644),(1115,140200283398294),(1116,9335052420825262547101),(1118,9445602263833748152454),(1119,77378373722802569438535814),(1121,9003056068993060470933),(1122,118209782268051),(1123,127008962560183),(1126,1153061707910348975),(1127,141304223498324),(1129,94905362591999278646181930),(1131,140750441922720),(1132,1711437685778645052),(1133,1153060608197230756),(1134,1387144423317872676),(1135,1098981675319369812),(1136,11806479192865823391789),(1138,1148518522240049296),(1139,11806488200064943972400),(1140,1153060609606852828),(1141,9076798001593969795225),(1142,1277980),(1143,96768030212135),(1145,16577388646),(1147,9076798001593969991833),(1149,128655344099495),(1151,16980598910),(1153,11806208975238779346969),(1154,11806208975238712238105),(1156,1107986125593690175),(1157,125906699329714),(1158,9445795942808457617584),(1159,14462598659850004201478),(1160,468407350152544276),(1161,11363757329598632009764),(1162,127558718357677),(1163,1387144423317872660),(1164,4686036000206622261293),(1165,1153060609405452493),(1166,140203236565190),(1168,66497856833785376866992273),(1169,1720444885033271358),(1171,1711436585058664493),(1172,8707709976289488380037),(1173,792724804889419921),(1176,1387141674270367780),(1177,9445881512850846253229),(1178,1135028616763637789),(1179,1153061709118496927),(1181,1071983720276877478),(1182,1947304454500553425822304321011718),(1183,9408902454662783312048),(1184,999917328065290393),(1185,9445881513400602067119),(1187,9445602263833278390425),(1188,130306759041148),(1189,1108014716520554662),(1190,9335115478367811158212),(1191,1148555360443310255),(1193,881506399096678750456002289700),(1195,1523770),(1196,127006345191602),(1197,10883930309550351187974),(1198,968378385771675801),(1199,1711436585059000380),(1200,777463219196379063835288641562),(1202,83566440718357),(1203,968374537212338308),(1204,87971199107205),(1205,9445881518899100082366),(1206,1148524020469334150),(1208,14020097521898190544941),(1210,1044961019443609733),(1211,982944340424173133789904551940),(1212,1044931882184147077),(1213,127555161342085),(1215,1107986125593821343),(1217,1112518865903722660),(1218,122060220711091),(1219,14020097521898660306997),(1220,74357940957865083650900114),(1222,1098977826827346053),(1223,1112516666678608004),(1225,1148547112495489214),(1226,1153060608600146108),(1227,106115020202132),(1229,1396185707433091110),(1231,103366241132692),(1232,9445872513900344877244),(1233,8707709976289488314501),(1234,9002826357370357227653),(1236,4612235514763310235693),(1237,1245271),(1240,9076622340864584392851),(1241,139103590695093),(1242,97),(1244,14020088505351476314141),(1245,8117382639083049926789),(1246,6494001601654060875908),(1247,7121298999746791448729),(1248,11806208974139200823344),(1249,11806208973589176516653),(1250,11806488200064876847136),(1251,1703885830812074789711195846787076),(1253,1135012670756855861),(1254,9445881521099733975103),(1256,1139532208202743836),(1258,1053962173935091798),(1260,8043699253277296402579),(1261,864793388674162741),(1262,1135012664851275829),(1263,25),(1265,99516876472404),(1267,7932883666001468752006),(1268,869290396399902854),(1269,3813553571473073569255707299168401),(1270,127006345191574),(1271,73753035317191151377883269),(1272,729669461565677652),(1273,9297888682611179692156),(1274,6383303118964600709204),(1275,119686534126683053747314694),(1279,435577381976939552254095751695084300730374),(1283,8486502173639252295752),(1287,1720497666020860026),(1290,9371810785588483047585),(1294,11437481259347111985199),(1297,52178487109482210287297264083838361646),(1298,1139541012484030548),(1299,999917328065093785),(1303,604184865318429925283907125412),(1304,4612235504314862706717),(1305,9224484556820459643050),(1312,1324114368627302439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ba0c8c36b10d9 0x11a100c413019a 0x59436040478392 0x2a0b2c92702ce) (w 0x6a0b3c5390a8e 0xe8c099401b8886 0x74c2f84207864e 0x256c52041d385b2)) (q (w 0xb5c401823700e6 0x19d44e0838d057e 0xd2414486b30d26 0x24f422b88008747) (w 0x38409e849f0d0e 0x27041c6823700e6 0xbdc2f885f307c6 0xa2415f82c10ba6))) (q (q (w 0x147433d40e18692 0xb5c227823b0326 0x384356865705b2 0xf8c1a48289057e) (w 0xe8c38985f10be6 0x19020c9c5d305ee 0x113c28e849f022e 0x1ab416c82d7071a)) (q (w 0x64c34e88590cba 0x1c4c2f985f107c6 0xbdc1a482890746 0x19c4472423b8ba6) (w 0x239215fc0cb053e 0xf3614e81db1256 0xe5a1ebc4f71021 0x16c446143f584d2)))) (q (q (q (w 0x223a1fcc2b10566 0x174c1ac80a70e12 0x101e2ec86ba87f7 0x2242205c1c709c5) (w 0x76c15a440d8c52 0x104e0248974856b 0x19844f487b111c9 0x9e431684310b82)) (q (w 0x29e1ac80a6882f 0xd8a20ec337128d 0x108e1cc839f04fa 0x5fc0b7836307e9) (w 0xaa20b7c31d0846 0xd8a0bfc28305fa 0x9c61cf839904e2 0xa155c2ab0d81))) (q (q (w 0x176407140038bb2 0xfd612a83c281c7 0x1b921adc1ad06b5 0x110439c44318886) (w 0x1b403580651096 0x1ae140891080cb 0x13ca036c13d0719 0x16e4422443384f2)) (q (w 0x37c0d686fc88c3 0x14441eb40df8502 0x10e276804288cb 0xf5a1e1c4ed0785) (w 0x131c1eb44678982 0x66e276819a8907 0xf5a24cc56507ad 0x13f41eb449b89f6))))) (q (q (q (q (w 0x129627f83d68947 0xf6a0f3c4ed03cd 0x14541eb43db89da 0x12f62e183d68977) (w 0xf5a25fc5bd07ad 0x13241eb41e383c6 0x131e2af83d68983 0xf5a264c56707ad)) (q (w 0x7841eb41dd83ba 0x7960f283d683c3 0xf5a15dc2bb07ad 0x16941eb421f843e) (w 0x135e2b583d689a3 0xf5a26dc93f07ad 0x24dc1eb44dd923a 0x13c638083d689cb))) (q (q (w 0xf5a279c6cd07ad 0x13b412444f79296 0x13ee42183d68493 0xf5a27ec88107ad) (w 0xb3c1eb44ff9312 0x140645183d6859f 0xf5a282c9ed07ad 0x169c1eb450b904a)) (q (w 0x145632483d68a23 0xf5a0b4c16907ad 0x13b4503451f8c32 0x150646383d68a4b) (w 0xf5a2a8c95907ad 0x24ec1eb43cb8796 0x1f603e83d68ab3 0xf5a122c4ed0489)))) (q (q (q (w 0xe6c1eb438f871e 0xcae19583d68737 0xfd2179c2f307ad 0xdb431143d789da) (w 0x11e439743f58ad2 0x13a4301853f039a 0x133c14582ef0c62 0x16e437280010036)) (q (w 0xe041d683a707aa 0x20fa1eac0650862 0x16dc17783070292 0xe0437280010036) (w 0x5261ea86e70862 0x2221eac4470f51 0x11a42fb408985fe 0x111e03288788863))) (q (q (w 0xd8a037c06500dd 0x19422c436380ca 0x11a603286bc88b3 0x229212fc06504bd) (w 0x19445644e980ca 0x14fe03288ae89db 0x1fa1fec06507f9 0x194275407f80ca)) (q (w 0x9fe032827e89d7 0x9822afc0650e0d 0x1941d5426180ca 0xeb603283ac8757) (w 0x1c421d3c065074d 0x1943c8456580ca 0x15ae032888c8acf 0x22f22b6c065117d)))))) (q (q (q (q (q (w 0x19406b459180ca 0x164e032896c81af 0x1252167c065059d 0x1942b8449580ca) (w 0x165603289e68ae3 0x3aa2d0c06513d1 0x19403e40eb80ca 0x169603287e080fb)) (q (w 0xca07cc06501f1 0x1941d8403380ca 0x5b6032816c8763 0x81a09ac0650269) (w 0x19420b420780ca 0x108e0328422882f 0x9c20b7c06502dd 0x141c418406580ca))) (q (q (w 0x9de13b875a84e3 0x47615082110239 0x19407c81730ac9 0xb2e3e982ca8423) (w 0x27aa036c06d054d 0xdec472816d00ce 0x33c037416d857e 0x169e06782c8854f)) (q (w 0x105a2dec3111019 0x13ac1ce441786d6 0xe5c1b385a08b87 0xff41bf45c58ace) (w 0x20c0ac853f048e 0x12ec30f861d0b06 0x5741c640838932 0x4e41dd434d869a)))) (q (q (q (w 0xbec15441398a12 0x168407943bb8506 0x14ec26385828bab 0x175e25d863304f2) (w 0x29a086c10d0c41 0x1e3435686b10082 0x13144d940418bb2 0x17a624c861c814f)) (q (w 0x13ca1d2c2930749 0x5cc223460f8a8a 0x20d22e2c5c502e7 0xc54218461585fa) (w 0x88c08182068863 0x187a103c2610aca 0x11f2111c4bf0932 0xf4446c844d07c6))) (q (q (w 0x17344918611124e 0x119c1c742618626 0x253c037438f88ca 0xeb626283ac88fb) (w 0x14c40d685090769 0x12e43e046198626 0x7f2317c3130a12 0xc6407c46458096)) (q (w 0x19260c2849681f3 0x2400880bd0561 0x13040ee839a8023 0x130628489a88737) (w 0x6dc0ee84bb1081 0x196e2e6883083bb 0x13021afc8f306bd 0xa7c4d844c18b9a))))) (q (q (q (q (w 0x20a420f88268cc7 0x8ec389869d0be6 0x8ee2e983a30326 0xb02333c0cb116d) (w 0x1c0c42c86b300da 0x172441589110df2 0x11a4098406d8502 0xcb41cb42918522)) (q (w 0x1d410b426b84d6 0x77c073887a842f 0xc2411d40e78b42 0x19ae17b89c08477) (w 0x8420cdc19b0b69 0xaac1e442118636 0x1fb422087fe8557 0x18c631883808b6b))) (q (q (w 0xe020c1c1830701 0x11e41c046358c6a 0x6060c0838088f3 0xe020bec17d0701) (w 0x11d41c0462b8c56 0x11de23b838088eb 0xe02202c4050701 0x12241c0448d891a)) (q (w 0x122e24583808913 0xe02248c4910701 0x12841c0448f891e 0x12ae25583808943) (w 0xe02253c4a70701 0x12a41c044098812 0x6260c483808953 0xe02237c46f0701)))) (q (q (q (w 0x121c1c0447188e2 0x5de0bb8380890f 0xe020bac1750701 0x62c1c0417182e2) (w 0x12d625a83808317 0xe02256c4ad0701 0x12c41c044af895e 0xe0625983808963)) (q (w 0xfd2259c5171229 0x61413b43f58c5a 0x9de17a834c830b 0x169203ec06700f9) (w 0x17640a242f5870e 0x8f62ec823c828b 0x74a1a6c31306b5 0xd6451141d38ba6))) (q (q (w 0xba617b82e886b7 0x180a2d2c48d0c39 0x204256467188ea 0x10242764081895e) (w 0x19de0e388748ce7 0xfba06cc0d9056d 0x1ec0f384c5898a 0x13b41b6836b008e)) (q (w 0x10a2023c1c70b76 0x97c119436b891a 0xe7c1b485648cf7 0x159a2b6c56d0732) (w 0x2c0a445c58b8a 0x5263768013002a 0x1eda33ec5a91139 0x18cc33846838662))))))) (q (q (q (q (q (q (w 0x1a1631886028ce3 0x16a428b894d07da 0x145c27043ed8a8a 0x16dc00980150066) (w 0x19f42ef85dd0b52 0x78c28a40338a8a 0x78c46283c08d13 0x24344a6468d8a82)) (q (w 0x15142d4851704f2 0xce01983ed0bf2 0x22c21f6c4050969 0x1ef42fcc01b0386) (w 0x1aa628687f08d4b 0x20a437d86b58b92 0xbc446e801b0d77 0x19f40d185e10d4a))) (q (q (w 0x190a35ec8ff054a 0x16d432646438b6a 0x1b062da890e8c9b 0x1b12323c5b50c8d) (w 0x16d432046c38b6a 0xf262da83c88c83 0x19ba35cc5b50d71 0x16d431b466f8b6a)) (q (w 0xebe2da83ae8c6f 0x57a362c5b513ed 0x16d44ff415f8b6a 0x1a1e2da86868d93) (w 0xe0a366c5b51001 0x16d442343838b6a 0x14b62da852c8d9f 0x222174c5b505d1)))) (q (q (q (w 0x16d40b240898b6a 0x3862da80e082cb 0xe8a0c9c5b50325 0x16d403643a38b6a) (w 0x8ee2da823a80db 0x1faa155c5b50555 0x18441c584510a42 0x1ac416b82d90c26)) (q (w 0x20ec3ed86570cbe 0xbc446e801b0d22 0x68c3528283069e 0x17842e586bd054a) (w 0x177c0a483dd0cfa 0x1e7a1eec8ff0bba 0x17841ee81c70bf2 0xf7647f80330cfa))) (q (q (w 0xf74290c7410f9d 0x18f432140338066 0x16d62fa85fe87bb 0xd0a2f4c4bf0bd1) (w 0x73c4d283f9052a 0xd0e2378678839f 0xcc2db86310a3d 0x11bc23a814887f3)) (q (w 0x17ac08382908293 0x8e409f86868523 0x147e1c5838d00e6 0x17ae1f1851b0791) (w 0xe2c03982390d0d 0x261c0a087130d66 0x183422685eb0426 0xc242e6873b0fb6))))) (q (q (q (q (w 0x277c274875c8283 0x1ebc3de829b0812 0xd4c1a785851306 0x248c13781c3068e) (w 0x196c38485070cbe 0x84e2a48309130e 0x27c42fac9df0eb9 0x1c433c8459026a)) (q (w 0x1ef43268227114e 0xd3c1aa83570f5e 0x4d639d834706a6 0xe2c039823904b9) (w 0x184c38e86b3071a 0x1b8c3bb868f026a 0x14dc22584630dc2 0x84c1f1851b0bd6))) (q (q (w 0x8643ed845f0282 0x133c18485570b9a 0x506068806e826b 0x13cc40580ed09a2) (w 0x10ec01880290eba 0x1fc402689df0a1a 0x160c1f284ab0812 0x12cc13781c30b0a)) (q (w 0x1c3c32585c90a0e 0x155c2a4813507a2 0x277c00040ed8612 0x84e08c880e826b) (w 0x27d2076c0ed0269 0x89c0988137020a 0x6ac1618004826f 0x31c37289bb028e)))) (q (q (q (w 0xa544048291026e 0x1a22002c227064e 0x62c1b140c791e6 0x19618d8065072e) (w 0x4de29c85470cf1 0x124430d856b0b11 0xff414f84e88357 0x7f4024804b0dca)) (q (w 0x188212ec5c1079a 0x1ef2148c5bf091a 0x13b429f87cf1066 0x18ac2bb84090c46) (w 0xd56126806e8587 0x19ac1c6807305d1 0x17241a487030d66 0x123401f42e98512))) (q (q (w 0x19e21abc4090702 0x129c49985870a9e 0x1bc2b483f50912 0xf36139863502ee) (w 0x11662a7853d0cf1 0x178c1e2820b1465 0x11642c384050cf2 0x18d42b483f50912)) (q (w 0xf341c0420b84e6 0x82c03784910c6a 0xa440d943c589da 0x101433c87f10bca) (w 0x82c03784911326 0x82e1e2863509da 0xf160c586350701 0x4b619880330259)))))) (q (q (q (q (q (w 0x4b21e6c4090701 0x104423f412d8b76 0x10a42578381065e 0x1d740c4848d0b26) (w 0x160a231c5bf13be 0x1bc33c85630a76 0xfea23fc4050812 0xcc446f43fb8982)) (q (w 0x4ba255c8131046 0x1e2c17780550302 0x2644fa44c1861a 0x1bc2348155025e) (w 0x89c17582090982 0x1e2c0d0859d0b32 0x1e7c14a82ef061a 0x55617b87bd0612))) (q (q (w 0x1b940e5825f0451 0xb7c0a881050246 0x1e7c113800502aa 0xbdc184878b0f7a) (w 0x682091c2ef061a 0x18c416941559046 0x150c126822e8343 0xa4c33c837f00fe)) (q (w 0x11cc23d8111025e 0x1b944dd80590376 0x1fe1c3829703aa 0x208c03f80bb0779) (w 0x276c17b879f1026 0x1fe17783870f7a 0x1a1205dc1810c09 0x2ec33c855308f6)))) (q (q (q (w 0x154177838713ba 0x1e7c404899e8177 0xdc4080806f0176 0x89c17783730536) (w 0x48c0aa40bb80fe 0x89c14a880905de 0x11ec33c411180fe 0x40407584730247)) (q (w 0x17842cf81a082ab 0x181409181328343 0x49c1018a148247 0x6841758209070e) (w 0x56420a41278bc2 0x16c372806f0dea 0x48c02c812900aa 0xbac0aa8209024e))) (q (q (w 0x27742f081a10202 0x2ec088879f0612 0xbbc1c3807f044e 0x1fe17781051126) (w 0x18044d0853b0685 0x184205dc8cf0bfe 0x1c4c32f86b30a3e 0x17343e7873b0e12)) (q (w 0xb5c09d80fe8223 0x1b2c28e866905b6 0x19d424f846d0c82 0x1ae207fc3e30e3a) (w 0x184409f851b0472 0xe341c5807301fe 0xf8c2e6873b0fb6 0x146c24e864081ff))))) (q (q (q (q (w 0x1ab432f89230c22 0x23642f983e301fe 0x17343e787db0222 0x48e2a58a2481ff) (w 0x2019c03311d1 0x49e40980330f9a 0x19ea094c0dd0e19 0x1bc02b813388b2)) (q (w 0xb9410786790412 0xa54173845b02a6 0x186c0df83210bce 0x24c002810e8277) (w 0xc844cf40938242 0x24e0a9845b0126 0x43e0ac856500c9 0x54e0bb818b00dd))) (q (q (w 0x2087c10f04d5 0x97c2c341559216 0xc8446f85f48343 0x6ec2dd81348377) (w 0x43e08787cf102a 0x1dd433c82750a7d 0x43c2f3813b0912 0xa5419080930202)) (q (w 0x6fc23881328127 0x15400283790642 0x208c147410f8a7e 0xf6c17541339026) (w 0x12c415881f30242 0x5843ae84090096 0x203a090c29502b6 0x1724283850900ee)))) (q (q (q (w 0x4841c686b10c96 0x43c3bb830f037e 0xd941ba825f0f9e 0x17a41a383790a7e) (w 0xc842f381330126 0x237c21e875c80ef 0x16fc40585970642 0x24c2f380770c42)) (q (w 0x204c18788d880ef 0x240a049c5290a9a 0x89c372410f861e 0x17bc03f85291252) (w 0xc84002845f07a2 0x26c08d40058b9a 0x13c11280f7133e 0x24c0878233068e))) (q (q (w 0x143bb830f02c2 0xa5419081bf04de 0x1acc32881f1000b 0x14242e487030df6) (w 0x16642dd880f0002 0x13e03b88150376 0x1fe40988230add 0x15443d7404f809e)) (q (w 0x13c27d82128127 0x142cc82b881ef 0x1a0414a8321037e 0x7c438186510d66) (w 0x24a002c5c90df6 0x1ddc087834706a6 0x172438186b3000a 0xa5427d800101ee)))))))) (q (q (q (q (q (q (q (w 0x1fc0278077102a 0x1f3c1398064800b 0x3a41cf4005800a 0x1f3c0c48856809f) (w 0x1de4ef875d0002 0x82a03fc2f705d1 0xb0c03f87cf078a 0x1cec24485e90a12)) (q (w 0x11642f280050f7a 0x1de4078077102a 0x3fa049c3390ad9 0x24c3e782f7069e) (w 0x143de82190eee 0x13ac1b3821681ef 0x17142b3826b0022 0x4613781bf065a))) (q (q (w 0x1f3c000834f021d 0x236438986b30022 0x1ef407b81130606 0x12244e640f7800a) (w 0x97207fc5e5021e 0x170407f875d04e2 0x11642e981bf04de 0x1acc00287bd0606)) (q (w 0x20542e985f10e26 0x112c03b87af01ee 0x143de830308b2 0x46e196857081ff) (w 0x267c40484cb0735 0xbdc07f87770672 0x20542f2811b0f9e 0x143de85d301ee)))) (q (q (q (w 0x1ebc22c844b101e 0x204a03bc54900ee 0xf4a03bc0770a9a 0x177c33c800504de) (w 0x3de2ff86030bba 0x3fe19d80770b72 0x16ec0e686a909e5 0x8ba08dc119101e)) (q (w 0x162c1f58121832e 0x1dc002826f0b06 0x23943ae4133879e 0x1ddc18188308277) (w 0x174c03b812100b6 0x143de80ff1026 0x98a02dc507079e 0x9bc02d858707d6))) (q (q (w 0x20c202dc0770266 0x3fc40985d305de 0x16c08d80050f7a 0x52c1aa405b80ee) (w 0x1d4092805c8243 0x265c11988570056 0xae139832d037e 0x8cc11580750241)) (q (w 0x16c03b802a80bb 0x16e24c850a8057 0x16e02d86a91061 0x1f3c17b834f0221) (w 0x1d402d881480eb 0xbdc2f880770432 0x204c2e9802b0f9e 0xae00287bd01fe))))) (q (q (q (q (w 0x16e472818706ad 0x147424f81170c81 0xb641c683e3089e 0x197435685f305ae) (w 0xe8c34e88590e26 0x174c17b83490326 0x14a408d40758512 0x194c2e440778056)) (q (w 0x160c26d8557102a 0x174c29482730976 0xac03a87cf00ee 0x143de87db0e76) (w 0x1dc1a3826a80ef 0x1cec3ed80750f9e 0x1d601580050f7a 0xac294805d10ad))) (q (q (w 0x1761358273037e 0x1cec02e807f0f9d 0x1d435480050f7a 0x1de181845680bb) (w 0xf2202ec05d0f5d 0x172428e83e30a12 0x192c16b80770be6 0x1abc358865703e2)) (q (w 0xd2414485d30d5a 0x1cec35482e880ef 0x174177832d0f9e 0x143de87af00ea) (w 0x402d881480bb 0x16e137875d0682 0x16ec25983a50099 0x102447288150002)))) (q (q (q (w 0x1d63ae8293080a 0x1bc0a68157095d 0xd1c2e0837b059a 0x1d43c68905102a) (w 0x102414980050f7a 0x1c0c359805d00eb 0x17cc22f83390eee 0x14342e486fb03e2)) (q (w 0x1ef417b85d30fe2 0x7443f140ff800a 0xd1c27a85c103de 0x24142ab84b9102a) (w 0x162c2c3880f0f1a 0x6fc137834100b6 0x1c0c42e86b301fe 0x1fc428685c90df2))) (q (q (w 0xac29480050f7a 0xce43bb805d0526 0xdf4248862081ff 0x1540ed89bc8223) (w 0x242208bc1bf1012 0x1ddc05e89050122 0x2f6149875d022e 0xe2402d80750eed)) (q (w 0x17cc22f80bd01ba 0x1c0c37d86b303e2 0xbdc14985d30b92 0x1fc428680050f7a) (w 0x8cc4cf89a30b2e 0x3fc02e820d04de 0x16e0158529037e 0x78c25d826f03e9)))))) (q (q (q (q (q (w 0x1f3c02d805d037e 0x16c049801080b7 0x3da002c00500ba 0x208c19d802b0a52) (w 0x111a002c0051026 0x461cb839902ee 0xae07d80fd0d9d 0x19fc22886c70909)) (q (w 0xa242ec835b05b2 0x176224875c80b7 0x16443bb40758322 0x7c42f882ef062e) (w 0x283c4a040938a62 0x1c64224875d10da 0x143c585cd0126 0x10ec4058043101e))) (q (q (w 0x24404a842e8127 0xcc4341879d13c6 0x205404988131046 0x202c2e3804300ea) (w 0x112400040758876 0x66a049c0750f9e 0xacc2ff81230a76 0x117406a810c812b)) (q (w 0x48c2fd84930822 0x171c31240bd8b8e 0x3de23a867881ab 0x17f406a848d0fca) (w 0x25419e8325017a 0x208c049881511fe 0x171c14980431026 0x20ba049c43b1016)))) (q (q (q (w 0xdd414840958a12 0x20542e585d30f7a 0x14c404a89710be2 0x1d43e78093061a) (w 0x202c40780050f16 0xf9c1c040758876 0x104406c8679095e 0x10a421589e30b3a)) (q (w 0x123410087e5130a 0x1d7400088150b7e 0x10ec40580430892 0xc0441a409380ea) (w 0x48c3388678812b 0x2f605d85dd0bbe 0x3ec07e840f0145 0x74c0d781a70e12))) (q (q (w 0x118c40a86b70be2 0xe7c1a3832f0eee 0xa242e98189073a 0x17b429887bd0602) (w 0x9e402e84ab01f2 0x1d43d780930f9e 0x1f6c021843b1016 0x12e4002878b0e76)) (q (w 0x17da03ac80f0a12 0x1d43f84093905e 0x28e23780f680eb 0x17a42ff84530245) (w 0x11fa06ac5db0d7e 0x139424481ab0ad6 0x12ec2ed84f10bd2 0x23cc0f184a281b3))))) (q (q (q (q (w 0x5243d78483098e 0x1ddc3de81270082 0xcc419e83250f9e 0x205425d880f05de) (w 0x10603a881301b2 0x1f3c2ee8149024d 0x205402080bd0176 0x204c03a812901b2)) (q (w 0xcc433840419046 0x409186790f9e 0x2f647f85dd0bbe 0x1f3c00080d91029) (w 0x1d405e80bb0662 0x2ee02088231026 0x202c24981230105 0x17a406a83310872))) (q (q (w 0x208c4098075097e 0x12ac3e740bb8176 0x2ec40a80bd8002 0x23fa05dc0410eba) (w 0x1043ae80bb017a 0x5bc3de40419026 0x2ee18b83010eee 0x1f9426b848d0781)) (q (w 0x126426d83e90aaa 0x9e42f684bb097e 0x2f60208075000a 0x143c580bb0081) (w 0x1e2c05e88151232 0x2f6020880f000a 0x3561868919101d 0xddc2b5864500dd)))) (q (q (q (w 0x68c11184e50f7a 0x17c445a85cb0ba6 0x172437d86d903e2 0x205418685310976) (w 0x84c002878b01aa 0x203c05e87cf0082 0x71c020c5f500ea 0x9e420983ee80eb)) (q (w 0x119c23285bb00ea 0x1d64ef875d0082 0x1240e7817d01e9 0x71c1f783a5004a) (w 0x119c23285bb0a8a 0x11942dd80050816 0x277c3ae804108ce 0x143432d407580ea))) (q (q (w 0x204c18680bd8fe2 0x143c585290a8a 0x3de3e780750082 0xf94026898d00b9) (w 0x19b427182490b62 0x16ec0e3851705a2 0x1fc402080f70c12 0x94c201405d80ea)) (q (w 0x1d207bc4e30b06 0x9e407b8529017a 0x18240e3851710ca 0x143c580bb0b76) (w 0x10402e812d1026 0x9f403c81d680bb 0xfd425388cc80f3 0x1e428b817700de))))))) (q (q (q (q (q (q (w 0x1e6020805d102a 0x145c13c80470739 0x1d402e881500f2 0x131437240478082) (w 0x145c14a898d00f3 0x1042dd81c710ea 0x1ef4354807e8177 0x1d7403a873b0176)) (q (w 0x2ee02387cf13be 0x21d416882450dc9 0x16ec0e38517014e 0x1d7405d88130a8a) (w 0xaf403a804113be 0x2ee28b8040814f 0x2f627083e50b01 0x179409b80bb0815))) (q (q (w 0x205402085bb0b52 0x133409d40bb80ba 0x17440a829313be 0x3de02080a70f5e) (w 0x1ef41ba84890c41 0x1ebc2e088310ba6 0x2ec02e8815014e 0x1e2c18681370a52)) (q (w 0x3dc2a28813000a 0x1aa402387cf0082 0x604037400580ea 0x1ebc1a485028083) (w 0x1d74056816d010e 0x26c3de873b0fb6 0x9bc12e40478eee 0x18e40d285170f16)))) (q (q (q (w 0x1f6c1c186c1101e 0x6ca02ec1a30e76 0x23942d687f1092a 0x20543d7805d00e2) (w 0xbc41a783490696 0x259446e801d04ee 0x143cf8917013a 0x17411a82d480e3)) (q (w 0x1b437c87af0cae 0xa0c39d87db0b92 0x259446e801d05e2 0x1e7c3548917013a) (w 0x25dc343405d800a 0x197438c855b0d8a 0x17440a85d905b2 0xe2c1c68073022a))) (q (q (w 0x245c00e809d00e2 0xa0c39d87db11ba 0x143cf827705e2 0x1ad202ec7bd0d76) (w 0x17602e86b10c96 0x16c42cf860b07dd 0x17042fa84e9019e 0xd1c1a781a3102a)) (q (w 0x27041c588dd0f5e 0x172438186b3077e 0x99c2b587f10a1a 0x1e7c178825704f6) (w 0xa038c517000a 0xd3c0a2815f0d92 0x197c32b82f10506 0xe38186b30df2))))) (q (q (q (q (w 0x1ebc03ac34900d9 0x1d74001881504ba 0xefc46e81a313be 0x14342e489110e06) (w 0xa0c39d87db0fe2 0x145c002879f05e2 0x11a001c77700e2 0x204c169833f0b3e)) (q (w 0x23432a85cb0ba6 0x1f6c00080ad102a 0x1e7c3de82830e76 0x1e2c4ef8777000a) (w 0x237417c801d0352 0x1c0c37d8859077e 0x12e42e489110df2 0xa0c001880f0a12))) (q (q (w 0x143cf87bd05e2 0x15ac2c3400380ba 0x42db8036808f 0x12ec3c381230906) (w 0x274423a846f0146 0x17b406c8815024e 0x1a1a02ec0050f3e 0x18540398235043a)) (q (w 0xe2c4e288d31006 0x1c64359867503e2 0x174c17882830e3a 0x3543c54071869e) (w 0x18442ab80ed018e 0xd3c11d87af00e2 0x143cf873b0fb6 0x1c602e88130ba6)))) (q (q (q (w 0x78c2d8807d02d1 0x8ec3d785f50656 0x1744098071102a 0x143cf873b0fb6) (w 0xe3de8003088a 0x1ddc3c5873f0f79 0x176187830d05ee 0x254a038c4411029)) (q (w 0xe203ec1ad060a 0x16ec33b4039813e 0x8400f82ae811b 0x7e413381e6803f) (w 0x240248413074a 0x13da010c1c70b76 0x1ff204fc4bb03c6 0x18d442b407180e2))) (q (q (w 0x13ac44580d6814f 0x27448840ad8b8e 0x7c422b82ab050e 0xc5426a85c90df6) (w 0x18da05dc52f0a56 0x1c0c37d83bf03e2 0xf7c1d783b881ab 0x13642fb8431013a)) (q (w 0x174436c81f11222 0x1bec2c7858d0b9e 0x36618a85c91062 0x3b620481810969) (w 0xed201bc517006d 0x15641e040f7835a 0x1bc26481e1094a 0x3e6232818b02ee)))))) (q (q (q (q (q (w 0x17a07dc4050099 0x12c042858b07ee 0x78c1af40ff8812 0x45631a883c821b) (w 0xe7207bc53101ed 0x22aa08bc6350312 0x2ae30787650156 0x7d208dc46709c5)) (q (w 0x48613484bb03c2 0xd8a092c4090969 0x5e400641278812 0x224c29f837706f2) (w 0x362f38327015e 0x36203ac2f100e9 0x95412040bb8176 0x188406cc3fd0a7e))) (q (q (w 0x12ba094c5970c3a 0xa4430e808101b2 0xe40b240d98b7e 0x6a405d403983e2) (w 0x1c0c1df86370362 0x5d403740bb8b92 0x12c2e1412d830e 0x263a099c1f301ce)) (q (w 0x12c477413793de 0x192415380ee8277 0x1104405414b8b42 0x12c05687f2829b) (w 0x39e0b980e6815b 0x33c163866100dd 0x111c1c885a682b7 0x18d407385670266)))) (q (q (q (w 0x77c31a815a8267 0x7b42e1415b8266 0x4cc07386350096 0x165c2d181368267) (w 0x2260b18088826f 0x39c0ad813301e5 0x12c27582c881cf 0x1752099c0e703d6)) (q (w 0xbc1ff415b90f6 0x18d41e684ea82bf 0x1b520b0c189022e 0x169a0b2c3ff0876) (w 0x77c2ea416986d2 0x52c017816482db 0x5b406981db0196 0x13aa017c0e703be))) (q (q (w 0x18d42008453024a 0x62420b8161022e 0xbe0178169088e 0xbe01780d302b5) (w 0x34c065802702c9 0x496073802f0266 0xfc21b84410159 0x34c07381250332)) (q (w 0x852017c02f0266 0xb242cb83730cda 0x15ac13780cf12fe 0x6e431d82b50486) (w 0x1fc2056c29d03b6 0x18c446d40e78036 0x1f2c07382ef00c2 0x23943fe808d005e))))) (q (q (q (q (w 0x12405683ff053e 0xc1407340618096 0x1ff403081c30f0a 0x23414f879911ca) (w 0x1f2c024804b07fe 0x3fa030c0ad005e 0x3c4057862b030e 0x1ff444c88e50ad6)) (q (w 0x32c3cc830501ce 0x1f2c003808d053e 0x18434f8785005e 0x143428487f70a0e) (w 0x122c1fe896a81ff 0xb443fe81670afe 0x3c409b803101ce 0x15ac3cc80cf060a))) (q (q (w 0x724209802104f6 0x1a7c3c280ff07fe 0x1f2c3fb80ad00c2 0xbc283850d0a12) (w 0xee400d87fc8063 0xa1404583e1116e 0xaa435187b9003e 0x4e418282f900fa)) (q (w 0x1c0c1df8737035a 0x1f62e486fb0db2 0x7d2045c04912f1 0x43fe40e7836a) (w 0xa74092c8e501ff 0x7ec4bd806107fe 0x3742b5806f03be 0x3ba099c02f0f96)))) (q (q (q (w 0x4ce09980cf02ea 0x1fec42e86310441 0x193c30c86f90a52 0x1fdc3c284b910c2) (w 0xffc0e881c90382 0x7f40ca81fb0346 0x39a09bc04b04f6 0x76c03e878504de)) (q (w 0x18407283ff0fee 0x1f2c09b81330092 0x57a072c031005e 0x3ca073c1fd032a) (w 0x39c2b580cf02ea 0xc409b813301ca 0x76c0db81f8819f 0x4472807081cb))) (q (q (w 0x840e281fd04f6 0x1f2c06e80e507fe 0x492072c293005e 0xa4c072804b00c2) (w 0x1f2c06e80cf0f32 0x123429240cf805e 0x37407f88370fe6 0xbc3e580cf0a2e)) (q (w 0x2a415f8772819f 0x18fc48880e58136 0x6c3fe85c1059a 0x2343cc80cb053e) (w 0xc143f8802f0f96 0xbc3e5808d0f32 0x1f43fa879881cf 0xc407387f70196))))))))) (q (q (q (q (q (q (q (q (w 0x39e067802f0f96 0x1f43fb883900c1 0x33c07380cb0062 0x203ec02f0f96) (w 0x1ff403e8799011a 0x374073804b11ca 0x33c14f802f0f96 0x1bc02580f080fb)) (q (w 0xb3404c81df02a2 0x21d42cb859d0cc6 0x32c14f80b1037e 0x39448b87b88133) (w 0x39601787cb0cce 0x133c41c80610d3d 0x1fc407287fd0002 0xefc01787cb01ba))) (q (q (w 0x2643cc85c90e06 0xc4067807d0f0a 0x1f60c380f280c3 0x1f204cc14d0fe5) (w 0x10c0a7407d8096 0x34c4ae85050b66 0xb1443e40cf8132 0x34c4b48513030e)) (q (w 0x39604c80cf0b8e 0x1bc0ac80431281 0x227c0ef81e300fa 0x26406980e512ce) (w 0xbcc15340cf819e 0x23941fe85b10592 0x78c47980cf084a 0x122423784b081cb)))) (q (q (q (w 0x18d40a9839c81cf 0x144144808881e3 0x18ac111405180a6 0x226315829080a7) (w 0x12c2029c5e700a5 0x3fe31683f502a6 0x5fa008c6350021 0x11043c540e381c6)) (q (w 0x119c23284e6824b 0x49609287848267 0x140c1a384470729 0x4e62218000826f) (w 0x1dc22783e30cdd 0x17c42f98143011e 0x174c17b819305b2 0xb0435781f10cae))) (q (q (w 0xd2414486ad10b2 0x52e1a88a1c80ef 0xaa020c1710081 0xbfc2ec896102c6) (w 0x20c22385828057 0x139425f84990976 0x10a42d580888107 0x2520a6c5bf091a)) (q (w 0x2842de40958a62 0x53e19a81248143 0x4920a8c2470c3d 0x9cc092415b8636) (w 0x1a340f184fe82bf 0x179c29f862682c3 0xa241ac88d282cb 0x1e8c287879882cf))))) (q (q (q (q (w 0x1e64220879e82d3 0x5be4ef874c82db 0x4fc29a844d0d99 0x248c47383d1071a) (w 0xc341a985cd0cb6 0x1c0c35986f90cbe 0x1b0a09fc6fb03e2 0x191c22b852d1372)) (q (w 0x96c18689270d92 0x1444165417391c2 0x31e06388f303c6 0x1cc20bac5110aa1) (w 0x7620bbc7c708f2 0x4920bbc17708ea 0x110c405417f8386 0x4c1d441818ebe))) (q (q (w 0xe020c8c0150016 0x11c40bb419388a6 0x36624680d882ef 0x17a20cac5490249) (w 0x2f20cbc62b091a 0x1c2407040bd8a8e 0x66635386570af6 0xb5c40182350d0d)) (q (w 0xe344e080730332 0xd2417b85d300ee 0x121c25740778512 0x696002879e8337) (w 0x29e0c480a70249 0x246079809101e9 0x4920d3c2290249 0x33407741ab8412)))) (q (q (q (w 0x6be17a8124819b 0x4de06080d1026d 0x4920d9c5bf0b49 0xc9c09241b78672) (w 0x6ee19981248373 0x4920dfc1bf0249 0x9b409241c384de 0x6d60da8124838b)) (q (w 0x4920e0c1c10249 0xca409241c98642 0x7362a681248397 0xd120e7c53d0249) (w 0x8cc09241d38432 0x15e02b812483ab 0x4920ecc22d0249 0x8642aa405980b2))) (q (q (w 0x77e107812483b7 0x49202fc21900bd 0x226c092405580aa 0x7b6490812483d7) (w 0x4920f7c25f0249 0x1c8c09241f984fe 0x80e385812483f7 0x492104c8570249)) (q (w 0x2524092420b8d16 0x83e1138124841b 0x492109c2191395 0xe24092421593b2) (w 0x4060808124842f 0x492075c0eb0249 0x864059421d8966 0x8861a081248167)))))) (q (q (q (q (q (w 0x492111c9bf0249 0x864176400f801e 0x87e10f8124844b 0x492108c2110249) (w 0x1940924207840e 0x36006812480cb 0x2aa0d0c1a10249 0x22c09240ab8432)) (q (w 0x1cb401787328117 0x110c3f841258e3e 0x110c40942198eae 0x62c21142278eca) (w 0x12041ea422986c6 0x8ae1c38281051a 0xb8a04fc8f3013d 0x78428a422d880a))) (q (q (w 0x1704088422f8992 0x18c40e680828223 0x68620281a08107 0x1324308834701e1) (w 0x3d2119c5cd0aae 0x8d605c80f58092 0x20a11cc19509e5 0x15c0ea40838bb6)) (q (w 0x424037820303de 0xb9417381ab0216 0x11342f540578546 0x23642e686111246) (w 0x18d411480108213 0x42e0c583cc8023 0x66a0c1c18311d9 0x6ec476419b88de)))) (q (q (q (w 0x75618388ec8377 0x80e0af814f073d 0x246025809101b5 0x16f206dc17d11d9) (w 0x10ec3e542298152 0x90609c87408477 0x14431c83b70045 0x107406488ed0cca)) (q (w 0x58c3fd808f0286 0x1ee42ec83fb05b2 0x1f40798363008a 0x1a5c39086570182) (w 0x221c1a382ef0d22 0x1eb408b839f0502 0x1f5c39b802f04f2 0x37421b84410312))) (q (q (w 0x5740b94023835a 0x1ab412c838d021e 0xc3c34e885903e2 0x1b1c21b8484808b) (w 0x7040d340518dd2 0x9c34d408f83de 0x3d2013c59f0b62 0x203a05ac17d016a)) (q (w 0x5da064c35d012e 0x81c0fc40f38226 0xffa07ac387012e 0xa8405a86e50882) (w 0xdac36a40b58546 0x43e1d583a9086e 0xe20a1c23b0fa1 0x11d44ea40399052))))) (q (q (q (q (w 0x6cc031415d88de 0x8c2031c6310bb6 0x1034037859b0b2e 0x176c31884a10812) (w 0x124402384910a76 0x11e29d85610c62 0x134c0b1c0030f9d 0x18742d1852705ba)) (q (w 0x14ec02386230b6a 0x5ce2b086310bb6 0x18c0b984350031 0x168c29382dd02c6) (w 0x14ec31185b50c3a 0x176c31880470ac2 0x18c08584ec80c7 0x158431880470c46))) (q (q (w 0xde2db8036808f 0x188c2cb85771121 0x202a031c5db0c42 0x10ec22080a301b2) (w 0x18c44ef84df0032 0x221200cc0470bb6 0x123424489d50876 0x66023801901b3)) (q (w 0x16fc36a410b8a96 0x2c0098437021e 0x11bc005c0a3002a 0x204094840c8027) (w 0x42c2ed8631095e 0x15a40a88586802b 0x123409680c4821f 0x246c1f68015021e)))) (q (q (q (w 0x42c00c8475080a 0x250a00ac5db0c62 0x124423e401984d2 0x18c420680630b2e) (w 0x5420484ed0bb6 0x42c22180a28217 0x1104442410f808e 0x11c23a80a30253)) (q (w 0x5400c815301ce 0x12d426f810f0c62 0x137c087801902a6 0x1982087c0150c62) (w 0x111c03785870c36 0x6408780ff0922 0x57200cc631002a 0x11d40054151886e))) (q (q (w 0x11c31880e70032 0x2e00a810f0312 0x13b4051808902a1 0x176c00584090216) (w 0x4a005c015008e 0x4e005854b008e 0x18c407f867300c5 0x152c06c8013002a)) (q (w 0x48a005c0470016 0x19e2009c54b0252 0x137a00ac8850882 0xf5c08b801993be) (w 0x9e42c585870976 0x4c20286310016 0x130c01b4013802a 0x265201bc53b079e))))))) (q (q (q (q (q (q (w 0x11e3188479066e 0x64031c189073d 0x23aa044c63104f2 0x28e2ce8597091e) (w 0x2fa06cc03b007d 0x34c10080ef12d2 0xecc01540e78b8e 0x1a4434b865710a2)) (q (w 0x12e406f82f90a66 0x1ebc1ac8037101e 0x1f6c3de87f10506 0x118428c879f0e76) (w 0x1fda015c53b0bba 0x1e640548023006e 0x14ec2ee84610882 0x118402180e70056))) (q (q (w 0x364476853b0bba 0xbbc00580710c62 0x11c044814f063e 0x4c2eb81890026) (w 0xdc44240138032 0xa2c2c587f7080a 0x141c318850d0a12 0x2212011c2790026)) (q (w 0x1014355802b8a1e 0x141c318858b07f2 0x8c2eb82790026 0x152c0158754808f) (w 0x4c01185d7008e 0x8e09685948027 0x1c2015c1350f9d 0xac009800b0482)))) (q (q (q (w 0xae00580710026 0x1c401980370291 0x4c01586310016 0x37421e81808027) (w 0x43a080048057 0x11bc00580710066 0x1201bc0130c62 0xde01b86310886)) (q (w 0x12bc0a380810319 0x177c208845d0c62 0x374009846f090e 0x15f42cd84a2808f) (w 0x13240f286030c02 0x10a4020811f0086 0x171c31884af095a 0x121c2ef841108ba))) (q (q (w 0x106023801308de 0x171c02088f709bd 0x10600984870822 0x11bc01980010285) (w 0x2c03886310026 0x10401540478082 0x121c45c402b808e 0x1bc421e88ed0302)) (q (w 0x3743cf87af06a6 0x148400081390006 0xcc0058071006e 0xac318801308de) (w 0x6240cd80d88003 0x6431880130002 0x277c01787568003 0xbf407188268007))))) (q (q (q (q (w 0xe43f8400b8502 0x4e3eb87370626 0xf44427841f0fe1 0xc3d686fb03e2) (w 0xae2e48703077e 0x3d41b189f1092d 0x23b40bd8223041e 0x1ee40ad802b062a)) (q (w 0xc3d680130016 0x216432b865f077e 0x172437c87030df6 0x277c3ab87d70e6e) (w 0x1d5c0c481ae8007 0x13bc02d400b93be 0x8f41708407084e 0xd64303899b028a))) (q (q (w 0x1e6400587f08027 0x954247806e8017 0x23b43f984af01da 0x10dc31a8115022e) (w 0x277c3ab87f10d2a 0x624294827908be 0x141c2e683d111b2 0x277c3ab83130006)) (q (w 0x1ee418e81368057 0x62400987f301de 0x1a5421f843711da 0xefc427809b0fe2) (w 0x1c4c42c86570cbe 0x2c189802b0e12 0x17344ef87570502 0x42001c7990006)))) (q (q (q (w 0x43fd400b8632 0x132412884a48023 0x9e431a80628027 0xce24680708057) (w 0x55201bc62b00e1 0x694315807113be 0x1063cf81c9052a 0x33a023c0011025)) (q (w 0x16e26f8035806a 0x1ef4036813f0081 0x1ebc03f83530b92 0x11c3ed873b00b6) (w 0x2342dd80788083 0x13ca02dc79f038e 0x16c01084130afe 0x1e7c0d285bb038e))) (q (q (w 0x8dc0c783dc80b7 0x1cc043801d027a 0x213c49885031106 0xefc34988e7071a) (w 0x98200ec3530d66 0xa04441814b09de 0x18e2e683530c22 0x18c24e80450c81)) (q (w 0xf8c084851b089a 0x261c2f986111246 0xd4c00e87130e3a 0xc4063401d8b9a) (w 0xc416740458e3a 0x95c20986e50196 0x11435980ad0716 0x141c02d801d0f5e)))))) (q (q (q (q (q (w 0x173439d87db099e 0xc40ba4045808e 0x743d78045068e 0x133c02387db0e76) (w 0x137c020850700b6 0xc2402e879e803b 0xc44ef801c8063 0xdc00ec135008e)) (q (w 0x26c3904031834a 0x3c37240418182 0x198c033804b0416 0x3e25f81e301ca) (w 0x1b43de834700a5 0x20c40989dd00fe 0x1c43ed873b070e 0x18ac0d24045803a))) (q (q (w 0x1fc42878045008f 0x74038800f0f5e 0x3e4ef875d101e 0x7340e5834700ad) (w 0x2ec183881300da 0x7c42f3800d11da 0x172403a86fb0f7a 0x7403887db0e76)) (q (w 0x340ea882a808b 0x1d402287bd0346 0x7403887db0e76 0x3600e8071008e) (w 0xa7c065807d11c9 0x74038800d0f5e 0x534405400d8a12 0x79c3f882510876)))) (q (q (q (w 0x70404581f309f2 0x1160e186e50092 0x8c05f862b0009 0x26004801d00e2) (w 0x83c3cf80750f79 0x14e3ed873b042e 0x1c41c3862b02c5 0x67c0b24057803a)) (q (w 0x1a408e83770ad2 0x10ec40585bf0012 0x14c02b85e70542 0x1ebc02281b50fe2) (w 0x74038800d006a 0x277c3ae800f0a12 0x271c1544009901e 0xd42fa400d855e))) (q (q (w 0x204c30c81a4801f 0x7403880010c56 0x1b201ac009101e 0x6941a383050232) (w 0x1f6c39d862909e2 0x3c3d7880f0012 0x3da007c01d00e2 0x203c409830d0232)) (q (w 0x1c40238009001e 0x1612004c035003a 0x46c28083e503d2 0x185c1c784650a8e) (w 0x179c2f281630cf2 0x1c41c385990bc6 0xf02007c009003a 0x1c400484dd032e))))) (q (q (q (q (w 0x23b2007c00f003a 0xa4401f40358372 0x15c2f3806d068e 0xc43ed862b13ba) (w 0x1c41c380010e76 0x3c3f8850d003a 0x12241168678801f 0x1bbc08886210ad6)) (q (w 0x17041ba85170c56 0x15c2f3800f0f5e 0x26004801d00e2 0x214a007c3db03b1) (w 0x38416b87130436 0xd2414481991386 0x10fc004401d8ba6 0x29404e86ce8063))) (q (q (w 0x5c02c808e807f 0x11e1848226808b 0x40410a81030089 0xbbc1e783d903be) (w 0x2d41848305041e 0x1f7418388ed008e 0xf9c3e34045870e 0x7140978085020e)) (q (w 0x15402581ed02f2 0x23a029c20f13e6 0x5c03780590356 0x5e10781050206) (w 0x5c075803101e5 0x27cc05a804500a6 0xe1c3ee820f008e 0x23b4184830505de)))) (q (q (q (w 0xf0200bc001060e 0xc60678541084a 0x1f3a022c0010fa9 0x6c00440478012) (w 0x6e01782648013 0x2b2029c1c30441 0x173430840558a2e 0x8628b802080af)) (q (w 0x28ba02cc03102c1 0xc4c01c405b8b76 0x17605582388073 0x1c2031c5e700e1) (w 0x178c03840678b7e 0x1ce2f2807080db 0x1c203ac4bf00e1 0x186c03840798c5a))) (q (q (w 0x21624c80708107 0x1c2043c56100e1 0xdb403840898ad2 0x2761b78070811f) (w 0x1c2052c37900e1 0x124403840ab86ee 0x2d63118070815b 0x1c205dc62100e1)) (q (w 0x182420040718c3a 0x30630483c2817f 0x23b2063c6090709 0x2dc47640cb820a) (w 0x2be05788ec816f 0x23b206cc32f11d9 0x5ec47640df863a 0x38e09588ec81c3)))))))) (q (q (q (q (q (q (q (w 0x23b2072c47111d9 0x5c447640e788ee 0x3b60db88ec81d7 0x17a079c13111d9) (w 0x44c0e9405f8226 0x204075806e81eb 0x32c0804081895e 0x386070839e81d7)) (q (w 0x64424d40f784f2 0x1d42d4807300da 0x7f4204803c81ff 0x23c03741018b12) (w 0x3641cf408f813a 0x76c0df41038306 0xeb40b54105838e 0x16ec0fe88750092))) (q (q (w 0x2dc0c98934820f 0x15dc2ba83808213 0x42c0ab80ee8217 0x7ac025806f0212) (w 0x15d42b983f30002 0x7d2025c12d0aee 0x40258253020a 0x15e4291857307e6)) (q (w 0x3be26980048097 0x2212025c5750096 0x4b4220838108a6 0x41408341098112) (w 0x15e429185730002 0x148c000804b03b6 0x15d4077404b87e6 0xc2c0ca404b8096)))) (q (q (q (w 0x402077c1350012 0x7f42dd81330052 0x82408281db020e 0x162449a84a907b2) (w 0xfcc00082790206 0x42e25d86350096 0x71c0eb871b0201 0x16ec31a82790a2e)) (q (w 0x173434c85c88203 0x4460008226821f 0x444080823f021d 0x42c025852908be) (w 0x41428b81068097 0x24d400083d9044a 0xfcc00082790206 0x12e02580a70c6a))) (q (q (w 0x1c2080c4411025 0x1fea038c03300ce 0x23c05a41018202 0xcc1c085770812) (w 0x1d7440580470312 0xdc4ef843b0882 0x1cc0368884820b 0x148c2bb8108820f)) (q (w 0x10dc26987f300e2 0xfcc08387f1006e 0x19c2144105820a 0x612083c1910066) (w 0x3d402f83630812 0x426000810080bf 0x1f2c085c30f0011 0x1eb451887990096))))) (q (q (q (q (w 0x10dc3f9855f01a6 0x41408485cd0882 0x64072845508a6 0x43e000881301a7) (w 0x203c2af822f0281 0x1434287880b097a 0xe0420487f10876 0x11c18a81890cb6)) (q (w 0x6408780d3034a 0x115422981050a52 0x18d429040d381ca 0x41407280ef01a6) (w 0x221429c813481a7 0x43e02384410f96 0x5a4064809f0455 0x5429c81cf047e))) (q (q (w 0xe1c00089350096 0x1c3c32585c9021e 0x14a422f85cd0bde 0x561f9810501a6) (w 0x402001c0030f59 0x20a00ac001002a 0xe042c38453017e 0x1c41e04015802a)) (q (w 0x110c023404b8936 0x2fe01980ba813f 0x289a05bc0b70561 0xf3403740ad815a) (w 0x20c25840c9825a 0x5600a84b48107 0x29612a80a500dd 0x1b6036808700e1)))) (q (q (q (w 0x83408380d10341 0x1c42d58073085a 0x1b6036803300ce 0x1ce235852f0125) (w 0x1b3c01f82871221 0x6a40d8845712be 0x1cc37d80d503e2 0x106426c403f8b92)) (q (w 0x21e47d81d880e7 0x2ea01fc315007d 0x19c0318071014a 0x3b405b40638066) (w 0xec0234071837e 0x2960c383cc8127 0x1cdc3eb80770f71 0x29403184410f5a))) (q (q (w 0x10940678033008e 0x2b203bc093006e 0x224042806f0086 0xdc019806d014a) (w 0x137c290809300ee 0xe8a036c0470886 0x1fc2e987130a12 0x1eb439b87b9012a)) (q (w 0xdc0528063061a 0xcc290819d0882 0xc8c01d8425019e 0x11c269806d008e) (w 0xcc062403b8002 0x1e4204801480c7 0x23c0c5809d088e 0x24200ac03b0066)))))) (q (q (q (q (q (w 0x38c040406d8316 0x1e41e6406f8046 0x5401d808f0316 0x1960af8064802b) (w 0x22403c80630169 0xec13c80f1022e 0x19c05f4015802a 0x30c03684de8077)) (q (w 0x1f2031c7b31036 0x3aa020c0230082 0xbbc07b406d8546 0x6ec0af80e080ef) (w 0xabc210804680fb 0x1c4c1df81ad069a 0x6741898015111e 0x7c210800c80ff))) (q (q (w 0x1c4c1df834d055e 0x223c38786db0742 0x14c40d68313002a 0xe1c092800d833a) (w 0xefc48980dd00fe 0x6b4189888f0e26 0x3200fc19d002a 0x42400f89df0e3e)) (q (w 0x3400087a4801b 0xc340158794803f 0x540b4865b05de 0x340b7819d0a62) (w 0x143c008400d803e 0xd840208062803f 0x3d408b834706c6 0xac13c80010f66)))) (q (q (q (w 0x1140068311005e 0x11a020c015026a 0x223c38983bf0452 0x18e00a819d0622) (w 0x8cc08b81270b11 0xac13c84bb01ea 0x1c2432f80630c6a 0x1042f6862f111e)) (q (w 0x34188819d002a 0x1d3a03fc1110083 0xeec0508957021a 0xefc4898063035a) (w 0x1fc317888f0e26 0x540d683110082 0x1722020c00d033a 0x223c387864b02d2))) (q (q (w 0x5400087a5062e 0x360068041033a 0x10605c80b107fd 0x18e00286331025) (w 0x18c03fc0010645 0x5409a8045001a 0x11c120801480c7 0x142403986588103)) (q (w 0x3f4028855d0972 0xb640a2823d040a 0x1ee43d6828902ce 0x173429889b50882) (w 0x15c38786db0cae 0x223c384865f1246 0x540ce8063062e 0xbc08b8347034a))))) (q (q (q (q (w 0x9e4081800b054a 0x1d84040800d0c6a 0x18d400682a5034a 0x11c028c4430102) (w 0xa9402881a480af 0x3602b8635001a 0x8d402080cd07fd 0x93c06040418fe6)) (q (w 0x15e319820280a3 0x1eca031c09f09bd 0x1e92039c18900ae 0x220a02bc18900ae) (w 0x7ec1a383630276 0x68c42c895702be 0xab437c82ef05f6 0x2a40c485c900d6))) (q (q (w 0x34040802f00e6 0x340ce8057003e 0x20144ab401f8102 0x1bec31a81f10422) (w 0x7c040800d0b92 0x340d7816880af 0x20400f80570312 0x134c040800d014e)) (q (w 0x20431a8004803f 0x46401f4005803e 0x1cec0ce80050f3e 0x7c00088130fb6) (w 0x7e03884d2800b 0xe7a01fc005001a 0x340dd815f0c6a 0x1ae00280578306)))) (q (q (q (w 0x11600a8135008a 0x21bc0fc80db09a5 0x1ac3ca8005001a 0x54022803f026a) (w 0x1402b8046801b 0x23cc02c4005801a 0x16ec002400d800a 0xfe0e38004802b)) (q (w 0x12022c5170009 0x139c0024057832a 0x1ae485800480b3 0x12038c8a90009) (w 0x9400240738f56 0x20627e8004804b 0x12044c1bd0009 0x263c00240918b5e))) (q (q (w 0x25643280048127 0x1204ec3ef0009 0x874002405b80b6 0x14e0298004813f) (w 0x12050c1d70009 0xaec00240a589e6 0x2a62338004814f 0x12058c5410009)) (q (w 0x104c00240b58d1a 0x2360468004816f 0x1205cc0f90009 0x2f400240218042) (w 0x17602e80048177 0x1202ac0550009 0x5fc00240bd843e 0x3061168004817f))))))) (q (q (q (q (w 0x12061c22f0009 0xc400240c58866 0x9e01380048063 0x12066c16b0009) (w 0xfc0524005875a 0x2f405b804c814b 0x21a067c4bb02be 0x33c0fa83f1079e)) (q (w 0x12ec05f815f017a 0x29600a80a4810f 0x22414c8025074d 0x9600a806b00e2) (w 0x6200bc0170011 0x1ba035c0df0056 0x12f406180c702b2 0x31c05183c080df))) (q (q (w 0x27404981e10936 0x7ec2ba808b014e 0x57c05f81bb00fa 0x60c25d80a9010e) (w 0x68c090802280fb 0xf2c41383c70136 0x1ef41ac843b1016 0x1cc25d87af0fe2)) (q (w 0x564257402380fa 0x1bc1e08013018e 0x18d40158279073a 0x8c04b81830976) (w 0x640b68109070e 0x92c004401380d6 0x5b400b87408047 0x12a009c013008e)))) (q (q (w 0x1d40548085006e 0xdc05d80fe8097 0x12c2cc80a9010a 0x4e25d80130097) (w 0x1ae07280e70e85 0x18d402b8065010d 0x28c420d40658bea 0x2dc02f406f8b9a)) (q (w 0x9e4060802b022e 0x1942fa805f8c6a 0x5b400984bb00de 0x11c51887a880cb) (w 0x5c00985cd00ca 0x9c10102da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,253),(1,7121262966548638703688),(2,15234908292),(4,8523358268),(5,12953542837),(6,16376062054),(7,584362711161498060632718368812),(8,1015880),(9,1135007173736128614),(10,2007221),(11,8523358261),(12,152),(13,127556302332079),(14,435612939779102526912097436995129646096390),(15,99511506927644),(16,99516071059559),(17,1135009372759384129),(18,1044943428063248565),(19,127555362431109),(21,12953551001),(23,12953510041),(24,12282175590),(25,14967038078),(26,103916398542876),(27,2105470),(28,126035128763685774618370054),(29,1153058957990281342),(30,83572548509828),(31,1482917),(32,6678451025793690288200),(33,1630311),(34,233),(35,1572948),(37,15570288742),(38,13691822212),(39,9445602263833278324873),(40,1076488965278654567),(41,17181573164),(42,12282257561),(43,1941548),(44,1099005867595432100),(45,8560307167083258855588),(46,604164309705121707127117938712),(47,76170886794265533635469341),(48,100615582441544),(49,1573016),(51,16577650814),(53,1053963820919586844),(54,8670816494187637473308),(56,12617949332),(59,1153027617747083292),(60,17248559230),(61,127554490237073),(63,1015893),(64,1107976778872406118),(65,77380070989909780396769406),(69,1044931880841945132),(70,12147957907),(71,106115691053182),(72,129757943062724),(74,12953493670),(76,1753174),(78,1099005867595169924),(79,1605676),(80,12148146312),(82,15839174758),(84,1859686),(85,105015911243902),(86,968382782207369342),(87,84122639949852),(88,13289054310),(89,1135012671696379949),(90,12282126438),(91,127555161235589),(92,12953329766),(95,1351724),(96,140753059291312),(98,140753327751361),(100,1153043562075766937),(101,102814740275228),(102,1044959370511941764),(107,7932969247040450445456),(108,106115557138460),(109,10805780508),(111,106115557187612),(116,10805747849),(119,130300651249693),(120,106115624206510),(121,8117414157133414563868),(125,14027366532),(130,15906611326),(132,124),(133,69827377504285),(182,1474612),(196,12953329817),(210,17180557364),(225,1450028),(236,8707655929794820931628),(238,106115020120166),(241,12282290278),(255,14361993288),(265,1135012663307706413),(268,1245256),(467,108312768168068),(472,15237978994261218517047),(480,1753287),(504,1613965),(516,1712273),(603,10201243720),(605,1908838),(656,1572928),(794,2105537),(813,572025879401398332),(848,572014331240570918),(906,12215058486),(928,12885598272),(1131,140750441922720),(1145,16577388646),(1237,1245271),(1263,25)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x4c025c4bb0095 0x9606c80248027 0x19602380090e81 0xbbc059829500b5) (w 0xfc25d80a900ca 0x1640128047003e 0x5401f80a90976 0x18d40d2401f8026)) (q (w 0x12da02dc2a5008e 0x1f2c0ee80b90082 0x42c02d84370882 0x33401480a08083) (w 0x2a425d805904f2 0x7a014c015007e 0x2200fc0130082 0x943ea844300ba))) (q (q (w 0xfc05484bb00b2 0x1f52004c813002a 0x7c004802901de 0x40258013014a) (w 0x17c06f802a8013 0x2d4040807a8027 0x6c1e0859f01ae 0x78c25d80b1001a)) (q (w 0x36031800911e6 0x6e3d2810b0f29 0x2600480310019 0x15c0fa83f1001d) (w 0x11413c80bf013e 0x3600c802f0012 0x1be429480910761 0x1ef43d785c90cb6)))) (q (q (q (w 0x24001850d0882 0x2dc060804d0212 0x11413c802f0026 0x18d403b86350002) (w 0x4022805e8027 0x3400c80990026 0xa009c9ab001b 0x42001c02f0876)) (q (w 0x3400980030876 0x162408280828007 0x1e40478409018a 0x11446b800d84f2) (w 0x322008c18900f2 0xc0084013815a 0x16ac01d40038032 0x4601980670852))) (q (q (w 0x84002c0050139 0x23401f8015008a 0xa00fc0090006 0x1a843a8400b8016) (w 0xc04a81d113be 0x2410c850d0016 0x1c2005c01f0e2a 0x32012c003009e)) (q (w 0xc05080250726 0xada006c07904f2 0x1a4074803d004e 0x28400680f1073a) (w 0x5401f804504f2 0x7c00580790006 0xc01780188007 0x2403087ac8007))))) (q (q (q (w 0xc023400b8032 0xb400781f6801b 0x6400480bf0092 0x7641e78050801f) (w 0xdc00483f1009a 0x3c07d80530b0a 0x11405f81c3013e 0x22c1d3400f80ae)) (q (w 0x1140e1809f00aa 0x1482007c00f0032 0x2ac3dc401f8006 0x7401980110026) (w 0x1abc34e81ff0016 0x5c01b80390882 0x2400680190086 0x3422087368017))) (q (q (w 0x2c22087d68023 0x84c03f800d0022 0x7c005c003001a 0x36000800f02da) (w 0x3ca005c00b02d9 0x1b406d80af00d6 0x8c00d80350196 0xe0018019002e)) (q (w 0xdc04f80fb00a5 0x7c00680070006 0x6000801f0016 0x22001c08d0031) (w 0x11400280190042 0x400a8003007e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h44 h56 h58 h59 h60 h64 h84 h92 h100 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4115 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1025,(R u101 (R u71 Z1999 71) 101),Z3207⟩,⟨(R u71 Z369 71),(R u57 Z1239 57),(R Z2381 u106 106),Z3506⟩,⟨(R Z625 u5 5),Z1509,Z2644,Z3862⟩,⟨Z799,Z1603,(R u120 Z2906 120),Z4002⟩⟩,⟨⟨(R u1 Z45 1),Z1089,(R u44 Z2132 44),Z3260⟩,⟨Z452,(R u121 Z1279 121),Z2463,Z3579⟩,⟨Z685,Z1531,(R u37 Z2716 37),Z3896⟩,⟨Z859,(R u37 (R u1 Z1666 1) 37),(R u121 Z2935 121),Z4026⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1149 7),(R u60 (R u44 Z2237 44) 60),Z3324⟩,⟨Z493,(R (R Z1364 u28 28) u59 59),(R u121 Z2516 121),Z3665⟩,⟨(R u7 Z714 7),Z1547,Z2786,Z3926⟩,⟨(R u84 Z902 84),(R Z1813 u100 100),(R u121 Z3038 121),Z4058⟩⟩,⟨⟨(R u7 Z314 7),Z1210,Z2335,Z3412⟩,⟨(R u44 Z553 44),Z1493,Z2588,Z3810⟩,⟨Z770,Z1581,(R u120 Z2834 120),Z3953⟩,⟨(R u84 Z950 84),(R u37 Z1911 37),(R u121 Z3138 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4129,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1051,(R u120 Z2057 120),Z3211⟩,⟨(R u1 Z392 1),(R u57 Z1248 57),Z2411,Z3547⟩,⟨Z637,Z1513,(R u60 Z2649 60),Z3873⟩,⟨Z803,Z1614,(R u120 Z2910 120),Z4007⟩⟩,⟨⟨(R u65 Z65 65),Z1123,(R Z2217 u108 108),(R u120 Z3292 120)⟩,⟨Z459,(R (R Z1310 u28 28) u58 58),Z2476,Z3596⟩,⟨Z696,Z1535,Z2753,Z3903⟩,⟨Z873,(R u101 (R u65 Z1698 65) 101),(R u121 Z2939 121),Z4035⟩⟩,⟨⟨(R u84 Z181 84),(R u71 Z1165 71),(R u60 (R u44 Z2243 44) 60),Z3331⟩,⟨Z515,(R Z1388 u92 92),(R u121 Z2529 121),Z3710⟩,⟨(R u71 Z736 71),Z1554,(R u120 Z2792 120),Z3939⟩,⟨(R u84 Z906 84),(R u37 (R Z1888 u5 5) 37),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z4066⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1217 120),Z2348,Z3441⟩,⟨Z583,Z1497,Z2592,Z3824⟩,⟨Z778,Z1585,(R u120 Z2841 120),Z3962⟩,⟨(R u84 Z997 84),(R u101 Z1934 101),(R u121 Z3149 121),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4135 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1060,(R u121 Z2102 121),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u65 Z415 65),(R u57 Z1254 57),Z2418,Z3563⟩,⟨(R Z651 u69 69),Z1517,(R u120 Z2674 120),Z3877⟩,⟨(R u1 Z817 1),Z1634,(R u57 Z2927 57),Z4016⟩⟩,⟨⟨(R u65 Z70 65),Z1127,(R Z2221 u108 108),(R u120 Z3304 120)⟩,⟨Z469,(R Z1335 u92 92),Z2485,Z3616⟩,⟨Z701,Z1539,Z2771,Z3908⟩,⟨Z884,Z1726,(R u121 Z2943 121),Z4043⟩⟩,⟨⟨Z261,(R u71 Z1172 71),(R u37 Z2291 37),Z3339⟩,⟨Z526,(R Z1392 u92 92),Z2542,Z3754⟩,⟨(R u71 Z745 71),Z1558,Z2797,Z3944⟩,⟨Z917,(R u101 Z1895 101),(R u57 Z3111 57),Z4071⟩⟩,⟨⟨Z334,Z1222,Z2359,Z3458⟩,⟨(R (R Z596 u92 92) u108 108),Z1501,Z2607,Z3835⟩,⟨Z788,Z1590,Z2858,Z3967⟩,⟨(R u84 Z1012 84),(R u101 Z1938 101),(R (R Z3180 u58 58) u64 64),(R (R Z4105 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4142,Z35,Z35⟩,Z1076,(R u44 Z2119 44),Z3255⟩,⟨Z436,(R u121 Z1271 121),Z2434,Z3570⟩,⟨Z665,Z1527,Z2700,Z3882⟩,⟨(R u65 Z845 65),(R Z1655 u92 92),(R u121 Z2931 121),(R Z4022 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1139 7),(R u60 (R u44 Z2229 44) 60),Z3319⟩,⟨Z480,Z1339,(R u57 Z2490 57),Z3644⟩,⟨Z705,Z1543,(R u120 Z2780 120),(R Z3916 u100 100)⟩,⟨(R u84 Z894 84),Z1734,(R u121 Z2979 121),(R Z4053 u100 100)⟩⟩,⟨⟨Z290,Z1184,(R u101 Z2311 101),Z3385⟩,⟨Z540,Z1470,(R Z2562 u58 58),Z3776⟩,⟨(R u71 Z751 71),Z1566,Z2817,Z3949⟩,⟨(R u84 Z944 84),(R u101 Z1901 101),(R u57 Z3118 57),(R Z4080 u100 100)⟩⟩,⟨⟨(R u71 Z365 71),(R u120 (R u84 Z1226 84) 120),Z2371,Z3488⟩,⟨Z602,Z1505,Z2630,Z3858⟩,⟨Z795,Z1595,(R u120 Z2889 120),Z3978⟩,⟨(R (R u84 Z1020 84) u92 92),(R u37 (R u7 Z1973 7) 37),Z3188,(R Z4109 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4119,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,(R u101 (R u71 Z2000 71) 101),Z3208⟩,⟨(R u71 Z370 71),(R u57 Z1242 57),Z2382,Z3519⟩,⟨Z628,Z1510,Z2645,Z3864⟩,⟨Z800,Z1604,(R u120 Z2907 120),Z4004⟩⟩,⟨⟨Z61,Z1105,(R Z2142 u58 58),Z3261⟩,⟨Z456,(R u121 Z1280 121),Z2464,Z3589⟩,⟨Z687,Z1532,(R u101 Z2729 101),Z3898⟩,⟨Z864,(R u37 (R u1 Z1677 1) 37),(R u121 Z2936 121),Z4028⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1158 71),(R u60 (R u44 Z2239 44) 60),Z3325⟩,⟨Z503,(R (R Z1366 u28 28) u59 59),(R u121 Z2519 121),Z3666⟩,⟨(R u7 Z716 7),Z1550,Z2788,Z3928⟩,⟨(R u84 Z903 84),(R Z1814 u100 100),(R u121 Z3039 121),Z4059⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1212 120),Z2339,Z3422⟩,⟨Z573,Z1494,Z2589,Z3817⟩,⟨Z772,Z1582,(R u120 Z2836 120),Z3954⟩,⟨(R u84 Z952 84),(R u37 Z1913 37),(R u121 Z3142 121),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4132 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1053,Z2064,Z3225⟩,⟨(R u1 Z395 1),(R u57 Z1250 57),Z2412,Z3548⟩,⟨Z644,Z1514,Z2650,Z3874⟩,⟨Z804,(R (R Z1628 u28 28) u64 64),(R u120 Z2911 120),(R Z4008 u106 106)⟩⟩,⟨⟨(R u65 Z66 65),Z1124,(R Z2218 u108 108),(R u120 Z3298 120)⟩,⟨Z460,(R (R Z1311 u28 28) u58 58),Z2481,Z3613⟩,⟨Z697,Z1536,Z2758,Z3904⟩,⟨Z881,(R u101 (R u65 Z1703 65) 101),(R u121 Z2940 121),Z4037⟩⟩,⟨⟨(R u84 Z184 84),(R u71 Z1167 71),Z2276,Z3333⟩,⟨Z522,(R Z1389 u92 92),(R u121 Z2532 121),Z3742⟩,⟨(R u71 Z739 71),Z1555,(R u120 Z2793 120),Z3941⟩,⟨Z907,(R u101 Z1889 101),Z3105,(R Z4067 u100 100)⟩⟩,⟨⟨(R u71 Z327 71),(R u84 Z1219 84),Z2349,Z3443⟩,⟨(R Z593 u92 92),Z1498,Z2593,Z3825⟩,⟨Z780,Z1586,Z2843,Z3963⟩,⟨(R u84 Z999 84),(R u101 Z1935 101),(R u121 Z3150 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4138 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1072 u69 69),(R u121 Z2106 121),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u65 Z418 65),(R u121 Z1265 121),Z2420,Z3564⟩,⟨Z652,Z1518,(R u84 Z2677 84),Z3879⟩,⟨(R u1 Z823 1),Z1635,(R u57 Z2928 57),Z4018⟩⟩,⟨⟨(R u65 Z71 65),Z1128,Z2222,(R u120 Z3305 120)⟩,⟨Z472,(R Z1336 u92 92),(R Z2486 u108 108),Z3619⟩,⟨Z702,Z1540,Z2772,Z3909⟩,⟨(R Z887 u20 20),Z1728,(R u121 Z2944 121),Z4048⟩⟩,⟨⟨Z264,(R u71 Z1174 71),(R u101 Z2304 101),Z3341⟩,⟨Z529,Z1447,Z2545,Z3755⟩,⟨(R u71 Z746 71),Z1560,Z2799,Z3945⟩,⟨Z932,(R u101 Z1896 101),(R u57 Z3112 57),Z4072⟩⟩,⟨⟨(R u7 Z342 7),(R u120 Z1223 120),Z2365,Z3469⟩,⟨(R (R Z597 u92 92) u108 108),Z1502,(R Z2615 u59 59),Z3837⟩,⟨Z790,Z1591,(R u120 Z2886 120),(R Z3968 u100 100)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z1939 101),(R (R Z3181 u58 58) u64 64),(R Z4106 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4145,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1077,(R u44 Z2121 44),Z3257⟩,⟨Z440,(R u121 Z1274 121),Z2435,Z3572⟩,⟨Z673,Z1528,(R u37 Z2703 37),Z3883⟩,⟨(R u65 Z847 65),Z1656,(R u121 Z2932 121),Z4023⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1141 7),(R u60 (R u44 Z2231 44) 60),Z3320⟩,⟨Z483,(R Z1340 u92 92),(R u57 Z2493 57),Z3651⟩,⟨(R u7 Z707 7),Z1544,(R u120 Z2781 120),(R Z3921 u106 106)⟩,⟨Z895,(R (R Z1759 u100 100) u106 106),(R u121 Z2981 121),Z4055⟩⟩,⟨⟨Z293,Z1196,(R u101 Z2317 101),Z3386⟩,⟨Z545,Z1471,(R Z2563 u58 58),Z3778⟩,⟨Z758,Z1568,Z2824,Z3950⟩,⟨(R u84 Z945 84),(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),(R Z4085 u106 106)⟩⟩,⟨⟨(R u71 Z366 71),(R u120 (R u84 Z1227 84) 120),Z2375,Z3500⟩,⟨Z605,Z1506,Z2641,Z3859⟩,⟨Z796,Z1597,(R u120 Z2892 120),Z3999⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1974 7) 37),Z3204,(R Z4112 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4121,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1032,(R u120 Z2051 120),Z3209⟩,⟨Z386,(R u57 Z1244 57),Z2404,Z3524⟩,⟨Z631,Z1511,Z2646,Z3866⟩,⟨Z801,Z1605,(R u120 Z2908 120),(R Z4005 u100 100)⟩⟩,⟨⟨(R u65 Z63 65),Z1110,Z2170,Z3262⟩,⟨Z457,Z1288,Z2465,Z3591⟩,⟨Z689,Z1533,(R u101 Z2736 101),Z3901⟩,⟨Z869,(R u37 (R u1 Z1678 1) 37),(R u121 Z2937 121),Z4032⟩⟩,⟨⟨Z141,(R u71 Z1161 71),(R u60 (R u44 Z2240 44) 60),Z3327⟩,⟨Z509,Z1378,(R u121 Z2523 121),Z3670⟩,⟨(R u7 Z720 7),Z1551,(R u120 Z2790 120),Z3935⟩,⟨(R u84 Z904 84),(R u37 Z1882 37),(R u121 Z3040 121),Z4063⟩⟩,⟨⟨(R u71 Z319 71),(R u84 Z1213 84),Z2341,Z3424⟩,⟨Z574,Z1495,Z2590,Z3820⟩,⟨Z774,Z1583,(R u120 Z2837 120),Z3958⟩,⟨Z961,(R u101 Z1932 101),(R u121 Z3143 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4133 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1054,(R u57 Z2067 57),Z3231⟩,⟨(R u1 Z396 1),(R u57 Z1251 57),Z2414,Z3550⟩,⟨(R Z646 u69 69),Z1515,(R u60 Z2655 60),Z3875⟩,⟨Z805,(R (R Z1629 u28 28) u64 64),(R u57 Z2923 57),Z4010⟩⟩,⟨⟨(R u65 Z68 65),Z1125,(R Z2219 u108 108),(R u120 Z3299 120)⟩,⟨Z462,(R (R Z1312 u28 28) u58 58),(R Z2482 u108 108),Z3614⟩,⟨Z698,Z1537,Z2762,Z3905⟩,⟨Z882,(R u101 (R u65 Z1704 65) 101),(R u121 Z2941 121),(R Z4038 u100 100)⟩⟩,⟨⟨(R Z189 u100 100),(R u71 Z1169 71),(R u37 Z2278 37),Z3334⟩,⟨Z523,(R Z1390 u92 92),Z2537,Z3746⟩,⟨(R u71 Z740 71),Z1556,(R u120 Z2794 120),Z3942⟩,⟨Z908,(R u101 Z1891 101),(R u57 Z3106 57),Z4069⟩⟩,⟨⟨(R u71 Z328 71),(R u84 Z1220 84),Z2351,Z3446⟩,⟨(R Z594 u108 108),Z1499,Z2594,Z3830⟩,⟨Z785,Z1588,Z2847,Z3964⟩,⟨(R u84 Z1002 84),(R u101 Z1936 101),Z3158,(R Z4103 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4139 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1073 u69 69),(R u121 Z2109 121),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z422 65),(R u121 Z1268 121),Z2427,Z3566⟩,⟨Z653,Z1519,(R u120 (R u84 Z2680 84) 120),Z3880⟩,⟨(R u65 Z840 65),(R Z1653 u92 92),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4019⟩⟩,⟨⟨Z87,(R u7 Z1132 7),(R u44 Z2225 44),(R u120 Z3310 120)⟩,⟨Z477,(R Z1337 u92 92),(R Z2487 u108 108),Z3620⟩,⟨Z703,Z1541,Z2773,Z3910⟩,⟨(R u84 Z891 84),Z1729,(R u121 Z2945 121),Z4050⟩⟩,⟨⟨Z287,(R u71 Z1175 71),(R u101 Z2307 101),Z3382⟩,⟨Z535,Z1468,Z2554,Z3756⟩,⟨(R u71 Z748 71),Z1562,Z2804,Z3947⟩,⟨Z935,(R u101 Z1898 101),(R u57 Z3116 57),Z4077⟩⟩,⟨⟨(R u71 Z362 71),(R u120 Z1224 120),Z2369,Z3472⟩,⟨(R (R Z598 u92 92) u108 108),Z1503,(R Z2616 u59 59),Z3841⟩,⟨Z791,Z1592,(R u120 Z2887 120),Z3970⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 Z1940 101),(R Z3183 u58 58),(R Z4107 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4151,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1080,Z2124,Z3258⟩,⟨Z446,(R u121 Z1276 121),(R u44 Z2436 44),Z3574⟩,⟨Z677,Z1529,(R u37 Z2710 37),Z3886⟩,⟨(R u65 Z849 65),(R Z1657 u92 92),(R u121 Z2933 121),Z4024⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1145 7),(R u60 (R u44 Z2233 44) 60),Z3321⟩,⟨(R Z488 u106 106),Z1341,(R u57 Z2499 57),Z3661⟩,⟨(R u7 Z710 7),Z1545,(R u120 Z2783 120),(R Z3922 u106 106)⟩,⟨Z899,(R (R Z1760 u100 100) u106 106),(R u121 Z3036 121),(R Z4056 u106 106)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1205 u20 20) u56 56),Z2325,Z3388⟩,⟨Z546,Z1475,(R Z2565 u58 58),Z3780⟩,⟨Z761,Z1569,(R Z2829 u56 56),(R Z3951 u106 106)⟩,⟨(R u84 Z947 84),Z1905,(R u121 Z3136 121),(R Z4086 u106 106)⟩⟩,⟨⟨(R u71 Z367 71),(R u120 Z1228 120),(R Z2378 u106 106),Z3501⟩,⟨Z609,Z1507,Z2642,Z3860⟩,⟨Z797,Z1598,(R u120 Z2897 120),Z4000⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 (R u71 Z1988 71) 101),Z3205,(R Z4113 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1046 u5 5),(R u120 Z2053 120),Z3210⟩,⟨(R u1 Z389 1),(R u57 Z1245 57),Z2409,Z3545⟩,⟨Z635,Z1512,Z2647,Z3868⟩,⟨Z802,Z1606,(R u120 Z2909 120),Z4006⟩⟩,⟨⟨(R u65 Z64 65),Z1121,(R u44 Z2177 44),Z3263⟩,⟨Z458,Z1305,Z2470,Z3593⟩,⟨Z691,Z1534,Z2748,Z3902⟩,⟨Z871,(R u101 (R u65 Z1692 65) 101),(R u121 Z2938 121),Z4034⟩⟩,⟨⟨(R u84 Z179 84),(R u71 Z1163 71),(R u60 (R u44 Z2242 44) 60),Z3328⟩,⟨Z512,Z1384,(R u121 Z2525 121),Z3706⟩,⟨(R u71 Z733 71),Z1553,(R u120 Z2791 120),Z3936⟩,⟨(R u84 Z905 84),(R u37 Z1885 37),(R u121 Z3041 121),Z4064⟩⟩,⟨⟨(R u71 Z320 71),(R u120 (R u84 Z1215 84) 120),Z2346,Z3425⟩,⟨Z577,Z1496,Z2591,Z3823⟩,⟨Z777,Z1584,(R u120 Z2839 120),Z3961⟩,⟨Z969,(R u101 Z1933 101),(R u121 Z3144 121),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4134 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,Z2086,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u1 Z398 1),(R u57 Z1253 57),Z2415,Z3551⟩,⟨(R Z647 u69 69),Z1516,(R u60 Z2661 60),Z3876⟩,⟨(R u1 Z814 1),(R Z1630 u64 64),(R u57 Z2925 57),Z4015⟩⟩,⟨⟨(R u65 Z69 65),Z1126,(R Z2220 u108 108),Z3300⟩,⟨Z467,(R (R Z1314 u28 28) u58 58),(R Z2484 u108 108),Z3615⟩,⟨Z699,Z1538,Z2770,Z3906⟩,⟨Z883,Z1724,(R u121 Z2942 121),(R Z4041 u106 106)⟩⟩,⟨⟨Z247,(R u71 Z1171 71),(R u37 Z2285 37),Z3335⟩,⟨Z525,(R Z1391 u92 92),Z2541,Z3752⟩,⟨(R u71 Z742 71),Z1557,(R u120 Z2795 120),Z3943⟩,⟨Z910,(R u101 Z1892 101),(R u57 Z3110 57),(R Z4070 u106 106)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u120 (R u84 Z1221 84) 120),Z2358,Z3449⟩,⟨(R (R Z595 u92 92) u108 108),Z1500,Z2601,Z3833⟩,⟨Z787,Z1589,Z2850,Z3965⟩,⟨(R u84 Z1006 84),(R u101 Z1937 101),(R (R Z3179 u58 58) u64 64),(R Z4104 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4141,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1075 u69 69),(R u44 Z2118 44),Z3239⟩,⟨(R u65 Z424 65),(R u121 Z1270 121),Z2430,Z3568⟩,⟨Z656,Z1520,(R u120 (R u84 Z2686 84) 120),Z3881⟩,⟨(R u65 Z843 65),(R Z1654 u92 92),(R u121 Z2930 121),Z4021⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1135 7),(R u60 (R u44 Z2226 44) 60),Z3317⟩,⟨Z478,(R Z1338 u92 92),Z2488,Z3632⟩,⟨Z704,Z1542,(R Z2776 u56 56),(R Z3915 u100 100)⟩,⟨(R u84 Z892 84),Z1732,(R u121 Z2977 121),Z4052⟩⟩,⟨⟨Z289,Z1182,(R u101 Z2310 101),Z3384⟩,⟨Z538,Z1469,Z2557,Z3757⟩,⟨(R u71 Z749 71),Z1563,Z2806,(R Z3948 u100 100)⟩,⟨(R Z940 u20 20),(R u101 Z1899 101),(R u57 Z3117 57),(R Z4079 u100 100)⟩⟩,⟨⟨(R u71 Z364 71),(R u84 Z1225 84),Z2370,Z3473⟩,⟨Z599,Z1504,(R Z2618 u59 59),Z3854⟩,⟨Z794,Z1594,(R u120 Z2888 120),(R Z3971 u106 106)⟩,⟨(R u84 Z1019 84),(R u101 Z1941 101),(R (R Z3184 u58 58) u64 64),(R Z4108 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4160,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1083,(R u44 Z2130 44),Z3259⟩,⟨Z450,(R u121 Z1277 121),(R u44 Z2448 44),Z3575⟩,⟨Z681,Z1530,(R u37 Z2712 37),Z3895⟩,⟨(R u65 Z856 65),(R Z1658 u92 92),(R u121 Z2934 121),(R Z4025 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1148 7),(R u60 (R u44 Z2235 44) 60),Z3322⟩,⟨(R Z491 u106 106),(R (R Z1363 u28 28) u59 59),(R u57 Z2503 57),Z3663⟩,⟨(R u7 Z713 7),Z1546,Z2784,Z3924⟩,⟨(R u84 Z901 84),Z1787,(R u121 Z3037 121),Z4057⟩⟩,⟨⟨(R Z298 u69 69),(R u84 Z1209 84),Z2329,Z3390⟩,⟨Z547,Z1487,(R Z2566 u58 58),Z3784⟩,⟨Z768,Z1580,(R u120 Z2833 120),Z3952⟩,⟨(R u84 Z948 84),(R u37 Z1910 37),(R u121 Z3137 121),Z4087⟩⟩,⟨⟨(R u71 Z368 71),Z1235,(R Z2380 u106 106),Z3505⟩,⟨(R Z621 u5 5),Z1508,Z2643,Z3861⟩,⟨Z798,Z1600,(R u120 Z2900 120),Z4001⟩,⟨Z1023,(R u101 (R u71 Z1997 71) 101),Z3206,(R Z4114 u106 106)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
