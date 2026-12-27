import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1523796) (lf 155653) (lf 155653)) (lf 127005875364007) (lf 12691900407449786155080) (lf 3178765)) (node (node (lf 95118293049477) (lf 126459138850916) (lf 95118293049477) (lf 95118293049477)) (lf 1387137825643986964) (lf 6778806307) (lf 3391829)) (node (lf 1252047977019793414) (lf 125907840344261) (lf 16040960235) (lf 11543085063)) (node (lf 6509830169) (lf 15906480269) (lf 16712130775) (lf 138548935098396))) (node (node (node (lf 872488965) (lf 15033172035) (lf 872488965) (lf 872488965)) (lf 1400875) (lf 53332555817045) (lf 3244315)) (node (lf 2214731785) (lf 101717107974313) (lf 1044961022799544484) (lf 3391845)) (node (lf 2214797321) (lf 8486466157489704943750) (lf 7315497005) (lf 688135)) (node (lf 6644097059) (lf 5436416017) (lf 1024123) (lf 138549740404776))) (node (node (node (lf 1105927) (lf 126457259802696) (lf 1105927) (lf 1105927)) (lf 130303739125925) (lf 139103322218701) (lf 3522857)) (node (lf 10403094675) (lf 137451571470490) (lf 7047274597) (lf 3482023)) (node (lf 102814874558611) (lf 630851) (lf 909415) (lf 94568200896536)) (node (lf 55528088969221) (lf 51132995510293) (lf 208915598770268) (lf 12215287860))) (node (node (node (lf 84122371432581) (lf 16913129596) (lf 84122371432581) (lf 84122371432581)) (lf 3288703017) (lf 6510321697) (lf 3473729)) (node (lf 46732801122309) (lf 21475229728) (lf 66527500509225) (lf 3441021)) (node (lf 6936696433977169445004) (lf 5436448837) (lf 679987) (lf 92369446043676)) (node (lf 125905424130181) (lf 6510272585) (lf 3195139) (lf 1597622)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436562534) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 6241869907) (lf 3260687)) (node (node (lf 918828891648401540) (lf 138553901154406) (lf 918828891648401540) (lf 918828891648401540)) (lf 103915996881045) (lf 15369789603) (lf 3408215)) (node (lf 100615985504407) (lf 1026932878649893058) (lf 9224444023324234498218) (lf 1490951)) (node (lf 123705863954589) (lf 647239) (lf 16577650871) (lf 12483625000))) (node (node (node (lf 2483134469) (lf 15435874371) (lf 2483134469) (lf 2483134469)) (lf 129205167038635) (lf 68725718605853) (lf 3490077)) (node (lf 5436088337) (lf 136901614297257) (lf 108203214782563847118798918) (lf 3359079)) (node (lf 101715631349911) (lf 4899512329) (lf 139104127639781) (lf 15033171975)) (node (lf 11476983971) (lf 123709085524113) (lf 1007707) (lf 11543273516))) (node (node (node (lf 581639) (lf 1695828) (lf 581639) (lf 581639)) (lf 6936768500368374268044) (lf 1008927827197264028) (lf 3457325)) (node (lf 14161240211) (lf 103916399665309) (lf 8121032807) (lf 3375481)) (node (lf 1286173) (lf 12175328519692063703106) (lf 7449976881) (lf 10201096216)) (node (lf 88255274414894044026257412) (lf 103367511432038389123694614) (lf 1139548160517701820) (lf 109963242962996))) (node (node (node (lf 110511187370117) (lf 15435874388) (lf 110511187370117) (lf 110511187370117)) (lf 3288670225) (lf 141302345490641) (lf 3227975)) (node (lf 99516339626131) (lf 680003) (lf 136904835915977) (lf 3359103)) (node (lf 8117414155484147122316) (lf 7315497029) (lf 2023635) (lf 12483526684)) (node (lf 125906229436549) (lf 5839069209) (lf 3285391) (lf 1491028)))) (node (node (node (node (lf 1597573) (lf 13423370312) (lf 1597573) (lf 1597573)) (lf 89464347790445215167578120) (lf 14967087323) (lf 3178773)) (node (lf 1433745) (lf 103366241058964) (lf 1876069) (lf 3440987)) (node (lf 118209782145171) (lf 1630279) (lf 7315742765) (lf 1597447)) (node (lf 123705863938193) (lf 1695943) (lf 136905775456441) (lf 11274936360))) (node (node (node (lf 11074084997) (lf 16912449603) (lf 11074084997) (lf 11074084997)) (lf 1053937981860438178) (lf 68725718556749) (lf 3195173)) (node (lf 11879587985) (lf 136901614280857) (lf 128108608413863) (lf 3539303)) (node (lf 828750302635278484) (lf 128106595147973) (lf 139104127590573) (lf 15435874311)) (node (lf 55528088969251) (lf 1728595) (lf 16846250171) (lf 13892943916))) (node (node (node (lf 1630343) (lf 15034081376) (lf 1630343) (lf 1630343)) (lf 8707709976289488437388) (lf 6376087639) (lf 3424565)) (node (lf 29139004465171) (lf 139100906021021) (lf 8121032805) (lf 3473785)) (node (lf 10478164982626875818004) (lf 1925325) (lf 1657385142991847472) (lf 13892780056)) (node (lf 99517413499043) (lf 1108007568553951382) (lf 974959) (lf 117659824472116))) (node (node (node (lf 6198790635083801870468) (lf 125358687682646) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318390276241) (lf 1013431976714698912) (lf 3195211)) (node (lf 99516339626117) (lf 1728707) (lf 136904835899561) (lf 3473791)) (node (lf 14966595743) (lf 14027432133) (lf 137455464104146) (lf 10469629980)) (node (lf 1324114368157466630) (lf 6510256153) (lf 3350935) (lf 15436529766)))) (node (node (node (node (lf 1597587) (lf 688195) (lf 1597587) (lf 1597587)) (lf 128104447402121) (lf 14698569883) (lf 3293463)) (node (lf 1695919) (lf 135252279746726) (lf 13134568226422339960868) (lf 3318163)) (node (lf 1253401) (lf 98531217821735768159698950) (lf 7315693645) (lf 13422878792)) (node (lf 1008894837821505680) (lf 5436448841) (lf 140754200477880) (lf 123156577386536))) (node (node (node (lf 11074183301) (lf 13422461000) (lf 11074183301) (lf 11074183301)) (lf 11068532859376786292772) (lf 105180088500219139439820828) (lf 3375401)) (node (lf 1204243) (lf 1116994424494424216) (lf 9076843046387410583718) (lf 3375473)) (node (lf 1269787) (lf 936859236700815496) (lf 1135037413930401964) (lf 16912449543)) (node (lf 24741763391493) (lf 14698602707) (lf 208915598884972) (lf 125355869110316))) (node (node (node (lf 40134926016521) (lf 15436734566) (lf 40134926016521) (lf 40134926016521)) (lf 16040452267) (lf 1008928926708908190) (lf 3350935)) (node (lf 29138736029701) (lf 139100905906333) (lf 57731139051561) (lf 3219847)) (node (lf 121506572230805) (lf 1925315) (lf 974899) (lf 125354526933016)) (node (lf 95119098552453) (lf 6510272597) (lf 17249042680) (lf 136351522422836))) (node (node (node (lf 9887797112474236461060) (lf 125359358771296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3557187603) (lf 1153045214430625952) (lf 3490125)) (node (lf 810733705035423876) (lf 55531042054213) (lf 1049465172316979368) (lf 10469212167)) (node (lf 2214830105) (lf 15906480325) (lf 8121147479) (lf 123155772080156)) (node (lf 127005338443943) (lf 8120967241) (lf 3514795) (lf 1597626))))) (node (node (node (node (node (lf 286725) (lf 14362820694) (lf 286725) (lf 286725)) (lf 6715398561535624495238) (lf 12691900407449786056728) (lf 3162383)) (node (node (lf 112710479093893) (lf 136354743648356) (lf 112710479093893) (lf 112710479093893)) (lf 169328347742228) (lf 7181492323) (lf 3424597)) (node (lf 1252047976952643590) (lf 112713432342661) (lf 15906726059) (lf 11543830572)) (node (lf 6509830161) (lf 8707854109071898083468) (lf 16712130743) (lf 94569274638376))) (node (node (node (lf 1409359877) (lf 15033983072) (lf 1409359877) (lf 1409359877)) (lf 163834346430498) (lf 68725987057755) (lf 3277083)) (node (lf 3288473609) (lf 101717107974297) (lf 1062975421309026468) (lf 3424613)) (node (lf 10330320810210796666888) (lf 1646665) (lf 68726792429645) (lf 1106004)) (node (lf 11208532131) (lf 6510223377) (lf 8389615723) (lf 98967589650476))) (node (node (node (lf 73735) (lf 136352864600136) (lf 73735) (lf 73735)) (lf 130303739125901) (lf 123709890863261) (lf 3195179)) (node (lf 14161191059) (lf 1126003273486385306) (lf 66527500755045) (lf 3539313)) (node (lf 120409073885339) (lf 745549) (lf 131407344877774) (lf 98966247473176)) (node (lf 29140078338053) (lf 12544200348022960848916) (lf 1153060609606910172) (lf 12483723316))) (node (node (node (lf 92918464454789) (lf 14362001492) (lf 92918464454789) (lf 92918464454789)) (lf 3288703017) (lf 53332555735073) (lf 3522881)) (node (lf 83418980732527781374738436) (lf 1597507) (lf 136904835916005) (lf 3473789)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 13651140118577370775602) (lf 94568469331996)) (node (lf 99517413499013) (lf 8120967255) (lf 3227907) (lf 13423263816)))) (node (node (node (node (lf 1106053) (lf 16644522104) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 6241869851) (lf 3326223)) (node (node (lf 148439304372230) (lf 138555109113976) (lf 148439304372230) (lf 148439304372230)) (lf 103366442524836) (lf 15772475619) (lf 3539287)) (node (lf 118208171548823) (lf 918844288368394372) (lf 1941613) (lf 1491079)) (node (lf 123705863954585) (lf 778319) (lf 2039929) (lf 11274838056))) (node (node (node (lf 4630814725) (lf 15436636262) (lf 4630814725) (lf 4630814725)) (lf 102816082649251) (lf 68725987057749) (lf 3522845)) (node (lf 5436219409) (lf 136901614297241) (lf 108203214782563847118798886) (lf 3408231)) (node (lf 101715094462601) (lf 5436416009) (lf 130307900350637) (lf 15033491552)) (node (lf 1017906985415508131) (lf 1008921229322191048) (lf 16980599019) (lf 13087637548))) (node (node (node (lf 1122439) (lf 14362001487) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 1826911) (lf 3522861)) (node (lf 945840594210685075) (lf 139100906021045) (lf 7047274569) (lf 3408249)) (node (lf 51129505521691) (lf 1695949) (lf 1657385143260479568) (lf 13087473688)) (node (lf 95119098552483) (lf 118211661586583) (lf 1153060608667254972) (lf 12080242740))) (node (node (node (lf 92919001391241) (lf 16643981396) (lf 92919001391241) (lf 92919001391241)) (lf 401449) (lf 141302345490593) (lf 3293511)) (node (lf 86321931657349) (lf 811075) (lf 136904835915945) (lf 3383707)) (node (lf 8117414157133615890572) (lf 5167947789) (lf 2056419) (lf 10469531676)) (node (lf 8412490009117514285188) (lf 8120885273) (lf 3293443) (lf 14362787926)))) (node (node (node (node (lf 1204359) (lf 1695811) (lf 1204359) (lf 1204359)) (lf 10920940892388331929608) (lf 16846135515) (lf 3211543)) (node (lf 1695889) (lf 846777897163456660) (lf 13134568226422340206660) (lf 3277149)) (node (lf 118209782210711) (lf 56630687899719) (lf 68726792478821) (lf 1105987)) (node (lf 123705863905425) (lf 1827023) (lf 141303956185273) (lf 13892911144))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 51132995575837) (lf 3211559)) (node (lf 14027071633) (lf 136901614182553) (lf 9076870068535266394310) (lf 3539307)) (node (lf 828746454143238280) (lf 128107132035271) (lf 130307497500845) (lf 15436144742)) (node (lf 29140078338083) (lf 5839167571) (lf 16846119099) (lf 11543412780))) (node (node (node (lf 1122313) (lf 15301640271) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 12913153249393756520526) (lf 3473717)) (node (lf 46732801122323) (lf 103915996946589) (lf 7047258185) (lf 3506553)) (node (lf 10478164980977407000588) (lf 1794255) (lf 1657384043480219696) (lf 10201235480)) (node (lf 125905692565667) (lf 1108003719927611542) (lf 909407) (lf 123157382692916))) (node (node (node (lf 7379454313395251101828) (lf 126458199326806) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318457409680) (lf 1153045214564941984) (lf 3244363)) (node (lf 702645114753925252) (lf 1859779) (lf 128108474212521) (lf 3539327)) (node (lf 10671579287) (lf 14832771277) (lf 2023543) (lf 13892812828)) (node (lf 100616656707747) (lf 8120868937) (lf 3416479) (lf 16644489336)))) (node (node (node (node (lf 1597603) (lf 1597524) (lf 1597603) (lf 1597603)) (lf 6789194545579406164104) (lf 16846119067) (lf 3424537)) (node (lf 927837191354318982) (lf 135252279746710) (lf 130307766132901) (lf 3342687)) (node (lf 2214797335) (lf 127008023060679) (lf 7315693613) (lf 1695751)) (node (lf 1008894837687255184) (lf 6510223437) (lf 136905708339384) (lf 125355600674856))) (node (node (node (lf 13221666949) (lf 117661166649416) (lf 13221666949) (lf 13221666949)) (lf 11068532859376786243596) (lf 139103322218715) (lf 3408169)) (node (lf 1812127763) (lf 138001260044443) (lf 9076870068535266164902) (lf 3408241)) (node (lf 155033018785810) (lf 1044945627757707400) (lf 1957999) (lf 16912539772)) (node (lf 55528357437477) (lf 14430134419) (lf 208915598884956) (lf 126455380754476))) (node (node (node (lf 40134926082057) (lf 16643981391) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 1004422578034032798) (lf 3375425)) (node (lf 46732801155093) (lf 851282596235411612) (lf 8121032777) (lf 3375485)) (node (lf 121506572230797) (lf 1925339) (lf 1007715) (lf 126454038577176)) (node (lf 125905692598437) (lf 5839167561) (lf 17249042656) (lf 138550545711156))) (node (node (node (lf 95117487743109) (lf 126458870415456) (lf 95117487743109) (lf 95117487743109)) (lf 1482805) (lf 1859683) (lf 3178833)) (node (lf 1237015) (lf 55531042086981) (lf 1117020815994978472) (lf 10470088732)) (node (lf 2214830097) (lf 13758931085) (lf 974951) (lf 125354795368476)) (node (lf 127005875314855) (lf 6510157849) (lf 3547567) (lf 13423296584))))) (node (node (node (node (node (lf 548869) (lf 15033909344) (lf 548869) (lf 548869)) (lf 8486285992611741450374) (lf 1794139) (lf 3211535)) (node (node (lf 112711552966797) (lf 138553766936676) (lf 112711552966797) (lf 112711552966797)) (lf 103916265447589) (lf 15504023779) (lf 3539285)) (node (lf 100615582834835) (lf 125907571875973) (lf 16040943843) (lf 12080021511)) (node (lf 10625756950164750401552) (lf 1695823) (lf 16577781975) (lf 98967321215016))) (node (node (node (lf 2483101701) (lf 15301640259) (lf 2483101701) (lf 2483101701)) (lf 102816082665643) (lf 68725718605909) (lf 3391773)) (node (lf 5435957257) (lf 136901614297269) (lf 1062977070777794724) (lf 3457381)) (node (lf 84122774184073) (lf 5436416069) (lf 68726792429613) (lf 14362001415)) (node (lf 11476967587) (lf 101553310987325458780586000) (lf 8389615707) (lf 12215222316))) (node (node (node (lf 188423) (lf 138551887888456) (lf 188423) (lf 188423)) (lf 130304007577765) (lf 139103322218653) (lf 3391789)) (node (lf 10403111059) (lf 137451504222362) (lf 57731273498697) (lf 3359091)) (node (lf 120409073868947) (lf 745539) (lf 131407344681134) (lf 12215058456)) (node (lf 55528894341157) (lf 1761367) (lf 1153060609606910140) (lf 12080144436))) (node (node (node (lf 110510650499205) (lf 15033172052) (lf 110510650499205) (lf 110510650499205)) (lf 3288702993) (lf 12986944728738600452128) (lf 3547567)) (node (lf 86321931657363) (lf 565315) (lf 128108608659657) (lf 3506557)) (node (lf 8117414157133615939732) (lf 7315529805) (lf 2056439) (lf 98966515908636)) (node (lf 125906229502117) (lf 6510272537) (lf 3252619) (lf 1491023)))) (node (node (node (node (lf 1204357) (lf 16912957564) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 6107586587) (lf 3358995)) (node (lf 1187975) (lf 103366442524820) (lf 15504007331) (lf 3227993)) (node (lf 118209782161559) (lf 1026930679425286276) (lf 7315742821) (lf 1523719)) (node (lf 88521223381137) (lf 909391) (lf 206716307161192) (lf 13087604776))) (node (node (node (lf 9463472261) (lf 16643981379) (lf 9463472261) (lf 9463472261)) (lf 129205167055019) (lf 53332555767837) (lf 3178785)) (node (lf 11879456905) (lf 101716973658265) (lf 108203214782563847118569510) (lf 3424615)) (node (lf 101715631349909) (lf 99135754491495030974873608) (lf 139104127639725) (lf 15301640199)) (node (lf 1351717) (lf 941365585509941392) (lf 16980599003) (lf 109962706092076))) (node (node (node (lf 1237127) (lf 14362992726) (lf 1237127) (lf 1237127)) (lf 8707709976289488486540) (lf 6510338139) (lf 3375413)) (node (lf 1220629) (lf 103916399599773) (lf 7047274537) (lf 3424633)) (node (lf 10477894764999764770828) (lf 1679555) (lf 1657385143260479536) (lf 109961363914776)) (node (lf 99517145063587) (lf 1108007568553951430) (lf 1007727) (lf 13893009460))) (node (node (node (lf 110511187435657) (lf 16912449620) (lf 110511187435657) (lf 110511187435657)) (lf 401425) (lf 141302345375905) (lf 3342663)) (node (lf 99516339658901) (lf 1614019) (lf 128108608430249) (lf 3408255)) (node (lf 10805829787) (lf 7315628109) (lf 2056403) (lf 13087506460)) (node (lf 1368103) (lf 6510256201) (lf 3318163) (lf 15033876576)))) (node (node (node (node (lf 1335431) (lf 1597519) (lf 1335431) (lf 1335431)) (lf 10920940892388331913224) (lf 14832853147) (lf 3227927)) (node (lf 1433759) (lf 101717107859607) (lf 13134568226422340206628) (lf 3211615)) (node (lf 7895918115861830975622) (lf 98530627489893313900199942) (lf 68726792478765) (lf 1597575)) (node (lf 725166411895472272) (lf 1958095) (lf 140754200477928) (lf 11274977320))) (node (node (node (lf 10000375941) (lf 13422420040) (lf 10000375941) (lf 10000375941)) (lf 59926403915789) (lf 68725718556701) (lf 3227943)) (node (lf 14027202705) (lf 833265998702641304) (lf 9076870068535266394278) (lf 3195245)) (node (lf 828750302635278472) (lf 128106595147913) (lf 139104127393965) (lf 16643981319)) (node (lf 55528894275619) (lf 6107603027) (lf 2072701) (lf 117659287601196))) (node (node (node (lf 22541666164741) (lf 15302516836) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 123710025195735) (lf 3506485)) (node (lf 29139004497941) (lf 139100905971885) (lf 7047258153) (lf 3539321)) (node (lf 10478164982626875768844) (lf 1925327) (lf 1007735) (lf 117657945423896)) (node (lf 125906229436579) (lf 1108007568553853078) (lf 1720442135784570974) (lf 125356405981236))) (node (node (node (lf 24740957921293) (lf 136353804124246) (lf 24740957921293) (lf 24740957921293)) (lf 97318457376912) (lf 9445746397716005126304) (lf 3260747)) (node (lf 810733705035423890) (lf 1613893) (lf 136904835670185) (lf 10200743943)) (node (lf 14966579355) (lf 15906513101) (lf 991351) (lf 10469670940)) (node (lf 127004935774371) (lf 5704851481) (lf 3449251) (lf 16912924796)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 9224371956933029675162) (lf 3522841)) (node (lf 1187857) (lf 1107986675685179542) (lf 1062977070778040516) (lf 3514795)) (node (lf 18143619751945) (lf 7896134315035445444742) (lf 8389501005) (lf 1105999)) (node (lf 1335331) (lf 5436448785) (lf 140754200363192) (lf 126455112319016))) (node (node (node (lf 13221798021) (lf 123158724870216) (lf 13221798021) (lf 13221798021)) (lf 130304007577771) (lf 123709890977949) (lf 3424553)) (node (lf 82814444134824463330082835) (lf 103366643761306) (lf 9076870067985174806694) (lf 3441009)) (node (lf 155037179535378) (lf 1044949476249747592) (lf 7449960551) (lf 85772107743256)) (node (lf 29139809902597) (lf 981902380672499858) (lf 1711436586065690716) (lf 136350985551916))) (node (node (node (lf 79791760533807327459983364) (lf 16644694136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1071953480082866342) (lf 1843297) (lf 3408193)) (node (lf 29139004465157) (lf 1135011022027194524) (lf 8121032745) (lf 3391869)) (node (lf 121506840682637) (lf 1053962173398220994) (lf 1007667) (lf 136349643374616)) (node (lf 99517145063557) (lf 8120885333) (lf 17249009888) (lf 1523894))) (node (node (node (lf 95118293082253) (lf 136354475212896) (lf 95118293082253) (lf 95118293082253)) (lf 169328347856932) (lf 6913040483) (lf 3244369)) (node (lf 1252013892092182534) (lf 55531042021381) (lf 7315742763) (lf 11274616839)) (node (lf 6509830173) (lf 15906611405) (lf 974935) (lf 126454307012636)) (node (lf 100617059360931) (lf 8120967193) (lf 3178761) (lf 1523791))))) (node (node (node (node (node (lf 548883) (lf 15302344804) (lf 548883) (lf 548883)) (lf 8486322024707362447494) (lf 6376104027) (lf 3244303)) (node (node (lf 918820095555379332) (lf 136354877866086) (lf 918820095555379332) (lf 918820095555379332)) (lf 101716973625493) (lf 15772459235) (lf 3359063)) (node (lf 118207768879251) (lf 125907840311429) (lf 16040943787) (lf 12080701492)) (node (lf 88521357631641) (lf 663631) (lf 16577781943) (lf 12215189544))) (node (node (node (lf 4630585349) (lf 15302418532) (lf 4630585349) (lf 4630585349)) (lf 102815948431523) (lf 51133398294557) (lf 3440925)) (node (lf 3288604689) (lf 101717107875993) (lf 1892455) (lf 3539301)) (node (lf 101715094462613) (lf 44535120437257) (lf 110016824868412175078228012) (lf 14362402902)) (node (lf 15235063971) (lf 123709085556937) (lf 1007723) (lf 12483657772))) (node (node (node (lf 319495) (lf 688207) (lf 319495) (lf 319495)) (lf 130304812916909) (lf 139103053652125) (lf 3440941)) (node (lf 14161207443) (lf 103916399665325) (lf 57731273498665) (lf 3252619)) (node (lf 981871590655615122) (lf 876611) (lf 7449976937) (lf 12483493912)) (node (lf 55528894275589) (lf 6376054855) (lf 1153060609606779068) (lf 13087703092))) (node (node (node (lf 92919001325701) (lf 15301640276) (lf 92919001325701) (lf 92919001325701)) (lf 401453) (lf 141302345490653) (lf 3227973)) (node (lf 99516071190675) (lf 581699) (lf 128108608659625) (lf 3539325)) (node (lf 8117414157133615939724) (lf 5436448781) (lf 2023651) (lf 12215091228)) (node (lf 125905692565637) (lf 8120885321) (lf 3260675) (lf 1695926)))) (node (node (node (node (lf 1335429) (lf 13422362691) (lf 1335429) (lf 1335429)) (lf 10920940892388331929636) (lf 104576584825608357357961242) (lf 3522835)) (node (lf 1302673) (lf 101167217803412) (lf 8634112179769926238370) (lf 3359067)) (node (lf 100615985488019) (lf 1026932878448541828) (lf 8389501035) (lf 1523847)) (node (lf 123705863938201) (lf 1712335) (lf 141303956299961) (lf 109962437656616))) (node (node (node (lf 10000343173) (lf 16644595832) (lf 10000343173) (lf 10000343173)) (lf 129205167022243) (lf 68725987057693) (lf 3277089)) (node (lf 14026940553) (lf 136901614280873) (lf 128108608643239) (lf 3457383)) (node (lf 720660063086346376) (lf 114912455614661) (lf 139104127590605) (lf 15301927012)) (node (lf 29139809902627) (lf 1008921229322190992) (lf 16980598971) (lf 11543371820))) (node (node (node (lf 1368199) (lf 15033172047) (lf 1368199) (lf 1368199)) (lf 8707709974640019669132) (lf 6510338135) (lf 3391797)) (node (lf 29138736029715) (lf 139100906021037) (lf 66527500754985) (lf 3449251)) (node (lf 85837127537679366701088780) (lf 1794253) (lf 1657385143260282928) (lf 10201194520)) (node (lf 125905424130211) (lf 999917328870719638) (lf 1007711) (lf 12080283700))) (node (node (node (lf 110512261243017) (lf 123159664394326) (lf 110512261243017) (lf 110512261243017)) (lf 97318524526761) (lf 1153045214564942032) (lf 3490121)) (node (lf 99516071190661) (lf 1630403) (lf 136904835899593) (lf 3441023)) (node (lf 10805829783) (lf 100344827939109294114897932) (lf 1859795) (lf 109961632350236)) (node (lf 1324080283297005574) (lf 8120967253) (lf 3326211) (lf 15302312036)))) (node (node (node (node (lf 1335443) (lf 1695939) (lf 1335443) (lf 1335443)) (lf 128104447402149) (lf 14967070875) (lf 3277079)) (node (lf 1695903) (lf 101167352037526) (lf 13134550210374361710628) (lf 3277151)) (node (lf 7896026205551422750854) (lf 98531217785703672605851654) (lf 8389501029) (lf 13422362631)) (node (lf 1008894837821505688) (lf 1712209) (lf 1153058410315186360) (lf 117659019165736))) (node (node (node (lf 13221601413) (lf 13893173320) (lf 13221601413) (lf 13221601413)) (lf 11068262641749675245580) (lf 68725718491165) (lf 3309863)) (node (lf 7674638256168252833928) (lf 1116994424628641944) (lf 8781695141208057757862) (lf 3285391)) (node (lf 828750302635262088) (lf 1044949476249747652) (lf 1067481769849749676) (lf 16644104312)) (node (lf 29140078370853) (lf 5704933395) (lf 1711436586065690716) (lf 123156845821996))) (node (node (node (lf 22541666230281) (lf 15435874383) (lf 22541666230281) (lf 22541666230281)) (lf 11745452199) (lf 123710025162911) (lf 3522869)) (node (lf 46731190542357) (lf 139100905971869) (lf 66527500738601) (lf 3187075)) (node (lf 88521223397525) (lf 1794243) (lf 974947) (lf 123155503644696)) (node (lf 99517413531813) (lf 9076798001593970114710) (lf 141304224751841) (lf 126455917625396))) (node (node (node (lf 24740957888517) (lf 138552827412566) (lf 24740957888517) (lf 24740957888517)) (lf 3557187619) (lf 1153045214564843680) (lf 3342667)) (node (lf 810731505810817156) (lf 46734412161093) (lf 1117020816129425576) (lf 10201653272)) (node (lf 1318945) (lf 14832738501) (lf 8121147495) (lf 117658213859356)) (node (lf 100617059377319) (lf 8120868889) (lf 3482023) (lf 1523779)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 1810525) (lf 3195163)) (node (lf 2214731789) (lf 135252212498582) (lf 1062977070778040484) (lf 3539297)) (node (lf 2214797333) (lf 8486430125394151096454) (lf 8389500973) (lf 1695879)) (node (lf 2617548835) (lf 6510223433) (lf 2056315) (lf 136350717116456))) (node (node (node (lf 7231862348606289805445) (lf 125357748158536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 95119232770189) (lf 139103053766813) (lf 3457321)) (node (lf 10134659219) (lf 137451571470506) (lf 1908841) (lf 3457393)) (node (lf 102815008792731) (lf 1044949476249731208) (lf 909419) (lf 92369177608216)) (node (lf 55528894308389) (lf 6241820693) (lf 1711436586065690716) (lf 138550008840236))) (node (node (node (lf 79791760605864921497911300) (lf 16912449615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 6510338129) (lf 3440961)) (node (lf 46732801187861) (lf 401441) (lf 7047028777) (lf 3416479)) (node (lf 121508719763613) (lf 1679437) (lf 811059) (lf 138548666662936)) (node (lf 125906229469349) (lf 5839167513) (lf 3162371) (lf 1491011))) (node (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (lf 169328347856916) (lf 7181475939) (lf 3342673)) (node (lf 10256777027746147745798) (lf 97926090784102505085681668) (lf 109412288176133265261609002) (lf 11275395112)) (node (lf 2214797329) (lf 14832738445) (lf 16712130791) (lf 136349911810076)) (node (lf 127005875298467) (lf 8120770585) (lf 3227913) (lf 1695930))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12542af82808ac71bac2b149f1844e0afa4f7c5b1057d178e00485e30c4127b61d4847093d7112c1e649e987ba0fdc3aa49e78b12044c14d437f86fa0dfc12649e58b7622cc14149e3821a0f3a4f0c09b13bf0134027829693bb137449f49db859a27662d88229057d275e39f81bf0eb127560a382c093a71144467462d8c5a022a49cc3f307de20f2316c6030dae18b22b4c0df1271042e0858457079d0f562a084ac879f0f3c2b483d493a316842dd46318db218c24e7c58506360f524e6c053025d182635b860893970fbc1fb8756939306fc3dc49c787de0f74437441388261054160430f85da0c3a48cc04d00961bec48c86f6938b0a0431f820e9387041c1e8491385360a6408489128ca3168432849c18992136c420441188220f324dfc1fb12b61d624dec5850636121425983d50a7622ea4ddc0eb026d26e60e281b70f3519b63c6866d0ec126de26e858c936b1214259493984fe194632889390b7526ce28382309363072c1138248935f089c0d546cf80fa06340b546678d8e199a366c6cd0d9e1af22ffc6c70bfd26b61e983d5077211624d5c2af052519de4558638869319dc1a449a9855e166a4d3c2c7052126962ed8598934706fc26a8214934307b414f499f854a0a6a4cec50b0b9116fe2ae855f0b7e1a963528494933713d44ccc06f067525fe17c897e91e3253c31fc8f10c7d265e0f68212932b16e4465855291f316dc352c8f90d49187628b85b88c371b3c30d45fb8bf61872302c6050115264e189899188fa12a24c7c4e90b292636042824e8bef17dc31f498b811619ec36b8602931314d44b1498783460a624c2c8a9042918f6367863c9307079414848a9915218f2339c67306912606350863a92ff11f4249497d8ada15944bdc10d07a525e617c84d3093125de0f6820e92eb014c10a414b82960f0a4b9c26705c125c6155829892df043414d496d8aca25ae277859492d30aac2cc4967821a0a9c14d4965810a05aa349c1f3053106e60dc82148ceb1a4c2f4c3490bd219d24b1c08504a1227e2b58487113e170a4b0c3050941257e454861a92870b3c114824e8327121427389428317062c0c9495d821a0a724adc4850b0a0c6c27284b8833715fc274819a92b312fc249849908fa07140df87bb09d61e0a4abc5870b1221a41ee887292ab12542ad85b892a70afc15e85b302e6051a4a8c181119a16e24a7c0db05051a1e3758686929b03044a4c415028d251e44c85b88c2313c40f0821c8bbf02c404d40e38012038c2ef86d70c21251649f894509b61dba4a2c93f12821de44a2894712921dda4a5c45507720f324a4c585063612fc3b9876d0df6134426e877b0ec2121425c81f503f21dd41fb873d00de0cf419d83a9060a026c00e845707760f324a3c3dd0ee92516264877c9287073c24f494187de1dd249fc5750b1924f6086831b07a524ee23e849492731b3c37049378a02151412c82be83370c6c480856f0971065e0cb808f033524d60ba841708b124ce2ad855d092e24c6452827c925f1f640df88828d0715942cd41998d9e1a0a0b7c16f033124b62ae85ba9257249c04d8929827e0b02493c225057d24961da84250785248e2c4829a9243122424f46718ce20d22314c5a10b7117e62fc8628923f0b5c146491d8bba171a48dc227058524660c7812e922f09bc04d44fd85a2171a11dc2b309ea1672111c237047613f4111491581d20a32468c3a708f11aa646886a8922707dc04d49118b06166a487c1cf04392436242849c8dbf14c424f46258dbe1892485c37906ee170a484c1d705aa0a2a327c2830be717cc327490791de0cec19e8301075d24162a084aa92071a942c685f70da117ce2f9865d05c1240618d858507a523fe32f82e091fb168429285b88cc7198c17048fb8afe1604190419988da0662476c51f047623b42dc48f98d821b8a47bc1f3053923d600e88f385da0bbc19d48f18bee194a477c38f07220cf2315c5fb0c5523b637186498d821922475c6bb0d431b7c3504619839a0a2a2f6c5ed0c3122d619e833b06e20c3a2fac5f50d9a1632331c663116a1632474c31b0971187e36c861e8c8b1b7c32246478c8e1942473c0e70519191e367864691cb1b2c2c648e38a621712470c8970cb9190e36c8642916322c4312481b9036007246fc5d70b392376264858c91b71c8c424809a8d471b3c35147f98ff21c3c00e48d989e60ab40ef821c91af0a9446ac5830b31234e2bf84e30b29234637586b88a7b14f4467c08b0692181436c8670919b22bc17048cb8dba1aea464c5f70d7e22fa463c6e90d711ab636786ac8dd31bac37448c58b5e15c2461c6cf0d99230624284e7096922fe2a0854c917b05e417048bb88961752362c1fb053119b6221843d06b9195e2fd86568bfb10d42dd41938326026a2b1c6c50ac5017e045805f0c061b5c2fe460b8cda17c604585f10c1522e60db827c916f071413e48b58bf61b52459c89d0dc122c636f865c915f197436ec6df0db922b6152859691571bac35448a98d9e197a453c0090116178436c86048bcb00242f1c5e50bc5229632988a38d821a92450c5fb0cc51a0636f8680913f10ec220835c913b17d4328489b8b72163444cc6dd0dbe1b2a44bc6df0c9d22560c881890135224e0d2823106b30d6400e489190c60f8c432488f89921fc2446c4d10fdd) (q (ReplayFast.packedGroup 6 0x84a23fca4d04250bee23f82fb0a3219c24c5c98b07492a162a6853b0a112a0e430801b0022006436c4a81872e11c2388c8490e2129fe3998672836306c424a4a7d93c2253c53dc27704f206f44534a799342083a53bc05b1416084c0cf81ee942b154c50a83a30c0929d61078025042529ce07480f10dad29c622e858b0bb929be1c3838d0aa129b617882f30ae129ae2c284e5040529a629885c894cf11742ee4421876a1084226860694cb0e341c585d4942b154c2a6839b14290bee23f849905f619c2530c79314c1298e2c0859894c3004400d80190d39297e31a81ee94bb15042bd85d488ff143423f849494b714fc286854c86030c04272849c94b315f443a4a57918e153252ac5ab0a521722529c8e104f91c46008871094a313a423e8808949f172c28588be949b07b407d829e905f004441749c9836e2722525c3f50ff528be3ee85830b290f4e51783d2949317ac3348733062a0a04254860d0ca5291e0db864e948b1ccc2f54a4388fa131c24a4a418bde19fa51fc8a3092d28f646b87c2947706041704a058f9a281251cc1bb092928de05f8114946b06040bc877894671f9c00d801100321b024c7c581131d28c6475854c945f044c22c83cc945b1214271849e94570a942cd4a2989de166a513c56b0ada12e414a83d2944b138c2428a130636256c259804f052a08040ff89010a8a0eec1ac8501060a1272511c2a50515288625984b904b6151250fc20f042a07b402984b9067611ec17a849684070c6c242895b0966096c2a282030a02068c24f4a1d85f2125a50dc98703d52866225839708e9285e35086bb117d285629f8670942713a42cd43178bd619a418b47f980221fe2508c3f50b2a13a43fd4a0f89d212d2415c0111055283622688ce9417016c26f82149413161425f84df09660c6c4214a0780321aba502c01b0032004435f4a0381e203a436348338ffe20ca4f0c0db04fd26f628d8978906724ec41949b38736233a49dc5c70b9616ac2d68535002124ae2bf898e91f7016c26f826b12f2260410a4381870214da419c5c70b9616ac2d685350ff3006c00c87f8905f006c00c86b28e23006c388482b803600643634827837624ea411c4e90ef9207e250849f06f20c2a26bc87909ae1e6240dc7910f16229a08bc173018a045a40bc821109e1ca445348158a1e233a346c5f10d350b8e171868d114d2046138826f13c11f8611381cb03e606ac2b382988f8f0a5c14d85650b0e0afc11382048f57089c4f7801a8f1b276400c476d90a20ff43a8474b8e96214220ec5b308391d2e1f1884c8487090c120803e8e6709dc13c85e48e5f16cc38c82c08e4f04fc15e47238902158a38ec5170f3512ee3b081bf0ef512de25b856709751c660a283568e2b2124113822900221c4600c86fa8e070894113868f013500de01b80868dff161c48946f7859a24aa00ec72b00391b6639d86d88daf1bdc36b46c78e6e1b1a360c70b0d811afe38386be8df71c8c40d46b78e4e1ada35ac7330d691ace37d86b28d5f1cbc357469d8dfe1a7234cc7030d311a4638c869086bb1c7c1ae468d8e3a1a3232cc0410cb10bbe02882ee85c71c4c17146eb872223ea190c39106410c761c8831c863f0e4418f468f8e3e1a3a18cc38906310c5e1c48316862b0e2418a431985ce0c6218bc2e7062d0c56173831486bb1c541ae401b80360d72008c01106b9006600c835c803b208c00e46d99066007236bc74b00391b1e417801c8d831f8400e46bf8f8e007235bc81f00391ad6415801c8d671db400e46af904e007234ec78d00391a663d5801c8d23204400e468f902e0072346c81500391966388801c86af0d5c00e42ef85de0072171c2e300390bc6178801c869b0d3400e42ed85da0072179c2f3003917be32c85ee80131a64004466b8d3219aa2f3c6b70bcd19e6363868c8c6b1b1c31a46158d8e1852334c6c70cd119c636c86708bc31b642f046658db21ad2045c6d7011502f633280bc8c831994320464b8cca192a1b7c69d06dd19be34e866e8c1f1b0435f460d8d821aba303c6eb0c0d180e375860289ff1acc27f440f8d22103a303c68f081d0dbe33c836e817b183c05e46038c1a02f2045c603011517ae303808a801317ac00445e78bce00222f7c5ef0011250e2808544926f13944de491385421b12479c2a7122523761ca8936916b23cc45a405f8086017a44fc2f3113d23662bb88dc8cdb1e4c336416f8a5a250a059c0b302dd07c603788d883df011c0f840fd808e07ba022c04501f9114e1c5845285ff0b9417f405d8086017218cc04906310c5e0248316862b012418a43a5870e0e92081c04502050406022810081ff011407f499f8b06267a47dc2ef11f50c2e176830a80e7012c0394071809601c21d6c38f07590ebe1c783ae87570e3c1d54115809a045208bc04d022d081e0278206840b013c1024203809e080a104c04f041122464e3889088b30e4c22c43bd85e20ef2184c2ed06110c36176830c8a870e542a14545872a1512247c2f3091d116e1c9845a86430bbc190431d85de0c7218fc2ef063d253612c89b282b305644a64935872624d2500c54108fa12aa4ffc585063612ca4ccc31b13311826304808a8ad310d42b449fd84f209dc0de85e493f702a42a845e18bc200224fcc29902520a7a4fbc2b9053127d62af849493e7) (ReplayFast.packedGroup 6 0x201c5168809099a15ec2a085510baa0e5c20388cf0ce202741d086950ff6114c27783c5094a166c1908305055601c419e442f885e2742305c26b097e163e2a08ae288bf161c0ff829e850b17242b5849e84071f74142845f0406201415588a48737036c400420388be2c1c1cd87fb12b2117c2c785930416133426a8809100e2c1451282028737117c1428805161209ac3ee82ab0e8e060447f8285100a117c3ee82ab0e8e06043fd8b05161209ac1e2870d0fee1ff431e86a30d5a209c404854105c2196c33086e90c1e15442bd854107460e6c305855b090628342ea482792b209ac22f858f0b260c6c4138a25143e201a584cb0708bd209e22f82a50f860aa43c481bf104d2c16401828508be2c1440283e50e8d279e4f389ac8c0312141a88529145a2c2424e40798116180403c4b0384da0b82306c5a70c192bd613582e094b72bd42a846ef83060b82306c5a9119d117e1428b030b3618344028b0f1012150440287dd161e20242bd84bf0e1e1c343fb87fd16161ae45868311063e2c4c27784f50d5a201c3c486ef08fa09ac07c8a5b08be26cc2d485d4961b15ec1e284bf0e1a1fdc3fe8b1108962c343fd84ef09ea201c3c4847d04d6154452d83a31366182c2d486ad0dde1752585c8050fba2c3c404857b097e22ac3748b131622112c58585d49627202425f870f06220c7c25484ef08fa201a588c3cf021a20041f88746961f13a43fd8b0d87da2002585c55b0aaa2c2a306c4bf100a1c343fb87fd100615f41f087fb09de13a427a880710121e2423e854104d61f7430686f115ae169c2d489b30aa21ae44558b0a93670e8c4d9460d8a8211f42be860d16172aa42554a43837e290a584c03d06152be62bf84eb0b2d03e607c855092b325643ee4adf873e137c2a84add82fa037c17088e191c209fa4bbc51b0a9920ce41987a692b3160c4bb895894a306dc527c8b9050628be13c827701c2229a508c0d5050525de1428adf100925664b48746914b0fec3a346a98b0625a207cc6a9095103d607a800d01f1209e40381ad036e28b429887a68b2315fc2ca4285945e175c58482850b22209c29884ef09e21e9c3fd87891002099c2eb88a50f862bf41fa8746914b06dc45286530bee282c57c48a5836e2562413c2850a16201c4008977104e0b5416c87c30ed2037c5278789037e0a0c4528a10949f13ac5868808942312fc4bc849514a21fea413c801100e0a1428587a7104e1a9c32b8a11038a25664a78af8904f1e9c25f895905f21fec27a84e90f12209c404497792ee200440384bf050a142c2eb87ff1066171c3d385ad0b561fe41ba847904ce05dc170865d0cc21a843078959149e0be456e49598f4e12fc4ac49779002201c25f82850a161ffc220844508761da43fc852d0f4e25dc3fd82f916161a9c4acc49912b206ec3e182af0f112c2e32b8b0b0f120abc15987c30e8e036c0e282829617195c0dd83f50e8e0ac43e180df050525de25f84f509d21e2440481bb08fa2c1424a87470fba1a9c06b82a50cae0a0c3e142db8bee25da142c801050a201c5178b0b05b628463e182a50fb90b6e2c885d705b62c344048a1115f12c3658384bf08fa2be40df80db0506194c44e88a30cbe125428d87a705b222f43b44b0b8bae2c22517c5d7145d2c1e5838788961323543ee4af9960a1d1a16dc7ff0b8a172c2d685ab08821fe2142c5d70ffe2be444f8801050a1e24278849f03be076c16d84450b8615942cb8b0785521f72142c2850e8e175c5818599160b0aac3ee4b038b061f72142c20b0bae1ffc44f8af902320fd43fd84ef12d62b3424f8583050a0ad2580c5d7159d2bfe1bb84a495fb0ac42cc4af98ffe2bf42d685ab15f21fe422085ca95fb171c2e2843b15f1295e52b8ad695f709ac5054af595ea0b8257cc7ff0a5214bc3fc4985890a12e2465c98505c116f62de88cb0a9d2bde27a89a895eb183c3304af3915e16e2578c2af15d52bb612b8aec95df05041604aed835208c2575c1d7058e0a2a574c03901e52a7e0de8a9e95cf0fd4422460b8c1612a2572c8a11179182e3058314919b23342e04ae38c52232c2a64aa38a2e06fc4a78897113a19743708aa295c31b0c37985510baa0e5c5504adf87e2200256ec7fb09d2202256dc2a505a60a3451181d1155d2b46568852515b3228c37185b895af15f422785d495ab16e4465854a95a7145c0df85b9116609f2568c52514712b3e2c08594915b160c4564acd89de1672565c51f04c62652564c4ef14552b1e0f281e903aa2b0a562c58114512b0e3b189150d312ad63be80f115692b063b380f10d8128ae2c18a2a920304441dd8900957f0b4c0748290957b0a9414748bd84d622f229ec5530a9a0e8c1cd853c95771f2427487d6957323342dd4ab7907a0c6c4374ab58efa03a435a4ab39536233a558c80712b61fea557c0f101d21bea556c39708f12aae1d28550955307b414c4aa78df21dac4674aa58b0e12340ff84b495472a6c2dc85c10b46169421888ce9543112c2384a9f8c0a2a760d785e0953709a454cc17f05c119d61ff8838887319d421c4a97886214742db4a9583ca1e920d8c48103612a4e24284e5093d2a463d787010f52233a547c853104a1cb446741b980aa06e2546c17f0bd5122624482f2951701540e082149513020401f4a87842a067c1094a4d83de))) (q (ReplayFast.packedGroup 6 0x3b45b645e5837a06bc2f2462d8c5a06125d7c9150c322dc436c4bad83a2078c36c4bab930225e24d7c48d039626ba5d4cb070ebe2c2615587f4883b050c20e493d89aa2c22009c58912790036009800c974f013c02884b6974b0e441ca84b6954f09b450f453d94de14f2512c5871449274e2c3829893270e344c949b3870e26ca1c5c38b13a50b8e32c82e2944f1dc455343d38b120f4a3f0c2a70fc128262c48a2690371bf440d497f89ba2822488c2a9122120be273882e873713041cd44c5898a25fa5d1c2a916792d2e1598b4a92f716244bd44218b521082180c48506010f5e2c483d694e703b45394b458b0225aa3fcc7ff0ff120ae42e882a9673013c5a2437b8b622ce201bc37b006d1bae02886ea86430144190431f80a20c7a405c0bd10152e860d48204973f1334135820e8c2318fc13e45678ace207a104c0670c22087c1298208973b22d45cdc0ef03ba0a3a5ccc2290585038e01180e2972f0abc14740b380de04dc19e80b302652e5620f8150953b09fc13e80dd15392e4e3e483e10fa12e4641f83e110e12e3e28b89328e5f0b6429685ca801b005c006872e814f02a4053854e971b159c24f4b8b83f6161c4c24b898b1205ca4c2c4e713092e1e29485c4863b014418e4b8583ee0a625c1c1c50a3623c25c0c5170fde142c28f8a2d03b61e924c8c00f005e264401d821f0942094c242820887af0eec08883d696ff0b340a0816896fb1dec0788b6896f70134027829c96f302fc14d45078a0e0b125bbc51f0c5105ce062817296eb15ec2a085170982153435c8b73853222ac0f68b4e94af13042a08a5696e303c44d54b6f8a2e2b8a5b6c2c905192dae16580bc96d31abc074877a96cf16bc16582c0935707744d54b6586f20c3a5b1c2670f692d8613387b296bf099c3dc4b598a2e2b845ac4b5d8d4223c25adc31b06752d6628b88f188fa23c25a9c5170b4216dc2bd8b5296af0b4c1494b558a8221a25a9c54116a31b6c4558b4f88fa13042554b4d969a2d3c43283e510c52d3e1f883df10dd2d363a9875707b21d525a5c4f500de087a5a4c2cb101505ce0b98114968f07fc14e4b4589620c7a5a1c3d90f2d2d0655b875710ca1e645838878967f037c06a8752905f12140f081cf05de12e23b9c773105d12762bf848509c612e451084b303fe16c428085070ae228b424e82c5019200f41784b3d8afe2cee275859a8bbf2174294852f105505b60b685de967316bc2d98a82962f075414545a38f4a06dc3c345138b46144c2dc47fb8ce610a62148b1681a30a0c13e80d101ba157413b892d0bca16e421484370ff5226644c8628966f13442c64b3582f62c0a599c2a7021204d2598c17b0bd52cbe07e86350bd50f9e3998b2a865b07ec2c382a705310c6619683e706312cb60da81c70e661784595c0d104fd2ca60da85e4964f06fc24c4ab1817a202c26e8ab103f61e22558c0bd1016136c2688ab08147028c0528552964b15dc267858c8a2b168c28a85b8902b09b428e8814942715fc5094b2385ea014c19d4b21884a233a05ec0bd0fb92c7e36e863a963b16044134b1b85a60a2a58cc4f10b352c5e2d285ba962b16ec2dc836d084619ca589c50b14592c460c188ce961f145c24c4a3d8afe138c2cd420384d21bba05ec0bd040628f2586c28304fa03643994b0b8e66033c13f4b098a2e06fc4d1863b112e1a844fa827c8407080c4004b058b060aa4278859694970aa457c47fb8a2619ca101c0bd0b06165458282ab0e8e0aa43c480bd0b061fec4048203100e25ac5254203897e080c40681bf08fa253c32988a30a2e12523fdc4e309d2201c3fd8b07837e1182582c0bd11a92b8635186e10c5124ce0df849912662b62200c4d5080129f64508657153629f2522c1ad050528062878a00943f20544678a018b4616e24c9c53f119d26460178039043923c62608494914b160c14c482789ea166a387c27f13fa0a0a305c6290b762a5c2878425156511864788afa88171b7431444098b060a6a200c1bf041d0b7e260857b0a82264208dc4c1140102f608d8747017a160c2cd82df0ff620041ed896f10050e6e2be854113250b7e2c18203101a284c27784f51012201c3c485170c15046e2c180bd0406203416f8517100e166c277811a85bf160c05e8203101a0e6c3e18a2b0c5212fc37388a10c820b7c3c4826b05c204845548212873702f42c18203101a1c343fb87fd0c5228343c4859b05bf13d408dc7fb07ea200205ec2ab0e8e0a943e182a90f1202f4135839b040620342d087fd0fee1c3450685bb0b720a0c327889d0cbe2a6c38687fd0bd619e432985f70c9a1ba41b68203101a16842c587f708c2048416f821515f6143c2a38ab3080e10942ea857d080102f6101880d0b421ff43fb870d05521e2415287c305561d1c50685b90b760db420f850b114a201c0d681bd035e28b44138809100a15ec2a0826b0e1e143c26682e115362acc2f581770236047c204840b0e66179405e8ae0941b1b9c47fc8a10cae2a6c47f81bd035e25664ac8a4504fd256606788a691ff0a0c13e80d91489229638687f70ffa06fc45286e71142195c141827d01b21ccc54d85ea914b080c40685a10c39209e21588008e1f1984307865d0dba196c374826b040620342c1820b0e1e1c343fb87fd0b4218a42ed85bb0a160db4287851708ba) (q (ReplayFast.packedGroup 6 0x145c26a801b18262a9425e833106360ccc1c183bd083e110c2b8859f0b6e1b8435188c3092a155c4db886b10ea0f6443e430d859a089c24681ff035607442c389af1236300c5f2830d063a1f545d48784863b0c341668227022a12340ff81ab048a246c6018be5035a161c4d7812d063a116c433883f08c225c43ac431d8e3a25e2186c2cd044e045448d8c0317ca26bc27d8aa513b2304a094c7d50f0a13542d0830c822b089c24681ff035607442c382cd135e04b448d8c0317ca04a408a831d13d6117c14c810d057127ae11382cd049a142c24681ff035606b44d789eb17d90456094822718060b34126850b123612340ff81ab135e2f940d68587025a12e427d8bed022a27ae4ae897913d62d7443349eb935e0b34113848d03fe06ac0d681d1049a142c4bc858716121d641fa883e92f31e6c3ca878f15c225e2094c2cd044e12340ff81ab03a226bc601824d0b0e1c9c4f58115063612f446e856d002627da08acbeb044e0b34393858703fe005c22f8299025204525f6c227059a093424681ff035607440d68587135e1f54584878497d70b3448d822717d60dfc3d54beb859a003c113848d03fe06ac0e88c03002e05ac07b8bab8b0e07fc22f81270531283e2bf8a0e9753300c09681ad034e07440e5845b048a2c2428582cd16ba1f02584c50b044e0b3439389eb16122d7626a822713e2167c2dc8ad30dc2157c3518bf8961313543e78bf10f9225e435386a30c821af457d854d0e8614ec524c95d17d527ae00b84e909720c6c2cd845f0556045222dc2cd044e300c0e8812d049a116c28b89eb14921f3a542c57d0fa10c363e78517001e1f24186897900361a8c2d886bd1509292612f84a7039607440d689d90532304c1558aa509d22aec5d58bec93d706b426a851713e2167c2dc8ad313631b842af86a3092923e62cf82be861b1f3c28b830d0f920e0c4bc841f11f1116e0e8822718060b3412681a7025a27c42d88c13096a13a425f87c10fd21f8c17c8b8e825b0b34113812d057d055e26a8a17148504b6007891b13d62f9c11382cd1806292412481d10346301c44580170aca0dec1bf8375025a04fc0ab816b01ee116c23885db1612166222dcc1508b5055e1668c03002a003c48d89eb17ce301c4458227149209240e8856506f60dfc096813f02720dd42d889b10f421f6c0d181ad17ca2d94442886d0a16055c5ae875f160e21145d4889503220974038833917ea0c6c2a14ba990fe0fc43af4b5d84d61354418885f033a0054367818f013621fc12e853b0a86153425386b90d861aec21086410d420bec5e7820e825b003c00b816702d203dc0c7812d13492926166891b044e300c5f289eb180e2f9c445850b048a302412f8885059a29243ed8a230fe929260df822713e215ac0d581ed0fea10040ff863b16ba22224f5cc07059a246c1138c0317ca005c127824d035a068c0e881cb04be3044436873910be20c4442888b0fb61e8426a8ba9111215043fa85830e4e27c414c829f0ada167c155875f022a036c58383c5149218e445586e905be297418889ea949315ec23e82151516015c5244ba9859a300c113824f1822301c445891b049a069c0d180170afe2ea460bc4e9096a12e412a831b077a15c42d885449753301c608888b0afe0b346018227049e072c3d0824d03a21f6c48d8be5110a21b40d381a3108a2c1c3af8ba9016a09d412a84bd063a30564ae87f497530b346018227001e246c5f2830d17520e0c3d54ba998220b346018227049e072c3d081d10fb6246c5f2888510da2114603888b0afe1eac22185db17521662609c2550a8930461668227181525762c182ab12b9301e166891b044e300c5f2819d180e26c412682490a162f9c0d6873910be22143d084d1127e09ac36a86cb0da21904350860f042a083c4788553014a297e52f85ea980f0b341138c07181621b2603c2cd04be301c0e881cb0346162c4f885650b5e1fd414c829f0572303e0868c0d87ba21da605c5af057d301e166891b044e300c5f2824f0a162f9c603888498131e843938916980f15d4268858d0da2183c2a68541111212340d581ff0fe9301626e8bfe9807246c16680850f5526be0fa89ae98031e6c38e84d117ff226449f4bfd84be2fee2a08b6e922f00544d88271122d2fe612682490a1606b424a4bf79106145c4454903920623c25fac33f067213a41904be583a62f941274bf38b821b9c32b827d0b7e1fba5f8c26b0f09102e20586ba97df09ac3cc4bed8e861f24505878497cb14ac5f24beb863a12f25f4c87710e22d644394be78a6a14b400d4be58a66006a5f1c79b0f422d643ce4be197c21354266888097c31e6c260879c97bf135426f883e97bb0aac512886f078a2d325edc0d502f2193a57cc2af15f12f662e2837d0b8d24b644b86dd125a09fa5ebc2e1050609f41348bd58bd62f4e06e873292370b340a185b312352f462d78a550b9214bc5194bcf8c6607ba5e6c4dd0d46230c24a8557136d2f2e042824c9793070c3994bc78286059a5e2c1d505212f0e3208214978308941244bbf8b662ef60a182c09777140c4f749c38776270a5dcc3f10fd1185e30b8102976f28342dd4523944a219a289c5a10a2618a42dd85230846233a4bdc2a50b0603bc0738b7b17660bc417786fb0d2225ec5dac3db0d6d2ece0ff82989763) (ReplayFast.packedGroup 6 0x6dc3d882cf11c505763f381590af61504266858304d6204c38d838515c61474287863902ba154436186b911421904559821302bf1d440f6897082bb05642a084cd04d62dbc42a87e70b0605741d0896b106d05761358159099a18e42a08ae30a3e1ec45b788550a1e147428585a10af61f9c049820b013209d4409871b07220e1404b838f0726233c38185d5089a0e2c428884d14c60f5c155847708de25540ca815f02ba0942381c71b070a1824317826b10261bcc37688a10cae190436e82e1042a2a1c2dd842908c606f44ac81848c731504571850f0a3a16842bd88130e360e141c783930c72233c2f8867f0d7215443818a5d0de61bb445086dd05c216ec0bb8463083e11d44284703889a0cac1d246b98b421ae435d86e90dba175420385ba8c7302840528a5a82b309ac409871b070a2164393885509aa05642d08b8f0a2e24f45698995004e1ccc05285ea82b321643938855037e1f9c2c1826b0b160d4c1aa834b10c2202c1bd81590ee62f6c121c9690ea10566393885509aa09ac409871f0e360e1404b809306aa0d2c168830f15de0b0415f85c50b8e2124428813902b2142c29b8703048618e431e84210d7a2852121c72710aa09ac1a589a30802014c0f68243174a13a4184472789c61c9a4fbc9fd129d27ae0db8282936b0a8c14649af8e3e025c04980eb01ca056438182c292f316244b7495f888a0b442e5495583ce074c3474331866217aa4a3c24b04a20204381476d85960a323a5c74b0ed924ce0f289a69237076401a8250922f07440f1868e92070fdc424474b87220e4c4f1874a91f31a8426248f18b5e0d4c04c8097057e0b141688147018a005c102829e86270c4c42648bf80de23ba261c4c312051c9e1c883950afe26d2366c5831631191e150828a853b0a7405f868e8b3f191c11c454384c206dc11c445b915e18a21bbc94716490cce223843f00350c3e2eb84450b8d09762a0825d0fa61edc133822684bb15045c9830f044e09743da430f84ce2d8c12ec3e10f5909565c88878844f146c5c184c11461081e5c186a30d7a130428d8267117d04a627489fe823b0abc30c40ad804626bc08a87870046091408a87c103a20474166828b0562089c6018249004612344d7845b02520c3c19980ad06ea003c48d8be516ca04543f4874507ea09543f141ab97721fb2094c30d004504760118115135e123422d8c03044e0b3408e81d10492093c199837d016205ac07682b7051504760118245022a1f02011c2cd1236089c6018be5025a116c1af82070e4e245c5f089f10ad6167c12e825f004607441278a23066606ac285809d03da0ddc2a1837302521ae4455811d164a220c2bd8b4e8a871b5436586d10c821b7430782130b6e1534021854110d220a4212899286ef1e743cf8541127e1b342a643738a9a04a62a0811d927e221a011c12d059a089c1038c0308b61c9c12e825f13e2167c2b2856b057a246c5f2891717c20d7c4af893311f2107c221837d06ee0dcc12781a305320a7c01182ab0a8623c42dd86e70cae19041418215023a13ec5ac875a80472f842da819d09ee0ae40868be906420cdc09485bb0dce1b8445086570c82230c170828304fa0854011855904f202842c6881717ee221c52b88829267089c166800f1236300c5f2812d040e1c9c48b845b17c209744af825f13e215ac00b81ad049e0ccc5b2837d06ea024405680b102d603dc4aa893292bf1e6c5fe879c92670b340d6824f0a160cfc49789331649255615587c7021a1a0c5fa84f89267232436848f997c216d45f1825f11e2005447c816d02d6033432782830ca622742fb86e1042a16e42dd8a010142145c547842510cd05b60b6825313f123e6007801701ee150c0bb816a8a87150c478c7d50fae145c3d5ca1711e1150e32782e10cba1b742dc851709f7219c06d875884bb0b3400a82271806116c103872713e215941a88543122e04b42da891b17ca09241bf81ad034607445f18299053e097427d816b02ee2254113824903a20934285826b119a1eac215886716ba1f3a3d5c22704920744126850b10f22d743e944fb801e005c09380f6866309f414180e10e65081e10382cd044e300c15e813f122e1e1a103c20b059a089c601833103a2092410381ab0ad60afa230c95f0245081e129820686630b3448d822718062f9419887ef037e1f02198c12d059a300c48d822717ca1f041058be10fde145c198445b859a246c3d5433f910206fc3eb4333849206ac1298274861b0454166891b044e300c5f287ee848b0454166891b044e300c5f28245061a06fc3f7430d822a0b3448d822718062f943f782cd044e246c6018be5025a0454122830d061e142c26a833197e624cc18e828307821fa218ec653113a228c3708954861f15fc6018227059a093c0d1845a861b1fcc3f78517179a1b8447c85b884ab13a419f4245935e1e1c08ac9af091a04b4166891b044e300c5f2801703fe161c08a830d048a300460b879e848b0c341668227022a097c007891b18062f9424681ff035606b42c389af025a0914433831d1106283c2748255182612e413a8351063602b405a830f17e90c762d0857509ba16345ff86d50d96143c28e88a10c821b7417082150b7602842128a8e848b04b4166891b044e300c24681ff0356161c08a824508b60c340d6801713b2)))) (q (q (ReplayFast.packedGroup 6 0x175c42a8309097e13ac083856d10a221641cf85410ffe152c285851b0f620b3c4f882c10b921a3c0a3815b135e0764033803e8a971314475854a8e37175c53146ad909a1d4402a8639163a1ab441b46398c720152356c3f5109118e615487e68c5f175c2cc415f85ae057a23ac26d153111c62c48966886f060c58143e589822fea02ac0550f250e16133858e86ab150411ec2670c7102663f3823d10b215ec2a080550f26026442a8517098218a45ff86db10ba22ac2c182a915522d3a04cc23d10b201543c980990c521b8446188d910ba03462c1838e813301543c9850b0a3e1ec40ed8355171a026406888d907c903462d088130e360e1436486d50d961ba445086dd14ba0b842dd8407102902662da80550f2605dc04c85db160a034204cc0550f2602641f2c85d071f0aa458c43558a1e14742a085a100aa1e4c409871b070a12fc278885d127e1b2436a86cb0da21ba445086dd0c1e29742dd8407102a233c4fd82e0847b01543c9839103f6161c11e8985174a217442a84bf030908f602a879303f613ac5d240998b6a0e3c1c9858b0bb211da02ac26b0132168402a885d0b6a1374409871b070a0e3c1c985750bb226dc44d86d50d96147428788a10dba0b842dd8177083e11d442884231621037606e884c832b147421b85c0830b145c5ff415d847a0afa062c29917120a5a04cc86100aa21743f3890300aa217426e893f0da2183c36a865711420d541a9834b0ff216bc0ca82bf0582057422e805510ba09ac26e82e1013205ec05487730aa611144ce40998ea20d541a9834b0ff2082c409871b070a026404b85eb0c12181431781850292051c00b80b9018a08c43e382a30f9a179454e831397a60a0a0cac35506a60d2c3fc805510ba15d413584dd10261c6c1c282cb05a20b3c3e687730f6206dc2c686d51142195c1708283117205ec5ea415f81da26d20aec05501a31d2c42e40938bca1ccc069827e80e30204075816a80ab1f9c06881950f9a01542c5820b10261c7c38d8391070a026404b8093072601c41eb80dd10921d440ae88510bae218413a826b154621543938859099a1504571880b0a16147c3d88955059a251a0aec07101ba0572038c84d02be1d441f28070853b16bc2e4407180e2057c3a8805510a2175c43085a100aa21442eb886104d6107c068814910260e141c7839308e205dc170865b0cba1ba436e8a010c520db428b88550e4e216452e845107be10e2038c1950f9a057c3a8805510261c6c1c28071053a21442eb88610b4228342db429d82be0f943a8407182be1d4402a807110aa145c43085d707ca2142038c15f04160e44049838f062621441f0829d00e220da189c1950f9a057c3a8805510261c6c1c285d710c216845db415f8556160c06880550b16082c04c831310c2175c2cd885110160b442d782bf05322e84274815e872b10040d881ee862706543e685b50afa0aac2c180d100aa0e3c1c985db04d6063c238841f13a21b6c37388ab0c820a640f6840110aa1c9c2cd8859097e1504189429d89de057e1f0883681bb0e441c989e281a30a74356889d032a1f340af81bd01a221543938859099a09ac1a5835306aa1dcc06e886110261c6c1c285410af61f9c571850f0a3a0c4c3a888bd01aa197413f86dd0e661fea189c5830e4e216415582990b360a6c0f684ef021a12b41898836853b09ac1a5835306aa1dcc06e8861071e0e4c14e415f84d60d2c1a983550ee60374430838f0726057c14ec65f0dc20b840bb817d10a211c420f89d082bf06543e6834b06a60d543b9826b17b61d4406888550e4e216431e8b9f03da1f9c2c1897081a306543e6834b06a60d543b980dd10c2204c38d838509aa06fc28b831d01a226c413e40dd86960d4c1aa8773032a1f3402a85d710a205f413582e10cbe18f406e88590afe1c9c42a81bf08022f6c0af87e681bb01541a5835306aa1dcc2eb885102fa09ac17086610c1e162c26685410a9a202c28585af01ba1ec416784490b91037602a85d710a213340ca87cd02fa09ac17086610c1e15042a883a315be1c6c1c281b70c9e2f6c46585eb01ba17fc02e4195853a0e540ca8860872b0e5442c84cd053a09ac1a9835506961ffc16482c70ee61ec428f8849086a170446486e2896713341358bfa872b0a741ca87b1058e1ffa1cac29d072a2dac43043958e4e21540dd851b09aa09ac2378391072a16842dc8ad115961b9c370847b0c821a8c25e84b3093207b42748211064e20da14ec46f0416026447787270fce0a945118b17051a07a414e48ef91de11bc10587e7054a288c1468039143523be3f3839107260a94511828d122e0f5c0738849109a0f7c3a8429d840a0a72381c541099a098c31cc51f15c511be2c187e684870904148419585961ffa0aec75107e2212202ac0550f9a235c3f34159835a232a038c33711de0c14038405582b2150426684a70fce160c135858b04160d4c04c83550696202c0ae886106f623c45d0829905561d4402a854d0a16171416782d10f621dcc0db8bda80ab1f9c2c1858b101602641058159094e057443088f117420a64155875104420d2c1bd84cd04d61c6c1c286c30d76192c32086a1032a090c02a846f0f6206dc11b825117b601e2237c2cf0b8a142c2988a4310a9094629085428487160c02b8242832b09ac4d1821510aa) (q (ReplayFast.packedGroup 6 0x10dc13f827d0bd6034c2f248238a6a111c14e467587ee19d2409c43f088e28ca408c43f088e20aa3ffc53510551fee29484a28ff3142c28f849f03b61ef23f3c2d105811f361dd85708f63256c1d4820101351e4e008801900361ada3c6c0190022006c00e4751808e297a3a5c2d914d11cbe43c84c510f51c9e43284450ee91c7e2e3852d0e3710fc38846f784ce28ea356c84107d221ca199c9b913921e0a01fc03f066502b601f80ac804700fc011416d807e05b2186c03f0619091601f8244822b00fc08a412d807e04b2347c03f13cd004601f8010803300fc00c4651807e1e3231fc03f1021006e01f801a8c7300fc479460b807e26b22f9c03f113d062e01f818a8b2f00fc37b409b807e026a2b7c03f1129152e242849e86ff24d41e84249810a09241bf803902d5148e299850583ce0c1c25244ed807e104c00c801106ba29b224ac03f13b21e340088a6c879b21f41f8886a813315d41e680990f3e1fcc24a85730af6221c2be88750a0a0a541fa8842852b07ec27689010636252c25c848b091a20ac14a86c68a0b0f342ba887d07e212562ba886b079b02642be857b0ab20f343f887eb0f0e1fa4275849516021fd44f0889d0dc22e043144495879a06aa20ec2670be627821e6c0990af615cc1e6879d10d2107415484950c5e222428b85590c5222cc4f044958af60f3443d83f110d10f3604c8ba30f2a15cc2bd857d079a125403284fb87ea1e3a24ac09917461e641f8879488d30b3c14e441d8f3a0e3c44043cd8f2e21cc5d187ea874f15641c9c65104f90c262ab83088723135424a4337910621d44438843012e0c6c27281ff1296240436385df060a2432184c51b09aa28e204cc5750132216c4168735072621aa140c0dd11050266184809910a61cb4412839310cd026619b809900b60a041fa88470e42206413584df073e06b4516850b141a18a219bc57b066d02662bd8099066f215c4148731072621a204cc57d01322074392884b0726218a04cc09906120e44105811904f615cc19b8065106a1c5c407883907270a042aa855913c2227432f86e10c150cde15a8a3d0fdd01962748acf09d2166c480833709d2019219bc03f0636252c27484b7033612e4282804d091a0bcc008829586060e9c19b4065807e0c6c5048901009e07fc100829514da273c22b84690136019419e43918fda20f443c8bdd14790c2606e8281813215f42bd85750aae15641c883090e76222c43f887711121fd413583930f020f3420e82810b2e194c42285f711460c6c405845509d2221426a89a31646125a22ac31b0939107606d886c879b222c0d681bf036e22143df8a2d0a5614cc5418455077210744054309872202642bd8573079a0c2443d85d709f6148c440896b1082165c1c981b70efa1eec16c85310b95148e2bd857d061213ec04c887b10e6175c56784bf0aea155c2ac81bf0502194c45184950a16152c2e144fb81b621a2184c099041615f408c85590612148c27d88650fda2fbc06d856f10f22d040df84d5160e0a0441e865309d20cec2fb89748adf289424284e3094220f40d6859689f700fc29181190bae2b3c4c788d3097e15bc27d883f07261dec2cb89c905b21cbc49d830f0b9616b45f38535140d165e2ac82810c7e2bea2b7c5d70aea155c2ac81bf0ade20e406d839305021dbc32988a3092a142c4af880a8adf06fc02d826b073d148e04c857d0ae621bc2eb826b11a6165443884bf09d206fc41d805b073d0c2617a80990afa155c2b9830910de175c469859510e212fc27481bf092e20ec1a9c98115f50c2604c820b023209ec18487ed056a1c6a184c2f50132155c2ac852301b60c242b78a2506a621e22b7c3f510790c262ba85d7131e234c184890b0a9716bc405452385ea02642ab88650bae2b3c4c788d3097e20e4433826b00b606fc4d18981092d0f362ba83cd10d512ee5d986c6879b0e441e6446f860a0bb21e6c55913c2194c2fb85750fe60464105827b057215cc1e6888307a709ac5548400879b15d43f98119041609ec15c857307261dfc40585af05a20afc534829914aa2bb21c8c57d0af615d41c883cd111621dc44487f504d60e4c3c08443087a21b4541848b07a6221451e88d308ce2b9c208c95b052a273a1e9c0db0ab215cc0df84d5160e271442281ed09d223a21e6c4450af615d41e683930efd0f362b985d70b2a0f341c988230edd0f3602d83d304d60f321e9c3f510d10f362b98595097e234c1cf820b072612ea1cfc5590c2208521c8c09907220fd443243938ab2035447088bc8723082c04c8bef0fda15d443e857d10de15ec43d8573107a2adc2748a2510f206fc26a839108220f4a1c8c5590ae615bc25c886503da036c4e240998afa15ec2ba818107f60fc4435809904d606fc0ad4353837e0a0432988a309aa125a1a5c26b02b50266434809910c5056e2ac8a5305c103762aa855915a5026641c85230fd1025e44388751086256c44140678f6629a443340558a4e153201fc03f10ba212402a83f70ea1015601f885d10921f9c1ee80dc807f212431c803f012e214402a809910c2175c237859680ab019c3a8805509ea0fd441b406780ce20dc1ed8848812f21241ec803e80cf015427a88be807f0264430805507220d4c04b8393069621342c088490d5a0acc58e85991632166c1e783cd106e) (ReplayFast.packedGroup 6 0x10ac2dd86e7114206dc47981830661274e167890e93930dec160421b8396086c137827101351026153840893730e2c52e49b189e20e6c43c498193021ad21f0c0eb01ca0f84348425d84ba21c24d7c0eb01ca00724d6c1cd03ba1bea4d0c895051d263e5c2809a930b25e44374981820a267a4bac58911d10cd62d7833492e30b3c4b446df84c21bcc37486de92df160c15585af05a225a615f829912cf095c5d049618d9e026a4aec3ef0f9d25561f787948a2b145458888f282c3061c0b0494784c206dc479821512770284316406d8b5e0b440368906921f243c48349319192238248bc3ef10c501b616885af057e08bc01f891c8097012c036490f853e06a415f490b87de2002483c29f057e095c102490388521454479834902f617c2479c26105c123c61518b7b059616bc4da88ef81ce03bc53648eb85462ec2474c2a312dd238613485ea919317941894823859e29a21c4c81d10450c5e1c483169047212c52887b48f2716bc3f3814313b6208c3c94313862609f245fc269153d22ce04086fa913f161c5a34083810605aa44ac0e701de1b1a430c2c70179216616480bc909b07ec4e941a1834207ba41dc13f0b0e2dec04d8201053120de07280eb0db11ec607280eb0d6d1bbe07280eb0df51b7e45086ef036e193452746c58f7a18461308a468c030b3440543318b4210ac2dd86e70cae0cc22c9c58704020a7a1bfc2a51349032e1dd811106fe032a1d7c619051a0ebc14545598afa218a26cc57d0eed12de2be86b6892b00cc54244798282032a239c43b146501fe03f816a8697004400d834a88d700ec25143d381d601840c6812e86bb0d7424a40338aea00ca1d7c0390d8d0eb62bd8888874f15f443b439f81d62a221b8c1db0dbd0d2e00c86d6866f004400c801b0d5d0cd616785c4861703ac07286c686070284109412b83e6243a06ec0dd07b20fb441d40dd90c60f8441c406d80da026a04cc26b15bd00ce01987f3033602643a2857301ba0acc59d40dd83361e1c06e855909c613a43f787e3037e1fa4498834a81bb1e1c0cd812b00ca2c043fa826b01ba1fbc53587e309be164c26f87e50fbe1c241cf87e8833715ec3f8412b82561fb4274819a82570c2c2b980990e8a01942cd87ed0e1604ac0cdc7e307da1fa2095c31b033612dc25c81070256122c24688f5067a0cec2a2830301220eba185c7870ab207b418584bf09c61fbc0df826b0c22083a185c1ed0f0e1564135830b03da0cd43c3826b00ca15cc2ca85db0ab2121405e85af0ae21fb41dc87e90c0228cc56e852f0ece0b44409829c866b1e1c13580650ab229ac185c7ef037e184420040658afa1faa019c099006601943ae857b0afa0a9c443887503f60a060868296811f07ec14b40658ae60a04047806504332e8c08682a9163a24442cc831f079e11ac4ae821902690a06154857300ca023c0adc10d0d1e166c27584f5063d023e04c82a910a213ac2b9859a80cb0aa42b986c510a900ce032879f011e0cdc4458033050102be4d0820c806701943cf808f066e222c2ec815b036e1ef40d6826b0af6221c24280990eba15f443a810d0aaa156443585690efe063c19a884309be0e9c13f80cd025e02bc23c8443087a20ac29584a300660c2a057c555072e02bc4ca83ad0a160dc425143a784d6194c44e860f0dc227442e8841f155a154219ac48509ca258419a415b84d602643ae857d10ea04342bd88870e6e0e9c1e9815b083e137c0bb884308e611e422b87b0866f02643ae857d10ea043413d8337110624bc26c434b8aae0d2a26cc4d507a50cde04c875d0afa21d4086857b110e15cc248833709be0f4c0db87bd0a62202c2d782cf08be27642e484b1888213b21e9c26b0ab215cc13e86530bee29e2047c0650f3e023c441827b125e09ac04c875d0afa21d408685590ae609f432985f713421002047c26b10fa15f443a857b110e02643ae8735105a216c2b9808f108621ac1e98836811f043418d84e5066a182c034808f120d0d2e26c8a1c866b256c48081ff0d8d01962588065066a15cc2be896f10aa21dc3cb8a3d01ba21c219ac0990e7e21443af8a3d069501962588335013215cc155873f10a21d7c2be875500ca1d3404c82ab0dea1d243a7826b01ba137c3ac8753073e164e0d68a2d0a161744571439f84d615641d3827d02b60e7c2128431113a02843708a1e89630cd42b9862f066a02642ab85590ae60aac428857d0eaa0194580874d097e138c3ac89d704fa1d4c32982f9147d0d2e06e8758866b15cc19a85990556026442883350afa1d544c7874d0eae1cfc2ac826b0696275c13e865307a7183c430434b8132213442843358b2602642b9885907a6214442a810d0b361a3c27c8335026a05dc2bd827b0f3a0cfc1a543d390b2164c2b9889507a604342cd868f09620a5a1e9c59310b215cc2be88630f2e21bc392884b103a21c441b85f707a5225604c85590e7e1d5c4eb826b04fa194c509860f0e9a21862e88ade90bb12c44ae48598b26026451e8858909b02643a9857d109a1d5242cc57310a221540868ac5063e1a3a42ac57b0afa21ca428c57b0eb5164e04c82ab0afa1d542bd875b0eae1bd43a4874f0e7e164c2ab826b0ea620dc2fb88a3109a1d644eb84d51346125c02982f505f22d6c3a6484d8eae2894424c3ed0e9920de2ac86610ca6))) (q (ReplayFast.packedGroup 6 0x10be44084f3067604ac18286b484d311c4028416d80a211c4134416180de0a9c279812b06760c1407188f4825f0414072813280a304bc0b68050825f04bc0288161002e20120b0c12f0f3201442c182ab04d6166c3e9816109d213bc43d88790a82089c40287b70b5e25c20b0c12f02c221bc41e83db10c90f4e33b84ac82c301442c182ab02c2166a097c0510b060aac2cc85db00a204bc00b80bc834f2b1c51140178b060aac47882cb0b5e25e400b8a23034e06941e944238b2e018453641878a822dca0b8c26b16e904be028812f02db0aac2c189a4825f01440978795024e2d0a097c051055604bc2c1859b02da160c155859b09d203720b6c4e902c30aac086806d16720a5a097c127025e21a41ec8872825f160c155859b017a25bc09784bf0b0605841ec87211032211c3ba854104d605b436186f30a9a154456b83a306ca18320b0c5af0eee218c0be80df0c2225c43da412f8f9e0f643e84127855625e2036c58305560434347405180da21f402889751121038e082829a80a301b443e80e310f61f4c028887f10ca161c3958939138e240418d8013021a182c1e7817108be0bc4034812f019a03ac01d8779067610d425f892d11c90146036887d0f32038c43d89b70fa61e642c387291042213c08c86d51142195c32089e70ef2201402881270f6e02b44d789f8824f1de416885af10fa1e64394884f128e135c242891d15de15c421f83bc80a321f43cc86d511421f4c410884f0e52195c4f3877902322014168864100a205844d7883d022a13844a387b680db01b40c38975024d0f4e2b882c307a310641de4389885e1b9c1b6c8a10cae279a0c3c06d0f3e1f6407188870e6a20b442d886b030e222c1ec842b13a221d437388a10cae279c4f1877f0f7a202c166816106d9061e036879f01c6221c1c4877f030e03ac0728bab0d8d0e2643587d902fa037c30887bd10160b3c1c48161117d0e26435836d87da210a0c3c06d101601b4028812680db255403680e3030e0a8c07380ef07a622442c3810d0d1e227c177418780da061c48589b70712250436586dd0daa22841f787211032211c43686ef0c522744056836d08460f420c3c18711210f4e1f7886885771b542c64187936e242c07186d507de1f3c43481870eea0b440b083f9107101b64aa890b00da0a8c3b6897905760a345d882c7128a05f41f18931139a1ed215dc2a312f21db436586dd05760f8c1e943e7858e1efa1e9c14912610aee151897907c60aea1e8c5150f650aee1518bb10eed01b603682bb136d0e2636586dd071210bc3ed43898d961b7436a865711420f9a15dc6d512ba061e1f7816d8cae228442387211032279a036c06d136d058618d897d02c101b61f1806d1281058608689cf126a0b02036c95d01c601b448b86cb0dba1b542c4810d019605b42c982bb02c20fbc4e8841f0f66045416686cf0df6236c040818702d505862c9873b0f7e045416681608577190445089d282c31b6404083d3013604fc0b0416d821a1b2c36e86d511421cc4414885711120f4431489d10f76108c1b6851480db1b5402887250cae2284431806d0f6a23cc0c1838880db0b443c9405185a216bc4948589021a032c036860b0b26014404d818d025e018422f82ee81c7038c40280e310fa05b43cc82bb0fa60a8c43283dd13090aee26787291042213c2538119164a1b5445086570c82279c3bc8947135e008c3db416d900a1e6426787291042213c0b687d305461db443f85a10b1a1b5436588a10dba23ac3bc889b13a20db448187b7058e0a320b6c4cf0e5220844278119164a1b5436588a10cae190436e89e70ef2251c3db816d13f221fa0b6c2cd0e5618a44e8850b083e1b3c2cb85650b6216cc3c6808502d205ac15d816d049927e6166872b0b5e165c367843f088e276c3c649e791c2232646482791655238659888e105c1273637388a111e524c643b842f0eed241e1ec886a88b30b2c14542699122049e45f886a81c7038c4bc8127112221aa093c0e312f20fbc45f40e388b221ac07184591001038e22c82a30f9e11643ca8459094e133c59286d50d96228432b86410dba2734066812701c609a41f3827f05061dac37c877104ee09e40de85e104061812134c4a7099e2c9436a86570c82038c06688a10d921ba4483827f0506157413c8a650eea05f417083e304d21c9440e8a9e920f03342c48283036e1dd40be890704fe1ebc17087a90e0209e449840e38232052440c86ef0046038c3d949cd939a043444840e384c206dc45c8215050609dc13c804301c5273622c89e7139a2c9436a88a10cae1b2c36e877507cf05f41708269085e217c418873917ae17ac0de83e7119127364f384cf164a1b544508641139a11644fc83e30eee05f457a49f9894e162448387b293cf133c59286d5114219044e684591122129c3d983d1859a008c2c483d1053d273613081b711e6273410a49d384c206dc47980af139b05dc4e6406d8b1201b245fc3d910e9116615184a707b20fbc42d882d0e6a1e7c43a87d90b12043440584590efe05f406f842d0c221ef4483888b0b42274449685690dce197413c865717ae22fc17049078b5e274a22cc3ef05460f6443a810d10161f642c4879f0e6a20b442d84a7053e01b444589e30f7a008c16683d1920e08142b685b3012a11641e849e38b42) (q (ReplayFast.packedGroup 6 0x1d4c1e687b316c21fa405e85830b5e24a416082bf028601e43ca82a9053605cc58e83fb107101e611088650dee197432281490302211c39081b70c22150c128823701b2142c03c829d013a111c46d822d0e2100561e6818d002a1d5c06581b9059e20120dcc0db0f6e099c05e82d10ef228d45ed8611038a1e643f680d110f106ce2e38bd906b9032e0c680150eae1cac1e6827b0fda02f42c181b300fe03d43bc8b4d07ea032c41e84210f322fbc5ed81ad037e21e42988292836702f42d782c10272036c3db826703721de451a8bdb083a0b840d981c304f2197440b862500ea05320dcc7b704ce1fb405e85af057e088406d87291042213c0a483f5107a10843cc81b70c220a0c0bf81210ca617ac30585f70c6a000c0dc820d099a07ba216c9e11792253a125c52d0452092a210c4f512210fb621f8bc6802b0fc400a435d8826112203fc5af0bce02b42c189db0fce050c1ae4015879a06343a280bd002a0b3c16887410e7a2cfc0be83d90c2201fc3aa403f963a212200ac745017a16bc37a87490e9e0b0409c801513b200fc39e8b3f02fa0f6421681510eaa189c312889d0cba279c03fc3ed0e7e1d341548b1c807f16bc2f381430695005605e85af058204e43a080150e7a2cfc0be842d02a2189432e8972802b1d043a280bd0b06099c00a873f05520a640fd875b0a82089c58c8758802b16bc160814315de24a40a48139057e088437a87490e9e09ec210801f01c203dc36b8611002a08bc1158177007e0d2c03f809a884306dc133860b086e196c32e84210c8a225c11c825104fa144453f460b836e099c2f587331172194c324823704a201e22f3c4470a6a17222d3c6a113e5156e4e5887c87df0fc41f7875c8913161c0fd88c0879b063424483cd0eb912260c6848913962192244c18d091112962f2873304f912261fe89cb0ea50e7e0768b56852713bc252849f060a1222104c0ef03d20a4a007c00f041106360c6839e841313c415982088a7b121c3fd451589ce1282043c52d059e08a40b7824b04e2021a256c6050bd62cb4189411d8566047425688e70d8112b607789aa889f0ab4226c1df051507860758690839f07840e7418d831a026415980510fd20f643f58b1d07da1f8a1c4c26f1781080e15682cb0c321db45cd80e70d81073e0e786c08133014404c87ec82671504099409980a202643c340ff87660edc07f40998132063402887090fbe1f943f48203089a113c3f58581095a1fd41c485a6895b160438584ad0f820ac405e84098b5e0b2c204828b09e7069415f44ad885a1f7c384817d01be09ac56e864f05c209dc13c81bd0cba179c3128623027a0542101c0510fca1f7c38482030fea0e241ec87c10fd6119615885148407080c3e082b10fba16bc165876d057e0a2c07380ef074706943604203885a1f943ef870902fa037c1b6869f08ca09ac1d18add14f6193a0c1c8891102168456940b382822e6400c4099831a01443f487670166112c028844f0fd616044e180990b4e1fd421585a10fca1f7c38485bb0dce228405e89e30f4a02b4360801f0406024e2d0842b0b761b9c32b85eb01260cc204cc44b089e1fac2c089c3089a13cc3e083ed0fc61f742e9855b04d61f743f287df0e1212b43d285a303061b0c04c87e314d61fc4266853d0aa214444d945158b022692059c05107b20fb43f587e30b02145405985a78f820ac44d240b38fea10ac2d087e50fbe1c242dd86e7114202f44f180b30f4a02b4360806d0fde06fc10183308a2b0fb43f183d90fd613cc3e087dd016614542adc7ef0ab61e9405685938d8203ac2d782d10e160afc3f38229044a04fc40989608ab713540df826b0fca1f7c38481830a361a9c36181570a9a28e43f8853b08f604a228ac26b0fba1f943ef8709095a29ac3d285a30fe21b7c0c18541099a297436185a70b5226cc2a844f381da0ac448f439589aa146c5c1839489af03b41588b6c899f03b449944ad8a620b642d780ad01661724360881303ce02040b744ab8772051a10dc29101ce03bc36041c18382086a24dc1d503d21b1a23cc21314ea0172036c06900d90636028818c81bb03b405980dd052102ce07280b2881316bc477876c81bb075406e41839142195c479827d0506060c51743e181d6039434e40b3820e02ca1cfc0510fd90bf6054862c84d3126c2e2425d8a620cd212ac1e30521086e17e8496831b1fcc1f787e882db07a40ea869c81bb07a436040b3877611e2036c30503ce0e7a028c051054e02cc0b6858315ee2c645d18a2b063e166403685db04aa242406e887b10ca20f443787b71362146c35586a10e5d056e1f18906826722ac37484ab0ab62972097c0e7020a04ca059c05102da2e8c05982a70b0621940978827107904be0ad83db10dd02ce0b68051016601bc18f806d01b902ce097805102da0a9c2c18b1902b60c8406e823b09ea266c059803b1169056e153858302b504be028812f00d60144153816d0b06277c2048109131d04be02882a702da160c413805102da0a9c2c189df08e204bc0848b1904ba026c0c681370436160c153869307c109762c18b848437042415388730f6207cc10d825c825f0a9c09783210b0604cc47b80eb0f620bb44cd83e082db05b443e8269112111be28b889a88bf0b442e385c517762042095c737110613cc19d812b08dd) (ReplayFast.packedGroup 6 0xf640924265945612fc130861e846b09842d08a2b097e17f421a86db0dce1b8437488a10c5619040cc8a6505c2084c53a820f02f609940a982350b1d1a363af875b04d613342a087470d1a2b8a3c6c5830f1905c63af875b02e21d62375c71d0a3e1e0c313c3d9017907ae10081ff031607ac0188136873f16845bb85fd0f4a0e7c3b3405f91ce017a227c4f515ee01bc3758b9c83e3077c2788b190c4e2d2c5c686eb00de07c4129844f067a091c139c3a904e5189e0ef84f10c4e26445cb452591fa1494262c6e10d4613123dbc7b70a3623e435d462783be13c431347b784ce25da3d5c58304311e6626588868f271b3c41d81648f1b13e42cd4779909a221c21088408eaf221c56488408e5f078c0e886c68097062c09881370212012a395c72b109a221a395c97917461ca61ed88728def0be428b8ad9161d1b7e4bd8abc82db0b2c22c88e702d9131e263840c873f075c1cf46b785ce0bac25446ab9446239c5d642f183f62292061c8c508b21db4061803905e11a7e06689248d1b0f6428f87408c8b1544225841f150118fe0e781db0182039416e82c08c4f159c58c462386b616c44ea461f8a3e163a2edc0690ab70f6c3e444f3911622542d784f2807b277c2c1899f05322bf4317810d020a28ac0d182170db203bc0f48031026e11b40c582010079150e3a3875f0eda0b2c2d78b6700720afc06081a50dad07ce05e8583133e288c55e82cb0532166c086810501de12fc43b86d9175607cc44487a107b621145648885081b06ec28d87aa807f00fc05e416d83be05b21f3ca2b097e160c57e81a303da082c0d686e70c820844029813708da062c100803d159207a45da8690807b07ac27c803d17e9099602185eb0c0a17fc30f805d04ca0ca41e14265881a0edc09e42318b06267c11b8299017e00e422380f283fb0b2c1f341dd8b4210d42dd86e70c82277c2c1899f0532041451581ed097e049455e81ad00be068c108869900a607a409b87b903162dd410087ba824b04343da83b30212041421a85bb0dc2066406680ef024a0f6c1e186990f5a0bd40fe8bf5039b0ea404d40778e8e0b1c3a0405f80be075c0e681dd0d31017e3c181e303a21a7201fc8e7051a03b414580390b06267c5158299021a254c0d182170d6e095c1ed8ba109d21a4200ec03f031a1d5c00a87d3046200742a187b70f32213c40287ed05960b24150887f0ef228d42d0843501ae16ec37388a10bf618ac170815507be099403b886f0b120a6c07d812307ea017a2a1c2c7100910560ea8920803b005401f87d30fda063400e855a8463005401f87d3100a1fb40c68757046221fc2d0841510fa007416382c90f6e1de451a8261086a2ae200ec2a51446160c4cf8237053200e405f81a30039144e0a18a60887f15ac2428968886f1ef421b877e88570b245d743ef85a60a2c14689150072074436c43d9858e0794145403f87de005421f818d07e210ac15783d9007e1d5227ec7ef0d5e160c5bc44e195d61864561442b87de0054118843f031a1d7c39f842b0e8a02f42c182a5133e0a641ec89d10eaa1b9c08888a1088e1cf40be82e104c21d04163823715d2288a223c2c9046e288c0d18a72887f06341f88742886f02b450143ef831a0fba20ec05b09c20852198c29f0b0e16244394231866208c420e87ed079b02f42d782cb16ce0f3415f4079888e01e220ec23110fa10560c689ca87db1a3422943cd846e03042c182a51446277c01c81a514d90ebe2c4829e87570a843b680c1075d0e3e17088b102a10d762e385af106508c61f88230869f0a84484408981120fb2198c231002a0a761f887d2852702fc4cf4231831a00543a1823104a31d1405e8583054a267c14c82cb0eda0a2c05f81a300721b5a11bc2a5051908c60c687430bba06e63a385af05962d9c2e285c717b210545dd834a832f14744c940798a5e1722031c5af09f9005603183cd002a06343a9886510da1fa42c185a1108e206439085db00f2065c3ca82a9160a0a644338a4b03da145c0dc8868832f09ac0de8a3b12a2197428788970dba2c5458585e480f31fa42d0884710321c8403c826b04da1e542f58b05161a219c44e86e10a2501e651d89510cba143c44b86dd161a2c52031c015079a01e403185db10fe1fb42c18197160a0aa45258879053221ec28b81ed037315045a88628832f1ca4410884f0f322fbc0c0c07f035e06f406c86290dce228432b8a9b12b1036606d851d0a1e032c32e8a9b12b2233c44e84250dc22742065c897125a09fc049c42514fd01fe2d080db129e193c44e817f0dc2274454b807b94022c8203cc3cd002a0fc4031c5db031a1d3c3a486f50eae1d7c3a2842b13a21b9c45080790e7e10dc031833080f3160c58282a914961d6414c875b03da2d4a031c1bd0125005600a818d0ea60f3403180bd059e0b443d98b610eea2f6c3f481c5036e160c433838f0f29018e00a818d079a01e405e8775032e21943a981810b5e1fa42c182c1027201fc11989f1124e032c3ca82a9053605cc0888113163a1bec46d81470c7e018c03d80b7069e0eaa065c0d5117a09ac32e8bdb0c4a06fc0a8841f00cd01fe2d782c102720afc2c180d503021ecc5b086f70c222f6c32e8795038a1894154886702a22e14349841f14aa08c203cc015079a01e43f4807f017901e600a8865031a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1a052c2e10c9e19740de80ca812300b404881a705560294398885710521f5c3ad818184d60602052c02d0122069c15580a50179077602b805b1315036631d86bb141608542a88057131502962d0826b099a03e406c80a481f329944638a6e81b309ac266854115c61474071801d08ba036417382eb0d6e03e435888a107ea2a6c4c540e38092010c02383d30425036613584cd0a822b8c06c826b07ca13342a08ae30b420774071823d030e1474287850b0e0e078432e86610dba183c2dd8551084a233c04e817f00ae0e842cb88cb0f9215ac0d684ef093d07862a084cd04d62b8c28e850f003a117454d88cf0be21ae433f855107ea0e920eec26b0faa1cb441280d8830f09ac3d187a90e021ebc06c40a584d613342a08ae30a3a143c2d087430dea1d243a7819d0cba198436e860f0b76154421288cf0ce602a405281871195024615882a501221fc20eac43d088602ce05985b10031008e3be8023156a24ca048c5a1099a15043a2823d00a602443d240e98ece2afc56089a681231d9c13583e5017a1fbc011893301d22b02016c02d0fea00b43c3802d0122069e3f8826b099a150438487e50fbe1f0457180d90fca1c243ef80e70ece1504266826b0b4200743a2818f033a196c32e86610dd21b743078a5d0c8a16ea0cec26b15c6147428780e7003a11741708073015202842a886c30d761ae43208673042a061e0de85e501a605c2048c7f104d613342a0823d0f4a0f9431387ee805b160c01680910f421e740c3819d145213ea0cec7850f3a15043d087910f161bf45f0871d0f362f8c5718629038e06d413686e70cae25620c3c5410b42160c37585b90db622ac05e829903da2d3c3cd8ac907b21e3c3c184cb04790246016858301221cc442b88291112168402981310fae2a8c4408a2903070fd442041718dba280406541318efa216407bc583144608dc4c38ab4812300b42c1826b017a024407b87db01b604c45148ae68263160c0b8888481ef046407b84c7110a2b2457340f78b061efc0fe83ef144608dc01c8b7901e502462a084cd04d6160c2d08b7500a608f4034809101c628a407b8ae307ea20d4407871701b103de2668541047a1e8c166802304d62b8c285829913b625a410285b3044a094c5e58a0481c71684029826b0eca1be43b8876b15c6036603f81bd035e0362048c4cd0a8208f42d0805304d62dd43ea872d104a214c3bd87b9059a008c571829913b625a403f850b040a16cc0d6825312c60cda034c06907b21d8c16481a680d31dec3dc82c900462df411b4053917a22bc2fe402d8b0601a4016873f0b3613bc3c7829b021a0f6c3cb402d80d2160c016875f0b3613bc422897900a501ce135862d05c1014e1ed8876805b038c2c189df003a01cc3ad873110ae20a43eb80e70b361df425f818f012204c409b810500a603943dd80bd031e02b416684230d6a16cc2d8802d002203d6221816a81cb09ac5bb81b717861b9a048c583019a03ac07286b501221eec05680bc812309840db828305320b6c329407380d2038c2c184cd0a8202f407a81830b3613bc4bc8541099a09ac00e8ae30a3e0a6407b8187031e02b416689db026e08144b48091044a094c2d98073049200420c3c1870ab60f6c41a880f0e2e039c3b741878fa2212c40e872501ce1dda0c1c26b0dea1d243a7874301ce1cf4571850b0a3e0a643a080ad059a276c1028969044a094c2d9824d010a0d2a07ac0bd00d2038c2a084cd04d6160c571850b0a3e0a6c05f80f5021a166c27780f70306156c1ed8835101e1c5c073876f015a07820c1c7d11096207439280e70eee02b43d840f78f5a0f6c3da40f5853602fc3a080f501ee0b3401d8039087e128a034c0e300d21e1437e87910f421e743cd8be30e3a0f940da862904da1b6c4558b2f023501a6071858300d21f6c444888504d6150414c81ed169e19dc2004171837e0a0c0c3864c80d32f8407180690fae220419f8b8f0306145c2df8125863a0f04141406997c2038c2c1801d04d6150405e817116ea1f54396882510a62b8c14d851f021a04143dc887107b620fc073877b015a1abc0c780691375039e2d0836d0dce17f2071c0e7157a049456481e501c61e843ce878f0f061bac265838481c7039c55e812503d207940ea85830d1a067407186d8833b00744c08a2b097e09ac2a08ae3017a147c26b81dd0ec504960738abd035a2f8c5f080e7046e160c0b88979053604140928889110a09ac20681fd017904965f08237157a160c4ef801d0b4207cc440826b0a2e16e414c80bd058e0f9a073c58b024a039c5648757108a1e3c13584cd0a8202f457183d90a3e1eb2073c583046a1cfc37e87910f421e743cd80ed01de039c5ba87610d3a09b421a819d165e2d4a11acbe1024a160c0b880ed01de039c14c82351112221436c826b081a068c3df8861144508d60f685a1046a1cc442b88810efa09ac28b84350bfa265446686e701522cc432085ff08f108d60f98a23034612cc35741f384d615041f28ae3017a147c16387b8824b2294191878d03e61cfc3d0879d01da150437584cb0ec22b8c133812483e707b4066868d01da03bc07381f314462c5c0f286b30db21ad411a869883e71a34144826504d602f40f981fc84cb0994394810d133d09960768265024a189c3b14125803a16844ef899f017a) (q (ReplayFast.packedGroup 6 0x253c13b8279035a06dc0de8a2d09420de409d852b02c609141668bbf0ca2004417141638df21dac4ac413b8f521c040c04125834e1cb40c0410f8dce19040908212808302b438382010ade2efc4ed8a050886021429985050082059c06086be81271dec1698a23046e078c0e88b6880ff0024016857f094e01ec03f87ef0f82138c049850b0a3e2a545164093894e01ec3f7848504d616842dc86e711420b8404984df0fc629ac053c3df0fd501fe00e84a700f602f42d0805300fe28f415287070eca029c285851f145a061c0f381d3059a1afc0ea8141057a08fc112856f02cd029e2d08053017a129c03d807f147a0a94383848509c609ac2bf85b90dce2284170809309be1f2422a83df0fa1024e2d085b90dce1904571853b0242265c25a407b8a2e01ea03fc57f0faa1dec15282c905320a340ff80f109f901ee13585a10b721b9c45082e115361b84351864109aa06c40908751042500262d0802d00121e443a7826b01f213544298a3d05561f92004c02d003a002439f878b0dfa16842bf87870556277c14d82990212041410081ff0d3a026c0c5801f013a01842f5813701de03ac3c287610e6615a2020c0ad02d6059404081410d7d002613585a1005a15fc00e80090086011c02086f50e120aac14d8299147a0424082820103fe1cb432c809b031613540308213026e18ec07586dd0bfa1be2036c5170b6e1b9c37186410c1e29d410985530656017201fc743054a08c41454009817a09ac2d0802d0afe129c00e845d007e1d143ef80930f82039c3b3818f014e138c242807f09be1f8c036807b086214740d788cd01c2034c004862c80f7129c242807f04d6007422e807b021e038406983bf0011028644b86dd04fa280453f40098b4216ec1c986e704ee2284320800905c218dc05081ef0419043e24285a1003a06bc20f810e80db12440d685a3145a0c34166852b00da14cc51981eb0d81043e242826b0b420a0c327864d0ca6227405086e90bee1b84106862903da142c2a384b9121a17541978aa080ff039c13585a1003a117403f84310a3a233417e899480ff01fc2d08171035d029e3e087ef0a2e06fc0b184d5024a2fca049c7df017a16842bf82b109ae28f42cd8a130ece1fbc25f87e30bfa145c5b789950dee0be437083a1073206b40cc89930d3e0a3a01fc0bd04d61684016857f003a117401f810f05561d24073873d012610c428e8a97119a1b9c37186e50c5a0284054809f0c82183c1b780a7127a265417b853b0eb212fc3a6848503e612d40f6820c8127007408782ab0e92039c39e80bd0b4215fc22e807b027612fc26a84df0eb21d340f981e1019a038448c849d08aa0c443aa8235112e1b7413e85bb1402024a11ac3b301c209ac32e86890c761aec17080a1015e03ec1e485d308a20efc05383930a1e29fa0f0c09d04d6193c14180a10ca617dc0f041f38eb212140d681b7145a12843a085330a560c1418682cd06961b5c0f5c5b315dd07861358283015e227402686e116ee18a43a0850b13b6165c18085b3069506be2dd86e70dc2195c0cc828304fe06b42b084a105ea0f0a09dc749094e06bc03fc0e101a604ec212807f112e1b7450084a50ce504ee00e845d00f6039c13585a10b761b6c37386dd1142190403f819d05c20ed42e980a10c0e2a1c2f1813a835f007422e874900f609ac2d084a7035e05c6212807f112e05c40de828280ff007422e807b04d6197431d807f033a0b8429f80a10ce22a1c5e741af8b7624b4373865d0cae0b8414180a9035a275c5898994821f09ac2bf845d13be0a6c14c820103fe043c51e8109013602740d380e700f618b4218851d1199069e172882502c713545c7410f853207b413585a108ba1d24073810f0862147454b88cd0dba18b4050807f127a069a087c9df0e92039c39e856f017a0a640f6829b04d6117403d809d0136043c09f86d702c618ec03f8401034f137c3ac8a290e99058e00f87490b421b740b88b770b7603343a0841f0102058a03fc65d0c760c0c170407b81ce1684039865d0dba01ec2dd403f807e0a941558742807f09ac2d0802d0afe00744ef829b053208040ff803f0e8628f4086810503161f543e886bf0a2e13542ed8995026e0e5c01d8bf50ab500fe2bf80bd053207b42238a1300fe1b7c51e803f05120b1c0f5407f942609ac39e874d0bfa137c3738641041e06b45118077037628f43ac402d805a01fc3d087391062217c44487f50b060a9415587db00aa1d7a06cc37b177a2a0a02ac0db0a82133413580910bd6032c329860f0a9a15441b2860d00a9032e4fb89e0812305fc54d80570cbe186c31e847f0245015600e845d04d613342a080db012206bc0de81bf036e17ac30286650bca1ccc4ac83b70c9a194c2b1860f09060152048c283112e036203fc02d003a117404886fd0f161e443ce80cb0f0a069c000c5a1000209b42f585f10d3601fc40a86290db61ba41ef845314b901fe06d842503c22792000c0db0a82168400083430862147449685bd07be1bb41ce83ed14b9000603f80db03e605fc170865d0cbe1b740b8892d0c3628040008025084a17a41ef8617024507ce03f85410b4217ac2f8867f03c2233c2878a0115c61b8c265860f074a153a0f0c0db084a16ec37386e10cae06644f08925005700ac39941a78e7e0aac3c340cb854a) (ReplayFast.packedGroup 6 0xacc154874482af055c3af8009003a1fd42c18219084221dc1ed884482af00240658009167a002400e875b0fe2160c10c842110e60f6c42040cb8416030e26085410a2e16843148b5907ca2b5436d826d070e22ac08d8047033e2cba02ac055001202f41578af1018622143dc8b5f16ee1b9c3f788a10b060b840bc86930ef62df45b640c3855e030c06584f5142628ac3f840cb87ea210437f87e281872bc415785410982032c06184f5163a28ac3fa83e507be2d8a065c2af029210ac164823d16e2138202ac009017a0abc5788055089e284c3af87590e82032c3ad405595e20abc2c5805517622cf406188410e561fc2061c0c3108a20fc3d680cb84ce0f92061c0c30f021dec29287628187150426580c3110a08f43dc40c38a8202443df85a10bfa145c262409189961eda02ac75f0e9a1d643a085250eb61bfc3a2400980aa007400480c30122175c3c3858312d613ea061c055003a002406580c30f0a175c05e806181d201843b08783066604ee1338bda8187007400485d700aa02f42d78061059617145ec80c28197015400e80090123175c39f86a90f0d01862d782cf066a05fc29685c70876298202ac01d0012175c030813b023201544b5896d159a160c15a85d716d6171c2e28bd9087614a45194055817a007400480910276175c030892b17c200742eb80e904f609ac02a833f17b61df202ac26b003a175c07485b50a82038c0658103104a214c02a87ee820709ac0df815717b6142c19a8762819709ac0db84c717b61dea048c009003a018409d8119064602f42eb85af01d202442e385c517b210ec08180cb018614b400c8011057e03cc121413b801200742eb8061125606644b58acd0b061d1415887c1027613343f84199801200742eb806112560c8c05e8be10bae03a40cc81af034e06c43b1877d066a09ac2858156836306fc06f82830ca6183c45185f704d6268c200864f14de010c0bd8b310bfe18d402e8003038211f40f741a784c2069c206877c834f06dc06f82830ca622742fb88a30c1e197c0d341af8bae1d6435487ee834f09840db820f008e29bc4708635072906662eb85af0122171c2e28bd90876040c06580c30a5a0d2c15882bf04821162081c233018714dc28182be81230b2c16787d517e21e8c26a840d157616443eb4061803a00242eb85b500c2030c0488835101e1c5c08188d310821f8c02ac58300a9040e048801d0012030c030883f037e040a0c3c2cf0f59040e2eb826b17b602f4074876e8187018400e80090186040c1fa87c88207175c1fa87e3017a22b415285af0205030e04887c90fc60074061800882ff110429a85ca8187160c2eb88ad054a13e45d980c282e3120452040c38b060a944ef8299017a12bc061409187ea0182031c2d50f49018600e80090bae018404888d300c61aa43f184df027700742eb87e50e121f7c3f88541017a03a43b3825d0f4a06dc135801d06da037c36186f30c9e15342a8817702f614841cb860d117611da031c01d0bae234c3a687450eb6160c26f826b0e9e1d2437a85d70a8202f409d850b0a5e14a42a6834b0d8610ec1b680630e7904ee2d784df04d61d3c3a486f50be6257c2e185710e7a107c1d88b3f06da1a1436183c3064a1542048c5d702761aa43f1813b17be175c354845d0fca1c243ef87ef037e0be404886a7017a2c9c4de850b066a1e9209dcbdf0bae1bd43a4874f0e9a1d644eb80bd02761a9c1b680e90e7904ee17c8b27137a142c19a8740812309ac450864106da01cc02c89a280c30074004806101221d142eb87c105622bf405e859d0aca040e22c82cb04d10246030801d0012175c3a280910afe2bf43e040cb8f4616bc19a835d17b214b406540e9888a018a065c43b1409024627c88df05621f02030c01d0012175c35481b90e8501061668040807b1e94016c2d3177e1d9c16487a5015a03a40f182870d8207545bf808501650026030803d00121e8401680db10be20c439c80910cba197c44b861b13c2253c065827704f206f42f585e102fe015c309812307be040a048c73910be20c405e87f5012209ac2538a9b0bd618d406586530bee0f7c43b8163108a137c53b4125950e2932048c7f510be20c439c857f094e22140df84d501b609ac4a78a7d0122193432986a70bd618142fb863505f6100454585a9076a07bc399872280c30024016803d0fb61fd41528a1315cd00f600487a1005a1d7c01e801d04d61cec42f88310e7215fc3fa82ab053228f414d81ed040207fc4428109020a10040c586d9013618ec31e8061112e197c09b89e701d61e0201ec01d001200b43ed82b1142602f43fa86df007a0b1c355407f859a1e4a004c02d001201fc0928785017a1e1c09d83f507be1e3c3cb816388aa013c4ad413b8e3a1e6c31486e71142195c4f0894f04ee09e40e38475103504963c382a5015f284c27d407f80121684016826b00fe0e1c1c68a6501f21bcc37686f1097e135432b86dd0c1e214c5bb854f090a1ebc285849f035a07944a787ca80ff0024016807f04f60464253807b024a28f415a85a109c6036c24281af084a10c405e827b00a609ac2bf813b0dce2ddc5008629030e142c51681ad03ce074c1ef894f0c9e194c0bf85f7144e04844ed820d015e288402382ef119e044440e413b890a138c05e85a100a6228432b8a9b13c2))) (q (ReplayFast.packedGroup 6 0x1f7c414876b0f521fdc02283190b2e0f24407856d00262072007c26b0b42002400e845d105a1cd442d875d1016039c3bf800f110e0284316809f013a03643de81b711d903660c787370b2e091416689db0b6620ac22180a5810a0c2c0b540a184d61684170865d0dba28044e88a97014a109407080d30ce61794050400f80121d7400e882d10b61cd4073877f031e09ac2d08541099a08f40ce87bd0cb6198416689db0dd2183c5df882b14ba15442218a18800b0014053800e80ff03642218964801f00143ed800f0ebe002444588890fea0a8c2c38c0f053500160048005022e0014007807f07ee002400e845d021f221c24287d90b42014c3bf885b0e6a09ac405806305922ddc28f8bbf0dce1b8c450860f15360b842f585f10c6a19fc08784bf022a0d7c41585b117762bbc24d849e822b137c1d2854f0a7625fc1ef8874821f1b9c320810f02422a1c0f7407f87ee0024016c88310b601ea002c009000a1e7c3c2873f0f0e0a8c4bc83dd0f2d00162d0800f003a09ac016807f136e137436a86cb01f2228432086dd092211742d08a9716ee17f413582e113a2280421280e30426085454381ef0c6618c433880050391038e021893a81231d6c39e87410e8e01dc08a8a73130501fe00487d90eba221c3f9858705460a6c14c810503fe126c4d0402d84d61684007802d09ba26dc36a86cb11421b742fe806d96ee168444d89d105c2145c3f7841f02ee1f5444087590ef61ee4151880701da01fa016c009003a11743ec888317ee221c26a875d10b61cd413585a10c5226543f986e70b0e0a8c45082e101520a6417e85eb03da10d42ff806c801f0024007802d01220024071811787ee1e7a071c5410b420024266826b01c6014c11e80f900c626dc36486d50d961b4445588a10dba183c35b8a970a9a143c54d8b2113a1018e3ec87bd101610dc499402d801e00242ec801d005a1e8439c883110be222c3af87db099a09ac59285410fea1b2436a86d105461ba4450860f0aa21534406839706ca0f645d887bf0f0223cc0bd81770c1a29742258476805b003c03187870a821684004801d099a1f043f9823d0b1a1e9436586dd0bfa1f743b3802d07b1018e2a0800900c61e7c3c2873f09920a8c11e878307b21e22031c5410b42002400e845d099a09ac071823d01f2018c068c58d0daa1b2c36888a10dba183c2fe855105fa0b82031c7d90eba1ef415183d91015003e0078063014f0024048c3f71115018e2538be1001201541fb8882801f003c3fa84a717c201543f7400f894e2f84004800f111622143af87db0b1a0a8c36488ab023607b41ee828110ed003e2538be1001e162402a87d511d21d62007c009001d01562a08b6f04d6030a007c5a1001e0f743cf84b31105003e3cb887510e2145c1bb4009801e002402a801d00c6175c58288d30fe1018e0318009001e22245d187f480c70244031800f00aa002405387f1090a2e0431486e70cae253c0d68a2d07ea0f7c3f187eb12b604a40fc8942814f0244007800900aa13c41548421174602f435640918012015400780d10fe21d141598a3c801f007402a800f0012175c58284f101221d1458080a681230acc46f400f8122003c0318009003a117408b84210239045e42288350e2e203c0004091801205fc007801d00120154031827b094e13c405e83210d9a13c405e87dd0e8a1f8c11d806f13361a0c19e830508da04d409b81170c7e02fc162821d03521b02007c009001e02441548063003a117408e409180aa002427880bd001e018c00e845d07b6024208ec7f50fca1c243ef8000812321dc392884b103a0002007c00902fe0c8c253800900aa13c42a084cb01221fd43a2823d0f4a2c640ed800f0acd024602a86cd0011018e004805509e2034403185810b360abc3e04063803a002402a80d1014e034404880628197127c40f85330a56004205ec5810b35018e3a281f10f81015603187ef003a015403185d700120aa42108a6302ad018e02a800900c602f4065801d0bae1f8c49587f0819710845d18840817b0fd400e8009023a1d143f882b309d6237a031c05500c6069c00e80090196175c3f184f50b2a159405e801d0363081c3d28335059e14b429a84730b8d032e00e85d70012160c15484210d521d344078717106a032a0d3c05507ea00742eb8009023a1d141598a6307b61faa08ec5d70b060aa42cc406380aa018c004811d033f1f5c5d187c0823b00742eb800915f21fc408e88ac80c701540318009003a067c1fa87c1055e1f8c27a88de833f0024154801d0bae235208ec2a90b060a6405e821708b10246159811c80c700740048055033e018c048411d855e1d0a048c7450f821f8c159844e80c70074004819f0e8a1f042a0811d0122018a0cfc5d708421aa43a687430a820d3c048874081970a640f6811b0d62228432b819e80ab0154004801d019622143ea81a710a62094396845d0fde00045d18880834f1d64004801d0fde160c10c842102af21c41ed883e8197055c06580090fea108457340cb82ae002406582a90a2e168431486db0dce1ba4450865714ca1f0438487df033d032e0ab80cb0a2e168400486290db61b9c37488a10cae29940d38a1305e206be1fa87e2834f1cc441487d7033f253c4f081c7036a06663998959151a2c0a065c0cb0011055e004815702ff) (q (ReplayFast.packedGroup 6 0x1ba444b828304fe06b42ae8a5d009212fc3cc884300de012c10e833d043e07dc13940738012202c3f9805f0fb201cc00e407f82f60b82039c149054e21344438471064221d439b83db108601bc02587bd04ce081c170812b02ee041409a404b80de0a9c2d782cf124e0b040c5804b166603040a3809b1292105c4f64045883e208a015c313005609fa010c6570c560c4c13f814d00521cca001c0090eba202c3f9805f0fb216bc42d8735105a1cdc00e845d00061dfc22287e7031e0b440a0813f02860afc1108021013602742f580730cba225c38780cd01c21b3c30587bc804308ac116830b0d8e020c415400380121d7440587f300be1f642d7885b0e6a20b406f80030cba189444b88c905062cc40db892f0f7a0b3c1608a6902722e52001c0090e6a216c3ae880b0fe6017c3ec882d06da1a1406f826b13ce238417086550c2a05ec2fc80210202011407f80030176183421983c306d6054a010c0090eba202c3f9805f0fb21cd442d882d13ce194c2fb826b05c205ec32688e106da1b54361868b0d0a037c00e845d012e0ecc1ed80030b9e18341e48433062e0f0c25384cd06d20dca001c00907b6210c1d9873510b609ac3ae880b0fe6017c3ec82e102f61814321882d13ce194c32485f711c218d42ff864d06da1a1406f85af00fe133426a888711060284052800303de083401380210786088c20f8090814b18d42ff873300ba158c0d0820c814306b40db8a930a621ef203fc00910b61cd4045867b04d601fc092809f80ba000c0f78a7480ff1b54361826b0012129c2a0837300fe0d942a840978cf2037c3ae8735105a21d4201810d0b12137c14f81ed0426083c53a83290bca1ccc1db814b0c05024641187bc80ff1b0c135801d08ba13341ed8aaa80bf16d45a482a3136a13cc14540018002029c002402380de256c18d833d03f2042c0e64005800a00043af800911161fd42388c0c800f07f402f400180020fdc0008005000e01fc3148b770046142c28b87a50fe21fbc0ed808189ce152a03fc0050002001c3a285a10db61b8437488c30b1a0f7425f84db111a223c3f587e31332256c49b830503ea041c3604007800e008c314851700fd01b63ad84890eb1008e4e884251402168454b801d08ba1504264858d0d9222ac37486b714ca2974338869507ba114a003c6e11186163426484d100fd000600380050012176400e845d105a1cd442d87f300461d74000888703f601b43148bf709ce12143fc406d90b61cd441686e71142195c4f0894f00da071c1fa83df012d01b613b81988047202c00487f30e6e082c00e82a708e2213443a8321110e030c44180230f7a1f840ed806d0122020425f84cb108601bc0b0821f0aca2e34123815c812316842fe89d10efe107c0c782cd13b62efc052882a810315042d086db0dce22ac374865700922972036c737019a037c3bf82cd13b62efc007882b0aca110c3678638809309fc2af83c70951008e2a085a104ce2ddc28f86db0dce1b8c37488a10c1e2974170854f089605dc1cb8476801f02b439b8bbf057e2bbc11282290d8e15bc011882a800f001c00283f7001d008e04080f4801f168410580090fb2202c3f982a1001e1dfc164884d110e030c2268882801f05e42fe86e711420b841338aeb0f79001e0028007013e0f7400784c909a201fc3f787450fba1d9c3e087eb05920372007c58d0d961b745bb806d0c52145c011858d0d961b744e884250c52145c36488ab001e01fc024804707a9017e02f828a80471f0c3b488070f4e0a840ef8b1a801f1b2c36e8a010b422a5c5bb86c90dd22994011800e80db1d143e082ad073d008e1368aa7144e2a3c54887c5099e1d22007c6cb0dba2ddc2d086c90dd2299436a88a1003a117400782e100da18b404e8091054e277c31c85870fae008c3dd409181221d0a04fc005000e16842fe86db0dc21ba4461858d097e132426883f307ba01fc3f887ef0e8a1c2c3e087eb0fc6161418d848512b624dc156810714422e6c0fa835880ff0f744ab804f054e11c414c81fb10e5013e1f9875b13d226fc3a64007841600243ec875d0fe60a844bc887507b61de442184a7018601bc190812f0255001600280070f42002444584dd0b1a1b54406801d0e72217c418836d0c82228453e878110be1ce422e875f128e063c3df812d13b60b3441b807e800f001400485d90012001c3cf83f7000e1e243c380090f3e1e443c586fd003a1cfc02782670f06027c26484d109b61e743cd878f01421d840c782cd13b62efc33688d114c1027e2d0858d11361b2c40a86dd084a2742027c0070e7e1e1c3c480090f3e1e4437e85a1003a1174007879d013e12fc26884db0f361e3c24280d1014218b404e83dd0f2e0c6c4ff895b0216096c027809a814300243cf85a10bfa0f7405086da81a300243cf82e10cb60f74050c6e90f2e043449b409f80121e7c2d0858d11361b54365851f11421b743c182e10bfa27440bb8761083e0b3405689db177e298404283e102d5003e2d0801d08ba150426480d0800f002400383f7105a1cd442d8180800f09ac2d0801d08ba003c4db84dd17fe1b2436a86cb0da61b4407c850f0a3a147c34388a10c821b74337860f05c217f44e880e3084a084c02382fd0c5a154404e85410ba6049431986370ce217b433582e705d2001c17287130e92) (ReplayFast.packedGroup 6 0x1d8a01ec03d0ecd010e1c3804280e7098c26340718b0e2eca007c2cd001d010e02181dc80df16bc22f406d85960eaa035c351010d017e2c384ba80bb161c14a404f8b121a3a024c2ab0d99011e16c85e6808b0b3c12540238546239a009c2cd0165002e2428370800f161c44340038002007422e8003000e002c3a287dd0fca1c243b385af088a063c1688aef00261e1c01186d50da2228430780470f4a099c02282e109b62234447862d0fc6073c03c84850a2a02745e883050111011e57789f100e21b02022c2670091004e26e858d0daa2284320876705a216bc57787090fca1d1422e80130f82251c3d289f10b25004e1688bbf031e11142d7804501da17245e8816b17760e02005c0030026020c00980070006000400e85af001612fc26484d1008e0a9c238884d064227043be806f05a22bbc21740478b5e1cf43ad806d0eb211141688aef03f6161c46e882f0509002e00586f508e20282005c58d0da2183c36a88a10d9222ac2d7801d08ba002c153847113be213402e805f04be099c023804f15de01cc0c785af0fc229a42cb806b0d9e01f405b80eb0f620ea435a86af07361a42039c3dd16c5017e22e800b054e21342d78a6f05c20bf42a885530a82142c3be84450b910176168804f87ba1dda005c5af0e7a0b445778bbf1252013c3a0892713e2276c36b834b0016076429a809b04e2258a027c74f04ce0b8417e85510aa614ec2a0851b00d9004e0038003000216d400e845d00261d1c38680970ed21e2436a86d102be228432b86410c1e1f0c26e804b009d011e222844108761d8c4ec87728027000c00e8001000e017c2c686d50c82011c368860f0cae2284009804b00b9017e2d784dd09a21d843cd84450fce0b4403c8a550a2501762d785b508ba013c3b084450fce0b440a1805d04ce1e0c4ed85e714c101763b085af05a21e44024c04905c1013e1358a6f05c2251c17e80e30aa2154c54389a3042608542a0853f03de06f431985e10cca0d04293404b81a6009613c827e8027001c0018001003a117401280130daa1b44450860f00562fc43b2878505c2111426e87cb0eca0b442d7804985fa26742a9402b82be01ca009c0010b1a004c26e815f0f0900962d7845d0e861d3c39e873f0596111413584dd0b92163428586d50da2228430782e105fa154a003c0030002001c3a287dd004a080c3e080230daa1b2c45086570d022cd406f827f0ac21f742d787090fbe1f942f584ad00560c4c3f787330786070c20f88230f49008e385801d0b1a0f7425f84db111a223c3f580230fc5009638487df0fca1f743a2801d0f0e1374024858d0f821b5445080450f4a23cc0bd8024808b16bc16582bf16ce27c410d8229059616bc38581e304821b0438c85c908820062012c7e50e121f743ef878700921f045b3813909ba1634368860f0d961a8436a86411186007422e83dd0fd60fcc3f28709011619ec2f586350bfe18143c3826b0fbe1f8c04885410b9a174c3f8812500be29ac02e87ef004a0bea003c003000e013c02287fd0fee1c34024804b0f11025e2c683dd0992200c5588808808b000c003804f008a0a9c238884d013e1b5445080a1166a025a050c3dd0e49025e02782a7109a027c36486e901be1b5432b827f0aba299413b88ab041617ac31a80fd012e037c13f855f07ba2414439409f8b1a025e1ee84c910e5011606f81490002004c36486d50d961ba445086570c821a0413f855d14ca011c59a8044808f010c02386fd04d61374109404581be195c13f827904ee158414185af0bd6025c3c5881b095a00ac0e1879b078601143c140978b5e037c1b681b7037e0b941a08345068e1ea454780450785004e00085af003a16341ee84bf09ba132426884db0f2e1e744ab879b0f1e25e4009848508220c6c48089ff0772115c51081470a0d013e37a87490e9e012439f809704da05ec170865f1186013c2c640978dea1d243a780490e7e007422e85eb012e013e26484d1009d025e37a874f0c121a5c31a873f0e92037c2c686c90daa1b2c32b868104fe00ac256856104ee0f741e180fd084e013c2298132809313741b682ba800f000c0008049000e020e3a3804b854e020a003c04b08e2001c1ee87d0812315342a883650749001e153884d041616d4165816d08b22e6c30c800711ce1abc0d686b50a36130a025c7430542012a024c00300921f0c3a382a3010725e41ee8802809305240018001009201cc3c28bf109ba163436a88a100fe052402480730f961c142f5814900e61e141ee85ff09ba163436a86410fa204342c4829f03da084c53a83f300b901ce2d782cb16ce0a8c4da82bf11ce277c22c80ef034a0d5c0a3809502121f1c449404980921d0a026c04d0226026a024c73f09ba1634368860f0daa190445082cb037209ac3a786f50292238417085ff0c6a05ec024812507e6027a02fc3b5084e103a025c5b50a861162024c74f0dea022c33d826b0b5e007422e84a70a8215342a8850b06ca17241d284410876119c19183db06960c7c3aa83d7079e044c31140038002002400e875d10161fcc2d7805f0fb2000c3cf82a7109a221c024877f088a1f9c168814300961ef410388830bbe1722025c00f0fc20c2a024c0090f3e202c3f982a7109a221c2a08471064221d4000805f0fb21cdc00e814901be01cc32d865d1156)))) (q (q (ReplayFast.packedGroup 6 0xc08c801d00121f643bf80db05a224a457782bf058200bc1108883003e012c00787bd038a146c2cf8282801f0b445df85af15de1cdc2cb80ad001e2764138802880970b445df85af15de097c13387bd015a003c4ec80298d8e1ffc48d401f91061fcc42d882d0e6e1cd43ec879f057209ac49784d5018a07b44b38257138a017c04d827704f2007c04e88a68043000c1fb8017009a017400180d70042197444b827f04ee157c2ae804b129e189445080330012216c416873502f200042d7806d0f7a0b3c15f82c1044204e40a681510052107c21984270bde29a41a488830a7e143427f406d8096035c0bc842d0c4217ac03a814d02aa109c09e405d8fb200242bd819e8043013400b8021006615ec0cf87d88043000c0bc82e100121cd442d826d0bd6000c06b80170fb220b40bc80010b5e1fcc13387bd059e0b0409c80210d6219a400e804d059e16bc4f889d907ea0f7c421831510ea01742c4888705be220c2588a68809b000c1fb807b002e0004001865d112e01bc0388003002e035c0bc80010b5e04643ec82b90e6a20b442d879f0fe601b438789270bd60b043e3809d009a05ca03dc003002e05e403d800900662fc4170407b917a1e7a038c003002e035c0bc8001059e01b4037c009006615ec24a83f10fa60fd455d8b0080db1f64362879e80d70a840474017807e005a031c2a100c61624145828d0c32277c088803914d900c62d782cb057e2d9c150803105160a3430c89df007203041ac40638542248a018c34f05422bb414b402d83ae269a00bc0170fe600b4004857303361e1c27589a8802f005c000802d0f3e202c0368b66805b00040018119041600b4018858b056e01063ee8b670b5e0b2c22c876d057e00e406083a2806300b401887ed07e2000a018c02d00060004018819b00ca1fcc58084e9035d00c601680090fe500b60168575002e15ec4438a590002000c5a4880b0b5e00c42ee806f036500ee29e803b052100b6001802d07ee202a016c02d003a005c001800100820fdc018c2cb0b5e161c08c8031090a00bc03588c505220eec1dc80f30bbe11aa018c737059616bc15f8b670b0e220c031877f15de11145df85c90a162eec46e882b008e0dd41bc87bd15da06ec47d8843063612f419c848d05e6280c018829080c7161c0a483f510860c6c480894b028e044c0ba89ce8083000c1fb8017008221d2029c0c907a101061ef8002805b00b401ec03f101500b600e8017000600041658b67027200f4000802d002e000c13583f70081013e28d823880830b2c2d7820b0b12243c088811316ce221c44184c70f7a27c44ec872f091e1b1c14888c501e212aa016c00105962d9c09c801d002e000c016803d87ee00f201fc3f7000500f600085af000609ac4438541099a00bc3bf8179007a035c2e4841f071d00f6135850b0a9a2b94361402f8b5e11145df807914aa20aa016c02d0416000416585af057e259c001811916ce05cc14f8321002e13dc0178957110d00be000801d002e000c13583f7059616bc15f8b671106210c26387bd13e2276401789a70e5e09040a285c9088220aa017c0c10d8e00ec017833a805b0fd40014017879a000600080330af615d400b87d90f821f5c0168ba30f0900b600085751016000401980170f82000c2aa87db00a61d9424a857b0fae15d43ec857d0ba200b43ea84e302c61f241f884df0fa608f43d180ad059a276c0208bbf0662281408885230d7d00b600080030066005c3e587db0af601ea00bc0010aea005c0cd80650fe600b43c384eb055e02f2016c0170fba000400b87f50006155402987670592082c2ba87f300ca066c2e88bbf005a1fbc271848514d61f8c26f823d0f4a0794065402d8006066c2ba87f30aaa014c016855707e21354568803d0fd900b650981ae802f00042ba857b0ae6005c443802d12261e7a016c017000600042aa85751116014c135857b006600b4031810f0a3e2542016c003000215d4445857b0059005e00182a5002e00fc37f80ae807f005c15280010af6000c42a879d163a060a00bc0010aea202c00b82a5000600042be803f142615cc14d8299022207fc02782c9046e03c41fa8690809f000c0008555002e0a94509804f0ba209ac3c0876f09be08f43b18b6f07b2024a027c05315cd00fe152855510ee01c402984d9059224545118237007212da00bc003054a00042bd8555075a014c0984003800615cc019857b0aea00fc03b80170fb21f043eb849505560434317859b10ba013a00bc077007e000c2ba80170fe60ac404587dc802f00fc0018575002e25d452c4017800600fc03b8575002e202a03bc03f000615d4019807714b21f644ba87f280ef00fc001803300ee1f04093849480ef00fc00185570aaa0ac403b87f5033628f450987ef0fc6145c26982f909261a8c370861c80ef00fc001857d0af6022401f82b1000601dc51e826b0afa17444bc887710e213545b740778562021a01fc003006615d404180030aea1d1401987430eba0a9403b8851007e2e8c26f873e807f000c01985750ba200fa045c573002e1c2c204408981122e8c4ba8796811321543ce87ab08c9021e4bc885481071d74128874280ef21443ae8a130e9900fe405875f0e8a1d743a1823d00ee00fa035c585090a1f3424d403582de00d4035400b89ce002a03ec2d1059e) (q (ReplayFast.packedGroup 6 0x4641528a23046e2b145098039052603cc000886710d22b6c03987b2802b007c01f8015079a019201fc01f007a00a4003845d0bae24ac038803f168a01d446b8001009a21a443381bf04d6081c5ed872706b900fe00f80290bae24ac42a8009000e046401e807110d209ac2a087e900de017c4b5804d10ce089c40580e90205007e01f801f005e001c00f80550355007e00380610052016c026803300121e540248869003e219c405816314d50126019800910321c84423845d0b42001c47f826b099a150437386f315c627445008a5d0a3a101c0244061800200a43ca806110d213a451587e880c309ac1f287e91592219a02dc06100b60052024c0490871016e0308495009a016c0048007108e206422e87e90b421c843ca8029003e23fc43386e70de613bc3148a0113a22ddc285851d0f6601243ba8439080a101c52e85d510d214ec4058a93121a0c045d38aa503ce004c176406180c20196032806880c300f401480070232017e2c18a23054a08dc14c81a300be284c102405f812a28dc4cf403d807a017c0174015892a0054036405f80be022202dc86d074e002201ec0290112175c01e806f12d500f601480890bae24ac01e80610842202c2eb827b00b5018601480890bae24ac003803d10160b3c1688061066609ac5ed807d0ef6081c3be4089807a00cc004886d007a00cc004802901121e54045c4210fd1022640c88470e42001c47f86e70c522ddc28e87b3009218043ba4049940222f4214865d009219ca00fc5a10066002440c88470e42187437388ff003d00f6405803d0596013201ec03d009a0b1c043c0010f6500f6043803d046600a40a482dd159201d201ec23300de00f4043c04d0592020e0008774807b00a4003814905ba2bdc000886d0f2a00f4433406f8ae6160c034c0090fd1017e165880a805300a4025405b8b5e1f043f781b10fe100be00087cf006600543e74029805e001c405805f00b600a4037849500121f3c3f480150bae2c1202dc007005e202c02f805b00d200cc026406980121e543e780150bae03a412e87750f6605e406a861080bf017c014806900df16040268033002a002431782a90fd101a602f80290b5e046424a80090f9e01a441f87e30b060aa45d1829b108205cc1038187058101a602f8029092a00241f48862805316d415783cd0051017e02d804d0066005400485d701d2219c3ca8775037e01ba02dc3cd00e900be017804a8093225c020402f805e00fe000886c805f00bc003800110720fec432402f805e001c4058069007e13c4019800912221fa201fc03300121fa40198009007e20e2020cb0d0bca033c387403f8b0600cc004879500b62064423872104d6137c02f80e5035a1ecc01f877513b602b41668bbf0e2214cc2218085131a28b44b1822512ce09d405a80b1053e02341c1816b017e012201fc4df0066002440c88470e4201045aa803e80f702b4557893280d301a403ac0010fd101a603484f105522e8c05e8855001220e43e7886915e2132c1aa87b280d301a4038c0010f2901a6034817900de06b400088390f9e016c4cf8abd117a03ec066846080d3124400087cf0eea0a941648a3d00d21c0c07b406f800209ac45e88391152282a036c7cf092a002202fc8cb042a2a3431d8897161901562c1837e807b145c22d88bc805f00bc019800910da219c01e801f8f2a007c4348ba30fd100f60198009007a219a017c04d005e01542bd800110d21bfc3f4405580aa00ba02cc00110d1015600487cf1072219c26987e9001221b437f805510d100be003802f00021f3c43688670f2a16840dd85170f6601643f4405d815a2aba02ccadb0eea2bcc45e402f805e155c000883910da219c3ca851706a60e42017c009107221b443387950a2e00bc57d40518b5e208a003c007009700044354049860e0d32003c04b000e00cc00487e90066002440c88470e4206342c182ab0c5e21b40288867009228f42cd8a290f2a21a425f88390a82200411e803f0f661dd414d829913b6063c05682cd020a259c1028bbf0df6094c124871080a300cc00482ab0b060634317886d00b22e8c0284059806600241558583031a18bc436886900b2082c00f4059806600241558583031a18bc43680518f2a00f60df803c800f001c026c0010f9d012e0038743006600243a9404189be09ac1b6803f0dce10a431481970a1605ec02c8159145900fe1358ae30a1e14741b686c30dce154421483a1119d00f62d084d515a6145c2af86a50c5100be58f8628800f001c017875d05461fca017c2a505621d12014c0410fe9001e00087e9000221ac0108007000200a42c1879510da0cb431788690af60142014c0010042001c3ca832d10d20124433801f8af6030a003c00110d6007c10580010b06001c317809912ea1562003c001000e21b200fc0070eba0f343af4007803e00a42c180068053007c000802910d628f443440298042007c000886b145612fc2d0886710d209ac5b78517142614ec4ca85b910721b7c37386e1035a19043518b0f07220c9c23d821103da2922010c0010ea5007e000801f0b0621aa00fc00104d62dd438188670f660f64400401781c60852000c0010079003e2c381fb053d000601f8000800704fc0b34001804200042d780170006003c01987d90eca0b44187829c801f008400085af002e) (ReplayFast.packedGroup 6 0xa345b380c9118a1fa415185890196008203bc79510c61fa403b809081af05f404140cb87ee032a06ac0d701aa1f3a05dc1ad027601d203cc0bb00f2299c03940878a16036a025c35b077a012a039c073010d00b601680868027004c0434047808e021a02ec05d010d027604e808681c708cc5b0409f813e021a070c989010d005600a808681bf0e2404340398072021a01fc03f010d00d601a808680a3014404340dd84ba021a06dc469010d002e0058086808b011404340d9869e021a069c715010d0346119894c819f08fc04340c58452021a05ec52d010d02ee16c8086810b021404340b5859e021a059c1d9010d02c60e58086815f074404340ad83c6021a054c271010d028e0eb808681430b34043407980f2021a04dc225010d025e01487ce8117142c298854d04c6021a044c26709a2198a03fc00709922ffc49f851d0a1e1b2436a86cb0dd2228436e804f14ba274420380bc80f7137400340798176238a03ac1db010d01ce05d80a70e95018e04b806280e31b5436586570b4d01a605d806900f21c6c2d58b8680d302ec2e3404b80de01a4025406d80d2142200cc52f0a520062035c4710002218a02dc93f0da2183c36486e90a8215dc13385510cc615341b280a90a2203144dc4047815a01d2018c60f114612640268552805300a45b087b3006221b428f800700da13242c74031800e00f405d80310ea62004165806b008e171a018c031007a022c03d4031800e00a45b0806d0aee13243d9881900b621b405086630ea605e4018405b811600a45b0800700da15dc264803d0f6620643f482a105461e543a9805b10da02ec2e385c5008f14a41fe804680b7016c0bc866280c702bc031406d800e01b441c84db00521ecc2ba807110da147c04d407180e201cc05880b280e702ec051406d80e200f4032802900da01cc3ca81df00b212841bc80cf017614a400880a280e700a43d980730a16147c044886c80e701c401e807310da01fc059c03d0176022429487110166028e2e3808b85962002044c06b100101ce003803d00521ecc20584dd04c6153429d889900ca01b404588630af226da038c071000e00f4032858b02b60fe4431883900e601dc036808880e300f41a8835b00e221b405d85290b86171416b80b480e3001c01487b30a3e01c4602879480e300f4032802903be01c402c84a106f2020405180cf8a72140405fc0230fd1028e0ef84591001020615087e880f72c5c47382090df501ae05d82cb0b89011e05980b10e2100f600387e910ce00a43d9803d0f2a00141fe8026807b00a45b0880110ce13443d9851b054224fc36586d10dba183c47e854d10da15043b6845900d602fc4d6402789a224fc02386d50d961af432086a10a3606ec13182150932154c0518027064e0132014c801058e00a443680cf0b5a104c2e340298052219c00384d1007900a61638721103201ec3ba80d101021e5401487e881a31b5436588a10dba013a01ec007007a2ffa040c081136e001a067c2c710da16bc43685c517b214b438840758dde033a011c06f00e9004e05682cd155e2efc00980230df5033e056816502d6050445940cb87d6218a050c2a30fd1004605980b10021016e050805a802f028400b4031814200c2027c0a1009d0316050860c818702841b640bd814210e2047c0a10bd501d603a808e817716bc0008800803719d43a940118032006c0088060816f106420d8570805717d435e401d803a00aa05ac45d0891025e0c48096816710ec04b40b18882025a057c191012d029e2228096814b0df457f407f8a5e01fa050c001108d027e138826f00c50276114852b049d026e2d0889a809b0d8417f804d0749016e4db86d51142098c26e800100b502660328570803f03bc00f409780022192049c2a70125005e45082e1036e005a04ac13916cd02062ba800680b3020402c400f801e0162035c06b00b1024e426805881232e2c02c400b80160162047c8c100b102362088058811727fc02c40899442016203fc30100b101f60c9805880ef0c6c02c407583f60162039c58500b101c6273805880df161c02c406d89ca0162034c48b00b10196242805880c7000446d406180021bea02fc8b7038a146c4fa405b806223ca02ac4d1030900c62c686d10c1e1b2c36e851f1402226c2e085530b4a118c01840178c82005a012c0cf004900560a18014809f28042148195119e2a9c03f404d8cce19f2025c5b10ae100ce0198b36809316bc2e3404789aa1a8c46183090b1900fe16c80470e3e171201ec51710cd00e60ed853c80630d8c21c402f838e2ca2015c2c100c605cc018402983ae191a011c0f104a9007e0f48290802b05a404289c880272dfc0428012800b005422e80070aea0014000875310ce20043f485af003a1f3c00f87270eea0b4415f822100461ecc0e287b309a2163436a864b16c2013a011c929124e27c446d86ef0d9d007e00080050fd21d4c400801d0f9e219c40c8721108e001c2ba84d10b1a1b544508657166a12b200ec2a313be057c165876d16ce00ac011861901de1c640188109028d00560038575031a00743a94005800e15d400280070aea01dc43685a109a211ba002c00510cd00262d782cb0b91001e0258007002a16040148af7009a00cc004808a802b01940148421000f00fc03a802f00520054038803d000e))) (q (q (ReplayFast.packedGroup 5 0x59a015c0b50b5e02f42e4402984f6007c002825f100200ac43640278012007c002800710ce097c400886d007a025c07180330daa195c013802900570044393804501aa2912014c00910da038c40080b50091009e004801f000a008e1fe8006803f097c006879510da2004003858b01c6005e06e805100ea011453380108013001c00b800909a2219a004c017001a1e5443688010b5e001c004852f0a521c4426487e900170194011806f0a8a02dc12c82c4801321b400b800d0f2a20042d7800700121f3c26484db00b2002c03e88390fd201dc049802300de0f1401080d1013202ec029808305a20b0a00cc06b0fd100264368017097e00343ca88010b5e0b2c00481df082a127c0528b8d090e13b200bc0070b16005c00c8a6710da20042d780070aea171416880d70cc5006600385750a1600ac2a9401790da20042d780070aea005c3e7858d0daa1b2c36886570d42183c2a985510a1614ec2a0801910ce017c05a801e803702d46054019801a02fc3ca4017800e21b400687951002005c43381df0102116200bc2cb0b5e15d42c686d10c1e154c285851b0b92028c0168011014e00d2006c86d100216bc003857500f60034433858d0da2183c00b82cb04d6006c01380190aa61544285853b0a82007e2e48011018a01b200cc86d1002001c03d800d10ce00142ba858d0daa18ac36586a10da2183c00b826b0036009c00c864115162064390801f035a02b4057841d042a018402b80b9009a0e940b88496803f21b4400800700f6003443380050aea162c2c686d50c561b2c35086d10c1e005c13582cb0036009c00c86410bf60464105845905220adc066805d010605e402182130246032c0f680fb075d006616585190aa60d8c1b38019035a0a44066805d010605e404a814e8037005c0148a71000d00661b083650931005e3e780070b160034390881900f615d42c686d50186020c43381bf0d961a8432086570da2001443688010b5e09ac02f83ff13462a2c01f805714ce1c9c0438030801b01ec003880110da162c2ba88190e4200343e7858d0daa228432b80c3010601e416880e313d623cc0348a67023e005a006c86d000e20042c580290596299c0068019001229542978711177e21b440082cb001a00ec00d801f178a018201dc28b162e07a4030401f801a1fa400d82a301e5006e43688010052001c2c58a67001a020c165801914aa0024297871100f6082c00f802100360adc45e8b670196198420b808d0c1e15040454019859600444f7822f0df607a401d400d90da200401480070b16299c16585af001a00642e48011090e03240608b668193200443682cb000e) (ReplayFast.packedGroup 4 0x147428785a1000e15d440c872104d609b42a487950baa0e2c0354005800e1374264879501261fa2001c8190e4200343ca8003000a00843f4800700d6024c264805a800b000c00a87cf000e15d4002886709a200cc0e2851b0112047c03840058fd2000c003886d0032038c0068795100216bc2ba80050992150446c86630da205e430780830e4e1534168899c800b16bc037800f012202641e580c70096002c1de4003800600543e740038006020c400886d016a006400687950b5e001c2c5800510ce019c03a8017002202a401c803701390016003827b001215d440c872109221344002817901aa198c05580248007200443680b5000e006400687950b5e15d4053807300ce004c26887cf0b1a1b5432b802d0036021407080df013e018c001401b900221b405a801d01a6006a00ecbbf100100660038023001a1e5401083e3003100564368801059600343ca85af003a1fa2004c00901c600543e7800d0f2a21b406c87e8802b009c004801f000a001c2c5886710321c8413d8a6704da005404180d5004900564368801001a1e5400f800510ce001c01986d50cae00a401687211032097c015826d016a03843888015019a009600380330daa195c0478025005e0a0a016c0b5000a16bc0d680b101660184508808302820b0c04d80cf00c6)) (q (ReplayFast.packedGroup 2 0x1402a8866800b1c8440c8003000a002400580070b420ff403f83eb00ee19d2005c00713ba1b544508657153601040474009800e000c2da858b0bb2025a002c02100061684003857510321c8440080050b1a226c36486d50d96147c37488a10dba1fa42dd841f0012198c0bb804f0106028402340098006) (ReplayFast.packedGroup 0 0x80070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h44 h56 h58 h63 h89 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4056 u29 29) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,Z961,(R u44 Z2244 44),Z3372⟩,⟨⟨Z290,Z4153,Z290,Z290⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2497 57),Z3708⟩,⟨(R (R Z518 u15 15) u27 27),Z1750,(R u101 Z2729 101),Z3901⟩,⟨(R u32 Z777 32),(R u101 Z1941 101),(R u121 Z3028 121),Z3978⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4089,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1023,Z2330,Z3445⟩,⟨(R u7 Z339 7),Z1422,(R Z2591 u122 122),Z3776⟩,⟨(R u44 Z564 44),Z1817,(R u56 Z2769 56),(R Z3921 u106 106)⟩,⟨(R u1 Z827 1),(R u56 Z2030 56),(R u63 (R u57 Z3106 57) 63),Z3997⟩⟩,⟨⟨⟨Z88,Z4109,Z88,Z88⟩,Z1109,Z2369,Z3515⟩,⟨(R u65 Z418 65),(R (R Z1496 u89 89) u95 95),(R u56 Z2648 56),Z3830⟩,⟨Z631,(R u37 Z1874 37),(R u63 (R u56 Z2811 56) 63),Z3941⟩,⟨Z880,Z2135,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4017 u27 27)⟩⟩,⟨⟨⟨Z178,Z4129,Z178,Z178⟩,(R u32 Z1193 32),(R u44 Z2448 44),Z3617⟩,⟨Z460,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2667,Z3876⟩,⟨Z699,(R u37 Z1906 37),(R u57 Z2928 57),Z3960⟩,⟨Z906,(R u44 Z2228 44),Z3319,(R Z4037 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4060 u29 29),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,(R u37 Z2281 37),Z3386⟩,⟨⟨(R Z296 u69 69),Z4160,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1331,(R u121 Z2523 121),Z3718⟩,⟨Z525,(R Z1759 u106 106),Z2748,(R Z3905 u27 27)⟩,⟨Z788,(R u37 (R u7 Z1971 7) 37),(R u121 Z3041 121),(R Z3983 u29 29)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4093,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1058,Z2339,Z3456⟩,⟨(R u7 Z343 7),Z1429,Z2615,Z3784⟩,⟨Z578,(R u44 Z1833 44),Z2784,Z3925⟩,⟨(R u65 Z849 65),Z2055,(R u63 (R u57 Z3117 57) 63),Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4115 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1123,(R Z2377 u106 106),Z3531⟩,⟨(R u65 Z431 65),Z1532,(R u56 Z2652 56),Z3858⟩,⟨Z652,(R u37 (R Z1888 u5 5) 37),(R u56 Z2863 56),Z3946⟩,⟨Z889,Z2196,(R Z3209 u122 122),Z4022⟩⟩,⟨⟨⟨Z182,(R Z4135 u106 106),Z182,Z182⟩,(R u32 Z1199 32),Z2469,Z3645⟩,⟨Z472,(R u37 (R u1 Z1677 1) 37),Z2681,Z3880⟩,⟨Z703,(R u37 Z1911 37),(R u121 Z2937 121),(R Z3964 u29 29)⟩,⟨Z910,(R u44 Z2232 44),Z3324,(R (R Z4041 u27 27) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4080,(R u65 Z23 65),(R u65 Z23 65)⟩,Z993,(R u101 Z2304 101),Z3412⟩,⟨(R u71 Z321 71),(R (R Z1339 u89 89) u122 122),Z2541,Z3737⟩,⟨Z535,Z1765,(R u56 Z2757 56),Z3912⟩,⟨Z799,(R u101 (R u71 Z1997 71) 101),Z3087,Z3988⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1072 u69 69),Z2346,Z3489⟩,⟨(R u71 Z368 71),Z1436,Z2630,Z3792⟩,⟨(R Z595 u108 108),Z1847,Z2797,Z3929⟩,⟨Z868,Z2064,(R u121 Z3149 121),Z4007⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4119,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1128,(R u63 Z2394 63),Z3566⟩,⟨Z446,Z1536,(R u56 Z2658 56),Z3862⟩,⟨(R Z675 u30 30),(R u101 Z1892 101),(R (R u56 Z2884 56) u64 64),Z3950⟩,⟨Z895,(R Z2219 u108 108),(R u63 (R u31 Z3229 31) 63),Z4026⟩⟩,⟨⟨⟨Z188,Z4141,Z188,Z188⟩,Z1220,(R Z2483 u108 108),Z3663⟩,⟨Z483,(R u101 (R u65 Z1703 65) 101),Z2688,Z3884⟩,⟨(R u71 Z740 71),(R u101 Z1932 101),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3969⟩,⟨(R (R Z943 u23 23) u27 27),(R u44 Z2236 44),Z3328,(R Z4045 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4085 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1006,(R u101 Z2320 101),Z3428⟩,⟨(R u71 Z332 71),(R (R Z1389 u89 89) u95 95),(R Z2567 u58 58),Z3756⟩,⟨Z546,Z1791,(R u56 Z2765 56),Z3916⟩,⟨(R Z808 u96 96),(R u56 Z2023 56),(R (R Z3101 u108 108) u122 122),Z3992⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4105 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1098 u30 30),Z2351,Z3508⟩,⟨Z387,(R Z1446 u96 96),Z2644,Z3826⟩,⟨Z599,(R Z1866 u108 108),(R Z2803 u120 120),Z3935⟩,⟨Z876,(R u121 Z2102 121),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4011⟩⟩,⟨⟨⟨Z160,Z4123,Z160,Z160⟩,(R u71 Z1171 71),(R Z2432 u127 127),Z3613⟩,⟨Z454,Z1546,Z2663,Z3868⟩,⟨Z685,(R u101 Z1899 101),(R u57 Z2922 57),Z3954⟩,⟨Z902,(R u44 Z2224 44),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4031⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4147,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1245 57),(R Z2487 u108 108),Z3677⟩,⟨(R Z492 u106 106),Z1726,(R Z2696 u120 120),Z3897⟩,⟨(R u32 Z770 32),(R u101 Z1937 101),(R u57 Z3002 57),Z3973⟩,⟨Z950,(R u44 Z2240 44),Z3337,(R Z4052 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4057 u29 29),(R u1 Z6 1),(R u1 Z6 1)⟩,Z964,(R u44 Z2248 44),Z3382⟩,⟨⟨Z291,Z4155,Z291,Z291⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2499 57),Z3710⟩,⟨(R (R Z519 u15 15) u27 27),Z1751,(R u101 Z2736 101),Z3902⟩,⟨(R u32 Z778 32),Z1957,(R u121 Z3029 121),Z3980⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4090,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1049 u5 5) u23 23) u29 29),Z2332,Z3446⟩,⟨(R u7 Z340 7),Z1423,(R Z2592 u122 122),Z3778⟩,⟨(R Z567 u28 28),Z1818,Z2770,(R Z3922 u106 106)⟩,⟨(R u65 Z840 65),(R u56 Z2031 56),(R u57 Z3110 57),Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4111,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1112,Z2370,Z3519⟩,⟨(R u65 Z422 65),(R Z1498 u89 89),Z2649,Z3832⟩,⟨Z635,(R u37 Z1875 37),(R (R Z2853 u120 120) u127 127),Z3942⟩,⟨Z881,(R Z2142 u58 58),(R Z3205 u122 122),(R Z4018 u29 29)⟩⟩,⟨⟨⟨Z179,(R Z4132 u106 106),Z179,Z179⟩,(R u56 Z1195 56),Z2450,Z3619⟩,⟨Z462,Z1659,Z2675,Z3877⟩,⟨Z700,(R u37 Z1907 37),(R (R u57 Z2929 57) u58 58),Z3961⟩,⟨Z907,(R u44 Z2229 44),Z3321,(R Z4038 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4062 u29 29),(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,(R u37 Z2285 37),Z3390⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),Z4165,(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23)⟩,(R (R Z1336 u89 89) u122 122),(R u121 Z2525 121),Z3724⟩,⟨Z526,(R Z1760 u106 106),Z2753,(R Z3906 u27 27)⟩,⟨Z791,(R u37 (R u7 Z1973 7) 37),Z3052,Z3985⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1060,Z2341,Z3458⟩,⟨(R u7 Z344 7),Z1430,Z2616,Z3786⟩,⟨Z580,(R u44 Z1836 44),Z2786,Z3926⟩,⟨(R Z859 u89 89),(R Z2058 u120 120),(R u121 Z3136 121),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4116,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1124,Z2382,Z3534⟩,⟨(R Z436 u89 89),Z1533,(R u56 Z2653 56),Z3859⟩,⟨Z656,(R u101 Z1889 101),(R (R u56 Z2880 56) u64 64),Z3947⟩,⟨Z891,Z2211,(R Z3210 u122 122),Z4023⟩⟩,⟨⟨⟨Z184,(R Z4137 u106 106),Z184,Z184⟩,(R u56 (R u32 Z1200 32) 56),Z2471,Z3649⟩,⟨Z477,(R u37 (R u1 Z1678 1) 37),Z2682,Z3881⟩,⟨Z704,(R u37 Z1912 37),(R u121 Z2939 121),Z3966⟩,⟨Z913,(R u44 Z2233 44),Z3325,(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z995 u28 28),(R u101 Z2310 101),Z3424⟩,⟨(R u71 Z322 71),(R Z1340 u122 122),(R Z2562 u58 58),Z3746⟩,⟨Z538,Z1773,Z2758,Z3913⟩,⟨Z802,(R u101 (R u71 Z1999 71) 101),Z3096,Z3989⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,Z2347,Z3500⟩,⟨(R u71 Z369 71),Z1440,Z2641,Z3809⟩,⟨(R Z596 u108 108),Z1850,Z2798,Z3930⟩,⟨Z869,(R u57 Z2067 57),(R u121 Z3150 121),(R Z4008 u106 106)⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,(R u71 Z1161 71),(R Z2404 u15 15),Z3568⟩,⟨Z450,Z1543,(R u56 Z2659 56),Z3863⟩,⟨(R Z677 u30 30),(R u101 Z1895 101),(R (R u56 Z2885 56) u64 64),(R Z3951 u106 106)⟩,⟨Z897,(R Z2220 u108 108),(R u63 (R u31 Z3231 31) 63),Z4027⟩⟩,⟨⟨⟨Z190,Z4142,Z190,Z190⟩,(R (R Z1232 u96 96) u120 120),(R Z2484 u108 108),Z3665⟩,⟨(R Z488 u106 106),(R u101 (R u65 Z1704 65) 101),Z2689,Z3886⟩,⟨(R u71 Z742 71),(R u101 Z1933 101),Z2999,Z3970⟩,⟨Z945,(R u44 Z2237 44),Z3331,(R Z4047 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4086 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1017,(R u101 Z2322 101),Z3434⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1390 u89 89) u95 95),Z2580,Z3757⟩,⟨(R u44 Z553 44),Z1799,(R u56 Z2766 56),Z3918⟩,⟨(R Z810 u96 96),(R u56 Z2025 56),(R (R Z3102 u108 108) u122 122),Z3993⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4106,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1102 u30 30),Z2358,Z3509⟩,⟨(R u1 Z398 1),Z1493,Z2645,Z3827⟩,⟨(R (R (R Z620 u5 5) u15 15) u29 29),(R Z1868 u108 108),Z2806,Z3936⟩,⟨Z877,(R u121 Z2106 121),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4012⟩⟩,⟨⟨⟨Z161,Z4126,Z161,Z161⟩,(R u71 Z1174 71),(R Z2434 u127 127),Z3614⟩,⟨Z456,(R Z1547 u96 96),(R u56 Z2664 56),Z3873⟩,⟨Z687,(R u101 Z1901 101),(R u57 Z2923 57),Z3955⟩,⟨Z903,(R u44 Z2225 44),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4032⟩⟩,⟨⟨⟨Z285,Z4148,Z285,Z285⟩,Z1288,Z2488,Z3689⟩,⟨Z493,Z1729,(R Z2699 u120 120),Z3898⟩,⟨(R u32 Z772 32),(R u101 Z1938 101),(R u63 (R u57 Z3010 57) 63),Z3974⟩,⟨Z952,(R u44 Z2241 44),Z3339,(R Z4053 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4058 u29 29),(R u1 Z7 1),(R u1 Z7 1)⟩,Z966,Z2276,Z3384⟩,⟨⟨Z293,Z4156,Z293,Z293⟩,Z1325,(R u121 Z2516 121),Z3715⟩,⟨Z522,Z1754,(R u101 Z2738 101),Z3903⟩,⟨(R Z780 u15 15),Z1958,(R u121 Z3039 121),Z3981⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4091,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1051,Z2335,Z3452⟩,⟨(R u7 Z341 7),Z1424,(R Z2593 u122 122),Z3780⟩,⟨Z574,(R u44 Z1829 44),Z2771,Z3923⟩,⟨(R u65 Z843 65),Z2033,(R u57 Z3111 57),(R Z4000 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4112,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1115,Z2371,Z3528⟩,⟨(R u65 Z424 65),(R (R Z1499 u89 89) u95 95),Z2650,Z3833⟩,⟨Z644,(R u37 Z1882 37),(R (R Z2856 u120 120) u127 127),(R Z3943 u27 27)⟩,⟨Z882,Z2170,(R Z3206 u122 122),Z4020⟩⟩,⟨⟨⟨Z180,(R Z4133 u106 106),Z180,Z180⟩,(R u32 Z1196 32),(R Z2459 u64 64),Z3620⟩,⟨Z467,(R u37 (R u1 Z1666 1) 37),Z2676,Z3878⟩,⟨Z701,(R u37 Z1908 37),(R u121 Z2935 121),Z3962⟩,⟨Z908,(R u44 Z2230 44),Z3322,(R Z4039 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4063 u29 29),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z991 u28 28),(R u37 Z2294 37),Z3401⟩,⟨(R u71 Z319 71),(R (R Z1337 u89 89) u122 122),(R u121 Z2529 121),Z3727⟩,⟨Z529,(R Z1762 u106 106),(R u56 Z2754 56),(R Z3907 u29 29)⟩,⟨Z795,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3074 u28 28) u58 58) u64 64),Z3986⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4097,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1064,Z2342,Z3469⟩,⟨(R u71 Z366 71),Z1434,Z2619,Z3787⟩,⟨Z584,Z1841,Z2788,Z3927⟩,⟨Z864,(R Z2060 u120 120),(R u121 Z3137 121),Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4117,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1126,(R u63 Z2385 63),Z3563⟩,⟨Z440,Z1534,(R u56 Z2654 56),Z3860⟩,⟨(R Z673 u30 30),(R u101 Z1890 101),(R (R u56 Z2881 56) u64 64),Z3948⟩,⟨Z892,(R Z2217 u108 108),(R u63 (R u31 Z3226 31) 63),Z4024⟩⟩,⟨⟨⟨Z185,(R Z4138 u106 106),Z185,Z185⟩,(R u56 (R u32 Z1202 32) 56),Z2481,Z3651⟩,⟨Z478,(R u101 (R u65 Z1692 65) 101),Z2683,Z3882⟩,⟨(R u71 Z733 71),(R u37 Z1913 37),(R u121 Z2940 121),Z3967⟩,⟨Z917,(R u44 Z2234 44),Z3326,(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z996 u28 28),(R u101 Z2311 101),Z3425⟩,⟨(R u71 Z330 71),Z1375,(R Z2563 u58 58),Z3752⟩,⟨Z541,Z1787,Z2762,Z3914⟩,⟨(R Z805 u96 96),(R u101 (R u71 Z2000 71) 101),(R (R Z3099 u108 108) u122 122),(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1095,Z2348,Z3501⟩,⟨(R u71 Z370 71),(R Z1441 u96 96),Z2642,Z3811⟩,⟨(R Z597 u108 108),Z1854,Z2799,Z3933⟩,⟨Z873,(R u57 Z2070 57),Z3158,Z4009⟩⟩,⟨⟨⟨Z155,Z4121,Z155,Z155⟩,(R u71 Z1165 71),Z2409,Z3569⟩,⟨Z452,Z1544,(R u56 Z2660 56),Z3864⟩,⟨(R Z678 u30 30),(R u101 Z1896 101),(R u57 Z2919 57),Z3952⟩,⟨Z899,(R Z2221 u108 108),(R (R u63 Z3232 63) u64 64),Z4028⟩⟩,⟨⟨⟨Z261,Z4144,Z261,Z261⟩,(R (R Z1233 u96 96) u120 120),Z2485,Z3666⟩,⟨(R Z489 u106 106),Z1712,Z2693,Z3895⟩,⟨(R u71 Z746 71),(R u101 Z1934 101),(R u63 (R u57 Z3000 57) 63),(R Z3971 u106 106)⟩,⟨Z947,(R u44 Z2238 44),Z3333,(R Z4048 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4087,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1020,Z2325,Z3439⟩,⟨Z334,(R Z1391 u89 89),(R Z2588 u122 122),Z3763⟩,⟨Z557,Z1813,(R u56 Z2767 56),Z3919⟩,⟨Z811,(R u56 Z2027 56),(R (R Z3104 u108 108) u122 122),Z3994⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4107,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1106,Z2359,Z3510⟩,⟨Z410,(R (R Z1494 u89 89) u95 95),Z2646,Z3828⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R Z1869 u108 108),(R u56 Z2807 56),Z3939⟩,⟨Z878,(R Z2112 u106 106),(R (R Z3182 u30 30) u64 64),Z4014⟩⟩,⟨⟨⟨Z163,Z4127,Z163,Z163⟩,(R Z1177 u95 95),Z2435,Z3615⟩,⟨Z457,(R Z1552 u96 96),(R u56 Z2665 56),Z3874⟩,⟨Z693,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),Z3957⟩,⟨Z904,(R u44 Z2226 44),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R Z4034 u27 27) u29 29)⟩⟩,⟨⟨⟨Z287,Z4150,Z287,Z287⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2490 57),Z3691⟩,⟨(R (R Z514 u15 15) u27 27),Z1732,(R u37 Z2710 37),Z3899⟩,⟨(R u32 Z774 32),(R u101 Z1939 101),(R u63 (R u57 Z3011 57) 63),Z3975⟩,⟨Z954,(R u44 Z2242 44),Z3351,(R Z4054 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4059 u29 29),(R u1 Z16 1),(R u1 Z16 1)⟩,Z968,(R u37 Z2278 37),Z3385⟩,⟨⟨(R Z295 u69 69),Z4159,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1328,(R u121 Z2519 121),Z3716⟩,⟨Z523,Z1757,(R u101 Z2742 101),Z3904⟩,⟨Z785,(R u37 (R u7 Z1962 7) 37),(R u121 Z3040 121),(R Z3982 u27 27)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1054,Z2336,Z3454⟩,⟨(R u7 Z342 7),Z1428,Z2594,Z3783⟩,⟨Z575,Z1831,Z2778,Z3924⟩,⟨(R u65 Z847 65),Z2048,(R u63 (R u57 Z3116 57) 63),(R Z4001 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4114 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1117,Z2375,Z3530⟩,⟨(R u65 Z428 65),Z1531,Z2651,Z3854⟩,⟨(R Z647 u69 69),(R u37 Z1883 37),(R u56 Z2860 56),(R Z3944 u29 29)⟩,⟨Z884,(R u44 Z2175 44),(R Z3207 u122 122),Z4021⟩⟩,⟨⟨⟨Z181,(R Z4134 u106 106),Z181,Z181⟩,(R u56 (R u32 Z1197 32) 56),Z2464,Z3635⟩,⟨Z469,(R u37 (R u1 Z1672 1) 37),Z2677,Z3879⟩,⟨Z702,(R u37 Z1909 37),(R u121 Z2936 121),(R Z3963 u27 27)⟩,⟨Z909,(R u44 Z2231 44),Z3323,(R Z4040 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4079,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z992 u28 28),Z2299,Z3410⟩,⟨(R u71 Z320 71),(R (R Z1338 u89 89) u122 122),Z2537,Z3733⟩,⟨Z531,(R Z1763 u106 106),(R u56 Z2755 56),(R Z3908 u29 29)⟩,⟨Z797,(R u101 (R u71 Z1988 71) 101),Z3085,Z3987⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4098,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1067,Z2345,Z3472⟩,⟨(R u71 Z367 71),Z1435,Z2624,Z3789⟩,⟨(R Z594 u108 108),Z1845,Z2796,Z3928⟩,⟨Z866,(R Z2061 u120 120),(R u121 Z3138 121),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4118,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1127,(R u63 Z2388 63),Z3564⟩,⟨Z443,Z1535,Z2656,Z3861⟩,⟨Z674,(R u101 Z1891 101),(R (R u56 Z2883 56) u64 64),Z3949⟩,⟨Z894,(R Z2218 u108 108),(R u63 (R u31 Z3227 31) 63),(R Z4025 u106 106)⟩⟩,⟨⟨⟨Z187,Z4140,Z187,Z187⟩,Z1209,(R Z2482 u108 108),Z3658⟩,⟨Z480,(R u101 (R u65 Z1698 65) 101),Z2687,Z3883⟩,⟨(R u71 Z736 71),Z1931,(R u121 Z2942 121),Z3968⟩,⟨(R (R Z938 u23 23) u27 27),(R u44 Z2235 44),Z3327,(R Z4044 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1000,(R u101 Z2317 101),Z3427⟩,⟨(R u71 Z331 71),(R (R Z1388 u89 89) u95 95),(R Z2565 u58 58),Z3754⟩,⟨Z545,Z1788,(R u56 Z2764 56),Z3915⟩,⟨(R Z807 u96 96),Z2011,(R Z3100 u122 122),Z3991⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4104,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1097 u30 30),Z2349,Z3505⟩,⟨Z386,(R Z1445 u96 96),Z2643,Z3823⟩,⟨(R Z598 u108 108),(R Z1865 u108 108),(R Z2802 u120 120),Z3934⟩,⟨Z875,(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64),Z4010⟩⟩,⟨⟨⟨Z158,Z4122,Z158,Z158⟩,(R u71 Z1167 71),Z2415,Z3570⟩,⟨Z453,Z1545,Z2662,Z3866⟩,⟨Z679,(R u101 Z1898 101),(R u57 Z2920 57),Z3953⟩,⟨Z901,Z2222,Z3302,Z4029⟩⟩,⟨⟨⟨Z264,Z4145,Z264,Z264⟩,(R u57 Z1244 57),(R Z2486 u108 108),Z3670⟩,⟨(R Z490 u106 106),Z1723,(R Z2695 u120 120),Z3896⟩,⟨Z758,(R u101 Z1936 101),(R u57 Z3001 57),Z3972⟩,⟨Z948,(R u44 Z2239 44),Z3335,(R Z4051 u29 29)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,Z1022,Z2329,Z3443⟩,⟨(R u7 Z336 7),(R (R Z1393 u89 89) u95 95),(R Z2589 u122 122),Z3764⟩,⟨(R u44 Z559 44),Z1814,(R u56 Z2768 56),Z3920⟩,⟨(R u1 Z814 1),(R u56 Z2028 56),Z3105,Z3996⟩⟩,⟨⟨⟨Z87,Z4108,Z87,Z87⟩,Z1108,Z2365,Z3512⟩,⟨(R u65 Z415 65),(R (R Z1495 u89 89) u95 95),Z2647,Z3829⟩,⟨Z628,(R Z1870 u108 108),(R u63 (R u56 Z2808 56) 63),Z3940⟩,⟨Z879,(R u44 Z2130 44),(R (R Z3183 u30 30) u58 58),Z4015⟩⟩,⟨⟨⟨Z164,Z4128,Z164,Z164⟩,Z1182,(R u44 Z2440 44),Z3616⟩,⟨Z459,(R u32 (R u31 Z1614 31) 32),(R u56 Z2666 56),Z3875⟩,⟨Z694,Z1905,(R u57 Z2927 57),Z3958⟩,⟨Z905,(R u44 Z2227 44),Z3317,(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2493 57),Z3696⟩,⟨(R Z515 u15 15),Z1734,Z2722,Z3900⟩,⟨(R u32 Z775 32),(R u101 Z1940 101),(R u121 Z3027 121),Z3977⟩,⟨Z958,(R u44 Z2243 44),Z3353,(R Z4055 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
